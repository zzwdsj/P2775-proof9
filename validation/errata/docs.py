"""Offline checks for this erratum. No external URLs are requested."""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[2]
v = root / "verified-591"
declared = (v / "MODULES.txt").read_text().split()
if len(declared) != 591 or set(declared) != {p.stem for p in v.glob("*.lean")}:
    raise ValueError("Lean source inventory")
print("PASS 591 declared Lean sources, no extras")

links = 0
for path in root.rglob("*.md"):
    text = path.read_text(encoding="utf-8")
    # Only inline file links in prose. Ignore fenced blocks and inline code.
    text = re.sub(r"(?ms)^(```|~~~)[^\n]*\n.*?^\1[ \t]*$", "", text)
    text = re.sub(r"`[^`\n]+`", "", text)
    for target in re.findall(r"\[[^\]\n]+\]\(([^)\n]+)\)", text):
        filename = target.partition("#")[0]
        if not filename or "://" in filename:
            continue
        dest = (path.parent / filename).resolve()
        if not dest.is_relative_to(root) or not dest.is_file():
            raise ValueError(f"{path}: {target}")
        links += 1
print(f"PASS {links} local Markdown file links")

blocks = re.findall(rb"```cpp\n(.*?)```", (root / "ALGORITHM.md").read_bytes(), re.S)
if blocks != [(root / f).read_bytes() for f in
              ["debug-reviewed/P2775-debug-parser-safe.cpp", "verified-591/FriendInitialized.cpp"]]:
    raise ValueError("embedded solver bytes")
print("PASS embedded C++ blocks match original bytes")

article = (root / "PROOF-ARTICLE.md").read_text(encoding="utf-8")
witness = article.split("~~~text\n11 步", 1)[1].split("~~~", 1)[0]
code = Path(__file__).with_name("check.cpp").read_text(encoding="utf-8")
replay = code.split("Board p=g.replay", 1)[1].split("check(g.replay(p,tail", 1)[0]
moves = r"R?\d+>\d+"
tokens = re.findall(moves, witness)
if len(tokens) != 11+13+31 or tokens != re.findall(moves, replay):
    raise ValueError("article witness and replay differ")
print("PASS article prefixes and shared suffix match the replay")
