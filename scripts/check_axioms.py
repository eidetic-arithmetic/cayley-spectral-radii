from pathlib import Path
import re
lines = Path("formal/AXIOMS.txt").read_text().splitlines()
mods = Path("formal/modules").read_text().split()
assert len(mods)==54 and set(mods)=={p.stem for p in Path("formal").glob("*.lean")}
assert set(mods)=={line.split()[0] for line in lines if " theorem declarations " in line}
reports = [line for line in lines if "[" in line]
assert len(reports)==78
for line in reports:
    assert set(re.findall(r"[\w.]+",line.split("[")[-1]))=={"propext","Classical.choice","Quot.sound"},line
print("54 modules and 24 named reports checked")
