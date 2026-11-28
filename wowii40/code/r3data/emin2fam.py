# convert tree2 "EMIN k=.. m=.. v=-1 sets: {a,b,} ..." lines to fam format "k m hexmask..."
import sys,re
for line in sys.stdin:
    if not line.startswith("EMIN"): continue
    k=int(re.search(r"k=(\d+)",line).group(1)); m=int(re.search(r" m=(\d+)",line).group(1))
    sets=re.findall(r"\{([0-9,]*)\}",line.split("sets:")[1])
    masks=[sum(1<<int(x) for x in s.split(",") if x) for s in sets]
    print(k,m," ".join("%x"%x for x in masks))
