import glob,re,collections,sys
for pat in sys.argv[1:]:
  c=collections.Counter(); e=collections.Counter(); fails=0; n=0; nodes=0; lv=0
  for f in glob.glob(pat):
    s=open(f).read()
    if 'nodes' not in s: continue
    n+=1; nodes+=int(re.search(r'nodes=(\d+)',s).group(1)); lv+=int(re.search(r'HPleaves=(\d+)',s).group(1))
    fails+=int(re.search(r'P1fail=(\d+)',s).group(1))+int(re.search(r'Pfail=(\d+)',s).group(1))
    for k,v in re.findall(r'(\d+):(\d+)',s.split('cand:')[1].split('\n')[0]): c[int(k)]+=int(v)
    for k,v in re.findall(r'(\d+):(\d+)',s.split('emin:')[1].split('\n')[0]): e[int(k)]+=int(v)
  print(pat,n,'jobs done nodes',nodes,'HPleaves',lv, dict(sorted(c.items())), dict(sorted(e.items())), 'fails',fails)
