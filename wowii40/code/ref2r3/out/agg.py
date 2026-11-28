import glob,re,collections
c=collections.Counter(); e=collections.Counter(); fails=0; n=0
for f in glob.glob('k6m9_*.txt'):
    s=open(f).read()
    if 'nodes' not in s: continue
    n+=1
    fails+=int(re.search(r'P1fail=(\d+)',s).group(1))+int(re.search(r'Pfail=(\d+)',s).group(1))
    for k,v in re.findall(r'(\d+):(\d+)',s.split('cand:')[1].split('\n')[0]): c[int(k)]+=int(v)
    for k,v in re.findall(r'(\d+):(\d+)',s.split('emin:')[1].split('\n')[0]): e[int(k)]+=int(v)
print(n,'jobs done', dict(c), dict(e), 'fails',fails)
