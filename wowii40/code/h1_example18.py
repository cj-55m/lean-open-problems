# R1 nonbipartite-H2 agent: explicit 18-vertex graph satisfying ALL hypotheses of H1 (2-connected bipartite, scat < p).
# Same construction as h2_example18.py without the apex: D = I?ABAaoq? (p=2, scat=1) on 0..9, four hubs,
# four degree-2 vertices x_a=10, x_c=11 ~ {s3,s4}, x_b=12, x_d=13 ~ {s1,s2}; hubs s1..s4 = 14..17.
from mk import g6
D=[(0,5),(1,6),(2,6),(1,7),(3,7),(0,8),(2,8),(3,8),(0,9),(1,9),(4,9)]
xa,xc,xb,xd,s1,s2,s3,s4=10,11,12,13,14,15,16,17
E=D+[(xa,s3),(xa,s4),(xc,s3),(xc,s4),(xb,s1),(xb,s2),(xd,s1),(xd,s2),(s3,3),(s1,5),(s2,9),(4,s4)]
print(g6(18,E))
