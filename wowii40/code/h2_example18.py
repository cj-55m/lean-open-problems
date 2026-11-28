# R1 nonbipartite-H2 agent: explicit 18-vertex graph satisfying ALL hypotheses of H2 (to be verified by h2_big).
# D = bipartite gap graph I?ABAaoq? on vertices 0..9 (p=2, scat=1); x_a=10, x_c=11 (colour 0), x_b=12 (colour 1);
# hubs s1=13, s2=14 (colour 0), s3=15, s4=16 (colour 1); apex w=17 adjacent to all four hubs.
from mk import g6
D=[(0,5),(1,6),(2,6),(1,7),(3,7),(0,8),(2,8),(3,8),(0,9),(1,9),(4,9)]
xa,xc,xb,s1,s2,s3,s4,w=10,11,12,13,14,15,16,17
E=D+[(xa,s3),(xa,s4),(xc,s3),(xc,s4),(xb,s1),(xb,s2),(s3,3),(s1,5),(s2,9),(4,s4),(w,s1),(w,s2),(w,s3),(w,s4)]
print(g6(18,E))
