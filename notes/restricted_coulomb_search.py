# Heuristic: far-apart identical-nuclei regime. C(k) = min Coulomb energy of k unit charges on k of M sites.
# Convexity of E(N) at leading order 1/L <=> discrete convexity of C. Search for violations.
import itertools, numpy as np, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def Cvals(P):
    M=len(P); D=np.linalg.norm(P[:,None]-P[None],axis=-1); np.fill_diagonal(D,np.inf); W=1/D
    C=[0.0,0.0]
    for k in range(2,M+1):
        C.append(min(W[np.ix_(s,s)].sum()/2 for s in map(list,itertools.combinations(range(M),k))))
    return np.array(C)
def viol(P):
    C=Cvals(P); d2=(C[2:]-2*C[1:-1]+C[:-2])/C[2:]; d2=d2[1:]; return -d2.min(), int(d2.argmin())+2  # k>=2, relative to C(k+1)  # >0 means nonconvex at k
best=(-1e9,None,None)
for M in [4,5,6,7,8]:
  for trial in range(150):
    P=rng.normal(size=(M,3))*rng.uniform(0.2,3,size=(M,1))
    P/=np.max(np.linalg.norm(P[:,None]-P[None],axis=-1))
    v,k=viol(P); step=0.3
    for it in range(400):
        Q=P+rng.normal(size=P.shape)*step
        Q/=np.max(np.linalg.norm(Q[:,None]-Q[None],axis=-1))  # scale invariance: normalize diameter
        v2,k2=viol(Q)
        if v2>v: P,v,k=Q,v2,k2
        else: step*=0.995
    if v>best[0]: best=(v,M,k,P.copy())
  print("M",M,"best violation so far",best[0],"at k",best[2],flush=True)
print("BEST",best[0],best[1],best[2]); np.save("bestP.npy",best[3])
