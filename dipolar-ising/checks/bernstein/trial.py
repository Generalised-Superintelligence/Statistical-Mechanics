from fractions import Fraction as Q
from math import comb as C,factorial as F, prod
from functools import lru_cache as cache
import time

# finite coefficient truncation
d=[0,42995,66435,82172,91152,95795,98055,99115,99601,99821,99920]
c,cp=Q(5,8),Q(3,8)
ps=[(1,c),(1,cp),(2,1)]
delta=Q(17,200)
pi=Q(3927,1250)
def coeff(n):return Q(4*n,4**n)
def small(N,acc):
    assert N>=10
    return Q(d[N],10**5) if N<=10 else Q(9996,10000)
def aa(K=6,N=23):
    D=[0]+[Q(v,100000) for v in d[1:]]+[Q(9996,10000)]*(N-10)
    def w(n,k): return 2*(4**k+Q(4,4**n))/prod(range(2*n+1,2*n+2*k+1))
    A={k-1:(-1)**(k+1)*sum(w(n,k)*D[n] for n in range(1,N+1)) for k in range(1,K+1)}
    # The omitted positive density has G >= s^2/2 - s^4 v^2/24.
    A[0]+=8*D[-1]*(Q(69314718055,10**11)-sum(Q(1,(2*n+1)*(2*n+2)) for n in range(N+1)))
    A[1]-=Q(17,24*N**3)
    return A
def upper_coeff(n):
    if n<=10: return Q(d[n]+1,10**5)*coeff(n)
    assert n==11
    return Q(4,4**n)*(Q(n*4,3)+Q(4,9))
@cache(None)
def moment(k):
    return sum(upper_coeff(n)/Q(2*n+k) for n in range(1,12))
@cache(None)
def polynomial(r,i):
    u,v=ps[r]
    return [(-1)**(i+1+j)*Q(C(2*i,j),F(2*i))*u**(2*i-j)*v**j for j in range(2*i+1)]
@cache(None)
def p(i,j,far=False):
    v=0
    for r in range(3):
        a=[2] if far else polynomial(r,i)
        b=polynomial(2-r,j)
        v+=sum(a0*b0*moment(u+t) for u,a0 in enumerate(a) for t,b0 in enumerate(b))
    return v

def all_polys(K=6,N=24,S=7,M=13,T=7):
    A=aa(K,N)
    def add(f,i,j,x):
        f[i,j]=f.get((i,j),0)+x
    # small, variables x and t=(y/x)^2
    f={(0,0):Q(8,3),(1,0):-pi,(1,1):-pi/2,(1,2):delta*pi}
    for i,v in A.items():
        add(f,2*i+2,0,v)
        add(f,2*i+2,i+1,v)
    for i in range(1,S+1):
        for j in range(1,S+1):
            add(f,2*(i+j),j,-p(i,j))
    # medium x and v=y²
    g={(2,0):-pi/2,(0,1):pi*delta}
    for j,v in A.items():add(g,3,j,v)
    for i in range(1,M+1):
        for j in range(1,T+1):add(g,2*i+3,j-1,-p(i,j))
    # far
    r={(0,j):v for j,v in A.items()}
    for j in range(1,T+1):add(r,0,j-1,-p(0,j,True))
    return f,g,r
@cache(None)
def curve(a,b,deg,i,j):
    return sum(Q(C(i,l)*C(deg-i,j-l),C(deg,j))*b**l*a**(j-l) for l in range(max(0,j-deg+i),min(i,j)+1))
def grid(poly,a,b,c,d,dx=0,dy=0):
    # degree j monomial -> Bernstein coefficient i over [a,b]
    m=max(i for i,j in poly)+dx
    n=max(j for i,j in poly)+dy
    def along(poly,m,a,b):
        out={}
        for i,l in poly.keys():
            for k in range(m+1):
                t=curve(a,b,m,k,i)
                if t:out[l,k]=out.get((l,k),0)+t*poly[i,l]
        return out
    v=along(along(poly,m,a,b),n,c,d)
    return min((v.get((i,j),0),i,j) for i in range(m+1) for j in range(n+1))
def test(args=[],X=Q(9,4),Y=Q(13,4),Z=6,small=None,mid=None,dx=0,dy=0):
    a,b,v=all_polys(*args)
    print('params',args, float(X),float(Y),float(Z))
    if small is None:small=[0,X]
    if mid is None:mid=[X,Z]
    for poly,h,ok in [(a,small,1),(b,mid,Y*Y),(v,[0,0],Y*Y)]:
        for x,y in zip(h,h[1:]):
            val,i,j=grid(poly,Q(x),Q(y),Q(0),Q(ok),dx=dx,dy=dy)
            if poly is v:val-=pi/(2*Z)
            print('range',x,y,'min %.9f'%float(val),'at',i,j)
if __name__=='__main__':
    start=time.time()
    test()
    test([6,24,5,11,5])
    test([6,24,5,13,5],X=Q(23,10),small=[0,1,Q(23,10)],mid=[Q(23,10),4,6])
    print('secs',time.time()-start)

