"""Forward-only checks of the next coefficient and length accounting."""
from collections import Counter
from endpoint_attack import Audit, canonical, lead, omega


class Check(Audit):
    def __init__(self):
        super().__init__()
        self.lengths = {}
        self.bounds = Counter()

    def get_length(self,w):
        return self.lengths[canonical(w)]

    def check(self,w,t,m,h):
        pairs=super().check(w,t,m,h)
        n = len(w)
        T,tl=lead(t)
        M,_=lead(m)
        v,l=lead(h)
        next_h = (h+(0,))[v+1]
        target = n-1-T-int(l%2==0)
        assert next_h>=target,(w,next_h,target)
        self.bounds["next checked"]+=1
        self.bounds["parity equality"]+=int(next_h==target)
        self.bounds["parity needed"]+=int(next_h<n-1-T)
        x=max(w)
        a=0
        while a<n and w[-1-a]==x:
            a+=1
        u=w[:n-a]
        if 0<a<n and x not in u and lead(self.get(u)[2])[0]<a:
            self.bounds["short fresh"]+=1
            assert h[1]>=n-int(n==2)
        if tl!=1:
            return pairs
        s=0
        if not a:
            i=n-w[::-1].index(x)
            s=self.get_length(w[:i])+self.get_length(w[i:])
        elif a<n and x not in u:
            old=self.get(u)
            if lead(old[2])[0]>=a:
                s=self.get_length(u)+int(lead(old[1])[0]<min(a,2))
        elif a<n:
            i=len(u)-u[::-1].index(x)
            y,b=u[:i],u[i:]
            f,g=self.get(y),self.get(b)
            s=self.get_length(y)
            if lead(g[2])[0]>=a:
                s+=self.get_length(b)+int(lead(g[1])[0]<a)
            if a==2 and g[1][0] and f[1][0]:
                s+=1
        if n<9 and (n<7 or max(w)<=4):
            self.lengths[w]=s
        budget=2*len(pairs)+omega(l)+T-v-sum(omega(p)+r-1 for p,r in pairs)
        assert s+max(0,v-M)<=budget
        assert pairs or s==0
        self.bounds["length budgets"]+=1
        self.bounds["length count "+str(s)]+=1
        return pairs


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    check=Check()
    for n in range(1,10):
        check.level(n,n if n<=7 else 4)
    print("Tests",sorted(check.bounds.items()))
