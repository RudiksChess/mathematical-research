from progression import count,binary
for word,a,b,r in [('3321245',2,15,3),('2121334',11,49,14),('4213356',16,69,9),('2211334',21,83,79)]:
    p = tuple(map(int,word))
    assert (5*b-a)%(5*a) == r
    for k in range(5):
        assert (count(p,True),binary(p,True),count(p[:-1],False),count(p,False)) == (a,b+2*a*k,1,7+2*k)
        p = (max(p),)+p+(max(p)+1,)
    print(word,a,b,r)
