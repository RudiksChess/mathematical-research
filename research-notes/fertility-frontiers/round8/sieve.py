"""Numerical replay of the terminal bracket in Li, Zhang and Cai, p. 187.
Composite Simpson quadrature. This is a diagnostic, not interval arithmetic.
"""
from math import log


def simpson(f,a,b,n):
    h=(b-a)/n
    return h/3*(f(a)+f(b)+sum((4 if i%2 else 2)*f(a+i*h) for i in range(1,n)))


def bracket(n):
    theta,delta=1.8345,.86
    a,b,c=(30*theta-35)/92,(12*theta-14)/23,theta-1
    l=(6*theta-7)/(2*(3*delta-theta))
    def weight(x):
        return (delta-x)/(x*(1.5*theta-1.75-x))
    def inner(end):
        return simpson(lambda t: log(t-1)/t,2,end,n)
    positive=2*(log(18/5)+simpson(lambda t: inner(t-1)/t,3,18/5,n))
    first=l*simpson(lambda x: weight(x)*(1+inner((108*theta-126-92*x)/(30*theta-35))),a,b,n)
    second=l*simpson(weight,b,c,n)
    last=2*l*(2*(delta-theta+1)/(2*theta-3))**2
    return positive-first-second-last


if __name__=='__main__':
    for n in (64,128,256,512):
        print(n,format(bracket(n),'.10f'))
