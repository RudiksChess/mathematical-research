# The ordering theorem for small first ratios

Use the notation of [ordering.md](ordering.md) and suppose $x\le Y$ and $y<7/2$. The longer continuation has exactly three steps. Its first step produces a polynomial $U$ of mean $g$. By [the minimum-mean argument](ordering.md#3-small-ratios-and-the-minimum-mean), the list of $(y,U)$ contains 25 entries. There are 22 nonempty prefixes followed by an ordinary unshifted step, and the empty prefix admits the initial pairs $(y,d_0)=(2,0),(3,0),(3,1)$. The second step has shift $b$, mode $j$ and ratio $z=g+b$. Write $h,v,t$ for the resulting mean, variance and third centered moment. Then $Y=yz$ and the final ratio is $n=h+w$ for shift $w\ge i$ and mode $i$.

We compare final variances after subtracting $(n^2-1)/12$ on both sides. By [ordering.md (1)](ordering.md#1-moments-and-ratios), for any $0<n_0\le n$ the shorter side is at least $L$ and the longer side at most $R$, where
$$
 L=\alpha Y n_0-n_0^2/12-5/144,\qquad
 R=v/2+i+t/(3n_0),\qquad \alpha=10758/100000.
$$

## 1. A uniform tail starting at ten

For each $U$ on the list its second through fourth centered moments satisfy $v_0\le3$, $0\le t_0\le4$ and $w_0\le17$ by exact summation in [small.py](small.py). Including the second shift and mode, the signed input to the lift has mean $z$ and centered moments
$$
 v_1=v_0+2j\le5,\qquad t_1=t_0,\qquad w_1=w_0+j(12v_0+2)\le55.
$$
Indeed mode one sends a padded exponent $a$ to $a+1,a-1,a$ with weights $1,1,-1$. Expanding the centered square from [sign.md](sign.md#1-a-tighter-third-moment-inequality) gives
$$
 4zt=(z-v_1/z)^2v_1+2(z-v_1/z)t_1+w_1-v_1^2 .
$$
For $z\ge10$ this and the variance formula give
$$
 0\le t\le(5z^2+8z+55)/(4z),\qquad
 v\le z^2/12+5/2+4/(3z).
$$
Take $n_0=z/2$, which is at most $h$. Since $y\ge2$,
$$
 L\ge(\alpha-1/48)z^2-5/144
 > z^2/24+4
 > z^2/24+5/4+1+2/(3z)+(5+8/z+55/z^2)/6
 \ge R .
$$
The strict inequalities hold at ten and the margins increase thereafter.

## 2. The finite comparison below ten

For $z<10$ take $n_0=h+i$. Loop over the 25 possibilities, $0\le b<10$ with $g+b<10$, $j=0$ if $b=0$, $j=1$ if $b=1$, both modes otherwise, and both final modes $i$. Of the 608 exact comparisons only two fail to give $L>R$.

| $y$ | $b$ | $j$ | $i$ | $Y$ | $h$ | $v$ | $t$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 0 | 0 | 1 | 5 | $14/5$ | $14/25$ | $18/125$ |
| 2 | 1 | 1 | 1 | 7 | $25/7$ | $96/49$ | $450/343$ |

Both start from the empty prefix, so $x$ is an integer from $2$ to $Y$. If $d$ is the initial mode on the shorter side, its parent has mean $H=(x+3)/2+d/x$. Equality of final counts requires its final shift to be
$$
 c=Y(h+w)/x-H .
$$
At $x=Y$ the offsets $c-w$ are $-6/5,-7/5$ for $Y=5$ and $-10/7,-11/7$ for $Y=7$, in mode order. None is integral.

For $x<Y$ the initial variance formula gives the shorter parent's half-variance
$$
 k_0=(x^2-1)/24+d(1-1/x^2)/2 .
$$
We have $6k_0\le(x+3)^2/4\le m^2$. Therefore the shorter correction is at least $5k_0/6$ by the same monotonicity used in [ordering.md](ordering.md#1-moments-and-ratios). The difference of final variances is at least
$$
 \frac{5k_0}6+\frac{((Y/x)^2-1)(h+w)^2}{12}
 -\frac v2-1-\frac{t}{3(h+w)}.
$$
This increases in $w\ge1$. Substitution for $2\le x<Y$ and both admissible initial modes ($d=0$ only at $x=2$) gives a positive value at $w=2$. At $w=1$ the only failures have $d=0$ and $x=Y-1$. They require $c=5/4$ and $5/6$, respectively. Thus equal counts and variance are impossible in every small case.

Run `python3 -B small.py` from this directory to reproduce [the exact checks](small.txt). The import also runs the interval and prefix certificates from [ordering.py](ordering.py).
