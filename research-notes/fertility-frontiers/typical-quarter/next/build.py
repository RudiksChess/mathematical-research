"""Build the local PDF from the two proof notes. Requires a TeX Live installation."""
from pathlib import Path
import re, subprocess, tempfile, shutil, sys

root=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else root
out.mkdir(parents=True,exist_ok=True)

def convert(name,start):
    raw=(root/name).read_text()
    raw=raw[raw.index(start):]
    result=[]
    display=False
    for line in raw.splitlines():
        line=line.replace('as in the companion note','as in §1')
        if line.startswith("## "):
            title=line[3:]
            if name=="transition.md" and title!="The claim":
                result.append(r'\subsection*{'+title+'}')
            else:
                result.append(r'\section*{'+title.replace('The claim','8. A transition for almost-prime rows')+'}')
            continue
        if line.startswith("* "):
            line=r'\par\noindent\textcolor{sea}{\(\blacktriangleright\)}\enspace '+line[2:]
        if line=='$$':
            result.append(r'\]' if display else r'\[')
            display=not display
            continue
        line=re.sub(r'\[([^\[\]]+)\]\((https?://[^)]*)\)',lambda m:r'\href{'+m[2]+'}{'+m[1]+'}',line) if 'https:' in line else line
        line=re.sub(r'\[(§\d+)\]\(simultaneous.md\)',r'\1',line)
        line=re.sub(r'\*\*(.+?)\*\*',lambda m:r'\textbf{'+m[1]+'}',line)
        line=line.replace('§',r'\S ').replace('–','--').replace('é',r"\'e").replace('è',r'\`e')
        if line.startswith(' H(W)=[u^k]'):line=r'\begin{aligned} H(W)&='+line.split('=',1)[1]+r'\\'
        if line.startswith(' =P(|X|'):line=' &'+line+r'\end{aligned}'
        result.append(line)
    assert not display
    return '\n'.join(result)

tex=r"""\documentclass[11pt]{article}
\usepackage[T1]{fontenc}
\usepackage[letterpaper,margin=1.04in,top=1in,bottom=1.05in,headheight=15pt]{geometry}
\usepackage{mathpazo,amsmath,amssymb,booktabs,tikz,microtype,fancyhdr,titlesec}
\usepackage[scaled=.90]{helvet}
\usepackage{hyperref}
\definecolor{sea}{HTML}{00645E}
\definecolor{ink}{HTML}{183548}
\definecolor{rust}{HTML}{97421F}
\hypersetup{colorlinks,urlcolor=sea,linkcolor=sea,pdftitle={Multiplicity and growth in joint stack-sorting spectra}}
\pagestyle{fancy}\fancyhf{}
\fancyhead[L]{\small\sffamily\color{sea} JOINT STACK-SORTING SPECTRA}
\fancyhead[R]{\small\sffamily\color{rust} INTERNAL REVIEW}
\fancyfoot[L]{\small\itshape Multiplicity and growth}
\fancyfoot[R]{\sffamily\bfseries\color{sea}\thepage}
\titleformat{\section}{\color{sea}\sffamily\large\bfseries}{}{0pt}{}
\titleformat{\subsection}{\color{ink}\bfseries}{}{0pt}{}
\setlength{\parskip}{3pt}
\setlength{\parindent}{1em}
\setlength{\emergencystretch}{2em}
\raggedbottom
\begin{document}
\thispagestyle{empty}
\noindent{\color{sea}\sffamily\bfseries RESEARCH DRAFT \hfill COMBINATORICS ON WORDS}\par
\noindent\textcolor{sea}{\rule{\linewidth}{.7pt}}
\begin{flushleft}
{\fontsize{25}{28}\selectfont\bfseries\color{ink} Multiplicity and growth in joint\\stack-sorting spectra\par}
\medskip
{\large For Rudik Rompich \quad\textcolor{sea}{\textbar}\quad Internal mathematical review}
\end{flushleft}
\section*{How much does one extra copy cost?}
A word of fixed multiplicity $k$ uses each of its letters exactly $k$ times. For each such word count the inputs mapping to it under two sorting rules. Fix the first count $n$. How many different second counts can occur, and how large can they be?

Our proposed answer for a growing multiplicity has a transition. Put $t=\log X$, $L=\log t$ and $k=\lfloor\alpha t/L\rfloor$ for fixed $\alpha>0$. Among $X<n<2X$ with at most a sufficiently large fixed number of prime factors, counted with repetitions, the maximum logarithmic row size divided by $t^2/L$ tends to
\[
 \frac{(\max\{1-\alpha,0\})^2}{4}.
\]
The same limit holds for the largest entry with the same normalization, using $\log(1+x)$ to include zero. The proof in \S8 uses the classical linear sieve and the combinatorial arguments in \S\S2--4 and 6--7. The prime progression estimate in \S5 is unnecessary for this conclusion.
\begin{center}
\begin{tikzpicture}[x=7cm,y=8.1cm]
\fill[sea!8] (0,0) -- (0,.25) plot[domain=0:1,samples=80] (\x,{.25*(1-\x)^2}) -- cycle;
\draw[->,ink] (0,0)--(1.38,0) node[right] {$\alpha$};
\draw[->,ink] (0,0)--(0,.295);
\draw[sea,very thick] plot[domain=0:1,samples=80] (\x,{.25*(1-\x)^2})--(1.31,0);
\draw[rust,dashed] (.5,0) -- (.5,.0625) -- (0,.0625);
\fill[rust] (.5,.0625) circle(2pt);
\node[left] at (0,.25){$1/4$};\node[left] at (0,.0625){$1/16$};
\node[below] at (0,0){$0$};\node[below] at (.5,0){$1/2$};\node[below] at (1,0){$1$};
\node[ink] at (.84,.17){\small Extremal growth coefficient};
\end{tikzpicture}
\end{center}
\section*{The separate question for primes}
For prime indices the same upper estimate applies. The lower argument in \S\S3--5 finds a common family of primes achieving the sharp quarter for every fixed $k$, subject to the arithmetic input in \S5. Whether almost all primes do so even for $k=2$ remains open.
\vfill
\noindent{\small\color{rust} Prepared with OpenAI Codex and parallel agents, which proposed the constructions, drafted proofs, and generated checks. No new theorem here has independent peer review or a full Lean verification. This manuscript has not been submitted.}
\clearpage
"""
tex+=convert('simultaneous.md','## 1.')
tex+='\n\\clearpage\n'+convert('transition.md','## The claim')
tex+=r"""
\section*{9. A common prime and a verification plan}
The prime $9{,}044{,}179$ illustrates the mechanics. With $s=13$ and $I=\{5,19,23\}$ the progression of \S3 admits $N=336$ for each indicated $k$. All free wrap counts are set equal to $j$. The bound (C) in \S3 is sufficient only. Here the construction fits by the exact alphabet count.
\begin{center}
\begin{tabular}{rrrrr}
\toprule
Multiplicity & $j$ & Length & Hare count & Tortoise count\\\midrule
2&0&672&9,044,179&2,185\\
2&1&666&9,044,179&5,589\\
3&0&339&9,044,179&190\\
3&1&339&9,044,179&414\\
4&0&340&9,044,179&20\\
4&1&340&9,044,179&36\\\bottomrule
\end{tabular}
\end{center}
The companion \texttt{simultaneous.py} builds these six words and computes both counts using binary inverse recursion. It checks primality by trial division and tests the recursion against direct permutations on three small multisets. These examples prove inclusions only.


\section*{What to check in this example}
For $k=3$, the free primes are 5 and 19. The ordinary gap consumes 23 and the special gap uses 13. At $j=1$ the product is $2(5+4)(19+4)=414$. Increasing to $k=4$ consumes 19 as well. The free label 5 now produces $4(5+4)=36$. In each case the length correction keeps $N=336$ and the first count stays fixed.

The numerical example also illustrates why the two sides of the transition proof have to account for the same loss. In the construction each new gap consumes a free choice. In the upper bound each extra copy at the root costs one unit of balance when its shift is fixed. The analytic optimization then chooses the size of the label product.
\clearpage
\section*{Position relative to prior results}
\begin{enumerate}
\item Defant and Kravitz, \href{https://arxiv.org/abs/1809.09158}{\emph{Stack-sorting for words}}, introduced the two maps and studied their inverse counts. The original double-occurrence question asks for individual images.
\item Z. He, \emph{Fertility and two-pass sorting of repeated-letter words}, was credited for the individual double-occurrence result in the first project preprint. The \href{https://zenodo.org/records/24665846}{earlier record} has been removed. The arguments here do not require that result.
\item R. Rompich, \href{https://doi.org/10.5281/zenodo.25224505}{\emph{Stack-sorting fertilities of uniform words}} and \href{https://doi.org/10.5281/zenodo.25224601}{\emph{Joint stack-sorting fertilities of double-occurrence words}}. Individual attainment and density in squares do not determine the extremal behavior at fixed first count.
\item R. Rompich, \href{https://doi.org/10.5281/zenodo.25266561}{\emph{Prime and composite rows in the joint stack-sorting spectrum}} and \href{https://doi.org/10.5281/zenodo.25266600}{\emph{The sharp quarter for prime rows of joint stack-sorting fertility}}. The present arguments reuse the balance, lift, and prime-cost framework. The simultaneous completion and growing-multiplicity transition are proposed additions. Internal notes from rounds 6 and 7 supplied earlier completion and finiteness techniques.
\end{enumerate}

\section*{Analytic dependencies}
The usual prime number theorem with classical error term suffices for the expansions of prime counts and primorials. The matching lower bound in \S8 uses the dimension-one linear sieve, as in \href{https://www.suzuyu1729.com/notes/NagoyaSeminar2022/RosserIwaniec.pdf}{Suzuki, Theorem 14.8}. For the separate assertion about primes, \S5 uses the progression estimate of \href{https://doi.org/10.1142/S1793042119500441}{Dudek, Greni\'e and Molteni} under the zero hypothesis identified there.

\section*{Review questions}
\noindent Priority remains open. A referee should check the completion in \S3, the truncation in \S6, the multiplicity charge and the dimension-one sieve in \S8 separately.
\end{document}"""
with tempfile.TemporaryDirectory() as d:
    name='multiplicity-growth'
    path=Path(d)/name
    path.with_suffix('.tex').write_text(tex)
    for _ in range(2):
        run=subprocess.run(['pdflatex','-no-shell-escape','-halt-on-error','-interaction=nonstopmode',name+'.tex'],cwd=d,stdout=subprocess.PIPE)
        if run.returncode:
            print(run.stdout.decode(errors='replace')[-1200:])
            raise SystemExit(1)
    log=path.with_suffix('.log').read_text(errors='replace').splitlines()
    for i,line in enumerate(log):
        if 'Overfull' in line or 'Warning:' in line or 'Output written' in line: print(*log[i:i+2])
    for suffix in ['.tex','.pdf']:
        shutil.copyfile(path.with_suffix(suffix),out/(name+suffix))
