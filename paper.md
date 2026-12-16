---
title: "Pólya's Conjecture for Three-Dimensional Oblate Spheroids: Certified Pillars, Compact Closure and a Lean 4 Assembly"
description: "A computer-assisted proof of Pólya's Dirichlet inequality on every oblate spheroid in three dimensions, with twenty-eight certified compact regions and a Lean 4 assembly."
author: "Michaël Perreault"
date: "2026-12-16"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Pólya's conjecture on oblate spheroids"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Pólya conjectured in 1954 that the Dirichlet eigenvalue counting function of every bounded Euclidean domain lies below the leading Weyl term. We study this inequality on the family of three-dimensional oblate spheroids $E_\gamma$, $0<\gamma\le1$, normalized to the volume of the unit ball, where $\gamma$ is the ratio of the short axis to the long axis. The oblate case differs from the prolate case in two structural ways: the radial equation has an internal double well with tunnelling through the focal disk, and the angular equation has a two-well potential whose near-degenerate even and odd pairs are the slab modes of a pancake. We prove the inequality $N_D(\lambda)\le\frac{2}{9\pi}\lambda^{3/2}$ for every $\gamma\in(0,1]$ and every $\lambda\ge0$, so every oblate spheroid in $\mathbb{R}^3$ satisfies Pólya's Dirichlet inequality. The proof combines a Faber-Krahn floor, a transfer from the ball, a cylinder and pancake slicing floor, a high-frequency Hellmann-Feynman tail with interval-certified matching constants that holds for $\lambda\ge1021^2$, and a compact closure of 2,133,629 rectangles in twenty-eight regions of the $(\gamma,\sqrt\lambda)$ plane, computed on a GPU and rechecked in exact rational arithmetic; the smallest certified margin is $1.229\times10^{-3}$. A standalone Lean 4 development, with no external library and no custom axiom, checks the case split, the seam cover and the table of all twenty-eight certificates, each bound to its file by a SHA-256 digest.

**Keywords.** Pólya's conjecture; Dirichlet Laplacian; eigenvalue counting function; oblate spheroid; oblate spheroidal wave functions; Hellmann-Feynman theorem; interval arithmetic; GPU certification; Lean 4.

*Version 1.0.2, 2026-12-16. Concept DOI: https://doi.org/10.5281/zenodo.25262622. This work is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

# Introduction {#sec.intro}

Let $\Omega\subset\mathbb{R}^d$ be a bounded domain and let $0<\lambda_1\le\lambda_2\le\cdots$ be the eigenvalues of the Dirichlet Laplacian $-\Delta$ on $\Omega$. The counting function is $N_D(\lambda)=\#\{k:\lambda_k\le\lambda\}$. Weyl's law says that $N_D(\lambda)\sim W(\lambda)$ as $\lambda\to\infty$, where
$$W(\lambda)=\frac{\omega_d\,|\Omega|}{(2\pi)^d}\,\lambda^{d/2},$$
and $\omega_d$ is the volume of the unit ball in $\mathbb{R}^d$. Pólya [Pol54] conjectured that the leading term is an upper bound at every energy:
$$N_D(\lambda)\le W(\lambda)\qquad\text{for all }\lambda\ge0. \tag{P}$$
Pólya proved (P) for domains that tile the plane [Pol61]. Filonov, Levitin, Polterovich and Sher proved it for Euclidean balls in every dimension [FLPS23] and for planar annuli [FLPS26a], and the companion paper [Per26] proves it for every three-dimensional prolate spheroid. In the plane, Tang and Wang proved a strict form for bounded simply connected domains [TW26]; for general domains, and in particular in three dimensions, it remains open.

In dimension three take $|\Omega|=\frac{4\pi}{3}$. Then $W(\lambda)=\frac{2}{9\pi}\lambda^{3/2}$. For $\gamma\in(0,1]$ let
$$E_\gamma=\Big\{(x,y,z):\ \frac{x^2+y^2}{a^2}+\frac{z^2}{c^2}<1\Big\},\qquad a=\gamma^{-1/3},\quad c=\gamma^{2/3}.$$
This is the oblate spheroid with axis ratio $c/a=\gamma$, eccentricity $e=\sqrt{1-\gamma^2}$ and volume $\frac{4\pi}{3}a^2c=\frac{4\pi}{3}$. Every oblate spheroid is similar to exactly one $E_\gamma$, and (P) is invariant under similarity. As $\gamma\to1$ the spheroid becomes the ball; as $\gamma\to0$ it flattens into a pancake of radius $\gamma^{-1/3}$ and thickness $2\gamma^{2/3}$. We write $R=\sqrt\lambda$ and $x=\gamma^{4/3}\lambda=c^2\lambda$ for the energy measured in the thin direction.

```{=latex}
\renewcommand{\thetheorem}{A}
\begin{theorem}[pillars]\label{thm:A}
```

*(i) For every $\gamma\in(0,\frac{1}{50}]\cup[\frac{99}{100},\frac{199}{200}]\cup\{1\}$ and every $\lambda\ge0$,*
$$N_D(\lambda;E_\gamma)\le\frac{2}{9\pi}\,\lambda^{3/2}.$$
*(ii) For every $\gamma\in(0,1]$ the same inequality holds for $\lambda\ge R_{\rm tail}(\gamma)^2$, where $R_{\rm tail}$ is the step function of Table 3; in particular for all $\lambda\ge1021^2$.*
*(iii) For every $\gamma\in(0,1]$ it holds for $\lambda\le 12.15\,\gamma^{-4/3}$.*

```{=latex}
\end{theorem}
\renewcommand{\thetheorem}{\arabic{theorem}}
```

<!-- statement
id: thm-A
label: PROVED
-->

```{=latex}
\begin{proof}
```

Part (iii) is the cylinder floor of Section 4. Part (ii) is the high-frequency tail of Section 5. For part (i), the pancake floor of Section 4 and the pancake tail HF-3 of Section 5 meet at $x=65$ for $\gamma\le\frac{1}{50}$; the ball transfer covers $[\frac{99}{100},\frac{199}{200}]$ up to the tail start (Section 4); and [FLPS23] covers $\gamma=1$. None of these uses the compact closure.

```{=latex}
\end{proof}
```

```{=latex}
\renewcommand{\thetheorem}{M}
\begin{theorem}[main theorem]\label{thm:main}
```

*For every $\gamma\in(0,1]$ and every $\lambda\ge0$,*
$$N_D(\lambda;E_\gamma)\le\frac{2}{9\pi}\,\lambda^{3/2}.$$
*Equivalently, every oblate spheroid in $\mathbb{R}^3$ satisfies Pólya's Dirichlet inequality (P).*

```{=latex}
\end{theorem}
\renewcommand{\thetheorem}{\arabic{theorem}}
```

<!-- statement
id: thm-main
label: PROVED
-->

```{=latex}
\begin{proof}
```

The Lean theorem `polya_3d_oblate_master_assembly` (Section 7) derives the inequality on all of $(0,1]\times[0,\infty)$ from five families of region hypotheses: the thin pancake band $\gamma\le\frac{1}{50}$, the floor below each strip, the tail above each strip, the twenty-eight compact regions, and the ball strip S25. The first is Theorem A(i) for $\gamma\le\frac{1}{50}$, the floor is Theorem A(iii) and Section 4, the tail is Theorem A(ii), the compact regions are the certificates of Table 4 checked by Lemma 1, and S25 is Theorem A(i) on $[\frac{99}{100},\frac{199}{200}]$. The seam check of Section 6 confirms that the floor, compact and tail pieces of every strip overlap.

```{=latex}
\end{proof}
```

**Strategy.** The Laplacian separates in oblate spheroidal coordinates and $E_\gamma$ is a coordinate domain. Each eigenfunction is a product $R(s)S(\eta)e^{im\varphi}$, so $N_D$ is a sum over $m$ and over the angular index of radial node counts. The proof has five pillars, arranged on the $(\gamma,\lambda)$ quarter plane as in [Per26]:

1. a floor at low frequency: Faber-Krahn, the transfer from the ball, and a cylinder and pancake slicing bound (Section 4);
2. a high-frequency tail from the Hellmann-Feynman monotonicity and a Prüfer phase bound with certified matching constants (Section 5);
3. a compact closure of the bounded remainder by a monotone cell lemma checked on a GPU and rechecked in exact rational arithmetic (Section 6);
4. a seam verification that the pillars meet without gaps (Sections 6 and 7);
5. a Lean 4 assembly of the case split (Section 7).

\begin{figure}[H]
\centering
\includegraphics[width=0.92\linewidth]{figures/fig1_region_map.pdf}
\caption{The $(\gamma,\log_{10}\lambda)$ plane and its pillars. Gray: cylinder and pancake floor. Blue: high-frequency tail above $R_{\rm tail}^2$. Green: the twenty-eight compact regions certified by the cell lemma. Orange: the ball transfer strip $[\frac{99}{100},\frac{199}{200}]$, visible in the inset, which zooms into $0.96\le\gamma\le1$ on a linear scale.}
\end{figure}

Figure 1 shows the plane of shapes and energies. The horizontal axis is the axis ratio $\gamma$, from the flat pancake on the left to the ball on the right, and the vertical axis is the energy on a logarithmic scale. A gray band along the bottom is the low-energy floor, which is high on the left and falls to about $\lambda=20$ near the ball. A blue band across the top is the high-energy tail, whose lower edge sits near $\lambda=10^6$ in the middle and drops near both ends. Between them, green columns fill the whole axis from $\gamma=0.02$ to the ball, except one narrow orange column near the ball that is closed by the ball transfer; there are no gaps. The orange column is too thin to see on the logarithmic axis, so an inset in the lower left magnifies the last stretch $0.96\le\gamma\le1$: two green regions, then the orange strip from the floor up to the ball transfer level, then the last green region up to the ball.

# Separation of variables {#sec.sep}

Let $f=ea$ be the focal radius. Oblate spheroidal coordinates are
$$x=f\cosh\xi\sin t\cos\varphi,\quad y=f\cosh\xi\sin t\sin\varphi,\quad z=f\sinh\xi\cos t,$$
with $s=\sinh\xi\in[0,s_0]$, $\eta=\cos t\in[-1,1]$, $s_0=\gamma/e$, and $c_2=f^2\lambda$. Writing $u=R(s)S(\eta)e^{im\varphi}$, the Helmholtz equation separates into the angular equation
$$-\big((1-\eta^2)S'\big)'+\Big(\frac{m^2}{1-\eta^2}-c_2\eta^2\Big)S=\Lambda S \tag{2.1}$$
on $[-1,1]$ and the radial equation
$$\big((1+s^2)R'\big)'+\Big(c_2s^2+\frac{m^2}{1+s^2}-\Lambda\Big)R=0,\qquad R(s_0)=0. \tag{2.2}$$
The sign of $c_2$ in (2.1) is opposite to the prolate case, so $\Lambda$ can be negative and the angular potential has two wells at $\eta=\pm1$. The term $+m^2/(1+s^2)$ in (2.2) comes from the identity $-m^2(s^2+\eta^2)/\big((1+s^2)(1-\eta^2)\big)=-m^2\big[1/(1-\eta^2)-1/(1+s^2)\big]$.

**Parity seam.** The surface $s=0$ is the focal disk $\{z=0,\ x^2+y^2\le f^2\}$, an interior surface and not a boundary. The map $(s,\eta)\mapsto(-s,-\eta)$ is the identity on $\mathbb{R}^3$ across the disk, so smoothness forces $R'(0)=0$ when $S$ is even ($l-m$ even) and $R(0)=0$ when $S$ is odd ($l-m$ odd). These are the two Prüfer starts used throughout.

**Hellmann-Feynman monotonicity.** For each angular branch $d\Lambda/dc_2=-\langle\eta^2\rangle$, so the radial potential $q(s)=c_2s^2+m^2/(1+s^2)-\Lambda$ satisfies $dq/dc_2=s^2+\langle\eta^2\rangle>0$. Radial zeros move strictly inward as $\lambda$ grows, and with the Prüfer angle $\theta_{m,k}(s_0;\lambda)$ started by the parity rule,
$$N_D(\lambda)=\sum_{m\ge0}\mu_m\sum_{\text{parity},\,k}\Big\lfloor\frac{\theta_{m,k}(s_0;\lambda)}{\pi}\Big\rfloor,\qquad \mu_0=1,\ \mu_m=2\ (m\ge1). \tag{2.3}$$

**Turning points.** Since $q'(s)=2s\big(c_2-m^2/(1+s^2)^2\big)$, for $c_2<m^2$ the radial potential dips near the focal disk and rises again: there is an oscillatory zone near $s=0$ when $m^2>\Lambda$, a forbidden barrier, and a second oscillatory zone further out. This internal double well, with tunnelling through the barrier, has no analogue in the prolate radial equation. On the angular side, the well $-c_2\eta^2$ localizes $S$ at $\eta=\pm1$ for large $c_2$ and produces near-degenerate even and odd pairs. A phase bound that ignores tunnelling is still an upper bound for $N_D$, which is the direction we need.

**Limits.** Direct numerical probes (not part of the proof) reproduce the ball eigenvalues $\pi^2$, $j_{3/2,1}^2=20.19$, $j_{5/2,1}^2=33.22$ with the right multiplicities as $\gamma\to1$, and the slab ground state $\pi^2/(4c^2)$ as $\gamma\to0$. Over 55 values of $\gamma\in[0.02,0.9999]$ the smallest normalized margin $(W-N)/(S\lambda/16\pi)$, with $S$ the surface area, is $0.479$, attained at the ball limit; no negative margin appears.

# Certificates and arithmetic {#sec.cert}

Every numerical step of the proof is one of three kinds.

1. **Directed-rounding C99.** Programs compiled with `-std=c99 -ffp-contract=off -frounding-math -fno-fast-math` evaluate interval enclosures with `fesetround`, use only $+,-,\times,\div,\sqrt{\ }$ and explicit series with remainders, and contain no fused multiply-add. Each program prints identical output at `-O0` and `-O2`.
2. **Interval Python.** The high-frequency certificate uses outward-rounded interval arithmetic at 30 decimal digits.
3. **Exact rational recheck.** The compact closure is computed on a GPU in floating point and then rechecked cell by cell with exact rationals, so the GPU arithmetic is not trusted.

Each certificate is a JSON file with a SHA-256 digest recorded beside it; the Lean development stores the digests and checks the table (Section 7).

# Low-frequency pillars {#sec.low}

**P0, Faber-Krahn.** Since $|E_\gamma|=|B_1|$, $\lambda_1(E_\gamma)\ge\pi^2$, so $N_D(\lambda)=0$ for $\lambda<\pi^2$, and $W(\pi^2)=2\pi^2/9>2$.

**P1, ball transfer.** $E_\gamma\subset B(0,a)$ gives $N_{E}(\lambda)\le N_{B_1}(a^2\lambda)$, and $a^3=1/\gamma$ gives $W_E(\lambda)=\gamma W(\mu)$ with $\mu=a^2\lambda$. The bound $U(\mu)=\sum_l(2l+1)\lfloor G_{\sqrt\mu}(l+\frac12)+\frac14\rfloor\ge N_{B_1}(\mu)$ of [FLPS23, Prop. 3.1] is evaluated on 16,633 geometric cells, and the check $U(\mu_{i+1})\le\gamma_{\rm lo}W(\mu_i)$ gives Table 1. The largest ratio $U/W$ on the grid is $0.98530735$.

| $e_{\max}$ | 0.05 | 0.10 | 0.15 | 0.20 | 0.25 | 0.30 | 0.35 | 0.40 |
|---|---|---|---|---|---|---|---|---|
| $\lambda$ covered | 39973 | 39872 | 39704 | 21372 | 8435 | 3819 | 1594 | 986 |

Table 1: ball transfer. For $e\le e_{\max}$ the inequality holds for $\lambda$ up to the value shown.

On the strip $\gamma\in[\frac{99}{100},\frac{199}{200}]$ one has $e\le0.15$, so P1 covers $\lambda\le39704$, while the tail of Section 5 starts at $R_{\rm tail}=180$, that is $\lambda=32400$. The strip is therefore closed for all $\lambda$ with no compact computation.

**P2a, cylinder floor.** $E_\gamma$ lies in the cylinder of radius $a$ and half height $c$, whose Dirichlet spectrum is the sum of the disk and interval spectra. With the two-dimensional ball bound of [FLPS23] for the disk factor, the check runs on 7,987 cells in $(\gamma,x)$ and proves (P) for $x=\gamma^{4/3}\lambda\le12.15$ and every $\gamma\in(0,1]$, with smallest relative margin $0.00142951$.

**P2b, pancake slicing.** For small $\gamma$ we cut $E_\gamma$ by $K$ coaxial cylinders with Neumann conditions on the cuts (this only increases $N$), extend each annulus by zero into an annular cylinder, and count with an elementary Prüfer bound. Table 2 lists the four bands.

| $\gamma$ band | $x$ range | $K$ | cells | min. rel. margin |
|---|---|---|---|---|
| $[0,0.02]$ | $[12.14,65]$ | 8 | 840 | $1.919\times10^{-3}$ |
| $[0.02,0.045]$ | $[12.14,44]$ | 6 | 2478 | $6.131\times10^{-6}$ |
| $[0.045,0.065]$ | $[12.14,24]$ | 4 | 720 | $5.564\times10^{-5}$ |
| $[0.065,0.080]$ | $[12.14,16]$ | 3 | 169 | $2.005\times10^{-4}$ |

Table 2: pancake slicing bands.

For a strip $[\gamma_{\rm lo},\gamma_{\rm hi}]$ with $\gamma_{\rm hi}\le\frac{22913}{25000}$ the floor is $\lambda_{\rm floor}=x_{\max}\gamma_{\rm hi}^{-4/3}$, with $x_{\max}=12.15$ above $\gamma=0.08$ and the band value below. For the strips with $\gamma_{\rm lo}\ge\frac{22913}{25000}$ the ball transfer gives a much higher floor: $\lambda_{\rm floor}$ is the value of Table 1 for the largest eccentricity $e=\sqrt{1-\gamma_{\rm lo}^2}$ of the strip, rounded to the column $e_{\max}$ above it. This is the column `lam_floor` of Table 4.

# High-frequency tail {#sec.hf}

The tail bounds each radial row of (2.3) by its phase integral plus explicit remainders and sums over the torus actions. The phase integral equals $W(\lambda)-\frac{S}{16\pi}\lambda+o(\lambda)$ uniformly on each strip, and the proof shows that the remainders are smaller than a fixed fraction of the boundary term $\frac{S}{16\pi}\lambda$ once $R\ge R_{\rm tail}$. Four ingredients are new compared with the prolate case.

**Matching constant H0.** Near the radial barrier top the equation is compared with $H=-d^2/ds^2+V$, $V=y^4-Gy^2$, $y=\tanh(\sqrt{\varepsilon}s)/\sqrt\varepsilon$. With the phase defect $\psi_n=\Phi_G/\pi-n-\frac12$, where $\Phi_G=2\int\sqrt{(E+Gy^2-y^4)_+}/(1-\varepsilon y^2)\,dy$, a C99 interval program proves
$$\max(|\psi_n|,|1+\psi_n|)\le1.5999996637620236$$
for $G\in[-1.5,41]$, $\varepsilon\in[0,0.0213]$, $\lambda_n\le60$. It uses interval Prüfer enclosures with Sturm comparison $W^-\le V\le W^+$, closed forms for the first two terms of $\Phi_G=2\sum\varepsilon^kJ_k$ with a rigorous tail, and adaptive bisection over 257,806 cells. Consequently the matching pad is $\delta_{\rm match}\le0.099051510059841253$ and the phase constant is $H_2=2(1+2\delta_{\rm match})\le2.3962060402394$. Cells where the level cannot occur are discarded by the bound $V\ge-G^2/4$.

**Well-action floor.** On each bin the action of the outer well is bounded below by $X_{\rm wf}=\max(1.25,\ X_{\rm lb}/2-3)$ instead of the constant $1.25$, which sharpens the negative tail term.

**Parity halving.** Each level of the radial double well splits into exactly one even and one odd eigenfunction, and these two are the pair counted by the parity seam. The sign of $m$ already contributes the factor 2 outside the bin error. The well-slope multiplier is therefore $M=2T_{\rm rad}/T_{\rm ang}$ rather than $4$.

**Pancake seam HF-3.** For $\gamma\le\frac{2}{25}$ the tail is written in the thin variable $x$ and certified on four bands, starting where P2b ends: on $(0,\frac{1}{50}]$ from $x=65$ with worst margin $0.0186$, and on $(\frac{1}{50},\frac{9}{200}]$ from $x=607.13$ in 30 slabs with worst margin $5\times10^{-5}$.

For $\gamma\ge\frac{2}{25}$ the tail is certified on 26 strips with angular split $m_s=80$ and separation $\alpha=1.5$. Any $m_s$ with $a_{\rm lb}R\ge m_s$ is valid, so the choice of split affects only the margin. Table 3 lists the tail starts.

| $\gamma$ strip | $R_{\rm tail}$ | $\gamma$ strip | $R_{\rm tail}$ |
|---|---|---|---|
| $[2/25,1/10]$ | 510 | $[7/10,3/4]$ | 1009 |
| $[1/10,3/25]$ | 543 | $[3/4,4/5]$ | 991 |
| $[3/25,3/20]$ | 634 | $[4/5,17/20]$ | 996 |
| $[3/20,1/5]$ | 793 | $[17/20,9/10]$ | 948 |
| $[1/5,1/4]$ | 848 | $[9/10,22913/25000]$ | 631 |
| $[1/4,3/10]$ | 893 | $[22913/25000,23/25]$ | 528 |
| $[3/10,7/20]$ | 935 | $[23/25,47/50]$ | 600 |
| $[7/20,2/5]$ | 968 | $[47/50,24/25]$ | 543 |
| $[2/5,9/20]$ | 993 | $[24/25,49/50]$ | 488 |
| $[9/20,1/2]$ | 1009 | $[49/50,99/100]$ | 206 |
| $[1/2,11/20]$ | 1018 | $[99/100,199/200]$ | 180 |
| $[11/20,3/5]$ | 1021 | $[199/200,1]$ | 230 |
| $[3/5,13/20]$ | 1016 | | |
| $[13/20,7/10]$ | 1006 | | |

Table 3: tail start $R_{\rm tail}$ on each strip. The tail holds for $\sqrt\lambda\ge R_{\rm tail}$.

The ball-limit ingredients of the tail are certified separately: the $m=0$ ball row up to $X=45$ (242 eigenvalues, smallest gap $0.2337$), a noncircular lower bound $1.082$ for the second correction, and the double-well branches $j=0,1,2$.

# Compact closure {#sec.compact}

Between the floor and the tail on each strip lies a compact region $[\gamma_{\rm lo},\gamma_{\rm hi}]\times[\sqrt{\lambda_{\rm floor}},R_{\rm tail}]$ in the $(\gamma,k)$ plane, $k=\sqrt\lambda$. It is closed by a monotone cell lemma.

```{=latex}
\begin{lemma}[cell lemma]\label{lem:cell}
```

*Let $G\in[g_a,g_b]\subset(0,1]$ and $s=\max\big((G/g_a)^{1/3},(g_b/G)^{2/3}\big)$. Then $E_g\subset sE_G$ for all $g\in[g_a,g_b]$, hence $N(E_g,k)\le N(E_G,sk)$. If $N_{\rm ub}(G,R_1)$ is an upper bound, $N(E_G,R_1)\le N_{\rm ub}(G,R_1)$, and the rectangle $[g_a,g_b]\times[K_0,K_1]$ satisfies*
$$N_{\rm ub}<C\,K_0^3,\qquad K_1^3G\le R_1^3g_a,\qquad K_1^3g_b^2\le R_1^3G^2,$$
*with $C=\frac{2}{9\pi}$, then (P) holds on the rectangle.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-cell
label: PROVED
-->

```{=latex}
\begin{proof}
```

The semi-axes of $E_g$ are $g^{-1/3}$ and $g^{2/3}$; those of $sE_G$ are $sG^{-1/3}$ and $sG^{2/3}$, and the choice of $s$ makes both at least as large. Domain monotonicity and scaling give $N(E_g,k)\le N(E_G,sk)$. The two cube conditions give $sK_1\le R_1$. The counting function $N(E_G,\cdot)$ is nondecreasing, so for $k\in[K_0,K_1]$ we have $sk\le sK_1\le R_1$ and $N(E_g,k)\le N(E_G,sk)\le N(E_G,R_1)\le N_{\rm ub}<CK_0^3\le Ck^3$.

```{=latex}
\end{proof}
```

The upper count $N_{\rm ub}(G,R_1)$ is computed by Sturm bisection for the angular eigenvalues and interval Prüfer integration of (2.2) with the parity starts, on an NVIDIA A100 GPU with `--fmad=false`. For the recheck the constant $C$ is replaced by the rational lower bound $C_{\rm lo}=\frac{2}{9}\big/\frac{78539816339744831}{25000000000000000}$, using $\pi<3.14159265358979324$. The verifier then checks in exact rational arithmetic, for every region: the SHA-256 digest of the certificate file against the recorded digest table; that the $k$ range covers $[\sqrt{\lambda_{\rm floor}},\sqrt{\lambda_{\rm ceil}}]$; that every cell satisfies $g_a\le G\le g_b$ inside the region; the three inequalities of Lemma 1 for every rectangle; and that the rectangles of each elementary $\gamma$ interval cover the whole $k$ range. Table 4 lists the twenty-eight certified regions.

| Region | $\gamma$ | $\lambda_{\rm floor}$ | $R_{\rm tail}$ | margin | rects | cells | SHA-256 (prefix) |
|---|---|---|---|---|---|---|---|
| P1 | $[1/50,9/200]$ | 2748.97 | 334.416 | $4.153\times10^{-2}$ | 1825 | 63 | ce131bbe86e6 |
| P2 | $[9/200,13/200]$ | 918.32 | 223.565 | $4.891\times10^{-2}$ | 796 | 31 | ae78689756fc |
| P3 | $[13/200,2/25]$ | 464.16 | 247.429 | $3.865\times10^{-2}$ | 778 | 21 | b03921206e13 |
| S1 | $[2/25,1/10]$ | 261.76 | 510 | $1.552\times10^{-2}$ | 4907 | 63 | cdb007212d92 |
| S2 | $[1/10,3/25]$ | 205.27 | 543 | $1.284\times10^{-2}$ | 5891 | 63 | 8e59a0f9d4a5 |
| S3 | $[3/25,3/20]$ | 152.45 | 634 | $9.279\times10^{-3}$ | 13313 | 127 | abaa0ef7007f |
| S4 | $[3/20,1/5]$ | 103.88 | 793 | $5.950\times10^{-3}$ | 39333 | 255 | 91a12c9c5d6c |
| S5 | $[1/5,1/4]$ | 77.15 | 848 | $4.835\times10^{-3}$ | 49320 | 255 | 8a52e1912bf7 |
| S6 | $[1/4,3/10]$ | 60.50 | 893 | $4.012\times10^{-3}$ | 58767 | 255 | 178cd9e07be0 |
| S7 | $[3/10,7/20]$ | 49.26 | 935 | $3.391\times10^{-3}$ | 77547 | 255 | 2a47c8d2bb5a |
| S8 | $[7/20,2/5]$ | 41.23 | 968 | $2.923\times10^{-3}$ | 84745 | 255 | 7bedb6fccb2d |
| S9 | $[2/5,9/20]$ | 35.23 | 993 | $2.558\times10^{-3}$ | 105249 | 255 | 5f5b96ea618c |
| S10 | $[9/20,1/2]$ | 30.62 | 1009 | $2.269\times10^{-3}$ | 117290 | 255 | 0f97c8544b27 |
| S11 | $[1/2,11/20]$ | 26.96 | 1018 | $2.037\times10^{-3}$ | 127956 | 255 | 0dca0c8a74b0 |
| S12 | $[11/20,3/5]$ | 24.01 | 1021 | $1.840\times10^{-3}$ | 147804 | 255 | 53e2e1655672 |
| S13 | $[3/5,13/20]$ | 21.58 | 1016 | $1.687\times10^{-3}$ | 166716 | 255 | 9630b93472a2 |
| S14 | $[13/20,7/10]$ | 19.55 | 1006 | $1.552\times10^{-3}$ | 183917 | 255 | fe9278ed81fd |
| S15 | $[7/10,3/4]$ | 17.83 | 1009 | $1.421\times10^{-3}$ | 194046 | 255 | 8d3c311a4d76 |
| S16 | $[3/4,4/5]$ | 16.36 | 991 | $1.335\times10^{-3}$ | 197942 | 255 | d9d20357f302 |
| S17 | $[4/5,17/20]$ | 15.09 | 996 | $1.237\times10^{-3}$ | 222782 | 255 | b6b1b96754ab |
| S18 | $[17/20,9/10]$ | 13.98 | 948 | $1.229\times10^{-3}$ | 218448 | 255 | b219d1d35ec9 |
| S19 | $[9/10,22913/25000]$ | 13.65 | 631 | $1.864\times10^{-3}$ | 28897 | 31 | cd55fa3fe425 |
| S20 | $[22913/25000,23/25]$ | 986.43 | 528 | $2.256\times10^{-3}$ | 4581 | 7 | 046d9fd28fc1 |
| S21 | $[23/25,47/50]$ | 986.43 | 600 | $1.936\times10^{-3}$ | 35194 | 63 | 4f64dc3ea8b9 |
| S22 | $[47/50,24/25]$ | 1594.06 | 543 | $2.127\times10^{-3}$ | 24709 | 31 | ad633f604b1d |
| S23 | $[24/25,49/50]$ | 3819.77 | 488 | $2.393\times10^{-3}$ | 19720 | 31 | 98c28b840293 |
| S24 | $[49/50,99/100]$ | 21372.28 | 206 | $6.094\times10^{-3}$ | 880 | 7 | 62b3cf65cd6b |
| S26 | $[199/200,1]$ | 39872.97 | 230 | $4.518\times10^{-3}$ | 276 | 7 | 6a84c27b798c |

Table 4: compact closure. The margin is the exact rational $1-N_{\rm ub}/(C_{\rm lo}R_1^3)$ at the tightest evaluation recorded in each certificate, which is at most the smallest value over the final rectangles. The independent verifier recomputes that smallest value: it agrees in twenty-five regions and is slightly higher in three, $2.039\times10^{-3}$ for S11, $1.422\times10^{-3}$ for S15 and $1.338\times10^{-3}$ for S16. The smallest margin overall is $1.229261\times10^{-3}$, at S18, where both measures agree. The digest column gives the prefix of the content digest stored in each certificate; the full file digests are in the digest table `results/sha256_a100_certs.json` and in the Lean table. In total 2,133,629 rectangles are certified.

The pancake regions P1 to P3 start from the HF-3 seam, so their $R_{\rm tail}$ is not an integer. Strip S25, $[\frac{99}{100},\frac{199}{200}]$, needs no compact computation (Section 4).

\begin{figure}[H]
\centering
\includegraphics[width=0.92\linewidth]{figures/fig2_margins.pdf}
\caption{Left: the smallest rational margin of each certified compact region (log scale). Right: the tail start $R_{\rm tail}$ on every strip.}
\end{figure}

Figure 2 has two panels. The left panel is a bar chart of the smallest margin in each of the twenty-eight certified regions, on a logarithmic scale: the three pancake regions sit near $4\times10^{-2}$, the margins then fall steadily from $1.6\times10^{-2}$ at S1 to their minimum $1.23\times10^{-3}$ at S18, and rise again to between $1.9\times10^{-3}$ and $6.1\times10^{-3}$ on the strips next to the ball. The right panel plots $R_{\rm tail}$ against $\gamma$: it rises from about 500 near $\gamma=0.1$ to a plateau near 1000 between $\gamma=0.45$ and $0.8$, then drops toward 200 near the ball. Every strip has a filled dot: its compact region is certified, or, for S25, needs no compact computation.

**Seam check.** An independent script reads every pillar certificate and checks, on 31 rational breakpoints in $\gamma$, that the floor of each strip meets the lower edge of its compact region and that the compact region reaches $R_{\rm tail}$. For all twenty-eight certified regions it confirms $k_{\rm lo}\le\sqrt{\lambda_{\rm floor}}$ and $R_{\rm tail}\le k_{\rm hi}$, and it reports no uncovered region: its output, `results/polya_3d_oblate_seam_coverage.json`, records `complete_proof: true`. The 31 breakpoints are the endpoints of the thirty strips. On each strip the floor and $R_{\rm tail}$ are single numbers, the floor evaluated at the worst end of the strip, and each compact region is a full rectangle over the whole strip, so checking the breakpoints checks every $\gamma$.

# Lean 4 assembly {#sec.lean}

The development in `lean/` is standalone Lean 4 (v4.36.0) with no external library. It has 1,207 lines in eight files: an abstract ordered field with an exact rational model, the Weyl counting lemmas, the pillar tables, the certificate table, the drop-in check for the last eleven strips, the seam cover and the master assembly. It contains no `sorry`, no `native_decide` and no custom axiom; `#print axioms` lists at most `propext`, `Quot.sound` and `Classical.choice`.

```text
OrderedField.lean      ordered field, ExactRat model
WeylCounting.lean      cube monotonicity, rect_closes,
                       cell_lemma, chain_cover
PillarTransfer.lean    ball table, S25, tail radii, HF-3
StripTable.lean        28 certified regions (decide)
Strips15to26.lean      11 seam pins, drop-in check
SeamCover.lean         31 breakpoints, chain, ownership
MasterAssembly.lean    polya_3d_oblate_master_assembly
Polya3DOblate.lean     root module, imports all seven
```

The certificate table stores, for each of the twenty-eight regions, the rational endpoints, the rational margin, both SHA-256 digests, the counts, and the $k$ range scaled by $10^9$. The kernel checks by `decide` that every margin exceeds $10^{-3}$, that each $k$ range contains the seam interval, that the digests are 64 hexadecimal characters, and that the rectangle counts sum to 2,133,629. The theorem `strips_15_26_drop_in_ok` checks that the last eleven rows agree with seam pins fixed before those runs: the same interval, the same seam floor, and a certified range from at or below the floor up to the tail start. The main statement, over any ordered field $R$, reads:

```text
theorem polya_3d_oblate_master_assembly
    (Cs : Polya3DOblateCertificates R) (g k : R)
    (hg0 : 0 < g) (hg1 : g <= 1) (hk : 0 <= k) :
    Cs.N g k <= Cs.C * cube k
```

The structure `Polya3DOblateCertificates` has one field per pillar: `cert_thin` for the thin pancake band, `cert_low` for the floor, `cert_tail` for the tail, `cert_a100` for the twenty-eight compact regions, and `cert_s25` for the ball strip. The proof is the case split: thin or bulk, then the ordered chain of breakpoints locates the strip, then the floor, the tail or the compact certificate closes the point. A consistency witness shows that the hypotheses are jointly satisfiable over $\mathbb{Q}$; it is not a numerical certificate.

The Lean development does not formalize separation of variables or eigenvalue counting. It proves that the five pillars, as stated, cover the whole quarter plane with no gap, and it binds the compact table to the certificate files through their digests. That each hypothesis holds for the true counting function is the content of Sections 4 to 6, of the interval programs, and of the exact rational verifier of Section 8.

The project builds with `lake build` in about one minute, and `leanchecker --fresh` rechecks every declaration in 255 seconds (measured on the build host on 2026-12-15); both exit with status 0.

# Closure run and manifest {#sec.closure}

The twenty-eight compact regions were run on one NVIDIA A100 GPU, compiled with `nvcc -O3 --fmad=false -arch=sm_80` and host flags `-frounding-math -fno-fast-math -ffp-contract=off`, so that no fused multiply-add can change a rounding. The run took 210,066 seconds of wall time; twelve chunks that hit their time limit were rerun in full, not resumed. On 112 test points, four in each region, the GPU kernel and a C99 build of the same code at `-O0` and at `-O2` return identical results (`results/c99_gpu_parity.json`).

Every certificate was then rechecked on a CPU by `code/verify_compact_cert.c`, built with `cc -std=c99 -O2 -ffp-contract=off -frounding-math`. The verifier computes the SHA-256 digest of each file, compares it with `results/sha256_a100_certs.json`, and rechecks every rectangle in exact rational arithmetic; all twenty-eight files pass. The decimal fields $\lambda_{\rm floor}$, $\lambda_{\rm ceil}$, the cell centre $G$ and the radius $R_1$ are read as binary doubles and then converted exactly to rationals; $G$ and $R_1$ are free choices, so the certificate proves the statement for the exact binary values, and the smallest gap between a decimal $\lambda$ and the squared endpoint it is compared with is $2.7\times10^{-5}$, far above the conversion error of at most $10^{-15}$. The smallest margin is $1.229261\times10^{-3}$, in strip S18. Table 4 prints the first twelve characters of the digest of the certificate content, which is also stored in the Lean table as `contentSha`; the digest of the whole file is `fileSha` and is listed in the manifest. The Lean table carries the same twenty-eight `fileSha` values as the manifest, and the SHA-256 digest of the manifest file itself is

```
748290976a95305f9d6f4e01341f62f7f53c961285420a0f5554bbc990eed003
```

# Reproducibility {#sec.repro}

The repository contains all twenty-eight compact certificates and the pillar certificates, the programs that produced them, a C99 verifier for the compact certificates, and the Lean project. The commands below reproduce the checks.

```text
cc -std=c99 -O2 -ffp-contract=off -frounding-math \
   -o verify code/verify_compact_cert.c -lm
for f in results/a100_cert_*.json; do
  ./verify "$f"; done
python3 code/polya_3d_oblate_seam_verify.py results
cd lean && lake build
lake env leanchecker --fresh Polya3DOblate
```

The Lean build and the PDF build were run on a build host; the compact closure was run on an NVIDIA A100 GPU and rechecked on a CPU. Each certificate records its compile line, its timing and its digest.

# Prior work {#sec.prior}

Pólya proved (P) for tiling domains in the plane [Pol61]. Filonov, Levitin, Polterovich and Sher proved it for balls in all dimensions and for some sectors [FLPS23] and for planar annuli [FLPS26a], and their zero bounds for Bessel cross products are the engine of the ball transfer here. The companion paper [Per26] proves (P) for all three-dimensional prolate spheroids with the same five-pillar architecture and a Lean 4 assembly; the present paper adapts it to the oblate family, where the radial double well, the angular two-well count and the uniform pancake limit are new. The special functions follow [AVV97], [Olv74] and [Wat44], and the interval and Lean method follow [dMU21]. Recent preprints on Pólya-type inequalities for related families include [Bau26a], [Bau26b], [DS26a], [DS26b], [DZ26], [FLPS26b], [Li26a], [Li26b], [Li26c], [LZ26] and [TW26].

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/polya-3d-oblate-spheroids (DOI: 10.5281/zenodo.25262622). The repository contains:

- `code/`: the C99 pillar programs, the matching-constant program, the high-frequency interval certificate, the GPU kernel, the seam verifier, the C99 compact verifier and the figure script.
- `results/`: the pillar certificates, the twenty-eight compact certificates with the digest table `sha256_a100_certs.json`.
- `lean/`: the Lean 4 project.
- `intro/`: a short introduction for a general reader.

# Acknowledgements {#sec.acknowledgements .unnumbered}

We are grateful to Nikolay Filonov, Michael Levitin, Iosif Polterovich and David Sher, whose ball theorem and Bessel bounds [FLPS23] are used throughout.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic), Gemini (Google), and the open-weight models gpt-oss-120b (OpenAI) and Qwen3-Coder-Next (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.references .unnumbered}

\setlength{\parskip}{0.5\baselineskip}

[AVV97] G. D. Anderson, M. K. Vamanamurthy, M. Vuorinen, "Conformal Invariants, Inequalities, and Quasiconformal Maps", Wiley, New York, 1997.

[Bau26a] M. Baur, "Exact eigenvalue counts for the disk", arXiv:2611.38739 (2026).

[Bau26b] M. Baur, "Exact Weyl formula for rectifiable Jordan domains", arXiv:2612.01944 (2026).

[DS26a] G. Dai, Y. Sun, "Pólya's conjecture for Neumann eigenvalues of annuli", arXiv:2610.05146 (2026).

[DS26b] G. Dai, Y. Sun, "Quantitative Pólya inequalities for annular sectors", arXiv:2610.19461 (2026).

[DZ26] G. Dai, L. Zhao, "Pólya's conjecture for hyperbolic balls and Berezin-Li-Yau type inequalities", arXiv:2611.13910 (2026).

[dMU21] L. de Moura, S. Ullrich, "The Lean 4 theorem prover and programming language", in: Automated Deduction, CADE 28, Lecture Notes in Computer Science 12699, Springer, 2021, 625-635. https://doi.org/10.1007/978-3-030-79876-5_37

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169; arXiv:2203.07696. https://doi.org/10.1007/s00222-023-01198-1

[FLPS26a] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Dirichlet eigenvalues of annuli", J. London Math. Soc. 113 (2026), e70425; arXiv:2505.21737. https://doi.org/10.1112/jlms.70425

[FLPS26b] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for higher-dimensional Neumann balls", arXiv:2607.29305 (2026).

[Li26a] Y. Li, "Pólya's conjecture for Dirichlet eigenvalues of spherical shells and Aharonov-Bohm annuli", arXiv:2610.27707 (2026).

[Li26b] Y. Li, "Pólya's conjecture for Neumann eigenvalues of spherical shells", arXiv:2610.31464 (2026).

[Li26c] Y. Li, "Pólya's Conjecture for the Neumann Eigenvalues on Euclidean Balls", arXiv:2607.25958 (2026).

[LZ26] K. Liu, L. Zhang, "Pólya inequalities on thin planar networks", arXiv:2611.19186 (2026).

[Olv74] F. W. J. Olver, "Asymptotics and Special Functions", Academic Press, New York, 1974.

[Per26] M. Perreault, "Pólya's Conjecture for the Dirichlet Laplacian on Three-Dimensional Prolate Spheroids", 2026. https://github.com/mik-tf/polya-3d-prolate-spheroids, https://doi.org/10.5281/zenodo.25026359

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[Pol61] G. Pólya, "On the eigenvalues of vibrating membranes", Proc. London Math. Soc. (3) 11 (1961), 419-433. https://doi.org/10.1112/plms/s3-11.1.419

[TW26] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026).

[Wat44] G. N. Watson, "A Treatise on the Theory of Bessel Functions", 2nd ed., Cambridge University Press, Cambridge, 1944.

\newpage

# Version history {#sec.history .unnumbered}

**Version 1.0.2 (16 December 2026).** The repository link is added to the citation file, and the version line now gives the concept DOI. No theorem, constant or threshold changed.

**Version 1.0.1 (16 December 2026).** Concept DOI stamped.

**Version 1.0 (15 December 2026).** First public version.
