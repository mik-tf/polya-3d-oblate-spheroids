---
title: "Pólya's Conjecture for Three-Dimensional Oblate Spheroids: Lifted Prüfer Bounds, Carlson Elliptic Certification and a Lean 4 Assembly"
description: "An unconditional computer-assisted proof of Pólya's Dirichlet eigenvalue inequality for every three-dimensional oblate spheroid and every spectral parameter, with zero-libm directed-rounding C99 lifted-Prüfer and Carlson elliptic certificates and a standalone Lean 4 assembly."
author: "Michaël Perreault"
date: "2026-12-19"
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
header_title: "Pólya's conjecture on 3D oblate spheroids"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Pólya conjectured in 1954 that the Dirichlet Laplacian eigenvalue counting function of every bounded Euclidean domain never exceeds the leading Weyl term. We prove this inequality unconditionally for every three-dimensional oblate spheroid $E_\gamma = \{(x_1^2 + x_2^2)/a^2 + x_3^2/c^2 < 1\}$ ($a = \gamma^{-1/3}$, $c = \gamma^{2/3}$, $\gamma \in (0, 1]$, $|E_\gamma| = 4\pi/3$) and every $k = \sqrt{\lambda} \ge 0$: $N_D(E_\gamma, k^2) \le W_3(k) = \frac{2}{9\pi} k^3$. We prove that ignoring radial double-well barrier tunnelling gives an upper bound on $N_D$, derive the exact $S^2$ Fourier-Helmholtz lifted phase identity $I(t_n) = n + 2 e(t_n)$ for all $m \ge 0$, establish exact 3D Weyl cancellation with trapezoidal $m$-sum bound $\frac{c}{16 k}(1 + \ln(4 a k))$, and prove the double-well parity-halving multiplier $M = 2 T_{\mathrm{rad}}/T_{\mathrm{ang}}$. Opposite-parity Raabe pairing, self-certified Airy phase tables, and Vaaler majorants certify an all-$k$ lifted-Prüfer tail across 22 bands on $[0.0200, 0.9900]$ ($R_{\mathrm{tail}} \le 740$). An 875-strip zero-`libm` Carlson elliptic-integral bridge (396,883 steps, slack floor $+0.00740$, 7.2 minutes at `-O2` on a four-core CPU, zero GPU compute) and 18 low-frequency strips close the interior, meeting pancake slicing and thin tail on $(0, 0.0200]$ and upgraded ball transfer ($\mu_{\mathrm{top}} = 80{,}000$) plus near-ball tails on $[0.9900, 1]$. All seven C99 certifiers have zero `libm` transcendentals, zero FMA instructions, and byte-identical `-O0 == -O2` outputs, verified alongside a 36-point exact-spectrum check (317,249 eigenvalues, zero violations) and a standalone Lean 4 assembly (42 axiom-checked theorems). Version 2.0 corrects two statements of version 1.0.2 and replaces the GPU compact closure and interior Python tail with zero-libm directed-rounding C99 lifted-Prüfer and Carlson elliptic-integral certificates; see the Version history.

**Keywords.** Pólya's conjecture; Dirichlet Laplacian; eigenvalue counting function; three-dimensional oblate spheroid; lifted Prüfer phase; Carlson symmetric elliptic integrals; Vaaler majorant; interval arithmetic; Lean 4.

*Version 2.0, 2026-12-19. Concept DOI: https://doi.org/10.5281/zenodo.25262622. This work is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

# Introduction {#sec.intro}

Let $\Omega \subset \mathbb{R}^d$ be a bounded open domain and let $0 < \lambda_1 \le \lambda_2 \le \cdots$ be the eigenvalues of the Dirichlet Laplacian $-\Delta$ on $\Omega$, counted with multiplicity. The counting function is $N_D(\Omega, \lambda) = \#\{j : \lambda_j \le \lambda\}$. Weyl's asymptotic law [Wey11] gives $N_D(\Omega, \lambda) \sim W_d(\Omega, \lambda)$ as $\lambda \to \infty$, where
$$W_d(\Omega, \lambda) = \frac{\omega_d \, |\Omega|}{(2\pi)^d} \, \lambda^{d/2},$$
and $\omega_d = \pi^{d/2}/\Gamma(d/2 + 1)$ is the volume of the unit ball $B^d \subset \mathbb{R}^d$. Pólya [Pol54] conjectured that the leading Weyl term is a universal upper bound at every energy:
$$N_D(\Omega, \lambda) \le W_d(\Omega, \lambda) \qquad \text{for all } \lambda \ge 0. \tag{P}$$
Pólya proved (P) for plane-tiling domains [Pol61]. Filonov, Levitin, Polterovich and Sher settled Euclidean balls in every dimension [FLPS23] and planar annuli [FLPS26a], while Tang and Wang proved a strict inequality for all bounded simply connected planar domains [TW26]. Companion works establish (P) for three-dimensional prolate spheroids [Per26a] and four-dimensional prolate spheroids [Per26b].

In dimension $d = 3$, normalize every oblate spheroid of revolution to the volume of the unit three-ball, $|\Omega| = \omega_3 = 4\pi/3$. Writing $k = \sqrt{\lambda} \ge 0$, the Weyl ceiling takes the form
$$W_3(k) = \frac{2}{9\pi} \, \lambda^{3/2} = \frac{2}{9\pi} \, k^3.$$
For each aspect ratio $\gamma = c/a \in (0, 1]$, define the volume-normalized three-dimensional oblate spheroid
$$E_\gamma = \Big\{(x_1, x_2, x_3) \in \mathbb{R}^3 : \frac{x_1^2 + x_2^2}{a^2} + \frac{x_3^2}{c^2} < 1\Big\}, \qquad a = \gamma^{-1/3}, \quad c = \gamma^{2/3},$$
so that $a^2 c = 1$, $|E_\gamma| = 4\pi/3$, and eccentricity $e = \sqrt{1 - \gamma^2}$. Every three-dimensional oblate spheroid is similar to a unique $E_\gamma$, and (P) is scale-invariant. At $\gamma = 1$, $E_1 = B^3$ is the unit ball; as $\gamma \to 0^+$, $E_\gamma$ flattens into a thin pancake of equatorial radius $\gamma^{-1/3}$ and half-thickness $\gamma^{2/3}$. We write $x = \gamma^{4/3}\lambda = c^2 k^2$ for the energy scaled to the thin direction.

```{=latex}
\renewcommand{\thetheorem}{A}
\begin{theorem}[boundary pillars and all-$k$ lifted-Prüfer tail]\label{thm:A}
```

*(i) For every $\gamma \in (0, 1/50] \cup [99/100, 1]$ and every $k \ge 0$, $N_D(E_\gamma, k^2) \le \frac{2}{9\pi} k^3$.*
*(ii) For every $\gamma \in [1/50, 99/100]$ and every $k \ge R_{\mathrm{tail}}(\gamma)$, $N_D(E_\gamma, k^2) \le \frac{2}{9\pi} k^3$, where $R_{\mathrm{tail}}$ is the 22-band step function of Table 1; in particular, the inequality holds unconditionally for every $k \ge 740$.*
*(iii) For every $\gamma \in (0, 1]$ and every $k \ge 0$ with $\gamma^{4/3} k^2 \le 12.15$, $N_D(E_\gamma, k^2) \le \frac{2}{9\pi} k^3$.*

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

Part (iii) is the enclosing-cylinder floor P2a of Section 6. Part (ii) is Theorem B (Section 4), certified across 22 contiguous bands covering $[1/50, 99/100]$ with peak threshold $R_{\mathrm{tail}} = 740$ by the standalone zero-`libm` C99 lifted-Prüfer tail certifier. For part (i), on $(0, 1/50]$ the cylinder floor P2a ($x \le 12.15$) and coaxial Neumann pancake slicing P2b ($x \in [12.14, 65]$) meet the uniform thin-pancake asymptotic tail HF-3 ($x \ge 65$, Section 6); on $[99/100, 1)$ the upgraded zero-`libm` ball transfer P1 ($\mu_{\mathrm{top}} = 80{,}000$) certifies $k \le 268.34$ on $[99/100, 199/200]$ and $k \le 282.41$ on $[199/200, 1)$, strictly overlapping the near-ball asymptotic tails starting at $R_{\mathrm{tail}} = 180$ and $R_{\mathrm{tail}} = 230$ respectively; and $\gamma = 1$ holds by [FLPS23]. None of these parts uses the interior bridge.

```{=latex}
\end{proof}
```

```{=latex}
\renewcommand{\thetheorem}{M}
\begin{theorem}[main theorem]\label{thm:main}
```

*For every $\gamma \in (0, 1]$ and every $k \ge 0$,*
$$N_D(E_\gamma, k^2) \le \frac{2}{9\pi} \, k^3.$$
*Equivalently, every three-dimensional oblate spheroid satisfies Pólya's Dirichlet inequality (P).*

```{=latex}
\end{theorem}
\renewcommand{\thetheorem}{\arabic{theorem}}
\setcounter{theorem}{0}
```

<!-- statement
id: thm-main
label: PROVED
-->

```{=latex}
\begin{proof}
```

We partition $(0, 1] \times [0, \infty)$ into five certified regime families: the thin-pancake pillar $(0, 1/50]$ (Theorem A(i)), the low-frequency floors consisting of pancake slicing on $[1/50, 2/25]$, 18 zero-`libm` low-frequency strips closing $[2/25, 23/25] \times (0, 20]$ down to $N_{\mathrm{ub}} = 0$, and ball transfer on $[23/25, 99/100]$ (Sections 5 and 6), the 875-strip zero-`libm` Carlson lifted-Prüfer bridge closing $[1/50, 99/100]$ from each floor up to $R_{\mathrm{tail}}(\gamma)$ (Section 5), the 22-band all-$k$ lifted-Prüfer tail on $[1/50, 99/100]$ (Theorem A(ii) and Theorem B), and the near-ball pillar $[99/100, 1]$ (Theorem A(i)). The independent seam verifier (`code/verify_all_seams.py`) and the standalone Lean 4 assembly (`polya_3d_oblate_master_assembly`, Section 7) verify that every $\gamma$ and $k$ seam meets with zero gaps.

```{=latex}
\end{proof}
```

**From GPU brute force to zero-`libm` CPU certification.** Version 1.0 of this paper closed the compact interior by evaluating 2,133,629 rectangles on an NVIDIA A100 GPU over 58.3 wall hours up to $R_{\mathrm{tail}} = 1021$, relying on GPU interval Prüfer and Sturm arithmetic for $N_{\mathrm{ub}}$. Version 2.0 replaces that entire interior computation and the interior Python tail with a three-dimensional lifted-Prüfer phase reduction, inspired by Wu and Peng [WP26], paired with pointwise algebraic $u$-monotonicity and monotonicity-bounded Carlson symmetric elliptic integrals [Car95]. This lowers the peak interior tail threshold from $1021$ to $740$ and closes the entire 875-strip interior bridge in 7.2 minutes at `-O2` (19.0 minutes at `-O0`) on a four-core CPU, with zero `libm` transcendental calls, zero FMA instructions, byte-identical `-O0 == -O2` outputs, and zero GPU compute.

Figure 1 maps the complete zero-gap cover of the $(\gamma, k)$ quarter plane, with panel (b) expanding the near-ball region $0.92 \le \gamma \le 1$.

\begin{figure}[H]
\centering
\includegraphics[width=0.96\linewidth]{figures/fig1_region_map.pdf}
\caption{Complete zero-gap cover of the $(\gamma, k)$ plane for three-dimensional oblate spheroids. Panel (a): global cover on $(0, 1] \times (0, \infty)$; the red dashed line at $\gamma = 0.92$ marks the near-ball region enlarged in panel (b). Gray: enclosing-cylinder and pancake-slicing floor. Teal: 18 zero-\texttt{libm} low-frequency strips closing $[0.08, 0.92] \times (0, 20]$. Green: 875 Carlson lifted-Prüfer bridge strips covering $[0.02, 0.99]$ up to $R_{\mathrm{tail}}(\gamma)$. Blue: 22 unconditional lifted-Prüfer all-$k$ tail bands together with the thin-pancake and near-ball asymptotic tails. Orange: zero-\texttt{libm} ball transfer.}
\end{figure}

In panel (a) of Figure 1, on the far left ($\gamma \le 0.02$), the gray pancake floor and slicing meet the blue thin-pancake tail HF-3 directly at $x = 65$. Across $[0.02, 0.08]$, 16 green Carlson bridge strips march from the blue lifted-Prüfer tail straight down to the gray pancake-slicing floor. Across the main interior $[0.08, 0.92]$, 18 teal low-frequency strips close $(0, 20]$ down to zero eigenvalues, and 831 green Carlson bridge strips (separated by dotted band guides at $k = 200$ and $k = 450$) step up to the navy 22-band tail curve, which peaks at $R_{\mathrm{tail}} = 740$ on $[0.40, 0.50]$. Panel (b) zooms into $0.92 \le \gamma \le 1$: on $[0.92, 0.99]$, the orange ball-transfer stairs rise from $k = 31.4$ to $k = 146.2$ and meet 28 green Carlson bridge strips stepping up to $R_{\mathrm{tail}} \in [450, 500]$; above $\gamma = 0.99$, the two orange ball-transfer bars ($k \le 268.3$ and $k \le 282.4$) strictly overlap the blue near-ball tails ($R_{\mathrm{tail}} = 180$ and $230$) all the way to the unit ball $\gamma = 1$.

# Separation of variables, barrier monotonicity, and the 3D lifted Prüfer theorem {#sec.lifted}

Set $f = \sqrt{a^2 - c^2} = e a > 0$, $s_0 = c/f = \gamma/\sqrt{1-\gamma^2}$, and $W_0 = a^2/f^2 = 1 + s_0^2 = (1 - \gamma^2)^{-1}$. Scaling space by $k = \sqrt{\lambda}$ gives semi-axes $A = a k$, $B = c k$, focal radius $F = f k$, and $D(r) = r^2 + F^2$. Introduce three-dimensional oblate spheroidal coordinates on $E_\gamma$ by $(x_1, x_2) = \sqrt{r^2 + F^2}\sin v\,(\cos\varphi, \sin\varphi)$ and $x_3 = r \cos v$, with $r = F s \in [0, B]$, $s \in [0, s_0]$, $\eta = \cos v \in [-1, 1]$, and $c_2 = F^2 = f^2\lambda$.

## Separated ODEs, parity seam, and barrier-ignoring upper bound {#sec.sep}

Decomposing $L^2(S^1)$ into azimuthal harmonics $e^{\pm i m \varphi}$ ($m \in \mathbb{Z}_{\ge 0}$, multiplicity $\mu_0 = 1$ and $\mu_m = 2$ for $m \ge 1$) and writing $u(r, v, \varphi) = R(r) S(v) e^{\pm i m \varphi}$ separates $-\Delta u = u$ (in rescaled coordinates) into the angular and radial equations
$$-\frac{1}{\sin v}\big(\sin v \, S'\big)' + \Big(\frac{m^2}{\sin^2 v} - F^2 \cos^2 v\Big) S = t \, S, \tag{2.1}$$
$$\big(D(r) R'(r)\big)' + \frac{Q(r)}{D(r)} R(r) = 0, \qquad Q(r) = (r^2 - t) D(r) + m^2 F^2, \qquad R(B) = 0, \tag{2.2}$$
or equivalently in dimensionless variable $s = r/F \in [0, s_0]$ with $\Lambda = t$,
$$\big((1 + s^2) R'(s)\big)' + q(s) R(s) = 0, \qquad q(s) = c_2 s^2 + \frac{m^2}{1 + s^2} - \Lambda, \qquad R(s_0) = 0. \tag{2.2'}$$
The surface $r = 0$ is the interior focal disk $\{x_3 = 0,\ x_1^2 + x_2^2 \le F^2\}$. Because $(r, v) \mapsto (-r, \pi - v)$ is the identity on $\mathbb{R}^3$, smoothness across the focal disk forces the parity seam $(R(0), R'(0)) = (1, 0)$ when the angular eigenfunction $S_n$ is even ($n$ even, corresponding to $\ell - m$ even) and $(R(0), R'(0)) = (0, 1)$ when $S_n$ is odd ($n$ odd). For each fixed $m \ge 0$, every angular eigenvalue $t = t_n$ strictly exceeds the potential minimum $t_* = m^2 - (F - m)_+^2$ on $(0, \pi)$. By Hellmann-Feynman differentiation, $dt_n/d(F^2) = -\langle \cos^2 v \rangle_{n} \in (-1, 0)$, so $\partial q/\partial c_2 = s^2 + \langle \cos^2 v \rangle_n > 0$; radial zeros move strictly inward as $k$ increases, giving
$$N_D(E_\gamma, k^2) = \sum_{m \ge 0} \mu_m \sum_{n \ge 0} C_D(m, n; k), \qquad \mu_0 = 1,\quad \mu_m = 2 \ (m \ge 1), \tag{2.3}$$
where $C_D(m, n; k)$ is the number of zeros of $R$ on $(0, B]$ (inclusive of the endpoint $r = B$, which counts eigenvalues $\lambda_j \le k^2$ and equals the right limit $\lim_{\tilde k \to k^+} C_D^{\mathrm{open}}(m, n; \tilde k)$ since radial zeros move strictly inward as $k$ increases; by right-continuity of $W_3(k)$ and monotonicity, any upper bound at $\tilde k > k$ passes to $C_D$).

When $c_2 \le m^2$ ($F \le m$), the angular potential minimum is $t_* = m^2$, so every angular eigenvalue satisfies $t_n > m^2$ and $q(0) = m^2 - t_n < 0$: there is a single classically forbidden inner barrier $[0, s_*)$ followed by an outer allowed zone. When $F > m$ ($c_2 > m^2$), we have $q'(s) = 2s(c_2 - m^2/(1 + s^2)^2) > 0$ on $(0, s_0]$, so modes with $t_* < \Lambda < m^2$ remain positive throughout while $\Lambda \ge m^2$ again has an inner forbidden barrier $[0, s_*)$. In all cases (and for any more general radial potential exhibiting a barrier $q \le 0$), Lemma 1 proves explicitly why replacing any negative potential by $q_+ = \max(q, 0)$ yields a rigorous upper bound on $N_D$.

```{=latex}
\begin{lemma}[barrier-ignoring radial phase upper bound]\label{lem:barrier}
```

*Let $p(s) = 1 + s^2 > 0$ on $[0, s_0]$, let $q(s)$ be continuous on $[0, s_0]$, and let $\tilde{q}(s) \ge q(s)$ be any piecewise continuous upper majorant (in particular $\tilde{q}(s) = q_+(s) = \max(q(s), 0)$, which replaces every classically forbidden barrier $q < 0$ by zero potential). Let $\theta(s)$ and $\tilde{\theta}(s)$ be the continuous Prüfer angles of $(p R')' + q R = 0$ and $(p \tilde{R}')' + \tilde{q} \tilde{R} = 0$ defined by $\tan \theta = R / (p R')$ with the same parity start $\theta(0) = \tilde{\theta}(0) \in \{0, \pi/2\}$. Then:*
*(i) $\theta(s) \le \tilde{\theta}(s)$ for all $s \in [0, s_0]$, so the number of zeros of $R$ on $(0, s_0)$ satisfies $C_D \le \lfloor \tilde{\theta}(s_0)/\pi \rfloor$.*
*(ii) Across any maximal forbidden barrier $[s_a, s_b] \subset [0, s_0]$ where $q(s) \le 0$, the exact angle $\theta$ cannot cross an integer multiple of $\pi$ more than once, and replacing $q$ by any nonnegative majorant on $[s_a, s_b]$ never decreases the zero count.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-barrier
label: PROVED
-->

```{=latex}
\begin{proof}
```

The Prüfer angle $\theta(s)$ solves the first-order initial-value problem
$$\theta'(s) = \frac{\cos^2 \theta(s)}{p(s)} + q(s) \sin^2 \theta(s), \qquad \theta(0) = \theta_0 \in \{0, \pi/2\}.$$
Set $w(s) = \tilde{\theta}(s) - \theta(s)$, so $w(0) = 0$. Subtracting the two differential equations gives
$$w'(s) = (\tilde{q}(s) - q(s)) \sin^2 \tilde{\theta}(s) + \Big(q(s) - \frac{1}{p(s)}\Big)\big(\sin^2 \tilde{\theta}(s) - \sin^2 \theta(s)\big).$$
Since $\sin^2 \tilde{\theta} - \sin^2 \theta = \sin(\tilde{\theta} + \theta)\sin w = g(s) w(s)$ for a bounded function $g(s) = (q(s) - 1/p(s))\sin(\tilde{\theta}+\theta)(\sin w / w)$, the integrating-factor identity yields
$$\frac{d}{ds}\Big(w(s) \exp\Big(-\int_0^s g(u)\,du\Big)\Big) = \big(\tilde{q}(s) - q(s)\big)\sin^2 \tilde{\theta}(s) \exp\Big(-\int_0^s g(u)\,du\Big) \ge 0.$$
Integrating from $0$ to $s \in [0, s_0]$ gives $w(s) \ge 0$, i.e. $\theta(s) \le \tilde{\theta}(s)$. Because $\theta'(s) = 1/p(s) > 0$ whenever $\theta(s) \in \pi \mathbb{Z}$, $\theta$ crosses each integer multiple of $\pi$ strictly upward, so the number of zeros of $R$ on $(0, s_0)$ equals $\lfloor \theta(s_0)/\pi \rfloor \le \lfloor \tilde{\theta}(s_0)/\pi \rfloor$ (with the endpoint $s_0$ included if $\theta(s_0) \in \pi\mathbb{Z}$), proving (i). On any barrier interval $[s_a, s_b]$ where $q(s) \le 0$, we have $\theta'(s) \le 1/p(s)$ everywhere and $\theta'(s) = q(s) \le 0$ whenever $\theta(s) \in (\mathbb{Z} + 1/2)\pi$. Thus $\theta$ cannot cross any half-integer multiple of $\pi$ upward while $q \le 0$, so $\theta$ stays trapped below the next half-integer multiple of $\pi$ and can cross at most one integer multiple of $\pi$ across $[s_a, s_b]$. Part (i) shows that removing the negative potential on $[s_a, s_b]$ only increases $\theta(s_0)$ and therefore preserves an upper bound on $N_D$.

```{=latex}
\end{proof}
```

## Three-dimensional $S^2$ lifted phase identity and row bounds {#sec.lift}

Define the angular and radial action integrals
$$I(t) = \frac{1}{\pi} \int_0^\pi \Big(t + F^2 \cos^2 v - \frac{m^2}{\sin^2 v}\Big)_+^{1/2} dv, \qquad Y(t) = \frac{1}{\pi} \int_0^B \frac{\sqrt{Q(r)_+}}{D(r)} \, dr,$$
and write $s_{\mathrm{join}} = I(m^2)$ for the separatrix value separating the left branch ($t_* < t < m^2$) from the right branch ($t \ge m^2$). Since $I$ is strictly increasing on $[t_*, \infty)$, write $t^*(x)$ for its inverse and $Y(x) = Y(t^*(x))$ for $Y$ as a function of $x = I(t)$.

On the right branch ($t \ge m^2$), the radial polynomial satisfies $Q(0) = (m^2 - t) F^2 \le 0$ and $Q(-F^2) = m^2 F^2 \ge 0$, factoring uniquely as $Q(r) = (r^2 - r_0^2)(r^2 + d)$ with $r_0 \ge 0$ and $0 < d \le F^2$ (attaining $d = F^2$ when $m = 0$). Define the Airy parameter $\varepsilon(t) = ((r_0^2 + F^2)^2 / (2 r_0^4 (r_0^2 + d)))^{1/3} = k^{-2/3} \tilde{\varepsilon}(\tau; u, \gamma)$ (where $u = m/k$ and $\tau = t/k^2$), and let $e_{\mathrm{up}}(\varepsilon) \in (0, 1/2]$ be the startup self-certified 30-entry monotone upper bound on the right-branch asymptotic phase defect constructed in the proof of Theorem 1 below. On the left branch ($t_* < t < m^2$), $Q(r) > 0$ on $[0, \infty)$ factors as $Q(r) = (r^2 + q_1)(r^2 + q_2)$ with $0 < q_1 \le q_2 \le F^2$ (with $q_1 = -t$, $q_2 = F^2$ when $m = 0$), $K = (m^2 - t)/F = q_1 q_2 / F^3$, $\nu_q = \sqrt{q_2}/F \le 1$, and $\rho_q = q_1/q_2$.

In the oscillatory zone $Q(r) > 0$, introduce the Liouville-Green arc length $s = \mathrm{arc}(r) = \int \sqrt{Q(r)}/D(r)\,dr$, the Prüfer angle $\theta(r)$ with $\tan\theta = \sqrt{Q}\,R/(D R')$, and the phase defect $E(r) = \theta(r) - \mathrm{arc}(r)$, with asymptotic limit $\pi e(t) = \lim_{r \to \infty} E(r)$.

```{=latex}
\begin{theorem}[three-dimensional lifted Prüfer identity and row bounds]\label{thm:lifted}
```

*For every azimuthal integer $m \ge 0$, every angular index $n \ge 0$, and every $F > 0$, let $t_n$ be the $n$-th eigenvalue of (2.1) and let $C_D(m, n; k)$ be the number of zeros of $R(r)$ on $(0, B)$:*
*(i) **Exact lifted phase identity:** $I(t_n) = n + 2 e(t_n)$ for all $m \ge 0$ and $n \ge 0$, and $J(t) = I(t) - 2 e(t)$ is strictly increasing in $t$ for fixed parity.*
*(ii) **Unconditional right-branch cap:** For every $n \ge s_{\mathrm{join}}$, one has $t_n \ge m^2$, $0 < E(r_J) < \pi e(t_n) < \pi/2$ at every zero $r_J$, and $e(t_n) \le e_{\mathrm{up}}(\varepsilon(t^*(n))) \le 1/2$. For every $e_* \in [e(t_n), 1/2]$,*
$$C_D(m, n; k) \le \max\big(0, \lceil Y(n + 2 e_*) + e_* \rceil - 1\big). \tag{2.4}$$
*(iii) **Unconditional left-branch pairing and join caps:** For each even-odd pair $(2j, 2j+1)$ with $2j < s_{\mathrm{join}}$ centered at $x = 2j + 1$, whenever $t_p < m^2$ satisfies $I(t_p) \ge x + z$ with $z \ge \sup_{K' \ge (m^2 - t_p)/F} 2 L(K')/\pi$ (sharpened by $\nu_q \le \nu_{\max} = \sqrt{1 - m^2/F^2}$),*
$$C_D(m, 2j; k) \le \max\big(0, \lceil Y(x) + \tfrac{1}{2} + \tfrac{z}{2} \rceil - 1\big), \qquad C_D(m, 2j+1; k) \le \max\big(0, \lceil Y(x) + \tfrac{z}{2} \rceil - 1\big). \tag{2.5}$$
*Unconditionally for any $2j < s_{\mathrm{join}}$ (including rows straddling $t = m^2$), $C_D(m, 2j; k) = 0$ if $Y(\max(0, 2j - 2/\pi^2)) \le 1/2$, else $C_D(m, 2j; k) \le \max(1, \lceil Y(x) + 1/2 + 2/\pi^2 \rceil - 1)$, and $C_D(m, 2j+1; k) \le \max(0, \lceil Y(x) + 1/2 \rceil - 1)$.*

```{=latex}
\end{theorem}
```

<!-- statement
id: thm-lifted
label: PROVED
-->

```{=latex}
\begin{proof}
```

For part (i), let $A_r = \mathrm{diag}(\sqrt{D}, \sqrt{D}, r)$ on $\mathbb{R}^3$ and let $Y_{m,n}(\omega) = S_{m,n}(\omega_3) e^{i m \varphi}$ be the normalized angular eigenfunction on $S^2$ with antipodal parity $Y_{m,n}(-\omega) = (-1)^{m+n} Y_{m,n}(\omega)$. Consider the $S^2$ Fourier-Helmholtz transform for $\xi \in S^2$,
$$\Phi(r, \xi) = \int_{S^2} \exp(i \xi \cdot A_r \omega) Y_{m,n}(\omega) \, dS_{S^2}(\omega).$$
For $h(\xi) = \exp(i \xi \cdot \eta_0)$ on $S^2$, $-\Delta_{S^2,\xi} h = (|\eta_0|^2 + 2 i (\xi \cdot \eta_0) - (\xi \cdot \eta_0)^2) h$, and $|A_r \omega|^2 = D - F^2 \omega_3^2$, so $(-\Delta_{S^2,\xi} - F^2 \xi_3^2)\exp(i \xi \cdot A_r \omega)$ is symmetric in $\xi$ and $\omega$. Integration by parts, $\mathrm{SO}(2)$ equivariance, simplicity of the $n$-th angular eigenvalue, Helmholtz invariance in $y = A_r \xi$, and reflection $r \mapsto -r$ yield $\Phi(r, \xi) = \mathrm{const} \cdot R(r) Y_{m,n}(\xi)$. Stationary phase at the antipodal poles $\omega = \pm \xi$ on $S^2$ gives
$$\Phi(r, \xi) = \frac{2\pi}{r} Y_{m,n}(\xi)\Big[e^{i(r - \pi/2)} + (-1)^{m+n} e^{-i(r - \pi/2)}\Big] + O(r^{-2}),$$
whose leading zeros lie at $r - (m + n)\pi/2 \equiv 0 \pmod{\pi}$. On the complex $z$-plane, writing $z = 1 + r^2/F^2$ on $[1, \infty)$ and $z = \sin^2 v$ on $[0, 1]$ shows that the contour integral of $\omega(z) = \sqrt{z^2 - (1 + t/F^2)z + m^2/F^2}/(z \sqrt{z - 1})\,dz$ has residue $-i m/F$ at $z = 0$ (regular with residue $0$ when $m = 0$) and leading asymptotic $2\sqrt{z} = 2 r/F$ at $\infty$, giving $\lim_{r\to\infty}(r - \mathrm{arc}(r)) = \frac{\pi}{2}(I(t) + m)$ for every $m \ge 0$ and $t > t_*$. Comparing with $\theta(r) = \mathrm{arc}(r) + \pi e(t) + o(1)$ yields $I(t_n) \equiv n + 2 e(t_n) \pmod{2}$. To fix the even-integer branch as $F \to 0^+$: when $m \ge 1$ or $n \ge 1$, $t_n(F) \to (m + n)(m + n + 1) > m^2$, so $t_n > m^2$ for small $F$, giving $0 < e(t_n) < 1/2$ (proved in part (ii) below) and $I(t_n) \to \sqrt{(m+n)(m+n+1)} - m \in (n, n + 1/2)$, whence $I(t_n) - 2 e(t_n) - n \in (-1, 1/2)$ vanishes identically; when $m = 0$ and $n = 0$, $t_0(F) = -F^2/3 + O(F^4) < 0$ gives $I(t_0) = O(F) \to 0$ while $R(r) \to j_0(r) = \sin r / r$ has $e(t_0) \to 0$, so $I(t_0) - 2 e(t_0) \to 0$ also vanishes identically. Continuity in $F > 0$ extends $I(t_n) = n + 2 e(t_n)$ to all $F > 0$, and Wronskian differentiation of (2.2) gives $J'(t) > 0$.

For part (ii), on $t \ge m^2$ write the Prüfer equation of (2.2) in arc-length variable $s = \mathrm{arc}(r)$:
$$\frac{d\theta}{ds} = 1 + G(s)\sin(2\theta), \qquad G(s) = \frac{D Q'}{4 Q^{3/2}}.$$
Setting $\zeta = r^2 - r_0^2 > 0$, $c_0 = r_0^2 \ge 0$, $A_0 = c_0 + d > 0$, and $B_0 = c_0 + F^2 \ge A_0$ (with equality $B_0 = A_0$ when $m = 0$), differentiating $\ln G$ in $\zeta$ gives the exact identity
$$-\frac{\dot{G}}{G^2} = 6 - \frac{4 \zeta(\zeta + A_0)}{2\zeta + A_0}\Big(\frac{2}{2\zeta + A_0} + \frac{1}{\zeta + B_0} + \frac{1}{2(\zeta + c_0)}\Big).$$
Every term in parentheses is positive, so $-\dot{G}/G^2 < 6$. Since $B_0 \ge A_0$ and $c_0 \ge 0$, we have $1/(\zeta + B_0) \le 1/(\zeta + A_0)$ and $1/(2(\zeta + c_0)) \le 1/(2\zeta)$, so the subtracted quantity is strictly bounded above by
$$\frac{8\zeta(\zeta + A_0)}{(2\zeta + A_0)^2} + \frac{6\zeta + 2 A_0}{2\zeta + A_0} = 5 - \frac{A_0(3 A_0 + 2\zeta)}{(2\zeta + A_0)^2} < 5,$$
proving $1 < -\dot{G}/G^2 < 6$ identically for all $r > r_0$ and all $m \ge 0$ (the polynomial core is also formalized in Lean 4 in Section 7). Passing to Liouville normal form $w(s) = Q(r)^{1/4} R(r)$ gives $w''(s) + (1 + q(s)) w(s) = 0$ with $q(s) = G(s)^2(-\dot{G}/G^2 - 1) > 0$. Sturm comparison against $z'' + z = 0$ yields $0 < E(r_1) < E(r_2) < \cdots < \pi e$, and integrating $G\sin(2\theta)$ by parts between consecutive peaks $\theta(\sigma_j^*) = (j + 1/2)\pi$ gives $E(\sigma_{j+1}^*) - E(\sigma_j^*) = \int (\dot{G}\cos^2\theta - G^2\sin^2(2\theta))\,ds < 0$, whence $\pi e < E(\sigma_0^*) = \pi/2 - \sigma_0^* < \pi/2$ and $0 < e < 1/2$. Scaling $r = r_0 \mp x \ell_A$ corresponds via $dy = dr/D(r)$ (putting (2.2) into $R_{yy} + Q(r(y)) R = 0$ with $dQ/dy|_{r_0} = D(r_0) Q'(r_0) =: \dot z_0^3 > 0$) to $y_0 - y \approx \pm x/\dot z_0$ with exact Airy length $\ell_A = (D(r_0)^2/Q'(r_0))^{1/3}$ and relative scale $\varepsilon = \ell_A/r_0 = k^{-2/3}\tilde{\varepsilon}$. Using $\tilde y(r) = \int_{r_0}^r (D_0/D(u))\,du$ with $D_0 = D(r_0)$ cancels $D(r)$ in $R_{\tilde y \tilde y} + (\ell_A^2 Q/D_0^2) R = 0$. Writing $\tilde D(x) = D(r_0 \mp x\ell_A)/D_0$, the identity $D_0 - D_0(1-\varepsilon x)^2 - (D_0 - D(r)) = F^2(1 - (1-\varepsilon x)^2) \ge 0$ for $\varepsilon x \in [0, 2]$ gives $(1 - \varepsilon x)^2 \le \tilde D(x) \le 1$ on the forbidden side ($r = r_0 - x\ell_A$), together with $q_{\mathrm{pot}}(x) = -\ell_A^2 Q(r)/D_0^2 \ge x(1 - \frac{\varepsilon x}{2})(1 - 2\varepsilon x)$; on the allowed side ($r = r_0 + x\ell_A$), $\tilde D(x) \le (1 + \varepsilon x)^2$ and $x(1 + \frac{\varepsilon x}{2}) \le q_{\mathrm{pot}}(x) \le x(1 + \frac{\varepsilon x}{2})(1 + \varepsilon x)^2$. Integrating the resulting Riccati lower bound and oscillatory comparison bounds self-certifies at program startup into the 30-entry monotone upper table $e_{\mathrm{up}}(\varepsilon)$ ($e_{\mathrm{up}}(0) \le 0.2830$, $e_{\mathrm{up}}(0.45) \le 0.4445$). Because $-1/2 < Y'(I) \le 0$, the shift inequality (formalized in Lean 4) yields $Y(n + 2 e_n) + e_n \le Y(n + 2 e_*) + e_*$, proving (2.4).

For part (iii), on $t_* < t < m^2$ factor $Q(r) = (r^2 + q_1)(r^2 + q_2)$ with $0 < q_1 \le q_2 \le F^2$, $K = (m^2 - t)/F = q_1 q_2 / F^3$, $\nu_q = \sqrt{q_2}/F \le 1$, and $\rho_q = q_1/q_2$. Writing $e_0 = 1/2$ for even $n = 2j$ and $e_0 = 0$ for odd $n = 2j + 1$, integrating $(D R')' + (Q/D) R = 0$ on $(0, \infty)$ against the WKB amplitude $Q^{-1/4}$ bounds $E_{R=0}/\pi - e_0$, $E_{R=0}/\pi - e$, and $|e - e_0|$ by $L(K)/\pi$, where $K L(K)$ is the Sturm-Liouville variation integral: substituting $w = 1 - \eta^2$, $\Lambda_q(\eta) = w + \rho_q \eta^2$, and $\delta_q(\eta) = (1 - \nu_q^2)\rho_q \eta^2 / \Lambda_q(\eta)$ for $\eta = r/\sqrt{r^2+q_2} \in (0, 1)$ gives $K L(K) = \frac{\nu_q}{4}\int_0^1 \sqrt{w/\Lambda_q}[(1 - \delta_q)(5\Lambda_q - 3 + \rho_q + \rho_q/\Lambda_q) - 4\delta_q(1 + \rho_q/\Lambda_q)]_+\,d\eta$. Because $q_2'(t) > 0$ on $(t_*, m^2)$ (and $q_2 \equiv F^2$ when $m = 0$), $\nu_q \le \nu_{\max} = \sqrt{1 - m^2/F^2} \le 1$; using $(K/F) = \rho_q \nu_q^4$ bounds $\nu_q \le \min(1, ((K/F)/\rho_q)^{1/4})$ and hence $2 K L/\pi \le \nu_{\max} C_{\mathrm{tab}}(\min(1, (K/F)/\nu_{\max}^4))$ with factor $K$ retained on the left, where $C_{\mathrm{tab}}$ is the 23-point upper-bound table self-certified in zero-`libm` outward-rounded C99 at startup. Applying the opposite-parity midpoint pairing lemma (formalized in Lean 4) around $x = 2j + 1$ yields (2.5). For the unconditional join caps, on every quarter-turn $\theta \in [(r - 1/2)\pi, r\pi]$ we have $\sin(2\theta) \le 0$ so $\theta' \le 1$ and $\mathrm{arc}(r_J) \ge J\pi/2$; integrating by parts on $[\sigma_J, \infty)$ with the unimodal decay bound $G(s) \le 1/s$ gives $E(r_J) - \pi e \le 2/\mathrm{arc}(r_J) \le 4/(J\pi)$ and $e \ge -1/\pi^2$, yielding the sharpened even join constant $2/\pi^2$ for $J \ge 2$ and $C_D(m, 2j; k) = 0$ whenever $Y(\max(0, 2j - 2/\pi^2)) \le 1/2$.

```{=latex}
\end{proof}
```

# Pointwise algebraic $u$-monotonicity and Carlson elliptic integrals {#sec.carlson}

Because $I(k^2 \tau; k u, k f) = k I_1(\tau; u)$ and $Y(k^2 \tau; k u, k f, k c) = k Y_1(\tau; u)$ are homogeneous of degree one in $k$ (with $u = m/k$ and $\tau = t/k^2$), precomputing the meridian curves once per $\gamma$-strip turns finite-$k$ certification into an $O(1)$-per-row evaluation. For any fixed oblate spheroid $E^*$ with semi-axes $(A, C)$, let $I_{\max}(u) = I_1(\tau_{\max}(u); u)$ be the maximal angular action at which $Y_1(\tau; u) = 0$ (where $\tau_{\max}(u) = f^2 s_0^2 + u^2/W_0$), and let $z_1(\tau, u) < 1 < z_2(\tau, u)$ be the roots of $z^2 - (1 + \tau/f^2) z + u^2/f^2 = 0$ on the right branch ($\tau > u^2$).

```{=latex}
\begin{lemma}[pointwise $u$-monotonicity and Airy parameter monotonicity]\label{lem:umono}
```

*For any fixed oblate spheroid $E^*$ and any $0 \le u_a \le u_b$, set $h_a = u_a^2$, $h_b = u_b^2$, and $\delta = h_b - h_a \ge 0$. Then:*
*(i) $I_1(\tau + \delta; u_b) \le I_1(\tau; u_a)$ for every $\tau$; in particular $s_{\mathrm{join}}(u_b) \le s_{\mathrm{join}}(u_a)$ and $I_1(u_b^2 - \sigma; u_b) \le I_1(u_a^2 - \sigma; u_a)$ for every $\sigma > 0$.*
*(ii) $Y_1(I; u_b) \le Y_1(I; u_a)$ and $I_{\max}(u_b) \le I_{\max}(u_a)$ for every $I \ge 0$.*
*(iii) On the right branch, for any $\tau_m > u_a^2$, every $u \ge u_a$, and every $I \ge I_1(\tau_m; u_a)$, the scaled Airy parameter satisfies $\tilde{\varepsilon}(I; u) \le \tilde{\varepsilon}(\tau_m; u_a)$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-umono
label: PROVED
-->

```{=latex}
\begin{proof}
```

Part (i) follows pointwise from $1/\sin^2 v \ge 1$:
$$(\tau + \delta) + f^2\cos^2 v - \frac{h_a + \delta}{\sin^2 v} = \Big(\tau + f^2\cos^2 v - \frac{h_a}{\sin^2 v}\Big) - \delta\cot^2 v \le \tau + f^2\cos^2 v - \frac{h_a}{\sin^2 v}.$$
Solving $I_1(\tau_a; u_a) = I = I_1(\tau_b; u_b)$ then gives $I_1(\tau_a + \delta; u_b) \le I_1(\tau_a; u_a) = I_1(\tau_b; u_b)$, so strict monotonicity of $I_1(\cdot; u_b)$ implies $\tau_b \ge \tau_a + \delta$. Since $1/(1+s^2) \le 1$, we obtain $f^2 s^2 - \tau_b + (h_a + \delta)/(1+s^2) \le f^2 s^2 - \tau_a + h_a/(1+s^2)$ pointwise for all $s \in [0, s_0]$, proving (ii). For (iii), set $\sigma_0 = (\tau - u^2)/f^2 > 0$ and $\xi_2 = z_2(\tau, u) - 1 > 0$, where $(z_2 - 1)(1 - z_1) = \sigma_0$. Then $\tilde{\varepsilon}^3 = (1 + \xi_2)^2 / (2 f^2 \xi_2(\xi_2^2 + \sigma_0))$. By (i), $\sigma_0 \ge \sigma_{\min} = (\tau_m - u_a^2)/f^2$ and $\xi_2 \ge \xi_{\min} = \sigma_{\min}/(1 - z_1(\tau_m, u_a)) > \sigma_{\min}$. The $\xi_2$-derivative numerator of $(1 + \xi_2)^2/(\xi_2(\xi_2^2 + \sigma_{\min}))$ is $-\xi_2^3 - 3\xi_2^2 + \sigma_{\min}(\xi_2 - 1) < 0$ for all $\xi_2 > \sigma_{\min} > 0$, giving (iii). All three core algebraic inequalities are formalized in Lean 4 (Section 7).

```{=latex}
\end{proof}
```

**Zero-`libm` monotonicity-bounded Carlson elliptic integrals.** Every scale-invariant meridian integral $s_{\mathrm{join}}(q)$, $Y_1(u^2; u)$, left- and right-branch $I_1, Y_1, I_{\max}$, and the left-branch slope $S = -Y_1'(I_1)$ reduces algebraically to Carlson's symmetric elliptic integrals $R_C, R_F, R_D, R_J$ [Car95], including explicit nonsingular closed forms at the azimuthal axis $u = 0$ ($m = 0$). Because each of $R_C, R_F, R_D, R_J$ is strictly decreasing in every argument and satisfies an exact duplication law using only $+, -, \times, \div, \sqrt{\ }$, rounding duplication arguments strictly downward (upward) yields a provable upper (lower) bound by induction, terminating by elementary monotonicity ($m_{\mathrm{hi}}^{-1/2} \le R_F \le m_{\mathrm{lo}}^{-1/2}$, $m_{\mathrm{hi}}^{-3/2} \le R_D, R_J \le m_{\mathrm{lo}}^{-3/2}$) at approximately $10^{-11}$ outward-rounded precision with zero `libm` calls.

# Unconditional all-$k$ lifted-Prüfer interior tail theorem {#sec.tail}

For fixed $\gamma \in (0, 1)$, let $A(u) = \int_0^{I_{\max}(u)} Y_1(I; u)\,dI$ be the meridian phase-space area in sector $u \ge 0$, extended by $0$ for $u > a$. Because the azimuthal multiplicity $\mu_0 = 1$, $\mu_m = 2$ ($m \ge 1$) is the exact trapezoidal rule weight on $[0, \infty)$ with step $h = 1/k$, the three-dimensional Weyl cancellation and discretization remainder take a completely explicit elementary form.

```{=latex}
\begin{lemma}[exact 3D Weyl cancellation, trapezoidal $m$-sum bound, and curvature signs]\label{lem:tail_core}
```

*For every $\gamma \in (0, 1)$ and $k \ge 1$:*
*(i) **Exact 3D Weyl cancellation:** $2 \int_0^a A(u)\,du = \frac{2}{9\pi}$ identically in $\gamma$.*
*(ii) **Trapezoidal $m$-sum bound:** With $u_m = m/k$ and $\mu_0 = 1$, $\mu_m = 2$ ($m \ge 1$),*
$$k^3 \Big(\frac{1}{k}\sum_{m \ge 0} \mu_m A(u_m) - 2 \int_0^a A(u)\,du\Big) \le \frac{c}{16}\big(1 + \ln(4 a k)\big) k.$$
*(iii) **Zero-subtraction convexity and concavity:** On the right branch ($t > m^2$), writing $H(\tau) = \frac{1}{2} I'(\tau) + Y'(\tau) = \frac{1}{4\pi f}\int_{W_0}^\infty ((z - z_1)(z - 1)(z - z_2))^{-1/2}\,dz > 0$ via the elliptic half-period identity gives*
$$Y''(I) = \frac{H'(\tau) I'(\tau) + H(\tau)(-I''(\tau))}{I'(\tau)^3} > 0,$$
*where every factor is strictly positive with zero subtractions on the active radial range $I \in [0, I_{\max}(u)]$ (beyond $I_{\max}(u)$, $Y_1 \equiv 0$). On the left branch ($t_* < t < m^2$) inside the active range, the paired function $\mathcal{F}(j) = 2 Y(2j + 1) + z_m$ for any constant left-branch phase-loss bound $z_m \ge 0$ (as in (2.5)) is strictly concave ($\mathcal{F}''(j) < 0$), certified on each cell by intersecting the direct quotient formula for $Y_1''$ with the elliptic half-period complement.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-tail-core
label: PROVED
-->

```{=latex}
\begin{proof}
```

Using $I_1'(\tau; u) = \frac{1}{2\pi}\int (\tau + f^2\cos^2 v - u^2/\sin^2 v)_+^{-1/2}\,dv$ and exchanging the $\tau$-integration via $\int_A^B \sqrt{B - \tau}/(2\sqrt{\tau - A})\,d\tau = \frac{\pi}{4}(B - A)_+$ yields the exact representation
$$A(u) = \frac{1}{4\pi}\int_0^{s_0}\frac{ds}{\sqrt{1+s^2}}\int_0^\pi (s^2 + \cos^2 v)\Big(f^2 - \frac{u^2}{(1+s^2)\sin^2 v}\Big)_+ dv.$$
For each fixed $(s, v)$, set $u_{\max} = f\sqrt{1+s^2}\sin v$ and $g_{s,v}(u) = 2(f^2 - u^2/((1+s^2)\sin^2 v))_+$. Integrating $g_{s,v}$ over $[0, u_{\max}]$ gives $\frac{4}{3} f^3 \sqrt{1+s^2}\sin v$. Multiplying by $\frac{1}{4\pi}(s^2+\cos^2 v)/\sqrt{1+s^2}$, integrating over $v \in [0, \pi]$ (yielding $2 s^2 + 2/3$), and integrating over $s \in [0, s_0]$ gives
$$2\int_0^a A(u)\,du = \frac{f^3}{3\pi}\int_0^{s_0}\Big(2 s^2 + \frac{2}{3}\Big)\,ds = \frac{2 f^3}{9\pi} s_0(1 + s_0^2) = \frac{2}{9\pi} c a^2 = \frac{2}{9\pi},$$
proving (i).

For (ii), set $h = 1/k$. For fixed $(s, v)$ write $u_{\max}/h = M + \theta$ with $M = \lfloor u_{\max}/h \rfloor \in \mathbb{Z}_{\ge 0}$ and $\theta \in [0, 1)$. Direct summation of $m^2$ gives
$$h\sum_{m \ge 0} \mu_m \Big(f^2 - \frac{(m h)^2}{(1+s^2)\sin^2 v}\Big)_+ - \int_0^{u_{\max}} g_{s,v}(u)\,du = 2 f^2 h \, \Delta(M, \theta),$$
where $\Delta(M, \theta) = M + \frac{1}{2} - \frac{M(M+1)(2M+1)}{6(M+\theta)^2} - \frac{2}{3}(M + \theta)$. When $M = 0$, $\Delta(0, \theta) = \frac{1}{2} - \frac{2}{3}\theta \le \frac{1}{2}$. When $M \ge 1$, expanding $(2M + 3 - 4\theta)(M+\theta)^2 - M(M+1)(2M+1)$ yields the exact polynomial identity
$$6(M + \theta)^2 \Delta(M, \theta) = \big(6\theta(1-\theta) - 1\big) M + \theta^2(3 - 4\theta).$$
Since $6\theta(1-\theta) - 1 \le 1/2$ and $\theta^2(3 - 4\theta) \le 1/4$ on $[0, 1]$, we obtain for all $M \ge 1$:
$$\Delta(M, \theta) \le \frac{\frac{1}{2} M + \frac{1}{4}}{6(M+\theta)^2} \le \frac{\frac{3}{4}(M+\theta)}{6(M+\theta)^2} = \frac{1}{8(M+\theta)} = \frac{h}{8 u_{\max}}.$$
Combining $M = 0$ and $M \ge 1$ gives $2 f^2 h \, \Delta(M, \theta) \le f^2 h \min(1, h/(4 u_{\max}))$ everywhere. Using $s^2 + \cos^2 v \le 1 + s^2$, symmetry around $v = \pi/2$, and $\sin v \ge \frac{2}{\pi} v$ on $[0, \pi/2]$, split $\int_0^{\pi/2}$ at $v_0 = \min(\frac{\pi}{2}, \frac{\pi h}{8 f\sqrt{1+s^2}})$:
$$2 \int_0^{\pi/2} f^2 h \min\Big(1, \frac{h}{4 f\sqrt{1+s^2}\sin v}\Big)\,dv \le \frac{\pi f h^2}{4\sqrt{1+s^2}}\Big(1 + \ln_+\Big(\frac{4 f\sqrt{1+s^2}}{h}\Big)\Big).$$
Multiplying by $\frac{1}{4\pi}\frac{1+s^2}{\sqrt{1+s^2}}$, noting $f\sqrt{1+s^2} \le f\sqrt{1+s_0^2} = a$, and integrating over $s \in [0, s_0]$ gives
$$\frac{1}{k}\sum_{m \ge 0} \mu_m A(u_m) - 2\int_0^a A(u)\,du \le \frac{f s_0 h^2}{16}\big(1 + \ln(4 a k)\big) = \frac{c}{16 k^2}\big(1 + \ln(4 a k)\big).$$
Multiplying by $k^3$ proves (ii). Part (iii) follows identically from linearity of $(z - z_1)(z - z_2) = z^2 - (1 + \tau/f^2)z + u^2/f^2$ in $\tau$ (giving $H'(\tau) > 0$) and substituting $Y' = H - \frac{1}{2} I'$.

```{=latex}
\end{proof}
```

```{=latex}
\renewcommand{\thetheorem}{B}
\begin{theorem}[unconditional all-$k$ interior lifted-Prüfer tail]\label{thm:B}
```

*Let $[\gamma_a, \gamma_b] \subset (0, 1)$ and $R_0 \ge 1$. On a partition $0 = u_0 < u_1 < \cdots < u_{nb} = a$ parameterized by $q = u/f$ on $[0, f]$ and $p = (u^2 - f^2)/c^2$ on $[f, a]$, let $\bar{E}_i(R_0)$ be the uniform box upper bound on the normalized sector excess $E_{\mathrm{sector}}(m; k)/k$ evaluated at $k = R_0$ using Raabe pairing, Vaaler's trigonometric majorant [Vaa85], Titchmarsh's exponential-sum lemma [Tit86] with the self-certified Fresnel constant $C_1 \le 0.6740$, and the startup-certified tables $C_{\mathrm{tab}}$ and $e_{\mathrm{up}}$. Then for every $\gamma \in [\gamma_a, \gamma_b]$ and every $k \ge R_0$,*
$$\frac{N_D(E_\gamma, k^2) - W_3(k)}{k^2} \le \sum_{i=0}^{nb-1} 2(u_{i+1} - u_i) \bar{E}_i(R_0) + \frac{1}{R_0}\Big(\sum_{i=1}^{nb-1} |\bar{E}_i(R_0) - \bar{E}_{i-1}(R_0)| + |\bar{E}_{nb-1}(R_0)|\Big) + \frac{c}{16 R_0}\big(1 + \ln(4 a R_0)\big). \tag{4.1}$$
*In particular, whenever the outward-rounded right-hand side of (4.1) is strictly negative, $N_D(E_\gamma, k^2) \le \frac{2}{9\pi} k^3$ holds unconditionally for all $\gamma \in [\gamma_a, \gamma_b]$ and all $k \ge R_0$.*

```{=latex}
\end{theorem}
\renewcommand{\thetheorem}{\arabic{theorem}}
```

<!-- statement
id: thm-B
label: PROVED
-->

```{=latex}
\begin{proof}
```

On each azimuthal sector $m$, the exact Raabe pairing identity $\max(0, \lceil u + 1/2 \rceil - 1) + \max(0, \lceil u \rceil - 1) = \max(0, \lceil 2 u \rceil - 1)$ combines left-branch pairs $(2j, 2j+1)$ with zero $+1/2$ loss and extracts the negative second-Weyl surplus $-\frac{1}{4} s_{\mathrm{join}}(u)$. On the right branch, Theorem 1(ii) with telescoping block bounds extracts $-(1/2 - e_*)(I_{\max} - I_{\mathrm{split}}) - (2 e_* - 1/2) Y(I_0) - (1 - 2 e_*)(Y(I_0) - Y(I_{\mathrm{split}}))$. Bounding $\lceil t \rceil - 1 \le t - 1/2 + V_H(t)$ via Vaaler [Vaa85, Theorem 18] yields harmonic exponential sums $\sum_{n \in [a,b]\cap \mathbb{Z}} e(h f(n))$ weighted by $A_{H,h}$. Decomposing each phase range $[h f'(a), h f'(b)]$ into unit cells $[m - \frac{1}{2}, m + \frac{1}{2}]$ and substituting $f_m(t) = f(t) - m t$: on one-sided cells ($a \ge m$ or $b \le m$, with gap $d = \mathrm{dist}(\cdot, m) > 0$), standard Kuzmin-Landau gives $\cot(\pi d) + 1$, while partial summation against the alternating-series integral gives $\sum \le C_1 \sqrt{k/(h\tilde\rho)} + 1 + 2/\pi$, where $C_1 = \sup_{u \in [0, 1/2]}\sqrt{2}\int_0^{\sqrt u} \sin(2\pi(u - t^2))\,dt \le 0.6740$ is certified at startup via out-of-phase pairing of adjacent positive/negative Fresnel arches and $1 + 2/\pi$ bounds the boundary terms via Poisson-Gauss integration; on interior two-sided stationary-phase cells ($a < m < b$), splitting at optimal radius $d_{\mathrm{opt}} = \min(\frac{1}{2}, \sqrt{h\tilde\rho/(\pi k)})$ gives the asymmetric transition bound and adding both sides gives $2 C_1 \sqrt{k/(h\tilde\rho)} + 1 + 4/\pi$. Dividing by $k$ recovers the per-sector bound $N_m(k) \le k^2 A(m/k) + k \bar{E}_i(k)$ for $m/k \in [u_i, u_{i+1})$.

We check term by term that $\bar{E}_i(k) \le \bar{E}_i(R_0)$ for every $k \ge R_0$:
1. Because $e_{\mathrm{up}}(\cdot)$ is nondecreasing and $k^{-2/3} \le R_0^{-2/3}$, the fixed constant $e_r = e_{\mathrm{up}}(R_0^{-2/3}\tilde{\varepsilon}_r) \in [e(t_n), 1/2]$ remains valid in Theorem 1(ii) for all $k \ge R_0$.
2. For each Vaaler harmonic $h \in \{1, \dots, H\}$ and slope subinterval $[a_0, b_0]$ with scale-invariant curvature floor $\tilde{\rho} > 0$, we have $|Y''(I)| = k^{-1}|Y_1''(I_1)| \ge \tilde{\rho}/k$, so every Titchmarsh candidate divided by $k$ has the form $c_0 + c_1/\sqrt{h \tilde{\rho} k} + c_2/k$ ($c_0, c_1, c_2 \ge 0$), which is nonincreasing in $k \ge R_0$.
3. On each left-branch block at scaled separatrix distance $\tilde{K} = (u^2 - \tau_p)/f > 0$, the phase-loss bound $z_m(k) \le \nu_{\max} C_{\mathrm{tab}}(\min(1, (\tilde{K}/f)/\nu_{\max}^4))/(k \tilde{K})$ and all per-block integer rounding pads scale as $1/k$ and decrease strictly for $k \ge R_0$.

Now sum $\mu_m N_m(k)$ over $m \ge 0$ and subtract $W_3(k) = 2 k^3 \int_0^a A(u)\,du$ (Lemma 3(i)). Lemma 3(ii) bounds the Weyl-integral difference by $\frac{c}{16}(1 + \ln(4 a k)) k$; dividing by $k^2$ gives $\frac{c}{16 k}(1 + \ln(4 a k))$, whose $k$-derivative is $-\frac{c}{16 k^2}\ln(4 a k) < 0$ for all $k \ge 1$ (since $a \ge 1$, so $4 a k \ge 4 > e$), hence bounded above by its value at $k = R_0$. For the piecewise-constant excess $\bar{E}(u) = \bar{E}_i(R_0)$ on $[u_i, u_{i+1})$, define $C(x) = \sum_{0 \le m < x} \mu_m = 1 + 2(\lceil x \rceil - 1)$ for $x > 0$ and $C_+(x) = \sum_{0 \le m \le x} \mu_m = 1 + 2\lfloor x \rfloor$. Both satisfy $|C(x) - 2 x| \le 1$ and $|C_+(x) - 2 x| \le 1$ for all $x > 0$. Abel summation over $u_1, \dots, u_{nb}$ therefore yields
$$\frac{1}{k}\sum_{0 \le m \le k a} \mu_m \bar{E}(m/k) - 2\int_0^a \bar{E}(u)\,du = \sum_{i=1}^{nb-1} \frac{C(k u_i) - 2 k u_i}{k}(\bar{E}_{i-1} - \bar{E}_i) + \frac{C_+(k a) - 2 k a}{k}\bar{E}_{nb-1},$$
which is bounded above by $\frac{1}{R_0}\big(\sum_{i=1}^{nb-1} |\bar{E}_i - \bar{E}_{i-1}| + |\bar{E}_{nb-1}|\big)$ for all $k \ge R_0$. On right boxes, the width $2(u_{i+1} - u_i) = 2 \gamma^{5/3}(p_{i+1} - p_i)/(\sqrt{1 - (1-p_{i+1})\gamma^2} + \sqrt{1 - (1-p_i)\gamma^2})$ is strictly increasing in $\gamma$, so outward evaluation across $[\gamma_a, \gamma_b]$ yields (4.1).

```{=latex}
\end{proof}
```

Evaluating Theorem B in `code/polya_3d_oblate_tail_cert.c` (100% zero-`libm` transcendentals using outward-rounded Taylor `sin`/`cos`/`log`, zero FMA, passing all three startup self-certifications, byte-identical at `-O0` and `-O2`) certifies 22 contiguous bands covering $[0.0200, 0.9900]$ with peak radius $R_{\mathrm{tail}} = 740$, recorded in Table 1 (`results/tail_22_O0.txt`, byte-identical to `tail_22_O2.txt`).

| Band $[\gamma_{\mathrm{lo}}, \gamma_{\mathrm{hi}}]$ | $R_{\mathrm{tail}}$ | min margin | Band $[\gamma_{\mathrm{lo}}, \gamma_{\mathrm{hi}}]$ | $R_{\mathrm{tail}}$ | min margin |
|:------------------|----:|---------------:|:------------------|----:|---------------:|
| $[0.0200, 0.0450]$ | 165 | $1.247 \times 10^{-1}$ | $[0.4000, 0.4500]$ | 740 | $2.188 \times 10^{-2}$ |
| $[0.0450, 0.0650]$ | 205 | $9.811 \times 10^{-2}$ | $[0.4500, 0.5000]$ | 740 | $1.563 \times 10^{-2}$ |
| $[0.0650, 0.0800]$ | 240 | $7.872 \times 10^{-2}$ | $[0.5000, 0.5500]$ | 735 | $1.509 \times 10^{-2}$ |
| $[0.0800, 0.1000]$ | 280 | $5.470 \times 10^{-2}$ | $[0.5500, 0.6000]$ | 720 | $1.369 \times 10^{-2}$ |
| $[0.1000, 0.1250]$ | 360 | $3.553 \times 10^{-2}$ | $[0.6000, 0.6500]$ | 695 | $1.215 \times 10^{-2}$ |
| $[0.1250, 0.1500]$ | 430 | $4.099 \times 10^{-2}$ | $[0.6500, 0.7200]$ | 665 | $9.176 \times 10^{-3}$ |
| $[0.1500, 0.2000]$ | 540 | $2.654 \times 10^{-2}$ | $[0.7200, 0.8000]$ | 610 | $1.750 \times 10^{-2}$ |
| $[0.2000, 0.2500]$ | 615 | $2.355 \times 10^{-2}$ | $[0.8000, 0.9000]$ | 540 | $6.882 \times 10^{-3}$ |
| $[0.2500, 0.3000]$ | 670 | $2.311 \times 10^{-2}$ | $[0.9000, 0.9500]$ | 500 | $1.263 \times 10^{-2}$ |
| $[0.3000, 0.3500]$ | 705 | $2.289 \times 10^{-2}$ | $[0.9500, 0.9800]$ | 480 | $2.283 \times 10^{-3}$ |
| $[0.3500, 0.4000]$ | 725 | $2.548 \times 10^{-2}$ | $[0.9800, 0.9900]$ | 450 | $2.043 \times 10^{-2}$ |

: Certified unconditional lifted-Prüfer all-$k$ tail radii $R_{\mathrm{tail}}(\gamma)$ across 22 contiguous bands covering $[0.0200, 0.9900]$ (`results/tail_22_O0.txt`, byte-identical to `tail_22_O2.txt`).

Every band in Table 1 certifies with a strictly positive normalized margin ranging from $2.283 \times 10^{-3}$ on $[0.9500, 0.9800]$ up to $1.247 \times 10^{-1}$ on $[0.0200, 0.0450]$. Lowering the peak interior tail threshold from $1021$ to $740$ places the entire finite-$k$ interior comfortably within reach of our CPU Carlson bridge.

# Carlson lifted-Prüfer interior bridge, low-frequency closure, and exact-spectrum check {#sec.bridge}

On each strip $[g_a, g_b] \subset [0.0200, 0.9900]$, `code/polya_3d_oblate_bridge_cert.c` widens endpoints outward by 1 ulp, constructs the dominating spheroid $E^*$ with semi-axes $A \ge g_{a,\mathrm{lo}}^{-1/3}$ and $C \ge g_{b,\mathrm{hi}}^{2/3}$ (via zero-`libm` cube-root bisection, so $E_\gamma \subset E^*$ for all $\gamma \in [g_a, g_b]$ and $N_D(E_\gamma, k^2) \le N_D(E^*, k^2)$ by Dirichlet domain monotonicity), and precomputes the scale-invariant Carlson meridian curves once per strip on a uniform-$u$ partition $0 = u_0 < u_1 < \cdots < u_{N_u} = A$ matching the three-dimensional $2\,du$ azimuthal density.

By Lemma 2 and Lemma 3(iii), on each $u$-cell $[u_a, u_b]$ the right branch ($M_R = 26$ nodes) uses the convex secant upper bound with $e_{\mathrm{use}} = e_{\mathrm{up}}(k^{-2/3}\tilde{\varepsilon}_{\mathrm{up}})$, while the left branch ($M_L = 18$ nodes) uses the minimum of left and right concave tangents up to $s_{\mathrm{join},\mathrm{dn}}$ and pure monotonicity on the separatrix sliver $(s_{\mathrm{join},\mathrm{dn}}, s_{\mathrm{join},\mathrm{up}})$. Summing $\mu_m$ over $m = 0, 1, \dots$ produces a certified integer upper bound $B_{\mathrm{cert}}(k_{\mathrm{cur}})$ (verified exactly representable as a `double`). Each adaptive backward $k$-march step sets $k_{\mathrm{next}} \ge (\frac{9\pi}{2} B_{\mathrm{cert}})^{1/3}$ via upward-rounded cube root and explicitly checks in downward-rounded arithmetic that $W_{3,\mathrm{dn}}(k_{\mathrm{next}}) = \frac{2}{9\pi_{\mathrm{hi}}} k_{\mathrm{next}}^3 \ge B_{\mathrm{cert}}$, proving $N_D(E_\gamma, k^2) \le B_{\mathrm{cert}} \le W_3(k_{\mathrm{next}}) \le W_3(k)$ on $[k_{\mathrm{next}}, k_{\mathrm{cur}}]$. Table 2 summarizes all 875 certified bridge strips (`results/bridge_875_O0.txt`, byte-identical to `bridge_875_O2.txt`).

| Band | $\gamma$ range | $k$ interval | $N_u$ | Strips | Steps | $\min\Delta k$ | $\mathrm{slack}/k^2$ |
|:--------|:-------------|:-------------------|---------:|------:|----------:|-------:|----------:|
| Band 0 | $[0.02, 0.08]$ | $[\text{P2b}, R_t]$ | 512 | 16 | 1,656 | 0.260 | $+0.0551$ |
| Band I | $[0.08, 0.92]$ | $[20, 200]$ | 512 | 136 | 39,667 | 0.145 | $+0.0308$ |
| Band II | $[0.08, 0.92]$ | $[200, \min(450, R_t)]$ | 768--1024 | 299 | 139,692 | 0.035 | $+0.0074$ |
| Band III | $[0.15, 0.92]$ | $[450, R_t]$ | 1280--1536 | 396 | 202,083 | 0.072 | $+0.0153$ |
| Band IV | $[0.92, 0.99]$ | $[\text{P1}, R_t]$ | 512--1280 | 28 | 13,785 | 0.234 | $+0.0496$ |
| **Total** | **$[0.02, 0.99]$** | **all above** | | **875** | **396,883** | **0.035** | **$+0.0074$** |

: Summary of the 875 certified Carlson lifted-Prüfer bridge strips (`results/bridge_875_O0.txt`, byte-identical to `bridge_875_O2.txt`).

Table 2 confirms that all five bridge bands close without a single stall: 875 strips and 396,883 backward $k$-march steps run in 7.2 minutes at `-O2` (19.0 minutes at `-O0`) on four CPU cores with a minimum step size $\min \Delta k = 0.0349$ and a global normalized slack floor of $+0.00740$. Figure 2 displays the 22-band tail profile together with the normalized slack across all 875 bridge strips.

\begin{figure}[H]
\centering
\includegraphics[width=0.96\linewidth]{figures/fig2_margins.pdf}
\caption{Left: certified all-$k$ tail threshold $R_{\mathrm{tail}}(\gamma)$ across the 22 lifted-Prüfer bands (solid navy step curve, peaking at 740) and the two near-ball tail bands on $[0.99, 1]$ (dashed navy steps), together with the zero-\texttt{libm} ball-transfer ceiling $k_{\mathrm{cov}}(\gamma)$ (orange). Right: minimum certified normalized safety margin $\min(W_3 - B_{\mathrm{cert}})/k^2$ across all 875 bridge strips, staying strictly above the global floor $+0.00740$.}
\end{figure}

In panel (a) of Figure 2, the 22-band lifted-Prüfer tail starts at $165$ on $[0.020, 0.045]$, rises smoothly to its peak $740$ on $[0.40, 0.50]$, and descends to $450$ on $[0.98, 0.99]$; at $\gamma = 0.99$, the orange ball-transfer curve jumps to $268.3$ and then $282.4$ at $\gamma = 0.995$, clearing both dashed near-ball tail steps ($180$ and $230$). In panel (b), every one of the 875 bridge strips remains strictly above the red dashed floor $+0.00740$.

**Low-frequency interior closure ($[0.0800, 0.9200] \times (0, 20]$).** Below $k = 20$ on $[0.0800, 0.9200]$, `code/polya_3d_oblate_lowk_cert.c` computes certified upper bounds on $N_D(E_\gamma, k^2)$ via associated-Legendre tridiagonal parity blocks with a Haynsworth Schur-complement tail, Kahan backward-stable $LDL^T$ Sturm inertia sweeps (whose upward eigenvalue shift $\delta = 2^{-49}(\|M\|_\infty + S_{\mathrm{tail}} + |\lambda| + 1 + 2 e_{\max}) + 2 e_{\mathrm{wid}} + 10^{-150}$ bounds all symmetric floating-point rounding and off-diagonal interval width perturbations normwise by Weyl's inequality, while any exact zero pivot replaced by $-10^{-200}$ adds only a negligible rank-1 perturbation absorbed inside $\delta$), and a piecewise-constant Prüfer comparison propagator using 100% zero-`libm` Taylor enclosures for $\sin$, $\cos$, $\mathrm{atan2}$, and cube roots. Using the inclusion-scaling factor $t = (g_b/g_a)^{1/3}$ ($E_g \subset t E_{g_b}$ for $g \in [g_a, g_b]$), 18 contiguous strips close all of $[0.0800, 0.9200] \times (0, 20]$ down to $k_{\mathrm{reached}} = 0$ ($N_{\mathrm{ub}} = 0$) in 4.4 seconds at `-O2` (21.6 seconds at `-O0`), with byte-identical outputs (`results/lowk_interior_O0.txt == lowk_interior_O2.txt`).

**Exact-eigenvalue cross-check (36 points, 317,249 eigenvalues, 0 violations).** As an independent validation of Theorem 1 against the true Dirichlet spectrum, `code/polya_3d_oblate_exact_probe.c` computes exact eigenvalues via associated-Legendre Sturm bisection and scaled Prüfer RK4 integration across all 36 grid points $(\gamma, k) \in \{0.05, 0.10, 0.25, 0.50, 0.70, 0.90\} \times \{10, 20, 30, 40, 60, 80\}$. Across all 36 points (`results/probe36_O0.txt == probe36_O2.txt`), every left pair, right row, and sector total satisfies $B_{\mathrm{cert}} \ge N_{\mathrm{exact}}$ with **zero violations** across 70,238 checked rows and 317,249 counted exact eigenvalues (for instance, at $k = 80$ and $\gamma = 0.50$: $N_{\mathrm{exact}} = 34{,}478$, $B_{\mathrm{cert}} = 35{,}082$, $W_3 = 36{,}216.6$; at $\gamma = 0.05$: $N_{\mathrm{exact}} = 30{,}313$, $B_{\mathrm{cert}} = 30{,}500$). Figure 3 plots these margins across all 36 test points.

\begin{figure}[H]
\centering
\includegraphics[width=0.96\linewidth]{figures/fig3_exact_spectrum_check.pdf}
\caption{Exact-eigenvalue cross-check across 36 test points. Left: exact Weyl margin $(W_3 - N)/k^2$ (blue) versus certified lifted-Prüfer margin $(W_3 - B_{\mathrm{cert}})/k^2$ (teal) at $k = 80$. Right: certified normalized margin versus $k$ for all six aspect ratios, showing zero violations and stable positive $O(k^2)$ second-Weyl behavior.}
\end{figure}

Figure 3 confirms that the certified lifted-Prüfer upper bound tracks the true Dirichlet spectrum closely at every aspect ratio: in panel (a) the certified teal bars sit strictly below the exact blue bars (confirming $B_{\mathrm{cert}} \ge N_{\mathrm{exact}}$) while capturing $50\%$ to $97\%$ of the exact second-Weyl margin, and in panel (b) all six curves remain strictly positive across $k \in \{10, 20, 30, 40, 60, 80\}$.

# Boundary pillars, double-well parity halving, and extreme asymptotic tails {#sec.pillars}

Four boundary components close the two extreme ends $(0, 0.0200]$ and $[0.9900, 1]$ and supply the floors on $[0.0200, 0.0800]$ and $[0.9200, 0.9900]$.

**P0, Faber-Krahn.** Since $|E_\gamma| = |B^3|$, $\lambda_1(E_\gamma) \ge \pi^2$, so $N_D(E_\gamma, \lambda) = 0$ for $\lambda < \pi^2$ while $W_3(\pi) = 2\pi^2/9 > 2$.

**P1, upgraded zero-`libm` ball transfer.** From $E_\gamma \subset B(0, a)$ and $a^3 = 1/\gamma$, we have $N_D(E_\gamma, \lambda) \le N_D(B^3, a^2\lambda)$ and $W_3(E_\gamma, \lambda) = \gamma W_3(B^3, \mu)$ with $\mu = a^2\lambda$. Evaluating the three-dimensional Bessel-zero upper bound $U(\mu) = \sum_{\ell \ge 0} (2\ell + 1)\lfloor G_{\sqrt{\mu}}(\ell + 1/2) + 1/4 \rfloor$ of [FLPS23, Prop. 3.1] in pure `FE_UPWARD` directed-rounding C99 with zero `libm` transcendentals (`code/polya_3d_oblate_ball_transfer_cert.c`, replacing `pow` by zero-`libm` cube-root bisection and extending the geometric grid to $\mu_{\mathrm{top}} = 80{,}000$ over 18,020 cells) yields Table 3 (`results/polya_3d_oblate_ball_transfer_cert.json`, byte-identical `-O0 == -O2` in 1.1 seconds at `-O2`).

| $e_{\max}$ | $\gamma_{\mathrm{lo}}$ | $\lambda_{\mathrm{cov}}$ | $k_{\mathrm{cov}}$ |
|:-----------|-----------------------:|---------------------------:|-------------------:|
| $0.05$ | $0.9987$ | $79,961$ | $282.77$ |
| $0.10$ | $0.9950$ | $79,760$ | $282.41$ |
| $0.15$ | $0.9887$ | $72,010$ | $268.34$ |
| $0.20$ | $0.9798$ | $21,372$ | $146.19$ |
| $0.25$ | $0.9682$ | $8,435$ | $91.84$ |
| $0.30$ | $0.9539$ | $3,819$ | $61.80$ |
| $0.35$ | $0.9367$ | $1,594$ | $39.92$ |
| $0.40$ | $0.9165$ | $986$ | $31.40$ |

: Upgraded zero-`libm` ball transfer ($\mu_{\mathrm{top}} = 80{,}000$, 18,020 cells). For $e \le e_{\max}$ ($\gamma \ge \gamma_{\mathrm{lo}}$), (P) holds for all $\lambda \le \lambda_{\mathrm{cov}}$.

Extending $\mu_{\mathrm{top}}$ to $80{,}000$ closes the entire near-ball interval $[99/100, 1]$ without any bridge or compact computation: on $[99/100, 199/200]$ we have $e \le 0.1411 < 0.15$, so $k \le 268.34$ clears the tail start $R_{\mathrm{tail}} = 180$ ($32{,}400 \le 72{,}010$); on $[199/200, 1)$ we have $e \le 0.0999 < 0.10$, so $k \le 282.41$ clears $R_{\mathrm{tail}} = 230$ ($52{,}900 \le 79{,}760$). The lower rows ($e_{\max} \in [0.20, 0.40]$) supply the exact floors met by Band IV of the Carlson bridge on $[0.9200, 0.9900]$.

**P2a and P2b, cylinder floor and coaxial pancake slicing.** Enclosing $E_\gamma$ in the cylinder $D_a \times (-c, c)$ and applying the two-dimensional disk bound of [FLPS23] certifies (P) on 7,987 cells for all $\gamma \in (0, 1]$ and $x = \gamma^{4/3}\lambda \le 12.15$ (minimum relative margin $1.430 \times 10^{-3}$). For $\gamma \le 0.080$, cutting $E_\gamma$ by $K - 1$ coaxial cylinders with Neumann conditions on the cuts and applying elementary Prüfer bounds (`code/polya_3d_oblate_pancake_cert.c`, zero `libm` transcendentals, 0 FMA, byte-identical `-O0 == -O2`) certifies the four bands of Table 4.

| $\gamma$ band | $x$ range | $K$ | Cells | Minimum relative margin |
|---|---|---:|---:|---:|
| $(0, 0.020]$ | $[12.14, 65]$ | 8 | 840 | $1.919 \times 10^{-3}$ |
| $[0.020, 0.045]$ | $[12.14, 44]$ | 6 | 2,478 | $6.131 \times 10^{-6}$ |
| $[0.045, 0.065]$ | $[12.14, 24]$ | 4 | 720 | $5.564 \times 10^{-5}$ |
| $[0.065, 0.080]$ | $[12.14, 16]$ | 3 | 169 | $2.005 \times 10^{-4}$ |

: Certified coaxial Neumann pancake-slicing bands (`results/polya_3d_oblate_pancake_cert.json`).

The last three bands of Table 4 supply the floors $k_{\mathrm{floor}} = \sqrt{x_{\max}}\gamma_{\mathrm{hi}}^{-2/3} \in \{52.42, 30.30, 21.54\}$ met directly by Band 0 of the Carlson bridge on $[0.020, 0.080]$. The first band $(0, 0.020]$ reaches $x = 65$, where it meets the uniform thin-pancake asymptotic tail HF-3 proved next.

**Double-well parity halving and extreme boundary tails.** To close $(0, 1/50]$ uniformly as $\gamma \to 0^+$ (for all $x \ge 65$) and $[99/100, 1)$ uniformly as $\gamma \to 1^-$ (for $k \ge 180$ on $[99/100, 199/200]$ and $k \ge 230$ on $[199/200, 1)$), the asymptotic tail bounds each radial row by its action integral plus explicit remainders controlled by three ingredients: the barrier-top matching constant $H_0$ (`code/polya_3d_oblate_osc_cert.c`), the total-variation certificate (`code/polya_3d_oblate_tv_cert.c`), and the double-well parity-halving multiplier derived in Lemma 4.

```{=latex}
\begin{lemma}[double-well parity-halving slope multiplier]\label{lem:parity}
```

*Fix $m \ge 1$, $c_2 = F^2 > 0$, and an energy $\Lambda \in (t_*, m^2)$ strictly below the angular barrier at $\eta = 0$, so that the angular potential $V_{\mathrm{ang}}(\eta) = m^2/(1 - \eta^2) - c_2\eta^2$ forms two symmetric wells on $(-1, 0)$ and $(0, 1)$ separated by a central barrier around $\eta = 0$. Let $I_{\mathrm{well}}(\Lambda) = \frac{1}{\pi}\int_{\eta_-}^{\eta_+} \sqrt{(\Lambda - V_{\mathrm{ang}}(\eta))_+/(1 - \eta^2)}\,d\eta$ be the single-well angular action, $T_{\mathrm{ang}}(\Lambda) = 2\pi \, dI_{\mathrm{well}}/d\Lambda$ the single-well angular period, and $T_{\mathrm{rad}}(\Lambda) = -2\pi \, dY/d\Lambda$ the radial period on $[0, s_0]$ (for a single radial pass from the focal disk $s = 0$ to $s_0$). Then:*
*(i) For each well-level index $j \ge 0$, the exact even and odd angular eigenvalues $\Lambda_{2j} < \Lambda_{2j+1}$ satisfy $I_{\mathrm{well}}(\Lambda_{2j}) \in [j + 1/2 - \varepsilon_j, j + 1/2 + \varepsilon_j]$ and $I_{\mathrm{well}}(\Lambda_{2j+1}) \in [j + 1/2 - \varepsilon_j, j + 1/2 + \varepsilon_j]$ (with the same single-well phase defect bound $\varepsilon_j$), and the combined two-parity counting function $N_{\mathrm{ang}}(\Lambda) = N_{\mathrm{even}}(\Lambda) + N_{\mathrm{odd}}(\Lambda)$ satisfies $N_{\mathrm{ang}}(\Lambda) = 2 I_{\mathrm{well}}(\Lambda) + O(1)$ with derivative $2 \, dI_{\mathrm{well}}/d\Lambda = T_{\mathrm{ang}}/\pi$.*
*(ii) Summing the radial upper bound $Y(\Lambda)$ over both parity branches $p \in \{\mathrm{even}, \mathrm{odd}\}$ with the parity seam of Section 2, a single-well angular action error $|\delta I_{\mathrm{well}}| \le \varepsilon$ shifts each of the two eigenvalues $\Lambda_{2j}, \Lambda_{2j+1}$ by $|\delta\Lambda| \le (\pi \varepsilon) / (\frac{1}{2} T_{\mathrm{ang}}) = 2\pi\varepsilon / T_{\mathrm{ang}}$, shifting the radial count $Y(\Lambda)$ of each parity branch by at most $(T_{\mathrm{rad}}/(2\pi)) |\delta\Lambda| = (T_{\mathrm{rad}}/T_{\mathrm{ang}})\varepsilon$, and hence shifting the combined even-plus-odd pair count $C_D(2j) + C_D(2j+1)$ by at most*
$$\Delta_{\mathrm{pair}} \le 2 \, \frac{T_{\mathrm{rad}}}{T_{\mathrm{ang}}} \, \varepsilon = M \, \varepsilon, \qquad M = \frac{2 T_{\mathrm{rad}}}{T_{\mathrm{ang}}}. \tag{6.1}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-parity
label: PROVED
-->

```{=latex}
\begin{proof}
```

Because $V_{\mathrm{ang}}(-\eta) = V_{\mathrm{ang}}(\eta)$, every eigenfunction of (2.1) on $(-1, 1)$ is either even ($S'(0) = 0$) or odd ($S(0) = 0$), and restricts to an eigenfunction on the half-interval $(0, 1)$ with Neumann or Dirichlet boundary condition at $\eta = 0$, respectively. Let $\phi_N(\eta; \Lambda)$ and $\phi_D(\eta; \Lambda)$ be the angular Prüfer angles on $[0, 1)$ started from $\phi_N(0) = \pi/2$ and $\phi_D(0) = 0$. Across the barrier $[0, \eta_-]$ where $V_{\mathrm{ang}}(\eta) > \Lambda$, the identical Sturm argument of Lemma 1 shows that $\phi_N$ and $\phi_D$ enter the right well $[\eta_-, \eta_+]$ with $\phi_D(\eta_-) < \phi_N(\eta_-) < \phi_D(\eta_-) + \pi$ (interlacing by strictly less than $\pi$), and by Sturm comparison their phases at the outer turning point $\eta_+$ both match the single-well WKB phase $\pi I_{\mathrm{well}}(\Lambda) - \pi/2$ up to the same barrier-and-turning-point defect $\pi \varepsilon_j$. Thus the $j$-th Neumann eigenvalue $\Lambda_{2j}$ and the $j$-th Dirichlet eigenvalue $\Lambda_{2j+1}$ form one exponentially close pair at $I_{\mathrm{well}} \approx j + 1/2$, proving (i).

For (ii), differentiating $I_{\mathrm{well}}(\Lambda)$ gives $d\Lambda/dI_{\mathrm{well}} = 2\pi / T_{\mathrm{ang}}(\Lambda)$ (since $I_{\mathrm{well}}$ is the half-cycle integral $\frac{1}{\pi}\int_{\eta_-}^{\eta_+}$, whose $\Lambda$-derivative is $\frac{1}{2\pi}\int_{\eta_-}^{\eta_+} q_{\mathrm{ang}}^{-1/2}\,d\eta = T_{\mathrm{ang}}/(2\pi)$). Similarly, the continuous radial action in dimensionless form (2.2') is $Y(\Lambda) = \frac{1}{\pi}\int_0^{s_0} \sqrt{q(s)_+}/\sqrt{1+s^2}\,ds$ (matching (2.2) since $D(r) = F^2(1+s^2)$ and $Q(r) = F^2(1+s^2) q(s)$ with $dr = F\,ds$), which is strictly decreasing with derivative $dY/d\Lambda = -\frac{1}{2\pi}\int \frac{ds}{\sqrt{(1+s^2) q(s)}} = -T_{\mathrm{rad}}(\Lambda)/(2\pi)$. Rather than differentiating any discontinuous integer step count, compare the continuous radial actions over the angular eigenvalue interval between $\Lambda_{p}$ and its target $\Lambda^*$ with $|I_{\mathrm{well}}(\Lambda_p) - I_{\mathrm{well}}(\Lambda^*)| \le \varepsilon$: integrating $\frac{d\Lambda}{dI_{\mathrm{well}}} \cdot (-\frac{dY}{d\Lambda}) = \frac{T_{\mathrm{rad}}(\Lambda)}{T_{\mathrm{ang}}(\Lambda)}$ over the continuous action interval bounds the action displacement $|Y(\Lambda_p) - Y(\Lambda^*)| \le \sup (T_{\mathrm{rad}}/T_{\mathrm{ang}})\varepsilon$, while the discrete staircase jumps are absorbed separately into the fixed ceiling pads ($+1$ / phase defect $\frac{1}{2}$ per parity row). By the parity seam of Section 2, the even angular state $\Lambda_{2j}$ pairs with the single Neumann radial sequence $R'(0) = 0$ and the odd angular state $\Lambda_{2j+1}$ pairs with the single Dirichlet radial sequence $R(0) = 0$ (never both radial sequences per angular state). Summing both continuous parity displacements therefore multiplies the single-branch sensitivity $T_{\mathrm{rad}}/T_{\mathrm{ang}}$ by exactly $2$, yielding $M = 2 T_{\mathrm{rad}}/T_{\mathrm{ang}}$ in (6.1) (rather than $4 T_{\mathrm{rad}}/T_{\mathrm{ang}}$). The azimuthal symmetry $\pm m$ for $m \ge 1$ enters strictly outside the per-sector sum via $\mu_m = 2$ in (2.3).

```{=latex}
\end{proof}
```

Near the radial barrier top, comparing (2.2') with the quartic model $H = -d^2/ds^2 + y^4 - G y^2$ ($y = \tanh(\sqrt{\varepsilon} s)/\sqrt{\varepsilon}$) in `code/polya_3d_oblate_osc_cert.c` (zero `libm` transcendentals, 0 FMA, 257,806 adaptive cells) proves the barrier-top phase bound $\max(|\psi_n|, |1 + \psi_n|) \le 1.5999996637620236$ for $G \in [-1.5, 41]$, $\varepsilon \in [0, 0.0213]$, and $\lambda_n \le 60$, yielding the matching pad $\delta_{\mathrm{match}} \le 0.099051510059841253$ and $H_2 = 2(1 + 2\delta_{\mathrm{match}}) \le 2.3962060402394$. Combined with the zero-`libm` total-variation certificate (`code/polya_3d_oblate_tv_cert.c`), the 30-digit outward-rounded `mpmath.iv` certifier (`code/polya_3d_oblate_hf_iv_cert.py`, `results/polya_3d_oblate_hf_iv_cert.json`) closes:
1. the uniform thin-pancake tail HF-3 on $(0, 1/50]$ for all $x \ge 65$ (44 continuum slabs on $[65, 800]$ plus the uniform $x \ge 800$ tail, worst margin $+1.862 \times 10^{-2}$);
2. the two near-ball asymptotic tails on $[99/100, 199/200]$ for all $k \ge 180$ and on $[199/200, 1)$ for all $k \ge 230$, alongside the ball $m = 0$ row bound up to $X = 45$ (242 eigenvalues, minimum gap $0.2337$) and the non-circular lower bound $I_{\mathrm{cl}} \ge 1.082$.

These two extreme boundary tails join without gap to P2b on $(0, 1/50]$ and to the upgraded zero-`libm` ball transfer P1 on $[99/100, 1)$, completing the proof of Theorems A and M.

# Lean 4 formal assembly and trust boundary {#sec.lean}

The standalone Lean 4 (`v4.36.0`) development in `lean/` [dMU21] uses zero external libraries (no Mathlib), spans seven `.lean` files, and compiles with `lake build` in 0.7 seconds (incremental) with zero warnings, zero `sorry`, zero `native_decide`, and zero custom axioms; `lake env leanchecker --fresh Polya3DOblate` independently rechecks every kernel declaration in 73.9 seconds with exit status 0:

```text
OrderedField.lean    OrderedField class, ExactRat model
WeylCounting.lean    cube_mono, dominating_spheroid_step,
                     backward_march_chain, cell_lemma
LiftedPrufer.lean    angular_integrand_u_mono,
                     radial_integrand_u_mono,
                     right_branch_shift_bound,
                     left_pair_midpoint_bound,
                     airy_eps_derivative_neg,
                     right_branch_prufer_g_bound_core
PillarTransfer.lean  upgraded ball table (mu_top=80000),
                     near-ball closures, bridge overlaps
TailBands.lean       22 lifted-Prufer + 2 near-ball bands
StripCover.lean      25 breakpoints, 875 bridge strips,
                     396,883 steps, 18 low-k, 13 SHA-256
MasterAssembly.lean  polya_3d_oblate_master_assembly,
                     ExactRat consistency witness
Polya3DOblate.lean   root module importing all submodules
```

Checking all 42 exported theorems via `#print axioms` (`lean/axioms_check.txt`) reports only standard Lean core axioms (`propext`, `Classical.choice`, `Quot.sound`), with 32 of the 42 theorems depending on no axioms at all. The master assembly theorem over any ordered field $R$ states that if `Cs : Polya3DOblateCertificates R` supplies the thin-pancake, low-frequency, bridge, lifted-Prüfer tail, near-ball, and unit-ball bounds, then `Cs.N g k <= Cs.C * cube k` holds for all `0 < g <= 1` and all `0 <= k`.

**Trust boundary.** We state the exact verification boundary of each component without overstatement:
- *Kernel-verified in Lean 4:* the ordered-field algebra of $k^3$ monotonicity, the dominating-spheroid step and backward $k$-march induction (`WeylCounting.lean`), the six core algebraic lifted-Prüfer monotonicity, shift, pairing, Airy derivative, and right-branch Prüfer derivative-ratio inequalities (`LiftedPrufer.lean`), the upgraded ball-transfer and seam overlap inequalities (`PillarTransfer.lean`), the 22-band lifted-Prüfer and 2-band near-ball tables (`TailBands.lean`), the 25-breakpoint seam ledger and 13-file SHA-256 table including all four `-O0 == -O2` digest equalities (`StripCover.lean`), and the global case-split assembly (`MasterAssembly.lean`, with a type-level `ExactRat` consistency witness).
- *Certified in standalone zero-`libm` directed-rounding C99:* all seven C99 certifiers (interior lifted-Prüfer tail, 875-strip Carlson bridge, 18-strip low-$k$ closure, ball transfer, cylinder and pancake slicing, barrier-top `osc_cert`, and total-variation `tv_cert`) execute solely with IEEE-754 hardware directed rounding (`+`, `-`, `*`, `/`, `sqrt`), zero `libm` transcendental symbols (audited via `nm -u`), zero FMA instructions (audited via `objdump -d`), and byte-identical output at `-O0` and `-O2`.
- *Certified in 30-digit outward-rounded `mpmath.iv`:* the two extreme boundary asymptotic tails (`HF-3` on $(0, 1/50]$ for $x \ge 65$, and `HF-1/2` on $[99/100, 199/200]$ for $k \ge 180$ and $[199/200, 1)$ for $k \ge 230$) evaluate the boundary budgets of Section 6 in 30-digit outward-rounded interval Python using the zero-`libm` C99 constants from `osc_cert` and `tv_cert`.
- *Analytical and non-formalized steps:* PDE separation of variables, Sturm comparison, $S^2$ stationary phase, Carlson duplication identities, and the Vaaler/Titchmarsh inequalities are proved analytically in Sections 2 to 6 (not formalized in Lean), and the exact-spectrum probe (`probe36`) serves as an independent empirical cross-check. No GPU computation or unverified floating-point count enters any part of the proof.

Every numeric certificate file is bound by its SHA-256 digest to `results/SHA256SUMS.txt` and `lean/Polya3DOblate/StripCover.lean`, so the analytical, numerical, and formal layers remain auditable end to end.

# Reproducibility and verification {#sec.repro}

All eight C99 programs in `code/` (seven zero-`libm` certifiers and the exact-spectrum probe) compile at both `-O0` and `-O2` with `-std=c99 -D_XOPEN_SOURCE=700 -frounding-math -fno-fast-math -ffp-contract=off -mno-fma -fno-builtin` (adding `-fopenmp` for `osc_cert` and `tv_cert`). The build and audit script `code/build_certs.sh` (output archived in `code/build_certs.txt`) confirms zero FMA instructions across all 16 binaries, zero `libm` transcendental symbols across all 14 certifier binaries, full byte-identical regeneration of `polya_3d_oblate_ball_transfer_cert.json`, `polya_3d_oblate_pancake_cert.json`, and `lowk_interior_O0.txt`, live `-O0 == -O2` checks on `osc_cert`, `tv_cert`, `tail_cert`, `bridge_cert`, and `exact_probe`, and runs the independent seam verifier `code/verify_all_seams.py` (`code/verify_all_seams.txt`).

```text
bash code/build_certs.sh build_work
python3 code/verify_all_seams.py
cd lean && lake build
lake env leanchecker --fresh Polya3DOblate
```

The independent verifier `code/verify_all_seams.py` checks all 13 SHA-256 digests against `results/SHA256SUMS.txt` and `lean/Polya3DOblate/StripCover.lean`, confirms `-O0 == -O2` byte identity on all four compiled output pairs, verifies zero-gap $(\gamma, k)$ coverage across all five pillars and all elementary $\gamma$ subintervals of the 875-strip bridge, cross-checks all 24 rows of `lean/Polya3DOblate/TailBands.lean`, verifies 0 violations across the 36-point exact-spectrum probe (317,249 eigenvalues), and writes `results/seam_coverage.json` with `complete_proof: true`.

# Prior work {#sec.prior}

Pólya proved (P) for plane-tiling domains [Pol61]. Filonov, Levitin, Polterovich and Sher proved (P) for Euclidean balls in every dimension [FLPS23] and for planar annuli [FLPS26a], and their Bessel zero bounds power the ball-transfer pillar here. Tang and Wang proved a strict form for bounded simply connected planar domains [TW26]. Companion papers settle three-dimensional prolate spheroids [Per26a] and four-dimensional prolate spheroids [Per26b]. The lifted Prüfer phase architecture of Sections 2 to 5 was inspired by the three-dimensional spheroid work of Wu and Peng [WP26], developed here with self-contained proofs of the barrier-ignoring upper bound, the $S^2$ Fourier-Helmholtz lift across all $m \ge 0$, the exact three-dimensional trapezoidal $m$-sum error bound, the double-well parity-halving multiplier, and zero-`libm` Carlson elliptic-integral certification [Car95]. Exponential-sum and trigonometric-majorant ingredients follow Titchmarsh [Tit86], Vaaler [Vaa85], and Olver [Olv74]; special-function and conformal inequalities follow Anderson, Vamanamurthy and Vuorinen [AVV97] and Watson [Wat44]; and the formal assembly uses Lean 4 [dMU21]. Recent preprints on Pólya inequalities for related families include Baur [Bau26a, Bau26b], Dai and Sun [DS26a, DS26b], Dai and Zhao [DZ26], Filonov, Levitin, Polterovich and Sher [FLPS26b], Li [Li26a, Li26b, Li26c], and Liu and Zhang [LZ26].

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/polya-3d-oblate-spheroids (DOI: 10.5281/zenodo.25262622). The repository contains:

- `code/`: seven zero-`libm` directed-rounding C99 certifiers (lifted-Prüfer tail, Carlson bridge, low-$k$ interior closure, upgraded ball transfer, cylinder/pancake slicing, barrier-top `osc_cert`, and total-variation `tv_cert`), the exact-spectrum probe, the extreme-boundary `mpmath.iv` certifier `polya_3d_oblate_hf_iv_cert.py`, `build_certs.sh`, `verify_all_seams.py`, and `make_figures.py`.
- `results/`: all 13 certified result files (including four byte-identical `-O0`/`-O2` pairs for `tail_22`, `bridge_875`, `lowk_interior`, and `probe36`), `SHA256SUMS.txt`, and `seam_coverage.json`.
- `lean/`: the standalone Lean 4 (`v4.36.0`) development (`Polya3DOblate`, seven submodules, 42 axiom-checked theorems, zero `sorry`, zero `native_decide`) and archived `axioms_check.txt`.
- `intro/`: a plain-language companion introduction with figures.

All artifacts in `code/`, `results/`, and `lean/` are reproducible on a standard multicore CPU with a C99 compiler, Python 3, and Lean 4.

# Concluding remarks {#sec.concluding}

We have established Pólya's Dirichlet eigenvalue inequality $N_D(E_\gamma, \lambda) \le \frac{2}{9\pi}\lambda^{3/2}$ unconditionally for every three-dimensional oblate spheroid $E_\gamma$ ($\gamma \in (0, 1]$) and every energy $\lambda \ge 0$. By combining the exact $S^2$ Fourier-Helmholtz lifted Prüfer identity, pointwise algebraic $u$-monotonicity, zero-`libm` Carlson symmetric elliptic integrals, an explicit three-dimensional trapezoidal $m$-sum bound, and complete proofs of the radial barrier upper bound and double-well parity-halving multiplier, the entire interior closure executes in minutes on a CPU with zero GPU compute, zero `libm` transcendental calls, zero FMA instructions, byte-identical `-O0 == -O2` outputs, and a standalone Lean 4 assembly verified by `leanchecker`.

# Acknowledgements {#sec.acknowledgements .unnumbered}

We are grateful to Nikolay Filonov, Michael Levitin, Iosif Polterovich and David Sher for their Euclidean ball theorem and Bessel zero bounds [FLPS23], and to P. Wu and Q. Peng [WP26] whose lifted Prüfer phase architecture inspired the lifted reduction developed here.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic), Gemini (Google), and the open-weight models gpt-oss-120b (OpenAI) and Qwen3-Coder-Next (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, C99 and Lean 4 code, checks, figures, literature search and drafting.

# References {#sec.references .unnumbered}

\setlength{\parskip}{0.5\baselineskip}

[AVV97] G. D. Anderson, M. K. Vamanamurthy, M. Vuorinen, "Conformal Invariants, Inequalities, and Quasiconformal Maps", Wiley, New York, 1997.

[Bau26a] M. Baur, "Exact eigenvalue counts for the disk", arXiv:2611.38739 (2026).

[Bau26b] M. Baur, "Exact Weyl formula for rectifiable Jordan domains", arXiv:2612.01944 (2026).

[Car95] B. C. Carlson, "Numerical computation of real or complex elliptic integrals", Numer. Algorithms 10 (1995), 13-26. https://doi.org/10.1007/BF02198293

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

[Per26a] M. Perreault, "Pólya's Conjecture for the Dirichlet Laplacian on Three-Dimensional Prolate Spheroids", Zenodo, 2026. https://doi.org/10.5281/zenodo.25026359

[Per26b] M. Perreault, "Pólya's Conjecture for the Dirichlet Laplacian on Four-Dimensional Prolate Spheroids", Zenodo, 2026. https://doi.org/10.5281/zenodo.25105974

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[Pol61] G. Pólya, "On the eigenvalues of vibrating membranes", Proc. London Math. Soc. (3) 11 (1961), 419-433. https://doi.org/10.1112/plms/s3-11.1.419

[Tit86] E. C. Titchmarsh, "The Theory of the Riemann Zeta-Function", 2nd ed., Oxford University Press, Oxford, 1986.

[TW26] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026).

[Vaa85] J. D. Vaaler, "Some extremal functions in Fourier analysis", Bull. Amer. Math. Soc. (N.S.) 12 (1985), 183-216. https://doi.org/10.1090/S0273-0979-1985-15349-2

[Wat44] G. N. Watson, "A Treatise on the Theory of Bessel Functions", 2nd ed., Cambridge University Press, Cambridge, 1944.

[Wey11] H. Weyl, "Über die asymptotische Verteilung der Eigenwerte", Nachr. Kgl. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1911), 110-117.

[WP26] P. Wu, Q. Peng, "Pólya's Conjecture for Dirichlet and Neumann Eigenvalues of All Three-Dimensional Spheroids", v1.1.0, GitHub repository, 2026. \
https://github.com/zxcipo753/polya-conjecture-3d-spheroids-dirichlet-neumann

\newpage

# Version history {#sec.history .unnumbered}

**Version 2.0 (19 December 2026).** Replaced the entire 2,133,629-rectangle GPU compact closure (58.3 hours on an A100) and the interior Python high-frequency tail with standalone zero-`libm` directed-rounding C99 lifted-Prüfer and Carlson elliptic-integral certifiers (22 lifted-Prüfer tail bands on $[0.0200, 0.9900]$ lowering peak $R_{\mathrm{tail}}$ from 1021 to 740, 875 Carlson bridge strips taking 7.2 minutes at `-O2` on a four-core CPU with global normalized slack floor $+0.00740$, and 18 low-frequency strips closing $[0.0800, 0.9200] \times (0, 20]$), extended zero-`libm` ball transfer to $\mu_{\mathrm{top}} = 80{,}000$ to close $[0.9900, 1]$ directly without compact strips, added a 36-point exact-spectrum cross-check (317,249 eigenvalues, zero violations), proved in full the radial barrier-ignoring upper bound (Lemma 1), the 3D $S^2$ Fourier-Helmholtz lifted Prüfer theorem (Theorem 1), the exact 3D Weyl cancellation and trapezoidal $m$-sum bound (Lemma 3), the all-$k$ lifted-Prüfer tail (Theorem B), and the double-well parity-halving multiplier $M = 2 T_{\mathrm{rad}}/T_{\mathrm{ang}}$ (Lemma 4), corrected the overstated trust-boundary statement of version 1.0.2 with an explicit component-by-component trust boundary, upgraded the Lean 4 assembly (`LiftedPrufer.lean`, `TailBands.lean`, `StripCover.lean`, 42 axiom-checked theorems verified by `leanchecker --fresh`), and regenerated all figures and both PDFs.

**Version 1.0.2 (16 December 2026).** The repository link is added to the citation file, and the version line now gives the concept DOI. No theorem, constant or threshold changed.

**Version 1.0.1 (16 December 2026).** Concept DOI stamped.

**Version 1.0 (15 December 2026).** First public version.
