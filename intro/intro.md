---
title: "Can a flattened drum outrun its volume? An introduction to Pólya's conjecture on oblate spheroids"
description: "A plain-language companion introduction to Pólya's Conjecture for Three-Dimensional Oblate Spheroids."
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
header_title: "Can a flattened drum outrun its volume?"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** This companion introduction explains the ideas behind *Pólya's Conjecture for Three-Dimensional Oblate Spheroids*: what changes when a ball is squashed into a lens or a pancake instead of stretched into a cigar, how a lifted phase identity and elliptic-integral bridge cover every shape and every frequency on a standard CPU, and why every number in the proof can be independently verified.

**Keywords.** Pólya conjecture; drum eigenvalues; oblate spheroids; Weyl volume law; separation of variables; pancake limit; certified computation; Lean 4.

*Version 2.0, 2026-12-19. Concept DOI: https://doi.org/10.5281/zenodo.25262622. This text is licensed under CC BY 4.0.*

# The question {#sec.question}

Strike a drum and it sounds a fundamental tone and a ladder of overtones. Mathematically, the drum is a bounded domain $\Omega$ clamped at its edge, and the squared frequencies are the eigenvalues
$$0<\lambda_1\le\lambda_2\le\lambda_3\le\cdots$$
of the Dirichlet Laplacian: $-\Delta u=\lambda u$ in $\Omega$ and $u=0$ on the boundary. The same question makes sense for a three-dimensional resonator, such as a cavity filled with air.

Write $N(\lambda)$ for the number of eigenvalues at most $\lambda$. Weyl proved in 1911 [Wey11] that for large $\lambda$ the count depends only on the volume:
$$N(\lambda)\approx W(\lambda)=\frac{\omega_d\,|\Omega|}{(2\pi)^d}\,\lambda^{d/2},$$
where $\omega_d$ is the volume of the unit ball in dimension $d$. In 1954 Pólya asked whether this volume law is also a ceiling [Pol54]:
$$N(\lambda)\le W(\lambda)\qquad\text{for every }\lambda\ge0.$$
He proved it for domains that tile the plane [Pol61]. Filonov, Levitin, Polterovich and Sher proved it for balls in every dimension [FLPS23], and companion work settles every three-dimensional prolate spheroid [Per26a]. In the plane, Tang and Wang proved a strict form for every bounded simply connected domain [TW26]. For general three-dimensional domains, the conjecture remains open.

# The shapes {#sec.shapes}

An oblate spheroid is a ball squashed along one axis: a lentil, a lens, and in the limit a thin pancake. After rescaling to the volume of the unit ball, each one is described by a single number $\gamma$ between 0 and 1, the ratio of its short axis to its long axis. At $\gamma=1$ it is the ball; as $\gamma$ falls toward 0 it spreads into a disk of radius $\gamma^{-1/3}$ and thickness $2\gamma^{2/3}$.

\begin{figure}[H]
\centering
\includegraphics[width=0.92\linewidth]{figures/fig1_shapes.pdf}
\caption{Four oblate spheroids of equal volume, from the ball ($\gamma=1$) to a flat pancake ($\gamma=0.12$), drawn in cross-section.}
\end{figure}

Figure 1 shows four cross-sections side by side, all with the same enclosed volume. On the left is a circle, the ball. Moving right, each shape is wider and flatter than the one before: a gentle lens at $\gamma=0.6$, a flattened lens at $\gamma=0.3$, and on the far right a long thin ellipse at $\gamma=0.12$, about twice as wide as the ball and only a quarter as tall.

Two features make the squashed family harder than the stretched one. First, near the flat focal disk inside the spheroid a vibration can tunnel across an internal barrier, giving the radial equation a double well. Second, in a thin pancake the modes come in near-identical even and odd pairs, one for each way of fitting a half wave across the thickness; the count has to stay below the ceiling uniformly as the pancake gets thinner, where no fixed finite grid can reach.

# The result {#sec.result}

The paper proves Pólya's inequality
$$N(\lambda)\le\frac{2}{9\pi}\,\lambda^{3/2}$$
for every frequency $\lambda = k^2 \ge 0$ on every three-dimensional oblate spheroid, from the flattest pancake to the ball. Here $\gamma$ is the axis ratio, so that $\gamma$ near $0$ is a thin pancake and $\gamma=1$ is the ball, and the spheroid is scaled to the volume of the unit ball.

At low frequencies ($\gamma^{4/3}\lambda\le12.15$) and at high frequencies ($k = \sqrt{\lambda}\ge 740$), the inequality holds for every shape by analysis with certified interval bounds. Between those thresholds, a lifted phase identity and symmetric elliptic-integral bridge close the entire interior on an ordinary multicore CPU in minutes, with zero GPU computation.

# Five pillars {#sec.pillars}

The proof covers the quarter plane of shapes $\gamma$ and frequencies $k = \sqrt{\lambda}$ with five interlocking pillars, as in the prolate case [Per26a].

1. **Thin pancake pillar ($\gamma \le 0.02$).** Cutting a very flat spheroid into coaxial rings with Neumann conditions handles frequencies up to $x = \gamma^{4/3}\lambda = 65$, where it meets a uniform thin-pancake high-frequency tail.
2. **All-$k$ lifted-Prüfer tail ($0.02 \le \gamma \le 0.99$).** An exact Fourier-Helmholtz identity on the sphere $S^2$, inspired by Wu and Peng [WP26], pairs near-degenerate even and odd modes with zero $+1/2$ loss and certifies Pólya's bound for all $k \ge R_{\mathrm{tail}}(\gamma)$ across 22 contiguous bands peaking at $R_{\mathrm{tail}} = 740$.
3. **Carlson elliptic-integral bridge ($0.02 \le \gamma \le 0.99$).** Below the lifted-Prüfer tail, 875 dominating-spheroid strips use monotonicity-bounded Carlson elliptic integrals [Car95] to march backward in $k$ in 396,883 steps, joined at $k = 20$ on $[0.08, 0.92]$ to 18 low-frequency strips that reach zero eigenvalues.
4. **Near-ball pillar ($\gamma \ge 0.99$).** Enclosing nearly spherical oblate spheroids inside a slightly larger ball transfers the Euclidean ball bound [FLPS23] directly up to $k = 268.3$ on $[0.99, 0.995]$ and $k = 282.4$ on $[0.995, 1]$, strictly clearing both near-ball tails ($k \ge 180$ and $k \ge 230$).
5. **Seams and Lean 4 assembly.** An independent script checks every boundary seam and SHA-256 digest, and a standalone Lean 4 development verifies the algebraic lifted-Prüfer inequalities, tables, and global case split with zero external libraries.

Figure 2 maps how these five pillars tile the entire $(\gamma, k)$ plane without gaps.

\begin{figure}[H]
\centering
\includegraphics[width=0.92\linewidth]{figures/fig2_pillars.pdf}
\caption{The five pillars on the plane of aspect ratio $\gamma$ and frequency $k = \sqrt{\lambda}$, showing the pancake floor, low-frequency strips, 875 Carlson bridge strips, 22 lifted-Prüfer tail bands, and ball transfer.}
\end{figure}

Figure 2 displays the full cover across $\gamma \in (0, 1]$ and $k > 0$. On the far left ($\gamma \le 0.02$), gray pancake slicing meets the blue thin tail directly. Across $[0.02, 0.99]$, teal low-frequency strips ($k \le 20$) and orange ball-transfer stairs feed into 875 green Carlson bridge strips marching up to the solid navy tail curve, which peaks at $k = 740$ near $\gamma = 0.45$. Above $\gamma = 0.99$, orange ball transfer overlaps the blue near-ball tails directly all the way to the unit ball $\gamma = 1$.

# Trusting the numbers {#sec.trust}

Every C99 certifier in the proof uses hardware IEEE-754 directed rounding with only $+, -, \times, \div, \sqrt{\ }$, zero `libm` transcendental calls, and zero fused multiply-add instructions. All programs are compiled at both `-O0` and `-O2` and verified to produce byte-identical outputs; the entire 875-strip interior bridge reproduces in 7.2 minutes at `-O2` on a four-core CPU. As an independent check against the true spectrum, a 36-point eigenvalue probe verifies 317,249 exact Dirichlet eigenvalues against the certified lifted-Prüfer bound with zero violations. The standalone Lean 4 project (`v4.36.0`) records every SHA-256 digest, proves the core algebraic lifted-Prüfer lemmas, checks the 25-breakpoint seam cover, and passes `leanchecker --fresh` with standard core axioms only.

# Closing {#sec.closing}

Together with the companion prolate spheroid result [Per26a], Pólya's Dirichlet eigenvalue inequality is established unconditionally for every spheroid of revolution in three dimensions, verified end to end on standard CPU hardware with directed-rounding interval arithmetic and a standalone Lean 4 assembly.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Nikolay Filonov, Michael Levitin, Iosif Polterovich and David Sher for their Euclidean ball theorem and Bessel zero bounds [FLPS23], and to P. Wu and Q. Peng [WP26] whose lifted Prüfer phase architecture inspired the lifted reduction developed here.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic), Gemini (Google), and the open-weight models gpt-oss-120b (OpenAI) and Qwen3-Coder-Next (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

The full argument, with every proof, constant, certificate and the Lean statement, is in the accompanying research paper, `polya-3d-oblate-spheroids.pdf` (source `paper.md`).

# References {#sec.refs .unnumbered}

[Car95] B. C. Carlson, "Numerical computation of real or complex elliptic integrals", Numer. Algorithms 10 (1995), 13-26. <https://doi.org/10.1007/BF02198293>

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169. <https://doi.org/10.1007/s00222-023-01198-1>

[Per26a] M. Perreault, "Pólya's Conjecture for the Dirichlet Laplacian on Three-Dimensional Prolate Spheroids", Zenodo, 2026. <https://doi.org/10.5281/zenodo.25026359>

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[Pol61] G. Pólya, "On the eigenvalues of vibrating membranes", Proc. London Math. Soc. (3) 11 (1961), 419-433. <https://doi.org/10.1112/plms/s3-11.1.419>

[TW26] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026).

[Wey11] H. Weyl, "Über die asymptotische Verteilung der Eigenwerte", Nachr. Kgl. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1911), 110-117.

[WP26] P. Wu, Q. Peng, "Pólya's Conjecture for Dirichlet and Neumann Eigenvalues of All Three-Dimensional Spheroids", v1.1.0, GitHub repository, 2026. \
<https://github.com/zxcipo753/polya-conjecture-3d-spheroids-dirichlet-neumann>
