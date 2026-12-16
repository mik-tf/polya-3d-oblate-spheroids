---
title: "Can a flattened drum outrun its volume? An introduction to Pólya's conjecture on oblate spheroids"
description: "A plain-language companion introduction to Pólya's Conjecture for Three-Dimensional Oblate Spheroids."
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
header_title: "Can a flattened drum outrun its volume?"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** This companion introduction explains the ideas behind *Pólya's Conjecture for Three-Dimensional Oblate Spheroids*: what changes when a ball is squashed into a lens or a pancake instead of stretched into a cigar, how five pillars cover every shape and every frequency, and why the numbers can be trusted.

**Keywords.** Pólya conjecture; drum eigenvalues; oblate spheroids; Weyl volume law; separation of variables; pancake limit; certified computation; Lean 4.

*Version 1.0, 2026-12-16. Concept DOI of the paper: https://doi.org/10.5281/zenodo.25262622. This text is licensed under CC BY 4.0.*

# The question {#sec.question}

Strike a drum and it sounds a fundamental tone and a ladder of overtones. Mathematically, the drum is a bounded domain $\Omega$ clamped at its edge, and the squared frequencies are the eigenvalues
$$0<\lambda_1\le\lambda_2\le\lambda_3\le\cdots$$
of the Dirichlet Laplacian: $-\Delta u=\lambda u$ in $\Omega$ and $u=0$ on the boundary. The same question makes sense for a three-dimensional resonator, such as a cavity filled with air.

Write $N(\lambda)$ for the number of eigenvalues at most $\lambda$. Weyl proved in 1911 that for large $\lambda$ the count depends only on the volume:
$$N(\lambda)\approx W(\lambda)=\frac{\omega_d\,|\Omega|}{(2\pi)^d}\,\lambda^{d/2},$$
where $\omega_d$ is the volume of the unit ball in dimension $d$. In 1954 Pólya asked whether this volume law is also a ceiling [Pol54]:
$$N(\lambda)\le W(\lambda)\qquad\text{for every }\lambda\ge0.$$
He proved it for domains that tile the plane [Pol61]. Filonov, Levitin, Polterovich and Sher proved it for balls in every dimension [FLPS23], and it is now known for every three-dimensional prolate spheroid [Per26]. In the plane, Tang and Wang proved a strict form for every bounded simply connected domain [TW26]. For general domains, and in particular in three dimensions, it is still open.

# The shapes {#sec.shapes}

An oblate spheroid is a ball squashed along one axis: a lentil, a lens, and in the limit a thin pancake. After rescaling to the volume of the unit ball, each one is described by a single number $\gamma$ between 0 and 1, the ratio of its short axis to its long axis. At $\gamma=1$ it is the ball; as $\gamma$ falls to 0 it spreads into a disk of radius $\gamma^{-1/3}$ and thickness $2\gamma^{2/3}$.

\begin{figure}[H]
\centering
\includegraphics[width=0.92\linewidth]{figures/fig1_shapes.pdf}
\caption{Four oblate spheroids of equal volume, from the ball ($\gamma=1$) to a flat pancake ($\gamma=0.12$), drawn in cross-section.}
\end{figure}

Figure 1 shows four cross-sections side by side, all with the same enclosed volume. On the left is a circle, the ball. Moving right, each shape is wider and flatter than the one before: a gentle lens at $\gamma=0.6$, a flattened lens at $\gamma=0.3$, and on the far right a long thin ellipse at $\gamma=0.12$, about twice as wide as the ball and only a quarter as tall.

The question is whether Pólya's ceiling holds for every one of these shapes at every frequency. Two features make the squashed family harder than the stretched one. First, near the flat focal disk inside the spheroid a vibration can tunnel from one side to the other, so the radial count has a double well. Second, in a thin pancake the modes come in near-identical even and odd pairs, one for each way of fitting a half wave across the thickness; the count has to stay below the ceiling uniformly as the pancake gets thinner, where no fixed grid of computations can reach.

# The result {#sec.result}

The paper proves Pólya's inequality
$$N(\lambda)\le\frac{2}{9\pi}\,\lambda^{3/2}$$
for every frequency on every oblate spheroid, from the flattest pancake to the ball. Here $\gamma$ is the axis ratio, so that $\gamma$ near $0$ is a thin pancake and $\gamma=1$ is the ball, and the spheroid is scaled to the volume of the unit ball.

The proof is partly analytic and partly computer-assisted. At low frequencies, $\lambda\le12.15\,\gamma^{-4/3}$, and at high frequencies, $\lambda\ge1021^2$, it holds for every shape by analysis with certified constants. In between lies a bounded region, cut into twenty-eight boxes of shape and frequency, and every box is certified by a computation that is rechecked in exact arithmetic.

# Five pillars {#sec.pillars}

The proof covers the quarter plane of shapes $\gamma$ and frequencies $\lambda$ with five pillars, as in the prolate case [Per26].

1. **A floor.** At low frequency the count is small. Faber-Krahn handles the very first tone, a transfer from the ball handles shapes close to the ball, and slicing the spheroid into thin cylinders or slabs handles the pancakes.
2. **A tail.** At high frequency the Laplacian separates in spheroidal coordinates, and each mode is a product of a radial, an angular and a rotational factor. Counting zeros of the radial factor by its phase, with constants certified in interval arithmetic, gives the ceiling above an explicit frequency $R_{\rm tail}(\gamma)^2$.
3. **A compact closure.** Between the floor and the tail lies a bounded region. It is covered by rectangles in the plane of $\gamma$ and $\sqrt\lambda$, and on each rectangle a monotone cell lemma bounds the count at one corner. A GPU checks the rectangles and an independent program rechecks every one in exact rational arithmetic.
4. **Seams.** A separate check confirms that the floor, the tail and the rectangles meet with no gaps.
5. **A Lean assembly.** A small Lean 4 development, with no external library, checks that the pieces together cover every shape and every frequency.

\begin{figure}[H]
\centering
\includegraphics[width=0.92\linewidth]{figures/fig2_pillars.pdf}
\caption{The pillars on the plane of shape $\gamma$ and frequency $\lambda$, both on logarithmic scales. Green columns are the twenty-eight certified boxes.}
\end{figure}

Figure 2 is a map. The horizontal axis is the shape, from the thin pancake on the left to the ball on the right; the vertical axis is the frequency. A gray band along the bottom is the floor; it is high on the pancake side and falls toward the ball. A blue band across the top is the tail, starting near a million in the middle and lower near both ends. Between them, green columns fill the map from $\gamma=0.02$ all the way to the ball: these are the twenty-eight certified boxes. One very narrow column next to the ball, between $\gamma=0.99$ and $\gamma=0.995$, is too thin to see at this scale; it is closed by a transfer from the ball instead of a box, and the research paper shows it in a zoom.

# Trusting the numbers {#sec.trust}

The twenty-eight certified boxes contain 2,133,629 rectangles. Every rectangle has a margin, the gap between the count and the ceiling, written as an exact fraction; the smallest margins shrink from about $4\times10^{-2}$ on the pancake side to about $1.2\times10^{-3}$ for $\gamma$ between $0.85$ and $0.9$, and rise again toward the ball, but all are positive. Each certificate carries a SHA-256 digest of its contents, and a short C program with its own exact integer arithmetic reads every certificate again, checks its digest and recomputes every margin. The Lean development records each certified box by its endpoints, its margin and its digest, checks that the boxes tile the plane in order with no gaps, and checks every recorded margin by direct computation. The GPU run was repeated on an ordinary processor at 112 sample points, with and without compiler optimisation, and the three gave identical results.

# What next {#sec.next}

With the prolate case [Per26], Pólya's inequality now holds for every spheroid of revolution in three dimensions. The same method should extend to other families of shapes that separate in known coordinates, such as general ellipsoids with three different axes, although the separated equations there are harder.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Nikolai Filonov, Michael Levitin, Iosif Polterovich and David Sher, whose proof for Euclidean balls [FLPS23] is the starting point of this work.

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic), Gemini (Google), and the open-weight models gpt-oss-120b (OpenAI) and Qwen3-Coder-Next (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

The full argument, with every constant, certificate and the Lean statement, is in the accompanying research paper, `polya-3d-oblate-spheroids.pdf` (source `paper.md`).

# References {#sec.refs .unnumbered}

[FLPS23] N. Filonov, M. Levitin, I. Polterovich, D. A. Sher, "Pólya's conjecture for Euclidean balls", Invent. Math. 234 (2023), 129-169. <https://doi.org/10.1007/s00222-023-01198-1>

[Per26] M. Perreault, "Pólya's Conjecture for the Dirichlet Laplacian on Three-Dimensional Prolate Spheroids", 2026. <https://github.com/mik-tf/polya-3d-prolate-spheroids>, <https://doi.org/10.5281/zenodo.25026359>

[Pol54] G. Pólya, "Mathematics and Plausible Reasoning", Princeton University Press, Princeton, 1954.

[Pol61] G. Pólya, "On the eigenvalues of vibrating membranes", Proc. London Math. Soc. (3) 11 (1961), 419-433. <https://doi.org/10.1112/plms/s3-11.1.419>

[TW26] Q. Tang, Z. Wang, "Strict Dirichlet Pólya Inequality for Simply Connected Planar Domains", arXiv:2610.13139 (2026).
