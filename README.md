# Sharp noise bounds for local monitoring and feedback across coupling settings

**Amos Poznanski** · Lean 4.36.0 · Mathlib v4.36.0 · Apache-2.0

How close can the determinant of a force covariance stay to its local lower
limit as the coupling changes? At a single setting the scaled matrix $2I$
achieves the limit with half trace 2. A fixed monitor faces stronger
constraints. For example, cap the normalized determinant readout at 1.001.
At coupling 4 the smallest possible half trace is about **12.89655** if
the cap holds at 1, 2 and 4. Requiring a gain product at most one raises
the minimum to **33.62956**, even if only 1 and 4 are tested.

The nine statements in [Challenge.lean](Challenge.lean) give the full
mathematical claims. [Solution.lean](Solution.lean) assembles their proofs.
The first two concern fixed monitors. The others allow a separate response for
each value of a finite control record. All quantities are dimensionless.

## Fixed monitors

At one setting let

$$
S=\begin{pmatrix}p&e\\e&x\end{pmatrix}
 +\begin{pmatrix}y&f\\f&q\end{pmatrix},
\qquad x,y>0,\quad px-e^2\ge1,\quad qy-f^2\ge1 .
$$

Write $V=\operatorname{tr}(S)/2$ and $N=\sqrt{\det S}/2$.
The cap $\det S\le4+E^2$ corresponds to $N\le m$ with
$E=2\sqrt{m^2-1}$. On changing the coupling from 1 to $k$, use
$kx,ky,a+ku,b+kv$ for the two powers and the two cross entries.
The six real numbers $x,y,a,b,u,v$ are fixed. The remaining diagonals may
vary subject to their local floors. The product of self gains is $uv/(xy)$.
The sign of each slope depends on the force convention.

| Theorem in NoiseBounds | Settings sufficient for the lower bound | Hypotheses | Minimum of $V$ at 4 |
|---|---|---|---|
| unrestrictedOptimum | 1, 2, 4 | $E>0$, $52325E^2\le464$ | $V_*(E)$ below |
| gainLimitedOptimum | 1, 4 | $0<E\le1/5$, $uv\le xy$ | $3/E+13E/12$ |

$$
V_*(E)=\frac{4+25E^2+\sqrt{16+1160E^2+289E^4}}{8E}.
$$

Each theorem combines a universal lower bound with one feasible monitor
attaining it under the cap for **every** $1\le k\le4$. The proof permits
unequal inputs. It does not impose symmetry on competitors. The cap ranges
are sufficient ranges for the proofs. No assertion is made about maximality
of those ranges.

### How the converse works

Set $w=\sqrt{xy}$ at a single setting. Expanding at the local determinant
floors gives

$$
 (\det S-4)w^2\ge(e-f)^2+(1+ef-w^2)^2.
$$

Put $r=(e+f)/2$, $d=(e-f)/2$ and $F(r,w)=1+r^2-w^2$.
The right side equals $4d^2+(F-d^2)^2$. When $Ew\le2$ this forces
$F\le2$ and then $|F|\le Ew$. The trace obeys $Vw\ge w^2+1+r^2$
in that regime. The weaker inequality $V\ge2w-E$ holds without a size
condition. Thus a large weak-setting power cannot defeat the lower bound.

For the unrestricted problem write $z$ for the weak-setting power and
$r_1,r_2,r_4$ for the half cross entries. Affinity gives $r_4=3r_2-2r_1$.
With $F_k=F(r_k,kz)$ the cancellation

$$
8F_1-6F_2+F_4=3\bigl(1+(2r_1-r_2)^2\bigr)
$$

controls the smallest feasible $z$. The comparison in
[Frontier](Solution/Frontier.lean) bounds the strong-setting cross entry
as $z$ increases. [Optimal](Solution/Optimal.lean) handles the arbitrary
local mismatch and either sign of the middle cross entry.

For attainment choose $0<s\le2/5$ solving
$4s^2(1+s^2)=E^2(81+17s^2)$, put $Z=(1+s^2)/(8E)$ and
$U=9(1+s^2)/(16s)$. Use equal powers $Z$, cross entries $kU-s$ and
minimal local diagonals. The upper and lower residuals factor as multiples
of $(k-1)(k-4)$ and $(k-2)^2$. [Contact](Solution/Contact.lean) proves
that the parameter exists throughout the stated range and derives the root.

For restricted gains the mismatch terms constrain how fast the absolute
half cross entry can change. [Restricted](Solution/Restricted.lean) proves
$Ez\ge3(1+25E^2/36)/8$. Use the global trace inequality at 4.
The symmetric construction takes equality in this bound on $Ez$ and
uses cross entries $kz-5E/6$. Both effective gains are one.
[Settings](Solution/Settings.lean) supplies the matrix witnesses.

## Matched records

Here $R>0$ is a ratio of two couplings. A record value selects a common
response at the two settings. Powers scale by $R$ and intercepts and
gains are fixed conditional on that value. Record probabilities $p_i,q_i$
may differ across settings. They sum to one separately. Each list position
is one atom. The witnesses include a response at both settings even when
one weight vanishes. We pool **matrices** using these weights and compute
$N$ afterwards. In Lean, A, B and C are the half trace, half diagonal
difference and cross entry of each matrix.

**twoSettingMean.** For a single matched response with gains $g,h$ and
readouts $n,m$, the following holds even with different local slacks.

$$
R(n+m)^2\ge 4R+(1-gh)(R-1)^2 .
$$

The proof compares the two residual vectors from the determinant expansion,
adding a common third coordinate before using the triangle inequality.

**recordOverlap.** If the gain products are at most $G\le1$, put
$c=\sqrt{1+(1-G)(R-1)^2/(4R)}$ and $\alpha=\sum_i\min(p_i,q_i)$.
A common cap $M$ on the two pooled readouts must satisfy

$$
 M\ge 1+\alpha(c-1).
$$

The common mass at each record pays the two-setting cost. The remaining
mass pays at least the one-setting floor. The determinant readout of a
pooled positive matrix dominates the weighted average of readouts.
[Pooled](Solution/Pooled.lean) proves this directly for finite sums.

## Fourfold example

**decisionBound.** For zero gains, $R=4$ and $M=1001/1000$, the overlap
is at most $1/250$. With equally probable settings the best success
probability on the complete record is $\sum_i\max(p_i,q_i)/2$, since one
chooses the more likely setting at each record. Lean proves that this
expression is at least $499/500$. This concerns the full record on which
the response depends. A partial readout need not meet that threshold.

**overlapSharp.** Every overlap $\alpha\in[0,1]$ is realized by three
records with laws $(\alpha,1-\alpha,0)$ and $(\alpha,0,1-\alpha)$.
Use balanced powers $1/2,1,1/4$ at the weak setting, zero cross entries and
saturated local floors. Both pooled readouts equal $1+\alpha/4$.
In particular $\alpha=1/250$ attains the decision threshold.

**unitGainEscape.** The same cap allows a single fixed response under
unit gains. At $w=12,48$ choose $x=y=e=f=w$ and $p=q=w+1/w$.
Then $N^2=1+1/(4w^2)$ while $V=2w+1/w$ exceeds 24 and 96 respectively.
The Lean statement exhibits both matrices. A one-valued record can select
this response at both settings. No identification is required in this case.

## Zero gain

**scalarReduction.** At zero gains the cross entries are constant. The same
$w>0$ gives lower bounds $(w+1/w)/2$ and $(Rw+1/(Rw))/2$ on the two
conditional readouts. One can take $w=\sqrt{xy}/((1+e^2)(1+f^2))^{1/4}$.

**zeroGainFidelity.** With $F=\sum_i\sqrt{p_iq_i}$, the pooled cap satisfies
$4RM^2\ge4R+(R-1)^2F^2$. The proof combines the scalar reduction, a
weighted arithmetic-geometric mean inequality and a finite triangle
inequality. This is classical root fidelity between probability laws.

## Physical interpretation and prior work

The abstract matrices describe one real spectral bin with independent
local sources in common coordinates. A controlled implementation could
vary a calibrated response coefficient, estimate both diagonal spectra
and their cross spectrum, and test the trace minimum when the determinant
caps are satisfied. To apply the fixed-monitor theorem one must separately
justify the fixed powers, intercepts and slopes. To use the decision result
one must account for every setting-dependent control path. Retuning outside
the specified record invalidates that inference.

[Miki, Li, Ma, Liu and Chen](https://arxiv.org/abs/2611.17642), equations
29–33, 58–60 and 92, motivate the force prescriptions, the determinant floor
and the question of what persists when the configuration changes. A fixed
microscopic rate alone need not fix our normalized coordinates. The
unrestricted witness uses a gain product above one. Realizing that witness
with a particular deterministic gravitational response is a separate
physical problem. No dynamical stability, universal heating cost, necessity
of quantized gravity or experimental observation is inferred here.

[Alsan](https://arxiv.org/abs/1301.5258), Theorem 1 at parameter one,
provides an information-theoretic precedent for the fidelity step.
The contributions proposed here are the model-specific sharp trace
optima and the matched-response comparison with explicit constructions.
Historical priority remains open. General-channel extrema, a complete
classification of measurements and a minimax formula for prescribed
record laws are outside the registered targets.

## Provenance and verification

Amos Poznanski directed the questions and the sequence of investigations.
OpenAI Codex provided substantial AI assistance in derivation, review,
Lean implementation and writing. Earlier QFON searches assisted with
cancellations and ranking algebraic candidates in supplied search spaces.
Separate reasoning supplied the optimality proofs and the modeling
assumptions. The present development combines and extends the private
XL-QG6 and XL-QG7 drafts. Review status is self-assessed.

Use the pinned Lean release on Linux with Git and Python 3 available.

```bash
lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Tactic.LinearCombination Mathlib.Tactic.FieldSimp Mathlib.Tactic.NormNum
lake build
lake comparator --config comparator.json
python3 examples.py
```

The cache step is optional. The Challenge uses intentional statement holes.
The Solution has none. The permitted axioms are propext, Classical.choice
and Quot.sound. The example script checks the displayed numerical
constructions and is independent of the Lean proof. Palomar conducts
its own verification of the public revision.
