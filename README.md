<!--
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-->
# QED-lean

Lean 4 formalization of the Feynman diagrams IIc and IId of the fourth-order magnetic moment of the
electron, from the Feynman rules of QED to the magnetic moments in closed form. The diagrams and their
amplitudes, Eqs. (42) and (43), are those of Karplus and Kroll (1950) [KK].

The work is an answer to *The Mathematical Verification Challenge of Feynman Diagram IIc* by
A. Unzicker and O. Consa (November 24, 2026). It addresses the six requirements of the challenge
and its historical objective. How, and with which limits, is said in
[The requirements of the challenge](#the-requirements-of-the-challenge). The whole derivation is
written up, with a table of the Lean declarations, in the paper
[`paper/paper.pdf`](paper/paper.pdf).

## Result

The Feynman rules give Eq. (42), including its prefactor, **if one sign in Eq. (31) is changed**.
Eq. (31) defines the matrix $K_\nu$ that appears in (42). It contains the term

```math
+(1-u)\,\gamma_\mu\left[(p'^2+\kappa^2)(1-uv)+(p''^2+\kappa^2)(1-u+uv)\right]
```

and the sign of this term must be minus. The term vanishes when both electrons are on the mass shell.
Inside diagram IIc one of them is not, so there the sign matters. It is also proved that (42) with
(31) as printed is *not* the amplitude of diagram IIc.

We do not know whether the sign is only a misprint or was also used in the calculation of 1950. The
correct sign is not new: it is in Eq. (2.2) of Petermann (1958) [P], who does not comment on the
difference.

With the corrected sign, the magnetic moments are, in units of $(\alpha/\pi)^2$ and for a small photon
mass $\lambda$:

| Diagram | Magnetic moment | Finite part |
| --- | --- | --- |
| IIc | $-\frac{67}{24}+\frac{\pi^2}{18}+\frac{\pi^2}{3}\ln 2-\frac12\zeta(3)-\frac12\ln\frac{\lambda^2}{\kappa^2}$ | −0.5640209… |
| IId | $\frac{11}{24}-\frac{\pi^2}{18}+\frac12\ln\frac{\lambda^2}{\kappa^2}$ | −0.0899780… |
| IIc + IId | $-\frac73+\frac{\pi^2}{3}\ln 2-\frac12\zeta(3)$ | −0.6539989… |

All three values are proved in Lean. The value of IIc is the one of Petermann (1957), that of IId is
Eq. (57) of [KK], and the sum is the one in item 4 of the challenge. None of the published values is
used in the proofs.

## The requirements of the challenge

The numbers are those of Section 4 of the challenge.

1. **Diagrammatic starting point.** The amplitude of IIc is derived from the Feynman rules, including
   its prefactor, and compared with (42). The two agree if the sign in (31) is corrected. With (31) as
   printed, it is proved that (42) is *not* the amplitude of IIc. The same is done for IId and (43), in
   which one momentum is printed wrong.
2. **Derivation and conventions.** The steps from the amplitude to $F_2(0)$ are proved in Lean, except
   the three named at the end of this item; see [What is proved](#what-is-proved) and the sections on IIc
   and IId below. The conventions are listed in
   [Conventions and limits](#conventions-and-limits):
   - gauge: Feynman gauge;
   - normalization: the prefactors of (42) and (43) are derived, and the moments are in units of
     $(\alpha/\pi)^2$;
   - ultraviolet: a Pauli–Villars regulator $M$ for the inner loop, and a regulator $L$ for the outer
     photon;
   - infrared: a photon mass $\lambda$;
   - renormalization: the conditions of [KK] on the charge and the mass, (24) and (22). They are
     hypotheses of the theorems, and each fixes exactly one constant;
   - symmetry: the factor 2 in (42) and (43) comes from the mirror image of each graph. It is
     proved that each mirror image, evaluated from the rules in the frame of the magnetic moment, has
     the same magnetic moment as the graph;
   - external legs: the electrons are on the mass shell. Self-energies of the external lines are not
     part of IIc and IId and are not treated.

   The split between IIc and IId depends on two conventions: the constant subtracted from the vertex,
   and the scale in the infrared logarithm. It is proved that the sum does not depend on the constant,
   and how IIc depends on it. With the choices of [KK] one gets the historical values; see the note on
   IId. Where an equation of [KK] is printed wrong, the correct form is derived, not assumed.

   Three steps are not proved in Lean: the rotation to Euclidean momenta, which is part of the
   definitions; the exchange of $M\to\infty$ with the integral over the outer momentum $k$; and the
   position-space derivation of the prefactors for the actual Feynman propagators.
3. **Analytical result.** The finite part of IIc is proved in closed form, and it is Petermann's value.
   It is unique under the stated conventions: the conditions fix the constants, a vertex has at
   most one magnetic moment (`isMagneticMoment_unique_dirac`), and the finite part is what remains
   after $-\frac12\ln(\lambda^2/\kappa^2)$ is taken away.
4. **Infrared cancellation.** The infrared terms $\mp\frac12\ln(\lambda^2/\kappa^2)$ of IIc and IId
   cancel, and the sum is the reference value. The constant that carries them cancels already in the
   amplitudes, at fixed $k$ and for every $M$.
5. **Independence.** No published value of IIc, IIc + IId or $C_2$ is used in the proofs or in the
   scripts, except for comparison. IIc is computed directly, not as a difference.
6. **Reproducibility.** The proofs are checked by Lean, with Lean, Mathlib and TauCeti at fixed
   versions; see [Building](#building). The main statements, with all their definitions, are in one
   file that `lake comparator` checks; see [COMPARATOR.md](COMPARATOR.md). The calculations by hand
   are in the notes, and the computer algebra behind them is in [`checks/`](checks/).

**Historical objective.** Two equations of [KK] are printed wrong: the sign in (31) and a momentum
in (43). With (42) as printed, the finite part of IIc is about −1.370 (numerically, see
[Numerical checks](#numerical-checks)), not the −3.177 of [KK]. So the calculation of 1950 must
contain another error after (42). That error is not identified here. In Petermann (1958), the term
$\mu(J)$ of (2.3) is printed with the wrong sign.

In the terms of Section 5 of the challenge, the result is a confirmation of Petermann's IIc and of
IIc + IId, under the conventions of [KK], up to the three steps named under item 2.

## What is proved

All theorems below are in the namespace `KarplusKroll`.

| Step | Equations in [KK] | Theorem | File |
| --- | --- | --- | --- |
| Constant in front of IIc, from the rules in position space | (1)–(11) | `positionIIc_eq` | [PositionSpace](KarplusKroll/PositionSpace.lean) |
| Numerator of the one-loop vertex, with the corrected sign | (30), (31) | `numerator_corrected`, `numerator_printed` | [Numerator](KarplusKroll/Numerator.lean) |
| One-loop vertex as an integral over Feynman parameters | (27) | `vertexReg_eq` | [Vertex](KarplusKroll/Vertex.lean) |
| Renormalized vertex, regulator removed | (32) | `tendsto_vertexReg_sub` | [Renormalized](KarplusKroll/Renormalized.lean) |
| The subtracted constant is the vertex on the mass shell | (24) | `spinor_vertexReg_onShell` | [OnShell](KarplusKroll/OnShell.lean) |
| Diagram IIc gives the integrand of (42), corrected | (42) | `tendsto_diagramReg_dirac` | [DiracMatrices](KarplusKroll/DiracMatrices.lean) |
| It does not give the integrand of (42) as printed | (42) | `not_tendsto_diagramReg_printed_dirac` | [DiracMatrices](KarplusKroll/DiracMatrices.lean) |
| Prefactor of (42), from IIc and its mirror image | (34), (42) | `tendsto_amplitude_add_mirror_dirac` | [Prefactor](KarplusKroll/Prefactor.lean) |
| The same, with the renormalization condition as a hypothesis | (24), (42) | `tendsto_subtractedIIc` | [Subtraction](KarplusKroll/Subtraction.lean) |
| Electron self-energy as an integral over a Feynman parameter | (15)–(18) | `selfReg_eq` | [SelfEnergy](KarplusKroll/SelfEnergy.lean) |
| The self-energy shifts the mass of an electron at rest | (22) | `selfReg_mul_spinor` | [SelfEnergy](KarplusKroll/SelfEnergy.lean) |
| The renormalization constants of the self-energy and of the vertex are equal | (24) | `selfB_eq_renormB` | [SelfEnergyRenormalized](KarplusKroll/SelfEnergyRenormalized.lean) |
| Ward identity between the two loops, at finite momentum transfer | | `selfReg_sub_eq_vertexReg` | [SelfEnergyRenormalized](KarplusKroll/SelfEnergyRenormalized.lean) |
| Renormalized electron propagator, regulator removed | (22), (23) | `tendsto_correctedProp` | [SelfEnergyRenormalized](KarplusKroll/SelfEnergyRenormalized.lean) |
| Constant in front of IId, from the rules in position space | (1)–(6), (36d) | `positionIId_eq` | [PositionIId](KarplusKroll/PositionIId.lean) |
| Diagram IId and its mirror image give (43), with one momentum corrected | (43) | `tendsto_amplitudeIId_add_mirror_dirac` | [PrefactorIId](KarplusKroll/PrefactorIId.lean) |
| Each renormalization condition fixes exactly one constant | (22), (24) | `charge_condition_iff`, `mass_condition_iff` | [Subtraction](KarplusKroll/Subtraction.lean) |
| IIc + IId does not depend on the constant subtracted from the vertex | | `subtractedIIc_add_subtractedIId`, `tendsto_subtracted_sum` | [Subtraction](KarplusKroll/Subtraction.lean) |
| (42) and (43) in units of $(\alpha/\pi)^2$ times the vertex of lowest order | | `prefactor42_smul_integral`, `prefactor43_smul_integral` | [PrefactorIId](KarplusKroll/PrefactorIId.lean) |
| Absolute convergence of the loop integral of IIc, with a regulator for the outer photon | (42) | `integrable_vertexIIc` | [IIcIntegrable](KarplusKroll/IIcIntegrable.lean) |
| Magnetic moment of IIc in closed form | compare (61) | `magneticMoment_IIc_dirac` | [DiracMoment](KarplusKroll/DiracMoment.lean) |
| Magnetic moment of IId as an integral over parameters | (43), (56) | `isMagneticMoment_IId` | [DiagramIId](KarplusKroll/DiagramIId.lean) |
| Magnetic moment of IId in closed form | (57) | `magneticMoment_IId_dirac` | [DiracMoment](KarplusKroll/DiracMoment.lean) |
| The sum is finite for $\lambda\to0$ | | `magneticMoment_IIc_add_IId_dirac` | [DiracMoment](KarplusKroll/DiracMoment.lean) |
| Reflections: $U\gamma_\mu U^{-1}=\sum_\nu R_{\mu\nu}\gamma_\nu$ with $U=\gamma_5\gamma\cdot w$ | | `reflConj_gamma`, `reflConj_slash` | [Reflection](KarplusKroll/Reflection.lean) |
| IIc with its mirror image, both from the rules with the incoming electron at rest, has the moment of (42) | (34), (42) | `magneticMoment_IIc_add_mirror_dirac` | [MirrorMoment](KarplusKroll/MirrorMoment.lean) |
| The same for IId and (43) | (36d), (43) | `magneticMoment_IId_add_mirror_dirac` | [MirrorIId](KarplusKroll/MirrorIId.lean) |
| The four graphs together | | `magneticMoment_IIc_add_IId_mirrors_dirac` | [MirrorIId](KarplusKroll/MirrorIId.lean) |

The theorems whose names end in `_dirac` are for the usual 4 × 4 Dirac matrices. Most results are
first proved for any four matrices, or elements of an algebra, with
$\gamma_\mu\gamma_\nu+\gamma_\nu\gamma_\mu=2\delta_{\mu\nu}$.

There is no `sorry`, and the proofs use only the three standard axioms of Lean. The main statements,
from the Feynman rules to the magnetic moments, are collected in
[one file](comparator/ChallengeKarplusKroll.lean), with all definitions they use and without the proofs.
`lake comparator` checks that this repository proves exactly these statements;
see [COMPARATOR.md](COMPARATOR.md).

## Conventions and limits

Lean checks the proofs. It does not check that the definitions describe the physics; for that, please
read the definitions in the files above. These are the choices made:

- **Units and metric** are those of [KK]: $p^2=\mathbf{p}^2-p_0^2$, an on-shell electron has
  $p^2=-\kappa^2$, and the photon has a small mass $\lambda>0$.
- **Feynman gauge**, as in [KK].
- **Regularization.** The inner loop has a Pauli–Villars regulator of mass $M$. The renormalization
  constant is subtracted at the same $M$, and then $M\to\infty$.
- **Renormalization conditions.** An electron at rest gets no correction of its charge from the vertex at
  zero momentum transfer, and no correction from the self-energy. So $e$ and $\kappa$ are the measured
  charge and mass. These are conventions, the ones of [KK]; the subtracted constants follow from them.
  The value of IIc depends on the first condition. The sum IIc + IId does not: at fixed $k$ and for
  every $M$, the constant subtracted from the vertex in IIc cancels the one subtracted from the
  self-energy in IId.
- **Euclidean momenta.** The rotation $d^4k=i d^4k_E$ is part of the definitions and is not proved.
  The same holds for the $i\varepsilon$ prescription behind it.
- **Frame.** The incoming electron of IIc is at rest. Loop momenta are real in the Euclidean sense.
- **The outer integral over $k$.** The derivation of (42) from the Feynman rules holds for every fixed
  $k$. For the magnetic moment the integral over $k$ is done. Its part proportional to $\gamma_\mu$
  diverges, so the outer photon propagator is $1/(k^2+\lambda^2)-1/(k^2+L^2)$, and $L\to\infty$ is
  taken in the magnetic moment only. The limit $M\to\infty$ for the inner loop is taken before the
  integral over $k$, as in [KK]. That this gives the same as taking it after the integral is not
  proved.
- **Magnetic moment.** It is defined by `IsMagneticMoment` in
  [FormFactors](KarplusKroll/FormFactors.lean). The vertex between solutions of the Dirac equation is a
  combination of $\gamma_\mu$, $\sigma_{\mu\nu}q_\nu$ and $q_\mu$, and the moment is the coefficient $F_2$
  of the second one, first for $L\to\infty$ and then for $q\to0$. The electron momenta are $p_1=in$ and
  $p_2=ie$ with real unit vectors $n$ and $e$ of Euclidean space, so both electrons are exactly on the
  mass shell. `isMagneticMoment_unique_dirac` shows that this value is unique.
- **Diagram IId.** The self-energy has the same regulator $M$ as the vertex. Two terms are subtracted
  from it: the shift of the mass, and the constant $B$ times $i\gamma p+\kappa$. The first is fixed by the
  condition that an electron at rest gets no correction. The second is the constant that is
  subtracted from the vertex in IIc. As for IIc, (43) is derived at fixed momentum $k\ne0$ of the outer
  photon, and $M\to\infty$ is taken before the integral over $k$.
- **Position space.** `positionIIc_eq` and `positionIId_eq` are proved for functions with a Fourier inversion formula, for
  example Schwartz functions, in place of the propagators. For the Feynman propagators themselves
  the position integrals are only formal, as they are in [KK]. The constant is then carried over to
  the propagators by definition.
- **The factor 2 in (42)** comes from the mirror image of IIc, in which the other photon vertex is
  corrected. The two graphs are not equal as matrices. The mirror image is IIc read backwards, with
  the momenta of the two electrons exchanged, so it has the *outgoing* electron at rest. The magnetic
  moment needs the incoming electron at rest. A reflection $R$ of Euclidean space exchanges the two
  electrons, and on the gamma matrices it acts by $X\mapsto UXU^{-1}$ with $U=\gamma_5\gamma\cdot w$,
  $w=n-e$. The graphs are covariant under it. Reading backwards and reflecting leave $F_1$ and $F_2$
  unchanged and change the sign of the coefficient of $q_\mu$. So IIc with its mirror image, both
  evaluated from the rules with the incoming electron at rest, has the magnetic moment of (42)
  (`magneticMoment_IIc_add_mirror_dirac`). The same holds for IId and (43).

## The magnetic moment of IIc

Besides the proof in Lean there is a derivation by hand and computer algebra, in two notes. It starts
from the corrected Eq. (42), and shows how the terms correspond to those of Petermann.

**1. From (42) to integrals over parameters.** The note
[`notes/IIc-parameter-integrals.pdf`](notes/IIc-parameter-integrals.pdf) does the Dirac algebra and
the integral over $k$. The result is the list of integrals (2.3) of Petermann [P], which he gives
without the derivation, except that the term $\mu(J)$ is printed there with the wrong sign. The
algebra is checked exactly by [`iic_to_petermann.py`](checks/iic_to_petermann.py).

**2. The integrals over parameters.** The note
[`notes/IIc-closed-form.pdf`](notes/IIc-closed-form.pdf) does these integrals exactly, term by term.
The calculation is done by [`iic_closed_form.py`](checks/iic_closed_form.py), which also compares each
term with a numerical integration.

The proof in Lean follows a shorter way, which is described at the end of the second note. The
logarithm in (42) is first integrated by parts. The ten integrals then combine into three groups, and the
last integral is almost elementary.

| Step in Lean | File |
| --- | --- |
| Definition of the vertex, and reduction to simple loop integrals | [IIcVertex](KarplusKroll/IIcVertex.lean), [IIcAlgebra](KarplusKroll/IIcAlgebra.lean) |
| Magnetic parts of the loop integrals | [IIcSimpleTerms](KarplusKroll/IIcSimpleTerms.lean), [IIcPairTerms](KarplusKroll/IIcPairTerms.lean), [IIcRegulator](KarplusKroll/IIcRegulator.lean) |
| The moment for a photon mass $\lambda>0$ | [IIcMoment](KarplusKroll/IIcMoment.lean) |
| The limit $\lambda\to0$ | [IIcBounds](KarplusKroll/IIcBounds.lean), [IIcLimit](KarplusKroll/IIcLimit.lean) |
| The integral over the parameters | [IIcReduction](KarplusKroll/IIcReduction.lean), [IIcInnerIntegral](KarplusKroll/IIcInnerIntegral.lean), [IIcLastIntegral](KarplusKroll/IIcLastIntegral.lean) |

## Diagram IId and the sum

Diagram IId has a self-energy on the electron line in place of the corrected photon vertex. The note
[`notes/IId.pdf`](notes/IId.pdf) derives it from the Feynman rules to the closed form, Eq. (57) of [KK].
All these steps are also proved in Lean. The steps published there, (22), (23), (43) and (54)–(57), are
confirmed; in (43)
one momentum is misprinted, $p_1-k$ instead of $p_2-k$. The infrared terms of IIc and IId cancel
already in the integrand. For this the vertex in IIc and the self-energy in IId must be
renormalized with the same constant. They are, at every value of the regulator. The note
also explains which conventions fix the separate values of IIc and IId, but do not change the sum. The
calculation is done by [`iid.py`](checks/iid.py).

## Numerical checks

The scripts in [`checks/`](checks/) are independent of the Lean code. They are numerical or symbolic
checks, not proofs. They need Python with NumPy, SymPy and mpmath, and each takes about a minute or less.
They were last run with Python 3.13, NumPy 2.2, SymPy 1.13 and mpmath 1.3.

- [`iic_to_petermann.py`](checks/iic_to_petermann.py),
  [`iic_closed_form.py`](checks/iic_closed_form.py) and [`iid.py`](checks/iid.py) are the exact
  symbolic calculations described above. The first and the third use the Dirac algebra in
  [`dirac.py`](checks/dirac.py).
- [`moment_IIc.py`](checks/moment_IIc.py) computes the magnetic moment from (42), without using any
  published value. The table gives the result in units of $(\alpha/\pi)^2$, without the infrared term
  $-\tfrac12\ln(\lambda^2/\kappa^2)$.

  | | IIc |
  | --- | --- |
  | (42) with the corrected sign | −0.56401(1) |
  | Petermann, closed formula | −0.564021 |
  | (42) as printed | −1.36965(1) |
  | Karplus and Kroll, closed formula (61) | −3.177 |

  So the corrected (42) agrees with Petermann's value. The sign alone does not explain the value
  published in 1950; that calculation must contain another error after (42).
- [`schwinger_1949.py`](checks/schwinger_1949.py) compares (31) with Eq. (1.94) of Schwinger [S],
  to which Karplus and Kroll refer in footnote 19. Without the off-shell term the two agree. The
  off-shell term was added by Karplus and Kroll.
- [`petermann_1958.py`](checks/petermann_1958.py) evaluates the parameter integrals (2.3)–(2.4) of
  [P]. Their sum gives −0.56402(1) if the sign of $\mu(J)$, which is also printed wrong, is changed.

## Building

Install Lean with [elan](https://github.com/leanprover/elan), then:

```
git clone https://github.com/rwst/QED-lean.git
cd QED-lean
lake exe cache get
lake build
```

The version of Lean and the commits of [AoP-lean](https://github.com/rwst/AoP-lean), [Mathlib](https://github.com/leanprover-community/mathlib4)
and [TauCeti](https://github.com/TauCetiProject/TauCeti) are fixed in the repository. To see which
axioms a theorem uses, put this in a file `Test.lean` and run `lake env lean Test.lean`:

```lean
import KarplusKroll.DiracMoment

#print axioms KarplusKroll.magneticMoment_IIc_dirac
```

General results on integrals and polylogarithms that are missing in Mathlib are in [`KarplusKroll/ForMathlib/`](KarplusKroll/ForMathlib/).

## References

- [KK] R. Karplus and N. M. Kroll, *Fourth-order corrections in quantum electrodynamics and the
  magnetic moment of the electron*, Phys. Rev. 77, 536 (1950).
- [P] A. Petermann, *Fourth order magnetic moment of the electron*, Nucl. Phys. 5, 677 (1958).
- [S] J. Schwinger, *Quantum electrodynamics. III*, Phys. Rev. 76, 790 (1949).

## License

[CC0 1.0](LICENSE). Written by Ralf Stephan in collaboration with Claude Code.
