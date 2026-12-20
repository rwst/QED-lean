<!--
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-->

# Checking the results with `lake comparator`

To know what is proved here, you do not have to read the proofs, and you do not have to trust them. The
file [`comparator/ChallengeKarplusKroll.lean`](comparator/ChallengeKarplusKroll.lean) contains the
statements only: every definition they use, with its explanation, and each theorem without its proof.
It imports only Mathlib and TauCeti. `lake comparator`, a tool that comes with Lean, checks that this
repository proves exactly these statements:

1. each theorem has the same statement here and in the challenge, including all definitions it uses;
2. the proofs use no axiom except the three standard ones, `propext`, `Quot.sound` and
   `Classical.choice`;
3. the Lean kernel accepts the proofs.

The comparator does not check that the definitions describe the physics. A reader has to decide that.

## What is certified

The list is in [`comparator/theorems.txt`](comparator/theorems.txt).

| Statement | Theorem |
| --- | --- |
| IIc and its mirror image give (42) with its prefactor, with the corrected sign in (31) | `tendsto_subtractedIIc` |
| IId and its mirror image give (43) with its prefactor, with $p_2-k$ in the second numerator | `tendsto_subtractedIId` |
| The sum of the four graphs, for any constant subtracted from the vertex | `tendsto_subtracted_sum` |
| How IIc depends on this constant, and that IIc + IId does not | `subtractedIIc_eq_sub`, `subtractedIIc_add_subtractedIId`, `subtractedIIcMirror_add_subtractedIIdMirror` |
| Each renormalization condition holds for exactly one constant | `charge_condition_iff`, `mass_condition_iff` |
| (42) and (43), integrated over $k$, are $(\alpha/\pi)^2$ times the vertices `vertexIIc` and `vertexIId`, in units of the vertex of lowest order | `prefactor42_smul_integral`, `prefactor43_smul_integral` |
| A vertex has at most one magnetic moment $F_2(0)$ | `isMagneticMoment_unique_dirac` |
| The magnetic moments of IIc and IId in closed form, with their infrared terms | `magneticMoment_IIc_dirac`, `magneticMoment_IId_dirac` |
| The infrared terms cancel in IIc + IId, and the sum in closed form | `magneticMoment_IIc_add_IId_dirac` |
| Each graph with its mirror image, both from the rules with the incoming electron at rest, has the moment of (42), (43); and the four graphs together | `magneticMoment_IIc_add_mirror_dirac`, `magneticMoment_IId_add_mirror_dirac`, `magneticMoment_IIc_add_IId_mirrors_dirac` |
| (42) with (31) as printed is not diagram IIc | `not_tendsto_diagramReg_printed_dirac` |
| The constant in front, from the rules in position space | `positionIIc_eq`, `positionIIcMirror_eq`, `positionIId_eq`, `positionIIdMirror_eq`, `momentumFactor_eq` |
| The factors are in the order of the position-space diagrams | `electronLine_mul_vertexIntegrand`, `electronLine_mul_selfIntegrand` |
| Properties of the Dirac matrices and of reading backwards | `euclideanGamma_diracGamma`, `reversal_diracGamma` |

## Hypotheses and choices

The theorems on (42) and (43) have these hypotheses:

- $\kappa>0$ and $\lambda>0$, and $k\ne0$ for IId;
- **charge**: the constant subtracted from the vertex is such that an electron at rest gets no
  correction of its charge at zero momentum transfer;
- **mass**: the constant subtracted from the self-energy is such that an electron at rest gets no
  correction.

The last two are the renormalization conditions. They are conventions, not results: they say that $e$ and
$\kappa$ are the measured charge and mass. The constants follow from them. The sum IIc + IId needs only
the condition on the mass.

Other choices are part of the definitions. They are stated in the docstrings of the challenge:

- The momenta are Euclidean. The rotation $d^4l=i\,d^4l_E$ is the factor `I` in `vertexLoop` and
  `selfEnergyLoop`; it is the $i$ in the prefactors of (42) and (43). The momentum $k$ is also
  Euclidean. Its factor $d^4k=i\,d^4k_E$ is the `I` in front of the integrals in
  `prefactor42_smul_integral` and `prefactor43_smul_integral`.
- Feynman gauge, a photon mass $\lambda$, and a Pauli–Villars regulator $M$ for the inner photon
  (`photonReg`).
- One electron is at rest. In the theorems on (42) and (43) the momentum $k$ of the outer photon is fixed.
- The constant in front is `momentumFactor`, the product of the factors of the Feynman rules. The
  theorems `position…_eq` derive it for functions with a Fourier inversion formula. For the Feynman
  propagators themselves the position integrals are only formal.

- For the magnetic moments, $\kappa=1$, the outer photon has a regulator $L$, and $F_2(0)$ is defined by
  `IsMagneticMoment`: first $L\to\infty$, then zero momentum transfer. The finite part of IIc and of IId
  is what remains after $\mp\frac12\ln\lambda^2$ is taken away, for $\lambda\to0$.
- In the theorems on the mirror images, both graphs are evaluated with the incoming electron at
  rest. The limit $M\to\infty$ at fixed $k$ is a function `g` of the hypotheses; that it exists is
  `tendsto_amplitudeReg_add_amplitudeMirror`, and for IId, with $k\ne0$,
  `tendsto_amplitudeIIdReg_add_amplitudeIIdMirror`; these two are not in the challenge.
  The constants subtracted are the ones that the renormalization conditions fix (`renormB`,
  `selfMass`). The vertex is divided by $(\alpha/\pi)^2$ times the vertex of lowest order, so $e\ne0$ and
  $\hbar c\ne0$ are assumed.

## Steps between the theorems

The theorems follow each other from the Feynman rules to the closed forms, with two steps that are not
proved:

- **The limit $M\to\infty$ and the integral over $k$.** (42) and (43) are the limits of the diagrams at each
  fixed $k$. The magnetic moments are computed from the integrals of these limits over $k$, as Karplus and Kroll do.
  That the limit of the integrals is the integral of the limits is not proved.
- **The position space.** See `momentumFactor` above.

The magnetic moments are defined with integrals over $k$, and in Lean an integral that does not
converge has the value $0$. The convergence for IIc is proved in `integrable_vertexIIc`, which is not in
the challenge.

## Running it

The tool needs Linux and `bubblewrap`.

```sh
lake exe cache get
lake build
lake comparator --config comparator/comparator.json
```

The last lines of the output should be

```
Lean default kernel accepts the solution
Your solution is okay!
```

For the full guarantee, start from a fresh clone, without an old `.lake` directory.

## How the challenge is made

The file is generated by [`scripts/make-challenge.py`](scripts/make-challenge.py), which copies the
definitions from the sources. Do not edit it by hand. After a change of a certified statement:

```sh
lake build
python3 scripts/make-challenge.py
lake build ChallengeKarplusKroll SolutionKarplusKroll
lake comparator --config comparator/comparator.json
```

Comparator compares definitions by their value, including small proofs that Lean creates inside them
and shares within a module. For this reason the copy clears a cache at the start of each part, and it
contains two definitions that no statement uses (`innerLoop` and `selfLoop`).

## Negative controls

These changes of the challenge were tried, and the comparator rejects them:

- the printed sign of (31) in `tendsto_subtractedIIc`;
- the opposite sign of the subtracted constant `Z` in the definition `subtractedIId`;
- $-8/3$ in place of $-7/3$ in `magneticMoment_IIc_add_IId_dirac`;
- in the mirror image `amplitudeMirror`, the momentum $p_1$ in place of $p_2$ in the last propagator.
