/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.IIcMoment
public import KarplusKroll.DiracMatrices

/-!
# The magnetic moments for Dirac matrices

The magnetic moments of the diagrams IIc and IId for the complex `4 × 4` Dirac matrices. For these
matrices the magnetic moment of a vertex is unique, so the theorems give *the* value.

## Main statements

* `KarplusKroll.vertexIIc_eq`: the vertex of IIc is the integral over `k` of the integrand of (42) with
  the corrected sign in (31), times the factor of the regulator.
* `KarplusKroll.magneticMoment_IIc_dirac`, `KarplusKroll.magneticMoment_IId_dirac`,
  `KarplusKroll.magneticMoment_IIc_add_IId_dirac`: the values in closed form.
-/

public section

open Complex Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

namespace KarplusKroll

/-- The vertex of diagram IIc and the integrand of (42). The factor of the regulator tends to `1` for
`L → ∞`. -/
lemma vertexIIc_eq {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (γ : Fin 4 → A) {lam : ℝ}
    (hl : 0 < lam) (L : ℝ) (n : E4) (μ : Fin 4) :
    vertexIIc γ lam L n μ = (1 / (4 * Real.pi ^ 2) : ℂ) • ∫ k : E4,
      (((L ^ 2 - lam ^ 2) / (‖k‖ ^ 2 + L ^ 2) : ℝ) : ℂ) • integrand42 γ (-1) 1 lam (extMom n) k μ := by
  rw [vertexIIc]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : E4)] with k hk
  have hk' := norm_pos_iff.2 hk
  have h1 : ‖k‖ ^ 2 + lam ^ 2 ≠ 0 := by positivity
  have h2 : ‖k‖ ^ 2 + L ^ 2 ≠ 0 := by positivity
  rw [integrand42, smul_smul, ← ofReal_inv, ← ofReal_mul]
  congr 1
  rw [photonReg]
  congr 1
  field_simp
  ring

/-- The magnetic moment of a vertex of Dirac matrices is unique. -/
theorem isMagneticMoment_unique_dirac {V : ℝ → E4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℂ} {m m' : ℂ}
    (hm : IsMagneticMoment diracGamma V m) (hm' : IsMagneticMoment diracGamma V m') : m = m' :=
  hm.unique euclideanGamma_diracGamma hm'

private instance : CompleteSpace (Matrix (Fin 4) (Fin 4) ℂ) := FiniteDimensional.completeSpace ℂ _

/-- **The magnetic moment of diagram IIc** in units of `(α/π)²`, for Dirac matrices. -/
theorem magneticMoment_IIc_dirac :
    ∃ m : ℝ → ℝ, (∀ lam, 0 < lam → IsMagneticMoment diracGamma (vertexIIc diracGamma lam) (m lam : ℂ)) ∧
      Tendsto (fun lam => m lam + 1 / 2 * Real.log (lam ^ 2)) (𝓝[>] 0)
        (𝓝 (-67 / 24 + Real.pi ^ 2 / 18 + Real.pi ^ 2 / 3 * Real.log 2
          - 1 / 2 * (riemannZeta 3).re)) :=
  magneticMoment_IIc euclideanGamma_diracGamma

/-- **The magnetic moment of diagram IId** in units of `(α/π)²`, for Dirac matrices. -/
theorem magneticMoment_IId_dirac :
    ∃ m : ℝ → ℝ, (∀ lam, 0 < lam → IsMagneticMoment diracGamma (vertexIId diracGamma lam) (m lam : ℂ)) ∧
      Tendsto (fun lam => m lam - 1 / 2 * Real.log (lam ^ 2)) (𝓝[>] 0)
        (𝓝 (11 / 24 - Real.pi ^ 2 / 18)) :=
  magneticMoment_IId euclideanGamma_diracGamma

/-- **The sum of the diagrams IIc and IId** for a vanishing photon mass, for Dirac matrices. -/
theorem magneticMoment_IIc_add_IId_dirac :
    ∃ m : ℝ → ℝ, (∀ lam, 0 < lam → IsMagneticMoment diracGamma
        (vertexIIc diracGamma lam + vertexIId diracGamma lam) (m lam : ℂ)) ∧
      Tendsto m (𝓝[>] 0)
        (𝓝 (-7 / 3 + Real.pi ^ 2 / 3 * Real.log 2 - 1 / 2 * (riemannZeta 3).re)) :=
  magneticMoment_IIc_add_IId euclideanGamma_diracGamma

end KarplusKroll
