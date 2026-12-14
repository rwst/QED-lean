/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating over Euclidean space one coordinate first

## Main statements

* `EuclideanSpace.integral_eq_integral_insertNth`: the integral over `ℝⁿ⁺¹` as an iterated integral
  with the `i`-th coordinate innermost.
* `EuclideanSpace.integral_congr_insertNth`: two integrable functions with equal integrals along
  all lines parallel to the `i`-th axis have equal integrals.
-/

public section

open MeasureTheory

namespace EuclideanSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Splitting off the `i`-th coordinate preserves the volume. -/
lemma measurePreserving_insertNth (i : Fin (n + 1)) :
    MeasurePreserving (fun z : ℝ × (Fin n → ℝ) =>
      (WithLp.toLp 2 (i.insertNth z.1 z.2) : EuclideanSpace ℝ (Fin (n + 1)))) :=
  (PiLp.volume_preserving_toLp (Fin (n + 1))).comp
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm

lemma measurableEmbedding_insertNth (i : Fin (n + 1)) :
    MeasurableEmbedding (fun z : ℝ × (Fin n → ℝ) =>
      (WithLp.toLp 2 (i.insertNth z.1 z.2) : EuclideanSpace ℝ (Fin (n + 1)))) :=
  (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding.comp
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm.measurableEmbedding

/-- Fubini's theorem with the `i`-th coordinate innermost. -/
theorem integral_eq_integral_insertNth (i : Fin (n + 1)) {f : EuclideanSpace ℝ (Fin (n + 1)) → E}
    (hf : Integrable f) :
    ∫ x, f x = ∫ y : Fin n → ℝ, ∫ t : ℝ, f (WithLp.toLp 2 (i.insertNth t y)) := by
  have h := measurePreserving_insertNth i
  have he := measurableEmbedding_insertNth i
  rw [← h.integral_comp he, Measure.volume_eq_prod, integral_prod_symm]
  exact (h.integrable_comp_emb he).2 hf

/-- Functions with equal integrals along all lines parallel to an axis have equal integrals. -/
theorem integral_congr_insertNth (i : Fin (n + 1)) {f g : EuclideanSpace ℝ (Fin (n + 1)) → E}
    (hf : Integrable f) (hg : Integrable g)
    (h : ∀ y : Fin n → ℝ, ∫ t : ℝ, f (WithLp.toLp 2 (i.insertNth t y))
      = ∫ t : ℝ, g (WithLp.toLp 2 (i.insertNth t y))) : ∫ x, f x = ∫ x, g x := by
  rw [integral_eq_integral_insertNth i hf, integral_eq_integral_insertNth i hg]
  simp only [h]

end EuclideanSpace
