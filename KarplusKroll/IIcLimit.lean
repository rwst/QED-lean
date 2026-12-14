/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.IIcBounds
public import KarplusKroll.IIdLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Diagram IIc for a vanishing photon mass

The moment of diagram IIc is the sum of an integral over four parameters, which converges for a
vanishing photon mass, and of the one-loop moment times the renormalization constant of the inner
vertex, which contains `-½ ln λ²`.

## Main statements

* `KarplusKroll.tendsto_momentIIc`: the limit in closed form.
-/

public section

open MeasureTheory Set Filter Topology Real

namespace KarplusKroll

/-- The integral over the parameter of the inner photon in the infrared term. -/
@[expose] noncomputable def infraC (lam : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..1, u * (1 - u - u ^ 2 / 2) / Lam0Sq 1 lam u

/-- The magnetic moment of diagram IIc for the photon mass `lam`, in units of `(α/π)²`. -/
@[expose] noncomputable def momentIIc (lam : ℝ) : ℝ :=
  infraC lam * outerInt lam + ∫ x in openCube, (kerR lam x + kerD lam x)

private lemma continuousOn_div_Lam0Sq {lam : ℝ} (hl : 0 < lam) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun u => f u / Lam0Sq 1 lam u) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact hf.continuousOn.div (by unfold Lam0Sq; fun_prop) fun u hu => (Lam0Sq_pos one_pos hl hu).ne'

private lemma tendsto_infraC_sub :
    Tendsto (fun lam => infraC lam - infraInt lam) (𝓝[>] 0) (𝓝 (-(3 / 4))) := by
  have h : Tendsto (fun lam => ∫ u in (0:ℝ)..1, (u ^ 3 / 2 - u ^ 2) / Lam0Sq 1 lam u) (𝓝[>] 0)
      (𝓝 (∫ u in (0:ℝ)..1, (u / 2 - 1))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_
      intervalIntegrable_const ?_
    · exact Eventually.of_forall fun lam => Measurable.aestronglyMeasurable (by
        unfold Lam0Sq; fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with lam (hl : 0 < lam)
      refine ae_of_all _ fun u hu => ?_
      rw [uIoc_of_le zero_le_one] at hu
      have hp := Lam0Sq_pos one_pos hl ⟨hu.1.le, hu.2⟩
      have h1 : u ^ 2 ≤ Lam0Sq 1 lam u := by
        have : 0 ≤ lam ^ 2 * (1 - u) := mul_nonneg (sq_nonneg _) (by linarith [hu.2])
        rw [Lam0Sq]; linarith
      have h2 : 0 ≤ u ^ 2 * u := mul_nonneg (sq_nonneg u) hu.1.le
      have h3 : u ^ 2 * u ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left hu.2 (sq_nonneg u)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, div_le_one hp, abs_le]
      constructor <;> nlinarith
    · refine ae_of_all _ fun u hu => ?_
      rw [uIoc_of_le zero_le_one] at hu
      have hu0 : u ≠ 0 := hu.1.ne'
      have hL : Continuous fun lam => Lam0Sq 1 lam u := by unfold Lam0Sq; fun_prop
      have hL0 : Lam0Sq 1 0 u = u ^ 2 := by rw [Lam0Sq]; ring
      have h1 := (tendsto_const_nhds (x := u ^ 3 / 2 - u ^ 2)).div (hL.tendsto 0)
        (by rw [hL0]; positivity)
      rw [hL0] at h1
      refine (h1.mono_left nhdsWithin_le_nhds).trans (le_of_eq ?_)
      congr 1; field_simp
  have e : ∫ u in (0:ℝ)..1, (u / 2 - 1) = -(3 / 4) := by
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun u : ℝ => u / 2).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_div,
      integral_id]; norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hl : 0 < lam)
  rw [infraC, infraInt, ← intervalIntegral.integral_sub
    (continuousOn_div_Lam0Sq hl (by fun_prop)) (continuousOn_div_Lam0Sq hl (by fun_prop))]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [← sub_div]; congr 1; ring

/-- **The moment of diagram IIc for a vanishing photon mass.** -/
theorem tendsto_momentIIc :
    Tendsto (fun lam => momentIIc lam + 1 / 2 * log (lam ^ 2)) (𝓝[>] 0)
      (𝓝 (-67 / 24 + π ^ 2 / 18 + π ^ 2 / 3 * log 2 - 1 / 2 * li3 1)) := by
  have h1 := tendsto_infra_mul_outer.neg
  have h2 := tendsto_infraC_sub.mul tendsto_outerInt
  have h := (h1.add h2).add tendsto_integral_kerR_add_kerD
  refine (h.congr fun lam => ?_).trans (le_of_eq ?_)
  · rw [momentIIc]; ring
  · congr 1; ring

end KarplusKroll
