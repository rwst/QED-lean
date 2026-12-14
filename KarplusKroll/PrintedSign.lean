/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.Scales
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The bracket of Karplus–Kroll (42) depends on the sign in (31)

The bracket `{…}` of (42) is the renormalized one-loop vertex before the integration over the
parameters `u` and `v`. Changing the off-shell sign in (31) changes its integral by an explicit
multiple of `γ_ν`, which is nonzero already for every real `k ≠ 0` orthogonal to the time axis. So
at most one of the two signs can be right, and `numerator_corrected` shows which one.

## Main statements

* `KarplusKroll.integral_bracket_sub`: the difference of the two integrals.
* `KarplusKroll.integral_bracket_printed_ne`: they differ.
-/

@[expose] public section

open Complex MeasureTheory Set

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A}

/-- The bracket of (42) for the inner vertex with momenta `p' = mom κ a` and `p'' = mom κ b`, with
the sign `s` of the off-shell term of (31) as a parameter. In (42), `a = -k` and `b = 0`. -/
noncomputable def bracket (γ : Fin 4 → A) (s : ℂ) (κ lam : ℝ) (a b : E4) (μ : Fin 4) (u v : ℝ) :
    A :=
  (LamSq κ lam u v (mom κ a) (mom κ b))⁻¹ • K31 γ s κ u v (mom κ a) (mom κ b) μ
  + ((LamSq κ lam u v (mom κ a) (mom κ b) - Lam0Sq κ lam u)
      * ((∫ z in (0:ℝ)..1,
            (Lam0Sq κ lam u + (LamSq κ lam u v (mom κ a) (mom κ b) - Lam0Sq κ lam u) * z)⁻¹)
        - 2 * κ ^ 2 * (1 - u - u ^ 2 / 2)
          / (LamSq κ lam u v (mom κ a) (mom κ b) * Lam0Sq κ lam u))) • γ μ

/-- The coefficient of `γ_μ` by which the two signs differ. -/
noncomputable def signDefect (κ lam : ℝ) (a b : E4) (u v : ℝ) : ℂ :=
  2 * u * (1 - u) * offShell κ u v (mom κ a) (mom κ b) * (LamSq κ lam u v (mom κ a) (mom κ b))⁻¹

lemma bracket_sub (κ lam : ℝ) (a b : E4) (μ : Fin 4) (u v : ℝ) :
    (u:ℂ) • bracket γ 1 κ lam a b μ u v - (u:ℂ) • bracket γ (-1) κ lam a b μ u v
      = signDefect κ lam a b u v • γ μ := by
  have e := K31_sub (γ := γ) 1 (-1) κ u v (mom κ a) (mom κ b) μ
  rw [← smul_sub, bracket, bracket, add_sub_add_right_eq_sub, ← smul_sub, e, smul_smul, smul_smul,
    signDefect]
  congr 1; ring

/-- Projection of `ℝ` onto `[0,1]`, used to extend the integrands continuously. -/
private noncomputable def cl (t : ℝ) : ℝ := projIcc (0:ℝ) 1 zero_le_one t

private lemma cl_mem (t : ℝ) : cl t ∈ Icc (0:ℝ) 1 := (projIcc (0:ℝ) 1 zero_le_one t).2

private lemma continuous_cl : Continuous cl := continuous_subtypeVal.comp continuous_projIcc

private lemma cl_of_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : cl t = t := by
  rw [cl, projIcc_of_mem _ ht]

private lemma integral_cl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ t in (0:ℝ)..1, f (cl t) = ∫ t in (0:ℝ)..1, f t :=
  intervalIntegral.integral_congr fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht; simp only [cl_of_mem ht]

variable {κ lam : ℝ}

private lemma LamSq_ne (hκ : 0 < κ) (hl : 0 < lam) (a b : E4) (u v : ℝ) :
    LamSq κ lam (cl u) (cl v) (mom κ a) (mom κ b) ≠ 0 := fun h => by
  have h1 := Lam0Sq_le_re_LamSq (κ := κ) (lam := lam) (cl_mem u) (cl_mem v) a b
  have h2 := Lam0Sq_pos hκ hl (cl_mem u)
  rw [h] at h1; simp only [zero_re] at h1; linarith

private lemma segment_ne (hκ : 0 < κ) (hl : 0 < lam) (a b : E4) (u v z : ℝ) :
    (Lam0Sq κ lam (cl u) : ℂ)
      + (LamSq κ lam (cl u) (cl v) (mom κ a) (mom κ b) - Lam0Sq κ lam (cl u)) * cl z ≠ 0 := by
  intro h
  have h1 := Lam0Sq_le_re_LamSq (κ := κ) (lam := lam) (cl_mem u) (cl_mem v) a b
  have h2 := Lam0Sq_pos hκ hl (cl_mem u)
  have h3 := congrArg re h
  simp only [add_re, mul_re, sub_re, ofReal_re, ofReal_im, mul_zero, sub_zero, zero_re] at h3
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (cl_mem z).1]

private lemma continuous_LamSq (a b : E4) :
    Continuous fun w : ℝ × ℝ => LamSq κ lam (cl w.1) (cl w.2) (mom κ a) (mom κ b) := by
  have := continuous_cl
  unfold LamSq; fun_prop

private lemma continuous_Lam0Sq : Continuous fun w : ℝ × ℝ => (Lam0Sq κ lam (cl w.1) : ℂ) := by
  have := continuous_cl
  unfold Lam0Sq; fun_prop

private lemma continuous_bracket (hκ : 0 < κ) (hl : 0 < lam) (s : ℂ) (a b : E4) (μ : Fin 4) :
    Continuous fun w : ℝ × ℝ =>
      ((cl w.1 : ℝ) : ℂ) • bracket γ s κ lam a b μ (cl w.1) (cl w.2) := by
  have c := continuous_cl
  have c1 := continuous_LamSq (κ := κ) (lam := lam) a b
  have c0 := continuous_Lam0Sq (κ := κ) (lam := lam)
  have cK : Continuous fun w : ℝ × ℝ =>
      K31 γ s κ (cl w.1) (cl w.2) (mom κ a) (mom κ b) μ := by
    unfold K31 offShell; fun_prop
  have cz : Continuous fun w : ℝ × ℝ => ∫ z in (0:ℝ)..1, ((Lam0Sq κ lam (cl w.1) : ℂ)
      + (LamSq κ lam (cl w.1) (cl w.2) (mom κ a) (mom κ b) - Lam0Sq κ lam (cl w.1)) * z)⁻¹ := by
    have e : ∀ w : ℝ × ℝ, ∫ z in (0:ℝ)..1, ((Lam0Sq κ lam (cl w.1) : ℂ)
        + (LamSq κ lam (cl w.1) (cl w.2) (mom κ a) (mom κ b) - Lam0Sq κ lam (cl w.1)) * z)⁻¹
        = ∫ z in (0:ℝ)..1, ((Lam0Sq κ lam (cl w.1) : ℂ)
        + (LamSq κ lam (cl w.1) (cl w.2) (mom κ a) (mom κ b) - Lam0Sq κ lam (cl w.1)) * cl z)⁻¹ :=
      fun w => (integral_cl fun z : ℝ => ((Lam0Sq κ lam (cl w.1) : ℂ)
        + (LamSq κ lam (cl w.1) (cl w.2) (mom κ a) (mom κ b) - Lam0Sq κ lam (cl w.1)) * z)⁻¹).symm
    simp_rw [e]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    refine Continuous.inv₀ ?_ fun w => segment_ne hκ hl a b w.1.1 w.1.2 w.2
    exact (c0.comp continuous_fst).add (((c1.comp continuous_fst).sub (c0.comp continuous_fst)).mul
      (continuous_ofReal.comp (c.comp continuous_snd)))
  have hne : ∀ w : ℝ × ℝ, LamSq κ lam (cl w.1) (cl w.2) (mom κ a) (mom κ b) ≠ 0 :=
    fun w => LamSq_ne hκ hl a b w.1 w.2
  have hne0 : ∀ w : ℝ × ℝ, (Lam0Sq κ lam (cl w.1) : ℂ) ≠ 0 :=
    fun w => ofReal_ne_zero.2 (Lam0Sq_pos hκ hl (cl_mem w.1)).ne'
  unfold bracket
  refine (continuous_ofReal.comp (c.comp continuous_fst)).smul
    (((c1.inv₀ hne).smul cK).add (((c1.sub c0).mul (cz.sub ?_)).smul continuous_const))
  refine Continuous.div ?_ (c1.mul c0) fun w => mul_ne_zero (hne w) (hne0 w)
  fun_prop

/-- The integrals of the bracket with the printed and the corrected sign differ by an explicit
multiple of `γ_μ`. -/
theorem integral_bracket_sub [CompleteSpace A] (hκ : 0 < κ) (hl : 0 < lam) (a b : E4) (μ : Fin 4) :
    (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, (u:ℂ) • bracket γ 1 κ lam a b μ u v)
      - ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, (u:ℂ) • bracket γ (-1) κ lam a b μ u v
      = (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, signDefect κ lam a b u v) • γ μ := by
  have key : ∀ f : ℝ → ℝ → A, ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, f u v
      = ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, f (cl u) (cl v) := fun f => by
    rw [← integral_cl fun u => ∫ v in (0:ℝ)..1, f u v]
    exact intervalIntegral.integral_congr fun u _ => (integral_cl (f (cl u))).symm
  have hc := fun s => continuous_bracket (γ := γ) hκ hl s a b μ
  have hi : ∀ s, Continuous fun u : ℝ => ∫ v in (0:ℝ)..1,
      ((cl u : ℝ) : ℂ) • bracket γ s κ lam a b μ (cl u) (cl v) := fun s =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hc s) 0 1
  have hv : ∀ s (u : ℝ), Continuous fun v : ℝ =>
      ((cl u : ℝ) : ℂ) • bracket γ s κ lam a b μ (cl u) (cl v) := fun s u =>
    (hc s).comp (Continuous.prodMk_right u)
  rw [key fun u v => (u:ℂ) • bracket γ 1 κ lam a b μ u v,
    key fun u v => (u:ℂ) • bracket γ (-1) κ lam a b μ u v,
    ← intervalIntegral.integral_sub ((hi 1).intervalIntegrable _ _)
      ((hi (-1)).intervalIntegrable _ _), ← intervalIntegral.integral_smul_const]
  rw [← integral_cl fun u => (∫ v in (0:ℝ)..1, signDefect κ lam a b u v) • γ μ]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [← intervalIntegral.integral_sub ((hv 1 u).intervalIntegrable _ _)
    ((hv (-1) u).intervalIntegrable _ _), ← intervalIntegral.integral_smul_const,
    ← integral_cl fun v => signDefect κ lam a b (cl u) v • γ μ]
  exact intervalIntegral.integral_congr fun v _ => bracket_sub κ lam a b μ (cl u) (cl v)

/-- For `b = 0` and `a` orthogonal to the time axis the defect is a real number. -/
private lemma signDefect_eq {a : E4} (ha : a 3 = 0) (u v : ℝ) :
    signDefect κ lam a 0 u v = ((2 * u * (1 - u) * (‖a‖ ^ 2 * (1 - u * v))
      * (Lam0Sq κ lam u + u * v * (1 - u * v) * ‖a‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  have h1 := dot_mom κ a
  rw [ha] at h1; simp only [ofReal_zero, mul_zero, add_zero] at h1
  have h2 := dot_mom_zero κ
  have h3 : dot (mom κ a - mom κ 0) (mom κ a - mom κ 0) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dot, mom, Fin.sum_univ_four, ← pow_two]
  rw [signDefect, offShell, LamSq, h1, h2, h3, Lam0Sq]
  push_cast
  congr 2 <;> ring

/-- The bracket of (42) with (31) as printed has a different integral from the one with the
corrected sign, for every real `k ≠ 0` orthogonal to the time axis. -/
theorem integral_bracket_printed_ne [CompleteSpace A] [Nontrivial A] (h : EuclideanGamma γ)
    (hκ : 0 < κ) (hl : 0 < lam) {k : E4} (hk : k ≠ 0) (hk3 : k 3 = 0) (μ : Fin 4) :
    ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, (u:ℂ) • bracket γ 1 κ lam (-k) 0 μ u v
      ≠ ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, (u:ℂ) • bracket γ (-1) κ lam (-k) 0 μ u v := by
  rw [← sub_ne_zero, integral_bracket_sub hκ hl]
  have hγ : γ μ ≠ 0 := fun h0 => by simpa [h0] using h.sq μ
  refine smul_ne_zero ?_ hγ
  have hk' : (-k) 3 = 0 := by simp [hk3]
  have hn : 0 < ‖-k‖ ^ 2 := by rw [norm_neg]; positivity
  simp_rw [signDefect_eq hk', intervalIntegral.integral_ofReal]
  rw [ofReal_ne_zero]
  set n := ‖-k‖ ^ 2
  have hD : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1,
      0 < Lam0Sq κ lam u + u * v * (1 - u * v) * n := fun u hu v hv => by
    have h1 := Lam0Sq_pos hκ hl hu
    have h2 : 0 ≤ 1 - u * v := by nlinarith [hu.1, hu.2, hv.1, hv.2]
    have h3 := mul_nonneg hu.1 hv.1
    positivity
  set F : ℝ → ℝ → ℝ := fun u v => 2 * u * (1 - u) * (n * (1 - u * v))
      * (Lam0Sq κ lam u + u * v * (1 - u * v) * n)⁻¹ with hF
  have hFc : Continuous fun w : ℝ × ℝ => F (cl w.1) (cl w.2) := by
    have := continuous_cl
    refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by unfold Lam0Sq; fun_prop) fun w =>
      (hD _ (cl_mem _) _ (cl_mem _)).ne')
  have hpos : ∀ u ∈ Ioo (0:ℝ) 1, ∀ v ∈ Ioo (0:ℝ) 1, 0 < F u v := fun u hu v hv => by
    have h1 := hD u (Ioo_subset_Icc_self hu) v (Ioo_subset_Icc_self hv)
    have h2 : 0 < 1 - u := by linarith [hu.2]
    have h3 : 0 < 1 - u * v := by nlinarith [hu.1, hu.2, hv.1, hv.2]
    have h4 := hu.1
    simp only [hF]; positivity
  have hin : ∀ u ∈ Ioo (0:ℝ) 1, 0 < ∫ v in (0:ℝ)..1, F (cl u) (cl v) := fun u hu =>
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hFc.comp (Continuous.prodMk_right u)).intervalIntegrable _ _)
      (fun v hv => by
        rw [cl_of_mem (Ioo_subset_Icc_self hu), cl_of_mem (Ioo_subset_Icc_self hv)]
        exact hpos u hu v hv) zero_lt_one
  have hout : 0 < ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, F (cl u) (cl v) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc 0 1)
        |>.intervalIntegrable _ _) hin zero_lt_one
  have e : ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, F (cl u) (cl v)
      = ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, F u v := by
    rw [← integral_cl fun u => ∫ v in (0:ℝ)..1, F u v]
    exact intervalIntegral.integral_congr fun u _ => integral_cl (F (cl u))
  rw [e] at hout
  exact hout.ne'

end KarplusKroll
