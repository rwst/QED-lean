/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.ForMathlib.Analysis.SpecialFunctions.LogSqIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The last integral of diagram IIc

The magnetic moment of diagram IIc becomes an integral over one variable, with products of two
logarithms and one combination of dilogarithms. Here it is evaluated.

## Main statements

* `KarplusKroll.integral_lastIIc`: the value
  `-37/24 + π²/18 + (π²/3) log 2 - ½ Li₃(1)`.
-/

public section

open Set Filter Topology MeasureTheory Real

namespace KarplusKroll

/-- The combination of dilogarithms that comes from the integral of a logarithm over the last but
one variable. -/
@[expose] noncomputable def dilogH (a : ℝ) : ℝ := li2 a - li2 ((2 * a - 1) / a)

/-- The last integrand of diagram IIc. -/
@[expose] noncomputable def lastIIc (a : ℝ) : ℝ :=
  dilogH a * (log a * (-6 / (1 - a) ^ 2 + 8 / (1 - a) ^ 3 - 1 / (1 - a) ^ 4)
      - 2 / (1 - a) + 15 / (2 * (1 - a) ^ 2) - 1 / (1 - a) ^ 3)
    + log a ^ 2 * (-8 / (2 * a - 1) - 4 / (1 - a) - 17 / (2 * (1 - a) ^ 2) + 5 / (1 - a) ^ 3
      + 2 / (1 - a) ^ 4)
    + log a * log (1 - a) * (8 / (2 * a - 1) + 6 / (1 - a) - 1 / (1 - a) ^ 2)
    + log a * (a / 2 - 1 - 6 / (2 * a - 1) - 9 / (1 - a) + 12 / (1 - a) ^ 2 + 4 / (1 - a) ^ 3)
    + log (1 - a) * (6 / (2 * a - 1) - 1 / (1 - a) - 1 / (2 * a ^ 2))
    + (-3 * a ^ 2 / 8 + 7 / 8 + 7 / (1 - a) + 2 / (1 - a) ^ 2 - 1 / (2 * a))

/-- The part of `lastIIc` without an elementary primitive. -/
private noncomputable def restIIc (a : ℝ) : ℝ :=
  -(1 / 6) * (log a ^ 2 / (1 - a)) - 4 / 3 * (log a * log (1 - a) / (1 - a))
    - 2 / 3 * ((log a ^ 2 - log (1 - a) ^ 2) / (2 * a - 1))

private lemma integral_restIIc : IntervalIntegrable restIIc volume 0 1 ∧
    ∫ a in (0:ℝ)..1, restIIc a = π ^ 2 / 3 * log 2 - 1 / 2 * li3 1 := by
  obtain ⟨i1, e1⟩ := integral_log_sq_div_one_sub
  obtain ⟨i2, e2⟩ := integral_log_mul_log_div_one_sub
  obtain ⟨i3, e3⟩ := integral_log_sq_sub_log_sq_div
  have h1 := i1.const_mul (-(1 / 6))
  have h2 := i2.const_mul (4 / 3)
  have h3 := i3.const_mul (2 / 3)
  refine ⟨(h1.sub h2).sub h3, ?_⟩
  simp only [restIIc]
  rw [intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, e1, e2, e3]
  ring

/-- A primitive of `lastIIc - restIIc`. -/
private noncomputable def primIIc (a : ℝ) : ℝ :=
  dilogH a * (log a * (7 / 3 - 6 * (1 - a)⁻¹ + 4 * ((1 - a) ^ 2)⁻¹ - 1 / 3 * ((1 - a) ^ 3)⁻¹)
      - log (1 - a) / 3 - 10 / 3 + 23 / 6 * (1 - a)⁻¹ - 1 / 3 * ((1 - a) ^ 2)⁻¹)
    + li2 a / 2 + log a ^ 2 * log (1 - a) / 6
    + log a ^ 2 * (29 / 12 - 11 / 2 * (1 - a)⁻¹ + 7 / 3 * ((1 - a) ^ 2)⁻¹ + 2 / 3 * ((1 - a) ^ 3)⁻¹)
    - 2 / 3 * (log a * log (1 - a) ^ 2)
    + log a * log (1 - a) * (7 / 6 - 1 / 3 * (1 - a)⁻¹)
    + log a * (a ^ 2 / 4 - a - 20 / 3 + 16 / 3 * (1 - a)⁻¹ + 4 / 3 * ((1 - a) ^ 2)⁻¹)
    + log (1 - a) * (-5 / 6 + 1 / 2 * a⁻¹)
    + (-a ^ 3 / 8 - a ^ 2 / 8 + 15 * a / 8 + 2 / 3 * (1 - a)⁻¹)

private lemma div_lt_one' {a : ℝ} (h : a ∈ Ioo (0:ℝ) 1) : (2 * a - 1) / a < 1 := by
  rw [div_lt_one h.1]; linarith [h.2]

private lemma hasDerivAt_dilogH {a : ℝ} (h : a ∈ Ioo (0:ℝ) 1) (h2 : a ≠ 1 / 2) :
    HasDerivAt dilogH (-2 * log (1 - a) / a + log a / a
      - 2 * (log a - log (1 - a)) / (2 * a - 1)) a := by
  have h0 := h.1.ne'
  have h1 : 0 < 1 - a := by linarith [h.2]
  have h3 : 2 * a - 1 ≠ 0 := fun h => h2 (by linarith)
  have hid := hasDerivAt_id a
  have hq : HasDerivAt (fun a : ℝ => (2 * a - 1) / a) (1 / a ^ 2) a :=
    (((hid.const_mul 2).sub_const 1).div hid h0).congr_deriv (by simp only [id]; ring)
  refine ((hasDerivAt_li2 h.2 h0).sub (HasDerivAt.comp a (h₂ := li2) (h := fun a : ℝ => (2 * a - 1) / a)
    (hasDerivAt_li2 (div_lt_one' h) (div_ne_zero h3 h0)) hq)).congr_deriv ?_
  have e : 1 - (2 * a - 1) / a = (1 - a) / a := by field_simp; ring
  rw [e, log_div h1.ne' h0]
  generalize log (1 - a) = q
  generalize log a = l
  have e2 : -(q - l) / ((2 * a - 1) / a) * (1 / a ^ 2) = (l - q) / (a * (2 * a - 1)) := by
    field_simp; ring
  rw [e2]
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * a - 1 := ⟨_, rfl⟩
  rw [← hs] at h3 ⊢
  field_simp
  rw [hs]; ring

private lemma hasDerivAt_primIIc {a : ℝ} (h : a ∈ Ioo (0:ℝ) 1) (h2 : a ≠ 1 / 2) :
    HasDerivAt primIIc (lastIIc a - restIIc a) a := by
  have h0 := h.1.ne'
  have h1 : 1 - a ≠ 0 := by linarith [h.2]
  have h3 : 2 * a - 1 ≠ 0 := fun h => h2 (by linarith)
  have hid := hasDerivAt_id a
  have hs := hid.const_sub 1
  have hl := hasDerivAt_log h0
  have hq := hs.log h1
  have hH := hasDerivAt_dilogH h h2
  have hD := hasDerivAt_li2 h.2 h0
  -- the negative powers of `1 - a`
  have i1 : HasDerivAt (fun a : ℝ => (1 - a)⁻¹) ((1 - a) ^ 2)⁻¹ a :=
    (hs.inv h1).congr_deriv (by simp)
  have i2 : HasDerivAt (fun a : ℝ => ((1 - a) ^ 2)⁻¹) (2 * ((1 - a) ^ 3)⁻¹) a :=
    ((hs.pow 2).inv (pow_ne_zero 2 h1)).congr_deriv (by simp only [id]; field_simp; norm_num; ring)
  have i3 : HasDerivAt (fun a : ℝ => ((1 - a) ^ 3)⁻¹) (3 * ((1 - a) ^ 4)⁻¹) a :=
    ((hs.pow 3).inv (pow_ne_zero 3 h1)).congr_deriv (by simp only [id]; field_simp; norm_num; ring)
  have i0 := hid.inv h0
  have c1 := hH.mul (((((hl.mul ((((i1.const_mul 6).const_sub (7 / 3)).add (i2.const_mul 4)).sub
    (i3.const_mul (1 / 3)))).sub (hq.div_const 3)).sub_const (10 / 3)).add
      (i1.const_mul (23 / 6))).sub (i2.const_mul (1 / 3)))
  have c2 := ((hD.div_const 2).add (((hl.pow 2).mul hq).div_const 6))
  have c3 := (hl.pow 2).mul ((((i1.const_mul (11 / 2)).const_sub (29 / 12)).add
    (i2.const_mul (7 / 3))).add (i3.const_mul (2 / 3)))
  have c4 := (hl.mul (hq.pow 2)).const_mul (2 / 3)
  have c5 := (hl.mul hq).mul ((i1.const_mul (1 / 3)).const_sub (7 / 6))
  have c6 := hl.mul (((((((hid.pow 2).div_const 4).sub hid).sub_const (20 / 3)).add
    (i1.const_mul (16 / 3))).add (i2.const_mul (4 / 3))))
  have c7 := hq.mul ((i0.const_mul (1 / 2)).const_add (-5 / 6))
  have c8 := ((((hid.pow 3).neg.div_const 8).sub ((hid.pow 2).div_const 8)).add
    ((hid.const_mul 15).div_const 8)).add (i1.const_mul (2 / 3))
  refine (((((((c1.add c2).add c3).sub c4).add c5).add c6).add c7).add c8).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
  · simp only [id, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.inv_apply,
      Nat.cast_ofNat, Nat.reduceSub, pow_one, lastIIc, restIIc]
    generalize dilogH a = H
    generalize log (1 - a) = q
    generalize log a = l
    field_simp
    ring
  · refine Eventually.of_forall fun x => ?_
    simp only [id, Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.inv_apply, primIIc,
      Pi.neg_apply]
    ring

/-! ## The limits at the end points -/

private lemma nhdsGT_le {f : ℝ → ℝ} (h : ContinuousAt f 0) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
  h.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_log_pow (n : ℕ) : Tendsto (fun x : ℝ => x * log x ^ n) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).comp tendsto_inv_nhdsGT_zero
  have h2 := h.const_mul ((-1) ^ n)
  rw [mul_zero] at h2
  refine h2.congr fun x => ?_
  simp only [Function.comp_apply, log_inv, one_mul, add_zero, div_inv_eq_mul]
  rw [← mul_assoc, ← mul_pow]
  simp [mul_comm]

private lemma dilogH_one_sub {x : ℝ} (hx : x ∈ Ioo (0:ℝ) (1 / 2)) : dilogH (1 - x)
    = li2 (x / (1 - x)) + log (x / (1 - x)) * log (1 - x / (1 - x))
      - li2 x - log x * log (1 - x) := by
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have hy : x / (1 - x) ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos hx.1 h1, by rw [div_lt_one h1]; linarith [hx.2]⟩
  have e1 := li2_add_li2_one_sub (x := x) ⟨hx.1, by linarith [hx.2]⟩
  have e2 := li2_add_li2_one_sub hy
  have e3 : (2 * (1 - x) - 1) / (1 - x) = 1 - x / (1 - x) := by field_simp; ring
  rw [dilogH, e3]
  linarith

private lemma tendsto_dilogH_one : Tendsto (fun x => dilogH (1 - x)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x => dilogH (1 - x) * log x) (𝓝[>] 0) (𝓝 0) := by
  have hs : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo (0:ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have dl : DifferentiableAt ℝ (fun x : ℝ => log (1 - x)) 0 :=
    ((differentiableAt_const _).sub differentiableAt_id).log (by norm_num)
  have dy : DifferentiableAt ℝ (fun x : ℝ => x / (1 - x)) 0 :=
    differentiableAt_id.div ((differentiableAt_const _).sub differentiableAt_id) (by norm_num)
  have d1 : DifferentiableAt ℝ (fun x : ℝ => li2 (x / (1 - x))) 0 :=
    DifferentiableAt.comp (0:ℝ) (g := li2) (by simpa using differentiableAt_li2 zero_lt_one) dy
  have d2 : DifferentiableAt ℝ (fun x : ℝ => log (1 - x / (1 - x))) 0 :=
    ((differentiableAt_const _).sub dy).log (by norm_num)
  have d3 := differentiableAt_li2 zero_lt_one
  -- the parts of `dilogH (1 - x)` with and without `log x`
  set g : ℝ → ℝ := fun x => li2 (x / (1 - x)) - log (1 - x) * log (1 - x / (1 - x)) - li2 x
  set k : ℝ → ℝ := fun x => log (1 - x / (1 - x)) - log (1 - x)
  have hg : DifferentiableAt ℝ g 0 := (d1.sub (dl.mul d2)).sub d3
  have hk : DifferentiableAt ℝ k 0 := d2.sub dl
  have g0 : g 0 = 0 := by simp [g]
  have k0 : k 0 = 0 := by simp [k]
  have e : ∀ᶠ x : ℝ in 𝓝[>] 0, dilogH (1 - x) = g x + log x * k x := hs.mono fun x hx => by
    have h1 : 0 < 1 - x := by linarith [hx.2]
    rw [dilogH_one_sub hx, log_div hx.1.ne' h1.ne']
    simp only [g, k]; ring
  have t0 := nhdsGT_le hg.continuousAt
  have t1 := tendsto_log_mul_zero hg g0
  have t2 := tendsto_log_mul_zero hk k0
  have t3 := tendsto_log_sq_mul_zero hk k0
  rw [g0] at t0
  constructor
  · have := t0.add t2
    rw [add_zero] at this
    exact this.congr' (e.mono fun x hx => hx.symm)
  · have := t1.add t3
    rw [add_zero] at this
    refine this.congr' (e.mono fun x hx => ?_)
    simp only [hx]; ring

private lemma tendsto_dilogH_zero :
    Tendsto (fun a => dilogH a - log a ^ 2 / 2) (𝓝[>] 0) (𝓝 (π ^ 2 / 6)) := by
  have hs : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioo (0:ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have dl : DifferentiableAt ℝ (fun a : ℝ => log (1 - 2 * a)) 0 :=
    ((differentiableAt_const _).sub (differentiableAt_id.const_mul 2)).log (by norm_num)
  have c1 : ContinuousAt (fun a : ℝ => li2 (a / (2 * a - 1))) 0 :=
    ContinuousAt.comp (g := li2) (by simpa using continuousAt_li2 zero_le_one)
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
  have c2 : ContinuousAt (fun a => li2 a + (li2 (a / (2 * a - 1)) + log (1 - 2 * a) ^ 2 / 2)
      + π ^ 2 / 6) 0 := (continuousAt_li2 zero_le_one).add (c1.add
    ((dl.continuousAt.pow 2).div_const 2)) |>.add_const (π ^ 2 / 6)
  have h := (nhdsGT_le c2).sub (tendsto_log_mul_zero dl (by simp))
  have h' : Tendsto (fun a => li2 a + (li2 (a / (2 * a - 1)) + log (1 - 2 * a) ^ 2 / 2) + π ^ 2 / 6
      - log a * log (1 - 2 * a)) (𝓝[>] 0) (𝓝 (π ^ 2 / 6)) := by
    simpa using h
  refine h'.congr' (hs.mono fun a ha => ?_)
  have h1 : 0 < 1 - 2 * a := by linarith [ha.2]
  have hx : (2 * a - 1) / a < 0 := div_neg_of_neg_of_pos (by linarith) ha.1
  have e := li2_add_li2_inv hx
  rw [inv_div, show -((2 * a - 1) / a) = (1 - 2 * a) / a by ring,
    log_div h1.ne' ha.1.ne'] at e
  simp only [dilogH]
  linear_combination e

private lemma tendsto_log_pow_mul (n : ℕ) {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0)
    (h0 : g 0 = 0) : Tendsto (fun x => log x ^ n * g x) (𝓝[>] 0) (𝓝 0) := by
  have h2 := (hasDerivAt_iff_tendsto_slope.1 hg.hasDerivAt).mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  have h3 := (tendsto_log_pow n).mul h2
  rw [zero_mul] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have : x ≠ 0 := ne_of_gt hx
  simp only [slope_def_field, h0, sub_zero]; field_simp

private lemma tendsto_primIIc_zero : Tendsto primIIc (𝓝[>] 0) (𝓝 (π ^ 2 / 36 + 1 / 6)) := by
  have dq : DifferentiableAt ℝ (fun x : ℝ => log (1 - x)) 0 :=
    ((differentiableAt_const _).sub differentiableAt_id).log (by norm_num)
  have i1 : DifferentiableAt ℝ (fun x : ℝ => (1 - x)⁻¹) 0 := by
    refine DifferentiableAt.inv (by fun_prop) (by norm_num)
  have i2 : DifferentiableAt ℝ (fun x : ℝ => ((1 - x) ^ 2)⁻¹) 0 := by
    refine DifferentiableAt.inv (by fun_prop) (by norm_num)
  have i3 : DifferentiableAt ℝ (fun x : ℝ => ((1 - x) ^ 3)⁻¹) 0 := by
    refine DifferentiableAt.inv (by fun_prop) (by norm_num)
  set A : ℝ → ℝ := fun a => 7 / 3 - 6 * (1 - a)⁻¹ + 4 * ((1 - a) ^ 2)⁻¹ - 1 / 3 * ((1 - a) ^ 3)⁻¹
  set B : ℝ → ℝ := fun a => -10 / 3 + 23 / 6 * (1 - a)⁻¹ - 1 / 3 * ((1 - a) ^ 2)⁻¹
  set C : ℝ → ℝ := fun a =>
    29 / 12 - 11 / 2 * (1 - a)⁻¹ + 7 / 3 * ((1 - a) ^ 2)⁻¹ + 2 / 3 * ((1 - a) ^ 3)⁻¹
  set F : ℝ → ℝ := fun a => -(2 / 3) * log (1 - a) ^ 2 + log (1 - a) * (7 / 6 - 1 / 3 * (1 - a)⁻¹)
    + (a ^ 2 / 4 - a - 20 / 3 + 16 / 3 * (1 - a)⁻¹ + 4 / 3 * ((1 - a) ^ 2)⁻¹)
  set P : ℝ → ℝ := fun a => li2 a / 2 - 5 / 6 * log (1 - a)
    + (-a ^ 3 / 8 - a ^ 2 / 8 + 15 * a / 8 + 2 / 3 * (1 - a)⁻¹)
  have dA : DifferentiableAt ℝ A 0 := by fun_prop
  have dB : DifferentiableAt ℝ B 0 := by fun_prop
  have dC : DifferentiableAt ℝ C 0 := by fun_prop
  have dF : DifferentiableAt ℝ F 0 := by fun_prop
  have d2 := differentiableAt_li2 zero_lt_one
  have dP : DifferentiableAt ℝ P 0 := by fun_prop
  have hA : A 0 = 0 := by norm_num [A]
  have t1 := tendsto_log_pow_mul 3 dA hA
  have t2 := tendsto_log_pow_mul 2 ((dB.div_const 2).add dC) (by norm_num [B, C])
  have t3 := tendsto_log_pow_mul 1 dF (by norm_num [F])
  have t4 := tendsto_log_pow_mul 1 dA hA
  have t5 := nhdsGT_le (dB.sub (dq.div_const 3)).continuousAt
  have t6 := nhdsGT_le dP.continuousAt
  have t7 : Tendsto (fun a : ℝ => log (1 - a) / a) (𝓝[>] 0) (𝓝 (-1)) := by
    have hd : HasDerivAt (fun x : ℝ => log (1 - x)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_sub 1).log (by norm_num)
    refine ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsGT_le_nhdsNE (0:ℝ))).congr fun x => ?_
    simp [slope_def_field]
  have h := (((((t1.div_const 2).add t2).add t3).add (tendsto_dilogH_zero.mul (t4.add t5))).add
    t6).add (t7.div_const 2)
  have e : (0:ℝ) / 2 + 0 + 0 + π ^ 2 / 6 * (0 + (B - fun x => log (1 - x) / 3) 0) + P 0 + -1 / 2
      = π ^ 2 / 36 + 1 / 6 := by
    simp only [Pi.sub_apply, B, P, li2_zero, sub_zero, log_one]; norm_num; ring
  rw [e] at h
  refine h.congr fun a => ?_
  simp only [primIIc, Pi.add_apply, Pi.sub_apply, A, B, C, F, P, pow_one]
  ring

private lemma tendsto_primIIc_one : Tendsto primIIc (𝓝[<] 1) (𝓝 (π ^ 2 / 12 - 11 / 8)) := by
  refine tendsto_nhdsLT_one_of_comp ?_
  set r : ℝ → ℝ := fun x => (log (1 - x) + x + x ^ 2 / 2 + x ^ 3 / 3) / x ^ 3
  have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo (0:ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => 2 * x) (hsmall.mono fun x hx => ?_)
      (by simpa using hid.const_mul 2)
    have hx0 := hx.1
    have hb := Real.abs_log_sub_add_sum_range_le (x := x) (by
      rw [abs_of_pos hx0]; linarith [hx.2]) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_of_pos hx0] at hb
    norm_num at hb
    have e : log (1 - x) + x + x ^ 2 / 2 + x ^ 3 / 3 = x + x ^ 2 / 2 + x ^ 3 / 3 + log (1 - x) := by
      ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hx0 3), div_le_iff₀ (pow_pos hx0 3), e]
    refine hb.trans ?_
    rw [div_le_iff₀ (by linarith [hx.2])]
    have : 0 < x ^ 4 := by positivity
    nlinarith [hx.2]
  have t1 := tendsto_log_pow 1
  have t2 := tendsto_log_pow 2
  have hi : Tendsto (fun x : ℝ => (1 - x)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have : ContinuousAt (fun x : ℝ => (1 - x)⁻¹) 0 := ContinuousAt.inv₀ (by fun_prop) (by norm_num)
    simpa using nhdsGT_le this
  have hl : Tendsto (fun x => li2 (1 - x)) (𝓝[>] 0) (𝓝 (π ^ 2 / 6)) := by
    have : ContinuousAt (fun x : ℝ => li2 (1 - x)) 0 :=
      ContinuousAt.comp (g := li2) (by simpa using continuousAt_li2 le_rfl) (by fun_prop)
    simpa [li2_one] using nhdsGT_le this
  obtain ⟨h0, h1⟩ := tendsto_dilogH_one
  -- the function in terms of quantities that have limits
  set P : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun z =>
    let R := z.1; let s := z.2.1; let u := z.2.2.1; let w := z.2.2.2.1; let i := z.2.2.2.2.1
    let H := z.2.2.2.2.2.1; let K := z.2.2.2.2.2.2.1; let D := z.2.2.2.2.2.2.2;
    -K / 3 + H * (-7 * R ^ 3 / 9 + 5 * R ^ 2 / 6 - 2 * R / 3 + s * (7 * R ^ 3 / 3 - 6 * R ^ 2 + 4 * R
      - 1 / 3) + 7 / 9) + D / 2 + w * (2 / 3 + R / 3 + 2 * R ^ 2 / 9 - 2 * R ^ 2 * s / 3)
    - u * i * ((4 * R ^ 6 + 8 * R ^ 5 + 21 * R ^ 4 - 81 * R ^ 3 - 18 * R ^ 2 - 150 * R + 108
        + s ^ 2 * (36 * R ^ 6 - 36 * R ^ 5)
        + s * (-24 * R ^ 6 - 12 * R ^ 5 - 36 * R ^ 4 + 324 * R ^ 3 - 324 * R ^ 2 + 72 * R)) / 216)
    + (29 * R ^ 6 / 108 + R ^ 5 / 9 + 151 * R ^ 4 / 432 + 35 * R ^ 3 / 108 + 5 * R ^ 2 / 24 + R / 2
      + s ^ 2 * (29 * R ^ 6 / 12 - 11 * R ^ 5 / 2 + 7 * R ^ 4 / 3 + 2 * R ^ 3 / 3)
      + s * (-29 * R ^ 6 / 18 + 3 * R ^ 5 / 2 - 7 * R ^ 4 / 18 + 29 * R ^ 3 / 36) - 11 / 8)
  have hP : Continuous P := by fun_prop
  have h := (hP.tendsto (0, 0, 0, 0, 1, 0, 0, π ^ 2 / 6)).comp
    (hid.prodMk_nhds (hr.prodMk_nhds (t1.prodMk_nhds (t2.prodMk_nhds (hi.prodMk_nhds
      (h0.prodMk_nhds (h1.prodMk_nhds hl)))))))
  have e0 : P (0, 0, 0, 0, 1, 0, 0, π ^ 2 / 6) = π ^ 2 / 12 - 11 / 8 := by
    simp only [P]; ring
  rw [e0] at h
  refine h.congr' (hsmall.mono fun x hx => ?_)
  have hx0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  have e : log (1 - x) = -x - x ^ 2 / 2 - x ^ 3 / 3 + x ^ 3 * r x := by
    simp only [r]; field_simp; ring
  simp only [Function.comp_apply, P, primIIc, sub_sub_cancel]
  rw [e]
  generalize r x = R
  generalize dilogH (1 - x) = H
  generalize li2 (1 - x) = D
  generalize log x = q
  field_simp
  ring

private lemma continuousAt_primIIc {a : ℝ} (h : a ∈ Ioo (0:ℝ) 1) : ContinuousAt primIIc a := by
  have h0 := h.1.ne'
  have h1 : 1 - a ≠ 0 := by linarith [h.2]
  have hl := continuousAt_log h0
  have hq : ContinuousAt (fun a : ℝ => log (1 - a)) a := ContinuousAt.log (by fun_prop) h1
  have hD := continuousAt_li2 h.2.le
  have hH : ContinuousAt dilogH a := hD.sub (ContinuousAt.comp (g := li2)
    (continuousAt_li2 (div_lt_one' h).le) (ContinuousAt.div (by fun_prop) (by fun_prop) h0))
  unfold primIIc
  fun_prop (disch := first | exact h1 | exact h0 | exact pow_ne_zero _ h1)

/-- **The last integral of diagram IIc.** -/
theorem integral_lastIIc (h : IntervalIntegrable lastIIc volume 0 1) :
    ∫ a in (0:ℝ)..1, lastIIc a
      = -37 / 24 + π ^ 2 / 18 + π ^ 2 / 3 * log 2 - 1 / 2 * li3 1 := by
  obtain ⟨hr, er⟩ := integral_restIIc
  have hd := h.sub hr
  have s1 : uIcc (0:ℝ) (1 / 2) ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl (by norm_num)
  have s2 : uIcc (1 / 2:ℝ) 1 ⊆ uIcc 0 1 := by
    rw [uIcc_of_le (by norm_num), uIcc_of_le zero_le_one]; exact Icc_subset_Icc (by norm_num) le_rfl
  have hc := continuousAt_primIIc (a := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (0:ℝ) < 1 / 2)
    (fun a ha => hasDerivAt_primIIc ⟨ha.1, by linarith [ha.2]⟩ ha.2.ne) (hd.mono_set s1)
    tendsto_primIIc_zero (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have e2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (1 / 2:ℝ) < 1)
    (fun a ha => hasDerivAt_primIIc ⟨by linarith [ha.1], ha.2⟩ ha.1.ne') (hd.mono_set s2)
    (hc.tendsto.mono_left nhdsWithin_le_nhds) tendsto_primIIc_one
  have e3 := intervalIntegral.integral_add_adjacent_intervals (hd.mono_set s1) (hd.mono_set s2)
  rw [e1, e2, intervalIntegral.integral_sub h hr, er] at e3
  linarith

end KarplusKroll
