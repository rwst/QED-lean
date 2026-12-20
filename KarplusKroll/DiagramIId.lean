/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.ParamBounds

/-!
# Diagram IId and its magnetic moment for a fixed photon mass

In diagram IId the electron propagator `S(p₂-k)` of the one-loop vertex is replaced by its
renormalized second-order correction, Karplus–Kroll (23). The correction is derived from the Feynman
rules in `KarplusKroll.SelfEnergyRenormalized`, and (43) with its prefactor in
`KarplusKroll.PrefactorIId`.

## Main definitions and statements

* `KarplusKroll.selfBar`: the correction (23) to the propagator, without the factor `α/2π`.
* `KarplusKroll.integrand43`: the integrand of (43) at fixed `k`. In (43) the second numerator is
  printed with `p₁ - k`. It must be `p₂ - k`, as in (54).
* `KarplusKroll.isMagneticMoment_IId`: the magnetic moment is the integral (56).
* `KarplusKroll.integrable_vertexIId`: the integral over `k` converges absolutely.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A}

/-- The factor `1 - 2κ²u(1+u)z/Λ₀²` in (22). -/
@[expose] noncomputable def selfRatio (κ lam u z : ℝ) : ℝ :=
  1 - 2 * κ ^ 2 * u * (1 + u) * z / Lam0Sq κ lam u

/-- The denominator `Λ₀² + (p²+κ²)u(1-u)z` in (22). -/
@[expose] noncomputable def selfDen (κ lam u z : ℝ) (p : Fin 4 → ℂ) : ℂ :=
  Lam0Sq κ lam u + (dot p p + κ ^ 2) * (u * (1 - u) * z)

/-- The integrand of the renormalized correction to the electron propagator in (23). -/
@[expose] noncomputable def selfBracket (γ : Fin 4 → A) (κ lam : ℝ) (p : Fin 4 → ℂ) (u z : ℝ) : A :=
  (u * (1 - u) : ℂ) • (selfDen κ lam u z p)⁻¹
    • (((1 - u) * selfRatio κ lam u z : ℂ) • electronNum γ κ p + (κ * (1 + u) : ℂ) • 1)

/-- The renormalized correction (23) to the electron propagator in momentum space, without the
factor `α/2π`. -/
@[expose] noncomputable def selfBar (γ : Fin 4 → A) (κ lam : ℝ) (p : Fin 4 → ℂ) : A :=
  ∫ u in (0:ℝ)..1, ∫ z in (0:ℝ)..1, selfBracket γ κ lam p u z

/-- The electron line of diagram IId, with `p₂ - k = mom κ (-k)`. -/
@[expose] noncomputable def lineIId (γ : Fin 4 → A) (κ lam : ℝ) (p₁ : Fin 4 → ℂ) (k : E4)
    (μ : Fin 4) : A :=
  ∑ ν, γ ν * electronProp γ κ (p₁ - fun i => (k i : ℂ)) * γ μ * selfBar γ κ lam (mom κ (-k)) * γ ν

/-- The integrand of Karplus–Kroll (43) at fixed `k`, without the prefactor and the external
spinors, and with `p₂ - k` in the second numerator. -/
@[expose] noncomputable def integrand43 (γ : Fin 4 → A) (κ lam : ℝ) (p₁ : Fin 4 → ℂ) (k : E4)
    (μ : Fin 4) : A :=
  ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ • lineIId γ κ lam p₁ k μ

/-- Diagram IId with its mirror image as a vertex, in units of `(α/π)²`, between electrons of
momentum `p₁ = i n` and `p₂` at rest, for `κ = 1`. The outer photon has the regulator `L`. The factor
`-1/4π²` is the prefactor of (43) with `d⁴k = i d⁴k_E`, divided by the one of the Dirac vertex. -/
@[expose] noncomputable def vertexIId (γ : Fin 4 → A) (lam L : ℝ) (n : E4) (μ : Fin 4) : A :=
  (-(1 / (4 * Real.pi ^ 2)) : ℂ) • ∫ k : E4, photonReg lam L k • lineIId γ 1 lam (extMom n) k μ

/-- The integrand of (56) as a function of `((u, z), (v, w))`, for `κ = 1`. -/
@[expose] noncomputable def kernel56 (lam : ℝ) (x : (ℝ × ℝ) × ℝ × ℝ) : ℝ :=
  x.1.1 * (1 - x.1.1) * x.2.1 * (1 - x.2.1)
    * (x.2.1 * (1 - x.1.1) * selfRatio 1 lam x.1.1 x.1.2 - (1 + x.1.1))
    / ((x.2.1 ^ 2 + lam ^ 2 * (1 - x.2.1)) * x.1.1 * (1 - x.1.1) * x.1.2
      + x.2.1 * (1 - x.2.2) * Lam0Sq 1 lam x.1.1)

/-- The magnetic moment of IId for a fixed photon mass, Karplus–Kroll (56), in units of `(α/π)²`. -/
@[expose] noncomputable def momentIId (lam : ℝ) : ℝ := ∫ x in unitSq ×ˢ unitSq, kernel56 lam x

/-! ## The integrand as a quadratic polynomial over denominators -/

lemma dot_extMom_sub {n : E4} (hn : ‖n‖ = 1) (k : E4) :
    dot (extMom n - fun i => (k i : ℂ)) (extMom n - fun i => (k i : ℂ)) + 1 = shiftDen n 0 k := by
  have h1 := dot_extMom hn
  have h2 := dot_ofReal n k
  have h3 := dot_ofReal k k
  have e : dot (extMom n) (fun i => (k i : ℂ)) = I * dot (fun i => (n i : ℂ)) fun i => (k i : ℂ) := by
    simp only [dot, extMom, Finset.mul_sum, mul_assoc]
  rw [dot_sub_self, e, h2, h3, shiftDen, real_inner_self_eq_norm_sq]
  push_cast
  linear_combination h1

lemma mom_neg (k : E4) : mom 1 (-k) = extMom restVec - fun i => (k i : ℂ) := by
  rw [extMom_restVec]; funext i; simp [mom]; ring

/-- The mass term of the inner denominator. -/
private noncomputable def massIId (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  Lam0Sq 1 lam p.1 / (p.1 * (1 - p.1) * p.2)

/-- The numerator of the outer loop. -/
private noncomputable def numIId (γ : Fin 4 → A) (lam : ℝ) (n : E4) (p : ℝ × ℝ) (μ : Fin 4) :
    QuadPoly A :=
  QuadPoly.bil (vertexForm γ μ) (-slashR γ n - 1) (fun i => (-I) • γ i)
    ((((1 - p.1) * selfRatio 1 lam p.1 p.2 : ℝ) : ℂ) • (-slashR γ restVec - 1)
      + ((1 + p.1 : ℝ) : ℂ) • 1)
    (fun i => (((1 - p.1) * selfRatio 1 lam p.1 p.2 : ℝ) : ℂ) • (-I) • γ i)

private lemma eval_numIId (lam : ℝ) (n : E4) (p : ℝ × ℝ) (μ : Fin 4) (z : Fin 4 → ℂ) :
    (numIId γ lam n p μ).eval z = vertexForm γ μ (electronNum γ 1 (extMom n - z))
      ((((1 - p.1) * selfRatio 1 lam p.1 p.2 : ℝ) : ℂ) • electronNum γ 1 (extMom restVec - z)
        + ((1 + p.1 : ℝ) : ℂ) • 1) := by
  rw [numIId, QuadPoly.eval_bil, electronNum_extMom_sub, electronNum_extMom_sub]
  congr 1
  simp only [smul_add, Finset.smul_sum, smul_smul]
  rw [add_right_comm]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← mul_assoc, mul_comm (z i)]

/-- The magnetic part of the numerator. -/
private noncomputable def magIId (lam : ℝ) (p q : ℝ × ℝ) : ℂ :=
  (((1 - p.1) * selfRatio 1 lam p.1 p.2 : ℝ) : ℂ) * (2 * q.1 * (1 - q.1))
    + ((1 + p.1 : ℝ) : ℂ) * (-2 * (1 - q.1))

private lemma hasMagneticPart_numIId (h : EuclideanGamma γ) (lam : ℝ) {n : E4} (hn : ‖n‖ = 1)
    (p q : ℝ × ℝ) : HasMagneticPart γ n (fun μ => (numIId γ lam n p μ).eval
      fun i => I * outerN n ((1:ℝ) • restVec) q.1 q.2 i) (magIId lam p q) := by
  have e1 := electronNum_shifted (γ := γ) n n restVec (q.1 * q.2) (q.1 * (1 - q.2))
  have e2 := electronNum_shifted (γ := γ) restVec n restVec (q.1 * q.2) (q.1 * (1 - q.2))
  have h2 := (magnetic_two h hn ((q.1 * q.2 : ℝ) : ℂ) ((q.1 * (1 - q.2) : ℝ) : ℂ)).smul
    (((1 - p.1) * selfRatio 1 lam p.1 p.2 : ℝ) : ℂ)
  have h1 := (magnetic_one h (n := n) ((q.1 * q.2 : ℝ) : ℂ) ((q.1 * (1 - q.2) : ℝ) : ℂ)).smul
    ((1 + p.1 : ℝ) : ℂ)
  convert h2.add h1 using 1
  · funext μ
    rw [eval_numIId, one_smul]
    simp only [outerN, e1, e2, map_add, map_smul]
    rfl
  · rw [magIId]; push_cast; ring

private lemma selfDen_eq (lam : ℝ) (k : E4) {p : ℝ × ℝ} (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) :
    selfDen 1 lam p.1 p.2 (mom 1 (-k))
      = ((p.1 * (1 - p.1) * p.2 : ℝ) : ℂ) * shiftDen ((1:ℝ) • restVec) (massIId lam p) k := by
  have h1 : ((p.1 * (1 - p.1) * p.2 : ℝ) : ℂ) ≠ 0 := by
    have := hp.1.1; have := hp.2.1; have : 0 < 1 - p.1 := by linarith [hp.1.2]
    exact ofReal_ne_zero.2 (by positivity)
  have h2 := dot_extMom_sub norm_restVec k
  rw [← mom_neg] at h2
  have h3 : shiftDen ((1:ℝ) • restVec) (massIId lam p) k
      = shiftDen restVec 0 k + (massIId lam p : ℂ) := by
    simp only [shiftDen, one_smul]; push_cast; ring
  rw [selfDen, h3, ← h2, massIId, mul_add, ofReal_div, mul_div_cancel₀ _ h1]
  push_cast; ring

private lemma selfDen_re_pos {lam : ℝ} (hl : 0 < lam) (k : E4) {p : ℝ × ℝ} (hp : p ∈ unitSq) :
    0 < (selfDen 1 lam p.1 p.2 (mom 1 (-k))).re := by
  have h2 := dot_extMom_sub norm_restVec k
  rw [← mom_neg] at h2
  have h3 := Lam0Sq_pos one_pos hl hp.1
  have h4 : 0 ≤ p.1 * (1 - p.1) * p.2 :=
    mul_nonneg (mul_nonneg hp.1.1 (by linarith [hp.1.2])) hp.2.1
  have e : selfDen 1 lam p.1 p.2 (mom 1 (-k))
      = Lam0Sq 1 lam p.1 + ((p.1 * (1 - p.1) * p.2 : ℝ) : ℂ) * shiftDen restVec 0 k := by
    rw [selfDen, ← h2]; push_cast; ring
  rw [e, add_re, ofReal_re, re_ofReal_mul, shiftDen_re]
  positivity

private lemma continuous_mom_neg : Continuous fun k : E4 => mom 1 (-k) := by
  refine continuous_pi fun i => ?_; simp only [mom, PiLp.neg_apply]; fun_prop

private lemma continuousOn_selfRatio {lam : ℝ} (hl : 0 < lam) :
    ContinuousOn (fun p : ℝ × ℝ => selfRatio 1 lam p.1 p.2) unitSq := by
  unfold selfRatio Lam0Sq
  refine continuousOn_const.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_)
  exact (Lam0Sq_pos one_pos hl hp.1).ne'

private lemma integrableOn_selfBracket {lam : ℝ} (hl : 0 < lam) (k : E4) :
    IntegrableOn (fun p : ℝ × ℝ => selfBracket γ 1 lam (mom 1 (-k)) p.1 p.2) unitSq := by
  refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
  unfold selfBracket
  have h1 : ContinuousOn (fun p : ℝ × ℝ => (selfDen 1 lam p.1 p.2 (mom 1 (-k)))⁻¹) unitSq := by
    refine ContinuousOn.inv₀ (by unfold selfDen Lam0Sq; fun_prop) fun p hp h0 => ?_
    have := selfDen_re_pos hl k hp
    rw [h0] at this; exact lt_irrefl _ this
  have h2 := continuous_ofReal.comp_continuousOn (continuousOn_selfRatio hl)
  refine ContinuousOn.smul (by fun_prop) (h1.smul (ContinuousOn.add (ContinuousOn.smul
    (ContinuousOn.mul (by fun_prop) h2) continuousOn_const) (by fun_prop)))

/-- The electron line of IId as an integral over the parameters of the self-energy. -/
private lemma photonReg_smul_lineIId [CompleteSpace A] {lam : ℝ} (hl : 0 < lam) (L : ℝ) {n : E4}
    (hn : ‖n‖ = 1) (μ : Fin 4) (k : E4) :
    photonReg lam L k • lineIId γ 1 lam (extMom n) k μ
      = ∫ p in unitSq, ((p.2⁻¹ : ℝ) : ℂ) • (photonReg lam L k
        * (shiftDen n 0 k * shiftDen ((1:ℝ) • restVec) (massIId lam p) k)⁻¹)
          • (numIId γ lam n p μ).eval fun i => (k i : ℂ) := by
  have hi := integrableOn_selfBracket (γ := γ) hl k
  have e1 : selfBar γ 1 lam (mom 1 (-k))
      = ∫ p in unitSq, selfBracket γ 1 lam (mom 1 (-k)) p.1 p.2 := integral_unitSq hi
  have e2 : lineIId γ 1 lam (extMom n) k μ = ∫ p in unitSq, vertexForm γ μ
      (electronProp γ 1 (extMom n - fun i => (k i : ℂ)))
        (selfBracket γ 1 lam (mom 1 (-k)) p.1 p.2) := by
    simp only [lineIId, ofReal_one, e1, vertexForm_apply]
    rw [integral_finsetSum _ fun ν _ => (hi.const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [integral_mul_const_of_integrable (hi.const_mul _), integral_const_mul_of_integrable hi]
  rw [e2, ← integral_smul]
  refine integral_congr_ae (ae_mem_unitSq.mono fun p hp => ?_)
  simp only
  have h1 : ((p.1 * (1 - p.1) * p.2 : ℝ) : ℂ) ≠ 0 := by
    have := hp.1.1; have := hp.2.1; have : 0 < 1 - p.1 := by linarith [hp.1.2]
    exact ofReal_ne_zero.2 (by positivity)
  rw [eval_numIId, selfBracket, electronProp, ← mom_neg, selfDen_eq lam k hp]
  simp only [map_smul, LinearMap.smul_apply, ofReal_one, one_mul, one_pow, dot_extMom_sub hn,
    smul_smul]
  push_cast at h1 ⊢
  congr 1
  have h2 : (p.1 : ℂ) ≠ 0 := fun h => h1 (by simp [h])
  have h3 : (1 - p.1 : ℂ) ≠ 0 := fun h => h1 (by simp [h])
  have h4 : (p.2 : ℂ) ≠ 0 := fun h => h1 (by simp [h])
  simp only [mul_inv]
  field_simp

/-! ## Bounds -/

private lemma abs_selfRatio_le {lam c : ℝ} (hc : 0 < c) (hc' : ∀ u ∈ Icc (0:ℝ) 1, c ≤ Lam0Sq 1 lam u)
    {p : ℝ × ℝ} (hp : p ∈ unitSq) : |selfRatio 1 lam p.1 p.2| ≤ 1 + 4 / c := by
  have h1 := hc' p.1 hp.1
  have h2 : 0 ≤ 2 * 1 ^ 2 * p.1 * (1 + p.1) * p.2 := by
    have := hp.1.1; have := hp.2.1; positivity
  have h3 : 2 * 1 ^ 2 * p.1 * (1 + p.1) * p.2 ≤ 4 := by
    have h := mul_le_mul (mul_le_mul hp.1.2 (by linarith [hp.1.2] : 1 + p.1 ≤ 2)
      (by linarith [hp.1.1]) zero_le_one) hp.2.2 hp.2.1 (by norm_num)
    linarith
  have h4 : 2 * 1 ^ 2 * p.1 * (1 + p.1) * p.2 / Lam0Sq 1 lam p.1 ≤ 4 / c := by gcongr
  have h5 : 0 ≤ 2 * 1 ^ 2 * p.1 * (1 + p.1) * p.2 / Lam0Sq 1 lam p.1 :=
    div_nonneg h2 (hc.le.trans h1)
  have h6 : 0 ≤ 4 / c := by positivity
  rw [selfRatio, abs_le]; constructor <;> linarith

private lemma massIId_ge {lam c : ℝ} (hc : 0 < c) (hc' : ∀ u ∈ Icc (0:ℝ) 1, c ≤ Lam0Sq 1 lam u)
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) : c / p.2 ≤ massIId lam p := by
  have h1 := hc' p.1 ⟨hp.1.1.le, hp.1.2.le⟩
  have h2 := hp.1.1; have h3 := hp.2.1; have h4 : 0 < 1 - p.1 := by linarith [hp.1.2]
  rw [massIId, div_le_div_iff₀ h3 (by positivity)]
  have h5 : p.1 * (1 - p.1) ≤ 1 := by nlinarith
  calc c * (p.1 * (1 - p.1) * p.2) = c * p.2 * (p.1 * (1 - p.1)) := by ring
    _ ≤ c * p.2 * 1 := by gcongr
    _ ≤ Lam0Sq 1 lam p.1 * p.2 := by rw [mul_one]; gcongr

private lemma massIId_pos {lam : ℝ} (hl : 0 < lam) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) : 0 < massIId lam p := by
  have h1 := Lam0Sq_pos one_pos hl ⟨hp.1.1.le, hp.1.2.le⟩
  have h2 := hp.1.1; have h3 := hp.2.1; have h4 : 0 < 1 - p.1 := by linarith [hp.1.2]
  rw [massIId]; positivity

lemma continuous_electronNum (n : E4) :
    Continuous fun k : E4 => electronNum γ 1 (extMom n - fun i => (k i : ℂ)) := by
  simp only [electronNum_extMom_sub]; fun_prop

private lemma measurable_selfRatio (lam : ℝ) :
    Measurable fun p : ℝ × ℝ => selfRatio 1 lam p.1 p.2 := by
  unfold selfRatio Lam0Sq; fun_prop

private lemma measurable_massIId (lam : ℝ) : Measurable (massIId lam) := by
  unfold massIId Lam0Sq; fun_prop

private lemma integrable_joint_IId {lam L : ℝ} (hl : 0 < lam) (hL : lam ≤ L) (n : E4) (μ : Fin 4) :
    Integrable (fun x : E4 × ℝ × ℝ => ((x.2.2⁻¹ : ℝ) : ℂ) •
      (photonReg lam L x.1 * (shiftDen n 0 x.1
        * shiftDen ((1:ℝ) • restVec) (massIId lam x.2) x.1)⁻¹)
        • (numIId γ lam n x.2 μ).eval fun i => (x.1 i : ℂ))
      (volume.prod (volume.restrict unitSq)) := by
  obtain ⟨c, hc, -, hc'⟩ := exists_le_Lam0Sq hl
  set G : E4 → A := fun k => vertexForm γ μ (electronNum γ 1 (extMom n - fun i => (k i : ℂ)))
    (electronNum γ 1 (extMom restVec - fun i => (k i : ℂ)))
  set H : E4 → A := fun k => vertexForm γ μ (electronNum γ 1 (extMom n - fun i => (k i : ℂ))) 1
  have hGc : Continuous G := by
    have h1 := continuous_electronNum (γ := γ) n
    have h2 := continuous_electronNum (γ := γ) restVec
    simp only [G, vertexForm_apply]; fun_prop
  have hHc : Continuous H := by
    have h1 := continuous_electronNum (γ := γ) n
    simp only [H, vertexForm_apply]; fun_prop
  obtain ⟨C₁, hC₁⟩ := (QuadPoly.bil (vertexForm γ μ) (-slashR γ n - 1) (fun i => (-I) • γ i)
    (-slashR γ restVec - 1) (fun i => (-I) • γ i)).exists_norm_eval_le
  obtain ⟨C₂, hC₂⟩ := (QuadPoly.bil (vertexForm γ μ) (-slashR γ n - 1) (fun i => (-I) • γ i)
    1 (fun _ => 0)).exists_norm_eval_le
  simp only [QuadPoly.eval_bil, ← electronNum_extMom_sub, smul_zero, Finset.sum_const_zero,
    add_zero] at hC₁ hC₂
  have hev : ∀ (p : ℝ × ℝ) (k : E4), (numIId γ lam n p μ).eval (fun i => (k i : ℂ))
      = (((1 - p.1) * selfRatio 1 lam p.1 p.2 : ℝ) : ℂ) • G k + ((1 + p.1 : ℝ) : ℂ) • H k :=
    fun p k => by rw [eval_numIId, map_add, map_smul, map_smul]
  set B : ℝ := (1 + 4 / c) * C₁ + 2 * C₂
  have hmain := integrable_outer_family (ν := volume.restrict unitSq) (d := shiftDen n 0) hl hL
    (Φ := fun x : E4 × ℝ × ℝ => (((x.2.2⁻¹ : ℝ) : ℂ)
      * (shiftDen ((1:ℝ) • restVec) (massIId lam x.2) x.1)⁻¹)
        • (numIId γ lam n x.2 μ).eval fun i => (x.1 i : ℂ))
    (b := fun p => (√c)⁻¹ * B * (√p.2)⁻¹) ?_ ?_ ?_ ?_ ?_
  · refine hmain.congr (ae_of_all _ fun x => ?_)
    simp only [smul_smul, mul_inv]; congr 1; ring
  · refine Measurable.aestronglyMeasurable ?_
    unfold photonReg shiftDen; fun_prop
  · have hm := measurable_massIId lam
    have hr := measurable_selfRatio lam
    simp only [hev]
    refine AEStronglyMeasurable.smul (Measurable.aestronglyMeasurable ?_)
      (((Measurable.aestronglyMeasurable ?_).smul (hGc.comp continuous_fst).aestronglyMeasurable).add
        ((Measurable.aestronglyMeasurable ?_).smul (hHc.comp continuous_fst).aestronglyMeasurable))
    · unfold shiftDen; fun_prop
    · fun_prop
    · fun_prop
  · intro k
    refine le_trans (le_of_eq ?_) (re_le_norm _)
    rw [shiftDen_re, add_zero]
  · refine Integrable.const_mul ?_ _
    rw [volume_restrict_unitSq]
    simpa using (integrable_const (1:ℝ)).mul_prod integrableOn_inv_sqrt
  · filter_upwards [ae_mem_unitSq] with p hp k hk
    have hk' := norm_pos_iff.2 hk
    have hp' : p ∈ unitSq := ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
    have hz := hp.2.1
    have hM := massIId_ge hc hc' hp
    have hs : 0 < √p.2 := Real.sqrt_pos.2 hz
    have ha : 0 < √c := Real.sqrt_pos.2 hc
    have hs2 := Real.sq_sqrt hz.le
    have ha2 := Real.sq_sqrt hc.le
    have hQ : ‖k‖ ^ 2 + c / p.2 ≤ ‖shiftDen ((1:ℝ) • restVec) (massIId lam p) k‖ := by
      refine le_trans ?_ (re_le_norm _)
      rw [shiftDen_re]; gcongr
    have hQ' : √c * √p.2 * ‖k‖ ≤ p.2 * ‖shiftDen ((1:ℝ) • restVec) (massIId lam p) k‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hQ hz.le)
      rw [mul_add, mul_div_cancel₀ _ hz.ne']
      nlinarith [sq_nonneg (√c - √p.2 * ‖k‖), mul_pos (mul_pos ha hs) hk']
    have h1 : ‖((p.2⁻¹ : ℝ) : ℂ) * (shiftDen ((1:ℝ) • restVec) (massIId lam p) k)⁻¹‖
        ≤ (√c * √p.2 * ‖k‖)⁻¹ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hz.le), ← mul_inv]
      exact inv_anti₀ (by positivity) hQ'
    have hn0 : 0 ≤ 1 + ‖k‖ ^ 2 := by positivity
    have h2 : ‖(numIId γ lam n p μ).eval (fun i => (k i : ℂ))‖ ≤ B * (1 + ‖k‖ ^ 2) := by
      rw [hev]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hp.1.2] : 0 ≤ 1 - p.1),
        abs_of_nonneg (by linarith [hp.1.1] : 0 ≤ 1 + p.1)]
      have h3 := abs_selfRatio_le hc hc' hp'
      have h4 : (1 - p.1) * |selfRatio 1 lam p.1 p.2| ≤ 1 + 4 / c := by
        refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hp.1.1])).trans h3
      calc _ ≤ (1 + 4 / c) * (C₁ * (1 + ‖k‖ ^ 2)) + 2 * (C₂ * (1 + ‖k‖ ^ 2)) := by
            gcongr
            · exact hC₁ k
            · linarith [hp.1.2]
            · exact hC₂ k
        _ = _ := by simp only [B]; ring
    rw [norm_smul]
    calc _ ≤ (√c * √p.2 * ‖k‖)⁻¹ * (B * (1 + ‖k‖ ^ 2)) := by gcongr
      _ = _ := by rw [mul_inv, mul_inv]; ring

private lemma continuous_magIId (lam : ℝ) (p : ℝ × ℝ) : Continuous (magIId lam p) := by
  unfold magIId; fun_prop

private lemma norm_magIId_le {lam c : ℝ} (hc : 0 < c) (hc' : ∀ u ∈ Icc (0:ℝ) 1, c ≤ Lam0Sq 1 lam u)
    {p q : ℝ × ℝ} (hp : p ∈ unitSq) (hq : q ∈ unitSq) :
    ‖magIId lam p q‖ ≤ 2 * (1 + 4 / c) + 4 := by
  have e : magIId lam p q = (((1 - p.1) * selfRatio 1 lam p.1 p.2 * (2 * q.1 * (1 - q.1))
      + (1 + p.1) * (-2 * (1 - q.1)) : ℝ) : ℂ) := by rw [magIId]; push_cast; ring
  have h1 := abs_selfRatio_le hc hc' hp
  have h0 : 0 ≤ 1 - p.1 := by linarith [hp.1.2]
  have h0' : 0 ≤ 1 - q.1 := by linarith [hq.1.2]
  have h2 : |2 * q.1 * (1 - q.1)| ≤ 2 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith [hq.1.1]) h0')]; nlinarith [hq.1.1, hq.1.2]
  have h3 : |-2 * (1 - q.1)| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hq.1.1, hq.1.2]
  have h4 : |1 - p.1| ≤ 1 := by rw [abs_of_nonneg h0]; linarith [hp.1.1]
  have h5 : |1 + p.1| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2]
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul (1 + p.1)]
  calc _ ≤ 1 * (1 + 4 / c) * 2 + 2 * 2 := by gcongr
    _ = _ := by ring

private lemma outerDelta_IId_ge {lam c : ℝ} (hc : 0 < c)
    (hc' : ∀ u ∈ Icc (0:ℝ) 1, c ≤ Lam0Sq 1 lam u) {n : E4} (hn : n ∈ nearRest) {p q : ℝ × ℝ}
    (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) :
    q.1 * (√p.2 * √q.1 * √(1 - q.2) * √c)
      ≤ p.2 * outerDelta n ((1:ℝ) • restVec) (massIId lam p) (lam ^ 2) q.1 q.2 := by
  have h1 := massIId_ge hc hc' hp
  have hz := hp.2.1; have hv := hq.1.1
  have hw : 0 < 1 - q.2 := by linarith [hq.2.2]
  have hv' : 0 ≤ 1 - q.1 := by linarith [hq.1.2]
  have h2 := half_sq_le_norm_outerN_sq hn zero_le_one hv.le ⟨hq.2.1.le, hq.2.2.le⟩
  have e : q.1 * q.2 + q.1 * (1 - q.2) * 1 = q.1 := by ring
  rw [e] at h2
  have h3 : q.1 ^ 2 / 2 + q.1 * (1 - q.2) * (c / p.2)
      ≤ outerDelta n ((1:ℝ) • restVec) (massIId lam p) (lam ^ 2) q.1 q.2 := by
    rw [outerDelta]
    have : q.1 * (1 - q.2) * (c / p.2) ≤ q.1 * (1 - q.2) * massIId lam p := by gcongr
    have : 0 ≤ (1 - q.1) * lam ^ 2 := by positivity
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hz.le)
  have e2 : p.2 * (q.1 ^ 2 / 2 + q.1 * (1 - q.2) * (c / p.2))
      = p.2 * q.1 ^ 2 / 2 + q.1 * (1 - q.2) * c := by field_simp
  rw [e2]
  have a1 := Real.sq_sqrt hz.le
  have a2 := Real.sq_sqrt hv.le
  have a3 := Real.sq_sqrt hw.le
  have a4 := Real.sq_sqrt hc.le
  set s := √p.2; set a := √q.1; set b := √(1 - q.2); set d := √c
  rw [← a1, ← a2, ← a3, ← a4]
  nlinarith [sq_nonneg (s * a ^ 2 - a * b * d), sq_nonneg (a * b * d)]

lemma volume_restrict_unitSq_prod :
    (volume.restrict unitSq : Measure (ℝ × ℝ)).prod (volume.restrict unitSq)
      = volume.restrict (unitSq ×ˢ unitSq) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

/-- The integral over `k` in `KarplusKroll.vertexIId` converges absolutely. -/
theorem integrable_vertexIId [CompleteSpace A] {lam L : ℝ} (hl : 0 < lam) (hL : lam ≤ L) {n : E4}
    (hn : ‖n‖ = 1) (μ : Fin 4) :
    Integrable fun k : E4 => photonReg lam L k • lineIId γ 1 lam (extMom n) k μ :=
  (integrable_joint_IId hl hL n μ).integral_prod_left.congr
    (ae_of_all _ fun k => (photonReg_smul_lineIId hl L hn μ k).symm)

/-- **The magnetic moment of diagram IId for a fixed photon mass** `λ > 0` is the integral (56) of
Karplus and Kroll. -/
theorem isMagneticMoment_IId [CompleteSpace A] (h : EuclideanGamma γ) {lam : ℝ} (hl : 0 < lam) :
    IsMagneticMoment γ (vertexIId γ lam) (momentIId lam : ℂ) := by
  obtain ⟨c, hc, -, hc'⟩ := exists_le_Lam0Sq hl
  have hint : Integrable (fun x : (ℝ × ℝ) × ℝ × ℝ => (2 * (1 + 4 / c) + 4) * (√c)⁻¹
      * ((√x.1.2)⁻¹ * ((√x.2.1)⁻¹ * (√(1 - x.2.2))⁻¹)))
      ((volume.restrict unitSq).prod (volume.restrict unitSq)) := by
    refine Integrable.const_mul ?_ _
    refine Integrable.mul_prod (f := fun p : ℝ × ℝ => (√p.2)⁻¹)
      (g := fun q : ℝ × ℝ => (√q.1)⁻¹ * (√(1 - q.2))⁻¹) ?_ ?_
    · rw [volume_restrict_unitSq]
      simpa using (integrable_const (1:ℝ)).mul_prod integrableOn_inv_sqrt
    · rw [volume_restrict_unitSq]
      exact integrableOn_inv_sqrt.mul_prod integrableOn_inv_sqrt_one_sub
  have hfam := isMagneticMoment_of_family (γ := γ) h (ν := volume.restrict unitSq) hl
    (M := massIId lam) (ρ := fun _ => 1) (c := fun p => ((p.2⁻¹ : ℝ) : ℂ))
    (Num := fun n p => numIId γ lam n p) (g := magIId lam) (measurable_massIId lam)
    measurable_const (ae_mem_unitSq.mono fun p hp => massIId_pos hl hp)
    (fun n _ L hL μ => integrable_joint_IId hl hL n μ) (continuous_magIId lam)
    (by
      have hr := measurable_selfRatio lam
      refine Measurable.aestronglyMeasurable ?_
      unfold magIId; fun_prop)
    (fun n hn => ae_of_all _ fun p q _ => hasMagneticPart_numIId h lam hn.1 p q)
    (fun n _ => ae_of_all _ fun p => magnetic_trace h n _) hint (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_mem_unitSq,
        Measure.quasiMeasurePreserving_snd.ae ae_mem_unitSq] with ⟨p, q⟩ hp hq n hn
      simp only at hp hq ⊢
      have hp' : p ∈ unitSq := ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
      have hq' : q ∈ unitSq := ⟨⟨hq.1.1.le, hq.1.2.le⟩, ⟨hq.2.1.le, hq.2.2.le⟩⟩
      have h1 := norm_magIId_le hc hc' hp' hq'
      have h2 := outerDelta_IId_ge hc hc' hn hp hq
      have hz := hp.2.1; have hv := hq.1.1
      have hw : 0 < 1 - q.2 := by linarith [hq.2.2]
      have b1 := Real.sqrt_pos.2 hz; have b2 := Real.sqrt_pos.2 hv
      have b3 := Real.sqrt_pos.2 hw; have b4 := Real.sqrt_pos.2 hc
      have h3 : 0 < outerDelta n ((1:ℝ) • restVec) (massIId lam p) (lam ^ 2) q.1 q.2 :=
        outerDelta_pos (ne_zero_of_mem_nearRest hn) (massIId_pos hl hp) (by positivity) hq'.1 hq'.2
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 hz.le), Real.norm_of_nonneg hv.le]
      have h4 : p.2⁻¹ * q.1
          * (outerDelta n ((1:ℝ) • restVec) (massIId lam p) (lam ^ 2) q.1 q.2)⁻¹
          ≤ (√p.2 * √q.1 * √(1 - q.2) * √c)⁻¹ := by
        rw [← div_eq_inv_mul, ← div_eq_mul_inv, div_div, ← one_div,
          div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact h2
      calc _ = ‖magIId lam p q‖ * (p.2⁻¹ * q.1
            * (outerDelta n ((1:ℝ) • restVec) (massIId lam p) (lam ^ 2) q.1 q.2)⁻¹) := by ring
        _ ≤ (2 * (1 + 4 / c) + 4) * (√p.2 * √q.1 * √(1 - q.2) * √c)⁻¹ := by gcongr
        _ = _ := by simp only [mul_inv]; ring)
  have hsm := hfam.smul (-(1 / (4 * Real.pi ^ 2)) : ℂ)
  have hval : (-(1 / (4 * Real.pi ^ 2)) : ℂ) * (-2 * (Real.pi ^ 2 * ∫ x : (ℝ × ℝ) × ℝ × ℝ,
      ((x.1.2⁻¹ : ℝ) : ℂ) * ((x.2.1 : ℂ) * magIId lam x.1 x.2)
        * ((outerDelta restVec ((1:ℝ) • restVec) (massIId lam x.1) (lam ^ 2) x.2.1 x.2.2)⁻¹ : ℝ)
          ∂((volume.restrict unitSq).prod (volume.restrict unitSq)))) = (momentIId lam : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have e1 : ∀ X : ℂ, (-(1 / (4 * Real.pi ^ 2)) : ℂ) * (-2 * (Real.pi ^ 2 * X)) = 1 / 2 * X :=
      fun X => by field_simp; ring
    rw [e1, momentIId, ← integral_complex_ofReal, ← integral_const_mul,
      ← volume_restrict_unitSq_prod]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_mem_unitSq,
        Measure.quasiMeasurePreserving_snd.ae ae_mem_unitSq] with ⟨p, q⟩ hp hq
    simp only at hp hq ⊢
    have hu := hp.1.1; have hz := hp.2.1; have hu' : 0 < 1 - p.1 := by linarith [hp.1.2]
    have hv := hq.1.1; have hw : 0 < 1 - q.2 := by linarith [hq.2.2]
    have hv' : 0 < 1 - q.1 := by linarith [hq.1.2]
    have hL := Lam0Sq_pos one_pos hl (u := p.1) ⟨hu.le, hp.1.2.le⟩
    have e2 : magIId lam p q = (((1 - p.1) * selfRatio 1 lam p.1 p.2 * (2 * q.1 * (1 - q.1))
      + (1 + p.1) * (-2 * (1 - q.1)) : ℝ) : ℂ) := by rw [magIId]; push_cast; ring
    have e3 : outerDelta restVec ((1:ℝ) • restVec) (massIId lam p) (lam ^ 2) q.1 q.2
        = ((q.1 ^ 2 + lam ^ 2 * (1 - q.1)) * p.1 * (1 - p.1) * p.2
          + q.1 * (1 - q.2) * Lam0Sq 1 lam p.1) / (p.1 * (1 - p.1) * p.2) := by
      rw [outerDelta, norm_outerN_restVec_sq, massIId]; field_simp; ring
    have h5 : 0 < (q.1 ^ 2 + lam ^ 2 * (1 - q.1)) * p.1 * (1 - p.1) * p.2
          + q.1 * (1 - q.2) * Lam0Sq 1 lam p.1 := by positivity
    rw [e2, e3, kernel56]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_mul, ← ofReal_mul,
      ← ofReal_mul, ← ofReal_mul]
    congr 1
    set D := (q.1 ^ 2 + lam ^ 2 * (1 - q.1)) * p.1 * (1 - p.1) * p.2
          + q.1 * (1 - q.2) * Lam0Sq 1 lam p.1
    field_simp
    ring
  rw [hval] at hsm
  refine hsm.congr ?_
  filter_upwards [self_mem_nhdsWithin] with n hn
  refine Eventually.of_forall fun L => ?_
  funext μ
  rw [Pi.smul_apply, vertexIId]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun k => photonReg_smul_lineIId hl L hn.1 μ k)

end KarplusKroll
