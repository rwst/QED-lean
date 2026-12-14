/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.IIcAlgebra
public import KarplusKroll.DiagramIIc
public import KarplusKroll.DiagramIId
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The vertex of diagram IIc as a sum of simple loop integrals

The amplitude (42) of Karplus and Kroll, with a regulator for the outer photon, is defined here. The
logarithm in its bracket is integrated by parts in `v`. Between on-shell spinors the integrand is then
a sum of six terms. Each one is a product of propagators and of a simple matrix.

## Main definitions and statements

* `KarplusKroll.vertexIIc`: the vertex of diagram IIc.
* `KarplusKroll.shell_integrand_eq`: the integrand between on-shell spinors.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {n : E4} {lam L : ℝ}

/-- **The vertex of diagram IIc** in units of `(α/π)²`, from Karplus–Kroll (42) with the corrected sign in
(31). The outer photon propagator is `1/(k²+λ²) - 1/(k²+L²)`, and `p₁ = i n`, `p₂ = i e`. -/
@[expose] noncomputable def vertexIIc (γ : Fin 4 → A) (lam L : ℝ) (n : E4) (μ : Fin 4) : A :=
  (1 / (4 * Real.pi ^ 2) : ℂ) • ∫ k : E4, photonReg lam L k • ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
    (u : ℂ) • ∑ ν, electronLine γ 1 (extMom n) k μ ν * bracket γ (-1) 1 lam (-k) 0 ν u v

/-! ## Integration by parts -/

/-- The derivative of `Λ'²` with respect to `v`. -/
private noncomputable def dLam (k : E4) (u v : ℝ) : ℂ :=
  u ^ 2 * (1 - 2 * v) * (‖k‖ ^ 2 : ℝ) + u * (1 - u) * shiftDen restVec 0 k

lemma dot_coe_self (k : E4) : dot (fun i => (k i : ℂ)) (fun i => (k i : ℂ)) = (‖k‖ ^ 2 : ℝ) := by
  rw [dot_ofReal, real_inner_self_eq_norm_sq]

/-- `Λ'²` for the momenta of the inner vertex. -/
lemma LamSq_eq (k : E4) (u v : ℝ) : LamSq 1 lam u v (mom 1 (-k)) (mom 1 0)
    = Lam0Sq 1 lam u + u ^ 2 * v * (1 - v) * (‖k‖ ^ 2 : ℝ) + u * (1 - u) * v * shiftDen restVec 0 k := by
  have h1 := dot_extMom_sub norm_restVec k
  have h2 := dot_mom_zero 1
  have h3 : mom 1 (-k) - mom 1 0 = -fun i => (k i : ℂ) := by
    rw [mom_neg, extMom_restVec]; abel
  have h4 : dot (-fun i => (k i : ℂ)) (-fun i => (k i : ℂ)) = (‖k‖ ^ 2 : ℝ) := by
    rw [← dot_coe_self]; simp [dot]
  push_cast at h2
  rw [one_pow] at h2
  rw [LamSq, h3, h4, mom_neg, ofReal_one, one_pow, h1, h2, Lam0Sq]
  push_cast; ring

lemma LamSq_re_pos (hl : 0 < lam) (k : E4) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) : 0 < (LamSq 1 lam u v (mom 1 (-k)) (mom 1 0)).re :=
  (Lam0Sq_pos one_pos hl hu).trans_le (Lam0Sq_le_re_LamSq hu hv _ _)

private lemma continuous_LamSq_uv (k : E4) : Continuous fun p : ℝ × ℝ =>
    LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0) := by
  unfold LamSq; fun_prop

/-- The logarithm in the bracket of (42) and what replaces it. -/
private noncomputable def logPart (lam : ℝ) (k : E4) (u v : ℝ) : ℂ :=
  log (LamSq 1 lam u v (mom 1 (-k)) (mom 1 0)) - log (Lam0Sq 1 lam u)
    - (1 - v) * dLam k u v * (LamSq 1 lam u v (mom 1 (-k)) (mom 1 0))⁻¹

private lemma continuousOn_logPart (hl : 0 < lam) (k : E4) :
    ContinuousOn (fun p : ℝ × ℝ => logPart lam k p.1 p.2) unitSq := by
  have h1 : ∀ p ∈ unitSq, LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0) ∈ slitPlane := fun p hp =>
    Or.inl (LamSq_re_pos hl k hp.1 hp.2)
  have h2 : ∀ p ∈ unitSq, ((Lam0Sq 1 lam p.1 : ℝ) : ℂ) ∈ slitPlane := fun p hp =>
    Or.inl (by rw [ofReal_re]; exact Lam0Sq_pos one_pos hl hp.1)
  unfold logPart
  refine (((continuous_LamSq_uv k).continuousOn.clog h1).sub (ContinuousOn.clog ?_ h2)).sub
    (ContinuousOn.mul ?_ ((continuous_LamSq_uv k).continuousOn.inv₀ fun p hp =>
      slitPlane_ne_zero (h1 p hp)))
  · unfold Lam0Sq; fun_prop
  · unfold dLam; fun_prop

private lemma integral_logPart (hl : 0 < lam) (k : E4) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    ∫ v in (0:ℝ)..1, logPart lam k u v = 0 := by
  have hd : ∀ v ∈ uIcc (0:ℝ) 1, HasDerivAt (fun v : ℝ => -(1 - v : ℂ)
      * (log (LamSq 1 lam u v (mom 1 (-k)) (mom 1 0)) - log (Lam0Sq 1 lam u))) (logPart lam k u v) v :=
    fun v hv => by
      rw [uIcc_of_le zero_le_one] at hv
      have h0 : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 v := (hasDerivAt_id v).ofReal_comp
      have h1 : HasDerivAt (fun v : ℝ => LamSq 1 lam u v (mom 1 (-k)) (mom 1 0)) (dLam k u v) v := by
        simp only [LamSq_eq]
        have := (((h0.const_mul ((u : ℂ) ^ 2)).mul (h0.const_sub 1)).mul_const
          ((‖k‖ ^ 2 : ℝ) : ℂ)).const_add ((Lam0Sq 1 lam u : ℝ) : ℂ) |>.add
          ((h0.const_mul ((u : ℂ) * (1 - u))).mul_const (shiftDen restVec 0 k))
        exact this.congr_deriv (by rw [dLam]; ring)
      have h2 := h1.clog_real (Or.inl (LamSq_re_pos hl k hu hv))
      have h3 := ((h0.const_sub 1).neg).mul (h2.sub_const (log (Lam0Sq 1 lam u)))
      exact h3.congr_deriv (by rw [logPart]; simp only [Pi.neg_apply]; ring)
  have hc : ContinuousOn (fun v : ℝ => logPart lam k u v) (Icc 0 1) :=
    (continuousOn_logPart hl k).comp (f := fun v : ℝ => (u, v)) (by fun_prop) fun v hv => ⟨hu, hv⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one]))]
  have e : LamSq 1 lam u (0:ℝ) (mom 1 (-k)) (mom 1 0) = Lam0Sq 1 lam u := by
    rw [LamSq_eq]; push_cast; ring
  rw [e]; simp

/-- The bracket of (42) with the logarithm. -/
lemma bracket_eq (hl : 0 < lam) (k : E4) {p : ℝ × ℝ} (hp : p ∈ unitSq) (ν : Fin 4) :
    bracket γ (-1) 1 lam (-k) 0 ν p.1 p.2
      = (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0))⁻¹
          • K31 γ (-1) 1 p.1 p.2 (extMom restVec - fun i => (k i : ℂ)) (extMom restVec) ν
        + ((log (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0)) - log (Lam0Sq 1 lam p.1))
          - (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0) - Lam0Sq 1 lam p.1)
            * (2 * (1 - p.1 - p.1 ^ 2 / 2)
              / (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0) * Lam0Sq 1 lam p.1))) • γ ν := by
  have hΛ := LamSq_re_pos hl k hp.1 hp.2
  have hΛ₀ : 0 < ((Lam0Sq 1 lam p.1 : ℝ) : ℂ).re := by
    rw [ofReal_re]; exact Lam0Sq_pos one_pos hl hp.1
  rw [bracket, mul_sub, integral_segment_inv hΛ₀ hΛ, ← mom_neg, extMom_restVec]
  simp only [ofReal_one, one_pow, mul_one]

/-- The bracket of (42) on the mass shell. -/
private lemma bracket_mul_shellProj (h : EuclideanGamma γ) (hl : 0 < lam) (k : E4) {p : ℝ × ℝ}
    (hp : p ∈ unitSq) (ν : Fin 4) :
    (p.1 : ℂ) • bracket γ (-1) 1 lam (-k) 0 ν p.1 p.2 * shellProj γ restVec
      = (p.1 : ℂ) • (reducedBracket γ (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0)) (Lam0Sq 1 lam p.1)
            p.1 p.2 (fun i => (k i : ℂ)) ν * shellProj γ restVec)
        + ((p.1 : ℂ) * logPart lam k p.1 p.2) • (γ ν * shellProj γ restVec) := by
  have hΛ := LamSq_re_pos hl k hp.1 hp.2
  have hΛ₀ : 0 < ((Lam0Sq 1 lam p.1 : ℝ) : ℂ).re := by
    rw [ofReal_re]; exact Lam0Sq_pos one_pos hl hp.1
  have hn1 : LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0) ≠ 0 := fun h0 => by simp [h0] at hΛ
  have hn2 : ((Lam0Sq 1 lam p.1 : ℝ) : ℂ) ≠ 0 := fun h0 => by simp [h0] at hΛ₀
  have hK := K31_mul_spinor (γ := γ) (κ := 1) (u := p.1) (v := p.2) (p₂ := extMom restVec)
    (k := fun i => (k i : ℂ)) (by rw [one_pow]; exact dot_extMom norm_restVec)
    (dirac_mul_shellProj h norm_restVec) ν
  have e4 := bracket_eq (γ := γ) hl k hp ν
  have e3 : dLam k p.1 p.2 = p.1 ^ 2 * (1 - 2 * p.2) * dot (fun i => (k i : ℂ)) (fun i => (k i : ℂ))
      + p.1 * (1 - p.1) * (dot (extMom restVec - fun i => (k i : ℂ))
        (extMom restVec - fun i => (k i : ℂ)) + 1) := by
    rw [dLam, dot_coe_self, dot_extMom_sub norm_restVec]
  rw [e4, reducedBracket, logPart, ← e3]
  set Λ := LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0)
  set Λ₀ : ℂ := ((Lam0Sq 1 lam p.1 : ℝ) : ℂ)
  simp only [add_mul, smul_mul_assoc, smul_add, hK, add_assoc, ← add_smul, smul_smul]
  congr 2
  field_simp
  ring

/-! ## The terms -/

/-- The parameters of the denominator of the inner loop, `Λ'² = u v (1-uv) (k² - 2iρ e·k + M)`. -/
@[expose] noncomputable def massC (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  Lam0Sq 1 lam p.1 / (p.1 * p.2 * (1 - p.1 * p.2))

/-- The momentum of the denominator of the inner loop. -/
@[expose] noncomputable def rhoC (p : ℝ × ℝ) : ℝ := (1 - p.1) / (1 - p.1 * p.2)

/-- The weight of the inner loop. -/
@[expose] noncomputable def coefC (p : ℝ × ℝ) : ℝ := (p.2 * (1 - p.1 * p.2))⁻¹

/-- The denominator of the inner loop. -/
@[expose] noncomputable def denC (lam : ℝ) (p : ℝ × ℝ) (k : E4) : ℂ :=
  shiftDen (rhoC p • restVec) (massC lam p) k

/-- The photon propagator without regulator. -/
@[expose] noncomputable def photon (s : ℝ) (k : E4) : ℂ := (((‖k‖ ^ 2 + s ^ 2)⁻¹ : ℝ) : ℂ)

/-- The numerator of the term in which the denominator of the incoming electron is cancelled. -/
@[expose] noncomputable def numA (γ : Fin 4 → A) (n : E4) (p : ℝ × ℝ) (μ : Fin 4) : QuadPoly A :=
  (QuadPoly.bil (vertexForm γ μ) (-slashR γ n - 1) (fun i => (-I) • γ i)
      ((1 - p.1 : ℂ) • 1 - ((1 - p.1) ^ 2 : ℂ) • (-slashR γ restVec - 1))
      (fun i => (-(1 - p.1) ^ 2 : ℂ) • (-I) • γ i)).plus
    (QuadPoly.bil (slashForm γ μ) (-slashR γ n - 1) (fun i => (-I) • γ i)
      ((-2 * (1 - p.1) * (1 - p.1 * p.2) : ℂ) • 1) (fun _ => 0))

/-- The numerator of the terms with both electrons. -/
@[expose] noncomputable def numPair (γ : Fin 4 → A) (n : E4) (a b : ℝ) (μ : Fin 4) : QuadPoly A :=
  QuadPoly.bil ((a : ℂ) • vertexForm γ μ + (b : ℂ) • slashForm γ μ) (-slashR γ n - 1)
    (fun i => (-I) • γ i) (-slashR γ restVec - 1) (fun i => (-I) • γ i)

lemma eval_numA (n : E4) (p : ℝ × ℝ) (μ : Fin 4) (z : Fin 4 → ℂ) : (numA γ n p μ).eval z
    = vertexForm γ μ (electronNum γ 1 (extMom n - z))
        ((1 - p.1 : ℂ) • 1 - ((1 - p.1) ^ 2 : ℂ) • electronNum γ 1 (extMom restVec - z))
      + slashForm γ μ (electronNum γ 1 (extMom n - z))
        ((-2 * (1 - p.1) * (1 - p.1 * p.2) : ℂ) • 1) := by
  rw [numA, QuadPoly.eval_plus, QuadPoly.eval_bil, QuadPoly.eval_bil, electronNum_extMom_sub,
    electronNum_extMom_sub]
  congr 2
  · rw [smul_add, sub_add_eq_sub_sub, sub_eq_add_neg (_ - _) (_ • ∑ i, _), Finset.smul_sum,
      ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by module
  · simp

lemma eval_numPair (n : E4) (a b : ℝ) (μ : Fin 4) (z : Fin 4 → ℂ) : (numPair γ n a b μ).eval z
    = (a : ℂ) • vertexForm γ μ (electronNum γ 1 (extMom n - z)) (electronNum γ 1 (extMom restVec - z))
      + (b : ℂ) • slashForm γ μ (electronNum γ 1 (extMom n - z))
        (electronNum γ 1 (extMom restVec - z)) := by
  rw [numPair, QuadPoly.eval_bil, electronNum_extMom_sub, electronNum_extMom_sub]; rfl

/-- The coefficient of the term with both electrons, without `k²`. -/
@[expose] def coefII (p : ℝ × ℝ) : ℝ := 2 - 4 * p.1 + p.1 ^ 2

/-- The coefficient of the term with `k²`. -/
@[expose] def coefD (p : ℝ × ℝ) : ℝ := 1 - p.1 + p.1 ^ 2 * (1 - p.2) ^ 2

/-- The term in which the denominator of the incoming electron is cancelled. -/
@[expose] noncomputable def termA (γ : Fin 4 → A) (lam L : ℝ) (n : E4) (x : E4 × ℝ × ℝ)
    (μ : Fin 4) : A :=
  (coefC x.2 : ℂ) • (photonReg lam L x.1 * (shiftDen n 0 x.1 * denC lam x.2 x.1)⁻¹)
    • (numA γ n x.2 μ).eval fun i => (x.1 i : ℂ)

/-- The term in which the denominator of the outgoing electron is cancelled. -/
@[expose] noncomputable def termN (γ : Fin 4 → A) (lam L : ℝ) (x : E4 × ℝ × ℝ) (μ : Fin 4) : A :=
  (photonReg lam L x.1 * (shiftDen restVec 0 x.1)⁻¹) • ((coefC x.2 * (denC lam x.2 x.1)⁻¹ : ℂ)
    • (coefN x.2.1 x.2.2 • (γ μ * electronNum γ 1 (extMom restVec - fun i => (x.1 i : ℂ)))
      + (2 * x.2.1 * x.2.2 * (1 - x.2.1 * x.2.2) * shiftDen restVec 0 x.1 : ℂ) • γ μ))

/-- The terms with both electrons, with a photon propagator `W`. -/
@[expose] noncomputable def termPair (γ : Fin 4 → A) (W : E4 → ℂ) (lam : ℝ) (n : E4)
    (a b : ℝ × ℝ → ℝ) (x : E4 × ℝ × ℝ) (μ : Fin 4) : A :=
  (W x.1 * (shiftDen n 0 x.1 * shiftDen restVec 0 x.1 * denC lam x.2 x.1)⁻¹)
    • (coefC x.2 : ℂ) • (numPair γ n (a x.2) (b x.2) μ).eval fun i => (x.1 i : ℂ)

/-- The renormalization term. -/
@[expose] noncomputable def termH (γ : Fin 4 → A) (lam L : ℝ) (n : E4) (x : E4 × ℝ × ℝ)
    (μ : Fin 4) : A :=
  ((-2 * (x.2.1 * (1 - x.2.1 - x.2.1 ^ 2 / 2) / Lam0Sq 1 lam x.2.1) : ℝ) : ℂ) •
    (photonReg lam L x.1 * (shiftDen n 0 x.1 * shiftDen restVec 0 x.1)⁻¹)
      • (numPair γ n 1 0 μ).eval fun i => (x.1 i : ℂ)

lemma LamSq_eq_denC (lam : ℝ) (k : E4) {p : ℝ × ℝ} (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) :
    LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0)
      = ((p.1 * p.2 * (1 - p.1 * p.2) : ℝ) : ℂ) * denC lam p k := by
  have h1 := hp.1.1; have h2 := hp.2.1
  have h3 : 0 < 1 - p.1 * p.2 := by nlinarith [hp.1.2, hp.2.2]
  have h1' : (p.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
  have h2' : (p.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 h2.ne'
  have h3' : (1 - p.1 * p.2 : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  rw [LamSq_eq, denC, massC, rhoC, shiftDen, shiftDen, inner_smul_left]
  simp only [conj_trivial]
  push_cast
  field_simp
  ring

/-- The coefficient of `(e·γ) S₁ γ_μ S₂`. -/
@[expose] def coefE (p : ℝ × ℝ) : ℝ := 2 * p.1 * (1 - p.1)

/-- The integrand of diagram IIc between on-shell spinors. -/
@[expose] noncomputable def termSum (γ : Fin 4 → A) (lam L : ℝ) (n : E4) (x : E4 × ℝ × ℝ)
    (μ : Fin 4) : A :=
  termA γ lam L n x μ + termN γ lam L x μ
    + termPair γ (photon lam) lam n (fun p => coefII p - lam ^ 2 * coefD p) coefE x μ
    + termPair γ (photon L) lam n (fun p => -coefII p) (fun p => -coefE p) x μ
    + termPair γ (photon L) lam n (fun p => L ^ 2 * coefD p) (fun _ => 0) x μ
    + termH γ lam L n x μ

private lemma line_eq (hn : ‖n‖ = 1) (k : E4) (μ : Fin 4) (X : Fin 4 → A) :
    ∑ ν, electronLine γ 1 (extMom n) k μ ν * X ν
      = ((shiftDen n 0 k)⁻¹ * (shiftDen restVec 0 k)⁻¹) • ∑ ν, γ ν
        * electronNum γ 1 (extMom n - fun i => (k i : ℂ)) * γ μ
          * (electronNum γ 1 (extMom restVec - fun i => (k i : ℂ)) * X ν) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [electronLine, electronProp, electronProp, mom_neg, ofReal_one, one_pow, dot_extMom_sub hn,
    dot_extMom_sub norm_restVec]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
  rw [mul_comm (shiftDen restVec 0 k)⁻¹]

/-- The integrand at fixed momentum and parameters. -/
lemma shell_point (h : EuclideanGamma γ) (hn : ‖n‖ = 1) (hl : 0 < lam) {k : E4} (hk : k ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) (μ : Fin 4) :
    shellProj γ n * (photonReg lam L k • ∑ ν, electronLine γ 1 (extMom n) k μ ν
        * ((p.1 : ℂ) • reducedBracket γ (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0))
          (Lam0Sq 1 lam p.1) p.1 p.2 (fun i => (k i : ℂ)) ν)) * shellProj γ restVec
      = shellProj γ n * termSum γ lam L n (k, p) μ * shellProj γ restVec := by
  have h1 := hp.1.1; have h2 := hp.2.1
  have h3 : 0 < 1 - p.1 * p.2 := by nlinarith [hp.1.2, hp.2.2]
  have h1' : (p.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
  have h2' : (p.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 h2.ne'
  have h3' : (1 - p.1 * p.2 : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  have hL0 := Lam0Sq_pos one_pos hl ⟨h1.le, hp.1.2.le⟩
  have hM : 0 < massC lam p := by rw [massC]; positivity
  have d1 : shiftDen n 0 k ≠ 0 := shiftDen_ne_zero hk le_rfl
  have d2 : shiftDen restVec 0 k ≠ 0 := shiftDen_ne_zero hk le_rfl
  have d3 : denC lam p k ≠ 0 := shiftDen_ne_zero hk hM.le
  have hL0' : ((Lam0Sq 1 lam p.1 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hL0.ne'
  have hk' := norm_pos_iff.2 hk
  have k1 : ((‖k‖ ^ 2 : ℝ) : ℂ) + (lam : ℂ) ^ 2 ≠ 0 := by
    have : ‖k‖ ^ 2 + lam ^ 2 ≠ 0 := by positivity
    exact_mod_cast this
  have k2 : ((‖k‖ ^ 2 : ℝ) : ℂ) + (L : ℂ) ^ 2 ≠ 0 := by
    have : ‖k‖ ^ 2 + L ^ 2 ≠ 0 := by positivity
    exact_mod_cast this
  have p1 : ∀ s : ℝ, photon s k = (((‖k‖ ^ 2 : ℝ) : ℂ) + (s : ℂ) ^ 2)⁻¹ := fun s => by
    rw [photon]; push_cast; rfl
  have hp1 : photonReg lam L k = photon lam k - photon L k := by
    simp only [photonReg, photon]; push_cast; rfl
  have hmain := line_mul_reduced h hn (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0))
    (Lam0Sq 1 lam p.1) p.1 p.2 (fun i => (k i : ℂ)) μ
  simp only [mul_smul_comm, ← Finset.smul_sum]
  rw [line_eq hn]
  simp only [mul_smul_comm, smul_mul_assoc]
  rw [hmain]
  have pull : ∀ (c : ℂ) (P Y Q : A), c • (P * Y * Q) = P * (c • Y) * Q := fun c P Y Q => by
    rw [mul_smul_comm, smul_mul_assoc]
  rw [pull, pull, pull]
  congr 2
  rw [LamSq_eq_denC lam k hp, dot_extMom_sub hn, dot_extMom_sub norm_restVec, dot_coe_self]
  simp only [termSum, termA, termN, termPair, termH, eval_numA, eval_numPair, hp1, p1, coefC, coefE,
    coefII, coefD, map_sub, map_smul]
  generalize ((‖k‖ ^ 2 : ℝ) : ℂ) = K at k1 k2
  push_cast
  match_scalars <;> field_simp <;> ring

/-- **The integrand of diagram IIc between on-shell spinors** is the sum of six simple terms. -/
theorem shell_integrand_eq [CompleteSpace A] (h : EuclideanGamma γ) (hn : ‖n‖ = 1) (hl : 0 < lam)
    {k : E4} (hk : k ≠ 0) (μ : Fin 4) :
    shellProj γ n * (photonReg lam L k • ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
        (u : ℂ) • ∑ ν, electronLine γ 1 (extMom n) k μ ν * bracket γ (-1) 1 lam (-k) 0 ν u v)
        * shellProj γ restVec
      = ∫ p in unitSq, shellProj γ n * termSum γ lam L n (k, p) μ * shellProj γ restVec := by
  set P := shellProj γ n
  set Q := shellProj γ restVec
  set S : Measure (ℝ × ℝ) := volume.restrict unitSq
  set B : Fin 4 → ℝ × ℝ → A := fun ν p => (p.1 : ℂ) • bracket γ (-1) 1 lam (-k) 0 ν p.1 p.2
  set R : Fin 4 → ℝ × ℝ → A := fun ν p => (p.1 : ℂ) • reducedBracket γ
    (LamSq 1 lam p.1 p.2 (mom 1 (-k)) (mom 1 0)) (Lam0Sq 1 lam p.1) p.1 p.2 (fun i => (k i : ℂ)) ν
  set X : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * logPart lam k p.1 p.2
  have hsq : ∀ᵐ p ∂S, p ∈ unitSq := ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
  have hB : ∀ ν, Integrable (B ν) S := fun ν => integrableOn_bracket one_pos hl (-1) (-k) 0 ν
  have hXc : ContinuousOn X unitSq :=
    ContinuousOn.mul (by fun_prop) (continuousOn_logPart hl k)
  have hX : IntegrableOn X unitSq := hXc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hX0 : ∫ p, X p ∂S = 0 := by
    rw [← integral_unitSq hX]
    refine (intervalIntegral.integral_congr fun u hu => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at hu
    simp only [X]
    rw [intervalIntegral.integral_const_mul, integral_logPart hl k hu, mul_zero]
  have eB : ∀ ν, ∀ᵐ p ∂S, B ν p * Q = R ν p * Q + X p • (γ ν * Q) := fun ν =>
    hsq.mono fun p hp => by
      simp only [B, R, X]
      rw [bracket_mul_shellProj h hl k hp ν, smul_mul_assoc]
  have hR : ∀ ν, Integrable (fun p => R ν p * Q) S := fun ν => by
    refine (((hB ν).mul_const Q).sub (hX.smul_const (γ ν * Q))).congr ((eB ν).mono fun p hp => ?_)
    simp only [Pi.sub_apply, hp, add_sub_cancel_right]
  have eR : ∀ ν, (∫ p, B ν p ∂S) * Q = ∫ p, R ν p * Q ∂S := fun ν => by
    rw [← integral_mul_const_of_integrable (hB ν), integral_congr_ae (eB ν),
      integral_add (hR ν) (hX.smul_const _), integral_smul_const, hX0, zero_smul, add_zero]
  have h42 := integrand42_eq (γ := γ) one_pos hl (-1) (extMom n) k μ
  have hc : (((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (ofReal_ne_zero.2 (by positivity))
  rw [integrand42] at h42
  rw [smul_right_injective A hc h42]
  simp only [integral_bracket_eq one_pos hl]
  have e1 : ∀ ν, P * (electronLine γ 1 (extMom n) k μ ν * ∫ p in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, (p.1 : ℂ)
      • bracket γ (-1) 1 lam (-k) 0 ν p.1 p.2) * Q
      = ∫ p, P * (electronLine γ 1 (extMom n) k μ ν * R ν p) * Q ∂S := fun ν => by
    have e2 := eR ν
    simp only [B] at e2
    rw [mul_assoc, mul_assoc, e2, ← mul_assoc,
      ← integral_const_mul_of_integrable (hR ν)]
    simp only [mul_assoc]
  have hi : ∀ ν, Integrable (fun p => P * (electronLine γ 1 (extMom n) k μ ν * R ν p) * Q) S :=
    fun ν => ((hR ν).const_mul (P * electronLine γ 1 (extMom n) k μ ν)).congr
      (ae_of_all _ fun p => by simp only [mul_assoc])
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_congr rfl fun ν _ => e1 ν, ← integral_finsetSum _ fun ν _ => hi ν, ← integral_smul]
  refine integral_congr_ae (ae_mem_unitSq.mono fun p hp => ?_)
  simp only
  rw [← shell_point h hn hl hk hp μ, ← Finset.sum_mul, ← Finset.mul_sum, mul_smul_comm,
    smul_mul_assoc]

end KarplusKroll
