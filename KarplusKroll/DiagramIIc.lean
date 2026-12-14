/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
module

public import KarplusKroll.Renormalized
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Diagram IIc: the integrand of Karplus–Kroll (42)

In diagram IIc the second-order vertex part replaces the photon vertex next to the incoming
electron. With the outer photon momentum `k`, the Feynman rules give
`∑ ν, γ_ν S(p₁-k) γ_μ S(p₂-k) L_ν(p₂-k, p₂) / (k²+λ²)` between the external spinors, with `L_ν` the
vertex (27). We subtract the renormalization constant from `L_ν`, remove the regulator, and obtain
the integrand of (42) with the corrected sign in (31).

The incoming electron is at rest, `p₂ = mom κ 0 = (𝟎, iκ)`; `p₁` is arbitrary. The outer integral
over `k` is not done: it still diverges at large `k` in the term proportional to `γ_μ`.

The prefactor of (42) is not part of the statements. The factor `-e/ħc` of the external vertex, the
factor `iα/4π³` of the outer photon as in (27), and `-α/2π` from (32) give `ieα²/(8π⁴ħc)` for one
graph, as in (41). Equation (42) has twice that, because it also counts the mirror image of IIc.

## Main statements

* `KarplusKroll.tendsto_diagramReg`: the limit is the integrand of (42) with the corrected sign.
* `KarplusKroll.integrand42_printed_sub`: the effect of the sign on the integrand of (42).
* `KarplusKroll.integrand42_printed_ne`: the two signs give different integrands between spinors
  of an electron at rest, for `μ` the time direction.
* `KarplusKroll.not_tendsto_diagramReg_printed`: so (42) with (31) as printed is not diagram IIc.
-/

public section

open Complex MeasureTheory Set Filter Topology

namespace KarplusKroll

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {γ : Fin 4 → A} {κ lam : ℝ}

/-- The part `γ_ν S(p₁-k) γ_μ S(p₂-k)` of the electron line of diagram IIc, with
`p₂ - k = mom κ (-k)`. -/
@[expose] noncomputable def electronLine (γ : Fin 4 → A) (κ : ℝ) (p₁ : Fin 4 → ℂ) (k : E4)
    (μ ν : Fin 4) : A :=
  γ ν * electronProp γ κ (p₁ - fun i => (k i : ℂ)) * γ μ * electronProp γ κ (mom κ (-k))

/-- Diagram IIc from the Feynman rules at fixed outer photon momentum `k`, with the regulator `M` in
the inner loop and the renormalization constant of the inner vertex subtracted. -/
@[expose] noncomputable def diagramReg (γ : Fin 4 → A) (κ lam M : ℝ) (p₁ : Fin 4 → ℂ) (k : E4)
    (μ : Fin 4) : A :=
  ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ • ∑ ν, electronLine γ κ p₁ k μ ν
    * (vertexReg γ κ lam M (-k) 0 ν - ((1 / (2 * Real.pi) * renormB κ lam M : ℝ) : ℂ) • γ ν)

/-- The integrand of Karplus–Kroll (42) at fixed `k`, without the prefactor and the external
spinors. The parameter `s` is the sign of the off-shell term of (31): printed is `s = 1`, correct
is `s = -1`. -/
@[expose] noncomputable def integrand42 (γ : Fin 4 → A) (s : ℂ) (κ lam : ℝ) (p₁ : Fin 4 → ℂ)
    (k : E4) (μ : Fin 4) : A :=
  ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ • ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
    (u : ℂ) • ∑ ν, electronLine γ κ p₁ k μ ν * bracket γ s κ lam (-k) 0 ν u v

variable [CompleteSpace A]

/-- The electron line in front of the parameter integrals. -/
private lemma integrand42_eq (hκ : 0 < κ) (hl : 0 < lam) (s : ℂ) (p₁ : Fin 4 → ℂ) (k : E4)
    (μ : Fin 4) : integrand42 γ s κ lam p₁ k μ = ((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ •
      ∑ ν, electronLine γ κ p₁ k μ ν
        * ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, (u : ℂ) • bracket γ s κ lam (-k) 0 ν u v := by
  have hi := fun ν => integrableOn_bracket (γ := γ) hκ hl s (-k) 0 ν
  have hi' : ∀ ν, IntegrableOn (fun w : ℝ × ℝ => electronLine γ κ p₁ k μ ν
      * ((w.1 : ℂ) • bracket γ s κ lam (-k) 0 ν w.1 w.2)) (Icc 0 1 ×ˢ Icc 0 1) :=
    fun ν => Integrable.const_mul (hi ν) _
  rw [integrand42]
  congr 1
  have e : ∀ ν, electronLine γ κ p₁ k μ ν
        * ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, (u : ℂ) • bracket γ s κ lam (-k) 0 ν u v
      = ∫ w in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1, electronLine γ κ p₁ k μ ν
        * ((w.1 : ℂ) • bracket γ s κ lam (-k) 0 ν w.1 w.2) := fun ν => by
    rw [integral_bracket_eq hκ hl, integral_const_mul_of_integrable (hi ν)]
  rw [Finset.sum_congr rfl fun ν _ => e ν, ← integral_finsetSum _ fun ν _ => hi' ν]
  have hs := integrable_finsetSum (μ := volume.restrict (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1))
    Finset.univ fun ν _ => hi' ν
  rw [Measure.volume_eq_prod] at hs ⊢
  rw [setIntegral_prod _ hs]
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc,
    Finset.smul_sum, mul_smul_comm]

/-- **Karplus–Kroll (42) from the Feynman rules**, at fixed outer photon momentum `k ≠ 0`. When the
regulator of the renormalized inner vertex is removed, diagram IIc becomes `-1/2π` times the
integrand of (42) with the corrected sign in (31). -/
theorem tendsto_diagramReg (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) (p₁ : Fin 4 → ℂ)
    {k : E4} (hk : k ≠ 0) (μ : Fin 4) :
    Tendsto (fun M => diagramReg γ κ lam M p₁ k μ) atTop
      (𝓝 ((-(1 / (2 * Real.pi)) : ℂ) • integrand42 γ (-1) κ lam p₁ k μ)) := by
  rw [integrand42_eq hκ hl, smul_comm]
  simp only [Finset.smul_sum (r := (-(1 / (2 * Real.pi)) : ℂ)), ← mul_smul_comm]
  exact (tendsto_finsetSum _ fun ν _ =>
    (tendsto_vertexReg_sub h hκ hl (neg_ne_zero.2 hk) ν).const_mul _).const_smul _

/-! ## The sign in the integrand of (42) -/

/-- The effect of the sign in (31) on the integrand of (42). -/
theorem integrand42_printed_sub (hκ : 0 < κ) (hl : 0 < lam) (p₁ : Fin 4 → ℂ) (k : E4)
    (μ : Fin 4) :
    integrand42 γ 1 κ lam p₁ k μ - integrand42 γ (-1) κ lam p₁ k μ
      = (((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹
          * ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, signDefect κ lam (-k) 0 u v)
        • ∑ ν, electronLine γ κ p₁ k μ ν * γ ν := by
  rw [integrand42_eq hκ hl, integrand42_eq hκ hl, ← smul_sub, ← Finset.sum_sub_distrib, mul_smul]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← mul_sub, integral_bracket_sub hκ hl, mul_smul_comm]

omit [CompleteSpace A] in
/-- The outer loop of IIc at zero momentum transfer, between spinors of an electron at rest. -/
private lemma spinor_outer (h : EuclideanGamma γ) {k : E4} (hk3 : k 3 = 0) {ψ' ψ : A}
    (hψ' : ψ' * γ 3 = ψ') (hψ : γ 3 * ψ = ψ) :
    ψ' * (∑ ν, γ ν * electronNum γ κ (mom κ (-k)) * γ 3 * electronNum γ κ (mom κ (-k)) * γ ν) * ψ
      = (4 * κ ^ 2 - 2 * ‖k‖ ^ 2 : ℂ) • (ψ' * ψ) := by
  set q : Fin 4 → ℂ := fun i => (k i : ℂ)
  have hq3 : q 3 = 0 := by simp [q, hk3]
  have hs : slash γ (mom κ (-k)) = (I * κ) • γ 3 - slash γ q := by
    simp [slash, mom, Fin.sum_univ_four, q, hk3]; module
  have hqq : dot q q = (‖k‖ ^ 2 : ℂ) := by
    have : ((‖k‖ ^ 2 : ℝ) : ℂ) = (‖k‖ ^ 2 : ℂ) := by push_cast; rfl
    rw [← this, EuclideanSpace.norm_sq_eq]
    simp [dot, q, ← sq]
  have hd : dot (mom κ (-k)) (mom κ (-k)) + κ ^ 2 = (‖k‖ ^ 2 : ℂ) := by
    rw [dot_mom]; simp [hk3]
  have hac : slash γ q * γ 3 = -(γ 3 * slash γ q) := by
    rw [h.slash_mul_gamma, hq3]; simp
  -- the electron at rest has no spatial current
  have h0 : ψ' * (slash γ q * ψ) = 0 := by
    have e : ψ' * (slash γ q * ψ) = -(ψ' * (slash γ q * ψ)) := by
      calc ψ' * (slash γ q * ψ) = ψ' * ((slash γ q * γ 3) * ψ) := by rw [mul_assoc, hψ]
        _ = -(ψ' * γ 3 * (slash γ q * ψ)) := by rw [hac]; noncomm_ring
        _ = _ := by rw [hψ']
    have h2 : (2:ℂ) • (ψ' * (slash γ q * ψ)) = 0 := by
      rw [two_smul]; nth_rw 1 [e]; exact neg_add_cancel _
    simpa using h2
  have h1 : ψ' * (slash γ q * (γ 3 * (slash γ q * ψ))) = -((‖k‖ ^ 2 : ℂ) • (ψ' * ψ)) := by
    rw [← mul_assoc (slash γ q) (γ 3), hac, neg_mul, mul_neg, mul_assoc (γ 3), ← mul_assoc ψ' (γ 3),
      hψ', ← mul_assoc (slash γ q) (slash γ q), h.slash_sq, hqq, smul_mul_assoc, one_mul,
      mul_smul_comm]
  have hn := numerator_corrected h κ 0 0 (mom κ (-k)) (mom κ (-k)) 3
  simp only [mul_zero, zero_mul, sub_zero, one_smul, neg_zero, zero_smul, add_zero, zero_add]
    at hn
  have e : ∀ ν, γ ν * electronNum γ κ (mom κ (-k)) * γ 3 * electronNum γ κ (mom κ (-k)) * γ ν
      = γ ν * ((I • slash γ (mom κ (-k)) - (κ:ℂ) • 1) * γ 3
        * (I • slash γ (mom κ (-k)) - (κ:ℂ) • 1)) * γ ν := fun ν => by
    simp only [electronNum, mul_assoc]
  rw [Finset.sum_congr rfl fun ν _ => e ν, hn]
  have hm3 : mom κ (-k) 3 = I * κ := by simp [mom, hk3]
  simp only [K31, offShell, hd, hs, hm3]
  have hl : ∀ x, ψ' * (γ 3 * x) = ψ' * x := fun x => by rw [← mul_assoc, hψ']
  have hz : dot (0 : Fin 4 → ℂ) 0 = 0 := by simp [dot]
  have hz' : slash γ 0 = 0 := by simp [slash]
  simp only [sub_self, mul_zero, zero_mul, zero_smul, sub_zero, add_zero, mul_add, add_mul, mul_sub,
    sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, one_mul, mul_one, hψ, smul_sub, smul_add,
    hl, h0, h1, hz, hz', smul_zero]
  match_scalars
  ring_nf
  simp only [I_sq, show I ^ 4 = 1 from I_pow_four]
  ring

omit [CompleteSpace A] in
/-- On solutions of the Dirac equation at rest, `γ₄ ψ = ψ`. -/
private lemma gamma_three_mul (hκ : 0 < κ) {ψ : A}
    (hψ : (I • slash γ (mom κ 0) + (κ : ℂ) • 1) * ψ = 0) : γ 3 * ψ = ψ := by
  have hs : slash γ (mom κ 0) = (I * κ) • γ 3 := by simp [slash, mom]
  have e : (κ : ℂ) • (ψ - γ 3 * ψ) = 0 := by
    rw [← hψ, hs, smul_smul, ← mul_assoc, I_mul_I, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    module
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
  exact (sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_left hκ')).symm

omit [CompleteSpace A] in
private lemma mul_gamma_three (hκ : 0 < κ) {ψ' : A}
    (hψ' : ψ' * (I • slash γ (mom κ 0) + (κ : ℂ) • 1) = 0) : ψ' * γ 3 = ψ' := by
  have hs : slash γ (mom κ 0) = (I * κ) • γ 3 := by simp [slash, mom]
  have e : (κ : ℂ) • (ψ' - ψ' * γ 3) = 0 := by
    rw [← hψ', hs, smul_smul, ← mul_assoc, I_mul_I, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
    module
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
  exact (sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_left hκ')).symm

/-- The sign in (31) matters in (42) also between external spinors: for `p₁ = p₂` at rest, `μ` the
time direction, and real `k ≠ 0` orthogonal to the time axis with `k² ≠ 2κ²`, the integrand of (42)
as printed differs from the one with the corrected sign. -/
theorem integrand42_printed_ne (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) {k : E4}
    (hk : k ≠ 0) (hk3 : k 3 = 0) (hk2 : ‖k‖ ^ 2 ≠ 2 * κ ^ 2) {ψ' ψ : A}
    (hψ' : ψ' * (I • slash γ (mom κ 0) + (κ : ℂ) • 1) = 0)
    (hψ : (I • slash γ (mom κ 0) + (κ : ℂ) • 1) * ψ = 0) (hne : ψ' * ψ ≠ 0) :
    ψ' * integrand42 γ 1 κ lam (mom κ 0) k 3 * ψ
      ≠ ψ' * integrand42 γ (-1) κ lam (mom κ 0) k 3 * ψ := by
  have hA : Nontrivial A := ⟨_, _, hne⟩
  have hJ : ∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, signDefect κ lam (-k) 0 u v ≠ 0 := fun h0 => by
    refine integral_bracket_printed_ne h hκ hl hk hk3 3 (sub_eq_zero.1 ?_)
    rw [integral_bracket_sub hκ hl, h0, zero_smul]
  have hkn : (‖k‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hk)
  have hD : (((‖k‖ ^ 2 + lam ^ 2 : ℝ) : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (ofReal_ne_zero.2 (by positivity))
  have hp : (mom κ 0 - fun i => (k i : ℂ)) = mom κ (-k) := by
    funext i; simp only [mom, Pi.sub_apply, PiLp.neg_apply, PiLp.zero_apply]; push_cast; ring
  have hd : dot (mom κ (-k)) (mom κ (-k)) + κ ^ 2 = (‖k‖ ^ 2 : ℂ) := by
    rw [dot_mom]; simp [hk3]
  have hs : ∑ ν, electronLine γ κ (mom κ 0) k 3 ν * γ ν = ((‖k‖ ^ 2 : ℂ)⁻¹ * (‖k‖ ^ 2 : ℂ)⁻¹) •
      ∑ ν, γ ν * electronNum γ κ (mom κ (-k)) * γ 3 * electronNum γ κ (mom κ (-k)) * γ ν := by
    simp only [electronLine, electronProp, hp, hd, Finset.smul_sum, smul_mul_assoc, mul_smul_comm,
      smul_smul]
  have hc : (4 * κ ^ 2 - 2 * ‖k‖ ^ 2 : ℂ) ≠ 0 := fun h0 => hk2 (by
    have : ((4 * κ ^ 2 - 2 * ‖k‖ ^ 2 : ℝ) : ℂ) = 0 := by push_cast; exact h0
    linarith [ofReal_eq_zero.1 this])
  rw [← sub_ne_zero, ← sub_mul, ← mul_sub, integrand42_printed_sub hκ hl, hs, smul_smul,
    mul_smul_comm, smul_mul_assoc,
    spinor_outer h hk3 (mul_gamma_three hκ hψ') (gamma_three_mul hκ hψ)]
  have hk' := inv_ne_zero (pow_ne_zero 2 hkn)
  exact smul_ne_zero (mul_ne_zero (mul_ne_zero hD hJ) (mul_ne_zero hk' hk')) (smul_ne_zero hc hne)

/-- Between the same spinors, diagram IIc does not converge to the integrand of (42) with (31) as
printed. -/
theorem not_tendsto_diagramReg_printed (h : EuclideanGamma γ) (hκ : 0 < κ) (hl : 0 < lam) {k : E4}
    (hk : k ≠ 0) (hk3 : k 3 = 0) (hk2 : ‖k‖ ^ 2 ≠ 2 * κ ^ 2) {ψ' ψ : A}
    (hψ' : ψ' * (I • slash γ (mom κ 0) + (κ : ℂ) • 1) = 0)
    (hψ : (I • slash γ (mom κ 0) + (κ : ℂ) • 1) * ψ = 0) (hne : ψ' * ψ ≠ 0) :
    ¬ Tendsto (fun M => ψ' * diagramReg γ κ lam M (mom κ 0) k 3 * ψ) atTop
      (𝓝 ((-(1 / (2 * Real.pi)) : ℂ) • (ψ' * integrand42 γ 1 κ lam (mom κ 0) k 3 * ψ))) := by
  intro ht
  have h1 := ((tendsto_diagramReg h hκ hl (mom κ 0) hk 3).const_mul ψ').mul_const ψ
  rw [mul_smul_comm, smul_mul_assoc] at h1
  have hc : (-(1 / (2 * Real.pi)) : ℂ) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [this]
  exact integrand42_printed_ne h hκ hl hk hk3 hk2 hψ' hψ hne
    (smul_right_injective A hc (tendsto_nhds_unique ht h1))

end KarplusKroll
