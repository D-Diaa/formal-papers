module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct

/-!
# Rational Linear Independence of Cyclotomic Log-Sine Values (Pathak's Theorem)

This module proves Pathak's theorem (`Real.linearIndependent_rat_log_two_mul_sin`): for any
odd prime $p$, the $(p - 1)/2$ real numbers
$$\log\bigl(2\sin(\pi k / p)\bigr), \qquad 1 \le k \le \frac{p - 1}{2},$$
are linearly independent over $\mathbb{Q}$.

The proof proceeds via cyclotomic units in $\mathbb{Q}(\zeta_p)$, Galois equivariance under
$(\mathbb{Z}/p\mathbb{Z})^\times$, Fourier/Dirichlet character orthogonality, Abel summation
relating $\sum_{b \not\equiv 0} \chi(b)\log|1 - \zeta_p^b|$ to $G(\chi) L(1, \chi^{-1})$, and
unconditional nonvanishing of $L(1, \chi^{-1})$ for nontrivial Dirichlet characters.

## Main declarations

- `Real.linearIndependent_rat_log_two_mul_sin`: for any odd prime $p$, the values
  $\log(2\sin(\pi (k + 1) / p))$ ($0 \le k < (p - 1)/2$) are linearly independent over
  $\mathbb{Q}$.
-/

noncomputable section

namespace Real

open Complex Finset

private def omegaRoot (K : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (K : ℂ))

private lemma omegaRoot_def (K : ℕ) :
    omegaRoot K = Complex.exp (2 * Real.pi * Complex.I / (K : ℂ)) := rfl

private lemma norm_omegaRoot (K : ℕ) : ‖omegaRoot K‖ = 1 := by
  rw [omegaRoot_def, show 2 * (Real.pi : ℂ) * Complex.I / (K : ℂ) =
      ((2 * Real.pi / (K : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma omegaRoot_ne_zero (K : ℕ) : omegaRoot K ≠ 0 :=
  Complex.exp_ne_zero _

private lemma omegaRoot_pow_self {K : ℕ} (hK : K ≠ 0) : (omegaRoot K) ^ K = 1 := by
  rw [omegaRoot_def, ← Complex.exp_nat_mul]
  have hKC : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  have hexp : (K : ℂ) * (2 * Real.pi * Complex.I / (K : ℂ)) = 2 * Real.pi * Complex.I := by
    field_simp [hKC]
  rw [hexp, Complex.exp_two_pi_mul_I]

private lemma two_mul_sin_pos_of_mem {p k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ p - 1) :
    0 < 2 * Real.sin (Real.pi * (k : ℝ) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_lt : (k : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : k < p)
  have hθ_pos : 0 < Real.pi * (k : ℝ) / (p : ℝ) :=
    div_pos (mul_pos Real.pi_pos hk_pos) hp_pos
  have hθ_lt : Real.pi * (k : ℝ) / (p : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hp_pos]; nlinarith [Real.pi_pos]
  linarith [Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt]

private lemma norm_one_sub_omegaRoot_pow_eq {p k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ p - 1) :
    ‖1 - (omegaRoot p) ^ k‖ = 2 * Real.sin (Real.pi * (k : ℝ) / (p : ℝ)) := by
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let θ : ℝ := Real.pi * (k : ℝ) / (p : ℝ)
  have hsin_nonneg : 0 ≤ Real.sin θ := by
    have hpos := two_mul_sin_pos_of_mem hk1 hkK
    linarith
  have homega : (omegaRoot p) ^ k = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    rw [omegaRoot_def, ← Complex.exp_nat_mul]
    congr 1; dsimp only [θ]; push_cast; field_simp [hp_ne]
  have hdiff :
      1 - (omegaRoot p) ^ k =
        (-2 * Complex.I * (Real.sin θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [homega, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      Real.cos_two_mul, Real.sin_two_mul]
    simp only [Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_pow]
    have hsc : ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    linear_combination (-2 : ℂ) * hsc + (2 * (Real.sin θ : ℂ) ^ 2) * Complex.I_mul_I
  rw [hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcoeff :
      -2 * Complex.I * (Real.sin θ : ℂ) = (((-2 * Real.sin θ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hcoeff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (by linarith)]
  ring

private lemma stdAddChar_eq_omegaRoot_pow (p : ℕ) [NeZero p] (a : ZMod p) :
    ZMod.stdAddChar a = (omegaRoot p) ^ a.val := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, omegaRoot_def, ← Complex.exp_nat_mul]
  congr 1; ring

private def logSin (p : ℕ) (a : ZMod p) : ℝ :=
  if a = 0 then 0 else Real.log (2 * Real.sin (Real.pi * (a.val : ℝ) / (p : ℝ)))

private lemma logSin_zero (p : ℕ) : logSin p 0 = 0 := by simp [logSin]

private lemma logSin_of_ne_zero {p : ℕ} {a : ZMod p} (ha : a ≠ 0) :
    logSin p a = Real.log (2 * Real.sin (Real.pi * (a.val : ℝ) / (p : ℝ))) := by
  simp [logSin, ha]

private lemma logSin_eq_log_norm {p : ℕ} [NeZero p] {a : ZMod p} (ha : a ≠ 0) :
    logSin p a = Real.log ‖1 - ZMod.stdAddChar a‖ := by
  have ha_pos : 1 ≤ a.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero a).mpr ha)
  have ha_lt : a.val ≤ p - 1 := Nat.le_pred_of_lt a.val_lt
  rw [logSin_of_ne_zero ha, stdAddChar_eq_omegaRoot_pow,
    norm_one_sub_omegaRoot_pow_eq ha_pos ha_lt]

private lemma logSin_neg {p : ℕ} [NeZero p] (a : ZMod p) : logSin p (-a) = logSin p a := by
  by_cases ha : a = 0
  · subst ha; simp [logSin_zero]
  · have hna : -a ≠ 0 := neg_ne_zero.mpr ha
    rw [logSin_of_ne_zero ha, logSin_of_ne_zero hna, ZMod.neg_val,
      ite_eq_right_iff.mpr fun h ↦ absurd h ha]
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    have harg :
        Real.pi * (((p - a.val : ℕ) : ℝ)) / (p : ℝ) =
          Real.pi - Real.pi * (a.val : ℝ) / (p : ℝ) := by
      rw [Nat.cast_sub a.val_lt.le]; field_simp [hp_ne]
    rw [harg, Real.sin_pi_sub]

private lemma sum_erase_zero_neg {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M]
    (g : ZMod p → M) :
    (∑ a ∈ Finset.univ.erase (0 : ZMod p), g (-a)) =
      ∑ a ∈ Finset.univ.erase (0 : ZMod p), g a :=
  Finset.sum_bij (fun a _ ↦ -a)
    (fun _ ha ↦ Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp ha).1,
      Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ neg_injective h)
    (fun a ha ↦ ⟨-a, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp ha).1,
      Finset.mem_univ _⟩, neg_neg a⟩)
    (fun _ _ ↦ rfl)

private lemma prod_erase_zero_neg {p : ℕ} [NeZero p] {M : Type*} [CommMonoid M]
    (g : ZMod p → M) :
    (∏ a ∈ Finset.univ.erase (0 : ZMod p), g (-a)) =
      ∏ a ∈ Finset.univ.erase (0 : ZMod p), g a :=
  Finset.prod_bij (fun a _ ↦ -a)
    (fun _ ha ↦ Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp ha).1,
      Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ neg_injective h)
    (fun a ha ↦ ⟨-a, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp ha).1,
      Finset.mem_univ _⟩, neg_neg a⟩)
    (fun _ _ ↦ rfl)

private lemma prod_one_sub_stdAddChar_eq {p : ℕ} [NeZero p] (hp : p.Prime) :
    (∏ a ∈ Finset.univ.erase (0 : ZMod p), (1 - ZMod.stdAddChar a)) = (p : ℂ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hζ₀ : IsPrimitiveRoot ζ₀ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have himg :
      (Finset.univ.erase (0 : ZMod p)).image (fun a : ZMod p ↦ ZMod.stdAddChar a) =
        primitiveRoots p ℂ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha0)
      have hcop : a.val.Coprime p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha_pos a.val_lt)).symm
      rw [mem_primitiveRoots hp.pos, stdAddChar_eq_omegaRoot_pow, omegaRoot_def]
      exact hζ₀.pow_of_coprime a.val hcop
    · rw [Finset.card_image_of_injOn ZMod.injective_stdAddChar.injOn,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
        Complex.card_primitiveRoots, Nat.totient_prime hp]
  calc ∏ a ∈ Finset.univ.erase (0 : ZMod p), (1 - ZMod.stdAddChar a)
      = ∏ x ∈ (Finset.univ.erase (0 : ZMod p)).image (fun a : ZMod p ↦ ZMod.stdAddChar a),
          (1 - x) := (Finset.prod_image ZMod.injective_stdAddChar.injOn).symm
    _ = ∏ x ∈ primitiveRoots p ℂ, (1 - x) := by rw [himg]
    _ = Polynomial.eval 1 (Polynomial.cyclotomic p ℂ) := by
        rw [Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ₀, Polynomial.eval_prod]; simp
    _ = (p : ℂ) := Polynomial.eval_one_cyclotomic_prime

private lemma sum_logSin_eq_log {p : ℕ} [NeZero p] (hp : p.Prime) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod p), logSin p a = Real.log (p : ℝ) := by
  have hnorm_prod : ∏ a ∈ Finset.univ.erase (0 : ZMod p), ‖1 - ZMod.stdAddChar a‖ = (p : ℝ) := by
    rw [← norm_prod, prod_one_sub_stdAddChar_eq hp, Complex.norm_natCast]
  have hpos_term : ∀ a ∈ Finset.univ.erase (0 : ZMod p), ‖1 - ZMod.stdAddChar a‖ ≠ 0 := by
    intro a ha h0
    rw [norm_eq_zero, sub_eq_zero] at h0
    exact (Finset.mem_erase.mp ha).1 (ZMod.injective_stdAddChar
      (h0.symm.trans (AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))).symm))
  rw [← hnorm_prod, Real.log_prod hpos_term]
  exact Finset.sum_congr rfl fun a ha ↦ logSin_eq_log_norm (Finset.mem_erase.mp ha).1

private lemma galois_shift_sum_logSin_eq_zero {p : ℕ} [NeZero p] (hp : p.Prime)
    (f : ZMod p → ℤ) (hfeven : ∀ a : ZMod p, f (-a) = f a)
    (hrel : ∑ a ∈ Finset.univ.erase (0 : ZMod p), (f a : ℝ) * logSin p a = 0)
    (b : (ZMod p)ˣ) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod p), (f ((b⁻¹ : (ZMod p)ˣ) * a) : ℝ) * logSin p a = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have hirr : Irreducible (Polynomial.cyclotomic p ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hp.pos
  let ζ : CyclotomicField p ℚ := IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
  let ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hζ₀ : IsPrimitiveRoot ζ₀ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let φ : CyclotomicField p ℚ →ₐ[ℚ] ℂ :=
    (hζ.embeddingsEquivPrimitiveRoots ℂ hirr).symm ⟨ζ₀, (mem_primitiveRoots hp.pos).mpr hζ₀⟩
  have hφζ : φ ζ = omegaRoot p := by
    have h1 : (hζ.embeddingsEquivPrimitiveRoots ℂ hirr φ : ℂ) = φ ζ :=
      hζ.embeddingsEquivPrimitiveRoots_apply_coe ℂ hirr φ
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm
  have hterm_ne :
      ∀ a ∈ Finset.univ.erase (0 : ZMod p), (1 : CyclotomicField p ℚ) - ζ ^ a.val ≠ 0 := by
    intro a ha h1
    rw [sub_eq_zero] at h1
    have hdvd : p ∣ a.val := (hζ.pow_eq_one_iff_dvd a.val).mp h1.symm
    have ha_pos : 0 < a.val :=
      Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr (Finset.mem_erase.mp ha).1)
    exact (Nat.not_dvd_of_pos_of_lt ha_pos a.val_lt) hdvd
  let u : CyclotomicField p ℚ :=
    ∏ a ∈ Finset.univ.erase (0 : ZMod p), ((1 : CyclotomicField p ℚ) - ζ ^ a.val) ^ (f a)
  have hu_ne : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha ↦ zpow_ne_zero _ (hterm_ne a ha)
  have hnorm_formula :
      ∀ (g : ZMod p → ℤ) (v : CyclotomicField p ℚ),
        v = ∏ a ∈ Finset.univ.erase (0 : ZMod p),
          ((1 : CyclotomicField p ℚ) - ζ ^ a.val) ^ (g a) →
        Real.log ‖φ v‖ = ∑ a ∈ Finset.univ.erase (0 : ZMod p), (g a : ℝ) * logSin p a := by
    intro g v hv
    have hφv :
        φ v = ∏ a ∈ Finset.univ.erase (0 : ZMod p), (1 - (omegaRoot p) ^ a.val) ^ (g a) := by
      rw [hv, map_prod]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [map_zpow₀, map_sub, map_one, map_pow, hφζ]
    rw [hφv, norm_prod]
    simp_rw [norm_zpow]
    have hpos_prod :
        ∀ a ∈ Finset.univ.erase (0 : ZMod p), ‖1 - (omegaRoot p) ^ a.val‖ ^ (g a) ≠ 0 := by
      intro a ha
      have ha1 : 1 ≤ a.val :=
        Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero a).mpr (Finset.mem_erase.mp ha).1)
      have haK : a.val ≤ p - 1 := Nat.le_pred_of_lt a.val_lt
      rw [norm_one_sub_omegaRoot_pow_eq ha1 haK]
      exact zpow_ne_zero _ (two_mul_sin_pos_of_mem ha1 haK).ne'
    rw [Real.log_prod hpos_prod]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have ha1 : 1 ≤ a.val := Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero a).mpr ha0)
    have haK : a.val ≤ p - 1 := Nat.le_pred_of_lt a.val_lt
    rw [Real.log_zpow, norm_one_sub_omegaRoot_pow_eq ha1 haK, logSin_of_ne_zero ha0]
  have hlog_u : Real.log ‖φ u‖ = 0 := (hnorm_formula f u rfl).trans hrel
  have hnorm_u : ‖φ u‖ = 1 := by
    have hφu_ne : φ u ≠ 0 := (map_ne_zero_iff φ.toRingHom (RingHom.injective φ.toRingHom)).mpr hu_ne
    have hpos : 0 < ‖φ u‖ := norm_pos_iff.mpr hφu_ne
    exact ((Real.log_eq_zero.mp hlog_u).resolve_left hpos.ne').resolve_right (by linarith)
  let σ : (ZMod p)ˣ → CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ :=
    fun c ↦ (IsCyclotomicExtension.autEquivPow (CyclotomicField p ℚ) hirr).symm c
  have hσ_zeta : ∀ (c : (ZMod p)ˣ) (a : ZMod p), σ c (ζ ^ a.val) = ζ ^ ((c : ZMod p) * a).val := by
    intro c a
    rw [map_pow]
    change ((IsCyclotomicExtension.autEquivPow (CyclotomicField p ℚ) hirr).symm c ζ) ^ a.val = _
    rw [IsCyclotomicExtension.autEquivPow_symm_apply_zeta (CyclotomicField p ℚ) hirr c, ← pow_mul]
    change ζ ^ ((c : ZMod p).val * a.val) = ζ ^ ((c : ZMod p) * a).val
    conv_lhs => rw [← Nat.mod_add_div ((c : ZMod p).val * a.val) p]
    conv_rhs => rw [← Nat.mod_add_div ((c : ZMod p) * a).val p]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one,
      pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
    congr 1
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact (Nat.mod_eq_of_lt ((c : ZMod p) * a).val_lt).symm
  have hconj : ∀ x : CyclotomicField p ℚ, φ (σ (-1 : (ZMod p)ˣ) x) = star (φ x) := by
    let ψ₁ : CyclotomicField p ℚ →ₐ[ℚ] ℂ := φ.comp (σ (-1 : (ZMod p)ˣ)).toAlgHom
    let ψ₂ : CyclotomicField p ℚ →ₐ[ℚ] ℂ :=
      { toRingHom := (starRingEnd ℂ).comp φ.toRingHom
        commutes' := fun q ↦ by simp }
    have hψ_eq : ψ₁ = ψ₂ := by
      apply (hζ.powerBasis ℚ).algHom_ext
      rw [IsPrimitiveRoot.powerBasis_gen]
      simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply, AlgHom.coe_mk,
        ψ₁, ψ₂]
      have h1 := hσ_zeta (-1 : (ZMod p)ˣ) 1
      rw [ZMod.val_one p, pow_one, mul_one] at h1
      rw [h1, map_pow, hφζ]
      have hneg_val : ((-1 : (ZMod p)ˣ) : ZMod p).val = p - 1 := by
        rw [Units.coe_neg_one, ZMod.neg_val,
          ite_eq_right_iff.mpr fun h ↦ absurd h (one_ne_zero : (1 : ZMod p) ≠ 0), ZMod.val_one p]
      rw [hneg_val]
      apply mul_right_cancel₀ (omegaRoot_ne_zero p)
      rw [← pow_succ, Nat.sub_add_cancel hp.pos, omegaRoot_pow_self hp.ne_zero]
      change 1 = starRingEnd ℂ (φ ζ) * omegaRoot p
      rw [hφζ, mul_comm, Complex.mul_conj', norm_omegaRoot]
      norm_num
    intro x
    exact DFunLike.congr_fun hψ_eq x
  have hσ_u_eq : σ (-1 : (ZMod p)ˣ) u = u := by
    dsimp only [u]
    rw [map_prod]
    have hterm :
        ∀ a : ZMod p,
          (σ (-1 : (ZMod p)ˣ)) (((1 : CyclotomicField p ℚ) - ζ ^ a.val) ^ f a) =
            ((1 : CyclotomicField p ℚ) - ζ ^ (-a).val) ^ f (-a) := by
      intro a
      rw [map_zpow₀, map_sub, map_one, hσ_zeta (-1 : (ZMod p)ˣ) a, Units.coe_neg_one,
        neg_one_mul, hfeven a]
    simp_rw [hterm]
    exact prod_erase_zero_neg fun a : ZMod p ↦ ((1 : CyclotomicField p ℚ) - ζ ^ a.val) ^ f a
  have hφu_sq : (φ u) ^ 2 = 1 := by
    have hmul : (φ u) ^ 2 = φ u * star (φ u) := by rw [← hconj u, hσ_u_eq, sq]
    rw [hmul, Complex.star_def, Complex.mul_conj', hnorm_u]
    norm_num
  have hu_sq : u ^ 2 = 1 := by
    apply RingHom.injective φ.toRingHom
    change (φ (u ^ 2)) = φ 1
    rw [map_pow, map_one, hφu_sq]
  have hσb_sq : (φ (σ b u)) ^ 2 = 1 := by
    change φ.toRingHom (σ b u) ^ 2 = 1
    rw [← map_pow, ← map_pow, hu_sq, map_one, map_one]
  have hnorm_σb : ‖φ (σ b u)‖ = 1 := by
    have hsq : ‖φ (σ b u)‖ ^ 2 = 1 := by rw [← norm_pow, hσb_sq, norm_one]
    nlinarith [norm_nonneg (φ (σ b u))]
  have hσb_u :
      σ b u = ∏ c ∈ Finset.univ.erase (0 : ZMod p),
        ((1 : CyclotomicField p ℚ) - ζ ^ c.val) ^ (f ((b⁻¹ : (ZMod p)ˣ) * c)) := by
    dsimp only [u]
    rw [map_prod]
    refine Finset.prod_bij (fun a _ ↦ (b : ZMod p) * a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_erase] at ha ⊢
      refine ⟨fun h0 ↦ ha.1 ?_, Finset.mem_univ _⟩
      have h0' := congrArg (fun x : ZMod p ↦ ((b⁻¹ : (ZMod p)ˣ) : ZMod p) * x) h0
      simpa only [mul_zero, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_mul] using h0'
    · intro a₁ _ a₂ _ h
      have h' := congrArg (fun x : ZMod p ↦ ((b⁻¹ : (ZMod p)ˣ) : ZMod p) * x) h
      simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h'
    · intro c hc
      rw [Finset.mem_erase] at hc
      refine ⟨((b⁻¹ : (ZMod p)ˣ) : ZMod p) * c, Finset.mem_erase.mpr ⟨fun h0 ↦ hc.1 ?_,
        Finset.mem_univ _⟩, ?_⟩
      · have h0' := congrArg (fun x : ZMod p ↦ (b : ZMod p) * x) h0
        simpa only [mul_zero, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          one_mul] using h0'
      · simp only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    · intro a _
      rw [map_zpow₀, map_sub, map_one, hσ_zeta b a]
      congr 2
      simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hlog_σb := hnorm_formula (fun c ↦ f ((b⁻¹ : (ZMod p)ˣ) * c)) (σ b u) hσb_u
  rw [hnorm_σb, Real.log_one] at hlog_σb
  exact hlog_σb.symm

private lemma one_sub_stdAddChar_re_pos {p : ℕ} [NeZero p] {b : ZMod p} (hb : b ≠ 0) :
    0 < (1 - ZMod.stdAddChar b).re := by
  by_contra hle
  push Not at hle
  rw [Complex.sub_re, Complex.one_re] at hle
  have hnorm1 : ‖ZMod.stdAddChar b‖ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  have hre_le : (ZMod.stdAddChar b).re ≤ 1 := (Complex.re_le_norm _).trans_eq hnorm1
  have hre_eq : (ZMod.stdAddChar b).re = 1 := by linarith
  have hnsq : Complex.normSq (ZMod.stdAddChar b) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm1, one_pow]
  rw [Complex.normSq_apply, hre_eq] at hnsq
  have him_eq : (ZMod.stdAddChar b).im = 0 := by nlinarith
  have heq1 : ZMod.stdAddChar b = 1 := Complex.ext hre_eq him_eq
  exact hb (ZMod.injective_stdAddChar
    (heq1.trans (AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))).symm))

private lemma sum_dirichletChar_mul_logSin_ne_zero {p : ℕ} [NeZero p] (hp : p.Prime)
    (χ : DirichletCharacter ℂ p) (hχ1 : χ ≠ 1) (heven : χ (-1) = 1) :
    ∑ a ∈ Finset.univ.erase (0 : ZMod p), χ a * (logSin p a : ℂ) ≠ 0 := by
  have hχ_prim : χ.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    rcases hp.eq_one_or_self_of_dvd _ χ.conductor_dvd_level with h1 | hp_eq
    · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) hχ1
    · exact hp_eq
  have hχinv_ne : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ1
  have hχ0 : χ 0 = 0 := χ.map_zero' hp.ne_one
  let seq : ℕ → ℂ := fun n ↦ if n = 0 then 0 else χ⁻¹ n / (n : ℂ)
  have hlim_L :
      Filter.Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, seq i) Filter.atTop
        (nhds (χ⁻¹.LFunction 1)) := by
    refine ((χ⁻¹.tendsto_sum_Icc_div_LFunction_one hχinv_ne).comp
      (Filter.tendsto_sub_atTop_nat 1)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    change ∑ n ∈ Finset.Icc 1 (N - 1), χ⁻¹ n / (n : ℂ) = ∑ i ∈ Finset.range N, seq i
    symm
    dsimp only [seq]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_bij (fun n _ ↦ n)
      (fun n hn ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hn).1, by
        have := (Finset.mem_Ico.mp hn).2; omega⟩)
      (fun _ _ _ _ h ↦ h)
      (fun n hn ↦ ⟨n, Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hn).1, by
        have := (Finset.mem_Icc.mp hn).2; omega⟩, rfl⟩)
      (fun n hn ↦ by
        have h1 : n ≠ 0 := by have := (Finset.mem_Ico.mp hn).1; omega
        simp only [h1, ↓reduceIte])
  have habel :
      Filter.Tendsto (fun r : ℝ ↦ ∑' n : ℕ, seq n * (r : ℂ) ^ n)
        (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (χ⁻¹.LFunction 1)) :=
    Filter.tendsto_map'_iff.mp (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hlim_L)
  have habel_rhs :
      Filter.Tendsto
        (fun r : ℝ ↦
          gaussSum χ ZMod.stdAddChar *
            ∑' m : ℕ, (χ⁻¹ (m + 1) / ((m + 1 : ℕ) : ℂ)) * (r : ℂ) ^ (m + 1))
        (nhdsWithin (1 : ℝ) (Set.Iio 1))
        (nhds (gaussSum χ ZMod.stdAddChar * χ⁻¹.LFunction 1)) := by
    refine (habel.const_mul (gaussSum χ ZMod.stdAddChar)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hr_norm : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
    rw [(summable_powerSeries_of_norm_lt_one hlim_L.cauchySeq hr_norm).tsum_eq_zero_add]
    simp [seq]
  have hseries_eq :
      ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (∑ b ∈ Finset.univ.erase (0 : ZMod p),
          χ b * (-Complex.log (1 - (r : ℂ) * ZMod.stdAddChar b))) =
          gaussSum χ ZMod.stdAddChar *
            ∑' m : ℕ, (χ⁻¹ (m + 1) / ((m + 1 : ℕ) : ℂ)) * (r : ℂ) ^ (m + 1) := by
    intro r hr
    have hr_norm : ‖(r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
    have hterm_hasSum :
        ∀ b ∈ Finset.univ.erase (0 : ZMod p),
          HasSum
            (fun m : ℕ ↦
              χ b * (((r : ℂ) * ZMod.stdAddChar b) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)))
            (χ b * (-Complex.log (1 - (r : ℂ) * ZMod.stdAddChar b))) := by
      intro b _
      have hzb : ‖(r : ℂ) * ZMod.stdAddChar b‖ < 1 := by
        rw [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]; exact hr_norm
      have hs :=
        (hasSum_nat_add_iff'
          (f := fun i : ℕ ↦ χ b * (((r : ℂ) * ZMod.stdAddChar b) ^ i / (i : ℂ))) 1).mpr
          ((Complex.hasSum_taylorSeries_neg_log hzb).mul_left (χ b))
      simpa using hs
    rw [← (hasSum_sum hterm_hasSum).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hfull :
        (∑ b ∈ Finset.univ.erase (0 : ZMod p),
          χ b * (((r : ℂ) * ZMod.stdAddChar b) ^ (m + 1) / ((m + 1 : ℕ) : ℂ))) =
          ∑ b : ZMod p,
            χ b * (((r : ℂ) * ZMod.stdAddChar b) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]; simp [hχ0]
    rw [hfull]
    have hshift := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ_prim ((m + 1 : ℕ) : ZMod p)
    have hshift' :
        (∑ b : ZMod p, χ b * ZMod.stdAddChar (((m + 1 : ℕ) : ZMod p) * b)) =
          χ⁻¹ (m + 1) * gaussSum χ ZMod.stdAddChar := by
      simpa [gaussSum, AddChar.mulShift_apply] using hshift
    have hpow_split :
        ∀ b : ZMod p,
          χ b * (((r : ℂ) * ZMod.stdAddChar b) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) =
            (χ b * ZMod.stdAddChar (((m + 1 : ℕ) : ZMod p) * b)) *
              ((r : ℂ) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) := by
      intro b; rw [mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]; ring
    simp_rw [hpow_split, ← Finset.sum_mul]
    rw [hshift']
    ring
  have hlhs_tendsto :
      Filter.Tendsto
        (fun r : ℝ ↦
          ∑ b ∈ Finset.univ.erase (0 : ZMod p),
            χ b * (-Complex.log (1 - (r : ℂ) * ZMod.stdAddChar b)))
        (nhdsWithin (1 : ℝ) (Set.Iio 1))
        (nhds
          (∑ b ∈ Finset.univ.erase (0 : ZMod p),
            χ b * (-Complex.log (1 - ZMod.stdAddChar b)))) := by
    have hsum_tendsto :
        ∀ s : Finset (ZMod p), (∀ b ∈ s, b ≠ 0) →
          Filter.Tendsto
            (fun r : ℝ ↦ ∑ b ∈ s, χ b * (-Complex.log (1 - (r : ℂ) * ZMod.stdAddChar b)))
            (nhdsWithin (1 : ℝ) (Set.Iio 1))
            (nhds (∑ b ∈ s, χ b * (-Complex.log (1 - ZMod.stdAddChar b)))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert b s hb ih =>
        intro hs
        simp only [Finset.sum_insert hb]
        have hb0 : b ≠ 0 := hs b (Finset.mem_insert_self b s)
        have hslit : 1 - ZMod.stdAddChar b ∈ Complex.slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (one_sub_stdAddChar_re_pos hb0))
        have hinner_cont : ContinuousAt (fun r : ℝ ↦ 1 - (r : ℂ) * ZMod.stdAddChar b) 1 := by
          fun_prop
        have hcont_log :
            ContinuousAt (fun r : ℝ ↦ χ b * (-Complex.log (1 - (r : ℂ) * ZMod.stdAddChar b))) 1 :=
          ((continuousAt_clog (by simpa using hslit)).comp
            hinner_cont).neg.const_mul (χ b)
        have hcw :
            ContinuousWithinAt
              (fun r : ℝ ↦ χ b * (-Complex.log (1 - (r : ℂ) * ZMod.stdAddChar b)))
              (Set.Iio 1) 1 := hcont_log.continuousWithinAt
        have hterm_tendsto :
            Filter.Tendsto
              (fun r : ℝ ↦ χ b * (-Complex.log (1 - (r : ℂ) * ZMod.stdAddChar b)))
              (nhdsWithin (1 : ℝ) (Set.Iio 1))
              (nhds (χ b * (-Complex.log (1 - ZMod.stdAddChar b)))) := by
          simpa only [Complex.ofReal_one, one_mul] using hcw.tendsto
        exact hterm_tendsto.add (ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
    exact hsum_tendsto _ fun b hb ↦ (Finset.mem_erase.mp hb).1
  have hlog_sum_eq :
      (∑ b ∈ Finset.univ.erase (0 : ZMod p), χ b * (-Complex.log (1 - ZMod.stdAddChar b))) =
        gaussSum χ ZMod.stdAddChar * χ⁻¹.LFunction 1 :=
    tendsto_nhds_unique hlhs_tendsto
      (habel_rhs.congr'
        (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr using (hseries_eq r hr).symm))
  have hpair :
      ∀ b ∈ Finset.univ.erase (0 : ZMod p),
        χ b * (-Complex.log (1 - ZMod.stdAddChar b)) +
          χ (-b) * (-Complex.log (1 - ZMod.stdAddChar (-b))) =
          -2 * (χ b * (logSin p b : ℂ)) := by
    intro b hb
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    have hχ_neg : χ (-b) = χ b := by rw [← neg_one_mul, map_mul, heven, one_mul]
    have hstd_neg : ZMod.stdAddChar (-b) = star (ZMod.stdAddChar b) := by
      have hmul1 : ZMod.stdAddChar (-b) * ZMod.stdAddChar b = 1 := by
        rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
      have hnorm1 : ‖ZMod.stdAddChar b‖ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
      have hconj1 : star (ZMod.stdAddChar b) * ZMod.stdAddChar b = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj', hnorm1]; norm_num
      exact mul_right_cancel₀ (by rw [← norm_ne_zero_iff, hnorm1]; exact one_ne_zero)
        (hmul1.trans hconj1.symm)
    have hre_pos : 0 < (1 - ZMod.stdAddChar b).re := one_sub_stdAddChar_re_pos hb0
    have harg_ne : (1 - ZMod.stdAddChar b).arg ≠ Real.pi := by
      intro hpi
      have hne0 : 1 - ZMod.stdAddChar b ≠ 0 := fun h0 ↦ by
        rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
      have hcos := Complex.cos_arg hne0
      rw [hpi, Real.cos_pi] at hcos
      have hre_neg : (1 - ZMod.stdAddChar b).re = -‖1 - ZMod.stdAddChar b‖ := by
        rw [eq_div_iff (norm_pos_iff.mpr hne0).ne'] at hcos; linarith
      linarith [norm_nonneg (1 - ZMod.stdAddChar b)]
    have hlog_conj :
        Complex.log (1 - ZMod.stdAddChar (-b)) = star (Complex.log (1 - ZMod.stdAddChar b)) := by
      have hstar_sub : 1 - ZMod.stdAddChar (-b) = star (1 - ZMod.stdAddChar b) := by
        rw [hstd_neg, star_sub, star_one]
      rw [hstar_sub, Complex.star_def, Complex.log_conj _ harg_ne]
    rw [hχ_neg, hlog_conj, logSin_eq_log_norm hb0]
    have hadd_conj :
        Complex.log (1 - ZMod.stdAddChar b) + star (Complex.log (1 - ZMod.stdAddChar b)) =
          2 * ((Complex.log (1 - ZMod.stdAddChar b)).re : ℂ) := by
      rw [Complex.star_def, Complex.add_conj]; push_cast; ring
    rw [Complex.log_re] at hadd_conj
    linear_combination -(χ b) * hadd_conj
  have htwice :
      (2 : ℂ) *
          ∑ b ∈ Finset.univ.erase (0 : ZMod p), χ b * (-Complex.log (1 - ZMod.stdAddChar b)) =
        -2 * ∑ b ∈ Finset.univ.erase (0 : ZMod p), χ b * (logSin p b : ℂ) := by
    calc (2 : ℂ) *
            ∑ b ∈ Finset.univ.erase (0 : ZMod p), χ b * (-Complex.log (1 - ZMod.stdAddChar b))
        = (∑ b ∈ Finset.univ.erase (0 : ZMod p), χ b * (-Complex.log (1 - ZMod.stdAddChar b))) +
            ∑ b ∈ Finset.univ.erase (0 : ZMod p),
              χ (-b) * (-Complex.log (1 - ZMod.stdAddChar (-b))) := by
          rw [two_mul, sum_erase_zero_neg fun b ↦ χ b * (-Complex.log (1 - ZMod.stdAddChar b))]
      _ = ∑ b ∈ Finset.univ.erase (0 : ZMod p),
            (χ b * (-Complex.log (1 - ZMod.stdAddChar b)) +
              χ (-b) * (-Complex.log (1 - ZMod.stdAddChar (-b)))) :=
          (Finset.sum_add_distrib).symm
      _ = -2 * ∑ b ∈ Finset.univ.erase (0 : ZMod p), χ b * (logSin p b : ℂ) := by
          rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum]
  have hgauss_ne : gaussSum χ ZMod.stdAddChar ≠ 0 :=
    DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hχ_prim (ZMod.isPrimitive_stdAddChar p)
  have hL_ne : χ⁻¹.LFunction 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχinv_ne
  intro hsum0
  rw [hsum0, mul_zero, hlog_sum_eq, ← mul_assoc] at htwice
  exact mul_ne_zero (mul_ne_zero two_ne_zero hgauss_ne) hL_ne htwice

private lemma eq_zero_of_galois_shift_sum_logSin_eq_zero {p : ℕ} [NeZero p] (hp : p.Prime)
    (f : ZMod p → ℤ) (hf0 : f 0 = 0) (hfeven : ∀ a : ZMod p, f (-a) = f a)
    (hshift : ∀ b : (ZMod p)ˣ,
      ∑ a ∈ Finset.univ.erase (0 : ZMod p), (f ((b⁻¹ : (ZMod p)ˣ) * a) : ℝ) * logSin p a = 0) :
    ∀ a : ZMod p, f a = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let F : ZMod p → ℂ := fun a ↦ (f a : ℂ)
  have hFeven : ∀ a : ZMod p, F (-a) = F a := fun a ↦ by simp [F, hfeven a]
  have hchar_orth_even :
      ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → χ (-1) = 1 →
        ∑ c : (ZMod p)ˣ, χ c * F c = 0 := by
    intro χ hχ1 heven
    have hinv_ne : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ1
    have hinv_even : χ⁻¹ (-1) = 1 := by rw [MulChar.inv_apply_eq_inv', heven, inv_one]
    have hsum_b :
        ∑ b : (ZMod p)ˣ,
          χ⁻¹ b *
            ∑ a ∈ Finset.univ.erase (0 : ZMod p), F ((b⁻¹ : (ZMod p)ˣ) * a) * (logSin p a : ℂ) =
          0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hb_real := congrArg (fun x : ℝ ↦ (x : ℂ)) (hshift b)
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
        Complex.ofReal_zero] at hb_real
      rw [hb_real, mul_zero]
    simp_rw [Finset.mul_sum] at hsum_b
    rw [Finset.sum_comm] at hsum_b
    have hinner :
        ∀ a ∈ Finset.univ.erase (0 : ZMod p),
          (∑ b : (ZMod p)ˣ, χ⁻¹ b * (F ((b⁻¹ : (ZMod p)ˣ) * a) * (logSin p a : ℂ))) =
            (∑ c : (ZMod p)ˣ, χ c * F c) * (χ⁻¹ a * (logSin p a : ℂ)) := by
      intro a ha
      obtain ⟨u, hu⟩ := isUnit_iff_ne_zero.mpr (Finset.mem_erase.mp ha).1
      subst hu
      calc ∑ b : (ZMod p)ˣ, χ⁻¹ b * (F ((b⁻¹ : (ZMod p)ˣ) * (u : ZMod p)) * (logSin p u : ℂ))
          = (∑ b : (ZMod p)ˣ, χ⁻¹ b * F (((b⁻¹ * u : (ZMod p)ˣ) : ZMod p))) * (logSin p u : ℂ) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun b _ ↦ by rw [Units.val_mul]; ring
        _ = (∑ c : (ZMod p)ˣ, χ⁻¹ (u * c⁻¹) * F c) * (logSin p u : ℂ) := by
            congr 1
            refine Finset.sum_bij (fun b _ ↦ b⁻¹ * u) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
            · intro b₁ _ b₂ _ h
              have h' := congrArg (fun x : (ZMod p)ˣ ↦ x * u⁻¹) h
              simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_inj] using h'
            · intro c _
              exact ⟨u * c⁻¹, Finset.mem_univ _, by group⟩
            · intro b _
              congr 2
              exact congrArg Units.val (by group : b = u * (b⁻¹ * u)⁻¹)
        _ = (∑ c : (ZMod p)ˣ, χ c * F c) * (χ⁻¹ u * (logSin p u : ℂ)) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            have hχc : χ⁻¹ ((c⁻¹ : (ZMod p)ˣ) : ZMod p) = χ (c : ZMod p) := by
              have h1 :
                  χ⁻¹ ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * χ⁻¹ (c : ZMod p) = 1 := by
                rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
              have h2 : χ (c : ZMod p) * χ⁻¹ (c : ZMod p) = 1 := by
                rw [MulChar.inv_apply, Ring.inverse_unit, ← map_mul, ← Units.val_mul,
                  mul_inv_cancel, Units.val_one, map_one]
              exact mul_right_cancel₀
                (fun h0 ↦ by rw [h0, mul_zero] at h1; exact zero_ne_one h1)
                (h1.trans h2.symm)
            rw [map_mul, hχc]
            ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, mul_eq_zero] at hsum_b
    exact hsum_b.resolve_right (sum_dirichletChar_mul_logSin_ne_zero hp χ⁻¹ hinv_ne hinv_even)
  have hchar_orth_all :
      ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → ∑ c : (ZMod p)ˣ, χ c * F c = 0 := by
    intro χ hχ1
    rcases χ.even_or_odd with heven | hodd
    · exact hchar_orth_even χ hχ1 heven
    · have hneg_sum :
          ∑ c : (ZMod p)ˣ, χ c * F c = ∑ c : (ZMod p)ˣ, χ (-c) * F (-c) :=
        (Finset.sum_bij (fun c _ ↦ -c) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ neg_injective h)
          (fun c _ ↦ ⟨-c, Finset.mem_univ _, neg_neg c⟩) (fun _ _ ↦ rfl)).symm
      have hneg_term : ∀ c : (ZMod p)ˣ, χ (-c) * F (-c) = -(χ c * F c) := by
        intro c; rw [hFeven, ← neg_one_mul, map_mul, hodd]; ring
      simp_rw [hneg_term, Finset.sum_neg_distrib] at hneg_sum
      linear_combination hneg_sum / 2
  have hconst_unit : ∀ u : (ZMod p)ˣ, (p.totient : ℂ) * F u = ∑ c : (ZMod p)ˣ, F c := by
    intro u
    have horth :
        ∑ c : (ZMod p)ˣ,
          (∑ χ : DirichletCharacter ℂ p, χ (u : ZMod p)⁻¹ * χ c) * F c =
          (p.totient : ℂ) * F u := by
      simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Units.isUnit u) _]
      rw [Finset.sum_eq_single u]
      · simp [mul_comm]
      · intro c _ hcu
        have hne : (u : ZMod p) ≠ (c : ZMod p) := fun h ↦ hcu (Units.ext h.symm)
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ u) hnot
    rw [← horth]
    have hdist :
        (∑ c : (ZMod p)ˣ, (∑ χ : DirichletCharacter ℂ p, χ (u : ZMod p)⁻¹ * χ c) * F c) =
          ∑ χ : DirichletCharacter ℂ p, χ (u : ZMod p)⁻¹ * ∑ c : (ZMod p)ˣ, χ c * F c := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [hdist, Finset.sum_eq_single (1 : DirichletCharacter ℂ p)]
    · rw [← Units.val_inv_eq_inv_val, MulChar.one_apply (Units.isUnit _), one_mul]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [MulChar.one_apply (Units.isUnit c), one_mul]
    · intro χ _ hχ1; rw [hchar_orth_all χ hχ1, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have htot_ne : (p.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hp.pos).ne'
  have hf_const : ∀ u : (ZMod p)ˣ, f u = f 1 := fun u ↦
    Int.cast_injective (mul_left_cancel₀ htot_ne ((hconst_unit u).trans (hconst_unit 1).symm))
  have hsum_all : (f 1 : ℝ) * ∑ a ∈ Finset.univ.erase (0 : ZMod p), logSin p a = 0 := by
    rw [Finset.mul_sum, ← hshift 1]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    obtain ⟨u, hu⟩ := isUnit_iff_ne_zero.mpr (Finset.mem_erase.mp ha).1
    subst hu
    simp [hf_const u]
  rw [sum_logSin_eq_log hp, mul_eq_zero] at hsum_all
  have hlog_ne : Real.log (p : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hp.one_lt : (1 : ℝ) < (p : ℝ))).ne'
  have hf1_zero : f 1 = 0 := Int.cast_eq_zero.mp (hsum_all.resolve_right hlog_ne)
  intro a
  by_cases ha : a = 0
  · subst ha; exact hf0
  · obtain ⟨u, hu⟩ := isUnit_iff_ne_zero.mpr ha
    subst hu
    exact (hf_const u).trans hf1_zero

/-- **Pathak's theorem**: for any odd prime $p$, the real numbers
$\log(2\sin(\pi k / p))$ for $1 \le k \le (p - 1)/2$ are linearly independent over $\mathbb{Q}$. -/
public theorem linearIndependent_rat_log_two_mul_sin {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    LinearIndependent ℚ
      (fun k : Fin ((p - 1) / 2) ↦
        Real.log (2 * Real.sin (Real.pi * ((k : ℕ) + 1 : ℝ) / (p : ℝ)))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  let H : ℕ := (p - 1) / 2
  have hH_pos : 0 < H := by dsimp only [H]; omega
  have h2H : 2 * H + 1 = p := by dsimp only [H]; omega
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let D : ℕ := ∏ k : Fin H, (g k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ ↦ (g k).pos
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let m : Fin H → ℤ := fun k ↦ (g k).num * ((D / (g k).den : ℕ) : ℤ)
  have hm_cast : ∀ k : Fin H, (m k : ℚ) = (D : ℚ) * g k := by
    intro k
    have hdvd : (g k).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    have hden_ne : ((g k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g k).den_nz
    have hdiv : ((D / (g k).den : ℕ) : ℚ) = (D : ℚ) / ((g k).den : ℚ) := Nat.cast_div hdvd hden_ne
    dsimp only [m]
    rw [Int.cast_mul, Int.cast_natCast, hdiv, ← mul_div_assoc, mul_comm ((g k).num : ℚ),
      mul_div_assoc, Rat.num_div_den]
  have hm_rel :
      ∑ k : Fin H,
        (m k : ℝ) * Real.log (2 * Real.sin (Real.pi * ((k : ℕ) + 1 : ℝ) / (p : ℝ))) = 0 := by
    have hmul := congrArg (fun x : ℝ ↦ (D : ℝ) * x) hg
    simp only [mul_zero, Finset.mul_sum] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_real : (m k : ℝ) = (D : ℝ) * (g k : ℝ) := by exact_mod_cast hm_cast k
    rw [hk_real, Rat.smul_def]; ring
  let f : ZMod p → ℤ := fun a ↦
    if a = 0 then 0
    else if a.val ≤ H then m ⟨(a.val - 1) % H, Nat.mod_lt _ hH_pos⟩
    else m ⟨(p - 1 - a.val) % H, Nat.mod_lt _ hH_pos⟩
  have hf0 : f 0 = 0 := by simp [f]
  have hfeven : ∀ a : ZMod p, f (-a) = f a := by
    intro a
    by_cases ha : a = 0
    · subst ha; simp
    · have hna : -a ≠ 0 := neg_ne_zero.mpr ha
      have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha)
      have ha_lt : a.val < p := a.val_lt
      have hneg_val : (-a).val = p - a.val := by
        rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ absurd h ha]
      dsimp only [f]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hna,
        ite_eq_right_iff.mpr fun h ↦ absurd h ha]
      split_ifs with h1 h2 h3
      · exfalso; omega
      · congr 1; ext; dsimp only; congr 1; omega
      · congr 1; ext; dsimp only; congr 1; omega
      · exfalso; omega
  have hf_rel : ∑ a ∈ Finset.univ.erase (0 : ZMod p), (f a : ℝ) * logSin p a = 0 := by
    let posPart : Finset (ZMod p) := (Finset.univ.erase (0 : ZMod p)).filter fun a ↦ a.val ≤ H
    let negPart : Finset (ZMod p) := (Finset.univ.erase (0 : ZMod p)).filter fun a ↦ ¬ a.val ≤ H
    have hsplit :
        (∑ a ∈ Finset.univ.erase (0 : ZMod p), (f a : ℝ) * logSin p a) =
          (∑ a ∈ posPart, (f a : ℝ) * logSin p a) + ∑ a ∈ negPart, (f a : ℝ) * logSin p a :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hpos_eq :
        (∑ a ∈ posPart, (f a : ℝ) * logSin p a) =
          ∑ k : Fin H,
            (m k : ℝ) * Real.log (2 * Real.sin (Real.pi * ((k : ℕ) + 1 : ℝ) / (p : ℝ))) := by
      refine Finset.sum_bij
        (fun a ha ↦
          ⟨a.val - 1, by
            rw [Finset.mem_filter, Finset.mem_erase] at ha
            have ha0 : 0 < a.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha.1.1)
            omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro a₁ ha₁ a₂ ha₂ h
        rw [Finset.mem_filter, Finset.mem_erase] at ha₁ ha₂
        have h1 : 0 < a₁.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero a₁).mpr ha₁.1.1)
        have h2 : 0 < a₂.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero a₂).mpr ha₂.1.1)
        have hv : a₁.val = a₂.val := by
          have := congrArg Fin.val h; dsimp only at this; omega
        exact ZMod.val_injective p hv
      · intro k _
        let a : ZMod p := (((k : ℕ) + 1 : ℕ) : ZMod p)
        have ha_val : a.val = (k : ℕ) + 1 := ZMod.val_natCast_of_lt (by omega)
        have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, ZMod.val_zero] at ha_val; omega
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ _⟩,
          by omega⟩, ?_⟩
        ext; dsimp only; omega
      · intro a ha
        rw [Finset.mem_filter, Finset.mem_erase] at ha
        have ha0 : 0 < a.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr ha.1.1)
        dsimp only [f]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha.1.1,
          ite_eq_left_iff.mpr fun h ↦ absurd ha.2 h, logSin_of_ne_zero ha.1.1]
        have hmod_idx :
            (⟨(a.val - 1) % H, Nat.mod_lt _ hH_pos⟩ : Fin H) = ⟨a.val - 1, by omega⟩ := by
          ext; exact Nat.mod_eq_of_lt (by omega)
        rw [hmod_idx]
        congr 2
        have hsub : (((a.val - 1 : ℕ) : ℝ) + 1) = (a.val : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ a.val)]; push_cast; ring
        rw [hsub]
    have hneg_eq :
        (∑ a ∈ negPart, (f a : ℝ) * logSin p a) = ∑ a ∈ posPart, (f a : ℝ) * logSin p a := by
      refine Finset.sum_bij (fun a _ ↦ -a) ?_ (fun _ _ _ _ h ↦ neg_injective h) ?_
        (fun a _ ↦ by rw [hfeven, logSin_neg])
      · intro a ha
        rw [Finset.mem_filter, Finset.mem_erase] at ha ⊢
        have hneg_val : (-a).val = p - a.val := by
          rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ absurd h ha.1.1]
        have halt := a.val_lt
        exact ⟨⟨neg_ne_zero.mpr ha.1.1, Finset.mem_univ _⟩, by omega⟩
      · intro b hb
        rw [Finset.mem_filter, Finset.mem_erase] at hb
        have hb0 : 0 < b.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero b).mpr hb.1.1)
        have hneg_val : (-b).val = p - b.val := by
          rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ absurd h hb.1.1]
        refine ⟨-b, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨neg_ne_zero.mpr hb.1.1, Finset.mem_univ _⟩, by omega⟩, neg_neg b⟩
    rw [hsplit, hneg_eq, hpos_eq, hm_rel, add_zero]
  have hf_zero :=
    eq_zero_of_galois_shift_sum_logSin_eq_zero hp f hf0 hfeven
      (galois_shift_sum_logSin_eq_zero hp f hfeven hf_rel)
  intro k
  let a : ZMod p := (((k : ℕ) + 1 : ℕ) : ZMod p)
  have ha_val : a.val = (k : ℕ) + 1 := ZMod.val_natCast_of_lt (by omega)
  have ha_ne : a ≠ 0 := fun h0 ↦ by rw [h0, ZMod.val_zero] at ha_val; omega
  have hfa : f a = m k := by
    dsimp only [f]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha_ne,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega : a.val ≤ H) h]
    congr 1; ext; dsimp only; rw [ha_val, Nat.add_sub_cancel]; exact Nat.mod_eq_of_lt k.2
  have hmk0 : m k = 0 := by rw [← hfa]; exact hf_zero a
  have hcast0 : (D : ℚ) * g k = 0 := by rw [← hm_cast k, hmk0, Int.cast_zero]
  exact (mul_eq_zero.mp hcast0).resolve_left hD_ne

end Real

end
