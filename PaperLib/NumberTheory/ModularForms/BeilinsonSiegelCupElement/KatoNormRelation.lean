/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.CongruenceCosets
public import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.CongruenceMilnorNorm

import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.CongruenceDvdTransversals
import PaperLib.NumberTheory.ModularForms.BeilinsonSiegelCupElement.SmoothedSiegelDistribution

/-!
# Kato Norm Relations for Modular Steinberg Cup Elements

This module proves Kato's norm relations in `K₂(ℂ(X(M, N)))` along congruence modular curve covers
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.NumberTheory.ModularForms.katoNorm_right_of_dvd`,
  `PaperLib.NumberTheory.ModularForms.katoNorm_left_of_dvd`: divisibility norm relations for
  `l ∣ N` (`l ∣ M`) with Euler-sign control and even-sign corollaries.
* `PaperLib.NumberTheory.ModularForms.katoNorm_right_coprime`,
  `PaperLib.NumberTheory.ModularForms.katoNorm_right_coprime_eq_zero`: Kato's `1 - ⟨l⟩⁻¹` norm
  relation for primes `l ∤ M * N`, vanishing when `l ≡ ±1 (mod N)`.
* `PaperLib.NumberTheory.ModularForms.katoNorm_step1_coprime`,
  `PaperLib.NumberTheory.ModularForms.katoNorm_step2_coprime_GammaUpper0`,
  `subgroupFunctionFieldNorm_gammaMNInfUpper0ScaleComap_apply_ofQuotient` in
  `PaperLib.NumberTheory.ModularForms`: two-step norm factorization
  `X(l M, N) → X(Γ(M, N) ∩ Γ⁰(l)) → X(M, N)` and `(l + 1)`-term Hecke formula.

## References

* [K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*][kato2004]
  (2004), Astérisque 295, Ch. I, Sec. 1.
* [D. S. Kubert and S. Lang, *Modular Units*][kubert-lang1981] (1981), Grundlehren math. Wiss.
  244, Springer-Verlag.
* [A. J. Scholl, *An introduction to Kato's Euler systems*][scholl1998] (1998), LMS Lecture
  Note Ser. 254, Cambridge Univ. Press, 379--460.
-/

open Complex Filter Function Matrix MulAction OnePoint Set Topology
open UpperHalfPlane hiding I
open TauCeti TauCeti.RiemannSurface _root_.Subgroup.CompactifiedQuotient
open _root_.CongruenceSubgroup hiding Gamma
open PaperLib.CongruenceSubgroup PaperLib.MilnorK
open scoped MatrixGroups ModularForm Real Manifold Pointwise

namespace PaperLib.NumberTheory.ModularForms

public section

/-- Non-divisibility by `N` persists upon multiplying the modulus by `l`. -/
theorem not_dvd_mul_left_of_not_dvd {l N : ℕ} {a : ℤ} (ha : ¬ (N : ℤ) ∣ a) :
    ¬ ((l * N : ℕ) : ℤ) ∣ a := by
  intro ⟨t, ht⟩
  apply ha
  refine ⟨t * l, ?_⟩
  push_cast at ht
  linear_combination ht

/-- Congruences `(l : ℤ) * b ≡ a [ZMOD N]` preserve non-divisibility by `N`. -/
theorem not_dvd_of_zmod_mul {l N : ℕ} {a b : ℤ}
    (hm : (l : ℤ) * b ≡ a [ZMOD N]) (ha : ¬ (N : ℤ) ∣ a) : ¬ (N : ℤ) ∣ b := by
  intro ⟨t, ht⟩
  apply ha
  obtain ⟨s, hs⟩ := Int.modEq_iff_dvd.mp hm
  refine ⟨s + (l : ℤ) * t, ?_⟩
  linear_combination hs + (l : ℤ) * ht

/-- Scaled congruence version of `not_dvd_of_zmod_mul` for `d * b`. -/
theorem not_dvd_mul_of_zmod_mul {l N : ℕ} (d : ℤ) {a b : ℤ}
    (hm : (l : ℤ) * b ≡ a [ZMOD N]) (hda : ¬ (N : ℤ) ∣ d * a) : ¬ (N : ℤ) ∣ d * b :=
  not_dvd_of_zmod_mul (l := l) (by simpa only [mul_left_comm] using hm.mul_left d) hda

/-- Containment `Γ(M * N) ≤ Γ(M, N)` for the product level `M * N`. -/
theorem gamma_mul_le_gammaMN (M N : ℕ) :
    _root_.CongruenceSubgroup.Gamma (M * N) ≤ GammaMN M N :=
  (Gamma_le_Gamma_of_dvd (Nat.lcm_dvd (dvd_mul_right M N) (dvd_mul_left N M))).trans
    (Gamma_lcm_le_GammaMN M N)

/-- Subgroup inclusion `Γ(l * M, N) ≤ Γ(M, N) ∩ Γ⁰(l)`. -/
theorem gammaMN_mul_le_inf_GammaUpper0_SL (M N l : ℕ) :
    GammaMN (l * M) N ≤ GammaMN M N ⊓ GammaUpper0 l :=
  le_inf (GammaMN_le_GammaMN_of_dvd (dvd_mul_left M l) (dvd_refl N))
    ((GammaMN_le_GammaUpper1 (l * M) N).trans
      ((GammaUpper1_le_GammaUpper1_of_dvd (dvd_mul_right l M)).trans
        (GammaUpper1_le_GammaUpper0 l)))

/-- The congruence function-field norm of a nonzero element is nonzero. -/
theorem subgroupFunctionFieldNorm_ne_zero {Δ H : Subgroup SL(2, ℤ)}
    [Δ.FiniteIndex] [H.FiniteIndex] (K : ℕ) [NeZero K]
    (hK : _root_.CongruenceSubgroup.Gamma K ≤ Δ) (hΔH : Δ ≤ H)
    {x : MeromorphicFunction (Δ.map sl2zToPSL2R).CompactifiedQuotient} (hx : x ≠ 0) :
    subgroupFunctionFieldNorm hΔH x ≠ 0 := by
  let _instAlg := (_root_.Subgroup.compactifiedQuotientComap
    (_root_.Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toRingHom.toAlgebra
  have _instFin := finiteDimensional_meromorphicFunction_of_le hK hΔH
  rw [subgroupFunctionFieldNorm_def]
  exact Algebra.norm_ne_zero_iff.mpr hx

end

section Helpers

private lemma even_sign_exp_of_odd_or_four_dvd {c : ℤ} {l : ℕ}
    (h : Odd l ∨ (4 : ℤ) ∣ c * (c - 1)) :
    Even (c * (c - 1) * ((l : ℤ) - 1) / 2) := by
  have h4 : (4 : ℤ) ∣ c * (c - 1) * ((l : ℤ) - 1) := by
    rcases h with ⟨m, hm⟩ | hc4
    · obtain ⟨k, hk⟩ := Int.even_mul_pred_self c
      have hmZ : (l : ℤ) - 1 = 2 * m := by omega
      rw [hmZ, hk]
      exact ⟨k * m, by ring⟩
    · exact dvd_mul_of_dvd_left hc4 _
  obtain ⟨t, ht⟩ := h4
  have hdiv : c * (c - 1) * ((l : ℤ) - 1) / 2 = 2 * t := by
    have h2 : 2 * (2 * t) = c * (c - 1) * ((l : ℤ) - 1) := by rw [ht]; ring
    have hq := congrArg (· / 2) h2
    rw [Int.mul_ediv_cancel_left _ (by norm_num)] at hq
    exact hq.symm
  rw [hdiv]
  exact ⟨t, by ring⟩

private lemma constUnits_zpow_even_eq_one {z : ℤ} (hz : Even z) :
    ((-1 : ℂˣ) ^ z) = 1 :=
  Units.ext (by simp [hz.neg_one_zpow])

private lemma constUnits_apply {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ⊤ X] [ConnectedSpace X] (z : ℂˣ) (x : X) :
    ((Units.map (algebraMap ℂ (MeromorphicFunction X)).toMonoidHom z :
        (MeromorphicFunction X)ˣ) : MeromorphicFunction X) x = ((z : ℂ) : OnePoint ℂ) := by
  rw [Units.coe_map]
  exact congrFun (MeromorphicFunction.coe_algebraMap (X := X) (z : ℂ)) x

private lemma inv_unit_apply_of_eq_coe {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ⊤ X] [ConnectedSpace X] (u : (MeromorphicFunction X)ˣ)
    {x : X} {z : ℂ} (hz0 : z ≠ 0) (hu : (u : MeromorphicFunction X) x = (z : OnePoint ℂ)) :
    ((u⁻¹ : (MeromorphicFunction X)ˣ) : MeromorphicFunction X) x = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  have h0 : (u : MeromorphicFunction X) x ≠ ((0 : ℂ) : OnePoint ℂ) := by
    rw [hu]; exact fun h ↦ hz0 (OnePoint.coe_injective h)
  have hinf : (u : MeromorphicFunction X) x ≠ ∞ := by
    rw [hu]; exact OnePoint.coe_ne_infty z
  rw [Units.val_inv_eq_inv_val, MeromorphicFunction.inv_apply hinf h0,
    MeromorphicFunction.finitePart_of_eq_coe hu]

private lemma isUnit_intCast_zmod {l : ℕ} {a : ℤ} (ha : Nat.Coprime a.natAbs l) :
    IsUnit ((a : ℤ) : ZMod l) := by
  have hcop : IsCoprime a (l : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using ha)
  obtain ⟨x, y, hxy⟩ := hcop
  refine isUnit_iff_exists_inv.mpr ⟨((x : ℤ) : ZMod l), ?_⟩
  have hcast := congrArg (Int.cast : ℤ → ZMod l) hxy
  push_cast at hcast
  simpa [ZMod.natCast_self, mul_zero, add_zero, mul_comm] using hcast

private def finEquivZMod (l : ℕ) [NeZero l] : Fin l ≃ ZMod l where
  toFun k := k.1
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv k := Fin.ext (ZMod.val_natCast_of_lt k.2)
  right_inv z := ZMod.natCast_zmod_val z

private def zmodMulUnitEquiv {l : ℕ} (u : (ZMod l)ˣ) : ZMod l ≃ ZMod l where
  toFun z := (u : ZMod l) * z
  invFun z := ((u⁻¹ : (ZMod l)ˣ) : ZMod l) * z
  left_inv z := by simp [← mul_assoc]
  right_inv z := by simp [← mul_assoc]

private lemma dvd_sub_val_of_intCast_zmod_eq {l : ℕ} [NeZero l] {m : ℤ} {z : ZMod l}
    (hm : (m : ZMod l) = z) : (l : ℤ) ∣ m - z.val := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hm,
    ZMod.natCast_zmod_val, sub_self]

private lemma prod_finEquivZMod_eq_range {l : ℕ} [NeZero l] (f : ℕ → ℂ) :
    (∏ z : ZMod l, f z.val) = ∏ k ∈ Finset.range l, f k := by
  rw [← Fintype.prod_equiv (finEquivZMod l) (fun k : Fin l ↦ f k.1) (fun z : ZMod l ↦ f z.val)
    (fun k ↦ by simp [finEquivZMod, ZMod.val_natCast_of_lt k.2])]
  exact Fin.prod_univ_eq_prod_range f l

private lemma meromorphic_unit_eq_finitePart {H : Subgroup SL(2, ℤ)}
    (u : (MeromorphicFunction (H.map sl2zToPSL2R).CompactifiedQuotient)ˣ)
    (hfin : ∀ τ : ℍ, u.val (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (τ : ℍ) :
    (u.val.finitePart (ofQuotient (Quotient.mk _ τ)) : OnePoint ℂ) =
      u.val (ofQuotient (Quotient.mk _ τ)) :=
  MeromorphicFunction.coe_finitePart (hfin τ)

private lemma not_intCast_smul_of_vecMul_add {c : ℤ} {r₀ r₁ : Fin 2 → ℝ}
    (hcr : ∀ s : Fin 2 → ℤ, c • r₀ ≠ fun i ↦ (s i : ℝ)) {γ : SL(2, ℤ)} {t : Fin 2 → ℤ}
    (hvec : r₀ ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
      r₁ + fun i ↦ (t i : ℝ)) (s : Fin 2 → ℤ) :
    c • r₁ ≠ fun i ↦ (s i : ℝ) := by
  intro hs
  have hmul : ((c • r₀) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) ᵥ*
      ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) = c • r₀ := by
    rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.vecMul_one]
  have hcr_vec : (c • r₀) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
      fun i ↦ ((s i + c * t i : ℤ) : ℝ) := by
    have h1 : (c • r₀) ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
        c • (r₀ ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) := by
      ext i; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, zsmul_eq_mul]; ring
    rw [h1, hvec]; ext i
    have hsi : (c : ℝ) * r₁ i = (s i : ℝ) := by
      simpa [Pi.smul_apply, zsmul_eq_mul] using congrFun hs i
    simp only [Pi.smul_apply, Pi.add_apply, zsmul_eq_mul, mul_add, hsi, Int.cast_add, Int.cast_mul]
  refine hcr ((fun i ↦ s i + c * t i) ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) ?_
  rw [← hmul, hcr_vec]; ext i; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma not_intCast_smul_left {M : ℕ} [NeZero M] {c a₀ : ℤ}
    (hca : ¬ (M : ℤ) ∣ c * a₀) (s : Fin 2 → ℤ) :
    c • ![(a₀ : ℝ) / M, 0] ≠ fun i ↦ (s i : ℝ) := by
  intro hs
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h0' : ((c * a₀ : ℤ) : ℝ) / M = (s 0 : ℝ) := by
    simpa [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc] using congrFun hs 0
  exact hca ⟨s 0, by
    exact_mod_cast (by simpa [div_eq_iff hM0] using h0' :
      ((c * a₀ : ℤ) : ℝ) = (s 0 : ℝ) * M) |>.trans (mul_comm _ _)⟩

private lemma not_intCast_smul_right {N : ℕ} [NeZero N] {c a₁ : ℤ}
    (hca : ¬ (N : ℤ) ∣ c * a₁) (s : Fin 2 → ℤ) :
    c • ![0, (a₁ : ℝ) / N] ≠ fun i ↦ (s i : ℝ) := by
  intro hs
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h1' : ((c * a₁ : ℤ) : ℝ) / N = (s 1 : ℝ) := by
    simpa [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc] using congrFun hs 1
  exact hca ⟨s 1, by
    exact_mod_cast (by simpa [div_eq_iff hN0] using h1' :
      ((c * a₁ : ℤ) : ℝ) = (s 1 : ℝ) * N) |>.trans (mul_comm _ _)⟩

private lemma left_nonint {M : ℕ} [NeZero M] {c : ℤ} (a₀ : ℤ) (ha : ¬ (M : ℤ) ∣ a₀)
    (hca : ¬ (M : ℤ) ∣ c * a₀) :
    (∀ s : Fin 2 → ℤ, ![(a₀ : ℝ) / M, 0] ≠ fun i ↦ (s i : ℝ)) ∧
      (∀ s : Fin 2 → ℤ, c • ![(a₀ : ℝ) / M, 0] ≠ fun i ↦ (s i : ℝ)) :=
  ⟨fun s hs ↦ by
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    exact ha ⟨s 0, by
      exact_mod_cast (by simpa [div_eq_iff hM0] using congrFun hs 0 :
        (a₀ : ℝ) = (s 0 : ℝ) * M) |>.trans (mul_comm _ _)⟩,
    not_intCast_smul_left hca⟩

private lemma right_nonint {N : ℕ} [NeZero N] {c : ℤ} (a₁ : ℤ) (ha : ¬ (N : ℤ) ∣ a₁)
    (hca : ¬ (N : ℤ) ∣ c * a₁) :
    (∀ s : Fin 2 → ℤ, ![0, (a₁ : ℝ) / N] ≠ fun i ↦ (s i : ℝ)) ∧
      (∀ s : Fin 2 → ℤ, c • ![0, (a₁ : ℝ) / N] ≠ fun i ↦ (s i : ℝ)) :=
  ⟨fun s hs ↦ by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    exact ha ⟨s 1, by
      exact_mod_cast (by simpa [div_eq_iff hN0] using congrFun hs 1 :
        (a₁ : ℝ) = (s 1 : ℝ) * N) |>.trans (mul_comm _ _)⟩,
    not_intCast_smul_right hca⟩

private lemma smoothedSiegel_right_entry_shift {d : ℤ} (hd6 : IsCoprime d 6)
    {N l : ℕ} [NeZero N] [NeZero l] {a₁ : ℤ} (hda₁ : ¬ (N : ℤ) ∣ d * a₁)
    {γ : SL(2, ℤ)} (τ : ℍ) {m₀ m₁ : ℤ}
    (h10 : ((l * N : ℕ) : ℤ) ∣ γ 1 0 - m₀ * N)
    (h11 : ((l * N : ℕ) : ℤ) ∣ γ 1 1 - (1 + m₁ * N))
    {z₀ z₁ : ℕ} (hq₀ : (l : ℤ) ∣ a₁ * m₀ - z₀) (hq₁ : (l : ℤ) ∣ a₁ * m₁ - z₁) :
    smoothedSiegelFunction d ![0, (a₁ : ℝ) / ((l * N : ℕ) : ℝ)] (γ • τ : ℍ) =
      smoothedSiegelFunction d ![(z₀ : ℝ) / l, ((a₁ : ℝ) / N + (z₁ : ℝ)) / l] τ := by
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcr : ∀ s : Fin 2 → ℤ, d • ![0, (a₁ : ℝ) / ((l * N : ℕ) : ℝ)] ≠ fun i ↦ (s i : ℝ) :=
    not_intCast_smul_right (not_dvd_mul_left_of_not_dvd hda₁)
  obtain ⟨t₀, ht₀⟩ := h10
  obtain ⟨t₁, ht₁⟩ := h11
  obtain ⟨q₀, hq₀'⟩ := hq₀
  obtain ⟨q₁, hq₁'⟩ := hq₁
  have hsmul := smoothedSiegelFunction_smul hd6 ![0, (a₁ : ℝ) / ((l * N : ℕ) : ℝ)] hcr γ τ
  have hvec : ![0, (a₁ : ℝ) / ((l * N : ℕ) : ℝ)] ᵥ*
        ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) =
      ![(z₀ : ℝ) / l, ((a₁ : ℝ) / N + (z₁ : ℝ)) / l] +
        fun i ↦ ((![q₀ + a₁ * t₀, q₁ + a₁ * t₁] i : ℤ) : ℝ) := by
    have hγ10 : (γ 1 0 : ℝ) = (m₀ : ℝ) * N + (l : ℝ) * N * t₀ := by
      exact_mod_cast (by push_cast at ht₀; linear_combination ht₀ :
        γ 1 0 = m₀ * (N : ℤ) + (l : ℤ) * N * t₀)
    have hγ11 : (γ 1 1 : ℝ) = 1 + (m₁ : ℝ) * N + (l : ℝ) * N * t₁ := by
      exact_mod_cast (by push_cast at ht₁; linear_combination ht₁ :
        γ 1 1 = 1 + m₁ * (N : ℤ) + (l : ℤ) * N * t₁)
    have hq₀R : (a₁ : ℝ) * m₀ - z₀ = l * q₀ := by exact_mod_cast hq₀'
    have hq₁R : (a₁ : ℝ) * m₁ - z₁ = l * q₁ := by exact_mod_cast hq₁'
    ext i; fin_cases i
    · simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Int.coe_castRingHom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, zero_mul, zero_add, Nat.cast_mul, Int.cast_add, Int.cast_mul]
      rw [hγ10]; field_simp [hlR, hNR]; linear_combination hq₀R
    · simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Int.coe_castRingHom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.mk_one, zero_mul, zero_add, Nat.cast_mul, Int.cast_add, Int.cast_mul]
      rw [hγ11]; field_simp [hlR, hNR]; linear_combination (N : ℝ) * hq₁R
  rw [hsmul, hvec, smoothedSiegelFunction_add_intCast _ _ _
    (not_intCast_smul_of_vecMul_add hcr hvec) τ.im_pos]

private lemma smoothedSiegel_left_entry_shift {c : ℤ} (hc6 : IsCoprime c 6)
    {M l : ℕ} [NeZero M] [NeZero l] {a₀ : ℤ} (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    {γ : SL(2, ℤ)} (τ : ℍ) {m₀ m₁ : ℤ}
    (h00 : ((l * M : ℕ) : ℤ) ∣ γ 0 0 - (1 + m₀ * M))
    (h01 : ((l * M : ℕ) : ℤ) ∣ γ 0 1 - m₁ * M)
    {z₀ z₁ : ℕ} (hq₀ : (l : ℤ) ∣ a₀ * m₀ - z₀) (hq₁ : (l : ℤ) ∣ a₀ * m₁ - z₁) :
    smoothedSiegelFunction c ![(a₀ : ℝ) / ((l * M : ℕ) : ℝ), 0] (γ • τ : ℍ) =
      smoothedSiegelFunction c ![((a₀ : ℝ) / M + (z₀ : ℝ)) / l, (z₁ : ℝ) / l] τ := by
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hcr : ∀ s : Fin 2 → ℤ, c • ![(a₀ : ℝ) / ((l * M : ℕ) : ℝ), 0] ≠ fun i ↦ (s i : ℝ) :=
    not_intCast_smul_left (not_dvd_mul_left_of_not_dvd hca₀)
  obtain ⟨t₀, ht₀⟩ := h00
  obtain ⟨t₁, ht₁⟩ := h01
  obtain ⟨q₀, hq₀'⟩ := hq₀
  obtain ⟨q₁, hq₁'⟩ := hq₁
  have hsmul := smoothedSiegelFunction_smul hc6 ![(a₀ : ℝ) / ((l * M : ℕ) : ℝ), 0] hcr γ τ
  have hvec : ![(a₀ : ℝ) / ((l * M : ℕ) : ℝ), 0] ᵥ*
        ((γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) =
      ![((a₀ : ℝ) / M + (z₀ : ℝ)) / l, (z₁ : ℝ) / l] +
        fun i ↦ ((![q₀ + a₀ * t₀, q₁ + a₀ * t₁] i : ℤ) : ℝ) := by
    have hγ00 : (γ 0 0 : ℝ) = 1 + (m₀ : ℝ) * M + (l : ℝ) * M * t₀ := by
      exact_mod_cast (by push_cast at ht₀; linear_combination ht₀ :
        γ 0 0 = 1 + m₀ * (M : ℤ) + (l : ℤ) * M * t₀)
    have hγ01 : (γ 0 1 : ℝ) = (m₁ : ℝ) * M + (l : ℝ) * M * t₁ := by
      exact_mod_cast (by push_cast at ht₁; linear_combination ht₁ :
        γ 0 1 = m₁ * (M : ℤ) + (l : ℤ) * M * t₁)
    have hq₀R : (a₀ : ℝ) * m₀ - z₀ = l * q₀ := by exact_mod_cast hq₀'
    have hq₁R : (a₀ : ℝ) * m₁ - z₁ = l * q₁ := by exact_mod_cast hq₁'
    ext i; fin_cases i
    · simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Int.coe_castRingHom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.zero_eta, zero_mul, add_zero, Nat.cast_mul, Int.cast_add, Int.cast_mul]
      rw [hγ00]; field_simp [hlR, hMR]; linear_combination (M : ℝ) * hq₀R
    · simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
        Int.coe_castRingHom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.mk_one, zero_mul, add_zero, Nat.cast_mul, Int.cast_add, Int.cast_mul]
      rw [hγ01]; field_simp [hlR, hMR]; linear_combination hq₁R
  rw [hsmul, hvec, smoothedSiegelFunction_add_intCast _ _ _
    (not_intCast_smul_of_vecMul_add hcr hvec) τ.im_pos]

private lemma shifted_div_eq_add_int_of_zmod_mul {l M : ℕ} [NeZero l] [NeZero M]
    (hlM : Nat.Coprime l M) {a b : ℤ} (hb : (l : ℤ) * b ≡ a [ZMOD M])
    {z : ZMod l} (hz : (M : ZMod l) * z = -((a : ℤ) : ZMod l)) :
    ∃ s : ℤ, ((a : ℝ) / M + (z.val : ℝ)) / l = (b : ℝ) / M + s := by
  have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hMunit : IsUnit (M : ZMod l) := (ZMod.isUnit_iff_coprime M l).mpr hlM.symm
  let y₀ : ZMod l := -(hMunit.unit⁻¹ : (ZMod l)ˣ)
  have hy₀_dvd : (l : ℤ) ∣ 1 + (y₀.val : ℤ) * M := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [ZMod.natCast_zmod_val]; simp [y₀]
  obtain ⟨m, hm⟩ := hy₀_dvd
  have hzq : (l : ℤ) ∣ a * (y₀.val : ℤ) - z.val := by
    refine dvd_sub_val_of_intCast_zmod_eq ?_
    apply hMunit.mul_left_cancel; push_cast; rw [ZMod.natCast_zmod_val, hz]
    have hy0M : (M : ZMod l) * y₀ = -1 := by dsimp [y₀]; rw [mul_neg, IsUnit.mul_val_inv]
    calc (M : ZMod l) * (((a : ℤ) : ZMod l) * y₀)
        = ((a : ℤ) : ZMod l) * ((M : ZMod l) * y₀) := by ring
      _ = ((a : ℤ) : ZMod l) * (-1) := by rw [hy0M]
      _ = -((a : ℤ) : ZMod l) := by ring
  obtain ⟨q, hq⟩ := hzq
  have hlm_mod : (M : ℤ) ∣ (l : ℤ) * (a * m - b) := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hb
    exact ⟨t + a * y₀.val, by linear_combination ht + a * hm.symm⟩
  have hlM_cop : IsCoprime (M : ℤ) (l : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hlM.symm)
  obtain ⟨r, hr⟩ := hlM_cop.dvd_of_dvd_mul_left hlm_mod
  refine ⟨r - q, ?_⟩
  have hmR : (1 : ℝ) + y₀.val * M = l * m := by exact_mod_cast hm
  have hqR : (a : ℝ) * y₀.val - z.val = l * q := by exact_mod_cast hq
  have hrR : (a : ℝ) * m - b = M * r := by exact_mod_cast hr
  push_cast; field_simp [hlR, hMR]
  linear_combination -(M : ℝ) * hqR + (a : ℝ) * hmR + (l : ℝ) * hrR

end Helpers

public noncomputable section

/-! ### Divisibility Kato Norm Relations (`l ∣ N` and `l ∣ M`) -/

/-- **Vertical divisibility Kato norm relation on `X(M, l * N) → X(M, N)`**:
when `l ∣ N`, `Nat.gcd M (l * N) ∣ N`, `-1 ∉ Γ(M, N)`, and `l` is coprime to both `d` and `a₁`,
the Milnor `K₂` norm of `katoSiegelCup M (l * N) a₀ a₁` equals
`katoSiegelCup M N a₀ a₁ + { {}_c g_{(a₀/M, 0)}, (-1)^{d(d-1)(l-1)/2} }`. -/
theorem katoNorm_right_of_dvd {M N l : ℕ} [NeZero M] [NeZero N] [NeZero l]
    (hlN : l ∣ N) (hgcd : Nat.gcd M (l * N) ∣ N)
    (hneg : (-1 : SL(2, ℤ)) ∉ GammaMN M N)
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (hdl : Nat.Coprime d.natAbs l)
    (a₀ a₁ : ℤ) (ha₁l : Nat.Coprime a₁.natAbs l)
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hda₁ : ¬ (N : ℤ) ∣ d * a₁) :
    meromorphicComapMilnorNorm (M * (l * N))
        (gamma_mul_le_gammaMN M (l * N))
        (GammaMN_le_GammaMN_of_dvd (dvd_refl M) (dvd_mul_left N l))
        (katoSiegelCup M (l * N) hc6 hd6 a₀ a₁ ha₀ hca₀
          (not_dvd_mul_left_of_not_dvd ha₁) (not_dvd_mul_left_of_not_dvd hda₁)) =
      katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ +
        MilnorKTheory.symbol₂ (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀)
          (Units.map (algebraMap ℂ (MeromorphicFunction
            ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom
            ((-1 : ℂˣ) ^ (d * (d - 1) * ((l : ℤ) - 1) / 2))) := by
  have hK := gamma_mul_le_gammaMN M (l * N)
  have hΔH := GammaMN_le_GammaMN_of_dvd (dvd_refl M) (dvd_mul_left N l)
  have hleft :
      gammaMNUnitLeft M (l * N) hc6 a₀ ha₀ hca₀ =
        Units.map (Subgroup.compactifiedQuotientComap
          (Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toMonoidHom
          (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀) := by
    have h := (gammaMNUnitLeft_comap (dvd_mul_left N l) hc6 a₀ ha₀ hca₀).symm
    rwa [gammaMNComap_def] at h
  let uR' := gammaMNUnitRight M (l * N) hd6 a₁
    (not_dvd_mul_left_of_not_dvd ha₁) (not_dvd_mul_left_of_not_dvd hda₁)
  let sgn : (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ :=
    Units.map (algebraMap ℂ _).toMonoidHom ((-1 : ℂˣ) ^ (d * (d - 1) * ((l : ℤ) - 1) / 2))
  let v := sgn * gammaMNUnitRight M N hd6 a₁ ha₁ hda₁
  have hlpos : 0 < l := NeZero.pos l
  let ua : (ZMod l)ˣ := (isUnit_intCast_zmod ha₁l).unit
  let e : (Fin l × Fin l) ≃ (ZMod l × ZMod l) :=
    ((finEquivZMod l).prodCongr (finEquivZMod l)).trans
      ((zmodMulUnitEquiv ua).prodCongr (zmodMulUnitEquiv ua))
  have hnorm_unit :
      Units.mk0 (subgroupFunctionFieldNorm hΔH uR'.val)
          (subgroupFunctionFieldNorm_ne_zero (M * (l * N)) hK hΔH uR'.ne_zero) = v := by
    refine subgroupFunctionFieldNorm_eq_of_forall_ofQuotient (M * (l * N)) hK hΔH
      (gammaMNRightDvdTransversal M N l hlN hgcd)
      (gammaMNRightDvdTransversal_mem M N l hlN hgcd)
      (gammaMNRightDvdTransversal_bijective M N l hlN hgcd hneg) uR' v
      (fun τ p ↦ (gammaMNUnitRight_ne_zero_ne_infty M (l * N) hd6 a₁ _ _ _).2)
      (fun τ ↦ ?_)
    have hval_p (p : Fin l × Fin l) :
        uR'.val.finitePart (ofQuotient (Quotient.mk _
          (gammaMNRightDvdTransversal M N l hlN hgcd p • τ))) =
          smoothedSiegelFunction d
            ![((e p).1.val : ℝ) / l, ((a₁ : ℝ) / N + ((e p).2.val : ℝ)) / l] τ := by
      apply OnePoint.coe_injective
      rw [meromorphic_unit_eq_finitePart uR'
        (fun τ' ↦ (gammaMNUnitRight_ne_zero_ne_infty M (l * N) hd6 a₁ _ _ τ').2),
        coe_gammaMNUnitRight]
      congr 1
      refine smoothedSiegel_right_entry_shift hd6 hda₁ τ
        (gammaMNRightDvdTransversal_apply_one_zero_mod M N l hlN hgcd p)
        (gammaMNRightDvdTransversal_apply_one_one_mod M N l hlN hgcd p) ?_ ?_
      · exact dvd_sub_val_of_intCast_zmod_eq
          (by simp [e, ua, finEquivZMod, zmodMulUnitEquiv])
      · exact dvd_sub_val_of_intCast_zmod_eq
          (by simp [e, ua, finEquivZMod, zmodMulUnitEquiv])
    have hprod_eq :
        (∏ p : Fin l × Fin l,
          uR'.val.finitePart (ofQuotient (Quotient.mk _
            (gammaMNRightDvdTransversal M N l hlN hgcd p • τ)))) =
          (-1 : ℂ) ^ (d * (d - 1) * ((l : ℤ) - 1) / 2) *
            smoothedSiegelFunction d ![0, (a₁ : ℝ) / N] τ := by
      simp_rw [hval_p]
      rw [Fintype.prod_equiv e _ (fun q : ZMod l × ZMod l ↦
        smoothedSiegelFunction d ![(q.1.val : ℝ) / l, ((a₁ : ℝ) / N + (q.2.val : ℝ)) / l] τ)
        (fun _ ↦ rfl), Fintype.prod_prod_type]
      rw [Fintype.prod_congr _ _ fun x : ZMod l ↦ prod_finEquivZMod_eq_range (fun y : ℕ ↦
        smoothedSiegelFunction d ![(x.val : ℝ) / l, ((a₁ : ℝ) / N + (y : ℝ)) / l] τ)]
      rw [prod_finEquivZMod_eq_range (fun x ↦ ∏ y ∈ Finset.range l,
        smoothedSiegelFunction d ![(x : ℝ) / l, ((a₁ : ℝ) / N + (y : ℝ)) / l] τ)]
      have htor := prod_smoothedSiegelFunction_torsion hd6 hlpos hdl ![0, (a₁ : ℝ) / N]
        (right_nonint a₁ ha₁ hda₁).2 τ.im_pos
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_add] using htor
    rw [hprod_eq]
    have hsgn : sgn.val (ofQuotient (Quotient.mk _ τ)) =
        (((-1 : ℂ) ^ (d * (d - 1) * ((l : ℤ) - 1) / 2) : ℂ) : OnePoint ℂ) := by
      have h := constUnits_apply
        (X := ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
        ((-1 : ℂˣ) ^ (d * (d - 1) * ((l : ℤ) - 1) / 2)) (ofQuotient (Quotient.mk _ τ))
      simpa [sgn] using h
    have hvs : v.val (ofQuotient (Quotient.mk _ τ)) =
        (((-1 : ℂ) ^ (d * (d - 1) * ((l : ℤ) - 1) / 2) *
          smoothedSiegelFunction d ![0, (a₁ : ℝ) / N] τ : ℂ) : OnePoint ℂ) := by
      dsimp [v]
      exact MeromorphicFunction.mul_apply_of_eq_coe hsgn
        (coe_gammaMNUnitRight M N hd6 a₁ ha₁ hda₁ τ)
    exact hvs
  rw [katoSiegelCup_def, hleft, meromorphicComapMilnorNorm_symbol₂_comap_left]
  change MilnorKTheory.symbol₂ (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀) _ = _
  rw [hnorm_unit]
  dsimp [v, sgn]
  rw [MilnorKTheory.symbol₂_mul_right, add_comm, ← katoSiegelCup_def]

/-- Even-sign specialization of `katoNorm_right_of_dvd`: when `l` is odd or `4 ∣ d * (d - 1)`,
the norm of `katoSiegelCup M (l * N) a₀ a₁` equals `katoSiegelCup M N a₀ a₁`. -/
theorem katoNorm_right_of_dvd_of_even_sign {M N l : ℕ} [NeZero M] [NeZero N] [NeZero l]
    (hlN : l ∣ N) (hgcd : Nat.gcd M (l * N) ∣ N)
    (hneg : (-1 : SL(2, ℤ)) ∉ GammaMN M N)
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (hdl : Nat.Coprime d.natAbs l)
    (heven : Odd l ∨ (4 : ℤ) ∣ d * (d - 1))
    (a₀ a₁ : ℤ) (ha₁l : Nat.Coprime a₁.natAbs l)
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hda₁ : ¬ (N : ℤ) ∣ d * a₁) :
    meromorphicComapMilnorNorm (M * (l * N))
        (gamma_mul_le_gammaMN M (l * N))
        (GammaMN_le_GammaMN_of_dvd (dvd_refl M) (dvd_mul_left N l))
        (katoSiegelCup M (l * N) hc6 hd6 a₀ a₁ ha₀ hca₀
          (not_dvd_mul_left_of_not_dvd ha₁) (not_dvd_mul_left_of_not_dvd hda₁)) =
      katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ := by
  rw [katoNorm_right_of_dvd hlN hgcd hneg hc6 hd6 hdl a₀ a₁ ha₁l ha₀ hca₀ ha₁ hda₁,
    constUnits_zpow_even_eq_one (even_sign_exp_of_odd_or_four_dvd heven), map_one,
    MilnorKTheory.symbol₂_one_right, add_zero]

/-- **Horizontal divisibility Kato norm relation on `X(l * M, N) → X(M, N)`**:
when `l ∣ M`, `Nat.gcd (l * M) N ∣ M`, `-1 ∉ Γ(M, N)`, and `l` is coprime to both `c` and `a₀`,
the Milnor `K₂` norm of `katoSiegelCup (l * M) N a₀ a₁` equals
`katoSiegelCup M N a₀ a₁ + { (-1)^{c(c-1)(l-1)/2}, {}_d g_{(0, a₁/N)} }`. -/
theorem katoNorm_left_of_dvd {M N l : ℕ} [NeZero M] [NeZero N] [NeZero l]
    (hlM : l ∣ M) (hgcd : Nat.gcd (l * M) N ∣ M)
    (hneg : (-1 : SL(2, ℤ)) ∉ GammaMN M N)
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (hcl : Nat.Coprime c.natAbs l)
    (a₀ a₁ : ℤ) (ha₀l : Nat.Coprime a₀.natAbs l)
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hda₁ : ¬ (N : ℤ) ∣ d * a₁) :
    meromorphicComapMilnorNorm ((l * M) * N)
        (gamma_mul_le_gammaMN (l * M) N)
        (GammaMN_le_GammaMN_of_dvd (dvd_mul_left M l) (dvd_refl N))
        (katoSiegelCup (l * M) N hc6 hd6 a₀ a₁
          (not_dvd_mul_left_of_not_dvd ha₀) (not_dvd_mul_left_of_not_dvd hca₀) ha₁ hda₁) =
      katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ +
        MilnorKTheory.symbol₂
          (Units.map (algebraMap ℂ (MeromorphicFunction
            ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom
            ((-1 : ℂˣ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2)))
          (gammaMNUnitRight M N hd6 a₁ ha₁ hda₁) := by
  have hK := gamma_mul_le_gammaMN (l * M) N
  have hΔH := GammaMN_le_GammaMN_of_dvd (dvd_mul_left M l) (dvd_refl N)
  have hright :
      gammaMNUnitRight (l * M) N hd6 a₁ ha₁ hda₁ =
        Units.map (Subgroup.compactifiedQuotientComap
          (Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toMonoidHom
          (gammaMNUnitRight M N hd6 a₁ ha₁ hda₁) := by
    have h := (gammaMNUnitRight_comap (dvd_mul_left M l) hd6 a₁ ha₁ hda₁).symm
    rwa [gammaMNComap_def] at h
  let uL' := gammaMNUnitLeft (l * M) N hc6 a₀
    (not_dvd_mul_left_of_not_dvd ha₀) (not_dvd_mul_left_of_not_dvd hca₀)
  let sgn : (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ :=
    Units.map (algebraMap ℂ _).toMonoidHom ((-1 : ℂˣ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2))
  let v := sgn * gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀
  have hlpos : 0 < l := NeZero.pos l
  let ua : (ZMod l)ˣ := (isUnit_intCast_zmod ha₀l).unit
  let e : (Fin l × Fin l) ≃ (ZMod l × ZMod l) :=
    ((finEquivZMod l).prodCongr (finEquivZMod l)).trans
      ((zmodMulUnitEquiv ua).prodCongr (zmodMulUnitEquiv ua))
  have hnorm_unit :
      Units.mk0 (subgroupFunctionFieldNorm hΔH uL'.val)
          (subgroupFunctionFieldNorm_ne_zero ((l * M) * N) hK hΔH uL'.ne_zero) = v := by
    refine subgroupFunctionFieldNorm_eq_of_forall_ofQuotient ((l * M) * N) hK hΔH
      (gammaMNLeftDvdTransversal M N l hlM hgcd)
      (gammaMNLeftDvdTransversal_mem M N l hlM hgcd)
      (gammaMNLeftDvdTransversal_bijective M N l hlM hgcd hneg) uL' v
      (fun τ p ↦ (gammaMNUnitLeft_ne_zero_ne_infty (l * M) N hc6 a₀ _ _ _).2)
      (fun τ ↦ ?_)
    have hval_p (p : Fin l × Fin l) :
        uL'.val.finitePart (ofQuotient (Quotient.mk _
          (gammaMNLeftDvdTransversal M N l hlM hgcd p • τ))) =
          smoothedSiegelFunction c
            ![((a₀ : ℝ) / M + ((e p).1.val : ℝ)) / l, ((e p).2.val : ℝ) / l] τ := by
      apply OnePoint.coe_injective
      rw [meromorphic_unit_eq_finitePart uL'
        (fun τ' ↦ (gammaMNUnitLeft_ne_zero_ne_infty (l * M) N hc6 a₀ _ _ τ').2),
        coe_gammaMNUnitLeft]
      congr 1
      refine smoothedSiegel_left_entry_shift hc6 hca₀ τ
        (gammaMNLeftDvdTransversal_apply_zero_zero_mod M N l hlM hgcd p)
        (gammaMNLeftDvdTransversal_apply_zero_one_mod M N l hlM hgcd p) ?_ ?_
      · exact dvd_sub_val_of_intCast_zmod_eq
          (by simp [e, ua, finEquivZMod, zmodMulUnitEquiv])
      · exact dvd_sub_val_of_intCast_zmod_eq
          (by simp [e, ua, finEquivZMod, zmodMulUnitEquiv])
    have hprod_eq :
        (∏ p : Fin l × Fin l,
          uL'.val.finitePart (ofQuotient (Quotient.mk _
            (gammaMNLeftDvdTransversal M N l hlM hgcd p • τ)))) =
          (-1 : ℂ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2) *
            smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] τ := by
      simp_rw [hval_p]
      rw [Fintype.prod_equiv e _ (fun q : ZMod l × ZMod l ↦
        smoothedSiegelFunction c ![((a₀ : ℝ) / M + (q.1.val : ℝ)) / l, (q.2.val : ℝ) / l] τ)
        (fun _ ↦ rfl), Fintype.prod_prod_type]
      rw [Fintype.prod_congr _ _ fun x : ZMod l ↦ prod_finEquivZMod_eq_range (fun y : ℕ ↦
        smoothedSiegelFunction c ![((a₀ : ℝ) / M + (x.val : ℝ)) / l, (y : ℝ) / l] τ)]
      rw [prod_finEquivZMod_eq_range (fun x ↦ ∏ y ∈ Finset.range l,
        smoothedSiegelFunction c ![((a₀ : ℝ) / M + (x : ℝ)) / l, (y : ℝ) / l] τ)]
      have htor := prod_smoothedSiegelFunction_torsion hc6 hlpos hcl ![(a₀ : ℝ) / M, 0]
        (left_nonint a₀ ha₀ hca₀).2 τ.im_pos
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_add] using htor
    rw [hprod_eq]
    have hsgn : sgn.val (ofQuotient (Quotient.mk _ τ)) =
        (((-1 : ℂ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2) : ℂ) : OnePoint ℂ) := by
      have h := constUnits_apply
        (X := ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
        ((-1 : ℂˣ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2)) (ofQuotient (Quotient.mk _ τ))
      simpa [sgn] using h
    have hvs : v.val (ofQuotient (Quotient.mk _ τ)) =
        (((-1 : ℂ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2) *
          smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] τ : ℂ) : OnePoint ℂ) := by
      dsimp [v]
      exact MeromorphicFunction.mul_apply_of_eq_coe hsgn (coe_gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀ τ)
    exact hvs
  rw [katoSiegelCup_def, hright, meromorphicComapMilnorNorm_symbol₂_comap_right]
  change MilnorKTheory.symbol₂ _ (gammaMNUnitRight M N hd6 a₁ ha₁ hda₁) = _
  rw [hnorm_unit]
  dsimp [v, sgn]
  rw [MilnorKTheory.symbol₂_mul_left, add_comm, ← katoSiegelCup_def]

/-- Even-sign specialization of `katoNorm_left_of_dvd`: when `l` is odd or `4 ∣ c * (c - 1)`,
the norm of `katoSiegelCup (l * M) N a₀ a₁` equals `katoSiegelCup M N a₀ a₁`. -/
theorem katoNorm_left_of_dvd_of_even_sign {M N l : ℕ} [NeZero M] [NeZero N] [NeZero l]
    (hlM : l ∣ M) (hgcd : Nat.gcd (l * M) N ∣ M)
    (hneg : (-1 : SL(2, ℤ)) ∉ GammaMN M N)
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (hcl : Nat.Coprime c.natAbs l)
    (heven : Odd l ∨ (4 : ℤ) ∣ c * (c - 1))
    (a₀ a₁ : ℤ) (ha₀l : Nat.Coprime a₀.natAbs l)
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hda₁ : ¬ (N : ℤ) ∣ d * a₁) :
    meromorphicComapMilnorNorm ((l * M) * N)
        (gamma_mul_le_gammaMN (l * M) N)
        (GammaMN_le_GammaMN_of_dvd (dvd_mul_left M l) (dvd_refl N))
        (katoSiegelCup (l * M) N hc6 hd6 a₀ a₁
          (not_dvd_mul_left_of_not_dvd ha₀) (not_dvd_mul_left_of_not_dvd hca₀) ha₁ hda₁) =
      katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ := by
  rw [katoNorm_left_of_dvd hlM hgcd hneg hc6 hd6 hcl a₀ a₁ ha₀l ha₀ hca₀ ha₁ hda₁,
    constUnits_zpow_even_eq_one (even_sign_exp_of_odd_or_four_dvd heven), map_one,
    MilnorKTheory.symbol₂_one_left, add_zero]

/-! ### Coprime Kato Norm Relations (`l` prime, `l ∤ M * N`) -/

private lemma gammaMNUnitRight_coprime_prod_eval {M N l : ℕ} [NeZero N] [NeZero l]
    (hl : l.Prime) (hcop : Nat.Coprime l (M * N))
    {d : ℤ} (hd6 : IsCoprime d 6) (hdl : Nat.Coprime d.natAbs l)
    (a₁ b₁ : ℤ) (ha₁l : Nat.Coprime a₁.natAbs l) (hb₁ : (l : ℤ) * b₁ ≡ a₁ [ZMOD N])
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hda₁ : ¬ (N : ℤ) ∣ d * a₁) (τ : ℍ) :
    (∏ p : { p : ZMod l × ZMod l // p ≠ 0 },
        smoothedSiegelFunction d ![0, (a₁ : ℝ) / ((l * N : ℕ) : ℝ)]
          (gammaMNRightCoprimeTransversal M N l hl hcop p • τ : ℍ)) =
      ((-1 : ℂ) ^ (d * (d - 1) * ((l : ℤ) - 1) / 2) *
        smoothedSiegelFunction d ![0, (a₁ : ℝ) / N] τ) *
        (smoothedSiegelFunction d ![0, (b₁ : ℝ) / N] τ)⁻¹ := by
  have hlpos : 0 < l := hl.pos
  have hlN_cop : Nat.Coprime l N := hcop.coprime_dvd_right (dvd_mul_left N M)
  have hNunit : IsUnit (N : ZMod l) := (ZMod.isUnit_iff_coprime N l).mpr hlN_cop.symm
  have haunit : IsUnit ((a₁ : ℤ) : ZMod l) := isUnit_intCast_zmod ha₁l
  let uN : (ZMod l)ˣ := hNunit.unit
  let ua : (ZMod l)ˣ := haunit.unit
  let q₀ : ZMod l × ZMod l := (0, -((a₁ : ℤ) : ZMod l) * ((hNunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l))
  let ψ : ZMod l × ZMod l ≃ ZMod l × ZMod l :=
    { toFun := fun q ↦ ((ua⁻¹ * q.1) * (uN : ZMod l), 1 + (ua⁻¹ * q.2) * (uN : ZMod l))
      invFun := fun p ↦ (ua * (p.1 * (uN⁻¹ : (ZMod l)ˣ)), ua * ((p.2 - 1) * (uN⁻¹ : (ZMod l)ˣ)))
      left_inv := fun ⟨q₁, q₂⟩ ↦ by ext <;> simp [mul_assoc]
      right_inv := fun ⟨p₁, p₂⟩ ↦ by ext <;> simp [mul_assoc, Units.inv_mul_cancel_left] }
  have hψq₀ : ψ q₀ = (0, 0) := by
    ext
    · simp [ψ, q₀]
    · simp only [ψ, q₀, uN, ua, IsUnit.unit_spec]
      calc 1 + ((haunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) *
            (-((a₁ : ℤ) : ZMod l) * ((hNunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l)) * (N : ZMod l)
          = 1 - (((haunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) * ((a₁ : ℤ) : ZMod l)) *
              (((hNunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) * (N : ZMod l)) := by ring
        _ = 1 - 1 * 1 := by simp [IsUnit.val_inv_mul]
        _ = 0 := by ring
  let g (q : ZMod l × ZMod l) : ℂ :=
    smoothedSiegelFunction d ![(q.1.val : ℝ) / l, ((a₁ : ℝ) / N + (q.2.val : ℝ)) / l] τ
  have hval_p (p : { p : ZMod l × ZMod l // p ≠ 0 }) :
      smoothedSiegelFunction d ![0, (a₁ : ℝ) / ((l * N : ℕ) : ℝ)]
        (gammaMNRightCoprimeTransversal M N l hl hcop p • τ : ℍ) = g (ψ.symm p.1) := by
    dsimp [g]
    have hG := (Gamma_le_Gamma1 N) ((Gamma_le_Gamma_of_dvd (dvd_mul_left N M))
      (gammaMNRightCoprimeTransversal_mem_Gamma M N l hl hcop p))
    rw [mem_Gamma1_iff_dvd_lowerRow] at hG
    obtain ⟨m₀, hm₀⟩ := hG.1
    obtain ⟨m₁, hm₁⟩ := hG.2
    have hm₁' : gammaMNRightCoprimeTransversal M N l hl hcop p 1 1 = 1 + m₁ * N := by
      linear_combination hm₁
    refine smoothedSiegel_right_entry_shift hd6 hda₁ τ (m₀ := m₀) (m₁ := m₁)
      (by rw [hm₀, mul_comm]; exact ⟨0, by ring⟩)
      (by rw [hm₁']; exact ⟨0, by ring⟩) ?_ ?_
    · refine dvd_sub_val_of_intCast_zmod_eq ?_
      have h10 := gammaMNRightCoprimeTransversal_apply_one_zero_mod_l M N l hl hcop p
      rw [hm₀] at h10
      push_cast at h10
      have hm₀z : (m₀ : ZMod l) = p.1.1 * ((hNunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) := by
        calc (m₀ : ZMod l)
            = (m₀ : ZMod l) * (((hNunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) * (N : ZMod l)) := by
              simp [IsUnit.val_inv_mul]
          _ = ((N : ZMod l) * (m₀ : ZMod l)) * ((hNunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) := by ring
          _ = p.1.1 * ((hNunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) := by rw [h10]
      simp only [ψ, Equiv.coe_fn_symm_mk, uN, ua, IsUnit.unit_spec, Int.cast_mul, hm₀z]
    · refine dvd_sub_val_of_intCast_zmod_eq ?_
      have h11 := gammaMNRightCoprimeTransversal_apply_one_one_mod_l M N l hl hcop p
      have h11' : ((1 + m₁ * (N : ℤ) : ℤ) : ZMod l) = p.1.2 := by simpa [hm₁'] using h11
      push_cast at h11'
      have hsub : (N : ZMod l) * (m₁ : ZMod l) = p.1.2 - 1 := by linear_combination h11'
      have hm₁z : (m₁ : ZMod l) = (p.1.2 - 1) * ((hNunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) := by
        calc (m₁ : ZMod l)
            = (m₁ : ZMod l) * (((hNunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) * (N : ZMod l)) := by
              simp [IsUnit.val_inv_mul]
          _ = ((N : ZMod l) * (m₁ : ZMod l)) * ((hNunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) := by ring
          _ = (p.1.2 - 1) * ((hNunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) := by rw [hsub]
      simp only [ψ, Equiv.coe_fn_symm_mk, uN, ua, IsUnit.unit_spec, Int.cast_mul, hm₁z]
  have hq₀_val : g q₀ = smoothedSiegelFunction d ![0, (b₁ : ℝ) / N] τ := by
    dsimp [g]
    have hNq : (N : ZMod l) * q₀.2 = -((a₁ : ℤ) : ZMod l) := by
      simp only [q₀]
      calc (N : ZMod l) * (-((a₁ : ℤ) : ZMod l) * ((hNunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l))
          = -((a₁ : ℤ) : ZMod l) * ((N : ZMod l) * ((hNunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l)) := by
            ring
        _ = -((a₁ : ℤ) : ZMod l) * 1 := by simp [IsUnit.mul_val_inv]
        _ = -((a₁ : ℤ) : ZMod l) := mul_one _
    obtain ⟨s, hs⟩ := shifted_div_eq_add_int_of_zmod_mul hlN_cop hb₁ hNq
    have hvec : ![(q₀.1.val : ℝ) / l, ((a₁ : ℝ) / N + (q₀.2.val : ℝ)) / l] =
        ![0, (b₁ : ℝ) / N] + fun i ↦ ((![0, s] i : ℤ) : ℝ) := by
      ext i; fin_cases i
      · simp [q₀]
      · simpa using hs
    rw [hvec, smoothedSiegelFunction_add_intCast _ _ _
      (right_nonint b₁ (not_dvd_of_zmod_mul hb₁ ha₁) (not_dvd_mul_of_zmod_mul d hb₁ hda₁)).2
      τ.im_pos]
  have hbij :
      (∏ p : { p : ZMod l × ZMod l // p ≠ 0 }, g (ψ.symm p.1)) =
        ∏ q ∈ Finset.univ.erase q₀, g q := by
    refine Finset.prod_bij (fun p _ ↦ ψ.symm p.1)
      (fun p _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ p.2 (by
        have := congrArg ψ h
        rw [ψ.apply_symm_apply, hψq₀] at this
        exact this), Finset.mem_univ _⟩)
      (fun p₁ _ p₂ _ h ↦ Subtype.ext (ψ.symm.injective h))
      (fun q hq ↦ ⟨⟨ψ q, fun h ↦ (Finset.mem_erase.mp hq).1
        (ψ.injective (h.trans hψq₀.symm))⟩, Finset.mem_univ _, ψ.symm_apply_apply q⟩)
      (fun _ _ ↦ rfl)
  have hfull : (∏ q : ZMod l × ZMod l, g q) =
      (-1 : ℂ) ^ (d * (d - 1) * ((l : ℤ) - 1) / 2) *
        smoothedSiegelFunction d ![0, (a₁ : ℝ) / N] τ := by
    dsimp only [g]
    rw [Fintype.prod_prod_type]
    rw [Fintype.prod_congr _ _ fun x : ZMod l ↦ prod_finEquivZMod_eq_range (fun y : ℕ ↦
      smoothedSiegelFunction d ![(x.val : ℝ) / l, ((a₁ : ℝ) / N + (y : ℝ)) / l] τ)]
    rw [prod_finEquivZMod_eq_range (fun x ↦ ∏ y ∈ Finset.range l,
      smoothedSiegelFunction d ![(x : ℝ) / l, ((a₁ : ℝ) / N + (y : ℝ)) / l] τ)]
    have htor := prod_smoothedSiegelFunction_torsion hd6 hlpos hdl ![0, (a₁ : ℝ) / N]
      (right_nonint a₁ ha₁ hda₁).2 τ.im_pos
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_add] using htor
  have hprod_mul :
      (∏ p : { p : ZMod l × ZMod l // p ≠ 0 },
          smoothedSiegelFunction d ![0, (a₁ : ℝ) / ((l * N : ℕ) : ℝ)]
            (gammaMNRightCoprimeTransversal M N l hl hcop p • τ : ℍ)) *
        smoothedSiegelFunction d ![0, (b₁ : ℝ) / N] τ =
        (-1 : ℂ) ^ (d * (d - 1) * ((l : ℤ) - 1) / 2) *
          smoothedSiegelFunction d ![0, (a₁ : ℝ) / N] τ := by
    rw [Finset.prod_congr rfl fun p _ ↦ hval_p p, hbij, ← hq₀_val,
      Finset.prod_erase_mul Finset.univ g (Finset.mem_univ q₀), hfull]
  have hb_ne : smoothedSiegelFunction d ![0, (b₁ : ℝ) / N] τ ≠ 0 := by
    have hmem := (right_nonint (N := N) (c := d) b₁
      (not_dvd_of_zmod_mul hb₁ ha₁) (not_dvd_mul_of_zmod_mul d hb₁ hda₁))
    exact smoothedSiegelFunction_ne_zero hmem.1 hmem.2 τ.im_pos
  rw [← hprod_mul, mul_assoc, mul_inv_cancel₀ hb_ne, mul_one]

private lemma katoNorm_right_coprime_unit_norm {M N l : ℕ} [NeZero M] [NeZero N] [NeZero l]
    (hl : l.Prime) (hcop : Nat.Coprime l (M * N))
    (hneg : (-1 : SL(2, ℤ)) ∉ GammaMN M N)
    {d : ℤ} (hd6 : IsCoprime d 6) (hdl : Nat.Coprime d.natAbs l)
    (a₁ b₁ : ℤ) (ha₁l : Nat.Coprime a₁.natAbs l)
    (hb₁ : (l : ℤ) * b₁ ≡ a₁ [ZMOD N])
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hda₁ : ¬ (N : ℤ) ∣ d * a₁) :
    let hK := gamma_mul_le_gammaMN M (l * N)
    let hΔH := GammaMN_le_GammaMN_of_dvd (dvd_refl M) (dvd_mul_left N l)
    let uR' := gammaMNUnitRight M (l * N) hd6 a₁
      (not_dvd_mul_left_of_not_dvd ha₁) (not_dvd_mul_left_of_not_dvd hda₁)
    let uRa := gammaMNUnitRight M N hd6 a₁ ha₁ hda₁
    let uRb := gammaMNUnitRight M N hd6 b₁
      (not_dvd_of_zmod_mul hb₁ ha₁) (not_dvd_mul_of_zmod_mul d hb₁ hda₁)
    let sgn : (MeromorphicFunction
        ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ :=
      Units.map (algebraMap ℂ _).toMonoidHom ((-1 : ℂˣ) ^ (d * (d - 1) * ((l : ℤ) - 1) / 2))
    Units.mk0 (subgroupFunctionFieldNorm hΔH uR'.val)
      (subgroupFunctionFieldNorm_ne_zero (M * (l * N)) hK hΔH uR'.ne_zero) =
      sgn * uRa * uRb⁻¹ := by
  intro hK hΔH uR' uRa uRb sgn
  refine subgroupFunctionFieldNorm_eq_of_forall_ofQuotient (M * (l * N)) hK hΔH
    (gammaMNRightCoprimeTransversal M N l hl hcop)
    (gammaMNRightCoprimeTransversal_mem M N l hl hcop)
    (gammaMNRightCoprimeTransversal_bijective M N l hl hcop hneg) uR' (sgn * uRa * uRb⁻¹)
    (fun τ p ↦ (gammaMNUnitRight_ne_zero_ne_infty M (l * N) hd6 a₁ _ _ _).2)
    (fun τ ↦ ?_)
  have hval_p (p : { p : ZMod l × ZMod l // p ≠ 0 }) :
      uR'.val.finitePart (ofQuotient (Quotient.mk _
        (gammaMNRightCoprimeTransversal M N l hl hcop p • τ))) =
        smoothedSiegelFunction d ![0, (a₁ : ℝ) / ((l * N : ℕ) : ℝ)]
          (gammaMNRightCoprimeTransversal M N l hl hcop p • τ : ℍ) := by
    apply OnePoint.coe_injective
    rw [meromorphic_unit_eq_finitePart uR'
      (fun τ' ↦ (gammaMNUnitRight_ne_zero_ne_infty M (l * N) hd6 a₁ _ _ τ').2),
      coe_gammaMNUnitRight]
  rw [Finset.prod_congr rfl fun p _ ↦ hval_p p,
    gammaMNUnitRight_coprime_prod_eval hl hcop hd6 hdl a₁ b₁ ha₁l hb₁ ha₁ hda₁ τ]
  have hb_ne : smoothedSiegelFunction d ![0, (b₁ : ℝ) / N] τ ≠ 0 := by
    have hmem := (gammaMNUnitRight_ne_zero_ne_infty M N hd6 b₁
      (not_dvd_of_zmod_mul hb₁ ha₁) (not_dvd_mul_of_zmod_mul d hb₁ hda₁) τ).1
    rw [coe_gammaMNUnitRight] at hmem
    exact fun h ↦ hmem (by rw [h])
  have hinv_coe := inv_unit_apply_of_eq_coe uRb hb_ne (coe_gammaMNUnitRight M N hd6 b₁ _ _ τ)
  have hsgn : sgn.val (ofQuotient (Quotient.mk _ τ)) =
      (((-1 : ℂ) ^ (d * (d - 1) * ((l : ℤ) - 1) / 2) : ℂ) : OnePoint ℂ) := by
    have h := constUnits_apply
      (X := ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
      ((-1 : ℂˣ) ^ (d * (d - 1) * ((l : ℤ) - 1) / 2)) (ofQuotient (Quotient.mk _ τ))
    simpa [sgn] using h
  have h12_inf : (sgn * uRa).val (ofQuotient (Quotient.mk _ τ)) =
      (((-1 : ℂ) ^ (d * (d - 1) * ((l : ℤ) - 1) / 2) *
        smoothedSiegelFunction d ![0, (a₁ : ℝ) / N] τ : ℂ) : OnePoint ℂ) := by
    rw [Units.val_mul]
    exact MeromorphicFunction.mul_apply_of_eq_coe hsgn
      (coe_gammaMNUnitRight M N hd6 a₁ ha₁ hda₁ τ)
  exact MeromorphicFunction.mul_apply_of_eq_coe h12_inf hinv_coe

/-- **Right coprime Kato `(1 - ⟨l⟩⁻¹)` norm relation on `X(M, l * N) → X(M, N)`**:
for a prime `l ∤ M * N` with `-1 ∉ Γ(M, N)`, `l` coprime to `d` and `a₁`, and any `b₁`
satisfying `l * b₁ ≡ a₁ (mod N)`,
`Norm(katoSiegelCup M (l * N) a₀ a₁) = katoSiegelCup M N a₀ a₁ - katoSiegelCup M N a₀ b₁ +
  { {}_c g_{(a₀/M, 0)}, (-1)^{d(d-1)(l-1)/2} }`. -/
theorem katoNorm_right_coprime {M N l : ℕ} [NeZero M] [NeZero N] [NeZero l]
    (hl : l.Prime) (hcop : Nat.Coprime l (M * N))
    (hneg : (-1 : SL(2, ℤ)) ∉ GammaMN M N)
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (hdl : Nat.Coprime d.natAbs l)
    (a₀ a₁ b₁ : ℤ) (ha₁l : Nat.Coprime a₁.natAbs l)
    (hb₁ : (l : ℤ) * b₁ ≡ a₁ [ZMOD N])
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hda₁ : ¬ (N : ℤ) ∣ d * a₁) :
    meromorphicComapMilnorNorm (M * (l * N))
        (gamma_mul_le_gammaMN M (l * N))
        (GammaMN_le_GammaMN_of_dvd (dvd_refl M) (dvd_mul_left N l))
        (katoSiegelCup M (l * N) hc6 hd6 a₀ a₁ ha₀ hca₀
          (not_dvd_mul_left_of_not_dvd ha₁) (not_dvd_mul_left_of_not_dvd hda₁)) =
      katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ -
        katoSiegelCup M N hc6 hd6 a₀ b₁ ha₀ hca₀
          (not_dvd_of_zmod_mul hb₁ ha₁) (not_dvd_mul_of_zmod_mul d hb₁ hda₁) +
        MilnorKTheory.symbol₂ (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀)
          (Units.map (algebraMap ℂ (MeromorphicFunction
            ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom
            ((-1 : ℂˣ) ^ (d * (d - 1) * ((l : ℤ) - 1) / 2))) := by
  have hK := gamma_mul_le_gammaMN M (l * N)
  have hΔH := GammaMN_le_GammaMN_of_dvd (dvd_refl M) (dvd_mul_left N l)
  have hleft :
      gammaMNUnitLeft M (l * N) hc6 a₀ ha₀ hca₀ =
        Units.map (Subgroup.compactifiedQuotientComap
          (Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toMonoidHom
          (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀) := by
    have h := (gammaMNUnitLeft_comap (dvd_mul_left N l) hc6 a₀ ha₀ hca₀).symm
    rwa [gammaMNComap_def] at h
  let uL := gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀
  let uR' := gammaMNUnitRight M (l * N) hd6 a₁
    (not_dvd_mul_left_of_not_dvd ha₁) (not_dvd_mul_left_of_not_dvd hda₁)
  let uRa := gammaMNUnitRight M N hd6 a₁ ha₁ hda₁
  let uRb := gammaMNUnitRight M N hd6 b₁
    (not_dvd_of_zmod_mul hb₁ ha₁) (not_dvd_mul_of_zmod_mul d hb₁ hda₁)
  let sgn : (MeromorphicFunction ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ :=
    Units.map (algebraMap ℂ _).toMonoidHom ((-1 : ℂˣ) ^ (d * (d - 1) * ((l : ℤ) - 1) / 2))
  have hnorm_unit := katoNorm_right_coprime_unit_norm hl hcop hneg hd6 hdl a₁ b₁ ha₁l hb₁ ha₁
    hda₁
  dsimp only at hnorm_unit
  have h01 := congrArg (meromorphicComapMilnorNorm (M * (l * N)) hK hΔH)
    ((katoSiegelCup_def M (l * N) hc6 hd6 a₀ a₁ ha₀ hca₀
      (not_dvd_mul_left_of_not_dvd ha₁) (not_dvd_mul_left_of_not_dvd hda₁)).trans
      (congrArg (MilnorKTheory.symbol₂ · uR') hleft))
  have h2 := meromorphicComapMilnorNorm_symbol₂_comap_left (M * (l * N)) hK hΔH uL uR'
  have h3 := congrArg (MilnorKTheory.symbol₂ uL) hnorm_unit
  have hcupa := (katoSiegelCup_def M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁).symm
  have hcupb := (katoSiegelCup_def M N hc6 hd6 a₀ b₁ ha₀ hca₀
    (not_dvd_of_zmod_mul hb₁ ha₁) (not_dvd_mul_of_zmod_mul d hb₁ hda₁)).symm
  have h4 :
      MilnorKTheory.symbol₂ uL (sgn * uRa * uRb⁻¹) =
        katoSiegelCup M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁ -
          katoSiegelCup M N hc6 hd6 a₀ b₁ ha₀ hca₀
            (not_dvd_of_zmod_mul hb₁ ha₁) (not_dvd_mul_of_zmod_mul d hb₁ hda₁) +
          MilnorKTheory.symbol₂ uL sgn := by
    rw [MilnorKTheory.symbol₂_mul_right, MilnorKTheory.symbol₂_mul_right,
      MilnorKTheory.symbol₂_inv_right, show MilnorKTheory.symbol₂ uL uRa = _ from hcupa,
      show MilnorKTheory.symbol₂ uL uRb = _ from hcupb, add_assoc, ← sub_eq_add_neg, add_comm]
  exact h01.trans (h2.trans (h3.trans h4))

/-- **Vanishing of the coprime Kato norm at `l ≡ ±1 (mod N)`**: under `l ≡ ±1 (mod N)` and
`Odd l ∨ 4 ∣ d * (d - 1)`, the norm of `katoSiegelCup M (l * N) a₀ a₁` vanishes identically. -/
theorem katoNorm_right_coprime_eq_zero {M N l : ℕ} [NeZero M] [NeZero N] [NeZero l]
    (hl : l.Prime) (hcop : Nat.Coprime l (M * N))
    (hneg : (-1 : SL(2, ℤ)) ∉ GammaMN M N)
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (hdl : Nat.Coprime d.natAbs l)
    (hlN : (l : ℤ) ≡ 1 [ZMOD N] ∨ (l : ℤ) ≡ -1 [ZMOD N])
    (heven : Odd l ∨ (4 : ℤ) ∣ d * (d - 1))
    (a₀ a₁ : ℤ) (ha₁l : Nat.Coprime a₁.natAbs l)
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hda₁ : ¬ (N : ℤ) ∣ d * a₁) :
    meromorphicComapMilnorNorm (M * (l * N))
        (gamma_mul_le_gammaMN M (l * N))
        (GammaMN_le_GammaMN_of_dvd (dvd_refl M) (dvd_mul_left N l))
        (katoSiegelCup M (l * N) hc6 hd6 a₀ a₁ ha₀ hca₀
          (not_dvd_mul_left_of_not_dvd ha₁) (not_dvd_mul_left_of_not_dvd hda₁)) = 0 := by
  rcases hlN with h1 | hm1
  · have hb₁ : (l : ℤ) * a₁ ≡ a₁ [ZMOD N] := by simpa using h1.mul_right a₁
    rw [katoNorm_right_coprime hl hcop hneg hc6 hd6 hdl a₀ a₁ a₁ ha₁l hb₁ ha₀ hca₀ ha₁ hda₁,
      constUnits_zpow_even_eq_one (even_sign_exp_of_odd_or_four_dvd heven), map_one,
      MilnorKTheory.symbol₂_one_right, add_zero, sub_self]
  · have hb₁ : (l : ℤ) * (-a₁) ≡ a₁ [ZMOD N] := by
      have h := hm1.mul_right (-a₁)
      simpa using h
    rw [katoNorm_right_coprime hl hcop hneg hc6 hd6 hdl a₀ a₁ (-a₁) ha₁l hb₁ ha₀ hca₀ ha₁ hda₁,
      constUnits_zpow_even_eq_one (even_sign_exp_of_odd_or_four_dvd heven), map_one,
      MilnorKTheory.symbol₂_one_right, add_zero,
      katoSiegelCup_neg_right M N hc6 hd6 a₀ a₁ ha₀ hca₀ ha₁ hda₁, sub_self]

/-! ### Two-Step Coprime Kato Norm Relation Through `Γ(M, N) ∩ Γ⁰(l)` -/

private lemma gammaMNUnitLeft_step1_prod_eval {M N l : ℕ} [NeZero M] [NeZero l]
    (hl : l.Prime) (hcop : Nat.Coprime l (M * N))
    {c : ℤ} (hc6 : IsCoprime c 6) (hcl : Nat.Coprime c.natAbs l)
    (a₀ b₀ : ℤ) (ha₀l : Nat.Coprime a₀.natAbs l) (hb₀ : (l : ℤ) * b₀ ≡ a₀ [ZMOD M])
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀) (τ : ℍ) :
    (∏ u : (ZMod l)ˣ,
        smoothedSiegelFunction c ![(a₀ : ℝ) / ((l * M : ℕ) : ℝ), 0]
          (gammaMNLeftStep1Transversal M N l hcop u • τ : ℍ)) =
      ((-1 : ℂ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2) *
        smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] ((TauCeti.scaleGL l)⁻¹ • τ : ℍ)) *
        (smoothedSiegelFunction c ![(b₀ : ℝ) / M, 0] τ)⁻¹ := by
  have hlpos : 0 < l := hl.pos
  have hlM : Nat.Coprime l M := hcop.coprime_dvd_right (dvd_mul_right M N)
  have hMunit : IsUnit (M : ZMod l) := (ZMod.isUnit_iff_coprime M l).mpr hlM.symm
  have haunit : IsUnit ((a₀ : ℤ) : ZMod l) := isUnit_intCast_zmod ha₀l
  let uM : (ZMod l)ˣ := hMunit.unit
  let ua : (ZMod l)ˣ := haunit.unit
  let q₀ : ZMod l := -((a₀ : ℤ) : ZMod l) * ((hMunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l)
  let ψ : ZMod l ≃ ZMod l :=
    { toFun := fun q ↦ 1 + (ua⁻¹ * q) * (uM : ZMod l)
      invFun := fun p ↦ ua * ((p - 1) * (uM⁻¹ : (ZMod l)ˣ))
      left_inv := fun q ↦ by simp [mul_assoc]
      right_inv := fun p ↦ by simp [mul_assoc, Units.inv_mul_cancel_left] }
  have hψq₀ : ψ q₀ = 0 := by
    simp only [ψ, q₀, uM, ua, IsUnit.unit_spec]
    calc 1 + ((haunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) *
          (-((a₀ : ℤ) : ZMod l) * ((hMunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l)) * (M : ZMod l)
        = 1 - (((haunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) * ((a₀ : ℤ) : ZMod l)) *
            (((hMunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) * (M : ZMod l)) := by ring
      _ = 1 - 1 * 1 := by simp [IsUnit.val_inv_mul]
      _ = 0 := by ring
  let g (q : ZMod l) : ℂ :=
    smoothedSiegelFunction c ![((a₀ : ℝ) / M + (q.val : ℝ)) / l, 0] τ
  have hval_u (u : (ZMod l)ˣ) :
      smoothedSiegelFunction c ![(a₀ : ℝ) / ((l * M : ℕ) : ℝ), 0]
        (gammaMNLeftStep1Transversal M N l hcop u • τ : ℍ) = g (ψ.symm (u : ZMod l)) := by
    dsimp [g]
    have hmem := gammaMNLeftStep1Transversal_mem M N l hcop u
    have hU := (mem_GammaMN_iff.mp hmem.1).1
    rw [mem_GammaUpper1_iff_dvd_upperRow] at hU
    obtain ⟨m₀, hm₀⟩ := hU.1
    obtain ⟨m₁, hm₁⟩ := hU.2
    have hm₀' : gammaMNLeftStep1Transversal M N l hcop u 0 0 = 1 + m₀ * M := by
      linear_combination hm₀
    have hm₁_l : (l : ℤ) ∣ m₁ := by
      have h01l : ((gammaMNLeftStep1Transversal M N l hcop u 0 1 : ℤ) : ZMod l) = 0 :=
        mem_GammaUpper0_iff.mp hmem.2
      rw [hm₁] at h01l
      push_cast at h01l
      have hm₁z : (m₁ : ZMod l) = 0 := hMunit.mul_left_cancel (by simpa using h01l)
      rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h00_mod : ((l * M : ℕ) : ℤ) ∣
        gammaMNLeftStep1Transversal M N l hcop u 0 0 - (1 + m₀ * M) := by
      rw [hm₀']; exact ⟨0, by ring⟩
    have h01_mod : ((l * M : ℕ) : ℤ) ∣
        gammaMNLeftStep1Transversal M N l hcop u 0 1 - m₁ * M := by
      rw [hm₁]; exact ⟨0, by ring⟩
    have hq₀ : (l : ℤ) ∣ a₀ * m₀ - (ψ.symm (u : ZMod l)).val := by
      refine dvd_sub_val_of_intCast_zmod_eq ?_
      have h00l := gammaMNLeftStep1Transversal_apply_zero_zero_mod_l M N l hcop u
      have h00l' : ((1 + m₀ * (M : ℤ) : ℤ) : ZMod l) = (u : ZMod l) := by
        simpa [hm₀'] using h00l
      push_cast at h00l'
      have hsub : (M : ZMod l) * (m₀ : ZMod l) = (u : ZMod l) - 1 := by linear_combination h00l'
      have hm₀z : (m₀ : ZMod l) = ((u : ZMod l) - 1) * ((hMunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) := by
        calc (m₀ : ZMod l)
            = (m₀ : ZMod l) * (((hMunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) * (M : ZMod l)) := by
              simp [IsUnit.val_inv_mul]
          _ = ((M : ZMod l) * (m₀ : ZMod l)) * ((hMunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) := by ring
          _ = ((u : ZMod l) - 1) * ((hMunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l) := by rw [hsub]
      simp only [ψ, Equiv.coe_fn_symm_mk, uM, ua, IsUnit.unit_spec, Int.cast_mul, hm₀z]
    have hq₁ : (l : ℤ) ∣ a₀ * m₁ - (0 : ℕ) := by
      simpa using dvd_mul_of_dvd_right hm₁_l a₀
    simpa using smoothedSiegel_left_entry_shift hc6 hca₀ τ h00_mod h01_mod hq₀ hq₁
  have hq₀_val : g q₀ = smoothedSiegelFunction c ![(b₀ : ℝ) / M, 0] τ := by
    dsimp [g]
    have hMq : (M : ZMod l) * q₀ = -((a₀ : ℤ) : ZMod l) := by
      simp only [q₀]
      calc (M : ZMod l) * (-((a₀ : ℤ) : ZMod l) * ((hMunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l))
          = -((a₀ : ℤ) : ZMod l) * ((M : ZMod l) * ((hMunit.unit⁻¹ : (ZMod l)ˣ) : ZMod l)) := by
            ring
        _ = -((a₀ : ℤ) : ZMod l) * 1 := by simp [IsUnit.mul_val_inv]
        _ = -((a₀ : ℤ) : ZMod l) := mul_one _
    obtain ⟨s, hs⟩ := shifted_div_eq_add_int_of_zmod_mul hlM hb₀ hMq
    have hvec : ![((a₀ : ℝ) / M + (q₀.val : ℝ)) / l, 0] =
        ![(b₀ : ℝ) / M, 0] + fun i ↦ ((![s, 0] i : ℤ) : ℝ) := by
      ext i; fin_cases i
      · simpa using hs
      · simp
    rw [hvec, smoothedSiegelFunction_add_intCast _ _ _
      (left_nonint b₀ (not_dvd_of_zmod_mul hb₀ ha₀) (not_dvd_mul_of_zmod_mul c hb₀ hca₀)).2
      τ.im_pos]
  have hbij : (∏ u : (ZMod l)ˣ, g (ψ.symm (u : ZMod l))) =
      ∏ q ∈ Finset.univ.erase q₀, g q := by
    have : Fact (1 < l) := ⟨hl.one_lt⟩
    refine Finset.prod_bij (fun u _ ↦ ψ.symm (u : ZMod l))
      (fun u _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ u.ne_zero (by
        have := congrArg ψ h
        rw [ψ.apply_symm_apply, hψq₀] at this
        exact this), Finset.mem_univ _⟩)
      (fun u₁ _ u₂ _ h ↦ Units.ext (ψ.symm.injective h))
      (fun q hq ↦ by
        have hne : ψ q ≠ 0 := fun h ↦ (Finset.mem_erase.mp hq).1
          (ψ.injective (h.trans hψq₀.symm))
        have hu : IsUnit (ψ q) := by
          have : Fact l.Prime := ⟨hl⟩
          exact Ne.isUnit hne
        exact ⟨hu.unit, Finset.mem_univ _, by simp [ψ.symm_apply_apply]⟩)
      (fun _ _ ↦ rfl)
  have hfull : (∏ q : ZMod l, g q) =
      (-1 : ℂ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2) *
        smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] ((TauCeti.scaleGL l)⁻¹ • τ : ℍ) := by
    dsimp only [g]
    rw [prod_finEquivZMod_eq_range (fun q : ℕ ↦
      smoothedSiegelFunction c ![((a₀ : ℝ) / M + (q : ℝ)) / l, 0] τ)]
    have hvert := prod_smoothedSiegelFunction_vertical hc6 hlpos hcl ![(a₀ : ℝ) / M, 0]
      (left_nonint a₀ ha₀ hca₀).2 τ.im_pos
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      TauCeti.coe_inv_scaleGL_smul] using hvert
  have hprod_mul :
      (∏ u : (ZMod l)ˣ,
          smoothedSiegelFunction c ![(a₀ : ℝ) / ((l * M : ℕ) : ℝ), 0]
            (gammaMNLeftStep1Transversal M N l hcop u • τ : ℍ)) *
        smoothedSiegelFunction c ![(b₀ : ℝ) / M, 0] τ =
        (-1 : ℂ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2) *
          smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] ((TauCeti.scaleGL l)⁻¹ • τ : ℍ) := by
    rw [Finset.prod_congr rfl fun u _ ↦ hval_u u, hbij, ← hq₀_val,
      Finset.prod_erase_mul Finset.univ g (Finset.mem_univ q₀), hfull]
  have hb_ne : smoothedSiegelFunction c ![(b₀ : ℝ) / M, 0] τ ≠ 0 := by
    have hmem := (left_nonint (M := M) (c := c) b₀
      (not_dvd_of_zmod_mul hb₀ ha₀) (not_dvd_mul_of_zmod_mul c hb₀ hca₀))
    exact smoothedSiegelFunction_ne_zero hmem.1 hmem.2 τ.im_pos
  rw [← hprod_mul, mul_assoc, mul_inv_cancel₀ hb_ne, mul_one]

private lemma katoNorm_step1_coprime_unit_norm {M N l : ℕ} [NeZero M] [NeZero N] [NeZero l]
    (hl : l.Prime) (hcop : Nat.Coprime l (M * N))
    (hneg : (-1 : SL(2, ℤ)) ∉ GammaMN M N)
    {c : ℤ} (hc6 : IsCoprime c 6) (hcl : Nat.Coprime c.natAbs l)
    (a₀ b₀ : ℤ) (ha₀l : Nat.Coprime a₀.natAbs l)
    (hb₀ : (l : ℤ) * b₀ ≡ a₀ [ZMOD M])
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀) :
    let hlM : Nat.Coprime l M := hcop.coprime_dvd_right (dvd_mul_right M N)
    let hK := gamma_mul_le_gammaMN (l * M) N
    let hΔH := gammaMN_mul_le_inf_GammaUpper0_SL M N l
    let uL' := gammaMNUnitLeft (l * M) N hc6 a₀
      (not_dvd_mul_left_of_not_dvd ha₀) (not_dvd_mul_left_of_not_dvd hca₀)
    let u₁a := Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toMonoidHom
      (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀)
    let u₁b := Units.map (gammaMNInfUpper0Comap M N l).toMonoidHom
      (gammaMNUnitLeft M N hc6 b₀
        (not_dvd_of_zmod_mul hb₀ ha₀) (not_dvd_mul_of_zmod_mul c hb₀ hca₀))
    let sgn := Units.map (algebraMap ℂ (MeromorphicFunction
      ((GammaMN M N ⊓ GammaUpper0 l).map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom
      ((-1 : ℂˣ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2))
    Units.mk0 (subgroupFunctionFieldNorm hΔH uL'.val)
      (subgroupFunctionFieldNorm_ne_zero ((l * M) * N) hK hΔH uL'.ne_zero) =
      sgn * u₁a * u₁b⁻¹ := by
  intro hlM hK hΔH uL' u₁a u₁b sgn
  refine subgroupFunctionFieldNorm_eq_of_forall_ofQuotient ((l * M) * N) hK hΔH
    (gammaMNLeftStep1Transversal M N l hcop)
    (gammaMNLeftStep1Transversal_mem M N l hcop)
    (gammaMNLeftStep1Transversal_bijective M N l hcop hneg) uL' (sgn * u₁a * u₁b⁻¹)
    (fun τ u ↦ (gammaMNUnitLeft_ne_zero_ne_infty (l * M) N hc6 a₀ _ _ _).2)
    (fun τ ↦ ?_)
  have hval_u (u : (ZMod l)ˣ) :
      uL'.val.finitePart (ofQuotient (Quotient.mk _
        (gammaMNLeftStep1Transversal M N l hcop u • τ))) =
        smoothedSiegelFunction c ![(a₀ : ℝ) / ((l * M : ℕ) : ℝ), 0]
          (gammaMNLeftStep1Transversal M N l hcop u • τ : ℍ) := by
    apply OnePoint.coe_injective
    rw [meromorphic_unit_eq_finitePart uL'
      (fun τ' ↦ (gammaMNUnitLeft_ne_zero_ne_infty (l * M) N hc6 a₀ _ _ τ').2),
      coe_gammaMNUnitLeft]
  rw [Finset.prod_congr rfl fun u _ ↦ hval_u u,
    gammaMNUnitLeft_step1_prod_eval hl hcop hc6 hcl a₀ b₀ ha₀l hb₀ ha₀ hca₀ τ]
  have hb_ne : smoothedSiegelFunction c ![(b₀ : ℝ) / M, 0] τ ≠ 0 := by
    have hmem := (gammaMNUnitLeft_ne_zero_ne_infty M N hc6 b₀
      (not_dvd_of_zmod_mul hb₀ ha₀) (not_dvd_mul_of_zmod_mul c hb₀ hca₀) τ).1
    rw [coe_gammaMNUnitLeft] at hmem
    exact fun h ↦ hmem (by rw [h])
  have hval_b : u₁b.val (ofQuotient (Quotient.mk _ τ)) =
      ((smoothedSiegelFunction c ![(b₀ : ℝ) / M, 0] τ : ℂ) : OnePoint ℂ) := by
    simp [u₁b, gammaMNInfUpper0Comap_apply_ofQuotient]
  have hinv_coe := inv_unit_apply_of_eq_coe u₁b hb_ne hval_b
  have ha_val : u₁a.val (ofQuotient (Quotient.mk _ τ)) =
      ((smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] ((TauCeti.scaleGL l)⁻¹ • τ : ℍ) : ℂ) :
        OnePoint ℂ) := by
    simp [u₁a, gammaMNInfUpper0ScaleComap_apply_ofQuotient]
  have hsgn : sgn.val (ofQuotient (Quotient.mk _ τ)) =
      (((-1 : ℂ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2) : ℂ) : OnePoint ℂ) := by
    have h := constUnits_apply
      (X := ((GammaMN M N ⊓ GammaUpper0 l).map sl2zToPSL2R).CompactifiedQuotient)
      ((-1 : ℂˣ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2)) (ofQuotient (Quotient.mk _ τ))
    simpa [sgn] using h
  have h12_inf : (sgn * u₁a).val (ofQuotient (Quotient.mk _ τ)) =
      (((-1 : ℂ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2) *
        smoothedSiegelFunction c ![(a₀ : ℝ) / M, 0] ((TauCeti.scaleGL l)⁻¹ • τ : ℍ) : ℂ) :
        OnePoint ℂ) := by
    rw [Units.val_mul]
    exact MeromorphicFunction.mul_apply_of_eq_coe hsgn ha_val
  exact MeromorphicFunction.mul_apply_of_eq_coe h12_inf hinv_coe

/-- **Step 1 of the left coprime Kato norm relation (`X(l * M, N) → X(Γ(M, N) ∩ Γ⁰(l))`)**:
for a prime `l ∤ M * N`, `-1 ∉ Γ(M, N)`, `l` coprime to `c` and `a₀`, and `b₀` with
`l * b₀ ≡ a₀ (mod M)`, the norm of `katoSiegelCup (l * M) N a₀ a₁` equals
`{ π_l^*(u₁,a₀), π_1^*(u₂,a₁) } - { π_1^*(u₁,b₀), π_1^*(u₂,a₁) } + { (-1)^E_c, π_1^*(u₂,a₁) }`. -/
theorem katoNorm_step1_coprime {M N l : ℕ} [NeZero M] [NeZero N] [NeZero l]
    (hl : l.Prime) (hcop : Nat.Coprime l (M * N))
    (hneg : (-1 : SL(2, ℤ)) ∉ GammaMN M N)
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (hcl : Nat.Coprime c.natAbs l)
    (a₀ b₀ a₁ : ℤ) (ha₀l : Nat.Coprime a₀.natAbs l)
    (hb₀ : (l : ℤ) * b₀ ≡ a₀ [ZMOD M])
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hda₁ : ¬ (N : ℤ) ∣ d * a₁) :
    let hlM : Nat.Coprime l M := hcop.coprime_dvd_right (dvd_mul_right M N)
    let u₁a := Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toMonoidHom
      (gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀)
    let u₁b := Units.map (gammaMNInfUpper0Comap M N l).toMonoidHom
      (gammaMNUnitLeft M N hc6 b₀
        (not_dvd_of_zmod_mul hb₀ ha₀) (not_dvd_mul_of_zmod_mul c hb₀ hca₀))
    let u₂ := Units.map (gammaMNInfUpper0Comap M N l).toMonoidHom
      (gammaMNUnitRight M N hd6 a₁ ha₁ hda₁)
    let sgn := Units.map (algebraMap ℂ (MeromorphicFunction
      ((GammaMN M N ⊓ GammaUpper0 l).map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom
      ((-1 : ℂˣ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2))
    meromorphicComapMilnorNorm ((l * M) * N)
        (gamma_mul_le_gammaMN (l * M) N)
        (gammaMN_mul_le_inf_GammaUpper0_SL M N l)
        (katoSiegelCup (l * M) N hc6 hd6 a₀ a₁
          (not_dvd_mul_left_of_not_dvd ha₀) (not_dvd_mul_left_of_not_dvd hca₀) ha₁ hda₁) =
      MilnorKTheory.symbol₂ u₁a u₂ - MilnorKTheory.symbol₂ u₁b u₂ +
        MilnorKTheory.symbol₂ sgn u₂ := by
  intro hlM u₁a u₁b u₂ sgn
  have hK := gamma_mul_le_gammaMN (l * M) N
  have hΔH := gammaMN_mul_le_inf_GammaUpper0_SL M N l
  have hright :
      gammaMNUnitRight (l * M) N hd6 a₁ ha₁ hda₁ =
        Units.map (Subgroup.compactifiedQuotientComap
          (Subgroup.map_mono (f := sl2zToPSL2R) hΔH)).toMonoidHom u₂ := by
    apply Units.ext
    refine _root_.Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
    simp [u₂, gammaMNInfUpper0Comap_apply_ofQuotient]
  let uL' := gammaMNUnitLeft (l * M) N hc6 a₀
    (not_dvd_mul_left_of_not_dvd ha₀) (not_dvd_mul_left_of_not_dvd hca₀)
  have hnorm_unit := katoNorm_step1_coprime_unit_norm hl hcop hneg hc6 hcl a₀ b₀ ha₀l hb₀ ha₀
    hca₀
  dsimp only at hnorm_unit
  have h01 := congrArg (meromorphicComapMilnorNorm ((l * M) * N) hK hΔH)
    ((katoSiegelCup_def (l * M) N hc6 hd6 a₀ a₁
      (not_dvd_mul_left_of_not_dvd ha₀) (not_dvd_mul_left_of_not_dvd hca₀) ha₁ hda₁).trans
      (congrArg (MilnorKTheory.symbol₂ uL' ·) hright))
  have h2 := meromorphicComapMilnorNorm_symbol₂_comap_right ((l * M) * N) hK hΔH uL' u₂
  have h3 := congrArg (MilnorKTheory.symbol₂ · u₂) hnorm_unit
  have h4 : MilnorKTheory.symbol₂ (sgn * u₁a * u₁b⁻¹) u₂ =
      MilnorKTheory.symbol₂ u₁a u₂ - MilnorKTheory.symbol₂ u₁b u₂ +
        MilnorKTheory.symbol₂ sgn u₂ := by
    rw [MilnorKTheory.symbol₂_mul_left, MilnorKTheory.symbol₂_mul_left,
      MilnorKTheory.symbol₂_inv_left, add_assoc, ← sub_eq_add_neg, add_comm]
  exact h01.trans (h2.trans (h3.trans h4))

/-- **Explicit `(l + 1)`-term Hecke coset formula for the intermediate norm on
`X(Γ(M, N) ∩ Γ⁰(l)) → X(M, N)`**: for any meromorphic function `F` on `X(M, N)` finite on `ℍ`,
the field norm of `gammaMNInfUpper0ScaleComap M N l hlM F` evaluates at `τ : ℍ` to the product
of `F((diag(1, l) * T^(jM)) • τ)` (`j ∈ Fin l`) and `F((M₁ * scaleGL l) • τ)`. -/
theorem subgroupFunctionFieldNorm_gammaMNInfUpper0ScaleComap_apply_ofQuotient
    (M N l : ℕ) [NeZero M] [NeZero N] [NeZero l]
    (hl : l.Prime) (hcop : Nat.Coprime l (M * N))
    (hneg : (-1 : SL(2, ℤ)) ∉ GammaMN M N)
    (F : MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
    (hF : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) ≠ ∞) (τ : ℍ) :
    let hlM : Nat.Coprime l M := hcop.coprime_dvd_right (dvd_mul_right M N)
    let M₁ := (gammaMNInfUpper0Transversal_none_scaleGL_factorization M N l hcop).choose
    subgroupFunctionFieldNorm inf_le_left
        (gammaMNInfUpper0ScaleComap M N l hlM F)
        (ofQuotient (Quotient.mk _ τ)) =
      (((∏ j : Fin l, F.finitePart (ofQuotient (Quotient.mk _
          (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
            (HeckeRing.GLn.natDiagGL 2 ![1, l] *
              Matrix.SpecialLinearGroup.mapGL ℚ (ModularGroup.T ^ ((j.1 : ℤ) * M))) • τ)))) *
        F.finitePart (ofQuotient (Quotient.mk _
          ((Matrix.SpecialLinearGroup.mapGL ℝ M₁ * TauCeti.scaleGL l) • τ))) : ℂ) :
        OnePoint ℂ) := by
  intro hlM M₁
  have hK := (gamma_mul_le_gammaMN (l * M) N).trans (gammaMN_mul_le_inf_GammaUpper0_SL M N l)
  have hLHS :
      Subgroup.compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R)
        (hK.trans inf_le_left))
        (subgroupFunctionFieldNorm inf_le_left
          (gammaMNInfUpper0ScaleComap M N l hlM F))
        (ofQuotient (Quotient.mk _ τ)) =
      subgroupFunctionFieldNorm inf_le_left
        (gammaMNInfUpper0ScaleComap M N l hlM F)
        (ofQuotient (Quotient.mk _ τ)) := by
    rw [Subgroup.compactifiedQuotientComap_apply, Subgroup.compactifiedQuotientMap_ofQuotient]
    rfl
  rw [← hLHS]
  let val : Option (Fin l) → ℂ
    | Option.some j => F.finitePart (ofQuotient (Quotient.mk _
        (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
          (HeckeRing.GLn.natDiagGL 2 ![1, l] *
            Matrix.SpecialLinearGroup.mapGL ℚ (ModularGroup.T ^ ((j.1 : ℤ) * M))) • τ)))
    | Option.none => F.finitePart (ofQuotient (Quotient.mk _
        ((Matrix.SpecialLinearGroup.mapGL ℝ M₁ * TauCeti.scaleGL l) • τ)))
  have hM₁_spec :=
    (gammaMNInfUpper0Transversal_none_scaleGL_factorization M N l hcop).choose_spec.2.2
  have hval (i : Option (Fin l)) :
      (gammaMNInfUpper0ScaleComap M N l hlM F) (ofQuotient (Quotient.mk _
        (gammaMNInfUpper0Transversal M N l hcop i • τ))) = (val i : OnePoint ℂ) := by
    rw [gammaMNInfUpper0ScaleComap_apply_ofQuotient]
    cases i with
    | some j =>
      have hfac := gammaMNInfUpper0Transversal_some_scaleGL_factorization M N l hcop j
      have hsmul : (TauCeti.scaleGL l)⁻¹ •
          (gammaMNInfUpper0Transversal M N l hcop (Option.some j) • τ) =
          Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
            (HeckeRing.GLn.natDiagGL 2 ![1, l] *
              Matrix.SpecialLinearGroup.mapGL ℚ (ModularGroup.T ^ ((j.1 : ℤ) * M))) • τ := by
        change (TauCeti.scaleGL l)⁻¹ •
          ((Matrix.SpecialLinearGroup.mapGL ℝ
            (gammaMNInfUpper0Transversal M N l hcop (Option.some j)) :
            GL (Fin 2) ℝ) • τ) = _
        rw [← mul_smul, hfac, mul_smul, UpperHalfPlane.glScalar_smul]
      rw [hsmul]
      exact (MeromorphicFunction.coe_finitePart (hF _)).symm
    | none =>
      have hsmul : (TauCeti.scaleGL l)⁻¹ •
          (gammaMNInfUpper0Transversal M N l hcop Option.none • τ) =
          (Matrix.SpecialLinearGroup.mapGL ℝ M₁ * TauCeti.scaleGL l) • τ := by
        change (TauCeti.scaleGL l)⁻¹ •
          ((Matrix.SpecialLinearGroup.mapGL ℝ
            (gammaMNInfUpper0Transversal M N l hcop Option.none) :
            GL (Fin 2) ℝ) • τ) = _
        rw [← mul_smul, hM₁_spec, mul_assoc, mul_smul, UpperHalfPlane.glScalar_smul]
      rw [hsmul]
      exact (MeromorphicFunction.coe_finitePart (hF _)).symm
  rw [comap_subgroupFunctionFieldNorm_apply_ofQuotient ((l * M) * N) hK inf_le_left
    (gammaMNInfUpper0Transversal M N l hcop)
    (gammaMNInfUpper0Transversal_mem M N l hcop)
    (gammaMNInfUpper0Transversal_bijective M N l hl hcop hneg)
    (gammaMNInfUpper0ScaleComap M N l hlM F) τ val hval]
  rw [Fintype.prod_option, mul_comm]

/-- **Step 2 of the left coprime Kato norm relation (`X(Γ(M, N) ∩ Γ⁰(l)) → X(M, N)`)**:
pushing the Step 1 norm along `X(Γ(M, N) ∩ Γ⁰(l)) → X(M, N)` gives the composite norm of
`katoSiegelCup (l * M) N a₀ a₁` as
`{ Norm(π_l^*(u₁,a₀)), u₂,a₁ } - (l + 1) • katoSiegelCup M N b₀ a₁ + { (-1)^((l+1)*E_c), u₂,a₁ }`.
-/
theorem katoNorm_step2_coprime_GammaUpper0 {M N l : ℕ} [NeZero M] [NeZero N] [NeZero l]
    (hl : l.Prime) (hcop : Nat.Coprime l (M * N))
    (hneg : (-1 : SL(2, ℤ)) ∉ GammaMN M N)
    {c d : ℤ} (hc6 : IsCoprime c 6) (hd6 : IsCoprime d 6) (hcl : Nat.Coprime c.natAbs l)
    (a₀ b₀ a₁ : ℤ) (ha₀l : Nat.Coprime a₀.natAbs l)
    (hb₀ : (l : ℤ) * b₀ ≡ a₀ [ZMOD M])
    (ha₀ : ¬ (M : ℤ) ∣ a₀) (hca₀ : ¬ (M : ℤ) ∣ c * a₀)
    (ha₁ : ¬ (N : ℤ) ∣ a₁) (hda₁ : ¬ (N : ℤ) ∣ d * a₁) :
    let hlM : Nat.Coprime l M := hcop.coprime_dvd_right (dvd_mul_right M N)
    let hK₁ := gamma_mul_le_gammaMN (l * M) N
    let hΔH₁ := gammaMN_mul_le_inf_GammaUpper0_SL M N l
    let hK₂ := hK₁.trans hΔH₁
    let u₁a := gammaMNUnitLeft M N hc6 a₀ ha₀ hca₀
    let u₁a_scaled := Units.map (gammaMNInfUpper0ScaleComap M N l hlM).toMonoidHom u₁a
    let u₂ := gammaMNUnitRight M N hd6 a₁ ha₁ hda₁
    let norm_u₁a := Units.mk0
      (subgroupFunctionFieldNorm inf_le_left u₁a_scaled.val)
      (subgroupFunctionFieldNorm_ne_zero ((l * M) * N) hK₂ inf_le_left u₁a_scaled.ne_zero)
    meromorphicComapMilnorNorm ((l * M) * N) hK₂ inf_le_left
        (meromorphicComapMilnorNorm ((l * M) * N) hK₁ hΔH₁
          (katoSiegelCup (l * M) N hc6 hd6 a₀ a₁
            (not_dvd_mul_left_of_not_dvd ha₀) (not_dvd_mul_left_of_not_dvd hca₀) ha₁ hda₁)) =
      MilnorKTheory.symbol₂ norm_u₁a u₂ -
        (l + 1) • katoSiegelCup M N hc6 hd6 b₀ a₁
          (not_dvd_of_zmod_mul hb₀ ha₀) (not_dvd_mul_of_zmod_mul c hb₀ hca₀) ha₁ hda₁ +
        MilnorKTheory.symbol₂
          (Units.map (algebraMap ℂ (MeromorphicFunction
            ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom
            (((-1 : ℂˣ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2)) ^ (l + 1))) u₂ := by
  intro hlM hK₁ hΔH₁ hK₂ u₁a u₁a_scaled u₂ norm_u₁a
  have hstep1 := katoNorm_step1_coprime hl hcop hneg hc6 hd6 hcl a₀ b₀ a₁ ha₀l hb₀ ha₀ hca₀
    ha₁ hda₁
  dsimp only at hstep1
  rw [hstep1, map_add, map_sub]
  let u₁b := gammaMNUnitLeft M N hc6 b₀
    (not_dvd_of_zmod_mul hb₀ ha₀) (not_dvd_mul_of_zmod_mul c hb₀ hca₀)
  let zsgn : ℂˣ := (-1 : ℂˣ) ^ (c * (c - 1) * ((l : ℤ) - 1) / 2)
  have hidx : (GammaMN M N ⊓ GammaUpper0 l).withCenter.relIndex
      (GammaMN M N).withCenter = l + 1 := by
    let e := Equiv.ofBijective _ (gammaMNInfUpper0Transversal_bijective M N l hl hcop hneg)
    rw [Subgroup.relIndex, Subgroup.index_eq_card, ← Nat.card_congr e, Nat.card_eq_fintype_card,
      Fintype.card_option, Fintype.card_fin]
  have hcomap_unit (x : (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)ˣ) :
      Units.map (gammaMNInfUpper0Comap M N l).toMonoidHom x =
        Units.map (Subgroup.compactifiedQuotientComap
          (Subgroup.map_mono (f := sl2zToPSL2R)
            (inf_le_left : GammaMN M N ⊓ GammaUpper0 l ≤ GammaMN M N))).toMonoidHom x := by
    apply Units.ext
    refine _root_.Subgroup.CompactifiedQuotient.meromorphicFunction_ext fun τ ↦ ?_
    rw [Units.coe_map, Units.coe_map]
    change gammaMNInfUpper0Comap M N l x.val (ofQuotient (Quotient.mk _ τ)) =
      Subgroup.compactifiedQuotientComap _ x.val (ofQuotient (Quotient.mk _ τ))
    rw [gammaMNInfUpper0Comap_apply_ofQuotient, Subgroup.compactifiedQuotientComap_apply,
      Subgroup.compactifiedQuotientMap_ofQuotient]
    rfl
  have hnorm_a :
      meromorphicComapMilnorNorm ((l * M) * N) hK₂ inf_le_left
          (MilnorKTheory.symbol₂ u₁a_scaled
            (Units.map (gammaMNInfUpper0Comap M N l).toMonoidHom u₂)) =
        MilnorKTheory.symbol₂ norm_u₁a u₂ := by
    have hsym := congrArg (fun x ↦ meromorphicComapMilnorNorm ((l * M) * N) hK₂ inf_le_left
      (MilnorKTheory.symbol₂ u₁a_scaled x)) (hcomap_unit u₂)
    exact hsym.trans
      (meromorphicComapMilnorNorm_symbol₂_comap_right ((l * M) * N) hK₂ inf_le_left u₁a_scaled u₂)
  have hnorm_b :
      meromorphicComapMilnorNorm ((l * M) * N) hK₂ inf_le_left
          (MilnorKTheory.symbol₂ (Units.map (gammaMNInfUpper0Comap M N l).toMonoidHom u₁b)
            (Units.map (gammaMNInfUpper0Comap M N l).toMonoidHom u₂)) =
        (l + 1) • katoSiegelCup M N hc6 hd6 b₀ a₁
          (not_dvd_of_zmod_mul hb₀ ha₀) (not_dvd_mul_of_zmod_mul c hb₀ hca₀) ha₁ hda₁ := by
    have hsym := congrArg (fun x ↦ meromorphicComapMilnorNorm ((l * M) * N) hK₂ inf_le_left
      (MilnorKTheory.symbol₂ (Units.map (gammaMNInfUpper0Comap M N l).toMonoidHom u₁b) x))
      (hcomap_unit u₂)
    have hproj := meromorphicComapMilnorNorm_symbol₂_comap_right ((l * M) * N) hK₂ inf_le_left
      (Units.map (gammaMNInfUpper0Comap M N l).toMonoidHom u₁b) u₂
    have hnb :
        Units.mk0 (subgroupFunctionFieldNorm inf_le_left
          (Units.map (gammaMNInfUpper0Comap M N l).toMonoidHom u₁b).val)
          (subgroupFunctionFieldNorm_ne_zero ((l * M) * N) hK₂ inf_le_left
            (Units.map _ u₁b).ne_zero) = u₁b ^ (l + 1) := by
      apply Units.ext
      have hval_b := congrArg Units.val (hcomap_unit u₁b)
      rw [Units.val_mk0, hval_b]
      have hsub :
          (Units.map (Subgroup.compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R)
            (inf_le_left : GammaMN M N ⊓ GammaUpper0 l ≤ GammaMN M N))).toMonoidHom u₁b).val =
            Subgroup.compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) inf_le_left)
              u₁b.val := rfl
      rw [hsub, subgroupFunctionFieldNorm_comap ((l * M) * N) hK₂, hidx, Units.val_pow_eq_pow_val]
    have hpow : MilnorKTheory.symbol₂ (u₁b ^ (l + 1)) u₂ =
        (l + 1) • katoSiegelCup M N hc6 hd6 b₀ a₁
          (not_dvd_of_zmod_mul hb₀ ha₀) (not_dvd_mul_of_zmod_mul c hb₀ hca₀) ha₁ hda₁ :=
      (MilnorKTheory.symbol₂_pow_left u₁b u₂ (l + 1)).trans
        (congrArg ((l + 1) • ·)
          (katoSiegelCup_def M N hc6 hd6 b₀ a₁
            (not_dvd_of_zmod_mul hb₀ ha₀) (not_dvd_mul_of_zmod_mul c hb₀ hca₀) ha₁ hda₁).symm)
    exact hsym.trans (hproj.trans ((congrArg (MilnorKTheory.symbol₂ · u₂) hnb).trans hpow))
  have hnorm_sgn :
      meromorphicComapMilnorNorm ((l * M) * N) hK₂ inf_le_left
          (MilnorKTheory.symbol₂
            (Units.map (algebraMap ℂ (MeromorphicFunction
              ((GammaMN M N ⊓ GammaUpper0 l).map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom
              zsgn)
            (Units.map (gammaMNInfUpper0Comap M N l).toMonoidHom u₂)) =
        MilnorKTheory.symbol₂
          (Units.map (algebraMap ℂ (MeromorphicFunction
            ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)).toMonoidHom
            (zsgn ^ (l + 1))) u₂ := by
    let usgn : (MeromorphicFunction
        ((GammaMN M N ⊓ GammaUpper0 l).map sl2zToPSL2R).CompactifiedQuotient)ˣ :=
      Units.map (algebraMap ℂ _).toMonoidHom zsgn
    have hsym := congrArg (fun x ↦ meromorphicComapMilnorNorm ((l * M) * N) hK₂ inf_le_left
      (MilnorKTheory.symbol₂ usgn x)) (hcomap_unit u₂)
    have hproj := meromorphicComapMilnorNorm_symbol₂_comap_right ((l * M) * N) hK₂ inf_le_left
      usgn u₂
    let fAlg := algebraMap ℂ (MeromorphicFunction
      ((GammaMN M N).map sl2zToPSL2R).CompactifiedQuotient)
    let hinf : GammaMN M N ⊓ GammaUpper0 l ≤ GammaMN M N := inf_le_left
    have hns :
        Units.mk0 (subgroupFunctionFieldNorm hinf usgn.val)
          (subgroupFunctionFieldNorm_ne_zero ((l * M) * N) hK₂ hinf usgn.ne_zero) =
          Units.map fAlg.toMonoidHom (zsgn ^ (l + 1)) := by
      apply Units.ext
      have hcomm :
          (usgn : MeromorphicFunction _) =
            Subgroup.compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hinf)
              (fAlg (zsgn : ℂ)) :=
        (Units.coe_map _ zsgn).trans (AlgHom.commutes _ (zsgn : ℂ)).symm
      rw [Units.val_mk0]
      calc subgroupFunctionFieldNorm hinf usgn.val
          = subgroupFunctionFieldNorm hinf
              (Subgroup.compactifiedQuotientComap (Subgroup.map_mono (f := sl2zToPSL2R) hinf)
                (fAlg (zsgn : ℂ))) := congrArg _ hcomm
        _ = (fAlg (zsgn : ℂ)) ^ (l + 1) := by
            rw [subgroupFunctionFieldNorm_comap ((l * M) * N) hK₂, hidx]
        _ = (Units.map fAlg.toMonoidHom (zsgn ^ (l + 1))).val := by
            rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
              Units.val_pow_eq_pow_val, map_pow]
    exact hsym.trans (hproj.trans (congrArg (MilnorKTheory.symbol₂ · u₂) hns))
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) hnorm_a hnorm_b) hnorm_sgn

private theorem katoNorm_levelThreeNine_witness :
    let hc : IsCoprime (5 : ℤ) 6 := ⟨-1, 1, by norm_num⟩
    let ha : ¬ (3 : ℤ) ∣ 1 := by decide
    let hca : ¬ (3 : ℤ) ∣ 5 * 1 := by decide
    let D := TauCeti.cuspDatumInftyGamma 3
    let E : ((GammaMN 3 3).map sl2zToPSL2R).CuspDatum :=
      { cusp := D.cusp, scaling := D.scaling, width := D.width, width_pos := D.width_pos,
        scaling_mul_generator_mul_inv := D.scaling_mul_generator_mul_inv,
        generator := ⟨D.generator.1,
          Subgroup.map_mono (f := sl2zToPSL2R) (GammaMN_self 3).ge D.generator.2⟩
        zpowers_generator := by
          have heq : (GammaMN 3 3).map sl2zToPSL2R =
              (_root_.CongruenceSubgroup.Gamma 3).map sl2zToPSL2R := congrArg _ (GammaMN_self 3)
          ext ⟨x, hx⟩
          simp only [Subgroup.mem_zpowers_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff]
          have h := SetLike.ext_iff.mp D.zpowers_generator ⟨x, heq ▸ hx⟩
          simpa [Subgroup.mem_zpowers_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff] using h }
    let normCup := meromorphicComapMilnorNorm (3 * (3 * 3))
      (gamma_mul_le_gammaMN 3 (3 * 3))
      (GammaMN_le_GammaMN_of_dvd (dvd_refl 3) (dvd_mul_left 3 3))
      (katoSiegelCup 3 (3 * 3) hc hc 1 1 ha hca
        (not_dvd_mul_left_of_not_dvd ha) (not_dvd_mul_left_of_not_dvd hca))
    normCup = katoSiegelCup 3 3 hc hc 1 1 ha hca ha hca ∧
      cuspLogRegulator E normCup = 24 * Real.log 3 ∧
      cuspLogRegulator E normCup ≠ 0 := by
  intro hc ha hca D E normCup
  have hneg : (-1 : SL(2, ℤ)) ∉ GammaMN 3 3 := by rw [neg_one_mem_GammaMN_iff]; decide
  have hnorm : normCup = katoSiegelCup 3 3 hc hc 1 1 ha hca ha hca :=
    katoNorm_right_of_dvd_of_even_sign (dvd_refl 3) (by decide) hneg hc hc (by decide)
      (Or.inl ⟨1, by decide⟩) 1 1 (by decide) ha hca ha hca
  have hcalc := cuspLogRegulator_katoSiegelCup_infty_eval (M := 3) (N := 3) E
    (TauCeti.cuspDatumInftyGamma_scaling 3) hc hc (by decide) (by decide) ha hca ha hca
  have hfract53 : Int.fract ((((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) = 2 / 3 :=
    Int.fract_eq_iff.mpr ⟨by norm_num, by norm_num, 1, by norm_num⟩
  have hord : -((E.width / 2) * (((5 : ℤ).natAbs ^ 2 : ℝ) *
      bernoulliFun 2 (((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) -
      bernoulliFun 2 (Int.fract ((((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))))) = 2 := by
    rw [TauCeti.cuspDatumInftyGamma_width 3, hfract53, bernoulliFun_two, bernoulliFun_two]
    norm_num
  have hsin5 : Real.sin (Real.pi * (((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) =
      -(Real.sqrt 3 / 2) := by
    rw [show Real.pi * (((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) = 2 * Real.pi - Real.pi / 3 by
      push_cast; ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]
  have hlog : Real.log ((2 * |Real.sin (Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))|) ^
        ((5 : ℤ).natAbs ^ 2) /
      (2 * |Real.sin (Real.pi * (((5 : ℤ) * 1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ))|)) =
      12 * Real.log 3 := by
    rw [show Real.sin (Real.pi * ((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ)) = Real.sqrt 3 / 2 by
        simp [Real.sin_pi_div_three], hsin5, abs_neg, abs_of_nonneg (by positivity),
      show (2 : ℝ) * (Real.sqrt 3 / 2) = Real.sqrt 3 by ring,
      show (5 : ℤ).natAbs ^ 2 = 25 by decide,
      pow_succ, mul_div_cancel_right₀ _ (by positivity), Real.log_pow,
      Real.log_sqrt (by norm_num)]
    push_cast; ring
  have hreg : cuspLogRegulator E normCup = 24 * Real.log 3 := by
    rw [hnorm, hcalc, hord, hlog]; ring
  exact ⟨hnorm, hreg, by rw [hreg]; have := Real.log_pos (by norm_num : (1 : ℝ) < 3); linarith⟩

private theorem katoNorm_levelThreeSix_witness :
    let hc : IsCoprime (5 : ℤ) 6 := ⟨-1, 1, by norm_num⟩
    let ha : ¬ (3 : ℤ) ∣ 1 := by decide
    let hca : ¬ (3 : ℤ) ∣ 5 * 1 := by decide
    meromorphicComapMilnorNorm (3 * (2 * 3))
        (gamma_mul_le_gammaMN 3 (2 * 3))
        (GammaMN_le_GammaMN_of_dvd (dvd_refl 3) (dvd_mul_left 3 2))
        (katoSiegelCup 3 (2 * 3) hc hc 1 1 ha hca
          (not_dvd_mul_left_of_not_dvd ha) (not_dvd_mul_left_of_not_dvd hca)) = 0 := by
  intro hc ha hca
  have hneg : (-1 : SL(2, ℤ)) ∉ GammaMN 3 3 := by rw [neg_one_mem_GammaMN_iff]; decide
  exact katoNorm_right_coprime_eq_zero Nat.prime_two (by decide) hneg hc hc (by decide)
    (Or.inr (by decide)) (Or.inr ⟨5, by norm_num⟩) 1 1 (by decide) ha hca ha hca

end

end PaperLib.NumberTheory.ModularForms
