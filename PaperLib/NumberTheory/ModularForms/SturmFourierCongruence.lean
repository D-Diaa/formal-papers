/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ModularForms.CongruenceValenceOrder
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.NumberTheory.ModularForms.Integral.Basic
public import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.ModularForms.GaloisProd
import TauCeti.NumberTheory.ModularForms.Norm.Trace
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Order
import TauCeti.RingTheory.PowerSeries.SubringCoeff

/-!
# Sturm's Fourier Congruence Theorem over Noetherian Domains and Number-Field DVRs

This module proves Sturm's congruence theorem for holomorphic modular forms on arbitrary
finite-index subgroups `Γ ≤ SL(2, ℤ)` under standard Lean axioms, building on the projective
index and Sturm bound framework of `CongruenceValenceOrder`.

We proceed in four stages:

1. **Level-one integral basis and ideal congruence**: We construct the triangular `ℤ`-integral
   basis `levelOneIntegralBasisForm` of `M_M(SL(2, ℤ))` using products `Δ^j E₄^a E₆^b` and deduce
   that for any commutative ring `R`, ring homomorphism `ι : R →+* ℂ`, and ideal `I : Ideal R`,
   vanishing of the first `⌊M / 12⌋ + 1` Fourier coefficients of `f ∈ M_M(SL(2, ℤ))` modulo `I`
   forces all Fourier coefficients of `f` to lie in `ι '' I`.
2. **Galois-product expansion, Noetherian scaling, and general Sturm congruence**: We prove the
   exact power-series identity relating `qExpansion 1 (galoisProd w f)` to the rotated factors of
   `qExpansion w f`, deduce preservation of integrality and leading mod-`𝔭` vanishing order,
   establish a Noetherian scaling lemma into valuation subrings of `ℂ`, and combine these with the
   norm map `ModularForm.norm 𝒮ℒ` and `squareWithCenter` to prove `sturm_congruence_noetherian`
   for every Noetherian integral domain `(R, 𝔭)` and every finite-index subgroup `Γ ≤ SL(2, ℤ)`
   regular at `∞`.
3. **Number-field DVRs and congruence subgroups `Γ₀(N)`, `Γ₁(N)`**: We specialize to the discrete
   valuation rings `𝓞_{K, (𝔭)}` of number fields `K`, deducing single-form and two-form
   congruences with explicit bounds for `Γ₀(N)` and `Γ₁(N)`.
4. **Instantiated witnesses**: We derive Ramanujan's congruence `τ(n) ≡ σ₁₁(n) (mod 691)` for all
   `n ≥ 1` directly from the two coefficients `n = 0, 1` (`B(12, SL(2, ℤ)) = 1`), instantiate the
   number-field DVR theorem at `(ℚ, (691))`, and verify mod-`p` nonvanishing of
   `η(τ)² η(11τ)² ∈ S₂(Γ₀(11))`.
-/

public section

open Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups Modular Real Topology Manifold Pointwise

namespace PaperLib.ModularForm

/-! ### Section 1: Level-one integral basis and Sturm congruence for arbitrary ideals -/

private lemma levelOneBasis_weight_eq (M j : ℕ) (hM : Even M) (hj : 12 * j ≤ M)
    (h2 : M - 12 * j ≠ 2) :
    let r := M - 12 * j
    let b := if r % 4 = 0 then 0 else 1
    let a := (r - 6 * b) / 4
    ((j : ℕ) * (12 : ℤ) + ((a : ℕ) * (4 : ℤ) + (b : ℕ) * (6 : ℤ))) = (M : ℤ) := by
  dsimp only; obtain ⟨m, rfl⟩ := hM; split_ifs <;> omega

/-- An explicit `ℤ`-integral basis element `Δ^j · E₄^a · E₆^b` of `M_M(SL(2, ℤ))` with leading
term `q^j`, defined for every even `M` and `j` with `12 * j ≤ M` and `M - 12 * j ≠ 2`. -/
noncomputable def levelOneIntegralBasisForm (M j : ℕ) (hM : Even M) (hj : 12 * j ≤ M)
    (h2 : M - 12 * j ≠ 2) : ModularForm 𝒮ℒ (M : ℤ) :=
  let r := M - 12 * j
  let b := if r % 4 = 0 then 0 else 1
  let a := (r - 6 * b) / 4
  ModularForm.mcast (levelOneBasis_weight_eq M j hM hj h2)
    (((CuspForm.toModularFormₗ CuspForm.discriminant).pow j).mul
      ((E₄.pow a).mul (E₆.pow b)))

private lemma one_mem_strictPeriods_SL2Z :
    (1 : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_SL2Z]; exact AddSubgroup.mem_zmultiples 1

/-- The `q`-expansion of `levelOneIntegralBasisForm` as a product of powers of `Δ`, `E₄`, `E₆`. -/
theorem levelOneIntegralBasisForm_qExpansion (M j : ℕ) (hM : Even M) (hj : 12 * j ≤ M)
    (h2 : M - 12 * j ≠ 2) :
    let r := M - 12 * j
    let b := if r % 4 = 0 then 0 else 1
    let a := (r - 6 * b) / 4
    qExpansion 1 (levelOneIntegralBasisForm M j hM hj h2) =
      qExpansion 1 ModularForm.discriminant ^ j *
        (qExpansion 1 E₄ ^ a * qExpansion 1 E₆ ^ b) := by
  dsimp only; rw [levelOneIntegralBasisForm]
  change qExpansion 1
      ((((CuspForm.toModularFormₗ CuspForm.discriminant).pow j).mul
        ((E₄.pow _).mul (E₆.pow _))) : ℍ → ℂ) = _
  rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL2Z,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL2Z,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL2Z,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL2Z,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL2Z]
  rfl

private lemma powerSeries_coeff_mem_subring_mul {R : Subring ℂ} {P Q : PowerSeries ℂ}
    (hP : ∀ n, P.coeff n ∈ R) (hQ : ∀ n, Q.coeff n ∈ R) (n : ℕ) : (P * Q).coeff n ∈ R := by
  rw [PowerSeries.coeff_mul]; exact R.sum_mem fun x _ ↦ R.mul_mem (hP x.1) (hQ x.2)

private lemma powerSeries_coeff_mem_subring_pow {R : Subring ℂ} {P : PowerSeries ℂ}
    (hP : ∀ n, P.coeff n ∈ R) (k : ℕ) : ∀ n, (P ^ k).coeff n ∈ R := by
  induction k with
  | zero => intro n; rw [pow_zero,
    PowerSeries.coeff_one]; split_ifs <;> [exact R.one_mem; exact R.zero_mem]
  | succ k ih => intro n; rw [pow_succ]; exact powerSeries_coeff_mem_subring_mul ih hP n

private lemma qExpansion_E₄_coeff_zero : (qExpansion 1 E₄).coeff 0 = 1 := by
  rw [TauCeti.ModularForm.qExpansion_E₄_eq, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_one, map_mul,
    TauCeti.constantCoeff_divisorSumSeries, mul_zero, add_zero, map_one]

private lemma qExpansion_E₆_coeff_zero : (qExpansion 1 E₆).coeff 0 = 1 := by
  rw [TauCeti.ModularForm.qExpansion_E₆_eq, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff, map_sub, map_one, map_mul,
    TauCeti.constantCoeff_divisorSumSeries, mul_zero, sub_zero, map_one]

private lemma exists_E₆_qExpansion_coeff_eq_intCast (n : ℕ) :
    ∃ z : ℤ, (qExpansion 1 E₆).coeff n = z := by
  rw [TauCeti.ModularForm.qExpansion_E₆_eq, PowerSeries.coeff_map]; exact ⟨_, rfl⟩

/-- Every Fourier coefficient of `levelOneIntegralBasisForm` is an integer. -/
theorem levelOneIntegralBasisForm_qExpansion_int (M j : ℕ) (hM : Even M) (hj : 12 * j ≤ M)
    (h2 : M - 12 * j ≠ 2) (n : ℕ) :
    ∃ z : ℤ, (qExpansion 1 (levelOneIntegralBasisForm M j hM hj h2)).coeff n = z := by
  have hmem : (qExpansion 1 (levelOneIntegralBasisForm M j hM hj h2)).coeff n ∈
      (Int.castRingHom ℂ).range := by
    rw [levelOneIntegralBasisForm_qExpansion]
    refine powerSeries_coeff_mem_subring_mul
      (powerSeries_coeff_mem_subring_pow (fun m ↦ ?_) _)
      (powerSeries_coeff_mem_subring_mul
        (powerSeries_coeff_mem_subring_pow (fun m ↦ ?_) _)
        (powerSeries_coeff_mem_subring_pow (fun m ↦ ?_) _)) n
    · obtain ⟨z, hz⟩ := TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast m
      exact ⟨z, hz.symm⟩
    · obtain ⟨z, hz⟩ := TauCeti.ModularForm.exists_E₄_qExpansion_coeff_eq_intCast m
      exact ⟨z, hz.symm⟩
    · obtain ⟨z, hz⟩ := exists_E₆_qExpansion_coeff_eq_intCast m
      exact ⟨z, hz.symm⟩
  obtain ⟨z, hz⟩ := hmem; exact ⟨z, hz.symm⟩

private lemma powerSeries_pow_coeff_of_lt {P : PowerSeries ℂ} (h0 : P.coeff 0 = 0) :
    ∀ k i : ℕ, i < k → (P ^ k).coeff i = 0 := by
  intro k; induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi; rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    rcases eq_or_ne x.2 0 with hx2 | hx2
    · rw [hx2, h0, mul_zero]
    · rw [ih x.1 (by omega), zero_mul]

private lemma powerSeries_pow_coeff_self {P : PowerSeries ℂ} (h0 : P.coeff 0 = 0)
    (h1 : P.coeff 1 = 1) : ∀ k : ℕ, (P ^ k).coeff k = 1 := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (k, 1)]
    · rw [ih, h1, mul_one]
    · intro x hx hne; rw [Finset.mem_antidiagonal] at hx
      rcases eq_or_ne x.2 0 with hx2 | hx2
      · rw [hx2, h0, mul_zero]
      · have hlt : x.1 < k := by
          by_contra hge; exact hne (Prod.ext (by omega) (by omega))
        rw [powerSeries_pow_coeff_of_lt h0 k x.1 hlt, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (show (k, 1).1 + (k, 1).2 = k + 1 from rfl)) hmem

/-- The `i`-th Fourier coefficient of `levelOneIntegralBasisForm M j` vanishes for `i < j`. -/
theorem levelOneIntegralBasisForm_qExpansion_coeff_of_lt (M j : ℕ) (hM : Even M)
    (hj : 12 * j ≤ M) (h2 : M - 12 * j ≠ 2) {i : ℕ} (hi : i < j) :
    (qExpansion 1 (levelOneIntegralBasisForm M j hM hj h2)).coeff i = 0 := by
  rw [levelOneIntegralBasisForm_qExpansion, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [powerSeries_pow_coeff_of_lt TauCeti.ModularForm.discriminant_qExpansion_coeff_zero j x.1
    (by omega), zero_mul]

/-- The `j`-th Fourier coefficient of `levelOneIntegralBasisForm M j` equals `1`. -/
theorem levelOneIntegralBasisForm_qExpansion_coeff_self (M j : ℕ) (hM : Even M)
    (hj : 12 * j ≤ M) (h2 : M - 12 * j ≠ 2) :
    (qExpansion 1 (levelOneIntegralBasisForm M j hM hj h2)).coeff j = 1 := by
  rw [levelOneIntegralBasisForm_qExpansion, PowerSeries.coeff_mul, Finset.sum_eq_single (j, 0)]
  · rw [powerSeries_pow_coeff_self TauCeti.ModularForm.discriminant_qExpansion_coeff_zero
      ModularForm.discriminant_qExpansion_coeff_one j, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff, qExpansion_E₄_coeff_zero,
      qExpansion_E₆_coeff_zero, one_pow, one_pow, mul_one]
  · intro x hx hne; rw [Finset.mem_antidiagonal] at hx
    have hlt : x.1 < j := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
    rw [powerSeries_pow_coeff_of_lt TauCeti.ModularForm.discriminant_qExpansion_coeff_zero
      j x.1 hlt, zero_mul]
  · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (add_zero j)) hmem

private lemma mem_image_ideal_sum {R : Type*} [CommRing R] (ι : R →+* ℂ) (I : Ideal R)
    {α : Type} (s : Finset α) (g : α → ℂ) (hg : ∀ x ∈ s, g x ∈ ι '' (I : Set R)) :
    (∑ x ∈ s, g x) ∈ ι '' (I : Set R) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, I.zero_mem, map_zero ι⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨r₁, hr₁, h1⟩ := hg a (Finset.mem_insert_self a s)
    obtain ⟨r₂, hr₂, h2⟩ := ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)
    exact ⟨r₁ + r₂, I.add_mem hr₁ hr₂, by rw [map_add, h1, h2]⟩

/-- **Level-one Sturm congruence for arbitrary ideals**: if `f ∈ M_M(SL(2, ℤ))` has Fourier
coefficients in `ι '' I` up to `projectiveSturmBound M ⊤ = ⌊M / 12⌋`, then every Fourier
coefficient of `f` lies in `ι '' I`. -/
theorem levelOne_sturm_congruence_of_ideal {R : Type*} [CommRing R] (ι : R →+* ℂ)
    (I : Ideal R) {M : ℤ} (f : ModularForm 𝒮ℒ M)
    (hcoeff : ∀ n ≤ projectiveSturmBound M ⊤, (qExpansion 1 f).coeff n ∈ ι '' (I : Set R)) :
    ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ ι '' (I : Set R) := by
  by_cases hMneg : M < 0
  · intro n; rw [ModularForm.isZero_of_neg_weight hMneg f, FunLike.coe_zero,
      UpperHalfPlane.qExpansion_zero, map_zero]
    exact ⟨0, I.zero_mem, map_zero ι⟩
  lift M to ℕ using (not_lt.mp hMneg)
  by_cases hMeven : Even M
  · set d : ℕ := if M % 12 = 2 then M / 12 else M / 12 + 1
    by_cases hd0 : d = 0
    · have hM2 : M = 2 := by dsimp only [d] at hd0; split_ifs at hd0; omega
      subst hM2
      have hf0 : f = 0 := rank_zero_iff_forall_zero.mp ModularForm.levelOne_weight_two_rank_zero f
      intro n; rw [hf0, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero]
      exact ⟨0, I.zero_mem, map_zero ι⟩
    have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
    have hdj : ∀ j : Fin d, 12 * j.1 ≤ M ∧ M - 12 * j.1 ≠ 2 := fun j ↦ by
      have hj := j.2; dsimp only [d] at hj; split_ifs at hj <;> omega
    let h : Fin d → ModularForm 𝒮ℒ (M : ℤ) := fun j ↦
      levelOneIntegralBasisForm M j.1 hMeven (hdj j).1 (hdj j).2
    have hqLinear : ∀ (c : Fin d → ℂ) (k : ℕ),
        (qExpansion 1 (∑ j : Fin d, c j • h j : ModularForm 𝒮ℒ (M : ℤ))).coeff k =
          ∑ j : Fin d, c j * (qExpansion 1 (h j)).coeff k := fun c k ↦ by
      have hmap := map_sum (TauCeti.ModularForm.qExpansionLinearMap one_pos
        one_mem_strictPeriods_SL2Z (M : ℤ)) (fun j ↦ c j • h j) Finset.univ
      simp only [TauCeti.ModularForm.qExpansionLinearMap_apply, map_smul] at hmap
      rw [hmap, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [PowerSeries.coeff_smul, smul_eq_mul]
    have hlin : LinearIndependent ℂ h := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      suffices ∀ k : ℕ, ∀ hk : k < d, c ⟨k, hk⟩ = 0 from fun j ↦ this j.1 j.2
      intro k; induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        have hsum := congrArg (fun g : ModularForm 𝒮ℒ (M : ℤ) ↦ (qExpansion 1 g).coeff k) hc
        rw [hqLinear, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero,
          Finset.sum_eq_single ⟨k, hk⟩] at hsum
        · rwa [levelOneIntegralBasisForm_qExpansion_coeff_self, mul_one] at hsum
        · intro j _ hne
          rcases lt_or_gt_of_ne (fun heq ↦ hne (Fin.ext heq)) with hlt | hgt
          · rw [ih j.1 hlt j.2, zero_mul]
          · rw [levelOneIntegralBasisForm_qExpansion_coeff_of_lt _ _ _ _ _ hgt, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hfinrank : Module.finrank ℂ (ModularForm 𝒮ℒ (M : ℤ)) = Fintype.card (Fin d) := by
      rw [Fintype.card_fin]
      have hrank := ModularForm.dimension_level_one M hMeven
      have hmod_iff : M ≡ 2 [MOD 12] ↔ M % 12 = 2 := by simp [Nat.ModEq]
      simp only [hmod_iff] at hrank
      have hrank' : Module.rank ℂ (ModularForm 𝒮ℒ (M : ℤ)) = (d : Cardinal) := by
        dsimp only [d]; split_ifs at hrank ⊢ <;> simpa using hrank
      exact Module.finrank_eq_of_rank_eq hrank'
    let B : Module.Basis (Fin d) ℂ (ModularForm 𝒮ℒ (M : ℤ)) :=
      basisOfLinearIndependentOfCardEqFinrank hlin hfinrank.symm
    have hf_repr : f = ∑ j : Fin d, B.repr f j • h j := by
      convert (B.sum_repr f).symm using 2 with j; simp [B]
    have hmem_mul_int : ∀ {x : ℂ} (z : ℤ), x ∈ ι '' (I : Set R) →
        x * (z : ℂ) ∈ ι '' (I : Set R) := by
      rintro _ z ⟨a, ha, rfl⟩
      exact ⟨a * (z : R), I.mul_mem_right (z : R) ha, by rw [map_mul, map_intCast]⟩
    have hrepr_mem : ∀ k : ℕ, ∀ hk : k < d, B.repr f ⟨k, hk⟩ ∈ ι '' (I : Set R) := by
      intro k; induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        have hfk : (qExpansion 1 f).coeff k =
            ∑ j : Fin d, B.repr f j * (qExpansion 1 (h j)).coeff k := by
          conv_lhs => rw [hf_repr]
          exact hqLinear (fun j ↦ B.repr f j) k
        have hsplit : ∑ j : Fin d, B.repr f j * (qExpansion 1 (h j)).coeff k =
            B.repr f ⟨k, hk⟩ +
              ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < k),
                B.repr f j * (qExpansion 1 (h j)).coeff k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk⟩ : Fin d)),
            levelOneIntegralBasisForm_qExpansion_coeff_self, mul_one]
          congr 1
          refine (Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)).symm
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_erase.mpr
              ⟨fun heq ↦ by have hval : j.1 = k := congrArg Fin.val heq; omega, Finset.mem_univ j⟩
          · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            have hgt : k < j.1 := lt_of_le_of_ne hnot (fun heq ↦ hj (Fin.ext heq.symm))
            rw [levelOneIntegralBasisForm_qExpansion_coeff_of_lt _ _ _ _ _ hgt, mul_zero]
        have hkle : k ≤ projectiveSturmBound (M : ℤ) ⊤ := by
          rw [projectiveSturmBound_def, projectiveIndex_top, Nat.cast_one, mul_one,
            Int.toNat_natCast]
          dsimp only [d] at hk; split_ifs at hk <;> omega
        rw [eq_sub_of_add_eq (hsplit.symm.trans hfk.symm)]
        obtain ⟨r₁, hr₁, h1⟩ := hcoeff k hkle
        obtain ⟨r₂, hr₂, h2⟩ := mem_image_ideal_sum ι I
          (Finset.univ.filter (fun j : Fin d ↦ j.1 < k))
          (fun j ↦ B.repr f j * (qExpansion 1 (h j)).coeff k) fun j hj ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          obtain ⟨z, hz⟩ := levelOneIntegralBasisForm_qExpansion_int M j.1 hMeven (hdj j).1
            (hdj j).2 k
          rw [hz]; exact hmem_mul_int z (ih j.1 hj j.2)
        exact ⟨r₁ - r₂, I.sub_mem hr₁ hr₂, by rw [map_sub, h1, h2]⟩
    intro n
    have hfn : (qExpansion 1 f).coeff n =
        ∑ j : Fin d, B.repr f j * (qExpansion 1 (h j)).coeff n := by
      conv_lhs => rw [hf_repr]
      exact hqLinear (fun j ↦ B.repr f j) n
    rw [hfn]
    refine mem_image_ideal_sum ι I _ _ fun j _ ↦ ?_
    obtain ⟨z, hz⟩ := levelOneIntegralBasisForm_qExpansion_int M j.1 hMeven (hdj j).1 (hdj j).2 n
    rw [hz]; exact hmem_mul_int z (hrepr_mem j.1 j.2)
  · have hModd : Odd (M : ℤ) := by
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hMeven; exact ⟨(k : ℤ), by exact_mod_cast hk⟩
    intro n; rw [ModularForm.levelOne_odd_weight_eq_zero hModd f, FunLike.coe_zero,
      UpperHalfPlane.qExpansion_zero, map_zero]
    exact ⟨0, I.zero_mem, map_zero ι⟩

/-! ### Section 2: Galois-product expansion, valuation scaling, and general Sturm congruence -/

/-- The projective cusp width of `Γ ≤ SL(2, ℤ)` at `∞`, namely the integer cusp width of
`Γ.withCenter = Γ · {±I}`. -/
noncomputable def projectiveWidthInfty (Γ : Subgroup SL(2, ℤ)) : ℕ :=
  TauCeti.Subgroup.integerCuspWidth (Γ.withCenter.map (mapGL ℝ))

/-- Unfolding lemma for `projectiveWidthInfty`. -/
theorem projectiveWidthInfty_def (Γ : Subgroup SL(2, ℤ)) :
    projectiveWidthInfty Γ = TauCeti.Subgroup.integerCuspWidth (Γ.withCenter.map (mapGL ℝ)) := by
  rfl

/-- Every finite-index subgroup of `SL(2, ℤ)` has strictly positive projective width at `∞`. -/
theorem projectiveWidthInfty_pos (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    0 < projectiveWidthInfty Γ := TauCeti.Subgroup.integerCuspWidth_pos

/-- The projective width of `SL(2, ℤ)` at `∞` is `1`. -/
@[simp]
theorem projectiveWidthInfty_top : projectiveWidthInfty (⊤ : Subgroup SL(2, ℤ)) = 1 := by
  have htop : ((⊤ : Subgroup SL(2, ℤ)).withCenter.map (mapGL ℝ)) = 𝒮ℒ := by
    rw [Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr (Subgroup.mem_top _))]
    ext g; simp [MonoidHom.mem_range]
  rw [projectiveWidthInfty_def, htop]
  exact Nat.dvd_one.mp (TauCeti.Subgroup.natCast_mem_strictPeriods_iff.mp
    (by rw [Nat.cast_one]; exact one_mem_strictPeriods_SL2Z))

/-- The projective width of `Γ₀(N)` at `∞` is `1`. -/
@[simp]
theorem projectiveWidthInfty_Gamma0 (N : ℕ) :
    projectiveWidthInfty (CongruenceSubgroup.Gamma0 N) = 1 := by
  have hwc : (CongruenceSubgroup.Gamma0 N).withCenter = CongruenceSubgroup.Gamma0 N :=
    Subgroup.withCenter_eq_self_iff.mpr
      (center_le_iff_neg_one_mem.mpr CongruenceSubgroup.neg_one_mem_Gamma0)
  rw [projectiveWidthInfty_def, hwc]
  exact Nat.dvd_one.mp (TauCeti.Subgroup.natCast_mem_strictPeriods_iff.mp
    (by rw [Nat.cast_one]; exact TauCeti.one_mem_strictPeriods_Gamma0_map N))

/-- The projective width of `Γ₁(N)` at `∞` is `1`. -/
@[simp]
theorem projectiveWidthInfty_Gamma1 (N : ℕ) :
    projectiveWidthInfty (CongruenceSubgroup.Gamma1 N) = 1 := by
  rw [projectiveWidthInfty_def]
  have h1 : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma1 N).withCenter.map (mapGL ℝ)).strictPeriods :=
    Subgroup.mem_strictPeriods_iff.mpr (Subgroup.map_mono (Subgroup.le_withCenter _)
      (Subgroup.mem_strictPeriods_iff.mp (TauCeti.one_mem_strictPeriods_Gamma1_map N)))
  exact Nat.dvd_one.mp
    (TauCeti.Subgroup.natCast_mem_strictPeriods_iff.mp (by rw [Nat.cast_one]; exact h1))

private lemma analyticAt_cuspFunction_shift_sub_nat {w : ℕ} (hw : 0 < w) {f : ℍ → ℂ}
    (hf_per : Function.Periodic (f ∘ ofComplex) (w : ℝ))
    (hf_bdd : IsBoundedAtImInfty f) (hf_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (j : ℕ) :
    AnalyticAt ℂ (cuspFunction (w : ℝ) (fun τ : ℍ ↦ f (ofComplex ((τ : ℂ) - (j : ℕ))))) 0 := by
  refine analyticAt_cuspFunction_zero (by exact_mod_cast hw) ?_ ?_ ?_
  · refine TauCeti.UpperHalfPlane.periodic_comp_ofComplex_iff.mpr fun τ ↦ ?_
    have harg : (((w : ℝ) +ᵥ τ : ℍ) : ℂ) - (j : ℕ) = ((τ : ℂ) - (j : ℕ)) + (w : ℝ) := by
      rw [coe_vadd]; ring
    change f (ofComplex ((((w : ℝ) +ᵥ τ : ℍ) : ℂ) - (j : ℕ))) = f (ofComplex ((τ : ℂ) - (j : ℕ)))
    rw [harg]; exact hf_per ((τ : ℂ) - (j : ℕ))
  · have hfo : DifferentiableOn ℂ (f ∘ ofComplex) {z | 0 < z.im} :=
      UpperHalfPlane.mdifferentiable_iff.mp hf_mdiff
    intro τ; rw [UpperHalfPlane.mdifferentiableAt_iff]
    have hτj : 0 < ((τ : ℂ) - (j : ℕ)).im := by simp [τ.im_pos]
    refine DifferentiableAt.congr_of_eventuallyEq
      (((hfo ((τ : ℂ) - (j : ℕ)) hτj).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hτj)).comp (τ : ℂ)
        ((differentiableAt_id (𝕜 := ℂ)).sub (differentiableAt_const (c := (j : ℂ))))) ?_
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, Pi.sub_apply, id_eq]
  · refine hf_bdd.comp_tendsto ?_
    simp only [atImInfty, Filter.tendsto_comap_iff, Function.comp_def]
    refine Filter.tendsto_comap.congr' (.of_forall fun τ ↦ ?_)
    have him : 0 < ((τ : ℂ) - (j : ℕ)).im := by simp [τ.im_pos]
    simp [ofComplex_apply_of_im_pos him]

private lemma qExpansion_shift_sub_nat {w : ℕ} (hw : 0 < w) {f : ℍ → ℂ}
    (hf_per : Function.Periodic (f ∘ ofComplex) (w : ℝ))
    (hf_bdd : IsBoundedAtImInfty f) (hf_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (j : ℕ) :
    qExpansion (w : ℝ) (fun τ : ℍ ↦ f (ofComplex ((τ : ℂ) - (j : ℕ)))) =
      PowerSeries.rescale (Complex.exp (-2 * Real.pi * Complex.I / (w : ℂ)) ^ j)
        (qExpansion (w : ℝ) f) := by
  have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast hw
  have hζj : Complex.exp (-2 * Real.pi * Complex.I / (w : ℂ)) ^ j =
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / (w : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hg_ana := analyticAt_cuspFunction_shift_sub_nat hw hf_per hf_bdd hf_mdiff j
  ext m; rw [PowerSeries.coeff_rescale]; symm
  refine TauCeti.UpperHalfPlane.qExpansion_coeff_unique
    (c := fun n ↦ (Complex.exp (-2 * Real.pi * Complex.I / (w : ℂ)) ^ j) ^ n *
      (qExpansion (w : ℝ) f).coeff n) hwR hg_ana (fun τ ↦ ?_) m
  have him : 0 < ((τ : ℂ) - (j : ℕ)).im := by simp [τ.im_pos]
  let τj : ℍ := ⟨(τ : ℂ) - (j : ℕ), him⟩
  have hsum := UpperHalfPlane.hasSum_qExpansion hwR hf_per hf_mdiff hf_bdd τj
  rw [show ofComplex ((τ : ℂ) - (j : ℕ)) = τj by
    apply UpperHalfPlane.ext; simp [τj, ofComplex_apply_of_im_pos him]]
  refine hsum.congr_fun fun n ↦ ?_
  have hq : Function.Periodic.qParam (w : ℝ) (τj : ℂ) =
      Function.Periodic.qParam (w : ℝ) (τ : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I / (w : ℂ)) ^ j := by
    rw [hζj]; simpa [τj] using TauCeti.Periodic.qParam_sub (h := (w : ℝ)) (τ : ℂ) (j : ℕ)
  rw [hq, mul_pow, smul_eq_mul, smul_eq_mul]; ring

private lemma analyticAt_cuspFunction_finset_prod {h : ℝ} {ι : Type*} (s : Finset ι)
    (g : ι → ℍ → ℂ) (hg : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction h (g i)) 0) :
    AnalyticAt ℂ (cuspFunction h (fun τ ↦ ∏ i ∈ s, g i τ)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun τ ↦ ∏ i ∈ (∅ : Finset ι), g i τ) = (1 : ℍ → ℂ) by ext; simp,
      TauCeti.UpperHalfPlane.cuspFunction_one h]
    exact analyticAt_const
  | @insert b t hb iht =>
    have hbt : (fun τ ↦ ∏ i ∈ insert b t, g i τ) = g b * (fun τ ↦ ∏ i ∈ t, g i τ) := by
      ext τ; simp [Finset.prod_insert hb]
    rw [hbt]
    have hgb := hg b (Finset.mem_insert_self b t)
    have hgt := iht fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact (hgb.mul hgt).congr
      ((TauCeti.UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt
        (TauCeti.UpperHalfPlane.cuspFunction_map₂_eventuallyEq (· * ·) (g b)
          (fun τ ↦ ∏ i ∈ t, g i τ)) (hgb.continuousAt.mul hgt.continuousAt)).symm)

private lemma qExpansion_finset_prod {h : ℝ} {ι : Type*} (s : Finset ι) (g : ι → ℍ → ℂ)
    (hg : ∀ i ∈ s, AnalyticAt ℂ (cuspFunction h (g i)) 0) :
    qExpansion h (fun τ ↦ ∏ i ∈ s, g i τ) = ∏ i ∈ s, qExpansion h (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]; change qExpansion h (1 : ℍ → ℂ) = 1
    ext n; rw [UpperHalfPlane.qExpansion_coeff, TauCeti.UpperHalfPlane.cuspFunction_one]
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.succ_ne_zero n)]
      have h0 : iteratedDeriv (n + 1) (1 : ℂ → ℂ) 0 = 0 := by
        change iteratedDeriv (n + 1) (fun _ : ℂ ↦ (1 : ℂ)) 0 = 0
        rw [iteratedDeriv_succ', deriv_const']
        change iteratedDeriv n 0 0 = 0; rw [iteratedDeriv_const_zero]
      rw [h0, mul_zero]
  | @insert a s ha ih =>
    have hprod_eq : (fun τ ↦ ∏ i ∈ insert a s, g i τ) = g a * (fun τ ↦ ∏ i ∈ s, g i τ) := by
      ext τ; simp [Finset.prod_insert ha]
    rw [hprod_eq, UpperHalfPlane.qExpansion_mul (hg a (Finset.mem_insert_self a s))
      (analyticAt_cuspFunction_finset_prod s g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi), Finset.prod_insert ha]

/-- **Power-series identity for the Galois product**: expanding `qExpansion 1 (galoisProd w f)`
in `q^w` equals the product of the `w` rotated rescalings of `qExpansion w f`. -/
theorem qExpansion_expand_galoisProd {w : ℕ} (hw : 0 < w) {f : ℍ → ℂ}
    (hf_per : Function.Periodic (f ∘ ofComplex) (w : ℝ))
    (hf_bdd : IsBoundedAtImInfty f) (hf_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    PowerSeries.expand w hw.ne' (qExpansion 1 (TauCeti.ModularForm.galoisProd w f)) =
      ∏ j ∈ Finset.range w,
        PowerSeries.rescale (Complex.exp (-2 * Real.pi * Complex.I / (w : ℂ)) ^ j)
          (qExpansion (w : ℝ) f) := by
  have hgp_ana : AnalyticAt ℂ (cuspFunction 1 (TauCeti.ModularForm.galoisProd w f)) 0 :=
    analyticAt_cuspFunction_zero one_pos (TauCeti.ModularForm.galoisProd_periodic_one hf_per)
      (TauCeti.ModularForm.mdifferentiable_galoisProd hf_mdiff)
      (TauCeti.ModularForm.isBoundedAtImInfty_galoisProd hf_bdd)
  have hexp := TauCeti.qExpansion_nat_mul one_ne_zero hw
    (TauCeti.ModularForm.galoisProd_periodic_one hf_per) hgp_ana
  rw [mul_one] at hexp; rw [← hexp]
  have hfun : (TauCeti.ModularForm.galoisProd w f : ℍ → ℂ) =
      fun τ : ℍ ↦ ∏ j ∈ Finset.range w, f (ofComplex ((τ : ℂ) - (j : ℕ))) := by
    ext τ; exact TauCeti.ModularForm.galoisProd_apply τ
  rw [hfun, qExpansion_finset_prod (Finset.range w)
    (fun j (τ : ℍ) ↦ f (ofComplex ((τ : ℂ) - (j : ℕ))))
    (fun j _ ↦ analyticAt_cuspFunction_shift_sub_nat hw hf_per hf_bdd hf_mdiff j)]
  exact Finset.prod_congr rfl fun j _ ↦ qExpansion_shift_sub_nat hw hf_per hf_bdd hf_mdiff j

private lemma powerSeries_coeff_mem_subring_finset_prod {R : Subring ℂ} {ι : Type*} (s : Finset ι)
    (P : ι → PowerSeries ℂ) (hP : ∀ i ∈ s, ∀ n, (P i).coeff n ∈ R) (n : ℕ) :
    (∏ i ∈ s, P i).coeff n ∈ R := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [Finset.prod_empty, PowerSeries.coeff_one]; split_ifs <;> [exact R.one_mem; exact R.zero_mem]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact powerSeries_coeff_mem_subring_mul (hP a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)) n

/-- If a subring `A ⊆ ℂ` contains `exp(-2πi / w)` and all coefficients of `qExpansion w f`,
then `A` contains all coefficients of `qExpansion 1 (galoisProd w f)`. -/
theorem galoisProd_qExpansion_mem_subring {A : Subring ℂ} {w : ℕ} (hw : 0 < w)
    (hζ : Complex.exp (-2 * Real.pi * Complex.I / (w : ℂ)) ∈ A) {f : ℍ → ℂ}
    (hf_per : Function.Periodic (f ∘ ofComplex) (w : ℝ))
    (hf_bdd : IsBoundedAtImInfty f) (hf_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hfA : ∀ n, (qExpansion (w : ℝ) f).coeff n ∈ A) :
    ∀ n, (qExpansion 1 (TauCeti.ModularForm.galoisProd w f)).coeff n ∈ A := by
  rw [← PowerSeries.forall_coeff_expand_mem_iff hw.ne',
    qExpansion_expand_galoisProd hw hf_per hf_bdd hf_mdiff]
  intro n
  refine powerSeries_coeff_mem_subring_finset_prod (Finset.range w) _ (fun j _ m ↦ ?_) n
  rw [PowerSeries.coeff_rescale]
  exact A.mul_mem (A.pow_mem (A.pow_mem hζ j) m) (hfA m)

private lemma powerSeries_finset_prod_leading_order {D : Type*} [CommRing D] [IsDomain D]
    {ι : Type*} (s : Finset ι) (P : ι → PowerSeries D) (n₀ : ℕ)
    (hlt : ∀ i ∈ s, ∀ n < n₀, (P i).coeff n = 0)
    (hne : ∀ i ∈ s, (P i).coeff n₀ ≠ 0) :
    (∀ m < s.card * n₀, (∏ i ∈ s, P i).coeff m = 0) ∧
      (∏ i ∈ s, P i).coeff (s.card * n₀) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨ih_lt, ih_ne⟩ := ih (fun i hi ↦ hlt i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : x.1 < n₀
      · rw [hlt a (Finset.mem_insert_self a s) x.1 hx1, zero_mul]
      · rw [ih_lt x.2 (by omega), mul_zero]
    · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n₀, s.card * n₀)]
      · exact mul_ne_zero (hne a (Finset.mem_insert_self a s)) ih_ne
      · intro x hx hne'; rw [Finset.mem_antidiagonal] at hx
        by_cases hx1 : x.1 < n₀
        · rw [hlt a (Finset.mem_insert_self a s) x.1 hx1, zero_mul]
        · have hx2 : x.2 < s.card * n₀ := by
            by_contra hge; exact hne' (Prod.ext (by omega) (by omega))
          rw [ih_lt x.2 hx2, mul_zero]
      · intro hmem
        exact absurd
          (Finset.mem_antidiagonal.mpr (show (n₀, s.card * n₀).1 + (n₀, s.card * n₀).2 =
            n₀ + s.card * n₀ from rfl)) hmem

/-- **Galois-product mod-`𝔭` leading-order lemma**: over any subring `A ⊆ ℂ` containing
`exp(-2πi / w)` and any prime ideal `𝔭 : Ideal A`, `galoisProd w f` preserves the exact leading
vanishing order modulo `𝔭`. -/
theorem galoisProd_qExpansion_leading_order_mod_prime {A : Subring ℂ} (𝔭 : Ideal A) [𝔭.IsPrime]
    {w : ℕ} (hw : 0 < w)
    (hζ : Complex.exp (-2 * Real.pi * Complex.I / (w : ℂ)) ∈ A) {f : ℍ → ℂ}
    (hf_per : Function.Periodic (f ∘ ofComplex) (w : ℝ))
    (hf_bdd : IsBoundedAtImInfty f) (hf_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hfA : ∀ n, (qExpansion (w : ℝ) f).coeff n ∈ A) {n₀ : ℕ}
    (hlt : ∀ n < n₀, (⟨(qExpansion (w : ℝ) f).coeff n, hfA n⟩ : A) ∈ 𝔭)
    (hne : (⟨(qExpansion (w : ℝ) f).coeff n₀, hfA n₀⟩ : A) ∉ 𝔭) :
    have hgpA := galoisProd_qExpansion_mem_subring hw hζ hf_per hf_bdd hf_mdiff hfA
    (∀ n < n₀, (⟨(qExpansion 1 (TauCeti.ModularForm.galoisProd w f)).coeff n, hgpA n⟩ : A) ∈ 𝔭) ∧
      (⟨(qExpansion 1 (TauCeti.ModularForm.galoisProd w f)).coeff n₀, hgpA n₀⟩ : A) ∉ 𝔭 := by
  intro hgpA
  let P_A : PowerSeries A := PowerSeries.mk fun n ↦ ⟨(qExpansion (w : ℝ) f).coeff n, hfA n⟩
  let Q_A : PowerSeries A :=
    PowerSeries.mk fun n ↦ ⟨(qExpansion 1 (TauCeti.ModularForm.galoisProd w f)).coeff n, hgpA n⟩
  let ζ_A : A := ⟨Complex.exp (-2 * Real.pi * Complex.I / (w : ℂ)), hζ⟩
  have hζ_pow : ζ_A ^ w = 1 := by
    apply Subtype.ext; change Complex.exp (-2 * Real.pi * Complex.I / (w : ℂ)) ^ w = 1
    rw [← Complex.exp_nat_mul]
    have hwC : (w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
    rw [show (w : ℂ) * (-2 * Real.pi * Complex.I / (w : ℂ)) = (-1 : ℤ) * (2 * Real.pi * Complex.I)
      by field_simp [hwC]; ring, Complex.exp_int_mul_two_pi_mul_I]
  have hid_A : PowerSeries.expand w hw.ne' Q_A =
      ∏ j ∈ Finset.range w, PowerSeries.rescale (ζ_A ^ j) P_A := by
    have hmap_eq : PowerSeries.map A.subtype (PowerSeries.expand w hw.ne' Q_A) =
        PowerSeries.map A.subtype (∏ j ∈ Finset.range w, PowerSeries.rescale (ζ_A ^ j) P_A) := by
      have hQmap : PowerSeries.map A.subtype Q_A =
          qExpansion 1 (TauCeti.ModularForm.galoisProd w f) := by ext n; simp [Q_A]
      rw [PowerSeries.map_expand, hQmap, qExpansion_expand_galoisProd hw hf_per hf_bdd hf_mdiff,
        map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      ext n; simp [PowerSeries.coeff_map, PowerSeries.coeff_rescale, ζ_A, P_A]
    ext n
    have h := congrArg (PowerSeries.coeff n) hmap_eq
    simpa only [PowerSeries.coeff_map, Subring.coe_subtype] using h
  let qmap : A →+* A ⧸ 𝔭 := Ideal.Quotient.mk 𝔭
  have hid_quot : PowerSeries.expand w hw.ne' (PowerSeries.map qmap Q_A) =
      ∏ j ∈ Finset.range w, PowerSeries.rescale (qmap ζ_A ^ j) (PowerSeries.map qmap P_A) := by
    rw [← PowerSeries.map_expand, hid_A, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ext n; simp [PowerSeries.coeff_map, PowerSeries.coeff_rescale]
  have hqζ_ne : qmap ζ_A ≠ 0 := fun h0 ↦
    one_ne_zero (show (1 : A ⧸ 𝔭) =
      0 by rw [← map_one qmap, ← hζ_pow, map_pow, h0, zero_pow hw.ne'])
  have hprod := powerSeries_finset_prod_leading_order (Finset.range w)
    (fun j ↦ PowerSeries.rescale (qmap ζ_A ^ j) (PowerSeries.map qmap P_A)) n₀
    (fun j _ n hn ↦ by
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, PowerSeries.coeff_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr (hlt n hn), mul_zero])
    (fun j _ ↦ by
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, PowerSeries.coeff_mk]
      exact mul_ne_zero (pow_ne_zero n₀ (pow_ne_zero j hqζ_ne))
        (mt Ideal.Quotient.eq_zero_iff_mem.mp hne))
  rw [Finset.card_range, ← hid_quot] at hprod
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · have h0 := hprod.1 (w * n) (Nat.mul_lt_mul_of_pos_left hn hw)
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk] at h0
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  · have hne' := hprod.2
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_map, PowerSeries.coeff_mk] at hne'
    exact mt Ideal.Quotient.eq_zero_iff_mem.mpr hne'

/-- **Noetherian scaling lemma**: given a Noetherian subring `A ⊆ ℂ`, a valuation subring
`V : ValuationSubring ℂ` with `A ≤ V.toSubring`, and a nonzero power series `P : PowerSeries ℂ`
whose coefficients lie in `A`, there exists a nonzero `c ∈ A` such that `c⁻¹ • P` has all
coefficients in `V` and at least one coefficient equal to `1`. -/
theorem exists_noetherian_scaling_valuationSubring (A : Subring ℂ) [IsNoetherianRing A]
    (V : ValuationSubring ℂ) (hAV : A ≤ V.toSubring) {P : PowerSeries ℂ}
    (hP_ne : P ≠ 0) (hPA : ∀ n, P.coeff n ∈ A) :
    ∃ c : ℂ, c ∈ A ∧ c ≠ 0 ∧ (∀ n, (c⁻¹ • P).coeff n ∈ V) ∧
      ∃ n : ℕ, (c⁻¹ • P).coeff n = 1 := by
  classical
  let a : ℕ → A := fun n ↦ ⟨P.coeff n, hPA n⟩
  let I : Ideal A := Ideal.span (Set.range a)
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian I
  have hTsub : ∀ t ∈ T, ∃ F : Finset ℕ, t ∈ Ideal.span (a '' (F : Set ℕ)) := fun t ht ↦ by
    have htI : t ∈ I := by rw [← hT]; exact Ideal.subset_span ht
    change t ∈ Ideal.span (Set.range a) at htI
    rw [Submodule.mem_span_iff_exists_finset_subset] at htI
    obtain ⟨f, s, hs, _, rfl⟩ := htI
    have hch : ∀ x ∈ s, ∃ n : ℕ, a n = x := fun x hx ↦ hs hx
    let F : Finset ℕ := s.attach.image fun x ↦ (hch x.1 x.2).choose
    refine ⟨F, Ideal.sum_mem _ fun x hx ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)⟩
    exact ⟨(hch x hx).choose, Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩), (hch x hx).choose_spec⟩
  let F : Finset ℕ := T.attach.biUnion fun t ↦ (hTsub t.1 t.2).choose
  have hIF : I = Ideal.span (F.image a : Set A) := by
    rw [Finset.coe_image]
    refine le_antisymm ?_ (Ideal.span_mono (Set.image_subset_range a _))
    rw [← hT, Ideal.span_le]; intro t ht
    refine Ideal.span_mono (Set.image_mono fun n hn ↦ ?_) (hTsub t ht).choose_spec
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, hn⟩)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, P.coeff m ≠ 0 := by
    by_contra hall; push Not at hall; exact hP_ne (by ext m; simp [hall m])
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hmI : a m ∈ I := Ideal.subset_span ⟨m, rfl⟩
    rw [hIF, hemp, Finset.image_empty, Finset.coe_empty, Ideal.span_empty, Submodule.mem_bot] at hmI
    exact hm (congrArg Subtype.val hmI)
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image F (fun i ↦ V.valuation (P.coeff i)) hFne
  have hc_ne : P.coeff i₀ ≠ 0 := fun h0 ↦ by
    have hspan0 : Ideal.span (F.image a : Set A) = ⊥ := by
      rw [Ideal.span_eq_bot]; intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      apply Subtype.ext; have hle := hmax i hi; rw [h0, map_zero] at hle
      exact (V.valuation.zero_iff).mp (le_antisymm hle zero_le)
    have hmI : a m ∈ I := Ideal.subset_span ⟨m, rfl⟩
    rw [hIF, hspan0, Submodule.mem_bot] at hmI; exact hm (congrArg Subtype.val hmI)
  refine ⟨P.coeff i₀, hPA i₀, hc_ne, fun n ↦ ?_, i₀, ?_⟩
  · have hnI : a n ∈ Ideal.span (F.image a : Set A) := hIF ▸ Ideal.subset_span ⟨n, rfl⟩
    obtain ⟨r, _, hr⟩ := Submodule.mem_span_finset.mp hnI
    have hsumC : P.coeff n = ∑ x ∈ F.image a, (r x : ℂ) * (x : ℂ) := by
      simpa [a] using congrArg Subtype.val hr.symm
    have hval_le : V.valuation (P.coeff n) ≤ V.valuation (P.coeff i₀) := by
      rw [hsumC]; refine Valuation.map_sum_le V.valuation fun x hx ↦ ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [map_mul]
      calc V.valuation (r (a i) : ℂ) * V.valuation (P.coeff i)
          ≤ 1 * V.valuation (P.coeff i₀) :=
            mul_le_mul' ((V.valuation_le_one_iff _).mpr (hAV (r (a i)).2)) (hmax i hi)
        _ = V.valuation (P.coeff i₀) := one_mul _
    rw [PowerSeries.coeff_smul, smul_eq_mul, ← V.valuation_le_one_iff, map_mul, map_inv₀]
    have hvc_ne : V.valuation (P.coeff i₀) ≠ 0 := mt (V.valuation.zero_iff).mp hc_ne
    calc (V.valuation (P.coeff i₀))⁻¹ * V.valuation (P.coeff n)
        ≤ (V.valuation (P.coeff i₀))⁻¹ * V.valuation (P.coeff i₀) := by gcongr
      _ = 1 := inv_mul_cancel₀ hvc_ne
  · rw [PowerSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc_ne]

private lemma exists_valuationSubring_over_prime_with_root {R : Type*} [CommRing R]
    [IsNoetherianRing R] (ι : R →+* ℂ) (hι : Function.Injective ι) (𝔭 : Ideal R) [𝔭.IsPrime]
    {W : ℕ} (hW : 0 < W) :
    ∃ (A : Subring ℂ) (_ : IsNoetherianRing A) (V : ValuationSubring ℂ)
      (hιA : ι.range ≤ A) (hAV : A ≤ V.toSubring),
      Complex.exp (-2 * Real.pi * Complex.I / (W : ℂ)) ∈ A ∧
      ∀ r : R, (⟨ι r, hAV (hιA ⟨r, rfl⟩)⟩ : V) ∈
        IsLocalRing.maximalIdeal V ↔ r ∈ 𝔭 := by
  let ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I / (W : ℂ))
  let A_alg : Subalgebra ι.range ℂ := Algebra.adjoin ι.range {ζ}
  let A : Subring ℂ := A_alg.toSubring
  have hιA : ι.range ≤ A := fun x hx ↦ A_alg.algebraMap_mem ⟨x, hx⟩
  have hζA : ζ ∈ A := Algebra.subset_adjoin (Set.mem_singleton ζ)
  let e : R ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b h ↦ hι (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  have : IsNoetherianRing ι.range := isNoetherianRing_of_ringEquiv R e
  have : Algebra.FiniteType ι.range A_alg :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton ζ)
  have hNoethA : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ι.range A_alg
  have hζ_int : IsIntegral ι.range ζ := by
    refine ⟨Polynomial.X ^ W - 1, Polynomial.monic_X_pow_sub_C 1 hW.ne', ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
    have hpow : ζ ^ W = 1 := by
      dsimp only [ζ]; rw [← Complex.exp_nat_mul]
      have hWC : (W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hW.ne'
      rw [show (W : ℂ) * (-2 * Real.pi * Complex.I / (W : ℂ)) =
        (-1 : ℤ) * (2 * Real.pi * Complex.I) by field_simp [hWC]; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    exact sub_eq_zero.mpr hpow
  have : Algebra.IsIntegral ι.range A_alg := by
    rw [Algebra.isIntegral_def]; rintro ⟨x, hx⟩
    have hxint : IsIntegral ι.range x := by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
      · rintro y hy; rw [Set.mem_singleton_iff.mp hy]; exact hζ_int
      · intro r; exact isIntegral_algebraMap
      · intro a b _ _ iha ihb; exact iha.add ihb
      · intro a b _ _ iha ihb; exact iha.mul ihb
    exact (isIntegral_algHom_iff A_alg.val Subtype.val_injective).mp hxint
  let 𝔭₀ : Ideal ι.range := 𝔭.map e.toRingHom
  have : 𝔭₀.IsPrime := Ideal.map_isPrime_of_equiv e
  have hker : RingHom.ker (algebraMap ι.range A_alg) ≤ 𝔭₀ := fun x hx ↦ by
    have hx0 : x = 0 := Subtype.ext (show (x : ℂ) = 0 from congrArg Subtype.val hx)
    rw [hx0]; exact 𝔭₀.zero_mem
  obtain ⟨𝔮, h𝔮_prime, h𝔮_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain 𝔭₀ hker
  have hprim_unit : ∀ y : 𝔮.primeCompl, IsUnit (A_alg.val.toRingHom y) := fun y ↦
    IsUnit.mk0 _ fun h0 ↦ y.2 ((Subtype.ext h0 : (y : A_alg) = 0).symm ▸ 𝔮.zero_mem)
  let φ : Localization.AtPrime 𝔮 →+* ℂ :=
    IsLocalization.lift (M := 𝔮.primeCompl) (g := A_alg.val.toRingHom) hprim_unit
  obtain ⟨V, hφV, hloc⟩ := IsLocalRing.exists_factor_valuationRing φ
  have hAV : A ≤ V.toSubring := fun x hx ↦ by
    have hmem := hφV (algebraMap A_alg (Localization.AtPrime 𝔮) ⟨x, hx⟩)
    rw [IsLocalization.lift_eq] at hmem; exact hmem
  refine ⟨A, hNoethA, V, hιA, hAV, hζA, fun r ↦ ?_⟩
  let a : A_alg := algebraMap ι.range A_alg (e r)
  have hval : (⟨ι r, hAV (hιA ⟨r, rfl⟩)⟩ : V) =
      (φ.codRestrict V.toSubring hφV) (algebraMap A_alg (Localization.AtPrime 𝔮) a) := by
    apply Subtype.ext; change ι r = φ (algebraMap A_alg (Localization.AtPrime 𝔮) a)
    rw [IsLocalization.lift_eq]; rfl
  rw [hval, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_map_iff (φ.codRestrict V.toSubring hφV),
    IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime 𝔮) 𝔮 a]
  change a ∉ 𝔮.primeCompl ↔ r ∈ 𝔭
  rw [Ideal.mem_primeCompl_iff, not_not, show a ∈ 𝔮 ↔ e r ∈ 𝔭₀ by rw [← h𝔮_under]; rfl]
  exact ⟨fun h ↦ by
    obtain ⟨r', hr', heq⟩ := (Ideal.mem_map_iff_of_surjective _ e.surjective).mp h
    exact e.injective heq ▸ hr', fun h ↦ Ideal.mem_map_of_mem _ h⟩

private lemma qExpansion_quotientFunc_mem_subring {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    {R : Subring ℂ} {f : ModularForm (Γ.map (mapGL ℝ)) k}
    (hf_int : f ∈ TauCeti.ModularForm.integralAtCusps R (Γ.map (mapGL ℝ)) k)
    (c : TauCeti.ModularForm.CuspTranslationOrbit (Γ.map (mapGL ℝ))) :
    ∀ n, (qExpansion (TauCeti.ModularForm.cuspTranslationOrbitWidth c : ℝ)
      (_root_.SlashInvariantForm.quotientFunc f c.out)).coeff n ∈ R := by
  obtain ⟨γ, hγ⟩ := c.out.out.property
  have hq : (QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
      𝒮ℒ ⧸ (Γ.map (mapGL ℝ)).subgroupOf 𝒮ℒ) = c.out := by
    rw [show (mapGL ℝ).rangeRestrict γ = c.out.out from Subtype.ext hγ]; exact Quotient.out_eq c.out
  have hc : c = ⟦(QuotientGroup.mk ((mapGL ℝ).rangeRestrict γ) :
      𝒮ℒ ⧸ (Γ.map (mapGL ℝ)).subgroupOf 𝒮ℒ)⟧ := by rw [hq]; exact (Quotient.out_eq c).symm
  have hfunc : _root_.SlashInvariantForm.quotientFunc f c.out =
      ⇑(ModularForm.translate f (mapGL ℝ γ⁻¹)) := by
    rw [← hq, _root_.SlashInvariantForm.quotientFunc_mk, ModularForm.coe_translate,
      MonoidHom.coe_rangeRestrict, map_inv]
  set w := TauCeti.ModularForm.cuspTranslationOrbitWidth c
  have hmemΓ : γ⁻¹ * ModularGroup.T ^ w * γ ∈ Γ :=
    (TauCeti.ModularForm.cuspTranslationOrbitWidth_mk_dvd_iff γ w).mp (by rw [← hc])
  have hper : (w : ℝ) ∈ (ConjAct.toConjAct (mapGL ℝ γ⁻¹)⁻¹ • (Γ.map (mapGL ℝ))).strictPeriods := by
    rw [Subgroup.mem_strictPeriods_iff]
    refine ⟨mapGL ℝ (γ⁻¹ * ModularGroup.T ^ w * γ), Subgroup.mem_map_of_mem _ hmemΓ, ?_⟩
    change (mapGL ℝ γ⁻¹)⁻¹ * mapGL ℝ (γ⁻¹ * ModularGroup.T ^ w * γ) * ((mapGL ℝ γ⁻¹)⁻¹)⁻¹ = _
    simp only [map_mul, map_inv, inv_inv, TauCeti.ModularGroup.mapGL_T_pow_eq_upperRightHom]
    group
  obtain ⟨m, hm, hexp⟩ := ModularForm.exists_qExpansion_translate_eq_expand_qExpansionAt
    (TauCeti.ModularForm.cuspTranslationOrbitWidth_pos c) hper f
  rw [hfunc, hexp, PowerSeries.forall_coeff_expand_mem_iff hm.ne']
  exact (TauCeti.ModularForm.mem_integralAtCusps_iff.mp hf_int) γ⁻¹

private lemma galoisProd_cInf_eq {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k) :
    let cInf : TauCeti.ModularForm.CuspTranslationOrbit (Γ.map (mapGL ℝ)) := ⟦QuotientGroup.mk 1⟧
    TauCeti.ModularForm.galoisProd (TauCeti.ModularForm.cuspTranslationOrbitWidth cInf)
        (_root_.SlashInvariantForm.quotientFunc f cInf.out) =
      TauCeti.ModularForm.galoisProd (TauCeti.Subgroup.integerCuspWidth (Γ.map (mapGL ℝ)))
        (⇑f) := by
  intro cInf
  obtain ⟨h, hh⟩ := (MulAction.orbitRel_apply
    (G := Subgroup.zpowers TauCeti.ModularForm.TSL)).mp (Quotient.eq.mp (Quotient.out_eq cInf))
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp h.2
  have hout : TauCeti.ModularForm.TSL ^ j •
      (QuotientGroup.mk 1 : 𝒮ℒ ⧸ (Γ.map (mapGL ℝ)).subgroupOf 𝒮ℒ) = cInf.out := by
    change (h : 𝒮ℒ) • (QuotientGroup.mk 1 : 𝒮ℒ ⧸ (Γ.map (mapGL ℝ)).subgroupOf 𝒮ℒ) = cInf.out at hh
    rwa [← hj] at hh
  have hw1 : TauCeti.ModularForm.cuspTranslationOrbitWidth cInf =
      Function.minimalPeriod (TauCeti.ModularForm.TSL • ·)
        (QuotientGroup.mk 1 : 𝒮ℒ ⧸ (Γ.map (mapGL ℝ)).subgroupOf 𝒮ℒ) :=
    TauCeti.ModularForm.cuspTranslationOrbitWidth_mk _
  rw [hw1, ← hout, TauCeti.ModularForm.galoisProd_quotientFunc_TSL_zpow_smul, ← hw1,
    TauCeti.ModularForm.cuspTranslationOrbitWidth_mk_one]
  congr 1; rw [_root_.SlashInvariantForm.quotientFunc_mk]; simp [SlashAction.slash_one]

private lemma sturm_congruence_noetherian_of_neg_one_mem {R : Type*} [CommRing R]
    [IsNoetherianRing R] (ι : R →+* ℂ) (hι : Function.Injective ι) (𝔭 : Ideal R) [𝔭.IsPrime]
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] (hneg : (-1 : SL(2, ℤ)) ∈ Γ) {k : ℤ}
    (f : ModularForm (Γ.map (mapGL ℝ)) k)
    (hf_int : f ∈ TauCeti.ModularForm.integralAtCusps ι.range (Γ.map (mapGL ℝ)) k)
    (hcoeff : ∀ n ≤ projectiveSturmBound k Γ,
      (qExpansion (projectiveWidthInfty Γ : ℝ) f).coeff n ∈ ι '' (𝔭 : Set R)) :
    ∀ n : ℕ, (qExpansion (projectiveWidthInfty Γ : ℝ) f).coeff n ∈ ι '' (𝔭 : Set R) := by
  classical
  have hwc : Γ.withCenter = Γ :=
    Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr hneg)
  set w : ℕ := projectiveWidthInfty Γ
  have hw_eq : w = TauCeti.Subgroup.integerCuspWidth (Γ.map (mapGL ℝ)) := by
    rw [show w = projectiveWidthInfty Γ from rfl, projectiveWidthInfty_def, hwc]
  have hw_pos : 0 < w := hw_eq ▸ TauCeti.Subgroup.integerCuspWidth_pos
  have hw_per : (w : ℝ) ∈ (Γ.map (mapGL ℝ)).strictPeriods :=
    hw_eq ▸ TauCeti.Subgroup.integerCuspWidth_mem_strictPeriods
  by_contra hnot; push Not at hnot
  set n₀ : ℕ := Nat.find hnot
  have hn₀_not : (qExpansion (w : ℝ) f).coeff n₀ ∉ ι '' (𝔭 : Set R) := Nat.find_spec hnot
  have hn₀_lt : ∀ n < n₀, (qExpansion (w : ℝ) f).coeff n ∈ ι '' (𝔭 : Set R) :=
    fun n hn ↦ by_contra fun h ↦ Nat.find_min hnot hn h
  have hn₀_gt : projectiveSturmBound k Γ < n₀ := by
    by_contra hle; push Not at hle; exact hn₀_not (hcoeff n₀ hle)
  have hf_ne : (⇑f : ℍ → ℂ) ≠ 0 := fun h0 ↦ hn₀_not <| by
    rw [h0, UpperHalfPlane.qExpansion_zero, map_zero]; exact ⟨0, 𝔭.zero_mem, map_zero ι⟩
  let W : ℕ := Finset.univ.lcm fun c : TauCeti.ModularForm.CuspTranslationOrbit
    (Γ.map (mapGL ℝ)) ↦ TauCeti.ModularForm.cuspTranslationOrbitWidth c
  have hW_pos : 0 < W := Nat.pos_of_ne_zero
    ((Finset.lcm_ne_zero_iff (s := Finset.univ) (f := fun c :
      TauCeti.ModularForm.CuspTranslationOrbit (Γ.map (mapGL ℝ)) ↦
        TauCeti.ModularForm.cuspTranslationOrbitWidth c)).mpr fun c _ ↦
      (TauCeti.ModularForm.cuspTranslationOrbitWidth_pos c).ne')
  obtain ⟨A, hNoethA, V, hιA, hAV, hζWA, hmaxV⟩ :=
    exists_valuationSubring_over_prime_with_root ι hι 𝔭 hW_pos
  have hζ_mem : ∀ c : TauCeti.ModularForm.CuspTranslationOrbit (Γ.map (mapGL ℝ)),
      Complex.exp (-2 * Real.pi * Complex.I /
        (TauCeti.ModularForm.cuspTranslationOrbitWidth c : ℂ)) ∈ A := fun c ↦ by
    have hdvd : TauCeti.ModularForm.cuspTranslationOrbitWidth c ∣ W :=
      Finset.dvd_lcm (Finset.mem_univ c)
    obtain ⟨q, hq⟩ := hdvd
    have hpow : Complex.exp (-2 * Real.pi * Complex.I / (W : ℂ)) ^ q =
        Complex.exp (-2 * Real.pi * Complex.I /
          (TauCeti.ModularForm.cuspTranslationOrbitWidth c : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1
      have hWC : (W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hW_pos.ne'
      have hwcC : (TauCeti.ModularForm.cuspTranslationOrbitWidth c : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (TauCeti.ModularForm.cuspTranslationOrbitWidth_pos c).ne'
      have hqC : (W : ℂ) = (TauCeti.ModularForm.cuspTranslationOrbitWidth c : ℂ) * (q : ℂ) := by
        exact_mod_cast hq
      field_simp [hWC, hwcC]; rw [hqC]; ring
    rw [← hpow]; exact A.pow_mem hζWA q
  let cInf : TauCeti.ModularForm.CuspTranslationOrbit (Γ.map (mapGL ℝ)) := ⟦QuotientGroup.mk 1⟧
  let restFun : ℍ → ℂ := fun τ ↦ ∏ c ∈ Finset.univ.erase cInf,
    TauCeti.ModularForm.galoisProd (TauCeti.ModularForm.cuspTranslationOrbitWidth c)
      (_root_.SlashInvariantForm.quotientFunc f c.out) τ
  have hnorm_fun : (⇑(_root_.ModularForm.norm 𝒮ℒ f) : ℍ → ℂ) =
      TauCeti.ModularForm.galoisProd w (⇑f) * restFun := by
    ext τ
    rw [_root_.ModularForm.coe_norm, ← _root_.SlashInvariantForm.coe_norm,
      TauCeti.ModularForm.slashInvariantForm_norm_apply_eq_prod_galoisProd,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ cInf), congrFun (galoisProd_cInf_eq f) τ,
      ← hw_eq]
    rfl
  have hgp_cusp_ana : ∀ c : TauCeti.ModularForm.CuspTranslationOrbit (Γ.map (mapGL ℝ)),
      AnalyticAt ℂ (cuspFunction 1
        (TauCeti.ModularForm.galoisProd (TauCeti.ModularForm.cuspTranslationOrbitWidth c)
          (_root_.SlashInvariantForm.quotientFunc f c.out))) 0 := fun c ↦
    analyticAt_cuspFunction_zero one_pos
      (TauCeti.ModularForm.galoisProd_periodic_one
        (TauCeti.ModularForm.periodic_quotientFunc_out f c))
      (TauCeti.ModularForm.mdifferentiable_galoisProd
        (TauCeti.SlashInvariantForm.mdifferentiable_quotientFunc f c.out))
      (TauCeti.ModularForm.isBoundedAtImInfty_galoisProd
        (TauCeti.SlashInvariantForm.isBoundedAtImInfty_quotientFunc f c.out))
  have hgp_inf_ana : AnalyticAt ℂ (cuspFunction 1 (TauCeti.ModularForm.galoisProd w (⇑f))) 0 := by
    have hcInf := galoisProd_cInf_eq f; rw [← hw_eq] at hcInf; rw [← hcInf]; exact hgp_cusp_ana cInf
  have hrest_ana : AnalyticAt ℂ (cuspFunction 1 restFun) 0 :=
    analyticAt_cuspFunction_finset_prod (Finset.univ.erase cInf) _ fun c _ ↦ hgp_cusp_ana c
  have hnorm_qexp : qExpansion 1 (_root_.ModularForm.norm 𝒮ℒ f) =
      qExpansion 1 (TauCeti.ModularForm.galoisProd w (⇑f)) * qExpansion 1 restFun := by
    rw [hnorm_fun]; exact UpperHalfPlane.qExpansion_mul hgp_inf_ana hrest_ana
  have hrestA : ∀ n, (qExpansion 1 restFun).coeff n ∈ A := by
    rw [qExpansion_finset_prod (Finset.univ.erase cInf) _ fun c _ ↦ hgp_cusp_ana c]
    refine powerSeries_coeff_mem_subring_finset_prod (Finset.univ.erase cInf) _ fun c _ ↦
      galoisProd_qExpansion_mem_subring (TauCeti.ModularForm.cuspTranslationOrbitWidth_pos c)
        (hζ_mem c) (TauCeti.ModularForm.periodic_quotientFunc_out f c)
        (TauCeti.SlashInvariantForm.isBoundedAtImInfty_quotientFunc f c.out)
        (TauCeti.SlashInvariantForm.mdifferentiable_quotientFunc f c.out)
        fun n ↦ hιA (qExpansion_quotientFunc_mem_subring hf_int c n)
  have hrest_ne : qExpansion 1 restFun ≠ 0 := fun h0 ↦ by
    have hnorm_fun0 : (⇑(_root_.ModularForm.norm 𝒮ℒ f) : ℍ → ℂ) = 0 :=
      (qExpansion_eq_zero_iff one_pos
        (SlashInvariantFormClass.periodic_comp_ofComplex _ one_mem_strictPeriods_SL2Z)
        (ModularFormClass.holo _) (ModularFormClass.bdd_at_infty _)).mp
        (by rw [hnorm_qexp, h0, mul_zero])
    exact _root_.ModularForm.norm_ne_zero 𝒮ℒ hf_ne
      (DFunLike.coe_injective (by simpa using hnorm_fun0))
  obtain ⟨c, _, _, hcV, m₀, hm₀⟩ :=
    exists_noetherian_scaling_valuationSubring A V hAV hrest_ne hrestA
  have hex_m : ∃ m : ℕ,
      (⟨(c⁻¹ • qExpansion 1 restFun).coeff m, hcV m⟩ : V) ∉ IsLocalRing.maximalIdeal V := by
    refine ⟨m₀, fun hmem ↦ ?_⟩
    have h1 : (⟨(c⁻¹ • qExpansion 1 restFun).coeff m₀, hcV m₀⟩ : V) = 1 := Subtype.ext hm₀
    rw [h1] at hmem
    exact Ideal.IsMaximal.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one)
  set m₁ : ℕ := Nat.find hex_m
  have hm₁_not : (⟨(c⁻¹ • qExpansion 1 restFun).coeff m₁, hcV m₁⟩ : V) ∉
      IsLocalRing.maximalIdeal V := Nat.find_spec hex_m
  have hm₁_lt : ∀ m < m₁,
      (⟨(c⁻¹ • qExpansion 1 restFun).coeff m, hcV m⟩ : V) ∈ IsLocalRing.maximalIdeal V :=
    fun m hm ↦ by_contra fun h ↦ Nat.find_min hex_m hm h
  have hf_range : ∀ n, (qExpansion (w : ℝ) f).coeff n ∈ ι.range := by
    obtain ⟨m, hm, hexp⟩ := ModularForm.exists_qExpansion_translate_eq_expand_qExpansionAt
      (γ := 1) hw_pos (by simpa using hw_per) f
    have htr : ⇑(ModularForm.translate f (mapGL ℝ (1 : SL(2, ℤ)))) = ⇑f := by
      ext τ; change (⇑f ∣[k] mapGL ℝ (1 : SL(2, ℤ))) τ = f τ; simp
    rw [htr] at hexp; rw [hexp, PowerSeries.forall_coeff_expand_mem_iff hm.ne']
    exact (TauCeti.ModularForm.mem_integralAtCusps_iff.mp hf_int) 1
  have hfV : ∀ n, (qExpansion (w : ℝ) f).coeff n ∈ V.toSubring := fun n ↦ hAV (hιA (hf_range n))
  have hζwV : Complex.exp (-2 * Real.pi * Complex.I / (w : ℂ)) ∈ V.toSubring := by
    have hmem := hζ_mem cInf
    rw [TauCeti.ModularForm.cuspTranslationOrbitWidth_mk_one, ← hw_eq] at hmem; exact hAV hmem
  have hfV_lt : ∀ n < n₀, (⟨(qExpansion (w : ℝ) f).coeff n, hfV n⟩ : V) ∈
      IsLocalRing.maximalIdeal V := fun n hn ↦ by
    obtain ⟨r, hr, hr_eq⟩ := hn₀_lt n hn
    rw [show (⟨(qExpansion (w : ℝ) f).coeff n, hfV n⟩ : V) = ⟨ι r, hAV (hιA ⟨r, rfl⟩)⟩ from
      Subtype.ext hr_eq.symm]
    exact (hmaxV r).mpr hr
  have hfV_ne : (⟨(qExpansion (w : ℝ) f).coeff n₀, hfV n₀⟩ : V) ∉
      IsLocalRing.maximalIdeal V := fun hmem ↦ by
    obtain ⟨r, hr_eq⟩ := hf_range n₀
    rw [show (⟨(qExpansion (w : ℝ) f).coeff n₀, hfV n₀⟩ : V) = ⟨ι r, hAV (hιA ⟨r, rfl⟩)⟩ from
      Subtype.ext hr_eq.symm] at hmem
    exact hn₀_not ⟨r, (hmaxV r).mp hmem, hr_eq⟩
  have hgp_lead := galoisProd_qExpansion_leading_order_mod_prime (A := V.toSubring)
    (IsLocalRing.maximalIdeal V) hw_pos hζwV
    (SlashInvariantFormClass.periodic_comp_ofComplex f hw_per)
    (ModularFormClass.bdd_at_infty f) (ModularFormClass.holo f) hfV hfV_lt hfV_ne
  set Q₁ := qExpansion 1 (TauCeti.ModularForm.galoisProd w (⇑f))
  set Q₂ := c⁻¹ • qExpansion 1 restFun
  have hQ₁V : ∀ n, Q₁.coeff n ∈ V.toSubring :=
    galoisProd_qExpansion_mem_subring hw_pos hζwV
      (SlashInvariantFormClass.periodic_comp_ofComplex f hw_per)
      (ModularFormClass.bdd_at_infty f) (ModularFormClass.holo f) hfV
  let G : ModularForm 𝒮ℒ (k * Nat.card (𝒮ℒ ⧸ (Γ.map (mapGL ℝ)).subgroupOf 𝒮ℒ)) :=
    c⁻¹ • _root_.ModularForm.norm 𝒮ℒ f
  have hG_qexp : qExpansion 1 G = Q₁ * Q₂ := by
    rw [show (⇑G : ℍ → ℂ) = c⁻¹ • ⇑(_root_.ModularForm.norm 𝒮ℒ f) from rfl,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL2Z, hnorm_qexp, mul_smul_comm]
  have hbound_eq :
      projectiveSturmBound (k * Nat.card (𝒮ℒ ⧸ (Γ.map (mapGL ℝ)).subgroupOf 𝒮ℒ)) ⊤ =
        projectiveSturmBound k Γ := by
    rw [projectiveSturmBound_def, projectiveSturmBound_def, projectiveIndex_top, Nat.cast_one,
      mul_one, projectiveIndex_eq_card_quotient, hwc]
  have hG_all := levelOne_sturm_congruence_of_ideal V.subtype (IsLocalRing.maximalIdeal V) G
    fun n hn ↦ by
      rw [hbound_eq] at hn; have hn_lt : n < n₀ + m₁ := by omega
      rw [hG_qexp, PowerSeries.coeff_mul]
      refine ⟨∑ x ∈ Finset.antidiagonal n,
        (⟨Q₁.coeff x.1, hQ₁V x.1⟩ : V) * (⟨Q₂.coeff x.2, hcV x.2⟩ : V), ?_, by simp⟩
      refine Ideal.sum_mem _ fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : x.1 < n₀
      · exact Ideal.mul_mem_right _ _ (hgp_lead.1 x.1 hx1)
      · exact Ideal.mul_mem_left _ _ (hm₁_lt x.2 (by omega))
  obtain ⟨v, hv_mem, hv_eq⟩ := hG_all (n₀ + m₁)
  have hprod_mem : (⟨Q₁.coeff n₀, hQ₁V n₀⟩ : V) * (⟨Q₂.coeff m₁, hcV m₁⟩ : V) ∈
      IsLocalRing.maximalIdeal V := by
    have hsum_eq : v = ∑ x ∈ Finset.antidiagonal (n₀ + m₁),
        (⟨Q₁.coeff x.1, hQ₁V x.1⟩ : V) * (⟨Q₂.coeff x.2, hcV x.2⟩ : V) :=
      Subtype.ext (by simpa [hG_qexp, PowerSeries.coeff_mul] using hv_eq)
    have hmem_pair : (n₀, m₁) ∈ Finset.antidiagonal (n₀ + m₁) := Finset.mem_antidiagonal.mpr rfl
    have hsplit : v = (⟨Q₁.coeff n₀, hQ₁V n₀⟩ : V) * (⟨Q₂.coeff m₁, hcV m₁⟩ : V) +
        ∑ x ∈ (Finset.antidiagonal (n₀ + m₁)).erase (n₀, m₁),
          (⟨Q₁.coeff x.1, hQ₁V x.1⟩ : V) * (⟨Q₂.coeff x.2, hcV x.2⟩ : V) := by
      rw [hsum_eq, ← Finset.add_sum_erase _ _ hmem_pair]
    have hrest_mem : ∑ x ∈ (Finset.antidiagonal (n₀ + m₁)).erase (n₀, m₁),
        (⟨Q₁.coeff x.1, hQ₁V x.1⟩ : V) * (⟨Q₂.coeff x.2, hcV x.2⟩ : V) ∈
        IsLocalRing.maximalIdeal V := by
      refine Ideal.sum_mem _ fun x hx ↦ ?_
      obtain ⟨hne', hanti⟩ := Finset.mem_erase.mp hx; rw [Finset.mem_antidiagonal] at hanti
      by_cases hx1 : x.1 < n₀
      · exact Ideal.mul_mem_right _ _ (hgp_lead.1 x.1 hx1)
      · exact Ideal.mul_mem_left _ _
          (hm₁_lt x.2 (by by_contra hge; exact hne' (Prod.ext (by omega) (by omega))))
    have hsub := (IsLocalRing.maximalIdeal V).sub_mem hv_mem hrest_mem
    rwa [hsplit, add_sub_cancel_right] at hsub
  rcases Ideal.IsPrime.mem_or_mem inferInstance hprod_mem with h1 | h2
  · exact hgp_lead.2 h1
  · exact hm₁_not h2

private lemma squareWithCenter_mem_integralAtCusps {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    {R : Subring ℂ} (f : ModularForm (Γ.map (mapGL ℝ)) k)
    (hf_int : f ∈ TauCeti.ModularForm.integralAtCusps R (Γ.map (mapGL ℝ)) k) :
    squareWithCenter f ∈ TauCeti.ModularForm.integralAtCusps R
      (Γ.withCenter.map (mapGL ℝ)) (2 * k) := by
  have hle : Γ.map (mapGL ℝ) ≤ Γ.withCenter.map (mapGL ℝ) :=
    Subgroup.map_mono (Subgroup.le_withCenter Γ)
  rw [← TauCeti.ModularForm.restrict_mem_integralAtCusps_iff hle]
  have hmul := TauCeti.ModularForm.mul_mem_integralAtCusps hf_int hf_int
  rw [TauCeti.ModularForm.mem_integralAtCusps_iff] at hmul ⊢
  intro γ n
  have hEq : ModularForm.qExpansionAt γ (ModularForm.restrict hle (squareWithCenter f)) =
      ModularForm.qExpansionAt γ (f.mul f) := by
    rw [ModularForm.qExpansionAt_apply, ModularForm.qExpansionAt_apply]; congr 1
    have hfun : (⇑(squareWithCenter f) : ℍ → ℂ) = ⇑f * ⇑f := funext (squareWithCenter_apply f)
    ext τ
    change (⇑(squareWithCenter f) ∣[2 * k] mapGL ℝ γ) τ = ((⇑f * ⇑f) ∣[k + k] mapGL ℝ γ) τ
    rw [hfun, two_mul]
  rw [hEq]; exact hmul γ n

/-- **Sturm's congruence theorem over any Noetherian integral domain**: let `(R, 𝔭)` be a
Noetherian integral domain with a prime ideal `𝔭` and embedding `ι : R ↪ ℂ`, let `Γ ≤ SL(2, ℤ)`
be a finite-index subgroup whose projective width at `∞` is a strict period, and let
`f ∈ M_k(Γ)` have `ι.range`-integral `q`-expansions at all cusps. If the Fourier coefficients of
`f` at `∞` lie in `ι '' 𝔭` up to `projectiveSturmBound k Γ = ⌊k · μ(Γ) / 12⌋`, then all Fourier
coefficients of `f` at `∞` lie in `ι '' 𝔭`. -/
theorem sturm_congruence_noetherian {R : Type*} [CommRing R] [IsNoetherianRing R]
    (ι : R →+* ℂ) (hι : Function.Injective ι) (𝔭 : Ideal R) [𝔭.IsPrime]
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ} (f : ModularForm (Γ.map (mapGL ℝ)) k)
    (hf_int : f ∈ TauCeti.ModularForm.integralAtCusps ι.range (Γ.map (mapGL ℝ)) k)
    (hw : (projectiveWidthInfty Γ : ℝ) ∈ (Γ.map (mapGL ℝ)).strictPeriods)
    (hcoeff : ∀ n ≤ projectiveSturmBound k Γ,
      (qExpansion (projectiveWidthInfty Γ : ℝ) f).coeff n ∈ ι '' (𝔭 : Set R)) :
    ∀ n : ℕ, (qExpansion (projectiveWidthInfty Γ : ℝ) f).coeff n ∈ ι '' (𝔭 : Set R) := by
  classical
  by_cases hk : k < 0
  · intro n; rw [ModularForm.isZero_of_neg_weight hk f, FunLike.coe_zero,
      UpperHalfPlane.qExpansion_zero, map_zero]
    exact ⟨0, 𝔭.zero_mem, map_zero ι⟩
  set w : ℕ := projectiveWidthInfty Γ
  have hw_pos : 0 < w := projectiveWidthInfty_pos Γ
  have hf_range : ∀ n, (qExpansion (w : ℝ) f).coeff n ∈ ι.range := by
    obtain ⟨m, hm, hexp⟩ := ModularForm.exists_qExpansion_translate_eq_expand_qExpansionAt
      (γ := 1) hw_pos (by simpa using hw) f
    have htr : ⇑(ModularForm.translate f (mapGL ℝ (1 : SL(2, ℤ)))) = ⇑f := by
      ext τ; change (⇑f ∣[k] mapGL ℝ (1 : SL(2, ℤ))) τ = f τ; simp
    rw [htr] at hexp; rw [hexp, PowerSeries.forall_coeff_expand_mem_iff hm.ne']
    exact (TauCeti.ModularForm.mem_integralAtCusps_iff.mp hf_int) 1
  by_contra hnot; push Not at hnot
  set n₀ : ℕ := Nat.find hnot
  have hn₀_not : (qExpansion (w : ℝ) f).coeff n₀ ∉ ι '' (𝔭 : Set R) := Nat.find_spec hnot
  have hn₀_lt : ∀ n < n₀, (qExpansion (w : ℝ) f).coeff n ∈ ι '' (𝔭 : Set R) :=
    fun n hn ↦ by_contra fun h ↦ Nat.find_min hnot hn h
  have hn₀_gt : projectiveSturmBound k Γ < n₀ := by
    by_contra hle; push Not at hle; exact hn₀_not (hcoeff n₀ hle)
  let g : ModularForm (Γ.withCenter.map (mapGL ℝ)) (2 * k) := squareWithCenter f
  have hneg_wc : (-1 : SL(2, ℤ)) ∈ Γ.withCenter :=
    center_le_iff_neg_one_mem.mp (Subgroup.center_le_withCenter Γ)
  have hwc_wc : Γ.withCenter.withCenter = Γ.withCenter :=
    Subgroup.withCenter_eq_self_iff.mpr (Subgroup.center_le_withCenter Γ)
  have hw_wc : projectiveWidthInfty Γ.withCenter = w := by
    rw [show w = projectiveWidthInfty Γ from rfl, projectiveWidthInfty_def,
      projectiveWidthInfty_def, hwc_wc]
  have hq_sq : qExpansion (w : ℝ) g = qExpansion (w : ℝ) f * qExpansion (w : ℝ) f := by
    have hf_ana := ModularFormClass.analyticAt_cuspFunction_zero f (by exact_mod_cast hw_pos) hw
    rw [show (⇑g : ℍ → ℂ) = ⇑f * ⇑f from funext (squareWithCenter_apply f)]
    exact UpperHalfPlane.qExpansion_mul hf_ana hf_ana
  have hmem_mul_l : ∀ {x y : ℂ}, x ∈ ι '' (𝔭 : Set R) → y ∈ ι.range →
      x * y ∈ ι '' (𝔭 : Set R) := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, 𝔭.mul_mem_right b ha, map_mul ι a b⟩
  have hmem_mul_r : ∀ {x y : ℂ}, x ∈ ι.range → y ∈ ι '' (𝔭 : Set R) →
      x * y ∈ ι '' (𝔭 : Set R) := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, 𝔭.mul_mem_left a hb, map_mul ι a b⟩
  have hbound_sq : projectiveSturmBound (2 * k) Γ.withCenter < 2 * n₀ := by
    rw [projectiveSturmBound_def] at hn₀_gt ⊢
    rw [projectiveIndex_def, hwc_wc, ← projectiveIndex_def]
    set X : ℕ := (k * (projectiveIndex Γ : ℤ)).toNat
    have h2X : (2 * k * (projectiveIndex Γ : ℤ)).toNat = 2 * X := by
      have hX_eq : (X : ℤ) = k * (projectiveIndex Γ : ℤ) :=
        Int.toNat_of_nonneg (mul_nonneg (not_lt.mp hk) (Nat.cast_nonneg _))
      have h2X_eq : ((2 * X : ℕ) : ℤ) = 2 * k * (projectiveIndex Γ : ℤ) := by
        push_cast; linarith
      rw [← h2X_eq, Int.toNat_natCast]
    rw [h2X]; omega
  have hg_all := sturm_congruence_noetherian_of_neg_one_mem ι hι 𝔭 hneg_wc g
    (squareWithCenter_mem_integralAtCusps f hf_int) fun m hm ↦ by
      rw [hw_wc, hq_sq, PowerSeries.coeff_mul]
      have hm_lt : m < 2 * n₀ := lt_of_le_of_lt hm hbound_sq
      refine mem_image_ideal_sum ι 𝔭 _ _ fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : x.1 < n₀
      · exact hmem_mul_l (hn₀_lt x.1 hx1) (hf_range x.2)
      · exact hmem_mul_r (hf_range x.1) (hn₀_lt x.2 (by omega))
  have h2n₀ := hg_all (2 * n₀)
  have hmem_diag : (n₀, n₀) ∈ Finset.antidiagonal (2 * n₀) :=
    Finset.mem_antidiagonal.mpr (two_mul n₀).symm
  rw [hw_wc, hq_sq, PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _ hmem_diag] at h2n₀
  have hrest_mem : ∑ x ∈ (Finset.antidiagonal (2 * n₀)).erase (n₀, n₀),
      (qExpansion (w : ℝ) f).coeff x.1 * (qExpansion (w : ℝ) f).coeff x.2 ∈ ι '' (𝔭 : Set R) := by
    refine mem_image_ideal_sum ι 𝔭 _ _ fun x hx ↦ ?_
    obtain ⟨hne', hanti⟩ := Finset.mem_erase.mp hx; rw [Finset.mem_antidiagonal] at hanti
    by_cases hx1 : x.1 < n₀
    · exact hmem_mul_l (hn₀_lt x.1 hx1) (hf_range x.2)
    · exact hmem_mul_r (hf_range x.1)
        (hn₀_lt x.2 (by by_contra hge; exact hne' (Prod.ext (by omega) (by omega))))
  obtain ⟨r₁, hr₁, h1⟩ := h2n₀; obtain ⟨r₂, hr₂, h2⟩ := hrest_mem
  have hsq_mem : (qExpansion (w : ℝ) f).coeff n₀ * (qExpansion (w : ℝ) f).coeff n₀ ∈
      ι '' (𝔭 : Set R) :=
    ⟨r₁ - r₂, 𝔭.sub_mem hr₁ hr₂, by rw [map_sub, h1, h2, add_sub_cancel_right]⟩
  obtain ⟨r₀, hr₀⟩ := hf_range n₀; obtain ⟨s, hs, hs_eq⟩ := hsq_mem
  have hr₀_sq : r₀ * r₀ = s := hι (by rw [map_mul, hr₀, hs_eq])
  rcases Ideal.IsPrime.mem_or_mem inferInstance (hr₀_sq.symm ▸ hs) with hr | hr <;>
    exact hn₀_not ⟨r₀, hr, hr₀⟩

/-! ### Section 3: Number-field DVRs and explicit `Γ₀(N)` / `Γ₁(N)` congruences -/

/-- The discrete valuation ring `𝓞_{K, (𝔭)}` obtained by localizing the ring of integers of a
number field `K` at a nonzero prime ideal `𝔭`. -/
abbrev NumberFieldDVR (K : Type*) [Field K]
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) : Type _ :=
  Localization.AtPrime 𝔭.asIdeal

private lemma numberFieldDVREmbed_denom_ne_zero {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (y : 𝔭.asIdeal.primeCompl) : σ ((y : NumberField.RingOfIntegers K) : K) ≠ 0 := fun h0 ↦ by
  have h1 : ((y : NumberField.RingOfIntegers K) : K) = 0 := σ.injective (by rw [map_zero]; exact h0)
  have h2 : (y : NumberField.RingOfIntegers K) = 0 :=
    IsFractionRing.injective (NumberField.RingOfIntegers K) K (by rw [map_zero]; exact h1)
  exact y.2 (h2.symm ▸ 𝔭.asIdeal.zero_mem)

/-- The canonical complex embedding `𝓞_{K, (𝔭)} →+* ℂ` induced by an embedding `σ : K →+* ℂ`. -/
noncomputable def numberFieldDVREmbed {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    NumberFieldDVR K 𝔭 →+* ℂ :=
  IsLocalization.lift (M := 𝔭.asIdeal.primeCompl)
    (g := σ.comp (algebraMap (NumberField.RingOfIntegers K) K)) fun y ↦
      IsUnit.mk0 _ (numberFieldDVREmbed_denom_ne_zero σ 𝔭 y)

/-- On integral elements `x ∈ 𝓞_K`, `numberFieldDVREmbed σ 𝔭` agrees with `σ x`. -/
@[simp]
theorem numberFieldDVREmbed_algebraMap {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (x : NumberField.RingOfIntegers K) :
    numberFieldDVREmbed σ 𝔭 (algebraMap (NumberField.RingOfIntegers K) (NumberFieldDVR K 𝔭) x) =
      σ (x : K) := by
  rw [numberFieldDVREmbed, IsLocalization.lift_eq]; rfl

/-- Evaluation of `numberFieldDVREmbed σ 𝔭` on a fraction `x / y`. -/
theorem numberFieldDVREmbed_mk' {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (x : NumberField.RingOfIntegers K) (y : 𝔭.asIdeal.primeCompl) :
    numberFieldDVREmbed σ 𝔭 (IsLocalization.mk' (NumberFieldDVR K 𝔭) x y) =
      σ (x : K) / σ ((y : NumberField.RingOfIntegers K) : K) := by
  rw [eq_div_iff (numberFieldDVREmbed_denom_ne_zero σ 𝔭 y), ← numberFieldDVREmbed_algebraMap σ 𝔭 y,
    ← map_mul, mul_comm, IsLocalization.mk'_spec', numberFieldDVREmbed_algebraMap]

/-- The embedding `numberFieldDVREmbed σ 𝔭 : 𝓞_{K, (𝔭)} →+* ℂ` is injective. -/
theorem numberFieldDVREmbed_injective {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    Function.Injective (numberFieldDVREmbed σ 𝔭) := by
  rw [injective_iff_map_eq_zero]; intro z hz
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective 𝔭.asIdeal.primeCompl z
  have hab' : IsLocalization.mk' (NumberFieldDVR K 𝔭) a b = z := hab
  rw [← hab'] at hz ⊢; rw [numberFieldDVREmbed_mk'] at hz
  have haK : (a : K) = 0 := σ.injective (by
    rw [map_zero]; exact (div_eq_zero_iff.mp hz).resolve_right
      (numberFieldDVREmbed_denom_ne_zero σ 𝔭 b))
  have ha0 : a = 0 :=
    IsFractionRing.injective (NumberField.RingOfIntegers K) K (by rw [map_zero]; exact haK)
  rw [ha0, IsLocalization.mk'_zero]

/-- **Sturm's congruence theorem over number-field DVRs**: if `f ∈ M_k(Γ)` has
`𝓞_{K, (𝔭)}`-integral `q`-expansions at all cusps and its Fourier coefficients at `∞` vanish modulo
`𝔭` up to `projectiveSturmBound k Γ = ⌊k · μ(Γ) / 12⌋`, then all its Fourier coefficients at `∞`
vanish modulo `𝔭`. -/
theorem sturm_congruence_numberFieldDVR {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ} (f : ModularForm (Γ.map (mapGL ℝ)) k)
    (hf_int : f ∈ TauCeti.ModularForm.integralAtCusps (numberFieldDVREmbed σ 𝔭).range
      (Γ.map (mapGL ℝ)) k)
    (hw : (projectiveWidthInfty Γ : ℝ) ∈ (Γ.map (mapGL ℝ)).strictPeriods)
    (hcoeff : ∀ n ≤ projectiveSturmBound k Γ,
      (qExpansion (projectiveWidthInfty Γ : ℝ) f).coeff n ∈
        numberFieldDVREmbed σ 𝔭 ''
          (IsLocalRing.maximalIdeal (NumberFieldDVR K 𝔭) : Set (NumberFieldDVR K 𝔭))) :
    ∀ n : ℕ, (qExpansion (projectiveWidthInfty Γ : ℝ) f).coeff n ∈
      numberFieldDVREmbed σ 𝔭 ''
        (IsLocalRing.maximalIdeal (NumberFieldDVR K 𝔭) : Set (NumberFieldDVR K 𝔭)) := by
  have : IsNoetherianRing (NumberFieldDVR K 𝔭) :=
    IsLocalization.isNoetherianRing 𝔭.asIdeal.primeCompl _ inferInstance
  exact sturm_congruence_noetherian (numberFieldDVREmbed σ 𝔭)
    (numberFieldDVREmbed_injective σ 𝔭) (IsLocalRing.maximalIdeal (NumberFieldDVR K 𝔭))
    f hf_int hw hcoeff

/-- **Two-form Sturm congruence over number-field DVRs**: if two `𝓞_{K, (𝔭)}`-integral forms
`f, g ∈ M_k(Γ)` have congruent Fourier coefficients modulo `𝔭` up to `projectiveSturmBound k Γ`,
then all their Fourier coefficients at `∞` are congruent modulo `𝔭`. -/
theorem sturm_congruence_numberFieldDVR_sub {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}
    (f g : ModularForm (Γ.map (mapGL ℝ)) k)
    (hf_int : f ∈ TauCeti.ModularForm.integralAtCusps (numberFieldDVREmbed σ 𝔭).range
      (Γ.map (mapGL ℝ)) k)
    (hg_int : g ∈ TauCeti.ModularForm.integralAtCusps (numberFieldDVREmbed σ 𝔭).range
      (Γ.map (mapGL ℝ)) k)
    (hw : (projectiveWidthInfty Γ : ℝ) ∈ (Γ.map (mapGL ℝ)).strictPeriods)
    (hcoeff : ∀ n ≤ projectiveSturmBound k Γ,
      (qExpansion (projectiveWidthInfty Γ : ℝ) f).coeff n -
        (qExpansion (projectiveWidthInfty Γ : ℝ) g).coeff n ∈
        numberFieldDVREmbed σ 𝔭 ''
          (IsLocalRing.maximalIdeal (NumberFieldDVR K 𝔭) : Set (NumberFieldDVR K 𝔭))) :
    ∀ n : ℕ, (qExpansion (projectiveWidthInfty Γ : ℝ) f).coeff n -
      (qExpansion (projectiveWidthInfty Γ : ℝ) g).coeff n ∈
      numberFieldDVREmbed σ 𝔭 ''
        (IsLocalRing.maximalIdeal (NumberFieldDVR K 𝔭) : Set (NumberFieldDVR K 𝔭)) := by
  have hw_pos : (0 : ℝ) < (projectiveWidthInfty Γ : ℝ) := by
    exact_mod_cast projectiveWidthInfty_pos Γ
  have hsub_q : qExpansion (projectiveWidthInfty Γ : ℝ) (⇑(f - g) : ℍ → ℂ) =
      qExpansion (projectiveWidthInfty Γ : ℝ) f - qExpansion (projectiveWidthInfty Γ : ℝ) g :=
    ModularForm.qExpansion_sub hw_pos hw f g
  have hall := sturm_congruence_numberFieldDVR σ 𝔭 (f - g)
    ((TauCeti.ModularForm.integralAtCusps _ _ _).sub_mem hf_int hg_int) hw fun n hn ↦ by
      rw [hsub_q, map_sub]; exact hcoeff n hn
  intro n; have hn := hall n; rw [hsub_q, map_sub] at hn; exact hn

/-- **Explicit `Γ₀(N)` Sturm congruence over number-field DVRs**: vanishing modulo `𝔭` for
`0 ≤ n ≤ (k · [SL(2, ℤ) : Γ₀(N)]).toNat / 12` implies vanishing modulo `𝔭` for all `n`. -/
theorem sturm_congruence_Gamma0_numberFieldDVR {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (N : ℕ) [NeZero N] {k : ℤ}
    (f : ModularForm ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)) k)
    (hf_int : f ∈ TauCeti.ModularForm.integralAtCusps (numberFieldDVREmbed σ 𝔭).range
      ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)) k)
    (hcoeff : ∀ n ≤ (k * ((CongruenceSubgroup.Gamma0 N).index : ℤ)).toNat / 12,
      (qExpansion 1 f).coeff n ∈ numberFieldDVREmbed σ 𝔭 ''
        (IsLocalRing.maximalIdeal (NumberFieldDVR K 𝔭) : Set (NumberFieldDVR K 𝔭))) :
    ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ numberFieldDVREmbed σ 𝔭 ''
      (IsLocalRing.maximalIdeal (NumberFieldDVR K 𝔭) : Set (NumberFieldDVR K 𝔭)) := by
  have hw1 : (projectiveWidthInfty (CongruenceSubgroup.Gamma0 N) : ℝ) = 1 := by
    rw [projectiveWidthInfty_Gamma0]; norm_num
  have hper : (projectiveWidthInfty (CongruenceSubgroup.Gamma0 N) : ℝ) ∈
      ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)).strictPeriods := by
    rw [hw1]; exact TauCeti.one_mem_strictPeriods_Gamma0_map N
  have hb : projectiveSturmBound k (CongruenceSubgroup.Gamma0 N) =
      (k * ((CongruenceSubgroup.Gamma0 N).index : ℤ)).toNat / 12 := by
    rw [projectiveSturmBound_def, projectiveIndex_Gamma0]
  have hall := sturm_congruence_numberFieldDVR σ 𝔭 f hf_int hper (by rw [hw1, hb]; exact hcoeff)
  simpa [hw1] using hall

/-- **Explicit `Γ₁(N)` Sturm congruence over number-field DVRs** using the sharp projective
bound `⌊k · μ(Γ₁(N)) / 12⌋`. -/
theorem sturm_congruence_Gamma1_numberFieldDVR {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (N : ℕ) [NeZero N] {k : ℤ}
    (f : ModularForm ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k)
    (hf_int : f ∈ TauCeti.ModularForm.integralAtCusps (numberFieldDVREmbed σ 𝔭).range
      ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k)
    (hcoeff : ∀ n ≤ (k * (projectiveIndex (CongruenceSubgroup.Gamma1 N) : ℤ)).toNat / 12,
      (qExpansion 1 f).coeff n ∈ numberFieldDVREmbed σ 𝔭 ''
        (IsLocalRing.maximalIdeal (NumberFieldDVR K 𝔭) : Set (NumberFieldDVR K 𝔭))) :
    ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ numberFieldDVREmbed σ 𝔭 ''
      (IsLocalRing.maximalIdeal (NumberFieldDVR K 𝔭) : Set (NumberFieldDVR K 𝔭)) := by
  have hw1 : (projectiveWidthInfty (CongruenceSubgroup.Gamma1 N) : ℝ) = 1 := by
    rw [projectiveWidthInfty_Gamma1]; norm_num
  have hper : (projectiveWidthInfty (CongruenceSubgroup.Gamma1 N) : ℝ) ∈
      ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)).strictPeriods := by
    rw [hw1]; exact TauCeti.one_mem_strictPeriods_Gamma1_map N
  have hall := sturm_congruence_numberFieldDVR σ 𝔭 f hf_int hper
    (by rw [hw1, projectiveSturmBound_def]; exact hcoeff)
  simpa [hw1] using hall

/-- **Explicit `Γ₁(N)` Sturm congruence for `N > 2`** with the half-index projective bound
`⌊k · (φ(N) · [SL(2, ℤ) : Γ₀(N)] / 2) / 12⌋`. -/
theorem sturm_congruence_Gamma1_numberFieldDVR_of_two_lt {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    {N : ℕ} [NeZero N] (hN : 2 < N) {k : ℤ}
    (f : ModularForm ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k)
    (hf_int : f ∈ TauCeti.ModularForm.integralAtCusps (numberFieldDVREmbed σ 𝔭).range
      ((CongruenceSubgroup.Gamma1 N).map (mapGL ℝ)) k)
    (hcoeff : ∀ n ≤
        (k * ((Nat.totient N * (CongruenceSubgroup.Gamma0 N).index / 2 : ℕ) : ℤ)).toNat / 12,
      (qExpansion 1 f).coeff n ∈ numberFieldDVREmbed σ 𝔭 ''
        (IsLocalRing.maximalIdeal (NumberFieldDVR K 𝔭) : Set (NumberFieldDVR K 𝔭))) :
    ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ numberFieldDVREmbed σ 𝔭 ''
      (IsLocalRing.maximalIdeal (NumberFieldDVR K 𝔭) : Set (NumberFieldDVR K 𝔭)) := by
  refine sturm_congruence_Gamma1_numberFieldDVR σ 𝔭 N f hf_int ?_
  rwa [projectiveIndex_Gamma1_of_two_lt hN]

/-! ### Section 4: Instantiated Sanity Witnesses -/

/-- The weight-`12` modular form `691 · E₁₂ - 65520 · Δ` on `SL(2, ℤ)` encoding Ramanujan's
mod-`691` congruence. -/
noncomputable def ramanujanMod691Form : ModularForm 𝒮ℒ 12 :=
  (691 : ℂ) • ModularForm.E (by norm_num : 3 ≤ 12) -
    (65520 : ℂ) • CuspForm.toModularFormₗ CuspForm.discriminant

/-- Unfolding lemma for `ramanujanMod691Form`. -/
theorem ramanujanMod691Form_def :
    ramanujanMod691Form =
      (691 : ℂ) • ModularForm.E (by norm_num : 3 ≤ 12) -
        (65520 : ℂ) • CuspForm.toModularFormₗ CuspForm.discriminant := by rfl

/-- Pointwise evaluation of `ramanujanMod691Form`. -/
@[simp]
theorem ramanujanMod691Form_apply (τ : ℍ) :
    ramanujanMod691Form τ =
      691 * ModularForm.E (by norm_num : 3 ≤ 12) τ - 65520 * CuspForm.discriminant τ := by rfl

private lemma qExpansion_coeff_ramanujanMod691Form (n : ℕ) :
    (qExpansion 1 ramanujanMod691Form).coeff n =
      691 * (qExpansion 1 (ModularForm.E (by norm_num : 3 ≤ 12))).coeff n -
        65520 * (qExpansion 1 ModularForm.discriminant).coeff n := by
  have hfun : (⇑ramanujanMod691Form : ℍ → ℂ) =
      ⇑((691 : ℂ) • ModularForm.E (by norm_num : 3 ≤ 12)) -
        ⇑((65520 : ℂ) • CuspForm.toModularFormₗ CuspForm.discriminant) := by
    rw [ramanujanMod691Form_def]; rfl
  rw [hfun, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL2Z,
    show (⇑((691 : ℂ) • ModularForm.E (by norm_num : 3 ≤ 12)) : ℍ → ℂ) =
      (691 : ℂ) • ⇑(ModularForm.E (by norm_num : 3 ≤ 12)) from rfl,
    show (⇑((65520 : ℂ) • CuspForm.toModularFormₗ CuspForm.discriminant) : ℍ → ℂ) =
      (65520 : ℂ) • ⇑(CuspForm.toModularFormₗ CuspForm.discriminant) from rfl,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL2Z,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL2Z,
    map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul]
  rfl

/-- The constant Fourier coefficient of `691 · E₁₂ - 65520 · Δ` equals `691`. -/
theorem qExpansion_coeff_ramanujanMod691Form_zero :
    (qExpansion 1 ramanujanMod691Form).coeff 0 = 691 := by
  rw [qExpansion_coeff_ramanujanMod691Form, TauCeti.ModularForm.E_twelve_qExpansion_coeff 0,
    TauCeti.ModularForm.discriminant_qExpansion_coeff_zero]; norm_num

/-- The `q¹`-coefficient of `691 · E₁₂ - 65520 · Δ` equals `0`. -/
theorem qExpansion_coeff_ramanujanMod691Form_one :
    (qExpansion 1 ramanujanMod691Form).coeff 1 = 0 := by
  rw [qExpansion_coeff_ramanujanMod691Form, TauCeti.ModularForm.E_twelve_qExpansion_coeff 1,
    ModularForm.discriminant_qExpansion_coeff_one]
  simp only [one_ne_zero, ↓reduceIte, ArithmeticFunction.sigma_one, Nat.cast_one, mul_one]; norm_num

/-- **Ramanujan's congruence `τ(n) ≡ σ₁₁(n) (mod 691)`**, deduced directly from the level-one
Sturm bound `projectiveSturmBound 12 ⊤ = 1` using only the coefficients `n = 0, 1`. -/
theorem ramanujan_mod_691_congruence (n : ℕ) (hn : 1 ≤ n) :
    (691 : ℤ) ∣
      ((TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n).choose -
        (ArithmeticFunction.sigma 11 n : ℤ)) := by
  have hall := levelOne_sturm_congruence_of_ideal (Int.castRingHom ℂ)
    (Ideal.span {(691 : ℤ)}) ramanujanMod691Form fun m hm ↦ by
      rw [projectiveSturmBound_twelve_top] at hm
      interval_cases m
      · exact ⟨691, Ideal.subset_span (Set.mem_singleton _), by
          rw [qExpansion_coeff_ramanujanMod691Form_zero]; norm_num⟩
      · exact ⟨0, Ideal.zero_mem _, by
          rw [qExpansion_coeff_ramanujanMod691Form_one]; norm_num⟩
  obtain ⟨z, hz, hz_eq⟩ := hall n
  have hzdvd : (691 : ℤ) ∣ z := Ideal.mem_span_singleton.mp (SetLike.mem_coe.mp hz)
  have hn0 : n ≠ 0 := by omega
  set τn : ℤ := (TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n).choose
  have hτn : (qExpansion 1 ModularForm.discriminant).coeff n = (τn : ℂ) :=
    (TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n).choose_spec
  have hcoeff_eq : (qExpansion 1 ramanujanMod691Form).coeff n =
      ((65520 * ((ArithmeticFunction.sigma 11 n : ℤ) - τn) : ℤ) : ℂ) := by
    rw [qExpansion_coeff_ramanujanMod691Form, TauCeti.ModularForm.E_twelve_qExpansion_coeff n,
      ite_eq_right_iff.mpr fun h ↦ absurd h hn0, hτn]
    push_cast; ring
  have hz_int : z = 65520 * ((ArithmeticFunction.sigma 11 n : ℤ) - τn) := by
    simp only [Int.coe_castRingHom] at hz_eq; exact_mod_cast (hz_eq.trans hcoeff_eq)
  have hdvd : (691 : ℤ) ∣ 65520 * (τn - (ArithmeticFunction.sigma 11 n : ℤ)) := by
    rw [show 65520 * (τn - (ArithmeticFunction.sigma 11 n : ℤ)) = -z by rw [hz_int]; ring]
    exact dvd_neg.mpr hzdvd
  have hcop : IsCoprime (691 : ℤ) 65520 := by exact_mod_cast (by decide : Nat.Coprime 691 65520)
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- The height-one prime ideal `(p)` in the ring of integers `𝓞 ℚ` for any rational prime `p`. -/
noncomputable def ratHeightOnePrime (p : ℕ) (hp : p.Prime) :
    IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) where
  asIdeal := Ideal.span {(p : NumberField.RingOfIntegers ℚ)}
  isPrime := by
    let e : NumberField.RingOfIntegers ℚ ≃+* ℤ := NumberField.RingOfIntegers.equiv ℤ
    have hmap : Ideal.span {(p : NumberField.RingOfIntegers ℚ)} =
        (Ideal.span {(p : ℤ)}).comap e.toRingHom := by
      ext x; simp only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        Ideal.mem_span_singleton]
      exact ⟨fun ⟨q, hq⟩ ↦ ⟨e q, by rw [hq, map_mul, map_natCast]⟩,
        fun ⟨q, hq⟩ ↦ ⟨e.symm q, e.injective (by rw [map_mul, map_natCast, e.apply_symm_apply,
          hq])⟩⟩
    rw [hmap]
    have : (Ideal.span {(p : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
        (Nat.prime_iff_prime_int.mp hp)
    exact Ideal.comap_isPrime e.toRingHom _
  ne_bot := by
    rw [Submodule.ne_bot_iff]
    exact ⟨(p : NumberField.RingOfIntegers ℚ), Ideal.subset_span (Set.mem_singleton _),
      Nat.cast_ne_zero.mpr hp.ne_zero⟩

/-- Unfolding lemma for `ratHeightOnePrime`. -/
@[simp]
theorem ratHeightOnePrime_asIdeal (p : ℕ) (hp : p.Prime) :
    (ratHeightOnePrime p hp).asIdeal = Ideal.span {(p : NumberField.RingOfIntegers ℚ)} := by rfl

private lemma qExpansionAt_mcast_group {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)}
    [Γ₁.HasDetOne] [Γ₁.IsArithmetic] [Γ₂.HasDetOne] [Γ₂.IsArithmetic] (hΓ : Γ₁ = Γ₂)
    {k : ℤ} (f : ModularForm Γ₂ k) (γ : SL(2, ℤ)) :
    ModularForm.qExpansionAt γ (ModularForm.mcast rfl f hΓ) = ModularForm.qExpansionAt γ f := by
  subst hΓ; rfl

/- Explicit number-field DVR witness at `(ℚ, (691))`: applying `sturm_congruence_numberFieldDVR`
directly to `ramanujanMod691Form` yields mod-`691` vanishing of every Fourier coefficient. -/
private theorem ramanujanMod691Form_numberFieldDVR_witness :
    let 𝔭 := ratHeightOnePrime 691 (by norm_num)
    ∀ n : ℕ, (qExpansion 1 ramanujanMod691Form).coeff n ∈
      numberFieldDVREmbed (Rat.castHom ℂ) 𝔭 ''
        (IsLocalRing.maximalIdeal (NumberFieldDVR ℚ 𝔭) : Set (NumberFieldDVR ℚ 𝔭)) := by
  intro 𝔭
  have htop_eq : ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) = 𝒮ℒ := by
    ext g; simp [MonoidHom.mem_range]
  let f : ModularForm ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) 12 :=
    ModularForm.mcast rfl ramanujanMod691Form htop_eq
  have h691 : numberFieldDVREmbed (Rat.castHom ℂ) 𝔭
      (algebraMap (NumberField.RingOfIntegers ℚ) (NumberFieldDVR ℚ 𝔭) 691) = 691 := by
    rw [numberFieldDVREmbed_algebraMap]
    change Rat.castHom ℂ (algebraMap (NumberField.RingOfIntegers ℚ) ℚ 691) = 691
    rw [map_ofNat, map_ofNat]
  have hf_int : f ∈ TauCeti.ModularForm.integralAtCusps
      (numberFieldDVREmbed (Rat.castHom ℂ) 𝔭).range
      ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)) 12 := by
    rw [TauCeti.ModularForm.mem_integralAtCusps_iff]; intro γ n
    rw [qExpansionAt_mcast_group htop_eq, ModularForm.qExpansionAt_SL2Z]
    rcases eq_or_ne n 0 with rfl | hn0
    · exact ⟨algebraMap _ _ 691, h691.trans qExpansion_coeff_ramanujanMod691Form_zero.symm⟩
    · set τn : ℤ := (TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n).choose
      have hτn : (qExpansion 1 ModularForm.discriminant).coeff n = (τn : ℂ) :=
        (TauCeti.ModularForm.exists_discriminant_qExpansion_coeff_eq_intCast n).choose_spec
      let m : ℤ := 65520 * ((ArithmeticFunction.sigma 11 n : ℤ) - τn)
      refine ⟨algebraMap (NumberField.RingOfIntegers ℚ) (NumberFieldDVR ℚ 𝔭) (m : _), ?_⟩
      rw [numberFieldDVREmbed_algebraMap, qExpansion_coeff_ramanujanMod691Form,
        TauCeti.ModularForm.E_twelve_qExpansion_coeff n,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn0, hτn]
      change Rat.castHom ℂ (algebraMap (NumberField.RingOfIntegers ℚ) ℚ (m : _)) = _
      rw [map_intCast, map_intCast]; dsimp only [m]; push_cast; ring
  have hw1 : (projectiveWidthInfty (⊤ : Subgroup SL(2, ℤ)) : ℝ) = 1 := by
    rw [projectiveWidthInfty_top]; norm_num
  have hper : (projectiveWidthInfty (⊤ : Subgroup SL(2, ℤ)) : ℝ) ∈
      ((⊤ : Subgroup SL(2, ℤ)).map (mapGL ℝ)).strictPeriods := by
    rw [hw1, htop_eq, Subgroup.strictPeriods_SL2Z]; exact AddSubgroup.mem_zmultiples 1
  have hall := sturm_congruence_numberFieldDVR (Rat.castHom ℂ) 𝔭 f hf_int hper fun n hn ↦ by
    rw [hw1]; rw [projectiveSturmBound_twelve_top] at hn
    change (qExpansion 1 ramanujanMod691Form).coeff n ∈ _
    interval_cases n
    · refine ⟨algebraMap _ _ 691, ?_, h691.trans qExpansion_coeff_ramanujanMod691Form_zero.symm⟩
      rw [SetLike.mem_coe, IsLocalization.AtPrime.to_map_mem_maximal_iff
        (S := NumberFieldDVR ℚ 𝔭) (I := 𝔭.asIdeal)]
      exact Ideal.subset_span (Set.mem_singleton _)
    · exact ⟨0, Ideal.zero_mem _, by rw [map_zero, qExpansion_coeff_ramanujanMod691Form_one]⟩
  intro n; simpa [hw1, f] using hall n

/-- Explicit `Γ₀(11)` weight-`2` witness: `η(τ)² η(11τ)²` realizes `B_cusp(2, Γ₀(11)) = 1` and
`B(2, Γ₀(11)) = 2` while its leading coefficient `a₁ = 1` does not vanish modulo any prime `p`. -/
theorem gamma0ElevenWeightTwoCuspForm_nonvanishing_mod_prime (p : ℕ) (hp : p.Prime) :
    cuspFormSturmBound 2 (CongruenceSubgroup.Gamma0 11) = 1 ∧
      projectiveSturmBound 2 (CongruenceSubgroup.Gamma0 11) = 2 ∧
      (qExpansion 1 (gamma0ElevenWeightTwoCuspForm : ℍ → ℂ)).coeff 1 ∉
        Int.castRingHom ℂ '' (Ideal.span {(p : ℤ)} : Set ℤ) := by
  refine ⟨cuspFormSturmBound_two_Gamma0_eleven, projectiveSturmBound_two_Gamma0_eleven, ?_⟩
  rintro ⟨z, hz, hz_eq⟩
  simp only [qExpansion_coeff_one_gamma0ElevenWeightTwoCuspForm, Int.coe_castRingHom] at hz_eq
  have hz1 : z = 1 := by exact_mod_cast hz_eq
  have hdvd : (p : ℤ) ∣ 1 := Ideal.mem_span_singleton.mp (hz1 ▸ SetLike.mem_coe.mp hz)
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hdvd))

end PaperLib.ModularForm

end
