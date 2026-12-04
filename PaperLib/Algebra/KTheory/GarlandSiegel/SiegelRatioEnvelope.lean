/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.BalancedSiegelCover
public import PaperLib.Algebra.KTheory.GarlandSiegel.UnipotentCocycleGrowth

/-!
# Balanced Siegel Ratio Envelopes, Northcott Finiteness, and Gap Block Maps

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`BalancedSiegelCover` and `UnipotentCocycleGrowth`, the local-to-global Iwasawa envelope and
sandwich estimates on balanced Siegel domains over an arbitrary number field `F₀`:

1. **Northcott Integer Finiteness and Contiguous Gap Block Maps**:
   proves `finite_bounded_int` and the contiguous monotone block-counting properties `gapBlocks`,
   `gapBlocks_zero`, `stepBlocks_gap`, and `gapBlocks_coarse`.
2. **Balanced Siegel Profiles and Envelope Comparison (`HasBalProfile`, `siegel_ratio_le`,
   `iwasawa_sandwich_le`)**:
   packages cross-place balanced Siegel witnesses via `HasBalProfile`, compares global profile
   ratios `t i / t j` against `1 + archEnv s`, and bounds Iwasawa-sandwiched perturbation entries.
-/

public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set Topology
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.UnipotentCocycleGrowth
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open PaperLib.Algebra.KTheory.GarlandSiegel.SiegelShellMoment
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.RationalCuspLift
open PaperLib.Algebra.KTheory.GarlandSiegel.BalancedSiegelCover
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal Pointwise

namespace PaperLib.Algebra.KTheory.GarlandSiegel.SiegelRatioEnvelope

/-! ### 1. Northcott Finiteness and Contiguous Gap Block Maps -/

/-- Northcott finiteness for algebraic integers with bounded archimedean valuations
(`\label{lem:gs-sre-northcott}`). -/
theorem finite_bounded_int (F₀ : Type*) [Field F₀] [NumberField F₀] (R : ℝ) :
    { y : 𝓞 F₀ | ∀ w : InfinitePlace F₀, w (algebraMap (𝓞 F₀) F₀ y) ≤ R }.Finite := by
  refine Set.Finite.of_finite_image
    ((NumberField.Embeddings.finite_of_norm_le F₀ ℂ R).subset ?_)
    (IsFractionRing.injective (𝓞 F₀) F₀).injOn
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨RingOfIntegers.isIntegral_coe y, fun φ ↦ hy (InfinitePlace.mk φ)⟩

/-- Gap-counting block map counting consecutive steps `m < i` with `R < t m / t (m + 1)`
(`\label{lem:gs-sre-northcott}`). -/
@[expose] def gapBlocks {N : ℕ} (t : Fin N → ℝ) (R : ℝ) (i : Fin N) : ℕ :=
  ((Finset.univ : Finset (Fin N)).filter fun m : Fin N ↦
    ∃ hm : m.1 + 1 < N, R < t m / t ⟨m.1 + 1, hm⟩ ∧ m.1 < i.1).card

/-- Vanishing of `gapBlocks` at index `0` (`\label{lem:gs-sre-northcott}`). -/
@[scoped simp]
theorem gapBlocks_zero {N : ℕ} (t : Fin N → ℝ) (R : ℝ) (i : Fin N) (hi : i.1 = 0) :
    gapBlocks t R i = 0 := by
  dsimp [gapBlocks]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro m _ ⟨_, _, hlt⟩
  omega

/-- Every `gapBlocks t R` satisfies `StepBlocks` (`\label{lem:gs-sre-northcott}`). -/
theorem stepBlocks_gap {N : ℕ} (t : Fin N → ℝ) (R : ℝ) :
    StepBlocks (gapBlocks t R) := by
  have hmono : Monotone (gapBlocks t R) := fun i j hij ↦ by
    dsimp [gapBlocks]
    refine Finset.card_le_card fun m hm ↦ ?_
    rw [Finset.mem_filter] at hm ⊢
    rcases hm with ⟨hu, hmN, hR, hmi⟩
    exact ⟨hu, hmN, hR, lt_of_lt_of_le hmi hij⟩
  have hsucc : ∀ (m : ℕ) (hm : m + 1 < N),
      gapBlocks t R ⟨m + 1, hm⟩ ≤ gapBlocks t R ⟨m, Nat.lt_of_succ_lt hm⟩ + 1 := fun m hm ↦ by
    dsimp [gapBlocks]
    let mFin : Fin N := ⟨m, Nat.lt_of_succ_lt hm⟩
    let S₀ := (Finset.univ : Finset (Fin N)).filter fun l : Fin N ↦
      ∃ hl : l.1 + 1 < N, R < t l / t ⟨l.1 + 1, hl⟩ ∧ l.1 < m
    have hsub : ((Finset.univ : Finset (Fin N)).filter fun l : Fin N ↦
        ∃ hl : l.1 + 1 < N, R < t l / t ⟨l.1 + 1, hl⟩ ∧ l.1 < m + 1) ⊆
        insert mFin S₀ := fun l hl ↦ by
      rw [Finset.mem_filter] at hl
      rcases hl with ⟨hu, hlN, hR, hlm⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlm with hlt | heq
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hu, hlN, hR, hlt⟩)
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext heq))
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le mFin S₀)
  refine ⟨hmono, fun i j hij ↦ ?_⟩
  have hlt_ij : i.1 < j.1 := by
    by_contra hge
    have hgb := hmono (not_lt.mp hge)
    omega
  have hex : ∀ d : ℕ, ∀ q : Fin N, q.1 = i.1 + d → gapBlocks t R i + 1 ≤ gapBlocks t R q →
      ∃ k : Fin N, gapBlocks t R k = gapBlocks t R i + 1 := by
    intro d
    induction d with
    | zero =>
      intro q hq hgb
      have hqi : q = i := Fin.ext (by omega)
      subst hqi
      omega
    | succ d ih =>
      intro q hq hgb
      let p : Fin N := ⟨i.1 + d, by omega⟩
      have hqp : gapBlocks t R q ≤ gapBlocks t R p + 1 := by
        have hmN : (i.1 + d) + 1 < N := by omega
        have hq_eq : q = ⟨(i.1 + d) + 1, hmN⟩ := Fin.ext (by omega)
        rw [hq_eq]
        exact hsucc (i.1 + d) hmN
      by_cases hle : gapBlocks t R i + 1 ≤ gapBlocks t R p
      · exact ih p rfl hle
      · exact ⟨q, by omega⟩
  exact hex (j.1 - i.1) j (by omega) (by omega)

/-- Block-coarsening of `gapBlocks` across profile equivalence `Λ⁻¹ * t ≤ t' ≤ Λ * t` when
`Λ ^ 2 * R₁ ≤ R₂` (`\label{lem:gs-sre-northcott}`). -/
theorem gapBlocks_coarse {N : ℕ} {t t' : Fin N → ℝ} {Λ R₁ R₂ : ℝ}
    (ht : ∀ k : Fin N, 0 < t k) (hΛ : 1 ≤ Λ)
    (heq_prof : ∀ k : Fin N, Λ⁻¹ * t k ≤ t' k ∧ t' k ≤ Λ * t k)
    (hR : Λ ^ 2 * R₁ ≤ R₂) {i j : Fin N}
    (hij : gapBlocks t R₁ i = gapBlocks t R₁ j) :
    gapBlocks t' R₂ i = gapBlocks t' R₂ j := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hno_gap : ∀ {p q : Fin N}, p ≤ q → gapBlocks t R₁ p = gapBlocks t R₁ q →
      gapBlocks t' R₂ p = gapBlocks t' R₂ q := by
    intro p q hpq hgb
    have hsub₁ : ((Finset.univ : Finset (Fin N)).filter fun m : Fin N ↦
        ∃ hm : m.1 + 1 < N, R₁ < t m / t ⟨m.1 + 1, hm⟩ ∧ m.1 < p.1) ⊆
      ((Finset.univ : Finset (Fin N)).filter fun m : Fin N ↦
        ∃ hm : m.1 + 1 < N, R₁ < t m / t ⟨m.1 + 1, hm⟩ ∧ m.1 < q.1) := fun m hm ↦ by
      rw [Finset.mem_filter] at hm ⊢
      rcases hm with ⟨hu, hmN, hR_m, hmp⟩
      exact ⟨hu, hmN, hR_m, lt_of_lt_of_le hmp hpq⟩
    have heq_set₁ := Finset.eq_of_subset_of_card_le hsub₁ (le_of_eq hgb.symm)
    dsimp [gapBlocks]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hmN, hR₂_m, hmp⟩ ↦ ⟨hmN, hR₂_m, lt_of_lt_of_le hmp hpq⟩,
      fun ⟨hmN, hR₂_m, hmq⟩ ↦ ⟨hmN, hR₂_m, ?_⟩⟩
    by_contra hnot_lt
    have ht'_pos : 0 < t' ⟨m.1 + 1, hmN⟩ :=
      lt_of_lt_of_le (mul_pos (inv_pos.mpr hΛ_pos) (ht ⟨m.1 + 1, hmN⟩))
        (heq_prof ⟨m.1 + 1, hmN⟩).1
    have hrat_le : t' m / t' ⟨m.1 + 1, hmN⟩ ≤ Λ ^ 2 * (t m / t ⟨m.1 + 1, hmN⟩) := by
      rw [div_le_iff₀ ht'_pos]
      have h1 : Λ * (t ⟨m.1 + 1, hmN⟩)⁻¹ * t' ⟨m.1 + 1, hmN⟩ ≥ 1 := by
        have hm1 := (heq_prof ⟨m.1 + 1, hmN⟩).1
        have hmul := mul_le_mul_of_nonneg_left hm1
          (mul_pos hΛ_pos (inv_pos.mpr (ht ⟨m.1 + 1, hmN⟩))).le
        have hcanc : Λ * (t ⟨m.1 + 1, hmN⟩)⁻¹ * (Λ⁻¹ * t ⟨m.1 + 1, hmN⟩) = 1 := by
          field_simp [hΛ_pos.ne', (ht ⟨m.1 + 1, hmN⟩).ne']
        linarith
      have htm_nn : 0 ≤ Λ * t m := mul_nonneg hΛ_pos.le (ht m).le
      calc t' m ≤ Λ * t m := (heq_prof m).2
        _ ≤ (Λ * t m) * (Λ * (t ⟨m.1 + 1, hmN⟩)⁻¹ * t' ⟨m.1 + 1, hmN⟩) :=
            le_mul_of_one_le_right htm_nn h1
        _ = Λ ^ 2 * (t m / t ⟨m.1 + 1, hmN⟩) * t' ⟨m.1 + 1, hmN⟩ := by
            rw [div_eq_mul_inv]
            ring
    have hR₁_lt : R₁ < t m / t ⟨m.1 + 1, hmN⟩ := by
      by_contra hle₁
      have hle_prod : Λ ^ 2 * (t m / t ⟨m.1 + 1, hmN⟩) ≤ R₂ :=
        (mul_le_mul_of_nonneg_left (not_lt.mp hle₁) (sq_nonneg Λ)).trans hR
      linarith
    have hm_in_q : m ∈ ((Finset.univ : Finset (Fin N)).filter fun l : Fin N ↦
        ∃ hl : l.1 + 1 < N, R₁ < t l / t ⟨l.1 + 1, hl⟩ ∧ l.1 < q.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmN, hR₁_lt, hmq⟩
    rw [← heq_set₁, Finset.mem_filter] at hm_in_q
    rcases hm_in_q with ⟨_, _, _, hmp⟩
    exact hnot_lt hmp
  rcases le_total i j with hij_le | hji_le
  · exact hno_gap hij_le hij
  · exact (hno_gap hji_le hij.symm).symm

/-! ### 2. Balanced Siegel Profiles, Ratio Envelopes, and Sandwich Estimates -/

/-- Witness predicate that `x : ArchProd F₀ N` belongs to `BalSiegel F₀ N c₀ M B` with unimodular
global profile `t : Fin N → ℝ` (`\label{def:gs-sre-profile}`). -/
@[expose] def HasBalProfile (F₀ : Type*) [Field F₀] (N : ℕ) (c₀ M B : ℝ)
    (x : ArchProd F₀ N) (t : Fin N → ℝ) : Prop :=
  (∀ i, 0 < t i) ∧
  (∀ (i : ℕ) (hi : i + 1 < N), c₀ * t ⟨i + 1, hi⟩ ≤ t ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
  (∏ i : Fin N, t i = 1) ∧
  (∀ w : RealPlace F₀, ∃ (u : GL (Fin N) ℝ) (d : Fin N → ℝ) (k : GL (Fin N) ℝ),
    u ∈ TauCeti.upperUnitriangularGroup (Fin N) ℝ ∧
    (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) ℝ) i j‖ ≤ M) ∧
    (∀ i, 0 < d i) ∧
    (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
    (∀ i, B⁻¹ * t i ≤ d i ∧ d i ≤ B * t i) ∧
    k ∈ unitarySubgroup (GL (Fin N) ℝ) ∧
    (x.1 w).1 = (u : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal (fun i ↦ d i) *
      (k : Matrix (Fin N) (Fin N) ℝ)) ∧
  (∀ w : ComplexPlace F₀, ∃ (u : GL (Fin N) ℂ) (d : Fin N → ℝ) (k : GL (Fin N) ℂ),
    u ∈ TauCeti.upperUnitriangularGroup (Fin N) ℂ ∧
    (∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ M) ∧
    (∀ i, 0 < d i) ∧
    (∀ (i : ℕ) (hi : i + 1 < N), c₀ * d ⟨i + 1, hi⟩ ≤ d ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
    (∀ i, B⁻¹ * t i ≤ d i ∧ d i ≤ B * t i) ∧
    k ∈ unitarySubgroup (GL (Fin N) ℂ) ∧
    (x.2 w).1 = (u : Matrix (Fin N) (Fin N) ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) *
      (k : Matrix (Fin N) (Fin N) ℂ))

/-- Equivalence between `BalSiegel` membership and existence of `HasBalProfile`
(`\label{def:gs-sre-profile}`). -/
@[scoped simp]
theorem mem_balSiegel_profile {F₀ : Type*} [Field F₀] {N : ℕ} {c₀ M B : ℝ} {x : ArchProd F₀ N} :
    x ∈ BalSiegel F₀ N c₀ M B ↔ ∃ t : Fin N → ℝ, HasBalProfile F₀ N c₀ M B x t :=
  Iff.rfl

/-- Identity profile witness `HasBalProfile F₀ N 1 0 1 1 (fun _ ↦ 1)`
(`\label{def:gs-sre-profile}`). -/
theorem one_hasBalProfile (F₀ : Type*) [Field F₀] (N : ℕ) :
    HasBalProfile F₀ N 1 0 1 1 (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ one_pos, fun _ _ ↦ by norm_num, Finset.prod_const_one,
    fun _ ↦ ⟨1, fun _ ↦ 1, 1, one_mem _, fun i j hij ↦ ?_, fun _ ↦ one_pos,
      fun _ _ ↦ by norm_num, fun _ ↦ ⟨by norm_num, by norm_num⟩, one_mem _, ?_⟩,
    fun _ ↦ ⟨1, fun _ ↦ 1, 1, one_mem _, fun i j hij ↦ ?_, fun _ ↦ one_pos,
      fun _ _ ↦ by norm_num, fun _ ↦ ⟨by norm_num, by norm_num⟩, one_mem _, ?_⟩⟩
  · rw [Units.val_one, Matrix.one_apply_ne hij.ne, norm_zero]
  · change (1 : Matrix (Fin N) (Fin N) ℝ) = _
    simp
  · rw [Units.val_one, Matrix.one_apply_ne hij.ne, norm_zero]
  · change (1 : Matrix (Fin N) (Fin N) ℂ) = _
    simp

private theorem mul_three_norm {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    (A B C : Matrix (Fin N) (Fin N) 𝕜) {MA MB MC : ℝ}
    (hMA : 0 ≤ MA) (hMB : 0 ≤ MB)
    (hA : ∀ i p : Fin N, ‖A i p‖ ≤ MA)
    (hB : ∀ p q : Fin N, ‖B p q‖ ≤ MB)
    (hC : ∀ q j : Fin N, ‖C q j‖ ≤ MC) (i j : Fin N) :
    ‖(A * B * C) i j‖ ≤ (N : ℝ) ^ 2 * MA * MB * MC := by
  rw [Matrix.mul_apply]
  calc ‖∑ q : Fin N, (A * B) i q * C q j‖
      ≤ ∑ q : Fin N, ‖(A * B) i q * C q j‖ := norm_sum_le _ _
    _ ≤ ∑ _q : Fin N, ∑ _p : Fin N, (MA * MB * MC) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul (hA i p) (hB p q) (norm_nonneg _) hMA)
          (hC q j) (norm_nonneg _) (mul_nonneg hMA hMB)
    _ = (N : ℝ) ^ 2 * MA * MB * MC := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem upper_inv_le {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {u : GL (Fin N) 𝕜} (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜)
    (hbnd : ∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M) :
    (∀ i j : Fin N, ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ (1 + M) ^ N) ∧
      (∀ i j : Fin N, ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ (1 + M) ^ N) := by
  have hu_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu
  have huinv_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem hu)
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → (1 + M) ^ a ≤ (1 + M) ^ b :=
    fun hab ↦ pow_le_pow_right₀ (by linarith) hab
  have hu_all : ∀ i j : Fin N, ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ (1 + M) ^ N := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · have h1 : M ≤ (1 + M) ^ 1 := by simp
      exact (hbnd i j hij).trans (h1.trans (hpow_mono (Nat.one_le_of_lt j.isLt)))
    · rw [hu_tri.apply_diag i, norm_one]
      exact one_le_pow₀ (by linarith)
    · rw [hu_tri.isUpperTriangular hji, norm_zero]
      positivity
  have hgeom : ∀ d : ℕ, 1 + ∑ r : Fin d, M * (1 + M) ^ r.1 = (1 + M) ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← add_assoc, ih, pow_succ]
      ring
  have hinv_step : ∀ d : ℕ, ∀ i j : Fin N, j.1 = i.1 + d →
      ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ (1 + M) ^ d := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i j hjd
      by_cases hd0 : d = 0
      · have hij_eq : i = j := Fin.ext (by omega)
        subst hij_eq
        subst hd0
        rw [huinv_tri.apply_diag i, norm_one, pow_zero]
      · have hij : i < j := by omega
        have hmul0 : (((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) *
            (u : Matrix (Fin N) (Fin N) 𝕜)) i j = 0 := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply_ne hij.ne]
        rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          hu_tri.apply_diag j, mul_one] at hmul0
        rw [eq_neg_of_add_eq_zero_left hmul0, norm_neg]
        let f (r : Fin d) : Fin N := ⟨i.1 + r.1, by omega⟩
        let S_act := (Finset.univ.erase j).filter fun k : Fin N ↦ i.1 ≤ k.1 ∧ k.1 < j.1
        have hsum_eq : (∑ k ∈ Finset.univ.erase j,
            ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i k *
              (u : Matrix (Fin N) (Fin N) 𝕜) k j‖) =
            ∑ k ∈ S_act,
              ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i k *
                (u : Matrix (Fin N) (Fin N) 𝕜) k j‖ := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase j)
            (fun k : Fin N ↦ i.1 ≤ k.1 ∧ k.1 < j.1)]
          have hz : (∑ k ∈ (Finset.univ.erase j).filter
              (fun k : Fin N ↦ ¬ (i.1 ≤ k.1 ∧ k.1 < j.1)),
              ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i k *
                (u : Matrix (Fin N) (Fin N) 𝕜) k j‖) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk_er := (Finset.mem_filter.mp hk).1
            have hnot := (Finset.mem_filter.mp hk).2
            have hkj_ne : k ≠ j := (Finset.mem_erase.mp hk_er).1
            by_cases hik : k < i
            · rw [huinv_tri.isUpperTriangular hik, zero_mul, norm_zero]
            · have hjk : j < k := by omega
              rw [hu_tri.isUpperTriangular hjk, mul_zero, norm_zero]
          rw [hz, add_zero]
        have hbij : (∑ k ∈ S_act,
            ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i k *
              (u : Matrix (Fin N) (Fin N) 𝕜) k j‖) =
            ∑ r : Fin d,
              ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i (f r) *
                (u : Matrix (Fin N) (Fin N) 𝕜) (f r) j‖ := by
          refine Finset.sum_bij (fun k hk ↦ ⟨k.1 - i.1, by
              have h := (Finset.mem_filter.mp hk).2
              omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun k₁ hk₁ k₂ hk₂ heq ↦ by
              have h₁ := (Finset.mem_filter.mp hk₁).2
              have h₂ := (Finset.mem_filter.mp hk₂).2
              have hv : k₁.1 - i.1 = k₂.1 - i.1 := congrArg Fin.val heq
              exact Fin.ext (by omega))
            (fun r _ ↦ ⟨f r, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
              ⟨Fin.ne_of_val_ne (by
                dsimp [f]
                omega), Finset.mem_univ _⟩,
              by
                dsimp [f]
                omega,
              by
                dsimp [f]
                omega⟩, Fin.ext (by
              dsimp [f]
              omega)⟩)
            (fun k hk ↦ by
              have h := (Finset.mem_filter.mp hk).2
              have hfk : f ⟨k.1 - i.1, by omega⟩ = k := Fin.ext (by
                dsimp [f]
                omega)
              rw [hfk])
        have hsub : (∑ r : Fin d,
            ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i (f r) *
              (u : Matrix (Fin N) (Fin N) 𝕜) (f r) j‖) ≤
            ∑ r : Fin d, M * (1 + M) ^ r.1 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul, mul_comm]
          have hfr_lt : f r < j := by
            change i.1 + r.1 < j.1
            omega
          exact mul_le_mul (hbnd (f r) j hfr_lt) (ih r.1 r.isLt i (f r) rfl)
            (norm_nonneg _) hM
        calc ‖∑ k ∈ Finset.univ.erase j,
                ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i k *
                  (u : Matrix (Fin N) (Fin N) 𝕜) k j‖
            ≤ ∑ k ∈ Finset.univ.erase j,
                ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i k *
                  (u : Matrix (Fin N) (Fin N) 𝕜) k j‖ := norm_sum_le _ _
          _ ≤ 1 + ∑ r : Fin d, M * (1 + M) ^ r.1 := by
              rw [hsum_eq, hbij]
              linarith
          _ = (1 + M) ^ d := hgeom d
  refine ⟨hu_all, fun i j ↦ ?_⟩
  rcases le_or_gt i j with hij | hji
  · exact (hinv_step (j.1 - i.1) i j (by omega)).trans (hpow_mono (by omega))
  · rw [huinv_tri.isUpperTriangular hji, norm_zero]
    positivity

private theorem unitary_entry_le {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    {k : GL (Fin N) 𝕜} (hk : k ∈ unitarySubgroup (GL (Fin N) 𝕜)) (i j : Fin N) :
    ‖(k : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ 1 := by
  have hk_mat := TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup.mp hk
  rw [Matrix.mem_unitaryGroup_iff'] at hk_mat
  have hjj := congrArg (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ RCLike.re (A j j)) hk_mat
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, RCLike.one_re, map_sum] at hjj
  have hterm : ∀ l : Fin N,
      RCLike.re (star ((k : Matrix (Fin N) (Fin N) 𝕜) l j) *
        (k : Matrix (Fin N) (Fin N) 𝕜) l j) =
        ‖(k : Matrix (Fin N) (Fin N) 𝕜) l j‖ ^ 2 := fun l ↦ by
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  simp_rw [hterm] at hjj
  have hle : ‖(k : Matrix (Fin N) (Fin N) 𝕜) i j‖ ^ 2 ≤ 1 := by
    rw [← hjj]
    exact Finset.single_le_sum
      (f := fun l : Fin N ↦ ‖(k : Matrix (Fin N) (Fin N) 𝕜) l j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg ((k : Matrix (Fin N) (Fin N) 𝕜) i j)]

private theorem local_iwasawa_env {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) {u k : GL (Fin N) 𝕜} {d : Fin N → ℝ}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜)
    (hbnd : ∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M)
    (hd : ∀ i, 0 < d i)
    (hk : k ∈ unitarySubgroup (GL (Fin N) 𝕜))
    (hg : g.1 = (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
      (k : Matrix (Fin N) (Fin N) 𝕜)) :
    (∀ i j : Fin N, d i * (d j)⁻¹ ≤ (1 + M) ^ (2 * N) * slEnv g) ∧
      slEnv g ≤ (N : ℝ) ^ 4 * (1 + M) ^ (2 * N) * ∑ i : Fin N, ∑ j : Fin N, d i * (d j)⁻¹ := by
  obtain ⟨hu_le, huinv_le⟩ := upper_inv_le hM hu hbnd
  have hk_le : ∀ i j : Fin N, ‖(k : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ 1 :=
    fun i j ↦ unitary_entry_le hk i j
  have hkinv_le : ∀ i j : Fin N, ‖((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ 1 :=
    fun i j ↦ unitary_entry_le (inv_mem hk) i j
  have hgl_eq : g.toGL = u *
      TauCeti.diagGL (fun i ↦ Units.mk0 (d i : 𝕜) (by exact_mod_cast (hd i).ne')) * k := by
    ext i j
    change g.1 i j = _
    rw [hg, Units.val_mul, Units.val_mul, TauCeti.diagGL_coe]
    rfl
  have hdiag_eq : Matrix.diagonal (fun i : Fin N ↦ (d i : 𝕜)) =
      ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) * g.1 *
        ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) := by
    have h1 : TauCeti.diagGL (fun i : Fin N ↦ Units.mk0 (d i : 𝕜)
        (by exact_mod_cast (hd i).ne')) = u⁻¹ * g.toGL * k⁻¹ := by
      rw [hgl_eq]
      group
    have h2 := congrArg (fun A : GL (Fin N) 𝕜 ↦ (A : Matrix (Fin N) (Fin N) 𝕜)) h1
    rw [TauCeti.diagGL_coe, Units.val_mul, Units.val_mul] at h2
    exact h2
  have hdiag_inv_eq : Matrix.diagonal (fun j : Fin N ↦ (d j : 𝕜)⁻¹) =
      (k : Matrix (Fin N) (Fin N) 𝕜) * (g⁻¹).1 * (u : Matrix (Fin N) (Fin N) 𝕜) := by
    have h1 : (TauCeti.diagGL (fun j : Fin N ↦ Units.mk0 (d j : 𝕜)
        (by exact_mod_cast (hd j).ne')))⁻¹ = k * (g⁻¹).toGL * u := by
      rw [map_inv, hgl_eq]
      group
    have h2 := congrArg (fun A : GL (Fin N) 𝕜 ↦ (A : Matrix (Fin N) (Fin N) 𝕜)) h1
    rw [← map_inv, TauCeti.diagGL_coe, Units.val_mul, Units.val_mul] at h2
    exact h2
  have hd_ub : ∀ i : Fin N, d i ≤ (1 + M) ^ N * matNorm g := fun i ↦ by
    have hii := congrArg (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖A i i‖) hdiag_eq
    rw [Matrix.diagonal_apply_eq, RCLike.norm_ofReal, abs_of_pos (hd i)] at hii
    rw [hii, Matrix.mul_apply]
    calc ‖∑ q : Fin N, (((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) * g.1) i q *
            ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) q i‖
        ≤ ∑ q : Fin N, ∑ p : Fin N, (1 + M) ^ N * ‖g.1 p q‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
          rw [norm_mul, Matrix.mul_apply]
          calc ‖∑ p : Fin N, ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i p * g.1 p q‖ *
                  ‖((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) q i‖
              ≤ (∑ p : Fin N, ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) i p *
                  g.1 p q‖) * 1 :=
                mul_le_mul (norm_sum_le _ _) (hkinv_le q i) (norm_nonneg _)
                  (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            _ ≤ ∑ p : Fin N, (1 + M) ^ N * ‖g.1 p q‖ := by
                rw [mul_one]
                refine Finset.sum_le_sum fun p _ ↦ ?_
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (huinv_le i p) (norm_nonneg _)
      _ = (1 + M) ^ N * matNorm g := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          rfl
  have hdinv_ub : ∀ j : Fin N, (d j)⁻¹ ≤ (1 + M) ^ N * matNorm g⁻¹ := fun j ↦ by
    have hjj := congrArg (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ‖A j j‖) hdiag_inv_eq
    rw [Matrix.diagonal_apply_eq, norm_inv, RCLike.norm_ofReal, abs_of_pos (hd j)] at hjj
    rw [hjj, Matrix.mul_apply]
    calc ‖∑ q : Fin N, ((k : Matrix (Fin N) (Fin N) 𝕜) * (g⁻¹).1) j q *
            (u : Matrix (Fin N) (Fin N) 𝕜) q j‖
        ≤ ∑ q : Fin N, ∑ p : Fin N, (1 + M) ^ N * ‖(g⁻¹).1 p q‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
          rw [norm_mul, Matrix.mul_apply]
          calc ‖∑ p : Fin N, (k : Matrix (Fin N) (Fin N) 𝕜) j p * (g⁻¹).1 p q‖ *
                  ‖(u : Matrix (Fin N) (Fin N) 𝕜) q j‖
              ≤ (∑ p : Fin N, ‖(k : Matrix (Fin N) (Fin N) 𝕜) j p * (g⁻¹).1 p q‖) *
                  (1 + M) ^ N :=
                mul_le_mul (norm_sum_le _ _) (hu_le q j) (norm_nonneg _)
                  (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            _ ≤ ∑ p : Fin N, (1 + M) ^ N * ‖(g⁻¹).1 p q‖ := by
                rw [Finset.sum_mul]
                refine Finset.sum_le_sum fun p _ ↦ ?_
                rw [norm_mul, mul_comm _ ((1 + M) ^ N)]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                calc ‖(k : Matrix (Fin N) (Fin N) 𝕜) j p‖ * ‖(g⁻¹).1 p q‖
                    ≤ 1 * ‖(g⁻¹).1 p q‖ :=
                      mul_le_mul_of_nonneg_right (hk_le j p) (norm_nonneg _)
                  _ = ‖(g⁻¹).1 p q‖ := one_mul _
      _ = (1 + M) ^ N * matNorm g⁻¹ := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          rfl
  have hg_ub : matNorm g ≤ (N : ℝ) ^ 2 * (1 + M) ^ N * ∑ l : Fin N, d l := by
    rw [matNorm_def]
    calc ∑ p : Fin N, ∑ q : Fin N, ‖g.1 p q‖
        ≤ ∑ _p : Fin N, ∑ _q : Fin N, ((1 + M) ^ N * ∑ l : Fin N, d l) := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          rw [hg, Matrix.mul_apply]
          simp_rw [Matrix.mul_diagonal]
          calc ‖∑ l : Fin N, (u : Matrix (Fin N) (Fin N) 𝕜) p l * (d l : 𝕜) *
                  (k : Matrix (Fin N) (Fin N) 𝕜) l q‖
              ≤ ∑ l : Fin N, (1 + M) ^ N * d l := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
                have hdl := hd l
                rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hdl]
                calc ‖(u : Matrix (Fin N) (Fin N) 𝕜) p l‖ * d l *
                        ‖(k : Matrix (Fin N) (Fin N) 𝕜) l q‖
                    ≤ ((1 + M) ^ N * d l) * 1 :=
                      mul_le_mul (mul_le_mul_of_nonneg_right (hu_le p l) hdl.le)
                        (hk_le l q) (norm_nonneg _) (by positivity)
                  _ = (1 + M) ^ N * d l := mul_one _
            _ = (1 + M) ^ N * ∑ l : Fin N, d l := (Finset.mul_sum _ _ _).symm
      _ = (N : ℝ) ^ 2 * (1 + M) ^ N * ∑ l : Fin N, d l := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hginv_ub : matNorm g⁻¹ ≤ (N : ℝ) ^ 2 * (1 + M) ^ N * ∑ l : Fin N, (d l)⁻¹ := by
    have hg_inv_mat : (g⁻¹).1 = ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) *
        Matrix.diagonal (fun l : Fin N ↦ (d l : 𝕜)⁻¹) *
        ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) := by
      have h1 : (g⁻¹).toGL = k⁻¹ *
          (TauCeti.diagGL (fun l : Fin N ↦ Units.mk0 (d l : 𝕜)
            (by exact_mod_cast (hd l).ne')))⁻¹ * u⁻¹ := by
        rw [map_inv, hgl_eq]
        group
      have h2 := congrArg (fun A : GL (Fin N) 𝕜 ↦ (A : Matrix (Fin N) (Fin N) 𝕜)) h1
      change ((g⁻¹).toGL : Matrix (Fin N) (Fin N) 𝕜) = _
      rw [h2, Units.val_mul, Units.val_mul, ← map_inv, TauCeti.diagGL_coe]
      rfl
    rw [matNorm_def]
    calc ∑ p : Fin N, ∑ q : Fin N, ‖(g⁻¹).1 p q‖
        ≤ ∑ _p : Fin N, ∑ _q : Fin N, ((1 + M) ^ N * ∑ l : Fin N, (d l)⁻¹) := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          rw [hg_inv_mat, Matrix.mul_apply]
          simp_rw [Matrix.mul_diagonal]
          calc ‖∑ l : Fin N, ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) p l *
                  (d l : 𝕜)⁻¹ *
                  ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) l q‖
              ≤ ∑ l : Fin N, (1 + M) ^ N * (d l)⁻¹ := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
                have hdl := hd l
                rw [norm_mul, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hdl]
                calc ‖((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) p l‖ * (d l)⁻¹ *
                        ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) l q‖
                    ≤ (1 * (d l)⁻¹) * (1 + M) ^ N :=
                      mul_le_mul (mul_le_mul_of_nonneg_right (hkinv_le p l)
                        (inv_pos.mpr hdl).le) (huinv_le l q) (norm_nonneg _) (by positivity)
                  _ = (1 + M) ^ N * (d l)⁻¹ := by ring
            _ = (1 + M) ^ N * ∑ l : Fin N, (d l)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ = (N : ℝ) ^ 2 * (1 + M) ^ N * ∑ l : Fin N, (d l)⁻¹ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  refine ⟨fun i j ↦ ?_, ?_⟩
  · calc d i * (d j)⁻¹
        ≤ ((1 + M) ^ N * matNorm g) * ((1 + M) ^ N * matNorm g⁻¹) :=
          mul_le_mul (hd_ub i) (hdinv_ub j) (inv_pos.mpr (hd j)).le
            (mul_nonneg (by positivity) (matNorm_nonneg g))
      _ = (1 + M) ^ (2 * N) * slEnv g := by
          rw [slEnv_def, two_mul, pow_add]
          ring
  · calc slEnv g
        = matNorm g * matNorm g⁻¹ := slEnv_def g
      _ ≤ ((N : ℝ) ^ 2 * (1 + M) ^ N * ∑ i : Fin N, d i) *
            ((N : ℝ) ^ 2 * (1 + M) ^ N * ∑ j : Fin N, (d j)⁻¹) :=
          mul_le_mul hg_ub hginv_ub (matNorm_nonneg _)
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ (hd i).le))
      _ = (N : ℝ) ^ 4 * (1 + M) ^ (2 * N) *
            ((∑ i : Fin N, d i) * (∑ j : Fin N, (d j)⁻¹)) := by
          rw [two_mul, pow_add]
          ring
      _ = (N : ℝ) ^ 4 * (1 + M) ^ (2 * N) * ∑ i : Fin N, ∑ j : Fin N, d i * (d j)⁻¹ := by
          congr 1
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _

private theorem local_ratio_le {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} {M B : ℝ}
    (hM : 0 ≤ M) (hB : 1 ≤ B) {t : Fin N → ℝ} (ht : ∀ i, 0 < t i)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) {u k : GL (Fin N) 𝕜} {d : Fin N → ℝ}
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜)
    (huM : ∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M)
    (hd : ∀ i, 0 < d i)
    (hdb : ∀ i, B⁻¹ * t i ≤ d i ∧ d i ≤ B * t i)
    (hk : k ∈ unitarySubgroup (GL (Fin N) 𝕜))
    (hg : g.1 = (u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
      (k : Matrix (Fin N) (Fin N) 𝕜)) :
    (∀ i j : Fin N, t i / t j ≤ B ^ 2 * (1 + M) ^ (2 * N) * slEnv g) ∧
      slEnv g ≤ (N : ℝ) ^ 4 * (B ^ 2 * (1 + M) ^ (2 * N)) *
        ∑ i : Fin N, ∑ j : Fin N, t i / t j := by
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB
  obtain ⟨hloc₁, hloc₂⟩ := local_iwasawa_env hM g hu huM hd hk hg
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have hti : t i ≤ B * d i := by
      have hm := mul_le_mul_of_nonneg_left (hdb i).1 hB_pos.le
      rwa [mul_inv_cancel_left₀ hB_pos.ne'] at hm
    have htj : (t j)⁻¹ ≤ B * (d j)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (ht j)]
      have hm := mul_le_mul_of_nonneg_right (hdb j).2 (inv_pos.mpr (hd j)).le
      rw [mul_inv_cancel₀ (hd j).ne'] at hm
      linarith [show B * t j * (d j)⁻¹ = B * (d j)⁻¹ * t j by ring]
    rw [div_eq_mul_inv]
    calc t i * (t j)⁻¹
        ≤ (B * d i) * (B * (d j)⁻¹) :=
          mul_le_mul hti htj (inv_pos.mpr (ht j)).le (mul_nonneg hB_pos.le (hd i).le)
      _ = B ^ 2 * (d i * (d j)⁻¹) := by ring
      _ ≤ B ^ 2 * ((1 + M) ^ (2 * N) * slEnv g) :=
          mul_le_mul_of_nonneg_left (hloc₁ i j) (sq_nonneg B)
      _ = B ^ 2 * (1 + M) ^ (2 * N) * slEnv g := by ring
  · have hsum_d : ∑ i : Fin N, ∑ j : Fin N, d i * (d j)⁻¹ ≤
        B ^ 2 * ∑ i : Fin N, ∑ j : Fin N, t i / t j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hdj : (d j)⁻¹ ≤ B * (t j)⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ (hd j)]
        have hm := mul_le_mul_of_nonneg_left (hdb j).1 hB_pos.le
        rw [mul_inv_cancel_left₀ hB_pos.ne'] at hm
        have hm2 := mul_le_mul_of_nonneg_right hm (inv_pos.mpr (ht j)).le
        rw [mul_inv_cancel₀ (ht j).ne'] at hm2
        linarith [show B * (t j)⁻¹ * d j = B * d j * (t j)⁻¹ by ring]
      calc d i * (d j)⁻¹
          ≤ (B * t i) * (B * (t j)⁻¹) :=
            mul_le_mul (hdb i).2 hdj (inv_pos.mpr (hd j)).le (mul_nonneg hB_pos.le (ht i).le)
        _ = B ^ 2 * (t i / t j) := by
            rw [div_eq_mul_inv]
            ring
    calc slEnv g
        ≤ (N : ℝ) ^ 4 * (1 + M) ^ (2 * N) * (B ^ 2 * ∑ i : Fin N, ∑ j : Fin N, t i / t j) :=
          hloc₂.trans (mul_le_mul_of_nonneg_left hsum_d (by positivity))
      _ = (N : ℝ) ^ 4 * (B ^ 2 * (1 + M) ^ (2 * N)) * ∑ i : Fin N, ∑ j : Fin N, t i / t j := by
          ring

/-- Ratio and envelope comparison on `HasBalProfile F₀ N c₀ M B s t`
(`\label{thm:gs-sre-main}`). -/
theorem siegel_ratio_le (F₀ : Type*) [Field F₀] [NumberField F₀] (N : ℕ)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 1 ≤ B) :
    ∃ C_env : ℝ, 1 ≤ C_env ∧
      ∀ {c₀ : ℝ} {s : ArchProd F₀ N} {t : Fin N → ℝ},
        HasBalProfile F₀ N c₀ M B s t →
        (∀ i j : Fin N, t i / t j ≤ C_env * (1 + archEnv s)) ∧
        archEnv s ≤ C_env * ∑ i : Fin N, ∑ j : Fin N, t i / t j := by
  let Wcard : ℝ := (Fintype.card (RealPlace F₀) + Fintype.card (ComplexPlace F₀) : ℝ)
  let C₀ : ℝ := B ^ 2 * (1 + M) ^ (2 * N)
  let C_env : ℝ := 1 + C₀ + Wcard * (N : ℝ) ^ 4 * C₀
  have hC_ge : 1 ≤ C_env := by
    have h1 : 0 ≤ C₀ := by positivity
    have h2 : 0 ≤ Wcard * (N : ℝ) ^ 4 * C₀ := by positivity
    linarith
  refine ⟨C_env, hC_ge, fun {c₀ s t} ⟨ht, _, _, hR, hC⟩ ↦ ⟨fun i j ↦ ?_, ?_⟩⟩
  · obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F₀))
    have hrat_le : t i / t j ≤ C₀ * archEnv s := by
      rcases InfinitePlace.isReal_or_isComplex w₀ with hw₀ | hw₀
      · let wR : RealPlace F₀ := ⟨w₀, hw₀⟩
        obtain ⟨u, d, k, hu, huM, hd, _, hdb, hk, hs_eq⟩ := hR wR
        have hloc := (local_ratio_le hM hB ht (s.1 wR) hu huM hd hdb hk hs_eq).1 i j
        have hsl_le : slEnv (s.1 wR) ≤ archEnv s := by
          rw [archEnv_apply]
          have h1 : slEnv (s.1 wR) ≤ ∑ v : RealPlace F₀, slEnv (s.1 v) :=
            Finset.single_le_sum (fun v _ ↦ slEnv_nonneg (s.1 v)) (Finset.mem_univ wR)
          linarith [Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦ slEnv_nonneg (s.2 v)]
        exact hloc.trans (mul_le_mul_of_nonneg_left hsl_le (by positivity))
      · let wC : ComplexPlace F₀ := ⟨w₀, hw₀⟩
        obtain ⟨u, d, k, hu, huM, hd, _, hdb, hk, hs_eq⟩ := hC wC
        have hloc := (local_ratio_le hM hB ht (s.2 wC) hu huM hd hdb hk hs_eq).1 i j
        have hsl_le : slEnv (s.2 wC) ≤ archEnv s := by
          rw [archEnv_apply]
          have h1 : slEnv (s.2 wC) ≤ ∑ v : ComplexPlace F₀, slEnv (s.2 v) :=
            Finset.single_le_sum (fun v _ ↦ slEnv_nonneg (s.2 v)) (Finset.mem_univ wC)
          linarith [Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦ slEnv_nonneg (s.1 v)]
        exact hloc.trans (mul_le_mul_of_nonneg_left hsl_le (by positivity))
    have h1 : 0 ≤ C₀ := by positivity
    have h2 : 0 ≤ Wcard * (N : ℝ) ^ 4 * C₀ := by positivity
    have h3 : 0 ≤ archEnv s := archEnv_nonneg s
    have h4 : 0 ≤ (1 + Wcard * (N : ℝ) ^ 4 * C₀) * archEnv s := mul_nonneg (by linarith) h3
    dsimp only [C_env]
    linarith
  · have hsum_R : ∑ w : RealPlace F₀, slEnv (s.1 w) ≤
        (Fintype.card (RealPlace F₀) : ℝ) * ((N : ℝ) ^ 4 * C₀ *
          ∑ i : Fin N, ∑ j : Fin N, t i / t j) := by
      calc ∑ w : RealPlace F₀, slEnv (s.1 w)
          ≤ ∑ _w : RealPlace F₀, ((N : ℝ) ^ 4 * C₀ * ∑ i : Fin N, ∑ j : Fin N, t i / t j) := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            obtain ⟨u, d, k, hu, huM, hd, _, hdb, hk, hs_eq⟩ := hR w
            exact (local_ratio_le hM hB ht (s.1 w) hu huM hd hdb hk hs_eq).2
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsum_C : ∑ w : ComplexPlace F₀, slEnv (s.2 w) ≤
        (Fintype.card (ComplexPlace F₀) : ℝ) * ((N : ℝ) ^ 4 * C₀ *
          ∑ i : Fin N, ∑ j : Fin N, t i / t j) := by
      calc ∑ w : ComplexPlace F₀, slEnv (s.2 w)
          ≤ ∑ _w : ComplexPlace F₀, ((N : ℝ) ^ 4 * C₀ * ∑ i : Fin N, ∑ j : Fin N, t i / t j) := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            obtain ⟨u, d, k, hu, huM, hd, _, hdb, hk, hs_eq⟩ := hC w
            exact (local_ratio_le hM hB ht (s.2 w) hu huM hd hdb hk hs_eq).2
        _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsum_pos : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, t i / t j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ div_nonneg (ht i).le (ht j).le
    have h1 : 0 ≤ 1 + C₀ := by positivity
    rw [archEnv_apply]
    calc (∑ w : RealPlace F₀, slEnv (s.1 w)) + (∑ w : ComplexPlace F₀, slEnv (s.2 w))
        ≤ (Wcard * (N : ℝ) ^ 4 * C₀) * ∑ i : Fin N, ∑ j : Fin N, t i / t j := by
          dsimp [Wcard]
          linarith
      _ ≤ C_env * ∑ i : Fin N, ∑ j : Fin N, t i / t j := by
          dsimp [C_env]
          nlinarith

/-- Entrywise bound on a matrix `L` relating two Iwasawa decompositions up to a bounded right
perturbation `h` (`\label{thm:gs-sre-main}`). -/
theorem iwasawa_sandwich_le {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    {M B : ℝ} (hM : 0 ≤ M) (hB : 1 ≤ B)
    {u u' k k' : GL (Fin N) 𝕜} {d d' t t' : Fin N → ℝ}
    {L h : Matrix (Fin N) (Fin N) 𝕜} {Ch : ℝ} (hCh : 0 ≤ Ch)
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜)
    (huM : ∀ i j : Fin N, i < j → ‖(u : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M)
    (hu' : u' ∈ TauCeti.upperUnitriangularGroup (Fin N) 𝕜)
    (hu'M : ∀ i j : Fin N, i < j → ‖(u' : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ M)
    (hd : ∀ i, 0 < d i) (ht : ∀ i, 0 < t i) (ht' : ∀ i, 0 < t' i)
    {cMin : ℝ} (hcMin : 0 < cMin)
    (ht_step : ∀ {p q : Fin N}, p ≤ q → (cMin ^ N) * t q ≤ t p)
    (ht'_step : ∀ {p q : Fin N}, p ≤ q → (cMin ^ N) * t' q ≤ t' p)
    (hdb : ∀ i, B⁻¹ * t i ≤ d i ∧ d i ≤ B * t i)
    (hd'b : ∀ i, B⁻¹ * t' i ≤ d' i ∧ d' i ≤ B * t' i)
    (hk : k ∈ unitarySubgroup (GL (Fin N) 𝕜))
    (hk' : k' ∈ unitarySubgroup (GL (Fin N) 𝕜))
    (hh_le : ∀ i j : Fin N, ‖h i j‖ ≤ Ch)
    (hrel : (u' : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d' i : 𝕜)) *
        (k' : Matrix (Fin N) (Fin N) 𝕜) * h =
      L * ((u : Matrix (Fin N) (Fin N) 𝕜) * Matrix.diagonal (fun i ↦ (d i : 𝕜)) *
        (k : Matrix (Fin N) (Fin N) 𝕜))) (i j : Fin N) :
    ‖L i j‖ ≤
      (N : ℝ) ^ 4 * (1 + M) ^ (2 * N) * B ^ 2 * Ch * (cMin ^ N)⁻¹ ^ 2 * (t' i / t j) := by
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos hB
  obtain ⟨_, huinv_le⟩ := upper_inv_le hM hu huM
  obtain ⟨hu'_le, _⟩ := upper_inv_le hM hu' hu'M
  have huinv_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp (inv_mem hu)
  have hu'_tri := TauCeti.UpperUnitriangularGroup.mem_iff.mp hu'
  let Q : Matrix (Fin N) (Fin N) 𝕜 :=
    (k' : Matrix (Fin N) (Fin N) 𝕜) * h * ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜)
  have hQ_le : ∀ p q : Fin N, ‖Q p q‖ ≤ (N : ℝ) ^ 2 * Ch := fun p q ↦ by
    have h1 := mul_three_norm (k' : Matrix (Fin N) (Fin N) 𝕜) h
      ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) zero_le_one hCh
      (fun a b ↦ unitary_entry_le hk' a b) hh_le
      (fun a b ↦ unitary_entry_le (inv_mem hk) a b) p q
    simpa only [mul_one] using h1
  let Dmat_inv : Matrix (Fin N) (Fin N) 𝕜 := Matrix.diagonal (fun l ↦ (d l : 𝕜)⁻¹)
  have hD_mul_inv : Matrix.diagonal (fun l ↦ (d l : 𝕜)) * Dmat_inv = 1 := by
    dsimp only [Dmat_inv]
    rw [Matrix.diagonal_mul_diagonal]
    have hone : (fun l : Fin N ↦ (d l : 𝕜) * (d l : 𝕜)⁻¹) = fun _ ↦ 1 := funext fun l ↦
      mul_inv_cancel₀ (by exact_mod_cast (hd l).ne')
    rw [hone, Matrix.diagonal_one]
  have hL_eq : L = (u' : Matrix (Fin N) (Fin N) 𝕜) *
      (Matrix.diagonal (fun l ↦ (d' l : 𝕜)) * Q * Dmat_inv) *
      ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) := by
    have hmul_right := congrArg (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦
        A * ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) * Dmat_inv *
          ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜)) hrel
    have hk_id : (k : Matrix (Fin N) (Fin N) 𝕜) *
        ((k⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hu_id : (u : Matrix (Fin N) (Fin N) 𝕜) *
        ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hrhs : L *
          ((u : Matrix _ _ 𝕜) * Matrix.diagonal (fun l ↦ (d l : 𝕜)) * (k : Matrix _ _ 𝕜)) *
          ((k⁻¹ : GL _ 𝕜) : Matrix _ _ 𝕜) * Dmat_inv * ((u⁻¹ : GL _ 𝕜) : Matrix _ _ 𝕜) = L := by
      calc L * ((u : Matrix _ _ 𝕜) * Matrix.diagonal (fun l ↦ (d l : 𝕜)) * (k : Matrix _ _ 𝕜)) *
              ((k⁻¹ : GL _ 𝕜) : Matrix _ _ 𝕜) * Dmat_inv * ((u⁻¹ : GL _ 𝕜) : Matrix _ _ 𝕜)
          = L * (u : Matrix _ _ 𝕜) * Matrix.diagonal (fun l ↦ (d l : 𝕜)) *
              ((k : Matrix _ _ 𝕜) * ((k⁻¹ : GL _ 𝕜) : Matrix _ _ 𝕜)) * Dmat_inv *
              ((u⁻¹ : GL _ 𝕜) : Matrix _ _ 𝕜) := by simp only [Matrix.mul_assoc]
        _ = L * (u : Matrix _ _ 𝕜) * (Matrix.diagonal (fun l ↦ (d l : 𝕜)) * Dmat_inv) *
              ((u⁻¹ : GL _ 𝕜) : Matrix _ _ 𝕜) := by
            rw [hk_id, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = L := by rw [hD_mul_inv, Matrix.mul_one, Matrix.mul_assoc, hu_id, Matrix.mul_one]
    rw [← hrhs, ← hmul_right]
    dsimp only [Q]
    simp only [Matrix.mul_assoc]
  rw [hL_eq, Matrix.mul_apply]
  have hmid_entry : ∀ p q : Fin N,
      (Matrix.diagonal (fun l ↦ (d' l : 𝕜)) * Q * Dmat_inv) p q =
        (d' p : 𝕜) * Q p q * (d q : 𝕜)⁻¹ := fun p q ↦ by
    dsimp only [Dmat_inv]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hterm_le : ∀ p q : Fin N,
      ‖(u' : Matrix (Fin N) (Fin N) 𝕜) i p *
          ((Matrix.diagonal (fun l ↦ (d' l : 𝕜)) * Q * Dmat_inv) p q) *
          ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) q j‖ ≤
        (1 + M) ^ (2 * N) * B ^ 2 * ((N : ℝ) ^ 2 * Ch) * (cMin ^ N)⁻¹ ^ 2 * (t' i / t j) := by
    intro p q
    by_cases hip : p < i
    · rw [hu'_tri.isUpperTriangular hip, zero_mul, zero_mul, norm_zero]
      have hdiv : 0 ≤ t' i / t j := div_nonneg (ht' i).le (ht j).le
      positivity
    · by_cases hqj : j < q
      · rw [huinv_tri.isUpperTriangular hqj, mul_zero, norm_zero]
        have hdiv : 0 ≤ t' i / t j := div_nonneg (ht' i).le (ht j).le
        positivity
      · have hip_le : i ≤ p := not_lt.mp hip
        have hqj_le : q ≤ j := not_lt.mp hqj
        have ht'p_le : t' p ≤ (cMin ^ N)⁻¹ * t' i := by
          have hm := mul_le_mul_of_nonneg_left (ht'_step hip_le)
            (inv_pos.mpr (pow_pos hcMin N)).le
          rwa [inv_mul_cancel_left₀ (pow_pos hcMin N).ne'] at hm
        have htq_inv : (t q)⁻¹ ≤ (cMin ^ N)⁻¹ * (t j)⁻¹ := by
          have h1 : t j ≤ (cMin ^ N)⁻¹ * t q := by
            have hm3 := mul_le_mul_of_nonneg_left (ht_step hqj_le)
              (inv_pos.mpr (pow_pos hcMin N)).le
            rwa [inv_mul_cancel_left₀ (pow_pos hcMin N).ne'] at hm3
          have hm4 := mul_le_mul_of_nonneg_right h1 (inv_pos.mpr (mul_pos (ht j) (ht q))).le
          have hlhs : t j * (t j * t q)⁻¹ = (t q)⁻¹ := by field_simp [(ht j).ne', (ht q).ne']
          have hrhs : (cMin ^ N)⁻¹ * t q * (t j * t q)⁻¹ = (cMin ^ N)⁻¹ * (t j)⁻¹ := by
            field_simp [(ht j).ne', (ht q).ne']
          rwa [hlhs, hrhs] at hm4
        have hdp_le : d' p ≤ B * (cMin ^ N)⁻¹ * t' i := by
          calc d' p ≤ B * t' p := (hd'b p).2
            _ ≤ B * ((cMin ^ N)⁻¹ * t' i) := mul_le_mul_of_nonneg_left ht'p_le hB_pos.le
            _ = B * (cMin ^ N)⁻¹ * t' i := by ring
        have hdq_inv : (d q)⁻¹ ≤ B * (cMin ^ N)⁻¹ * (t j)⁻¹ := by
          have h1 : (d q)⁻¹ ≤ B * (t q)⁻¹ := by
            rw [inv_le_iff_one_le_mul₀ (hd q)]
            have hm := mul_le_mul_of_nonneg_left (hdb q).1 hB_pos.le
            rw [mul_inv_cancel_left₀ hB_pos.ne'] at hm
            have hm2 := mul_le_mul_of_nonneg_right hm (inv_pos.mpr (ht q)).le
            rw [mul_inv_cancel₀ (ht q).ne'] at hm2
            linarith [show B * (t q)⁻¹ * d q = B * d q * (t q)⁻¹ by ring]
          calc (d q)⁻¹ ≤ B * (t q)⁻¹ := h1
            _ ≤ B * ((cMin ^ N)⁻¹ * (t j)⁻¹) := mul_le_mul_of_nonneg_left htq_inv hB_pos.le
            _ = B * (cMin ^ N)⁻¹ * (t j)⁻¹ := by ring
        have hd'_pos : 0 ≤ d' p := (lt_of_lt_of_le (mul_pos (inv_pos.mpr hB_pos) (ht' p))
          (hd'b p).1).le
        have hti' := ht' i
        have htj := ht j
        have hdq := hd q
        rw [hmid_entry, norm_mul, norm_mul, norm_mul, norm_mul,
          RCLike.norm_ofReal, abs_of_nonneg hd'_pos,
          norm_inv, RCLike.norm_ofReal, abs_of_pos hdq]
        have hmid_prod : d' p * ‖Q p q‖ * (d q)⁻¹ ≤
            B ^ 2 * ((N : ℝ) ^ 2 * Ch) * (cMin ^ N)⁻¹ ^ 2 * (t' i / t j) := by
          calc d' p * ‖Q p q‖ * (d q)⁻¹
              = (d' p * (d q)⁻¹) * ‖Q p q‖ := by ring
            _ ≤ ((B * (cMin ^ N)⁻¹ * t' i) * (B * (cMin ^ N)⁻¹ * (t j)⁻¹)) *
                  ((N : ℝ) ^ 2 * Ch) :=
                mul_le_mul (mul_le_mul hdp_le hdq_inv (inv_pos.mpr hdq).le (by positivity))
                  (hQ_le p q) (norm_nonneg _) (by positivity)
            _ = B ^ 2 * ((N : ℝ) ^ 2 * Ch) * (cMin ^ N)⁻¹ ^ 2 * (t' i / t j) := by
                rw [div_eq_mul_inv]
                ring
        calc ‖(u' : Matrix (Fin N) (Fin N) 𝕜) i p‖ * (d' p * ‖Q p q‖ * (d q)⁻¹) *
                ‖((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) q j‖
            ≤ (1 + M) ^ N * (B ^ 2 * ((N : ℝ) ^ 2 * Ch) * (cMin ^ N)⁻¹ ^ 2 * (t' i / t j)) *
                (1 + M) ^ N :=
              mul_le_mul (mul_le_mul (hu'_le i p) hmid_prod (by positivity) (by positivity))
                (huinv_le q j) (norm_nonneg _) (by positivity)
          _ = (1 + M) ^ (2 * N) * B ^ 2 * ((N : ℝ) ^ 2 * Ch) * (cMin ^ N)⁻¹ ^ 2 * (t' i / t j) := by
              rw [two_mul, pow_add]
              ring
  calc ‖∑ q : Fin N, ((u' : Matrix (Fin N) (Fin N) 𝕜) *
          (Matrix.diagonal (fun l ↦ (d' l : 𝕜)) * Q * Dmat_inv)) i q *
          ((u⁻¹ : GL (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜) q j‖
      ≤ ∑ _q : Fin N, ∑ _p : Fin N,
          ((1 + M) ^ (2 * N) * B ^ 2 * ((N : ℝ) ^ 2 * Ch) * (cMin ^ N)⁻¹ ^ 2 * (t' i / t j)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
        rw [Matrix.mul_apply, Finset.sum_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ hterm_le p q)
    _ = (N : ℝ) ^ 4 * (1 + M) ^ (2 * N) * B ^ 2 * Ch * (cMin ^ N)⁻¹ ^ 2 * (t' i / t j) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### 3. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness exercising `HasBalProfile`, `gapBlocks`, and `siegel_ratio_le` over `ℚ` at rank
`12` (`\label{prop:gs-sre-ground}`). -/
theorem ground_siegel_ratio :
    HasBalProfile ℚ 12 1 0 1 1 (fun _ ↦ 1) ∧
      gapBlocks (fun _ : Fin 12 ↦ (1 : ℝ)) 1 ⟨0, by omega⟩ = 0 ∧
      ∃ C_env : ℝ, 1 ≤ C_env := by
  obtain ⟨C_env, hC, _⟩ := siegel_ratio_le ℚ 12 (le_refl (0 : ℝ)) (le_refl (1 : ℝ))
  exact ⟨one_hasBalProfile ℚ 12, gapBlocks_zero _ _ _ rfl, C_env, hC⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.SiegelRatioEnvelope

end
