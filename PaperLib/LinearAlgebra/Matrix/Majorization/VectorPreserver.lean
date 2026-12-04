/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic

/-!
# Linear Preservers of Vector Majorization and the `n ≤ 3` Reduction

This module develops the foundational theory of linear maps on `Fin n → ℝ` preserving vector
majorization together with the small-dimensional (`n ≤ 3`) Guterman–Shteyner reduction:

1. **Vector preserver predicates**: `LinearMap.PreservesMajorizationOn` and
   `LinearMap.PreservesMajorization`, with definitional, simplification, monotonicity, identity,
   composition, and `Matrix.toLin'` / `LinearMap.toMatrix'` characterizations.
2. **Ando sufficiency and small-dimensional reductions (`n ≤ 3`)**: any map in Ando form preserves
   vector majorization (`LinearMap.preservesMajorization_of_ando`), preserving majorization on
   `TauCeti.zeroOneVecSet n` implies Ando form for `n < 3`, and for `n = 3` preserving majorization
   on `TauCeti.zeroOneVecSet 3` together with a single balanced triple `![α, 1, 0] ≺ ![α, 0, 1]`
   (`α ≠ 0, 1`) is necessary and sufficient.
3. **`n = 3` separation witness**: the `3 × 3` cyclic shift matrix preserves majorization on
   `TauCeti.zeroOneVecSet 3` yet fails `LinearMap.PreservesMajorization`.

## Main declarations

* `LinearMap.PreservesMajorizationOn`, `LinearMap.PreservesMajorization`,
  `LinearMap.preservesMajorization_toLin'_iff`, `LinearMap.preservesMajorization_iff_toMatrix'`.
* `LinearMap.preservesMajorization_of_ando`,
  `LinearMap.ando_of_preservesMajorizationOn_zeroOneVecSet_lt_three`,
  `LinearMap.ando_of_preservesMajorizationOn_zeroOneVecSet_fin3`.
* `LinearMap.preservesMajorization_iff_preservesMajorizationOn_zeroOneVecSet_fin3`.
* `LinearMap.exists_preservesMajorizationOn_zeroOneVecSet_not_preservesMajorization_fin3`.
-/

public section

open Finset Matrix

namespace LinearMap

/-! ### 1. Vector majorization preserver predicates -/

section VectorPreserver

variable {n : ℕ} {φ ψ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} {S T : Set (Fin n → ℝ)}

/-- A linear map `φ` preserves majorization on a set `S ⊆ Fin n → ℝ` if `a ≺ b` with
`a, b ∈ S` implies `φ a ≺ φ b`. -/
def PreservesMajorizationOn (φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (S : Set (Fin n → ℝ)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, TauCeti.MajorizedBy a b → TauCeti.MajorizedBy (φ a) (φ b)

/-- Definitional expansion of `LinearMap.PreservesMajorizationOn`. -/
theorem preservesMajorizationOn_def :
    φ.PreservesMajorizationOn S ↔
      ∀ a ∈ S, ∀ b ∈ S, TauCeti.MajorizedBy a b → TauCeti.MajorizedBy (φ a) (φ b) := by
  rw [PreservesMajorizationOn]

@[simp, grind =]
theorem preservesMajorizationOn_iff :
    φ.PreservesMajorizationOn S ↔
      ∀ a ∈ S, ∀ b ∈ S, TauCeti.MajorizedBy a b → TauCeti.MajorizedBy (φ a) (φ b) :=
  preservesMajorizationOn_def

theorem PreservesMajorizationOn.mono_on (h : φ.PreservesMajorizationOn T) (hST : S ⊆ T) :
    φ.PreservesMajorizationOn S :=
  preservesMajorizationOn_def.mpr fun a ha b hb hab ↦
    preservesMajorizationOn_def.mp h a (hST ha) b (hST hb) hab

theorem preservesMajorizationOn_id :
    (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).PreservesMajorizationOn S :=
  preservesMajorizationOn_def.mpr fun _ _ _ _ hab ↦ hab

theorem PreservesMajorizationOn.comp (hψ : ψ.PreservesMajorizationOn (φ '' S))
    (hφ : φ.PreservesMajorizationOn S) :
    (ψ.comp φ).PreservesMajorizationOn S :=
  preservesMajorizationOn_def.mpr fun a ha b hb hab ↦
    preservesMajorizationOn_def.mp hψ (φ a) ⟨a, ha, rfl⟩ (φ b) ⟨b, hb, rfl⟩
      (preservesMajorizationOn_def.mp hφ a ha b hb hab)

/-- A linear map `φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)` preserves majorization if `a ≺ b`
implies `φ a ≺ φ b` for all `a, b : Fin n → ℝ`. -/
def PreservesMajorization (φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : Prop :=
  ∀ a b : Fin n → ℝ, TauCeti.MajorizedBy a b → TauCeti.MajorizedBy (φ a) (φ b)

/-- Definitional expansion of `LinearMap.PreservesMajorization`. -/
theorem preservesMajorization_def :
    φ.PreservesMajorization ↔
      ∀ a b : Fin n → ℝ, TauCeti.MajorizedBy a b → TauCeti.MajorizedBy (φ a) (φ b) := by
  rw [PreservesMajorization]

@[simp, grind =]
theorem preservesMajorization_iff :
    φ.PreservesMajorization ↔
      ∀ a b : Fin n → ℝ, TauCeti.MajorizedBy a b → TauCeti.MajorizedBy (φ a) (φ b) :=
  preservesMajorization_def

theorem preservesMajorizationOn_univ_iff :
    φ.PreservesMajorizationOn Set.univ ↔ φ.PreservesMajorization := by
  rw [preservesMajorizationOn_def, preservesMajorization_def]
  simp

theorem PreservesMajorization.preservesMajorizationOn (h : φ.PreservesMajorization) :
    φ.PreservesMajorizationOn S :=
  (preservesMajorizationOn_univ_iff.mpr h).mono_on (Set.subset_univ S)

theorem preservesMajorization_id :
    (LinearMap.id : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).PreservesMajorization :=
  preservesMajorization_def.mpr fun _ _ hab ↦ hab

theorem PreservesMajorization.comp (hψ : ψ.PreservesMajorization)
    (hφ : φ.PreservesMajorization) :
    (ψ.comp φ).PreservesMajorization :=
  preservesMajorization_def.mpr fun a b hab ↦
    preservesMajorization_def.mp hψ (φ a) (φ b) (preservesMajorization_def.mp hφ a b hab)

/-- Equivalence between `PreservesMajorization (Matrix.toLin' M)` and direct matrix action. -/
theorem preservesMajorization_toLin'_iff {M : Matrix (Fin n) (Fin n) ℝ} :
    (Matrix.toLin' M).PreservesMajorization ↔
      ∀ a b : Fin n → ℝ, TauCeti.MajorizedBy a b → TauCeti.MajorizedBy (M *ᵥ a) (M *ᵥ b) := by
  simp [preservesMajorization_def]

/-- Characterization of `PreservesMajorization φ` via `φ.toMatrix'`. -/
theorem preservesMajorization_iff_toMatrix' :
    φ.PreservesMajorization ↔
      ∀ a b : Fin n → ℝ, TauCeti.MajorizedBy a b →
        TauCeti.MajorizedBy (φ.toMatrix' *ᵥ a) (φ.toMatrix' *ᵥ b) := by
  simp [preservesMajorization_def]

end VectorPreserver

/-! ### 2. Guterman–Shteyner `(0, 1)`-vector reduction and Ando's theorem -/

section GutermanShteynerAndo

private def IsAndoForm {n : ℕ} (φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : Prop :=
  (∃ s : Fin n → ℝ, ∀ x, φ x = (∑ i, x i) • s) ∨
    (∃ α β : ℝ, ∃ σ : Equiv.Perm (Fin n),
      ∀ x, φ x = α • (σ.permMatrix ℝ *ᵥ x) + (β * ∑ i, x i) • (fun _ ↦ 1))

private lemma preservesMajorization_of_isAndoForm {n : ℕ}
    {φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} (h : IsAndoForm φ) : φ.PreservesMajorization := by
  rw [preservesMajorization_def]
  intro a b hab
  rcases h with ⟨s, hs⟩ | ⟨α, β, σ, hσ⟩
  · rw [hs a, hs b, hab.sum_eq]
    exact TauCeti.MajorizedBy.refl _
  · rw [hσ a, hσ b, hab.sum_eq]
    have hperm : TauCeti.MajorizedBy (α • (σ.permMatrix ℝ *ᵥ a)) (α • (σ.permMatrix ℝ *ᵥ b)) := by
      rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
      exact ((hab.comp_perm_left σ).comp_perm_right σ).smul α
    have hconst : ∀ v : Fin n → ℝ,
        α • (σ.permMatrix ℝ *ᵥ v) + (β * ∑ i, b i) • (fun _ ↦ (1 : ℝ)) =
          α • (σ.permMatrix ℝ *ᵥ v) + fun _ ↦ β * ∑ i, b i := by
      intro v; ext i; simp
    rw [hconst a, hconst b, TauCeti.majorizedBy_add_const_iff]
    exact hperm

private lemma isAndoForm_of_all_cols_eq {n : ℕ} {φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
    (h : ∀ j k : Fin n, φ.toMatrix'.col j = φ.toMatrix'.col k) : IsAndoForm φ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · left
    refine ⟨0, fun x ↦ ?_⟩
    ext i
    exact Fin.elim0 i
  · left
    let j₀ : Fin n := ⟨0, hn⟩
    refine ⟨φ.toMatrix'.col j₀, fun x ↦ ?_⟩
    rw [← LinearMap.toMatrix'_mulVec φ x]
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := congr_fun (h j j₀) i
    simp only [Matrix.col_apply] at hj ⊢
    rw [hj, mul_comm]

private lemma isAndoForm_of_eq_smul_perm_add_const {n : ℕ}
    {φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)} {α β : ℝ} {σ : Equiv.Perm (Fin n)}
    (hX : φ.toMatrix' = α • σ.permMatrix ℝ + Matrix.of fun _ _ ↦ β) : IsAndoForm φ := by
  right
  refine ⟨α, β, σ, fun x ↦ ?_⟩
  rw [← LinearMap.toMatrix'_mulVec φ x, hX, Matrix.add_mulVec, Matrix.smul_mulVec]
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

private lemma isAndoForm_of_neg {n : ℕ} {φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
    (h : IsAndoForm (-φ)) : IsAndoForm φ := by
  rcases h with ⟨s, hs⟩ | ⟨α, β, σ, hσ⟩
  · left
    refine ⟨-s, fun x ↦ ?_⟩
    have hx := congr_arg Neg.neg (hs x)
    simpa [LinearMap.neg_apply, smul_neg] using hx
  · right
    refine ⟨-α, -β, σ, fun x ↦ ?_⟩
    have hx := congr_arg Neg.neg (hσ x)
    ext i
    have hxi := congr_fun hx i
    simp only [LinearMap.neg_apply, Pi.neg_apply, neg_neg, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_one] at hxi ⊢
    linarith

private lemma isAndoForm_of_perm_comp {n : ℕ} {φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
    {σ : Equiv.Perm (Fin n)}
    (h : IsAndoForm ((Matrix.toLin' (σ.permMatrix ℝ)).comp φ)) : IsAndoForm φ := by
  have hinv : ∀ x, φ x = fun i ↦ ((Matrix.toLin' (σ.permMatrix ℝ)).comp φ x) (σ⁻¹ i) := by
    intro x; ext i
    simp [LinearMap.comp_apply, Matrix.permMatrix_mulVec]
  rcases h with ⟨s, hs⟩ | ⟨α, β, τ, hτ⟩
  · left
    refine ⟨fun i ↦ s (σ⁻¹ i), fun x ↦ ?_⟩
    rw [hinv x, hs x]
    ext i; simp
  · right
    refine ⟨α, β, τ * σ⁻¹, fun x ↦ ?_⟩
    rw [hinv x, hτ x]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Matrix.permMatrix_mulVec,
      Function.comp_apply, Equiv.Perm.coe_mul]

private lemma preservesMajorizationOn_zeroOne_neg {n : ℕ}
    {φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
    (h : φ.PreservesMajorizationOn (TauCeti.zeroOneVecSet n)) :
    (-φ).PreservesMajorizationOn (TauCeti.zeroOneVecSet n) := by
  rw [preservesMajorizationOn_def] at h ⊢
  intro a ha b hb hab
  simpa only [LinearMap.neg_apply] using (h a ha b hb hab).neg

private lemma preservesMajorizationOn_zeroOne_perm_comp {n : ℕ}
    {φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
    (h : φ.PreservesMajorizationOn (TauCeti.zeroOneVecSet n)) (σ : Equiv.Perm (Fin n)) :
    ((Matrix.toLin' (σ.permMatrix ℝ)).comp φ).PreservesMajorizationOn
      (TauCeti.zeroOneVecSet n) := by
  rw [preservesMajorizationOn_def] at h ⊢
  intro a ha b hb hab
  simp only [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.permMatrix_mulVec]
  exact ((h a ha b hb hab).comp_perm_left σ).comp_perm_right σ

private def colSum {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) : Fin n → ℝ :=
  fun r ↦ ∑ j ∈ S, X r j

private lemma colSum_neg {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    colSum (-X) S = -colSum X S := by
  ext r; simp [colSum]

private lemma colSum_perm_mul {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    colSum (σ.permMatrix ℝ * X) S = colSum X S ∘ σ := by
  ext r
  simp only [colSum, Function.comp_apply, Matrix.mul_apply, PEquiv.toMatrix_toPEquiv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (σ r)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · intro hr
    exact absurd (Finset.mem_univ (σ r)) hr

private lemma colSum_eq_mulVec {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    colSum X S = X *ᵥ fun j ↦ if j ∈ S then 1 else 0 := by
  ext r
  simp [colSum, Matrix.mulVec, dotProduct]

private lemma colSum_singleton {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    colSum X {j} = X.col j := by
  ext r; simp [colSum]

private lemma decSort_colSum_eq_of_zeroOne {n : ℕ} {φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
    (hφ : φ.PreservesMajorizationOn (TauCeti.zeroOneVecSet n))
    {S T : Finset (Fin n)} (hcard : S.card = T.card) :
    TauCeti.decSort (colSum φ.toMatrix' S) = TauCeti.decSort (colSum φ.toMatrix' T) := by
  let vS : Fin n → ℝ := fun j ↦ if j ∈ S then 1 else 0
  let vT : Fin n → ℝ := fun j ↦ if j ∈ T then 1 else 0
  have hvS : vS ∈ TauCeti.zeroOneVecSet n := by
    rw [TauCeti.mem_zeroOneVecSet_iff]
    intro j; by_cases hj : j ∈ S <;> simp [vS, hj]
  have hvT : vT ∈ TauCeti.zeroOneVecSet n := by
    rw [TauCeti.mem_zeroOneVecSet_iff]
    intro j; by_cases hj : j ∈ T <;> simp [vT, hj]
  have hsum_eq : ∑ j, vS j = ∑ j, vT j := by
    simp [vS, vT, hcard]
  have hST : TauCeti.MajorizedBy vS vT :=
    (TauCeti.majorizedBy_zeroOneVecSet_iff hvS hvT).mpr hsum_eq
  have hTS : TauCeti.MajorizedBy vT vS :=
    (TauCeti.majorizedBy_zeroOneVecSet_iff hvT hvS).mpr hsum_eq.symm
  have h1 := preservesMajorizationOn_def.mp hφ vS hvS vT hvT hST
  have h2 := preservesMajorizationOn_def.mp hφ vT hvT vS hvS hTS
  rw [← LinearMap.toMatrix'_mulVec φ vS, ← colSum_eq_mulVec] at h1 h2
  rw [← LinearMap.toMatrix'_mulVec φ vT, ← colSum_eq_mulVec] at h1 h2
  exact TauCeti.decSort_eq_iff_exists_perm.mpr (TauCeti.majorizedBy_antisymm_iff.mp ⟨h1, h2⟩)

private lemma decSort_colSum_neg_eq {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hcs : ∀ S T : Finset (Fin n), S.card = T.card →
      TauCeti.decSort (colSum X S) = TauCeti.decSort (colSum X T))
    {S T : Finset (Fin n)} (hcard : S.card = T.card) :
    TauCeti.decSort (colSum (-X) S) = TauCeti.decSort (colSum (-X) T) := by
  rw [colSum_neg, colSum_neg, TauCeti.decSort_neg, TauCeti.decSort_neg]
  have hperm := TauCeti.decSort_eq_iff_exists_perm.mp (hcs S T hcard)
  have hinc : TauCeti.incSort (colSum X S) = TauCeti.incSort (colSum X T) :=
    TauCeti.incSort_eq_iff_exists_perm.mpr hperm
  rw [hinc]

private lemma decSort_colSum_perm_eq {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hcs : ∀ S T : Finset (Fin n), S.card = T.card →
      TauCeti.decSort (colSum X S) = TauCeti.decSort (colSum X T))
    (σ : Equiv.Perm (Fin n)) {S T : Finset (Fin n)} (hcard : S.card = T.card) :
    TauCeti.decSort (colSum (σ.permMatrix ℝ * X) S) =
      TauCeti.decSort (colSum (σ.permMatrix ℝ * X) T) := by
  rw [colSum_perm_mul, colSum_perm_mul, TauCeti.decSort_comp_perm, TauCeti.decSort_comp_perm]
  exact hcs S T hcard

private lemma card_filter_eq_of_decSort_eq {n : ℕ} {u v : Fin n → ℝ}
    (h : TauCeti.decSort u = TauCeti.decSort v) (y : ℝ) :
    #{r : Fin n | u r = y} = #{r : Fin n | v r = y} := by
  obtain ⟨σ, rfl⟩ := TauCeti.decSort_eq_iff_exists_perm.mp h
  exact Finset.card_equiv σ fun r ↦ by simp

private lemma card_filter_nonconst_colSum_eq {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hcs : ∀ S T : Finset (Fin n), S.card = T.card →
      TauCeti.decSort (colSum X S) = TauCeti.decSort (colSum X T))
    {S T : Finset (Fin n)} (hcard : S.card = T.card) (y : ℝ) :
    let N : Finset (Fin n) := Finset.univ.filter fun r ↦ ¬ ∀ j k, X r j = X r k
    #{r ∈ N | colSum X S r = y} = #{r ∈ N | colSum X T r = y} := by
  intro N
  have htot := card_filter_eq_of_decSort_eq (hcs S T hcard) y
  have hsplit (U : Finset (Fin n)) :
      #{r : Fin n | colSum X U r = y} =
        #{r ∈ N | colSum X U r = y} + #{r ∈ Nᶜ | colSum X U r = y} := by
    have h1 : (Finset.univ.filter fun r : Fin n ↦ colSum X U r = y) ∩ N =
        N.filter fun r ↦ colSum X U r = y := by
      ext r; simp [and_comm]
    have h2 : (Finset.univ.filter fun r : Fin n ↦ colSum X U r = y) \ N =
        Nᶜ.filter fun r ↦ colSum X U r = y := by
      ext r; simp [and_comm]
    rw [← h1, ← h2]
    exact (Finset.card_inter_add_card_sdiff _ _).symm
  have hc : #{r ∈ Nᶜ | colSum X S r = y} = #{r ∈ Nᶜ | colSum X T r = y} := by
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and, not_not, N]
    refine and_congr_right fun hrow ↦ ?_
    have hconst (U : Finset (Fin n)) : colSum X U r = (U.card : ℝ) * X r r := by
      simp [colSum, Finset.sum_congr rfl fun j _ ↦ hrow j r]
    rw [hconst S, hconst T, hcard]
  have hsum : #{r ∈ N | colSum X S r = y} + #{r ∈ Nᶜ | colSum X S r = y} =
      #{r ∈ N | colSum X T r = y} + #{r ∈ Nᶜ | colSum X T r = y} := by
    rw [← hsplit S, ← hsplit T, htot]
  rw [hc] at hsum
  exact Nat.add_right_cancel hsum

private lemma isAndoForm_fin0 (φ : (Fin 0 → ℝ) →ₗ[ℝ] (Fin 0 → ℝ)) : IsAndoForm φ :=
  isAndoForm_of_all_cols_eq fun j _ ↦ Fin.elim0 j

private lemma isAndoForm_fin1 (φ : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) : IsAndoForm φ :=
  isAndoForm_of_all_cols_eq fun j k ↦ by
    fin_cases j; fin_cases k; rfl

private lemma isAndoForm_fin2_of_zeroOne {φ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)}
    (hφ : φ.PreservesMajorizationOn (TauCeti.zeroOneVecSet 2)) : IsAndoForm φ := by
  have hdec : TauCeti.decSort (φ.toMatrix'.col 0) = TauCeti.decSort (φ.toMatrix'.col 1) := by
    simpa [colSum_singleton] using decSort_colSum_eq_of_zeroOne hφ (S := {0}) (T := {1}) rfl
  obtain ⟨σ, hσ⟩ := TauCeti.decSort_eq_iff_exists_perm.mp hdec
  have hcases : σ = 1 ∨ σ = Equiv.swap 0 1 := by
    by_cases h0 : σ 0 = 0
    · left
      refine Equiv.ext fun i ↦ ?_
      fin_cases i
      · exact h0
      · have hne : σ 1 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
        have hlt := (σ 1).isLt
        have h1 : σ 1 = 1 := Fin.ext (by have := Fin.val_ne_of_ne hne; omega)
        simp only [Equiv.Perm.coe_one, id_eq]
        exact h1
    · right
      have h01 : σ 0 = 1 := Fin.ext (by
        have hlt := (σ 0).isLt
        have := Fin.val_ne_of_ne h0
        omega)
      refine Equiv.ext fun i ↦ ?_
      fin_cases i
      · simp [h01]
      · have hne : σ 1 ≠ 1 := fun h ↦ absurd (σ.injective (h.trans h01.symm)) (by decide)
        have hlt := (σ 1).isLt
        have h1 : σ 1 = 0 := Fin.ext (by have := Fin.val_ne_of_ne hne; omega)
        simp [h1]
  rcases hcases with rfl | rfl
  · exact isAndoForm_of_all_cols_eq fun j k ↦ by
      fin_cases j <;> fin_cases k <;> simp_all
  · have h01 : φ.toMatrix' 0 1 = φ.toMatrix' 1 0 := by
      simpa using (congr_fun hσ 1).symm
    have h11 : φ.toMatrix' 1 1 = φ.toMatrix' 0 0 := by
      simpa using (congr_fun hσ 0).symm
    refine isAndoForm_of_eq_smul_perm_add_const (α := φ.toMatrix' 0 0 - φ.toMatrix' 1 0)
      (β := φ.toMatrix' 1 0) (σ := 1) ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h11]

private lemma isAndoForm_fin3_of_zeroOne_two_eq {X : Matrix (Fin 3) (Fin 3) ℝ}
    (hcs : ∀ S T : Finset (Fin 3), S.card = T.card →
      TauCeti.decSort (colSum X S) = TauCeti.decSort (colSum X T))
    {p r : ℝ} (hpr : p < r)
    (hcol : ∀ j : Fin 3, ∃ σ : Equiv.Perm (Fin 3), X.col j = ![p, p, r] ∘ σ) :
    IsAndoForm (Matrix.toLin' X) := by
  have huniq : ∀ j : Fin 3, ∃! i : Fin 3, X i j = r := by
    intro j
    obtain ⟨σ, hσ⟩ := hcol j
    refine ⟨σ⁻¹ 2, ?_, fun i hi ↦ ?_⟩
    · have := congr_fun hσ (σ⁻¹ 2)
      simpa [Matrix.col_apply] using this
    · have hi' := congr_fun hσ i
      simp only [Matrix.col_apply, Function.comp_apply] at hi'
      rw [hi] at hi'
      have hs : σ i = 2 := by
        generalize hk : σ i = k at hi' ⊢
        fin_cases k
        · simp at hi'; exact absurd hi'.symm hpr.ne
        · simp at hi'; exact absurd hi'.symm hpr.ne
        · rfl
      exact (Equiv.eq_symm_apply σ).mpr hs
  choose f hf hf_uniq using huniq
  have hf_val : ∀ i j : Fin 3, X i j = if i = f j then r else p := by
    intro i j
    split_ifs with h
    · rw [h, hf j]
    · obtain ⟨σ, hσ⟩ := hcol j
      have hi' := congr_fun hσ i
      simp only [Matrix.col_apply, Function.comp_apply] at hi'
      have hne2 : σ i ≠ 2 := fun hs ↦ h (hf_uniq j i (by
        have := congr_fun hσ i
        simpa [Matrix.col_apply, hs] using this))
      generalize hk : σ i = k at hi' hne2
      fin_cases k <;> simp_all
  have hpair (j k : Fin 3) (hjk : j ≠ k) :
      (f j = f k → #{i : Fin 3 | colSum X {j, k} i = 2 * r} = 1) ∧
      (f j ≠ f k → #{i : Fin 3 | colSum X {j, k} i = 2 * r} = 0) := by
    have hsum (i : Fin 3) : colSum X {j, k} i = X i j + X i k := by
      simp [colSum, Finset.sum_pair hjk]
    constructor
    · intro hfeq
      have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ colSum X {j, k} i = 2 * r) = {f j} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hsum,
          hf_val, hfeq]
        split_ifs with h1 <;> constructor <;> intro h2
        · exact h1
        · subst h2; ring
        · linarith
        · contradiction
      rw [hfilt, Finset.card_singleton]
    · intro hfne
      have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ colSum X {j, k} i = 2 * r) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          hsum, hf_val]
        split_ifs with h1 h2
        · exact absurd (h1.symm.trans h2) hfne
        · linarith
        · linarith
        · linarith
      rw [hfilt, Finset.card_empty]
  have h01_eq := card_filter_eq_of_decSort_eq (hcs {0, 1} {0, 2} (by decide)) (2 * r)
  have h02_eq := card_filter_eq_of_decSort_eq (hcs {0, 2} {1, 2} (by decide)) (2 * r)
  by_cases h01 : f 0 = f 1
  · have h02 : f 0 = f 2 := by
      by_contra hne
      have h1 := (hpair 0 1 (by decide)).1 h01
      have h2 := (hpair 0 2 (by decide)).2 hne
      omega
    refine isAndoForm_of_all_cols_eq fun j k ↦ ?_
    ext i
    simp only [LinearMap.toMatrix'_toLin', Matrix.col_apply, hf_val]
    have hfj : f j = f 0 := by fin_cases j <;> simp [← h01, ← h02]
    have hfk : f k = f 0 := by fin_cases k <;> simp [← h01, ← h02]
    rw [hfj, hfk]
  · have h02 : f 0 ≠ f 2 := fun h ↦ by
      have h1 := (hpair 0 1 (by decide)).2 h01
      have h2 := (hpair 0 2 (by decide)).1 h
      omega
    have h12 : f 1 ≠ f 2 := fun h ↦ by
      have h1 := (hpair 0 2 (by decide)).2 h02
      have h2 := (hpair 1 2 (by decide)).1 h
      omega
    have hinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first
        | rfl
        | exact absurd hab h01
        | exact absurd hab h02
        | exact absurd hab h12
        | exact absurd hab.symm h01
        | exact absurd hab.symm h02
        | exact absurd hab.symm h12
    let τ : Equiv.Perm (Fin 3) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
    refine isAndoForm_of_eq_smul_perm_add_const (α := r - p) (β := p) (σ := τ⁻¹) ?_
    ext i j
    simp only [LinearMap.toMatrix'_toLin', hf_val, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, PEquiv.toMatrix_toPEquiv_apply, Equiv.Perm.coe_inv]
    have hiff : τ.symm i = j ↔ f j = i := by
      rw [Equiv.symm_apply_eq]; exact eq_comm
    by_cases hij : i = f j
    · simp [hij, show f j = τ j from rfl]
    · have hne : j ≠ τ.symm i := fun h ↦ hij ((Equiv.eq_symm_apply τ).mp h).symm
      simp [hij, hne]

private lemma latin_square_fin3_contradiction {X : Matrix (Fin 3) (Fin 3) ℝ} {p q r α : ℝ}
    (hpq : p < q) (hqr : q < r) (h0 : α ≠ 0) (h1 : α ≠ 1)
    (hcol0 : X.col 0 = ![p, q, r])
    (hcols : (X.col 1 = ![q, r, p] ∧ X.col 2 = ![r, p, q]) ∨
      (X.col 1 = ![r, p, q] ∧ X.col 2 = ![q, r, p])) :
    ¬ TauCeti.MajorizedBy (X *ᵥ ![α, 1, 0]) (X *ᵥ ![α, 0, 1]) := by
  have hpr : p < r := hpq.trans hqr
  have hx0 (i : Fin 3) : X i 0 = ![p, q, r] i := congr_fun hcol0 i
  have ha_cases : α < 0 ∨ (0 < α ∧ α < 1) ∨ 1 < α := by
    rcases lt_trichotomy α 0 with hlt0 | rfl | hgt0
    · exact Or.inl hlt0
    · exact absurd rfl h0
    · rcases lt_trichotomy α 1 with hlt1 | rfl | hgt1
      · exact Or.inr (Or.inl ⟨hgt0, hlt1⟩)
      · exact absurd rfl h1
      · exact Or.inr (Or.inr hgt1)
  have hmax_fail {u v : Fin 3 → ℝ} (huv : TauCeti.MajorizedBy u v) {i₀ : Fin 3}
      (hgt : ∀ j : Fin 3, v j < u i₀) : False := by
    have hle : u i₀ ≤ TauCeti.prefixSum 1 (TauCeti.decSort v) := by
      have h1 := TauCeti.weaklySubmajorizedBy_def.mp huv.weaklySubmajorizedBy 1
      have hle' := TauCeti.sum_le_prefixSum_decSort u {i₀}
      simp only [Finset.card_singleton, Finset.sum_singleton] at hle'
      exact hle'.trans h1
    have hv : TauCeti.prefixSum 1 (TauCeti.decSort v) < u i₀ := by
      have hps : TauCeti.prefixSum 1 (TauCeti.decSort v) = v (Tuple.sortDesc v 0) := by
        rw [TauCeti.prefixSum_succ (by decide : 0 < 3), TauCeti.prefixSum_zero, zero_add,
          TauCeti.decSort_eq_comp_sortDesc]; rfl
      rw [hps]
      exact hgt _
    linarith
  have hmin_fail {u v : Fin 3 → ℝ} (huv : TauCeti.MajorizedBy u v) {i₀ : Fin 3}
      (hlt : ∀ j : Fin 3, u i₀ < v j) : False := by
    have hge : TauCeti.prefixSum 1 (TauCeti.incSort v) ≤ u i₀ := by
      have h1 := TauCeti.weaklySupermajorizedBy_def.mp huv.weaklySupermajorizedBy 1
      have hle' := TauCeti.prefixSum_incSort_le_sum u {i₀}
      simp only [Finset.card_singleton, Finset.sum_singleton] at hle'
      exact h1.trans hle'
    have hv : u i₀ < TauCeti.prefixSum 1 (TauCeti.incSort v) := by
      have hps : TauCeti.prefixSum 1 (TauCeti.incSort v) = v (Tuple.sort v 0) := by
        rw [TauCeti.prefixSum_succ (by decide : 0 < 3), TauCeti.prefixSum_zero, zero_add,
          TauCeti.incSort_def]; rfl
      rw [hps]
      exact hlt _
    linarith
  intro hmaj
  rcases hcols with ⟨hcol1, hcol2⟩ | ⟨hcol1, hcol2⟩
  · have h10 : X 0 1 = q := congr_fun hcol1 0
    have h11 : X 1 1 = r := congr_fun hcol1 1
    have h12 : X 2 1 = p := congr_fun hcol1 2
    have h20 : X 0 2 = r := congr_fun hcol2 0
    have h21 : X 1 2 = p := congr_fun hcol2 1
    have h22 : X 2 2 = q := congr_fun hcol2 2
    have hu : X *ᵥ ![α, 1, 0] = ![α * p + q, α * q + r, α * r + p] := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx0, h10, h11, h12, mul_comm]
    have hv : X *ᵥ ![α, 0, 1] = ![α * p + r, α * q + p, α * r + q] := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx0, h20, h21, h22, mul_comm]
    rw [hu, hv] at hmaj
    rcases ha_cases with ha0 | ⟨ha0, ha1⟩ | ha1
    · refine hmin_fail hmaj (i₀ := 2) fun j ↦ ?_
      fin_cases j <;> simp <;> nlinarith
    · refine hmax_fail hmaj (i₀ := 1) fun j ↦ ?_
      fin_cases j <;> simp <;> nlinarith
    · refine hmin_fail hmaj (i₀ := 0) fun j ↦ ?_
      fin_cases j <;> simp <;> nlinarith
  · have h10 : X 0 1 = r := congr_fun hcol1 0
    have h11 : X 1 1 = p := congr_fun hcol1 1
    have h12 : X 2 1 = q := congr_fun hcol1 2
    have h20 : X 0 2 = q := congr_fun hcol2 0
    have h21 : X 1 2 = r := congr_fun hcol2 1
    have h22 : X 2 2 = p := congr_fun hcol2 2
    have hu : X *ᵥ ![α, 1, 0] = ![α * p + r, α * q + p, α * r + q] := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx0, h10, h11, h12, mul_comm]
    have hv : X *ᵥ ![α, 0, 1] = ![α * p + q, α * q + r, α * r + p] := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hx0, h20, h21, h22, mul_comm]
    rw [hu, hv] at hmaj
    rcases ha_cases with ha0 | ⟨ha0, ha1⟩ | ha1
    · refine hmax_fail hmaj (i₀ := 0) fun j ↦ ?_
      fin_cases j <;> simp <;> nlinarith
    · refine hmin_fail hmaj (i₀ := 1) fun j ↦ ?_
      fin_cases j <;> simp <;> nlinarith
    · refine hmax_fail hmaj (i₀ := 2) fun j ↦ ?_
      fin_cases j <;> simp <;> nlinarith

private lemma fin3_perm_cases {p q r : ℝ} {v : Fin 3 → ℝ}
    (h : ∃ σ : Equiv.Perm (Fin 3), v = ![p, q, r] ∘ σ) :
    v = ![p, q, r] ∨ v = ![p, r, q] ∨ v = ![q, p, r] ∨
      v = ![q, r, p] ∨ v = ![r, p, q] ∨ v = ![r, q, p] := by
  obtain ⟨σ, rfl⟩ := h
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  generalize ha : σ 0 = a at h01 h02
  generalize hb : σ 1 = b at h01 h12
  generalize hc : σ 2 = c at h02 h12
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp only [ne_eq] at h01 h02 h12 <;>
    try contradiction
  · exact Or.inl (by ext i; fin_cases i <;> simp [ha, hb, hc])
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [ha, hb, hc]))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [ha, hb, hc])))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [ha, hb, hc]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [ha, hb, hc])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [ha, hb, hc])))))

private lemma isAndoForm_fin3_of_zeroOne_distinct {X : Matrix (Fin 3) (Fin 3) ℝ}
    {p q r α : ℝ} (hpq : p < q) (hqr : q < r) (h0 : α ≠ 0) (h1 : α ≠ 1)
    (hcol0 : X.col 0 = ![p, q, r])
    (hcs : ∀ S T : Finset (Fin 3), S.card = T.card →
      TauCeti.decSort (colSum X S) = TauCeti.decSort (colSum X T))
    (hmaj : TauCeti.MajorizedBy (X *ᵥ ![α, 1, 0]) (X *ᵥ ![α, 0, 1])) :
    IsAndoForm (Matrix.toLin' X) := by
  have hpr : p < r := hpq.trans hqr
  have hcol_perm (j : Fin 3) : ∃ σ : Equiv.Perm (Fin 3), X.col j = ![p, q, r] ∘ σ := by
    have hdec : TauCeti.decSort (X.col j) = TauCeti.decSort (X.col 0) := by
      simpa [colSum_singleton] using hcs {j} {0} rfl
    rw [hcol0] at hdec
    exact TauCeti.decSort_eq_iff_exists_perm.mp hdec
  have hbound (i j : Fin 3) : p ≤ X i j ∧ X i j ≤ r := by
    obtain ⟨σ, hσ⟩ := hcol_perm j
    have hi := congr_fun hσ i
    simp only [Matrix.col_apply, Function.comp_apply] at hi
    rw [hi]
    generalize σ i = k
    fin_cases k <;> simp [hpq.le, hqr.le, hpr.le]
  have h2r_iff (j k : Fin 3) (hjk : j ≠ k) (i : Fin 3) :
      colSum X {j, k} i = 2 * r ↔ X i j = r ∧ X i k = r := by
    simp only [colSum, Finset.sum_pair hjk]
    exact ⟨fun h ↦ ⟨by linarith [(hbound i j).2, (hbound i k).2],
      by linarith [(hbound i j).2, (hbound i k).2]⟩, fun ⟨a, b⟩ ↦ by linarith⟩
  have h2p_iff (j k : Fin 3) (hjk : j ≠ k) (i : Fin 3) :
      colSum X {j, k} i = 2 * p ↔ X i j = p ∧ X i k = p := by
    simp only [colSum, Finset.sum_pair hjk]
    exact ⟨fun h ↦ ⟨by linarith [(hbound i j).1, (hbound i k).1],
      by linarith [(hbound i j).1, (hbound i k).1]⟩, fun ⟨a, b⟩ ↦ by linarith⟩
  have hx00 : X 0 0 = p := congr_fun hcol0 0
  have hx10 : X 1 0 = q := congr_fun hcol0 1
  have hx20 : X 2 0 = r := congr_fun hcol0 2
  have hc2r_0k (k : Fin 3) (hk : 0 ≠ k) :
      (X 2 k = r → #{i : Fin 3 | colSum X {0, k} i = 2 * r} = 1) ∧
      (X 2 k ≠ r → #{i : Fin 3 | colSum X {0, k} i = 2 * r} = 0) := by
    constructor <;> intro hxk
    · have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ colSum X {0, k} i = 2 * r) = {2} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          h2r_iff 0 k hk]
        fin_cases i <;> simp [hx00, hx10, hx20, hxk, hqr.ne, hpr.ne]
      rw [hfilt, Finset.card_singleton]
    · have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ colSum X {0, k} i = 2 * r) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, h2r_iff 0 k hk]
        fin_cases i <;> simp [hx00, hx10, hx20, hxk, hqr.ne, hpr.ne]
      rw [hfilt, Finset.card_empty]
  have hc2p_0k (k : Fin 3) (hk : 0 ≠ k) :
      (X 0 k = p → #{i : Fin 3 | colSum X {0, k} i = 2 * p} = 1) ∧
      (X 0 k ≠ p → #{i : Fin 3 | colSum X {0, k} i = 2 * p} = 0) := by
    constructor <;> intro hxk
    · have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ colSum X {0, k} i = 2 * p) = {0} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          h2p_iff 0 k hk]
        fin_cases i <;> simp [hx00, hx10, hx20, hxk, hpq.ne.symm, hpr.ne.symm]
      rw [hfilt, Finset.card_singleton]
    · have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ colSum X {0, k} i = 2 * p) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, h2p_iff 0 k hk]
        fin_cases i <;> simp [hx00, hx10, hx20, hxk, hpq.ne.symm, hpr.ne.symm]
      rw [hfilt, Finset.card_empty]
  have hc2r_eq := card_filter_eq_of_decSort_eq (hcs {0, 1} {0, 2} (by decide)) (2 * r)
  have hc2r_12 := card_filter_eq_of_decSort_eq (hcs {0, 1} {1, 2} (by decide)) (2 * r)
  have hc2p_eq := card_filter_eq_of_decSort_eq (hcs {0, 1} {0, 2} (by decide)) (2 * p)
  have hc2p_12 := card_filter_eq_of_decSort_eq (hcs {0, 1} {1, 2} (by decide)) (2 * p)
  have hcases1 := fin3_perm_cases (hcol_perm 1)
  have hcases2 := fin3_perm_cases (hcol_perm 2)
  by_cases hx21 : X 2 1 = r
  · have hx22 : X 2 2 = r := by
      by_contra hne
      have h1 := (hc2r_0k 1 (by decide)).1 hx21
      have h2 := (hc2r_0k 2 (by decide)).2 hne
      omega
    have hsub {k : Fin 3} (hk2 : X 2 k = r)
        (hck : X.col k = ![p, q, r] ∨ X.col k = ![p, r, q] ∨ X.col k = ![q, p, r] ∨
          X.col k = ![q, r, p] ∨ X.col k = ![r, p, q] ∨ X.col k = ![r, q, p]) :
        X.col k = ![p, q, r] ∨ X.col k = ![q, p, r] := by
      rcases hck with h | h | h | h | h | h <;>
        have h2v := congr_fun h 2 <;> simp [Matrix.col_apply, hk2] at h2v
      · exact Or.inl h
      · linarith
      · exact Or.inr h
      · linarith
      · linarith
      · linarith
    rcases hsub hx21 hcases1 with hc1 | hc1 <;> rcases hsub hx22 hcases2 with hc2 | hc2
    · exact isAndoForm_of_all_cols_eq fun j k ↦ by
        simp only [LinearMap.toMatrix'_toLin']
        fin_cases j <;> fin_cases k <;> simp [hcol0, hc1, hc2]
    · have h01p : X 0 1 = p := congr_fun hc1 0
      have h02p : X 0 2 ≠ p := by rw [show X 0 2 = q from congr_fun hc2 0]; exact hpq.ne.symm
      have h1 := (hc2p_0k 1 (by decide)).1 h01p
      have h2 := (hc2p_0k 2 (by decide)).2 h02p
      omega
    · have h01p : X 0 1 ≠ p := by rw [show X 0 1 = q from congr_fun hc1 0]; exact hpq.ne.symm
      have h02p : X 0 2 = p := congr_fun hc2 0
      have h1 := (hc2p_0k 1 (by decide)).2 h01p
      have h2 := (hc2p_0k 2 (by decide)).1 h02p
      omega
    · have h01p : X 0 1 ≠ p := by rw [show X 0 1 = q from congr_fun hc1 0]; exact hpq.ne.symm
      have h1 := (hc2p_0k 1 (by decide)).2 h01p
      have hmem : 1 ∈ Finset.univ.filter fun i : Fin 3 ↦ colSum X {1, 2} i = 2 * p := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, h2p_iff 1 2 (by decide)]
        exact ⟨congr_fun hc1 1, congr_fun hc2 1⟩
      have hpos : 0 < #{i : Fin 3 | colSum X {1, 2} i = 2 * p} := Finset.card_pos.mpr ⟨1, hmem⟩
      omega
  · have hx22 : X 2 2 ≠ r := fun h22 ↦ by
      have h1 := (hc2r_0k 1 (by decide)).2 hx21
      have h2 := (hc2r_0k 2 (by decide)).1 h22
      omega
    have hno2r_12 : #{i : Fin 3 | colSum X {1, 2} i = 2 * r} = 0 := by
      rw [← hc2r_12, (hc2r_0k 1 (by decide)).2 hx21]
    have hno_rr (i : Fin 3) : ¬ (X i 1 = r ∧ X i 2 = r) := fun hrr ↦ by
      have hmem : i ∈ Finset.univ.filter fun t : Fin 3 ↦ colSum X {1, 2} t = 2 * r := by
        simpa [h2r_iff 1 2 (by decide)] using hrr
      have hpos : 0 < #{t : Fin 3 | colSum X {1, 2} t = 2 * r} := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    have hx01 : X 0 1 ≠ p := fun h01 ↦ by
      have h02 : X 0 2 = p := by
        by_contra hne
        have h1 := (hc2p_0k 1 (by decide)).1 h01
        have h2 := (hc2p_0k 2 (by decide)).2 hne
        omega
      have hc_eq {k : Fin 3} (hk0 : X 0 k = p) (hk2 : X 2 k ≠ r)
          (hck : X.col k = ![p, q, r] ∨ X.col k = ![p, r, q] ∨ X.col k = ![q, p, r] ∨
            X.col k = ![q, r, p] ∨ X.col k = ![r, p, q] ∨ X.col k = ![r, q, p]) :
          X 1 k = r := by
        rcases hck with h | h | h | h | h | h <;>
          have h0v := congr_fun h 0 <;> have h1v := congr_fun h 1 <;> have h2v := congr_fun h 2 <;>
          simp only [Matrix.col_apply] at h0v h1v h2v
        · exact absurd h2v hk2
        · exact h1v
        all_goals (exfalso; rw [h0v] at hk0; simp at hk0; linarith)
      exact hno_rr 1 ⟨hc_eq h01 hx21 hcases1, hc_eq h02 hx22 hcases2⟩
    have hx02 : X 0 2 ≠ p := fun h02 ↦ by
      have h1 := (hc2p_0k 1 (by decide)).2 hx01
      have h2 := (hc2p_0k 2 (by decide)).1 h02
      omega
    have hrem {k : Fin 3} (hk0 : X 0 k ≠ p) (hk2 : X 2 k ≠ r)
        (hck : X.col k = ![p, q, r] ∨ X.col k = ![p, r, q] ∨ X.col k = ![q, p, r] ∨
          X.col k = ![q, r, p] ∨ X.col k = ![r, p, q] ∨ X.col k = ![r, q, p]) :
        X.col k = ![q, r, p] ∨ X.col k = ![r, p, q] ∨ X.col k = ![r, q, p] := by
      rcases hck with h | h | h | h | h | h <;>
        have h0v := congr_fun h 0 <;> have h2v := congr_fun h 2 <;>
        simp only [Matrix.col_apply] at h0v h2v
      · exact absurd h0v hk0
      · exact absurd h0v hk0
      · exact absurd h2v hk2
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have hrem1 := hrem hx01 hx21 hcases1
    have hrem2 := hrem hx02 hx22 hcases2
    have hne_rqp_pair {k k' : Fin 3} (hk : k = 1 ∧ k' = 2 ∨ k = 2 ∧ k' = 1)
        (hrk : X.col k = ![r, q, p])
        (hrk' : X.col k' = ![q, r, p] ∨ X.col k' = ![r, p, q] ∨ X.col k' = ![r, q, p]) :
        False := by
      have h0k : (0 : Fin 3) ≠ k := by rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have h0k' : (0 : Fin 3) ≠ k' := by rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hno : #{i : Fin 3 | colSum X {0, k} i = p + q} = 0 := by
        have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ colSum X {0, k} i = p + q) = ∅ := by
          ext i
          have hki := congr_fun hrk i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, colSum, Finset.sum_pair h0k]
          fin_cases i <;> simp [Matrix.col_apply] at hki <;>
            simp [hx00, hx10, hx20, hki] <;> linarith
        rw [hfilt, Finset.card_empty]
      have heq := card_filter_eq_of_decSort_eq
        (hcs {0, k} {0, k'} (by rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)) (p + q)
      rw [hno] at heq
      rcases hrk' with hc | hc | hc
      · have hmem : 0 ∈ Finset.univ.filter fun i : Fin 3 ↦ colSum X {0, k'} i = p + q := by
          have hc0 : X 0 k' = q := congr_fun hc 0
          simp [colSum, Finset.sum_pair h0k', hx00, hc0]
        have hpos : 0 < #{i : Fin 3 | colSum X {0, k'} i = p + q} := Finset.card_pos.mpr ⟨0, hmem⟩
        omega
      · have hmem : 1 ∈ Finset.univ.filter fun i : Fin 3 ↦ colSum X {0, k'} i = p + q := by
          have hc1 : X 1 k' = p := congr_fun hc 1
          simp [colSum, Finset.sum_pair h0k', hx10, hc1, add_comm]
        have hpos : 0 < #{i : Fin 3 | colSum X {0, k'} i = p + q} := Finset.card_pos.mpr ⟨1, hmem⟩
        omega
      · refine hno_rr 0 ?_
        rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨congr_fun hrk 0, congr_fun hc 0⟩
        · exact ⟨congr_fun hc 0, congr_fun hrk 0⟩
    have hlat1 : X.col 1 = ![q, r, p] ∨ X.col 1 = ![r, p, q] := by
      rcases hrem1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hne_rqp_pair (Or.inl ⟨rfl, rfl⟩) h hrem2)
    have hlat2 : X.col 2 = ![q, r, p] ∨ X.col 2 = ![r, p, q] := by
      rcases hrem2 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hne_rqp_pair (Or.inr ⟨rfl, rfl⟩) h hrem1)
    have hcols : (X.col 1 = ![q, r, p] ∧ X.col 2 = ![r, p, q]) ∨
        (X.col 1 = ![r, p, q] ∧ X.col 2 = ![q, r, p]) := by
      rcases hlat1 with hc1 | hc1 <;> rcases hlat2 with hc2 | hc2
      · exact False.elim (hno_rr 1 ⟨congr_fun hc1 1, congr_fun hc2 1⟩)
      · exact Or.inl ⟨hc1, hc2⟩
      · exact Or.inr ⟨hc1, hc2⟩
      · exact False.elim (hno_rr 0 ⟨congr_fun hc1 0, congr_fun hc2 0⟩)
    exact absurd hmaj (latin_square_fin3_contradiction hpq hqr h0 h1 hcol0 hcols)

private lemma isAndoForm_fin3_of_zeroOne_balanced {φ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)}
    {α : ℝ} (h0 : α ≠ 0) (h1 : α ≠ 1)
    (hφ : φ.PreservesMajorizationOn (TauCeti.zeroOneVecSet 3))
    (hmaj : TauCeti.MajorizedBy (φ ![α, 1, 0]) (φ ![α, 0, 1])) : IsAndoForm φ := by
  let σ₀ := Tuple.sort (φ.toMatrix'.col 0)
  refine isAndoForm_of_perm_comp (σ := σ₀) ?_
  set ψ := (Matrix.toLin' (σ₀.permMatrix ℝ)).comp φ
  have hψ_zo : ψ.PreservesMajorizationOn (TauCeti.zeroOneVecSet 3) :=
    preservesMajorizationOn_zeroOne_perm_comp hφ σ₀
  have hψ_maj : TauCeti.MajorizedBy (ψ ![α, 1, 0]) (ψ ![α, 0, 1]) := by
    simp only [ψ, LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.permMatrix_mulVec]
    exact (hmaj.comp_perm_left σ₀).comp_perm_right σ₀
  set Y := ψ.toMatrix'
  have hY0 : Y.col 0 = TauCeti.incSort (φ.toMatrix'.col 0) := by
    ext i
    simp [Y, ψ, LinearMap.toMatrix'_apply, LinearMap.comp_apply, Matrix.permMatrix_mulVec,
      TauCeti.incSort_def, σ₀]
  have hmono : Monotone (Y.col 0) := by
    rw [hY0]
    exact TauCeti.incSort_monotone _
  set p := Y 0 0
  set q := Y 1 0
  set r := Y 2 0
  have hpq : p ≤ q := hmono (by decide : (0 : Fin 3) ≤ 1)
  have hqr : q ≤ r := hmono (by decide : (1 : Fin 3) ≤ 2)
  have hYcol0 : Y.col 0 = ![p, q, r] := by
    ext i; fin_cases i <;> rfl
  have hcs (S T : Finset (Fin 3)) (hc : S.card = T.card) :
      TauCeti.decSort (colSum Y S) = TauCeti.decSort (colSum Y T) :=
    decSort_colSum_eq_of_zeroOne hψ_zo hc
  have hcol_perm (j : Fin 3) : ∃ τ : Equiv.Perm (Fin 3), Y.col j = ![p, q, r] ∘ τ := by
    have hdec := hcs {j} {0} rfl
    simp only [colSum_singleton, hYcol0] at hdec
    exact TauCeti.decSort_eq_iff_exists_perm.mp hdec
  rcases hpq.eq_or_lt with hpq_eq | hpq_lt <;> rcases hqr.eq_or_lt with hqr_eq | hqr_lt
  · rw [← Matrix.toLin'_toMatrix' ψ]
    refine isAndoForm_of_all_cols_eq fun j k ↦ ?_
    obtain ⟨τj, hj⟩ := hcol_perm j
    obtain ⟨τk, hk⟩ := hcol_perm k
    ext i
    have h1 := congr_fun hj i
    have h2 := congr_fun hk i
    simp only [LinearMap.toMatrix'_toLin', Matrix.col_apply, Function.comp_apply] at h1 h2 ⊢
    change Y i j = Y i k
    rw [h1, h2]
    generalize haj : τj i = aj
    generalize hak : τk i = ak
    fin_cases aj <;> fin_cases ak <;> simp [hpq_eq, hqr_eq]
  · rw [← Matrix.toLin'_toMatrix' ψ]
    refine isAndoForm_fin3_of_zeroOne_two_eq hcs hqr_lt fun j ↦ ?_
    simpa [hpq_eq] using hcol_perm j
  · refine isAndoForm_of_neg ?_
    rw [← Matrix.toLin'_toMatrix' (-ψ)]
    have hneg_cs (S T : Finset (Fin 3)) (hc : S.card = T.card) :
        TauCeti.decSort (colSum (-Y) S) = TauCeti.decSort (colSum (-Y) T) :=
      decSort_colSum_neg_eq hcs hc
    have hneg_lt : -r < -p := neg_lt_neg (lt_of_lt_of_eq hpq_lt hqr_eq)
    have hneg_mat : (-ψ).toMatrix' = -Y := map_neg _ ψ
    rw [hneg_mat]
    refine isAndoForm_fin3_of_zeroOne_two_eq hneg_cs hneg_lt fun j ↦ ?_
    obtain ⟨τ, hτ⟩ := hcol_perm j
    refine ⟨Equiv.swap 0 2 * τ, ?_⟩
    ext i
    have hi := congr_fun hτ i
    simp only [Matrix.col_apply, Matrix.neg_apply, Function.comp_apply, Equiv.Perm.coe_mul] at hi ⊢
    change -Y i j = _
    rw [hi]
    generalize ha : τ i = a at hi
    fin_cases a <;> simp [hqr_eq, Equiv.swap_apply_of_ne_of_ne]
  · rw [← Matrix.toLin'_toMatrix' ψ]
    refine isAndoForm_fin3_of_zeroOne_distinct hpq_lt hqr_lt h0 h1 hYcol0 hcs ?_
    simpa [Y, LinearMap.toMatrix'_mulVec] using hψ_maj

/-- Any linear map in Ando form preserves vector majorization. -/
theorem preservesMajorization_of_ando {n : ℕ}
    {φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
    (h : (∃ s : Fin n → ℝ, ∀ x, φ x = (∑ i, x i) • s) ∨
      (∃ α β : ℝ, ∃ σ : Equiv.Perm (Fin n),
        ∀ x, φ x = α • (σ.permMatrix ℝ *ᵥ x) + (β * ∑ i, x i) • (fun _ ↦ 1))) :
    φ.PreservesMajorization :=
  preservesMajorization_of_isAndoForm h

/-- For `n < 3`, preserving majorization on `TauCeti.zeroOneVecSet n` implies Ando form. -/
theorem ando_of_preservesMajorizationOn_zeroOneVecSet_lt_three {n : ℕ} (hn : n < 3)
    {φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
    (h : φ.PreservesMajorizationOn (TauCeti.zeroOneVecSet n)) :
    (∃ s : Fin n → ℝ, ∀ x, φ x = (∑ i, x i) • s) ∨
      (∃ α β : ℝ, ∃ σ : Equiv.Perm (Fin n),
        ∀ x, φ x = α • (σ.permMatrix ℝ *ᵥ x) + (β * ∑ i, x i) • (fun _ ↦ 1)) := by
  interval_cases n
  · exact isAndoForm_fin0 φ
  · exact isAndoForm_fin1 φ
  · exact isAndoForm_fin2_of_zeroOne h

/-- For `n = 3`, preserving majorization on `TauCeti.zeroOneVecSet 3` together with a single
balanced triple `![α, 1, 0] ↦ ![α, 0, 1]` (`α ≠ 0, 1`) implies Ando form. -/
theorem ando_of_preservesMajorizationOn_zeroOneVecSet_fin3
    (φ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) {α : ℝ} (h0 : α ≠ 0) (h1 : α ≠ 1)
    (hzo : φ.PreservesMajorizationOn (TauCeti.zeroOneVecSet 3))
    (hbal : TauCeti.MajorizedBy (φ ![α, 1, 0]) (φ ![α, 0, 1])) :
    (∃ s : Fin 3 → ℝ, ∀ x, φ x = (∑ i, x i) • s) ∨
      (∃ α' β' : ℝ, ∃ σ : Equiv.Perm (Fin 3),
        ∀ x, φ x = α' • (σ.permMatrix ℝ *ᵥ x) + (β' * ∑ i, x i) • (fun _ ↦ 1)) :=
  isAndoForm_fin3_of_zeroOne_balanced h0 h1 hzo hbal

/-- **Guterman–Shteyner `(0, 1)`-vector theorem (`n = 3`)**: for `α ∉ {0, 1}`, a linear operator
`φ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)` preserves vector majorization iff it preserves majorization
on `TauCeti.zeroOneVecSet 3` and sends `![α, 1, 0] ≺ ![α, 0, 1]` to a majorized pair. -/
theorem preservesMajorization_iff_preservesMajorizationOn_zeroOneVecSet_fin3
    (φ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) {α : ℝ} (h0 : α ≠ 0) (h1 : α ≠ 1) :
    φ.PreservesMajorization ↔
      φ.PreservesMajorizationOn (TauCeti.zeroOneVecSet 3) ∧
        TauCeti.MajorizedBy (φ ![α, 1, 0]) (φ ![α, 0, 1]) := by
  constructor
  · intro h
    refine ⟨h.preservesMajorizationOn, preservesMajorization_def.mp h _ _ ?_⟩
    have heq : (![α, 1, 0] : Fin 3 → ℝ) ∘ Equiv.swap (1 : Fin 3) 2 = ![α, 0, 1] := by
      ext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
    rw [← heq]
    exact (TauCeti.MajorizedBy.refl _).comp_perm_right (Equiv.swap 1 2)
  · rintro ⟨hzo, hbal⟩
    exact preservesMajorization_of_isAndoForm (isAndoForm_fin3_of_zeroOne_balanced h0 h1 hzo hbal)

end GutermanShteynerAndo

/-! ### 3. `Fin 3` cyclic shift separation witness -/

section VectorWitnesses

/-- Separation witness for the `n = 3` exception in the Guterman–Shteyner `(0, 1)`-vector
theorem: the `3 × 3` cyclic shift matrix preserves majorization on `TauCeti.zeroOneVecSet 3`,
yet fails `LinearMap.PreservesMajorization`. -/
theorem exists_preservesMajorizationOn_zeroOneVecSet_not_preservesMajorization_fin3 :
    ∃ φ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ),
      φ.PreservesMajorizationOn (TauCeti.zeroOneVecSet 3) ∧ ¬ φ.PreservesMajorization := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (((i.val + j.val) % 3 : ℕ) : ℝ)
  refine ⟨Matrix.toLin' M, ?_, ?_⟩
  · rw [preservesMajorizationOn_def]
    intro a ha b hb hab
    rw [TauCeti.mem_zeroOneVecSet_iff] at ha hb
    have hsum : ∑ i, a i = ∑ i, b i := hab.sum_eq
    have hcol (v : Fin 3 → ℝ) (hv : ∀ i, v i = 0 ∨ v i = 1) :
        (∑ i, v i = 0 → M *ᵥ v = 0) ∧
        (∑ i, v i = 1 → ∃ σ : Equiv.Perm (Fin 3), M *ᵥ v = ![0, 1, 2] ∘ σ) ∧
        (∑ i, v i = 2 → ∃ σ : Equiv.Perm (Fin 3), M *ᵥ v = ![1, 2, 3] ∘ σ) ∧
        (∑ i, v i = 3 → M *ᵥ v = ![3, 3, 3]) := by
      have hv0 := hv 0; have hv1 := hv 1; have hv2 := hv 2
      have htot : ∑ i : Fin 3, v i = v 0 + v 1 + v 2 := Fin.sum_univ_three v
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_⟩
      · rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
        all_goals (try linarith)
        ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2]
      · rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
        all_goals (try linarith)
        · refine ⟨Equiv.swap 0 1 * Equiv.swap 0 2, ?_⟩
          ext i; fin_cases i <;>
            simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2,
              Equiv.swap_apply_of_ne_of_ne]
        · refine ⟨Equiv.swap 0 2 * Equiv.swap 0 1, ?_⟩
          ext i; fin_cases i <;>
            simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2,
              Equiv.swap_apply_of_ne_of_ne]
        · refine ⟨1, ?_⟩
          ext i; fin_cases i <;>
            simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2]
      · rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
        all_goals (try linarith)
        · refine ⟨Equiv.swap 0 2, ?_⟩
          ext i; fin_cases i <;>
            simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2,
              Equiv.swap_apply_of_ne_of_ne]; norm_num
        · refine ⟨Equiv.swap 0 1, ?_⟩
          ext i; fin_cases i <;>
            simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2,
              Equiv.swap_apply_of_ne_of_ne]; norm_num
        · refine ⟨Equiv.swap 1 2, ?_⟩
          ext i; fin_cases i <;>
            simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2,
              Equiv.swap_apply_of_ne_of_ne]; norm_num
      · rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
        all_goals (try linarith)
        ext i; fin_cases i <;>
          simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2] <;> norm_num
    have hcases : ∑ i, a i = 0 ∨ ∑ i, a i = 1 ∨ ∑ i, a i = 2 ∨ ∑ i, a i = 3 := by
      have ha0 := ha 0; have ha1 := ha 1; have ha2 := ha 2
      rw [Fin.sum_univ_three]
      rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2 <;>
        simp [h0, h1, h2] <;> norm_num
    simp only [Matrix.toLin'_apply]
    rcases hcases with hs | hs | hs | hs
    · rw [(hcol a ha).1 hs, (hcol b hb).1 (hsum.symm.trans hs)]
      exact TauCeti.MajorizedBy.refl _
    · obtain ⟨σa, ha'⟩ := (hcol a ha).2.1 hs
      obtain ⟨σb, hb'⟩ := (hcol b hb).2.1 (hsum.symm.trans hs)
      rw [ha', hb']
      exact ((TauCeti.MajorizedBy.refl _).comp_perm_left σa).comp_perm_right σb
    · obtain ⟨σa, ha'⟩ := (hcol a ha).2.2.1 hs
      obtain ⟨σb, hb'⟩ := (hcol b hb).2.2.1 (hsum.symm.trans hs)
      rw [ha', hb']
      exact ((TauCeti.MajorizedBy.refl _).comp_perm_left σa).comp_perm_right σb
    · rw [(hcol a ha).2.2.2 hs, (hcol b hb).2.2.2 (hsum.symm.trans hs)]
      exact TauCeti.MajorizedBy.refl _
  · intro hpres
    have hmaj : TauCeti.MajorizedBy (![-1, 1, 0] : Fin 3 → ℝ) ![-1, 0, 1] := by
      have heq : (![-1, 1, 0] : Fin 3 → ℝ) ∘ Equiv.swap (1 : Fin 3) 2 = ![-1, 0, 1] := by
        ext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
      rw [← heq]
      exact (TauCeti.MajorizedBy.refl _).comp_perm_right (Equiv.swap 1 2)
    have himg := preservesMajorization_def.mp hpres _ _ hmaj
    have hM0 : M.col 0 = ![0, 1, 2] := by ext i; fin_cases i <;> simp [M]
    have hM1 : M.col 1 = ![1, 2, 0] := by ext i; fin_cases i <;> simp [M]
    have hM2 : M.col 2 = ![2, 0, 1] := by ext i; fin_cases i <;> simp [M]
    exact latin_square_fin3_contradiction (p := 0) (q := 1) (r := 2) (α := -1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM0 (Or.inl ⟨hM1, hM2⟩)
      (by simpa using himg)

end VectorWitnesses

end LinearMap
