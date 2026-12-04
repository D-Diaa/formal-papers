/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.Majorization.VectorPreserver

/-!
# Guterman–Shteyner (`n ≠ 3`) and Ando's Theorem for Vector Majorization Preservers

This module completes the classification of linear preservers of vector majorization on
`Fin n → ℝ`:

1. **Higher-dimensional `(0, 1)`-vector reduction (`n ≥ 4`)**: any linear map on `Fin n → ℝ`
   (`4 ≤ n`) preserving majorization on `TauCeti.zeroOneVecSet n` has Ando form.
2. **Guterman–Shteyner `(0, 1)`-vector theorem (`n ≠ 3`)**: for `n ≠ 3`, `φ.PreservesMajorization`
   is equivalent to `φ.PreservesMajorizationOn (TauCeti.zeroOneVecSet n)`.
3. **Ando's theorem**: `φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)` preserves vector majorization iff it is
   either a constant-column rank-one map `x ↦ (∑ i, x i) • s` or `x ↦ α • (σ.permMatrix ℝ *ᵥ x) +
   (β * ∑ i, x i) • 1`.
4. **Vector witnesses**: positive separation witnesses between the two Ando forms and a negative
   coordinate-projection witness on `Fin 2 → ℝ`.

## Main declarations

* `LinearMap.preservesMajorization_iff_preservesMajorizationOn_zeroOneVecSet`
* `LinearMap.preservesMajorization_iff_ando`
* `LinearMap.preservesMajorization_toLin'_iff_ando`
* `LinearMap.exists_preservesMajorization_type1_not_type2_fin2`
* `LinearMap.exists_preservesMajorization_type2_not_type1_fin2`
* `LinearMap.exists_not_preservesMajorization_fin2`
-/

public section

open Finset Matrix

namespace LinearMap

/-! ### 1. Guterman–Shteyner higher-dimensional reduction (`n ≥ 4`) and Ando's theorem -/

section HigherDimAndo

private def IsAndoForm {n : ℕ} (φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) : Prop :=
  (∃ s : Fin n → ℝ, ∀ x, φ x = (∑ i, x i) • s) ∨
    (∃ α β : ℝ, ∃ σ : Equiv.Perm (Fin n),
      ∀ x, φ x = α • (σ.permMatrix ℝ *ᵥ x) + (β * ∑ i, x i) • (fun _ ↦ 1))

private lemma permMatrix_mul_apply' {n : ℕ} (σ : Equiv.Perm (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) (r j : Fin n) :
    (σ.permMatrix ℝ * X) r j = X (σ r) j := by
  change (σ.permMatrix ℝ *ᵥ X.col j) r = X (σ r) j
  rw [Matrix.permMatrix_mulVec]
  rfl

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
  simp only [colSum, Function.comp_apply]
  exact Finset.sum_congr rfl fun j _ ↦ permMatrix_mul_apply' σ X r j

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
  have hsum_eq : ∑ j, vS j = ∑ j, vT j := by simp [vS, vT, hcard]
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
  rw [TauCeti.incSort_eq_iff_exists_perm.mpr hperm]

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

private lemma nat_lt_choose_of_ge_four :
    ∀ n s : ℕ, 4 ≤ n → 2 ≤ s → s ≤ n - 2 → n < Nat.choose n s
  | n, s, hn, hs1, hs2 => by
    rcases Nat.eq_or_lt_of_le hn with rfl | hn4
    · have : s = 2 := by omega
      subst this; decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm4 : 4 ≤ m := by omega
      have hchoose2 : 2 ≤ Nat.choose m 2 := by
        have hlt := nat_lt_choose_of_ge_four m 2 hm4 (by omega) (by omega)
        omega
      by_cases hs_eq2 : s = 2
      · subst hs_eq2
        have hch : Nat.choose (m + 1) 2 = m + Nat.choose m 2 := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
        omega
      · by_cases hs_top : s = m - 1
        · subst hs_top
          have hsym : Nat.choose (m + 1) (m - 1) = Nat.choose (m + 1) 2 := by
            rw [← Nat.choose_symm (by omega : m - 1 ≤ m + 1)]
            congr 1; omega
          have hch : Nat.choose (m + 1) 2 = m + Nat.choose m 2 := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
          omega
        · have hih := nat_lt_choose_of_ge_four m s hm4 (by omega) (by omega)
          have hpos : 0 < Nat.choose m (s - 1) := Nat.choose_pos (by omega)
          have hrec : Nat.choose (m + 1) s = Nat.choose m (s - 1) + Nat.choose m s := by
            obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
            exact Nat.choose_succ_succ m t
          omega

private lemma max_entry_structure_n_ge_four {n : ℕ} (hn : 4 ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ}
    (hcs : ∀ S T : Finset (Fin n), S.card = T.card →
      TauCeti.decSort (colSum X S) = TauCeti.decSort (colSum X T))
    (hN : (Finset.univ.filter fun r : Fin n ↦ ¬ ∀ j k, X r j = X r k).Nonempty) :
    (Finset.univ.filter fun r : Fin n ↦ ¬ ∀ j k, X r j = X r k) = Finset.univ ∧
      ((∃ α β : ℝ, ∃ σ : Equiv.Perm (Fin n),
          X = α • σ.permMatrix ℝ + Matrix.of fun _ _ ↦ β) ∨
        (∃ M : ℝ, ∃ σ : Equiv.Perm (Fin n),
          (∀ r j, X r j ≤ M) ∧ ∀ r j, X r j = M ↔ σ r = j)) := by
  let N := Finset.univ.filter fun r : Fin n ↦ ¬ ∀ j k, X r j = X r k
  let M := (N ×ˢ (Finset.univ : Finset (Fin n))).sup'
    (hN.product ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) (fun p ↦ X p.1 p.2)
  have hle_M : ∀ r ∈ N, ∀ j : Fin n, X r j ≤ M := fun r hr j ↦
    Finset.le_sup' (b := (r, j)) (fun p : Fin n × Fin n ↦ X p.1 p.2)
      (Finset.mem_product.mpr ⟨hr, Finset.mem_univ j⟩)
  obtain ⟨⟨r₁, j₁⟩, hr₁j₁, hM_eq⟩ := Finset.exists_mem_eq_sup'
    (hN.product ⟨⟨0, by omega⟩, Finset.mem_univ _⟩) (fun p : Fin n × Fin n ↦ X p.1 p.2)
  have hr₁N : r₁ ∈ N := (Finset.mem_product.mp hr₁j₁).1
  let rowM : Fin n → Finset (Fin n) := fun r ↦ Finset.univ.filter fun j ↦ X r j = M
  let s := N.sup' hN fun r ↦ (rowM r).card
  obtain ⟨r₀, hr₀N, hs_eq⟩ := Finset.exists_mem_eq_sup' hN fun r ↦ (rowM r).card
  have hs_le_row : ∀ r ∈ N, (rowM r).card ≤ s := fun r hr ↦
    Finset.le_sup' (fun r ↦ (rowM r).card) hr
  have hs_pos : 1 ≤ s := by
    have hj₁ : j₁ ∈ rowM r₁ := by
      simp only [rowM, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hM_eq.symm
    exact (Finset.card_pos.mpr ⟨j₁, hj₁⟩).trans_le (hs_le_row r₁ hr₁N)
  have hs_lt_n : s ≤ n - 1 := by
    suffices hlt : ∀ r ∈ N, (rowM r).card < n by
      have := hlt r₀ hr₀N
      rw [← hs_eq] at this
      exact Nat.le_sub_one_of_lt this
    intro r hr
    by_contra hge
    have hcard_eq : (rowM r).card = (Finset.univ : Finset (Fin n)).card :=
      le_antisymm (Finset.card_le_univ _) (by simpa using hge)
    have huniv : rowM r = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      hcard_eq.ge
    have hconst : ∀ j k : Fin n, X r j = X r k := fun j k ↦ by
      have hj : j ∈ rowM r := huniv ▸ Finset.mem_univ j
      have hk : k ∈ rowM r := huniv ▸ Finset.mem_univ k
      simp only [rowM, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
      exact hj.trans hk.symm
    exact absurd hconst (Finset.mem_filter.mp hr).2
  have hcover : (Finset.univ : Finset (Fin n)).powersetCard s ⊆ N.image rowM := by
    intro T hT
    have hTcard : T.card = s := (Finset.mem_powersetCard.mp hT).2
    have hr₀_mem : r₀ ∈ N.filter fun r ↦ colSum X (rowM r₀) r = (s : ℝ) * M := by
      refine Finset.mem_filter.mpr ⟨hr₀N, ?_⟩
      simp only [colSum]
      have : ∀ j ∈ rowM r₀, X r₀ j = M := fun j hj ↦ (Finset.mem_filter.mp hj).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, ← hs_eq, nsmul_eq_mul]
    have hcnt_pos : 0 < #{r ∈ N | colSum X T r = (s : ℝ) * M} := by
      rw [card_filter_nonconst_colSum_eq hcs (hTcard.trans hs_eq)]
      exact Finset.card_pos.mpr ⟨r₀, hr₀_mem⟩
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hcnt_pos
    obtain ⟨hrN, hrsum⟩ := Finset.mem_filter.mp hr
    have heq_sum : ∑ j ∈ T, X r j = ∑ _j ∈ T, M := by
      simpa [colSum, hTcard] using hrsum
    have hsub : T ⊆ rowM r := by
      intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      exact (Finset.sum_eq_sum_iff_of_le fun t _ ↦ hle_M r hrN t).mp heq_sum j hj
    have heq_set : rowM r = T :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [hTcard]; exact hs_le_row r hrN)).symm
    exact Finset.mem_image.mpr ⟨r, hrN, heq_set⟩
  have hchoose_le : Nat.choose n s ≤ N.card := by
    calc Nat.choose n s
        = ((Finset.univ : Finset (Fin n)).powersetCard s).card := by simp
      _ ≤ (N.image rowM).card := Finset.card_le_card hcover
      _ ≤ N.card := Finset.card_image_le
  have hN_le : N.card ≤ n := by simpa using Finset.card_le_univ N
  have hs_cases : s = 1 ∨ s = n - 1 := by
    by_contra hnot
    have h1 : 2 ≤ s := by omega
    have h2 : s ≤ n - 2 := by omega
    have hlt := nat_lt_choose_of_ge_four n s hn h1 h2
    omega
  have hchoose_eq_n : Nat.choose n s = n := by
    rcases hs_cases with hs1 | hsn1
    · rw [hs1, Nat.choose_one_right]
    · rw [hsn1, ← Nat.choose_symm (by omega : n - 1 ≤ n)]
      have : n - (n - 1) = 1 := by omega
      simp [this]
  have hN_card : N.card = n := by omega
  have hN_univ : N = Finset.univ := Finset.eq_univ_of_card N (by simpa using hN_card)
  refine ⟨hN_univ, ?_⟩
  have himage_eq : N.image rowM = (Finset.univ : Finset (Fin n)).powersetCard s := by
    have hpow : ((Finset.univ : Finset (Fin n)).powersetCard s).card = n := by
      simp [hchoose_eq_n]
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · have hc_ge : ((Finset.univ : Finset (Fin n)).powersetCard s).card ≤ (N.image rowM).card :=
        Finset.card_le_card hcover
      have hc_le : (N.image rowM).card ≤ N.card := Finset.card_image_le
      have hcard_eq : (N.image rowM).card =
          ((Finset.univ : Finset (Fin n)).powersetCard s).card := by omega
      exact (Finset.eq_of_subset_of_card_le hcover hcard_eq.le).symm.subset
    · exact Finset.card_le_card hcover
  have hrow_card : ∀ r : Fin n, (rowM r).card = s := fun r ↦ by
    have hrN : r ∈ N := hN_univ ▸ Finset.mem_univ r
    have hmem : rowM r ∈ (Finset.univ : Finset (Fin n)).powersetCard s :=
      himage_eq ▸ Finset.mem_image_of_mem rowM hrN
    exact (Finset.mem_powersetCard.mp hmem).2
  have hle_all : ∀ r j : Fin n, X r j ≤ M := fun r j ↦ hle_M r (hN_univ ▸ Finset.mem_univ r) j
  rcases hs_cases with hs1 | hsn1
  · right
    have huniq : ∀ r : Fin n, ∃! j : Fin n, X r j = M := fun r ↦ by
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (by rw [hrow_card r, hs1])
      refine ⟨j, ?_, fun k hk ↦ ?_⟩
      · have hmem : j ∈ rowM r := hj ▸ Finset.mem_singleton_self j
        exact (Finset.mem_filter.mp hmem).2
      · have hmem : k ∈ rowM r := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        rw [hj, Finset.mem_singleton] at hmem
        exact hmem
    choose f hf hf_uniq using huniq
    have hsurj : Function.Surjective f := fun k ↦ by
      have hk : {k} ∈ (Finset.univ : Finset (Fin n)).powersetCard s := by simp [hs1]
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himage_eq ▸ hk)
      refine ⟨r, ?_⟩
      have hmem : k ∈ rowM r := hr ▸ Finset.mem_singleton_self k
      exact (hf_uniq r k (Finset.mem_filter.mp hmem).2).symm
    let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, rfl⟩)
    refine ⟨M, σ, hle_all, fun r j ↦ ⟨fun h ↦ (hf_uniq r j h).symm, fun h ↦ h ▸ hf r⟩⟩
  · left
    have huniq_ne : ∀ r : Fin n, ∃! j : Fin n, X r j ≠ M := fun r ↦ by
      have hcomp : (rowM r)ᶜ.card = 1 := by
        rw [Finset.card_compl, Fintype.card_fin, hrow_card r, hsn1]; omega
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcomp
      refine ⟨j, ?_, fun k hk ↦ ?_⟩
      · have hmem : j ∈ (rowM r)ᶜ := hj ▸ Finset.mem_singleton_self j
        simpa [rowM] using hmem
      · have hmem : k ∈ (rowM r)ᶜ := by simpa [rowM] using hk
        rw [hj, Finset.mem_singleton] at hmem
        exact hmem
    choose f hf hf_uniq using huniq_ne
    have hsurj : Function.Surjective f := fun k ↦ by
      have hk : Finset.univ.erase k ∈ (Finset.univ : Finset (Fin n)).powersetCard s := by
        simp [hsn1]
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (himage_eq ▸ hk)
      refine ⟨r, ?_⟩
      have hnot : X r k ≠ M := fun h ↦ by
        have hmem : k ∈ rowM r := Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩
        rw [hr] at hmem
        exact (Finset.mem_erase.mp hmem).1 rfl
      exact (hf_uniq r k hnot).symm
    let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, rfl⟩)
    let j₀ : Fin n := ⟨0, by omega⟩
    let m₀ := X (σ⁻¹ j₀) j₀
    have hcol_sum (j : Fin n) : ∑ r : Fin n, X r j = (n - 1 : ℝ) * M + X (σ⁻¹ j) j := by
      have hsplit : ∑ r : Fin n, X r j =
          X (σ⁻¹ j) j + ∑ r ∈ Finset.univ.erase (σ⁻¹ j), X r j :=
        (Finset.add_sum_erase Finset.univ (fun r ↦ X r j) (Finset.mem_univ _)).symm
      rw [hsplit]
      have hrest : ∀ r ∈ Finset.univ.erase (σ⁻¹ j), X r j = M := by
        intro r hr
        by_contra hne
        have hfr : f r = j := (hf_uniq r j hne).symm
        have hreq : r = σ⁻¹ j := (Equiv.eq_symm_apply σ).mpr hfr
        exact (Finset.mem_erase.mp hr).1 hreq
      rw [Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      ring
    have hm_eq : ∀ j : Fin n, X (σ⁻¹ j) j = m₀ := fun j ↦ by
      have hdec : TauCeti.decSort (X.col j) = TauCeti.decSort (X.col j₀) := by
        simpa [colSum_singleton] using hcs {j} {j₀} rfl
      have hsum : ∑ r : Fin n, X r j = ∑ r : Fin n, X r j₀ := by
        calc ∑ r : Fin n, X r j
            = ∑ r : Fin n, TauCeti.decSort (X.col j) r := (TauCeti.sum_decSort _).symm
          _ = ∑ r : Fin n, TauCeti.decSort (X.col j₀) r := by rw [hdec]
          _ = ∑ r : Fin n, X r j₀ := TauCeti.sum_decSort _
      rw [hcol_sum j, hcol_sum j₀] at hsum
      linarith
    refine ⟨m₀ - M, M, σ, ?_⟩
    ext r j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      PEquiv.toMatrix_toPEquiv_apply]
    by_cases hij : σ r = j
    · have hr : r = σ⁻¹ j := (Equiv.eq_symm_apply σ).mpr hij
      subst hr
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, Pi.single_eq_same, mul_one,
        sub_add_cancel]
      exact hm_eq j
    · have hne : X r j = M := by
        by_contra hneM
        exact hij (hf_uniq r j hneM).symm
      simp [hne, hij]

private lemma second_max_count_ge {n : ℕ} (hn : 4 ≤ n)
    {Z : Matrix (Fin n) (Fin n) ℝ}
    (hcs : ∀ S T : Finset (Fin n), S.card = T.card →
      TauCeti.decSort (colSum Z S) = TauCeti.decSort (colSum Z T))
    {M : ℝ} (hdiag : ∀ r, Z r r = M) (hoff : ∀ r j, r ≠ j → Z r j < M) :
    let offPairs := (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))).filter
      fun p : Fin n × Fin n ↦ p.1 ≠ p.2
    let M₂ := offPairs.sup' ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [offPairs]⟩
      (fun p ↦ Z p.1 p.2)
    M₂ < M ∧ n - 1 ≤ 2 * #{r : Fin n | Z r ⟨0, by omega⟩ = M₂} := by
  intro offPairs M₂
  have hoff_ne : offPairs.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [offPairs]⟩
  obtain ⟨⟨r₀, j₀⟩, hr₀j₀, hM₂_eq⟩ := Finset.exists_mem_eq_sup' hoff_ne (fun p ↦ Z p.1 p.2)
  have hr₀_ne_j₀ : r₀ ≠ j₀ := (Finset.mem_filter.mp hr₀j₀).2
  have hM₂_lt : M₂ < M := by
    change offPairs.sup' _ (fun p : Fin n × Fin n ↦ Z p.1 p.2) < M
    rw [hM₂_eq]
    exact hoff r₀ j₀ hr₀_ne_j₀
  have hle_M₂ : ∀ r j, r ≠ j → Z r j ≤ M₂ := fun r j hne ↦
    Finset.le_sup' (b := (r, j)) (fun p : Fin n × Fin n ↦ Z p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ r, Finset.mem_univ j⟩, hne⟩)
  have hpair_iff (j k : Fin n) (hjk : j ≠ k) (r : Fin n) :
      colSum Z {j, k} r = M + M₂ ↔ (r = j ∧ Z j k = M₂) ∨ (r = k ∧ Z k j = M₂) := by
    simp only [colSum, Finset.sum_pair hjk]
    by_cases hrj : r = j
    · subst hrj
      simp only [hdiag, true_and, hjk, false_and, or_false]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    · by_cases hrk : r = k
      · subst hrk
        simp only [hdiag, hrj, false_and, true_and, false_or]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      · have h1 := hle_M₂ r j hrj
        have h2 := hle_M₂ r k hrk
        simp only [hrj, hrk, false_and, or_self, iff_false]
        linarith
  have hhit_base : 0 < #{r : Fin n | colSum Z {r₀, j₀} r = M + M₂} := by
    refine Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, ?_⟩⟩
    rw [hpair_iff r₀ j₀ hr₀_ne_j₀ r₀]
    simp only at hM₂_eq
    exact Or.inl ⟨rfl, hM₂_eq.symm⟩
  have hhit_all : ∀ j k : Fin n, j ≠ k → Z j k = M₂ ∨ Z k j = M₂ := fun j k hjk ↦ by
    have hcard : ({r₀, j₀} : Finset (Fin n)).card = ({j, k} : Finset (Fin n)).card := by
      rw [Finset.card_pair hr₀_ne_j₀, Finset.card_pair hjk]
    have hpos : 0 < #{r : Fin n | colSum Z {j, k} r = M + M₂} := by
      rw [← card_filter_eq_of_decSort_eq (hcs {r₀, j₀} {j, k} hcard) (M + M₂)]
      exact hhit_base
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hpos
    rcases (hpair_iff j k hjk r).mp (Finset.mem_filter.mp hr).2 with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr h
  let E : Finset (Fin n × Fin n) := offPairs.filter fun p ↦ Z p.1 p.2 = M₂
  have hsub2 : (Finset.univ : Finset (Fin n)).powersetCard 2 ⊆
      E.image fun p : Fin n × Fin n ↦ ({p.1, p.2} : Finset (Fin n)) := by
    intro S hS
    obtain ⟨j, k, hjk, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
    rcases hhit_all j k hjk with h | h
    · refine Finset.mem_image.mpr ⟨(j, k), Finset.mem_filter.mpr ⟨?_, h⟩, rfl⟩
      simp [offPairs, hjk]
    · refine Finset.mem_image.mpr ⟨(k, j), Finset.mem_filter.mpr ⟨?_, h⟩, Finset.pair_comm k j⟩
      simp [offPairs, hjk.symm]
  have hchoose_le : Nat.choose n 2 ≤ E.card := by
    calc Nat.choose n 2
        = ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by simp
      _ ≤ (E.image fun p : Fin n × Fin n ↦ ({p.1, p.2} : Finset (Fin n))).card :=
          Finset.card_le_card hsub2
      _ ≤ E.card := Finset.card_image_le
  have h2choose : n * (n - 1) ≤ 2 * E.card := by
    have hdiv : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · refine ⟨(2 * k + 1) * k, ?_⟩
        have : 2 * k + 1 - 1 = 2 * k := by omega
        rw [this]; ring
    have hch : 2 * Nat.choose n 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' hdiv]
    omega
  let t := #{r : Fin n | Z r ⟨0, by omega⟩ = M₂}
  have hE_eq : E.card = n * t := by
    have hpart : E = Finset.univ.biUnion fun j : Fin n ↦
        (Finset.univ.filter fun r : Fin n ↦ Z r j = M₂).image fun r ↦ (r, j) := by
      ext ⟨r, j⟩
      simp only [E, offPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hZ⟩
        exact ⟨j, r, hZ, rfl, rfl⟩
      · rintro ⟨j', r', hZ, rfl, rfl⟩
        refine ⟨fun h ↦ ?_, hZ⟩
        subst h
        rw [hdiag] at hZ
        exact hM₂_lt.ne hZ.symm
    rw [hpart, Finset.card_biUnion]
    · have hterm (j : Fin n) :
          ((Finset.univ.filter fun r : Fin n ↦ Z r j = M₂).image fun r ↦ (r, j)).card = t := by
        rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1]
        have hcol (k : Fin n) : colSum Z {k} = fun r ↦ Z r k := by ext r; simp [colSum]
        have hdec : TauCeti.decSort (fun r ↦ Z r j) =
            TauCeti.decSort (fun r ↦ Z r ⟨0, by omega⟩) := by
          simpa [hcol] using hcs {j} {⟨0, by omega⟩} rfl
        exact card_filter_eq_of_decSort_eq hdec M₂
      simp [hterm]
    · intro j _ k _ hjk
      refine Finset.disjoint_left.mpr fun ⟨r, j'⟩ h1 h2 ↦ ?_
      have h1' : j' = j := by
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp h1
        exact (Prod.mk.inj h).2.symm
      have h2' : j' = k := by
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
        exact (Prod.mk.inj h).2.symm
      exact hjk (h1'.symm.trans h2')
  rw [hE_eq] at h2choose
  exact ⟨hM₂_lt, Nat.le_of_mul_le_mul_left (by linarith) (by omega : 0 < n)⟩

private lemma no_unique_max_min_n_ge_four {n : ℕ} (hn : 4 ≤ n)
    {Y : Matrix (Fin n) (Fin n) ℝ}
    (hcsY : ∀ S T : Finset (Fin n), S.card = T.card →
      TauCeti.decSort (colSum Y S) = TauCeti.decSort (colSum Y T))
    {M m : ℝ} {τ : Equiv.Perm (Fin n)}
    (hY_diag : ∀ r, Y r r = M)
    (hY_off : ∀ r j, r ≠ j → Y r j < M)
    (hm_lt_M : m < M)
    (hm_eq_iff : ∀ r j, Y r j = m ↔ τ r = j)
    (hm_le_all : ∀ r j, m ≤ Y r j) : False := by
  have hτ_ne : ∀ r, τ r ≠ r := fun r heq ↦ by
    have h1 : Y r r = m := (hm_eq_iff r r).mpr heq
    have h2 : Y r r = M := hY_diag r
    linarith
  obtain ⟨hM₂_lt, ht_ge⟩ := second_max_count_ge hn hcsY hY_diag hY_off
  let Z := τ⁻¹.permMatrix ℝ * (-Y)
  have hcsZ : ∀ S T : Finset (Fin n), S.card = T.card →
      TauCeti.decSort (colSum Z S) = TauCeti.decSort (colSum Z T) :=
    fun S T hc ↦ decSort_colSum_perm_eq (fun U V h ↦ decSort_colSum_neg_eq hcsY h) τ⁻¹ hc
  have hZ_apply (r j : Fin n) : Z r j = -Y (τ⁻¹ r) j := by
    simp only [Z, permMatrix_mul_apply', Matrix.neg_apply]
  have hZ_diag : ∀ r, Z r r = -m := fun r ↦ by
    rw [hZ_apply, neg_inj]
    exact (hm_eq_iff (τ⁻¹ r) r).mpr (Equiv.apply_symm_apply τ r)
  have hZ_off : ∀ r j, r ≠ j → Z r j < -m := fun r j hne ↦ by
    rw [hZ_apply]
    have hgt : m < Y (τ⁻¹ r) j := lt_of_le_of_ne (hm_le_all (τ⁻¹ r) j) fun heq ↦ by
      have hτeq : τ (τ⁻¹ r) = j := (hm_eq_iff (τ⁻¹ r) j).mp heq.symm
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at hτeq
      exact hne hτeq
    linarith
  obtain ⟨hnegm₂_lt, ht'_ge⟩ := second_max_count_ge hn hcsZ hZ_diag hZ_off
  let offPairs := (Finset.univ ×ˢ (Finset.univ : Finset (Fin n))).filter
    fun p : Fin n × Fin n ↦ p.1 ≠ p.2
  have hoff_ne : offPairs.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [offPairs]⟩
  let M₂ := offPairs.sup' hoff_ne (fun p ↦ Y p.1 p.2)
  let negm₂ := offPairs.sup' hoff_ne (fun p ↦ Z p.1 p.2)
  let m₂ := -negm₂
  have hm₂_gt : m < m₂ := by linarith
  have havoid : ∃ r : Fin n, r ≠ ⟨0, by omega⟩ ∧ r ≠ τ⁻¹ ⟨0, by omega⟩ := by
    let S := ({⟨0, by omega⟩, τ⁻¹ ⟨0, by omega⟩} : Finset (Fin n))
    have hScard : S.card < (Finset.univ : Finset (Fin n)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_two).trans_lt (by omega)
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hScard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, S] at hr
    exact ⟨r, hr.1, hr.2⟩
  have hM₂_gt : m < M₂ := by
    obtain ⟨r, hr0, hrτ⟩ := havoid
    have hrgt : m < Y r ⟨0, by omega⟩ := lt_of_le_of_ne (hm_le_all r ⟨0, by omega⟩)
      fun heq ↦ hrτ ((Equiv.eq_symm_apply τ).mpr ((hm_eq_iff r ⟨0, by omega⟩).mp heq.symm))
    have hrle : Y r ⟨0, by omega⟩ ≤ M₂ :=
      Finset.le_sup' (b := (r, ⟨0, by omega⟩)) (fun p : Fin n × Fin n ↦ Y p.1 p.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ r, Finset.mem_univ _⟩, hr0⟩)
    linarith
  have hm₂_lt : m₂ < M := by
    obtain ⟨r, hr0, hrτ⟩ := havoid
    have hrlt : Y r ⟨0, by omega⟩ < M := hY_off r ⟨0, by omega⟩ hr0
    have hr_mem : (τ r, ⟨0, by omega⟩) ∈ offPairs := by
      simp only [offPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      intro heq
      exact hrτ (by rw [← heq]; simp)
    have hrge : Z (τ r) ⟨0, by omega⟩ ≤ negm₂ :=
      Finset.le_sup' (b := (τ r, ⟨0, by omega⟩)) (fun p : Fin n × Fin n ↦ Z p.1 p.2) hr_mem
    have hZval : Z (τ r) ⟨0, by omega⟩ = -Y r ⟨0, by omega⟩ := by
      rw [hZ_apply]; simp
    linarith
  have hm₂_le_M₂ : m₂ ≤ M₂ := by
    obtain ⟨⟨r, j⟩, hrj, hZeq⟩ := Finset.exists_mem_eq_sup' hoff_ne (fun p ↦ Z p.1 p.2)
    have hZval : Z r j = -Y (τ⁻¹ r) j := hZ_apply r j
    have hdiag_ne : τ⁻¹ r ≠ j := fun heq ↦ by
      have hMval : Z r j = -M := by rw [hZval, heq, hY_diag]
      linarith [show m₂ = -negm₂ from rfl]
    have hle : Y (τ⁻¹ r) j ≤ M₂ :=
      Finset.le_sup' (b := (τ⁻¹ r, j)) (fun p : Fin n × Fin n ↦ Y p.1 p.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          hdiag_ne⟩)
    linarith
  have hm₂_eq_M₂ : m₂ = M₂ := by
    by_contra hne
    have hm₂_lt_M₂ : m₂ < M₂ := lt_of_le_of_ne hm₂_le_M₂ hne
    let j₀ : Fin n := ⟨0, by omega⟩
    let A_M := Finset.univ.filter fun r : Fin n ↦ Y r j₀ = M
    let A_m := Finset.univ.filter fun r : Fin n ↦ Y r j₀ = m
    let A_M₂ := Finset.univ.filter fun r : Fin n ↦ Y r j₀ = M₂
    let A_m₂ := Finset.univ.filter fun r : Fin n ↦ Y r j₀ = m₂
    have hA_M : A_M = {j₀} := by
      ext r; simp only [A_M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ by by_contra hne'; exact (hY_off r j₀ hne').ne h,
        fun h ↦ h ▸ hY_diag j₀⟩
    have hA_m : A_m = {τ⁻¹ j₀} := by
      ext r
      simp only [A_m, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hm_eq_iff]
      exact (Equiv.eq_symm_apply τ).symm
    have hA_m₂_card : A_m₂.card = #{r : Fin n | Z r j₀ = negm₂} := by
      refine (Finset.card_equiv τ⁻¹ fun r ↦ ?_).symm
      simp only [A_m₂, Finset.mem_filter, Finset.mem_univ, true_and, hZ_apply]
      constructor <;> intro h <;> linarith [show m₂ = -negm₂ from rfl]
    have hdisj :
        Disjoint A_M A_m ∧ Disjoint A_M A_M₂ ∧ Disjoint A_M A_m₂ ∧
        Disjoint A_m A_M₂ ∧ Disjoint A_m A_m₂ ∧ Disjoint A_M₂ A_m₂ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        refine Finset.disjoint_left.mpr fun r h1 h2 ↦ ?_ <;>
        simp only [A_M, A_m, A_M₂, A_m₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 <;>
        linarith
    have hsum_card : A_M.card + A_m.card + A_M₂.card + A_m₂.card ≤ n := by
      have h12 : (A_M ∪ A_m).card = A_M.card + A_m.card := Finset.card_union_of_disjoint hdisj.1
      have h123 : ((A_M ∪ A_m) ∪ A_M₂).card = A_M.card + A_m.card + A_M₂.card := by
        rw [Finset.card_union_of_disjoint
            (Finset.disjoint_union_left.mpr ⟨hdisj.2.1, hdisj.2.2.2.1⟩), h12]
      have h1234 : (((A_M ∪ A_m) ∪ A_M₂) ∪ A_m₂).card =
          A_M.card + A_m.card + A_M₂.card + A_m₂.card := by
        rw [Finset.card_union_of_disjoint, h123]
        exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨hdisj.2.2.1, hdisj.2.2.2.2.1⟩, hdisj.2.2.2.2.2⟩
      rw [← h1234]
      simpa using Finset.card_le_univ (((A_M ∪ A_m) ∪ A_M₂) ∪ A_m₂)
    have hAM1 : A_M.card = 1 := by rw [hA_M, Finset.card_singleton]
    have hAm1 : A_m.card = 1 := by rw [hA_m, Finset.card_singleton]
    have hAM₂_ge : n - 1 ≤ 2 * A_M₂.card := ht_ge
    have hAm₂_ge : n - 1 ≤ 2 * A_m₂.card := by rw [hA_m₂_card]; exact ht'_ge
    omega
  have hc_eq : ∀ r j, r ≠ j → τ r ≠ j → Y r j = M₂ := fun r j hne hτne ↦ by
    have hle : Y r j ≤ M₂ :=
      Finset.le_sup' (b := (r, j)) (fun p : Fin n × Fin n ↦ Y p.1 p.2)
        (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ r, Finset.mem_univ j⟩, hne⟩)
    have hZ_mem : (τ r, j) ∈ offPairs := by
      simp only [offPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact hτne
    have hZle : Z (τ r) j ≤ negm₂ :=
      Finset.le_sup' (b := (τ r, j)) (fun p ↦ Z p.1 p.2) hZ_mem
    have hZval : Z (τ r) j = -Y r j := by rw [hZ_apply]; simp
    linarith [show m₂ = -negm₂ from rfl]
  let j₀ : Fin n := ⟨0, by omega⟩
  let k₀ := τ j₀
  have hk₀_ne : j₀ ≠ k₀ := (hτ_ne j₀).symm
  have hS_avoid : ∃ b : Fin n, b ∉ ({j₀, k₀, τ⁻¹ j₀} : Finset (Fin n)) := by
    have hcard : ({j₀, k₀, τ⁻¹ j₀} : Finset (Fin n)).card <
        (Finset.univ : Finset (Fin n)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      exact (Finset.card_le_three (a := j₀) (b := k₀) (c := τ⁻¹ j₀)).trans_lt (by omega)
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨b, hb⟩
  obtain ⟨b, hb⟩ := hS_avoid
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  obtain ⟨hb_j0, hb_k0, hb_τ⟩ := hb
  have hc_j0k0 : #{r : Fin n | colSum Y {j₀, k₀} r = M + M₂} ≤ 1 := by
    have hsub : (Finset.univ.filter fun r : Fin n ↦ colSum Y {j₀, k₀} r = M + M₂) ⊆ {k₀} := by
      intro r hr
      have hrsum := (Finset.mem_filter.mp hr).2
      simp only [colSum, Finset.sum_pair hk₀_ne] at hrsum
      rw [Finset.mem_singleton]
      by_contra hrk₀
      by_cases hrj₀ : r = j₀
      · subst hrj₀
        rw [hY_diag j₀, (hm_eq_iff j₀ (τ j₀)).mpr rfl] at hrsum
        linarith
      · have h1 := Finset.le_sup' (b := (r, j₀)) (fun p : Fin n × Fin n ↦ Y p.1 p.2)
          (show (r, j₀) ∈ offPairs by simp [offPairs, hrj₀])
        have h2 := Finset.le_sup' (b := (r, k₀)) (fun p : Fin n × Fin n ↦ Y p.1 p.2)
          (show (r, k₀) ∈ offPairs by simp [offPairs, hrk₀])
        linarith
    exact (Finset.card_le_card hsub).trans (by simp)
  have hc_j0b : 2 ≤ #{r : Fin n | colSum Y {j₀, b} r = M + M₂} := by
    have h0mem : j₀ ∈ Finset.univ.filter fun r : Fin n ↦ colSum Y {j₀, b} r = M + M₂ := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, colSum,
        Finset.sum_pair (Ne.symm hb_j0)]
      rw [hY_diag j₀, hc_eq j₀ b (Ne.symm hb_j0) (Ne.symm hb_k0)]
    have hbmem : b ∈ Finset.univ.filter fun r : Fin n ↦ colSum Y {j₀, b} r = M + M₂ := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, colSum,
        Finset.sum_pair (Ne.symm hb_j0)]
      have hτb : τ b ≠ j₀ := fun h ↦ hb_τ ((Equiv.eq_symm_apply τ).mpr h)
      rw [hc_eq b j₀ hb_j0 hτb, hY_diag b, add_comm]
    have hsub : {j₀, b} ⊆ Finset.univ.filter fun r : Fin n ↦ colSum Y {j₀, b} r = M + M₂ := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    calc 2 = ({j₀, b} : Finset (Fin n)).card := (Finset.card_pair (Ne.symm hb_j0)).symm
      _ ≤ #{r : Fin n | colSum Y {j₀, b} r = M + M₂} := Finset.card_le_card hsub
  have hcard_eq : ({j₀, k₀} : Finset (Fin n)).card = ({j₀, b} : Finset (Fin n)).card := by
    rw [Finset.card_pair hk₀_ne, Finset.card_pair (Ne.symm hb_j0)]
  have hcnt_eq := card_filter_eq_of_decSort_eq (hcsY {j₀, k₀} {j₀, b} hcard_eq) (M + M₂)
  omega

private lemma isAndoForm_of_zeroOne_ge_four {n : ℕ} (hn : 4 ≤ n)
    {φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
    (hφ : φ.PreservesMajorizationOn (TauCeti.zeroOneVecSet n)) : IsAndoForm φ := by
  let X := φ.toMatrix'
  let N : Finset (Fin n) := Finset.univ.filter fun r ↦ ¬ ∀ j k, X r j = X r k
  by_cases hN : N.Nonempty
  · have hcsX : ∀ S T : Finset (Fin n), S.card = T.card →
        TauCeti.decSort (colSum X S) = TauCeti.decSort (colSum X T) :=
      fun S T hc ↦ decSort_colSum_eq_of_zeroOne hφ hc
    obtain ⟨hN_univ, hmaxX⟩ := max_entry_structure_n_ge_four hn hcsX hN
    rcases hmaxX with ⟨α, β, σ, hXeq⟩ | ⟨M, σ, hleM, hM_iff⟩
    · exact isAndoForm_of_eq_smul_perm_add_const hXeq
    · refine isAndoForm_of_perm_comp (σ := σ⁻¹) ?_
      set ψ := (Matrix.toLin' (σ⁻¹.permMatrix ℝ)).comp φ
      have hψ_zo : ψ.PreservesMajorizationOn (TauCeti.zeroOneVecSet n) :=
        preservesMajorizationOn_zeroOne_perm_comp hφ σ⁻¹
      set Y := ψ.toMatrix'
      have hY_eq : Y = σ⁻¹.permMatrix ℝ * X := by
        ext r j
        simp [Y, ψ, X, LinearMap.toMatrix'_comp]
      have hcsY : ∀ S T : Finset (Fin n), S.card = T.card →
          TauCeti.decSort (colSum Y S) = TauCeti.decSort (colSum Y T) :=
        fun S T hc ↦ decSort_colSum_eq_of_zeroOne hψ_zo hc
      have hY_nonconst :
          (Finset.univ.filter fun r : Fin n ↦ ¬ ∀ j k, (-Y) r j = (-Y) r k).Nonempty := by
        have h0N : (⟨0, by omega⟩ : Fin n) ∈ N := by
          change (⟨0, by omega⟩ : Fin n) ∈ Finset.univ.filter fun r ↦ ¬ ∀ j k, X r j = X r k
          rw [hN_univ]; exact Finset.mem_univ _
        refine ⟨σ ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hall ↦ ?_⟩⟩
        have hconst : ∀ j k : Fin n, X ⟨0, by omega⟩ j = X ⟨0, by omega⟩ k := fun j k ↦ by
          have := hall j k
          simp only [Matrix.neg_apply, neg_inj, hY_eq, permMatrix_mul_apply'] at this
          simpa using this
        exact (Finset.mem_filter.mp h0N).2 hconst
      obtain ⟨_, hmaxNeg⟩ := max_entry_structure_n_ge_four hn
        (fun S T hc ↦ decSort_colSum_neg_eq hcsY hc) hY_nonconst
      rcases hmaxNeg with ⟨α, β, τ, hnegY⟩ | ⟨negm, τ, hleNeg, hm_iff⟩
      · refine isAndoForm_of_neg
          (isAndoForm_of_eq_smul_perm_add_const (α := α) (β := β) (σ := τ) ?_)
        rw [map_neg _ ψ]
        exact hnegY
      · exfalso
        have hY_diag : ∀ r, Y r r = M := fun r ↦ by
          rw [hY_eq, permMatrix_mul_apply']
          exact (hM_iff (σ⁻¹ r) r).mpr (by simp)
        have hY_off : ∀ r j, r ≠ j → Y r j < M := fun r j hne ↦ by
          rw [hY_eq, permMatrix_mul_apply']
          refine lt_of_le_of_ne (hleM (σ⁻¹ r) j) fun heq ↦ ?_
          have hσeq : σ (σ⁻¹ r) = j := (hM_iff (σ⁻¹ r) j).mp heq
          rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at hσeq
          exact hne hσeq
        let m := -negm
        have hm_lt_M : m < M := by
          have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
          have hm_le : m ≤ Y ⟨0, by omega⟩ ⟨1, by omega⟩ := by
            have hneg := hleNeg ⟨0, by omega⟩ ⟨1, by omega⟩
            simp only [Matrix.neg_apply] at hneg
            linarith [show m = -negm from rfl]
          exact hm_le.trans_lt (hY_off ⟨0, by omega⟩ ⟨1, by omega⟩ hne01)
        have hm_eq_iff : ∀ r j, Y r j = m ↔ τ r = j := fun r j ↦ by
          have h := hm_iff r j
          simp only [Matrix.neg_apply] at h
          rw [← neg_inj]
          simpa [m] using h
        have hm_le_all : ∀ r j, m ≤ Y r j := fun r j ↦ by
          have hneg := hleNeg r j
          simp only [Matrix.neg_apply] at hneg
          linarith [show m = -negm from rfl]
        exact no_unique_max_min_n_ge_four hn hcsY hY_diag hY_off hm_lt_M hm_eq_iff hm_le_all
  · have hall : ∀ r j k : Fin n, X r j = X r k := by
      intro r
      by_contra hne
      exact hN ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩⟩
    exact isAndoForm_of_all_cols_eq fun j k ↦ by ext r; exact hall r j k

/-- **Guterman–Shteyner `(0, 1)`-vector theorem (`n ≠ 3`)**: for `n ≠ 3`, a linear operator
`φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)` preserves vector majorization iff it preserves majorization
on the `(0, 1)`-vectors `TauCeti.zeroOneVecSet n`. -/
theorem preservesMajorization_iff_preservesMajorizationOn_zeroOneVecSet {n : ℕ} (hn : n ≠ 3)
    (φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    φ.PreservesMajorization ↔ φ.PreservesMajorizationOn (TauCeti.zeroOneVecSet n) := by
  refine ⟨fun h ↦ h.preservesMajorizationOn, fun h ↦ ?_⟩
  refine preservesMajorization_of_ando ?_
  rcases Nat.lt_trichotomy n 3 with hlt3 | rfl | hgt3
  · exact ando_of_preservesMajorizationOn_zeroOneVecSet_lt_three hlt3 h
  · exact absurd rfl hn
  · exact isAndoForm_of_zeroOne_ge_four hgt3 h

/-- **Ando's theorem**: a linear operator `φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)` preserves vector
majorization iff either `φ x = (∑ i, x i) • s` for some `s : Fin n → ℝ`, or
`φ x = α • (σ.permMatrix ℝ *ᵥ x) + (β * ∑ i, x i) • 1` for some `α, β : ℝ` and
`σ : Equiv.Perm (Fin n)`. -/
theorem preservesMajorization_iff_ando {n : ℕ}
    (φ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    φ.PreservesMajorization ↔
      (∃ s : Fin n → ℝ, ∀ x, φ x = (∑ i, x i) • s) ∨
      (∃ α β : ℝ, ∃ σ : Equiv.Perm (Fin n),
        ∀ x, φ x = α • (σ.permMatrix ℝ *ᵥ x) + (β * ∑ i, x i) • (fun _ ↦ 1)) := by
  refine ⟨fun h ↦ ?_, preservesMajorization_of_ando⟩
  by_cases hn : n = 3
  · subst hn
    have hbal : TauCeti.MajorizedBy (φ ![2, 1, 0]) (φ ![2, 0, 1]) := by
      refine preservesMajorization_def.mp h _ _ ?_
      have heq : (![2, 1, 0] : Fin 3 → ℝ) ∘ Equiv.swap (1 : Fin 3) 2 = ![2, 0, 1] := by
        ext i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
      rw [← heq]
      exact (TauCeti.MajorizedBy.refl _).comp_perm_right (Equiv.swap 1 2)
    exact ando_of_preservesMajorizationOn_zeroOneVecSet_fin3 φ (α := 2)
      (by norm_num) (by norm_num) h.preservesMajorizationOn hbal
  · rcases Nat.lt_trichotomy n 3 with hlt3 | rfl | hgt3
    · exact ando_of_preservesMajorizationOn_zeroOneVecSet_lt_three hlt3 h.preservesMajorizationOn
    · exact absurd rfl hn
    · exact isAndoForm_of_zeroOne_ge_four hgt3 h.preservesMajorizationOn

/-- Matrix version of Ando's theorem via `Matrix.toLin'`. -/
theorem preservesMajorization_toLin'_iff_ando {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.toLin' M).PreservesMajorization ↔
      (∃ s : Fin n → ℝ, M = Matrix.of fun i _ ↦ s i) ∨
      (∃ α β : ℝ, ∃ σ : Equiv.Perm (Fin n),
        M = α • σ.permMatrix ℝ + Matrix.of fun _ _ ↦ β) := by
  rw [preservesMajorization_iff_ando]
  constructor
  · rintro (⟨s, hs⟩ | ⟨α, β, σ, hσ⟩)
    · left
      refine ⟨s, ?_⟩
      ext i j
      have hj := congr_fun (hs (Pi.single j 1)) i
      simpa using hj
    · right
      refine ⟨α, β, σ, ?_⟩
      ext i j
      have hj := congr_fun (hσ (Pi.single j 1)) i
      simpa [Matrix.permMatrix_mulVec] using hj
  · rintro (⟨s, rfl⟩ | ⟨α, β, σ, rfl⟩)
    · left
      refine ⟨s, fun x ↦ ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, mul_comm]
    · right
      refine ⟨α, β, σ, fun x ↦ ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

end HigherDimAndo

/-! ### 2. Additional vector preserver witnesses -/

section AndoWitnesses

/-- Positive Ando witness on `Fin 2 → ℝ`: a Type 1 constant-column map preserves majorization
without being of Type 2. -/
theorem exists_preservesMajorization_type1_not_type2_fin2 :
    ∃ φ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), φ.PreservesMajorization ∧
      ¬ (∃ α β : ℝ, ∃ σ : Equiv.Perm (Fin 2),
          ∀ x, φ x = α • (σ.permMatrix ℝ *ᵥ x) + (β * ∑ i, x i) • (fun _ ↦ 1)) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ (i.val + 1 : ℝ)
  refine ⟨Matrix.toLin' M, ?_, ?_⟩
  · refine (preservesMajorization_toLin'_iff_ando M).mpr (Or.inl ⟨![1, 2], ?_⟩)
    ext i j; fin_cases i <;> simp [M]; norm_num
  · rintro ⟨α, β, σ, hσ⟩
    have h0 := hσ ![1, 0]
    have h1 := hσ ![0, 1]
    have hL0 : Matrix.toLin' M ![1, 0] = ![1, 2] := by
      ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct]; norm_num
    have hL1 : Matrix.toLin' M ![0, 1] = ![1, 2] := by
      ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct]; norm_num
    rw [hL0] at h0; rw [hL1] at h1
    have hdiff := congr_fun h0 (σ⁻¹ 0)
    have hdiff' := congr_fun h1 (σ⁻¹ 0)
    have h0_eq : (![1, 2] : Fin 2 → ℝ) (σ⁻¹ 0) = α + β := by
      simpa [Matrix.permMatrix_mulVec, Fin.sum_univ_two] using hdiff
    have h1_eq : (![1, 2] : Fin 2 → ℝ) (σ⁻¹ 0) = β := by
      have hne : σ (σ⁻¹ 0) ≠ 1 := by simp
      have hpi : (![0, 1] : Fin 2 → ℝ) (σ (σ⁻¹ 0)) = 0 := by simp
      simpa [Matrix.permMatrix_mulVec, Fin.sum_univ_two, hpi] using hdiff'
    have hα : α = 0 := by linarith
    have heq0 := congr_fun h0 0
    have heq1 := congr_fun h0 1
    simp only [hα, zero_smul, zero_add, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero, Pi.smul_apply, smul_eq_mul, mul_one] at heq0 heq1
    linarith

/-- Positive Ando witness on `Fin 2 → ℝ`: the identity map is a Type 2 preserver that is not of
Type 1. -/
theorem exists_preservesMajorization_type2_not_type1_fin2 :
    ∃ φ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), φ.PreservesMajorization ∧
      ¬ (∃ s : Fin 2 → ℝ, ∀ x, φ x = (∑ i, x i) • s) := by
  refine ⟨LinearMap.id, preservesMajorization_id, ?_⟩
  rintro ⟨s, hs⟩
  have h := congr_fun (hs ![1, -1]) 0
  simp [Fin.sum_univ_two] at h

/-- Negative witness on `Fin 2 → ℝ`: coordinate projection onto the first entry fails
`LinearMap.PreservesMajorization`. -/
theorem exists_not_preservesMajorization_fin2 :
    ∃ φ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), ¬ φ.PreservesMajorization := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  refine ⟨Matrix.toLin' M, fun h ↦ ?_⟩
  have hmaj : TauCeti.MajorizedBy (![1, 0] : Fin 2 → ℝ) ![0, 1] := by
    have heq : (![1, 0] : Fin 2 → ℝ) ∘ Equiv.swap (0 : Fin 2) 1 = ![0, 1] := by
      ext i; fin_cases i <;> simp
    rw [← heq]
    exact (TauCeti.MajorizedBy.refl _).comp_perm_right (Equiv.swap 0 1)
  have himg := (preservesMajorization_def.mp h _ _ hmaj).sum_eq
  have hL10 : Matrix.toLin' M ![1, 0] = ![1, 0] := by
    ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct]
  have hL01 : Matrix.toLin' M ![0, 1] = ![0, 0] := by
    ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct]
  rw [hL10, hL01] at himg
  simp [Fin.sum_univ_two] at himg

end AndoWitnesses

end LinearMap
