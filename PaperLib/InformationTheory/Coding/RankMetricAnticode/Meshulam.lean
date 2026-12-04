module

public import PaperLib.InformationTheory.Coding.RankMetricAnticode.Basic

import TauCeti.Combinatorics.Graph.Matching.Capacitated

/-!
# Meshulam's Theorem on Spaces of Matrices of Bounded Rank

This module proves Meshulam's 1985 upper bound and equality characterization for linear subspaces
of $M_{m \times n}(F)$ of bounded matrix rank over an **arbitrary** field $F$ (including fields of
characteristic $2$ such as $\mathbb{F}_2$):

1. **Upper bound (`RankMetric.finrank_le_max_mul_maxRank`)**: every $F$-linear subspace
   $A \le M_{m \times n}(F)$ satisfies $\dim_F A \le \max(m, n) \cdot \mathrm{maxRank}(A)$.
   The proof orders coordinates in row-major lexicographic order (`finProdFinEquiv`), extracts a
   pivot set $S$ of cardinality $\dim_F A$, rules out $(u + 1)$-matchings in $S$ via an
   alternating subset minor sum valid in every characteristic, and applies Kőnig's vertex-cover
   duality (`Graph.IsBipartition.exists_isCapacitatedMatching_isVertexCover_sum_eq`).
2. **Equality classification (`RankMetric.finrank_eq_mul_maxRank_iff`)**: when $m \le n$, equality
   $\dim_F A = n \cdot \mathrm{maxRank}(A)$ holds if and only if $A$ is a column-space anticode
   `colSpaceSubmodule U` of column dimension $\mathrm{maxRank}(A)$, or $m = n$ and $A$ is a
   row-space anticode `rowSpaceSubmodule V` of row dimension $\mathrm{maxRank}(A)$.

## Main declarations

* `RankMetric.finrank_le_max_mul_maxRank`: Meshulam's bound
  $\dim_F A \le \max(m, n)\,\mathrm{maxRank}(A)$.
* `RankMetric.finrank_eq_mul_maxRank_iff`: classification of spaces attaining equality when
  $m \le n$.
-/

@[expose] public section

open scoped Matrix

namespace RankMetric

section Meshulam

variable {F : Type*} [Field F] {m n : ℕ}

private lemma sum_powerset_neg_one_pow (K : Finset ℕ) :
    ∑ R ∈ K.powerset, (-1 : F) ^ (K.card - R.card) = if K = ∅ then 1 else 0 := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert a K ha _ =>
    have hne : insert a K ≠ ∅ := Finset.insert_ne_empty a K
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), Finset.powerset_insert, Finset.sum_union]
    · have himg : (∑ R ∈ K.powerset.image (insert a),
          (-1 : F) ^ ((insert a K).card - R.card)) =
          ∑ R ∈ K.powerset, (-1 : F) ^ (K.card - R.card) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun R hR ↦ ?_
          have haR : a ∉ R := fun h ↦ ha (Finset.mem_powerset.mp hR h)
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haR,
            Nat.succ_sub_succ_eq_sub]
        · intro R₁ hR₁ R₂ hR₂ heq
          have ha1 : a ∉ R₁ := fun h ↦ ha (Finset.mem_powerset.mp hR₁ h)
          have ha2 : a ∉ R₂ := fun h ↦ ha (Finset.mem_powerset.mp hR₂ h)
          have h1 := congrArg (Finset.erase · a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h1
      have hnon : (∑ R ∈ K.powerset, (-1 : F) ^ ((insert a K).card - R.card)) =
          -∑ R ∈ K.powerset, (-1 : F) ^ (K.card - R.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun R hR ↦ ?_
        have hle : R.card ≤ K.card := Finset.card_le_card (Finset.mem_powerset.mp hR)
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hle, pow_succ', neg_one_mul]
      rw [hnon, himg, neg_add_cancel]
    · rw [Finset.disjoint_left]
      intro R hR1 hR2
      obtain ⟨R', -, rfl⟩ := Finset.mem_image.mp hR2
      exact ha (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self a R'))

private lemma alternating_minor_sum_eq_zero {u : ℕ}
    (B : Fin (u + 1) → Matrix (Fin (u + 1)) (Fin (u + 1)) F)
    (hdet : ∀ T : Finset (Fin (u + 1)), (∑ r ∈ T, B r).det = 0) :
    (∑ T : Finset (Fin (u + 1)), (-1 : F) ^ (u + 1 - T.card) * (∑ r ∈ T, B r).det) = 0 :=
  Finset.sum_eq_zero fun T _ ↦ by rw [hdet T, mul_zero]

private lemma prod_sub_entry_eq_zero_of_pivot {u : ℕ}
    (M : Fin (u + 1) → Matrix (Fin m) (Fin n) F)
    (i : Fin (u + 1) → Fin m) (j : Fin (u + 1) → Fin n)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hpivot : ∀ r : Fin (u + 1), M r (i r) (j r) = 1 ∧
      ∀ p q, finProdFinEquiv (p, q) < finProdFinEquiv (i r, j r) → M r p q = 0)
    (f : Fin (u + 1) → Fin (u + 1)) (hf : Function.Bijective f)
    (τ : Equiv.Perm (Fin (u + 1))) (hne : f ≠ id ∨ τ ≠ 1) :
    (∏ s : Fin (u + 1), M (f s) (i s) (j (τ s))) = 0 := by
  by_contra hprod
  have hnz : ∀ s : Fin (u + 1), M (f s) (i s) (j (τ s)) ≠ 0 :=
    fun s hs ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ s) hs)
  have hlex : ∀ s : Fin (u + 1),
      finProdFinEquiv (i (f s), j (f s)) ≤ finProdFinEquiv (i s, j (τ s)) := fun s ↦ by
    by_contra! hlt
    exact hnz s ((hpivot (f s)).2 (i s) (j (τ s)) hlt)
  have hrow_le : ∀ s : Fin (u + 1), (i (f s)).1 ≤ (i s).1 := fun s ↦ by
    have hle : (j (f s)).1 + n * (i (f s)).1 ≤ (j (τ s)).1 + n * (i s).1 := hlex s
    by_contra! hgt
    have hj1 : (j (τ s)).1 < n := (j (τ s)).isLt
    have hmul : n * (i s).1 + n ≤ n * (i (f s)).1 := by
      calc n * (i s).1 + n = n * ((i s).1 + 1) := by ring
        _ ≤ n * (i (f s)).1 := Nat.mul_le_mul_left n hgt
    omega
  have hrow_sum : ∑ s : Fin (u + 1), (i (f s)).1 = ∑ s : Fin (u + 1), (i s).1 :=
    Fintype.sum_bijective f hf _ _ fun _ ↦ rfl
  have hrow_eq : ∀ s : Fin (u + 1), i (f s) = i s := fun s ↦ Fin.ext <|
    (Finset.sum_eq_sum_iff_of_le (fun t _ ↦ hrow_le t)).mp hrow_sum s (Finset.mem_univ s)
  have hf_id : f = id := funext fun s ↦ hi (hrow_eq s)
  have hcol_le : ∀ s : Fin (u + 1), (j s).1 ≤ (j (τ s)).1 := fun s ↦ by
    have hle : (j (f s)).1 + n * (i (f s)).1 ≤ (j (τ s)).1 + n * (i s).1 := hlex s
    rw [hf_id, id_eq] at hle; omega
  have hcol_sum : ∑ s : Fin (u + 1), (j s).1 = ∑ s : Fin (u + 1), (j (τ s)).1 :=
    (Fintype.sum_bijective τ τ.bijective _ _ fun _ ↦ rfl).symm
  have hcol_eq : ∀ s : Fin (u + 1), j (τ s) = j s := fun s ↦ Fin.ext
    ((Finset.sum_eq_sum_iff_of_le (fun t _ ↦ hcol_le t)).mp hcol_sum s (Finset.mem_univ s)).symm
  have hτ_one : τ = 1 := Equiv.ext fun s ↦ hj (hcol_eq s)
  rcases hne with hf_ne | hτ_ne
  · exact hf_ne hf_id
  · exact hτ_ne hτ_one

private lemma no_pivot_matching {u : ℕ}
    (M : Fin (u + 1) → Matrix (Fin m) (Fin n) F)
    (i : Fin (u + 1) → Fin m) (j : Fin (u + 1) → Fin n)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hpivot : ∀ r : Fin (u + 1), M r (i r) (j r) = 1 ∧
      ∀ p q, finProdFinEquiv (p, q) < finProdFinEquiv (i r, j r) → M r p q = 0)
    (hdet : ∀ T : Finset (Fin (u + 1)), (∑ r ∈ T, (M r).submatrix i j).det = 0) : False := by
  classical
  let B : Fin (u + 1) → Matrix (Fin (u + 1)) (Fin (u + 1)) F := fun r ↦ (M r).submatrix i j
  have hzero := alternating_minor_sum_eq_zero B hdet
  have hexp : ∀ T : Finset (Fin (u + 1)),
      (∑ r ∈ T, B r).det = ∑ τ : Equiv.Perm (Fin (u + 1)),
        (Equiv.Perm.sign τ : F) * ∑ f : Fin (u + 1) → Fin (u + 1),
          if ∀ s, f s ∈ T then ∏ s, B (f s) s (τ s) else 0 := fun T ↦ by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    congr 1
    have hprod : (∏ s : Fin (u + 1), (∑ r ∈ T, B r)ᵀ (τ s) s) =
        ∏ s : Fin (u + 1), ∑ r : Fin (u + 1), (if r ∈ T then B r s (τ s) else 0) :=
      Finset.prod_congr rfl fun s _ ↦ by
        simp only [Matrix.transpose_apply, Matrix.sum_apply, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hprod, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases hf : ∀ s, f s ∈ T
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hf).elim]
      exact Finset.prod_congr rfl fun s _ ↦ ite_eq_left_iff.mpr fun h ↦ (h (hf s)).elim
    · rw [ite_eq_right_iff.mpr fun h ↦ (hf h).elim]
      push Not at hf
      obtain ⟨s, hs⟩ := hf
      exact Finset.prod_eq_zero (Finset.mem_univ s)
        (ite_eq_right_iff.mpr fun hmem ↦ (hs hmem).elim)
  simp_rw [hexp] at hzero
  have hswap1 : (∑ T : Finset (Fin (u + 1)), (-1 : F) ^ (u + 1 - T.card) *
      ∑ τ : Equiv.Perm (Fin (u + 1)), (Equiv.Perm.sign τ : F) *
        ∑ f : Fin (u + 1) → Fin (u + 1),
          if ∀ s, f s ∈ T then ∏ s, B (f s) s (τ s) else 0) =
      ∑ τ : Equiv.Perm (Fin (u + 1)), (Equiv.Perm.sign τ : F) *
        ∑ f : Fin (u + 1) → Fin (u + 1),
          (∏ s, B (f s) s (τ s)) *
            ∑ T : Finset (Fin (u + 1)) with (∀ s, f s ∈ T), (-1 : F) ^ (u + 1 - T.card) := by
    calc (∑ T : Finset (Fin (u + 1)), (-1 : F) ^ (u + 1 - T.card) *
          ∑ τ : Equiv.Perm (Fin (u + 1)), (Equiv.Perm.sign τ : F) *
            ∑ f : Fin (u + 1) → Fin (u + 1),
              if ∀ s, f s ∈ T then ∏ s, B (f s) s (τ s) else 0)
        = ∑ T : Finset (Fin (u + 1)), ∑ τ : Equiv.Perm (Fin (u + 1)),
            (Equiv.Perm.sign τ : F) * ∑ f : Fin (u + 1) → Fin (u + 1),
              if ∀ s, f s ∈ T then (-1 : F) ^ (u + 1 - T.card) * ∏ s, B (f s) s (τ s) else 0 := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [mul_left_comm, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun f _ ↦ ?_; split_ifs <;> simp
      _ = ∑ τ : Equiv.Perm (Fin (u + 1)), ∑ T : Finset (Fin (u + 1)),
            (Equiv.Perm.sign τ : F) * ∑ f : Fin (u + 1) → Fin (u + 1),
              if ∀ s, f s ∈ T then (-1 : F) ^ (u + 1 - T.card) * ∏ s, B (f s) s (τ s) else 0 :=
          Finset.sum_comm
      _ = ∑ τ : Equiv.Perm (Fin (u + 1)), (Equiv.Perm.sign τ : F) *
            ∑ f : Fin (u + 1) → Fin (u + 1),
              ∑ T : Finset (Fin (u + 1)),
                if ∀ s, f s ∈ T then (-1 : F) ^ (u + 1 - T.card) * ∏ s, B (f s) s (τ s) else 0 := by
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun τ _ ↦ congrArg _ (Finset.sum_congr rfl fun f _ ↦ ?_)
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun T _ ↦ ?_; split_ifs <;> simp [mul_comm]
  rw [hswap1] at hzero
  have hTsum : ∀ f : Fin (u + 1) → Fin (u + 1),
      (∑ T : Finset (Fin (u + 1)) with (∀ s, f s ∈ T), (-1 : F) ^ (u + 1 - T.card)) =
        if Function.Bijective f then 1 else 0 := fun f ↦ by
    let I := Finset.univ.image f
    let K : Finset ℕ := (Finset.univ \ I).image Fin.val
    let φ : Finset (Fin (u + 1)) → Finset ℕ := fun T ↦ (T \ I).image Fin.val
    have hbij : (∑ T : Finset (Fin (u + 1)) with (∀ s, f s ∈ T), (-1 : F) ^ (u + 1 - T.card)) =
        ∑ R ∈ K.powerset, (-1 : F) ^ (K.card - R.card) := by
      refine Finset.sum_bij (fun T _ ↦ φ T) ?_ ?_ ?_ ?_
      · intro T _
        rw [Finset.mem_powerset]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ y, (Finset.mem_sdiff.mp hy).2⟩)
      · intro T₁ hT₁ T₂ hT₂ heq
        have hIT₁ : I ⊆ T₁ :=
          Finset.image_subset_iff.mpr fun s _ ↦ (Finset.mem_filter.mp hT₁).2 s
        have hIT₂ : I ⊆ T₂ :=
          Finset.image_subset_iff.mpr fun s _ ↦ (Finset.mem_filter.mp hT₂).2 s
        have hdiff : T₁ \ I = T₂ \ I := Finset.image_injective Fin.val_injective heq
        rw [← Finset.sdiff_union_of_subset hIT₁, ← Finset.sdiff_union_of_subset hIT₂, hdiff]
      · intro R hR
        let T := I ∪ (Finset.univ \ I).filter fun y ↦ y.1 ∈ R
        refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s ↦
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))⟩, ?_⟩
        ext x
        simp only [φ, T, Finset.mem_image, Finset.mem_sdiff, Finset.mem_union,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
          rcases hy1 with hyI | ⟨-, hyR⟩
          · exact (hy2 hyI).elim
          · exact hyR
        · intro hxR
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hR hxR)
          exact ⟨y, ⟨Or.inr ⟨(Finset.mem_sdiff.mp hy).2, hxR⟩, (Finset.mem_sdiff.mp hy).2⟩, rfl⟩
      · intro T hT
        have hIT : I ⊆ T :=
          Finset.image_subset_iff.mpr fun s _ ↦ (Finset.mem_filter.mp hT).2 s
        have hcardK : K.card = u + 1 - I.card := by
          rw [Finset.card_image_of_injective _ Fin.val_injective,
            Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
        have hcardR : (φ T).card = T.card - I.card := by
          rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_sdiff_of_subset hIT]
        have hleI : I.card ≤ T.card := Finset.card_le_card hIT
        have hleT : T.card ≤ u + 1 := (Finset.card_le_univ T).trans_eq (Fintype.card_fin _)
        rw [hcardK, hcardR, show (u + 1 - I.card) - (T.card - I.card) = u + 1 - T.card by omega]
    rw [hbij, sum_powerset_neg_one_pow]
    have hK_iff : K = ∅ ↔ Function.Bijective f := by
      rw [← Finite.surjective_iff_bijective]
      constructor
      · intro hK y; by_contra hy
        have hmemK : y.1 ∈ K := Finset.mem_image_of_mem _
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simpa [I] using hy⟩)
        rw [hK] at hmemK; exact Finset.notMem_empty _ hmemK
      · intro hsurj; rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨s, hs⟩ := hsurj y
        exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩)
    by_cases h1 : K = ∅
    · have h2 := hK_iff.mp h1; simp only [h1, h2, ↓reduceIte]
    · have h2 : ¬ Function.Bijective f := fun h ↦ h1 (hK_iff.mpr h)
      simp only [h1, h2, ↓reduceIte]
  simp_rw [hTsum] at hzero
  have hsingle : (∑ τ : Equiv.Perm (Fin (u + 1)), (Equiv.Perm.sign τ : F) *
      ∑ f : Fin (u + 1) → Fin (u + 1),
        (∏ s, B (f s) s (τ s)) * (if Function.Bijective f then 1 else 0)) = 1 := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (u + 1)))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
      rw [Finset.sum_eq_single id]
      · simp only [Function.bijective_id, ↓reduceIte, mul_one, id_eq]
        exact Finset.prod_eq_one fun s _ ↦ (hpivot s).1
      · intro f _ hf; split_ifs with hbf
        · rw [mul_one]
          exact prod_sub_entry_eq_zero_of_pivot M i j hi hj hpivot f hbf 1 (Or.inl hf)
        · exact mul_zero _
      · exact fun hid ↦ (hid (Finset.mem_univ _)).elim
    · intro τ _ hτ
      have hsum0 : (∑ f : Fin (u + 1) → Fin (u + 1),
          (∏ s, B (f s) s (τ s)) * (if Function.Bijective f then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun f _ ↦ by
          split_ifs with hbf
          · rw [mul_one]
            exact prod_sub_entry_eq_zero_of_pivot M i j hi hj hpivot f hbf τ (Or.inr hτ)
          · exact mul_zero _
      rw [hsum0, mul_zero]
    · exact fun h1 ↦ (h1 (Finset.mem_univ _)).elim
  rw [hsingle] at hzero
  exact one_ne_zero hzero

private lemma exists_pivot_set (A : Submodule F (Matrix (Fin m) (Fin n) F)) :
    ∃ S : Finset (Fin m × Fin n),
      S.card = Module.finrank F A ∧
      (∀ p ∈ S, ∃ M ∈ A, M p.1 p.2 = 1 ∧
        ∀ q₁ q₂, finProdFinEquiv (q₁, q₂) < finProdFinEquiv p → M q₁ q₂ = 0) ∧
      (∀ M ∈ A, (∀ p ∈ S, M p.1 p.2 = 0) → M = 0) := by
  classical
  let e := finProdFinEquiv (m := m) (n := n)
  let φ : Matrix (Fin m) (Fin n) F ≃ₗ[F] (Fin (m * n) → F) :=
    { toFun := fun M k ↦ M (e.symm k).1 (e.symm k).2
      invFun := fun v ↦ Matrix.of fun i j ↦ v (e (i, j))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun M ↦ by ext i j; simp [e.symm_apply_apply]
      right_inv := fun v ↦ by ext k; simp [e.apply_symm_apply] }
  let W : Submodule F (Fin (m * n) → F) := A.map φ.toLinearMap
  have hfinW : Module.finrank F W = Module.finrank F A :=
    (Submodule.equivMapOfInjective _ φ.injective A).symm.finrank_eq
  let Fsub : ℕ → Submodule F (Fin (m * n) → F) := fun k ↦
    { carrier := {v ∈ W | ∀ t : Fin (m * n), t.1 < k → v t = 0}
      zero_mem' := ⟨W.zero_mem, fun _ _ ↦ rfl⟩
      add_mem' := fun ⟨ha, ha0⟩ ⟨hb, hb0⟩ ↦
        ⟨W.add_mem ha hb, fun t ht ↦ by simp [ha0 t ht, hb0 t ht]⟩
      smul_mem' := fun c _ ⟨ha, ha0⟩ ↦ ⟨W.smul_mem c ha, fun t ht ↦ by simp [ha0 t ht]⟩ }
  have hF0 : Fsub 0 = W := by ext v; simp [Fsub]
  have hFN : Fsub (m * n) = ⊥ := by
    ext v; simp only [Fsub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, Submodule.mem_bot]
    exact ⟨fun ⟨_, hv⟩ ↦ funext fun t ↦ hv t t.isLt, fun h ↦ h ▸ ⟨W.zero_mem, fun _ _ ↦ rfl⟩⟩
  let Sidx : Finset (Fin (m * n)) := Finset.univ.filter fun k ↦ ∃ v ∈ Fsub k.1, v k ≠ 0
  have hstep : ∀ k : Fin (m * n),
      Module.finrank F (Fsub k.1) =
        Module.finrank F (Fsub (k.1 + 1)) + (if k ∈ Sidx then 1 else 0) := fun k ↦ by
    let ev : Fsub k.1 →ₗ[F] F :=
      { toFun := fun v ↦ v.1 k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hker : (LinearMap.ker ev).map (Fsub k.1).subtype = Fsub (k.1 + 1) := by
      ext v
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Subtype.exists,
        Fsub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, ⟨hwW, hw0⟩, hwk, rfl⟩
        have hwk' : w k = 0 := hwk
        refine ⟨hwW, fun t ht ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
        · exact hw0 t hlt
        · rw [show t = k from Fin.ext heq, hwk']
      · intro ⟨hvW, hv0⟩
        exact ⟨v, ⟨hvW, fun t ht ↦ hv0 t (Nat.lt_succ_of_lt ht)⟩,
          hv0 k (Nat.lt_succ_self _), rfl⟩
    have hker_dim : Module.finrank F (LinearMap.ker ev) = Module.finrank F (Fsub (k.1 + 1)) := by
      rw [← hker, Submodule.finrank_map_subtype_eq]
    have hrng : Module.finrank F (LinearMap.range ev) = if k ∈ Sidx then 1 else 0 := by
      by_cases hk : k ∈ Sidx
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
        obtain ⟨v, hv, hvk⟩ := (Finset.mem_filter.mp hk).2
        have htop : LinearMap.range ev = ⊤ := by
          rw [Submodule.eq_top_iff']; intro c
          exact ⟨(c / v k) • ⟨v, hv⟩, by simp [ev, hvk]⟩
        rw [htop, finrank_top, Module.finrank_self]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]
        have hbot : LinearMap.range ev = ⊥ := by
          rw [Submodule.eq_bot_iff]; rintro _ ⟨⟨v, hv⟩, rfl⟩
          by_contra hne; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, v, hv, hne⟩)
        rw [hbot, finrank_bot]
    rw [← LinearMap.finrank_range_add_finrank_ker ev, hrng, hker_dim, add_comm]
  have hsum : ∀ j : ℕ, j ≤ m * n →
      Module.finrank F W = Module.finrank F (Fsub j) + (Sidx.filter fun k ↦ k.1 < j).card := by
    intro j hj
    induction j with
    | zero => rw [hF0]; simp
    | succ j ih =>
      have hjk : j < m * n := hj
      have ih' := ih (Nat.le_of_lt hjk)
      have hst := hstep ⟨j, hjk⟩
      dsimp only at hst
      have hfilt : (Sidx.filter fun k ↦ k.1 < j + 1) =
          (Sidx.filter fun k ↦ k.1 < j) ∪
            (if (⟨j, hjk⟩ : Fin (m * n)) ∈ Sidx then {⟨j, hjk⟩} else ∅) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_union]
        by_cases ht : t = ⟨j, hjk⟩
        · subst ht; split_ifs with hmem <;> simp [hmem]
        · have htne : t.1 ≠ j := fun h ↦ ht (Fin.ext h)
          split_ifs with hmem
          · simp only [Finset.mem_singleton, ht, or_false]
            exact ⟨fun ⟨hs, hlt⟩ ↦ ⟨hs, by omega⟩, fun ⟨hs, hlt⟩ ↦ ⟨hs, by omega⟩⟩
          · simp only [Finset.notMem_empty, or_false]
            exact ⟨fun ⟨hs, hlt⟩ ↦ ⟨hs, by omega⟩, fun ⟨hs, hlt⟩ ↦ ⟨hs, by omega⟩⟩
      have hdisj : Disjoint (Sidx.filter fun k ↦ k.1 < j)
          (if (⟨j, hjk⟩ : Fin (m * n)) ∈ Sidx then {⟨j, hjk⟩} else ∅) := by
        split_ifs <;> simp [Finset.disjoint_singleton_right]
      rw [hfilt, Finset.card_union_of_disjoint hdisj]
      split_ifs with hmem
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim] at hst
        rw [Finset.card_singleton]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ (hmem h).elim] at hst
        rw [Finset.card_empty]; omega
  have hSidx_card : Sidx.card = Module.finrank F A := by
    have h := hsum (m * n) le_rfl
    rw [hFN, finrank_bot, zero_add, hfinW] at h
    simpa using h.symm
  refine ⟨Sidx.image e.symm, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ e.symm.injective, hSidx_card]
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v, ⟨⟨M, hMA, rfl⟩, hv0⟩, hvk⟩ := (Finset.mem_filter.mp hk).2
    have hvk' : M (e.symm k).1 (e.symm k).2 ≠ 0 := hvk
    set c := M (e.symm k).1 (e.symm k).2
    refine ⟨c⁻¹ • M, A.smul_mem c⁻¹ hMA, ?_, ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hvk'
    · intro q₁ q₂ hlt
      have hk_lt : (e (q₁, q₂)).1 < k.1 := by
        have hek := e.apply_symm_apply k
        exact Fin.lt_def.mp (hlt.trans_eq hek)
      have hq0 : M (e.symm (e (q₁, q₂))).1 (e.symm (e (q₁, q₂))).2 = 0 := hv0 (e (q₁, q₂)) hk_lt
      rw [e.symm_apply_apply] at hq0
      simp [hq0]
  · intro M hMA hM0
    by_contra hMne
    let K : Finset (Fin (m * n)) := Finset.univ.filter fun k ↦ φ M k ≠ 0
    have hKne : K.Nonempty := by
      by_contra hKe; rw [Finset.not_nonempty_iff_eq_empty] at hKe
      apply hMne; ext p q
      have hpq : e (p, q) ∉ K := hKe ▸ Finset.notMem_empty _
      have hpq' : φ M (e (p, q)) = 0 := by simpa [K] using hpq
      change M (e.symm (e (p, q))).1 (e.symm (e (p, q))).2 = 0 at hpq'
      rw [e.symm_apply_apply] at hpq'; exact hpq'
    let kmin := K.min' hKne
    have hkmin_ne : φ M kmin ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem K hKne)).2
    have hkmin_F : φ M ∈ Fsub kmin.1 := ⟨⟨M, hMA, rfl⟩, fun t ht ↦ by
      by_contra htnz
      exact (Finset.min'_le K t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htnz⟩)).not_gt ht⟩
    have hkmin_S : kmin ∈ Sidx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, φ M, hkmin_F, hkmin_ne⟩
    exact hkmin_ne (hM0 (e.symm kmin) (Finset.mem_image_of_mem e.symm hkmin_S))

private lemma exists_row_col_cover {S : Finset (Fin m × Fin n)} {u : ℕ}
    (hmatch : ∀ (k : ℕ) (i : Fin k → Fin m) (j : Fin k → Fin n),
      Function.Injective i → Function.Injective j → (∀ r, (i r, j r) ∈ S) → k ≤ u) :
    ∃ (I_cov : Finset (Fin m)) (J_cov : Finset (Fin n)),
      I_cov.card + J_cov.card ≤ u ∧ ∀ p ∈ S, p.1 ∈ I_cov ∨ p.2 ∈ J_cov := by
  classical
  let G : Graph (Fin m ⊕ Fin n) (Fin m × Fin n) :=
    { vertexSet := Set.univ
      edgeSet := (S : Set (Fin m × Fin n))
      IsLink := fun p x y ↦ p ∈ S ∧
        ((x = Sum.inl p.1 ∧ y = Sum.inr p.2) ∨ (x = Sum.inr p.2 ∧ y = Sum.inl p.1))
      isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨hp, hxy⟩ ↦ ⟨hp, by tauto⟩⟩
      eq_or_eq_of_isLink_of_isLink := fun p x y v w ⟨_, h1⟩ ⟨_, h2⟩ ↦ by
        rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      edge_mem_iff_exists_isLink := fun p ↦
        ⟨fun hp ↦ ⟨Sum.inl p.1, Sum.inr p.2, hp, Or.inl ⟨rfl, rfl⟩⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
  let L : Finset (G.vertexSet) := Finset.univ.image fun i : Fin m ↦ ⟨Sum.inl i, Set.mem_univ _⟩
  let R : Finset (G.vertexSet) := Finset.univ.image fun j : Fin n ↦ ⟨Sum.inr j, Set.mem_univ _⟩
  have hLR : G.IsBipartition L R :=
    { disjoint := Finset.disjoint_left.mpr fun v hvL hvR ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hvL
        obtain ⟨j, -, heq⟩ := Finset.mem_image.mp hvR
        exact absurd (congrArg Subtype.val heq) (by simp)
      mem_or_mem := fun ⟨v, _⟩ ↦ by
        rcases v with i | j
        · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        · exact Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      isLink := fun {p x y} hp ↦ by
        rcases hp.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Or.inl ⟨Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, Subtype.ext hx.symm⟩,
            Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, Subtype.ext hy.symm⟩⟩
        · exact Or.inr ⟨Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, Subtype.ext hx.symm⟩,
            Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, Subtype.ext hy.symm⟩⟩ }
  have : Fintype G.edgeSet := inferInstance
  obtain ⟨x, C, hx, hC, hsum⟩ := hLR.exists_isCapacitatedMatching_isVertexCover_sum_eq (fun _ ↦ 1)
  let M : Finset G.edgeSet := Finset.univ.filter fun e ↦ x e ≠ 0
  have hM : G.IsMatching (M : Set G.edgeSet) := hx.supportFinset_isMatching hLR.loopless
  have hM_card : M.card = C.card := by
    rw [← hx.sum_eq_card_support, hsum, Finset.sum_const, smul_eq_mul, mul_one]
  have hM_le : M.card ≤ u := by
    let eM := M.equivFin
    refine hmatch M.card (fun r ↦ (eM.symm r).1.1.1) (fun r ↦ (eM.symm r).1.1.2) ?_ ?_ ?_
    · intro r₁ r₂ h
      have he1 : ((eM.symm r₁).1 : G.edgeSet) ∈ M := (eM.symm r₁).2
      have he2 : ((eM.symm r₂).1 : G.edgeSet) ∈ M := (eM.symm r₂).2
      have hinc1 : G.Inc ((eM.symm r₁).1 : G.edgeSet) (Sum.inl (eM.symm r₁).1.1.1) :=
        ⟨Sum.inr (eM.symm r₁).1.1.2, (eM.symm r₁).1.2, Or.inl ⟨rfl, rfl⟩⟩
      have hinc2 : G.Inc ((eM.symm r₂).1 : G.edgeSet) (Sum.inl (eM.symm r₁).1.1.1) :=
        ⟨Sum.inr (eM.symm r₂).1.1.2, (eM.symm r₂).1.2, Or.inl ⟨congrArg Sum.inl h, rfl⟩⟩
      exact eM.symm.injective (Subtype.ext (hM.eq_of_inc he1 he2 hinc1 hinc2))
    · intro r₁ r₂ h
      have he1 : ((eM.symm r₁).1 : G.edgeSet) ∈ M := (eM.symm r₁).2
      have he2 : ((eM.symm r₂).1 : G.edgeSet) ∈ M := (eM.symm r₂).2
      have hinc1 : G.Inc ((eM.symm r₁).1 : G.edgeSet) (Sum.inr (eM.symm r₁).1.1.2) :=
        ⟨Sum.inl (eM.symm r₁).1.1.1, (eM.symm r₁).1.2, Or.inr ⟨rfl, rfl⟩⟩
      have hinc2 : G.Inc ((eM.symm r₂).1 : G.edgeSet) (Sum.inr (eM.symm r₁).1.1.2) :=
        ⟨Sum.inl (eM.symm r₂).1.1.1, (eM.symm r₂).1.2, Or.inr ⟨congrArg Sum.inr h, rfl⟩⟩
      exact eM.symm.injective (Subtype.ext (hM.eq_of_inc he1 he2 hinc1 hinc2))
    · intro r; exact (eM.symm r).1.2
  let I_cov : Finset (Fin m) :=
    Finset.univ.filter fun i ↦ (⟨Sum.inl i, Set.mem_univ _⟩ : G.vertexSet) ∈ C
  let J_cov : Finset (Fin n) :=
    Finset.univ.filter fun j ↦ (⟨Sum.inr j, Set.mem_univ _⟩ : G.vertexSet) ∈ C
  have hC_card : I_cov.card + J_cov.card = C.card := by
    have hsplit : C = (I_cov.image fun i ↦ (⟨Sum.inl i, Set.mem_univ _⟩ : G.vertexSet)) ∪
        (J_cov.image fun j ↦ (⟨Sum.inr j, Set.mem_univ _⟩ : G.vertexSet)) := by
      ext ⟨v, _⟩; rcases v with i | j <;> simp [I_cov, J_cov]
    have hdisj : Disjoint (I_cov.image fun i ↦ (⟨Sum.inl i, Set.mem_univ _⟩ : G.vertexSet))
        (J_cov.image fun j ↦ (⟨Sum.inr j, Set.mem_univ _⟩ : G.vertexSet)) := by
      rw [Finset.disjoint_left]; rintro v hv1 hv2
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨j, -, heq⟩ := Finset.mem_image.mp hv2
      exact absurd (congrArg Subtype.val heq) (by simp)
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (congrArg Subtype.val h)),
      Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inr.inj (congrArg Subtype.val h))]
  refine ⟨I_cov, J_cov, by omega, fun p hp ↦ ?_⟩
  have hlink : G.IsLink p (⟨Sum.inl p.1, Set.mem_univ _⟩ : G.vertexSet)
      (⟨Sum.inr p.2, Set.mem_univ _⟩ : G.vertexSet) := ⟨hp, Or.inl ⟨rfl, rfl⟩⟩
  rcases Graph.isVertexCover_def.mp hC hlink with hx | hy
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)

private lemma exists_meshulam_cover (A : Submodule F (Matrix (Fin m) (Fin n) F)) :
    ∃ (S : Finset (Fin m × Fin n)) (I_cov : Finset (Fin m)) (J_cov : Finset (Fin n)),
      S.card = Module.finrank F A ∧
      I_cov.card + J_cov.card ≤ maxRank (A : Set (Matrix (Fin m) (Fin n) F)) ∧
      (∀ p ∈ S, p.1 ∈ I_cov ∨ p.2 ∈ J_cov) ∧
      (∀ M ∈ A, (∀ p ∈ S, M p.1 p.2 = 0) → M = 0) := by
  classical
  obtain ⟨S, hScard, hSpivot, hSdet⟩ := exists_pivot_set A
  set u := maxRank (A : Set (Matrix (Fin m) (Fin n) F))
  have hmatch : ∀ (k : ℕ) (i : Fin k → Fin m) (j : Fin k → Fin n),
      Function.Injective i → Function.Injective j → (∀ r, (i r, j r) ∈ S) → k ≤ u := by
    intro k i j hi hj hmem
    by_contra! hgt
    let idx : Fin (u + 1) → Fin k := Fin.castLE hgt
    have hi' : Function.Injective (i ∘ idx) := hi.comp (Fin.castLE_injective hgt)
    have hj' : Function.Injective (j ∘ idx) := hj.comp (Fin.castLE_injective hgt)
    have hpiv : ∀ r : Fin (u + 1), ∃ M ∈ A, M (i (idx r)) (j (idx r)) = 1 ∧
        ∀ q₁ q₂, finProdFinEquiv (q₁, q₂) < finProdFinEquiv (i (idx r), j (idx r)) → M q₁ q₂ = 0 :=
      fun r ↦ hSpivot (i (idx r), j (idx r)) (hmem (idx r))
    choose M hMA hMpiv using hpiv
    have hdet : ∀ T : Finset (Fin (u + 1)),
        (∑ r ∈ T, (M r).submatrix (i ∘ idx) (j ∘ idx)).det = 0 := by
      intro T
      have hsumA : ∑ r ∈ T, M r ∈ A := A.sum_mem fun r _ ↦ hMA r
      have hrank : (∑ r ∈ T, (M r).submatrix (i ∘ idx) (j ∘ idx)).rank ≤ u := by
        have hsub : (∑ r ∈ T, (M r).submatrix (i ∘ idx) (j ∘ idx)) =
            (∑ r ∈ T, M r).submatrix (i ∘ idx) (j ∘ idx) := by
          ext r c; simp [Matrix.submatrix_apply, Matrix.sum_apply]
        rw [hsub]
        exact ((∑ r ∈ T, M r).rank_submatrix_le _ _).trans (le_maxRank_of_mem hsumA)
      by_contra hdet0
      have hfull := Matrix.rank_of_det_ne_zero hdet0
      rw [Fintype.card_fin] at hfull; omega
    exact no_pivot_matching M (i ∘ idx) (j ∘ idx) hi' hj' hMpiv hdet
  obtain ⟨I_cov, J_cov, hcov_le, hcov_mem⟩ := exists_row_col_cover hmatch
  exact ⟨S, I_cov, J_cov, hScard, hcov_le, hcov_mem, hSdet⟩

private lemma card_union_row_col_cover (I_cov : Finset (Fin m)) (J_cov : Finset (Fin n)) :
    ((I_cov ×ˢ (Finset.univ : Finset (Fin n))) ∪
      ((Finset.univ : Finset (Fin m)) ×ˢ J_cov)).card + I_cov.card * J_cov.card =
      I_cov.card * n + J_cov.card * m := by
  have hinter : (I_cov ×ˢ (Finset.univ : Finset (Fin n))) ∩
      ((Finset.univ : Finset (Fin m)) ×ˢ J_cov) = I_cov ×ˢ J_cov := by ext ⟨i, j⟩; simp
  have h := Finset.card_union_add_card_inter
    (I_cov ×ˢ (Finset.univ : Finset (Fin n))) ((Finset.univ : Finset (Fin m)) ×ˢ J_cov)
  rw [hinter, Finset.card_product, Finset.card_product, Finset.card_product,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h
  rw [mul_comm m J_cov.card] at h
  exact h

/-- **Meshulam's theorem (1985)** over an arbitrary field `F`: for every `F`-linear subspace
`A ≤ M_{m × n}(F)`, `dim_F A ≤ max m n * maxRank A`. -/
theorem finrank_le_max_mul_maxRank (A : Submodule F (Matrix (Fin m) (Fin n) F)) :
    Module.finrank F A ≤ max m n * maxRank (A : Set (Matrix (Fin m) (Fin n) F)) := by
  obtain ⟨S, I_cov, J_cov, hScard, hcov_le, hcov_mem, _⟩ := exists_meshulam_cover A
  have hsub : S ⊆ (I_cov ×ˢ (Finset.univ : Finset (Fin n))) ∪
      ((Finset.univ : Finset (Fin m)) ×ˢ J_cov) := fun p hp ↦ by
    rcases hcov_mem p hp with hi | hj
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩)
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, hj⟩)
  have hle1 : S.card ≤ I_cov.card * n + J_cov.card * m := by
    have := Finset.card_le_card hsub; have := card_union_row_col_cover I_cov J_cov; omega
  calc Module.finrank F A = S.card := hScard.symm
    _ ≤ I_cov.card * n + J_cov.card * m := hle1
    _ ≤ I_cov.card * max m n + J_cov.card * max m n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_right m n))
          (Nat.mul_le_mul_left _ (le_max_left m n))
    _ = (I_cov.card + J_cov.card) * max m n := by ring
    _ ≤ maxRank (A : Set (Matrix (Fin m) (Fin n) F)) * max m n :=
        Nat.mul_le_mul_right _ hcov_le
    _ = max m n * maxRank (A : Set (Matrix (Fin m) (Fin n) F)) := mul_comm _ _

private lemma linearIndependent_split_singleton {ι V : Type*} [Finite ι] [DecidableEq ι]
    [AddCommGroup V] [Module F V] {W₂ W_c : Submodule F V} (hdisj : Disjoint W₂ W_c)
    {s : ι} {v : V} (hv : v ≠ 0) (hvW : v ∈ W₂)
    {g : {x : ι // x ≠ s} → V} (hg_mem : ∀ x, g x ∈ W_c) (hg_li : LinearIndependent F g) :
    LinearIndependent F (fun x : ι ↦ if hx : x = s then v else g ⟨x, hx⟩) := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsplit : (∑ x : ι, c x • (if hx : x = s then v else g ⟨x, hx⟩)) =
      c s • v + ∑ x : {x : ι // x ≠ s}, c x.1 • g x := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s)]
    congr 1
    · simp
    · refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨y, hy⟩ _ ↦ ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩, rfl⟩) ?_
      intro x hx; simp [(Finset.mem_erase.mp hx).1]
  rw [hsplit] at hc
  have h10 : c s • v = 0 := Submodule.disjoint_def.mp hdisj _ (W₂.smul_mem _ hvW)
    ((eq_neg_of_add_eq_zero_left hc) ▸
      W_c.neg_mem (W_c.sum_mem fun x _ ↦ W_c.smul_mem _ (hg_mem x)))
  have h20 : (∑ x : {x : ι // x ≠ s}, c x.1 • g x) = 0 := by
    rw [h10, zero_add] at hc; exact hc
  have hcs := (smul_eq_zero.mp h10).resolve_right hv
  have hrest := Fintype.linearIndependent_iff.mp hg_li _ h20
  intro x; by_cases hx : x = s
  · exact hx ▸ hcs
  · exact hrest ⟨x, hx⟩

private lemma linearMap_single_mem_span_of_forall_linearIndependent
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hcard_lt : Fintype.card ι < Module.finrank F V)
    (T : (ι → V) →ₗ[F] V)
    (hT : ∀ X : ι → V, LinearIndependent F X → T X ∈ Submodule.span F (Set.range X))
    (t : ι) (v : V) : T (Pi.single t v) ∈ F ∙ v := by
  classical
  by_cases hv : v = 0
  · subst hv; simp
  rcases Nat.lt_trichotomy (Fintype.card ι) 1 with h0 | h1 | _
  · have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨t⟩; omega
  · have huniq : ∀ x : ι, x = t := fun x ↦ Fintype.card_le_one_iff.mp h1.le x t
    have hli : LinearIndependent F (Pi.single t v : ι → V) := by
      rw [Fintype.linearIndependent_iff]; intro c hc x; rw [huniq x]
      have hsum : ∑ y : ι, c y • Pi.single t v y = c t • v := by
        rw [Finset.sum_eq_single t (fun y _ hy ↦ (hy (huniq y)).elim)
          (fun ht ↦ (ht (Finset.mem_univ _)).elim)]; simp
      rw [hsum] at hc; exact (smul_eq_zero.mp hc).resolve_right hv
    have hspan : Submodule.span F (Set.range (Pi.single t v : ι → V)) ≤ F ∙ v := by
      rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩
      rw [huniq x, Pi.single_eq_same]; exact Submodule.mem_span_singleton_self v
    exact hspan (hT (Pi.single t v) hli)
  · obtain ⟨s, hst⟩ : ∃ s : ι, s ≠ t := by
      have hne_set : (Finset.univ.erase t : Finset ι).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ]
        omega
      exact ⟨hne_set.choose, (Finset.mem_erase.mp hne_set.choose_spec).1⟩
    by_contra hz
    set z := T (Pi.single t v)
    let W₂ : Submodule F V := Submodule.span F {v, z}
    have hW₂_dim : Module.finrank F W₂ = 2 := by
      have hli2 : LinearIndependent F ![v, z] := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        rw [Fin.sum_univ_two] at hc
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        have hc1 : c 1 = 0 := by
          by_contra hc1_ne; apply hz
          have hz_eq : z = (-(c 1)⁻¹ * c 0) • v := by
            have h1 : c 1 • z = -(c 0 • v) := eq_neg_of_add_eq_zero_right hc
            calc z = (c 1)⁻¹ • (c 1 • z) := (inv_smul_smul₀ hc1_ne z).symm
              _ = (c 1)⁻¹ • (-(c 0 • v)) := by rw [h1]
              _ = (-(c 1)⁻¹ * c 0) • v := by
                  rw [smul_neg, smul_smul, neg_mul]; exact (neg_smul _ v).symm
          exact hz_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
        have hc0 : c 0 = 0 := by
          rw [hc1, zero_smul, add_zero] at hc
          exact (smul_eq_zero.mp hc).resolve_right hv
        intro i; fin_cases i <;> assumption
      have hW₂_eq : W₂ = Submodule.span F (Set.range ![v, z]) := by
        refine congrArg (Submodule.span F) (Set.ext fun x ↦ ?_)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        tauto
      rw [hW₂_eq, finrank_span_eq_card hli2, Fintype.card_fin]
    obtain ⟨W_c, hcompl⟩ := Submodule.exists_isCompl W₂
    have hdim_sum := Submodule.finrank_add_eq_of_isCompl hcompl
    have hWc_ge : Fintype.card ι - 1 ≤ Module.finrank F W_c := by omega
    let bC := Module.finBasis F W_c
    let S_rest := {x : ι // x ≠ s}
    have hS_rest_card : Fintype.card S_rest = Fintype.card ι - 1 := by
      have h1 : Fintype.card S_rest = (Finset.univ.erase s).card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
    let emb : S_rest ↪ Fin (Module.finrank F W_c) :=
      (Fintype.equivFin S_rest).toEmbedding.trans (Fin.castLEEmb (hS_rest_card ▸ hWc_ge))
    let g : S_rest → V := fun x ↦ (bC (emb x)).1
    have hg_mem : ∀ x, g x ∈ W_c := fun x ↦ (bC (emb x)).2
    have hg_li : LinearIndependent F g :=
      (LinearMap.linearIndependent_iff W_c.subtype (Submodule.ker_subtype W_c)).mpr
        (bC.linearIndependent.comp emb emb.injective)
    let w : ι → V := fun x ↦ if hx : x = s then v else g ⟨x, hx⟩
    have hw_li : LinearIndependent F w :=
      linearIndependent_split_singleton hcompl.disjoint hv
        (Submodule.subset_span (Set.mem_insert v {z})) hg_mem hg_li
    let w' : ι → V := w + Pi.single t v
    have hw'_li : LinearIndependent F w' := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hsing : ∀ x : ι, c x • w' x =
          c x • w x + (if x = t then c t • v else 0) := fun x ↦ by
        by_cases hxt : x = t <;> simp [w', hxt, smul_add]
      have hwsum : ∑ x : ι, c x • w x = c s • v + ∑ x : S_rest, c x.1 • g x := by
        rw [← Finset.add_sum_erase Finset.univ (fun x ↦ c x • w x) (Finset.mem_univ s)]
        congr 1
        · simp [w]
        · refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun ⟨y, hy⟩ _ ↦ ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩, rfl⟩) ?_
          intro x hx; simp [w, (Finset.mem_erase.mp hx).1]
      simp_rw [hsing, Finset.sum_add_distrib] at hc
      have hts : (∑ x : ι, if x = t then c t • v else 0) = c t • v := by simp
      rw [hts, hwsum, add_comm (c s • v + _), ← add_assoc, ← add_smul] at hc
      have hvW : v ∈ W₂ := Submodule.subset_span (Set.mem_insert v {z})
      have h10 : (c t + c s) • v = 0 := Submodule.disjoint_def.mp hcompl.disjoint _
        (W₂.smul_mem _ hvW) ((eq_neg_of_add_eq_zero_left hc) ▸
          W_c.neg_mem (W_c.sum_mem fun x _ ↦ W_c.smul_mem _ (hg_mem x)))
      have h20 : (∑ x : S_rest, c x.1 • g x) = 0 := by rw [h10, zero_add] at hc; exact hc
      have hrest0 := Fintype.linearIndependent_iff.mp hg_li _ h20
      have hct0 : c t = 0 := hrest0 ⟨t, hst.symm⟩
      have hcs0 : c s = 0 := by
        have := (smul_eq_zero.mp h10).resolve_right hv
        rw [hct0, zero_add] at this; exact this
      intro x; by_cases hx : x = s
      · exact hx ▸ hcs0
      · exact hrest0 ⟨x, hx⟩
    have hw'_span : Submodule.span F (Set.range w') ≤ Submodule.span F (Set.range w) := by
      rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩
      by_cases hxt : x = t
      · subst hxt; rw [show w' x = w x + w s by simp [w', w]]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨x, rfl⟩) (Submodule.subset_span ⟨s, rfl⟩)
      · rw [show w' x = w x by simp [w', hxt]]; exact Submodule.subset_span ⟨x, rfl⟩
    have hz_in_span : z ∈ Submodule.span F (Set.range w) := by
      rw [show z = T w' - T w by rw [← map_sub, show w' - w = Pi.single t v by ext x; simp [w']]]
      exact Submodule.sub_mem _ (hw'_span (hT w' hw'_li)) (hT w hw_li)
    have hle_sum : Submodule.span F (Set.range w) ≤ (F ∙ v) ⊔ W_c := by
      rw [Submodule.span_le]; rintro _ ⟨x, rfl⟩
      by_cases hx : x = s
      · have hwx : w x = v := by dsimp [w]; split_ifs; rfl
        rw [hwx]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self v)
      · have hwx : w x = g ⟨x, hx⟩ := by dsimp [w]; split_ifs; rfl
        rw [hwx]; exact Submodule.mem_sup_right (hg_mem ⟨x, hx⟩)
    obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := Submodule.mem_sup.mp (hle_sum hz_in_span)
    obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    have hyW₂ : u₂ ∈ W₂ := by
      rw [show u₂ = z - c₀ • v by rw [← hu_eq]; abel]
      exact Submodule.sub_mem _
        (Submodule.subset_span (Set.mem_insert_of_mem v (Set.mem_singleton z)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert v {z})))
    have hy0 : u₂ = 0 := Submodule.disjoint_def.mp hcompl.disjoint u₂ hyW₂ hu₂
    rw [hy0, add_zero] at hu_eq
    exact hz (hu_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

private lemma linearMap_eq_smul_id_of_mem_span_singleton
    (T : (Fin n → F) →ₗ[F] (Fin n → F)) (hT : ∀ v, T v ∈ F ∙ v) :
    ∃ c : F, ∀ v, T v = c • v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun v ↦ Subsingleton.elim _ _⟩
  · let j₀ : Fin n := ⟨0, hn⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hT (Pi.single j₀ (1 : F)))
    refine ⟨c, fun v ↦ ?_⟩
    have hv_sum : v = ∑ j : Fin n, v j • Pi.single j (1 : F) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hbasis : ∀ j : Fin n, T (Pi.single j (1 : F)) = c • Pi.single j (1 : F) := fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; exact hc.symm
      · obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp
          (hT (Pi.single j₀ (1 : F) + Pi.single j (1 : F)))
        obtain ⟨cj, hcj⟩ := Submodule.mem_span_singleton.mp (hT (Pi.single j (1 : F)))
        have hadd : d • (Pi.single j₀ (1 : F) + Pi.single j (1 : F)) =
            c • Pi.single j₀ (1 : F) + cj • Pi.single j (1 : F) := by
          rw [hd, map_add, hc, hcj]
        have hj0_eq : d = c := by simpa [Pi.single_apply, hj, eq_comm] using congr_fun hadd j₀
        have hj_eq : d = cj := by simpa [Pi.single_apply, hj] using congr_fun hadd j
        rw [← hcj, ← hj_eq, hj0_eq]
    have hcomm : ∀ j : Fin n, v j • (c • Pi.single j (1 : F)) = c • (v j • Pi.single j (1 : F)) :=
      fun j ↦ smul_comm (v j) c _
    conv_lhs => rw [hv_sum, map_sum]
    simp_rw [map_smul, hbasis, hcomm, ← Finset.smul_sum, ← hv_sum]

private lemma eq_colSpaceSubmodule_of_bijective_restrictRows
    (A : Submodule F (Matrix (Fin m) (Fin n) F)) (hmn : m ≤ n) {u : ℕ}
    (hmax : maxRank (A : Set (Matrix (Fin m) (Fin n) F)) ≤ u) (I_cov : Finset (Fin m))
    (hcard : I_cov.card = u)
    (hbij : Function.Bijective (fun M : A ↦ (fun (i : I_cov) (j : Fin n) ↦ M.1 i.1 j))) :
    ∃ U : Submodule F (Fin m → F),
      Module.finrank F U = u ∧ A = colSpaceSubmodule U := by
  classical
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · have hI0 : I_cov = ∅ := Finset.card_eq_zero.mp hcard
    have hbot : A = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro M hMA
      have h0 : (fun (i : I_cov) (j : Fin n) ↦ M i.1 j) = 0 := funext fun i ↦ by
        have hi : i.1 ∈ (∅ : Finset (Fin m)) := hI0 ▸ i.2
        exact (Finset.notMem_empty _ hi).elim
      exact congrArg Subtype.val
        (hbij.1 (show (fun (i : I_cov) (j : Fin n) ↦ (⟨M, hMA⟩ : A).1 i.1 j) =
          (fun (i : I_cov) (j : Fin n) ↦ (0 : A).1 i.1 j) from h0))
    refine ⟨⊥, finrank_bot F _, ?_⟩
    rw [hbot]; ext M; simp only [Submodule.mem_bot, mem_colSpaceSubmodule]
    exact ⟨fun h j ↦ by
        have hcol : (0 : Matrix (Fin m) (Fin n) F).col j = 0 := rfl
        rw [h, hcol],
      fun h ↦ by ext i j; exact congr_fun ((Submodule.mem_bot F).mp (h j)) i⟩
  · let π : A →ₗ[F] (I_cov → (Fin n → F)) :=
      { toFun := fun M i j ↦ M.1 i.1 j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let eπ : A ≃ₗ[F] (I_cov → (Fin n → F)) := LinearEquiv.ofBijective π hbij
    have hcoeff : ∀ p : Fin m, ∃ c : I_cov → F, ∀ M ∈ A,
        M.row p = ∑ t : I_cov, c t • M.row t.1 := fun p ↦ by
      by_cases hp : p ∈ I_cov
      · refine ⟨fun t ↦ if t.1 = p then 1 else 0, fun M _ ↦ ?_⟩
        rw [Finset.sum_eq_single ⟨p, hp⟩
          (fun t _ ht ↦ by simp [show t.1 ≠ p from fun h ↦ ht (Subtype.ext h)])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
      · have hI_lt_m : I_cov.card < m := by
          have hsub : I_cov ⊆ Finset.univ.erase p := fun t ht ↦
            Finset.mem_erase.mpr ⟨fun h ↦ hp (h ▸ ht), Finset.mem_univ _⟩
          calc I_cov.card ≤ (Finset.univ.erase p).card := Finset.card_le_card hsub
            _ = m - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
                  Fintype.card_fin]
            _ < m := Nat.sub_lt
                (Nat.pos_of_ne_zero fun hm0 ↦ by subst hm0; exact Fin.elim0 p) one_pos
        have hcard_lt : Fintype.card I_cov < Module.finrank F (Fin n → F) := by
          rw [Fintype.card_coe, Module.finrank_fin_fun]; omega
        let L : (I_cov → (Fin n → F)) →ₗ[F] (Fin n → F) :=
          { toFun := fun X ↦ (eπ.symm X).1.row p
            map_add' := fun X Y ↦ by simp [map_add]
            map_smul' := fun c X ↦ by simp [map_smul] }
        have hL : ∀ X : I_cov → (Fin n → F), LinearIndependent F X →
            L X ∈ Submodule.span F (Set.range X) := fun X hXli ↦ by
          let M : Matrix (Fin m) (Fin n) F := (eπ.symm X).1
          have hM_rows : ∀ t : I_cov, M.row t.1 = X t := fun t ↦ congr_fun (eπ.apply_symm_apply X) t
          have hspan_le : Submodule.span F (Set.range X) ≤ Submodule.span F (Set.range M.row) := by
            rw [Submodule.span_le]; rintro _ ⟨t, rfl⟩
            rw [← hM_rows t]; exact Submodule.subset_span ⟨t.1, rfl⟩
          have hdim_X : Module.finrank F (Submodule.span F (Set.range X)) = u := by
            rw [finrank_span_eq_card hXli, Fintype.card_coe, hcard]
          have hdim_M : Module.finrank F (Submodule.span F (Set.range M.row)) ≤ u := by
            rw [← Matrix.rank_eq_finrank_span_row]
            exact (le_maxRank_of_mem (eπ.symm X).2).trans hmax
          rw [Submodule.eq_of_le_of_finrank_le hspan_le (hdim_M.trans_eq hdim_X.symm)]
          exact Submodule.subset_span ⟨p, rfl⟩
        have hsing : ∀ t : I_cov, ∃ c : F, ∀ v : Fin n → F, L (Pi.single t v) = c • v := fun t ↦
          linearMap_eq_smul_id_of_mem_span_singleton
            { toFun := fun v ↦ L (Pi.single t v)
              map_add' := fun v₁ v₂ ↦ by rw [Pi.single_add, map_add]
              map_smul' := fun c v ↦ by rw [Pi.single_smul, map_smul]; rfl }
            (fun v ↦ linearMap_single_mem_span_of_forall_linearIndependent hcard_lt L hL t v)
        choose c hc using hsing
        refine ⟨c, fun M hMA ↦ ?_⟩
        have hX : eπ ⟨M, hMA⟩ = ∑ t : I_cov, Pi.single t (M.row t.1) := by
          ext t j; change M t.1 j = _
          rw [Finset.sum_apply, Finset.sum_eq_single t
            (fun x _ hx ↦ by simp [hx.symm])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp
        have hrow_p : M.row p = L (eπ ⟨M, hMA⟩) := by
          change M.row p = (eπ.symm (eπ ⟨M, hMA⟩)).1.row p
          rw [eπ.symm_apply_apply]
        rw [hrow_p, hX, map_sum]
        exact Finset.sum_congr rfl fun t _ ↦ hc t (M.row t.1)
    choose c hc using hcoeff
    let vecs : I_cov → (Fin m → F) := fun t p ↦ c p t
    let U : Submodule F (Fin m → F) := Submodule.span F (Set.range vecs)
    have hA_le : A ≤ colSpaceSubmodule (n := n) U := fun M hMA j ↦ by
      have hcol : M.col j = ∑ t : I_cov, M t.1 j • vecs t := by
        ext p; simpa [Matrix.col_apply, Matrix.row_apply, vecs, Finset.sum_apply, smul_eq_mul,
          mul_comm] using congr_fun (hc p M hMA) j
      rw [hcol]; exact U.sum_mem fun t _ ↦ U.smul_mem _ (Submodule.subset_span ⟨t, rfl⟩)
    have hU_le : Module.finrank F U ≤ u :=
      (finrank_range_le_card vecs).trans (by rw [Fintype.card_coe, hcard])
    have hA_dim : Module.finrank F A = n * u := by
      rw [eπ.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, hcard, Module.finrank_fin_fun, smul_eq_mul, mul_comm]
    have hcol_dim : Module.finrank F (colSpaceSubmodule (n := n) U) = n * Module.finrank F U :=
      finrank_colSpaceSubmodule U
    have hn_pos : 0 < n := Nat.lt_of_lt_of_le hu <| by
      calc u = I_cov.card := hcard.symm
        _ ≤ Fintype.card (Fin m) := Finset.card_le_univ _
        _ = m := Fintype.card_fin m
        _ ≤ n := hmn
    have hdim_ge : n * u ≤ n * Module.finrank F U := by
      rw [← hA_dim, ← hcol_dim]; exact Submodule.finrank_mono hA_le
    have hU_eq : Module.finrank F U = u :=
      le_antisymm hU_le (Nat.le_of_mul_le_mul_left hdim_ge hn_pos)
    exact ⟨U, hU_eq, Submodule.eq_of_le_of_finrank_le hA_le (by rw [hcol_dim, hU_eq, hA_dim])⟩

/-- **Meshulam equality characterization** when `m ≤ n`: `dim_F A = n * maxRank A` holds if and
only if `A` is a column-space anticode `colSpaceSubmodule U` of column dimension `maxRank A`, or
`m = n` and `A` is a row-space anticode `rowSpaceSubmodule V` of row dimension `maxRank A`. -/
theorem finrank_eq_mul_maxRank_iff (A : Submodule F (Matrix (Fin m) (Fin n) F)) (hmn : m ≤ n) :
    Module.finrank F A = n * maxRank (A : Set (Matrix (Fin m) (Fin n) F)) ↔
      (∃ U : Submodule F (Fin m → F),
        Module.finrank F U = maxRank (A : Set (Matrix (Fin m) (Fin n) F)) ∧
          A = colSpaceSubmodule U) ∨
      (m = n ∧ ∃ V : Submodule F (Fin n → F),
        Module.finrank F V = maxRank (A : Set (Matrix (Fin m) (Fin n) F)) ∧
          A = rowSpaceSubmodule V) := by
  constructor
  · intro heq
    set u := maxRank (A : Set (Matrix (Fin m) (Fin n) F))
    obtain ⟨S, I_cov, J_cov, hScard, hcov_le, hcov_mem, hSdet⟩ := exists_meshulam_cover A
    have hsub : S ⊆ (I_cov ×ˢ (Finset.univ : Finset (Fin n))) ∪
        ((Finset.univ : Finset (Fin m)) ×ˢ J_cov) := fun p hp ↦ by
      rcases hcov_mem p hp with hi | hj
      · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩)
      · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_univ _, hj⟩)
    have hcard_union := card_union_row_col_cover I_cov J_cov
    have hS_le : S.card + I_cov.card * J_cov.card ≤ I_cov.card * n + J_cov.card * m := by
      have := Finset.card_le_card hsub; omega
    have hmul_eq : (I_cov.card + J_cov.card) * n = I_cov.card * n + J_cov.card * m +
        J_cov.card * (n - m) := by
      have h1 : J_cov.card * n = J_cov.card * m + J_cov.card * (n - m) := by
        rw [← mul_add, Nat.add_sub_cancel' hmn]
      nlinarith
    have hle_nu : (I_cov.card + J_cov.card) * n ≤ n * u := by
      rw [mul_comm n u]; exact Nat.mul_le_mul_right n hcov_le
    have hrc0 : I_cov.card * J_cov.card = 0 := by omega
    have hcnm : J_cov.card * (n - m) = 0 := by omega
    have hsum_u : I_cov.card * n + J_cov.card * m = n * u := by omega
    rcases Nat.mul_eq_zero.mp hrc0 with hr0 | hc0
    · have hI0 : I_cov = ∅ := Finset.card_eq_zero.mp hr0
      rw [hr0, zero_mul, zero_add] at hsum_u
      by_cases hc0' : J_cov.card = 0
      · rw [hc0', zero_mul] at hsum_u
        rcases Nat.mul_eq_zero.mp hsum_u.symm with hn0 | hu0
        · subst hn0; have hm0 : m = 0 := Nat.le_zero.mp hmn; subst hm0
          have hu_zero : u = 0 := by
            have := maxRank_le_min (A : Set (Matrix (Fin 0) (Fin 0) F)); omega
          refine Or.inl ⟨⊥, by rw [finrank_bot, hu_zero], ?_⟩
          rw [Subsingleton.elim A ⊥]; ext M
          simp only [Submodule.mem_bot, mem_colSpaceSubmodule]
          exact ⟨fun h j ↦ by
              have hcol : (0 : Matrix (Fin 0) (Fin 0) F).col j = 0 := rfl
              rw [h, hcol],
            fun _ ↦ Subsingleton.elim M 0⟩
        · refine Or.inl ⟨⊥, by rw [finrank_bot, hu0], ?_⟩
          have hA0 : A = ⊥ := Submodule.finrank_eq_zero.mp (by rw [heq, hu0, mul_zero])
          rw [hA0]; ext M; simp only [Submodule.mem_bot, mem_colSpaceSubmodule]
          exact ⟨fun h j ↦ by
              have hcol : (0 : Matrix (Fin m) (Fin n) F).col j = 0 := rfl
              rw [h, hcol],
            fun h ↦ by ext i j; exact congr_fun ((Submodule.mem_bot F).mp (h j)) i⟩
      · have hnm_eq : m = n := by have := (Nat.mul_eq_zero.mp hcnm).resolve_left hc0'; omega
        subst hnm_eq
        have hc_eq_u : J_cov.card = u := by
          have hn_pos : 0 < m := by
            by_contra hm0; have hm_eq : m = 0 := by omega
            have hJ0 : J_cov = ∅ :=
              Finset.eq_empty_iff_forall_notMem.mpr fun x _ ↦ Fin.elim0 (hm_eq ▸ x)
            exact hc0' (by simp [hJ0])
          rw [mul_comm m u] at hsum_u; exact Nat.eq_of_mul_eq_mul_right hn_pos hsum_u
        have hS_J : ∀ p ∈ S, p.2 ∈ J_cov := fun p hp ↦
          (hcov_mem p hp).resolve_left fun h ↦ by rw [hI0] at h; exact Finset.notMem_empty _ h
        let τ : Matrix (Fin m) (Fin m) F ≃ₗ[F] Matrix (Fin m) (Fin m) F :=
          { toFun := Matrix.transpose, invFun := Matrix.transpose,
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        let A' := A.map τ.toLinearMap
        have hA'_dim : Module.finrank F A' = m * u := by
          rw [(Submodule.equivMapOfInjective _ τ.injective A).symm.finrank_eq, heq]
        have hA'_max : maxRank (A' : Set (Matrix (Fin m) (Fin m) F)) ≤ u := by
          rw [maxRank_le_iff]; rintro _ ⟨M, hMA, rfl⟩
          change Mᵀ.rank ≤ u; rw [Matrix.rank_transpose]; exact le_maxRank_of_mem hMA
        let π' : A' →ₗ[F] (J_cov → (Fin m → F)) :=
          { toFun := fun M j i ↦ M.1 j.1 i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have hinj' : Function.Injective π' := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨M', ⟨M, hMA, rfl⟩⟩ hker
          have hM0 : M = 0 := hSdet M hMA fun p hp ↦ by
            have h0 : Mᵀ p.2 p.1 = 0 :=
              congr_fun (congr_fun (LinearMap.mem_ker.mp hker) ⟨p.2, hS_J p hp⟩) p.1
            simpa using h0
          exact Subtype.ext (by simp [hM0, τ])
        have hdim_cod : Module.finrank F (J_cov → (Fin m → F)) = m * u := by
          rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            hc_eq_u, Module.finrank_fin_fun, smul_eq_mul, mul_comm]
        have hbij' : Function.Bijective π' :=
          ⟨hinj', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (hA'_dim.trans hdim_cod.symm)).mp hinj'⟩
        obtain ⟨V, hVu, hA'V⟩ := eq_colSpaceSubmodule_of_bijective_restrictRows A' le_rfl hA'_max
          J_cov hc_eq_u hbij'
        refine Or.inr ⟨rfl, V, hVu, ?_⟩
        ext M
        have hM_iff : M ∈ A ↔ Mᵀ ∈ A' := by
          simp only [A', Submodule.mem_map]
          exact ⟨fun h ↦ ⟨M, h, rfl⟩, fun ⟨N, hN, hNT⟩ ↦ by
            have hNT' : Nᵀ = Mᵀ := hNT
            rw [← Matrix.transpose_transpose M, ← hNT', Matrix.transpose_transpose]; exact hN⟩
        rw [hM_iff, hA'V, mem_colSpaceSubmodule, mem_rowSpaceSubmodule]
        exact forall_congr' fun i ↦ by have : Mᵀ.col i = M.row i := rfl; rw [this]
    · have hJ0 : J_cov = ∅ := Finset.card_eq_zero.mp hc0
      rw [hc0, zero_mul, add_zero] at hsum_u
      have hr_eq_u : I_cov.card = u := by
        by_cases hn0 : n = 0
        · subst hn0; have hm0 : m = 0 := Nat.le_zero.mp hmn; subst hm0
          have hu0 : u = 0 := by have := maxRank_le_min (A : Set (Matrix (Fin 0) (Fin 0) F)); omega
          simp [Finset.eq_empty_iff_forall_notMem.mpr fun x _ ↦ Fin.elim0 x, hu0]
        · exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn0) (hsum_u.trans (mul_comm n u))
      have hS_I : ∀ p ∈ S, p.1 ∈ I_cov := fun p hp ↦
        (hcov_mem p hp).resolve_right fun h ↦ by rw [hJ0] at h; exact Finset.notMem_empty _ h
      let π : A →ₗ[F] (I_cov → (Fin n → F)) :=
        { toFun := fun M i j ↦ M.1 i.1 j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective π := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨M, hMA⟩ hker
        exact Subtype.ext (hSdet M hMA fun p hp ↦
          congr_fun (congr_fun (LinearMap.mem_ker.mp hker) ⟨p.1, hS_I p hp⟩) p.2)
      have hdim_cod : Module.finrank F (I_cov → (Fin n → F)) = n * u := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          hr_eq_u, Module.finrank_fin_fun, smul_eq_mul, mul_comm]
      have hbij : Function.Bijective π :=
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (heq.trans hdim_cod.symm)).mp hinj⟩
      exact Or.inl (eq_colSpaceSubmodule_of_bijective_restrictRows A hmn le_rfl I_cov hr_eq_u hbij)
  · rintro (⟨U, hU, rfl⟩ | ⟨rfl, V, hV, rfl⟩)
    · rw [finrank_colSpaceSubmodule, hU]
    · rw [finrank_rowSpaceSubmodule, hV]

end Meshulam

end RankMetric
