module

public import PaperLib.NumberTheory.DifferingDegreeForms.Defs
public import PaperLib.NumberTheory.Analytic.DifferingDegreeForms.MultilinearForms

/-!
# Discrete Coordinate Differences and Multidimensional Abel Summation

This module develops discrete mixed coordinate differences `coordDiff`, multidimensional Abel
summation over integer boxes `CircleMethod.intBoxFinset`, and uniform derivative-style bounds for
iterated coordinate differences of `x ↦ CircleMethod.stdExp (ψ x)`.

All declarations in this module are proved under standard Lean axioms.
-/

public section

open Finset

namespace PaperLib.NumberTheory.Analytic.DifferingDegreeForms

/-! ### Discrete coordinate differences and multidimensional Abel summation -/

/-- The `{0, 1}`-valued indicator vector of a coordinate subset `S : Finset (Fin n)`. -/
def indVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ℤ :=
  fun i ↦ if i ∈ S then 1 else 0

theorem indVec_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    indVec S i = if i ∈ S then 1 else 0 := by rfl

@[simp]
theorem indVec_empty {n : ℕ} : indVec (∅ : Finset (Fin n)) = 0 := by
  ext i; simp [indVec]

theorem indVec_insert {n : ℕ} {j : Fin n} {S : Finset (Fin n)} (hj : j ∉ S) :
    indVec (insert j S) = Pi.single j (1 : ℤ) + indVec S := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [indVec, hj]
  · simp [indVec, hij]

theorem indVec_union_of_disjoint {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T) :
    indVec (S ∪ T) = indVec S + indVec T := by
  ext i
  by_cases hiS : i ∈ S
  · have hiT : i ∉ T := Finset.disjoint_left.mp h hiS
    simp [indVec, hiS, hiT]
  · by_cases hiT : i ∈ T <;> simp [indVec, hiS, hiT]

/-- Iterated mixed unit coordinate forward difference over a subset `S : Finset (Fin n)`. -/
def coordDiff {n : ℕ} {M : Type*} [AddCommGroup M] (S : Finset (Fin n))
    (f : (Fin n → ℤ) → M) (x : Fin n → ℤ) : M :=
  ∑ T ∈ S.powerset, ((-1 : ℤ) ^ (#S - #T)) • f (x + indVec T)

@[simp]
theorem coordDiff_empty {n : ℕ} {M : Type*} [AddCommGroup M]
    (f : (Fin n → ℤ) → M) (x : Fin n → ℤ) :
    coordDiff ∅ f x = f x := by
  simp [coordDiff, indVec_empty]

theorem coordDiff_insert {n : ℕ} {M : Type*} [AddCommGroup M]
    {j : Fin n} {S : Finset (Fin n)} (hj : j ∉ S)
    (f : (Fin n → ℤ) → M) (x : Fin n → ℤ) :
    coordDiff (insert j S) f x =
      coordDiff S f (x + Pi.single j 1) - coordDiff S f x := by
  unfold coordDiff
  rw [powerset_insert, sum_union]
  · rw [sum_image]
    · have hcard : #(insert j S) = #S + 1 := card_insert_of_notMem hj
      have h1 : ∑ T ∈ S.powerset,
          ((-1 : ℤ) ^ (#(insert j S) - #(insert j T))) • f (x + indVec (insert j T)) =
          ∑ T ∈ S.powerset,
            ((-1 : ℤ) ^ (#S - #T)) • f (x + Pi.single j 1 + indVec T) := by
        refine sum_congr rfl fun T hT ↦ ?_
        have hjT : j ∉ T := fun h ↦ hj (mem_powerset.mp hT h)
        rw [hcard, card_insert_of_notMem hjT, Nat.add_sub_add_right, indVec_insert hjT,
          add_assoc]
      have h2 : ∑ T ∈ S.powerset,
          ((-1 : ℤ) ^ (#(insert j S) - #T)) • f (x + indVec T) =
          -(∑ T ∈ S.powerset, ((-1 : ℤ) ^ (#S - #T)) • f (x + indVec T)) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun T hT ↦ ?_
        have hle : #T ≤ #S := card_le_card (mem_powerset.mp hT)
        rw [hcard, show #S + 1 - #T = (#S - #T) + 1 by omega, pow_succ, mul_neg_one,
          neg_zsmul]
      rw [add_comm, h1, h2, ← sub_eq_add_neg]
    · intro T₁ hT₁ T₂ hT₂ heq
      have hj₁ : j ∉ T₁ := fun h ↦ hj (mem_powerset.mp hT₁ h)
      have hj₂ : j ∉ T₂ := fun h ↦ hj (mem_powerset.mp hT₂ h)
      simpa [erase_insert hj₁, erase_insert hj₂] using congrArg (fun U ↦ U.erase j) heq
  · rw [disjoint_left]
    intro T hT hT'
    rcases mem_image.mp hT' with ⟨U, _, rfl⟩
    exact hj (mem_powerset.mp hT (mem_insert_self j U))

/-- Identification of `coordDiff S` with `fwdDiffList` along the unit basis vectors in `S`. -/
theorem coordDiff_eq_fwdDiffList {n : ℕ} {M : Type*} [AddCommGroup M]
    (S : Finset (Fin n)) (f : (Fin n → ℤ) → M) (x : Fin n → ℤ) :
    coordDiff S f x = fwdDiffList (S.toList.map fun j ↦ Pi.single j (1 : ℤ)) f x := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp [coordDiff_empty, fwdDiffList_nil]
  | @insert j S hj ih =>
    have hperm : (insert j S).toList.Perm (S.toList ++ [j]) := by
      refine (List.perm_ext_iff_of_nodup (nodup_toList _) ?_).mpr fun a ↦ ?_
      · rw [List.nodup_append]
        refine ⟨nodup_toList _, List.nodup_singleton j, ?_⟩
        intro a ha b hb
        simp only [mem_toList] at ha
        simp only [List.mem_singleton] at hb
        subst hb; exact fun h ↦ hj (h ▸ ha)
      · simp [or_comm]
    rw [fwdDiffList_perm (hperm.map _), List.map_append, List.map_singleton,
      fwdDiffList_append, fwdDiffList_cons, fwdDiffList_nil, fwdDiff_def,
      coordDiff_insert hj, ih, ih]

private lemma coordDiff_sub_const {n : ℕ} {M : Type*} [AddCommGroup M]
    {S : Finset (Fin n)} (hS : S.Nonempty) (f : (Fin n → ℤ) → M) (c : M) (x : Fin n → ℤ) :
    coordDiff S (fun y ↦ f y - c) x = coordDiff S f x := by
  obtain ⟨j, hjS⟩ := hS
  rw [← insert_erase hjS, coordDiff_insert (notMem_erase j S),
    coordDiff_insert (notMem_erase j S)]
  have hsub : ∀ z : Fin n → ℤ, coordDiff (S.erase j) (fun y ↦ f y - c) z =
      coordDiff (S.erase j) f z - coordDiff (S.erase j) (fun _ ↦ c) z := fun z ↦ by
    simp only [coordDiff, zsmul_sub, sum_sub_distrib]
  rw [hsub, hsub]
  have hconst : coordDiff (S.erase j) (fun _ ↦ c) (x + Pi.single j 1) =
      coordDiff (S.erase j) (fun _ ↦ c) x := by simp [coordDiff]
  rw [hconst]
  abel

private lemma coordDiff_mul {n : ℕ} {R : Type*} [CommRing R]
    (S : Finset (Fin n)) (f₁ f₂ : (Fin n → ℤ) → R) (x : Fin n → ℤ) :
    coordDiff S (fun y ↦ f₁ y * f₂ y) x =
      ∑ T ∈ S.powerset, coordDiff T f₁ (x + indVec (S \ T)) * coordDiff (S \ T) f₂ x := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp [coordDiff_empty, indVec_empty]
  | @insert j S hj ih =>
    rw [coordDiff_insert hj, ih, ih, ← sum_sub_distrib]
    have hsplit : ∑ T ∈ S.powerset,
        (coordDiff T f₁ (x + Pi.single j 1 + indVec (S \ T)) *
          coordDiff (S \ T) f₂ (x + Pi.single j 1) -
        coordDiff T f₁ (x + indVec (S \ T)) * coordDiff (S \ T) f₂ x) =
        (∑ T ∈ S.powerset,
          coordDiff T f₁ (x + indVec (insert j S \ T)) *
            coordDiff (insert j S \ T) f₂ x) +
        (∑ T ∈ S.powerset,
          coordDiff (insert j T) f₁ (x + indVec (insert j S \ insert j T)) *
            coordDiff (insert j S \ insert j T) f₂ x) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun T hT ↦ ?_
      have hjT : j ∉ T := fun h ↦ hj (mem_powerset.mp hT h)
      have hjST : j ∉ S \ T := fun h ↦ hj (mem_sdiff.mp h).1
      have hs1 : insert j S \ T = insert j (S \ T) := by
        ext a; simp only [mem_sdiff, mem_insert]
        constructor
        · rintro ⟨rfl | haS, haT⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨haS, haT⟩
        · rintro (rfl | ⟨haS, haT⟩)
          · exact ⟨Or.inl rfl, hjT⟩
          · exact ⟨Or.inr haS, haT⟩
      have hs2 : insert j S \ insert j T = S \ T := by
        ext a; simp only [mem_sdiff, mem_insert]; constructor
        · rintro ⟨rfl | haS, hnot⟩
          · exact False.elim (hnot (Or.inl rfl))
          · exact ⟨haS, fun haT ↦ hnot (Or.inr haT)⟩
        · rintro ⟨haS, haT⟩
          refine ⟨Or.inr haS, ?_⟩
          rintro (rfl | haT')
          · exact hj haS
          · exact haT haT'
      rw [hs1, hs2, indVec_insert hjST, coordDiff_insert hjST, coordDiff_insert hjT]
      have hvec : x + (Pi.single j (1 : ℤ) + indVec (S \ T)) =
          x + Pi.single j 1 + indVec (S \ T) := (add_assoc _ _ _).symm
      have hvec2 : x + indVec (S \ T) + Pi.single j (1 : ℤ) =
          x + Pi.single j 1 + indVec (S \ T) := by abel
      rw [hvec, hvec2]
      ring
    rw [hsplit]
    symm
    rw [powerset_insert, sum_union]
    · rw [sum_image]
      intro T₁ hT₁ T₂ hT₂ heq
      have hj₁ : j ∉ T₁ := fun h ↦ hj (mem_powerset.mp hT₁ h)
      have hj₂ : j ∉ T₂ := fun h ↦ hj (mem_powerset.mp hT₂ h)
      simpa [erase_insert hj₁, erase_insert hj₂] using congrArg (fun U ↦ U.erase j) heq
    · rw [disjoint_left]
      intro T hT hT'
      rcases mem_image.mp hT' with ⟨U, _, rfl⟩
      exact hj (mem_powerset.mp hT (mem_insert_self j U))

private lemma sum_Icc_mul_eq_abel {a b : ℤ} (hab : a ≤ b) (f g : ℤ → ℂ) :
    (∑ t ∈ Icc a b, f t * g t) =
      f b * (∑ t ∈ Icc a b, g t) -
        ∑ t ∈ Ico a b, (f (t + 1) - f t) * (∑ u ∈ Icc a t, g u) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
  have hb : b = a + (k : ℤ) := by omega
  subst hb
  clear hab hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc a (a + ((k + 1 : ℕ) : ℤ)) =
        insert (a + (k : ℤ) + 1) (Icc a (a + (k : ℤ))) := by
      ext t; simp only [mem_Icc, mem_insert]; push_cast; omega
    have hIco : Ico a (a + ((k + 1 : ℕ) : ℤ)) =
        insert (a + (k : ℤ)) (Ico a (a + (k : ℤ))) := by
      ext t; simp only [mem_Ico, mem_insert]; push_cast; omega
    have hnot1 : a + (k : ℤ) + 1 ∉ Icc a (a + (k : ℤ)) := by simp
    have hnot2 : a + (k : ℤ) ∉ Ico a (a + (k : ℤ)) := by simp
    have hcast : a + ((k + 1 : ℕ) : ℤ) = a + (k : ℤ) + 1 := by push_cast; ring
    rw [hIcc, sum_insert hnot1, sum_insert hnot1, hIco, sum_insert hnot2, ih, hcast]
    ring

private lemma norm_sum_Icc_mul_le {a b : ℤ} (hab : a ≤ b) (f g : ℤ → ℂ) {P : ℝ}
    (hg : ∀ u ∈ Icc a b, ‖∑ t ∈ Icc a u, g t‖ ≤ P) :
    ‖∑ t ∈ Icc a b, f t * g t‖ ≤
      P * (‖f b‖ + ∑ t ∈ Ico a b, ‖f (t + 1) - f t‖) := by
  rw [sum_Icc_mul_eq_abel hab f g]
  have h1 : ‖f b * ∑ t ∈ Icc a b, g t‖ ≤ ‖f b‖ * P := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hg b (mem_Icc.mpr ⟨hab, le_rfl⟩)) (norm_nonneg _)
  have h2 : ‖∑ t ∈ Ico a b, (f (t + 1) - f t) * ∑ u ∈ Icc a t, g u‖ ≤
      (∑ t ∈ Ico a b, ‖f (t + 1) - f t‖) * P := by
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun t ht ↦ ?_
    rw [norm_mul]
    have ht' : t ∈ Icc a b := mem_Icc.mpr ⟨(mem_Ico.mp ht).1, (mem_Ico.mp ht).2.le⟩
    exact mul_le_mul_of_nonneg_left (hg t ht') (norm_nonneg _)
  have htri := norm_sub_le (f b * ∑ t ∈ Icc a b, g t)
    (∑ t ∈ Ico a b, (f (t + 1) - f t) * ∑ u ∈ Icc a t, g u)
  linarith

/-- Boundary face of `intBoxFinset n A B` indexed by active differencing coordinates `S`. -/
def edgeBox {n : ℕ} (A B : Fin n → ℤ) (S : Finset (Fin n)) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i : Fin n ↦ if i ∈ S then Ico (A i) (B i) else {B i}

theorem edgeBox_subset_intBox {n : ℕ} {A B : Fin n → ℤ} (hAB : ∀ i, A i ≤ B i)
    (S : Finset (Fin n)) : edgeBox A B S ⊆ CircleMethod.intBoxFinset n A B := by
  intro x hx
  rw [CircleMethod.mem_intBoxFinset_iff]
  rw [edgeBox, Fintype.mem_piFinset] at hx
  intro i
  have hxi := hx i
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, mem_Ico] at hxi
    exact ⟨hxi.1, hxi.2.le⟩
  · simp only [hi, ↓reduceIte, mem_singleton] at hxi
    rw [hxi]
    exact ⟨hAB i, le_rfl⟩

theorem card_edgeBox_le {n : ℕ} {A B : Fin n → ℤ} {X : ℝ} (hX : 0 ≤ X)
    (hAB : ∀ i, -X ≤ (A i : ℝ) ∧ (B i : ℝ) ≤ X) (S : Finset (Fin n)) :
    (#(edgeBox A B S) : ℝ) ≤ (2 * X) ^ #S := by
  rw [edgeBox, Fintype.card_piFinset, Nat.cast_prod]
  have hfac : ∀ i : Fin n, (#(if i ∈ S then Ico (A i) (B i) else {B i}) : ℝ) ≤
      if i ∈ S then 2 * X else 1 := fun i ↦ by
    split_ifs with hi
    · rw [Int.card_Ico]
      by_cases hle : A i ≤ B i
      · have hcast : ((B i - A i).toNat : ℝ) = (B i : ℝ) - (A i : ℝ) := by
          have : 0 ≤ B i - A i := by omega
          exact_mod_cast Int.toNat_of_nonneg this
        rw [hcast]
        linarith [(hAB i).1, (hAB i).2]
      · have : (B i - A i).toNat = 0 := by omega
        rw [this, Nat.cast_zero]; linarith
    · simp
  refine (Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) (fun i _ ↦ hfac i)).trans_eq ?_
  rw [prod_ite, prod_const, prod_const_one, mul_one]
  congr 1
  simp

private lemma coordDiff_snoc_castSucc {n : ℕ} {M : Type*} [AddCommGroup M]
    (S : Finset (Fin n)) (f : (Fin (n + 1) → ℤ) → M) (y : Fin n → ℤ) (t : ℤ) :
    coordDiff S (fun z ↦ f (Fin.snoc z t)) y =
      coordDiff (S.map Fin.castSuccEmb) f (Fin.snoc y t) := by
  induction S using Finset.induction_on generalizing y with
  | empty => simp [coordDiff_empty]
  | @insert j S hj ih =>
    have hj' : Fin.castSucc j ∉ S.map Fin.castSuccEmb := by simp [hj]
    rw [map_insert, Fin.castSuccEmb_apply, coordDiff_insert hj, coordDiff_insert hj', ih, ih]
    have hsnoc : Fin.snoc (y + Pi.single j (1 : ℤ)) t =
        Fin.snoc y t + Pi.single (M := fun _ : Fin (n + 1) ↦ ℤ) (Fin.castSucc j) (1 : ℤ) := by
      ext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp
      · simp only [Fin.snoc_castSucc, Pi.add_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij,
            Pi.single_eq_of_ne ((Fin.castSucc_injective n).ne hij)]
    rw [hsnoc]

/-- Multidimensional Abel summation bound over `CircleMethod.intBoxFinset n A B`. -/
theorem norm_sum_intBoxFinset_mul_prod_le :
    ∀ {n : ℕ} {A B : Fin n → ℤ} (_hAB : ∀ i, A i ≤ B i)
      (f : (Fin n → ℤ) → ℂ) (g : Fin n → ℤ → ℂ) (P : Fin n → ℝ),
      (∀ i, 0 ≤ P i) →
      (∀ i, ∀ u ∈ Icc (A i) (B i), ‖∑ t ∈ Icc (A i) u, g i t‖ ≤ P i) →
      ‖∑ x ∈ CircleMethod.intBoxFinset n A B, f x * ∏ i : Fin n, g i (x i)‖ ≤
        (∏ i : Fin n, P i) *
          ∑ S : Finset (Fin n), ∑ x ∈ edgeBox A B S, ‖coordDiff S f x‖
  | 0, A, B, _, f, g, P, _, _ => by
    have huniv : CircleMethod.intBoxFinset 0 A B = {Fin.elim0} := by
      ext x; simp [CircleMethod.mem_intBoxFinset_iff, eq_iff_true_of_subsingleton]
    have hedge : edgeBox A B (∅ : Finset (Fin 0)) = {Fin.elim0} := by
      ext x; simp [edgeBox, eq_iff_true_of_subsingleton]
    have hpow : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [mem_univ, mem_singleton, true_iff]; exact Finset.eq_empty_of_isEmpty S
    rw [huniv, sum_singleton, hpow, sum_singleton, hedge, sum_singleton,
      Fin.prod_univ_zero, Fin.prod_univ_zero, mul_one, one_mul, coordDiff_empty]
  | n + 1, A, B, hAB, f, g, P, hP, hg => by
    let A' : Fin n → ℤ := fun i ↦ A (Fin.castSucc i)
    let B' : Fin n → ℤ := fun i ↦ B (Fin.castSucc i)
    let g' : Fin n → ℤ → ℂ := fun i ↦ g (Fin.castSucc i)
    let P' : Fin n → ℝ := fun i ↦ P (Fin.castSucc i)
    let F : ℤ → ℂ := fun t ↦
      ∑ y ∈ CircleMethod.intBoxFinset n A' B', f (Fin.snoc y t) * ∏ i : Fin n, g' i (y i)
    let eSnoc : ((Fin n → ℤ) × ℤ) ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2
        invFun := fun x ↦ (fun i ↦ x (Fin.castSucc i), x (Fin.last n))
        left_inv := fun ⟨y, t⟩ ↦ by ext i <;> simp
        right_inv := fun x ↦ by
          ext k
          refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp }
    have heSnoc_app : ∀ p : (Fin n → ℤ) × ℤ, eSnoc p = Fin.snoc p.1 p.2 := fun _ ↦ rfl
    have hsum_split : (∑ x ∈ CircleMethod.intBoxFinset (n + 1) A B,
        f x * ∏ i : Fin (n + 1), g i (x i)) =
        ∑ t ∈ Icc (A (Fin.last n)) (B (Fin.last n)), F t * g (Fin.last n) t := by
      have hbox : CircleMethod.intBoxFinset (n + 1) A B =
          (CircleMethod.intBoxFinset n A' B' ×ˢ Icc (A (Fin.last n)) (B (Fin.last n))).map
            eSnoc.toEmbedding := by
        ext x
        simp only [CircleMethod.mem_intBoxFinset_iff, mem_map, mem_product, mem_Icc,
          Equiv.toEmbedding_apply, heSnoc_app]
        constructor
        · intro hx
          refine ⟨(fun i ↦ x (Fin.castSucc i), x (Fin.last n)),
            ⟨fun i ↦ hx (Fin.castSucc i), hx (Fin.last n)⟩, eSnoc.right_inv x⟩
        · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ k
          refine Fin.lastCases ?_ (fun i ↦ ?_) k
          · simpa using ht
          · simpa [A', B'] using hy i
      rw [hbox, sum_map, sum_product, sum_comm]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [sum_mul]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [Equiv.toEmbedding_apply, heSnoc_app, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, g']
      ring
    rw [hsum_split]
    have h1d := norm_sum_Icc_mul_le (hAB (Fin.last n)) F (g (Fin.last n)) (hg (Fin.last n))
    have hih_end : ‖F (B (Fin.last n))‖ ≤ (∏ i : Fin n, P' i) *
        ∑ S' : Finset (Fin n), ∑ y ∈ edgeBox A' B' S',
          ‖coordDiff S' (fun z ↦ f (Fin.snoc z (B (Fin.last n)))) y‖ :=
      norm_sum_intBoxFinset_mul_prod_le (fun i ↦ hAB (Fin.castSucc i))
        (fun z ↦ f (Fin.snoc z (B (Fin.last n)))) g' P'
        (fun i ↦ hP (Fin.castSucc i)) (fun i ↦ hg (Fin.castSucc i))
    have hih_step : ∀ t ∈ Ico (A (Fin.last n)) (B (Fin.last n)),
        ‖F (t + 1) - F t‖ ≤ (∏ i : Fin n, P' i) *
          ∑ S' : Finset (Fin n), ∑ y ∈ edgeBox A' B' S',
            ‖coordDiff S' (fun z ↦ f (Fin.snoc z (t + 1)) - f (Fin.snoc z t)) y‖ :=
      fun t _ ↦ by
        have hdiff : F (t + 1) - F t = ∑ y ∈ CircleMethod.intBoxFinset n A' B',
            (f (Fin.snoc y (t + 1)) - f (Fin.snoc y t)) * ∏ i : Fin n, g' i (y i) := by
          dsimp [F]
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun y _ ↦ by ring
        rw [hdiff]
        exact norm_sum_intBoxFinset_mul_prod_le (fun i ↦ hAB (Fin.castSucc i))
          (fun z ↦ f (Fin.snoc z (t + 1)) - f (Fin.snoc z t)) g' P'
          (fun i ↦ hP (Fin.castSucc i)) (fun i ↦ hg (Fin.castSucc i))
    have hcomb : ‖F (B (Fin.last n))‖ +
        ∑ t ∈ Ico (A (Fin.last n)) (B (Fin.last n)), ‖F (t + 1) - F t‖ ≤
        (∏ i : Fin n, P' i) *
          ∑ S : Finset (Fin (n + 1)), ∑ x ∈ edgeBox A B S, ‖coordDiff S f x‖ := by
      have hstep_sum := sum_le_sum hih_step
      rw [← mul_sum] at hstep_sum
      refine (add_le_add hih_end hstep_sum).trans_eq ?_
      rw [← mul_add]
      congr 1
      let S_no : Finset (Finset (Fin (n + 1))) :=
        Finset.univ.filter fun S ↦ Fin.last n ∉ S
      let S_yes : Finset (Finset (Fin (n + 1))) :=
        Finset.univ.filter fun S ↦ Fin.last n ∈ S
      have hpart : (∑ S : Finset (Fin (n + 1)), ∑ x ∈ edgeBox A B S, ‖coordDiff S f x‖) =
          (∑ S ∈ S_no, ∑ x ∈ edgeBox A B S, ‖coordDiff S f x‖) +
          (∑ S ∈ S_yes, ∑ x ∈ edgeBox A B S, ‖coordDiff S f x‖) := by
        rw [← sum_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
        congr 1
        ext S
        simp only [mem_union, mem_filter, mem_univ, true_and]
        tauto
      rw [hpart]
      congr 1
      · have hSno : S_no = Finset.univ.image (fun S' : Finset (Fin n) ↦
            S'.map Fin.castSuccEmb) := by
          ext S
          simp only [S_no, mem_filter, mem_univ, true_and, mem_image]
          constructor
          · intro hnot
            refine ⟨S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn, ?_⟩
            ext k
            refine Fin.lastCases ?_ (fun i ↦ ?_) k
            · simp [hnot]
            · simp
          · rintro ⟨S', rfl⟩
            simp
        rw [hSno, sum_image]
        · refine sum_congr rfl fun S' _ ↦ ?_
          have he0_inj : Function.Injective (fun y : Fin n → ℤ ↦
              Fin.snoc (α := fun _ ↦ ℤ) y (B (Fin.last n))) := fun y₁ y₂ h ↦ by
            ext i; simpa using congrFun h (Fin.castSucc i)
          let e0 : (Fin n → ℤ) ↪ (Fin (n + 1) → ℤ) :=
            ⟨fun y ↦ Fin.snoc (α := fun _ ↦ ℤ) y (B (Fin.last n)), he0_inj⟩
          have he0_app : ∀ y, e0 y = Fin.snoc y (B (Fin.last n)) := fun _ ↦ rfl
          have hedge0 : edgeBox A B (S'.map Fin.castSuccEmb) = (edgeBox A' B' S').map e0 := by
            ext x
            simp only [edgeBox, Fintype.mem_piFinset, mem_map, he0_app]
            constructor
            · intro hx
              refine ⟨fun i ↦ x (Fin.castSucc i), fun i ↦ ?_, ?_⟩
              · simpa [A', B'] using hx (Fin.castSucc i)
              · ext k
                refine Fin.lastCases ?_ (fun i ↦ ?_) k
                · have hxl := hx (Fin.last n)
                  simp only [Fin.castSuccEmb_apply, Fin.castSucc_ne_last, and_false,
                    exists_false, ↓reduceIte, mem_singleton] at hxl
                  simpa using hxl.symm
                · simp
            · rintro ⟨y, hy, rfl⟩ k
              refine Fin.lastCases ?_ (fun i ↦ ?_) k
              · simp
              · simpa [A', B'] using hy i
          rw [hedge0, sum_map]
          refine sum_congr rfl fun y _ ↦ ?_
          rw [he0_app, coordDiff_snoc_castSucc]
        · intro S₁ _ S₂ _ h
          exact Finset.map_injective Fin.castSuccEmb h
      · rw [sum_comm]
        have hSyes : S_yes = Finset.univ.image (fun S' : Finset (Fin n) ↦
            insert (Fin.last n) (S'.map Fin.castSuccEmb)) := by
          ext S
          simp only [S_yes, mem_filter, mem_univ, true_and, mem_image]
          constructor
          · intro hmem
            refine ⟨(S.erase (Fin.last n)).preimage Fin.castSucc
              (Fin.castSucc_injective n).injOn, ?_⟩
            ext k
            refine Fin.lastCases ?_ (fun i ↦ ?_) k
            · simp [hmem]
            · simp [Fin.castSucc_ne_last]
          · rintro ⟨S', rfl⟩
            simp
        rw [hSyes, sum_image]
        · refine sum_congr rfl fun S' _ ↦ ?_
          rw [sum_comm]
          have hedge1 : edgeBox A B (insert (Fin.last n) (S'.map Fin.castSuccEmb)) =
              (edgeBox A' B' S' ×ˢ Ico (A (Fin.last n)) (B (Fin.last n))).map
                eSnoc.toEmbedding := by
            ext x
            simp only [edgeBox, Fintype.mem_piFinset, mem_map, mem_product,
              Equiv.toEmbedding_apply, heSnoc_app]
            constructor
            · intro hx
              refine ⟨(fun i ↦ x (Fin.castSucc i), x (Fin.last n)),
                ⟨fun i ↦ ?_, ?_⟩, eSnoc.right_inv x⟩
              · simpa [A', B', Fin.castSucc_ne_last] using hx (Fin.castSucc i)
              · simpa using hx (Fin.last n)
            · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ k
              refine Fin.lastCases ?_ (fun i ↦ ?_) k
              · simpa using ht
              · simpa [A', B', Fin.castSucc_ne_last] using hy i
          rw [hedge1, sum_map, sum_product]
          refine sum_congr rfl fun y _ ↦ sum_congr rfl fun t _ ↦ ?_
          change ‖coordDiff S' (fun z ↦ f (Fin.snoc z (t + 1)) - f (Fin.snoc z t)) y‖ =
            ‖coordDiff (insert (Fin.last n) (S'.map Fin.castSuccEmb)) f (Fin.snoc y t)‖
          have hnot : Fin.last n ∉ S'.map Fin.castSuccEmb := by simp
          rw [coordDiff_insert hnot]
          have hsnoc1 : Fin.snoc y t +
              Pi.single (M := fun _ : Fin (n + 1) ↦ ℤ) (Fin.last n) (1 : ℤ) =
              Fin.snoc y (t + 1) := by
            ext k
            refine Fin.lastCases ?_ (fun i ↦ ?_) k
            · simp
            · simp
          rw [hsnoc1, ← coordDiff_snoc_castSucc, ← coordDiff_snoc_castSucc]
          congr 1
          simp only [coordDiff, zsmul_sub, sum_sub_distrib]
        · intro S₁ _ S₂ _ h
          have hnot1 : Fin.last n ∉ S₁.map Fin.castSuccEmb := by simp
          have hnot2 : Fin.last n ∉ S₂.map Fin.castSuccEmb := by simp
          have her := congrArg (fun U ↦ U.erase (Fin.last n)) h
          rw [erase_insert hnot1, erase_insert hnot2] at her
          exact Finset.map_injective Fin.castSuccEmb her
    calc
      ‖∑ t ∈ Icc (A (Fin.last n)) (B (Fin.last n)), F t * g (Fin.last n) t‖ ≤
          P (Fin.last n) * (‖F (B (Fin.last n))‖ +
            ∑ t ∈ Ico (A (Fin.last n)) (B (Fin.last n)), ‖F (t + 1) - F t‖) := h1d
      _ ≤ P (Fin.last n) * ((∏ i : Fin n, P' i) *
            ∑ S : Finset (Fin (n + 1)), ∑ x ∈ edgeBox A B S, ‖coordDiff S f x‖) :=
          mul_le_mul_of_nonneg_left hcomb (hP (Fin.last n))
      _ = (∏ i : Fin (n + 1), P i) *
            ∑ S : Finset (Fin (n + 1)), ∑ x ∈ edgeBox A B S, ‖coordDiff S f x‖ := by
          rw [Fin.prod_univ_castSucc]; dsimp [P']; ring

/-! ### Coordinate differences of `CircleMethod.stdExp ∘ ψ` -/

/-- Recursive constant bounding iterated coordinate differences of `CircleMethod.stdExp ∘ ψ`. -/
noncomputable def expDiffConst : ℕ → ℝ → ℝ
  | 0, _ => 1
  | s + 1, K => (2 : ℝ) ^ s * (2 * Real.pi + 1) * K * (expDiffConst s K) ^ 2

theorem one_le_expDiffConst (s : ℕ) {K : ℝ} (hK : 1 ≤ K) : 1 ≤ expDiffConst s K := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    simp only [expDiffConst]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ 2 * Real.pi + 1 := by linarith [Real.pi_pos]
    have h3 : (1 : ℝ) ≤ (expDiffConst s K) ^ 2 := one_le_pow₀ ih
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) hK) h3

private lemma expDiffConst_mono_left {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) {K : ℝ} (hK : 1 ≤ K) :
    expDiffConst s₁ K ≤ expDiffConst s₂ K := by
  induction hs with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    simp only [expDiffConst]
    have hge1 : 1 ≤ expDiffConst m K := one_le_expDiffConst m hK
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m * (2 * Real.pi + 1) * K :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (by linarith [Real.pi_pos])) hK
    have hsq : expDiffConst m K ≤ (expDiffConst m K) ^ 2 := by nlinarith
    nlinarith

private lemma expDiffConst_mono_right (s : ℕ) {K₁ K₂ : ℝ} (hK₁ : 1 ≤ K₁) (hK : K₁ ≤ K₂) :
    expDiffConst s K₁ ≤ expDiffConst s K₂ := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    simp only [expDiffConst]
    have hge1 : 0 ≤ expDiffConst s K₁ := zero_le_one.trans (one_le_expDiffConst s hK₁)
    have hsq : (expDiffConst s K₁) ^ 2 ≤ (expDiffConst s K₂) ^ 2 := by nlinarith
    have hpi : 0 ≤ 2 * Real.pi + 1 := by linarith [Real.pi_pos]
    have h1 : (2 : ℝ) ^ s * (2 * Real.pi + 1) * K₁ ≤
        (2 : ℝ) ^ s * (2 * Real.pi + 1) * K₂ :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    have h1_nn : 0 ≤ (2 : ℝ) ^ s * (2 * Real.pi + 1) * K₂ := by
      have : 0 ≤ K₂ := by linarith
      positivity
    exact mul_le_mul h1 hsq (sq_nonneg _) h1_nn

private lemma norm_coordDiff_stdExp_le_aux {n : ℕ} :
    ∀ (s : ℕ) (S : Finset (Fin n)), #S = s →
      ∀ (ψ : (Fin n → ℤ) → ℝ) (x : Fin n → ℤ) {A R : ℝ},
        0 ≤ A → 1 ≤ R →
        (∀ T ⊆ S, T.Nonempty → ∀ U ⊆ S, Disjoint T U →
          |coordDiff T ψ (x + indVec U)| ≤ A * R ^ (-(#T : ℝ))) →
        ‖coordDiff S (fun y ↦ CircleMethod.stdExp (ψ y)) x‖ ≤
          (if s = 0 then 1 else expDiffConst s (max 1 A) * A) * R ^ (-(s : ℝ)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro S hcard ψ x A R hA hR hψ
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · have hS0 : S = ∅ := card_eq_zero.mp hcard
      subst hS0
      simp [coordDiff_empty, CircleMethod.norm_stdExp]
    · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hSne : S.Nonempty := card_pos.mp (by omega)
      obtain ⟨j, hjS⟩ := hSne
      let S' : Finset (Fin n) := S.erase j
      have hj' : j ∉ S' := notMem_erase j S
      have hS_eq : insert j S' = S := insert_erase hjS
      have hcard' : #S' = s' := by
        have h1 : #S' = #S - 1 := card_erase_of_mem hjS
        omega
      have hstep : coordDiff S (fun y ↦ CircleMethod.stdExp (ψ y)) x =
          coordDiff S' (fun y ↦ CircleMethod.stdExp (ψ y) *
            (CircleMethod.stdExp (fwdDiff (Pi.single j 1) ψ y) - 1)) x := by
        rw [← hS_eq, coordDiff_insert hj']
        have hfn : ∀ z : Fin n → ℤ,
            CircleMethod.stdExp (ψ (z + Pi.single j 1)) - CircleMethod.stdExp (ψ z) =
              CircleMethod.stdExp (ψ z) *
                (CircleMethod.stdExp (fwdDiff (Pi.single j 1) ψ z) - 1) := fun z ↦ by
          rw [mul_sub, mul_one, ← CircleMethod.stdExp_add, fwdDiff_def]
          congr 2; ring
        have hdiff : ∀ z,
            coordDiff S' (fun y ↦ CircleMethod.stdExp (ψ (y + Pi.single j 1))) z -
            coordDiff S' (fun y ↦ CircleMethod.stdExp (ψ y)) z =
            coordDiff S' (fun y ↦ CircleMethod.stdExp (ψ (y + Pi.single j 1)) -
              CircleMethod.stdExp (ψ y)) z := fun z ↦ by
          simp only [coordDiff, zsmul_sub, sum_sub_distrib]
        have hshift : coordDiff S' (fun y ↦ CircleMethod.stdExp (ψ y))
              (x + Pi.single j 1) =
            coordDiff S' (fun y ↦ CircleMethod.stdExp (ψ (y + Pi.single j 1))) x := by
          simp only [coordDiff]
          refine sum_congr rfl fun T _ ↦ ?_
          congr 2; abel_nf
        rw [hshift, hdiff]
        congr 1; funext z; exact hfn z
      rw [hstep, coordDiff_mul]
      let K : ℝ := max 1 A
      have hK1 : 1 ≤ K := le_max_left _ _
      have hAK : A ≤ K := le_max_right _ _
      have hE1 : 1 ≤ expDiffConst s' K := one_le_expDiffConst s' hK1
      have hK_nn : 0 ≤ K := by linarith
      have hE_nn : 0 ≤ expDiffConst s' K := by linarith
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ T ∈ S'.powerset,
          ‖coordDiff T (fun y ↦ CircleMethod.stdExp (ψ y)) (x + indVec (S' \ T)) *
            coordDiff (S' \ T) (fun y ↦
              CircleMethod.stdExp (fwdDiff (Pi.single j 1) ψ y) - 1) x‖ ≤
            (2 * Real.pi + 1) * K * (expDiffConst s' K) ^ 2 * A *
              R ^ (-((s' + 1 : ℕ) : ℝ)) := by
        intro T hT
        rw [norm_mul]
        have hTS' : T ⊆ S' := mem_powerset.mp hT
        have hTS : T ⊆ S := hTS'.trans (erase_subset j S)
        have hST_sub : S' \ T ⊆ S := sdiff_subset.trans (erase_subset j S)
        have hT_le : #T ≤ s' := hcard' ▸ card_le_card hTS'
        have hT_lt : #T < s' + 1 := by omega
        have h1 := ih #T hT_lt T rfl ψ (x + indVec (S' \ T)) hA hR
          (fun T₁ hT₁ hT₁ne U₁ hU₁ hdisj ↦ by
            have hdisj2 : Disjoint (S' \ T) U₁ :=
              disjoint_sdiff_self_left.mono_right hU₁
            rw [add_assoc, ← indVec_union_of_disjoint hdisj2]
            refine hψ T₁ (hT₁.trans hTS) hT₁ne ((S' \ T) ∪ U₁)
              (union_subset hST_sub (hU₁.trans hTS)) ?_
            rw [disjoint_union_right]
            exact ⟨disjoint_sdiff_self_right.mono_left hT₁, hdisj⟩)
        let U : Finset (Fin n) := S' \ T
        have hcard_TU : #T + #U = s' := by
          rw [← hcard', add_comm]; exact card_sdiff_add_card_eq_card hTS'
        have hRpos : 0 < R := zero_lt_one.trans_le hR
        by_cases hU0 : U = ∅
        · have hTs' : #T = s' := by
            rw [show #U = 0 from card_eq_zero.mpr hU0, add_zero] at hcard_TU
            exact hcard_TU
          have h2 : ‖coordDiff U (fun y ↦
              CircleMethod.stdExp (fwdDiff (Pi.single j 1) ψ y) - 1) x‖ ≤
              2 * Real.pi * A * R ^ (-(1 : ℝ)) := by
            rw [hU0, coordDiff_empty, ← CircleMethod.stdExp_zero]
            refine (CircleMethod.norm_stdExp_sub_stdExp_le _ _).trans ?_
            rw [sub_zero]
            have hsing : fwdDiff (Pi.single j 1) ψ x = coordDiff {j} ψ x := by
              rw [← insert_empty_eq j, coordDiff_insert (notMem_empty j), coordDiff_empty,
                coordDiff_empty, fwdDiff_def]
            rw [hsing]
            have hbj := hψ {j} (singleton_subset_iff.mpr hjS) (singleton_nonempty j) ∅
              (empty_subset S) (disjoint_empty_right _)
            rw [indVec_empty, add_zero, card_singleton, Nat.cast_one] at hbj
            calc 2 * Real.pi * |coordDiff {j} ψ x|
                ≤ 2 * Real.pi * (A * R ^ (-(1 : ℝ))) :=
                  mul_le_mul_of_nonneg_left hbj (by positivity)
              _ = 2 * Real.pi * A * R ^ (-(1 : ℝ)) := by ring
          have h1' : ‖coordDiff T (fun y ↦ CircleMethod.stdExp (ψ y)) (x + indVec U)‖ ≤
              expDiffConst s' K * K * R ^ (-(s' : ℝ)) := by
            rw [hTs'] at h1
            refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
            split_ifs with hs0
            · subst hs0; simp only [expDiffConst, one_mul]; exact hK1
            · exact mul_le_mul_of_nonneg_left hAK hE_nn
          have hmul := mul_le_mul h1' h2 (norm_nonneg _) (by positivity)
          refine hmul.trans ?_
          have hpow : R ^ (-(s' : ℝ)) * R ^ (-(1 : ℝ)) = R ^ (-((s' + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hRpos]; congr 1; push_cast; ring
          calc expDiffConst s' K * K * R ^ (-(s' : ℝ)) *
                (2 * Real.pi * A * R ^ (-(1 : ℝ)))
              = (2 * Real.pi) * K * expDiffConst s' K * A *
                  R ^ (-((s' + 1 : ℕ) : ℝ)) := by rw [← hpow]; ring
            _ ≤ (2 * Real.pi + 1) * K * (expDiffConst s' K) ^ 2 * A *
                  R ^ (-((s' + 1 : ℕ) : ℝ)) := by
                have hsq : expDiffConst s' K ≤ (expDiffConst s' K) ^ 2 := by nlinarith
                have hcoeff : (2 * Real.pi) * K * expDiffConst s' K ≤
                    (2 * Real.pi + 1) * K * (expDiffConst s' K) ^ 2 := by
                  have hpi : 2 * Real.pi ≤ 2 * Real.pi + 1 := by linarith
                  nlinarith [mul_le_mul hpi hsq hE_nn (by linarith [Real.pi_pos])]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcoeff hA) (by positivity)
        · have hUne : U.Nonempty := nonempty_iff_ne_empty.mpr hU0
          have hU_le : #U ≤ s' := by omega
          have hU_lt : #U < s' + 1 := by omega
          have hU_pos : #U ≠ 0 := (card_pos.mpr hUne).ne'
          rw [coordDiff_sub_const hUne]
          let φ : (Fin n → ℤ) → ℝ := fwdDiff (Pi.single j 1) ψ
          have hA' : 0 ≤ A * R ^ (-(1 : ℝ)) := by positivity
          have h2 := ih #U hU_lt U rfl φ x hA' hR (fun V hV hVne W hW hdisj ↦ by
            have hjV : j ∉ V := fun h ↦ hj' ((hV.trans sdiff_subset) h)
            have hco : coordDiff V φ (x + indVec W) =
                coordDiff (insert j V) ψ (x + indVec W) := by
              rw [coordDiff_insert hjV]
              simp only [coordDiff, φ, fwdDiff_def, zsmul_sub, sum_sub_distrib]
              congr 1
              refine sum_congr rfl fun T' _ ↦ ?_
              congr 2; abel_nf
            rw [hco]
            have hsubV : insert j V ⊆ S := insert_subset hjS (hV.trans hST_sub)
            have hsubW : W ⊆ S := hW.trans hST_sub
            have hdisj' : Disjoint (insert j V) W := by
              rw [disjoint_insert_left]
              exact ⟨fun h ↦ hj' ((hW.trans sdiff_subset) h), hdisj⟩
            have hb := hψ (insert j V) hsubV (insert_nonempty j V) W hsubW hdisj'
            refine hb.trans_eq ?_
            rw [card_insert_of_notMem hjV, mul_assoc, ← Real.rpow_add hRpos]
            congr 2; push_cast; ring)
          simp only [hU_pos, ↓reduceIte] at h2
          have hA'le : A * R ^ (-(1 : ℝ)) ≤ A := by
            have hRinv : R ^ (-(1 : ℝ)) ≤ 1 := by
              rw [Real.rpow_neg_one]; exact inv_le_one_of_one_le₀ hR
            nlinarith
          have hK'le : max 1 (A * R ^ (-(1 : ℝ))) ≤ K := max_le_max_left 1 hA'le
          have hE2 : expDiffConst #U (max 1 (A * R ^ (-(1 : ℝ)))) ≤ expDiffConst s' K :=
            (expDiffConst_mono_left hU_le (le_max_left _ _)).trans
              (expDiffConst_mono_right s' (le_max_left _ _) hK'le)
          have h2' : ‖coordDiff U (fun y ↦ CircleMethod.stdExp (φ y)) x‖ ≤
              expDiffConst s' K * A * R ^ (-((#U + 1 : ℕ) : ℝ)) := by
            refine h2.trans ?_
            have hpow : A * R ^ (-(1 : ℝ)) * R ^ (-(#U : ℝ)) =
                A * R ^ (-((#U + 1 : ℕ) : ℝ)) := by
              rw [mul_assoc, ← Real.rpow_add hRpos]; congr 2; push_cast; ring
            rw [mul_assoc, hpow, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hE2 hA) (by positivity)
          have h1' : ‖coordDiff T (fun y ↦ CircleMethod.stdExp (ψ y)) (x + indVec U)‖ ≤
              expDiffConst s' K * K * R ^ (-(#T : ℝ)) := by
            refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
            split_ifs with hT0
            · nlinarith
            · have hET : expDiffConst #T K ≤ expDiffConst s' K :=
                expDiffConst_mono_left hT_le hK1
              exact mul_le_mul hET hAK hA hE_nn
          have hmul := mul_le_mul h1' h2' (norm_nonneg _) (by positivity)
          refine hmul.trans ?_
          have hpow : R ^ (-(#T : ℝ)) * R ^ (-((#U + 1 : ℕ) : ℝ)) =
              R ^ (-((s' + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hRpos]; congr 1
            have : (#T : ℝ) + (#U : ℝ) = (s' : ℝ) := by exact_mod_cast hcard_TU
            push_cast; linarith
          calc expDiffConst s' K * K * R ^ (-(#T : ℝ)) *
                (expDiffConst s' K * A * R ^ (-((#U + 1 : ℕ) : ℝ)))
              = 1 * K * (expDiffConst s' K) ^ 2 * A * R ^ (-((s' + 1 : ℕ) : ℝ)) := by
                rw [← hpow]; ring
            _ ≤ (2 * Real.pi + 1) * K * (expDiffConst s' K) ^ 2 * A *
                  R ^ (-((s' + 1 : ℕ) : ℝ)) := by
                have h1pi : (1 : ℝ) ≤ 2 * Real.pi + 1 := by linarith [Real.pi_pos]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right h1pi hK_nn) (sq_nonneg _)) hA)
                  (by positivity)
      calc
        ∑ T ∈ S'.powerset,
            ‖coordDiff T (fun y ↦ CircleMethod.stdExp (ψ y)) (x + indVec (S' \ T)) *
              coordDiff (S' \ T) (fun y ↦
                CircleMethod.stdExp (fwdDiff (Pi.single j 1) ψ y) - 1) x‖ ≤
            ∑ _T ∈ S'.powerset,
              (2 * Real.pi + 1) * K * (expDiffConst s' K) ^ 2 * A *
                R ^ (-((s' + 1 : ℕ) : ℝ)) := sum_le_sum hterm
        _ = expDiffConst (s' + 1) K * A * R ^ (-((s' + 1 : ℕ) : ℝ)) := by
          rw [sum_const, card_powerset, hcard', nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          simp only [expDiffConst]; ring

/-- Uniform bound for mixed coordinate differences of `CircleMethod.stdExp ∘ ψ`. -/
theorem norm_coordDiff_stdExp_le {n : ℕ} (S : Finset (Fin n))
    (ψ : (Fin n → ℤ) → ℝ) (x : Fin n → ℤ) {A R : ℝ} (hA : 0 ≤ A) (hR : 1 ≤ R)
    (hψ : ∀ T ⊆ S, T.Nonempty → ∀ U ⊆ S, Disjoint T U →
      |coordDiff T ψ (x + indVec U)| ≤ A * R ^ (-(#T : ℝ))) :
    ‖coordDiff S (fun y ↦ CircleMethod.stdExp (ψ y)) x‖ ≤
      expDiffConst n (max 1 A) * max 1 A * R ^ (-(#S : ℝ)) := by
  have hle := norm_coordDiff_stdExp_le_aux #S S rfl ψ x hA hR hψ
  refine hle.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hK1 : 1 ≤ max 1 A := le_max_left _ _
  have hS_le : #S ≤ n := by simpa using card_le_univ S
  have hE1 : 1 ≤ expDiffConst n (max 1 A) := one_le_expDiffConst n hK1
  split_ifs with hs0
  · nlinarith
  · exact mul_le_mul (expDiffConst_mono_left hS_le hK1) (le_max_right _ _) hA (by linarith)

end PaperLib.NumberTheory.Analytic.DifferingDegreeForms
