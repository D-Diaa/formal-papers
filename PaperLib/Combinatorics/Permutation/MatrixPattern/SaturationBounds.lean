module

public import PaperLib.Combinatorics.Permutation.MatrixPattern.Basic

/-!
# Saturation Bounds, Empty-Line Duplication, and Witnesses

General saturation bounds and structural characterizations for `0`-`1` matrix patterns: greedy
saturation extension (`exists_isSaturated_ge`), nonemptiness of saturation weight sets
(`satSet_nonempty`), equivalence between two-sided witnesses and explicit witnesses
(`exists_isExplicitWitness_of_isWitness`), empty-row and empty-column duplication (`dupRow`,
`dupCol`), bounded-saturation characterizations for fixed height, fixed width, and square
matrices, and the universal border upper bound (`sat_le_border`).

## Main definitions

* `dupRow`, `dupCol`: duplicate a row or column of a `0`-`1` matrix into two adjacent copies.

## Main results

* `exists_isSaturated_ge`, `avoids_zero`, `satSet_nonempty`, `sat_le_mul`,
  `exists_isExplicitWitness_of_isWitness`: greedy saturation extension and witness equivalence.
* `isSaturated_dupRow`, `sat_le_of_isVerticalWitness`, `sat_le_of_isHorizontalWitness`,
  `sat_le_weight_of_isExplicitWitness`, `exists_isHorizontalWitness_of_sat_bdd`,
  `exists_isVerticalWitness_of_sat_bdd`: empty-line duplication and bounded saturation
  characterizations.
* `sat_le_border`: universal border upper bound `sat P m n ≤ (p - 1) * n + (q - 1) * m`.

## References

* R. Fulek and B. Keszegh, *Saturation problems about forbidden 0-1 submatrices*,
  SIAM J. Discrete Math. 35 (2021), 1964–1977, DOI: `10.1137/20m1376327`.
* Z. Füredi and P. Hajnal, *Davenport-Schinzel theory of matrices*, Discrete Math. 103 (1992),
  233–251, DOI: `10.1016/0012-365x(92)90316-8`.
* G. Tardos, *On 0-1 matrices and small excluded submatrices*, J. Combin. Theory Ser. A 111
  (2005), 266–288, DOI: `10.1016/j.jcta.2004.11.015`.
* R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, Cambridge Univ. Press, 1991,
  DOI: `10.1017/cbo9781107325708`.
* S. Kitaev, *Patterns in Permutations and Words*, Springer, 2011,
  DOI: `10.1007/978-3-642-17333-2`.
-/

public section

namespace PaperLib.MatrixPattern

open scoped Matrix

/-! ### 1. Greedy Saturation Extension and Witness Equivalence -/

section GreedyAndWitness

private theorem exists_isSaturated_ge_aux {m n p q : ℕ} (P : Matrix (Fin p) (Fin q) Bool) :
    ∀ (k : ℕ) (M₀ : Matrix (Fin m) (Fin n) Bool),
      Avoids M₀ P → m * n - weight M₀ ≤ k →
      ∃ M : Matrix (Fin m) (Fin n) Bool, IsSaturated M P ∧ ∀ i j, M₀ i j = true → M i j = true
  | 0, M₀, hA, hk => by
    refine ⟨M₀, ⟨hA, fun i j hij ↦ ?_⟩, fun _ _ h ↦ h⟩
    have hw := weight_insertEntry_of_eq_false M₀ hij
    have hle := weight_le_mul (insertEntry M₀ i j)
    omega
  | k + 1, M₀, hA, hk => by
    by_cases hSat : IsSaturated M₀ P
    · exact ⟨M₀, hSat, fun _ _ h ↦ h⟩
    · simp only [isSaturated_iff, hA, true_and, not_forall] at hSat
      obtain ⟨i₀, j₀, h0, hnot⟩ := hSat
      have hA₁ : Avoids (insertEntry M₀ i₀ j₀) P := hnot
      have hw := weight_insertEntry_of_eq_false M₀ h0
      have hle := weight_le_mul (insertEntry M₀ i₀ j₀)
      obtain ⟨M, hM, hge⟩ := exists_isSaturated_ge_aux P k (insertEntry M₀ i₀ j₀) hA₁ (by omega)
      exact ⟨M, hM, fun i j hij ↦ hge i j (entrywise_le_insertEntry M₀ i₀ j₀ i j hij)⟩

/-- Every `P`-avoiding `m × n` Boolean matrix extends entrywise to a `P`-saturated `m × n`
matrix. -/
theorem exists_isSaturated_ge {m n p q : ℕ} {M₀ : Matrix (Fin m) (Fin n) Bool}
    {P : Matrix (Fin p) (Fin q) Bool} (hA : Avoids M₀ P) :
    ∃ M : Matrix (Fin m) (Fin n) Bool, IsSaturated M P ∧ ∀ i j, M₀ i j = true → M i j = true :=
  exists_isSaturated_ge_aux P (m * n - weight M₀) M₀ hA le_rfl

/-- The all-`false` `m × n` matrix avoids every pattern `P`. -/
theorem avoids_zero {m n p q : ℕ} {P : Matrix (Fin p) (Fin q) Bool} (hP : IsPattern P) :
    Avoids (Matrix.of fun _ _ ↦ false : Matrix (Fin m) (Fin n) Bool) P := by
  rintro ⟨r, c, h⟩
  obtain ⟨i₀, j₀, hij⟩ := hP
  have := h i₀ j₀ hij
  simp at this

/-- For every pattern `P` and dimensions `m, n`, the set `satSet P m n` of `P`-saturated weights
is nonempty. -/
theorem satSet_nonempty {m n p q : ℕ} {P : Matrix (Fin p) (Fin q) Bool} (hP : IsPattern P) :
    (satSet P m n).Nonempty := by
  obtain ⟨M, hM, _⟩ := exists_isSaturated_ge (avoids_zero (m := m) (n := n) hP)
  exact ⟨weight M, (mem_satSet_iff P m n (weight M)).mpr ⟨M, hM, rfl⟩⟩

/-- Any `m × n` saturation number is bounded by `m * n`. -/
theorem sat_le_mul {m n p q : ℕ} {P : Matrix (Fin p) (Fin q) Bool} (hP : IsPattern P) :
    sat P m n ≤ m * n := by
  obtain ⟨M, hM, _⟩ := exists_isSaturated_ge (avoids_zero (m := m) (n := n) hP)
  exact (sat_le_of_isSaturated hM).trans (weight_le_mul M)

/-- Any two-sided witness `W` for `P` extends entrywise to an explicit witness `M` of the same
dimensions. -/
theorem exists_isExplicitWitness_of_isWitness {m₀ n₀ p q : ℕ}
    {W : Matrix (Fin m₀) (Fin n₀) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    (hW : IsWitness W P) :
    ∃ M : Matrix (Fin m₀) (Fin n₀) Bool, IsExplicitWitness M P := by
  obtain ⟨⟨hA, j₀, hj₀E, hj₀C⟩, ⟨_, i₀, hi₀E, hi₀C⟩⟩ := hW
  obtain ⟨M, hMSat, hge⟩ := exists_isSaturated_ge hA
  refine ⟨M, hMSat, ⟨i₀, fun j ↦ ?_⟩, ⟨j₀, fun i ↦ ?_⟩⟩
  · cases hM : M i₀ j with
    | false => rfl
    | true =>
      exfalso; apply hMSat.1
      refine (hi₀C j).of_entrywise_le fun a b hab ↦ ?_
      simp only [insertEntry_apply, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
      rcases hab with ⟨rfl, rfl⟩ | hab
      · exact hM
      · exact hge a b hab
  · cases hM : M i j₀ with
    | false => rfl
    | true =>
      exfalso; apply hMSat.1
      refine (hj₀C i).of_entrywise_le fun a b hab ↦ ?_
      simp only [insertEntry_apply, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
      rcases hab with ⟨rfl, rfl⟩ | hab
      · exact hM
      · exact hge a b hab

end GreedyAndWitness

/-! ### 2. Empty-Line Duplication and Bounded Saturation -/

section EmptyLineDuplication

/-- Duplicate row `i₀` of an `m × n` Boolean matrix `M` into two adjacent copies at rows
`i₀.castSucc` and `i₀.succ` in an `(m + 1) × n` matrix. -/
@[expose]
def dupRow {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i₀ : Fin m) :
    Matrix (Fin (m + 1)) (Fin n) Bool :=
  Matrix.of fun i j ↦
    M (if h : i.val ≤ i₀.val then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩) j

/-- Duplicate column `j₀` of an `m × n` Boolean matrix `M` into two adjacent copies at columns
`j₀.castSucc` and `j₀.succ` in an `m × (n + 1)` matrix. -/
@[expose]
def dupCol {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (j₀ : Fin n) :
    Matrix (Fin m) (Fin (n + 1)) Bool :=
  (dupRow Mᵀ j₀)ᵀ

private def dupRowIdx {m : ℕ} (i₀ i : Fin m) : Fin (m + 1) :=
  if i.val ≤ i₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

private def undupRowIdx {m : ℕ} (i₀ : Fin m) (i : Fin (m + 1)) : Fin m :=
  if h : i.val ≤ i₀.val then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩

private theorem dupRow_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) Bool) (i₀ : Fin m)
    (i : Fin (m + 1)) (j : Fin n) : dupRow M i₀ i j = M (undupRowIdx i₀ i) j := rfl

private theorem undupRowIdx_dupRowIdx {m : ℕ} (i₀ i : Fin m) :
    undupRowIdx i₀ (dupRowIdx i₀ i) = i := by
  ext
  dsimp only [undupRowIdx, dupRowIdx]
  split_ifs with h1 h2
  · rfl
  · simp only at h2; omega
  · exact Nat.add_sub_cancel i.val 1

private theorem undupRowIdx_mono {m : ℕ} (i₀ : Fin m) {a b : Fin (m + 1)} (hab : a ≤ b) :
    undupRowIdx i₀ a ≤ undupRowIdx i₀ b := by
  dsimp only [undupRowIdx]; split_ifs <;> simp only [Fin.le_def] <;> omega

private theorem dupRowIdx_strictMono {m : ℕ} (i₀ : Fin m) : StrictMono (dupRowIdx i₀) := by
  intro a b hab; dsimp only [dupRowIdx]; split_ifs <;> simp only [Fin.lt_def] <;> omega

private theorem isEmptyRow_dupRow_castSucc {m n : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {i₀ : Fin m} (hE : IsEmptyRow M i₀) : IsEmptyRow (dupRow M i₀) i₀.castSucc := by
  intro j; rw [dupRow_apply]; convert hE j using 2
  ext; dsimp only [undupRowIdx, Fin.val_castSucc]; split_ifs with h
  · rfl
  · exact absurd (Nat.le_refl _) h

private theorem isEmptyRow_dupRow_succ {m n : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {i₀ : Fin m} (hE : IsEmptyRow M i₀) : IsEmptyRow (dupRow M i₀) i₀.succ := by
  intro j; rw [dupRow_apply]; convert hE j using 2
  ext; dsimp only [undupRowIdx, Fin.val_succ]; split_ifs <;> simp only <;> omega

private theorem weight_dupRow {m n : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {i₀ : Fin m} (hE : IsEmptyRow M i₀) : weight (dupRow M i₀) = weight M := by
  rw [weight_def, weight_def]
  refine Finset.card_bij (fun (x : Fin (m + 1) × Fin n) _ ↦ (undupRowIdx i₀ x.1, x.2))
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun x₁ hx₁ x₂ _ h ↦ ?_)
    (fun y hy ↦ ⟨(dupRowIdx i₀ y.1, y.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [dupRow_apply, undupRowIdx_dupRowIdx]; exact (Finset.mem_filter.mp hy).2⟩,
      Prod.ext (undupRowIdx_dupRowIdx i₀ y.1) rfl⟩)
  have h1 : (undupRowIdx i₀ x₁.1).val = (undupRowIdx i₀ x₂.1).val :=
    congrArg Fin.val (Prod.ext_iff.mp h).1
  have h2 : x₁.2 = x₂.2 := (Prod.ext_iff.mp h).2
  have ht : M (undupRowIdx i₀ x₁.1) x₁.2 = true := (Finset.mem_filter.mp hx₁).2
  have hne : (undupRowIdx i₀ x₁.1).val ≠ i₀.val := fun heq ↦ by
    have : undupRowIdx i₀ x₁.1 = i₀ := Fin.ext heq
    rw [this, hE x₁.2] at ht; exact Bool.noConfusion ht
  have hx1 : x₁.1 = x₂.1 := by
    ext
    dsimp only [undupRowIdx] at h1 hne
    split_ifs at h1 hne <;> simp only at h1 hne <;> omega
  exact Prod.ext hx1 h2

private theorem avoids_dupRow {m n p q : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {P : Matrix (Fin p) (Fin q) Bool} (hNoE : NoEmptyRowCol P) {i₀ : Fin m}
    (hE : IsEmptyRow M i₀) (hA : Avoids M P) : Avoids (dupRow M i₀) P := by
  rintro ⟨r, c, h⟩; apply hA
  have hstrict : StrictMono (fun a : Fin p ↦ undupRowIdx i₀ (r a)) := by
    intro a b hab
    have hle := undupRowIdx_mono i₀ (r.monotone hab.le)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hrab : (r a).val < (r b).val := r.strictMono hab
    have hv := congrArg Fin.val heq
    have hidx : (r a).val = i₀.val := by
      dsimp only [undupRowIdx] at hv; split_ifs at hv <;> simp only at hv <;> omega
    obtain ⟨j, hj⟩ := hNoE.1 a
    have h1 := h a j hj
    rw [dupRow_apply] at h1
    have hrow : undupRowIdx i₀ (r a) = i₀ := by
      ext; dsimp only [undupRowIdx]; split_ifs <;> simp only <;> omega
    rw [hrow, hE] at h1; exact Bool.noConfusion h1
  exact ⟨OrderEmbedding.ofStrictMono _ hstrict, c, fun a b hab ↦ h a b hab⟩

private theorem isRowExpandable_dupRow_of_lift {m n p q : ℕ}
    {M : Matrix (Fin m) (Fin n) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    {i₀ i₁ : Fin m} {i₁' : Fin (m + 1)} (hE' : IsEmptyRow (dupRow M i₀) i₁')
    (hLift : ∀ (r : Fin p ↪o Fin m), ∃ r' : Fin p ↪o Fin (m + 1),
      ∀ a, (r a = i₁ ∧ r' a = i₁') ∨ (r a ≠ i₁ ∧ undupRowIdx i₀ (r' a) = r a))
    (hExp : IsRowExpandable M P i₁) : IsRowExpandable (dupRow M i₀) P i₁' := by
  refine ⟨hE', fun j ↦ ?_⟩
  obtain ⟨r, c, h⟩ := hExp.2 j
  obtain ⟨r', hr'⟩ := hLift r
  refine ⟨r', c, fun a b hab ↦ ?_⟩
  have h1 := h a b hab
  simp only [insertEntry_apply, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 ⊢
  rcases hr' a with ⟨hra, hr'a⟩ | ⟨hne, hundi⟩
  · rcases h1 with ⟨_, rfl⟩ | h1
    · exact Or.inl ⟨hr'a, rfl⟩
    · rw [hra, hExp.1] at h1; exact Bool.noConfusion h1
  · rcases h1 with ⟨hra, _⟩ | h1
    · exact absurd hra hne
    · right; rw [dupRow_apply, hundi]; exact h1

private theorem isRowExpandable_dupRow_castSucc {m n p q : ℕ}
    {M : Matrix (Fin m) (Fin n) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    {i₀ : Fin m} (hExp : IsRowExpandable M P i₀) :
    IsRowExpandable (dupRow M i₀) P i₀.castSucc := by
  refine isRowExpandable_dupRow_of_lift (isEmptyRow_dupRow_castSucc hExp.1) (fun r ↦ ?_) hExp
  let f : Fin p → Fin (m + 1) := fun a ↦
    if r a = i₀ then i₀.castSucc else dupRowIdx i₀ (r a)
  have hf : StrictMono f := by
    intro a b hab; have hlt : (r a).val < (r b).val := r.strictMono hab
    dsimp only [f]; split_ifs with ha hb hb
    · rw [← hb] at ha; exact absurd ha (ne_of_lt hlt)
    · subst ha
      simp only [dupRowIdx, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp only <;> omega
    · subst hb
      simp only [dupRowIdx, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp only <;> omega
    · exact dupRowIdx_strictMono i₀ hlt
  refine ⟨OrderEmbedding.ofStrictMono f hf, fun a ↦ ?_⟩
  change (r a = i₀ ∧ f a = i₀.castSucc) ∨ (r a ≠ i₀ ∧ undupRowIdx i₀ (f a) = r a)
  dsimp only [f]; split_ifs with ha
  · exact Or.inl ⟨ha, rfl⟩
  · exact Or.inr ⟨ha, undupRowIdx_dupRowIdx i₀ (r a)⟩

private theorem isRowExpandable_dupRow_succ {m n p q : ℕ}
    {M : Matrix (Fin m) (Fin n) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    {i₀ : Fin m} (hExp : IsRowExpandable M P i₀) :
    IsRowExpandable (dupRow M i₀) P i₀.succ := by
  refine isRowExpandable_dupRow_of_lift (isEmptyRow_dupRow_succ hExp.1) (fun r ↦ ?_) hExp
  let f : Fin p → Fin (m + 1) := fun a ↦
    if r a = i₀ then i₀.succ else dupRowIdx i₀ (r a)
  have hf : StrictMono f := by
    intro a b hab; have hlt : (r a).val < (r b).val := r.strictMono hab
    dsimp only [f]; split_ifs with ha hb hb
    · rw [← hb] at ha; exact absurd ha (ne_of_lt hlt)
    · subst ha; simp only [dupRowIdx, Fin.lt_def, Fin.val_succ]; split_ifs <;> simp only <;> omega
    · subst hb; simp only [dupRowIdx, Fin.lt_def, Fin.val_succ]; split_ifs <;> simp only <;> omega
    · exact dupRowIdx_strictMono i₀ hlt
  refine ⟨OrderEmbedding.ofStrictMono f hf, fun a ↦ ?_⟩
  change (r a = i₀ ∧ f a = i₀.succ) ∨ (r a ≠ i₀ ∧ undupRowIdx i₀ (f a) = r a)
  dsimp only [f]; split_ifs with ha
  · exact Or.inl ⟨ha, rfl⟩
  · exact Or.inr ⟨ha, undupRowIdx_dupRowIdx i₀ (r a)⟩

private theorem isRowExpandable_dupRow_other {m n p q : ℕ}
    {M : Matrix (Fin m) (Fin n) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    {i₀ i₁ : Fin m} (hExp : IsRowExpandable M P i₁) :
    IsRowExpandable (dupRow M i₀) P (dupRowIdx i₀ i₁) := by
  refine isRowExpandable_dupRow_of_lift (fun j ↦ ?_) (fun r ↦ ?_) hExp
  · rw [dupRow_apply, undupRowIdx_dupRowIdx]; exact hExp.1 j
  · refine ⟨OrderEmbedding.ofStrictMono (fun a ↦ dupRowIdx i₀ (r a))
      ((dupRowIdx_strictMono i₀).comp r.strictMono), fun a ↦ ?_⟩
    change (r a = i₁ ∧ dupRowIdx i₀ (r a) = dupRowIdx i₀ i₁) ∨
      (r a ≠ i₁ ∧ undupRowIdx i₀ (dupRowIdx i₀ (r a)) = r a)
    by_cases ha : r a = i₁
    · exact Or.inl ⟨ha, by rw [ha]⟩
    · exact Or.inr ⟨ha, undupRowIdx_dupRowIdx i₀ (r a)⟩

/-- Duplicating an empty row `i₀` of a `P`-saturated matrix `M` preserves `P`-saturation whenever
`P` has no empty rows or columns. -/
theorem isSaturated_dupRow {m n p q : ℕ} {M : Matrix (Fin m) (Fin n) Bool}
    {P : Matrix (Fin p) (Fin q) Bool} (hNoE : NoEmptyRowCol P) {i₀ : Fin m}
    (hE : IsEmptyRow M i₀) (hSat : IsSaturated M P) : IsSaturated (dupRow M i₀) P := by
  refine ⟨avoids_dupRow hNoE hE hSat.1, fun i j hij ↦ ?_⟩
  rw [dupRow_apply] at hij
  obtain ⟨r, c, h⟩ := hSat.2 (undupRowIdx i₀ i) j hij
  let f : Fin p → Fin (m + 1) := fun a ↦
    if r a = undupRowIdx i₀ i then i else dupRowIdx i₀ (r a)
  have hf : StrictMono f := by
    intro a b hab; have hlt : (r a).val < (r b).val := r.strictMono hab
    dsimp only [f]; split_ifs with ha hb hb
    · rw [← hb] at ha; exact absurd ha (ne_of_lt hlt)
    · have hle : (undupRowIdx i₀ i).val < (r b).val := by rw [← ha]; exact hlt
      dsimp only [undupRowIdx] at hle; simp only [dupRowIdx, Fin.lt_def]
      split_ifs at hle ⊢ <;> simp only at hle ⊢ <;> omega
    · have hle : (r a).val < (undupRowIdx i₀ i).val := by rw [← hb]; exact hlt
      dsimp only [undupRowIdx] at hle; simp only [dupRowIdx, Fin.lt_def]
      split_ifs at hle ⊢ <;> simp only at hle ⊢ <;> omega
    · exact dupRowIdx_strictMono i₀ hlt
  refine ⟨OrderEmbedding.ofStrictMono f hf, c, fun a b hab ↦ ?_⟩
  change insertEntry (dupRow M i₀) i j (f a) (c b) = true
  have h1 := h a b hab
  simp only [insertEntry_apply, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 ⊢
  dsimp only [f]; split_ifs with ha
  · rcases h1 with ⟨_, rfl⟩ | h1
    · exact Or.inl ⟨rfl, rfl⟩
    · rw [ha] at h1; exact Or.inr h1
  · rcases h1 with ⟨hra, _⟩ | h1
    · exact absurd hra ha
    · right; rw [dupRow_apply, undupRowIdx_dupRowIdx]; exact h1

private theorem exists_many_expandable_rows {m₀ n₀ p q : ℕ}
    {W : Matrix (Fin m₀) (Fin n₀) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    (hNoE : NoEmptyRowCol P) (hW : IsVerticalWitness W P) :
    ∀ k : ℕ, ∃ (W' : Matrix (Fin (m₀ + k)) (Fin n₀) Bool) (S : Finset (Fin (m₀ + k))),
      Avoids W' P ∧ S.card = k + 1 ∧ ∀ i ∈ S, IsRowExpandable W' P i
  | 0 => by
    obtain ⟨hA, i₀, hi₀⟩ := hW
    exact ⟨W, {i₀}, hA, Finset.card_singleton i₀, fun i hi ↦ by
      rw [Finset.mem_singleton.mp hi]; exact hi₀⟩
  | k + 1 => by
    obtain ⟨W₁, S₁, hA₁, hcard₁, hExp₁⟩ := exists_many_expandable_rows hNoE hW k
    have hne : S₁.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀S⟩ := hne
    have hi₀ := hExp₁ i₀ hi₀S
    let S' : Finset (Fin (m₀ + k + 1)) :=
      insert i₀.castSucc (insert i₀.succ ((S₁.erase i₀).image (dupRowIdx i₀)))
    have hnot1 : i₀.castSucc ∉ insert i₀.succ ((S₁.erase i₀).image (dupRowIdx i₀)) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, not_or, not_exists,
        not_and]
      refine ⟨fun h ↦ by have := congrArg Fin.val h; simp at this, fun x hx h ↦ ?_⟩
      have hv := congrArg Fin.val h
      dsimp only [dupRowIdx, Fin.val_castSucc] at hv
      split_ifs at hv <;> simp only at hv <;> omega
    have hnot2 : i₀.succ ∉ (S₁.erase i₀).image (dupRowIdx i₀) := by
      simp only [Finset.mem_image, Finset.mem_erase, not_exists, not_and]
      intro x _ h
      have hv := congrArg Fin.val h
      dsimp only [dupRowIdx, Fin.val_succ] at hv
      split_ifs at hv <;> simp only at hv <;> omega
    have hinj : Set.InjOn (dupRowIdx i₀) (S₁.erase i₀) :=
      fun _ _ _ _ h ↦ (dupRowIdx_strictMono i₀).injective h
    have hcard' : S'.card = k + 2 := by
      dsimp only [S']
      rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
        Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hi₀S]
      omega
    refine ⟨dupRow W₁ i₀, S', avoids_dupRow hNoE hi₀.1 hA₁, hcard', fun i hi ↦ ?_⟩
    simp only [S', Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hi
    rcases hi with rfl | rfl | ⟨x, ⟨_, hxS⟩, rfl⟩
    · exact isRowExpandable_dupRow_castSucc hi₀
    · exact isRowExpandable_dupRow_succ hi₀
    · exact isRowExpandable_dupRow_other (hExp₁ x hxS)

/-- If `P` has no empty rows or columns and admits an `m₀ × n₀` vertical witness `W`, then
`sat P m n₀ ≤ m₀ * n₀` for every `m : ℕ`. -/
theorem sat_le_of_isVerticalWitness {m₀ n₀ p q : ℕ}
    {W : Matrix (Fin m₀) (Fin n₀) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    (hP : IsPattern P) (hNoE : NoEmptyRowCol P) (hW : IsVerticalWitness W P) (m : ℕ) :
    sat P m n₀ ≤ m₀ * n₀ := by
  by_cases hm : m < m₀
  · exact (sat_le_mul hP).trans (Nat.mul_le_mul_right n₀ hm.le)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hm)
    obtain ⟨W', S, hA', hcard', hExp'⟩ := exists_many_expandable_rows hNoE hW k
    obtain ⟨M, hMSat, hge⟩ := exists_isSaturated_ge hA'
    have hS_empty : ∀ i ∈ S, IsEmptyRow M i := by
      intro i hi j
      cases hM : M i j with
      | false => rfl
      | true =>
        exfalso; apply hMSat.1
        refine ((hExp' i hi).2 j).of_entrywise_le fun a b hab ↦ ?_
        simp only [insertEntry_apply, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
        rcases hab with ⟨rfl, rfl⟩ | hab
        · exact hM
        · exact hge a b hab
    have hwM : weight M ≤ (m₀ - 1) * n₀ := by
      rw [weight_def]
      have hsub : (Finset.univ.filter fun x : Fin (m₀ + k) × Fin n₀ ↦ M x.1 x.2 = true) ⊆
          (Finset.univ \ S) ×ˢ Finset.univ := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, and_true, true_and]
        exact fun hiS ↦ Bool.noConfusion ((hS_empty x.1 hiS x.2).symm.trans hx)
      calc (Finset.univ.filter fun x : Fin (m₀ + k) × Fin n₀ ↦ M x.1 x.2 = true).card
          ≤ ((Finset.univ \ S) ×ˢ (Finset.univ : Finset (Fin n₀))).card :=
            Finset.card_le_card hsub
        _ = (m₀ + k - S.card) * n₀ := by
            rw [Finset.card_product, Finset.card_sdiff, Finset.inter_univ,
              Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
        _ ≤ (m₀ - 1) * n₀ := Nat.mul_le_mul_right n₀ (by omega)
    exact (sat_le_of_isSaturated hMSat).trans (hwM.trans (Nat.mul_le_mul_right n₀ (by omega)))

/-- If `P` has no empty rows or columns and admits an `m₀ × n₀` horizontal witness `W`, then
`sat P m₀ n ≤ m₀ * n₀` for every `n : ℕ`. -/
theorem sat_le_of_isHorizontalWitness {m₀ n₀ p q : ℕ}
    {W : Matrix (Fin m₀) (Fin n₀) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    (hP : IsPattern P) (hNoE : NoEmptyRowCol P) (hW : IsHorizontalWitness W P) (n : ℕ) :
    sat P m₀ n ≤ m₀ * n₀ := by
  rw [← sat_transpose, Nat.mul_comm]
  exact sat_le_of_isVerticalWitness ((isPattern_transpose_iff P).mpr hP)
    ((noEmptyRowCol_transpose_iff P).mpr hNoE)
    ((isVerticalWitness_transpose_iff W P).mpr hW) n

private theorem exists_isExplicitWitness_add {m₀ n₀ p q : ℕ}
    {M : Matrix (Fin m₀) (Fin n₀) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    (hNoE : NoEmptyRowCol P) (hM : IsExplicitWitness M P) :
    ∀ k l : ℕ, ∃ M' : Matrix (Fin (m₀ + k)) (Fin (n₀ + l)) Bool,
      IsExplicitWitness M' P ∧ weight M' = weight M
  | 0, 0 => ⟨M, hM, rfl⟩
  | k + 1, l => by
    obtain ⟨M₁, ⟨hSat₁, ⟨i₀, hi₀⟩, hCol₁⟩, hw₁⟩ := exists_isExplicitWitness_add hNoE hM k l
    refine ⟨dupRow M₁ i₀, ⟨isSaturated_dupRow hNoE hi₀ hSat₁, ⟨i₀.castSucc,
      isEmptyRow_dupRow_castSucc hi₀⟩, ?_⟩, (weight_dupRow hi₀).trans hw₁⟩
    obtain ⟨j₀, hj₀⟩ := hCol₁
    exact ⟨j₀, fun i ↦ by rw [dupRow_apply]; exact hj₀ _⟩
  | 0, l + 1 => by
    obtain ⟨M₁, hExp₁, hw₁⟩ := exists_isExplicitWitness_add hNoE hM 0 l
    have hExp₁T : IsExplicitWitness M₁ᵀ Pᵀ := (isExplicitWitness_transpose_iff M₁ P).mpr hExp₁
    obtain ⟨hSat₁T, ⟨j₀, hj₀⟩, hRow₁T⟩ := hExp₁T
    have hNoET : NoEmptyRowCol Pᵀ := (noEmptyRowCol_transpose_iff P).mpr hNoE
    let M₂ : Matrix (Fin (m₀ + 0)) (Fin (n₀ + (l + 1))) Bool := dupCol M₁ j₀
    have hSat₂T : IsSaturated M₂ᵀ Pᵀ := isSaturated_dupRow hNoET hj₀ hSat₁T
    have hEmptyCol₂ : HasEmptyCol M₂ := ⟨j₀.castSucc, isEmptyRow_dupRow_castSucc hj₀⟩
    have hEmptyRow₂ : HasEmptyRow M₂ := by
      obtain ⟨i₀, hi₀⟩ := hRow₁T
      exact ⟨i₀, fun j ↦ by
        change dupRow M₁ᵀ j₀ j i₀ = false
        rw [dupRow_apply]; exact hi₀ _⟩
    refine ⟨M₂, ⟨(isSaturated_transpose_iff M₂ P).mp hSat₂T, hEmptyRow₂, hEmptyCol₂⟩, ?_⟩
    rw [← weight_transpose M₂]
    exact (weight_dupRow hj₀).trans ((weight_transpose M₁).trans hw₁)

/-- An `m₀ × n₀` explicit witness `M` of weight `w` for a pattern `P` with no empty rows or
columns implies `sat P m n ≤ weight M` for all `m ≥ m₀` and `n ≥ n₀`, and bounded square
saturation `∃ C : ℕ, ∀ n : ℕ, squareSat P n ≤ C`. -/
theorem sat_le_weight_of_isExplicitWitness {m₀ n₀ p q : ℕ}
    {M : Matrix (Fin m₀) (Fin n₀) Bool} {P : Matrix (Fin p) (Fin q) Bool}
    (hP : IsPattern P) (hNoE : NoEmptyRowCol P) (hM : IsExplicitWitness M P) :
    (∀ m ≥ m₀, ∀ n ≥ n₀, sat P m n ≤ weight M) ∧
    (∃ C : ℕ, ∀ n : ℕ, squareSat P n ≤ C) := by
  have hrect : ∀ m ≥ m₀, ∀ n ≥ n₀, sat P m n ≤ weight M := by
    intro m hm n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨M', hM', hw'⟩ := exists_isExplicitWitness_add hNoE hM k l
    exact (sat_le_of_isSaturated hM'.1).trans hw'.le
  let N₀ := max m₀ n₀
  refine ⟨hrect, max (weight M) (N₀ * N₀), fun n ↦ ?_⟩
  rw [squareSat_def]
  by_cases hn : N₀ ≤ n
  · exact (hrect n ((le_max_left m₀ n₀).trans hn) n ((le_max_right m₀ n₀).trans hn)).trans
      (le_max_left _ _)
  · have hlt : n < N₀ := Nat.not_le.mp hn
    exact (sat_le_mul hP).trans
      ((Nat.mul_le_mul hlt.le hlt.le).trans (le_max_right _ _))

/-- If `sat P m₀ n` is uniformly bounded in `n`, then `P` admits a horizontal witness with `m₀`
rows. -/
theorem exists_isHorizontalWitness_of_sat_bdd {m₀ p q : ℕ}
    {P : Matrix (Fin p) (Fin q) Bool} (hP : IsPattern P)
    (hbdd : ∃ C : ℕ, ∀ n : ℕ, sat P m₀ n ≤ C) :
    ∃ (n₀ : ℕ) (W : Matrix (Fin m₀) (Fin n₀) Bool), IsHorizontalWitness W P := by
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨M, hMSat, hw⟩ :=
    exists_isSaturated_weight_eq_sat (m := m₀) (n := C + 1) (satSet_nonempty hP)
  have hlt : weight M < C + 1 := by rw [hw]; exact Nat.lt_succ_of_le (hC (C + 1))
  obtain ⟨j₀, hj₀⟩ := exists_empty_col_of_weight_lt hlt
  exact ⟨C + 1, M, hMSat.1, j₀, hj₀, fun i ↦ hMSat.2 i j₀ (hj₀ i)⟩

/-- If `sat P m n₀` is uniformly bounded in `m`, then `P` admits a vertical witness with `n₀`
columns. -/
theorem exists_isVerticalWitness_of_sat_bdd {n₀ p q : ℕ}
    {P : Matrix (Fin p) (Fin q) Bool} (hP : IsPattern P)
    (hbdd : ∃ C : ℕ, ∀ m : ℕ, sat P m n₀ ≤ C) :
    ∃ (m₀ : ℕ) (W : Matrix (Fin m₀) (Fin n₀) Bool), IsVerticalWitness W P := by
  have hbT : ∃ C : ℕ, ∀ m : ℕ, sat Pᵀ n₀ m ≤ C := by
    obtain ⟨C, hC⟩ := hbdd; exact ⟨C, fun m ↦ by rw [sat_transpose]; exact hC m⟩
  obtain ⟨m₀, W, hW⟩ :=
    exists_isHorizontalWitness_of_sat_bdd ((isPattern_transpose_iff P).mpr hP) hbT
  exact ⟨m₀, Wᵀ,
    (isHorizontalWitness_transpose_iff Wᵀ P).mp (show IsHorizontalWitness Wᵀᵀ Pᵀ from hW)⟩

end EmptyLineDuplication

/-! ### 3. Universal Border Upper Bound -/

section BorderBound

/-- Universal border upper bound: for any `p × q` pattern `P` and `m, n : ℕ`,
`sat P m n ≤ (p - 1) * n + (q - 1) * m`. -/
theorem sat_le_border {p q : ℕ} {P : Matrix (Fin p) (Fin q) Bool} (hP : IsPattern P)
    (m n : ℕ) : sat P m n ≤ (p - 1) * n + (q - 1) * m := by
  have hp := hP.pos_rows; have hq := hP.pos_cols
  by_cases hm : m < p
  · calc sat P m n ≤ m * n := sat_le_mul hP
      _ ≤ (p - 1) * n := Nat.mul_le_mul_right n (by omega)
      _ ≤ (p - 1) * n + (q - 1) * m := Nat.le_add_right _ _
  by_cases hn : n < q
  · calc sat P m n ≤ m * n := sat_le_mul hP
      _ = n * m := Nat.mul_comm _ _
      _ ≤ (q - 1) * m := Nat.mul_le_mul_right m (by omega)
      _ ≤ (p - 1) * n + (q - 1) * m := Nat.le_add_left _ _
  push Not at hm hn
  obtain ⟨r₀, c₀, hrc⟩ := hP
  let M : Matrix (Fin m) (Fin n) Bool := Matrix.of fun i j ↦
    !(decide (r₀.val ≤ i.val ∧ i.val ≤ m - p + r₀.val ∧ c₀.val ≤ j.val ∧ j.val ≤ n - q + c₀.val))
  have hAvoids : Avoids M P := by
    rintro ⟨r, c, h⟩
    have h1 := h r₀ c₀ hrc
    have hr_lo : r₀.val ≤ (r r₀).val := by
      have hcard := Fintype.card_le_of_injective
        (fun i : Fin r₀.val ↦ (⟨(r ⟨i.val, by omega⟩).val,
          r.strictMono (Fin.mk_lt_mk.mpr i.isLt : (⟨i.val, by omega⟩ : Fin p) < r₀)⟩ :
            Fin (r r₀).val))
        (fun a b hab ↦ by
          have hv : (r ⟨a.val, by omega⟩).val = (r ⟨b.val, by omega⟩).val :=
            congrArg (Fin.val (n := (r r₀).val)) hab
          have := r.injective (Fin.ext hv : r ⟨a.val, by omega⟩ = r ⟨b.val, by omega⟩)
          exact Fin.ext (by simpa using congrArg Fin.val this))
      simpa using hcard
    have hr_hi : (r r₀).val ≤ m - p + r₀.val := by
      let f : Fin (p - r₀.val) → Fin (m - (r r₀).val) := fun i ↦
        ⟨(r ⟨r₀.val + i.val, by omega⟩).val - (r r₀).val, by
          have := r.monotone (Fin.mk_le_mk.mpr (Nat.le_add_right r₀.val i.val) :
            r₀ ≤ (⟨r₀.val + i.val, by omega⟩ : Fin p))
          omega⟩
      have hcard := Fintype.card_le_of_injective f fun a b hab ↦ by
        have hr_le1 : (r r₀).val ≤ (r ⟨r₀.val + a.val, by omega⟩).val :=
          r.monotone (Fin.mk_le_mk.mpr (by omega) : r₀ ≤ ⟨r₀.val + a.val, by omega⟩)
        have hr_le2 : (r r₀).val ≤ (r ⟨r₀.val + b.val, by omega⟩).val :=
          r.monotone (Fin.mk_le_mk.mpr (by omega) : r₀ ≤ ⟨r₀.val + b.val, by omega⟩)
        have hv := congrArg Fin.val hab; dsimp only [f] at hv
        have heq := r.injective (Fin.ext (by omega) :
          r ⟨r₀.val + a.val, by omega⟩ = r ⟨r₀.val + b.val, by omega⟩)
        exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
      simp only [Fintype.card_fin] at hcard; omega
    have hc_lo : c₀.val ≤ (c c₀).val := by
      have hcard := Fintype.card_le_of_injective
        (fun j : Fin c₀.val ↦ (⟨(c ⟨j.val, by omega⟩).val,
          c.strictMono (Fin.mk_lt_mk.mpr j.isLt : (⟨j.val, by omega⟩ : Fin q) < c₀)⟩ :
            Fin (c c₀).val))
        (fun a b hab ↦ by
          have hv : (c ⟨a.val, by omega⟩).val = (c ⟨b.val, by omega⟩).val :=
            congrArg (Fin.val (n := (c c₀).val)) hab
          have := c.injective (Fin.ext hv : c ⟨a.val, by omega⟩ = c ⟨b.val, by omega⟩)
          exact Fin.ext (by simpa using congrArg Fin.val this))
      simpa using hcard
    have hc_hi : (c c₀).val ≤ n - q + c₀.val := by
      let g : Fin (q - c₀.val) → Fin (n - (c c₀).val) := fun j ↦
        ⟨(c ⟨c₀.val + j.val, by omega⟩).val - (c c₀).val, by
          have := c.monotone (Fin.mk_le_mk.mpr (Nat.le_add_right c₀.val j.val) :
            c₀ ≤ (⟨c₀.val + j.val, by omega⟩ : Fin q))
          omega⟩
      have hcard := Fintype.card_le_of_injective g fun a b hab ↦ by
        have hc_le1 : (c c₀).val ≤ (c ⟨c₀.val + a.val, by omega⟩).val :=
          c.monotone (Fin.mk_le_mk.mpr (by omega) : c₀ ≤ ⟨c₀.val + a.val, by omega⟩)
        have hc_le2 : (c c₀).val ≤ (c ⟨c₀.val + b.val, by omega⟩).val :=
          c.monotone (Fin.mk_le_mk.mpr (by omega) : c₀ ≤ ⟨c₀.val + b.val, by omega⟩)
        have hv := congrArg Fin.val hab; dsimp only [g] at hv
        have heq := c.injective (Fin.ext (by omega) :
          c ⟨c₀.val + a.val, by omega⟩ = c ⟨c₀.val + b.val, by omega⟩)
        exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
      simp only [Fintype.card_fin] at hcard; omega
    simp [M, hr_lo, hr_hi, hc_lo, hc_hi] at h1
  have hSat : IsSaturated M P := by
    refine ⟨hAvoids, fun i j hij ↦ ?_⟩
    simp only [M, Matrix.of_apply, Bool.not_eq_false', decide_eq_true_eq] at hij
    let rf : Fin p → Fin m := fun a ↦
      if a < r₀ then ⟨a.val, by omega⟩
      else if a = r₀ then i
      else ⟨m - p + a.val, by omega⟩
    have hrf : StrictMono rf := by
      intro a b hab; dsimp only [rf]
      split_ifs <;> simp only [Fin.lt_def] at hab ⊢ <;> omega
    let cf : Fin q → Fin n := fun b ↦
      if b < c₀ then ⟨b.val, by omega⟩
      else if b = c₀ then j
      else ⟨n - q + b.val, by omega⟩
    have hcf : StrictMono cf := by
      intro a b hab; dsimp only [cf]
      split_ifs <;> simp only [Fin.lt_def] at hab ⊢ <;> omega
    refine ⟨OrderEmbedding.ofStrictMono rf hrf, OrderEmbedding.ofStrictMono cf hcf,
      fun a b _ ↦ ?_⟩
    change insertEntry M i j (rf a) (cf b) = true
    simp only [insertEntry_apply, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    by_cases ha : a = r₀ <;> by_cases hb : b = c₀
    · left; refine ⟨?_, ?_⟩
      · dsimp only [rf]; simp [ha]
      · dsimp only [cf]; simp [hb]
    · right; dsimp only [M, Matrix.of_apply, cf]; split_ifs <;> simp <;> omega
    · right; dsimp only [M, Matrix.of_apply, rf]; split_ifs <;> simp <;> omega
    · right; dsimp only [M, Matrix.of_apply, rf]; split_ifs <;> simp <;> omega
  have hwM : weight M ≤ (p - 1) * n + (q - 1) * m := by
    rw [weight_def]
    let Sr : Finset (Fin m) :=
      Finset.univ.filter fun i : Fin m ↦ i.val < r₀.val ∨ m - p + r₀.val < i.val
    let Sc : Finset (Fin n) :=
      Finset.univ.filter fun j : Fin n ↦ j.val < c₀.val ∨ n - q + c₀.val < j.val
    have hSr : Sr.card ≤ p - 1 := by
      have hcard := Fintype.card_le_of_injective
        (fun x : Sr ↦ (by
          have hx := (Finset.mem_filter.mp x.2).2
          have hlt := x.1.isLt
          exact if h : x.1.val < r₀.val then ⟨x.1.val, by omega⟩
            else ⟨x.1.val - (m - p + 1), by rcases hx with hx | hx <;> omega⟩ : Fin (p - 1)))
        (fun a b hab ↦ by
          have ha := (Finset.mem_filter.mp a.2).2
          have hb := (Finset.mem_filter.mp b.2).2
          dsimp only at hab
          split_ifs at hab <;> rcases ha with ha | ha <;> rcases hb with hb | hb <;>
            simp only [Fin.mk.injEq] at hab <;> exact Subtype.ext (Fin.ext (by omega)))
      simpa [Fintype.card_coe] using hcard
    have hSc : Sc.card ≤ q - 1 := by
      have hcard := Fintype.card_le_of_injective
        (fun y : Sc ↦ (by
          have hy := (Finset.mem_filter.mp y.2).2
          have hlt := y.1.isLt
          exact if h : y.1.val < c₀.val then ⟨y.1.val, by omega⟩
            else ⟨y.1.val - (n - q + 1), by rcases hy with hy | hy <;> omega⟩ : Fin (q - 1)))
        (fun a b hab ↦ by
          have ha := (Finset.mem_filter.mp a.2).2
          have hb := (Finset.mem_filter.mp b.2).2
          dsimp only at hab
          split_ifs at hab <;> rcases ha with ha | ha <;> rcases hb with hb | hb <;>
            simp only [Fin.mk.injEq] at hab <;> exact Subtype.ext (Fin.ext (by omega)))
      simpa [Fintype.card_coe] using hcard
    have hsub : (Finset.univ.filter fun x : Fin m × Fin n ↦ M x.1 x.2 = true) ⊆
        Sr ×ˢ Finset.univ ∪ Finset.univ ×ˢ Sc := by
      intro x hx
      simp only [M, Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.not_eq_true', decide_eq_false_iff_not, not_and_or, not_le] at hx
      simp only [Sr, Sc, Finset.mem_union, Finset.mem_product, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true]
      rcases hx with h1 | h2 | h3 | h4
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl h3)
      · exact Or.inr (Or.inr h4)
    calc (Finset.univ.filter fun x : Fin m × Fin n ↦ M x.1 x.2 = true).card
        ≤ (Sr ×ˢ (Finset.univ : Finset (Fin n)) ∪ (Finset.univ : Finset (Fin m)) ×ˢ Sc).card :=
          Finset.card_le_card hsub
      _ ≤ (Sr ×ˢ (Finset.univ : Finset (Fin n))).card +
            ((Finset.univ : Finset (Fin m)) ×ˢ Sc).card :=
          Finset.card_union_le _ _
      _ = Sr.card * n + m * Sc.card := by
          simp [Finset.card_product]
      _ ≤ (p - 1) * n + (q - 1) * m := by
          rw [Nat.mul_comm m Sc.card]
          exact Nat.add_le_add (Nat.mul_le_mul_right n hSr) (Nat.mul_le_mul_right m hSc)
  exact (sat_le_of_isSaturated hSat).trans hwM

end BorderBound

end PaperLib.MatrixPattern
