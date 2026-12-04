module

public import PaperLib.Combinatorics.BlockDesign.OrthogonalArray

/-!
# Covering Arrays and the Covering Array Number

Reusable foundations for strength-`t` covering arrays `CA(N; t, n, q)`
(`Matrix.IsCoveringArray`) and covering array numbers `CAN(t, n, q)`
(`Matrix.coveringArrayNumber`) on canonical `Mathlib` `Matrix` carriers, together with the
canonical bridge from orthogonal arrays (`Matrix.IsOrthogonalArray`), monotone strength/column
projections, and exact small evaluations.

## Main declarations

- `Matrix.IsCoveringArray`, `Matrix.isCoveringArray_def`, `Matrix.isCoveringArray_iff`:
  strength-`t` covering arrays on `Matrix ρ col α`.
- `Matrix.IsCoveringArray.card_cols`, `Matrix.IsCoveringArray.card_levels`,
  `Matrix.IsCoveringArray.one_le_levels`, `Matrix.IsCoveringArray.pos_levels`,
  `Matrix.IsCoveringArray.le_cols`, `Matrix.IsCoveringArray.nonempty_rows`,
  `Matrix.IsCoveringArray.pow_le_card_rows`, `Matrix.IsCoveringArray.exists_row`,
  `Matrix.IsCoveringArray.reindex`, `Matrix.isCoveringArray_reindex_iff`,
  `Matrix.IsCoveringArray.of_le`, `Matrix.IsCoveringArray.submatrix_cols`,
  `Matrix.IsOrthogonalArray.isCoveringArray`: structural projections, row lower bound
  `q ^ t ≤ |ρ|`, bijection invariance, strength and column monotonicity, and orthogonal-array
  bridge.
- `Matrix.coveringArrayNumber`, `Matrix.coveringArrayNumber_def`,
  `Matrix.exists_isCoveringArray_of_le`, `Matrix.IsCoveringArray.exists_fin`,
  `Matrix.exists_isCoveringArray_card_eq_coveringArrayNumber`,
  `Matrix.coveringArrayNumber_le_of_isCoveringArray`, `Matrix.pow_le_coveringArrayNumber`,
  `Matrix.coveringArrayNumber_mono_strength`, `Matrix.coveringArrayNumber_mono_cols`,
  `Matrix.coveringArrayNumber_le_of_isOrthogonalArray`, `Matrix.coveringArrayNumber_zero_strength`,
  `Matrix.coveringArrayNumber_two_three_two`: covering array number `CAN(t, n, q)` and exact
  bounds.
- `Matrix.isCoveringArray_oaFourThreeTwo`, `Matrix.not_isCoveringArray_zero_fin_four_three_two`:
  concrete positive and negative examples.
-/

public section

namespace Matrix

section CoveringArrayDefs

variable {ρ col α : Type*} [Fintype col] [Fintype α]

/-- A matrix `A : Matrix ρ col α` is a *covering array* `CA(|ρ|; t, n, q)` of strength `t`,
`n` columns, and `q` levels (`Matrix.IsCoveringArray`) when `Fintype.card col = n`,
`Fintype.card α = q`, `1 ≤ q`, `t ≤ n`, and for every `t`-element column subset `T` every tuple
`w : T → α` appears as the restriction of at least one row of `A`. -/
def IsCoveringArray (t n q : ℕ) (A : Matrix ρ col α) : Prop :=
  Fintype.card col = n ∧ Fintype.card α = q ∧ 1 ≤ q ∧ t ≤ n ∧
    ∀ T : Finset col, T.card = t → ∀ w : T → α, ∃ r : ρ, ∀ c : T, A r c.1 = w c

/-- Definitional unfolding of `Matrix.IsCoveringArray`. -/
lemma isCoveringArray_def (t n q : ℕ) (A : Matrix ρ col α) :
    A.IsCoveringArray t n q ↔
      Fintype.card col = n ∧ Fintype.card α = q ∧ 1 ≤ q ∧ t ≤ n ∧
        ∀ T : Finset col, T.card = t → ∀ w : T → α, ∃ r : ρ, ∀ c : T, A r c.1 = w c := by
  dsimp only [IsCoveringArray]
  rfl

/-- Characterization of `Matrix.IsCoveringArray` by its defining conditions. -/
lemma isCoveringArray_iff {t n q : ℕ} {A : Matrix ρ col α} :
    A.IsCoveringArray t n q ↔
      Fintype.card col = n ∧ Fintype.card α = q ∧ 1 ≤ q ∧ t ≤ n ∧
        ∀ T : Finset col, T.card = t → ∀ w : T → α, ∃ r : ρ, ∀ c : T, A r c.1 = w c := by
  dsimp only [IsCoveringArray]
  rfl

section Projections

variable {t n q : ℕ} {A : Matrix ρ col α}

/-- The column index type of a `CA(|ρ|; t, n, q)` has cardinality `n`. -/
lemma IsCoveringArray.card_cols (hA : A.IsCoveringArray t n q) : Fintype.card col = n := hA.1

/-- The alphabet type of a `CA(|ρ|; t, n, q)` has cardinality `q`. -/
lemma IsCoveringArray.card_levels (hA : A.IsCoveringArray t n q) : Fintype.card α = q := hA.2.1

/-- The alphabet size `q` of a covering array satisfies `1 ≤ q`. -/
lemma IsCoveringArray.one_le_levels (hA : A.IsCoveringArray t n q) : 1 ≤ q := hA.2.2.1

/-- The alphabet size `q` of a covering array is strictly positive. -/
lemma IsCoveringArray.pos_levels (hA : A.IsCoveringArray t n q) : 0 < q := hA.2.2.1

/-- The strength `t` of a covering array does not exceed the number of columns `n`. -/
lemma IsCoveringArray.le_cols (hA : A.IsCoveringArray t n q) : t ≤ n := hA.2.2.2.1

/-- Every `t`-tuple `w : T → α` on a `t`-column subset `T` appears in some row of a covering
array. -/
lemma IsCoveringArray.exists_row (hA : A.IsCoveringArray t n q) {T : Finset col} (hT : T.card = t)
    (w : T → α) : ∃ r : ρ, ∀ c : T, A r c.1 = w c :=
  hA.2.2.2.2 T hT w

/-- Every covering array has at least one row (`Nonempty ρ`). -/
lemma IsCoveringArray.nonempty_rows (hA : A.IsCoveringArray t n q) : Nonempty ρ := by
  have hle : t ≤ (Finset.univ : Finset col).card := by
    simpa [hA.card_cols] using hA.le_cols
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq hle
  have hα : Nonempty α := Fintype.card_pos_iff.mp (hA.card_levels ▸ hA.pos_levels)
  let w : T → α := fun _ ↦ Classical.arbitrary α
  obtain ⟨r, _⟩ := hA.exists_row hT w
  exact ⟨r⟩

/-- Every covering array `CA(|ρ|; t, n, q)` has at least `q ^ t` rows. -/
theorem IsCoveringArray.pow_le_card_rows [Fintype ρ] (hA : A.IsCoveringArray t n q) :
    q ^ t ≤ Fintype.card ρ := by
  classical
  have hle : t ≤ (Finset.univ : Finset col).card := by
    simpa [hA.card_cols] using hA.le_cols
  obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq hle
  let f : ρ → (T → α) := fun r c ↦ A r c.1
  have hf : Function.Surjective f := fun w ↦ by
    obtain ⟨r, hr⟩ := hA.exists_row hT w
    exact ⟨r, funext hr⟩
  have hcard := Fintype.card_le_of_surjective f hf
  simpa [Fintype.card_fun, Fintype.card_coe, hT, hA.card_levels] using hcard

end Projections

end CoveringArrayDefs

section CoveringArrayProperties

private lemma isCoveringArray_reindex_mp {ρ col α ρ' col' α' : Type*}
    [Fintype col] [Fintype α] [Fintype col'] [Fintype α']
    {t n q : ℕ} {A : Matrix ρ col α} (eρ : ρ ≃ ρ') (ecol : col ≃ col') (eα : α ≃ α')
    (h : (Matrix.of fun r c ↦ eα (A (eρ.symm r) (ecol.symm c))).IsCoveringArray t n q) :
    A.IsCoveringArray t n q := by
  rw [isCoveringArray_iff] at h ⊢
  rcases h with ⟨hn, hq, h1, ht, hcov⟩
  refine ⟨by simpa [Fintype.card_congr ecol] using hn, by simpa [Fintype.card_congr eα] using hq,
    h1, ht, fun T hT w ↦ ?_⟩
  let T' : Finset col' := T.map ecol.toEmbedding
  let w' : T' → α' := fun c' ↦ eα (w ⟨ecol.symm c'.1, by simpa [T'] using c'.2⟩)
  obtain ⟨r', hr'⟩ := hcov T' (by simp [T', hT]) w'
  refine ⟨eρ.symm r', fun c ↦ eα.injective ?_⟩
  simpa [w'] using hr' ⟨ecol c.1, Finset.mem_map_of_mem _ c.2⟩

/-- Reindexing rows, columns, and levels along equivalences preserves `Matrix.IsCoveringArray`. -/
lemma isCoveringArray_reindex_iff {ρ col α ρ' col' α' : Type*}
    [Fintype col] [Fintype α] [Fintype col'] [Fintype α']
    {t n q : ℕ} {A : Matrix ρ col α}
    (eρ : ρ ≃ ρ') (ecol : col ≃ col') (eα : α ≃ α') :
    (Matrix.of fun r c ↦ eα (A (eρ.symm r) (ecol.symm c))).IsCoveringArray t n q ↔
      A.IsCoveringArray t n q := by
  refine ⟨isCoveringArray_reindex_mp eρ ecol eα, fun hA ↦ ?_⟩
  refine isCoveringArray_reindex_mp eρ.symm ecol.symm eα.symm ?_
  convert hA using 2
  ext r c
  simp

/-- Reindexing a covering array along equivalences yields a covering array with the same
parameters. -/
lemma IsCoveringArray.reindex {ρ col α ρ' col' α' : Type*}
    [Fintype col] [Fintype α] [Fintype col'] [Fintype α']
    {t n q : ℕ} {A : Matrix ρ col α} (hA : A.IsCoveringArray t n q)
    (eρ : ρ ≃ ρ') (ecol : col ≃ col') (eα : α ≃ α') :
    (Matrix.of fun r c ↦ eα (A (eρ.symm r) (ecol.symm c))).IsCoveringArray t n q :=
  (isCoveringArray_reindex_iff eρ ecol eα).mpr hA

/-- Strength reduction: every `CA(|ρ|; t, n, q)` is also a `CA(|ρ|; t', n, q)` for `t' ≤ t`. -/
theorem IsCoveringArray.of_le {ρ col α : Type*} [Fintype col] [Fintype α]
    {t t' n q : ℕ} {A : Matrix ρ col α} (hA : A.IsCoveringArray t n q) (ht' : t' ≤ t) :
    A.IsCoveringArray t' n q := by
  classical
  rw [isCoveringArray_iff]
  refine ⟨hA.card_cols, hA.card_levels, hA.one_le_levels, ht'.trans hA.le_cols, fun T' hT' w' ↦ ?_⟩
  have hsub : t - t' ≤ (Finset.univ \ T').card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hA.card_cols, hT']
    exact Nat.sub_le_sub_right hA.le_cols t'
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hsub
  have hdisj : Disjoint T' U :=
    Finset.disjoint_left.mpr fun _ hc hU ↦ (Finset.mem_sdiff.mp (hUsub hU)).2 hc
  let T : Finset col := T' ∪ U
  have hTcard : T.card = t := by
    rw [Finset.card_union_of_disjoint hdisj, hT', hUcard, Nat.add_sub_cancel' ht']
  have hα : Nonempty α := Fintype.card_pos_iff.mp (hA.card_levels ▸ hA.pos_levels)
  let a₀ : α := Classical.arbitrary α
  let w : T → α := fun c ↦ if hc : c.1 ∈ T' then w' ⟨c.1, hc⟩ else a₀
  obtain ⟨r, hr⟩ := hA.exists_row hTcard w
  refine ⟨r, fun c ↦ ?_⟩
  simpa [w, c.2] using hr ⟨c.1, Finset.mem_union_left _ c.2⟩

/-- Restricting columns along an injection `ι : col' → col` preserves the covering property when
`t ≤ Fintype.card col'`. -/
theorem IsCoveringArray.submatrix_cols {ρ col col' α : Type*}
    [Fintype col] [Fintype col'] [Fintype α]
    {t n n' q : ℕ} {A : Matrix ρ col α} (hA : A.IsCoveringArray t n q)
    {ι : col' → col} (hι : Function.Injective ι) (hn' : Fintype.card col' = n')
    (ht' : t ≤ n') :
    (Matrix.of fun r c' ↦ A r (ι c')).IsCoveringArray t n' q := by
  classical
  rw [isCoveringArray_iff]
  refine ⟨hn', hA.card_levels, hA.one_le_levels, ht', fun T' hT' w' ↦ ?_⟩
  let T : Finset col := T'.map ⟨ι, hι⟩
  have hTcard : T.card = t := by simp [T, hT']
  have hα : Nonempty α := Fintype.card_pos_iff.mp (hA.card_levels ▸ hA.pos_levels)
  let a₀ : α := Classical.arbitrary α
  let w : T → α := fun c ↦
    if hc : ∃ c' ∈ T', ι c' = c.1 then w' ⟨hc.choose, hc.choose_spec.1⟩ else a₀
  obtain ⟨r, hr⟩ := hA.exists_row hTcard w
  refine ⟨r, fun c' ↦ ?_⟩
  have hmem : ι c'.1 ∈ T := Finset.mem_map.mpr ⟨c'.1, c'.2, rfl⟩
  have hci := hr ⟨ι c'.1, hmem⟩
  have hex : ∃ x ∈ T', ι x = ι c'.1 := ⟨c'.1, c'.2, rfl⟩
  have hch : hex.choose = c'.1 := hι hex.choose_spec.2
  have hweq : w ⟨ι c'.1, hmem⟩ = w' c' := by
    dsimp [w]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    congr 1
    exact Subtype.ext hch
  simpa [hweq] using hci

/-- Every orthogonal array `OA_lam(n, q, t)` is a covering array `CA(|ρ|; t, n, q)`. -/
theorem IsOrthogonalArray.isCoveringArray {ρ col α : Type*}
    [Fintype ρ] [Fintype col] [Fintype α]
    {lam n q t : ℕ} {A : Matrix ρ col α} (hA : A.IsOrthogonalArray lam n q t) :
    A.IsCoveringArray t n q := by
  classical
  rw [isCoveringArray_iff]
  refine ⟨hA.card_cols, hA.card_levels, Nat.le_trans (by omega) hA.two_le_levels,
    hA.le_cols, fun T hT w ↦ ?_⟩
  have hcard := hA.card_filter_eq hT w
  have hne : (Finset.univ.filter fun r : ρ ↦ ∀ c : T, A r c.1 = w c).Nonempty :=
    Finset.card_pos.mp (hcard ▸ hA.pos)
  obtain ⟨r, hr⟩ := hne
  exact ⟨r, (Finset.mem_filter.mp hr).2⟩

end CoveringArrayProperties

section CoveringArrayNumber

/-- Every strength-`t` covering array parameter triple `(t, n, q)` with `1 ≤ q` and `t ≤ n` is
realized by the full Cartesian array `Fin (q ^ n) × Fin n → Fin q`. -/
theorem exists_isCoveringArray_of_le {t n q : ℕ} (hq : 1 ≤ q) (ht : t ≤ n) :
    ∃ A : Matrix (Fin (q ^ n)) (Fin n) (Fin q), A.IsCoveringArray t n q := by
  let eρ : (Fin n → Fin q) ≃ Fin (q ^ n) := Fintype.equivFinOfCardEq (by simp)
  let F : Matrix (Fin n → Fin q) (Fin n) (Fin q) := fullCartesianOA (Fin n) (Fin q)
  have hF : F.IsCoveringArray n n q := by
    rw [isCoveringArray_iff]
    refine ⟨Fintype.card_fin n, Fintype.card_fin q, hq, le_rfl, fun T hT w ↦ ?_⟩
    have hTu : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using hT)
    refine ⟨fun c ↦ w ⟨c, hTu ▸ Finset.mem_univ c⟩, fun c ↦ ?_⟩
    rfl
  exact ⟨_, (hF.of_le ht).reindex eρ (Equiv.refl _) (Equiv.refl _)⟩

/-- Any covering array `A : Matrix ρ col α` yields a canonical covering array on
`Matrix (Fin (Fintype.card ρ)) (Fin n) (Fin q)`. -/
theorem IsCoveringArray.exists_fin {ρ col α : Type*} [Fintype ρ] [Fintype col] [Fintype α]
    {t n q : ℕ} {A : Matrix ρ col α} (hA : A.IsCoveringArray t n q) :
    ∃ A' : Matrix (Fin (Fintype.card ρ)) (Fin n) (Fin q), A'.IsCoveringArray t n q := by
  let eρ : ρ ≃ Fin (Fintype.card ρ) := Fintype.equivFin ρ
  let ecol : col ≃ Fin n := Fintype.equivFinOfCardEq hA.card_cols
  let eα : α ≃ Fin q := Fintype.equivFinOfCardEq hA.card_levels
  exact ⟨_, hA.reindex eρ ecol eα⟩

/-- The **covering array number** `CAN(t, n, q)`: the minimum number of rows `N` of a covering array
`CA(N; t, n, q)` (note: defaults to `0` if `q = 0` or `t > n` where no covering array exists). -/
noncomputable def coveringArrayNumber (t n q : ℕ) : ℕ :=
  sInf {N | ∃ A : Matrix (Fin N) (Fin n) (Fin q), A.IsCoveringArray t n q}

/-- Definitional unfolding of `Matrix.coveringArrayNumber`. -/
lemma coveringArrayNumber_def (t n q : ℕ) :
    coveringArrayNumber t n q =
      sInf {N | ∃ A : Matrix (Fin N) (Fin n) (Fin q), A.IsCoveringArray t n q} := by
  dsimp only [coveringArrayNumber]

/-- Whenever `1 ≤ q` and `t ≤ n`, there exists a covering array `CA(CAN(t, n, q); t, n, q)`. -/
theorem exists_isCoveringArray_card_eq_coveringArrayNumber {t n q : ℕ} (hq : 1 ≤ q) (ht : t ≤ n) :
    ∃ A : Matrix (Fin (coveringArrayNumber t n q)) (Fin n) (Fin q), A.IsCoveringArray t n q := by
  rw [coveringArrayNumber_def]
  exact Nat.sInf_mem (s := {N | ∃ A : Matrix (Fin N) (Fin n) (Fin q), A.IsCoveringArray t n q})
    ⟨q ^ n, exists_isCoveringArray_of_le hq ht⟩

/-- Any covering array `A : Matrix ρ col α` satisfying `A.IsCoveringArray t n q` yields
`CAN(t, n, q) ≤ Fintype.card ρ`. -/
theorem coveringArrayNumber_le_of_isCoveringArray {ρ col α : Type*}
    [Fintype ρ] [Fintype col] [Fintype α]
    {t n q : ℕ} {A : Matrix ρ col α} (hA : A.IsCoveringArray t n q) :
    coveringArrayNumber t n q ≤ Fintype.card ρ := by
  rw [coveringArrayNumber_def]
  exact Nat.sInf_le hA.exists_fin

/-- Elementary lower bound `q ^ t ≤ CAN(t, n, q)` whenever `1 ≤ q` and `t ≤ n`. -/
theorem pow_le_coveringArrayNumber {t n q : ℕ} (hq : 1 ≤ q) (ht : t ≤ n) :
    q ^ t ≤ coveringArrayNumber t n q := by
  obtain ⟨A, hA⟩ := exists_isCoveringArray_card_eq_coveringArrayNumber hq ht
  simpa using hA.pow_le_card_rows

/-- Monotonicity of `CAN(t, n, q)` in the strength parameter `t`. -/
theorem coveringArrayNumber_mono_strength {t' t n q : ℕ} (ht' : t' ≤ t) (ht : t ≤ n)
    (hq : 1 ≤ q) :
    coveringArrayNumber t' n q ≤ coveringArrayNumber t n q := by
  obtain ⟨A, hA⟩ := exists_isCoveringArray_card_eq_coveringArrayNumber hq ht
  simpa using coveringArrayNumber_le_of_isCoveringArray (hA.of_le ht')

/-- Monotonicity of `CAN(t, n, q)` in the number of columns `n`. -/
theorem coveringArrayNumber_mono_cols {t n n' q : ℕ} (ht : t ≤ n) (hnn' : n ≤ n')
    (hq : 1 ≤ q) :
    coveringArrayNumber t n q ≤ coveringArrayNumber t n' q := by
  obtain ⟨A, hA⟩ := exists_isCoveringArray_card_eq_coveringArrayNumber hq (ht.trans hnn')
  have hsub := hA.submatrix_cols (Fin.castLE_injective hnn') (Fintype.card_fin n) ht
  simpa using coveringArrayNumber_le_of_isCoveringArray hsub

/-- Upper bound `CAN(t, n, q) ≤ lam * q ^ t` from an orthogonal array `OA_lam(n, q, t)`. -/
theorem coveringArrayNumber_le_of_isOrthogonalArray {ρ col α : Type*}
    [Fintype ρ] [Fintype col] [Fintype α]
    {lam n q t : ℕ} {A : Matrix ρ col α} (hA : A.IsOrthogonalArray lam n q t) :
    coveringArrayNumber t n q ≤ lam * q ^ t :=
  hA.card_rows ▸ coveringArrayNumber_le_of_isCoveringArray hA.isCoveringArray

/-- Covering array number of strength `0`: `CAN(0, n, q) = 1` whenever `1 ≤ q`. -/
theorem coveringArrayNumber_zero_strength {n q : ℕ} (hq : 1 ≤ q) :
    coveringArrayNumber 0 n q = 1 := by
  apply le_antisymm
  · have hA : (Matrix.of fun (_ : Fin 1) (_ : Fin n) ↦ (⟨0, hq⟩ : Fin q)).IsCoveringArray
        0 n q := by
      rw [isCoveringArray_iff]
      refine ⟨Fintype.card_fin n, Fintype.card_fin q, hq, Nat.zero_le n, fun T hT _ ↦ ?_⟩
      have hT0 := Finset.card_eq_zero.mp hT
      exact ⟨0, fun c ↦ False.elim (by simpa [hT0] using c.2)⟩
    simpa using coveringArrayNumber_le_of_isCoveringArray hA
  · simpa using pow_le_coveringArrayNumber (n := n) hq (Nat.zero_le n)

/-- Exact evaluation `CAN(2, 3, 2) = 4`, witnessed by `Matrix.oaFourThreeTwo`. -/
theorem coveringArrayNumber_two_three_two : coveringArrayNumber 2 3 2 = 4 := by
  apply le_antisymm
  · simpa using coveringArrayNumber_le_of_isOrthogonalArray isOrthogonalArray_oaFourThreeTwo
  · simpa using pow_le_coveringArrayNumber (t := 2) (n := 3) (q := 2) (by omega) (by omega)

end CoveringArrayNumber

section CoveringArrayExamples

/-- `Matrix.oaFourThreeTwo` is a concrete `CA(4; 2, 3, 2)` covering array. -/
theorem isCoveringArray_oaFourThreeTwo : oaFourThreeTwo.IsCoveringArray 2 3 2 :=
  isOrthogonalArray_oaFourThreeTwo.isCoveringArray

/-- The `4 × 3` all-zero binary matrix is not a `CA(4; 2, 3, 2)` covering array. -/
theorem not_isCoveringArray_zero_fin_four_three_two :
    ¬ (0 : Matrix (Fin 4) (Fin 3) (Fin 2)).IsCoveringArray 2 3 2 := by
  rw [isCoveringArray_iff]
  decide

end CoveringArrayExamples

end Matrix
