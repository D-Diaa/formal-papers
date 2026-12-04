module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Determinantal Syzygies, Laplace Expansion Vectors, and Kurano Generators

This module develops the foundational algebra of determinantal syzygies of a matrix
`D : Matrix (Fin M) (Fin N) S` over a commutative ring `S`. Given a minor size `t : ℕ`, we index
the `t × t` minors of `D` by `PaperLib.Matrix.MinorIdx M N t`, construct the minor evaluation
linear map `PaperLib.Matrix.minorEvalLinearMap` and its kernel `PaperLib.Matrix.minorSyzygyModule`,
formalize the row and column Laplace expansion vectors together with Type I (repeated-row and
repeated-column) and Type II (row-difference and row-column-difference) determinantal syzygies, and
define the four Kurano generator sets `PaperLib.Matrix.kuranoS1`, `PaperLib.Matrix.kuranoS2`,
`PaperLib.Matrix.kuranoS3`, `PaperLib.Matrix.kuranoS4` and their union
`PaperLib.Matrix.kuranoGeneratorSet`.

## Main declarations

- `PaperLib.Matrix.MinorIdx`: index structure `(I, J)` of `t`-element row and column subsets of
  `Fin M` and `Fin N`, with `PaperLib.Matrix.MinorIdx.equivPowersetCardProd` and
  `PaperLib.Matrix.MinorIdx.card`.
- `PaperLib.Matrix.MinorIdx.IsBottomBlock`, `PaperLib.Matrix.SupportMinorIdx`: predicate and
  subtype for `(r + 1) × (r + 1)` minors of an `(m + r) × n` matrix that involve all of the last
  `r` rows, with `PaperLib.Matrix.MinorIdx.isBottomBlock_iff_exists_topRow`,
  `PaperLib.Matrix.MinorIdx.isBottomBlock_iff_existsUnique_topRow'`, and
  `PaperLib.Matrix.card_supportMinorIdx`.
- `PaperLib.Matrix.orderedSubmatrix`, `PaperLib.Matrix.minorAt`: the `t × t` ordered submatrix and
  minor determinant associated to sorted row and column finsets, with ring-homomorphism
  compatibility `PaperLib.Matrix.map_orderedSubmatrix` and `PaperLib.Matrix.map_minorAt`.
- `PaperLib.Matrix.minorEvalLinearMap`, `PaperLib.Matrix.minorSyzygyModule`: the `S`-linear
  evaluation map sending a formal linear combination of `t × t` minors to `S` and its syzygy kernel
  submodule.
- `PaperLib.Matrix.eraseOrderEmb`, `PaperLib.Matrix.card_eraseOrderEmb`,
  `PaperLib.Matrix.orderEmbOfFin_eraseOrderEmb`, `PaperLib.Matrix.eraseOrderEmb_injective`: erasing
  the `a`-th element of a sorted `(t + 1)`-element finset and identifying its order embedding with
  `a.succAboveOrderEmb.trans (I.orderEmbOfFin hI)`.
- `PaperLib.Matrix.repeatedRowSyzygy`, `PaperLib.Matrix.repeatedColSyzygy`,
  `PaperLib.Matrix.rowExpansionVec`, `PaperLib.Matrix.colExpansionVec`,
  `PaperLib.Matrix.rowDiffSyzygy`, `PaperLib.Matrix.rowColDiffSyzygy`: formal Laplace expansion
  vectors and Type I / Type II determinantal syzygies, together with their Laplace evaluation
  identities and syzygy-module membership theorems.
- `PaperLib.Matrix.sum_rowExpansionVec_eq_sum_colExpansionVec`,
  `PaperLib.Matrix.rowColDiffSyzygy_zero_eq_sub_sum`,
  `PaperLib.Matrix.rowExpansionVec_sub_colExpansionVec_mem_span`: double-counting identity for row
  and column Laplace expansion vectors and reduction of all Type II syzygies to the reduced
  `a ≠ 0`, `b ≠ 0` differences.
- `PaperLib.Matrix.kuranoS1`, `PaperLib.Matrix.kuranoS2`, `PaperLib.Matrix.kuranoS3`,
  `PaperLib.Matrix.kuranoS4`, `PaperLib.Matrix.kuranoGeneratorSet`,
  `PaperLib.Matrix.kuranoGeneratorSet_subset_minorSyzygyModule`,
  `PaperLib.Matrix.image_comp_kuranoGeneratorSet`: the four Kurano generator families, their
  inclusion in the determinantal syzygy module, and their invariance under ring specialization.
-/

public section

namespace PaperLib

namespace Matrix

variable {M N t : ℕ} {S S' : Type*} [CommRing S] [CommRing S']

/-! ### Minor indices and bottom-block support minor indices -/

/-- Index pair `(I, J)` of `t`-element row and column subsets for a `t × t` minor of an
`M × N` matrix. -/
@[ext]
structure MinorIdx (M N t : ℕ) where
  /-- The `t`-element subset of row indices. -/
  rowSet : Finset (Fin M)
  /-- The `t`-element subset of column indices. -/
  colSet : Finset (Fin N)
  /-- The row index subset has cardinality `t`. -/
  card_rowSet : rowSet.card = t
  /-- The column index subset has cardinality `t`. -/
  card_colSet : colSet.card = t
  deriving DecidableEq

/-- Canonical equivalence between `MinorIdx M N t` and the product of the `t`-element powersets of
`Fin M` and `Fin N`. -/
def MinorIdx.equivPowersetCardProd (M N t : ℕ) :
    MinorIdx M N t ≃
      ↑((Finset.univ : Finset (Fin M)).powersetCard t) ×
        ↑((Finset.univ : Finset (Fin N)).powersetCard t) where
  toFun idx :=
    (⟨idx.rowSet, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, idx.card_rowSet⟩⟩,
     ⟨idx.colSet, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, idx.card_colSet⟩⟩)
  invFun p :=
    ⟨p.1.1, p.2.1, (Finset.mem_powersetCard.mp p.1.2).2, (Finset.mem_powersetCard.mp p.2.2).2⟩
  left_inv idx := by cases idx; rfl
  right_inv p := by rcases p with ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩; rfl

instance (M N t : ℕ) : Fintype (MinorIdx M N t) :=
  Fintype.ofEquiv _ (MinorIdx.equivPowersetCardProd M N t).symm

/-- The number of `t × t` minor indices of an `M × N` matrix is `M.choose t * N.choose t`. -/
@[simp, grind =]
theorem MinorIdx.card (M N t : ℕ) :
    Fintype.card (MinorIdx M N t) = M.choose t * N.choose t := by
  rw [Fintype.card_congr (MinorIdx.equivPowersetCardProd M N t), Fintype.card_prod,
    Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Predicate expressing that an `(r + 1) × (r + 1)` minor of an `(m + r) × n` matrix involves all
of the last `r` rows `Fin.natAdd m i` (`i : Fin r`). -/
def MinorIdx.IsBottomBlock (m r n : ℕ) (idx : MinorIdx (m + r) n (r + 1)) : Prop :=
  ∀ i : Fin r, Fin.natAdd m i ∈ idx.rowSet

/-- Definitional unfolding of `MinorIdx.IsBottomBlock`. -/
theorem MinorIdx.isBottomBlock_def (m r n : ℕ) (idx : MinorIdx (m + r) n (r + 1)) :
    idx.IsBottomBlock m r n = (∀ i : Fin r, Fin.natAdd m i ∈ idx.rowSet) := by
  rfl

/-- Characterization of `MinorIdx.IsBottomBlock` by membership of all last `r` row indices. -/
theorem MinorIdx.isBottomBlock_iff (m r n : ℕ) (idx : MinorIdx (m + r) n (r + 1)) :
    idx.IsBottomBlock m r n ↔ ∀ i : Fin r, Fin.natAdd m i ∈ idx.rowSet :=
  Iff.rfl

instance (m r n : ℕ) : DecidablePred (MinorIdx.IsBottomBlock m r n) :=
  fun idx => inferInstanceAs (Decidable (∀ i : Fin r, Fin.natAdd m i ∈ idx.rowSet))

private theorem fin_natAdd_injective (m r : ℕ) :
    Function.Injective (Fin.natAdd m : Fin r → Fin (m + r)) := by
  intro i j hij
  ext
  have hval : m + (i : ℕ) = m + (j : ℕ) := congrArg Fin.val hij
  omega

private theorem mem_image_natAdd_iff {m r : ℕ} (x : Fin (m + r)) :
    x ∈ (Finset.univ : Finset (Fin r)).image (Fin.natAdd m) ↔ m ≤ (x : ℕ) := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    rw [← hi]
    simp
  · intro hx
    refine ⟨⟨(x : ℕ) - m, by omega⟩, ?_⟩
    ext
    simp [Nat.add_sub_of_le hx]

private theorem castAdd_notMem_image_natAdd {m r : ℕ} (h : Fin m) :
    Fin.castAdd r h ∉ (Finset.univ : Finset (Fin r)).image (Fin.natAdd m) := by
  rw [mem_image_natAdd_iff]
  simp only [Fin.val_castAdd, not_le]
  exact h.isLt

private theorem card_image_natAdd (m r : ℕ) :
    ((Finset.univ : Finset (Fin r)).image (Fin.natAdd m)).card = r := by
  rw [Finset.card_image_of_injective _ (fin_natAdd_injective m r), Finset.card_fin]

private theorem card_insert_castAdd_image_natAdd {m r : ℕ} (h : Fin m) :
    (insert (Fin.castAdd r h) ((Finset.univ : Finset (Fin r)).image (Fin.natAdd m))).card =
      r + 1 := by
  rw [Finset.card_insert_of_notMem (castAdd_notMem_image_natAdd h), card_image_natAdd]

/-- Injectivity of the map assigning to a top-block row `h : Fin m` the `(r + 1)`-element row set
consisting of `Fin.castAdd r h` together with the bottom `r` rows. -/
theorem MinorIdx.insert_castAdd_image_natAdd_injective (m r : ℕ) :
    Function.Injective (fun h : Fin m =>
      insert (Fin.castAdd r h) ((Finset.univ : Finset (Fin r)).image (Fin.natAdd m))) := by
  intro h₁ h₂ heq
  dsimp only at heq
  have hmem :
      Fin.castAdd r h₁ ∈
        insert (Fin.castAdd r h₂) ((Finset.univ : Finset (Fin r)).image (Fin.natAdd m)) := by
    rw [← heq]
    exact Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hmem with hcast | hbot
  · ext
    simpa using congrArg Fin.val hcast
  · exact False.elim (castAdd_notMem_image_natAdd h₁ hbot)

/-- An `(r + 1) × (r + 1)` minor of an `(m + r) × n` matrix involves all of the last `r` rows if
and only if its row set is obtained by adjoining a top-block row `Fin.castAdd r h` (`h : Fin m`)
to the bottom `r` rows. -/
theorem MinorIdx.isBottomBlock_iff_exists_topRow {m r n : ℕ}
    (idx : MinorIdx (m + r) n (r + 1)) :
    idx.IsBottomBlock m r n ↔
      ∃ h : Fin m, idx.rowSet = insert (Fin.castAdd r h) (Finset.univ.image (Fin.natAdd m)) := by
  let B : Finset (Fin (m + r)) := Finset.univ.image (Fin.natAdd m)
  constructor
  · intro hbot
    have hsub : B ⊆ idx.rowSet := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hbot i
    have hcard_sdiff : (idx.rowSet \ B).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, idx.card_rowSet, card_image_natAdd]
      omega
    rcases Finset.card_eq_one.mp hcard_sdiff with ⟨x, hx⟩
    have hx_mem : x ∈ idx.rowSet \ B := by
      rw [hx]
      exact Finset.mem_singleton_self x
    have hx_not_B : x ∉ B := (Finset.mem_sdiff.mp hx_mem).2
    have hx_lt : (x : ℕ) < m := by
      have hnot : ¬m ≤ (x : ℕ) := fun hle => hx_not_B ((mem_image_natAdd_iff x).mpr hle)
      omega
    let h : Fin m := ⟨(x : ℕ), hx_lt⟩
    have hcast : Fin.castAdd r h = x := by
      ext
      rfl
    refine ⟨h, ?_⟩
    calc
      idx.rowSet = (idx.rowSet \ B) ∪ B := (Finset.sdiff_union_of_subset hsub).symm
      _ = {x} ∪ B := by rw [hx]
      _ = insert (Fin.castAdd r h) B := by rw [← hcast, Finset.singleton_union]
  · rintro ⟨h, hrow⟩ i
    rw [hrow]
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- Backwards-compatible alias for `MinorIdx.isBottomBlock_iff_exists_topRow` (see
`MinorIdx.isBottomBlock_iff_existsUnique_topRow'` for the `∃!` formulation). -/
theorem MinorIdx.isBottomBlock_iff_existsUnique_topRow {m r n : ℕ}
    (idx : MinorIdx (m + r) n (r + 1)) :
    idx.IsBottomBlock m r n ↔
      ∃ h : Fin m, idx.rowSet = insert (Fin.castAdd r h) (Finset.univ.image (Fin.natAdd m)) :=
  idx.isBottomBlock_iff_exists_topRow

export MinorIdx (isBottomBlock_iff_existsUnique_topRow)

/-- Unique-existence (`∃!`) variant of `MinorIdx.isBottomBlock_iff_exists_topRow`. -/
theorem MinorIdx.isBottomBlock_iff_existsUnique_topRow' {m r n : ℕ}
    (idx : MinorIdx (m + r) n (r + 1)) :
    idx.IsBottomBlock m r n ↔
      ∃! h : Fin m, idx.rowSet = insert (Fin.castAdd r h) (Finset.univ.image (Fin.natAdd m)) := by
  rw [idx.isBottomBlock_iff_exists_topRow]
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, hh, fun h' hh' => ?_⟩
    exact MinorIdx.insert_castAdd_image_natAdd_injective m r (hh'.symm.trans hh)
  · rintro ⟨h, hh, _⟩
    exact ⟨h, hh⟩

/-- The subtype of `(r + 1) × (r + 1)` minor indices of an `(m + r) × n` matrix that involve all
of the last `r` rows. -/
abbrev SupportMinorIdx (m r n : ℕ) : Type :=
  {idx : MinorIdx (m + r) n (r + 1) // idx.IsBottomBlock m r n}

/-- Explicit bijection between `SupportMinorIdx m r n` and pairs consisting of a top-block row
`Fin m` and an `(r + 1)`-element column subset of `Fin n`. -/
noncomputable def SupportMinorIdx.equivFinProdPowersetCard (m r n : ℕ) :
    SupportMinorIdx m r n ≃
      Fin m × ↑((Finset.univ : Finset (Fin n)).powersetCard (r + 1)) :=
  (Equiv.ofBijective
    (fun p : Fin m × ↑((Finset.univ : Finset (Fin n)).powersetCard (r + 1)) =>
      (⟨⟨insert (Fin.castAdd r p.1) (Finset.univ.image (Fin.natAdd m)),
         p.2.1,
         by exact card_insert_castAdd_image_natAdd p.1,
         by exact (Finset.mem_powersetCard.mp p.2.2).2⟩,
        by
          exact fun i =>
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩ :
        SupportMinorIdx m r n))
    (by
      refine ⟨?_, ?_⟩
      · rintro ⟨h₁, ⟨J₁, hJ₁⟩⟩ ⟨h₂, ⟨J₂, hJ₂⟩⟩ heq
        have hidx : _ = _ := congrArg Subtype.val heq
        have hrow :
            insert (Fin.castAdd r h₁) (Finset.univ.image (Fin.natAdd m)) =
              insert (Fin.castAdd r h₂) (Finset.univ.image (Fin.natAdd m)) :=
          congrArg MinorIdx.rowSet hidx
        have hcol : J₁ = J₂ := congrArg MinorIdx.colSet hidx
        have hh : h₁ = h₂ := MinorIdx.insert_castAdd_image_natAdd_injective m r hrow
        subst hh hcol
        rfl
      · rintro ⟨idx, hidx⟩
        rcases (idx.isBottomBlock_iff_exists_topRow).mp hidx with ⟨h, hrow⟩
        refine ⟨(h, ⟨idx.colSet,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, idx.card_colSet⟩⟩), ?_⟩
        ext <;> simp [← hrow])).symm

/-- The number of bottom-block `(r + 1) × (r + 1)` support minor indices of an `(m + r) × n`
matrix is `m * n.choose (r + 1)`. -/
@[simp]
theorem card_supportMinorIdx (m r n : ℕ) :
    Fintype.card (SupportMinorIdx m r n) = m * n.choose (r + 1) := by
  rw [Fintype.card_congr (SupportMinorIdx.equivFinProdPowersetCard m r n),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-! ### Ordered submatrices, minor determinants, and the minor syzygy module -/

/-- The `t × t` submatrix of `D : Matrix (Fin M) (Fin N) S` extracted along `t`-element row and
column subsets `I` and `J` in increasing order via `Finset.orderEmbOfFin`. -/
def orderedSubmatrix (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t) (hJ : J.card = t) :
    Matrix (Fin t) (Fin t) S :=
  D.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)

omit [CommRing S] in
/-- Definitional unfolding of `PaperLib.Matrix.orderedSubmatrix`. -/
theorem orderedSubmatrix_def (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t) (hJ : J.card = t) :
    orderedSubmatrix D I J hI hJ = D.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ) := by
  rfl

omit [CommRing S] in
/-- Entry of `orderedSubmatrix D I J hI hJ` at `(a, b) : Fin t × Fin t`. -/
@[simp, grind =]
theorem orderedSubmatrix_apply (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t) (hJ : J.card = t)
    (a b : Fin t) :
    orderedSubmatrix D I J hI hJ a b = D (I.orderEmbOfFin hI a) (J.orderEmbOfFin hJ b) := by
  rfl

/-- Mapping a matrix entrywise by a ring homomorphism commutes with
`PaperLib.Matrix.orderedSubmatrix`. -/
@[simp, grind =]
theorem map_orderedSubmatrix (f : S →+* S') (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t) (hJ : J.card = t) :
    orderedSubmatrix (D.map f) I J hI hJ = (orderedSubmatrix D I J hI hJ).map f := by
  rfl

/-- The `t × t` minor determinant of `D : Matrix (Fin M) (Fin N) S` at `idx : MinorIdx M N t`. -/
def minorAt (D : Matrix (Fin M) (Fin N) S) (idx : MinorIdx M N t) : S :=
  (orderedSubmatrix D idx.rowSet idx.colSet idx.card_rowSet idx.card_colSet).det

/-- Definitional unfolding of `PaperLib.Matrix.minorAt`. -/
theorem minorAt_def (D : Matrix (Fin M) (Fin N) S) (idx : MinorIdx M N t) :
    minorAt D idx =
      (orderedSubmatrix D idx.rowSet idx.colSet idx.card_rowSet idx.card_colSet).det := by
  rfl

/-- Applying a ring homomorphism `f : S →+* S'` to a `t × t` minor of `D` yields the corresponding
`t × t` minor of `D.map f`. -/
@[simp, grind =]
theorem map_minorAt (f : S →+* S') (D : Matrix (Fin M) (Fin N) S)
    (idx : MinorIdx M N t) :
    f (minorAt D idx) = minorAt (D.map f) idx := by
  simp [minorAt, f.map_det, RingHom.mapMatrix_apply]

/-- The `S`-linear evaluation map `(MinorIdx M N t → S) →ₗ[S] S` sending a formal linear
combination `v` of `t × t` minor indices to `∑ idx, v idx * minorAt D idx`. -/
def minorEvalLinearMap (D : Matrix (Fin M) (Fin N) S) :
    (MinorIdx M N t → S) →ₗ[S] S where
  toFun v := ∑ idx : MinorIdx M N t, v idx * minorAt D idx
  map_add' u v := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]

/-- Evaluation of `PaperLib.Matrix.minorEvalLinearMap` on a vector `v : MinorIdx M N t → S`. -/
@[grind =]
theorem minorEvalLinearMap_apply (D : Matrix (Fin M) (Fin N) S) (v : MinorIdx M N t → S) :
    minorEvalLinearMap D v = ∑ idx : MinorIdx M N t, v idx * minorAt D idx := by
  rfl

/-- Evaluation of `PaperLib.Matrix.minorEvalLinearMap` on a single basis vector
`Pi.single idx c`. -/
@[simp, grind =]
theorem minorEvalLinearMap_single
    (D : Matrix (Fin M) (Fin N) S) (idx : MinorIdx M N t) (c : S) :
    minorEvalLinearMap D (Pi.single idx c) = c * minorAt D idx := by
  rw [minorEvalLinearMap_apply, Finset.sum_eq_single idx]
  · simp
  · intro idx' _ hne
    simp [Pi.single_eq_of_ne hne]
  · intro hnotMem
    exact False.elim (hnotMem (Finset.mem_univ idx))

/-- Compatibility of `PaperLib.Matrix.minorEvalLinearMap` with a ring homomorphism
`f : S →+* S'`. -/
theorem minorEvalLinearMap_comp (f : S →+* S') (D : Matrix (Fin M) (Fin N) S)
    (v : MinorIdx M N t → S) :
    minorEvalLinearMap (D.map f) (f ∘ v) = f (minorEvalLinearMap D v) := by
  simp [minorEvalLinearMap_apply, map_sum]

/-- The syzygy module of the `t × t` minors of `D`, defined as the kernel of
`minorEvalLinearMap D`. -/
def minorSyzygyModule (D : Matrix (Fin M) (Fin N) S) :
    Submodule S (MinorIdx M N t → S) :=
  LinearMap.ker (minorEvalLinearMap (t := t) D)

/-- Definitional unfolding of `PaperLib.Matrix.minorSyzygyModule`. -/
theorem minorSyzygyModule_def (D : Matrix (Fin M) (Fin N) S) :
    minorSyzygyModule (t := t) D = LinearMap.ker (minorEvalLinearMap (t := t) D) := by
  rfl

/-- A vector `v : MinorIdx M N t → S` belongs to `minorSyzygyModule D` if and only if
`minorEvalLinearMap D v = 0`. -/
@[simp, grind =]
theorem mem_minorSyzygyModule_iff (D : Matrix (Fin M) (Fin N) S) (v : MinorIdx M N t → S) :
    v ∈ minorSyzygyModule D ↔ minorEvalLinearMap D v = 0 :=
  Iff.rfl

/-- Ring homomorphisms map syzygies of `D` to syzygies of `D.map f`. -/
theorem comp_mem_minorSyzygyModule (f : S →+* S') {D : Matrix (Fin M) (Fin N) S}
    {v : MinorIdx M N t → S} (hv : v ∈ minorSyzygyModule D) :
    f ∘ v ∈ minorSyzygyModule (D.map f) := by
  rw [mem_minorSyzygyModule_iff] at hv ⊢
  rw [minorEvalLinearMap_comp, hv, map_zero]

/-! ### Erasing the `a`-th element of a sorted finset -/

/-- The `t`-element finset obtained by erasing the `a`-th element (in increasing order) from a
`(t + 1)`-element finset `I : Finset (Fin M)`. -/
def eraseOrderEmb (I : Finset (Fin M)) (hI : I.card = t + 1) (a : Fin (t + 1)) :
    Finset (Fin M) :=
  I.erase (I.orderEmbOfFin hI a)

/-- Definitional unfolding of `PaperLib.Matrix.eraseOrderEmb`. -/
theorem eraseOrderEmb_def (I : Finset (Fin M)) (hI : I.card = t + 1) (a : Fin (t + 1)) :
    eraseOrderEmb I hI a = I.erase (I.orderEmbOfFin hI a) := by
  rfl

/-- Erasing the `a`-th element of a `(t + 1)`-element finset `I` produces a finset of cardinality
`t`. -/
@[simp, grind =]
theorem card_eraseOrderEmb (I : Finset (Fin M)) (hI : I.card = t + 1) (a : Fin (t + 1)) :
    (eraseOrderEmb I hI a).card = t := by
  rw [eraseOrderEmb, Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I hI a), hI,
    Nat.add_sub_cancel]

/-- The order embedding of `eraseOrderEmb I hI a` equals the composition of `a.succAboveOrderEmb`
with `I.orderEmbOfFin hI`. -/
theorem orderEmbOfFin_eraseOrderEmb (I : Finset (Fin M)) (hI : I.card = t + 1)
    (a : Fin (t + 1)) :
    (eraseOrderEmb I hI a).orderEmbOfFin (card_eraseOrderEmb I hI a) =
      a.succAboveOrderEmb.trans (I.orderEmbOfFin hI) :=
  (Finset.orderEmbOfFin_unique' (card_eraseOrderEmb I hI a) fun j =>
    Finset.mem_erase.mpr
      ⟨(I.orderEmbOfFin hI).injective.ne (a.succAbove_ne j),
        Finset.orderEmbOfFin_mem I hI _⟩).symm

/-- Pointwise evaluation of `(eraseOrderEmb I hI a).orderEmbOfFin`. -/
@[simp, grind =]
theorem orderEmbOfFin_eraseOrderEmb_apply (I : Finset (Fin M)) (hI : I.card = t + 1)
    (a : Fin (t + 1)) (i : Fin t) :
    (eraseOrderEmb I hI a).orderEmbOfFin (card_eraseOrderEmb I hI a) i =
      I.orderEmbOfFin hI (a.succAbove i) := by
  rw [orderEmbOfFin_eraseOrderEmb]
  rfl

/-- Coercion to a function of `(eraseOrderEmb I hI a).orderEmbOfFin`. -/
theorem coe_orderEmbOfFin_eraseOrderEmb (I : Finset (Fin M)) (hI : I.card = t + 1)
    (a : Fin (t + 1)) :
    ⇑((eraseOrderEmb I hI a).orderEmbOfFin (card_eraseOrderEmb I hI a)) =
      ⇑(I.orderEmbOfFin hI) ∘ a.succAbove := by
  funext i
  exact orderEmbOfFin_eraseOrderEmb_apply I hI a i

/-- Erasing distinct index positions from a sorted `(t + 1)`-element finset yields distinct
`t`-element finsets. -/
theorem eraseOrderEmb_injective (I : Finset (Fin M)) (hI : I.card = t + 1) :
    Function.Injective (eraseOrderEmb I hI) := by
  intro a b hab
  have hmem : I.orderEmbOfFin hI a ∉ eraseOrderEmb I hI b := by
    rw [← hab, eraseOrderEmb]
    exact Finset.notMem_erase _ _
  rw [eraseOrderEmb, Finset.mem_erase, not_and_or, not_not] at hmem
  rcases hmem with heq | hnotI
  · exact (I.orderEmbOfFin hI).injective heq
  · exact False.elim (hnotI (Finset.orderEmbOfFin_mem I hI a))

omit [CommRing S] in
/-- The ordered submatrix obtained by erasing the `a`-th row of `I` and `b`-th column of `J` agrees
with the `(a.succAbove, b.succAbove)` submatrix of `orderedSubmatrix D I J hI hJ`. -/
@[simp, grind =]
theorem orderedSubmatrix_eraseOrderEmb (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1)
    (a b : Fin (t + 1)) :
    orderedSubmatrix D (eraseOrderEmb I hI a) (eraseOrderEmb J hJ b)
      (card_eraseOrderEmb I hI a) (card_eraseOrderEmb J hJ b) =
      (orderedSubmatrix D I J hI hJ).submatrix a.succAbove b.succAbove := by
  ext i j
  simp [orderedSubmatrix_apply]

omit [CommRing S] in
/-- The ordered submatrix obtained by erasing the `b`-th column of `J` agrees with the
`(Fin.succ, b.succAbove)` submatrix of `D.submatrix (Fin.cons h (I.orderEmbOfFin hI))
(J.orderEmbOfFin hJ)`. -/
theorem orderedSubmatrix_eraseOrderEmb_right (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t) (hJ : J.card = t + 1)
    (h : Fin M) (b : Fin (t + 1)) :
    orderedSubmatrix D I (eraseOrderEmb J hJ b) hI (card_eraseOrderEmb J hJ b) =
      (D.submatrix (Fin.cons h (I.orderEmbOfFin hI)) (J.orderEmbOfFin hJ)).submatrix
        Fin.succ b.succAbove := by
  ext i j
  simp [orderedSubmatrix_apply]

omit [CommRing S] in
/-- The ordered submatrix obtained by erasing the `a`-th row of `I` agrees with the
`(a.succAbove, Fin.succ)` submatrix of `D.submatrix (I.orderEmbOfFin hI)
(Fin.cons k (J.orderEmbOfFin hJ))`. -/
theorem orderedSubmatrix_eraseOrderEmb_left (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t)
    (k : Fin N) (a : Fin (t + 1)) :
    orderedSubmatrix D (eraseOrderEmb I hI a) J (card_eraseOrderEmb I hI a) hJ =
      (D.submatrix (I.orderEmbOfFin hI) (Fin.cons k (J.orderEmbOfFin hJ))).submatrix
        a.succAbove Fin.succ := by
  ext i j
  simp [orderedSubmatrix_apply]

/-! ### Formal Laplace expansion vectors and Type I / Type II determinantal syzygies -/

/-- Formal Laplace expansion vector in `MinorIdx M N t → S` corresponding to expanding along the
prepended first row `h` of the `(t + 1) × (t + 1)` matrix with rows `{h} ∪ I` and columns `J`.
When `h ∈ I`, this is a Type I repeated-row syzygy of the `t × t` minors of `D`. -/
def repeatedRowSyzygy (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t) (hJ : J.card = t + 1)
    (h : Fin M) : MinorIdx M N t → S :=
  ∑ b : Fin (t + 1),
    ((-1 : S) ^ (b : ℕ) * D h (J.orderEmbOfFin hJ b)) •
      Pi.single ⟨I, eraseOrderEmb J hJ b, hI, card_eraseOrderEmb J hJ b⟩ 1

/-- Formal Laplace expansion vector in `MinorIdx M N t → S` corresponding to expanding along the
prepended first column `k` of the `(t + 1) × (t + 1)` matrix with rows `I` and columns `{k} ∪ J`.
When `k ∈ J`, this is a Type I repeated-column syzygy of the `t × t` minors of `D`. -/
def repeatedColSyzygy (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t)
    (k : Fin N) : MinorIdx M N t → S :=
  ∑ a : Fin (t + 1),
    ((-1 : S) ^ (a : ℕ) * D (I.orderEmbOfFin hI a) k) •
      Pi.single ⟨eraseOrderEmb I hI a, J, card_eraseOrderEmb I hI a, hJ⟩ 1

/-- Formal Laplace expansion vector in `MinorIdx M N t → S` representing the expansion of the
`(t + 1) × (t + 1)` minor `(I, J)` along its `a`-th row. -/
def rowExpansionVec (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1)
    (a : Fin (t + 1)) : MinorIdx M N t → S :=
  ∑ b : Fin (t + 1),
    ((-1 : S) ^ ((a : ℕ) + (b : ℕ)) * D (I.orderEmbOfFin hI a) (J.orderEmbOfFin hJ b)) •
      Pi.single
        ⟨eraseOrderEmb I hI a, eraseOrderEmb J hJ b,
         card_eraseOrderEmb I hI a, card_eraseOrderEmb J hJ b⟩ 1

/-- Formal Laplace expansion vector in `MinorIdx M N t → S` representing the expansion of the
`(t + 1) × (t + 1)` minor `(I, J)` along its `b`-th column. -/
def colExpansionVec (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1)
    (b : Fin (t + 1)) : MinorIdx M N t → S :=
  ∑ a : Fin (t + 1),
    ((-1 : S) ^ ((a : ℕ) + (b : ℕ)) * D (I.orderEmbOfFin hI a) (J.orderEmbOfFin hJ b)) •
      Pi.single
        ⟨eraseOrderEmb I hI a, eraseOrderEmb J hJ b,
         card_eraseOrderEmb I hI a, card_eraseOrderEmb J hJ b⟩ 1

/-- Type II row-difference determinantal syzygy `|D_{I,J}|_{0,•} - |D_{I,J}|_{a,•}` comparing
Laplace expansion along row `0` and row `a`. -/
def rowDiffSyzygy (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1)
    (a : Fin (t + 1)) : MinorIdx M N t → S :=
  rowExpansionVec D I J hI hJ 0 - rowExpansionVec D I J hI hJ a

/-- Type II row-column-difference determinantal syzygy `|D_{I,J}|_{0,•} - |D_{I,J}|_{•,b}`
comparing Laplace expansion along row `0` and column `b`. -/
def rowColDiffSyzygy (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1)
    (b : Fin (t + 1)) : MinorIdx M N t → S :=
  rowExpansionVec D I J hI hJ 0 - colExpansionVec D I J hI hJ b

/-- Evaluating `minorEvalLinearMap D` on the `a`-th row Laplace expansion vector produces the
`(t + 1) × (t + 1)` minor determinant `(orderedSubmatrix D I J hI hJ).det`. -/
@[simp, grind =]
theorem minorEvalLinearMap_rowExpansionVec (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1)
    (a : Fin (t + 1)) :
    minorEvalLinearMap D (rowExpansionVec D I J hI hJ a) =
      (orderedSubmatrix D I J hI hJ).det := by
  rw [rowExpansionVec, map_sum, _root_.Matrix.det_succ_row (orderedSubmatrix D I J hI hJ) a]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [LinearMap.map_smul, minorEvalLinearMap_single, smul_eq_mul, one_mul, minorAt,
    orderedSubmatrix_eraseOrderEmb, orderedSubmatrix_apply]

/-- Evaluating `minorEvalLinearMap D` on the `b`-th column Laplace expansion vector produces the
`(t + 1) × (t + 1)` minor determinant `(orderedSubmatrix D I J hI hJ).det`. -/
@[simp, grind =]
theorem minorEvalLinearMap_colExpansionVec (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1)
    (b : Fin (t + 1)) :
    minorEvalLinearMap D (colExpansionVec D I J hI hJ b) =
      (orderedSubmatrix D I J hI hJ).det := by
  rw [colExpansionVec, map_sum, _root_.Matrix.det_succ_column (orderedSubmatrix D I J hI hJ) b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.map_smul, minorEvalLinearMap_single, smul_eq_mul, one_mul, minorAt,
    orderedSubmatrix_eraseOrderEmb, orderedSubmatrix_apply]

/-- Evaluating `minorEvalLinearMap D` on `repeatedRowSyzygy D I J hI hJ h` yields the determinant
of the `(t + 1) × (t + 1)` matrix obtained by prepending row `h` to `(I, J)`. -/
theorem minorEvalLinearMap_repeatedRowSyzygy (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t) (hJ : J.card = t + 1)
    (h : Fin M) :
    minorEvalLinearMap D (repeatedRowSyzygy D I J hI hJ h) =
      (D.submatrix (Fin.cons h (I.orderEmbOfFin hI)) (J.orderEmbOfFin hJ)).det := by
  rw [repeatedRowSyzygy, map_sum,
    _root_.Matrix.det_succ_row_zero
      (D.submatrix (Fin.cons h (I.orderEmbOfFin hI)) (J.orderEmbOfFin hJ))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [LinearMap.map_smul, minorEvalLinearMap_single, smul_eq_mul, one_mul, minorAt,
    orderedSubmatrix_eraseOrderEmb_right D I J hI hJ h b]
  rfl

/-- When `h ∈ I`, `repeatedRowSyzygy D I J hI hJ h` evaluates to `0` under
`minorEvalLinearMap D` because the `(t + 1) × (t + 1)` matrix with rows `Fin.cons h
(I.orderEmbOfFin hI)` has a repeated row. -/
@[simp, grind =]
theorem minorEvalLinearMap_repeatedRowSyzygy_of_mem (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t) (hJ : J.card = t + 1)
    {h : Fin M} (hh : h ∈ I) :
    minorEvalLinearMap D (repeatedRowSyzygy D I J hI hJ h) = 0 := by
  rw [minorEvalLinearMap_repeatedRowSyzygy]
  have hrange : h ∈ Set.range (I.orderEmbOfFin hI) := by
    rwa [Finset.range_orderEmbOfFin]
  rcases hrange with ⟨a, ha⟩
  refine _root_.Matrix.det_zero_of_row_eq (i := 0) (j := a.succ) (Fin.succ_ne_zero a).symm ?_
  ext b
  simp [ha]

/-- Evaluating `minorEvalLinearMap D` on `repeatedColSyzygy D I J hI hJ k` yields the determinant
of the `(t + 1) × (t + 1)` matrix obtained by prepending column `k` to `(I, J)`. -/
theorem minorEvalLinearMap_repeatedColSyzygy (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t)
    (k : Fin N) :
    minorEvalLinearMap D (repeatedColSyzygy D I J hI hJ k) =
      (D.submatrix (I.orderEmbOfFin hI) (Fin.cons k (J.orderEmbOfFin hJ))).det := by
  rw [repeatedColSyzygy, map_sum,
    _root_.Matrix.det_succ_column_zero
      (D.submatrix (I.orderEmbOfFin hI) (Fin.cons k (J.orderEmbOfFin hJ)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [LinearMap.map_smul, minorEvalLinearMap_single, smul_eq_mul, one_mul, minorAt,
    orderedSubmatrix_eraseOrderEmb_left D I J hI hJ k a]
  rfl

/-- When `k ∈ J`, `repeatedColSyzygy D I J hI hJ k` evaluates to `0` under
`minorEvalLinearMap D` because the `(t + 1) × (t + 1)` matrix with columns `Fin.cons k
(J.orderEmbOfFin hJ)` has a repeated column. -/
@[simp, grind =]
theorem minorEvalLinearMap_repeatedColSyzygy_of_mem (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t)
    {k : Fin N} (hk : k ∈ J) :
    minorEvalLinearMap D (repeatedColSyzygy D I J hI hJ k) = 0 := by
  rw [minorEvalLinearMap_repeatedColSyzygy]
  have hrange : k ∈ Set.range (J.orderEmbOfFin hJ) := by
    rwa [Finset.range_orderEmbOfFin]
  rcases hrange with ⟨b, hb⟩
  refine _root_.Matrix.det_zero_of_column_eq (i := 0) (j := b.succ) (Fin.succ_ne_zero b).symm ?_
  intro a
  simp [hb]

/-- Every Type I repeated-row vector with `h ∈ I` belongs to `minorSyzygyModule D`. -/
theorem repeatedRowSyzygy_mem_minorSyzygyModule (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t) (hJ : J.card = t + 1)
    {h : Fin M} (hh : h ∈ I) :
    repeatedRowSyzygy D I J hI hJ h ∈ minorSyzygyModule D := by
  rw [mem_minorSyzygyModule_iff, minorEvalLinearMap_repeatedRowSyzygy_of_mem D I J hI hJ hh]

/-- Every Type I repeated-column vector with `k ∈ J` belongs to `minorSyzygyModule D`. -/
theorem repeatedColSyzygy_mem_minorSyzygyModule (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t)
    {k : Fin N} (hk : k ∈ J) :
    repeatedColSyzygy D I J hI hJ k ∈ minorSyzygyModule D := by
  rw [mem_minorSyzygyModule_iff, minorEvalLinearMap_repeatedColSyzygy_of_mem D I J hI hJ hk]

/-- Every Type II row-difference vector belongs to `minorSyzygyModule D`. -/
theorem rowDiffSyzygy_mem_minorSyzygyModule (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1)
    (a : Fin (t + 1)) :
    rowDiffSyzygy D I J hI hJ a ∈ minorSyzygyModule D := by
  rw [mem_minorSyzygyModule_iff, rowDiffSyzygy, map_sub,
    minorEvalLinearMap_rowExpansionVec, minorEvalLinearMap_rowExpansionVec, sub_self]

/-- Every Type II row-column-difference vector belongs to `minorSyzygyModule D`. -/
theorem rowColDiffSyzygy_mem_minorSyzygyModule (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1)
    (b : Fin (t + 1)) :
    rowColDiffSyzygy D I J hI hJ b ∈ minorSyzygyModule D := by
  rw [mem_minorSyzygyModule_iff, rowColDiffSyzygy, map_sub,
    minorEvalLinearMap_rowExpansionVec, minorEvalLinearMap_colExpansionVec, sub_self]

/-! ### Double counting and spanning of all Type II differences by reduced differences -/

/-- The sum of all `t + 1` row Laplace expansion vectors of `(I, J)` equals the sum of all `t + 1`
column Laplace expansion vectors of `(I, J)`. -/
theorem sum_rowExpansionVec_eq_sum_colExpansionVec (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1) :
    ∑ a : Fin (t + 1), rowExpansionVec D I J hI hJ a =
      ∑ b : Fin (t + 1), colExpansionVec D I J hI hJ b := by
  simp only [rowExpansionVec, colExpansionVec]
  exact Finset.sum_comm

/-- The `b = 0` row-column difference syzygy `|D_{I,J}|_{0,•} - |D_{I,J}|_{•,0}` is the sum of the
nonzero row-difference syzygies minus the sum of the nonzero row-column-difference syzygies. -/
theorem rowColDiffSyzygy_zero_eq_sub_sum (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1) :
    rowColDiffSyzygy D I J hI hJ 0 =
      (∑ a ∈ Finset.univ.erase 0, rowDiffSyzygy D I J hI hJ a) -
        (∑ b ∈ Finset.univ.erase 0, rowColDiffSyzygy D I J hI hJ b) := by
  have hsum :
      ∑ a : Fin (t + 1), rowDiffSyzygy D I J hI hJ a =
        ∑ b : Fin (t + 1), rowColDiffSyzygy D I J hI hJ b := by
    simp only [rowDiffSyzygy, rowColDiffSyzygy, Finset.sum_sub_distrib,
      sum_rowExpansionVec_eq_sum_colExpansionVec D I J hI hJ]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (t + 1)))] at hsum
  rw [← Finset.add_sum_erase Finset.univ (fun b => rowColDiffSyzygy D I J hI hJ b)
    (Finset.mem_univ (0 : Fin (t + 1)))] at hsum
  have h0 : rowDiffSyzygy D I J hI hJ 0 = 0 := sub_self _
  rw [h0, zero_add] at hsum
  exact eq_sub_of_add_eq hsum.symm

/-- Every Type II difference `rowExpansionVec D I J hI hJ a - colExpansionVec D I J hI hJ b`
(including `a = 0` or `b = 0`) lies in the `R₀`-submodule (for any ring `R₀` acting on `S`, such as
`ℤ`, `S`, or a base field `K`) spanned by the reduced differences with `a' ≠ 0` and `b' ≠ 0`. -/
theorem rowExpansionVec_sub_colExpansionVec_mem_span {R₀ : Type*} [Ring R₀] [Module R₀ S]
    (D : Matrix (Fin M) (Fin N) S) (I : Finset (Fin M)) (J : Finset (Fin N))
    (hI : I.card = t + 1) (hJ : J.card = t + 1) (a b : Fin (t + 1)) :
    rowExpansionVec D I J hI hJ a - colExpansionVec D I J hI hJ b ∈
      Submodule.span R₀
        ({v | ∃ a' : Fin (t + 1), a' ≠ 0 ∧ v = rowDiffSyzygy D I J hI hJ a'} ∪
          {v | ∃ b' : Fin (t + 1), b' ≠ 0 ∧ v = rowColDiffSyzygy D I J hI hJ b'}) := by
  let G : Set (MinorIdx M N t → S) :=
    {v | ∃ a' : Fin (t + 1), a' ≠ 0 ∧ v = rowDiffSyzygy D I J hI hJ a'} ∪
      {v | ∃ b' : Fin (t + 1), b' ≠ 0 ∧ v = rowColDiffSyzygy D I J hI hJ b'}
  have hrow_mem : ∀ a' : Fin (t + 1), rowDiffSyzygy D I J hI hJ a' ∈ Submodule.span R₀ G := by
    intro a'
    by_cases ha' : a' = 0
    · subst ha'
      simp [rowDiffSyzygy]
    · exact Submodule.subset_span (Or.inl ⟨a', ha', rfl⟩)
  have hcol_ne_mem :
      ∀ b' : Fin (t + 1), b' ≠ 0 → rowColDiffSyzygy D I J hI hJ b' ∈ Submodule.span R₀ G := by
    intro b' hb'
    exact Submodule.subset_span (Or.inr ⟨b', hb', rfl⟩)
  have hcol_mem : ∀ b' : Fin (t + 1), rowColDiffSyzygy D I J hI hJ b' ∈ Submodule.span R₀ G := by
    intro b'
    by_cases hb' : b' = 0
    · subst hb'
      rw [rowColDiffSyzygy_zero_eq_sub_sum D I J hI hJ]
      refine Submodule.sub_mem _ ?_ ?_
      · exact Submodule.sum_mem _ fun a' _ => hrow_mem a'
      · exact Submodule.sum_mem _ fun b' hb' => hcol_ne_mem b' (Finset.ne_of_mem_erase hb')
    · exact hcol_ne_mem b' hb'
  have hdecomp :
      rowExpansionVec D I J hI hJ a - colExpansionVec D I J hI hJ b =
        rowColDiffSyzygy D I J hI hJ b - rowDiffSyzygy D I J hI hJ a := by
    simp [rowColDiffSyzygy, rowDiffSyzygy, sub_sub_sub_cancel_left]
  rw [hdecomp]
  exact Submodule.sub_mem _ (hcol_mem b) (hrow_mem a)

/-! ### The four Kurano generator sets and specialization compatibility -/

/-- Kurano's first generator family `S₁`: Type I repeated-row syzygies
`repeatedRowSyzygy D I J hI hJ h` for `|I| = t`, `|J| = t + 1`, and `h ∈ I`. -/
def kuranoS1 (D : Matrix (Fin M) (Fin N) S) : Set (MinorIdx M N t → S) :=
  {v | ∃ (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t) (hJ : J.card = t + 1)
    (h : Fin M), h ∈ I ∧ v = repeatedRowSyzygy D I J hI hJ h}

/-- Kurano's second generator family `S₂`: Type I repeated-column syzygies
`repeatedColSyzygy D I J hI hJ k` for `|I| = t + 1`, `|J| = t`, and `k ∈ J`. -/
def kuranoS2 (D : Matrix (Fin M) (Fin N) S) : Set (MinorIdx M N t → S) :=
  {v | ∃ (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t)
    (k : Fin N), k ∈ J ∧ v = repeatedColSyzygy D I J hI hJ k}

/-- Kurano's third generator family `S₃`: Type II row-difference syzygies
`rowDiffSyzygy D I J hI hJ a` for `|I| = |J| = t + 1` and `a ≠ 0`. -/
def kuranoS3 (D : Matrix (Fin M) (Fin N) S) : Set (MinorIdx M N t → S) :=
  {v | ∃ (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1)
    (a : Fin (t + 1)), a ≠ 0 ∧ v = rowDiffSyzygy D I J hI hJ a}

/-- Kurano's fourth generator family `S₄`: Type II row-column-difference syzygies
`rowColDiffSyzygy D I J hI hJ b` for `|I| = |J| = t + 1` and `b ≠ 0`. -/
def kuranoS4 (D : Matrix (Fin M) (Fin N) S) : Set (MinorIdx M N t → S) :=
  {v | ∃ (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1)
    (b : Fin (t + 1)), b ≠ 0 ∧ v = rowColDiffSyzygy D I J hI hJ b}

/-- The full Kurano generator set `S = S₁ ∪ S₂ ∪ S₃ ∪ S₄` of determinantal syzygies of the `t × t`
minors of `D`. -/
def kuranoGeneratorSet (D : Matrix (Fin M) (Fin N) S) : Set (MinorIdx M N t → S) :=
  kuranoS1 D ∪ kuranoS2 D ∪ kuranoS3 D ∪ kuranoS4 D

/-- Definitional unfolding of `PaperLib.Matrix.kuranoGeneratorSet`. -/
theorem kuranoGeneratorSet_def (D : Matrix (Fin M) (Fin N) S) :
    (kuranoGeneratorSet D : Set (MinorIdx M N t → S)) =
      kuranoS1 D ∪ kuranoS2 D ∪ kuranoS3 D ∪ kuranoS4 D := by
  rfl

/-- Every vector in `kuranoS1 D` belongs to `minorSyzygyModule D`. -/
theorem kuranoS1_subset_minorSyzygyModule (D : Matrix (Fin M) (Fin N) S) :
    (kuranoS1 D : Set (MinorIdx M N t → S)) ⊆
      (minorSyzygyModule (t := t) D : Set (MinorIdx M N t → S)) := by
  rintro _ ⟨I, J, hI, hJ, h, hh, rfl⟩
  exact repeatedRowSyzygy_mem_minorSyzygyModule D I J hI hJ hh

/-- Every vector in `kuranoS2 D` belongs to `minorSyzygyModule D`. -/
theorem kuranoS2_subset_minorSyzygyModule (D : Matrix (Fin M) (Fin N) S) :
    (kuranoS2 D : Set (MinorIdx M N t → S)) ⊆
      (minorSyzygyModule (t := t) D : Set (MinorIdx M N t → S)) := by
  rintro _ ⟨I, J, hI, hJ, k, hk, rfl⟩
  exact repeatedColSyzygy_mem_minorSyzygyModule D I J hI hJ hk

/-- Every vector in `kuranoS3 D` belongs to `minorSyzygyModule D`. -/
theorem kuranoS3_subset_minorSyzygyModule (D : Matrix (Fin M) (Fin N) S) :
    (kuranoS3 D : Set (MinorIdx M N t → S)) ⊆
      (minorSyzygyModule (t := t) D : Set (MinorIdx M N t → S)) := by
  rintro _ ⟨I, J, hI, hJ, a, _, rfl⟩
  exact rowDiffSyzygy_mem_minorSyzygyModule D I J hI hJ a

/-- Every vector in `kuranoS4 D` belongs to `minorSyzygyModule D`. -/
theorem kuranoS4_subset_minorSyzygyModule (D : Matrix (Fin M) (Fin N) S) :
    (kuranoS4 D : Set (MinorIdx M N t → S)) ⊆
      (minorSyzygyModule (t := t) D : Set (MinorIdx M N t → S)) := by
  rintro _ ⟨I, J, hI, hJ, b, _, rfl⟩
  exact rowColDiffSyzygy_mem_minorSyzygyModule D I J hI hJ b

/-- Every element of `kuranoGeneratorSet D` belongs to the determinantal syzygy module
`minorSyzygyModule D`. -/
theorem kuranoGeneratorSet_subset_minorSyzygyModule (D : Matrix (Fin M) (Fin N) S) :
    (kuranoGeneratorSet D : Set (MinorIdx M N t → S)) ⊆
      (minorSyzygyModule (t := t) D : Set (MinorIdx M N t → S)) := by
  rintro v (((hv | hv) | hv) | hv)
  · exact kuranoS1_subset_minorSyzygyModule D hv
  · exact kuranoS2_subset_minorSyzygyModule D hv
  · exact kuranoS3_subset_minorSyzygyModule D hv
  · exact kuranoS4_subset_minorSyzygyModule D hv

private theorem comp_smul_single_one
    (f : S →+* S') (c : S) (idx : MinorIdx M N t) :
    f ∘ (c • Pi.single idx (1 : S)) = f c • Pi.single idx (1 : S') := by
  ext idx'
  by_cases h : idx' = idx
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

/-- Post-composing `repeatedRowSyzygy D` with a ring homomorphism `f : S →+* S'` yields the
corresponding repeated-row syzygy of `D.map f`. -/
@[simp, grind =]
theorem comp_repeatedRowSyzygy (f : S →+* S') (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t) (hJ : J.card = t + 1)
    (h : Fin M) :
    f ∘ repeatedRowSyzygy D I J hI hJ h = repeatedRowSyzygy (D.map f) I J hI hJ h := by
  ext idx
  simp only [Function.comp_apply, repeatedRowSyzygy, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hsingle := congrFun (comp_smul_single_one f ((-1 : S) ^ (b : ℕ) * D h (J.orderEmbOfFin hJ b))
    ⟨I, eraseOrderEmb J hJ b, hI, card_eraseOrderEmb J hJ b⟩) idx
  simpa [map_mul, map_pow, map_neg, map_one] using hsingle

/-- Post-composing `repeatedColSyzygy D` with a ring homomorphism `f : S →+* S'` yields the
corresponding repeated-column syzygy of `D.map f`. -/
@[simp, grind =]
theorem comp_repeatedColSyzygy (f : S →+* S') (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t)
    (k : Fin N) :
    f ∘ repeatedColSyzygy D I J hI hJ k = repeatedColSyzygy (D.map f) I J hI hJ k := by
  ext idx
  simp only [Function.comp_apply, repeatedColSyzygy, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsingle := congrFun (comp_smul_single_one f ((-1 : S) ^ (a : ℕ) * D (I.orderEmbOfFin hI a) k)
    ⟨eraseOrderEmb I hI a, J, card_eraseOrderEmb I hI a, hJ⟩) idx
  simpa [map_mul, map_pow, map_neg, map_one] using hsingle

/-- Post-composing `rowExpansionVec D` with a ring homomorphism `f : S →+* S'` yields the
corresponding row Laplace expansion vector of `D.map f`. -/
@[simp, grind =]
theorem comp_rowExpansionVec (f : S →+* S') (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1)
    (a : Fin (t + 1)) :
    f ∘ rowExpansionVec D I J hI hJ a = rowExpansionVec (D.map f) I J hI hJ a := by
  ext idx
  simp only [Function.comp_apply, rowExpansionVec, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hsingle := congrFun
    (comp_smul_single_one f
      ((-1 : S) ^ ((a : ℕ) + (b : ℕ)) * D (I.orderEmbOfFin hI a) (J.orderEmbOfFin hJ b))
      ⟨eraseOrderEmb I hI a, eraseOrderEmb J hJ b,
       card_eraseOrderEmb I hI a, card_eraseOrderEmb J hJ b⟩) idx
  simpa [map_mul, map_pow, map_neg, map_one] using hsingle

/-- Post-composing `colExpansionVec D` with a ring homomorphism `f : S →+* S'` yields the
corresponding column Laplace expansion vector of `D.map f`. -/
@[simp, grind =]
theorem comp_colExpansionVec (f : S →+* S') (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1)
    (b : Fin (t + 1)) :
    f ∘ colExpansionVec D I J hI hJ b = colExpansionVec (D.map f) I J hI hJ b := by
  ext idx
  simp only [Function.comp_apply, colExpansionVec, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsingle := congrFun
    (comp_smul_single_one f
      ((-1 : S) ^ ((a : ℕ) + (b : ℕ)) * D (I.orderEmbOfFin hI a) (J.orderEmbOfFin hJ b))
      ⟨eraseOrderEmb I hI a, eraseOrderEmb J hJ b,
       card_eraseOrderEmb I hI a, card_eraseOrderEmb J hJ b⟩) idx
  simpa [map_mul, map_pow, map_neg, map_one] using hsingle

/-- Post-composing `rowDiffSyzygy D` with a ring homomorphism `f : S →+* S'` yields the
corresponding row-difference syzygy of `D.map f`. -/
@[simp, grind =]
theorem comp_rowDiffSyzygy (f : S →+* S') (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1)
    (a : Fin (t + 1)) :
    f ∘ rowDiffSyzygy D I J hI hJ a = rowDiffSyzygy (D.map f) I J hI hJ a := by
  ext idx
  simp only [Function.comp_apply, rowDiffSyzygy, Pi.sub_apply, map_sub]
  rw [← Function.comp_apply (f := f), ← Function.comp_apply (f := f),
    comp_rowExpansionVec, comp_rowExpansionVec]

/-- Post-composing `rowColDiffSyzygy D` with a ring homomorphism `f : S →+* S'` yields the
corresponding row-column-difference syzygy of `D.map f`. -/
@[simp, grind =]
theorem comp_rowColDiffSyzygy (f : S →+* S') (D : Matrix (Fin M) (Fin N) S)
    (I : Finset (Fin M)) (J : Finset (Fin N)) (hI : I.card = t + 1) (hJ : J.card = t + 1)
    (b : Fin (t + 1)) :
    f ∘ rowColDiffSyzygy D I J hI hJ b = rowColDiffSyzygy (D.map f) I J hI hJ b := by
  ext idx
  simp only [Function.comp_apply, rowColDiffSyzygy, Pi.sub_apply, map_sub]
  rw [← Function.comp_apply (f := f), ← Function.comp_apply (f := f),
    comp_rowExpansionVec, comp_colExpansionVec]

/-- Specialization compatibility of `PaperLib.Matrix.kuranoS1` under a ring homomorphism
`f : S →+* S'`. -/
@[simp, grind =]
theorem image_comp_kuranoS1 (f : S →+* S') (D : Matrix (Fin M) (Fin N) S) :
    (f ∘ ·) '' (kuranoS1 D : Set (MinorIdx M N t → S)) = kuranoS1 (D.map f) := by
  ext w
  simp only [Set.mem_image, kuranoS1, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨I, J, hI, hJ, h, hh, rfl⟩, rfl⟩
    exact ⟨I, J, hI, hJ, h, hh, comp_repeatedRowSyzygy f D I J hI hJ h⟩
  · rintro ⟨I, J, hI, hJ, h, hh, rfl⟩
    exact ⟨repeatedRowSyzygy D I J hI hJ h, ⟨I, J, hI, hJ, h, hh, rfl⟩,
      comp_repeatedRowSyzygy f D I J hI hJ h⟩

/-- Specialization compatibility of `PaperLib.Matrix.kuranoS2` under a ring homomorphism
`f : S →+* S'`. -/
@[simp, grind =]
theorem image_comp_kuranoS2 (f : S →+* S') (D : Matrix (Fin M) (Fin N) S) :
    (f ∘ ·) '' (kuranoS2 D : Set (MinorIdx M N t → S)) = kuranoS2 (D.map f) := by
  ext w
  simp only [Set.mem_image, kuranoS2, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨I, J, hI, hJ, k, hk, rfl⟩, rfl⟩
    exact ⟨I, J, hI, hJ, k, hk, comp_repeatedColSyzygy f D I J hI hJ k⟩
  · rintro ⟨I, J, hI, hJ, k, hk, rfl⟩
    exact ⟨repeatedColSyzygy D I J hI hJ k, ⟨I, J, hI, hJ, k, hk, rfl⟩,
      comp_repeatedColSyzygy f D I J hI hJ k⟩

/-- Specialization compatibility of `PaperLib.Matrix.kuranoS3` under a ring homomorphism
`f : S →+* S'`. -/
@[simp, grind =]
theorem image_comp_kuranoS3 (f : S →+* S') (D : Matrix (Fin M) (Fin N) S) :
    (f ∘ ·) '' (kuranoS3 D : Set (MinorIdx M N t → S)) = kuranoS3 (D.map f) := by
  ext w
  simp only [Set.mem_image, kuranoS3, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨I, J, hI, hJ, a, ha, rfl⟩, rfl⟩
    exact ⟨I, J, hI, hJ, a, ha, comp_rowDiffSyzygy f D I J hI hJ a⟩
  · rintro ⟨I, J, hI, hJ, a, ha, rfl⟩
    exact ⟨rowDiffSyzygy D I J hI hJ a, ⟨I, J, hI, hJ, a, ha, rfl⟩,
      comp_rowDiffSyzygy f D I J hI hJ a⟩

/-- Specialization compatibility of `PaperLib.Matrix.kuranoS4` under a ring homomorphism
`f : S →+* S'`. -/
@[simp, grind =]
theorem image_comp_kuranoS4 (f : S →+* S') (D : Matrix (Fin M) (Fin N) S) :
    (f ∘ ·) '' (kuranoS4 D : Set (MinorIdx M N t → S)) = kuranoS4 (D.map f) := by
  ext w
  simp only [Set.mem_image, kuranoS4, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨I, J, hI, hJ, b, hb, rfl⟩, rfl⟩
    exact ⟨I, J, hI, hJ, b, hb, comp_rowColDiffSyzygy f D I J hI hJ b⟩
  · rintro ⟨I, J, hI, hJ, b, hb, rfl⟩
    exact ⟨rowColDiffSyzygy D I J hI hJ b, ⟨I, J, hI, hJ, b, hb, rfl⟩,
      comp_rowColDiffSyzygy f D I J hI hJ b⟩

/-- Specialization compatibility of `PaperLib.Matrix.kuranoGeneratorSet` under any ring
homomorphism `f : S →+* S'`: mapping vectors componentwise by `f` sends `kuranoGeneratorSet D`
onto `kuranoGeneratorSet (D.map f)`. -/
@[simp, grind =]
theorem image_comp_kuranoGeneratorSet (f : S →+* S') (D : Matrix (Fin M) (Fin N) S) :
    (f ∘ ·) '' (kuranoGeneratorSet D : Set (MinorIdx M N t → S)) =
      kuranoGeneratorSet (D.map f) := by
  simp only [kuranoGeneratorSet, Set.image_union, image_comp_kuranoS1, image_comp_kuranoS2,
    image_comp_kuranoS3, image_comp_kuranoS4]

end Matrix

end PaperLib
