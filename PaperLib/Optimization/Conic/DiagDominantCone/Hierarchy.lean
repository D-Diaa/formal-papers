module

public import PaperLib.Optimization.Conic.DiagDominantCone.Scaled
import Mathlib.Data.Finset.Sort

/-!
# The $k$-PSD Closure Hierarchy, Reindexing Equivariance, and Separation Witnesses

This module develops the Blekherman–Parrilo–Thomas $k$-PSD closure hierarchy
`PaperLib.ProperCone.kPsdCone` on `Matrix.SymmFrobenius`, connecting positive semidefiniteness of
$k \times k$ principal submatrices to the dual scaled diagonally dominant cone
`PaperLib.ProperCone.sddDualCone` and dual diagonally dominant cone
`PaperLib.ProperCone.ddDualCone` under standard Lean axioms:

1. **The $k$-PSD closure cone and equivalent characterizations**:
   `PaperLib.ProperCone.kPsdCone ι k`, cardinality-`k` subset characterization
   (`PaperLib.ProperCone.mem_kPsdCone_iff_finset`), and strictly order-preserving embedding
   characterization on `Fin n` (`PaperLib.ProperCone.mem_kPsdCone_fin_iff_orderEmb`).
2. **Inclusion hierarchy and endpoint identifications**:
   `PaperLib.ProperCone.psdCone_le_kPsdCone`, `PaperLib.ProperCone.kPsdCone_card_eq_psdCone`,
   `PaperLib.ProperCone.kPsdCone_fin_self`, `PaperLib.ProperCone.kPsdCone_antitone`
   (`k₂ ≤ k₁ ≤ Fintype.card ι`), and `PaperLib.ProperCone.kPsdCone_two_eq_sddDualCone`
   (`2 ≤ Fintype.card ι`).
3. **Principal reindexing equivariance**:
   invariance of cone membership, metric projections, and Frobenius distances under
   `PaperLib.Matrix.SymmFrobenius.submatrixEquiv` for `ddCone`, `ddDualCone`, `sddCone`,
   `sddDualCone`, and `kPsdCone`.
4. **Two-dimensional coincidence and strict cone separation witnesses**:
   `PaperLib.ProperCone.sddDualCone_fin_two_eq_psdCone`,
   `PaperLib.ProperCone.sddCone_fin_two_eq_psdCone`,
   `PaperLib.ProperCone.exists_mem_ddDualCone_not_mem_sddDualCone_fin_two`, and
   `PaperLib.ProperCone.exists_mem_sddDualCone_not_mem_psdCone_fin_three`.

## Main definitions

- `PaperLib.ProperCone.kPsdCone`.

## Main results

- `PaperLib.ProperCone.mem_kPsdCone_iff_finset`,
  `PaperLib.ProperCone.mem_kPsdCone_fin_iff_orderEmb`.
- `PaperLib.ProperCone.psdCone_le_kPsdCone`, `PaperLib.ProperCone.kPsdCone_card_eq_psdCone`,
  `PaperLib.ProperCone.kPsdCone_fin_self`, `PaperLib.ProperCone.kPsdCone_antitone`,
  `PaperLib.ProperCone.kPsdCone_two_eq_sddDualCone`.
- `PaperLib.ProperCone.submatrixEquiv_mem_ddCone_iff`,
  `PaperLib.ProperCone.submatrixEquiv_mem_ddDualCone_iff`,
  `PaperLib.ProperCone.submatrixEquiv_mem_sddCone_iff`,
  `PaperLib.ProperCone.submatrixEquiv_mem_sddDualCone_iff`,
  `PaperLib.ProperCone.submatrixEquiv_mem_kPsdCone_iff`.
- `PaperLib.ProperCone.sddDualCone_fin_two_eq_psdCone`,
  `PaperLib.ProperCone.sddCone_fin_two_eq_psdCone`,
  `PaperLib.ProperCone.exists_mem_ddDualCone_not_mem_sddDualCone_fin_two`,
  `PaperLib.ProperCone.exists_mem_sddDualCone_not_mem_psdCone_fin_three`.

## References

- A. A. Ahmadi and A. Majumdar, *DSOS and SDSOS Optimization: More Tractable Alternatives to Sum
  of Squares and Semidefinite Optimization*, SIAM J. Appl. Algebra Geom. (2019),
  DOI `10.1137/18m118935x`.
- G. Blekherman, P. A. Parrilo, and R. R. Thomas (eds.), *Semidefinite Optimization and Convex
  Algebraic Geometry*, Society for Industrial and Applied Mathematics, 2012,
  DOI `10.1137/1.9781611972290`.
- E. G. Boman, D. Chen, O. Parekh, and S. Toledo, *On factor width and symmetric H-matrices*,
  Linear Algebra Appl. (2005), DOI `10.1016/j.laa.2005.03.029`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511804441`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI `10.1017/cbo9781139020411`.
-/

public section

namespace PaperLib.ProperCone

/-! ### The $k$-PSD closure cone and equivalent characterizations -/

section KPsdCone

/-- The **$k$-PSD closure proper cone** `PaperLib.ProperCone.kPsdCone ι k` in
`Matrix.SymmFrobenius ι`, consisting of all symmetric matrices whose `k × k` principal submatrices
along injective maps `Fin k ↪ ι` are positive semidefinite. -/
@[expose] noncomputable def kPsdCone (ι : Type*) [Fintype ι] (k : ℕ) :
    _root_.ProperCone ℝ (_root_.Matrix.SymmFrobenius ι) where
  carrier := {X | ∀ e : Fin k ↪ ι, (X.toMatrix.submatrix e e).PosSemidef}
  add_mem' {X Y} hX hY e := by
    rw [map_add, _root_.Matrix.submatrix_add]
    exact (hX e).add (hY e)
  zero_mem' e := by
    rw [map_zero, _root_.Matrix.submatrix_zero]
    exact _root_.Matrix.PosSemidef.zero
  smul_mem' c {X} hX := by
    change ∀ e : Fin k ↪ ι, (((c : ℝ) • X).toMatrix.submatrix e e).PosSemidef
    intro e
    rw [map_smul, _root_.Matrix.submatrix_smul]
    exact (hX e).smul c.2
  isClosed' := by
    have heq : {X : _root_.Matrix.SymmFrobenius ι |
        ∀ e : Fin k ↪ ι, (X.toMatrix.submatrix e e).PosSemidef} =
        ⋂ e : Fin k ↪ ι,
          (fun X : _root_.Matrix.SymmFrobenius ι ↦
            _root_.Matrix.SymmFrobenius.ofIsSymm (X.toMatrix.submatrix e e)
              (X.isSymm_toMatrix.submatrix e)) ⁻¹' (_root_.ProperCone.psdCone (Fin k) : Set _) := by
      ext X; simp [_root_.ProperCone.mem_psdCone_iff]
    rw [heq]
    refine isClosed_iInter fun e ↦ (_root_.ProperCone.psdCone (Fin k)).isClosed.preimage ?_
    let f : _root_.Matrix.SymmFrobenius ι →ₗ[ℝ] _root_.Matrix.SymmFrobenius (Fin k) :=
      { toFun := fun X ↦
          _root_.Matrix.SymmFrobenius.ofIsSymm (X.toMatrix.submatrix e e)
            (X.isSymm_toMatrix.submatrix e)
        map_add' := fun X Y ↦ by ext i j; simp
        map_smul' := fun r X ↦ by ext i j; simp }
    exact LinearMap.continuous_of_finiteDimensional f

/-- Definitional carrier equality for `PaperLib.ProperCone.kPsdCone`. -/
lemma kPsdCone_def (ι : Type*) [Fintype ι] (k : ℕ) :
    (kPsdCone ι k : Set (_root_.Matrix.SymmFrobenius ι)) =
      {X | ∀ e : Fin k ↪ ι, (X.toMatrix.submatrix e e).PosSemidef} :=
  rfl

variable {ι : Type*} [Fintype ι]

/-- Membership characterization for `PaperLib.ProperCone.kPsdCone`. -/
@[grind =] lemma mem_kPsdCone_iff {k : ℕ} {X : _root_.Matrix.SymmFrobenius ι} :
    X ∈ kPsdCone ι k ↔ ∀ e : Fin k ↪ ι, (X.toMatrix.submatrix e e).PosSemidef :=
  Iff.rfl

/-- Subset characterization of `PaperLib.ProperCone.kPsdCone ι k`: `X ∈ kPsdCone ι k` iff for
every `S : Finset ι` of cardinality `k`, the principal submatrix `X.toMatrix.submatrix (↑) (↑)` on
`S` is positive semidefinite. -/
theorem mem_kPsdCone_iff_finset {k : ℕ} {X : _root_.Matrix.SymmFrobenius ι} :
    X ∈ kPsdCone ι k ↔ ∀ S : Finset ι, S.card = k →
      (X.toMatrix.submatrix (Subtype.val : S → ι) Subtype.val).PosSemidef := by
  classical
  rw [mem_kPsdCone_iff]
  refine ⟨fun hX S hS ↦ ?_, fun hX e ↦ ?_⟩
  · have hcard : Fintype.card S = Fintype.card (Fin k) := by simp [hS]
    obtain ⟨β⟩ := Fintype.truncEquivOfCardEq hcard
    let e : Fin k ↪ ι := β.symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hsub : (X.toMatrix.submatrix (Subtype.val : S → ι) Subtype.val).submatrix β.symm β.symm =
        X.toMatrix.submatrix e e := rfl
    have hpsd : ((X.toMatrix.submatrix (Subtype.val : S → ι) Subtype.val).submatrix
        β.symm β.symm).PosSemidef := hsub.symm ▸ hX e
    exact (_root_.Matrix.posSemidef_submatrix_equiv β.symm).mp hpsd
  · let S : Finset ι := Finset.univ.map e
    have hS : S.card = k := by simp [S]
    let β : Fin k ≃ S :=
      { toFun := fun i ↦ ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
        invFun := fun s ↦ (Finset.mem_map.mp s.2).choose
        left_inv := fun i ↦ e.injective (Finset.mem_map.mp
          (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)).choose_spec.2
        right_inv := fun s ↦ Subtype.ext (Finset.mem_map.mp s.2).choose_spec.2 }
    have hsub : (X.toMatrix.submatrix (Subtype.val : S → ι) Subtype.val).submatrix β β =
        X.toMatrix.submatrix e e := rfl
    exact hsub ▸ (_root_.Matrix.posSemidef_submatrix_equiv β).mpr (hX S hS)

/-- Ordered-embedding characterization of `PaperLib.ProperCone.kPsdCone (Fin n) k`: it suffices to
check strictly order-preserving embeddings `e : Fin k ↪o Fin n`. -/
theorem mem_kPsdCone_fin_iff_orderEmb {n k : ℕ} {X : _root_.Matrix.SymmFrobenius (Fin n)} :
    X ∈ kPsdCone (Fin n) k ↔ ∀ e : Fin k ↪o Fin n, (X.toMatrix.submatrix e e).PosSemidef := by
  rw [mem_kPsdCone_iff_finset]
  refine ⟨fun hX e ↦ ?_, fun hX S hS ↦ ?_⟩
  · let S : Finset (Fin n) := Finset.univ.map e.toEmbedding
    have hS : S.card = k := by simp [S]
    let β : Fin k ≃ S :=
      { toFun := fun i ↦ ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
        invFun := fun s ↦ (Finset.mem_map.mp s.2).choose
        left_inv := fun i ↦ e.injective (Finset.mem_map.mp
          (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)).choose_spec.2
        right_inv := fun s ↦ Subtype.ext (Finset.mem_map.mp s.2).choose_spec.2 }
    have hsub : (X.toMatrix.submatrix (Subtype.val : S → Fin n) Subtype.val).submatrix β β =
        X.toMatrix.submatrix e e := rfl
    exact hsub ▸ (_root_.Matrix.posSemidef_submatrix_equiv β).mpr (hX S hS)
  · let e₀ : Fin k ↪o Fin n := S.orderEmbOfFin hS
    let α : Fin k ≃o S := S.orderIsoOfFin hS
    have hsub : (X.toMatrix.submatrix (Subtype.val : S → Fin n) Subtype.val).submatrix
        α.toEquiv α.toEquiv = X.toMatrix.submatrix e₀ e₀ := by
      ext i j; rfl
    exact (_root_.Matrix.posSemidef_submatrix_equiv α.toEquiv).mp (hsub.symm ▸ hX e₀)

/-! ### Inclusion hierarchy and endpoint identifications -/

/-- Every positive semidefinite matrix belongs to `PaperLib.ProperCone.kPsdCone ι k` for every
`k : ℕ`. -/
theorem psdCone_le_kPsdCone (k : ℕ) : _root_.ProperCone.psdCone ι ≤ kPsdCone ι k :=
  fun _ hX e ↦ hX.submatrix e

/-- At `k = Fintype.card ι`, `PaperLib.ProperCone.kPsdCone ι (Fintype.card ι)` equals
`ProperCone.psdCone ι`. -/
@[simp] theorem kPsdCone_card_eq_psdCone :
    kPsdCone ι (Fintype.card ι) = _root_.ProperCone.psdCone ι := by
  classical
  refine le_antisymm (fun X hX ↦ ?_) (psdCone_le_kPsdCone (Fintype.card ι))
  rw [_root_.ProperCone.mem_psdCone_iff]
  have hcard : Fintype.card (Fin (Fintype.card ι)) = Fintype.card ι := Fintype.card_fin _
  obtain ⟨σ⟩ := Fintype.truncEquivOfCardEq hcard
  exact (_root_.Matrix.posSemidef_submatrix_equiv σ).mp (hX σ.toEmbedding)

/-- On `Fin n`, `PaperLib.ProperCone.kPsdCone (Fin n) n = ProperCone.psdCone (Fin n)`. -/
@[simp] theorem kPsdCone_fin_self (n : ℕ) :
    kPsdCone (Fin n) n = _root_.ProperCone.psdCone (Fin n) := by
  simpa using kPsdCone_card_eq_psdCone (ι := Fin n)

/-- Antitonicity of `PaperLib.ProperCone.kPsdCone ι k` in `k` for `k₂ ≤ k₁ ≤ Fintype.card ι`:
`kPsdCone ι k₁ ≤ kPsdCone ι k₂`. -/
theorem kPsdCone_antitone {k₁ k₂ : ℕ} (hk₂₁ : k₂ ≤ k₁) (hk₁ : k₁ ≤ Fintype.card ι) :
    kPsdCone ι k₁ ≤ kPsdCone ι k₂ := by
  classical
  intro X hX
  rw [mem_kPsdCone_iff_finset] at hX ⊢
  intro S₂ hS₂
  have hcompl_card : k₁ - k₂ ≤ (Finset.univ \ S₂).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hS₂]
    omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcompl_card
  have hdisj : Disjoint S₂ T :=
    Finset.disjoint_left.mpr fun x hx₂ hxT ↦ (Finset.mem_sdiff.mp (hT_sub hxT)).2 hx₂
  let S₁ : Finset ι := S₂ ∪ T
  have hS₁_card : S₁.card = k₁ := by
    rw [Finset.card_union_of_disjoint hdisj, hS₂, hT_card]
    omega
  have hpsd₁ : (X.toMatrix.submatrix (Subtype.val : S₁ → ι) Subtype.val).PosSemidef :=
    hX S₁ hS₁_card
  let incl : S₂ → S₁ := fun x ↦ ⟨x.1, Finset.mem_union_left T x.2⟩
  exact hpsd₁.submatrix incl

/-- Whenever `2 ≤ Fintype.card ι`, the `2`-PSD closure cone coincides with the dual scaled
diagonally dominant cone: `PaperLib.ProperCone.kPsdCone ι 2 = PaperLib.ProperCone.sddDualCone ι`.
-/
theorem kPsdCone_two_eq_sddDualCone (hcard : 2 ≤ Fintype.card ι) :
    kPsdCone ι 2 = sddDualCone ι := by
  ext X
  rw [mem_kPsdCone_iff, mem_sddDualCone_iff]
  refine ⟨fun hX ↦ ?_, fun ⟨hdiag, hminor⟩ e ↦ ?_⟩
  · have hex_other : ∀ i : ι, ∃ j : ι, j ≠ i := fun i ↦ by
      classical
      have hpos : 0 < (Finset.univ.erase i).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
        omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      exact ⟨j, Finset.ne_of_mem_erase hj⟩
    have hpair : ∀ (i j : ι) (hij : i ≠ j),
        0 ≤ X.toMatrix i i ∧ X.toMatrix i j ^ 2 ≤ X.toMatrix i i * X.toMatrix j j := by
      intro i j hij
      let e : Fin 2 ↪ ι :=
        { toFun := ![i, j]
          inj' := fun a b hab ↦ by
            fin_cases a <;> fin_cases b <;> simp_all }
      have hsub_symm : (X.toMatrix.submatrix e e).IsSymm := X.isSymm_toMatrix.submatrix e
      let M₂ : _root_.Matrix.SymmFrobenius (Fin 2) :=
        _root_.Matrix.SymmFrobenius.ofIsSymm (X.toMatrix.submatrix e e) hsub_symm
      have hM₂_psd : M₂ ∈ _root_.ProperCone.psdCone (Fin 2) := hX e
      have hM₂_sdd : M₂ ∈ sddDualCone (Fin 2) := psdCone_le_sddDualCone hM₂_psd
      exact ⟨hM₂_sdd.1 0, hM₂_sdd.2 0 1⟩
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
    · obtain ⟨j, hj⟩ := hex_other i
      exact (hpair i j hj.symm).1
    · by_cases hij : i = j
      · subst hij; exact le_of_eq (sq _)
      · exact (hpair i j hij).2
  · let i : ι := e 0
    let j : ι := e 1
    refine _root_.Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (X.isHermitian_toMatrix.submatrix e) fun u ↦ ?_
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, _root_.Matrix.mulVec,
      _root_.Matrix.submatrix_apply]
    change 0 ≤ u 0 * (X.toMatrix i i * u 0 + X.toMatrix i j * u 1) +
      u 1 * (X.toMatrix j i * u 0 + X.toMatrix j j * u 1)
    rw [X.toMatrix_apply_comm j i]
    have habs : |X.toMatrix i j| ≤ √(X.toMatrix i i * X.toMatrix j j) :=
      Real.abs_le_sqrt (hminor i j)
    have hprod : -(u 0 * u 1 * X.toMatrix i j) ≤
        |u 0| * |u 1| * √(X.toMatrix i i * X.toMatrix j j) := by
      calc -(u 0 * u 1 * X.toMatrix i j)
        _ ≤ |u 0 * u 1 * X.toMatrix i j| := neg_le_abs _
        _ = |u 0| * |u 1| * |X.toMatrix i j| := by rw [abs_mul, abs_mul]
        _ ≤ |u 0| * |u 1| * √(X.toMatrix i i * X.toMatrix j j) :=
            mul_le_mul_of_nonneg_left habs (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [Real.sqrt_mul (hdiag i)] at hprod
    have hsq : 0 ≤ (|u 0| * √(X.toMatrix i i) - |u 1| * √(X.toMatrix j j)) ^ 2 := sq_nonneg _
    have hs1 : √(X.toMatrix i i) ^ 2 = X.toMatrix i i := Real.sq_sqrt (hdiag i)
    have hs2 : √(X.toMatrix j j) ^ 2 = X.toMatrix j j := Real.sq_sqrt (hdiag j)
    have hu0 : |u 0| ^ 2 = u 0 ^ 2 := sq_abs _
    have hu1 : |u 1| ^ 2 = u 1 ^ 2 := sq_abs _
    nlinarith [hsq]

end KPsdCone

/-! ### Principal reindexing equivariance across the cone hierarchy -/

section ReindexingEquivariance
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Reindexing along `σ : ι ≃ κ` preserves and reflects membership in
`PaperLib.ProperCone.ddCone`. -/
@[grind =] theorem submatrixEquiv_mem_ddCone_iff [DecidableEq ι] [DecidableEq κ]
    (σ : ι ≃ κ) (X : _root_.Matrix.SymmFrobenius κ) :
    PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X ∈ ddCone ι ↔ X ∈ ddCone κ := by
  rw [mem_ddCone_iff, mem_ddCone_iff, PaperLib.Matrix.SymmFrobenius.toMatrix_submatrixEquiv,
    _root_.Matrix.isRowDiagDominant_submatrix_equiv]
  refine and_congr_left' ⟨fun h a ↦ by simpa using h (σ.symm a), fun h i ↦ h (σ i)⟩

/-- Reindexing along `σ : ι ≃ κ` preserves and reflects membership in
`PaperLib.ProperCone.ddDualCone`. -/
@[grind =] theorem submatrixEquiv_mem_ddDualCone_iff
    (σ : ι ≃ κ) (X : _root_.Matrix.SymmFrobenius κ) :
    PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X ∈ ddDualCone ι ↔ X ∈ ddDualCone κ := by
  rw [mem_ddDualCone_iff, mem_ddDualCone_iff]
  refine ⟨fun h a b ↦ by simpa using h (σ.symm a) (σ.symm b), fun h i j ↦ h (σ i) (σ j)⟩

/-- Reindexing along `σ : ι ≃ κ` preserves and reflects membership in
`PaperLib.ProperCone.sddDualCone`. -/
@[grind =] theorem submatrixEquiv_mem_sddDualCone_iff
    (σ : ι ≃ κ) (X : _root_.Matrix.SymmFrobenius κ) :
    PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X ∈ sddDualCone ι ↔ X ∈ sddDualCone κ := by
  rw [mem_sddDualCone_iff, mem_sddDualCone_iff]
  refine and_congr
    ⟨fun h a ↦ by simpa using h (σ.symm a), fun h i ↦ h (σ i)⟩
    ⟨fun h a b ↦ by simpa using h (σ.symm a) (σ.symm b), fun h i j ↦ h (σ i) (σ j)⟩

/-- Reindexing along `σ : ι ≃ κ` preserves and reflects membership in
`PaperLib.ProperCone.sddCone`. -/
theorem submatrixEquiv_mem_sddCone_iff
    (σ : ι ≃ κ) (X : _root_.Matrix.SymmFrobenius κ) :
    PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X ∈ sddCone ι ↔ X ∈ sddCone κ := by
  rw [← innerDual_sddDualCone, ← innerDual_sddDualCone,
    _root_.ProperCone.mem_innerDual, _root_.ProperCone.mem_innerDual]
  refine ⟨fun h Y hY ↦ ?_, fun h Z hZ ↦ ?_⟩
  · have hZY : PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ Y ∈ sddDualCone ι :=
      (submatrixEquiv_mem_sddDualCone_iff σ Y).mpr hY
    simpa only [(PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ).inner_map_map] using h hZY
  · have hZX : (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ).symm Z ∈ sddDualCone κ := by
      rw [PaperLib.Matrix.SymmFrobenius.submatrixEquiv_symm]
      exact (submatrixEquiv_mem_sddDualCone_iff σ.symm Z).mpr hZ
    have hinner := h hZX
    rwa [← (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ).inner_map_map,
      LinearIsometryEquiv.apply_symm_apply] at hinner

/-- Reindexing along `σ : ι ≃ κ` preserves and reflects membership in
`PaperLib.ProperCone.kPsdCone`. -/
@[grind =] theorem submatrixEquiv_mem_kPsdCone_iff (σ : ι ≃ κ) (k : ℕ)
    (X : _root_.Matrix.SymmFrobenius κ) :
    PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X ∈ kPsdCone ι k ↔ X ∈ kPsdCone κ k := by
  rw [mem_kPsdCone_iff, mem_kPsdCone_iff]
  refine ⟨fun h e ↦ ?_, fun h e ↦ ?_⟩
  · let e' : Fin k ↪ ι := e.trans σ.symm.toEmbedding
    have heq : (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X).toMatrix.submatrix e' e' =
        X.toMatrix.submatrix e e := by ext i j; simp [e']
    exact heq ▸ h e'
  · let e' : Fin k ↪ κ := e.trans σ.toEmbedding
    have heq : X.toMatrix.submatrix e' e' =
        (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X).toMatrix.submatrix e e := by
      ext i j; simp [e']
    exact heq ▸ h e'

/-- Metric projection onto `PaperLib.ProperCone.ddCone` commutes with `submatrixEquiv`. -/
theorem ddCone_proj_submatrixEquiv [DecidableEq ι] [DecidableEq κ]
    (σ : ι ≃ κ) (X : _root_.Matrix.SymmFrobenius κ) :
    (ddCone ι).proj (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X) =
      PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ ((ddCone κ).proj X) :=
  proj_map_linearIsometryEquiv (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ)
    (ddCone κ) (ddCone ι) (submatrixEquiv_mem_ddCone_iff σ) X

/-- Frobenius distance to `PaperLib.ProperCone.ddCone` is invariant under `submatrixEquiv`. -/
theorem norm_sub_ddCone_proj_submatrixEquiv [DecidableEq ι] [DecidableEq κ]
    (σ : ι ≃ κ) (X : _root_.Matrix.SymmFrobenius κ) :
    ‖PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X -
        (ddCone ι).proj (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X)‖ =
      ‖X - (ddCone κ).proj X‖ :=
  norm_sub_proj_map_linearIsometryEquiv (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ)
    (ddCone κ) (ddCone ι) (submatrixEquiv_mem_ddCone_iff σ) X

/-- Metric projection onto `PaperLib.ProperCone.ddDualCone` commutes with `submatrixEquiv`. -/
theorem ddDualCone_proj_submatrixEquiv (σ : ι ≃ κ) (X : _root_.Matrix.SymmFrobenius κ) :
    (ddDualCone ι).proj (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X) =
      PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ ((ddDualCone κ).proj X) :=
  proj_map_linearIsometryEquiv (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ)
    (ddDualCone κ) (ddDualCone ι) (submatrixEquiv_mem_ddDualCone_iff σ) X

/-- Frobenius distance to `PaperLib.ProperCone.ddDualCone` is invariant under `submatrixEquiv`. -/
theorem norm_sub_ddDualCone_proj_submatrixEquiv (σ : ι ≃ κ) (X : _root_.Matrix.SymmFrobenius κ) :
    ‖PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X -
        (ddDualCone ι).proj (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X)‖ =
      ‖X - (ddDualCone κ).proj X‖ :=
  norm_sub_proj_map_linearIsometryEquiv (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ)
    (ddDualCone κ) (ddDualCone ι) (submatrixEquiv_mem_ddDualCone_iff σ) X

/-- Metric projection onto `PaperLib.ProperCone.sddCone` commutes with `submatrixEquiv`. -/
theorem sddCone_proj_submatrixEquiv (σ : ι ≃ κ) (X : _root_.Matrix.SymmFrobenius κ) :
    (sddCone ι).proj (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X) =
      PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ ((sddCone κ).proj X) :=
  proj_map_linearIsometryEquiv (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ)
    (sddCone κ) (sddCone ι) (submatrixEquiv_mem_sddCone_iff σ) X

/-- Frobenius distance to `PaperLib.ProperCone.sddCone` is invariant under `submatrixEquiv`. -/
theorem norm_sub_sddCone_proj_submatrixEquiv (σ : ι ≃ κ) (X : _root_.Matrix.SymmFrobenius κ) :
    ‖PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X -
        (sddCone ι).proj (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X)‖ =
      ‖X - (sddCone κ).proj X‖ :=
  norm_sub_proj_map_linearIsometryEquiv (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ)
    (sddCone κ) (sddCone ι) (submatrixEquiv_mem_sddCone_iff σ) X

/-- Metric projection onto `PaperLib.ProperCone.sddDualCone` commutes with `submatrixEquiv`. -/
theorem sddDualCone_proj_submatrixEquiv (σ : ι ≃ κ) (X : _root_.Matrix.SymmFrobenius κ) :
    (sddDualCone ι).proj (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X) =
      PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ ((sddDualCone κ).proj X) :=
  proj_map_linearIsometryEquiv (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ)
    (sddDualCone κ) (sddDualCone ι) (submatrixEquiv_mem_sddDualCone_iff σ) X

/-- Frobenius distance to `PaperLib.ProperCone.sddDualCone` is invariant under `submatrixEquiv`.
-/
theorem norm_sub_sddDualCone_proj_submatrixEquiv (σ : ι ≃ κ) (X : _root_.Matrix.SymmFrobenius κ) :
    ‖PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X -
        (sddDualCone ι).proj (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X)‖ =
      ‖X - (sddDualCone κ).proj X‖ :=
  norm_sub_proj_map_linearIsometryEquiv (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ)
    (sddDualCone κ) (sddDualCone ι) (submatrixEquiv_mem_sddDualCone_iff σ) X

/-- Metric projection onto `PaperLib.ProperCone.kPsdCone` commutes with `submatrixEquiv`. -/
theorem kPsdCone_proj_submatrixEquiv (σ : ι ≃ κ) (k : ℕ) (X : _root_.Matrix.SymmFrobenius κ) :
    (kPsdCone ι k).proj (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X) =
      PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ ((kPsdCone κ k).proj X) :=
  proj_map_linearIsometryEquiv (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ)
    (kPsdCone κ k) (kPsdCone ι k) (submatrixEquiv_mem_kPsdCone_iff σ k) X

/-- Frobenius distance to `PaperLib.ProperCone.kPsdCone` is invariant under `submatrixEquiv`. -/
theorem norm_sub_kPsdCone_proj_submatrixEquiv (σ : ι ≃ κ) (k : ℕ)
    (X : _root_.Matrix.SymmFrobenius κ) :
    ‖PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X -
        (kPsdCone ι k).proj (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ X)‖ =
      ‖X - (kPsdCone κ k).proj X‖ :=
  norm_sub_proj_map_linearIsometryEquiv (PaperLib.Matrix.SymmFrobenius.submatrixEquiv σ)
    (kPsdCone κ k) (kPsdCone ι k) (submatrixEquiv_mem_kPsdCone_iff σ k) X

end ReindexingEquivariance

/-! ### Two-dimensional coincidence and strict cone separation witnesses -/

section SeparationWitnesses

/-- On `Fin 2`, the dual scaled diagonally dominant cone coincides with the positive semidefinite
cone: `sddDualCone (Fin 2) = psdCone (Fin 2)`. -/
@[simp] theorem sddDualCone_fin_two_eq_psdCone :
    sddDualCone (Fin 2) = _root_.ProperCone.psdCone (Fin 2) := by
  rw [← kPsdCone_two_eq_sddDualCone (by simp), kPsdCone_fin_self]

/-- On `Fin 2`, the scaled diagonally dominant cone coincides with the positive semidefinite cone:
`sddCone (Fin 2) = psdCone (Fin 2)`. -/
@[simp] theorem sddCone_fin_two_eq_psdCone :
    sddCone (Fin 2) = _root_.ProperCone.psdCone (Fin 2) := by
  rw [← innerDual_sddDualCone, sddDualCone_fin_two_eq_psdCone, _root_.ProperCone.innerDual_psdCone]

/-- Strict separation `sddDualCone (Fin 2) < ddDualCone (Fin 2)`: there exists a `2 × 2` symmetric
matrix in `ddDualCone (Fin 2)` that does not belong to `sddDualCone (Fin 2)`. -/
theorem exists_mem_ddDualCone_not_mem_sddDualCone_fin_two :
    ∃ X : _root_.Matrix.SymmFrobenius (Fin 2),
      X ∈ ddDualCone (Fin 2) ∧ X ∉ sddDualCone (Fin 2) := by
  let A : _root_.Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 2 else 3)
  have hA : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  refine ⟨_root_.Matrix.SymmFrobenius.ofIsSymm A hA, ?_, ?_⟩
  · rw [mem_ddDualCone_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · rw [mem_sddDualCone_iff]
    rintro ⟨_, hminor⟩
    have h01 := hminor 0 1
    norm_num [A] at h01

/-- Strict separation `psdCone (Fin 3) < sddDualCone (Fin 3)`: there exists a `3 × 3` symmetric
matrix in `sddDualCone (Fin 3)` (equivalently `kPsdCone (Fin 3) 2`) that is not positive
semidefinite. -/
theorem exists_mem_sddDualCone_not_mem_psdCone_fin_three :
    ∃ Y : _root_.Matrix.SymmFrobenius (Fin 3),
      Y ∈ sddDualCone (Fin 3) ∧ Y ∉ _root_.ProperCone.psdCone (Fin 3) := by
  let B : _root_.Matrix (Fin 3) (Fin 3) ℝ := _root_.Matrix.of fun i j ↦
    if i = j then 1 else if (i = 0 ∨ j = 0) then 1 else -1
  have hB : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  refine ⟨_root_.Matrix.SymmFrobenius.ofIsSymm B hB, ?_, ?_⟩
  · rw [mem_sddDualCone_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [B],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [B]⟩
  · rw [_root_.ProperCone.mem_psdCone_iff]
    intro hpsd
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then 1 else -1)
    have hv : 0 ≤ inner ℝ (_root_.Matrix.SymmFrobenius.outerSelf v)
        (_root_.Matrix.SymmFrobenius.ofIsSymm B hB) :=
      _root_.ProperCone.inner_nonneg_of_mem_psdCone
        (_root_.ProperCone.outerSelf_mem_psdCone v) hpsd
    rw [_root_.Matrix.SymmFrobenius.inner_outerSelf_left, dotProduct] at hv
    simp only [Fin.sum_univ_three, _root_.Matrix.mulVec, dotProduct, v,
      _root_.Matrix.SymmFrobenius.toMatrix_ofIsSymm] at hv
    norm_num [B] at hv

end SeparationWitnesses

end PaperLib.ProperCone
