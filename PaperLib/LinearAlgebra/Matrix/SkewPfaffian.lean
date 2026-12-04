module

public import PaperLib.LinearAlgebra.Matrix.SkewTracePairing
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Cayley
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Four-by-Four Skew-Symmetric Pfaffian Minors and Rank-Two Entry Recovery

This module develops the four-by-four Pfaffian minor identity for alternating (and
odd-characteristic skew-symmetric) matrices, the full characterization of matrix rank over a field
via vanishing of unrestricted submatrix determinants, the resulting quadratic Pfaffian equation and
entry-recovery formula for rank-at-most-two alternating matrices, and concrete four-by-four positive
and characteristic-two sharpness witnesses.

## Main declarations

* **Four-by-four Pfaffian minor identity**: `Matrix.pfaffian4Entry`,
  `Matrix.pfaffian4Entry_def`, `Matrix.pfaffian4Entry_zero`, `Matrix.pfaffian4Entry_neg`,
  `Matrix.pfaffian4Entry_smul`, `Matrix.pfaffian4Entry_submatrix`, `Matrix.pfaffian4Entry_map`,
  `Matrix.det_submatrix_two_eq_sq_of_mem_altMatrixSubmodule`,
  `Matrix.det_submatrix_four_eq_pfaffian4Entry_sq`,
  `Matrix.mem_altMatrixSubmodule_iff_transpose_eq_neg_of_isDomain`,
  `Matrix.det_submatrix_four_eq_pfaffian4Entry_sq_of_isUnit_two`,
  `Matrix.det_submatrix_four_eq_pfaffian4Entry_sq_of_transpose_eq_neg`.
* **Rank-minor vanishing and characterization**: `Matrix.det_submatrix_eq_zero_of_rank_lt`,
  `Matrix.rank_le_iff_forall_submatrix_det_eq_zero`.
* **Rank-`≤ 2` Pfaffian equation and entry recovery**:
  `Matrix.pfaffian4Entry_eq_zero_of_rank_le_two`,
  `Matrix.pfaffian4Entry_eq_zero_of_transpose_eq_neg_of_rank_le_two`,
  `Matrix.entry_eq_of_mem_altMatrixSubmodule_of_rank_le_two`,
  `Matrix.entry_eq_of_transpose_eq_neg_of_rank_le_two`,
  `Matrix.rank_eq_two_of_mem_altMatrixSubmodule_of_rank_le_two_of_ne_zero`,
  `Matrix.eq_inv_smul_sub_vecMulVec_of_mem_altMatrixSubmodule_of_rank_le_two`.
* **Concrete positive and sharpness witnesses**: `Matrix.skewPfaffian_rank_two_witness`,
  `Matrix.skewPfaffian_oddChar_transpose_eq_neg_witness`, `Matrix.skewPfaffian_rank_four_witness`,
  `Matrix.skewPfaffian_zmod_two_sharpness`.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Four-by-Four Pfaffian Minor Identity -/

section PfaffianFour

variable {ι κ R S : Type*} [CommRing R] [CommRing S]

/-- The `4 × 4` Pfaffian minor expression `C p q * C i j - C p i * C q j + C p j * C q i` of a
square matrix `C : Matrix ι ι R` at row-column index tuple `(p, q, i, j)`. -/
def pfaffian4Entry (C : Matrix ι ι R) (p q i j : ι) : R :=
  C p q * C i j - C p i * C q j + C p j * C q i

/-- Definitional unfolding of `Matrix.pfaffian4Entry`. -/
theorem pfaffian4Entry_def (C : Matrix ι ι R) (p q i j : ι) :
    pfaffian4Entry C p q i j = C p q * C i j - C p i * C q j + C p j * C q i :=
  rfl

/-- `Matrix.pfaffian4Entry` vanishes on the zero matrix. -/
@[simp]
theorem pfaffian4Entry_zero (p q i j : ι) :
    pfaffian4Entry (0 : Matrix ι ι R) p q i j = 0 := by
  simp [pfaffian4Entry_def]

/-- Negating `C` leaves `Matrix.pfaffian4Entry` invariant (`(-1)^2 = 1`). -/
@[simp]
theorem pfaffian4Entry_neg (C : Matrix ι ι R) (p q i j : ι) :
    pfaffian4Entry (-C) p q i j = pfaffian4Entry C p q i j := by
  simp only [pfaffian4Entry_def, Matrix.neg_apply]
  ring

/-- Scaling `C` by `c : R` scales `Matrix.pfaffian4Entry C` by `c ^ 2`. -/
@[simp]
theorem pfaffian4Entry_smul (c : R) (C : Matrix ι ι R) (p q i j : ι) :
    pfaffian4Entry (c • C) p q i j = c ^ 2 * pfaffian4Entry C p q i j := by
  simp only [pfaffian4Entry_def, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Reindexing `Matrix.pfaffian4Entry` along a principal submatrix map `f : κ → ι`. -/
@[simp, grind =]
theorem pfaffian4Entry_submatrix (C : Matrix ι ι R) (f : κ → ι) (p q i j : κ) :
    pfaffian4Entry (C.submatrix f f) p q i j = pfaffian4Entry C (f p) (f q) (f i) (f j) :=
  rfl

/-- Base-change naturality of `Matrix.pfaffian4Entry` under a ring homomorphism `φ : R →+* S`. -/
@[simp]
theorem pfaffian4Entry_map (φ : R →+* S) (C : Matrix ι ι R) (p q i j : ι) :
    pfaffian4Entry (C.map φ) p q i j = φ (pfaffian4Entry C p q i j) := by
  simp [pfaffian4Entry_def]

/-- For any alternating matrix `C ∈ Matrix.altMatrixSubmodule ι R` over a commutative ring `R`,
the `2 × 2` principal submatrix `C.submatrix ![p, q] ![p, q]` has determinant `(C p q) ^ 2`. -/
theorem det_submatrix_two_eq_sq_of_mem_altMatrixSubmodule {C : Matrix ι ι R}
    (hC : C ∈ altMatrixSubmodule ι R) (p q : ι) :
    (C.submatrix ![p, q] ![p, q]).det = (C p q) ^ 2 := by
  rw [det_fin_two]
  simp only [submatrix_apply, cons_val_zero, cons_val_one]
  rw [hC.2 p, hC.2 q, apply_symm_of_mem_altMatrixSubmodule hC p q]
  ring

/-- **Four-by-four Pfaffian determinant square identity.** Over an arbitrary commutative ring `R`,
for every alternating matrix `C ∈ Matrix.altMatrixSubmodule ι R` and any four indices `p, q, i, j`,
the determinant of the `4 × 4` principal submatrix `C.submatrix ![p, q, i, j] ![p, q, i, j]`
equals `(pfaffian4Entry C p q i j) ^ 2`. -/
theorem det_submatrix_four_eq_pfaffian4Entry_sq {C : Matrix ι ι R}
    (hC : C ∈ altMatrixSubmodule ι R) (p q i j : ι) :
    (C.submatrix ![p, q, i, j] ![p, q, i, j]).det = (pfaffian4Entry C p q i j) ^ 2 := by
  let idx : Fin (2 * 2) → ι := ![p, q, i, j]
  let M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R := C.submatrix idx idx
  have hM_tr : Mᵀ = -M := by
    ext a b
    simp only [M, transpose_apply, submatrix_apply, Matrix.neg_apply]
    exact apply_symm_of_mem_altMatrixSubmodule hC (idx a) (idx b)
  have hM_diag : ∀ a : Fin (2 * 2), M a a = 0 := fun a ↦ hC.2 (idx a)
  have hpf : M.pfaffian = pfaffian4Entry C p q i j := by
    rw [pfaffian_fin_four, pfaffian4Entry_def]
    rfl
  rw [← hpf]
  exact (pfaffian_sq_eq_det hM_tr hM_diag).symm

/-- Over any integral domain `R` with `(2 : R) ≠ 0`, a matrix `C` belongs to
`Matrix.altMatrixSubmodule ι R` if and only if `Cᵀ = -C`. -/
theorem mem_altMatrixSubmodule_iff_transpose_eq_neg_of_isDomain [IsDomain R] [NeZero (2 : R)]
    {C : Matrix ι ι R} :
    C ∈ altMatrixSubmodule ι R ↔ Cᵀ = -C := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i ↦ ?_⟩⟩
  have hii : C i i = -C i i := by
    simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun h i) i
  have hmul : (2 : R) * C i i = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hii
  exact (mul_eq_zero.mp hmul).resolve_left (NeZero.ne (2 : R))

/-- Variant of `Matrix.det_submatrix_four_eq_pfaffian4Entry_sq` for skew-symmetric matrices
`Cᵀ = -C` over any commutative ring `R` in which `2` is a unit, using
`Matrix.mem_altMatrixSubmodule_iff_transpose_eq_neg`. -/
theorem det_submatrix_four_eq_pfaffian4Entry_sq_of_isUnit_two (h2 : IsUnit (2 : R))
    {C : Matrix ι ι R} (hC : Cᵀ = -C) (p q i j : ι) :
    (C.submatrix ![p, q, i, j] ![p, q, i, j]).det = (pfaffian4Entry C p q i j) ^ 2 :=
  det_submatrix_four_eq_pfaffian4Entry_sq
    ((mem_altMatrixSubmodule_iff_transpose_eq_neg h2).mpr hC) p q i j

/-- Variant of `Matrix.det_submatrix_four_eq_pfaffian4Entry_sq` for skew-symmetric matrices
`Cᵀ = -C` over any integral domain `R` with `(2 : R) ≠ 0` (including any field `F` with
`NeZero (2 : F)`, such as `ℚ`, `ℝ`, or `ℂ`). -/
theorem det_submatrix_four_eq_pfaffian4Entry_sq_of_transpose_eq_neg [IsDomain R] [NeZero (2 : R)]
    {C : Matrix ι ι R} (hC : Cᵀ = -C) (p q i j : ι) :
    (C.submatrix ![p, q, i, j] ![p, q, i, j]).det = (pfaffian4Entry C p q i j) ^ 2 :=
  det_submatrix_four_eq_pfaffian4Entry_sq
    (mem_altMatrixSubmodule_iff_transpose_eq_neg_of_isDomain.mpr hC) p q i j

end PfaffianFour

/-! ### 2. Rank-Minor Vanishing and Full Minor Characterization over a Field -/

section RankMinor

/-- **Rank-minor vanishing.** Over a field `F`, if `M.rank < m`, then every `m × m` submatrix
`M.submatrix r c` (with unrestricted row and column maps `r : Fin m → ι` and `c : Fin m → κ`)
has determinant `0`. -/
theorem det_submatrix_eq_zero_of_rank_lt {ι κ F : Type*} [Fintype κ] [Field F]
    {M : Matrix ι κ F} {m : ℕ} (hm : M.rank < m) (r : Fin m → ι) (c : Fin m → κ) :
    (M.submatrix r c).det = 0 := by
  by_contra hdet
  have hcard : (M.submatrix r c).rank = m := by
    simpa [Fintype.card_fin] using rank_of_det_ne_zero hdet
  have hle : (M.submatrix r c).rank ≤ M.rank := rank_submatrix_le M r c
  omega

private lemma exists_fin_linearIndependent_of_le_finrank_span_range
    {F V α : Type*} [Field F] [AddCommGroup V] [Module F V] [Finite α]
    {v : α → V} {m : ℕ} (hm : m ≤ Module.finrank F (Submodule.span F (Set.range v))) :
    ∃ f : Fin m → α, LinearIndependent F (fun j ↦ v (f j)) := by
  classical
  obtain ⟨t, ht_sub, ht_span, ht_indep⟩ := exists_linearIndependent F (Set.range v)
  have hfin_t : t.Finite := (Set.finite_range v).subset ht_sub
  let tFin : Finset V := hfin_t.toFinset
  have htFin_indep : LinearIndependent F (fun x : tFin ↦ (x : V)) :=
    ht_indep.comp (fun x : tFin ↦ ⟨x.1, hfin_t.mem_toFinset.mp x.2⟩) fun a b h ↦
      Subtype.ext (congrArg (fun x : t ↦ (x : V)) h)
  have htFin_span : Submodule.span F (tFin : Set V) = Submodule.span F (Set.range v) := by
    rw [Set.Finite.coe_toFinset, ht_span]
  have hcard : m ≤ tFin.card := by
    have hfr : Module.finrank F (Submodule.span F (Set.range v)) = tFin.card := by
      have hrange : Set.range (fun x : tFin ↦ (x : V)) = (tFin : Set V) := Subtype.range_coe
      rw [← htFin_span, ← hrange, finrank_span_eq_card htFin_indep, Fintype.card_coe]
    omega
  obtain ⟨t', ht'_sub, ht'_card⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin m ≃ t' := (Fintype.equivFinOfCardEq (by simp [ht'_card])).symm
  have hmem : ∀ j : Fin m, (e j : V) ∈ Set.range v := fun j ↦
    ht_sub (hfin_t.mem_toFinset.mp (ht'_sub (e j).2))
  choose f hf using hmem
  refine ⟨f, ?_⟩
  have hcomp := htFin_indep.comp
    (fun j : Fin m ↦ (⟨(e j : V), ht'_sub (e j).2⟩ : tFin))
    (fun a b h ↦ e.injective (Subtype.ext (congrArg (fun x : tFin ↦ (x : V)) h)))
  convert hcomp using 1
  funext j
  exact hf j

/-- **Full minor characterization of matrix rank.** Over a field `F`, `M.rank ≤ k` if and only if
every `(k + 1) × (k + 1)` submatrix `M.submatrix r c` (`r : Fin (k + 1) → ι`,
`c : Fin (k + 1) → κ`) has determinant `0`. -/
theorem rank_le_iff_forall_submatrix_det_eq_zero {ι κ F : Type*} [Fintype κ] [Field F]
    (M : Matrix ι κ F) (k : ℕ) :
    M.rank ≤ k ↔
      ∀ (r : Fin (k + 1) → ι) (c : Fin (k + 1) → κ), (M.submatrix r c).det = 0 := by
  refine ⟨fun hk r c ↦ det_submatrix_eq_zero_of_rank_lt (Nat.lt_succ_of_le hk) r c, fun h ↦ ?_⟩
  classical
  by_contra hgt
  have hge : k + 1 ≤ Module.finrank F (Submodule.span F (Set.range M.col)) := by
    rw [← rank_eq_finrank_span_cols]
    omega
  obtain ⟨c, hc_indep⟩ := exists_fin_linearIndependent_of_le_finrank_span_range hge
  let B : Matrix ι (Fin (k + 1)) F := M.submatrix id c
  have hB_col_eq : B.col = fun j ↦ M.col (c j) := funext fun j ↦ funext fun i ↦ rfl
  have hB_col : LinearIndependent F B.col := hB_col_eq ▸ hc_indep
  have hB_inj : Function.Injective B.mulVec := mulVec_injective_iff.mpr hB_col
  let S : Submodule F (Fin (k + 1) → F) := Submodule.span F (Set.range B.row)
  have hS_top : S = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hS_le⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    let v : Fin (k + 1) → F := fun j ↦ φ (Pi.single j 1)
    have hφ_eq (w : Fin (k + 1) → F) : φ w = w ⬝ᵥ v := by
      have hw : w = ∑ j : Fin (k + 1), w j • Pi.single j (1 : F) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hw, map_sum]
      simp [v, smul_eq_mul, dotProduct]
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hφ_ne
      exact LinearMap.ext fun w ↦ by simp [hφ_eq w, hv0]
    have hBv : B *ᵥ v = 0 := by
      ext i
      have hi : B.row i ∈ LinearMap.ker φ := hS_le (Submodule.subset_span ⟨i, rfl⟩)
      rw [LinearMap.mem_ker, hφ_eq] at hi
      exact hi
    exact hv_ne (hB_inj (hBv.trans (mulVec_zero B).symm))
  obtain ⟨t, ht_sub, ht_span, ht_indep⟩ := exists_linearIndependent F (Set.range B.row)
  have ht_fin : t.Finite := ht_indep.finite
  let tFin : Finset (Fin (k + 1) → F) := ht_fin.toFinset
  have htFin_indep : LinearIndependent F (fun x : tFin ↦ (x : Fin (k + 1) → F)) :=
    ht_indep.comp (fun x : tFin ↦ ⟨x.1, ht_fin.mem_toFinset.mp x.2⟩) fun a b hab ↦
      Subtype.ext (congrArg (fun x : t ↦ (x : Fin (k + 1) → F)) hab)
  have htFin_span : Submodule.span F (tFin : Set (Fin (k + 1) → F)) = ⊤ := by
    rw [Set.Finite.coe_toFinset, ht_span]
    exact hS_top
  have ht_card : tFin.card = k + 1 := by
    have hrange : Set.range (fun x : tFin ↦ (x : Fin (k + 1) → F)) =
        (tFin : Set (Fin (k + 1) → F)) := Subtype.range_coe
    have hfr := finrank_span_eq_card htFin_indep
    rw [hrange, htFin_span, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, Fintype.card_coe] at hfr
    exact hfr.symm
  let e : Fin (k + 1) ≃ tFin := (Fintype.equivFinOfCardEq (by simp [ht_card])).symm
  have hr_mem : ∀ i : Fin (k + 1), (e i : Fin (k + 1) → F) ∈ Set.range B.row := fun i ↦
    ht_sub (ht_fin.mem_toFinset.mp (e i).2)
  choose r hr using hr_mem
  have hr_indep : LinearIndependent F (M.submatrix r c).row := by
    have hcomp := htFin_indep.comp e e.injective
    convert hcomp using 1
    funext i j
    exact hr i ▸ rfl
  have hdet_ne : (M.submatrix r c).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).mp (linearIndependent_row_iff_isUnit.mp hr_indep)).ne_zero
  exact hdet_ne (h r c)

end RankMinor

/-! ### 3. Skew-Symmetric Rank-`≤ 2` Pfaffian Equation and Entry Recovery -/

section SkewRankTwo

variable {ι F : Type*} [Fintype ι] [Field F]

/-- **Pfaffian equation for rank-`≤ 2` alternating matrices.** Over any field `F`, if
`C ∈ Matrix.altMatrixSubmodule ι F` and `C.rank ≤ 2`, then `pfaffian4Entry C p q i j = 0` for
all indices `p, q, i, j : ι`. -/
theorem pfaffian4Entry_eq_zero_of_rank_le_two {C : Matrix ι ι F}
    (hC : C ∈ altMatrixSubmodule ι F) (hrk : C.rank ≤ 2) (p q i j : ι) :
    pfaffian4Entry C p q i j = 0 := by
  have hdet : (C.submatrix ![p, q, i, j] ![p, q, i, j]).det = 0 :=
    det_submatrix_eq_zero_of_rank_lt (by omega : C.rank < 4) ![p, q, i, j] ![p, q, i, j]
  rw [det_submatrix_four_eq_pfaffian4Entry_sq hC p q i j] at hdet
  exact sq_eq_zero_iff.mp hdet

/-- **Pfaffian equation for rank-`≤ 2` skew-symmetric matrices (`2 ≠ 0`).** Over any field `F`
with `NeZero (2 : F)`, if `Cᵀ = -C` and `C.rank ≤ 2`, then `pfaffian4Entry C p q i j = 0` for
all `p, q, i, j : ι`. -/
theorem pfaffian4Entry_eq_zero_of_transpose_eq_neg_of_rank_le_two [NeZero (2 : F)]
    {C : Matrix ι ι F} (hC : Cᵀ = -C) (hrk : C.rank ≤ 2) (p q i j : ι) :
    pfaffian4Entry C p q i j = 0 :=
  pfaffian4Entry_eq_zero_of_rank_le_two
    ((mem_altMatrixSubmodule_iff_transpose_eq_neg (isUnit_iff_ne_zero.mpr (NeZero.ne 2))).mpr hC)
    hrk p q i j

/-- **Rank-two entry recovery for alternating matrices.** Over any field `F`, if
`C ∈ Matrix.altMatrixSubmodule ι F`, `C.rank ≤ 2`, and `C p q ≠ 0`, then every entry `C i j` is
recovered from rows `p, q` by `C i j = (C p i * C q j - C p j * C q i) / C p q`. -/
theorem entry_eq_of_mem_altMatrixSubmodule_of_rank_le_two {C : Matrix ι ι F}
    (hC : C ∈ altMatrixSubmodule ι F) (hrk : C.rank ≤ 2) {p q : ι} (hpq : C p q ≠ 0) (i j : ι) :
    C i j = (C p i * C q j - C p j * C q i) / C p q := by
  have hpf := pfaffian4Entry_eq_zero_of_rank_le_two hC hrk p q i j
  rw [pfaffian4Entry_def] at hpf
  rw [eq_div_iff hpq]
  linear_combination hpf

/-- **Rank-two entry recovery for skew-symmetric matrices (`2 ≠ 0`).** Over any field `F` with
`NeZero (2 : F)`, if `Cᵀ = -C`, `C.rank ≤ 2`, and `C p q ≠ 0`, then
`C i j = (C p i * C q j - C p j * C q i) / C p q` for all `i, j : ι`. -/
theorem entry_eq_of_transpose_eq_neg_of_rank_le_two [NeZero (2 : F)] {C : Matrix ι ι F}
    (hC : Cᵀ = -C) (hrk : C.rank ≤ 2) {p q : ι} (hpq : C p q ≠ 0) (i j : ι) :
    C i j = (C p i * C q j - C p j * C q i) / C p q :=
  entry_eq_of_mem_altMatrixSubmodule_of_rank_le_two
    ((mem_altMatrixSubmodule_iff_transpose_eq_neg (isUnit_iff_ne_zero.mpr (NeZero.ne 2))).mpr hC)
    hrk hpq i j

/-- Any alternating matrix `C ∈ Matrix.altMatrixSubmodule ι F` with `C.rank ≤ 2` and a nonzero
entry `C p q ≠ 0` has exact rank `2`. -/
theorem rank_eq_two_of_mem_altMatrixSubmodule_of_rank_le_two_of_ne_zero {C : Matrix ι ι F}
    (hC : C ∈ altMatrixSubmodule ι F) (hrk : C.rank ≤ 2) {p q : ι} (hpq : C p q ≠ 0) :
    C.rank = 2 := by
  refine le_antisymm hrk ?_
  have hdet : (C.submatrix ![p, q] ![p, q]).det ≠ 0 := by
    rw [det_submatrix_two_eq_sq_of_mem_altMatrixSubmodule hC p q]
    exact pow_ne_zero 2 hpq
  have hsub : (C.submatrix ![p, q] ![p, q]).rank = 2 := by
    simpa [Fintype.card_fin] using rank_of_det_ne_zero hdet
  exact hsub ▸ rank_submatrix_le C ![p, q] ![p, q]

/-- **Rank-two exterior-product decomposition.** If `C ∈ Matrix.altMatrixSubmodule ι F` has
`C.rank ≤ 2` and `C p q ≠ 0`, then `C` equals the antisymmetric outer product
`(C p q)⁻¹ • (vecMulVec (C p ·) (C q ·) - vecMulVec (C q ·) (C p ·))`. -/
theorem eq_inv_smul_sub_vecMulVec_of_mem_altMatrixSubmodule_of_rank_le_two {C : Matrix ι ι F}
    (hC : C ∈ altMatrixSubmodule ι F) (hrk : C.rank ≤ 2) {p q : ι} (hpq : C p q ≠ 0) :
    C = (C p q)⁻¹ • (vecMulVec (fun i ↦ C p i) (fun j ↦ C q j) -
      vecMulVec (fun i ↦ C q i) (fun j ↦ C p j)) := by
  ext i j
  rw [entry_eq_of_mem_altMatrixSubmodule_of_rank_le_two hC hrk hpq i j]
  simp only [Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul]
  ring

end SkewRankTwo

/-! ### 4. Concrete Four-by-Four Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive rank-two `4 × 4` alternating witness.** Over any field `F`, the antisymmetric
outer product `C = vecMulVec ![1, 0, 1, 2] ![0, 1, 1, 3] - vecMulVec ![0, 1, 1, 3] ![1, 0, 1, 2]`
belongs to `Matrix.altMatrixSubmodule (Fin 4) F`, has exact rank `2` and determinant `0`, satisfies
`(C.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]).det = (pfaffian4Entry C 0 1 2 3) ^ 2` with
`pfaffian4Entry C 0 1 2 3 = 0`, and recovers every entry from rows `0` and `1` via `C 0 1 = 1 ≠ 0`.
-/
theorem skewPfaffian_rank_two_witness (F : Type*) [Field F] :
    let u : Fin 4 → F := ![1, 0, 1, 2]
    let v : Fin 4 → F := ![0, 1, 1, 3]
    let C : Matrix (Fin 4) (Fin 4) F := vecMulVec u v - vecMulVec v u
    C ∈ altMatrixSubmodule (Fin 4) F ∧ C.rank = 2 ∧ C 0 1 = 1 ∧ (1 : F) ≠ 0 ∧
      (C.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]).det = (pfaffian4Entry C 0 1 2 3) ^ 2 ∧
      pfaffian4Entry C 0 1 2 3 = 0 ∧ C.det = 0 ∧
      ∀ i j : Fin 4, C i j = (C 0 i * C 1 j - C 0 j * C 1 i) / C 0 1 := by
  dsimp only
  set u : Fin 4 → F := ![1, 0, 1, 2]
  set v : Fin 4 → F := ![0, 1, 1, 3]
  set C : Matrix (Fin 4) (Fin 4) F := vecMulVec u v - vecMulVec v u
  have hC_mem : C ∈ altMatrixSubmodule (Fin 4) F := by
    refine ⟨?_, fun i ↦ ?_⟩
    · ext i j
      simp [C, transpose_apply, Matrix.neg_apply, vecMulVec_apply]
      ring
    · simp [C, vecMulVec_apply]
      ring
  have hC01 : C 0 1 = 1 := by
    simp [C, u, v]
  have hrk_le : C.rank ≤ 2 := by
    calc C.rank = (vecMulVec u v + (-vecMulVec v u)).rank :=
          congrArg Matrix.rank (sub_eq_add_neg _ _)
      _ ≤ (vecMulVec u v).rank + (-vecMulVec v u).rank := rank_add_le _ _
      _ = (vecMulVec u v).rank + (vecMulVec v u).rank := by rw [rank_neg]
      _ ≤ 1 + 1 := add_le_add (rank_vecMulVec_le u v) (rank_vecMulVec_le v u)
      _ = 2 := rfl
  have hrk : C.rank = 2 :=
    rank_eq_two_of_mem_altMatrixSubmodule_of_rank_le_two_of_ne_zero hC_mem hrk_le
      (by rw [hC01]; exact one_ne_zero)
  have hpf_sq : (C.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]).det = (pfaffian4Entry C 0 1 2 3) ^ 2 :=
    det_submatrix_four_eq_pfaffian4Entry_sq hC_mem 0 1 2 3
  have hpf0 : pfaffian4Entry C 0 1 2 3 = 0 :=
    pfaffian4Entry_eq_zero_of_rank_le_two hC_mem hrk_le 0 1 2 3
  have hsub_id : C.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3] = C := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  have hdet0 : C.det = 0 := by
    rw [← hsub_id, hpf_sq, hpf0, sq, mul_zero]
  have hrec : ∀ i j : Fin 4, C i j = (C 0 i * C 1 j - C 0 j * C 1 i) / C 0 1 :=
    entry_eq_of_mem_altMatrixSubmodule_of_rank_le_two hC_mem hrk_le
      (by rw [hC01]; exact one_ne_zero)
  exact ⟨hC_mem, hrk, hC01, one_ne_zero, hpf_sq, hpf0, hdet0, hrec⟩

/-- **Odd-characteristic `Cᵀ = -C` rank-two witness.** Over any field `F` with `NeZero (2 : F)`
(such as `ℚ`, `ℝ`, `ℂ`, or `ZMod 3`), the skew-symmetric matrix
`C = vecMulVec ![1, 0, 1, 2] ![0, 1, 1, 3] - vecMulVec ![0, 1, 1, 3] ![1, 0, 1, 2]` satisfies
`Cᵀ = -C` and `C.rank ≤ 2`, hence satisfies
`(C.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]).det = (pfaffian4Entry C 0 1 2 3) ^ 2`,
`pfaffian4Entry C 0 1 2 3 = 0`, and entry recovery directly via the `Cᵀ = -C` theorems. -/
theorem skewPfaffian_oddChar_transpose_eq_neg_witness (F : Type*) [Field F] [NeZero (2 : F)] :
    let u : Fin 4 → F := ![1, 0, 1, 2]
    let v : Fin 4 → F := ![0, 1, 1, 3]
    let C : Matrix (Fin 4) (Fin 4) F := vecMulVec u v - vecMulVec v u
    Cᵀ = -C ∧ C.rank ≤ 2 ∧ C 0 1 ≠ 0 ∧
      (C.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]).det = (pfaffian4Entry C 0 1 2 3) ^ 2 ∧
      pfaffian4Entry C 0 1 2 3 = 0 ∧
      ∀ i j : Fin 4, C i j = (C 0 i * C 1 j - C 0 j * C 1 i) / C 0 1 := by
  dsimp only
  set u : Fin 4 → F := ![1, 0, 1, 2]
  set v : Fin 4 → F := ![0, 1, 1, 3]
  set C : Matrix (Fin 4) (Fin 4) F := vecMulVec u v - vecMulVec v u
  have htr : Cᵀ = -C := by
    ext i j
    simp [C, transpose_apply, Matrix.neg_apply, vecMulVec_apply]
    ring
  have hrk : C.rank ≤ 2 := by
    calc C.rank = (vecMulVec u v + (-vecMulVec v u)).rank :=
          congrArg Matrix.rank (sub_eq_add_neg _ _)
      _ ≤ (vecMulVec u v).rank + (-vecMulVec v u).rank := rank_add_le _ _
      _ = (vecMulVec u v).rank + (vecMulVec v u).rank := by rw [rank_neg]
      _ ≤ 1 + 1 := add_le_add (rank_vecMulVec_le u v) (rank_vecMulVec_le v u)
      _ = 2 := rfl
  have h01 : C 0 1 ≠ 0 := by
    have h1 : C 0 1 = 1 := by simp [C, u, v]
    rw [h1]
    exact one_ne_zero
  exact ⟨htr, hrk, h01,
    det_submatrix_four_eq_pfaffian4Entry_sq_of_transpose_eq_neg htr 0 1 2 3,
    pfaffian4Entry_eq_zero_of_transpose_eq_neg_of_rank_le_two htr hrk 0 1 2 3,
    entry_eq_of_transpose_eq_neg_of_rank_le_two htr hrk h01⟩

/-- **Rank-four `4 × 4` alternating sharpness witness.** Over any field `F`, the standard
symplectic matrix `J = of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]`
belongs to `Matrix.altMatrixSubmodule (Fin 4) F`, satisfies
`(J.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]).det = (pfaffian4Entry J 0 1 2 3) ^ 2` with
`pfaffian4Entry J 0 1 2 3 = 1 ≠ 0` and `J.det = 1 ≠ 0`, and has full rank `4` (showing that the
rank-`≤ 2` hypothesis in `Matrix.pfaffian4Entry_eq_zero_of_rank_le_two` cannot be omitted). -/
theorem skewPfaffian_rank_four_witness (F : Type*) [Field F] :
    let J : Matrix (Fin 4) (Fin 4) F :=
      of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]
    J ∈ altMatrixSubmodule (Fin 4) F ∧
      (J.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]).det = (pfaffian4Entry J 0 1 2 3) ^ 2 ∧
      pfaffian4Entry J 0 1 2 3 = 1 ∧ pfaffian4Entry J 0 1 2 3 ≠ 0 ∧
      J.det = 1 ∧ J.det ≠ 0 ∧ J.rank = 4 ∧ ¬ J.rank ≤ 2 := by
  dsimp only
  set J : Matrix (Fin 4) (Fin 4) F :=
    of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]
  have hJ_mem : J ∈ altMatrixSubmodule (Fin 4) F := by
    refine ⟨?_, fun i ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [J]
    · fin_cases i <;> simp [J]
  have hpf1 : pfaffian4Entry J 0 1 2 3 = 1 := by
    simp [pfaffian4Entry_def, J]
  have hpf_sq : (J.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]).det = (pfaffian4Entry J 0 1 2 3) ^ 2 :=
    det_submatrix_four_eq_pfaffian4Entry_sq hJ_mem 0 1 2 3
  have hsub_id : J.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3] = J := by
    ext a b
    fin_cases a <;> fin_cases b <;> rfl
  have hdet1 : J.det = 1 := by
    rw [← hsub_id, hpf_sq, hpf1, one_pow]
  have hrk4 : J.rank = 4 :=
    (rank_of_det_ne_zero (hdet1.symm ▸ one_ne_zero)).trans (Fintype.card_fin 4)
  refine ⟨hJ_mem, hpf_sq, hpf1, hpf1.symm ▸ one_ne_zero, hdet1, hdet1.symm ▸ one_ne_zero,
    hrk4, by omega⟩

/-- **Characteristic-`2` sharpness witnesses over `ZMod 2`.** In `ZMod 2`, skew-symmetry
`Cᵀ = -C` does not force vanishing diagonal entries:
1. The `4 × 4` identity matrix `I₄ = 1` satisfies `I₄ᵀ = -I₄` and `∀ i, I₄ i i = 1` (hence
   `I₄ ∉ altMatrixSubmodule (Fin 4) (ZMod 2)`), with `pfaffian4Entry I₄ 0 1 2 3 = 0` yet
   `(I₄.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]).det = 1 ≠ 0 = (pfaffian4Entry I₄ 0 1 2 3) ^ 2`.
2. The all-ones matrix `B₄` satisfies `B₄ᵀ = -B₄`, `∀ i, B₄ i i = 1`, `B₄.rank = 1 ≤ 2`, and
   `B₄ 0 1 = 1 ≠ 0`, yet `pfaffian4Entry B₄ 0 1 2 3 = 1 ≠ 0` and
   `B₄ 2 3 ≠ (B₄ 0 2 * B₄ 1 3 - B₄ 0 3 * B₄ 1 2) / B₄ 0 1`.
Thus `NeZero (2 : R)` (or `C ∈ altMatrixSubmodule`) cannot be omitted. -/
theorem skewPfaffian_zmod_two_sharpness :
    let I4 : Matrix (Fin 4) (Fin 4) (ZMod 2) := 1
    let B4 : Matrix (Fin 4) (Fin 4) (ZMod 2) := of fun _ _ ↦ 1
    (I4ᵀ = -I4 ∧ (∀ i : Fin 4, I4 i i = 1) ∧ I4 ∉ altMatrixSubmodule (Fin 4) (ZMod 2) ∧
      pfaffian4Entry I4 0 1 2 3 = 0 ∧ (I4.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]).det = 1 ∧
      (I4.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]).det ≠ (pfaffian4Entry I4 0 1 2 3) ^ 2) ∧
    (B4ᵀ = -B4 ∧ (∀ i : Fin 4, B4 i i = 1) ∧ B4 ∉ altMatrixSubmodule (Fin 4) (ZMod 2) ∧
      B4.rank = 1 ∧ B4 0 1 = 1 ∧ B4 0 1 ≠ 0 ∧ pfaffian4Entry B4 0 1 2 3 = 1 ∧
      pfaffian4Entry B4 0 1 2 3 ≠ 0 ∧
      B4 2 3 ≠ (B4 0 2 * B4 1 3 - B4 0 3 * B4 1 2) / B4 0 1) := by
  dsimp only
  set I4 : Matrix (Fin 4) (Fin 4) (ZMod 2) := 1
  set B4 : Matrix (Fin 4) (Fin 4) (ZMod 2) := of fun _ _ ↦ 1
  have hI4_tr : I4ᵀ = -I4 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hI4_diag : ∀ i : Fin 4, I4 i i = 1 := fun i ↦ by fin_cases i <;> decide
  have hI4_notMem : I4 ∉ altMatrixSubmodule (Fin 4) (ZMod 2) := by
    intro hmem
    have h00 : I4 0 0 = 0 := hmem.2 0
    have h10 : (1 : ZMod 2) = 0 := (hI4_diag 0).symm.trans h00
    revert h10; decide
  have hI4_pf : pfaffian4Entry I4 0 1 2 3 = 0 := by
    simp [pfaffian4Entry_def, I4]
  have hI4_det : (I4.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]).det = 1 := by
    have hsub : I4.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3] = I4 := by
      ext a b; fin_cases a <;> fin_cases b <;> rfl
    rw [hsub]
    simp [I4]
  have hI4_ne : (I4.submatrix ![0, 1, 2, 3] ![0, 1, 2, 3]).det ≠
      (pfaffian4Entry I4 0 1 2 3) ^ 2 := by
    rw [hI4_det, hI4_pf]
    decide
  have hB4_tr : B4ᵀ = -B4 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hB4_diag : ∀ i : Fin 4, B4 i i = 1 := fun i ↦ by fin_cases i <;> decide
  have hB4_notMem : B4 ∉ altMatrixSubmodule (Fin 4) (ZMod 2) := by
    intro hmem
    have h00 : B4 0 0 = 0 := hmem.2 0
    have h10 : (1 : ZMod 2) = 0 := (hB4_diag 0).symm.trans h00
    revert h10; decide
  have hB4_eq : B4 = vecMulVec (fun _ : Fin 4 ↦ (1 : ZMod 2)) (fun _ : Fin 4 ↦ 1) := by
    ext i j; simp [B4, vecMulVec_apply]
  have hB4_rk_le : B4.rank ≤ 1 := by
    rw [hB4_eq]
    exact rank_vecMulVec_le _ _
  have hB4_rk_ge : 1 ≤ B4.rank := by
    have hdet1 : (B4.submatrix ![0] ![0]).det ≠ 0 := by
      rw [det_unique]
      decide
    have hrk1 : (B4.submatrix ![0] ![0]).rank = 1 := by
      simpa [Fintype.card_fin] using rank_of_det_ne_zero hdet1
    exact hrk1 ▸ rank_submatrix_le B4 ![0] ![0]
  have hB4_rk : B4.rank = 1 := le_antisymm hB4_rk_le hB4_rk_ge
  have hB4_01 : B4 0 1 = 1 := rfl
  have hB4_pf : pfaffian4Entry B4 0 1 2 3 = 1 := by
    simp [pfaffian4Entry_def, B4]
  have hB4_rec_ne : B4 2 3 ≠ (B4 0 2 * B4 1 3 - B4 0 3 * B4 1 2) / B4 0 1 := by
    simp [B4]
  refine ⟨⟨hI4_tr, hI4_diag, hI4_notMem, hI4_pf, hI4_det, hI4_ne⟩,
    ⟨hB4_tr, hB4_diag, hB4_notMem, hB4_rk, hB4_01, by decide, hB4_pf, by decide, hB4_rec_ne⟩⟩

end Witnesses

end Matrix
