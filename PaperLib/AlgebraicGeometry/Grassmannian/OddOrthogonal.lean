module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.Basis.Flag
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent

/-!
# Odd Orthogonal Dimension, Orthogonal Flags, Witt Bases, and Subspace Avoidance

Let `R` be a commutative ring and let `(M, B)` be an `R`-module equipped with a bilinear form `B`.
This module develops the linear-algebraic and combinatorial foundations of odd orthogonal
Grassmannians `OG(n, 2n + 1)` — classifying rank-`n` `B`-isotropic direct summands (equivalently,
rank-`(n + 1)` locally free quotients in `Module.Grassmannian.scheme R M (n + 1)`) of a
rank-`(2n + 1)` symmetric bilinear space:

1. **Odd orthogonal dimension and Witt chart coordinate index**:
   `Module.Grassmannian.oddOrthogonalDim n := n * (n + 1) / 2` satisfies
   `2 * oddOrthogonalDim n = n * (n + 1)` and equals `Fintype.card (WittChartCoord n)`
   (`n + n.choose 2`), where `WittChartCoord n := Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}`
   indexes the `n` middle-line coordinates and the `n.choose 2` strictly upper triangular
   coordinates of an odd Witt chart.
2. **Orthogonal flags and characteristic-free jump-set anti-involution**:
   `LinearMap.BilinForm.IsOrthogonalFlag B b` (`B.orthogonal (b.flag i) = b.flag (Fin.rev i)`),
   anti-diagonal unit Gram criteria over arbitrary commutative rings, triangular Gram-matrix
   criteria over fields, and the characteristic-free pivot anti-involution for `B`-isotropic
   subspaces (`rev_notMem_flagPivots_of_mem`, `middle_notMem_flagPivots`,
   `flagPivots_union_image_rev`, `mem_flagPivots_iff_ne_and_rev_notMem`,
   `mem_flagPivots_iff_rev_notMem`).
3. **Odd Witt Gram matrices, Witt bases, Witt extension, and pairwise subspace avoidance**:
   `Matrix.oddWitt n c`, `LinearMap.BilinForm.wittFlagEquiv n`,
   `LinearMap.BilinForm.IsWittBasis B c b`, orthogonal-flag reindexing along `wittFlagEquiv n`,
   Witt basis extension over any field `K` with `[Invertible (2 : K)]`, normalized Witt bases
   (`c = 1`) over `[IsAlgClosed K]`, `n`-dimensional isotropic subspaces avoiding any pair of
   subspaces of dimension `≤ n + 1` over `[Infinite K]`, and concrete `ℤ`-witnesses.

## Main declarations

* `Module.Grassmannian.oddOrthogonalDim`, `Module.Grassmannian.WittChartCoord`,
  `Module.Grassmannian.card_wittChartCoord`, `Module.Grassmannian.natCard_ulift_wittChartCoord`:
  dimension `n * (n + 1) / 2` and Witt coordinate index cardinality.
* `LinearMap.BilinForm.IsOrthogonalFlag`,
  `LinearMap.BilinForm.isOrthogonalFlag_of_antidiagonal`,
  `LinearMap.BilinForm.isOrthogonalFlag_of_apply_eq_zero`,
  `LinearMap.BilinForm.isOrthogonalFlag_odd_of_apply_eq_zero`: orthogonal flags and Gram criteria.
* `LinearMap.BilinForm.IsOrthogonalFlag.rev_notMem_flagPivots_of_mem`,
  `LinearMap.BilinForm.IsOrthogonalFlag.middle_notMem_flagPivots`,
  `LinearMap.BilinForm.IsOrthogonalFlag.flagPivots_union_image_rev`,
  `LinearMap.BilinForm.IsOrthogonalFlag.mem_flagPivots_iff_ne_and_rev_notMem`,
  `LinearMap.BilinForm.IsOrthogonalFlag.mem_flagPivots_iff_rev_notMem`: characteristic-free
  isotropic pivot anti-involution.
* `Matrix.oddWitt`, `LinearMap.BilinForm.wittFlagEquiv`, `LinearMap.BilinForm.IsWittBasis`,
  `LinearMap.BilinForm.IsWittBasis.isOrthogonalFlag_reindex`: odd Witt Gram matrices, Witt bases,
  and reindexing into anti-diagonal orthogonal flags.
* `LinearMap.BilinForm.IsSymm.exists_isWittBasis_extending`,
  `LinearMap.BilinForm.IsSymm.exists_isWittBasis_of_isotropic`,
  `LinearMap.BilinForm.IsSymm.exists_isWittBasis_one`,
  `LinearMap.BilinForm.IsSymm.exists_isotropic_disjoint_pair`: Witt extension, normalized Witt
  bases over algebraically closed fields, and pairwise subspace avoidance over infinite fields.
-/

public section

/-! ### 1. Dimension formula and Witt chart coordinate index -/

namespace Module.Grassmannian

/-- Dimension `n * (n + 1) / 2` of the odd orthogonal Grassmannian `OG(n, 2n + 1)`. -/
def oddOrthogonalDim (n : ℕ) : ℕ := n * (n + 1) / 2

/-- Defining formula for `oddOrthogonalDim`. -/
theorem oddOrthogonalDim_def (n : ℕ) : oddOrthogonalDim n = n * (n + 1) / 2 := (rfl)

/-- For `n = 0`, `oddOrthogonalDim 0 = 0`. -/
@[simp, grind =] theorem oddOrthogonalDim_zero : oddOrthogonalDim 0 = 0 := (rfl)

/-- Twice `oddOrthogonalDim n` equals `n * (n + 1)`. -/
theorem two_mul_oddOrthogonalDim (n : ℕ) : 2 * oddOrthogonalDim n = n * (n + 1) := by
  rw [oddOrthogonalDim_def]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k) * (k + k + 1) = 2 * (k * (2 * k + 1)) by ring,
      Nat.mul_div_cancel_left _ (by positivity)]
  · rw [show (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) by ring,
      Nat.mul_div_cancel_left _ (by positivity)]

/-- Recurrence `oddOrthogonalDim (n + 1) = oddOrthogonalDim n + (n + 1)`. -/
@[simp, grind =]
theorem oddOrthogonalDim_succ (n : ℕ) :
    oddOrthogonalDim (n + 1) = oddOrthogonalDim n + (n + 1) := by
  have h1 := two_mul_oddOrthogonalDim (n + 1)
  have h2 := two_mul_oddOrthogonalDim n
  have h3 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

/-- `n + n.choose 2` equals `oddOrthogonalDim n`. -/
theorem add_choose_two_eq_oddOrthogonalDim (n : ℕ) : n + n.choose 2 = oddOrthogonalDim n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hchoose : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
    rw [hchoose, Nat.choose_one_right, oddOrthogonalDim_succ, ← ih]
    omega

/-- Coordinate index `Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}` for a Witt chart of `OG(n, 2n + 1)`:
`Fin n` indexes the middle-line column and `{p // p.1 < p.2}` indexes the strictly upper triangular
entries of the hyperbolic block. -/
abbrev WittChartCoord (n : ℕ) : Type := Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}

private theorem card_strictUpperFin (n : ℕ) :
    Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n.choose 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hchoose : (m + 1).choose 2 = m.choose 1 + m.choose 2 := Nat.choose_succ_succ m 1
    rw [hchoose, Nat.choose_one_right, ← ih]
    let e : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2} ≃
        Fin m ⊕ {p : Fin m × Fin m // p.1 < p.2} :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
          if hj : j.1 < m then .inr ⟨(⟨i.1, Nat.lt_trans hij hj⟩, ⟨j.1, hj⟩), hij⟩
          else .inl ⟨i.1, by have := j.isLt; have : i.1 < j.1 := hij; omega⟩
        invFun := Sum.elim (fun i ↦ ⟨(i.castSucc, Fin.last m), i.isLt⟩)
          fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨(i.castSucc, j.castSucc), hij⟩
        left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
          dsimp only at hij ⊢
          by_cases hj : j.1 < m
          · simp [hj]
          · obtain rfl : j = Fin.last m := Fin.ext (by have := j.isLt; simp [Fin.last]; omega)
            simp
        right_inv := fun x ↦ by
          rcases x with i | ⟨⟨i, j⟩, _⟩
          · simp
          · simp [j.isLt] }
    rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]

/-- `WittChartCoord n` has cardinality `oddOrthogonalDim n = n * (n + 1) / 2`. -/
theorem card_wittChartCoord (n : ℕ) :
    Fintype.card (WittChartCoord n) = oddOrthogonalDim n := by
  rw [Fintype.card_sum, Fintype.card_fin, card_strictUpperFin, add_choose_two_eq_oddOrthogonalDim]

/-- `Nat.card` of `ULift.{u} (WittChartCoord n)` equals `oddOrthogonalDim n`. -/
theorem natCard_ulift_wittChartCoord.{u} (n : ℕ) :
    Nat.card (ULift.{u} (WittChartCoord n)) = oddOrthogonalDim n := by
  rw [Nat.card_ulift, Nat.card_eq_fintype_card, card_wittChartCoord]

end Module.Grassmannian

/-! ### 2. Orthogonal flags and isotropic jump-set anti-involution -/

namespace LinearMap.BilinForm

section OrthogonalFlag

/-- An ordered basis `b : Module.Basis (Fin m) R M` is an **orthogonal flag** for `B` if
`B.orthogonal (b.flag i) = b.flag (Fin.rev i)` for every `i : Fin (m + 1)`. -/
def IsOrthogonalFlag {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (B : LinearMap.BilinForm R M) {m : ℕ} (b : Module.Basis (Fin m) R M) : Prop :=
  ∀ i : Fin (m + 1), B.orthogonal (b.flag i) = b.flag (Fin.rev i)

/-- Unfolding characterization of `LinearMap.BilinForm.IsOrthogonalFlag`. -/
theorem isOrthogonalFlag_iff {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {B : LinearMap.BilinForm R M} {m : ℕ} {b : Module.Basis (Fin m) R M} :
    B.IsOrthogonalFlag b ↔ ∀ i : Fin (m + 1), B.orthogonal (b.flag i) = b.flag (Fin.rev i) :=
  Iff.rfl

/-- Applying `IsOrthogonalFlag` to `Fin.rev i` gives
`B.orthogonal (b.flag (Fin.rev i)) = b.flag i`. -/
theorem IsOrthogonalFlag.orthogonal_flag_rev {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {B : LinearMap.BilinForm R M} {m : ℕ} {b : Module.Basis (Fin m) R M}
    (hb : B.IsOrthogonalFlag b) (i : Fin (m + 1)) :
    B.orthogonal (b.flag (Fin.rev i)) = b.flag i := by
  rw [hb (Fin.rev i), Fin.rev_rev]

/-- Rescaling `B` by a unit `u` preserves `IsOrthogonalFlag`. -/
theorem IsOrthogonalFlag.smul_of_isUnit {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {B : LinearMap.BilinForm R M} {m : ℕ} {b : Module.Basis (Fin m) R M}
    (hb : B.IsOrthogonalFlag b) {u : R} (hu : IsUnit u) : (u • B).IsOrthogonalFlag b := by
  intro i; rw [← hb i]; ext x
  simp only [mem_orthogonal_iff, LinearMap.smul_apply, smul_eq_mul]
  exact ⟨fun h y hy ↦ hu.mul_right_eq_zero.mp (h y hy), fun h y hy ↦ by rw [h y hy, mul_zero]⟩

private theorem finrank_add_finrank_orthogonal_nd {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {B : LinearMap.BilinForm K V} (hB : B.IsRefl)
    (hnd : B.Nondegenerate) (W : Submodule K V) :
    Module.finrank K W + Module.finrank K (B.orthogonal W) = Module.finrank K V := by
  have h := B.finrank_add_finrank_orthogonal hB W
  rwa [B.orthogonal_top_eq_bot hnd, inf_bot_eq, finrank_bot, add_zero] at h

private theorem flag_rev_le_orthogonal_of_apply_eq_zero {R M : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] {B : LinearMap.BilinForm R M} {m : ℕ}
    (b : Module.Basis (Fin m) R M) (hzero : ∀ j k : Fin m, j.1 + k.1 + 1 < m → B (b j) (b k) = 0)
    (i : Fin (m + 1)) : b.flag (Fin.rev i) ≤ B.orthogonal (b.flag i) := by
  rw [Module.Basis.flag, Submodule.span_le]
  rintro _ ⟨k, hk : k.castSucc < Fin.rev i, rfl⟩
  rw [SetLike.mem_coe, mem_orthogonal_iff]
  have hle : b.flag i ≤ LinearMap.ker (B.flip (b k)) := by
    rw [Module.Basis.flag, Submodule.span_le]
    rintro _ ⟨j, hj : j.castSucc < i, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, flip_apply]
    have hj' : j.1 < i.1 := hj
    have hk' : k.1 < m - i.1 := by simpa [Fin.lt_def, Fin.val_rev] using hk
    exact hzero j k (by omega)
  exact fun y hy ↦ hle hy

/-- **Anti-diagonal unit Gram criterion for orthogonal flags** over any commutative ring `R`: if
`B (b j) (b k) = 0` whenever `j + k + 1 ≠ m` and `IsUnit (B (b j) (b (Fin.rev j)))` for all `j`,
then `b` is an orthogonal flag for `B`. -/
theorem isOrthogonalFlag_of_antidiagonal {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {B : LinearMap.BilinForm R M} {m : ℕ} (b : Module.Basis (Fin m) R M)
    (hoff : ∀ j k : Fin m, j.1 + k.1 + 1 ≠ m → B (b j) (b k) = 0)
    (hunit : ∀ j : Fin m, IsUnit (B (b j) (b (Fin.rev j)))) : B.IsOrthogonalFlag b := by
  intro i
  refine le_antisymm (fun v hv ↦ ?_)
    (flag_rev_le_orthogonal_of_apply_eq_zero b (fun j k hlt ↦ hoff j k (by omega)) i)
  rw [b.mem_flag_iff_repr_eq_zero]
  intro k hk
  let j : Fin m := Fin.rev k
  have hj_lt : j.castSucc < i := by
    change m - (k.1 + 1) < i.1
    have hk_ge : m - i.1 ≤ k.1 := by simpa [Fin.le_def, Fin.val_rev] using hk
    omega
  have hpair : B (b j) v = 0 := mem_orthogonal_iff.mp hv (b j) (b.self_mem_flag hj_lt)
  conv_lhs at hpair => rw [← b.sum_repr v, map_sum]
  simp only [map_smul, smul_eq_mul] at hpair
  rw [Finset.sum_eq_single k (fun l _ hlk ↦ by
      have := Fin.val_rev k; rw [hoff j l (fun heq ↦ hlk (Fin.ext (by omega))), mul_zero])
    (fun h ↦ (h (Finset.mem_univ k)).elim)] at hpair
  have hu : IsUnit (B (b j) (b k)) := by simpa [j] using hunit j
  exact hu.mul_left_eq_zero.mp hpair

/-- **Triangular Gram-matrix criterion for orthogonal flags** over a field `K`: if `B` is reflexive
and nondegenerate and `B (b j) (b k) = 0` whenever `j + k + 1 < m`, then `B.IsOrthogonalFlag b`. -/
theorem isOrthogonalFlag_of_apply_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} {m : ℕ} (hB : B.IsRefl) (hnd : B.Nondegenerate)
    (b : Module.Basis (Fin m) K V) (hzero : ∀ j k : Fin m, j.1 + k.1 + 1 < m → B (b j) (b k) = 0) :
    B.IsOrthogonalFlag b := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  intro i
  refine (Submodule.eq_of_le_of_finrank_eq (flag_rev_le_orthogonal_of_apply_eq_zero b hzero i)
    ?_).symm
  have hsum := finrank_add_finrank_orthogonal_nd hB hnd (b.flag i)
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, b.finrank_flag i] at hsum
  rw [b.finrank_flag (Fin.rev i), Fin.val_rev]; have := i.isLt; omega

/-- Specialization of `isOrthogonalFlag_of_apply_eq_zero` to odd dimension `2 * n + 1`. -/
theorem isOrthogonalFlag_odd_of_apply_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} {n : ℕ} (hB : B.IsRefl) (hnd : B.Nondegenerate)
    (b : Module.Basis (Fin (2 * n + 1)) K V)
    (hzero : ∀ j k : Fin (2 * n + 1), j.1 + k.1 < 2 * n → B (b j) (b k) = 0) :
    B.IsOrthogonalFlag b :=
  isOrthogonalFlag_of_apply_eq_zero hB hnd b fun j k hlt ↦ hzero j k (by omega)

/-- **Characteristic-free pivot exclusion under `Fin.rev`**: if `b : Module.Basis (Fin m) K V` is an
orthogonal flag for `B` over a field `K` and `y ≤ V` is `B`-isotropic (`y ≤ B.orthogonal y`), then
`i ∈ b.flagPivots y → Fin.rev i ∉ b.flagPivots y`. -/
theorem IsOrthogonalFlag.rev_notMem_flagPivots_of_mem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {B : LinearMap.BilinForm K V} {m : ℕ} {b : Module.Basis (Fin m) K V}
    (hb : B.IsOrthogonalFlag b) {y : Submodule K V} (hy : y ≤ B.orthogonal y) {i : Fin m}
    (hi : i ∈ b.flagPivots y) : Fin.rev i ∉ b.flagPivots y := by
  intro hrev
  obtain ⟨u, huy, huF, hurepr⟩ := b.mem_flagPivots.mp hrev
  obtain ⟨v, ⟨hvy, hvF⟩, hvnot⟩ :=
    IsConcreteLE.not_le_iff_exists.mp (b.mem_flagPivots_iff_not_le.mp hi)
  have hrev_succ : Fin.rev i.succ = (Fin.rev i).castSucc := by ext; simp [Fin.val_rev]
  have hrev_cast : Fin.rev i.castSucc = (Fin.rev i).succ := by ext; simp [Fin.val_rev]; omega
  have hv_orth : v ∈ B.orthogonal (b.flag (Fin.rev i).castSucc) := by
    rwa [← hrev_succ, hb.orthogonal_flag_rev]
  apply hvnot
  rw [← hb.orthogonal_flag_rev i.castSucc, hrev_cast, mem_orthogonal_iff]
  intro w hw
  let a : K := b.repr w (Fin.rev i) / b.repr u (Fin.rev i)
  have hw' : w - a • u ∈ b.flag (Fin.rev i).castSucc :=
    (b.mem_flag_castSucc_iff_of_mem_flag_succ (Submodule.sub_mem _ hw
      (Submodule.smul_mem _ a huF))).mpr (by simp [a, div_mul_cancel₀ _ hurepr])
  rw [← sub_add_cancel w (a • u), map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    mem_orthogonal_iff.mp hv_orth _ hw', mem_orthogonal_iff.mp (hy hvy) u huy, smul_zero, add_zero]

/-- In odd dimension `2 * n + 1`, the middle index `⟨n, _⟩` never belongs to `b.flagPivots y` for
any `B`-isotropic subspace `y ≤ B.orthogonal y`. -/
theorem IsOrthogonalFlag.middle_notMem_flagPivots {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {B : LinearMap.BilinForm K V} {n : ℕ} {b : Module.Basis (Fin (2 * n + 1)) K V}
    (hb : B.IsOrthogonalFlag b) {y : Submodule K V} (hy : y ≤ B.orthogonal y) :
    (⟨n, by omega⟩ : Fin (2 * n + 1)) ∉ b.flagPivots y := by
  let mid : Fin (2 * n + 1) := ⟨n, by omega⟩
  have hmid : Fin.rev mid = mid := by ext; simp [mid, Fin.val_rev]; omega
  exact fun hmem ↦ hb.rev_notMem_flagPivots_of_mem hy hmem (hmid ▸ hmem)

/-- **Jump-set partition theorem** for `n`-dimensional isotropic subspaces in dimension `2n + 1`:
`b.flagPivots y ∪ (b.flagPivots y).image Fin.rev = Finset.univ.erase ⟨n, _⟩`. -/
theorem IsOrthogonalFlag.flagPivots_union_image_rev {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {B : LinearMap.BilinForm K V} {n : ℕ} {b : Module.Basis (Fin (2 * n + 1)) K V}
    (hb : B.IsOrthogonalFlag b) {y : Submodule K V} (hy : y ≤ B.orthogonal y)
    (hdim : Module.finrank K y = n) :
    b.flagPivots y ∪ (b.flagPivots y).image Fin.rev = Finset.univ.erase ⟨n, by omega⟩ := by
  let mid : Fin (2 * n + 1) := ⟨n, by omega⟩
  have hmid_rev : Fin.rev mid = mid := by ext; simp [mid, Fin.val_rev]; omega
  have hdisj : Disjoint (b.flagPivots y) ((b.flagPivots y).image Fin.rev) := by
    rw [Finset.disjoint_left]; rintro j hj himg
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp himg
    exact hb.rev_notMem_flagPivots_of_mem hy hi hj
  have hsub : b.flagPivots y ∪ (b.flagPivots y).image Fin.rev ⊆ Finset.univ.erase mid := by
    intro j hj; rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ j⟩; rintro rfl
    rcases Finset.mem_union.mp hj with h1 | h2
    · exact hb.middle_notMem_flagPivots hy h1
    · obtain ⟨i, hi, himid⟩ := Finset.mem_image.mp h2
      obtain rfl : i = mid := Fin.rev_injective (himid.trans hmid_rev.symm)
      exact hb.middle_notMem_flagPivots hy hi
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Fin.rev_injective,
    b.card_flagPivots y, hdim, Finset.card_erase_of_mem (Finset.mem_univ mid), Finset.card_fin]
  omega

/-- **Jump-set anti-involution characterization**: `i ∈ b.flagPivots y` iff `i.1 ≠ n` and
`Fin.rev i ∉ b.flagPivots y`. -/
theorem IsOrthogonalFlag.mem_flagPivots_iff_ne_and_rev_notMem {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V} {n : ℕ}
    {b : Module.Basis (Fin (2 * n + 1)) K V} (hb : B.IsOrthogonalFlag b) {y : Submodule K V}
    (hy : y ≤ B.orthogonal y) (hdim : Module.finrank K y = n) (i : Fin (2 * n + 1)) :
    i ∈ b.flagPivots y ↔ i.1 ≠ n ∧ Fin.rev i ∉ b.flagPivots y := by
  refine ⟨fun hi ↦ ⟨fun hin ↦ ?_, hb.rev_notMem_flagPivots_of_mem hy hi⟩,
    fun ⟨hne, hnotrev⟩ ↦ ?_⟩
  · have hi_eq : i = ⟨n, by omega⟩ := Fin.ext hin
    exact hb.middle_notMem_flagPivots hy (hi_eq ▸ hi)
  · have himem : i ∈ Finset.univ.erase (⟨n, by omega⟩ : Fin (2 * n + 1)) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Fin.val h), Finset.mem_univ i⟩
    rw [← hb.flagPivots_union_image_rev hy hdim, Finset.mem_union] at himem
    rcases himem with hi | himg
    · exact hi
    · obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp himg
      exact (hnotrev ((by rw [← hj_eq, Fin.rev_rev] : j = Fin.rev i) ▸ hj)).elim

/-- **Jump-set anti-involution theorem**: for every non-middle index `i : Fin (2 * n + 1)`
(`i.1 ≠ n`), `i ∈ b.flagPivots y ↔ Fin.rev i ∉ b.flagPivots y`. -/
theorem IsOrthogonalFlag.mem_flagPivots_iff_rev_notMem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {B : LinearMap.BilinForm K V} {n : ℕ} {b : Module.Basis (Fin (2 * n + 1)) K V}
    (hb : B.IsOrthogonalFlag b) {y : Submodule K V} (hy : y ≤ B.orthogonal y)
    (hdim : Module.finrank K y = n) {i : Fin (2 * n + 1)} (hi : i.1 ≠ n) :
    i ∈ b.flagPivots y ↔ Fin.rev i ∉ b.flagPivots y := by
  rw [hb.mem_flagPivots_iff_ne_and_rev_notMem hy hdim i, and_iff_right hi]

end OrthogonalFlag

end LinearMap.BilinForm

/-! ### 3. Witt bases, orthogonal-flag bridge, Witt extension, and subspace avoidance -/

/-- Canonical `(2n + 1) × (2n + 1)` odd Witt Gram matrix indexed by `Fin n ⊕ Fin (n + 1)`:
`.inl i` and `.inr j.succ` form `n` hyperbolic pairs of pairing `1`, while `.inr 0` spans an
orthogonal line of self-pairing `c`. -/
def Matrix.oddWitt (n : ℕ) {R : Type*} [Zero R] [One R] (c : R) :
    Matrix (Fin n ⊕ Fin (n + 1)) (Fin n ⊕ Fin (n + 1)) R :=
  Matrix.fromBlocks 0
    (Matrix.of fun i (j : Fin (n + 1)) ↦ Fin.cases 0 (fun j' ↦ if i = j' then 1 else 0) j)
    (Matrix.of fun (i : Fin (n + 1)) j ↦ Fin.cases 0 (fun i' ↦ if i' = j then 1 else 0) i)
    (Matrix.of fun (i j : Fin (n + 1)) ↦ Fin.cases (Fin.cases c fun _ ↦ 0) (fun _ _ ↦ 0) i j)

namespace Matrix

/-- Defining block formula for `Matrix.oddWitt`. -/
theorem oddWitt_def (n : ℕ) {R : Type*} [Zero R] [One R] (c : R) :
    Matrix.oddWitt n c = Matrix.fromBlocks 0
      (Matrix.of fun i (j : Fin (n + 1)) ↦ Fin.cases 0 (fun j' ↦ if i = j' then 1 else 0) j)
      (Matrix.of fun (i : Fin (n + 1)) j ↦ Fin.cases 0 (fun i' ↦ if i' = j then 1 else 0) i)
      (Matrix.of fun (i j : Fin (n + 1)) ↦
        Fin.cases (Fin.cases c fun _ ↦ 0) (fun _ _ ↦ 0) i j) := (rfl)

@[simp, grind =]
theorem oddWitt_inl_inl {n : ℕ} {R : Type*} [Zero R] [One R] (c : R) (i k : Fin n) :
    Matrix.oddWitt n c (.inl i) (.inl k) = 0 := (rfl)

@[simp, grind =]
theorem oddWitt_inl_inr_zero {n : ℕ} {R : Type*} [Zero R] [One R] (c : R) (i : Fin n) :
    Matrix.oddWitt n c (.inl i) (.inr 0) = 0 := (rfl)

@[simp, grind =]
theorem oddWitt_inr_zero_inl {n : ℕ} {R : Type*} [Zero R] [One R] (c : R) (k : Fin n) :
    Matrix.oddWitt n c (.inr 0) (.inl k) = 0 := (rfl)

@[simp, grind =]
theorem oddWitt_inl_inr_succ {n : ℕ} {R : Type*} [Zero R] [One R] (c : R) (i j : Fin n) :
    Matrix.oddWitt n c (.inl i) (.inr j.succ) = if i = j then 1 else 0 := by
  simp [Matrix.oddWitt_def]

@[simp, grind =]
theorem oddWitt_inr_succ_inl {n : ℕ} {R : Type*} [Zero R] [One R] (c : R) (i k : Fin n) :
    Matrix.oddWitt n c (.inr i.succ) (.inl k) = if i = k then 1 else 0 := by
  simp [Matrix.oddWitt_def]

@[simp, grind =]
theorem oddWitt_inr_zero_inr_zero {n : ℕ} {R : Type*} [Zero R] [One R] (c : R) :
    Matrix.oddWitt n c (.inr 0) (.inr 0) = c := (rfl)

@[simp, grind =]
theorem oddWitt_inr_zero_inr_succ {n : ℕ} {R : Type*} [Zero R] [One R] (c : R) (j : Fin n) :
    Matrix.oddWitt n c (.inr 0) (.inr j.succ) = 0 := by
  simp [Matrix.oddWitt_def]

@[simp, grind =]
theorem oddWitt_inr_succ_inr_zero {n : ℕ} {R : Type*} [Zero R] [One R] (c : R) (i : Fin n) :
    Matrix.oddWitt n c (.inr i.succ) (.inr 0) = 0 := by
  simp [Matrix.oddWitt_def]

@[simp, grind =]
theorem oddWitt_inr_succ_inr_succ {n : ℕ} {R : Type*} [Zero R] [One R] (c : R) (i j : Fin n) :
    Matrix.oddWitt n c (.inr i.succ) (.inr j.succ) = 0 := by
  simp [Matrix.oddWitt_def]

/-- `Matrix.oddWitt n c` is symmetric. -/
theorem isSymm_oddWitt (n : ℕ) {R : Type*} [Zero R] [One R] (c : R) :
    (Matrix.oddWitt n c).IsSymm := by
  ext s t; rcases s with i | i <;> rcases t with j | j
  · rfl
  · cases j using Fin.cases <;> simp [eq_comm]
  · cases i using Fin.cases <;> simp [eq_comm]
  · cases i using Fin.cases <;> cases j using Fin.cases <;> simp

/-- `(Matrix.oddWitt n c).det` is a unit in `R` if and only if `c` is a unit in `R`. -/
theorem isUnit_det_oddWitt_iff {R : Type*} [CommRing R] (n : ℕ) (c : R) :
    IsUnit (Matrix.oddWitt n c).det ↔ IsUnit c := by
  let e : Unit ⊕ (Fin n ⊕ Fin n) ≃ Fin n ⊕ Fin (n + 1) :=
    { toFun := Sum.elim (fun _ ↦ .inr 0) (Sum.elim .inl fun j ↦ .inr j.succ)
      invFun := Sum.elim (fun i ↦ .inr (.inl i)) (Fin.cases (.inl ()) fun j ↦ .inr (.inr j))
      left_inv := fun x ↦ by rcases x with ⟨⟩ | i | j <;> simp
      right_inv := fun x ↦ by
        rcases x with i | j; · simp
        · cases j using Fin.cases <;> simp }
  let H : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := Matrix.fromBlocks 0 1 1 0
  have hH_sq : H.det * H.det = 1 := by
    rw [← Matrix.det_mul, show H * H = 1 by simp [H, Matrix.fromBlocks_multiply], Matrix.det_one]
  have hH_unit : IsUnit H.det := ⟨⟨H.det, H.det, hH_sq, hH_sq⟩, rfl⟩
  have hre : Matrix.reindex e.symm e.symm (Matrix.oddWitt n c) =
      Matrix.fromBlocks (Matrix.diagonal fun _ : Unit ↦ c) 0 0 H := by
    ext x y; rcases x with ⟨⟩ | i | i <;> rcases y with ⟨⟩ | j | j <;>
      simp [e, H, Matrix.one_apply]
  rw [← Matrix.det_reindex_self e.symm (Matrix.oddWitt n c), hre, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_diagonal, Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton,
    IsUnit.mul_iff, and_iff_left hH_unit]

end Matrix

namespace LinearMap.BilinForm

section WittBasis

/-- Reindexing `Fin (2 * n + 1) ≃ Fin n ⊕ Fin (n + 1)` ordering a Witt basis into an anti-diagonal
orthogonal flag `(e_0, …, e_{n-1}, e_*, f_{n-1}, …, f_0)`. -/
def wittFlagEquiv (n : ℕ) : Fin (2 * n + 1) ≃ Fin n ⊕ Fin (n + 1) where
  toFun k :=
    if hk : k.1 < n then .inl ⟨k.1, hk⟩
    else if hkn : k.1 = n then .inr 0
    else .inr (Fin.rev ⟨k.1 - (n + 1), by have := k.isLt; omega⟩).succ
  invFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩)
    (Fin.cases ⟨n, by omega⟩ fun j ↦ ⟨n + 1 + (Fin.rev j).1, by omega⟩)
  left_inv k := by
    by_cases hk : k.1 < n
    · simp [hk]
    · by_cases hkn : k.1 = n
      · ext; simp [hkn]
      · simp only [hk, hkn, ↓reduceDIte]
        ext
        change n + 1 + (Fin.rev (Fin.rev ⟨k.1 - (n + 1), by have := k.isLt; omega⟩)).1 = k.1
        rw [Fin.rev_rev]; dsimp only; omega
  right_inv s := by
    rcases s with i | j
    · simp [i.isLt]
    · cases j using Fin.cases with
      | zero => simp
      | succ j =>
        have h1 : ¬ (n + 1 + (Fin.rev j).1 < n) := by omega
        have h2 : ¬ (n + 1 + (Fin.rev j).1 = n) := by omega
        simp only [Sum.elim_inr, Fin.cases_succ, h1, h2, ↓reduceDIte]
        congr 2
        have hsub : (⟨n + 1 + (Fin.rev j).1 - (n + 1), by omega⟩ : Fin n) = Fin.rev j :=
          Fin.ext (by dsimp; omega)
        rw [hsub, Fin.rev_rev]

@[simp, grind =]
theorem wittFlagEquiv_symm_inl (n : ℕ) (i : Fin n) :
    (wittFlagEquiv n).symm (.inl i) = ⟨i.1, by omega⟩ := (rfl)

@[simp, grind =]
theorem wittFlagEquiv_symm_inr_zero (n : ℕ) :
    (wittFlagEquiv n).symm (.inr 0) = ⟨n, by omega⟩ := (rfl)

@[simp, grind =]
theorem wittFlagEquiv_symm_inr_succ (n : ℕ) (j : Fin n) :
    (wittFlagEquiv n).symm (.inr j.succ) = ⟨n + 1 + (Fin.rev j).1, by omega⟩ := (rfl)

theorem wittFlagEquiv_apply_of_lt {n : ℕ} {k : Fin (2 * n + 1)} (hk : k.1 < n) :
    wittFlagEquiv n k = .inl ⟨k.1, hk⟩ := by
  simp [wittFlagEquiv, hk]

theorem wittFlagEquiv_middle (n : ℕ) :
    wittFlagEquiv n ⟨n, by omega⟩ = .inr 0 := by
  simp [wittFlagEquiv]

theorem wittFlagEquiv_apply_of_gt {n : ℕ} {k : Fin (2 * n + 1)} (hk : n < k.1) :
    wittFlagEquiv n k =
      .inr (Fin.rev ⟨k.1 - (n + 1), by have := k.isLt; omega⟩).succ := by
  have h1 : ¬ k.1 < n := by omega
  have h2 : k.1 ≠ n := by omega
  simp [wittFlagEquiv, h1, h2]

/-- A basis `b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M` is a **Witt basis** of middle self-pairing
`c : R` for `B` if `LinearMap.BilinForm.toMatrix b B = Matrix.oddWitt n c`. -/
def IsWittBasis {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : LinearMap.BilinForm R M) {n : ℕ} (c : R)
    (b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M) : Prop :=
  LinearMap.BilinForm.toMatrix b B = Matrix.oddWitt n c

/-- Unfolding characterization of `LinearMap.BilinForm.IsWittBasis`. -/
theorem isWittBasis_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {B : LinearMap.BilinForm R M} {n : ℕ} {c : R}
    {b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M} :
    B.IsWittBasis c b ↔ LinearMap.BilinForm.toMatrix b B = Matrix.oddWitt n c := Iff.rfl

section WittPairings

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {B : LinearMap.BilinForm R M} {n : ℕ} {c : R} {b : Module.Basis (Fin n ⊕ Fin (n + 1)) R M}

theorem IsWittBasis.apply_inl_inl (hb : B.IsWittBasis c b) (i k : Fin n) :
    B (b (.inl i)) (b (.inl k)) = 0 := by
  simpa using congrFun (congrFun hb (.inl i)) (.inl k)

theorem IsWittBasis.apply_inl_inr_zero (hb : B.IsWittBasis c b) (i : Fin n) :
    B (b (.inl i)) (b (.inr 0)) = 0 := by
  simpa using congrFun (congrFun hb (.inl i)) (.inr 0)

theorem IsWittBasis.apply_inr_zero_inl (hb : B.IsWittBasis c b) (k : Fin n) :
    B (b (.inr 0)) (b (.inl k)) = 0 := by
  simpa using congrFun (congrFun hb (.inr 0)) (.inl k)

theorem IsWittBasis.apply_inl_inr_succ (hb : B.IsWittBasis c b) (i j : Fin n) :
    B (b (.inl i)) (b (.inr j.succ)) = if i = j then 1 else 0 := by
  simpa using congrFun (congrFun hb (.inl i)) (.inr j.succ)

theorem IsWittBasis.apply_inr_succ_inl (hb : B.IsWittBasis c b) (i k : Fin n) :
    B (b (.inr i.succ)) (b (.inl k)) = if i = k then 1 else 0 := by
  simpa using congrFun (congrFun hb (.inr i.succ)) (.inl k)

theorem IsWittBasis.apply_inr_zero_inr_zero (hb : B.IsWittBasis c b) :
    B (b (.inr 0)) (b (.inr 0)) = c := by
  simpa using congrFun (congrFun hb (.inr 0)) (.inr 0)

theorem IsWittBasis.apply_inr_zero_inr_succ (hb : B.IsWittBasis c b) (j : Fin n) :
    B (b (.inr 0)) (b (.inr j.succ)) = 0 := by
  simpa using congrFun (congrFun hb (.inr 0)) (.inr j.succ)

theorem IsWittBasis.apply_inr_succ_inr_zero (hb : B.IsWittBasis c b) (i : Fin n) :
    B (b (.inr i.succ)) (b (.inr 0)) = 0 := by
  simpa using congrFun (congrFun hb (.inr i.succ)) (.inr 0)

theorem IsWittBasis.apply_inr_succ_inr_succ (hb : B.IsWittBasis c b) (i j : Fin n) :
    B (b (.inr i.succ)) (b (.inr j.succ)) = 0 := by
  simpa using congrFun (congrFun hb (.inr i.succ)) (.inr j.succ)

/-- Any bilinear form admitting a Witt basis is symmetric. -/
theorem IsWittBasis.isSymm (hb : B.IsWittBasis c b) : B.IsSymm := by
  refine isSymm_iff_flip.mpr (b.ext fun s ↦ b.ext fun t ↦ ?_)
  change B (b t) (b s) = B (b s) (b t)
  rw [← toMatrix_apply, ← toMatrix_apply, hb]
  exact congrFun (congrFun (Matrix.isSymm_oddWitt n c).eq s) t

/-- The span of `b ∘ Sum.inl` in a Witt basis is `B`-isotropic. -/
theorem IsWittBasis.span_inl_le_orthogonal (hb : B.IsWittBasis c b) :
    Submodule.span R (Set.range (b ∘ Sum.inl)) ≤
      B.orthogonal (Submodule.span R (Set.range (b ∘ Sum.inl))) := by
  rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; rw [SetLike.mem_coe, mem_orthogonal_iff]
  have hle : Submodule.span R (Set.range (b ∘ Sum.inl)) ≤ LinearMap.ker (B.flip (b (.inl j))) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; simp [hb.apply_inl_inl]
  exact fun x hx ↦ hle hx

/-- Reindexing a Witt basis `b` with `IsUnit c` along `wittFlagEquiv n` yields an orthogonal flag
`Module.Basis (Fin (2 * n + 1)) R M` for `B`. -/
theorem IsWittBasis.isOrthogonalFlag_reindex (hb : B.IsWittBasis c b) (hc : IsUnit c) :
    B.IsOrthogonalFlag (b.reindex (wittFlagEquiv n).symm) := by
  let b' := b.reindex (wittFlagEquiv n).symm
  have hb'_apply (k : Fin (2 * n + 1)) : b' k = b (wittFlagEquiv n k) := by simp [b']
  refine isOrthogonalFlag_of_antidiagonal b' (fun j k hne ↦ ?_) (fun j ↦ ?_)
  · rw [hb'_apply, hb'_apply]; dsimp [wittFlagEquiv]
    split_ifs
    all_goals first
      | omega
      | simp [hb.apply_inl_inl, hb.apply_inl_inr_zero, hb.apply_inr_zero_inl,
          hb.apply_inr_zero_inr_succ, hb.apply_inr_succ_inr_zero, hb.apply_inr_succ_inr_succ]
      | (rw [hb.apply_inl_inr_succ]; simp only [ite_eq_right_iff]
         intro heq; have := congrArg Fin.val heq; simp [Fin.val_rev] at this; omega)
      | (rw [hb.apply_inr_succ_inl]; simp only [ite_eq_right_iff]
         intro heq; have := congrArg Fin.val heq; simp [Fin.val_rev] at this; omega)
  · rw [hb'_apply, hb'_apply]; dsimp [wittFlagEquiv]
    split_ifs with hj1 hrev1 hrev2 hj2 hrev3 hrev4 hrev5 hrev6
    all_goals first
      | (have := Fin.val_rev j; omega)
      | (simpa [hb.apply_inr_zero_inr_zero] using hc)
      | (have heq : (⟨j.1, hj1⟩ : Fin n) =
            Fin.rev ⟨(Fin.rev j).1 - (n + 1), by have := (Fin.rev j).isLt; omega⟩ := by
           ext; simp [Fin.val_rev]; omega
         rw [hb.apply_inl_inr_succ, heq]; simp)
      | (have heq : Fin.rev (⟨j.1 - (n + 1), by have := j.isLt; omega⟩ : Fin n) =
            ⟨(Fin.rev j).1, hrev5⟩ := by
           ext; simp [Fin.val_rev]; omega
         rw [hb.apply_inr_succ_inl, heq]; simp)

end WittPairings

section WittField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {B : LinearMap.BilinForm K V} {n : ℕ}

/-- Over a field `K`, a bilinear form admitting a Witt basis `B.IsWittBasis c b` is nondegenerate
if and only if `c ≠ 0`. -/
theorem IsWittBasis.nondegenerate_iff_ne_zero {c : K}
    {b : Module.Basis (Fin n ⊕ Fin (n + 1)) K V} (hb : B.IsWittBasis c b) :
    B.Nondegenerate ↔ c ≠ 0 := by
  rw [← LinearMap.BilinForm.nondegenerate_toMatrix_iff b, hb,
    Matrix.nondegenerate_iff_det_ne_zero, ← isUnit_iff_ne_zero, Matrix.isUnit_det_oddWitt_iff,
    isUnit_iff_ne_zero]

/-- **Witt basis extension theorem** in dimension `2 * n + 1` over any field `K` with
`[Invertible (2 : K)]`: every prescribed basis `e : Module.Basis (Fin n) K E` of an `n`-dimensional
`B`-isotropic subspace `E ≤ V` extends to a Witt basis `b` with `c ≠ 0` and `b (.inl i) = e i`. -/
theorem IsSymm.exists_isWittBasis_extending [Invertible (2 : K)] (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hdim : Module.finrank K V = 2 * n + 1) {E : Submodule K V}
    (hE : E ≤ B.orthogonal E) (e : Module.Basis (Fin n) K E) :
    ∃ (c : K) (b : Module.Basis (Fin n ⊕ Fin (n + 1)) K V),
      c ≠ 0 ∧ B.IsWittBasis c b ∧ ∀ i : Fin n, b (.inl i) = (e i : V) := by
  classical
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hE_dim : Module.finrank K E = n := by rw [Module.finrank_eq_card_basis e, Fintype.card_fin]
  have horth_dim : Module.finrank K (B.orthogonal E) = n + 1 := by
    have := finrank_add_finrank_orthogonal_nd hB.isRefl hnd E; omega
  obtain ⟨e₀, he₀_orth, he₀_notE⟩ := IsConcreteLE.not_le_iff_exists.mp
    (fun hle ↦ by have := Submodule.finrank_mono hle; omega : ¬ B.orthogonal E ≤ E)
  set c : K := B e₀ e₀
  have hc : c ≠ 0 := fun hc0 ↦ by
    let E' : Submodule K V := E ⊔ (K ∙ e₀)
    have hE'_dim : Module.finrank K E' = n + 1 := by
      rw [Submodule.finrank_sup_span_singleton he₀_notE, hE_dim]
    have hE'_iso : E' ≤ B.orthogonal E' := sup_le
      (fun x hx ↦ mem_orthogonal_iff.mpr fun y hy ↦ by
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
        rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          mem_orthogonal_iff.mp (hE hx) y₁ hy₁, hB.eq e₀ x, mem_orthogonal_iff.mp he₀_orth x hx,
          mul_zero, add_zero])
      (by
        rw [Submodule.span_singleton_le_iff_mem, mem_orthogonal_iff]; intro y hy
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
        rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          mem_orthogonal_iff.mp he₀_orth y₁ hy₁, show B e₀ e₀ = 0 from hc0, mul_zero, add_zero])
    have := B.two_mul_finrank_le_finrank_of_le_orthogonal hnd hE'_iso; omega
  let g (i : Fin n) : V := (B.toDual hnd).symm (Subspace.dualLift E (e.coord i))
  have hge (i j : Fin n) : B (g i) (e j) = if i = j then 1 else 0 := by
    by_cases hij : i = j <;> simp [g, hij]
  let f (i : Fin n) : V := g i - (B (g i) e₀ / c) • e₀
  have hfe (i j : Fin n) : B (f i) (e j) = if i = j then 1 else 0 := by
    have he₀e : B e₀ (e j) = 0 := (hB.eq _ _).trans (mem_orthogonal_iff.mp he₀_orth _ (e j).2)
    simp [f, hge i j, he₀e]
  have hfe₀ (i : Fin n) : B (f i) e₀ = 0 := by simp [f, c, div_mul_cancel₀ _ hc]
  let f' (i : Fin n) : V := f i - (⅟(2 : K)) • ∑ k : Fin n, B (f i) (f k) • (e k : V)
  have he_iso (i j : Fin n) : B (e i) (e j) = 0 := mem_orthogonal_iff.mp (hE (e j).2) _ (e i).2
  have hf'e (i j : Fin n) : B (f' i) (e j) = if i = j then 1 else 0 := by simp [f', hfe, he_iso]
  have hef' (i j : Fin n) : B (e i) (f' j) = if i = j then 1 else 0 := by
    rw [hB.eq, hf'e j i]; by_cases hij : i = j <;> simp [hij, eq_comm]
  have hf'e₀ (i : Fin n) : B (f' i) e₀ = 0 := by
    have hee₀ (k : Fin n) : B (e k) e₀ = 0 := mem_orthogonal_iff.mp he₀_orth _ (e k).2
    simp [f', hfe₀ i, hee₀]
  have hf'f' (i j : Fin n) : B (f' i) (f' j) = 0 := by
    have hff' : B (f i) (f' j) = B (f i) (f j) - (⅟(2 : K)) * B (f j) (f i) := by simp [f', hfe]
    have hef'_sum : ∑ k : Fin n, B (f i) (f k) * B (e k) (f' j) = B (f i) (f j) := by simp [hef']
    calc B (f' i) (f' j)
        = B (f i) (f' j) - (⅟(2 : K)) * ∑ k : Fin n, B (f i) (f k) * B (e k) (f' j) := by
          simp [f', map_sum, Finset.mul_sum]
      _ = (1 - ((⅟(2 : K)) + (⅟(2 : K)))) * B (f i) (f j) := by
          rw [hff', hef'_sum, hB.eq (f j) (f i)]; ring
      _ = 0 := by rw [invOf_two_add_invOf_two, sub_self, zero_mul]
  let d : Fin n ⊕ Fin (n + 1) → V := Sum.elim (fun i ↦ (e i : V)) (Fin.cases e₀ f')
  have hd (s t : Fin n ⊕ Fin (n + 1)) : B (d s) (d t) = Matrix.oddWitt n c s t := by
    rcases s with i | i <;> rcases t with j | j
    · simpa [d] using he_iso i j
    · cases j using Fin.cases with
      | zero => simpa [d] using mem_orthogonal_iff.mp he₀_orth _ (e i).2
      | succ j => simpa [d] using hef' i j
    · cases i using Fin.cases with
      | zero => rw [hB.eq]; simpa [d] using mem_orthogonal_iff.mp he₀_orth _ (e j).2
      | succ i => simpa [d] using hf'e i j
    · cases i using Fin.cases <;> cases j using Fin.cases
      · simp [d, c]
      · rw [hB.eq]; simpa [d] using hf'e₀ _
      · simpa [d] using hf'e₀ _
      · simpa [d] using hf'f' _ _
  have hli : LinearIndependent K d := B.linearIndependent_of_det_ne_zero
    (by rw [Matrix.ext hd]; exact ((Matrix.isUnit_det_oddWitt_iff n c).mpr hc.isUnit).ne_zero)
  let b := basisOfLinearIndependentOfCardEqFinrank' d hli (by simp [hdim]; omega)
  have hb_coe : ⇑b = d := coe_basisOfLinearIndependentOfCardEqFinrank' d hli _
  exact ⟨c, b, hc, Matrix.ext fun s t ↦ by rw [toMatrix_apply, hb_coe, hd],
    fun i ↦ by rw [hb_coe]; rfl⟩

/-- Every `n`-dimensional `B`-isotropic subspace `E ≤ V` of a `(2n + 1)`-dimensional nondegenerate
symmetric space (`[Invertible (2 : K)]`) is the `Sum.inl` span of a Witt basis `b` with `c ≠ 0`. -/
theorem IsSymm.exists_isWittBasis_of_isotropic [Invertible (2 : K)] (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hdim : Module.finrank K V = 2 * n + 1) {E : Submodule K V}
    (hE : E ≤ B.orthogonal E) (hE_dim : Module.finrank K E = n) :
    ∃ (c : K) (b : Module.Basis (Fin n ⊕ Fin (n + 1)) K V),
      c ≠ 0 ∧ B.IsWittBasis c b ∧ Submodule.span K (Set.range (b ∘ Sum.inl)) = E := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  obtain ⟨c, b, hc, hb, hbe⟩ :=
    hB.exists_isWittBasis_extending hnd hdim hE (Module.finBasisOfFinrankEq K E hE_dim)
  have hrange : Set.range (b ∘ Sum.inl) =
      E.subtype '' Set.range (Module.finBasisOfFinrankEq K E hE_dim) := by
    ext x; simp [Function.comp_def, hbe]
  exact ⟨c, b, hc, hb, by
    rw [hrange, ← Submodule.map_span, (Module.finBasisOfFinrankEq K E hE_dim).span_eq,
      Submodule.map_top, Submodule.range_subtype]⟩

/-- Over `[IsAlgClosed K]` with `[Invertible (2 : K)]`, every `(2n + 1)`-dimensional nondegenerate
symmetric bilinear space `(V, B)` admits a normalized Witt basis with `c = 1`. -/
theorem IsSymm.exists_isWittBasis_one [IsAlgClosed K] [Invertible (2 : K)] (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (hdim : Module.finrank K V = 2 * n + 1) :
    ∃ b : Module.Basis (Fin n ⊕ Fin (n + 1)) K V, B.IsWittBasis 1 b := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hnot_alt : B.IsAlt → B = 0 := fun halt ↦ by
    ext x y
    have hpol : (2 : K) * B x y = 0 := by
      have h : B (x + y) (x + y) = B x x + B y y + (2 : K) * B x y := by
        simp only [map_add, LinearMap.add_apply, hB.eq y x]; ring
      rw [halt.self_eq_zero, halt.self_eq_zero, halt.self_eq_zero] at h; linear_combination -h
    exact (mul_eq_zero.mp hpol).resolve_left (Invertible.ne_zero 2)
  obtain ⟨v₀, hv₀⟩ := hB.exists_basis_toMatrix_eq_one
    (fun a ↦ IsAlgClosed.isSquare a) hnd hnot_alt
  let v : Module.Basis (Fin (2 * n + 1)) K V := v₀.reindex (finCongr hdim)
  have hv_pair (i j : Fin (2 * n + 1)) : B (v i) (v j) = if i = j then 1 else 0 := by
    simpa [v, toMatrix_apply, Matrix.one_apply] using
      congrFun (congrFun hv₀ ((finCongr hdim).symm i)) ((finCongr hdim).symm j)
  obtain ⟨ι, hι⟩ := IsAlgClosed.isSquare (-1 : K)
  have hι_sq : ι * ι = -1 := hι.symm
  let vL (i : Fin n) : V := v ⟨i.1, by omega⟩
  let vR (i : Fin n) : V := v ⟨n + 1 + i.1, by omega⟩
  let vM : V := v ⟨n, by omega⟩
  have hLL (i j : Fin n) : B (vL i) (vL j) = if i = j then 1 else 0 := by
    rw [hv_pair]; simp [Fin.ext_iff]
  have hRR (i j : Fin n) : B (vR i) (vR j) = if i = j then 1 else 0 := by
    rw [hv_pair]; simp [Fin.ext_iff]
  have hLR (i j : Fin n) : B (vL i) (vR j) = 0 := by
    have hne : (⟨i.1, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨n + 1 + j.1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp [vL, vR, hv_pair, hne]
  have hRL (i j : Fin n) : B (vR i) (vL j) = 0 := by rw [hB.eq, hLR]
  have hLM (i : Fin n) : B (vL i) vM = 0 := by
    have hne : (⟨i.1, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨n, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp [vL, vM, hv_pair, hne]
  have hML (i : Fin n) : B vM (vL i) = 0 := by rw [hB.eq, hLM]
  have hRM (i : Fin n) : B (vR i) vM = 0 := by
    have hne : (⟨n + 1 + i.1, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨n, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp [vR, vM, hv_pair, hne]
  have hMR (i : Fin n) : B vM (vR i) = 0 := by rw [hB.eq, hRM]
  have hMM : B vM vM = 1 := by simp [vM, hv_pair]
  let d : Fin n ⊕ Fin (n + 1) → V :=
    Sum.elim (fun i ↦ vL i + ι • vR i) (Fin.cases vM fun j ↦ (⅟(2 : K)) • (vL j - ι • vR j))
  have hd (s t : Fin n ⊕ Fin (n + 1)) : B (d s) (d t) = Matrix.oddWitt n 1 s t := by
    have htwo : (2 : K) * ⅟(2 : K) = 1 := mul_invOf_self 2
    rcases s with i | i <;> rcases t with j | j
    · simp only [d, Matrix.oddWitt_inl_inl, Sum.elim_inl, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, hLL, hRR, hLR, hRL]
      by_cases hij : i = j <;> simp [hij, hι_sq]
    · cases j using Fin.cases with
      | zero => simp [d, hLM, hRM]
      | succ j =>
        simp only [d, Matrix.oddWitt_inl_inr_succ, Fin.cases_succ, Sum.elim_inl, Sum.elim_inr,
          map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hLL, hRR, hLR, hRL]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; linear_combination -⅟(2 : K) * hι_sq + htwo
        · simp [hij]
    · cases i using Fin.cases with
      | zero => simp [d, hML, hMR]
      | succ i =>
        simp only [d, Matrix.oddWitt_inr_succ_inl, Fin.cases_succ, Sum.elim_inl, Sum.elim_inr,
          map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hLL, hRR, hLR, hRL]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; linear_combination -⅟(2 : K) * hι_sq + htwo
        · simp [hij]
    · cases i using Fin.cases <;> cases j using Fin.cases
      · simp [d, hMM]
      · simp [d, hML, hMR]
      · simp [d, hLM, hRM]
      · rename_i i j
        simp only [d, Matrix.oddWitt_inr_succ_inr_succ, Fin.cases_succ, Sum.elim_inr, map_sub,
          map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hLL, hRR, hLR, hRL]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; linear_combination (⅟(2 : K)) ^ 2 * hι_sq
        · simp [hij]
  have hli : LinearIndependent K d := B.linearIndependent_of_det_ne_zero (by
    rw [Matrix.ext hd]
    exact ((Matrix.isUnit_det_oddWitt_iff n (1 : K)).mpr isUnit_one).ne_zero)
  let b := basisOfLinearIndependentOfCardEqFinrank' d hli (by simp [hdim]; omega)
  have hb_coe : ⇑b = d := coe_basisOfLinearIndependentOfCardEqFinrank' d hli _
  exact ⟨b, Matrix.ext fun s t ↦ by rw [toMatrix_apply, hb_coe, hd]⟩

private theorem exists_isotropic_notMem_fin_proper [Invertible (2 : K)] [Infinite K]
    {m : ℕ} {c : K} (hc : c ≠ 0) {b : Module.Basis (Fin (m + 1) ⊕ Fin (m + 2)) K V}
    (hb : B.IsWittBasis c b) {r : ℕ} (H : Fin r → Submodule K V) (hH : ∀ s, H s < ⊤) :
    ∃ u : V, B u u = 0 ∧ ∀ s, u ∉ H s := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  choose φ hφ0 hφH using fun s ↦ (H s).exists_le_ker_of_lt_top (hH s)
  let M : ℕ := m + 1
  let f₀ : Fin (m + 2) := (0 : Fin (m + 1)).succ
  let deg : Fin (m + 1) ⊕ Fin (m + 2) → ℕ :=
    Sum.elim (fun i ↦ i.1) (Fin.cases (4 * M) (Fin.cases (8 * M) fun j ↦ M + (j.1 + 1)))
  have hdeg_inj : Function.Injective deg := by
    intro x y hxy
    rcases x with i | i <;> rcases y with j | j
    · exact congrArg Sum.inl (Fin.ext hxy)
    · have := i.isLt
      cases j using Fin.cases with
      | zero => simp only [deg, M, Sum.elim_inl, Sum.elim_inr, Fin.cases_zero] at hxy; omega
      | succ j =>
        cases j using Fin.cases <;>
          (simp only [deg, M, Sum.elim_inl, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ] at hxy
           omega)
    · have := j.isLt
      cases i using Fin.cases with
      | zero => simp only [deg, M, Sum.elim_inl, Sum.elim_inr, Fin.cases_zero] at hxy; omega
      | succ i =>
        cases i using Fin.cases <;>
          (simp only [deg, M, Sum.elim_inl, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ] at hxy
           omega)
    · cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j =>
          cases j using Fin.cases with
          | zero => simp only [deg, M, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ] at hxy; omega
          | succ j =>
            have := j.isLt
            simp only [deg, M, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ] at hxy; omega
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          cases i using Fin.cases with
          | zero => simp only [deg, M, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ] at hxy; omega
          | succ i =>
            have := i.isLt
            simp only [deg, M, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ] at hxy; omega
        | succ j =>
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j =>
              have := j.isLt
              simp only [deg, M, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ] at hxy; omega
          | succ i =>
            have := i.isLt
            cases j using Fin.cases with
            | zero => simp only [deg, M, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ] at hxy; omega
            | succ j =>
              simp only [deg, M, Sum.elim_inr, Fin.cases_succ] at hxy
              exact congrArg (fun k : Fin m ↦ Sum.inr k.succ.succ) (Fin.ext (by omega))
  let P_coord : Fin (m + 1) ⊕ Fin (m + 2) → Polynomial K :=
    Sum.elim (fun i ↦ Polynomial.X ^ i.1)
      (Fin.cases (Polynomial.X ^ (4 * M))
        (Fin.cases (-(Polynomial.C (⅟(2 : K) * c) * Polynomial.X ^ (8 * M) +
            ∑ i : Fin m, Polynomial.X ^ (M + 2 * (i.1 + 1))))
          fun j ↦ Polynomial.X ^ (M + (j.1 + 1))))
  let P_dual (k : Fin r) : Polynomial K := ∑ x, (φ k (b x)) • P_coord x
  have hP_ne_zero (k : Fin r) : P_dual k ≠ 0 := fun h0 ↦ by
    have hcoeff (d : ℕ) : ∑ x, φ k (b x) * (P_coord x).coeff d = 0 := by
      have h := congrArg (fun p : Polynomial K ↦ p.coeff d) h0
      simpa [P_dual, Polynomial.coeff_zero, Polynomial.finsetSum_coeff,
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] using h
    have hP_coeff_ne (x : Fin (m + 1) ⊕ Fin (m + 2)) (hx : x ≠ .inr f₀) (d : ℕ) :
        (P_coord x).coeff d = if d = deg x then 1 else 0 := by
      rcases x with i | j
      · by_cases hd : d = i.1 <;> simp [P_coord, deg, Polynomial.coeff_X_pow, hd]
      · cases j using Fin.cases with
        | zero => by_cases hd : d = 4 * M <;> simp [P_coord, deg, Polynomial.coeff_X_pow, hd]
        | succ j =>
          cases j using Fin.cases with
          | zero => exact (hx rfl).elim
          | succ j =>
            by_cases hd : d = M + (j.1 + 1) <;>
              simp [P_coord, deg, Polynomial.coeff_X_pow, hd]
    have hP_f₀_8M : (P_coord (.inr f₀)).coeff (8 * M) = -(⅟(2 : K) * c) := by
      simp only [P_coord, f₀, Sum.elim_inr, Fin.cases_succ, Fin.cases_zero, Polynomial.coeff_neg,
        Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
        Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_zero (fun i _ ↦ by
        have hne : 8 * M ≠ M + 2 * (i.1 + 1) := by have := i.isLt; omega
        simp [Polynomial.coeff_X_pow, hne]), add_zero]
    have hf₀ : φ k (b (.inr f₀)) = 0 := by
      have h8 := hcoeff (8 * M)
      rw [Finset.sum_eq_single (.inr f₀) (fun x _ hne ↦ by
          have hne' : 8 * M ≠ deg x := fun h ↦ hne (hdeg_inj h.symm)
          simp [hP_coeff_ne x hne, hne'])
        (fun h ↦ (h (Finset.mem_univ _)).elim), hP_f₀_8M, mul_neg, neg_eq_zero] at h8
      exact (mul_eq_zero.mp h8).resolve_right (mul_ne_zero (Invertible.ne_zero _) hc)
    refine hφ0 k (b.ext fun x ↦ ?_)
    simp only [LinearMap.zero_apply]
    by_cases hx : x = .inr f₀
    · exact hx ▸ hf₀
    · have hdx := hcoeff (deg x)
      rw [Finset.sum_eq_single x (fun y _ hyx ↦ by
          by_cases hyf : y = .inr f₀
          · rw [hyf, hf₀, zero_mul]
          · have hne' : deg x ≠ deg y := fun h ↦ hyx (hdeg_inj h).symm
            simp [hP_coeff_ne y hyf, hne'])
        (fun h ↦ (h (Finset.mem_univ _)).elim)] at hdx
      simpa [hP_coeff_ne x hx] using hdx
  classical
  let Q_prod : Polynomial K := ∏ k : Fin r, P_dual k
  have hQ_ne : Q_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hP_ne_zero k
  obtain ⟨t, ht⟩ : ∃ t : K, Q_prod.eval t ≠ 0 := by
    by_contra hall; push Not at hall
    exact Set.infinite_univ (Q_prod.roots.toFinset.finite_toSet.subset fun t _ ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr (hall t)))
  let u_of (t : K) : V := ∑ x, (P_coord x).eval t • b x
  refine ⟨u_of t, ?_, fun k hk ↦ ?_⟩
  · let w : V :=
      (∑ i : Fin m, t ^ (i.1 + 1) • b (.inl i.succ)) + t ^ (4 * M) • b (.inr 0) +
      (∑ j : Fin m, t ^ (M + (j.1 + 1)) • b (.inr j.succ.succ))
    let q : K := ⅟(2 : K) * c * t ^ (8 * M) + ∑ i : Fin m, t ^ (M + 2 * (i.1 + 1))
    have heval_sum : (∑ i : Fin m, (Polynomial.X : Polynomial K) ^ (M + 2 * (i.1 + 1))).eval t =
        ∑ i : Fin m, t ^ (M + 2 * (i.1 + 1)) := by
      rw [← Polynomial.coe_evalRingHom, map_sum]; simp
    have hu_eq : u_of t = b (.inl 0) - q • b (.inr f₀) + w := by
      dsimp [u_of, P_coord, w, q]
      rw [Fintype.sum_sum_type, Fin.sum_univ_succ]
      conv_lhs => enter [2]; rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      change (Polynomial.X ^ (0 : Fin (m + 1)).1).eval t • b (.inl 0) +
        (∑ i : Fin m, (Polynomial.X ^ i.succ.1).eval t • b (.inl i.succ)) +
        ((Polynomial.X ^ (4 * M)).eval t • b (.inr 0) +
          ((-(Polynomial.C (⅟(2 : K) * c) * Polynomial.X ^ (8 * M) +
              ∑ i : Fin m, Polynomial.X ^ (M + 2 * (i.1 + 1)))).eval t • b (.inr f₀) +
            ∑ j : Fin m, (Polynomial.X ^ (M + (j.1 + 1))).eval t • b (.inr j.succ.succ))) = _
      simp only [Fin.val_zero, pow_zero, Polynomial.eval_one, one_smul, Fin.val_succ,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, heval_sum, neg_smul]
      abel
    have hwe₀ : B w (b (.inl 0)) = 0 := by
      simp [w, map_add, map_sum, map_smul, hb.apply_inl_inl, hb.apply_inr_zero_inl,
        hb.apply_inr_succ_inl]
    have hwf₀ : B w (b (.inr f₀)) = 0 := by
      have h1 : ∀ i : Fin m, B (b (.inl i.succ)) (b (.inr (0 : Fin (m + 1)).succ)) = 0 := fun i ↦ by
        rw [hb.apply_inl_inr_succ]; simp [Fin.succ_ne_zero i]
      have h2 : B (b (.inr 0)) (b (.inr (0 : Fin (m + 1)).succ)) = 0 := hb.apply_inr_zero_inr_succ 0
      have h3 : ∀ j : Fin m, B (b (.inr j.succ.succ)) (b (.inr (0 : Fin (m + 1)).succ)) = 0 :=
        fun j ↦ hb.apply_inr_succ_inr_succ j.succ 0
      simp only [w, f₀, map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, h1, h2, h3, mul_zero, Finset.sum_const_zero, add_zero]
    have hww : B w w = c * t ^ (8 * M) + (2 : K) * ∑ i : Fin m, t ^ (M + 2 * (i.1 + 1)) := by
      dsimp [w]
      simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, hb.apply_inl_inl, hb.apply_inl_inr_zero,
        hb.apply_inr_zero_inl, hb.apply_inl_inr_succ, hb.apply_inr_succ_inl,
        hb.apply_inr_zero_inr_zero, hb.apply_inr_zero_inr_succ, hb.apply_inr_succ_inr_zero,
        hb.apply_inr_succ_inr_succ, Fin.succ_inj, mul_zero, Finset.sum_const_zero, add_zero,
        zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hpow_c : t ^ (4 * M) * (t ^ (4 * M) * c) = c * t ^ (8 * M) := by
        rw [← mul_assoc, ← pow_add, show 4 * M + 4 * M = 8 * M by omega, mul_comm]
      have hpow1 (i : Fin m) : t ^ (i.1 + 1) * t ^ (M + (i.1 + 1)) =
          t ^ (M + 2 * (i.1 + 1)) := by rw [← pow_add]; congr 1; omega
      have hpow2 (i : Fin m) : t ^ (M + (i.1 + 1)) * t ^ (i.1 + 1) =
          t ^ (M + 2 * (i.1 + 1)) := by rw [← pow_add]; congr 1; omega
      simp_rw [hpow_c, hpow1, hpow2]; ring
    have he₀w : B (b (.inl 0)) w = 0 := by rw [hb.isSymm.eq, hwe₀]
    have hf₀w : B (b (.inr f₀)) w = 0 := by rw [hb.isSymm.eq, hwf₀]
    rw [hu_eq]
    have hbf₀ : B (b (.inl 0)) (b (.inr f₀)) = 1 := by
      dsimp [f₀]; simpa using hb.apply_inl_inr_succ 0 0
    have hbf₀' : B (b (.inr f₀)) (b (.inl 0)) = 1 := by
      dsimp [f₀]; simpa using hb.apply_inr_succ_inl 0 0
    have hbf₀₂ : B (b (.inr f₀)) (b (.inr f₀)) = 0 := hb.apply_inr_succ_inr_succ 0 0
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, hb.apply_inl_inl, hbf₀, hbf₀', hbf₀₂, hwe₀, hwf₀, he₀w,
      hf₀w, hww]
    dsimp [q]
    have h2 : (2 : K) * (⅟(2 : K) * c * t ^ (8 * M)) = c * t ^ (8 * M) := by
      rw [← mul_assoc, ← mul_assoc, mul_invOf_self, one_mul]
    linear_combination -h2
  · have hφ_zero : φ k (u_of t) = 0 := hφH k hk
    have heval : (P_dual k).eval t = φ k (u_of t) := by
      dsimp [P_dual, u_of]
      rw [← Polynomial.coe_evalRingHom, map_sum, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_smul, map_smul, smul_eq_mul, smul_eq_mul,
        mul_comm]
    rw [← heval] at hφ_zero; rw [Polynomial.eval_prod] at ht
    exact ht (Finset.prod_eq_zero (Finset.mem_univ k) hφ_zero)

/-- **Pairwise subspace-avoidance theorem**: over an infinite field `K` with `[Invertible (2 : K)]`,
if `(V, B)` is a `(2n + 1)`-dimensional nondegenerate symmetric bilinear space admitting a Witt
basis, then for any two subspaces `W₁, W₂ ≤ V` of dimension at most `n + 1`, there exists an
`n`-dimensional `B`-isotropic subspace `E ≤ V` disjoint from both `W₁` and `W₂`. -/
theorem IsSymm.exists_isotropic_disjoint_pair [Invertible (2 : K)] [Infinite K] :
    ∀ {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V},
      B.IsSymm → B.Nondegenerate → Module.finrank K V = 2 * n + 1 →
      (∃ (c : K) (b : Module.Basis (Fin n ⊕ Fin (n + 1)) K V), B.IsWittBasis c b) →
      ∀ {W₁ W₂ : Submodule K V},
        Module.finrank K W₁ ≤ n + 1 → Module.finrank K W₂ ≤ n + 1 →
        ∃ E : Submodule K V,
          E ≤ B.orthogonal E ∧ Module.finrank K E = n ∧ Disjoint E W₁ ∧ Disjoint E W₂
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨⊥, by simp, finrank_bot K _, disjoint_bot_left, disjoint_bot_left⟩
  | m + 1, V, _, _, B, hB, hnd, hdim, ⟨c, b, hb⟩, W₁, W₂, hW₁, hW₂ => by
    have : FiniteDimensional K V := Module.Finite.of_basis b
    have hc : c ≠ 0 := hb.nondegenerate_iff_ne_zero.mp hnd
    let H₁ : Submodule K V := if Module.finrank K W₁ = m + 2 then B.orthogonal W₁ else ⊥
    let H₂ : Submodule K V := if Module.finrank K W₂ = m + 2 then B.orthogonal W₂ else ⊥
    let H : Fin 5 → Submodule K V := ![⊥, W₁, W₂, H₁, H₂]
    have hlt_of_le {W : Submodule K V} (hW : Module.finrank K W ≤ m + 2) : W < ⊤ :=
      lt_of_le_of_ne le_top fun htop ↦ by rw [htop, finrank_top, hdim] at hW; omega
    have hbot_lt : (⊥ : Submodule K V) < ⊤ :=
      hlt_of_le (by rw [finrank_bot]; omega)
    have hH_proper (s : Fin 5) : H s < ⊤ := by
      fin_cases s
      · exact hbot_lt
      · exact hlt_of_le hW₁
      · exact hlt_of_le hW₂
      · dsimp [H, H₁]; split_ifs with h1
        · have := finrank_add_finrank_orthogonal_nd hB.isRefl hnd W₁; exact hlt_of_le (by omega)
        · exact hbot_lt
      · dsimp [H, H₂]; split_ifs with h2
        · have := finrank_add_finrank_orthogonal_nd hB.isRefl hnd W₂; exact hlt_of_le (by omega)
        · exact hbot_lt
    obtain ⟨u, hu_iso, hu_not⟩ := exists_isotropic_notMem_fin_proper hc hb H hH_proper
    have hu0 : u ≠ 0 := fun h0 ↦ hu_not 0 (by simp [H, h0])
    let L : Submodule K V := K ∙ u
    let U : Submodule K V := B.orthogonal L
    have huU : u ∈ U := mem_orthogonal_iff.mpr fun y hy ↦ by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy; simp [hu_iso]
    have hL_dim : Module.finrank K L = 1 := finrank_span_singleton hu0
    have hU_dim : Module.finrank K U = 2 * m + 2 := by
      have := finrank_add_finrank_orthogonal_nd hB.isRefl hnd L
      change Module.finrank K (B.orthogonal L) = 2 * m + 2; omega
    have horthU : B.orthogonal U = L := by
      have hle : L ≤ B.orthogonal U := by
        rw [Submodule.span_singleton_le_iff_mem, mem_orthogonal_iff]
        exact fun y hy ↦ (hB.eq _ _).trans (mem_orthogonal_iff.mp hy u
          (Submodule.mem_span_singleton_self u))
      have := finrank_add_finrank_orthogonal_nd hB.isRefl hnd U
      exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
    let u' : U := ⟨u, huU⟩
    have hu'0 : u' ≠ 0 := fun h0 ↦ hu0 (congrArg Subtype.val h0)
    let L_U : Submodule K U := K ∙ u'
    have hLU_ker_r : L_U ≤ LinearMap.ker (B.restrict U).flip := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]; ext y
      exact (hB.eq y.1 u).trans (mem_orthogonal_iff.mp y.2 u (Submodule.mem_span_singleton_self u))
    let B₁ : U →ₗ[K] (U ⧸ L_U) →ₗ[K] K :=
      LinearMap.flip (Submodule.liftQ L_U (B.restrict U).flip hLU_ker_r)
    have hLU_ker_l : L_U ≤ LinearMap.ker B₁ := by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      refine LinearMap.ext fun z ↦ Submodule.Quotient.induction_on L_U z fun y ↦ ?_
      exact mem_orthogonal_iff.mp y.2 u (Submodule.mem_span_singleton_self u)
    let B' : LinearMap.BilinForm K (U ⧸ L_U) := Submodule.liftQ L_U B₁ hLU_ker_l
    have hB'_symm : B'.IsSymm := ⟨by rintro ⟨x⟩ ⟨y⟩; exact hB.eq x.1 y.1⟩
    have hsep_l : B'.SeparatingLeft := by
      rintro ⟨x⟩ hx
      have hx_orth : x.1 ∈ B.orthogonal U := mem_orthogonal_iff.mpr fun y hy ↦
        (hB.eq _ _).trans (hx (L_U.mkQ ⟨y, hy⟩))
      rw [horthU, Submodule.mem_span_singleton] at hx_orth
      obtain ⟨a, ha⟩ := hx_orth
      exact (Submodule.Quotient.mk_eq_zero L_U).mpr
        (Submodule.mem_span_singleton.mpr ⟨a, Subtype.ext ha⟩)
    have hB'_nd : B'.Nondegenerate :=
      ⟨hsep_l, fun x hx ↦ hsep_l x fun y ↦ (hB'_symm.eq x y).trans (hx y)⟩
    have hV'_dim : Module.finrank K (U ⧸ L_U) = 2 * m + 1 := by
      have hq := Submodule.finrank_quotient_add_finrank L_U
      rw [finrank_span_singleton hu'0, hU_dim] at hq; omega
    let E₀ : Submodule K V := Submodule.span K (Set.range (b ∘ Sum.inl))
    have hE₀_dim : Module.finrank K E₀ = m + 1 := by
      simpa using finrank_span_eq_card (b.linearIndependent.comp _ Sum.inl_injective)
    let E₀_U : Submodule K U := E₀.comap U.subtype
    let E₀' : Submodule K (U ⧸ L_U) := E₀_U.map L_U.mkQ
    have hE₀'_iso : E₀' ≤ B'.orthogonal E₀' := by
      rintro _ ⟨x, hx, rfl⟩; rw [mem_orthogonal_iff]; rintro _ ⟨y, hy, rfl⟩
      exact mem_orthogonal_iff.mp (hb.span_inl_le_orthogonal hx) y.1 hy
    have hfinrank_quot_sub {S : Submodule K U} (hLS : L_U ≤ S) :
        Module.finrank K (S.map L_U.mkQ) + 1 = Module.finrank K S := by
      have hrk := LinearMap.finrank_range_add_finrank_ker (L_U.mkQ.domRestrict S)
      have hrange : LinearMap.range (L_U.mkQ.domRestrict S) = S.map L_U.mkQ := by ext z; simp
      have hker : LinearMap.ker (L_U.mkQ.domRestrict S) = L_U.comap S.subtype := by
        ext ⟨x, _⟩; simp
      have hker_dim : Module.finrank K (L_U.comap S.subtype) = 1 := by
        have hmap : (L_U.comap S.subtype).map S.subtype = L_U := by
          rw [Submodule.map_comap_subtype, inf_eq_right.mpr hLS]
        have hsub := Submodule.finrank_map_subtype_eq S (L_U.comap S.subtype)
        rw [hmap, finrank_span_singleton hu'0] at hsub; exact hsub.symm
      rw [hrange, hker, hker_dim] at hrk; exact hrk
    have hE₀'_dim : Module.finrank K E₀' = m := by
      have hupper := B'.two_mul_finrank_le_finrank_of_le_orthogonal hB'_nd hE₀'_iso
      rw [hV'_dim] at hupper
      have hEU_eq : Module.finrank K E₀_U = Module.finrank K ↥(E₀ ⊓ U) := by
        have hmap : E₀_U.map U.subtype = E₀ ⊓ U := by ext x; simp [E₀_U, and_comm]
        exact (Submodule.finrank_map_subtype_eq U E₀_U).symm.trans (by rw [hmap])
      have hinf_ge : m ≤ Module.finrank K E₀_U := by
        have hsup := Submodule.finrank_sup_add_finrank_inf_eq E₀ U
        have hle_V : Module.finrank K ↥(E₀ ⊔ U) ≤ 2 * (m + 1) + 1 :=
          hdim ▸ Submodule.finrank_le _
        rw [hE₀_dim, hU_dim, ← hEU_eq] at hsup; omega
      have hS_map : (E₀_U ⊔ L_U).map L_U.mkQ = E₀' := by simp [E₀', Submodule.map_sup]
      have hS_ge : m + 1 ≤ Module.finrank K ↥(E₀_U ⊔ L_U) := by
        by_cases hu' : u' ∈ E₀_U
        · have hEU_U : E₀ ≤ U := fun x hx ↦ mem_orthogonal_iff.mpr fun y hy ↦ by
            obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
              mem_orthogonal_iff.mp (hb.span_inl_le_orthogonal hx) u hu', mul_zero]
          have hLS : L_U ≤ E₀_U := (Submodule.span_singleton_le_iff_mem u' E₀_U).mpr hu'
          rw [sup_of_le_left hLS, hEU_eq, inf_of_le_left hEU_U, hE₀_dim]
        · rw [show E₀_U ⊔ L_U = E₀_U ⊔ (K ∙ u') from rfl, Submodule.finrank_sup_span_singleton hu']
          omega
      have hq := hfinrank_quot_sub (le_sup_right : L_U ≤ E₀_U ⊔ L_U)
      rw [hS_map] at hq; omega
    obtain ⟨c', b', -, hb', -⟩ := hB'_symm.exists_isWittBasis_of_isotropic hB'_nd hV'_dim
      hE₀'_iso hE₀'_dim
    have hW_proj_le {W : Submodule K V} (hW : Module.finrank K W ≤ m + 2)
        (huH : u ∉ if Module.finrank K W = m + 2 then B.orthogonal W else ⊥) :
        Module.finrank K ((W.comap U.subtype).map L_U.mkQ) ≤ m + 1 := by
      have hinf_le : Module.finrank K ↥(W ⊓ U) ≤ m + 1 := by
        by_cases hWm : Module.finrank K W = m + 2
        · simp only [hWm, ↓reduceIte] at huH
          have hnot_le : ¬ W ≤ U := fun hle ↦ huH <| mem_orthogonal_iff.mpr fun w hw ↦
            (hB.eq _ _).trans (mem_orthogonal_iff.mp (hle hw) u
              (Submodule.mem_span_singleton_self u))
          have := Submodule.finrank_lt_finrank_of_lt
            (lt_of_le_of_ne inf_le_left fun heq ↦ hnot_le (le_of_eq_of_le heq.symm inf_le_right))
          omega
        · exact (Submodule.finrank_mono inf_le_left).trans (by omega)
      have hcomap_eq : Module.finrank K (W.comap U.subtype) = Module.finrank K ↥(W ⊓ U) := by
        have hmap : (W.comap U.subtype).map U.subtype = W ⊓ U := by ext x; simp [and_comm]
        exact (Submodule.finrank_map_subtype_eq U (W.comap U.subtype)).symm.trans (by rw [hmap])
      exact (Submodule.finrank_map_le L_U.mkQ _).trans (hcomap_eq ▸ hinf_le)
    obtain ⟨E', hE'_iso, hE'_dim, hE'_disj₁, hE'_disj₂⟩ :=
      hB'_symm.exists_isotropic_disjoint_pair hB'_nd hV'_dim ⟨c', b', hb'⟩
        (hW_proj_le hW₁ (hu_not 3)) (hW_proj_le hW₂ (hu_not 4))
    let E_U : Submodule K U := E'.comap L_U.mkQ
    let E : Submodule K V := E_U.map U.subtype
    have hE_iso : E ≤ B.orthogonal E := by
      rintro _ ⟨x, hx, rfl⟩; rw [mem_orthogonal_iff]; rintro _ ⟨y, hy, rfl⟩
      exact mem_orthogonal_iff.mp (hE'_iso hx) (L_U.mkQ y) hy
    have hE_dim : Module.finrank K E = m + 1 := by
      have hmap_dim : Module.finrank K E = Module.finrank K E_U :=
        Submodule.finrank_map_subtype_eq U E_U
      have hLU_le : L_U ≤ E_U := fun x hx ↦ by
        simp [E_U, (Submodule.Quotient.mk_eq_zero L_U).mpr hx]
      have hmap_EU : E_U.map L_U.mkQ = E' := Submodule.map_comap_eq_of_surjective
        (Submodule.Quotient.mk_surjective L_U) E'
      have hq := hfinrank_quot_sub hLU_le; rw [hmap_EU, hE'_dim] at hq; omega
    have hdisj_of {W : Submodule K V} (huW : u ∉ W)
        (hdisj' : Disjoint E' ((W.comap U.subtype).map L_U.mkQ)) : Disjoint E W := by
      rw [Submodule.disjoint_def]; rintro _ ⟨x, hxEU, rfl⟩ hxW
      have hq0 : L_U.mkQ x = 0 :=
        Submodule.disjoint_def.mp hdisj' (L_U.mkQ x) hxEU (Submodule.mem_map_of_mem hxW)
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero L_U).mp hq0)
      have hx_eq : x.1 = a • u := (congrArg Subtype.val ha).symm
      by_cases ha0 : a = 0
      · simp [hx_eq, ha0]
      · exact (huW ((Submodule.smul_mem_iff W ha0).mp (hx_eq ▸ hxW))).elim
    exact ⟨E, hE_iso, hE_dim, hdisj_of (hu_not 1) hE'_disj₁, hdisj_of (hu_not 2) hE'_disj₂⟩

end WittField

/-! ### 4. Concrete `ℤ`-witnesses for `IsWittBasis` and `IsOrthogonalFlag` -/

/-- Concrete positive and negative witnesses on `Fin 3 → ℤ`: the odd Witt form `x_0 y_2 + x_2 y_0 +
x_1 y_1` satisfies `IsWittBasis` (on the reindexed standard basis) and `IsOrthogonalFlag` (on
`Pi.basisFun ℤ (Fin 3)`), whereas the standard diagonal form `Matrix.toBilin' 1` fails both
`IsWittBasis 1` and `IsOrthogonalFlag` on those bases. -/
theorem exists_isWittBasis_and_isOrthogonalFlag_int_fin_three :
    (∃ B : LinearMap.BilinForm ℤ (Fin 3 → ℤ),
      B.IsWittBasis 1 ((Pi.basisFun ℤ (Fin 3)).reindex (wittFlagEquiv 1)) ∧
        B.IsOrthogonalFlag (Pi.basisFun ℤ (Fin 3))) ∧
    (∃ B : LinearMap.BilinForm ℤ (Fin 3 → ℤ),
      ¬ B.IsWittBasis 1 ((Pi.basisFun ℤ (Fin 3)).reindex (wittFlagEquiv 1)) ∧
        ¬ B.IsOrthogonalFlag (Pi.basisFun ℤ (Fin 3))) := by
  let b := Pi.basisFun ℤ (Fin 3)
  let bW := b.reindex (wittFlagEquiv 1)
  refine ⟨⟨Matrix.toBilin bW (Matrix.oddWitt 1 (1 : ℤ)), ?_, ?_⟩,
    ⟨Matrix.toBilin' 1, ?_, ?_⟩⟩
  · exact toMatrix_toBilin bW (Matrix.oddWitt 1 (1 : ℤ))
  · have hbW : (Matrix.toBilin bW (Matrix.oddWitt 1 (1 : ℤ))).IsWittBasis 1 bW :=
      toMatrix_toBilin bW (Matrix.oddWitt 1 (1 : ℤ))
    have hre : bW.reindex (wittFlagEquiv 1).symm = Pi.basisFun ℤ (Fin 3) := by ext i; simp [bW, b]
    rw [← hre]; exact hbW.isOrthogonalFlag_reindex isUnit_one
  · intro hW
    have h00 := hW.apply_inl_inl 0 0
    have hbW0 : bW (.inl 0) = b 0 := by simp [bW]
    rw [hbW0] at h00
    simp [b, Matrix.toBilin'_apply'] at h00
  · intro hF
    have h1 := hF 1
    have hmem : b 0 ∈ b.flag (Fin.rev (1 : Fin 4)) :=
      b.self_mem_flag (by decide : (0 : Fin 3).castSucc < Fin.rev (1 : Fin 4))
    rw [← h1, mem_orthogonal_iff] at hmem
    have h0 := hmem (b 0) (b.self_mem_flag (by decide : (0 : Fin 3).castSucc < (1 : Fin 4)))
    simp [b, Matrix.toBilin'_apply'] at h0

end WittBasis

end LinearMap.BilinForm
