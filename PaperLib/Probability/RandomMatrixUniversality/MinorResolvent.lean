module

public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# General `T`-Minor Resolvent Identities and Inductive Stability

Under standard Lean axioms, deterministic matrix resolvent infrastructure for the local semicircle
law:

* Principal submatrix `minorMatrix A T`, minor resolvent `minorRes A z T`, and totalized
  `T`-minor resolvent entries `minorResEntry A z T a b`.
* General `T`-minor Schur removal (`minorResEntry_insert`), reciprocal diagonal minor removal
  (`inv_minorResEntry_self_insert`), off-diagonal row expansion (`minorResEntry_offDiag_row`),
  and reciprocal diagonal Schur formula (`inv_minorResEntry_self`).
* Column and Frobenius Ward identities (`sum_norm_minorResEntry_sq_col`,
  `sum_sum_norm_minorResEntry_sq`), `T`-minor trace interlacing (`norm_sum_minorResEntry_sub_le`),
  deterministic Schur ratio bound (`sum_norm_div_diag_le`), worst-case reciprocal diagonal bound
  (`norm_inv_minorResEntry_self_le`), and inductive `T`-minor bound propagation
  (`minorResEntry_bounds_of_base`).
-/

public section
noncomputable section

open Complex Matrix
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### General `T`-minor resolvent definitions and algebraic identities -/

section MinorMatrix

variable {n : Type*}

/-- Principal submatrix of `A` obtained by deleting all indices in `T : Finset n`. -/
def minorMatrix (A : Matrix n n ℂ) (T : Finset n) :
    Matrix {a : n // a ∉ T} {a : n // a ∉ T} ℂ :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `ProbabilityTheory.minorMatrix`. -/
theorem minorMatrix_def (A : Matrix n n ℂ) (T : Finset n) :
    minorMatrix A T = A.submatrix Subtype.val Subtype.val := (rfl)

@[simp, grind =] theorem minorMatrix_apply (A : Matrix n n ℂ) (T : Finset n)
    (a b : {x : n // x ∉ T}) : minorMatrix A T a b = A a.1 b.1 := (rfl)

theorem isHermitian_minorMatrix {A : Matrix n n ℂ} (hA : A.IsHermitian) (T : Finset n) :
    (minorMatrix A T).IsHermitian :=
  hA.submatrix Subtype.val

end MinorMatrix

section MinorResolvent

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Resolvent `(A^{(T)} - z • 1)⁻¹` of the principal minor `minorMatrix A T`. -/
def minorRes (A : Matrix n n ℂ) (z : ℂ) (T : Finset n) :
    Matrix {a : n // a ∉ T} {a : n // a ∉ T} ℂ :=
  (minorMatrix A T - z • 1)⁻¹

/-- Definitional expansion of `ProbabilityTheory.minorRes`. -/
theorem minorRes_def (A : Matrix n n ℂ) (z : ℂ) (T : Finset n) :
    minorRes A z T = (minorMatrix A T - z • 1)⁻¹ := (rfl)

/-- Totalized `(a, b)` entry of the `T`-minor resolvent `G^{(T)}_{ab}(z)`, returning `0` whenever
`a ∈ T` or `b ∈ T`. -/
def minorResEntry (A : Matrix n n ℂ) (z : ℂ) (T : Finset n) (a b : n) : ℂ :=
  if h : a ∉ T ∧ b ∉ T then minorRes A z T ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

/-- Definitional expansion of `ProbabilityTheory.minorResEntry`. -/
theorem minorResEntry_def (A : Matrix n n ℂ) (z : ℂ) (T : Finset n) (a b : n) :
    minorResEntry A z T a b =
      if h : a ∉ T ∧ b ∉ T then minorRes A z T ⟨a, h.1⟩ ⟨b, h.2⟩ else 0 := (rfl)

@[simp, grind =] theorem minorResEntry_of_notMem (A : Matrix n n ℂ) (z : ℂ) (T : Finset n)
    {a b : n} (ha : a ∉ T) (hb : b ∉ T) :
    minorResEntry A z T a b = minorRes A z T ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp [minorResEntry_def, ha, hb]

@[simp, grind =] theorem minorResEntry_of_mem_left (A : Matrix n n ℂ) (z : ℂ) {T : Finset n}
    {a : n} (ha : a ∈ T) (b : n) : minorResEntry A z T a b = 0 := by
  simp [minorResEntry_def, ha]

@[simp, grind =] theorem minorResEntry_of_mem_right (A : Matrix n n ℂ) (z : ℂ) {T : Finset n}
    (a : n) {b : n} (hb : b ∈ T) : minorResEntry A z T a b = 0 := by
  simp [minorResEntry_def, hb]

private lemma inv_sub_smul_one_submatrix_equiv {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂] (B : Matrix m₂ m₂ ℂ) (z : ℂ) (e : m₁ ≃ m₂) :
    (B.submatrix e e - z • 1)⁻¹ = (B - z • 1)⁻¹.submatrix e e := by
  have hsub : B.submatrix e e - z • (1 : Matrix m₁ m₁ ℂ) = (B - z • 1).submatrix e e := by
    ext i j; simp [Matrix.one_apply]
  rw [hsub, Matrix.inv_submatrix_equiv]

@[grind =] theorem minorResEntry_empty (A : Matrix n n ℂ) (z : ℂ) (a b : n) :
    minorResEntry A z ∅ a b = (A - z • 1)⁻¹ a b := by
  have ha : a ∉ (∅ : Finset n) := Finset.notMem_empty a
  have hb : b ∉ (∅ : Finset n) := Finset.notMem_empty b
  rw [minorResEntry_of_notMem A z ∅ ha hb, minorRes_def, minorMatrix_def]
  let e : {x : n // x ∉ (∅ : Finset n)} ≃ n := Equiv.subtypeUnivEquiv Finset.notMem_empty
  have h := inv_sub_smul_one_submatrix_equiv A z e
  exact congrFun (congrFun h ⟨a, ha⟩) ⟨b, hb⟩

theorem minorResEntry_conjTranspose {A : Matrix n n ℂ} (hA : A.IsHermitian) (z : ℂ)
    (T : Finset n) (a b : n) :
    minorResEntry A (conj z) T a b = star (minorResEntry A z T b a) := by
  by_cases h : a ∉ T ∧ b ∉ T
  · rw [minorResEntry_of_notMem A (conj z) T h.1 h.2,
      minorResEntry_of_notMem A z T h.2 h.1, minorRes_def, minorRes_def]
    have hct := (isHermitian_minorMatrix hA T).conjTranspose_inv_sub_smul_one z
    have hpt := congrFun (congrFun hct ⟨a, h.1⟩) ⟨b, h.2⟩
    simpa [Matrix.conjTranspose_apply] using hpt.symm
  · have h' : ¬ (b ∉ T ∧ a ∉ T) := fun hb ↦ h ⟨hb.2, hb.1⟩
    simp [minorResEntry_def, h, h']

theorem im_minorResEntry_self_pos {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) {T : Finset n} {a : n} (ha : a ∉ T) :
    0 < (minorResEntry A z T a a).im := by
  rw [minorResEntry_of_notMem A z T ha ha, minorRes_def]
  exact (isHermitian_minorMatrix hA T).im_inv_sub_smul_one_apply_self_pos
    (by simpa using hz) ⟨a, ha⟩

theorem minorResEntry_self_ne_zero {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) {T : Finset n} {a : n} (ha : a ∉ T) :
    minorResEntry A z T a a ≠ 0 := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hc : 0 < (minorResEntry A (conj z) T a a).im :=
      im_minorResEntry_self_pos hA (by simpa using neg_pos.mpr hneg) ha
    rw [minorResEntry_conjTranspose hA z T a a] at hc
    exact fun h0 ↦ by simp [h0] at hc
  · exact fun h0 ↦ by have hp := im_minorResEntry_self_pos hA hpos ha; simp [h0] at hp

theorem norm_minorResEntry_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (T : Finset n) (a b : n) : ‖minorResEntry A z T a b‖ ≤ z.im⁻¹ := by
  by_cases h : a ∉ T ∧ b ∉ T
  · rw [minorResEntry_of_notMem A z T h.1 h.2, minorRes_def]
    have hop := (isHermitian_minorMatrix hA T).l2_opNorm_inv_sub_smul_one_le (z := z)
      (by simpa using hz.ne')
    rw [RCLike.im_eq_complex_im, abs_of_pos hz] at hop
    exact (Matrix.norm_apply_le_l2_opNorm _ ⟨a, h.1⟩ ⟨b, h.2⟩).trans hop
  · simp [minorResEntry_def, h, inv_nonneg.mpr hz.le]

/-! #### Single-index off-diagonal and Schur minor identities for Hermitian matrices -/

private lemma offDiag_row_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : m)
    (k : {x : m // x ≠ i}) :
    (B - z • 1)⁻¹ i k.1 = -((B - z • 1)⁻¹ i i) *
      (star (fun a : {x : m // x ≠ i} ↦ B a.1 i) ᵥ*
        ((B.submatrix (Subtype.val : {x // x ≠ i} → m) Subtype.val) - z • 1)⁻¹) k := by
  let R : Matrix m m ℂ := (B - z • 1)⁻¹
  let B' : Matrix {x // x ≠ i} {x // x ≠ i} ℂ := B.submatrix Subtype.val Subtype.val
  let M' : Matrix {x // x ≠ i} {x // x ≠ i} ℂ := B' - z • 1
  let R' : Matrix {x // x ≠ i} {x // x ≠ i} ℂ := M'⁻¹
  let a : {x // x ≠ i} → ℂ := fun x ↦ B x.1 i
  let v : {x // x ≠ i} → ℂ := fun l ↦ R i l.1
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (hB.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hB' : B'.IsHermitian := hB.submatrix (Subtype.val : {x // x ≠ i} → m)
  have hu' := (Matrix.isUnit_iff_isUnit_det _).mp
    (hB'.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz))
  have hmul_left : R * (B - z • 1) = 1 := Matrix.nonsing_inv_mul _ hu
  have hinv_right : M' * R' = 1 := Matrix.mul_nonsing_inv _ hu'
  have hsys : v ᵥ* M' = -(R i i • star a) := by
    ext j
    have hm := congrFun (congrFun hmul_left i) j.1
    rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hm
    have hsum_eq : ∑ l ∈ Finset.univ.erase i, R i l * (B - z • 1) l j.1 =
        ∑ l : {x // x ≠ i}, v l * M' l j := by
      refine Finset.sum_bij (fun l hl ↦ ⟨l, (Finset.mem_erase.mp hl).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun l _ ↦ ⟨l.1, Finset.mem_erase.mpr ⟨l.2, Finset.mem_univ _⟩, rfl⟩)
        (fun l _ ↦ ?_)
      simp [v, M', B', Matrix.one_apply, Subtype.ext_iff]
    rw [hsum_eq, show (1 : Matrix m m ℂ) i j.1 = 0 by simp [j.2.symm],
      show (B - z • 1) i j.1 = star (a j) by
        simp [a, j.2.symm, ← hB.apply i j.1]] at hm
    change ∑ l : {x // x ≠ i}, v l * M' l j = -(R i i * star (a j))
    linear_combination hm
  have hrow : v = -(R i i • (star a ᵥ* R')) := by
    have h1 : v = v ᵥ* (M' * R') := by rw [hinv_right, Matrix.vecMul_one]
    have h2 : v ᵥ* (M' * R') = (v ᵥ* M') ᵥ* R' := (Matrix.vecMul_vecMul v M' R').symm
    rw [h1, h2, hsys, Matrix.neg_vecMul, Matrix.smul_vecMul]
  simpa [v, R, R', M', B', a, smul_eq_mul, neg_mul] using congrFun hrow k

private lemma offDiag_col_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : m)
    (j : {x : m // x ≠ i}) :
    (B - z • 1)⁻¹ j.1 i = -((B - z • 1)⁻¹ i i) *
      (((B.submatrix (Subtype.val : {x // x ≠ i} → m) Subtype.val) - z • 1)⁻¹ *ᵥ
        fun a : {x : m // x ≠ i} ↦ B a.1 i) j := by
  have hzc : (conj z).im ≠ 0 := by simpa using hz
  have hrow := offDiag_row_mulVec hB hzc i j
  have hct := hB.conjTranspose_inv_sub_smul_one z
  have hB' : (B.submatrix (Subtype.val : {x // x ≠ i} → m) Subtype.val).IsHermitian :=
    hB.submatrix (Subtype.val : {x // x ≠ i} → m)
  have hct' := hB'.conjTranspose_inv_sub_smul_one z
  have hji : (B - z • 1)⁻¹ j.1 i = star ((B - conj z • 1)⁻¹ i j.1) := by
    have hpt := congrFun (congrFun hct i) j.1
    simpa [Matrix.conjTranspose_apply] using congrArg star hpt
  have hii : (B - z • 1)⁻¹ i i = star ((B - conj z • 1)⁻¹ i i) := by
    have hpt := congrFun (congrFun hct i) i
    simpa [Matrix.conjTranspose_apply] using congrArg star hpt
  rw [hji, hrow, star_mul, star_neg, ← hii, mul_comm, neg_mul, neg_mul]
  congr 2
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hpt' := congrFun (congrFun hct' l) j
  have hR' : ((B.submatrix (Subtype.val : {x // x ≠ i} → m) Subtype.val - z • 1)⁻¹) j l =
      star ((B.submatrix (Subtype.val : {x // x ≠ i} → m) Subtype.val - conj z • 1)⁻¹ l j) := by
    simpa [Matrix.conjTranspose_apply] using congrArg star hpt'
  rw [hR', mul_comm]

private lemma inv_sub_smul_one_apply_minor_ratio {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : m)
    (j k : {x : m // x ≠ i}) :
    (B - z • 1)⁻¹ j.1 k.1 =
      ((B.submatrix (Subtype.val : {x // x ≠ i} → m) Subtype.val) - z • 1)⁻¹ j k +
        (B - z • 1)⁻¹ j.1 i * (B - z • 1)⁻¹ i k.1 / (B - z • 1)⁻¹ i i := by
  have hii_ne : (B - z • 1)⁻¹ i i ≠ 0 := by
    have h := minorResEntry_self_ne_zero hB hz (T := ∅) (a := i) (Finset.notMem_empty i)
    rwa [minorResEntry_empty] at h
  rw [hB.inv_sub_smul_one_apply_minor hz i j k, offDiag_col_mulVec hB hz i j,
    offDiag_row_mulVec hB hz i k]
  congr 1
  field_simp [hii_ne]

/-- **General `T`-minor Schur removal identity**:
`G^{(T)}_{ab} = G^{(T ∪ {k})}_{ab} + G^{(T)}_{ak} G^{(T)}_{kb} / G^{(T)}_{kk}`. -/
theorem minorResEntry_insert {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    {T : Finset n} {k a b : n} (hk : k ∉ T) (ha : a ∉ insert k T) (hb : b ∉ insert k T) :
    minorResEntry A z T a b =
      minorResEntry A z (insert k T) a b +
        minorResEntry A z T a k * minorResEntry A z T k b / minorResEntry A z T k k := by
  have haT : a ∉ T := fun h ↦ ha (Finset.mem_insert_of_mem h)
  have hbT : b ∉ T := fun h ↦ hb (Finset.mem_insert_of_mem h)
  have hak : a ≠ k := fun h ↦ ha (h ▸ Finset.mem_insert_self k T)
  have hbk : b ≠ k := fun h ↦ hb (h ▸ Finset.mem_insert_self k T)
  rw [minorResEntry_of_notMem A z T haT hbT,
    minorResEntry_of_notMem A z (insert k T) ha hb,
    minorResEntry_of_notMem A z T haT hk,
    minorResEntry_of_notMem A z T hk hbT,
    minorResEntry_of_notMem A z T hk hk, minorRes_def, minorRes_def]
  have h := inv_sub_smul_one_apply_minor_ratio (isHermitian_minorMatrix hA T) hz
    ⟨k, hk⟩ ⟨⟨a, haT⟩, fun heq ↦ hak (congrArg Subtype.val heq)⟩
    ⟨⟨b, hbT⟩, fun heq ↦ hbk (congrArg Subtype.val heq)⟩
  rw [h]; congr 1
  let e : {x : {y : n // y ∉ T} // x ≠ ⟨k, hk⟩} ≃ {y : n // y ∉ insert k T} :=
    { toFun := fun x ↦ ⟨x.1.1, by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun hxk ↦ x.2 (Subtype.ext hxk), x.1.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, fun hyT ↦ y.2 (Finset.mem_insert_of_mem hyT)⟩,
        fun heq ↦ y.2 ((congrArg Subtype.val heq) ▸ Finset.mem_insert_self k T)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : (minorMatrix A T).submatrix Subtype.val Subtype.val =
      (minorMatrix A (insert k T)).submatrix e e := by
    ext x y; rfl
  rw [hsub, inv_sub_smul_one_submatrix_equiv (minorMatrix A (insert k T)) z e]
  rfl

/-- **Reciprocal diagonal minor removal identity**:
`(G^{(T)}_{aa})⁻¹ = (G^{(T ∪ {k})}_{aa})⁻¹ -
  G^{(T)}_{ak} G^{(T)}_{ka} / (G^{(T)}_{aa} G^{(T ∪ {k})}_{aa} G^{(T)}_{kk})`. -/
theorem inv_minorResEntry_self_insert {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) {T : Finset n} {k a : n} (hk : k ∉ T) (ha : a ∉ insert k T) :
    (minorResEntry A z T a a)⁻¹ =
      (minorResEntry A z (insert k T) a a)⁻¹ -
        minorResEntry A z T a k * minorResEntry A z T k a /
          (minorResEntry A z T a a * minorResEntry A z (insert k T) a a *
            minorResEntry A z T k k) := by
  have haT : a ∉ T := fun h ↦ ha (Finset.mem_insert_of_mem h)
  have h1 := minorResEntry_self_ne_zero hA hz haT
  have h2 := minorResEntry_self_ne_zero hA hz ha
  have h3 := minorResEntry_self_ne_zero hA hz hk
  have hins := minorResEntry_insert hA hz hk ha ha
  have hins' : minorResEntry A z T a a * minorResEntry A z T k k =
      minorResEntry A z (insert k T) a a * minorResEntry A z T k k +
        minorResEntry A z T a k * minorResEntry A z T k a := by
    have h := congrArg (· * minorResEntry A z T k k) hins
    simpa only [add_mul, div_mul_cancel₀ _ h3] using h
  field_simp [h1, h2, h3]
  linear_combination -hins'

/-- **Off-diagonal row expansion for general `T`-minor**:
`G^{(T)}_{ab} = - G^{(T)}_{aa} ∑_{k ∉ insert a T} A_{ak} G^{(insert a T)}_{kb}`. -/
theorem minorResEntry_offDiag_row {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    {T : Finset n} {a b : n} (ha : a ∉ T) (hb : b ∉ T) (hab : a ≠ b) :
    minorResEntry A z T a b = -minorResEntry A z T a a *
      ∑ k ∈ Finset.univ.filter (· ∉ insert a T),
        A a k * minorResEntry A z (insert a T) k b := by
  have hb' : b ∉ insert a T := by simp [Finset.mem_insert, hab.symm, hb]
  rw [minorResEntry_of_notMem A z T ha hb, minorResEntry_of_notMem A z T ha ha, minorRes_def]
  have h := offDiag_row_mulVec (isHermitian_minorMatrix hA T) hz ⟨a, ha⟩
    ⟨⟨b, hb⟩, fun heq ↦ hab (congrArg Subtype.val heq).symm⟩
  rw [h]; congr 1
  let e : {x : {y : n // y ∉ T} // x ≠ ⟨a, ha⟩} ≃ {y : n // y ∉ insert a T} :=
    { toFun := fun x ↦ ⟨x.1.1, by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun hxa ↦ x.2 (Subtype.ext hxa), x.1.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, fun hyT ↦ y.2 (Finset.mem_insert_of_mem hyT)⟩,
        fun heq ↦ y.2 ((congrArg Subtype.val heq) ▸ Finset.mem_insert_self a T)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : (minorMatrix A T).submatrix Subtype.val Subtype.val =
      (minorMatrix A (insert a T)).submatrix e e := by ext x y; rfl
  simp only [Matrix.vecMul, dotProduct, Pi.star_apply, hsub,
    inv_sub_smul_one_submatrix_equiv (minorMatrix A (insert a T)) z e, Matrix.submatrix_apply]
  refine Finset.sum_bij (fun x _ ↦ x.1.1)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e x).2⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.ext heq))
    (fun k hk ↦ ⟨e.symm ⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ ?_)
  have hx' : x.1.1 ∉ insert a T := (e x).2
  rw [minorMatrix_apply, minorResEntry_of_notMem A z (insert a T) hx' hb', minorRes_def]
  have hstar : star (A x.1.1 a) = A a x.1.1 := by simpa using hA.apply a x.1.1
  rw [hstar]; rfl

/-- **Schur reciprocal diagonal formula for general `T`-minor**:
`(G^{(T)}_{aa})⁻¹ = A_{aa} - z -
  ∑_{k, l ∉ insert a T} star (A_{ka}) G^{(insert a T)}_{kl} A_{la}`. -/
theorem inv_minorResEntry_self {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0)
    {T : Finset n} {a : n} (ha : a ∉ T) :
    (minorResEntry A z T a a)⁻¹ = A a a - z -
      ∑ k ∈ Finset.univ.filter (· ∉ insert a T),
        ∑ l ∈ Finset.univ.filter (· ∉ insert a T),
          star (A k a) * minorResEntry A z (insert a T) k l * A l a := by
  rw [minorResEntry_of_notMem A z T ha ha, minorRes_def,
    (isHermitian_minorMatrix hA T).inv_inv_sub_smul_one_apply_self (by simpa using hz) ⟨a, ha⟩,
    minorMatrix_apply]
  congr 1
  let e : {x : {y : n // y ∉ T} // x ≠ ⟨a, ha⟩} ≃ {y : n // y ∉ insert a T} :=
    { toFun := fun x ↦ ⟨x.1.1, by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun hxa ↦ x.2 (Subtype.ext hxa), x.1.2⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, fun hyT ↦ y.2 (Finset.mem_insert_of_mem hyT)⟩,
        fun heq ↦ y.2 ((congrArg Subtype.val heq) ▸ Finset.mem_insert_self a T)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsub : (minorMatrix A T).submatrix Subtype.val Subtype.val =
      (minorMatrix A (insert a T)).submatrix e e := by ext x y; rfl
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hsub,
    inv_sub_smul_one_submatrix_equiv (minorMatrix A (insert a T)) z e, Matrix.submatrix_apply,
    Finset.mul_sum]
  refine Finset.sum_bij (fun x _ ↦ x.1.1)
    (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e x).2⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.ext heq))
    (fun k hk ↦ ⟨e.symm ⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ ↦ ?_)
  refine Finset.sum_bij (fun y _ ↦ y.1.1)
    (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e y).2⟩)
    (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.ext heq))
    (fun l hl ↦ ⟨e.symm ⟨l, (Finset.mem_filter.mp hl).2⟩, Finset.mem_univ _, rfl⟩)
    (fun y _ ↦ ?_)
  have hx' : x.1.1 ∉ insert a T := (e x).2
  have hy' : y.1.1 ∉ insert a T := (e y).2
  rw [minorMatrix_apply, minorMatrix_apply, minorResEntry_of_notMem A z (insert a T) hx' hy',
    minorRes_def]
  change star (A x.1.1 a) * ((minorMatrix A (insert a T) - z • 1)⁻¹ (e x) (e y) * A y.1.1 a) =
    star (A x.1.1 a) * (minorMatrix A (insert a T) - z • 1)⁻¹ (e x) (e y) * A y.1.1 a
  ring

/-! #### Ward identities, trace interlacing, and deterministic Schur bounds -/

/-- Column Ward identity `∑ k, ‖G^{(T)}_{kb}‖² = Im G^{(T)}_{bb} / z.im`. -/
theorem sum_norm_minorResEntry_sq_col {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (T : Finset n) {b : n} (hb : b ∉ T) :
    ∑ k : n, ‖minorResEntry A z T k b‖ ^ 2 = (minorResEntry A z T b b).im / z.im := by
  have hward := (isHermitian_minorMatrix hA T).im_star_dotProduct_inv_sub_smul_one_mulVec
    hz.ne' (Pi.single ⟨b, hb⟩ (1 : ℂ))
  have hlhs : (star (Pi.single (⟨b, hb⟩ : {x : n // x ∉ T}) (1 : ℂ)) ⬝ᵥ
      ((minorMatrix A T - z • 1)⁻¹ *ᵥ Pi.single ⟨b, hb⟩ (1 : ℂ))) =
      minorResEntry A z T b b := by
    rw [minorResEntry_of_notMem A z T hb hb, minorRes_def]
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hcol (k : {x : n // x ∉ T}) :
      ((minorMatrix A T - z • 1)⁻¹ *ᵥ Pi.single ⟨b, hb⟩ (1 : ℂ)) k =
        minorResEntry A z T k.1 b := by
    rw [minorResEntry_of_notMem A z T k.2 hb, minorRes_def]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hlhs] at hward
  simp_rw [hcol] at hward
  have hsum : ∑ k : n, ‖minorResEntry A z T k b‖ ^ 2 =
      ∑ k : {x : n // x ∉ T}, ‖minorResEntry A z T k.1 b‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∉ T)))]
    · refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun k _ ↦ ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩) (fun _ _ ↦ rfl)
    · intro k _ hk
      have hkT : k ∈ T := not_not.mp (by simpa using hk)
      simp [minorResEntry_of_mem_left A z hkT b]
  rw [hsum, eq_div_iff hz.ne', mul_comm, ← hward]

/-- Frobenius Ward identity `∑ a, ∑ b, ‖G^{(T)}_{ab}‖² = (∑ b, Im G^{(T)}_{bb}) / z.im`. -/
theorem sum_sum_norm_minorResEntry_sq {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (T : Finset n) :
    ∑ a : n, ∑ b : n, ‖minorResEntry A z T a b‖ ^ 2 =
      (∑ b : n, (minorResEntry A z T b b).im) / z.im := by
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : b ∉ T
  · exact sum_norm_minorResEntry_sq_col hA hz T hb
  · have hbT : b ∈ T := not_not.mp hb
    simp [minorResEntry_of_mem_right A z _ hbT]

/-- General `T`-minor trace interlacing: `‖∑ a, G_{aa} - ∑ a, G^{(T)}_{aa}‖ ≤ |T| / z.im`. -/
theorem norm_sum_minorResEntry_sub_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (T : Finset n) :
    ‖(∑ a : n, (A - z • 1)⁻¹ a a) - ∑ a : n, minorResEntry A z T a a‖ ≤ (T.card : ℝ) / z.im := by
  induction T using Finset.induction with
  | empty =>
    simp only [minorResEntry_empty, sub_self, norm_zero, Finset.card_empty, Nat.cast_zero,
      zero_div, le_refl]
  | insert k S hk ih =>
    have hstep : ‖(∑ a : n, minorResEntry A z S a a) -
        ∑ a : n, minorResEntry A z (insert k S) a a‖ ≤ z.im⁻¹ := by
      have htrS : ∑ a : n, minorResEntry A z S a a = (minorRes A z S).trace := by
        rw [Matrix.trace, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∉ S)))]
        · refine Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun a _ ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
            (fun a ha ↦ by simp [minorResEntry_of_notMem, (Finset.mem_filter.mp ha).2])
        · intro a _ ha
          have haS : a ∈ S := not_not.mp (by simpa using ha)
          simp [minorResEntry_of_mem_left A z haS a]
      have htrIns : ∑ a : n, minorResEntry A z (insert k S) a a =
          (((minorMatrix A S).submatrix Subtype.val Subtype.val :
            Matrix {x : {y : n // y ∉ S} // x ≠ ⟨k, hk⟩}
              {x : {y : n // y ∉ S} // x ≠ ⟨k, hk⟩} ℂ) - z • 1)⁻¹.trace := by
        let e : {x : {y : n // y ∉ S} // x ≠ ⟨k, hk⟩} ≃ {y : n // y ∉ insert k S} :=
          { toFun := fun x ↦ ⟨x.1.1, by
              rw [Finset.mem_insert, not_or]
              exact ⟨fun hxk ↦ x.2 (Subtype.ext hxk), x.1.2⟩⟩
            invFun := fun y ↦ ⟨⟨y.1, fun hyS ↦ y.2 (Finset.mem_insert_of_mem hyS)⟩,
              fun heq ↦ y.2 ((congrArg Subtype.val heq) ▸ Finset.mem_insert_self k S)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hsub : (minorMatrix A S).submatrix Subtype.val Subtype.val =
            (minorMatrix A (insert k S)).submatrix e e := by ext x y; rfl
        rw [hsub, inv_sub_smul_one_submatrix_equiv (minorMatrix A (insert k S)) z e, Matrix.trace]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∉ insert k S)))]
        · refine Finset.sum_bij (fun a ha ↦ e.symm ⟨a, (Finset.mem_filter.mp ha).2⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ heq ↦ congrArg Subtype.val (e.symm.injective heq))
            (fun x _ ↦ ⟨(e x).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e x).2⟩, by simp⟩)
            (fun a ha ↦ by
              have ha' : a ∉ insert k S := (Finset.mem_filter.mp ha).2
              simp [minorResEntry_of_notMem A z (insert k S) ha' ha', minorRes_def])
        · intro a _ ha
          have haI : a ∈ insert k S := not_not.mp (by simpa using ha)
          simp [minorResEntry_of_mem_left A z haI a]
      rw [htrS, htrIns, minorRes_def]
      exact (isHermitian_minorMatrix hA S).norm_trace_inv_sub_smul_one_sub_minor_le hz ⟨k, hk⟩
    have hsplit : (∑ a : n, (A - z • 1)⁻¹ a a) - ∑ a : n, minorResEntry A z (insert k S) a a =
        ((∑ a : n, (A - z • 1)⁻¹ a a) - ∑ a : n, minorResEntry A z S a a) +
          ((∑ a : n, minorResEntry A z S a a) - ∑ a : n, minorResEntry A z (insert k S) a a) := by
      ring
    rw [hsplit, Finset.card_insert_of_notMem hk, Nat.cast_add, Nat.cast_one, add_div, one_div]
    exact (norm_add_le _ _).trans (add_le_add ih hstep)

/-- Deterministic Schur off-diagonal ratio bound `∑_{k ≠ i} ‖G_{ki} G_{ik} / G_{ii}‖ ≤ z.im⁻¹`. -/
theorem sum_norm_div_diag_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (i : n) :
    ∑ k ∈ Finset.univ.erase i,
      ‖(A - z • 1)⁻¹ k i * (A - z • 1)⁻¹ i k / (A - z • 1)⁻¹ i i‖ ≤ z.im⁻¹ := by
  let R := (A - z • 1)⁻¹
  let A' : Matrix {x : n // x ≠ i} {x : n // x ≠ i} ℂ := A.submatrix Subtype.val Subtype.val
  let R' := (A' - z • 1)⁻¹
  let a : {x : n // x ≠ i} → ℂ := fun x ↦ A x.1 i
  have hii_ne : R i i ≠ 0 := by
    have h := minorResEntry_self_ne_zero hA hz.ne' (T := ∅) (a := i) (Finset.notMem_empty i)
    rwa [minorResEntry_empty] at h
  have hterm (k : {x : n // x ≠ i}) :
      ‖R k.1 i * R i k.1 / R i i‖ =
        ‖R i i‖ * (‖(R' *ᵥ a) k‖ * ‖(R'ᴴ *ᵥ a) k‖) := by
    have h1 := offDiag_col_mulVec hA hz.ne' i k
    have h2 := offDiag_row_mulVec hA hz.ne' i k
    have hstar : ‖(star a ᵥ* R') k‖ = ‖(R'ᴴ *ᵥ a) k‖ := by
      have heq : (star a ᵥ* R') k = star ((R'ᴴ *ᵥ a) k) := by
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, star_sum, star_mul,
          Matrix.conjTranspose_apply, mul_comm]
      rw [heq, norm_star]
    change ‖(A - z • 1)⁻¹ k.1 i * (A - z • 1)⁻¹ i k.1 / (A - z • 1)⁻¹ i i‖ = _
    rw [h1, h2]
    have hcancel : (-(R i i) * (R' *ᵥ a) k) * (-(R i i) * (star a ᵥ* R') k) / R i i =
        R i i * ((R' *ᵥ a) k * (star a ᵥ* R') k) := by field_simp [hii_ne]
    rw [hcancel, norm_mul, norm_mul, hstar]
  have hsum_eq : ∑ k ∈ Finset.univ.erase i, ‖R k i * R i k / R i i‖ =
      ‖R i i‖ * ∑ k : {x : n // x ≠ i}, ‖(R' *ᵥ a) k‖ * ‖(R'ᴴ *ᵥ a) k‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp hk).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
      (fun k hk ↦ hterm ⟨k, (Finset.mem_erase.mp hk).1⟩)
  have hamgm : ∑ k : {x : n // x ≠ i}, ‖(R' *ᵥ a) k‖ * ‖(R'ᴴ *ᵥ a) k‖ ≤
      ∑ k : {x : n // x ≠ i}, ‖(R' *ᵥ a) k‖ ^ 2 := by
    have hsym := (hA.submatrix Subtype.val).sum_norm_conjTranspose_inv_sub_smul_one_mulVec_sq
      hz.ne' a
    have hle : ∑ k : {x : n // x ≠ i}, ‖(R' *ᵥ a) k‖ * ‖(R'ᴴ *ᵥ a) k‖ ≤
        ∑ k : {x : n // x ≠ i}, (‖(R' *ᵥ a) k‖ ^ 2 + ‖(R'ᴴ *ᵥ a) k‖ ^ 2) / 2 :=
      Finset.sum_le_sum fun k _ ↦ by
        nlinarith [sq_nonneg (‖(R' *ᵥ a) k‖ - ‖(R'ᴴ *ᵥ a) k‖)]
    rw [← Finset.sum_div, Finset.sum_add_distrib] at hle
    change _ ≤ (∑ k, ‖(R' *ᵥ a) k‖ ^ 2 + ∑ k, ‖(R'ᴴ *ᵥ a) k‖ ^ 2) / 2 at hle
    have hsym' : ∑ k, ‖(R'ᴴ *ᵥ a) k‖ ^ 2 = ∑ k, ‖(R' *ᵥ a) k‖ ^ 2 := hsym
    linarith
  set S : ℝ := 1 + ∑ k : {x : n // x ≠ i}, ‖(R' *ᵥ a) k‖ ^ 2
  have hS_pos : 0 < S := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlow : z.im * S ≤ ‖(R i i)⁻¹‖ :=
    (hA.im_neg_inv_inv_sub_smul_one_apply_self hz.ne' i).symm.trans_le
      ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans_eq (norm_neg _)))
  have hRii_le : ‖R i i‖ ≤ (z.im * S)⁻¹ := by
    rw [norm_inv] at hlow
    exact (le_inv_comm₀ (mul_pos hz hS_pos) (norm_pos_iff.mpr hii_ne)).mp hlow
  calc ∑ k ∈ Finset.univ.erase i, ‖R k i * R i k / R i i‖
      = ‖R i i‖ * ∑ k : {x : n // x ≠ i}, ‖(R' *ᵥ a) k‖ * ‖(R'ᴴ *ᵥ a) k‖ := hsum_eq
    _ ≤ ‖R i i‖ * S :=
        mul_le_mul_of_nonneg_left (hamgm.trans (by linarith)) (norm_nonneg _)
    _ ≤ (z.im * S)⁻¹ * S := mul_le_mul_of_nonneg_right hRii_le hS_pos.le
    _ = z.im⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hS_pos.ne', mul_one]

private lemma norm_quad_inv_sub_smul_one_le {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {z : ℂ} (hz : 0 < z.im) (v : m → ℂ) :
    ‖star v ⬝ᵥ ((B - z • 1)⁻¹ *ᵥ v)‖ ≤ z.im⁻¹ * ∑ x : m, ‖v x‖ ^ 2 := by
  let vx : EuclideanSpace ℂ m := WithLp.toLp 2 v
  let vy : EuclideanSpace ℂ m := WithLp.toLp 2 ((B - z • 1)⁻¹ *ᵥ v)
  have hinner : ⟪vx, vy⟫_ℂ = star v ⬝ᵥ ((B - z • 1)⁻¹ *ᵥ v) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  have hop := hB.l2_opNorm_inv_sub_smul_one_le (z := z) (by simpa using hz.ne')
  rw [RCLike.im_eq_complex_im, abs_of_pos hz] at hop
  have hvy : ‖vy‖ ≤ z.im⁻¹ * ‖vx‖ :=
    (Matrix.l2_opNorm_mulVec (B - z • 1)⁻¹ vx).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  rw [← hinner]
  calc ‖⟪vx, vy⟫_ℂ‖ ≤ ‖vx‖ * ‖vy‖ := norm_inner_le_norm vx vy
    _ ≤ ‖vx‖ * (z.im⁻¹ * ‖vx‖) := mul_le_mul_of_nonneg_left hvy (norm_nonneg _)
    _ = z.im⁻¹ * ‖vx‖ ^ 2 := by ring
    _ = z.im⁻¹ * ∑ x : m, ‖v x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq vx]

private lemma norm_inv_inv_sub_smul_one_apply_self_le {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℂ} (hB : B.IsHermitian) {z : ℂ} (hz : 0 < z.im) (i : m) :
    ‖((B - z • 1)⁻¹ i i)⁻¹‖ ≤ ‖B i i‖ + ‖z‖ + z.im⁻¹ * ∑ x : {a : m // a ≠ i}, ‖B x.1 i‖ ^ 2 := by
  rw [hB.inv_inv_sub_smul_one_apply_self (by simpa using hz.ne') i]
  have hB' : (B.submatrix (Subtype.val : {a : m // a ≠ i} → m) Subtype.val).IsHermitian :=
    hB.submatrix Subtype.val
  have hquad := norm_quad_inv_sub_smul_one_le hB' hz (fun x : {a : m // a ≠ i} ↦ B x.1 i)
  have h1 : ‖B i i - z - star (fun x : {a : m // a ≠ i} ↦ B x.1 i) ⬝ᵥ
      (((B.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
        fun x : {a : m // a ≠ i} ↦ B x.1 i)‖ ≤
      ‖B i i - z‖ + ‖star (fun x : {a : m // a ≠ i} ↦ B x.1 i) ⬝ᵥ
      (((B.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℂ) - z • 1)⁻¹ *ᵥ
        fun x : {a : m // a ≠ i} ↦ B x.1 i)‖ := norm_sub_le _ _
  have h2 : ‖B i i - z‖ ≤ ‖B i i‖ + ‖z‖ := norm_sub_le _ _
  linarith

/-- Worst-case deterministic upper bound on `‖(G^{(T)}_{aa})⁻¹‖` for polynomial `L^q` control. -/
theorem norm_inv_minorResEntry_self_le {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) {T : Finset n} {a : n} (ha : a ∉ T) :
    ‖(minorResEntry A z T a a)⁻¹‖ ≤ ‖A a a‖ + ‖z‖ + z.im⁻¹ * ∑ k : n, ‖A k a‖ ^ 2 := by
  rw [minorResEntry_of_notMem A z T ha ha, minorRes_def]
  have hbase := norm_inv_inv_sub_smul_one_apply_self_le (isHermitian_minorMatrix hA T) hz ⟨a, ha⟩
  rw [minorMatrix_apply] at hbase
  have hsum_le : ∑ x : {x : {y : n // y ∉ T} // x ≠ ⟨a, ha⟩},
      ‖minorMatrix A T x.1 ⟨a, ha⟩‖ ^ 2 ≤ ∑ k : n, ‖A k a‖ ^ 2 := by
    have hinj : Function.Injective
        (fun x : {x : {y : n // y ∉ T} // x ≠ ⟨a, ha⟩} ↦ x.1.1) :=
      fun _ _ h ↦ Subtype.ext (Subtype.ext h)
    have hmap := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k : n ↦ ‖A k a‖ ^ 2)
      (Finset.subset_univ
        (Finset.univ.map ⟨fun x : {x : {y : n // y ∉ T} // x ≠ ⟨a, ha⟩} ↦ x.1.1, hinj⟩))
      (fun _ _ _ ↦ sq_nonneg _)
    simpa only [Finset.sum_map, Function.Embedding.coeFn_mk, minorMatrix_apply] using hmap
  exact hbase.trans (by linarith [mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hz.le)])

/-- **Inductive `T`-minor resolvent bound propagation**: if diagonal entries satisfy `‖G_{aa}‖ ≥ c₀`
and off-diagonal entries satisfy `‖G_{ab}‖ ≤ Φ` with `2 ^ |T| * Φ ≤ c₀ / 4`, then all off-diagonal
`T`-minor entries are `≤ 2 ^ |T| * Φ` and diagonal `T`-minor shifts are
`≤ (4^|T| - 1) * 2Φ²/c₀`. -/
theorem minorResEntry_bounds_of_base {A : Matrix n n ℂ} (hA : A.IsHermitian) {z : ℂ}
    (hz : z.im ≠ 0) {c₀ Φ : ℝ} (hc₀ : 0 < c₀) (hΦ : 0 ≤ Φ)
    (hdiag : ∀ a : n, c₀ ≤ ‖(A - z • 1)⁻¹ a a‖)
    (hoff : ∀ a b : n, a ≠ b → ‖(A - z • 1)⁻¹ a b‖ ≤ Φ)
    (T : Finset n) (hsmall : (2 : ℝ) ^ T.card * Φ ≤ c₀ / 4) :
    (∀ a b : n, a ∉ T → b ∉ T → a ≠ b → ‖minorResEntry A z T a b‖ ≤ (2 : ℝ) ^ T.card * Φ) ∧
    (∀ a : n, a ∉ T →
      ‖minorResEntry A z T a a - (A - z • 1)⁻¹ a a‖ ≤
        ((4 : ℝ) ^ T.card - 1) * (2 * Φ ^ 2 / c₀)) ∧
    (∀ a : n, a ∉ T → c₀ / 2 ≤ ‖minorResEntry A z T a a‖) := by
  induction T using Finset.induction with
  | empty =>
    refine ⟨fun a b _ _ hab ↦ by
        rw [minorResEntry_empty, Finset.card_empty, pow_zero, one_mul]; exact hoff a b hab,
      fun a _ ↦ by
        rw [minorResEntry_empty, sub_self, norm_zero, Finset.card_empty, pow_zero, sub_self,
          zero_mul],
      fun a _ ↦ by rw [minorResEntry_empty]; linarith [hdiag a]⟩
  | insert r S hr ih =>
    have hcard : (insert r S).card = S.card + 1 := Finset.card_insert_of_notMem hr
    rw [hcard, pow_succ] at hsmall
    have hsmallS : (2 : ℝ) ^ S.card * Φ ≤ c₀ / 8 := by linarith
    obtain ⟨ih_off, ih_shift, ih_diag⟩ := ih (by linarith)
    have hrr_ge : c₀ / 2 ≤ ‖minorResEntry A z S r r‖ := ih_diag r hr
    have hrr_pos : 0 < ‖minorResEntry A z S r r‖ := lt_of_lt_of_le (by linarith) hrr_ge
    have hoff_step : ∀ a b : n, a ∉ insert r S → b ∉ insert r S → a ≠ b →
        ‖minorResEntry A z (insert r S) a b‖ ≤ (2 : ℝ) ^ (insert r S).card * Φ := by
      intro a b ha hb hab
      have haS : a ∉ S := fun h ↦ ha (Finset.mem_insert_of_mem h)
      have hbS : b ∉ S := fun h ↦ hb (Finset.mem_insert_of_mem h)
      have har : a ≠ r := fun h ↦ ha (h ▸ Finset.mem_insert_self r S)
      have hrb : r ≠ b := fun h ↦ hb (h ▸ Finset.mem_insert_self r S)
      have hins := minorResEntry_insert hA hz hr ha hb
      have hsub : minorResEntry A z (insert r S) a b =
          minorResEntry A z S a b -
            minorResEntry A z S a r * minorResEntry A z S r b / minorResEntry A z S r r := by
        linear_combination -hins
      rw [hsub, hcard, pow_succ]
      have hnum : ‖minorResEntry A z S a r * minorResEntry A z S r b‖ ≤
          ((2 : ℝ) ^ S.card * Φ) * ((2 : ℝ) ^ S.card * Φ) := by
        rw [norm_mul]
        exact mul_le_mul (ih_off a r haS hr har) (ih_off r b hr hbS hrb) (norm_nonneg _)
          (by positivity)
      have hdiv : ‖minorResEntry A z S a r * minorResEntry A z S r b / minorResEntry A z S r r‖ ≤
          ((2 : ℝ) ^ S.card * Φ) * ((2 : ℝ) ^ S.card * Φ) / (c₀ / 2) := by
        rw [norm_div]
        exact div_le_div₀ (by positivity) hnum (by linarith) hrr_ge
      have hfrac : ((2 : ℝ) ^ S.card * Φ) * ((2 : ℝ) ^ S.card * Φ) / (c₀ / 2) ≤
          (2 : ℝ) ^ S.card * Φ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ S.card * Φ by positivity]
      exact (norm_sub_le _ _).trans (by linarith [ih_off a b haS hbS hab, hdiv, hfrac])
    have hshift_step : ∀ a : n, a ∉ insert r S →
        ‖minorResEntry A z (insert r S) a a - (A - z • 1)⁻¹ a a‖ ≤
          ((4 : ℝ) ^ (insert r S).card - 1) * (2 * Φ ^ 2 / c₀) := by
      intro a ha
      have haS : a ∉ S := fun h ↦ ha (Finset.mem_insert_of_mem h)
      have har : a ≠ r := fun h ↦ ha (h ▸ Finset.mem_insert_self r S)
      have hins := minorResEntry_insert hA hz hr ha ha
      have hsub : minorResEntry A z (insert r S) a a - (A - z • 1)⁻¹ a a =
          (minorResEntry A z S a a - (A - z • 1)⁻¹ a a) -
            minorResEntry A z S a r * minorResEntry A z S r a / minorResEntry A z S r r := by
        linear_combination -hins
      rw [hsub, hcard, pow_succ]
      have hdiv : ‖minorResEntry A z S a r * minorResEntry A z S r a / minorResEntry A z S r r‖ ≤
          (4 : ℝ) ^ S.card * (2 * Φ ^ 2 / c₀) := by
        rw [norm_div, norm_mul]
        have hnum : ‖minorResEntry A z S a r‖ * ‖minorResEntry A z S r a‖ ≤
            ((2 : ℝ) ^ S.card * Φ) ^ 2 := by
          rw [sq]
          exact mul_le_mul (ih_off a r haS hr har) (ih_off r a hr haS har.symm)
            (norm_nonneg _) (by positivity)
        have hle := div_le_div₀ (by positivity) hnum (by linarith) hrr_ge
        have heq : ((2 : ℝ) ^ S.card * Φ) ^ 2 / (c₀ / 2) = (4 : ℝ) ^ S.card * (2 * Φ ^ 2 / c₀) := by
          rw [mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
          ring
        exact hle.trans_eq heq
      have h4_ge : (1 : ℝ) ≤ (4 : ℝ) ^ S.card := one_le_pow₀ (by norm_num)
      have hcoeff : ((4 : ℝ) ^ S.card - 1) + (4 : ℝ) ^ S.card ≤ (4 : ℝ) ^ S.card * 4 - 1 := by
        linarith
      calc ‖(minorResEntry A z S a a - (A - z • 1)⁻¹ a a) -
              minorResEntry A z S a r * minorResEntry A z S r a / minorResEntry A z S r r‖
          ≤ ‖minorResEntry A z S a a - (A - z • 1)⁻¹ a a‖ +
              ‖minorResEntry A z S a r * minorResEntry A z S r a / minorResEntry A z S r r‖ :=
            norm_sub_le _ _
        _ ≤ ((4 : ℝ) ^ S.card - 1) * (2 * Φ ^ 2 / c₀) + (4 : ℝ) ^ S.card * (2 * Φ ^ 2 / c₀) :=
            add_le_add (ih_shift a haS) hdiv
        _ = (((4 : ℝ) ^ S.card - 1) + (4 : ℝ) ^ S.card) * (2 * Φ ^ 2 / c₀) := by ring
        _ ≤ ((4 : ℝ) ^ S.card * 4 - 1) * (2 * Φ ^ 2 / c₀) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
    refine ⟨hoff_step, hshift_step, fun a ha ↦ ?_⟩
    have hsh := hshift_step a ha
    have h4_le : ((4 : ℝ) ^ (insert r S).card - 1) * (2 * Φ ^ 2 / c₀) ≤ c₀ / 8 := by
      have hpow : (4 : ℝ) ^ (insert r S).card * Φ ^ 2 = ((2 : ℝ) ^ (insert r S).card * Φ) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have h2sm : (2 : ℝ) ^ (insert r S).card * Φ ≤ c₀ / 4 := by rwa [hcard, pow_succ]
      have hsq : ((2 : ℝ) ^ (insert r S).card * Φ) ^ 2 ≤ (c₀ / 4) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2sm 2
      have hsub : ((4 : ℝ) ^ (insert r S).card - 1) * (2 * Φ ^ 2 / c₀) ≤
          (4 : ℝ) ^ (insert r S).card * (2 * Φ ^ 2 / c₀) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hrw : (4 : ℝ) ^ (insert r S).card * (2 * Φ ^ 2 / c₀) =
          2 * ((2 : ℝ) ^ (insert r S).card * Φ) ^ 2 / c₀ := by rw [← hpow]; ring
      rw [hrw] at hsub
      have hfin : 2 * ((2 : ℝ) ^ (insert r S).card * Φ) ^ 2 / c₀ ≤ c₀ / 8 := by
        rw [div_le_iff₀ hc₀]; nlinarith
      exact hsub.trans hfin
    have hrev := norm_sub_norm_le ((A - z • 1)⁻¹ a a) (minorResEntry A z (insert r S) a a)
    rw [norm_sub_rev] at hrev
    linarith [hdiag a]

end MinorResolvent

end ProbabilityTheory
end
