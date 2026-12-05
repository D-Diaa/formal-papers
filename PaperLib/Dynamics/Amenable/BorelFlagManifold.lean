module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Instances.Real.Lemmas

public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
public import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Iwasawa Decomposition and the Full Flag Manifold of `SL(3, ℝ)`

This module constructs the upper-triangular Borel subgroup `borelSubgroup` of
`Matrix.SpecialLinearGroup (Fin 3) ℝ`, establishes the continuous Gram–Schmidt Iwasawa
decomposition `SL(3, ℝ) = SO(3, ℝ) · B_+` together with its uniqueness and the four-element sign
factorization `borelSubgroup = F₄ · B_+`, and equips the full flag quotient
`SL(3, ℝ) ⧸ borelSubgroup` (and its nominal carrier `BorelFlagManifold`) with its compact
Hausdorff topology and continuous actions of `SL(3, ℝ)` and `SL(3, ℤ)`.

## Main declarations

* `Matrix.SpecialLinearGroup.borelSubgroup`, `Matrix.SpecialLinearGroup.mem_borelSubgroup_iff`,
  `Matrix.SpecialLinearGroup.isClosed_borelSubgroup`:
  the closed upper-triangular Borel subgroup of `SL(3, ℝ)`.
* `Matrix.SpecialLinearGroup.specialOrthogonalSubgroup`,
  `Matrix.SpecialLinearGroup.posBorelSubgroup`,
  `Matrix.SpecialLinearGroup.borelOrthogonalSubgroup`:
  `SO(3, ℝ)`, positive-diagonal Borel `B_+`, and the 4-element sign group `F₄`.
* `Matrix.SpecialLinearGroup.iwasawaSO`, `Matrix.SpecialLinearGroup.iwasawaPosBorel`,
  `Matrix.SpecialLinearGroup.iwasawaSO_mul_iwasawaPosBorel`,
  `Matrix.SpecialLinearGroup.iwasawa_unique`, `Matrix.SpecialLinearGroup.continuous_iwasawaSO`,
  `Matrix.SpecialLinearGroup.continuous_iwasawaPosBorel`:
  explicit continuous `3 × 3` Gram–Schmidt Iwasawa decomposition and its uniqueness.
* `Matrix.SpecialLinearGroup.BorelFlagManifold`,
  `Matrix.SpecialLinearGroup.borelFlagManifoldHomeomorph`,
  `Matrix.SpecialLinearGroup.borelFlagMulActionInt`:
  compact Hausdorff full flag manifold with continuous actions of `SL(3, ℝ)` and `SL(3, ℤ)`.
-/

public section

noncomputable section

open Filter Finset Function Set
open scoped Pointwise Topology

namespace Matrix.SpecialLinearGroup

/-! ### 1. Upper-triangular Borel, positive Borel, and orthogonal subgroups of `SL(3, ℝ)` -/

private lemma upperTri_one : ∀ i j : Fin 3, j < i →
    ((1 : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j = 0 := by
  intro i j hij; simp [ne_of_gt hij]

private lemma upperTri_mul {a b : Matrix (Fin 3) (Fin 3) ℝ}
    (ha : ∀ i j : Fin 3, j < i → a i j = 0) (hb : ∀ i j : Fin 3, j < i → b i j = 0) :
    ∀ i j : Fin 3, j < i → (a * b) i j = 0 := by
  intro i j hij; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases lt_or_ge k i with hki | hik <;> [simp [ha i k hki]; simp [hb k j (lt_of_lt_of_le hij hik)]]

private lemma upperTri_diag_mul {a b : Matrix (Fin 3) (Fin 3) ℝ}
    (ha : ∀ i j : Fin 3, j < i → a i j = 0) (hb : ∀ i j : Fin 3, j < i → b i j = 0) (i : Fin 3) :
    (a * b) i i = a i i * b i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki; rcases lt_or_gt_of_ne hki with h | h <;> [simp [ha i k h]; simp [hb k i h]]
  · simp

private lemma upperTri_det {a : Matrix (Fin 3) (Fin 3) ℝ}
    (ha : ∀ i j : Fin 3, j < i → a i j = 0) : a.det = a 0 0 * a 1 1 * a 2 2 := by
  rw [Matrix.det_fin_three, ha 1 0 (by decide), ha 2 0 (by decide), ha 2 1 (by decide)]; ring

private lemma upperTri_inv (g : SpecialLinearGroup (Fin 3) ℝ)
    (hg : ∀ i j : Fin 3, j < i → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0) :
    ∀ i j : Fin 3, j < i →
      ((g⁻¹ : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i j = 0 := by
  have h10 := hg 1 0 (by decide); have h20 := hg 2 0 (by decide); have h21 := hg 2 1 (by decide)
  intro i j hij; rw [coe_inv, Matrix.adjugate_fin_three]; fin_cases i <;> fin_cases j <;> simp_all

/-- The **Borel subgroup** of upper-triangular matrices inside `SL(3, ℝ)`. -/
def borelSubgroup : Subgroup (SpecialLinearGroup (Fin 3) ℝ) where
  carrier := {g : SpecialLinearGroup (Fin 3) ℝ |
    ∀ i j : Fin 3, j < i → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0}
  one_mem' := upperTri_one
  mul_mem' ha hb := upperTri_mul ha hb
  inv_mem' hg := upperTri_inv _ hg

/-- Definitional carrier characterization of `Matrix.SpecialLinearGroup.borelSubgroup`. -/
theorem borelSubgroup_def : (borelSubgroup : Set (SpecialLinearGroup (Fin 3) ℝ)) =
    {g : SpecialLinearGroup (Fin 3) ℝ |
      ∀ i j : Fin 3, j < i → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0} := (rfl)

/-- Membership in `borelSubgroup` is vanishing of all strictly lower-triangular entries. -/
@[simp, grind =]
theorem mem_borelSubgroup_iff {g : SpecialLinearGroup (Fin 3) ℝ} :
    g ∈ borelSubgroup ↔ ∀ i j : Fin 3, j < i → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0 := Iff.rfl

/-- The Borel subgroup `borelSubgroup` is a closed subset of `SL(3, ℝ)`. -/
theorem isClosed_borelSubgroup :
    IsClosed (borelSubgroup : Set (SpecialLinearGroup (Fin 3) ℝ)) := by
  have heq : (borelSubgroup : Set (SpecialLinearGroup (Fin 3) ℝ)) = ⋂ i : Fin 3, ⋂ j : Fin 3,
      ⋂ (_ : j < i),
        {g : SpecialLinearGroup (Fin 3) ℝ | (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0} := by
    ext g; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_subtype_val.matrix_elem i j) continuous_const

/-- The **positive Borel subgroup** `B_+` of upper-triangular matrices with positive diagonal. -/
def posBorelSubgroup : Subgroup (SpecialLinearGroup (Fin 3) ℝ) where
  carrier := {g | g ∈ borelSubgroup ∧ ∀ i : Fin 3, 0 < (g : Matrix (Fin 3) (Fin 3) ℝ) i i}
  one_mem' := ⟨borelSubgroup.one_mem, fun _ ↦ by simp⟩
  mul_mem' {a b} ha hb := ⟨borelSubgroup.mul_mem ha.1 hb.1, fun i ↦ by
    rw [coe_mul, upperTri_diag_mul ha.1 hb.1 i]; exact mul_pos (ha.2 i) (hb.2 i)⟩
  inv_mem' {a} ha := by
    have hinv := borelSubgroup.inv_mem ha.1
    refine ⟨hinv, fun i ↦ ?_⟩
    have h1 : ((a * a⁻¹ : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) i i = 1 := by
      simp
    rw [coe_mul, upperTri_diag_mul ha.1 hinv i] at h1
    exact pos_of_mul_pos_right (h1.symm ▸ zero_lt_one) (ha.2 i).le

/-- Definitional carrier characterization of `Matrix.SpecialLinearGroup.posBorelSubgroup`. -/
theorem posBorelSubgroup_def : (posBorelSubgroup : Set (SpecialLinearGroup (Fin 3) ℝ)) =
    {g | g ∈ borelSubgroup ∧ ∀ i : Fin 3, 0 < (g : Matrix (Fin 3) (Fin 3) ℝ) i i} := (rfl)

/-- Membership characterization for `Matrix.SpecialLinearGroup.posBorelSubgroup`. -/
@[simp, grind =]
theorem mem_posBorelSubgroup_iff {g : SpecialLinearGroup (Fin 3) ℝ} :
    g ∈ posBorelSubgroup ↔
      g ∈ borelSubgroup ∧ ∀ i : Fin 3, 0 < (g : Matrix (Fin 3) (Fin 3) ℝ) i i := Iff.rfl

/-- `posBorelSubgroup` is contained in `borelSubgroup`. -/
theorem posBorelSubgroup_le_borelSubgroup : posBorelSubgroup ≤ borelSubgroup := fun _ hg ↦ hg.1

private lemma coe_inv_eq_transpose_of_transpose_mul_self {g : SpecialLinearGroup (Fin 3) ℝ}
    (hg : (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (g : Matrix (Fin 3) (Fin 3) ℝ) = 1) :
    ((g⁻¹ : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := g
  let B : Matrix (Fin 3) (Fin 3) ℝ := (g⁻¹ : SpecialLinearGroup (Fin 3) ℝ)
  have hBA : B * A = 1 := by
    change ((g⁻¹ : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
      (g : Matrix (Fin 3) (Fin 3) ℝ) = 1
    rw [← coe_mul, inv_mul_cancel, coe_one]
  change B = Aᵀ
  calc B = B * (A * Aᵀ) := by rw [mul_eq_one_comm.mpr hg, mul_one]
    _ = (B * A) * Aᵀ := by rw [Matrix.mul_assoc]
    _ = Aᵀ := by rw [hBA, one_mul]

/-- The **special orthogonal subgroup** `SO(3, ℝ)` realized inside `SL(3, ℝ)` as
`{g | gᵀ * g = 1}`. -/
def specialOrthogonalSubgroup : Subgroup (SpecialLinearGroup (Fin 3) ℝ) where
  carrier := {g : SpecialLinearGroup (Fin 3) ℝ |
    (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (g : Matrix (Fin 3) (Fin 3) ℝ) = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    let A : Matrix (Fin 3) (Fin 3) ℝ := a; let B : Matrix (Fin 3) (Fin 3) ℝ := b
    change (A * B)ᵀ * (A * B) = 1
    calc (A * B)ᵀ * (A * B) = Bᵀ * (Aᵀ * A) * B := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, Matrix.mul_assoc Bᵀ]
      _ = 1 := by rw [ha, mul_one, hb]
  inv_mem' {a} ha := by
    change ((a⁻¹ : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
      ((a⁻¹ : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = 1
    rw [coe_inv_eq_transpose_of_transpose_mul_self ha, Matrix.transpose_transpose,
      mul_eq_one_comm.mpr ha]

/-- Definitional carrier of `Matrix.SpecialLinearGroup.specialOrthogonalSubgroup`. -/
theorem specialOrthogonalSubgroup_def :
    (specialOrthogonalSubgroup : Set (SpecialLinearGroup (Fin 3) ℝ)) =
      {g : SpecialLinearGroup (Fin 3) ℝ |
        (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (g : Matrix (Fin 3) (Fin 3) ℝ) = 1} := (rfl)

/-- Membership characterization for `Matrix.SpecialLinearGroup.specialOrthogonalSubgroup`. -/
@[simp, grind =]
theorem mem_specialOrthogonalSubgroup_iff {g : SpecialLinearGroup (Fin 3) ℝ} :
    g ∈ specialOrthogonalSubgroup ↔
      (g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (g : Matrix (Fin 3) (Fin 3) ℝ) = 1 := Iff.rfl

/-- Compatibility with `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem coe_mem_specialOrthogonalGroup_iff {g : SpecialLinearGroup (Fin 3) ℝ} :
    (g : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ↔
      g ∈ specialOrthogonalSubgroup := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff',
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    mem_specialOrthogonalSubgroup_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, g.2⟩⟩

/-- Canonical homeomorphism between `specialOrthogonalSubgroup` and `SO(3, ℝ)`. -/
def specialOrthogonalHomeomorph :
    specialOrthogonalSubgroup ≃ₜ Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun k := ⟨(k.1 : Matrix (Fin 3) (Fin 3) ℝ), coe_mem_specialOrthogonalGroup_iff.mpr k.2⟩
  invFun k := ⟨⟨k.1, (Matrix.mem_specialUnitaryGroup_iff.mp k.2).2⟩,
    coe_mem_specialOrthogonalGroup_iff.mp k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
    (continuous_subtype_val : Continuous (Subtype.val : specialOrthogonalSubgroup → _))) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_subtype_val :
      Continuous (Subtype.val : Matrix.specialOrthogonalGroup (Fin 3) ℝ → _)) _) _

/-- `specialOrthogonalSubgroup` is a compact topological space. -/
instance instCompactSpaceSpecialOrthogonalSubgroup : CompactSpace specialOrthogonalSubgroup :=
  specialOrthogonalHomeomorph.symm.compactSpace

/-- The four-element diagonal sign subgroup `F₄ = SO(3, ℝ) ⊓ borelSubgroup`. -/
def borelOrthogonalSubgroup : Subgroup (SpecialLinearGroup (Fin 3) ℝ) :=
  specialOrthogonalSubgroup ⊓ borelSubgroup

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.borelOrthogonalSubgroup`. -/
theorem borelOrthogonalSubgroup_def :
    borelOrthogonalSubgroup = specialOrthogonalSubgroup ⊓ borelSubgroup := (rfl)

/-- Membership characterization for `Matrix.SpecialLinearGroup.borelOrthogonalSubgroup`. -/
@[simp, grind =]
theorem mem_borelOrthogonalSubgroup_iff {g : SpecialLinearGroup (Fin 3) ℝ} :
    g ∈ borelOrthogonalSubgroup ↔ g ∈ specialOrthogonalSubgroup ∧ g ∈ borelSubgroup := Iff.rfl

/-- Every element of `borelOrthogonalSubgroup` is diagonal with diagonal entries in `{1, -1}`. -/
theorem mem_borelOrthogonalSubgroup_iff_isDiag_pm_one {g : SpecialLinearGroup (Fin 3) ℝ} :
    g ∈ borelOrthogonalSubgroup ↔
      (∀ i j : Fin 3, i ≠ j → (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0) ∧
        ∀ i : Fin 3, (g : Matrix (Fin 3) (Fin 3) ℝ) i i = 1 ∨
          (g : Matrix (Fin 3) (Fin 3) ℝ) i i = -1 := by
  constructor
  · rintro ⟨horth, hbor⟩
    have hinv_bor := borelSubgroup.inv_mem hbor
    have hoff (i j : Fin 3) (hij : i ≠ j) : (g : Matrix (Fin 3) (Fin 3) ℝ) i j = 0 := by
      rcases lt_or_gt_of_ne hij with hij' | hji
      · have ht := hinv_bor j i hij'
        rwa [coe_inv_eq_transpose_of_transpose_mul_self horth, Matrix.transpose_apply] at ht
      · exact hbor i j hji
    refine ⟨hoff, fun i ↦ ?_⟩
    have hdiag : ((g : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (g : Matrix (Fin 3) (Fin 3) ℝ)) i i = 1 := by
      rw [horth, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at hdiag
    · rw [Matrix.transpose_apply, ← sq] at hdiag; exact sq_eq_one_iff.mp hdiag
    · intro k _ hki; rw [Matrix.transpose_apply, hoff k i hki, zero_mul]
    · simp
  · rintro ⟨hoff, hpm⟩
    refine ⟨?_, fun i j hij ↦ hoff i j (ne_of_gt hij)⟩
    ext i j; rw [Matrix.mul_apply]; by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, Finset.sum_eq_single i]
      · rw [Matrix.transpose_apply]; rcases hpm i with h1 | hm1 <;> [simp [h1]; simp [hm1]]
      · intro k _ hki; rw [Matrix.transpose_apply, hoff k i hki, zero_mul]
      · simp
    · rw [Matrix.one_apply_ne hij]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Matrix.transpose_apply]
      by_cases hki : k = i
      · subst hki; rw [hoff k j hij, mul_zero]
      · rw [hoff k i hki, zero_mul]

/-- The intersection of `borelOrthogonalSubgroup` and `posBorelSubgroup` is trivial. -/
theorem inf_borelOrthogonalSubgroup_posBorelSubgroup :
    borelOrthogonalSubgroup ⊓ posBorelSubgroup = ⊥ := by
  rw [eq_bot_iff]; intro g ⟨hF, hpos⟩
  obtain ⟨hoff, hpm⟩ := mem_borelOrthogonalSubgroup_iff_isDiag_pm_one.mp hF
  ext i j; by_cases hij : i = j
  · subst hij; rw [coe_one, Matrix.one_apply_eq]
    rcases hpm i with h1 | hm1
    · exact h1
    · exfalso; linarith [hpos.2 i]
  · rw [coe_one, Matrix.one_apply_ne hij]; exact hoff i j hij

/-- Explicit parameterization of the four diagonal sign matrices in `borelOrthogonalSubgroup`. -/
def borelSignEquiv : (Bool × Bool) ≃ borelOrthogonalSubgroup where
  toFun p :=
    let ε₀ : ℝ := if p.1 then -1 else 1; let ε₁ : ℝ := if p.2 then -1 else 1
    ⟨⟨Matrix.diagonal ![ε₀, ε₁, ε₀ * ε₁], by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      rcases p with ⟨_ | _, _ | _⟩ <;> norm_num [ε₀, ε₁]⟩,
      mem_borelOrthogonalSubgroup_iff_isDiag_pm_one.mpr
        ⟨fun i j hij ↦ Matrix.diagonal_apply_ne _ hij, fun i ↦ by
          fin_cases i <;> rcases p with ⟨_ | _, _ | _⟩ <;> simp [ε₀, ε₁]⟩⟩
  invFun d := (decide ((d.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 < 0),
    decide ((d.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 < 0))
  left_inv p := by rcases p with ⟨_ | _, _ | _⟩ <;> simp
  right_inv d := by
    obtain ⟨hoff, hpm⟩ := mem_borelOrthogonalSubgroup_iff_isDiag_pm_one.mp d.2
    have hdet : (d.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 * (d.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 *
        (d.1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := by rw [← upperTri_det d.2.2, d.1.2]
    ext i j; by_cases hij : i = j
    · subst hij; have h0 := hpm 0; have h1 := hpm 1; have h2 := hpm 2; fin_cases i
      · rcases h0 with h0' | h0' <;> simp [h0']
      · rcases h1 with h1' | h1' <;> simp [h1']
      · rcases h0 with h0' | h0' <;> rcases h1 with h1' | h1' <;>
          rcases h2 with h2' | h2' <;> simp_all
    · simp [hoff i j hij, Matrix.diagonal_apply_ne _ hij]

/-- Finite-type instance on the four-element sign subgroup `borelOrthogonalSubgroup`. -/
instance instFintypeBorelOrthogonalSubgroup : Fintype borelOrthogonalSubgroup :=
  Fintype.ofEquiv (Bool × Bool) borelSignEquiv

/-- `borelOrthogonalSubgroup` has cardinality `4`. -/
@[simp]
theorem card_borelOrthogonalSubgroup : Fintype.card borelOrthogonalSubgroup = 4 := by
  rw [← Fintype.card_congr borelSignEquiv]; decide

private def realSignUnit (x : ℝ) : ℝ := if 0 < x then 1 else -1

private lemma realSignUnit_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    realSignUnit (x * y) = realSignUnit x * realSignUnit y := by
  dsimp only [realSignUnit]
  rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
  · simp [not_lt.mpr hx'.le, not_lt.mpr hy'.le, mul_pos_of_neg_of_neg hx' hy']
  · simp [not_lt.mpr hx'.le, hy', not_lt.mpr (mul_neg_of_neg_of_pos hx' hy').le]
  · simp [hx', not_lt.mpr hy'.le, not_lt.mpr (mul_neg_of_pos_of_neg hx' hy').le]
  · simp [hx', hy', mul_pos hx' hy']

private lemma realSignUnit_mul_self_pos {x : ℝ} (hx : x ≠ 0) : 0 < realSignUnit x * x := by
  dsimp only [realSignUnit]
  rcases lt_or_gt_of_ne hx with hx' | hx'
  · simp [not_lt.mpr hx'.le]; linarith
  · simp [hx']

private lemma upperTri_diag_ne_zero (p : borelSubgroup) (i : Fin 3) :
    (p.1 : Matrix (Fin 3) (Fin 3) ℝ) i i ≠ 0 := by
  have hdet : (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 * (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 *
      (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := by rw [← upperTri_det p.2, p.1.2]
  fin_cases i <;> intro h0 <;> simp_all

/-- Group homomorphism `borelSubgroup →* borelOrthogonalSubgroup` extracting diagonal signs. -/
def borelSignHom : borelSubgroup →* borelOrthogonalSubgroup where
  toFun p :=
    have hdet : (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 * (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 *
        (p.1 : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := by rw [← upperTri_det p.2, p.1.2]
    have hne := upperTri_diag_ne_zero p
    ⟨⟨Matrix.diagonal fun i ↦ realSignUnit ((p.1 : Matrix (Fin 3) (Fin 3) ℝ) i i), by
      rw [Matrix.det_diagonal, Fin.prod_univ_three, ← realSignUnit_mul (hne 0) (hne 1),
        ← realSignUnit_mul (mul_ne_zero (hne 0) (hne 1)) (hne 2), hdet]; simp [realSignUnit]⟩,
      mem_borelOrthogonalSubgroup_iff_isDiag_pm_one.mpr
        ⟨fun i j hij ↦ Matrix.diagonal_apply_ne _ hij, fun i ↦ by
          change Matrix.diagonal (fun k ↦ realSignUnit ((p.1 : Matrix (Fin 3) (Fin 3) ℝ) k k)) i i =
              1 ∨
            Matrix.diagonal (fun k ↦ realSignUnit ((p.1 : Matrix (Fin 3) (Fin 3) ℝ) k k)) i i = -1
          rw [Matrix.diagonal_apply_eq]; dsimp only [realSignUnit]; split_ifs <;> simp⟩⟩
  map_one' := by
    ext i j; by_cases hij : i = j
    · subst hij; change Matrix.diagonal _ i i = (1 : Matrix (Fin 3) (Fin 3) ℝ) i i
      simp [realSignUnit]
    · change Matrix.diagonal _ i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
      simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  map_mul' p q := by
    ext i j
    change Matrix.diagonal (fun k ↦ realSignUnit (((p.1 * q.1 : SpecialLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) k k)) i j =
      (Matrix.diagonal (fun k ↦ realSignUnit ((p.1 : Matrix (Fin 3) (Fin 3) ℝ) k k)) *
        Matrix.diagonal (fun k ↦ realSignUnit ((q.1 : Matrix (Fin 3) (Fin 3) ℝ) k k))) i j
    rw [Matrix.diagonal_mul_diagonal]; by_cases hij : i = j
    · subst hij; simp [upperTri_diag_mul p.2 q.2 i,
        realSignUnit_mul (upperTri_diag_ne_zero p i) (upperTri_diag_ne_zero q i)]
    · simp [Matrix.diagonal_apply_ne _ hij]

private lemma borelSignHom_apply_diag (p : borelSubgroup) (i : Fin 3) :
    (((borelSignHom p : borelOrthogonalSubgroup) : SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) i i = realSignUnit ((p.1 : Matrix (Fin 3) (Fin 3) ℝ) i i) :=
  Matrix.diagonal_apply_eq _ i

private lemma borelSignHom_eq_one_of_mem_posBorel {b : SpecialLinearGroup (Fin 3) ℝ}
    (hb : b ∈ posBorelSubgroup) : borelSignHom ⟨b, hb.1⟩ = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij
    change (((borelSignHom ⟨b, hb.1⟩ : borelOrthogonalSubgroup) : SpecialLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) i i = (1 : Matrix (Fin 3) (Fin 3) ℝ) i i
    rw [borelSignHom_apply_diag]; simp [realSignUnit, hb.2 i]
  · change Matrix.diagonal _ i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

private lemma inv_borelSignHom_mul_mem_posBorel (p : borelSubgroup) :
    ((borelSignHom p : borelOrthogonalSubgroup) : SpecialLinearGroup (Fin 3) ℝ)⁻¹ * p.1 ∈
      posBorelSubgroup := by
  have hF := (borelSignHom p).2; have hinv_bor := borelSubgroup.inv_mem hF.2
  refine ⟨borelSubgroup.mul_mem hinv_bor p.2, fun i ↦ ?_⟩
  rw [coe_mul, upperTri_diag_mul hinv_bor p.2 i,
    coe_inv_eq_transpose_of_transpose_mul_self hF.1, Matrix.transpose_apply,
    borelSignHom_apply_diag]
  exact realSignUnit_mul_self_pos (upperTri_diag_ne_zero p i)

/-- Set-level factorization `borelSubgroup = F₄ · B_+`. -/
theorem coe_borelOrthogonalSubgroup_mul_posBorelSubgroup :
    (borelOrthogonalSubgroup : Set (SpecialLinearGroup (Fin 3) ℝ)) *
      (posBorelSubgroup : Set (SpecialLinearGroup (Fin 3) ℝ)) = borelSubgroup := by
  ext g; constructor
  · rintro ⟨ε, hε, b, hb, rfl⟩; exact borelSubgroup.mul_mem hε.2 hb.1
  · intro hg; exact ⟨(borelSignHom ⟨g, hg⟩).1, (borelSignHom ⟨g, hg⟩).2,
      ((borelSignHom ⟨g, hg⟩).1)⁻¹ * g, inv_borelSignHom_mul_mem_posBorel ⟨g, hg⟩,
      mul_inv_cancel_left _ _⟩

/-- Subgroup join factorization `borelOrthogonalSubgroup ⊔ posBorelSubgroup = borelSubgroup`. -/
theorem sup_borelOrthogonalSubgroup_posBorelSubgroup :
    borelOrthogonalSubgroup ⊔ posBorelSubgroup = borelSubgroup := by
  refine le_antisymm (sup_le inf_le_right posBorelSubgroup_le_borelSubgroup) fun g hg ↦ ?_
  have hg' : g ∈ (borelOrthogonalSubgroup : Set (SpecialLinearGroup (Fin 3) ℝ)) *
      (posBorelSubgroup : Set (SpecialLinearGroup (Fin 3) ℝ)) := by
    rw [coe_borelOrthogonalSubgroup_mul_posBorelSubgroup]; exact hg
  rcases hg' with ⟨ε, hε, b, hb, rfl⟩; exact Subgroup.mul_mem_sup hε hb

/-! ### 2. Continuous `3 × 3` Gram–Schmidt Iwasawa decomposition and compact Hausdorff flag space -/

private def gsCol (g : SpecialLinearGroup (Fin 3) ℝ) (j : Fin 3) : Fin 3 → ℝ :=
  fun i ↦ (g : Matrix (Fin 3) (Fin 3) ℝ) i j

private def gsSqNorm (v : Fin 3 → ℝ) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

private lemma gsSqNorm_eq_dotProduct (v : Fin 3 → ℝ) : gsSqNorm v = v ⬝ᵥ v := by
  simp [gsSqNorm, dotProduct, Fin.sum_univ_three, sq]

private lemma gsSqNorm_pos_of_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < gsSqNorm v := by
  by_contra hle; push Not at hle; dsimp only [gsSqNorm] at hle
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  exact hv (by ext i; fin_cases i <;> assumption)

private lemma normed_dotProduct_self {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    ((√(gsSqNorm v))⁻¹ • v) ⬝ᵥ ((√(gsSqNorm v))⁻¹ • v) = 1 := by
  have hpos := gsSqNorm_pos_of_ne_zero hv
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
    Real.sq_sqrt hpos.le, gsSqNorm_eq_dotProduct,
    inv_mul_cancel₀ (gsSqNorm_eq_dotProduct v ▸ hpos.ne')]

private def gsR00 (g : SpecialLinearGroup (Fin 3) ℝ) : ℝ := √(gsSqNorm (gsCol g 0))

private lemma gsCol0_ne_zero (g : SpecialLinearGroup (Fin 3) ℝ) : gsCol g 0 ≠ 0 := by
  intro h0; have hdet := g.2
  have hc0 : (g : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 0 := congrFun h0 0
  have hc1 : (g : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 0 := congrFun h0 1
  have hc2 : (g : Matrix (Fin 3) (Fin 3) ℝ) 2 0 = 0 := congrFun h0 2
  rw [Matrix.det_fin_three, hc0, hc1, hc2] at hdet; norm_num at hdet

private lemma gsR00_pos (g : SpecialLinearGroup (Fin 3) ℝ) : 0 < gsR00 g :=
  Real.sqrt_pos.mpr (gsSqNorm_pos_of_ne_zero (gsCol0_ne_zero g))

private def gsQ0 (g : SpecialLinearGroup (Fin 3) ℝ) : Fin 3 → ℝ := (gsR00 g)⁻¹ • gsCol g 0

private def gsR01 (g : SpecialLinearGroup (Fin 3) ℝ) : ℝ := gsQ0 g ⬝ᵥ gsCol g 1

private def gsU1 (g : SpecialLinearGroup (Fin 3) ℝ) : Fin 3 → ℝ := gsCol g 1 - gsR01 g • gsQ0 g

private lemma gsU1_ne_zero (g : SpecialLinearGroup (Fin 3) ℝ) : gsU1 g ≠ 0 := by
  intro h0; set α : ℝ := gsR01 g * (gsR00 g)⁻¹
  have hcol (i : Fin 3) :
      (g : Matrix (Fin 3) (Fin 3) ℝ) i 1 = α * (g : Matrix (Fin 3) (Fin 3) ℝ) i 0 := by
    have hi : gsU1 g i = 0 := congrFun h0 i
    dsimp only [gsU1, gsQ0, gsCol, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, α] at hi; linarith
  have hdet := g.2; rw [Matrix.det_fin_three, hcol 0, hcol 1, hcol 2] at hdet; linarith

private def gsR11 (g : SpecialLinearGroup (Fin 3) ℝ) : ℝ := √(gsSqNorm (gsU1 g))

private lemma gsR11_pos (g : SpecialLinearGroup (Fin 3) ℝ) : 0 < gsR11 g :=
  Real.sqrt_pos.mpr (gsSqNorm_pos_of_ne_zero (gsU1_ne_zero g))

private def gsQ1 (g : SpecialLinearGroup (Fin 3) ℝ) : Fin 3 → ℝ := (gsR11 g)⁻¹ • gsU1 g

private def gsR02 (g : SpecialLinearGroup (Fin 3) ℝ) : ℝ := gsQ0 g ⬝ᵥ gsCol g 2

private def gsR12 (g : SpecialLinearGroup (Fin 3) ℝ) : ℝ := gsQ1 g ⬝ᵥ gsCol g 2

private def gsU2 (g : SpecialLinearGroup (Fin 3) ℝ) : Fin 3 → ℝ :=
  gsCol g 2 - gsR02 g • gsQ0 g - gsR12 g • gsQ1 g

private lemma gsU2_ne_zero (g : SpecialLinearGroup (Fin 3) ℝ) : gsU2 g ≠ 0 := by
  intro h0; set c₁ : ℝ := gsR12 g * (gsR11 g)⁻¹
  set c₀ : ℝ := (gsR02 g - c₁ * gsR01 g) * (gsR00 g)⁻¹
  have hcol (i : Fin 3) : (g : Matrix (Fin 3) (Fin 3) ℝ) i 2 =
      c₀ * (g : Matrix (Fin 3) (Fin 3) ℝ) i 0 + c₁ * (g : Matrix (Fin 3) (Fin 3) ℝ) i 1 := by
    have hi : gsU2 g i = 0 := congrFun h0 i
    dsimp only [gsU2, gsQ1, gsU1, gsQ0, gsCol, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      c₀, c₁] at hi; linarith
  have hdet := g.2; rw [Matrix.det_fin_three, hcol 0, hcol 1, hcol 2] at hdet; linarith

private def gsR22 (g : SpecialLinearGroup (Fin 3) ℝ) : ℝ := √(gsSqNorm (gsU2 g))

private lemma gsR22_pos (g : SpecialLinearGroup (Fin 3) ℝ) : 0 < gsR22 g :=
  Real.sqrt_pos.mpr (gsSqNorm_pos_of_ne_zero (gsU2_ne_zero g))

private def gsQ2 (g : SpecialLinearGroup (Fin 3) ℝ) : Fin 3 → ℝ := (gsR22 g)⁻¹ • gsU2 g

private lemma gsQ_orthonormal (g : SpecialLinearGroup (Fin 3) ℝ) :
    gsQ0 g ⬝ᵥ gsQ0 g = 1 ∧ gsQ1 g ⬝ᵥ gsQ1 g = 1 ∧ gsQ2 g ⬝ᵥ gsQ2 g = 1 ∧
      gsQ0 g ⬝ᵥ gsQ1 g = 0 ∧ gsQ0 g ⬝ᵥ gsQ2 g = 0 ∧ gsQ1 g ⬝ᵥ gsQ2 g = 0 := by
  have hq00 : gsQ0 g ⬝ᵥ gsQ0 g = 1 := normed_dotProduct_self (gsCol0_ne_zero g)
  have hq11 : gsQ1 g ⬝ᵥ gsQ1 g = 1 := normed_dotProduct_self (gsU1_ne_zero g)
  have hq22 : gsQ2 g ⬝ᵥ gsQ2 g = 1 := normed_dotProduct_self (gsU2_ne_zero g)
  have hq01 : gsQ0 g ⬝ᵥ gsQ1 g = 0 := by
    rw [gsQ1, dotProduct_smul, gsU1, dotProduct_sub, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hq00, mul_one, gsR01, sub_self, mul_zero]
  have hq02 : gsQ0 g ⬝ᵥ gsQ2 g = 0 := by
    rw [gsQ2, dotProduct_smul, gsU2, dotProduct_sub, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hq00, hq01, mul_one, mul_zero,
      sub_zero, gsR02, sub_self, mul_zero]
  have hq12 : gsQ1 g ⬝ᵥ gsQ2 g = 0 := by
    rw [gsQ2, dotProduct_smul, gsU2, dotProduct_sub, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, dotProduct_comm (gsQ1 g) (gsQ0 g),
      hq01, hq11, mul_zero, sub_zero, mul_one, gsR12, sub_self, mul_zero]
  exact ⟨hq00, hq11, hq22, hq01, hq02, hq12⟩

private def gsMatK (g : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ![gsQ0 g, gsQ1 g, gsQ2 g] j i

private def gsMatR (g : SpecialLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![gsR00 g, gsR01 g, gsR02 g; 0, gsR11 g, gsR12 g; 0, 0, gsR22 g]

private lemma gsMatK_mul_gsMatR (g : SpecialLinearGroup (Fin 3) ℝ) :
    gsMatK g * gsMatR g = (g : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hr0 := (gsR00_pos g).ne'; have hr1 := (gsR11_pos g).ne'; have hr2 := (gsR22_pos g).ne'
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases j
  · simp [gsMatK, gsMatR, gsQ0, gsCol]; field_simp [hr0]
  · simp [gsMatK, gsMatR, gsQ1, gsU1, gsCol]; field_simp [hr1]; ring
  · simp [gsMatK, gsMatR, gsQ2, gsU2, gsCol]; field_simp [hr2]; ring

private lemma gsMatK_transpose_mul_self (g : SpecialLinearGroup (Fin 3) ℝ) :
    (gsMatK g)ᵀ * gsMatK g = 1 := by
  obtain ⟨hq00, hq11, hq22, hq01, hq02, hq12⟩ := gsQ_orthonormal g
  ext i j
  have hentry : ((gsMatK g)ᵀ * gsMatK g) i j =
      (![gsQ0 g, gsQ1 g, gsQ2 g] i) ⬝ᵥ (![gsQ0 g, gsQ1 g, gsQ2 g] j) := by
    simp [Matrix.mul_apply, gsMatK, dotProduct]
  rw [hentry]; fin_cases i <;> fin_cases j <;>
    simp [hq00, hq11, hq22, hq01, hq02, hq12, dotProduct_comm]

private lemma gsMatK_det_and_gsMatR_det (g : SpecialLinearGroup (Fin 3) ℝ) :
    (gsMatK g).det = 1 ∧ (gsMatR g).det = 1 := by
  have hRpos : 0 < (gsMatR g).det := by
    have hRdet : (gsMatR g).det = gsR00 g * gsR11 g * gsR22 g := by
      simp [gsMatR, Matrix.det_fin_three]
    rw [hRdet]; exact mul_pos (mul_pos (gsR00_pos g) (gsR11_pos g)) (gsR22_pos g)
  have hKR : (gsMatK g).det * (gsMatR g).det = 1 := by
    rw [← Matrix.det_mul, gsMatK_mul_gsMatR, g.2]
  have hKsq : (gsMatK g).det ^ 2 = 1 := by
    have h := congrArg Matrix.det (gsMatK_transpose_mul_self g)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
  rcases sq_eq_one_iff.mp hKsq with hK1 | hKm1
  · exact ⟨hK1, by nlinarith⟩
  · exfalso; nlinarith

/-- Orthogonal factor `k ∈ SO(3, ℝ)` of the Gram–Schmidt **Iwasawa decomposition** on `SL(3, ℝ)`. -/
def iwasawaSO (g : SpecialLinearGroup (Fin 3) ℝ) : specialOrthogonalSubgroup :=
  ⟨⟨gsMatK g, (gsMatK_det_and_gsMatR_det g).1⟩, gsMatK_transpose_mul_self g⟩

/-- Positive upper-triangular factor `b ∈ B_+` of the **Iwasawa decomposition** on `SL(3, ℝ)`. -/
def iwasawaPosBorel (g : SpecialLinearGroup (Fin 3) ℝ) : posBorelSubgroup :=
  ⟨⟨gsMatR g, (gsMatK_det_and_gsMatR_det g).2⟩,
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [gsMatR],
      fun i ↦ by fin_cases i; exacts [gsR00_pos g, gsR11_pos g, gsR22_pos g]⟩⟩

/-- **Iwasawa factorization**: every `g : SL(3, ℝ)` decomposes as
`iwasawaSO g * iwasawaPosBorel g`. -/
@[simp]
theorem iwasawaSO_mul_iwasawaPosBorel (g : SpecialLinearGroup (Fin 3) ℝ) :
    (iwasawaSO g : SpecialLinearGroup (Fin 3) ℝ) *
      (iwasawaPosBorel g : SpecialLinearGroup (Fin 3) ℝ) = g := by
  ext i j; exact congrFun (congrFun (gsMatK_mul_gsMatR g) i) j

/-- **Uniqueness of the Iwasawa decomposition** `SL(3, ℝ) = SO(3, ℝ) · B_+`. -/
theorem iwasawa_unique {k₁ k₂ : specialOrthogonalSubgroup} {b₁ b₂ : posBorelSubgroup}
    (h : (k₁ : SpecialLinearGroup (Fin 3) ℝ) * b₁ = k₂ * b₂) : k₁ = k₂ ∧ b₁ = b₂ := by
  have heq : (k₂ : SpecialLinearGroup (Fin 3) ℝ)⁻¹ * (k₁ : SpecialLinearGroup (Fin 3) ℝ) =
      (b₂ : SpecialLinearGroup (Fin 3) ℝ) * (b₁ : SpecialLinearGroup (Fin 3) ℝ)⁻¹ := by
    calc (k₂ : SpecialLinearGroup (Fin 3) ℝ)⁻¹ * (k₁ : SpecialLinearGroup (Fin 3) ℝ)
        = (k₂ : SpecialLinearGroup (Fin 3) ℝ)⁻¹ * ((k₁ : SpecialLinearGroup (Fin 3) ℝ) *
            (b₁ : SpecialLinearGroup (Fin 3) ℝ)) * (b₁ : SpecialLinearGroup (Fin 3) ℝ)⁻¹ := by
          group
      _ = (b₂ : SpecialLinearGroup (Fin 3) ℝ) * (b₁ : SpecialLinearGroup (Fin 3) ℝ)⁻¹ := by
          rw [h]; group
  have hmemB : (k₂ : SpecialLinearGroup (Fin 3) ℝ)⁻¹ * k₁ ∈ posBorelSubgroup :=
    heq ▸ posBorelSubgroup.mul_mem b₂.2 (posBorelSubgroup.inv_mem b₁.2)
  have hmemO : (k₂ : SpecialLinearGroup (Fin 3) ℝ)⁻¹ * k₁ ∈ specialOrthogonalSubgroup :=
    specialOrthogonalSubgroup.mul_mem (specialOrthogonalSubgroup.inv_mem k₂.2) k₁.2
  have hbot : (k₂ : SpecialLinearGroup (Fin 3) ℝ)⁻¹ * k₁ ∈
      borelOrthogonalSubgroup ⊓ posBorelSubgroup := ⟨⟨hmemO, hmemB.1⟩, hmemB⟩
  rw [inf_borelOrthogonalSubgroup_posBorelSubgroup, Subgroup.mem_bot] at hbot
  exact ⟨Subtype.ext (inv_mul_eq_one.mp hbot).symm,
    Subtype.ext (mul_inv_eq_one.mp (heq.symm.trans hbot)).symm⟩

/-- Right `borelSubgroup`-equivariance of `iwasawaSO` via `borelSignHom`. -/
theorem iwasawaSO_mul_borel (g : SpecialLinearGroup (Fin 3) ℝ) (p : borelSubgroup) :
    iwasawaSO (g * p.1) =
      ⟨(iwasawaSO g : SpecialLinearGroup (Fin 3) ℝ) * (borelSignHom p).1,
        specialOrthogonalSubgroup.mul_mem (iwasawaSO g).2
          (mem_borelOrthogonalSubgroup_iff.mp (borelSignHom p).2).1⟩ := by
  let b : posBorelSubgroup := iwasawaPosBorel g
  let bp : borelSubgroup := ⟨b.1 * p.1, borelSubgroup.mul_mem b.2.1 p.2⟩
  have hsign : borelSignHom bp = borelSignHom p := by
    change borelSignHom (⟨b.1, b.2.1⟩ * p) = borelSignHom p
    rw [map_mul, borelSignHom_eq_one_of_mem_posBorel b.2, one_mul]
  let b' : posBorelSubgroup :=
    ⟨((borelSignHom bp).1)⁻¹ * bp.1, inv_borelSignHom_mul_mem_posBorel bp⟩
  let k' : specialOrthogonalSubgroup :=
    ⟨(iwasawaSO g : SpecialLinearGroup (Fin 3) ℝ) * (borelSignHom p).1,
      specialOrthogonalSubgroup.mul_mem (iwasawaSO g).2
        (mem_borelOrthogonalSubgroup_iff.mp (borelSignHom p).2).1⟩
  have hfact : (iwasawaSO (g * p.1) : SpecialLinearGroup (Fin 3) ℝ) * iwasawaPosBorel (g * p.1) =
      k'.1 * b'.1 := by
    rw [iwasawaSO_mul_iwasawaPosBorel]
    change g * p.1 =
      (iwasawaSO g).1 * (borelSignHom p).1 * (((borelSignHom bp).1)⁻¹ * (b.1 * p.1))
    rw [hsign, mul_assoc ((iwasawaSO g).1), mul_inv_cancel_left, ← mul_assoc,
      iwasawaSO_mul_iwasawaPosBorel]
  exact (iwasawa_unique hfact).1

private lemma continuous_gsQ_and_R :
    Continuous gsR00 ∧ Continuous gsQ0 ∧ Continuous gsR01 ∧ Continuous gsR11 ∧ Continuous gsQ1 ∧
      Continuous gsR02 ∧ Continuous gsR12 ∧ Continuous gsR22 ∧ Continuous gsQ2 := by
  have hc (j : Fin 3) : Continuous (fun g : SpecialLinearGroup (Fin 3) ℝ ↦ gsCol g j) :=
    continuous_pi fun i ↦ continuous_subtype_val.matrix_elem i j
  have hsq : Continuous gsSqNorm :=
    (((continuous_pi_iff.mp continuous_id 0).pow 2).add
      ((continuous_pi_iff.mp continuous_id 1).pow 2)).add
      ((continuous_pi_iff.mp continuous_id 2).pow 2)
  have hr00 : Continuous gsR00 := Real.continuous_sqrt.comp (hsq.comp (hc 0))
  have hq0 : Continuous gsQ0 := (hr00.inv₀ fun g ↦ (gsR00_pos g).ne').smul (hc 0)
  have hr01 : Continuous gsR01 := Continuous.dotProduct hq0 (hc 1)
  have hu1 : Continuous gsU1 := (hc 1).sub (hr01.smul hq0)
  have hr11 : Continuous gsR11 := Real.continuous_sqrt.comp (hsq.comp hu1)
  have hq1 : Continuous gsQ1 := (hr11.inv₀ fun g ↦ (gsR11_pos g).ne').smul hu1
  have hr02 : Continuous gsR02 := Continuous.dotProduct hq0 (hc 2)
  have hr12 : Continuous gsR12 := Continuous.dotProduct hq1 (hc 2)
  have hu2 : Continuous gsU2 := ((hc 2).sub (hr02.smul hq0)).sub (hr12.smul hq1)
  have hr22 : Continuous gsR22 := Real.continuous_sqrt.comp (hsq.comp hu2)
  exact ⟨hr00, hq0, hr01, hr11, hq1, hr02, hr12, hr22,
    (hr22.inv₀ fun g ↦ (gsR22_pos g).ne').smul hu2⟩

/-- Continuity of the orthogonal Iwasawa factor `iwasawaSO : SL(3, ℝ) → SO(3, ℝ)`. -/
@[continuity, fun_prop]
theorem continuous_iwasawaSO : Continuous iwasawaSO := by
  obtain ⟨_, hq0, _, _, hq1, _, _, _, hq2⟩ := continuous_gsQ_and_R
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _) _
  fin_cases j
  exacts [continuous_pi_iff.mp hq0 i, continuous_pi_iff.mp hq1 i, continuous_pi_iff.mp hq2 i]

/-- Continuity of the positive upper-triangular factor `iwasawaPosBorel : SL(3, ℝ) → B_+`. -/
@[continuity, fun_prop]
theorem continuous_iwasawaPosBorel : Continuous iwasawaPosBorel := by
  obtain ⟨hr00, _, hr01, hr11, _, hr02, hr12, hr22, _⟩ := continuous_gsQ_and_R
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _) _
  fin_cases i <;> fin_cases j
  exacts [hr00, hr01, hr02, continuous_const, hr11, hr12, continuous_const, continuous_const, hr22]

/-- The quotient `SL(3, ℝ) ⧸ borelSubgroup` is compact, as a quotient image of `SO(3, ℝ)`. -/
instance instCompactSpaceBorelQuotient :
    CompactSpace (SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) := by
  rw [← isCompact_univ_iff]
  have hsurj : Set.univ = (fun k : specialOrthogonalSubgroup ↦
      (QuotientGroup.mk (s := borelSubgroup) k.1)) '' Set.univ := by
    ext x; simp only [Set.mem_univ, Set.mem_image, true_and, true_iff]
    refine Quotient.inductionOn' x fun g ↦ ⟨iwasawaSO g, ?_⟩
    change QuotientGroup.mk (s := borelSubgroup) (iwasawaSO g).1 =
      QuotientGroup.mk (s := borelSubgroup) g
    rw [QuotientGroup.eq]
    have hinv : ((iwasawaSO g).1)⁻¹ * g = (iwasawaPosBorel g).1 := by
      calc ((iwasawaSO g).1)⁻¹ * g
          = ((iwasawaSO g).1)⁻¹ * ((iwasawaSO g).1 * (iwasawaPosBorel g).1) := by
            rw [iwasawaSO_mul_iwasawaPosBorel]
        _ = (iwasawaPosBorel g).1 := inv_mul_cancel_left _ _
    rw [hinv]; exact (iwasawaPosBorel g).2.1
  rw [hsurj]; exact isCompact_univ.image (QuotientGroup.continuous_mk.comp continuous_subtype_val)

/-- The quotient `SL(3, ℝ) ⧸ borelSubgroup` is Hausdorff (`T2Space`). -/
instance instT2SpaceBorelQuotient :
    T2Space (SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) := by
  rw [t2_iff_isClosed_diagonal]
  have hprod : IsOpenQuotientMap (Prod.map (QuotientGroup.mk (s := borelSubgroup))
      (QuotientGroup.mk (s := borelSubgroup))) :=
    QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk
  rw [← hprod.isQuotientMap.isClosed_preimage]
  have hpre : Prod.map (QuotientGroup.mk (s := borelSubgroup))
      (QuotientGroup.mk (s := borelSubgroup)) ⁻¹' Set.diagonal _ =
      (fun p : SpecialLinearGroup (Fin 3) ℝ × SpecialLinearGroup (Fin 3) ℝ ↦ p.1⁻¹ * p.2) ⁻¹'
        (borelSubgroup : Set (SpecialLinearGroup (Fin 3) ℝ)) := by
    ext ⟨x, y⟩; simp [Set.mem_diagonal_iff, QuotientGroup.eq]
  rw [hpre]; exact isClosed_borelSubgroup.preimage (continuous_fst.inv.mul continuous_snd)

/-- Canonical `MulAction` of `SL(3, ℤ)` on `SL(3, ℝ) ⧸ borelSubgroup` via `Int.castRingHom ℝ`. -/
@[expose, instance_reducible]
def borelFlagMulActionInt :
    MulAction (SpecialLinearGroup (Fin 3) ℤ) (SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) :=
  MulAction.compHom (SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup)
    (SpecialLinearGroup.map (Int.castRingHom ℝ))

/-- Definitional unfolding of `borelFlagMulActionInt`. -/
theorem borelFlagMulActionInt_def : borelFlagMulActionInt =
    MulAction.compHom (SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup)
      (SpecialLinearGroup.map (Int.castRingHom ℝ)) := (rfl)

/-- Nominal carrier for the **full flag manifold** `SL(3, ℝ) ⧸ borelSubgroup`, carrying canonical
instances of both `MulAction (SL(3, ℝ))` and `MulAction (SL(3, ℤ))`. -/
@[ext]
structure BorelFlagManifold where
  /-- Constructor wrapping a coset in `SL(3, ℝ) ⧸ borelSubgroup`. -/
  ofQuotient ::
  /-- Underlying coset in `SL(3, ℝ) ⧸ borelSubgroup`. -/
  toQuotient : SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup

instance instTopologicalSpaceBorelFlagManifold : TopologicalSpace BorelFlagManifold :=
  TopologicalSpace.induced BorelFlagManifold.toQuotient inferInstance

/-- Canonical homeomorphism `BorelFlagManifold ≃ₜ (SL(3, ℝ) ⧸ borelSubgroup)`. -/
def borelFlagManifoldHomeomorph :
    BorelFlagManifold ≃ₜ (SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) where
  toFun := BorelFlagManifold.toQuotient
  invFun := BorelFlagManifold.ofQuotient
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Forward evaluation of `borelFlagManifoldHomeomorph`. -/
@[simp]
theorem borelFlagManifoldHomeomorph_apply (x : BorelFlagManifold) :
    borelFlagManifoldHomeomorph x = x.toQuotient := (rfl)

/-- Inverse evaluation of `borelFlagManifoldHomeomorph`. -/
@[simp]
theorem borelFlagManifoldHomeomorph_symm_apply
    (x : SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) :
    borelFlagManifoldHomeomorph.symm x = ⟨x⟩ := (rfl)

instance instCompactSpaceBorelFlagManifold : CompactSpace BorelFlagManifold :=
  borelFlagManifoldHomeomorph.symm.compactSpace

instance instT2SpaceBorelFlagManifold : T2Space BorelFlagManifold :=
  borelFlagManifoldHomeomorph.symm.t2Space

instance instNonemptyBorelFlagManifold : Nonempty BorelFlagManifold := ⟨⟨QuotientGroup.mk 1⟩⟩

instance instMulActionRealBorelFlagManifold :
    MulAction (SpecialLinearGroup (Fin 3) ℝ) BorelFlagManifold where
  smul g x := ⟨g • x.toQuotient⟩
  one_smul x := BorelFlagManifold.ext (one_smul _ x.toQuotient)
  mul_smul g₁ g₂ x := BorelFlagManifold.ext (mul_smul g₁ g₂ x.toQuotient)

instance instContinuousSMulRealBorelFlagManifold :
    ContinuousSMul (SpecialLinearGroup (Fin 3) ℝ) BorelFlagManifold where
  continuous_smul :=
    continuous_induced_rng.mpr (continuous_fst.smul (continuous_induced_dom.comp continuous_snd))

instance instMulActionIntBorelFlagManifold :
    MulAction (SpecialLinearGroup (Fin 3) ℤ) BorelFlagManifold where
  smul γ x := ⟨(SpecialLinearGroup.map (Int.castRingHom ℝ) γ) • x.toQuotient⟩
  one_smul x := BorelFlagManifold.ext <| by
    change (SpecialLinearGroup.map (Int.castRingHom ℝ) 1) • x.toQuotient = x.toQuotient
    rw [map_one, one_smul]
  mul_smul γ₁ γ₂ x := BorelFlagManifold.ext <| by
    change (SpecialLinearGroup.map (Int.castRingHom ℝ) (γ₁ * γ₂)) • x.toQuotient =
      (SpecialLinearGroup.map (Int.castRingHom ℝ) γ₁) •
        ((SpecialLinearGroup.map (Int.castRingHom ℝ) γ₂) • x.toQuotient)
    rw [map_mul, mul_smul]

instance instContinuousConstSMulIntBorelFlagManifold :
    ContinuousConstSMul (SpecialLinearGroup (Fin 3) ℤ) BorelFlagManifold where
  continuous_const_smul γ := continuous_induced_rng.mpr
    ((continuous_const_smul (SpecialLinearGroup.map (Int.castRingHom ℝ) γ)).comp
      continuous_induced_dom)

/-- `SL(3, ℝ)`-equivariance of `borelFlagManifoldHomeomorph`. -/
theorem borelFlagManifoldHomeomorph_smul_real (g : SpecialLinearGroup (Fin 3) ℝ)
    (x : BorelFlagManifold) :
    borelFlagManifoldHomeomorph (g • x) = g • borelFlagManifoldHomeomorph x := (rfl)

/-- `SL(3, ℤ)`-equivariance of `borelFlagManifoldHomeomorph`. -/
theorem borelFlagManifoldHomeomorph_smul_int (γ : SpecialLinearGroup (Fin 3) ℤ)
    (x : BorelFlagManifold) :
    borelFlagManifoldHomeomorph (γ • x) =
      (SpecialLinearGroup.map (Int.castRingHom ℝ) γ) • borelFlagManifoldHomeomorph x := (rfl)

/-- `SL(3, ℝ)`-equivariance of `borelFlagManifoldHomeomorph.symm`. -/
theorem borelFlagManifoldHomeomorph_symm_smul_real (g : SpecialLinearGroup (Fin 3) ℝ)
    (x : SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) :
    borelFlagManifoldHomeomorph.symm (g • x) = g • borelFlagManifoldHomeomorph.symm x := (rfl)

/-- `SL(3, ℤ)`-equivariance of `borelFlagManifoldHomeomorph.symm`. -/
theorem borelFlagManifoldHomeomorph_symm_smul_int (γ : SpecialLinearGroup (Fin 3) ℤ)
    (x : SpecialLinearGroup (Fin 3) ℝ ⧸ borelSubgroup) :
    borelFlagManifoldHomeomorph.symm ((SpecialLinearGroup.map (Int.castRingHom ℝ) γ) • x) =
      γ • borelFlagManifoldHomeomorph.symm x := (rfl)

/-- Compatibility between the `SL(3, ℤ)` and `SL(3, ℝ)` actions on `BorelFlagManifold`. -/
@[simp]
theorem int_smul_borelFlagManifold_eq_map_smul (γ : SpecialLinearGroup (Fin 3) ℤ)
    (x : BorelFlagManifold) :
    γ • x = (SpecialLinearGroup.map (Int.castRingHom ℝ) γ) • x := (rfl)


end Matrix.SpecialLinearGroup

end
