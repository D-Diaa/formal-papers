module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Hermite Normal Form and Valuation Order of Full Matrix Left Ideals

This module develops the Morita row-submodule correspondence and $R$-linear quotient decomposition
for left ideals of $M_2(R)$ over a commutative ring $R$, fullness criteria and nontrivial examples
over $\mathbb{Z}$, right multiplication and unit-equivalence of non-singular generators over
integral domains, and the upper-triangular Hermite normal form classification and reduced-norm
valuation order of full left ideals over a discrete valuation ring.

## Main declarations

- `Matrix.leftIdealOrderIsoRowSubmodule`, `Matrix.quotientLeftIdealLinearEquiv`: Morita row
  correspondence and $R$-linear quotient decomposition for left ideals of $M_2(R)$.
- `Matrix.IsFullRowSubmodule`, `Matrix.IsFullMatrixLeftIdeal`, `Matrix.rightMulLeftIdeal`:
  fullness predicates on submodules of $R^2$ and left ideals of $M_2(R)$, and right multiplication.
- `Matrix.hnfMatrix`, `Matrix.hnfRowSubmodule`, `Matrix.hnfLeftIdeal`, `Matrix.fstProjIdeal`,
  `Matrix.sndAxisIdeal`: upper-triangular Hermite normal form data and coordinate ideals.
- `Matrix.fullRowSubmoduleEquivHNF`, `Matrix.fullMatrixLeftIdealEquivHNF`,
  `Matrix.fullMatrixLeftIdealNormOrd`: Hermite normal form bijections and intrinsic reduced-norm
  valuation order over a discrete valuation ring.

All results in this module are proved under standard Lean axioms.
-/

@[expose] public section

namespace Matrix

local notation "M₂(" R ")" => Matrix (Fin 2) (Fin 2) R

section RowMatrixConstructors

/-- The $2 \times 2$ matrix with first row $v_0$ and second row $v_1$. -/
def twoRowMatrix {R : Type*} (v₀ v₁ : Fin 2 → R) : M₂(R) :=
  Matrix.of fun i j ↦ if i = 0 then v₀ j else v₁ j

lemma twoRowMatrix_def {R : Type*} (v₀ v₁ : Fin 2 → R) :
    twoRowMatrix v₀ v₁ = Matrix.of fun i j ↦ if i = 0 then v₀ j else v₁ j := rfl

@[simp, grind =] lemma twoRowMatrix_zero_row {R : Type*} (v₀ v₁ : Fin 2 → R) :
    twoRowMatrix v₀ v₁ 0 = v₀ := funext fun _ ↦ rfl

@[simp, grind =] lemma twoRowMatrix_one_row {R : Type*} (v₀ v₁ : Fin 2 → R) :
    twoRowMatrix v₀ v₁ 1 = v₁ := funext fun _ ↦ rfl

/-- The $2 \times 2$ matrix over a type with zero having first row $v$ and second row $0$. -/
def firstRowMatrix {R : Type*} [Zero R] (v : Fin 2 → R) : M₂(R) := twoRowMatrix v 0

lemma firstRowMatrix_def {R : Type*} [Zero R] (v : Fin 2 → R) :
    firstRowMatrix v = twoRowMatrix v 0 := rfl

@[simp, grind =] lemma firstRowMatrix_apply {R : Type*} [Zero R] (v : Fin 2 → R) (i j : Fin 2) :
    firstRowMatrix v i j = if i = 0 then v j else 0 := rfl

@[simp, grind =] lemma firstRowMatrix_zero_row {R : Type*} [Zero R] (v : Fin 2 → R) :
    firstRowMatrix v 0 = v := rfl

@[simp, grind =] lemma firstRowMatrix_one_row {R : Type*} [Zero R] (v : Fin 2 → R) :
    firstRowMatrix v 1 = 0 := rfl

end RowMatrixConstructors

section MoritaRowSubmodule

open scoped Pointwise

variable {R : Type*} [CommRing R]

/-- For a left ideal $I \le M_2(R)$, the $R$-submodule $\{v \in R^2 \mid \binom{v}{0} \in I\}$. -/
def leftIdealToRowSubmodule (I : Submodule M₂(R) M₂(R)) : Submodule R (Fin 2 → R) where
  carrier := {v : Fin 2 → R | firstRowMatrix v ∈ I}
  zero_mem' := by
    have h0 : firstRowMatrix (0 : Fin 2 → R) = 0 := by ext i j; simp
    rw [Set.mem_ofPred, h0]; exact I.zero_mem
  add_mem' {u v} hu hv := by
    have hadd : firstRowMatrix (u + v) = firstRowMatrix u + firstRowMatrix v := by
      ext i j; by_cases hi : i = 0 <;> simp [hi]
    rw [Set.mem_ofPred] at hu hv ⊢; rw [hadd]; exact I.add_mem hu hv
  smul_mem' c {v} hv := by
    have hsmul : firstRowMatrix (c • v) = (c • (1 : M₂(R))) • firstRowMatrix v := by
      ext i j; fin_cases i <;> simp [Matrix.mul_apply]
    rw [Set.mem_ofPred] at hv ⊢; rw [hsmul]; exact I.smul_mem (c • (1 : M₂(R))) hv

lemma leftIdealToRowSubmodule_def (I : Submodule M₂(R) M₂(R)) :
    (leftIdealToRowSubmodule I : Set (Fin 2 → R)) = {v : Fin 2 → R | firstRowMatrix v ∈ I} := rfl

@[simp, grind =] lemma mem_leftIdealToRowSubmodule (I : Submodule M₂(R) M₂(R)) (v : Fin 2 → R) :
    v ∈ leftIdealToRowSubmodule I ↔ firstRowMatrix v ∈ I := Iff.rfl

/-- For an $R$-submodule $W \le R^2$, the left ideal of matrices in $M_2(R)$ with rows in $W$. -/
def rowSubmoduleToLeftIdeal (W : Submodule R (Fin 2 → R)) : Submodule M₂(R) M₂(R) where
  carrier := {M : M₂(R) | ∀ i : Fin 2, M i ∈ W}
  zero_mem' := fun _ ↦ W.zero_mem
  add_mem' {M N} hM hN i := W.add_mem (hM i) (hN i)
  smul_mem' A {M} hM i := by
    have hrow : (A • M) i = A i 0 • M 0 + A i 1 • M 1 := by
      ext j; simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact hrow ▸ W.add_mem (W.smul_mem (A i 0) (hM 0)) (W.smul_mem (A i 1) (hM 1))

lemma rowSubmoduleToLeftIdeal_def (W : Submodule R (Fin 2 → R)) :
    (rowSubmoduleToLeftIdeal W : Set M₂(R)) = {M : M₂(R) | ∀ i : Fin 2, M i ∈ W} := rfl

@[simp, grind =] lemma mem_rowSubmoduleToLeftIdeal (W : Submodule R (Fin 2 → R)) (M : M₂(R)) :
    M ∈ rowSubmoduleToLeftIdeal W ↔ ∀ i, M i ∈ W := Iff.rfl

/-- `Matrix.leftIdealToRowSubmodule` is a left inverse to `Matrix.rowSubmoduleToLeftIdeal`. -/
@[simp, grind =] theorem leftIdealToRowSubmodule_rowSubmoduleToLeftIdeal
    (W : Submodule R (Fin 2 → R)) : leftIdealToRowSubmodule (rowSubmoduleToLeftIdeal W) = W := by
  ext v
  simp only [mem_leftIdealToRowSubmodule, mem_rowSubmoduleToLeftIdeal]
  refine ⟨fun h ↦ firstRowMatrix_zero_row v ▸ h 0, fun hv i ↦ ?_⟩
  match i with
  | 0 => exact (firstRowMatrix_zero_row v).symm ▸ hv
  | 1 => exact (firstRowMatrix_one_row v).symm ▸ W.zero_mem

/-- `Matrix.rowSubmoduleToLeftIdeal` is a left inverse to `Matrix.leftIdealToRowSubmodule`. -/
@[simp, grind =] theorem rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule
    (I : Submodule M₂(R) M₂(R)) : rowSubmoduleToLeftIdeal (leftIdealToRowSubmodule I) = I := by
  let E (r s : Fin 2) : M₂(R) := Matrix.of fun i j ↦ if i = r ∧ j = s then 1 else 0
  ext M
  simp only [mem_rowSubmoduleToLeftIdeal, mem_leftIdealToRowSubmodule]
  refine ⟨fun h ↦ ?_, fun hM i ↦ ?_⟩
  · have hM' : M = E 0 0 * firstRowMatrix (M 0) + E 1 0 * firstRowMatrix (M 1) := by
      ext r j; fin_cases r <;> simp [E, Matrix.mul_apply]
    rw [hM']; exact I.add_mem (I.smul_mem (E 0 0) (h 0)) (I.smul_mem (E 1 0) (h 1))
  · have hi : firstRowMatrix (M i) = E 0 i * M := by
      ext r j; fin_cases i <;> fin_cases r <;> simp [E, Matrix.mul_apply]
    rw [hi]; exact I.smul_mem (E 0 i) hM

/-- The Morita order isomorphism between left ideals of $M_2(R)$ and $R$-submodules of $R^2$. -/
def leftIdealOrderIsoRowSubmodule : Submodule M₂(R) M₂(R) ≃o Submodule R (Fin 2 → R) where
  toFun := leftIdealToRowSubmodule
  invFun := rowSubmoduleToLeftIdeal
  left_inv := rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule
  right_inv := leftIdealToRowSubmodule_rowSubmoduleToLeftIdeal
  map_rel_iff' {I J} := by
    refine ⟨fun h M hM ↦ ?_, fun h v hv ↦ h hv⟩
    rw [← rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule I] at hM
    rw [← rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule J]
    exact fun i ↦ h (hM i)

lemma leftIdealOrderIsoRowSubmodule_def :
    (leftIdealOrderIsoRowSubmodule (R := R) :
      Submodule M₂(R) M₂(R) → Submodule R (Fin 2 → R)) = leftIdealToRowSubmodule := rfl

@[simp, grind =] theorem leftIdealOrderIsoRowSubmodule_apply (I : Submodule M₂(R) M₂(R)) :
    leftIdealOrderIsoRowSubmodule I = leftIdealToRowSubmodule I := rfl

@[simp, grind =] theorem leftIdealOrderIsoRowSubmodule_symm_apply (W : Submodule R (Fin 2 → R)) :
    leftIdealOrderIsoRowSubmodule.symm W = rowSubmoduleToLeftIdeal W := rfl

/-- The left ideal associated to the $R$-span of the rows of $\alpha$ is $M_2(R)\alpha$. -/
theorem rowSubmoduleToLeftIdeal_span_rows (α : M₂(R)) :
    rowSubmoduleToLeftIdeal (Submodule.span R {α 0, α 1}) = Submodule.span M₂(R) {α} := by
  apply le_antisymm
  · intro M hM
    rcases Submodule.mem_span_pair.mp (hM 0) with ⟨c00, c01, hc0⟩
    rcases Submodule.mem_span_pair.mp (hM 1) with ⟨c10, c11, hc1⟩
    let C : M₂(R) := Matrix.of fun | 0, 0 => c00 | 0, 1 => c01 | 1, 0 => c10 | 1, 1 => c11
    have hMC : M = C • α := by
      ext i j; fin_cases i
      · simpa [C, Matrix.mul_apply, Fin.sum_univ_two] using (congr_fun hc0 j).symm
      · simpa [C, Matrix.mul_apply, Fin.sum_univ_two] using (congr_fun hc1 j).symm
    exact hMC ▸ Submodule.smul_mem _ C (Submodule.subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem, mem_rowSubmoduleToLeftIdeal]
    intro i; fin_cases i <;> exact Submodule.subset_span (by simp)

/-- The associated row submodule of $M_2(R)\alpha$ is the $R$-span of the rows of $\alpha$. -/
@[simp] theorem leftIdealToRowSubmodule_span_singleton (α : M₂(R)) :
    leftIdealToRowSubmodule (Submodule.span M₂(R) {α}) = Submodule.span R {α 0, α 1} := by
  rw [← rowSubmoduleToLeftIdeal_span_rows α, leftIdealToRowSubmodule_rowSubmoduleToLeftIdeal]

/-- `Matrix.leftIdealOrderIsoRowSubmodule` maps $M_2(R)\alpha$ to the row span of $\alpha$. -/
theorem leftIdealOrderIsoRowSubmodule_span_singleton (α : M₂(R)) :
    leftIdealOrderIsoRowSubmodule (Submodule.span M₂(R) {α}) = Submodule.span R {α 0, α 1} := by
  rw [leftIdealOrderIsoRowSubmodule_apply, leftIdealToRowSubmodule_span_singleton]

/-- The canonical $R$-linear isomorphism $M_2(R) / I \simeq_R (R^2 / \Phi(I))^2$ sending $[M]$ to
$([M_0], [M_1])$. -/
def quotientLeftIdealLinearEquiv (I : Submodule M₂(R) M₂(R)) :
    (M₂(R) ⧸ I) ≃ₗ[R]
      ((Fin 2 → R) ⧸ leftIdealToRowSubmodule I) × ((Fin 2 → R) ⧸ leftIdealToRowSubmodule I) where
  toFun := Quotient.lift
    (fun M : M₂(R) ↦ (Submodule.Quotient.mk (M 0), Submodule.Quotient.mk (M 1)))
    (fun M N hMN ↦ by
      have hsub : M - N ∈ rowSubmoduleToLeftIdeal (leftIdealToRowSubmodule I) := by
        rw [rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule]
        exact (Submodule.quotientRel_def I).mp hMN
      rw [Prod.mk.injEq, Submodule.Quotient.eq, Submodule.Quotient.eq]; exact ⟨hsub 0, hsub 1⟩)
  map_add' := by rintro ⟨M⟩ ⟨N⟩; rfl
  map_smul' c := by rintro ⟨M⟩; rfl
  invFun p := Quotient.liftOn₂ p.1 p.2
    (fun v₀ v₁ ↦ Submodule.Quotient.mk (twoRowMatrix v₀ v₁))
    (fun u₀ u₁ v₀ v₁ h₀ h₁ ↦ by
      rw [Submodule.Quotient.eq, ← rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule I,
        mem_rowSubmoduleToLeftIdeal]
      have hsub : twoRowMatrix u₀ u₁ - twoRowMatrix v₀ v₁ = twoRowMatrix (u₀ - v₀) (u₁ - v₁) := by
        ext i j; fin_cases i <;> rfl
      rw [hsub]; intro i; match i with
      | 0 => exact (twoRowMatrix_zero_row (u₀ - v₀) (u₁ - v₁)).symm ▸
          (Submodule.quotientRel_def _).mp h₀
      | 1 => exact (twoRowMatrix_one_row (u₀ - v₀) (u₁ - v₁)).symm ▸
          (Submodule.quotientRel_def _).mp h₁)
  left_inv := by
    rintro ⟨M⟩
    have hM : twoRowMatrix (M 0) (M 1) = M := by ext i j; fin_cases i <;> rfl
    exact congr_arg Submodule.Quotient.mk hM
  right_inv := by rintro ⟨⟨v₀⟩, ⟨v₁⟩⟩; rfl

@[simp, grind =] theorem quotientLeftIdealLinearEquiv_mk (I : Submodule M₂(R) M₂(R)) (M : M₂(R)) :
    quotientLeftIdealLinearEquiv I (Submodule.Quotient.mk M) =
      (Submodule.Quotient.mk (M 0), Submodule.Quotient.mk (M 1)) := rfl

@[simp, grind =] theorem quotientLeftIdealLinearEquiv_symm_mk
    (I : Submodule M₂(R) M₂(R)) (v₀ v₁ : Fin 2 → R) :
    (quotientLeftIdealLinearEquiv I).symm (Submodule.Quotient.mk v₀, Submodule.Quotient.mk v₁) =
      Submodule.Quotient.mk (twoRowMatrix v₀ v₁) := rfl

/-- An $R$-submodule $W \le R^2$ is *full* if $c \cdot R^2 \le W$ for some nonzero $c \in R$. -/
def IsFullRowSubmodule (W : Submodule R (Fin 2 → R)) : Prop :=
  ∃ c : R, c ≠ 0 ∧ c • (⊤ : Submodule R (Fin 2 → R)) ≤ W

lemma isFullRowSubmodule_def (W : Submodule R (Fin 2 → R)) :
    IsFullRowSubmodule W = (∃ c : R, c ≠ 0 ∧ c • (⊤ : Submodule R (Fin 2 → R)) ≤ W) := rfl

@[simp, grind =] theorem isFullRowSubmodule_iff (W : Submodule R (Fin 2 → R)) :
    IsFullRowSubmodule W ↔ ∃ c : R, c ≠ 0 ∧ c • (⊤ : Submodule R (Fin 2 → R)) ≤ W := Iff.rfl

/-- A left ideal $I \le M_2(R)$ is *full* if $c \cdot 1 \in I$ for some nonzero $c \in R$. -/
def IsFullMatrixLeftIdeal (I : Submodule M₂(R) M₂(R)) : Prop :=
  ∃ c : R, c ≠ 0 ∧ c • (1 : M₂(R)) ∈ I

lemma isFullMatrixLeftIdeal_def (I : Submodule M₂(R) M₂(R)) :
    IsFullMatrixLeftIdeal I = (∃ c : R, c ≠ 0 ∧ c • (1 : M₂(R)) ∈ I) := rfl

@[simp, grind =] theorem isFullMatrixLeftIdeal_iff (I : Submodule M₂(R) M₂(R)) :
    IsFullMatrixLeftIdeal I ↔ ∃ c : R, c ≠ 0 ∧ c • (1 : M₂(R)) ∈ I := Iff.rfl

/-- Any $\alpha \in M_2(R)$ with $\det \alpha \neq 0$ generates a full left ideal $M_2(R)\alpha$. -/
theorem isFullMatrixLeftIdeal_span_singleton_of_det_ne_zero {α : M₂(R)} (hα : α.det ≠ 0) :
    IsFullMatrixLeftIdeal (Submodule.span M₂(R) {α}) :=
  (isFullMatrixLeftIdeal_iff _).mpr ⟨α.det, hα, by
    rw [← Matrix.adjugate_mul α]
    exact Submodule.smul_mem _ α.adjugate (Submodule.subset_span rfl)⟩

/-- `Matrix.rowSubmoduleToLeftIdeal` is full in $M_2(R)$ if and only if $W$ is full in $R^2$. -/
theorem isFullMatrixLeftIdeal_rowSubmoduleToLeftIdeal_iff (W : Submodule R (Fin 2 → R)) :
    IsFullMatrixLeftIdeal (rowSubmoduleToLeftIdeal W) ↔ IsFullRowSubmodule W := by
  rw [isFullRowSubmodule_iff, isFullMatrixLeftIdeal_iff]
  constructor
  · rintro ⟨c, hc0, hc⟩
    refine ⟨c, hc0, ?_⟩
    rintro w ⟨v, _, rfl⟩
    simp only [DistribSMul.toLinearMap_apply]
    have hdecomp : c • v = v 0 • (c • (1 : M₂(R))) 0 + v 1 • (c • (1 : M₂(R))) 1 := by
      ext j; fin_cases j <;> simp [mul_comm]
    exact hdecomp ▸ W.add_mem (W.smul_mem (v 0) (hc 0)) (W.smul_mem (v 1) (hc 1))
  · rintro ⟨c, hc0, hc⟩
    refine ⟨c, hc0, fun i ↦ ?_⟩
    have hrow : (c • (1 : M₂(R))) i = c • ((1 : M₂(R)) i) := funext fun _ ↦ rfl
    rw [hrow]
    exact hc (Submodule.smul_mem_pointwise_smul _ c (⊤ : Submodule R (Fin 2 → R)) trivial)

/-- `Matrix.leftIdealOrderIsoRowSubmodule` preserves and reflects fullness. -/
theorem isFullRowSubmodule_leftIdealOrderIsoRowSubmodule_iff (I : Submodule M₂(R) M₂(R)) :
    IsFullRowSubmodule (leftIdealOrderIsoRowSubmodule I) ↔ IsFullMatrixLeftIdeal I := by
  rw [← isFullMatrixLeftIdeal_rowSubmoduleToLeftIdeal_iff, leftIdealOrderIsoRowSubmodule_apply,
    rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule]

/-- Over $\mathbb{Z}$, the submodule $2\mathbb{Z}^2 \le \mathbb{Z}^2$ is nonzero. -/
theorem two_smul_top_ne_bot_int : (2 : ℤ) • (⊤ : Submodule ℤ (Fin 2 → ℤ)) ≠ ⊥ := by
  intro hbot
  have hmem : (2 : ℤ) • (![1, 0] : Fin 2 → ℤ) ∈ (2 : ℤ) • (⊤ : Submodule ℤ (Fin 2 → ℤ)) :=
    Submodule.smul_mem_pointwise_smul _ 2 ⊤ trivial
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 := congr_fun hmem 0; simp at h0

/-- Over $\mathbb{Z}$, the submodule $2\mathbb{Z}^2 \le \mathbb{Z}^2$ is proper. -/
theorem two_smul_top_ne_top_int : (2 : ℤ) • (⊤ : Submodule ℤ (Fin 2 → ℤ)) ≠ ⊤ := by
  intro htop
  have hmem : (![1, 0] : Fin 2 → ℤ) ∈ (2 : ℤ) • (⊤ : Submodule ℤ (Fin 2 → ℤ)) := by
    rw [htop]; trivial
  rcases hmem with ⟨v, _, hv⟩
  have h0 := congr_fun hv 0
  simp only [DistribSMul.toLinearMap_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero] at h0
  omega

/-- Over $\mathbb{Z}$, the submodule $2\mathbb{Z}^2 \le \mathbb{Z}^2$ is full. -/
theorem isFullRowSubmodule_two_smul_top_int :
    IsFullRowSubmodule ((2 : ℤ) • (⊤ : Submodule ℤ (Fin 2 → ℤ))) :=
  ⟨2, by decide, le_rfl⟩

/-- Over $\mathbb{Z}$, the first-axis submodule $\mathbb{Z}(1, 0) \le \mathbb{Z}^2$ is nonzero. -/
theorem span_singleton_one_zero_ne_bot_int : Submodule.span ℤ {![(1 : ℤ), 0]} ≠ ⊥ := by
  intro hbot
  have hmem : (![1, 0] : Fin 2 → ℤ) ∈ Submodule.span ℤ {![1, 0]} := Submodule.subset_span rfl
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 := congr_fun hmem 0; simp at h0

/-- Over $\mathbb{Z}$, the first-axis submodule $\mathbb{Z}(1, 0) \le \mathbb{Z}^2$ is proper. -/
theorem span_singleton_one_zero_ne_top_int : Submodule.span ℤ {![(1 : ℤ), 0]} ≠ ⊤ := by
  intro htop
  have hmem : (![0, 1] : Fin 2 → ℤ) ∈ Submodule.span ℤ {![1, 0]} := by rw [htop]; trivial
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have h1 := congr_fun hc 1; simp at h1

/-- Over $\mathbb{Z}$, the first-axis submodule $\mathbb{Z}(1, 0) \le \mathbb{Z}^2$ is not full. -/
theorem not_isFullRowSubmodule_span_singleton_one_zero_int :
    ¬ IsFullRowSubmodule (Submodule.span ℤ {![(1 : ℤ), 0]}) := by
  rintro ⟨c, hc0, hc⟩
  have hmem := hc (Submodule.smul_mem_pointwise_smul (![0, 1] : Fin 2 → ℤ) c ⊤ trivial)
  rcases Submodule.mem_span_singleton.mp hmem with ⟨q, hq⟩
  have h1 : 0 = c := by simpa using congr_fun hq 1
  exact hc0 h1.symm

/-- Non-vacuity witness: a proper nonzero full $\mathbb{Z}$-submodule of $\mathbb{Z}^2$ exists. -/
theorem exists_nontrivial_isFullRowSubmodule :
    ∃ W : Submodule ℤ (Fin 2 → ℤ), W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsFullRowSubmodule W :=
  ⟨(2 : ℤ) • (⊤ : Submodule ℤ (Fin 2 → ℤ)),
    two_smul_top_ne_bot_int, two_smul_top_ne_top_int, isFullRowSubmodule_two_smul_top_int⟩

/-- Non-tautology witness: a proper nonzero non-full submodule of $\mathbb{Z}^2$ exists. -/
theorem exists_nontrivial_not_isFullRowSubmodule :
    ∃ W : Submodule ℤ (Fin 2 → ℤ), W ≠ ⊥ ∧ W ≠ ⊤ ∧ ¬ IsFullRowSubmodule W :=
  ⟨Submodule.span ℤ {![1, 0]}, span_singleton_one_zero_ne_bot_int,
    span_singleton_one_zero_ne_top_int, not_isFullRowSubmodule_span_singleton_one_zero_int⟩

/-- Non-vacuity witness: there exists a proper nonzero full left ideal of $M_2(\mathbb{Z})$. -/
theorem exists_nontrivial_isFullMatrixLeftIdeal :
    ∃ I : Submodule M₂(ℤ) M₂(ℤ), I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsFullMatrixLeftIdeal I := by
  rcases exists_nontrivial_isFullRowSubmodule with ⟨W, hbot, htop, hW⟩
  refine ⟨leftIdealOrderIsoRowSubmodule.symm W, ?_, ?_, ?_⟩
  · intro h; exact hbot (leftIdealOrderIsoRowSubmodule.symm.injective (h.trans (map_bot _).symm))
  · intro h; exact htop (leftIdealOrderIsoRowSubmodule.symm.injective (h.trans (map_top _).symm))
  · rw [leftIdealOrderIsoRowSubmodule_symm_apply, isFullMatrixLeftIdeal_rowSubmoduleToLeftIdeal_iff]
    exact hW

/-- Non-tautology witness: a proper nonzero non-full left ideal of $M_2(\mathbb{Z})$ exists. -/
theorem exists_nontrivial_not_isFullMatrixLeftIdeal :
    ∃ I : Submodule M₂(ℤ) M₂(ℤ), I ≠ ⊥ ∧ I ≠ ⊤ ∧ ¬ IsFullMatrixLeftIdeal I := by
  rcases exists_nontrivial_not_isFullRowSubmodule with ⟨W, hbot, htop, hW⟩
  refine ⟨leftIdealOrderIsoRowSubmodule.symm W, ?_, ?_, ?_⟩
  · intro h; exact hbot (leftIdealOrderIsoRowSubmodule.symm.injective (h.trans (map_bot _).symm))
  · intro h; exact htop (leftIdealOrderIsoRowSubmodule.symm.injective (h.trans (map_top _).symm))
  · rw [leftIdealOrderIsoRowSubmodule_symm_apply, isFullMatrixLeftIdeal_rowSubmoduleToLeftIdeal_iff]
    exact hW

/-- The right-multiplied left ideal $I \beta = \{M \beta \mid M \in I\} \le M_2(R)$. -/
def rightMulLeftIdeal (I : Submodule M₂(R) M₂(R)) (β : M₂(R)) : Submodule M₂(R) M₂(R) :=
  I.map (LinearMap.mulRight M₂(R) β)

lemma rightMulLeftIdeal_def (I : Submodule M₂(R) M₂(R)) (β : M₂(R)) :
    rightMulLeftIdeal I β = I.map (LinearMap.mulRight M₂(R) β) := rfl

@[simp, grind =] lemma mem_rightMulLeftIdeal (I : Submodule M₂(R) M₂(R)) (β M : M₂(R)) :
    M ∈ rightMulLeftIdeal I β ↔ ∃ X ∈ I, X * β = M := Submodule.mem_map

/-- Right-multiplying $M_2(R)\alpha$ by $\beta \in M_2(R)$ yields $M_2(R)(\alpha\beta)$. -/
@[simp] theorem rightMulLeftIdeal_span_singleton (α β : M₂(R)) :
    rightMulLeftIdeal (Submodule.span M₂(R) {α}) β = Submodule.span M₂(R) {α * β} := by
  rw [rightMulLeftIdeal_def, LinearMap.map_span, Set.image_singleton]; rfl

/-- The upper-triangular Hermite normal form matrix $\binom{\varpi^a \; r}{0 \; \varpi^b}$. -/
def hnfMatrix (ϖ : R) (a b : ℕ) (r : R) : M₂(R) := twoRowMatrix ![ϖ ^ a, r] ![0, ϖ ^ b]

lemma hnfMatrix_def (ϖ : R) (a b : ℕ) (r : R) :
    hnfMatrix ϖ a b r = twoRowMatrix ![ϖ ^ a, r] ![0, ϖ ^ b] := rfl

@[simp] lemma hnfMatrix_zero_row (ϖ : R) (a b : ℕ) (r : R) :
    hnfMatrix ϖ a b r 0 = ![ϖ ^ a, r] := twoRowMatrix_zero_row _ _

@[simp] lemma hnfMatrix_one_row (ϖ : R) (a b : ℕ) (r : R) :
    hnfMatrix ϖ a b r 1 = ![0, ϖ ^ b] := twoRowMatrix_one_row _ _

@[simp] lemma det_hnfMatrix (ϖ : R) (a b : ℕ) (r : R) :
    (hnfMatrix ϖ a b r).det = ϖ ^ (a + b) := by
  rw [Matrix.det_fin_two]; simp [pow_add]

private lemma span_rows_hnfMatrix_le_of_sub_mem (ϖ : R) (a b : ℕ) {r₁ r₂ : R}
    (h : r₁ - r₂ ∈ Ideal.span {ϖ ^ b}) :
    Submodule.span R {![ϖ ^ a, r₁], ![0, ϖ ^ b]} ≤
      Submodule.span R {![ϖ ^ a, r₂], ![0, ϖ ^ b]} := by
  rcases Ideal.mem_span_singleton.mp h with ⟨q, hq⟩
  rw [Submodule.span_le]
  rintro _ (rfl | rfl)
  · have hvec : (![ϖ ^ a, r₁] : Fin 2 → R) = ![ϖ ^ a, r₂] + q • ![0, ϖ ^ b] := by
      ext j; fin_cases j
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]; linear_combination hq
    exact hvec ▸ Submodule.add_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ q (Submodule.subset_span (by simp)))
  · exact Submodule.subset_span (by simp)

private lemma span_rows_hnfMatrix_eq_of_rel (ϖ : R) (a b : ℕ) (r₁ r₂ : R)
    (h : (Ideal.span {ϖ ^ b}).quotientRel r₁ r₂) :
    Submodule.span R {![ϖ ^ a, r₁], ![0, ϖ ^ b]} =
      Submodule.span R {![ϖ ^ a, r₂], ![0, ϖ ^ b]} := by
  have hsub : r₁ - r₂ ∈ Ideal.span {ϖ ^ b} := (Submodule.quotientRel_def _).mp h
  have hsub' : r₂ - r₁ ∈ Ideal.span {ϖ ^ b} := by
    simpa only [neg_sub] using (Ideal.span {ϖ ^ b}).neg_mem hsub
  exact le_antisymm (span_rows_hnfMatrix_le_of_sub_mem ϖ a b hsub)
    (span_rows_hnfMatrix_le_of_sub_mem ϖ a b hsub')

/-- The Hermite normal form $R$-submodule of $R^2$ spanned by $(\varpi^a, r)$ and $(0, \varpi^b)$
for any lift $r \in R$ of $z \in R / (\varpi^b)$. -/
def hnfRowSubmodule (ϖ : R) (a b : ℕ) (z : R ⧸ Ideal.span {ϖ ^ b}) : Submodule R (Fin 2 → R) :=
  Quotient.lift (fun r : R ↦ Submodule.span R {![ϖ ^ a, r], ![0, ϖ ^ b]})
    (by exact span_rows_hnfMatrix_eq_of_rel ϖ a b) z

lemma hnfRowSubmodule_def (ϖ : R) (a b : ℕ) (z : R ⧸ Ideal.span {ϖ ^ b}) :
    hnfRowSubmodule ϖ a b z =
      Quotient.lift (fun r : R ↦ Submodule.span R {![ϖ ^ a, r], ![0, ϖ ^ b]})
        (by exact span_rows_hnfMatrix_eq_of_rel ϖ a b) z := rfl

@[simp, grind =] lemma hnfRowSubmodule_mk (ϖ : R) (a b : ℕ) (r : R) :
    hnfRowSubmodule ϖ a b (Ideal.Quotient.mk (Ideal.span {ϖ ^ b}) r) =
      Submodule.span R {![ϖ ^ a, r], ![0, ϖ ^ b]} := rfl

/-- The left ideal of $M_2(R)$ associated to `Matrix.hnfRowSubmodule`. -/
def hnfLeftIdeal (ϖ : R) (a b : ℕ) (z : R ⧸ Ideal.span {ϖ ^ b}) : Submodule M₂(R) M₂(R) :=
  rowSubmoduleToLeftIdeal (hnfRowSubmodule ϖ a b z)

lemma hnfLeftIdeal_def (ϖ : R) (a b : ℕ) (z : R ⧸ Ideal.span {ϖ ^ b}) :
    hnfLeftIdeal ϖ a b z = rowSubmoduleToLeftIdeal (hnfRowSubmodule ϖ a b z) := rfl

@[simp] lemma leftIdealToRowSubmodule_hnfLeftIdeal (ϖ : R) (a b : ℕ)
    (z : R ⧸ Ideal.span {ϖ ^ b}) :
    leftIdealToRowSubmodule (hnfLeftIdeal ϖ a b z) = hnfRowSubmodule ϖ a b z :=
  leftIdealToRowSubmodule_rowSubmoduleToLeftIdeal _

@[simp] lemma hnfLeftIdeal_mk (ϖ : R) (a b : ℕ) (r : R) :
    hnfLeftIdeal ϖ a b (Ideal.Quotient.mk (Ideal.span {ϖ ^ b}) r) =
      Submodule.span M₂(R) {hnfMatrix ϖ a b r} := by
  rw [hnfLeftIdeal_def, hnfRowSubmodule_mk, ← hnfMatrix_zero_row ϖ a b r,
    ← hnfMatrix_one_row ϖ a b r, rowSubmoduleToLeftIdeal_span_rows]

/-- The ideal of first coordinates $\mathrm{proj}_0(W) \le R$ of an $R$-submodule $W \le R^2$. -/
def fstProjIdeal (W : Submodule R (Fin 2 → R)) : Ideal R :=
  Submodule.map (LinearMap.proj (R := R) (0 : Fin 2)) W

lemma fstProjIdeal_def (W : Submodule R (Fin 2 → R)) :
    fstProjIdeal W = Submodule.map (LinearMap.proj (R := R) (0 : Fin 2)) W := rfl

/-- Membership in `Matrix.fstProjIdeal W`: $x$ lies in $\mathrm{proj}_0(W)$ if and only if
$(x, y) \in W$ for some $y \in R$. -/
lemma mem_fstProjIdeal_iff (W : Submodule R (Fin 2 → R)) (x : R) :
    x ∈ fstProjIdeal W ↔ ∃ y : R, ![x, y] ∈ W := by
  simp only [fstProjIdeal_def, Submodule.mem_map, LinearMap.proj_apply]
  refine ⟨fun ⟨v, hv, h⟩ ↦ ⟨v 1, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨![x, y], hy, rfl⟩⟩
  have heta : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  exact h ▸ heta.symm ▸ hv

private lemma fstProjIdeal_ne_bot {W : Submodule R (Fin 2 → R)} (hW : IsFullRowSubmodule W) :
    fstProjIdeal W ≠ ⊥ := by
  rcases hW with ⟨c, hc0, hc⟩
  intro hbot
  have hmem := hc (Submodule.smul_mem_pointwise_smul (![1, 0] : Fin 2 → R) c ⊤ trivial)
  have hc_in : c ∈ fstProjIdeal W := (mem_fstProjIdeal_iff W c).mpr ⟨0, by simpa using hmem⟩
  rw [hbot, Ideal.mem_bot] at hc_in; exact hc0 hc_in

/-- The second-axis ideal $\{x \in R \mid (0, x) \in W\} \le R$ of an $R$-submodule $W \le R^2$. -/
def sndAxisIdeal (W : Submodule R (Fin 2 → R)) : Ideal R where
  carrier := {x : R | ![0, x] ∈ W}
  zero_mem' := by
    have h0 : (![0, (0 : R)] : Fin 2 → R) = 0 := by ext i; fin_cases i <;> rfl
    rw [Set.mem_ofPred, h0]; exact W.zero_mem
  add_mem' {x y} hx hy := by
    have hadd : (![0, x + y] : Fin 2 → R) = ![0, x] + ![0, y] := by ext i; fin_cases i <;> simp
    rw [Set.mem_ofPred] at hx hy ⊢; rw [hadd]; exact W.add_mem hx hy
  smul_mem' c {x} hx := by
    have hsmul : (![0, c • x] : Fin 2 → R) = c • ![0, x] := by ext i; fin_cases i <;> simp
    rw [Set.mem_ofPred] at hx ⊢; rw [hsmul]; exact W.smul_mem c hx

lemma sndAxisIdeal_def (W : Submodule R (Fin 2 → R)) :
    (sndAxisIdeal W : Set R) = {x : R | ![0, x] ∈ W} := rfl

@[simp, grind =] lemma mem_sndAxisIdeal_iff (W : Submodule R (Fin 2 → R)) (x : R) :
    x ∈ sndAxisIdeal W ↔ ![0, x] ∈ W := Iff.rfl

private lemma sndAxisIdeal_ne_bot {W : Submodule R (Fin 2 → R)} (hW : IsFullRowSubmodule W) :
    sndAxisIdeal W ≠ ⊥ := by
  rcases hW with ⟨c, hc0, hc⟩
  intro hbot
  have hmem := hc (Submodule.smul_mem_pointwise_smul (![0, 1] : Fin 2 → R) c ⊤ trivial)
  have hc_in : c ∈ sndAxisIdeal W := by rw [mem_sndAxisIdeal_iff]; simpa using hmem
  rw [hbot, Ideal.mem_bot] at hc_in; exact hc0 hc_in

@[simp] lemma fstProjIdeal_hnfRowSubmodule (ϖ : R) (a b : ℕ) (z : R ⧸ Ideal.span {ϖ ^ b}) :
    fstProjIdeal (hnfRowSubmodule ϖ a b z) = Ideal.span {ϖ ^ a} := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  apply le_antisymm
  · intro x hx
    rw [mem_fstProjIdeal_iff, hnfRowSubmodule_mk] at hx
    rcases hx with ⟨y, hy⟩
    rcases Submodule.mem_span_pair.mp hy with ⟨u, v, huv⟩
    have h0 := congr_fun huv 0
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero,
      add_zero] at h0
    exact Ideal.mem_span_singleton.mpr ⟨u, by linear_combination -h0⟩
  · rw [Ideal.span_singleton_le_iff_mem, mem_fstProjIdeal_iff, hnfRowSubmodule_mk]
    exact ⟨r, Submodule.subset_span (by simp)⟩

end MoritaRowSubmodule

section DomainFullMatrixLeftIdeal

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain $R$, right-multiplying a full left ideal $I \le M_2(R)$ by
$\beta \in M_2(R)$ with $\det \beta \neq 0$ yields a full left ideal $I\beta$. -/
theorem IsFullMatrixLeftIdeal.rightMulLeftIdeal {I : Submodule M₂(R) M₂(R)}
    (hI : IsFullMatrixLeftIdeal I) {β : M₂(R)} (hβ : β.det ≠ 0) :
    IsFullMatrixLeftIdeal (Matrix.rightMulLeftIdeal I β) := by
  rcases hI with ⟨c, hc0, hc⟩
  refine ⟨c * β.det, mul_ne_zero hc0 hβ, ?_⟩
  have hmem : c • β ∈ Matrix.rightMulLeftIdeal I β := ⟨c • (1 : M₂(R)), hc, by simp⟩
  have hadj : (c * β.det) • (1 : M₂(R)) = β.adjugate • (c • β) := by
    rw [smul_eq_mul, mul_smul_comm, Matrix.adjugate_mul, smul_smul]
  exact hadj ▸ (Matrix.rightMulLeftIdeal I β).smul_mem β.adjugate hmem

/-- Over an integral domain $R$, for $\det \alpha \neq 0$, $M_2(R)\alpha = M_2(R)\alpha'$ if and
only if $\alpha' = u \alpha$ for some $u \in M_2(R)^\times$. -/
theorem span_singleton_eq_span_singleton_iff_exists_units_mul
    {α α' : M₂(R)} (hα : α.det ≠ 0) :
    Submodule.span M₂(R) {α} = Submodule.span M₂(R) {α'} ↔
      ∃ u : M₂(R)ˣ, α' = (u : M₂(R)) * α := by
  constructor
  · intro heq
    have h1 : α' ∈ Submodule.span M₂(R) {α} := heq ▸ Submodule.subset_span rfl
    have h2 : α ∈ Submodule.span M₂(R) {α'} := heq.symm ▸ Submodule.subset_span rfl
    rcases Submodule.mem_span_singleton.mp h1 with ⟨γ₁, hγ₁⟩
    rcases Submodule.mem_span_singleton.mp h2 with ⟨γ₂, hγ₂⟩
    have hγ₁' : α' = γ₁ * α := hγ₁.symm
    have hγ₂' : α = (γ₂ * γ₁) * α := by rw [Matrix.mul_assoc, ← hγ₁']; exact hγ₂.symm
    have hmul : (γ₂ * γ₁) * (α * α.adjugate) = α * α.adjugate := by
      rw [← Matrix.mul_assoc (γ₂ * γ₁) α α.adjugate, ← hγ₂']
    rw [Matrix.mul_adjugate, mul_smul_comm, mul_one] at hmul
    have hγ₂₁ : γ₂ * γ₁ = 1 := by
      ext i j
      have hij := congr_arg (fun M : M₂(R) ↦ M i j) hmul
      exact mul_left_cancel₀ hα (by simpa only [Matrix.smul_apply, smul_eq_mul] using hij)
    have hdet : γ₁.det * γ₂.det = 1 := by rw [mul_comm, ← Matrix.det_mul, hγ₂₁, Matrix.det_one]
    exact ⟨((Matrix.isUnit_iff_isUnit_det γ₁).mpr (IsUnit.of_mul_eq_one γ₂.det hdet)).unit, hγ₁'⟩
  · rintro ⟨u, rfl⟩
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_span_singleton.mpr ⟨↑u⁻¹, by simp [smul_eq_mul, ← Matrix.mul_assoc]⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.smul_mem _ (u : M₂(R)) (Submodule.subset_span rfl)

/-- Over an integral domain $R$, for $\varpi \neq 0$, the second-axis ideal of
`Matrix.hnfRowSubmodule ϖ a b z` equals $(\varpi^b)$. -/
lemma sndAxisIdeal_hnfRowSubmodule {ϖ : R} (hϖ : ϖ ≠ 0) (a b : ℕ)
    (z : R ⧸ Ideal.span {ϖ ^ b}) :
    sndAxisIdeal (hnfRowSubmodule ϖ a b z) = Ideal.span {ϖ ^ b} := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  apply le_antisymm
  · intro x hx
    rw [mem_sndAxisIdeal_iff, hnfRowSubmodule_mk] at hx
    rcases Submodule.mem_span_pair.mp hx with ⟨u, v, huv⟩
    have h0 := congr_fun huv 0
    have h1 := congr_fun huv 1
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_zero, add_zero] at h0 h1
    have hu : u = 0 := (mul_eq_zero.mp h0).resolve_right (pow_ne_zero a hϖ)
    rw [hu, zero_mul, zero_add] at h1
    exact Ideal.mem_span_singleton.mpr ⟨v, by linear_combination -h1⟩
  · rw [Ideal.span_singleton_le_iff_mem, mem_sndAxisIdeal_iff, hnfRowSubmodule_mk]
    exact Submodule.subset_span (by simp)

/-- Over an integral domain $R$, for $\varpi \neq 0$, `Matrix.hnfRowSubmodule` is full in $R^2$. -/
lemma isFullRowSubmodule_hnfRowSubmodule {ϖ : R} (hϖ : ϖ ≠ 0) (a b : ℕ)
    (z : R ⧸ Ideal.span {ϖ ^ b}) : IsFullRowSubmodule (hnfRowSubmodule ϖ a b z) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hdet_r : (hnfMatrix ϖ a b r).det ≠ 0 := by simp [pow_ne_zero _ hϖ]
  rw [← isFullMatrixLeftIdeal_rowSubmoduleToLeftIdeal_iff, ← hnfLeftIdeal_def, hnfLeftIdeal_mk]
  exact isFullMatrixLeftIdeal_span_singleton_of_det_ne_zero hdet_r

/-- Over an integral domain $R$, for $\varpi \neq 0$, `Matrix.hnfLeftIdeal` is full in $M_2(R)$. -/
lemma isFullMatrixLeftIdeal_hnfLeftIdeal {ϖ : R} (hϖ : ϖ ≠ 0) (a b : ℕ)
    (z : R ⧸ Ideal.span {ϖ ^ b}) : IsFullMatrixLeftIdeal (hnfLeftIdeal ϖ a b z) := by
  rw [hnfLeftIdeal_def, isFullMatrixLeftIdeal_rowSubmoduleToLeftIdeal_iff]
  exact isFullRowSubmodule_hnfRowSubmodule hϖ a b z

end DomainFullMatrixLeftIdeal

section DVRHermiteNormalForm

open scoped Pointwise

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private lemma span_pow_eq_span_pow_iff {ϖ : R} (hϖ : Irreducible ϖ) (m n : ℕ) :
    Ideal.span {ϖ ^ m} = Ideal.span {ϖ ^ n} ↔ m = n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 : ϖ ^ m ∣ ϖ ^ n := Ideal.mem_span_singleton.mp (h ▸ Ideal.subset_span rfl)
  have h2 : ϖ ^ n ∣ ϖ ^ m := Ideal.mem_span_singleton.mp (h.symm ▸ Ideal.subset_span rfl)
  have hv1 : (m : ℕ∞) ≤ n := by
    simpa only [hϖ.addVal_pow] using IsDiscreteValuationRing.addVal_le_iff_dvd.mpr h1
  have hv2 : (n : ℕ∞) ≤ m := by
    simpa only [hϖ.addVal_pow] using IsDiscreteValuationRing.addVal_le_iff_dvd.mpr h2
  exact Nat.cast_inj.mp (le_antisymm hv1 hv2)

private lemma hnfRowSubmodule_bijective {ϖ : R} (hϖ : Irreducible ϖ) :
    Function.Bijective
      (fun p : Σ (_ : ℕ) (b : ℕ), (R ⧸ Ideal.span {ϖ ^ b}) ↦
        (⟨hnfRowSubmodule ϖ p.1 p.2.1 p.2.2,
          isFullRowSubmodule_hnfRowSubmodule hϖ.ne_zero p.1 p.2.1 p.2.2⟩ :
          {W : Submodule R (Fin 2 → R) // IsFullRowSubmodule W})) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a₁, b₁, r₁⟩ ⟨a₂, b₂, r₂⟩ heq
    have heq' : hnfRowSubmodule ϖ a₁ b₁ r₁ = hnfRowSubmodule ϖ a₂ b₂ r₂ :=
      congr_arg Subtype.val heq
    have ha : a₁ = a₂ := by
      have h := congr_arg fstProjIdeal heq'
      rwa [fstProjIdeal_hnfRowSubmodule, fstProjIdeal_hnfRowSubmodule,
        span_pow_eq_span_pow_iff hϖ] at h
    subst ha
    have hb : b₁ = b₂ := by
      have h := congr_arg sndAxisIdeal heq'
      rwa [sndAxisIdeal_hnfRowSubmodule hϖ.ne_zero, sndAxisIdeal_hnfRowSubmodule hϖ.ne_zero,
        span_pow_eq_span_pow_iff hϖ] at h
    subst hb
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq ?_)))
    obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective r₁
    obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective r₂
    have hx₁ : ![ϖ ^ a₁, x₁] ∈ hnfRowSubmodule ϖ a₁ b₁ (Ideal.Quotient.mk _ x₂) := by
      rw [← heq', hnfRowSubmodule_mk]; exact Submodule.subset_span (by simp)
    have hx₂ : ![ϖ ^ a₁, x₂] ∈ hnfRowSubmodule ϖ a₁ b₁ (Ideal.Quotient.mk _ x₂) := by
      rw [hnfRowSubmodule_mk]; exact Submodule.subset_span (by simp)
    have hvec : (![0, x₁ - x₂] : Fin 2 → R) = ![ϖ ^ a₁, x₁] - ![ϖ ^ a₁, x₂] := by
      ext j; fin_cases j <;> simp
    have hsub : ![0, x₁ - x₂] ∈ hnfRowSubmodule ϖ a₁ b₁ (Ideal.Quotient.mk _ x₂) :=
      hvec ▸ Submodule.sub_mem _ hx₁ hx₂
    rw [← mem_sndAxisIdeal_iff, sndAxisIdeal_hnfRowSubmodule hϖ.ne_zero] at hsub
    exact Ideal.Quotient.eq.mpr hsub
  · rintro ⟨W, hW⟩
    rcases IsDiscreteValuationRing.ideal_eq_span_pow_irreducible (fstProjIdeal_ne_bot hW) hϖ with
      ⟨a, ha⟩
    rcases IsDiscreteValuationRing.ideal_eq_span_pow_irreducible (sndAxisIdeal_ne_bot hW) hϖ with
      ⟨b, hb⟩
    have hex : ∃ r : R, ![ϖ ^ a, r] ∈ W := by
      rw [← mem_fstProjIdeal_iff, ha]; exact Ideal.subset_span rfl
    rcases hex with ⟨r, hr⟩
    have hb_mem : ![0, ϖ ^ b] ∈ W := by
      rw [← mem_sndAxisIdeal_iff, hb]; exact Ideal.subset_span rfl
    refine ⟨⟨a, b, Ideal.Quotient.mk _ r⟩, Subtype.ext ?_⟩
    dsimp only; rw [hnfRowSubmodule_mk]
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ (rfl | rfl); exacts [hr, hb_mem]
    · intro w hw
      have hw0 : w 0 ∈ Ideal.span {ϖ ^ a} := by rw [← ha]; exact ⟨w, hw, rfl⟩
      rcases Ideal.mem_span_singleton.mp hw0 with ⟨q, hq⟩
      have hdiff : w - q • ![ϖ ^ a, r] ∈ W := W.sub_mem hw (W.smul_mem q hr)
      have hdiff_eq : w - q • ![ϖ ^ a, r] = ![0, w 1 - q * r] := by
        ext j; fin_cases j
        · simp only [Fin.zero_eta, Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_zero,
            smul_eq_mul, hq]; ring
        · simp
      rw [hdiff_eq, ← mem_sndAxisIdeal_iff, hb] at hdiff
      rcases Ideal.mem_span_singleton.mp hdiff with ⟨u, hu⟩
      have hw_eq : w = q • ![ϖ ^ a, r] + u • ![0, ϖ ^ b] := by
        ext j; fin_cases j
        · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero,
            smul_eq_mul, mul_zero, add_zero, hq]; ring
        · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_one,
            Matrix.cons_val_zero, smul_eq_mul]; linear_combination hu
      exact hw_eq ▸ Submodule.add_mem _ (Submodule.smul_mem _ q (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ u (Submodule.subset_span (by simp)))

/-- The Hermite normal form bijection between full $R$-submodules of $R^2$ and triples $(a, b, z)$
over a discrete valuation ring $R$ with irreducible uniformizer $\varpi$. -/
noncomputable def fullRowSubmoduleEquivHNF {ϖ : R} (hϖ : Irreducible ϖ) :
    {W : Submodule R (Fin 2 → R) // IsFullRowSubmodule W} ≃
      Σ (_ : ℕ) (b : ℕ), (R ⧸ Ideal.span {ϖ ^ b}) :=
  (Equiv.ofBijective
    (fun p : Σ (_ : ℕ) (b : ℕ), (R ⧸ Ideal.span {ϖ ^ b}) ↦
      (⟨hnfRowSubmodule ϖ p.1 p.2.1 p.2.2,
        isFullRowSubmodule_hnfRowSubmodule hϖ.ne_zero p.1 p.2.1 p.2.2⟩ :
        {W : Submodule R (Fin 2 → R) // IsFullRowSubmodule W}))
    (by exact hnfRowSubmodule_bijective hϖ)).symm

@[simp] theorem fullRowSubmoduleEquivHNF_symm_apply {ϖ : R} (hϖ : Irreducible ϖ)
    (p : Σ (_ : ℕ) (b : ℕ), (R ⧸ Ideal.span {ϖ ^ b})) :
    ↑((fullRowSubmoduleEquivHNF hϖ).symm p) = hnfRowSubmodule ϖ p.1 p.2.1 p.2.2 := rfl

@[simp] theorem fullRowSubmoduleEquivHNF_hnfRowSubmodule {ϖ : R} (hϖ : Irreducible ϖ) (a b : ℕ)
    (z : R ⧸ Ideal.span {ϖ ^ b}) (hW : IsFullRowSubmodule (hnfRowSubmodule ϖ a b z)) :
    fullRowSubmoduleEquivHNF hϖ ⟨hnfRowSubmodule ϖ a b z, hW⟩ = ⟨a, b, z⟩ :=
  (fullRowSubmoduleEquivHNF hϖ).eq_symm_apply.mp
    (Subtype.ext (fullRowSubmoduleEquivHNF_symm_apply hϖ ⟨a, b, z⟩).symm)

/-- The Hermite normal form bijection between full left ideals of $M_2(R)$ and triples $(a, b, z)$
over a discrete valuation ring $R$ with irreducible uniformizer $\varpi$. -/
noncomputable def fullMatrixLeftIdealEquivHNF {ϖ : R} (hϖ : Irreducible ϖ) :
    {I : Submodule M₂(R) M₂(R) // IsFullMatrixLeftIdeal I} ≃
      Σ (_ : ℕ) (b : ℕ), (R ⧸ Ideal.span {ϖ ^ b}) :=
  (Equiv.subtypeEquiv leftIdealOrderIsoRowSubmodule.toEquiv fun I ↦
    (isFullRowSubmodule_leftIdealOrderIsoRowSubmodule_iff I).symm).trans
    (fullRowSubmoduleEquivHNF hϖ)

lemma fullMatrixLeftIdealEquivHNF_def {ϖ : R} (hϖ : Irreducible ϖ) :
    fullMatrixLeftIdealEquivHNF hϖ =
      (Equiv.subtypeEquiv leftIdealOrderIsoRowSubmodule.toEquiv fun I ↦
        (isFullRowSubmodule_leftIdealOrderIsoRowSubmodule_iff I).symm).trans
        (fullRowSubmoduleEquivHNF hϖ) := rfl

@[simp] theorem fullMatrixLeftIdealEquivHNF_symm_apply {ϖ : R} (hϖ : Irreducible ϖ)
    (p : Σ (_ : ℕ) (b : ℕ), (R ⧸ Ideal.span {ϖ ^ b})) :
    ↑((fullMatrixLeftIdealEquivHNF hϖ).symm p) = hnfLeftIdeal ϖ p.1 p.2.1 p.2.2 := rfl

@[simp] theorem fullMatrixLeftIdealEquivHNF_hnfLeftIdeal {ϖ : R} (hϖ : Irreducible ϖ) (a b : ℕ)
    (z : R ⧸ Ideal.span {ϖ ^ b}) (hI : IsFullMatrixLeftIdeal (hnfLeftIdeal ϖ a b z)) :
    fullMatrixLeftIdealEquivHNF hϖ ⟨hnfLeftIdeal ϖ a b z, hI⟩ = ⟨a, b, z⟩ :=
  (fullMatrixLeftIdealEquivHNF hϖ).eq_symm_apply.mp (Subtype.ext rfl)

/-- A full left ideal $I \le M_2(R)$ maps to $(a, b, z)$ under `Matrix.fullMatrixLeftIdealEquivHNF`
if and only if $I$ equals `Matrix.hnfLeftIdeal`. -/
theorem fullMatrixLeftIdealEquivHNF_eq_iff {ϖ : R} (hϖ : Irreducible ϖ)
    (I : {I : Submodule M₂(R) M₂(R) // IsFullMatrixLeftIdeal I})
    (a b : ℕ) (z : R ⧸ Ideal.span {ϖ ^ b}) :
    fullMatrixLeftIdealEquivHNF hϖ I = ⟨a, b, z⟩ ↔ I.1 = hnfLeftIdeal ϖ a b z := by
  rw [← (fullMatrixLeftIdealEquivHNF hϖ).eq_symm_apply, Subtype.ext_iff]; rfl

/-- If $I$ has invariants $(a, b, z)$, then $\Phi(I)$ equals `Matrix.hnfRowSubmodule`. -/
lemma leftIdealOrderIsoRowSubmodule_eq_hnfRowSubmodule_of_equivHNF {ϖ : R} (hϖ : Irreducible ϖ)
    {I : Submodule M₂(R) M₂(R)} (hI : IsFullMatrixLeftIdeal I) {a b : ℕ}
    {z : R ⧸ Ideal.span {ϖ ^ b}} (hp : fullMatrixLeftIdealEquivHNF hϖ ⟨I, hI⟩ = ⟨a, b, z⟩) :
    leftIdealOrderIsoRowSubmodule I = hnfRowSubmodule ϖ a b z := by
  have hI_eq : I = hnfLeftIdeal ϖ a b z :=
    (fullMatrixLeftIdealEquivHNF_eq_iff hϖ ⟨I, hI⟩ a b z).mp hp
  rw [hI_eq, leftIdealOrderIsoRowSubmodule_apply, leftIdealToRowSubmodule_hnfLeftIdeal]

/-- For any full left ideal $I \le M_2(R)$, $\mathfrak{a}_0(\Phi(I)) = (\varpi^a)$ where $a$ is the
first invariant of `Matrix.fullMatrixLeftIdealEquivHNF`. -/
theorem fstProjIdeal_leftIdealOrderIsoRowSubmodule_eq_span_pow {ϖ : R} (hϖ : Irreducible ϖ)
    (I : {I : Submodule M₂(R) M₂(R) // IsFullMatrixLeftIdeal I}) :
    fstProjIdeal (leftIdealOrderIsoRowSubmodule I.1) =
      Ideal.span {ϖ ^ (fullMatrixLeftIdealEquivHNF hϖ I).1} := by
  rcases hp : fullMatrixLeftIdealEquivHNF hϖ I with ⟨a, b, z⟩
  rw [leftIdealOrderIsoRowSubmodule_eq_hnfRowSubmodule_of_equivHNF hϖ I.2 hp,
    fstProjIdeal_hnfRowSubmodule]

/-- For any full left ideal $I \le M_2(R)$, $\mathfrak{a}_1(\Phi(I)) = (\varpi^b)$ where $b$ is the
second invariant of `Matrix.fullMatrixLeftIdealEquivHNF`. -/
theorem sndAxisIdeal_leftIdealOrderIsoRowSubmodule_eq_span_pow {ϖ : R} (hϖ : Irreducible ϖ)
    (I : {I : Submodule M₂(R) M₂(R) // IsFullMatrixLeftIdeal I}) :
    sndAxisIdeal (leftIdealOrderIsoRowSubmodule I.1) =
      Ideal.span {ϖ ^ (fullMatrixLeftIdealEquivHNF hϖ I).2.1} := by
  rcases hp : fullMatrixLeftIdealEquivHNF hϖ I with ⟨a, b, z⟩
  rw [leftIdealOrderIsoRowSubmodule_eq_hnfRowSubmodule_of_equivHNF hϖ I.2 hp,
    sndAxisIdeal_hnfRowSubmodule hϖ.ne_zero]

/-- Over a discrete valuation ring $R$, a left ideal $I \le M_2(R)$ is full if and only if
$I = M_2(R)\alpha$ for some $\alpha \in M_2(R)$ with $\det \alpha \neq 0$. -/
theorem isFullMatrixLeftIdeal_iff_exists_det_ne_zero_span (I : Submodule M₂(R) M₂(R)) :
    IsFullMatrixLeftIdeal I ↔ ∃ α : M₂(R), α.det ≠ 0 ∧ I = Submodule.span M₂(R) {α} := by
  constructor
  · intro hI
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    rcases hp : fullMatrixLeftIdealEquivHNF hϖ ⟨I, hI⟩ with ⟨a, b, z⟩
    have hI_eq : I = hnfLeftIdeal ϖ a b z :=
      (fullMatrixLeftIdealEquivHNF_eq_iff hϖ ⟨I, hI⟩ a b z).mp hp
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨hnfMatrix ϖ a b r, by simp [pow_ne_zero _ hϖ.ne_zero], by rw [hI_eq, hnfLeftIdeal_mk]⟩
  · rintro ⟨α, hα, rfl⟩
    exact isFullMatrixLeftIdeal_span_singleton_of_det_ne_zero hα

/-- The intrinsic reduced-norm valuation order $v_R(\det \alpha) \in \mathbb{N}$ of any non-singular
generator $\alpha$ of a full left ideal $I \le M_2(R)$. -/
noncomputable def fullMatrixLeftIdealNormOrd
    {I : Submodule M₂(R) M₂(R)} (hI : IsFullMatrixLeftIdeal I) : ℕ :=
  (IsDiscreteValuationRing.addVal R
    (Classical.choose ((isFullMatrixLeftIdeal_iff_exists_det_ne_zero_span I).mp hI)).det).toNat

lemma fullMatrixLeftIdealNormOrd_def
    {I : Submodule M₂(R) M₂(R)} (hI : IsFullMatrixLeftIdeal I) :
    fullMatrixLeftIdealNormOrd hI = (IsDiscreteValuationRing.addVal R
      (Classical.choose ((isFullMatrixLeftIdeal_iff_exists_det_ne_zero_span I).mp hI)).det).toNat :=
  rfl

/-- For any non-singular generator $\alpha$ of $I$, $v_R(\det \alpha)$ equals the cast of
`Matrix.fullMatrixLeftIdealNormOrd` in $\mathbb{N}_\infty$. -/
theorem coe_fullMatrixLeftIdealNormOrd_eq_addVal_det {I : Submodule M₂(R) M₂(R)}
    (hI : IsFullMatrixLeftIdeal I) {α : M₂(R)} (hα : α.det ≠ 0)
    (hspan : I = Submodule.span M₂(R) {α}) :
    (fullMatrixLeftIdealNormOrd hI : ℕ∞) = IsDiscreteValuationRing.addVal R α.det := by
  set α₀ := Classical.choose ((isFullMatrixLeftIdeal_iff_exists_det_ne_zero_span I).mp hI)
  obtain ⟨hα₀, hspan₀⟩ :=
    Classical.choose_spec ((isFullMatrixLeftIdeal_iff_exists_det_ne_zero_span I).mp hI)
  have heq : Submodule.span M₂(R) {α} = Submodule.span M₂(R) {α₀} := hspan.symm.trans hspan₀
  rcases (span_singleton_eq_span_singleton_iff_exists_units_mul hα).mp heq with ⟨u, hu⟩
  have hval : IsDiscreteValuationRing.addVal R α₀.det = IsDiscreteValuationRing.addVal R α.det := by
    rw [hu, Matrix.det_mul, IsDiscreteValuationRing.addVal_mul]
    have hu_unit : IsUnit ((u : M₂(R)).det) := (Matrix.isUnit_iff_isUnit_det _).mp u.isUnit
    rw [IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu_unit, zero_add]
  rw [fullMatrixLeftIdealNormOrd_def,
    ENat.natCast_toNat (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hα₀), hval]

/-- The reduced-norm valuation order of `Matrix.hnfLeftIdeal` equals $a + b$. -/
@[simp] theorem fullMatrixLeftIdealNormOrd_hnfLeftIdeal {ϖ : R} (hϖ : Irreducible ϖ) (a b : ℕ)
    (z : R ⧸ Ideal.span {ϖ ^ b}) (hI : IsFullMatrixLeftIdeal (hnfLeftIdeal ϖ a b z)) :
    fullMatrixLeftIdealNormOrd hI = a + b := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hdet : (hnfMatrix ϖ a b r).det ≠ 0 := by simp [pow_ne_zero _ hϖ.ne_zero]
  have hcoe := coe_fullMatrixLeftIdealNormOrd_eq_addVal_det hI hdet (hnfLeftIdeal_mk ϖ a b r)
  rw [det_hnfMatrix, hϖ.addVal_pow] at hcoe
  exact ENat.natCast_inj.mp hcoe

/-- For every full left ideal $I \le M_2(R)$, `Matrix.fullMatrixLeftIdealNormOrd` equals $a + b$
under `Matrix.fullMatrixLeftIdealEquivHNF`. -/
theorem fullMatrixLeftIdealNormOrd_eq_add_equivHNF {ϖ : R} (hϖ : Irreducible ϖ)
    {I : Submodule M₂(R) M₂(R)} (hI : IsFullMatrixLeftIdeal I) :
    fullMatrixLeftIdealNormOrd hI = (fullMatrixLeftIdealEquivHNF hϖ ⟨I, hI⟩).1 +
      (fullMatrixLeftIdealEquivHNF hϖ ⟨I, hI⟩).2.1 := by
  rcases hp : fullMatrixLeftIdealEquivHNF hϖ ⟨I, hI⟩ with ⟨a, b, z⟩
  have hI_eq : I = hnfLeftIdeal ϖ a b z :=
    (fullMatrixLeftIdealEquivHNF_eq_iff hϖ ⟨I, hI⟩ a b z).mp hp
  clear hp; subst hI_eq
  exact fullMatrixLeftIdealNormOrd_hnfLeftIdeal hϖ a b z hI

/-- For any $\alpha \in M_2(R)$ with $\det \alpha \neq 0$, $v_R(\det \alpha) = a + b$ where
$(a, b, z)$ is the Hermite normal form datum of $M_2(R)\alpha$. -/
theorem addVal_det_eq_add_fullMatrixLeftIdealEquivHNF {ϖ : R} (hϖ : Irreducible ϖ)
    {α : M₂(R)} (hα : α.det ≠ 0) :
    IsDiscreteValuationRing.addVal R α.det = ((fullMatrixLeftIdealEquivHNF hϖ
        ⟨Submodule.span M₂(R) {α}, isFullMatrixLeftIdeal_span_singleton_of_det_ne_zero hα⟩).1 +
      (fullMatrixLeftIdealEquivHNF hϖ
        ⟨Submodule.span M₂(R) {α}, isFullMatrixLeftIdeal_span_singleton_of_det_ne_zero hα⟩).2.1 :
      ℕ) := by
  have hI := isFullMatrixLeftIdeal_span_singleton_of_det_ne_zero hα
  rw [← coe_fullMatrixLeftIdealNormOrd_eq_addVal_det hI hα rfl,
    fullMatrixLeftIdealNormOrd_eq_add_equivHNF hϖ hI]

/-- For a full left ideal $I \le M_2(R)$ and $\beta \in M_2(R)$ with $\det \beta \neq 0$,
$v_R(I\beta) = v_R(I) + v_R(\det \beta)$ in $\mathbb{N}_\infty$. -/
theorem coe_fullMatrixLeftIdealNormOrd_rightMulLeftIdeal {I : Submodule M₂(R) M₂(R)}
    (hI : IsFullMatrixLeftIdeal I) {β : M₂(R)} (hβ : β.det ≠ 0) :
    (fullMatrixLeftIdealNormOrd (hI.rightMulLeftIdeal hβ) : ℕ∞) =
      fullMatrixLeftIdealNormOrd hI + IsDiscreteValuationRing.addVal R β.det := by
  rcases (isFullMatrixLeftIdeal_iff_exists_det_ne_zero_span I).mp hI with ⟨α, hα, hspan⟩
  have hspanβ : rightMulLeftIdeal I β = Submodule.span M₂(R) {α * β} := by
    rw [hspan, rightMulLeftIdeal_span_singleton]
  have hαβ : (α * β).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hα hβ
  rw [coe_fullMatrixLeftIdealNormOrd_eq_addVal_det (hI.rightMulLeftIdeal hβ) hαβ hspanβ,
    Matrix.det_mul, IsDiscreteValuationRing.addVal_mul,
    coe_fullMatrixLeftIdealNormOrd_eq_addVal_det hI hα hspan]

/-- In $\mathbb{N}$, $v_R(I\beta)$ equals $v_R(I) + (v_R(\det \beta))_{\mathrm{nat}}$ whenever
$\det \beta \neq 0$. -/
theorem fullMatrixLeftIdealNormOrd_rightMulLeftIdeal {I : Submodule M₂(R) M₂(R)}
    (hI : IsFullMatrixLeftIdeal I) {β : M₂(R)} (hβ : β.det ≠ 0) :
    fullMatrixLeftIdealNormOrd (hI.rightMulLeftIdeal hβ) =
      fullMatrixLeftIdealNormOrd hI + (IsDiscreteValuationRing.addVal R β.det).toNat := by
  have htop : IsDiscreteValuationRing.addVal R β.det ≠ ⊤ :=
    IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hβ
  apply ENat.natCast_inj.mp
  rw [coe_fullMatrixLeftIdealNormOrd_rightMulLeftIdeal hI hβ, Nat.cast_add, ENat.natCast_toNat htop]

end DVRHermiteNormalForm

end Matrix
