module

public import PaperLib.LinearAlgebra.QuadraticForm.FiniteNormalForm
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Border-Deletion Classification and Counting of Symmetric Matrices over Odd Finite Fields

Develops the head-border representation `Matrix.headBorder`, congruence lifting via
`Matrix.blockUnit`, the three-case rank and hyperbolic/elliptic type classification for
symmetric matrices over finite fields of odd characteristic, and the resulting MacWilliams (1969)
and Schmidt (2020) counting formulas.

## Main declarations

* `Matrix.headBorder`, `Matrix.isSymm_headBorder_iff`, `Matrix.headBorder_decomp`,
  `Matrix.symmBorderEquiv`: bordering and decomposing `(m + 1) × (m + 1)` symmetric matrices.
* `Matrix.blockUnit`, `Matrix.isUnit_blockUnit`, `Matrix.headBorder_congr_fromUnit`:
  congruence lifting to bordered matrices.
* `Matrix.rank_border_of_not_mem_range`, `Matrix.isHyperbolicSymm_border_of_not_mem_range`,
  `Matrix.isEllipticSymm_border_of_not_mem_range`: Case 1 (`y ∉ range B.mulVecLin`).
* `Matrix.rank_border_of_mem_range_ne`, `Matrix.isHyperbolicSymm_border_of_mem_range_ne_iff`,
  `Matrix.isEllipticSymm_border_of_mem_range_ne_iff`: Case 2 (`y = B *ᵥ u`, `z ≠ u ⬝ᵥ (B *ᵥ u)`).
* `Matrix.rank_border_of_mem_range_eq`, `Matrix.isHyperbolicSymm_border_of_mem_range_eq_iff`,
  `Matrix.isEllipticSymm_border_of_mem_range_eq_iff`: Case 3 (`y = B *ᵥ u`, `z = u ⬝ᵥ (B *ᵥ u)`).
* `Matrix.symmRankCount`, `Matrix.symmHyperbolicSubEllipticCount`, `Matrix.symmHyperbolicCount`,
  `Matrix.symmEllipticCount`, `Matrix.natCard_isSymm_rank_eq`,
  `Matrix.natCard_isHyperbolicSymm_rank_eq`, `Matrix.natCard_isEllipticSymm_rank_eq`,
  `Matrix.natCard_isHyperbolicSymm_sub_isEllipticSymm`: closed-form counts over odd finite fields.
-/

public section

namespace Matrix

section HeadBorder

variable {m : ℕ} {F : Type*}

/-- Bordering an `m × m` matrix `B` at index `0` by corner scalar `z` and vector `y`. -/
def headBorder (z : F) (y : Fin m → F) (B : Matrix (Fin m) (Fin m) F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  of (Fin.cases (Fin.cases z y) (fun i ↦ Fin.cases (y i) (B i)))

/-- Definitional equation for `Matrix.headBorder`. -/
theorem headBorder_def (z : F) (y : Fin m → F) (B : Matrix (Fin m) (Fin m) F) :
    headBorder z y B = of (Fin.cases (Fin.cases z y) (fun i ↦ Fin.cases (y i) (B i))) := by
  unfold headBorder; rfl

@[simp] theorem headBorder_zero_zero (z : F) (y : Fin m → F) (B : Matrix (Fin m) (Fin m) F) :
    headBorder z y B 0 0 = z := by simp [headBorder_def]

@[simp] theorem headBorder_zero_succ (z : F) (y : Fin m → F) (B : Matrix (Fin m) (Fin m) F)
    (j : Fin m) : headBorder z y B 0 j.succ = y j := by simp [headBorder_def]

@[simp] theorem headBorder_succ_zero (z : F) (y : Fin m → F) (B : Matrix (Fin m) (Fin m) F)
    (i : Fin m) : headBorder z y B i.succ 0 = y i := by simp [headBorder_def]

@[simp] theorem headBorder_succ_succ (z : F) (y : Fin m → F) (B : Matrix (Fin m) (Fin m) F)
    (i j : Fin m) : headBorder z y B i.succ j.succ = B i j := by simp [headBorder_def]

@[simp]
theorem headBorder_inj {z₁ z₂ : F} {y₁ y₂ : Fin m → F} {B₁ B₂ : Matrix (Fin m) (Fin m) F} :
    headBorder z₁ y₁ B₁ = headBorder z₂ y₂ B₂ ↔ z₁ = z₂ ∧ y₁ = y₂ ∧ B₁ = B₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  · simpa using congrFun₂ h 0 0
  · funext j; simpa using congrFun₂ h 0 j.succ
  · ext i j; simpa using congrFun₂ h i.succ j.succ

@[simp]
theorem transpose_headBorder (z : F) (y : Fin m → F) (B : Matrix (Fin m) (Fin m) F) :
    (headBorder z y B)ᵀ = headBorder z y Bᵀ := by
  ext i j; induction i using Fin.cases <;> induction j using Fin.cases <;> simp

@[simp]
theorem isSymm_headBorder_iff (z : F) (y : Fin m → F) (B : Matrix (Fin m) (Fin m) F) :
    (headBorder z y B).IsSymm ↔ B.IsSymm := by
  simp only [IsSymm, transpose_headBorder, headBorder_inj, true_and]

@[simp]
theorem submatrix_succ_headBorder (z : F) (y : Fin m → F) (B : Matrix (Fin m) (Fin m) F) :
    (headBorder z y B).submatrix Fin.succ Fin.succ = B := by ext i j; simp

/-- Every symmetric `(m + 1) × (m + 1)` matrix decomposes uniquely as `headBorder`. -/
theorem headBorder_decomp {A : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hA : A.IsSymm) :
    A = headBorder (A 0 0) (fun i ↦ A 0 i.succ) (A.submatrix Fin.succ Fin.succ) := by
  ext i j; induction i using Fin.cases <;> induction j using Fin.cases
  · simp only [headBorder_zero_zero]
  · simp only [headBorder_zero_succ]
  · simp only [headBorder_succ_zero]; exact hA.apply 0 _
  · simp only [headBorder_succ_succ, submatrix_apply]

/-- Equivalence between symmetric `(m + 1) × (m + 1)` matrices and `F × (Fin m → F) × Symm(m)`. -/
def symmBorderEquiv (m : ℕ) (F : Type*) :
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) F // A.IsSymm} ≃
      F × (Fin m → F) × {B : Matrix (Fin m) (Fin m) F // B.IsSymm} where
  toFun A :=
    (A.1 0 0, fun i ↦ A.1 0 i.succ, ⟨A.1.submatrix Fin.succ Fin.succ, A.2.submatrix Fin.succ⟩)
  invFun p := ⟨headBorder p.1 p.2.1 p.2.2.1, (isSymm_headBorder_iff _ _ _).mpr p.2.2.2⟩
  left_inv A := Subtype.ext (headBorder_decomp A.2).symm
  right_inv p := by rcases p with ⟨z, y, ⟨B, hB⟩⟩; rfl

@[simp] theorem symmBorderEquiv_apply
    (A : {A : Matrix (Fin (m + 1)) (Fin (m + 1)) F // A.IsSymm}) :
    symmBorderEquiv m F A =
      (A.1 0 0, fun i ↦ A.1 0 i.succ,
        ⟨A.1.submatrix Fin.succ Fin.succ, A.2.submatrix Fin.succ⟩) := by
  unfold symmBorderEquiv; rfl

@[simp] theorem symmBorderEquiv_symm_apply (z : F) (y : Fin m → F)
    (B : {B : Matrix (Fin m) (Fin m) F // B.IsSymm}) :
    (symmBorderEquiv m F).symm (z, y, B) =
      ⟨headBorder z y B.1, (isSymm_headBorder_iff z y B.1).mpr B.2⟩ := by
  unfold symmBorderEquiv; rfl

/-- Matrix-vector product of `headBorder z y B` with `Fin.cons c x`. -/
theorem headBorder_mulVec [CommSemiring F] (z : F) (y : Fin m → F)
    (B : Matrix (Fin m) (Fin m) F) (c : F) (x : Fin m → F) :
    headBorder z y B *ᵥ Fin.cons c x = Fin.cons (z * c + y ⬝ᵥ x) (c • y + B *ᵥ x) := by
  ext i; induction i using Fin.cases <;>
    simp [mulVec, dotProduct, Fin.sum_univ_succ, mul_comm _ c]

/-- Block-diagonal unit extension `diag(1, L)` on `Fin (m + 1)`. -/
def blockUnit [Zero F] [One F] (L : Matrix (Fin m) (Fin m) F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F := headBorder 1 0 L

/-- Definitional equation for `Matrix.blockUnit`. -/
theorem blockUnit_def [Zero F] [One F] (L : Matrix (Fin m) (Fin m) F) :
    blockUnit L = headBorder 1 0 L := by unfold blockUnit; rfl

@[simp] theorem blockUnit_one [Zero F] [One F] :
    blockUnit (1 : Matrix (Fin m) (Fin m) F) = 1 := by
  ext i j; induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [blockUnit_def, Matrix.one_apply, Fin.ext_iff]

@[simp] theorem transpose_blockUnit [Zero F] [One F] (L : Matrix (Fin m) (Fin m) F) :
    (blockUnit L)ᵀ = blockUnit Lᵀ := by simp [blockUnit_def]

/-- Multiplicativity of `Matrix.blockUnit`. -/
theorem blockUnit_mul [CommSemiring F] (L₁ L₂ : Matrix (Fin m) (Fin m) F) :
    blockUnit L₁ * blockUnit L₂ = blockUnit (L₁ * L₂) := by
  ext i j; induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [blockUnit_def, Matrix.mul_apply, Fin.sum_univ_succ]

/-- `Matrix.blockUnit L` is invertible whenever `L` is invertible. -/
theorem isUnit_blockUnit [CommRing F] {L : Matrix (Fin m) (Fin m) F} (hL : IsUnit L) :
    IsUnit (blockUnit L) := by
  obtain ⟨⟨L, R, hLR, hRL⟩, rfl⟩ := hL
  exact ⟨⟨blockUnit L, blockUnit R, by rw [blockUnit_mul, hLR, blockUnit_one],
    by rw [blockUnit_mul, hRL, blockUnit_one]⟩, rfl⟩

/-- Lifting congruence on the trailing `m × m` block via `blockUnit L`. -/
theorem headBorder_congr_fromUnit [CommSemiring F] (z : F) (y : Fin m → F)
    (B L : Matrix (Fin m) (Fin m) F) :
    (blockUnit L)ᵀ * headBorder z y B * blockUnit L =
      headBorder z (Lᵀ *ᵥ y) (Lᵀ * B * L) := by
  ext i j; induction i using Fin.cases with
  | zero => induction j using Fin.cases with
    | zero => simp [blockUnit_def, Matrix.mul_apply, Fin.sum_univ_succ]
    | succ j =>
      simp only [transpose_apply, Matrix.mul_apply, Fin.sum_univ_succ, blockUnit_def,
        headBorder_zero_zero, headBorder_zero_succ, headBorder_succ_zero, headBorder_succ_succ,
        Pi.zero_apply, one_mul, mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
        mulVec, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  | succ i => induction j using Fin.cases <;>
    simp [blockUnit_def, Matrix.mul_apply, Fin.sum_univ_succ, mulVec, dotProduct]

end HeadBorder

section ShearAndRank

variable {m : ℕ} {F : Type*}

private lemma rank_headBorder_zero_eq [Field F] (z : F) (B : Matrix (Fin m) (Fin m) F) :
    (headBorder z (0 : Fin m → F) B).rank = (of fun _ _ : Unit ↦ z).rank + B.rank := by
  let e : Unit ⊕ Fin m ≃ Fin (m + 1) :=
    ⟨Sum.elim (fun _ ↦ 0) Fin.succ, Fin.cases (Sum.inl ()) Sum.inr,
      fun x ↦ by rcases x with ⟨⟩ | i <;> rfl, fun i ↦ by induction i using Fin.cases <;> rfl⟩
  have hsub : (headBorder z (0 : Fin m → F) B).submatrix e e =
      fromBlocks (of fun _ _ : Unit ↦ z) (0 : Matrix Unit (Fin m) F)
        (0 : Matrix (Fin m) Unit F) B := by ext (⟨⟩ | i) (⟨⟩ | j) <;> simp [e]
  rw [← rank_submatrix _ e e, hsub, rank_fromBlocks_zero]

private lemma rank_headBorder_zero_zero [Field F] (B : Matrix (Fin m) (Fin m) F) :
    (headBorder (0 : F) (0 : Fin m → F) B).rank = B.rank := by
  rw [rank_headBorder_zero_eq, show (of fun _ _ : Unit ↦ (0 : F)) = 0 from rfl, rank_zero, zero_add]

private lemma rank_headBorder_zero_of_ne_zero [Field F] {z : F} (hz : z ≠ 0)
    (B : Matrix (Fin m) (Fin m) F) : (headBorder z (0 : Fin m → F) B).rank = B.rank + 1 := by
  have hdet : (of fun _ _ : Unit ↦ z).det ≠ 0 := by simpa [det_unique] using hz
  rw [rank_headBorder_zero_eq, rank_of_det_ne_zero hdet, Fintype.card_unique, add_comm]

private def headShear [CommRing F] (u : Fin m → F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  of (Fin.cases (Fin.cases 1 0) (fun i ↦ Fin.cases (-u i) ((1 : Matrix (Fin m) (Fin m) F) i)))

private lemma headShear_zero [CommRing F] : headShear (0 : Fin m → F) = 1 := by
  ext i j; induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [headShear, Matrix.one_apply, Fin.ext_iff]

private lemma headShear_add [CommRing F] (u v : Fin m → F) :
    headShear (u + v) = headShear u * headShear v := by
  ext i j; induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [headShear, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  ring

private lemma isUnit_headShear [CommRing F] (u : Fin m → F) : IsUnit (headShear u) :=
  ⟨⟨headShear u, headShear (-u), by rw [← headShear_add, add_neg_cancel, headShear_zero],
    by rw [← headShear_add, neg_add_cancel, headShear_zero]⟩, rfl⟩

private lemma headShear_congr_headBorder [CommRing F] {B : Matrix (Fin m) (Fin m) F}
    (hB : B.IsSymm) (z : F) (u : Fin m → F) :
    (headShear u)ᵀ * headBorder z (B *ᵥ u) B * headShear u =
      headBorder (z - u ⬝ᵥ (B *ᵥ u)) 0 B := by
  let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    of (Fin.cases (Fin.cases (z - u ⬝ᵥ (B *ᵥ u)) (B *ᵥ u)) (fun i ↦ Fin.cases 0 (B i)))
  have hmul : headBorder z (B *ᵥ u) B * headShear u = M₁ := by
    ext i j; induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [M₁, headShear, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
    · simp [dotProduct, mulVec, mul_comm, sub_eq_add_neg]
    · simp [mulVec, dotProduct]
  rw [Matrix.mul_assoc, hmul]
  ext i j; induction i using Fin.cases with
  | zero => induction j using Fin.cases with
    | zero => simp [M₁, headShear, Function.swap, Matrix.mul_apply, Fin.sum_univ_succ]
    | succ j =>
      simp only [transpose_apply, Matrix.mul_apply, Fin.sum_univ_succ, Fin.cases_zero,
        Fin.cases_succ, headShear, M₁, of_apply, headBorder_zero_succ, Pi.zero_apply, one_mul,
        mulVec, dotProduct]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun x _ ↦ by rw [hB.apply x j]; ring
  | succ i => induction j using Fin.cases <;>
    simp [M₁, headShear, Function.swap, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

/-- Case 3 rank: when `y = B *ᵥ u` and `z = u ⬝ᵥ (B *ᵥ u)`, bordering preserves rank. -/
theorem rank_border_of_mem_range_eq [Field F] {B : Matrix (Fin m) (Fin m) F} (hB : B.IsSymm)
    {z : F} {y u : Fin m → F} (hy : y = B *ᵥ u) (hz : z = u ⬝ᵥ (B *ᵥ u)) :
    (headBorder z y B).rank = B.rank := by
  subst hy
  rw [← rank_congr_of_isUnit (isUnit_headShear (F := F) u), headShear_congr_headBorder hB, hz,
    sub_self, rank_headBorder_zero_zero]

/-- Case 2 rank: when `y = B *ᵥ u` and `z ≠ u ⬝ᵥ (B *ᵥ u)`, bordering increases rank by `1`. -/
theorem rank_border_of_mem_range_ne [Field F] {B : Matrix (Fin m) (Fin m) F} (hB : B.IsSymm)
    {z : F} {y u : Fin m → F} (hy : y = B *ᵥ u) (hz : z ≠ u ⬝ᵥ (B *ᵥ u)) :
    (headBorder z y B).rank = B.rank + 1 := by
  subst hy
  rw [← rank_congr_of_isUnit (isUnit_headShear (F := F) u), headShear_congr_headBorder hB,
    rank_headBorder_zero_of_ne_zero (sub_ne_zero.mpr hz)]

private lemma exists_mulVec_eq_zero_dotProduct_eq_one [Field F] {B : Matrix (Fin m) (Fin m) F}
    (hB : B.IsSymm) {y : Fin m → F} (hy : y ∉ LinearMap.range B.mulVecLin) :
    ∃ v : Fin m → F, B *ᵥ v = 0 ∧ y ⬝ᵥ v = 1 := by
  obtain ⟨f, _, hfmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy (Module.Projective.of_free)
  let v₀ : Fin m → F := fun i ↦ f (Pi.single i 1)
  have hf_eq : ∀ x : Fin m → F, v₀ ⬝ᵥ x = f x := fun x ↦ by
    have hx : x = ∑ i : Fin m, x i • Pi.single i (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, v₀]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hv₀ : B *ᵥ v₀ = 0 := by
    ext i
    have hm : f (B *ᵥ Pi.single i 1) ∈ (LinearMap.range B.mulVecLin).map f :=
      Submodule.mem_map_of_mem ⟨Pi.single i 1, rfl⟩
    rw [hfmap, Submodule.mem_bot] at hm
    calc (B *ᵥ v₀) i = ∑ j : Fin m, v₀ j * B j i := by
          simp only [mulVec, dotProduct]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hB.apply j i, mul_comm]
      _ = v₀ ⬝ᵥ (B *ᵥ Pi.single i 1) := by simp [dotProduct, mulVec_single]
      _ = 0 := by rw [hf_eq, hm]
  have hc : y ⬝ᵥ v₀ ≠ 0 := by rwa [dotProduct_comm y v₀, hf_eq]
  exact ⟨(y ⬝ᵥ v₀)⁻¹ • v₀, by rw [mulVec_smul, hv₀, smul_zero],
    by rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hc]⟩

/-- Case 1 rank: when `y ∉ range B.mulVecLin`, bordering increases rank by `2`. -/
theorem rank_border_of_not_mem_range [Field F] {B : Matrix (Fin m) (Fin m) F} (hB : B.IsSymm)
    (z : F) {y : Fin m → F} (hy : y ∉ LinearMap.range B.mulVecLin) :
    (headBorder z y B).rank = B.rank + 2 := by
  obtain ⟨v, hvB, hvy⟩ := exists_mulVec_eq_zero_dotProduct_eq_one hB hy
  let ι : (Fin m → F) →ₗ[F] (Fin (m + 1) → F) :=
    { toFun := fun x ↦ Fin.cons (α := fun _ ↦ F) 0 x
      map_add' := fun _ _ ↦ by ext i; induction i using Fin.cases <;> simp
      map_smul' := fun _ _ ↦ by ext i; induction i using Fin.cases <;> simp }
  let e₀ : Fin (m + 1) → F := Fin.cons 1 0
  let S : Submodule F (Fin m → F) := (F ∙ y) ⊔ LinearMap.range B.mulVecLin
  have hrange : LinearMap.range (headBorder z y B).mulVecLin = (F ∙ e₀) ⊔ (S.map ι) := by
    ext w; constructor
    · rintro ⟨u, rfl⟩
      have hdecomp : headBorder z y B *ᵥ Fin.cons (u 0) (fun i ↦ u i.succ) =
          (z * u 0 + y ⬝ᵥ (fun i ↦ u i.succ)) • e₀ + ι (u 0 • y + B *ᵥ (fun i ↦ u i.succ)) := by
        rw [headBorder_mulVec]; ext i; induction i using Fin.cases <;> simp [e₀, ι]
      rw [show (headBorder z y B).mulVecLin u =
          headBorder z y B *ᵥ Fin.cons (u 0) (fun i ↦ u i.succ) from
        congrArg (headBorder z y B *ᵥ ·) (by ext i; induction i using Fin.cases <;> rfl), hdecomp]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
        (Submodule.mem_sup_right (Submodule.mem_map_of_mem (Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨_, rfl⟩))
          (Submodule.mem_sup_right ⟨_, rfl⟩))))
    · intro hw
      rcases Submodule.mem_sup.mp hw with ⟨_, hw₁, _, hw₂, rfl⟩
      rcases Submodule.mem_span_singleton.mp hw₁ with ⟨a, rfl⟩
      rcases Submodule.mem_map.mp hw₂ with ⟨b, hb, rfl⟩
      rcases Submodule.mem_sup.mp hb with ⟨_, hy₁, _, ⟨x, rfl⟩, hsum⟩
      rcases Submodule.mem_span_singleton.mp hy₁ with ⟨c, rfl⟩
      refine ⟨Fin.cons c (x + (a - (z * c + y ⬝ᵥ x)) • v), ?_⟩
      change c • y + B *ᵥ x = b at hsum
      have hmul : headBorder z y B *ᵥ Fin.cons c (x + (a - (z * c + y ⬝ᵥ x)) • v) =
          Fin.cons a (c • y + B *ᵥ x) := by
        rw [headBorder_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hvy, mul_one,
          mulVec_add, mulVec_smul, hvB, smul_zero, add_zero]; congr 1; ring
      rw [show (headBorder z y B).mulVecLin _ = headBorder z y B *ᵥ _ from rfl, hmul, hsum]
      ext i; induction i using Fin.cases <;> simp [e₀, ι]
  have hdisjS : Disjoint (F ∙ y) (LinearMap.range B.mulVecLin) := by
    rw [disjoint_iff, Submodule.eq_bot_iff]; rintro w ⟨hw1, hw2⟩
    rcases Submodule.mem_span_singleton.mp hw1 with ⟨a, rfl⟩
    by_cases ha0 : a = 0; · simp [ha0]
    exfalso; apply hy; rw [← one_smul F y, ← inv_mul_cancel₀ ha0, mul_smul]
    exact Submodule.smul_mem _ _ hw2
  have hS_dim : Module.finrank F S = B.rank + 1 := by
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ y) (LinearMap.range B.mulVecLin)
    rw [hdisjS.eq_bot, finrank_bot, add_zero, finrank_span_singleton
      (fun h0 ↦ hy (by rw [h0]; exact Submodule.zero_mem _))] at hdim
    change Module.finrank F S = 1 + B.rank at hdim; omega
  have hι_inj : Function.Injective ι :=
    fun _ _ h ↦ funext fun i ↦ by simpa [ι] using congrFun h i.succ
  have hdisj_top : Disjoint (F ∙ e₀) (S.map ι) := by
    rw [disjoint_iff, Submodule.eq_bot_iff]; rintro w ⟨hw1, hw2⟩
    rcases Submodule.mem_span_singleton.mp hw1 with ⟨a, rfl⟩
    rcases Submodule.mem_map.mp hw2 with ⟨b, _, hbw⟩
    simp [show a = 0 by simpa [e₀, ι] using (congrFun hbw 0).symm]
  have htop_dim := Submodule.finrank_sup_add_finrank_inf_eq (F ∙ e₀) (S.map ι)
  rw [hdisj_top.eq_bot, finrank_bot, add_zero, finrank_span_singleton
    (fun h0 ↦ by simpa [e₀] using congrFun h0 0),
    ← (Submodule.equivMapOfInjective ι hι_inj S).finrank_eq, hS_dim] at htop_dim
  change Module.finrank F (LinearMap.range (headBorder z y B).mulVecLin) = B.rank + 2
  rw [hrange]; omega

private lemma eq_zero_of_rank_eq_zero' [Field F] {B : Matrix (Fin m) (Fin m) F}
    (hB : B.rank = 0) : B = 0 := by
  have _ : Subsingleton (LinearMap.range B.mulVecLin) := (Module.finrank_zero_iff (R := F)).mp hB
  ext i j
  have hv : (⟨B *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩ :
      LinearMap.range B.mulVecLin) = 0 := Subsingleton.elim _ 0
  simpa [mulVec_single] using congrFun (congrArg Subtype.val hv) i

end ShearAndRank

section BorderTypeClassification

variable {m : ℕ} {F : Type*} [Field F] [Finite F] [Invertible (2 : F)]

omit [Finite F] [Invertible (2 : F)] in
private lemma isSquare_sq_mul_iff {s : F} (hs : s ≠ 0) (x : F) :
    IsSquare (s ^ 2 * x) ↔ IsSquare x := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨s⁻¹ * w, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨s * w, by rw [hw]; ring⟩⟩
  have h : x = (s⁻¹) ^ 2 * (s ^ 2 * x) := by field_simp [hs]
  rw [h, hw]; ring

omit [Finite F] [Invertible (2 : F)] in
private lemma prod_canonicalDiagVec_eq_det {r : ℕ} (hr_pos : 0 < r) (hr_le : r ≤ m) (δ : F) :
    (∏ x : Fin r, canonicalDiagVec m r δ (Fin.castLE hr_le x)) = δ := by
  have h := det_submatrix_diagonal_canonicalDiagVec (F := F) hr_pos hr_le δ
  have hdiag : (diagonal (canonicalDiagVec m r δ)).submatrix
      (Fin.castLE hr_le) (Fin.castLE hr_le) =
      diagonal (fun x : Fin r ↦ canonicalDiagVec m r δ (Fin.castLE hr_le x)) := by
    ext i j; simp [diagonal_apply, Fin.ext_iff]
  rwa [hdiag, det_diagonal] at h

private lemma isEllipticSymm_iff_of_even_rank {B : Matrix (Fin m) (Fin m) F}
    (hB : B.IsSymm) (hev : Even B.rank) : IsEllipticSymm B ↔ ¬ IsHyperbolicSymm B :=
  iff_not_comm.mp (isHyperbolicSymm_iff_not_isEllipticSymm hB hev)

/-- Case 3 hyperbolic type: when `y = B *ᵥ u`, `z = u ⬝ᵥ (B *ᵥ u)`, and `Even B.rank`,
bordering preserves hyperbolic type. -/
theorem isHyperbolicSymm_border_of_mem_range_eq_iff {B : Matrix (Fin m) (Fin m) F}
    (hB : B.IsSymm) (hev : Even B.rank) {z : F} {y u : Fin m → F}
    (hy : y = B *ᵥ u) (hz : z = u ⬝ᵥ (B *ᵥ u)) :
    IsHyperbolicSymm (headBorder z y B) ↔ IsHyperbolicSymm B := by
  subst hy
  rw [← isHyperbolicSymm_congr_iff (isUnit_headShear (F := F) u),
    headShear_congr_headBorder hB, hz, sub_self]
  by_cases hr0 : B.rank = 0
  · have hB0 := eq_zero_of_rank_eq_zero' hr0; subst hB0
    have hhb0 : headBorder (0 : F) (0 : Fin m → F) (0 : Matrix (Fin m) (Fin m) F) = 0 := by
      ext i j; induction i using Fin.cases <;> induction j using Fin.cases <;> simp
    rw [hhb0]; simp [isHyperbolicSymm_zero]
  · obtain ⟨P, δ, hδ, hP, hcongr⟩ := hB.exists_isUnit_congr_canonicalDiag
    have hbu : (blockUnit P)ᵀ * headBorder 0 0 B * blockUnit P =
        headBorder 0 0 (diagonal (canonicalDiagVec m B.rank δ)) := by
      rw [headBorder_congr_fromUnit, mulVec_zero, hcongr]
    rw [← isHyperbolicSymm_congr_iff (isUnit_blockUnit hP), hbu]
    let e : Fin (m + 1) ≃ Fin (m + 1) :=
      ⟨Fin.cases (Fin.last m) Fin.castSucc, Fin.lastCases 0 Fin.succ,
        fun i ↦ by induction i using Fin.cases <;> simp,
        fun j ↦ by induction j using Fin.lastCases <;> simp⟩
    have hr0' : 0 < B.rank := Nat.pos_of_ne_zero hr0
    have hr_le : B.rank ≤ m := by simpa using B.rank_le_width
    have hre : (headBorder 0 0 (diagonal (canonicalDiagVec m B.rank δ))).reindex e e =
        diagonal (canonicalDiagVec (m + 1) B.rank δ) := by
      ext i j; rw [reindex_apply, submatrix_apply]
      induction i using Fin.lastCases <;> induction j using Fin.lastCases
      · simp [e, canonicalDiagVec_eq_zero_of_le (r := B.rank) δ (i := Fin.last m) (by simpa)]
      · simp [e, (Fin.castSucc_lt_last _).ne']
      · simp [e, (Fin.castSucc_lt_last _).ne]
      · simp only [e, Equiv.coe_fn_symm_mk, Fin.lastCases_castSucc, headBorder_succ_succ,
          diagonal_apply, Fin.castSucc_inj]
        split_ifs with hij <;> [subst hij; rfl]; simp [canonicalDiagVec_def]
    rw [← isHyperbolicSymm_reindex_iff _ e, hre,
      isHyperbolicSymm_diagonal_canonicalDiagVec_iff hr0' (Nat.le_succ_of_le hr_le) hev hδ,
      ← isHyperbolicSymm_diagonal_canonicalDiagVec_iff hr0' hr_le hev hδ, ← hcongr,
      isHyperbolicSymm_congr_iff hP]

/-- Case 3 elliptic type: when `y = B *ᵥ u`, `z = u ⬝ᵥ (B *ᵥ u)`, and `Even B.rank`,
bordering preserves elliptic type. -/
theorem isEllipticSymm_border_of_mem_range_eq_iff {B : Matrix (Fin m) (Fin m) F}
    (hB : B.IsSymm) (hev : Even B.rank) {z : F} {y u : Fin m → F}
    (hy : y = B *ᵥ u) (hz : z = u ⬝ᵥ (B *ᵥ u)) :
    IsEllipticSymm (headBorder z y B) ↔ IsEllipticSymm B := by
  rw [isEllipticSymm_iff_of_even_rank ((isSymm_headBorder_iff z y B).mpr hB)
      (by rwa [rank_border_of_mem_range_eq hB hy hz]),
    isEllipticSymm_iff_of_even_rank hB hev,
    isHyperbolicSymm_border_of_mem_range_eq_iff hB hev hy hz]

/-- Case 2 hyperbolic type: when `y = B *ᵥ u`, `z ≠ u ⬝ᵥ (B *ᵥ u)`, `Odd B.rank`, and
`Pᵀ * B * P = diagonal (canonicalDiagVec m B.rank δ)`, `headBorder z y B` is hyperbolic iff
`(-1)^((B.rank + 1)/2) * (z - u ⬝ᵥ (B *ᵥ u)) * δ` is a square. -/
theorem isHyperbolicSymm_border_of_mem_range_ne_iff {B : Matrix (Fin m) (Fin m) F}
    (hB : B.IsSymm) (hodd : Odd B.rank) {z : F} {y u : Fin m → F}
    (hy : y = B *ᵥ u) (hz : z ≠ u ⬝ᵥ (B *ᵥ u))
    {P : Matrix (Fin m) (Fin m) F} {δ : F} (hδ : δ ≠ 0) (hP : IsUnit P)
    (hcongr : Pᵀ * B * P = diagonal (canonicalDiagVec m B.rank δ)) :
    IsHyperbolicSymm (headBorder z y B) ↔
      IsSquare ((-1 : F) ^ ((B.rank + 1) / 2) * (z - u ⬝ᵥ (B *ᵥ u)) * δ) := by
  subst hy
  let c : F := z - u ⬝ᵥ (B *ᵥ u)
  have hr_le : B.rank ≤ m := by simpa using B.rank_le_width
  have hr1_le : B.rank + 1 ≤ m + 1 := Nat.succ_le_succ hr_le
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    headBorder c 0 (diagonal (canonicalDiagVec m B.rank δ))
  have hsh : (headShear u * blockUnit P)ᵀ * headBorder z (B *ᵥ u) B *
      (headShear u * blockUnit P) = M := by
    calc (headShear u * blockUnit P)ᵀ * headBorder z (B *ᵥ u) B * (headShear u * blockUnit P)
        = (blockUnit P)ᵀ * ((headShear u)ᵀ * headBorder z (B *ᵥ u) B * headShear u) *
          blockUnit P := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = M := by rw [headShear_congr_headBorder hB, headBorder_congr_fromUnit, mulVec_zero, hcongr]
  have hunit : IsUnit (headShear u * blockUnit P) := (isUnit_headShear u).mul (isUnit_blockUnit hP)
  rw [← isHyperbolicSymm_congr_iff hunit, hsh]
  have hM_symm : M.IsSymm := (isSymm_headBorder_iff c 0 _).mpr (isSymm_diagonal _)
  have hM_rank : M.rank = B.rank + 1 := by
    rw [rank_headBorder_zero_of_ne_zero (sub_ne_zero.mpr hz),
      rank_diagonal_canonicalDiagVec hr_le hδ]
  obtain ⟨Q, δ', hδ', hQ, hQcongr⟩ := hM_symm.exists_isUnit_congr_canonicalDiag
  rw [hM_rank] at hQcongr
  have hM_diag : M = diagonal (Fin.cases c (canonicalDiagVec m B.rank δ)) := by
    ext i j; induction i using Fin.cases <;> induction j using Fin.cases <;>
      simp [M, diagonal_apply, Fin.ext_iff]
  have hM_supp : ∀ i j : Fin (m + 1), B.rank + 1 ≤ (i : ℕ) ∨ B.rank + 1 ≤ (j : ℕ) → M i j = 0 := by
    intro i j hij; rw [hM_diag]
    by_cases heq : i = j
    · subst heq; induction i using Fin.cases with
      | zero => rcases hij with h | h <;> simp at h
      | succ i =>
        simp only [diagonal_apply_eq, Fin.cases_succ]
        exact canonicalDiagVec_eq_zero_of_le δ (by rcases hij with h | h <;> simp at h <;> omega)
    · simp [heq]
  obtain ⟨s, hs⟩ :=
    exists_sq_mul_det_eq_of_congr_canonicalDiag (Nat.succ_pos _) hr1_le hM_supp hQcongr
  have hsub_det : (M.submatrix (Fin.castLE hr1_le) (Fin.castLE hr1_le)).det = c * δ := by
    have hsub_diag : M.submatrix (Fin.castLE hr1_le) (Fin.castLE hr1_le) =
        diagonal (Fin.cases c (fun i : Fin B.rank ↦
          canonicalDiagVec m B.rank δ (Fin.castLE hr_le i))) := by
      rw [hM_diag]; ext i j
      induction i using Fin.cases <;> induction j using Fin.cases <;>
        simp [diagonal_apply, Fin.ext_iff]
    rw [hsub_diag, det_diagonal, Fin.prod_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, prod_canonicalDiagVec_eq_det hodd.pos hr_le δ]
  rw [hsub_det] at hs
  have hs0 : s ≠ 0 := fun h0 ↦ hδ' (by simpa [h0] using hs.symm)
  rw [← isHyperbolicSymm_congr_iff hQ, hQcongr,
    isHyperbolicSymm_diagonal_canonicalDiagVec_iff (Nat.succ_pos _) hr1_le hodd.add_one hδ']
  have hmul : (-1 : F) ^ ((B.rank + 1) / 2) * δ' =
      s ^ 2 * ((-1 : F) ^ ((B.rank + 1) / 2) * c * δ) := by rw [← hs]; ring
  rw [hmul, isSquare_sq_mul_iff hs0]

/-- Case 2 elliptic type: when `y = B *ᵥ u`, `z ≠ u ⬝ᵥ (B *ᵥ u)`, `Odd B.rank`, and
`Pᵀ * B * P = diagonal (canonicalDiagVec m B.rank δ)`, `headBorder z y B` is elliptic iff
`(-1)^((B.rank + 1)/2) * (z - u ⬝ᵥ (B *ᵥ u)) * δ` is a non-square. -/
theorem isEllipticSymm_border_of_mem_range_ne_iff {B : Matrix (Fin m) (Fin m) F}
    (hB : B.IsSymm) (hodd : Odd B.rank) {z : F} {y u : Fin m → F}
    (hy : y = B *ᵥ u) (hz : z ≠ u ⬝ᵥ (B *ᵥ u))
    {P : Matrix (Fin m) (Fin m) F} {δ : F} (hδ : δ ≠ 0) (hP : IsUnit P)
    (hcongr : Pᵀ * B * P = diagonal (canonicalDiagVec m B.rank δ)) :
    IsEllipticSymm (headBorder z y B) ↔
      ¬ IsSquare ((-1 : F) ^ ((B.rank + 1) / 2) * (z - u ⬝ᵥ (B *ᵥ u)) * δ) := by
  rw [isEllipticSymm_iff_of_even_rank ((isSymm_headBorder_iff z y B).mpr hB)
      (by rw [rank_border_of_mem_range_ne hB hy hz]; exact hodd.add_one),
    isHyperbolicSymm_border_of_mem_range_ne_iff hB hodd hy hz hδ hP hcongr]

omit [Finite F] [Invertible (2 : F)] in
private lemma case1_clear_unit {r : ℕ} {δ : F} {y' : Fin m → F}
    (hr_lt : r < m) (hy' : ∃ k : Fin m, r ≤ (k : ℕ) ∧ y' k ≠ 0) :
    ∃ L : Matrix (Fin m) (Fin m) F, IsUnit L ∧
      Lᵀ * diagonal (canonicalDiagVec m r δ) * L = diagonal (canonicalDiagVec m r δ) ∧
      Lᵀ *ᵥ y' = Pi.single ⟨r, hr_lt⟩ 1 := by
  classical
  obtain ⟨k, hk_ge, hk_ne⟩ := hy'
  let r₀ : Fin m := ⟨r, hr_lt⟩
  let D : Matrix (Fin m) (Fin m) F := diagonal (canonicalDiagVec m r δ)
  let σ : Equiv.Perm (Fin m) := Equiv.swap k r₀
  have hσ2 : ∀ x, σ (σ x) = x := fun x ↦ by
    by_cases h1 : x = k <;> by_cases h2 : x = r₀ <;> simp [σ, h1, h2]
  have hσ_iff : ∀ i j, σ i = j ↔ σ j = i := fun i j ↦ ⟨fun h ↦ h ▸ hσ2 i, fun h ↦ h ▸ hσ2 j⟩
  let P₁ : Matrix (Fin m) (Fin m) F := of fun i j ↦ if σ i = j then 1 else 0
  have hP₁_symm : P₁ᵀ = P₁ := by ext i j; simp only [P₁, transpose_apply, of_apply, hσ_iff j i]
  have hP₁_mul : ∀ (A : Matrix (Fin m) (Fin m) F) i j, (P₁ * A * P₁) i j = A (σ i) (σ j) := by
    intro A i j
    have hrow : ∀ l, (P₁ * A) i l = A (σ i) l := fun l ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ i) (fun x _ hx ↦ by simp [P₁, hx.symm])
        (by simp)]; simp [P₁]
    rw [Matrix.mul_apply]; simp_rw [hrow]
    rw [Finset.sum_eq_single (σ j)
      (fun l _ hl ↦ by simp [P₁, show σ l ≠ j from fun h ↦ hl (by rw [← hσ2 l, h])]) (by simp)]
    simp [P₁, hσ2]
  have hP₁_sq : P₁ * P₁ = 1 := by
    have h := hP₁_mul 1; ext i j; simpa [Matrix.one_apply, σ.injective.eq_iff] using h i j
  have hdiag_σ : ∀ i : Fin m, canonicalDiagVec m r δ (σ i) = canonicalDiagVec m r δ i := fun i ↦ by
    by_cases hi : (i : ℕ) < r
    · exact congrArg (canonicalDiagVec m r δ) (Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ by subst h; omega) (fun h ↦ by subst h; simp [r₀] at hi))
    · have hσ_ge : r ≤ (σ i : ℕ) := by
        by_cases h1 : i = k <;> [subst h1; by_cases h2 : i = r₀ <;> [subst h2;
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]]]
        · simp [σ, r₀]
        · simpa [σ] using hk_ge
        · omega
      rw [canonicalDiagVec_eq_zero_of_le δ hσ_ge, canonicalDiagVec_eq_zero_of_le δ (by omega)]
  have hP₁D : P₁ᵀ * D * P₁ = D := by
    rw [hP₁_symm]; ext i j; rw [hP₁_mul]
    by_cases hij : i = j <;> simp [D, hij, σ.injective.eq_iff, hdiag_σ]
  let y₁ : Fin m → F := P₁ᵀ *ᵥ y'
  have hy₁_r : y₁ r₀ = y' k := by
    simp only [y₁, mulVec, dotProduct, transpose_apply, P₁, of_apply]
    rw [Finset.sum_eq_single k (fun l _ hl ↦ by
      simp [show σ l ≠ r₀ from fun h ↦ hl (by rw [← hσ2 l, h]; simp [σ])]) (by simp)]; simp [σ]
  have hy₁_ne : y₁ r₀ ≠ 0 := hy₁_r ▸ hk_ne
  let P₂ : Matrix (Fin m) (Fin m) F := of fun i j ↦
    if i = r₀ then (if j = r₀ then (y₁ r₀)⁻¹ else -(y₁ r₀)⁻¹ * y₁ j)
    else (if i = j then 1 else 0)
  let Q₂ : Matrix (Fin m) (Fin m) F := of fun i j ↦
    if i = r₀ then y₁ j else (if i = j then 1 else 0)
  have hsum2 : ∀ (f : Fin m → F) {a b : Fin m}, a ≠ b →
      (∀ l, l ≠ a → l ≠ b → f l = 0) → ∑ l, f l = f a + f b := fun f {a b} hab hf ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      Finset.sum_eq_single b (fun l hl hlb ↦ hf l (Finset.mem_erase.mp hl).1 hlb)
        (fun h ↦ (h (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)).elim)]
  have hPQ : P₂ * Q₂ = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i = r₀ <;> [subst hi; (rw [Finset.sum_eq_single i (fun l _ hl ↦ by
      simp [P₂, hi, hl.symm]) (by simp)]; simp [P₂, Q₂, hi])]
    by_cases hj : r₀ = j
    · subst hj; rw [Finset.sum_eq_single r₀ (fun l _ hl ↦ by simp [Q₂, hl]) (by simp)]
      simp [P₂, Q₂, inv_mul_cancel₀ hy₁_ne]
    · rw [hsum2 _ hj fun l hl1 hl2 ↦ by simp [Q₂, hl1, hl2]]
      by_cases hjr : j = r₀
      · exact absurd hjr.symm hj
      · simp [P₂, Q₂, hj, hjr]
  have hQP : Q₂ * P₂ = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hi : i = r₀ <;> [subst hi; (rw [Finset.sum_eq_single i (fun l _ hl ↦ by
      simp [Q₂, hi, hl.symm]) (by simp)]; simp [P₂, Q₂, hi])]
    by_cases hj : r₀ = j
    · subst hj; rw [Finset.sum_eq_single r₀ (fun l _ hl ↦ by simp [P₂, hl]) (by simp)]
      simp [P₂, Q₂, mul_inv_cancel₀ hy₁_ne]
    · rw [hsum2 _ hj fun l hl1 hl2 ↦ by simp [P₂, hl1, hl2]]
      by_cases hjr : j = r₀
      · exact absurd hjr.symm hj
      · simp only [P₂, Q₂, of_apply, ↓reduceIte, hjr, hj]
        field_simp [hy₁_ne]; ring
  have hDr : canonicalDiagVec m r δ r₀ = 0 := canonicalDiagVec_eq_zero_of_le δ (by simp [r₀])
  have hP₂D_right : D * P₂ = D := by
    ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single i (fun l _ hl ↦ by simp [D, hl.symm])
      (by simp)]
    by_cases hi : i = r₀
    · subst hi; by_cases hj : j = r₀ <;> simp [P₂, D, hj, Ne.symm, hDr]
    · by_cases hij : i = j <;> [(subst hij; simp [P₂, D, hi]); simp [P₂, D, hi, hij]]
  have hP₂D_left : P₂ᵀ * D = D := by simpa [D] using congrArg transpose hP₂D_right
  have hy₂ : P₂ᵀ *ᵥ y₁ = Pi.single r₀ 1 := by
    ext j; simp only [mulVec, dotProduct, transpose_apply]
    by_cases hj : j = r₀
    · subst hj; rw [Finset.sum_eq_single r₀ (fun i _ hi ↦ by simp [P₂, hi]) (by simp)]
      simp [P₂, inv_mul_cancel₀ hy₁_ne]
    · rw [hsum2 _ (Ne.symm hj) fun l hl1 hl2 ↦ by simp [P₂, hl1, hl2]]
      simp [P₂, hj]; field_simp [hy₁_ne]; ring
  refine ⟨P₁ * P₂, IsUnit.mul ⟨⟨P₁, P₁, hP₁_sq, hP₁_sq⟩, rfl⟩ ⟨⟨P₂, Q₂, hPQ, hQP⟩, rfl⟩, ?_, ?_⟩
  · calc (P₁ * P₂)ᵀ * D * (P₁ * P₂)
        = P₂ᵀ * (P₁ᵀ * D * P₁) * P₂ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = D := by rw [hP₁D, Matrix.mul_assoc, hP₂D_right, hP₂D_left]
  · simpa only [transpose_mul, ← mulVec_mulVec] using hy₂

omit [Finite F] [Invertible (2 : F)] in
private lemma det_submatrix_headBorder_single {r : ℕ} (hr_lt : r < m) (z δ : F) :
    let hr2_le : r + 2 ≤ m + 1 := by omega
    let M₀ := headBorder z (Pi.single ⟨r, hr_lt⟩ (1 : F)) (diagonal (canonicalDiagVec m r δ))
    (M₀.submatrix (Fin.castLE hr2_le) (Fin.castLE hr2_le)).det =
      -(∏ x : Fin r, canonicalDiagVec m r δ (Fin.castLE (le_of_lt hr_lt) x)) := by
  classical
  intro hr2_le M₀
  let r₀ : Fin m := ⟨r, hr_lt⟩
  let D : Matrix (Fin m) (Fin m) F := diagonal (canonicalDiagVec m r δ)
  let N := M₀.submatrix (Fin.castLE hr2_le) (Fin.castLE hr2_le)
  let σ : Equiv.Perm (Fin (r + 2)) := Equiv.swap 0 (Fin.last (r + 1))
  have hDr : canonicalDiagVec m r δ r₀ = 0 := canonicalDiagVec_eq_zero_of_le δ (by simp [r₀])
  have hcast_last : Fin.castLE hr2_le (Fin.last (r + 1)) = r₀.succ := by ext; simp [r₀]
  let N' := N.submatrix id σ
  have hupper : N'.IsUpperTriangular := by
    intro i j hj_lt; have hji : (j : ℕ) < (i : ℕ) := hj_lt
    change M₀ (Fin.castLE hr2_le i) (Fin.castLE hr2_le (σ j)) = 0
    have hi0 : (i : ℕ) ≠ 0 := by omega
    have hj_last : j ≠ Fin.last (r + 1) := fun h ↦ by subst h; simp at hji; omega
    have hσj0 : (σ j : ℕ) ≠ 0 := fun h ↦ hj_last (by
      have h0 : σ j = 0 := Fin.ext h; simpa [σ] using congrArg σ h0)
    let a : Fin m := ⟨i.1 - 1, by omega⟩
    let b : Fin m := ⟨(σ j : ℕ) - 1, by omega⟩
    rw [show Fin.castLE hr2_le i = a.succ from by ext; simp [a]; omega,
      show Fin.castLE hr2_le (σ j) = b.succ from by ext; simp [b]; omega]
    change D a b = 0
    by_cases hi_last : i = Fin.last (r + 1)
    · have har : a = r₀ := by ext; subst hi_last; simp [a, r₀]
      rw [har]; by_cases hbr : b = r₀
      · simp [D, hbr, hDr]
      · exact diagonal_apply_ne _ (Ne.symm hbr)
    · have hσi : σ i = i := Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, hi0]) hi_last
      exact diagonal_apply_ne _ fun h ↦ (Nat.ne_of_lt hji).symm (congrArg Fin.val (σ.injective
        (hσi.trans (Fin.ext (by have := congrArg Fin.val h; dsimp [a, b] at this; omega)))))
  have hdiag_prod : (∏ i : Fin (r + 2), N' i i) =
      ∏ x : Fin r, canonicalDiagVec m r δ (Fin.castLE (le_of_lt hr_lt) x) := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    have h00 : N' 0 0 = 1 := by
      change M₀ (Fin.castLE hr2_le 0) (Fin.castLE hr2_le (σ 0)) = 1
      rw [Equiv.swap_apply_left, hcast_last]; simp [M₀]; simp [r₀]
    have hll : N' (Fin.last r).succ (Fin.last r).succ = 1 := by
      change M₀ (Fin.castLE hr2_le (Fin.last (r + 1)))
        (Fin.castLE hr2_le (σ (Fin.last (r + 1)))) = 1
      rw [Equiv.swap_apply_right, hcast_last]; simp [M₀]; simp [r₀]
    have hmid : ∏ x : Fin r, N' (x.castSucc).succ (x.castSucc).succ =
        ∏ x : Fin r, canonicalDiagVec m r δ (Fin.castLE (le_of_lt hr_lt) x) :=
      Finset.prod_congr rfl fun x _ ↦ by
        have hσx : σ (x.castSucc).succ = (x.castSucc).succ :=
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by simp [Fin.ext_iff]; omega)
        change M₀ (Fin.castLE hr2_le (x.castSucc).succ)
          (Fin.castLE hr2_le (σ (x.castSucc).succ)) = _
        rw [hσx]; simp [M₀]
    rw [h00, hll, hmid, one_mul, mul_one]
  have hperm := det_permute' σ N
  rw [Equiv.Perm.sign_swap (by simp [Fin.ext_iff] : (0 : Fin (r + 2)) ≠ Fin.last (r + 1)),
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hperm
  linear_combination -(hperm.symm.trans ((det_of_isUpperTriangular hupper).trans hdiag_prod))

/-- Case 1 hyperbolic type: when `y ∉ range B.mulVecLin` and `Even B.rank`,
bordering preserves hyperbolic type. -/
theorem isHyperbolicSymm_border_of_not_mem_range {B : Matrix (Fin m) (Fin m) F}
    (hB : B.IsSymm) (hev : Even B.rank) (z : F) {y : Fin m → F}
    (hy : y ∉ LinearMap.range B.mulVecLin) :
    IsHyperbolicSymm (headBorder z y B) ↔ IsHyperbolicSymm B := by
  classical
  obtain ⟨P, δ, hδ, hP, hcongr⟩ := hB.exists_isUnit_congr_canonicalDiag
  let r := B.rank
  let D : Matrix (Fin m) (Fin m) F := diagonal (canonicalDiagVec m r δ)
  let y' : Fin m → F := Pᵀ *ᵥ y
  have hy' : y' ∉ LinearMap.range D.mulVecLin := by
    rintro ⟨w, hw⟩; apply hy; obtain ⟨u, rfl⟩ := hP
    have hQP : (u⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ).valᵀ * u.valᵀ = 1 := by
      rw [← transpose_mul, u.mul_inv, transpose_one]
    have hEq : u.valᵀ *ᵥ (B *ᵥ (u.val *ᵥ w)) = u.valᵀ *ᵥ y := by
      rw [mulVec_mulVec, mulVec_mulVec, hcongr]; exact hw
    refine ⟨u.val *ᵥ w, ?_⟩; change B *ᵥ (u.val *ᵥ w) = y
    rw [← one_mulVec (B *ᵥ _), ← one_mulVec y, ← hQP, ← mulVec_mulVec, ← mulVec_mulVec, hEq]
  have hy'_nz : ∃ k : Fin m, r ≤ (k : ℕ) ∧ y' k ≠ 0 := by
    by_contra hall; push Not at hall; apply hy'
    refine ⟨fun i ↦ (canonicalDiagVec m r δ i)⁻¹ * y' i, ?_⟩
    ext i; simp only [mulVecLin_apply, mulVec_diagonal, D]
    by_cases hi : (i : ℕ) < r
    · field_simp [(canonicalDiagVec_ne_zero_iff hδ i).mpr hi]
    · have hge := Nat.not_lt.mp hi; simp [canonicalDiagVec_eq_zero_of_le δ hge, hall i hge]
  obtain ⟨k, hk_ge, hk_ne⟩ := hy'_nz
  have hr_lt : r < m := lt_of_le_of_lt hk_ge k.2
  obtain ⟨L, hL, hLD, hLy'⟩ := case1_clear_unit hr_lt ⟨k, hk_ge, hk_ne⟩
  let r₀ : Fin m := ⟨r, hr_lt⟩
  let M₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F := headBorder z (Pi.single r₀ 1) D
  have hunit : IsUnit (blockUnit P * blockUnit L) := (isUnit_blockUnit hP).mul (isUnit_blockUnit hL)
  have hfull :
      (blockUnit P * blockUnit L)ᵀ * headBorder z y B * (blockUnit P * blockUnit L) = M₀ := by
    calc (blockUnit P * blockUnit L)ᵀ * headBorder z y B * (blockUnit P * blockUnit L)
        = (blockUnit L)ᵀ * ((blockUnit P)ᵀ * headBorder z y B * blockUnit P) *
          blockUnit L := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = M₀ := by rw [headBorder_congr_fromUnit, hcongr, headBorder_congr_fromUnit, hLD, hLy']
  rw [← isHyperbolicSymm_congr_iff hunit, hfull]
  have hM₀_symm : M₀.IsSymm := (isSymm_headBorder_iff _ _ _).mpr (isSymm_diagonal _)
  have hM₀_rank : M₀.rank = r + 2 := by
    rw [← hfull, rank_congr_of_isUnit hunit, rank_border_of_not_mem_range hB z hy]
  have hr2_pos : 0 < r + 2 := Nat.succ_pos _
  have hr2_le : r + 2 ≤ m + 1 := by omega
  have hM₀_supp : ∀ i j : Fin (m + 1), r + 2 ≤ (i : ℕ) ∨ r + 2 ≤ (j : ℕ) → M₀ i j = 0 := by
    intro i j hij; induction i using Fin.cases <;> induction j using Fin.cases
    · simp at hij
    · simp only [M₀, headBorder_zero_succ, Pi.single_apply]; split_ifs with h <;> [subst h; rfl]
      simp [r₀] at hij
    · simp only [M₀, headBorder_succ_zero, Pi.single_apply]; split_ifs with h <;> [subst h; rfl]
      simp [r₀] at hij
    · simp only [M₀, headBorder_succ_succ, D, diagonal_apply]; split_ifs with heq <;>
        [subst heq; rfl]
      exact canonicalDiagVec_eq_zero_of_le δ (by rcases hij with h | h <;> simp at h <;> omega)
  obtain ⟨Q, δ', hδ', hQ, hQcongr⟩ := hM₀_symm.exists_isUnit_congr_canonicalDiag
  rw [hM₀_rank] at hQcongr
  obtain ⟨s, hs⟩ := exists_sq_mul_det_eq_of_congr_canonicalDiag hr2_pos hr2_le hM₀_supp hQcongr
  have hs0 : s ≠ 0 := fun h0 ↦ hδ' (by simpa [h0] using hs.symm)
  rw [← isHyperbolicSymm_congr_iff hQ, hQcongr,
    isHyperbolicSymm_diagonal_canonicalDiagVec_iff hr2_pos hr2_le (hev.add (by decide)) hδ',
    det_submatrix_headBorder_single hr_lt z δ] at *
  by_cases hr0 : r = 0
  · rw [Finset.prod_eq_one (fun x _ ↦ by have := x.isLt; omega)] at hs
    rw [← hs, hr0, show (-1 : F) ^ ((0 + 2) / 2) * (s ^ 2 * (-1)) = s ^ 2 by ring]
    have hB0 : B = 0 := eq_zero_of_rank_eq_zero' hr0
    subst hB0; simp [isHyperbolicSymm_zero, IsSquare.sq]
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    rw [prod_canonicalDiagVec_eq_det hr_pos (le_of_lt hr_lt) δ] at hs
    rw [← hs, show (-1 : F) ^ ((r + 2) / 2) * (s ^ 2 * (-δ)) = s ^ 2 * ((-1 : F) ^ (r / 2) * δ) by
        rw [show (r + 2) / 2 = r / 2 + 1 by omega, pow_succ]; ring,
      isSquare_sq_mul_iff hs0,
      ← isHyperbolicSymm_diagonal_canonicalDiagVec_iff hr_pos (le_of_lt hr_lt) hev hδ,
      ← hcongr, isHyperbolicSymm_congr_iff hP]

/-- Case 1 elliptic type: when `y ∉ range B.mulVecLin` and `Even B.rank`,
bordering preserves elliptic type. -/
theorem isEllipticSymm_border_of_not_mem_range {B : Matrix (Fin m) (Fin m) F}
    (hB : B.IsSymm) (hev : Even B.rank) (z : F) {y : Fin m → F}
    (hy : y ∉ LinearMap.range B.mulVecLin) :
    IsEllipticSymm (headBorder z y B) ↔ IsEllipticSymm B := by
  rw [isEllipticSymm_iff_of_even_rank ((isSymm_headBorder_iff z y B).mpr hB)
      (by rw [rank_border_of_not_mem_range hB z hy]; exact hev.add (by decide)),
    isEllipticSymm_iff_of_even_rank hB hev,
    isHyperbolicSymm_border_of_not_mem_range hB hev z hy]

end BorderTypeClassification

section EnumerativeCounting

/-- MacWilliams closed form for the number of symmetric `m × m` matrices of rank `r` over a
finite field of order `q`. -/
def symmRankCount (q r m : ℕ) : ℚ :=
  (∏ i ∈ Finset.Icc 1 (r / 2), ((q : ℚ) ^ (2 * i) / ((q : ℚ) ^ (2 * i) - 1))) *
    ∏ i ∈ Finset.range r, ((q : ℚ) ^ (m - i) - 1)

/-- Definitional equation for `Matrix.symmRankCount`. -/
theorem symmRankCount_def (q r m : ℕ) :
    symmRankCount q r m =
      (∏ i ∈ Finset.Icc 1 (r / 2), ((q : ℚ) ^ (2 * i) / ((q : ℚ) ^ (2 * i) - 1))) *
        ∏ i ∈ Finset.range r, ((q : ℚ) ^ (m - i) - 1) := by unfold symmRankCount; rfl

/-- Schmidt signed difference between hyperbolic and elliptic symmetric `m × m` matrices of rank
`2 * t` over an odd finite field of order `q`. -/
def symmHyperbolicSubEllipticCount (q t m : ℕ) : ℚ :=
  (∏ i ∈ Finset.range (2 * t), ((q : ℚ) ^ m - (q : ℚ) ^ i)) /
    ∏ i ∈ Finset.range t, ((q : ℚ) ^ (2 * t) - (q : ℚ) ^ (2 * i))

/-- Definitional equation for `Matrix.symmHyperbolicSubEllipticCount`. -/
theorem symmHyperbolicSubEllipticCount_def (q t m : ℕ) :
    symmHyperbolicSubEllipticCount q t m =
      (∏ i ∈ Finset.range (2 * t), ((q : ℚ) ^ m - (q : ℚ) ^ i)) /
        ∏ i ∈ Finset.range t, ((q : ℚ) ^ (2 * t) - (q : ℚ) ^ (2 * i)) := by
  unfold symmHyperbolicSubEllipticCount; rfl

/-- Schmidt closed form for the number of hyperbolic symmetric `m × m` matrices of rank `2 * t`
over an odd finite field of order `q`. -/
def symmHyperbolicCount (q t m : ℕ) : ℚ :=
  (((q : ℚ) ^ t + 1) / 2) * symmHyperbolicSubEllipticCount q t m

/-- Definitional equation for `Matrix.symmHyperbolicCount`. -/
theorem symmHyperbolicCount_def (q t m : ℕ) :
    symmHyperbolicCount q t m =
      (((q : ℚ) ^ t + 1) / 2) * symmHyperbolicSubEllipticCount q t m := by
  unfold symmHyperbolicCount; rfl

/-- Schmidt closed form for the number of elliptic symmetric `m × m` matrices of rank `2 * t` over
an odd finite field of order `q`. -/
def symmEllipticCount (q t m : ℕ) : ℚ :=
  (((q : ℚ) ^ t - 1) / 2) * symmHyperbolicSubEllipticCount q t m

/-- Definitional equation for `Matrix.symmEllipticCount`. -/
theorem symmEllipticCount_def (q t m : ℕ) :
    symmEllipticCount q t m =
      (((q : ℚ) ^ t - 1) / 2) * symmHyperbolicSubEllipticCount q t m := by
  unfold symmEllipticCount; rfl

@[simp] theorem symmRankCount_zero (q m : ℕ) : symmRankCount q 0 m = 1 := by
  simp [symmRankCount_def]

@[simp] theorem symmHyperbolicSubEllipticCount_zero (q m : ℕ) :
    symmHyperbolicSubEllipticCount q 0 m = 1 := by simp [symmHyperbolicSubEllipticCount_def]

@[simp] theorem symmHyperbolicCount_zero (q m : ℕ) : symmHyperbolicCount q 0 m = 1 := by
  simp [symmHyperbolicCount_def]

@[simp] theorem symmEllipticCount_zero (q m : ℕ) : symmEllipticCount q 0 m = 0 := by
  simp [symmEllipticCount_def]

/-- Sum of `symmHyperbolicCount` and `symmEllipticCount`. -/
theorem symmHyperbolicCount_add_symmEllipticCount (q t m : ℕ) :
    symmHyperbolicCount q t m + symmEllipticCount q t m =
      (q : ℚ) ^ t * symmHyperbolicSubEllipticCount q t m := by
  rw [symmHyperbolicCount_def, symmEllipticCount_def]; ring

/-- Difference of `symmHyperbolicCount` and `symmEllipticCount`. -/
theorem symmHyperbolicCount_sub_symmEllipticCount (q t m : ℕ) :
    symmHyperbolicCount q t m - symmEllipticCount q t m =
      symmHyperbolicSubEllipticCount q t m := by
  rw [symmHyperbolicCount_def, symmEllipticCount_def]; ring

section EnumerativeProofs

variable {m : ℕ} {F : Type*}

private lemma rat_pow_sub_one_ne_zero {q k : ℕ} (hq : 1 < q) (hk : 0 < k) :
    (q : ℚ) ^ k - 1 ≠ 0 := by linarith [one_lt_pow₀ (by exact_mod_cast hq : (1 : ℚ) < q) hk.ne']

private lemma rat_pow_sub_pow_ne_zero {q a b : ℕ} (hq : 1 < q) (hab : a < b) :
    (q : ℚ) ^ b - (q : ℚ) ^ a ≠ 0 := by
  linarith [pow_lt_pow_right₀ (by exact_mod_cast hq : (1 : ℚ) < q) hab]

private lemma rat_pow_sub_pow_factor {q r m : ℕ} (hrm : r ≤ m) :
    (q : ℚ) ^ m - (q : ℚ) ^ r = (q : ℚ) ^ r * ((q : ℚ) ^ (m - r) - 1) := by
  conv_lhs => rw [← Nat.add_sub_of_le hrm, pow_add]
  ring

private lemma prod_range_sub_pow_eq_zero {q r m : ℕ} (hm : m < r) :
    (∏ i ∈ Finset.range r, ((q : ℚ) ^ (m - i) - 1)) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr hm) (by simp)

private lemma prod_range_pow_sub_pow_eq_zero {q k m : ℕ} (hm : m < k) :
    (∏ i ∈ Finset.range k, ((q : ℚ) ^ m - (q : ℚ) ^ i)) = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.mpr hm) (by simp)

private lemma prod_range_sub_pow_succ (q k m : ℕ) :
    (∏ i ∈ Finset.range (k + 1), ((q : ℚ) ^ (m + 1 - i) - 1)) =
      ((q : ℚ) ^ (m + 1) - 1) * ∏ i ∈ Finset.range k, ((q : ℚ) ^ (m - i) - 1) := by
  rw [Finset.prod_range_succ']; simp only [Nat.sub_zero, Nat.add_sub_add_right]; ring

private lemma prod_range_even_denom_succ (q t : ℕ) :
    (∏ i ∈ Finset.range (t + 1), ((q : ℚ) ^ (2 * (t + 1)) - (q : ℚ) ^ (2 * i))) =
      ((q : ℚ) ^ (2 * (t + 1)) - 1) * (q : ℚ) ^ (2 * t) *
        ∏ i ∈ Finset.range t, ((q : ℚ) ^ (2 * t) - (q : ℚ) ^ (2 * i)) := by
  rw [Finset.prod_range_succ']; simp only [mul_zero, pow_zero]
  have hfac : ∀ i ∈ Finset.range t,
      ((q : ℚ) ^ (2 * (t + 1)) - (q : ℚ) ^ (2 * (i + 1))) =
        (q : ℚ) ^ 2 * ((q : ℚ) ^ (2 * t) - (q : ℚ) ^ (2 * i)) := fun i _ ↦ by
    rw [show 2 * (t + 1) = 2 * t + 2 by omega, show 2 * (i + 1) = 2 * i + 2 by omega,
      pow_add, pow_add]; ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, ← pow_mul, mul_comm 2 t]; ring

private lemma prod_range_pow_sub_pow_shift (q k m : ℕ) :
    (∏ i ∈ Finset.range (k + 1), ((q : ℚ) ^ (m + 1) - (q : ℚ) ^ i)) =
      ((q : ℚ) ^ (m + 1) - 1) * (q : ℚ) ^ k *
        ∏ i ∈ Finset.range k, ((q : ℚ) ^ m - (q : ℚ) ^ i) := by
  rw [Finset.prod_range_succ']; simp only [pow_zero]
  have hfac : ∀ i ∈ Finset.range k,
      ((q : ℚ) ^ (m + 1) - (q : ℚ) ^ (i + 1)) = (q : ℚ) * ((q : ℚ) ^ m - (q : ℚ) ^ i) :=
    fun i _ ↦ by rw [pow_succ, pow_succ]; ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring

private lemma symmRankCount_even_eq {q t m : ℕ} (hq : 1 < q) :
    symmRankCount q (2 * t) m = (q : ℚ) ^ t * symmHyperbolicSubEllipticCount q t m := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases hm : m < 2 * (t + 1)
    · rw [symmRankCount_def, symmHyperbolicSubEllipticCount_def,
        prod_range_sub_pow_eq_zero hm, prod_range_pow_sub_pow_eq_zero hm]; simp
    · have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have hden_ne : (q : ℚ) ^ (2 * (t + 1)) - 1 ≠ 0 := rat_pow_sub_one_ne_zero hq (by omega)
      have hden_prod : (∏ i ∈ Finset.range t, ((q : ℚ) ^ (2 * t) - (q : ℚ) ^ (2 * i))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i hi ↦
          rat_pow_sub_pow_ne_zero hq (by have := Finset.mem_range.mp hi; omega)
      rw [symmRankCount_def, symmHyperbolicSubEllipticCount_def, show 2 * t / 2 = t by omega] at ih
      rw [symmRankCount_def, symmHyperbolicSubEllipticCount_def,
        show 2 * (t + 1) / 2 = t + 1 by omega, Finset.prod_Icc_succ_top (by omega : 1 ≤ t + 1),
        show Finset.range (2 * (t + 1)) = Finset.range (2 * t + 1 + 1) from rfl,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, prod_range_even_denom_succ,
        rat_pow_sub_pow_factor (q := q) (r := 2 * t) (m := m) (by omega),
        rat_pow_sub_pow_factor (q := q) (r := 2 * t + 1) (m := m) (by omega)]
      set P := ∏ i ∈ Finset.Icc 1 t, ((q : ℚ) ^ (2 * i) / ((q : ℚ) ^ (2 * i) - 1))
      set Q := ∏ i ∈ Finset.range (2 * t), ((q : ℚ) ^ (m - i) - 1)
      have hPQ : P * ((q : ℚ) ^ (2 * (t + 1)) / ((q : ℚ) ^ (2 * (t + 1)) - 1)) *
          (Q * ((q : ℚ) ^ (m - 2 * t) - 1) * ((q : ℚ) ^ (m - (2 * t + 1)) - 1)) =
          (P * Q) * ((q : ℚ) ^ (2 * (t + 1)) / ((q : ℚ) ^ (2 * (t + 1)) - 1)) *
          (((q : ℚ) ^ (m - 2 * t) - 1) * ((q : ℚ) ^ (m - (2 * t + 1)) - 1)) := by ring
      rw [hPQ, ih, show (q : ℚ) ^ (2 * (t + 1)) = (q : ℚ) ^ (2 * t) * (q : ℚ) ^ 2 by
          rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add],
        pow_succ (q : ℚ) (2 * t), pow_succ (q : ℚ) t] at *
      field_simp [hq0, hden_ne, hden_prod]

private lemma symmRankCount_succ {q r m : ℕ} (hq : 1 < q) (hr : 2 ≤ r) :
    symmRankCount q r (m + 1) =
      (q : ℚ) ^ r * symmRankCount q r m +
      (q : ℚ) ^ (r - 1) * ((q : ℚ) - 1) * symmRankCount q (r - 1) m +
      (q : ℚ) * ((q : ℚ) ^ m - (q : ℚ) ^ (r - 2)) * symmRankCount q (r - 2) m := by
  by_cases hm : m + 1 < r
  · have h4 : ((q : ℚ) ^ m - (q : ℚ) ^ (r - 2)) * symmRankCount q (r - 2) m = 0 := by
      by_cases hm2 : m = r - 2
      · rw [hm2, sub_self, zero_mul]
      · rw [symmRankCount_def, prod_range_sub_pow_eq_zero (by omega), mul_zero, mul_zero]
    simp only [symmRankCount_def, prod_range_sub_pow_eq_zero hm, prod_range_sub_pow_eq_zero
      (by omega : m < r), prod_range_sub_pow_eq_zero (by omega : m < r - 1), mul_zero, add_zero,
      zero_add]
    rw [← symmRankCount_def, mul_assoc, h4, mul_zero]
  · have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩ <;>
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨t', rfl⟩
    · have hpowq : (q : ℚ) ^ (2 * (t' + 1)) = (q : ℚ) ^ (2 * t') * (q : ℚ) ^ 2 := by
        rw [show 2 * (t' + 1) = 2 * t' + 2 by omega, pow_add]
      have hden := hpowq ▸ rat_pow_sub_one_ne_zero hq (k := 2 * (t' + 1)) (by omega)
      rw [show r = 2 * t' + 2 by omega]
      simp only [symmRankCount_def, show 2 * t' + 2 - 1 = 2 * t' + 1 by omega,
        show 2 * t' + 2 - 2 = 2 * t' by omega, show (2 * t' + 2) / 2 = t' + 1 by omega,
        show (2 * t' + 1) / 2 = t' by omega, show (2 * t') / 2 = t' by omega]
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ t' + 1),
        show 2 * t' + 2 = (2 * t' + 1) + 1 by omega, prod_range_sub_pow_succ q (2 * t' + 1) m,
        Finset.prod_range_succ (fun i ↦ (q : ℚ) ^ (m - i) - 1) (2 * t' + 1),
        Finset.prod_range_succ (fun i ↦ (q : ℚ) ^ (m - i) - 1) (2 * t'),
        rat_pow_sub_pow_factor (q := q) (by omega : 2 * t' ≤ m),
        show (q : ℚ) ^ (m + 1) = (q : ℚ) ^ (2 * t' + 2) * (q : ℚ) ^ (m - (2 * t' + 1)) by
          rw [← pow_add, show 2 * t' + 2 + (m - (2 * t' + 1)) = m + 1 by omega],
        hpowq, show (q : ℚ) ^ (2 * t' + 2) = (q : ℚ) ^ (2 * t') * (q : ℚ) ^ 2 by rw [← pow_add],
        pow_succ (q : ℚ) (2 * t')]
      field_simp [hden]; ring
    · have hpowq : (q : ℚ) ^ (2 * (t' + 1)) = (q : ℚ) ^ (2 * t') * (q : ℚ) ^ 2 := by
        rw [show 2 * (t' + 1) = 2 * t' + 2 by omega, pow_add]
      have hden := hpowq ▸ rat_pow_sub_one_ne_zero hq (k := 2 * (t' + 1)) (by omega)
      rw [show r = 2 * t' + 3 by omega]
      simp only [symmRankCount_def, show 2 * t' + 3 - 1 = 2 * t' + 2 by omega,
        show 2 * t' + 3 - 2 = 2 * t' + 1 by omega, show (2 * t' + 3) / 2 = t' + 1 by omega,
        show (2 * t' + 2) / 2 = t' + 1 by omega, show (2 * t' + 1) / 2 = t' by omega]
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ t' + 1),
        show 2 * t' + 3 = (2 * t' + 2) + 1 by omega, prod_range_sub_pow_succ q (2 * t' + 2) m,
        Finset.prod_range_succ (fun i ↦ (q : ℚ) ^ (m - i) - 1) (2 * t' + 2),
        Finset.prod_range_succ (fun i ↦ (q : ℚ) ^ (m - i) - 1) (2 * t' + 1),
        rat_pow_sub_pow_factor (q := q) (by omega : 2 * t' + 1 ≤ m),
        show (q : ℚ) ^ (m + 1) = (q : ℚ) ^ (2 * t' + 3) * (q : ℚ) ^ (m - (2 * t' + 2)) by
          rw [← pow_add, show 2 * t' + 3 + (m - (2 * t' + 2)) = m + 1 by omega],
        hpowq, show (q : ℚ) ^ (2 * t' + 3) = (q : ℚ) ^ (2 * t') * (q : ℚ) ^ 3 by rw [← pow_add],
        show (q : ℚ) ^ (2 * t' + 2) = (q : ℚ) ^ (2 * t') * (q : ℚ) ^ 2 by rw [← pow_add],
        pow_succ (q : ℚ) (2 * t')]
      field_simp [hq0, hden]; ring

private lemma symmHyperbolicSubEllipticCount_succ {q t m : ℕ} (hq : 1 < q) (ht : 1 ≤ t) :
    symmHyperbolicSubEllipticCount q t (m + 1) =
      (q : ℚ) ^ (2 * t) * symmHyperbolicSubEllipticCount q t m +
      (q : ℚ) * ((q : ℚ) ^ m - (q : ℚ) ^ (2 * (t - 1))) *
        symmHyperbolicSubEllipticCount q (t - 1) m := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨t', rfl⟩
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  by_cases hm : m + 1 < 2 * (t' + 1)
  · simp only [symmHyperbolicSubEllipticCount_def, prod_range_pow_sub_pow_eq_zero hm,
      prod_range_pow_sub_pow_eq_zero (by omega : m < 2 * (t' + 1)), zero_div, mul_zero, zero_add]
    by_cases hm2 : m = 2 * t'
    · rw [hm2, sub_self, mul_zero, zero_mul]
    · rw [prod_range_pow_sub_pow_eq_zero (by omega : m < 2 * t'), zero_div, mul_zero]
  · have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hden1 : (q : ℚ) ^ (2 * (t' + 1)) - 1 ≠ 0 := rat_pow_sub_one_ne_zero hq (by omega)
    have hden2 : (∏ i ∈ Finset.range t', ((q : ℚ) ^ (2 * t') - (q : ℚ) ^ (2 * i))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦
        rat_pow_sub_pow_ne_zero hq (by have := Finset.mem_range.mp hi; omega)
    rw [symmHyperbolicSubEllipticCount_def, symmHyperbolicSubEllipticCount_def,
      symmHyperbolicSubEllipticCount_def, prod_range_even_denom_succ,
      show Finset.range (2 * (t' + 1)) = Finset.range ((2 * t' + 1) + 1) from
        congrArg Finset.range (by omega),
      prod_range_pow_sub_pow_shift q (2 * t' + 1) m,
      Finset.prod_range_succ (fun i ↦ (q : ℚ) ^ m - (q : ℚ) ^ i) (2 * t' + 1),
      Finset.prod_range_succ (fun i ↦ (q : ℚ) ^ m - (q : ℚ) ^ i) (2 * t')]
    field_simp [hq0, hden1, hden2]
    rw [show (q : ℚ) ^ (2 * (t' + 1)) = (q : ℚ) ^ (2 * t' + 1) * (q : ℚ) by
        rw [show 2 * (t' + 1) = (2 * t' + 1) + 1 by omega, pow_succ],
      pow_succ' (q : ℚ) (2 * t'), pow_succ' (q : ℚ) m]
    ring

private lemma rank_fin0_eq_zero [Field F] (A : Matrix (Fin 0) (Fin 0) F) : A.rank = 0 := by
  rw [Subsingleton.elim A 0, rank_zero]

private lemma natCard_eq_sum_headBorder [Fintype F] [DecidableEq F]
    (m : ℕ) (P : Matrix (Fin (m + 1)) (Fin (m + 1)) F → Prop) (hP : ∀ A, P A → A.IsSymm) :
    (Nat.card {A : Matrix (Fin (m + 1)) (Fin (m + 1)) F // P A} : ℚ) =
      ∑ B : {B : Matrix (Fin m) (Fin m) F // B.IsSymm},
        ∑ y : Fin m → F, (Nat.card {z : F // P (headBorder z y B.1)} : ℚ) := by
  classical
  let e₁ : {A : Matrix (Fin (m + 1)) (Fin (m + 1)) F // P A} ≃
      Σ p : {B : Matrix (Fin m) (Fin m) F // B.IsSymm} × (Fin m → F),
        {z : F // P (headBorder z p.2 p.1.1)} :=
    { toFun := fun A ↦
        ⟨(⟨A.1.submatrix Fin.succ Fin.succ, (hP A.1 A.2).submatrix Fin.succ⟩, fun i ↦ A.1 0 i.succ),
          ⟨A.1 0 0, by rw [← headBorder_decomp (hP A.1 A.2)]; exact A.2⟩⟩
      invFun := fun x ↦ ⟨headBorder x.2.1 x.1.2 x.1.1.1, x.2.2⟩
      left_inv := fun A ↦ Subtype.ext (headBorder_decomp (hP A.1 A.2)).symm
      right_inv := fun ⟨⟨⟨B, hB⟩, y⟩, ⟨z, hz⟩⟩ ↦ by ext <;> simp }
  rw [Nat.card_congr e₁, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.sum_prod_type]
  push_cast
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    congrArg Nat.cast Nat.card_eq_fintype_card.symm

private lemma sum_piecewise_range [Field F] [Fintype F]
    (B : Matrix (Fin m) (Fin m) F) (f : (Fin m → F) → ℚ) (a b : ℚ)
    (ha : ∀ y, y ∈ LinearMap.range B.mulVecLin → f y = a)
    (hb : ∀ y, y ∉ LinearMap.range B.mulVecLin → f y = b) :
    (∑ y : Fin m → F, f y) =
      (Fintype.card F : ℚ) ^ B.rank * a +
        ((Fintype.card F : ℚ) ^ m - (Fintype.card F : ℚ) ^ B.rank) * b := by
  classical
  have hcard1 : (Finset.univ.filter fun y : Fin m → F ↦ y ∈ LinearMap.range B.mulVecLin).card =
      Fintype.card F ^ B.rank := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Nat.card_congr (⟨fun y ↦ ⟨y.1, y.2⟩, fun y ↦ ⟨y.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        {y : Fin m → F // y ∈ LinearMap.range B.mulVecLin} ≃ Set.range B.mulVec),
      Matrix.natCard_range_mulVec_eq_pow_rank, Nat.card_eq_fintype_card]
  have hcard2 :
      (Finset.univ.filter fun y : Fin m → F ↦ y ∉ LinearMap.range B.mulVecLin).card =
        Fintype.card F ^ m - Fintype.card F ^ B.rank := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m → F))) (p := fun y ↦ y ∈ LinearMap.range B.mulVecLin)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at htot; omega
  simp_rw [fun y : Fin m → F ↦ show f y = if y ∈ LinearMap.range B.mulVecLin then a else b by
    by_cases hy : y ∈ LinearMap.range B.mulVecLin <;> simp [hy, ha, hb]]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    hcard1, hcard2]
  have hle : Fintype.card F ^ B.rank ≤ Fintype.card F ^ m :=
    Nat.pow_le_pow_right Fintype.card_pos (by simpa using B.rank_le_width)
  push_cast [Nat.cast_sub hle]; rfl

private lemma sum_symm_ite [Fintype F] [DecidableEq F]
    (Q : Matrix (Fin m) (Fin m) F → Prop) [DecidablePred Q] (c : ℚ) :
    (∑ B : {B : Matrix (Fin m) (Fin m) F // B.IsSymm}, if Q B.1 then c else 0) =
      c * (Nat.card {B : Matrix (Fin m) (Fin m) F // B.IsSymm ∧ Q B} : ℚ) := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact congrArg (c * Nat.cast ·) (Nat.card_congr
    ⟨fun B ↦ ⟨B.1.1, B.1.2, B.2⟩, fun B ↦ ⟨⟨B.1, B.2.1⟩, B.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩)

private lemma natCard_ne_point [Fintype F] (z₀ : F) :
    Nat.card {z : F // z ≠ z₀} = Fintype.card F - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    show (Finset.univ.filter fun z : F ↦ z ≠ z₀) = Finset.univ.erase z₀ from by ext; simp,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

private lemma natCard_split_at_rat [Finite F] (z₀ : F) (P : F → Prop) [Decidable (P z₀)] :
    (Nat.card {z : F // P z} : ℚ) =
      (if P z₀ then 1 else 0) + (Nat.card {z : F // z ≠ z₀ ∧ P z} : ℚ) := by
  classical
  let e : {z : F // P z} ≃ {z : F // z = z₀ ∧ P z} ⊕ {z : F // z ≠ z₀ ∧ P z} :=
    { toFun := fun z ↦ if h : z.1 = z₀ then Sum.inl ⟨z.1, h, z.2⟩ else Sum.inr ⟨z.1, h, z.2⟩
      invFun := Sum.elim (fun z ↦ ⟨z.1, z.2.2⟩) (fun z ↦ ⟨z.1, z.2.2⟩)
      left_inv := fun z ↦ Subtype.ext (by by_cases h : z.1 = z₀ <;> simp [h])
      right_inv := fun x ↦ by rcases x with ⟨z, hz, _⟩ | ⟨z, hz, _⟩ <;> simp [hz] }
  have h0 : (Nat.card {z : F // z = z₀ ∧ P z} : ℚ) = if P z₀ then 1 else 0 := by
    by_cases h : P z₀
    · have : Unique {z : F // z = z₀ ∧ P z} := ⟨⟨⟨z₀, rfl, h⟩⟩, fun z ↦ Subtype.ext z.2.1⟩
      rw [Nat.card_unique]; simp [h]
    · have : IsEmpty {z : F // z = z₀ ∧ P z} := ⟨fun z ↦ h (z.2.1 ▸ z.2.2)⟩; simp [h]
  rw [Nat.card_congr e, Nat.card_sum, Nat.cast_add, h0]

private lemma natCard_headBorder_const_iff [Fintype F]
    {y : Fin m → F} {B : Matrix (Fin m) (Fin m) F}
    (P : Matrix (Fin (m + 1)) (Fin (m + 1)) F → Prop) (b : Prop) [Decidable b]
    (hiff : ∀ z : F, P (headBorder z y B) ↔ b) :
    (Nat.card {z : F // P (headBorder z y B)} : ℚ) = if b then (Fintype.card F : ℚ) else 0 := by
  by_cases hb : b
  · rw [Nat.card_congr ⟨fun z ↦ z.1, fun z ↦ ⟨z, (hiff z).mpr hb⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      Nat.card_eq_fintype_card]; simp [hb]
  · have : IsEmpty {z : F // P (headBorder z y B)} := ⟨fun z ↦ hb ((hiff z.1).mp z.2)⟩; simp [hb]

private lemma natCard_ne_sq_eq_nonsq [Field F] [Finite F] [Invertible (2 : F)]
    (z₀ c : F) (hc : c ≠ 0) :
    Nat.card {z : F // z ≠ z₀ ∧ IsSquare (c * (z - z₀))} =
      Nat.card {z : F // z ≠ z₀ ∧ ¬ IsSquare (c * (z - z₀))} := by
  let _ := Fintype.ofFinite F
  have hmul : ∀ w : F, c * (c⁻¹ * w + z₀ - z₀) = w := fun w ↦ by
    rw [add_sub_cancel_right, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hne : ∀ w : F, w ≠ 0 → c⁻¹ * w + z₀ ≠ z₀ := fun w hw h ↦
    hw ((mul_eq_zero.mp (by linear_combination h)).resolve_left (inv_ne_zero hc))
  let e₁ : {z : F // z ≠ z₀ ∧ IsSquare (c * (z - z₀))} ≃ {w : F // w ≠ 0 ∧ IsSquare w} :=
    ⟨fun z ↦ ⟨c * (z.1 - z₀), mul_ne_zero hc (sub_ne_zero.mpr z.2.1), z.2.2⟩,
      fun w ↦ ⟨c⁻¹ * w.1 + z₀, hne w.1 w.2.1, (hmul w.1).symm ▸ w.2.2⟩,
      fun z ↦ Subtype.ext (by field_simp [hc]; ring), fun w ↦ Subtype.ext (hmul w.1)⟩
  let e₂ : {z : F // z ≠ z₀ ∧ ¬ IsSquare (c * (z - z₀))} ≃ {w : F // ¬ IsSquare w} :=
    ⟨fun z ↦ ⟨c * (z.1 - z₀), z.2.2⟩, fun w ↦ ⟨c⁻¹ * w.1 + z₀,
      hne w.1 (fun hw ↦ w.2 ⟨0, by rw [hw, mul_zero]⟩), (hmul w.1).symm ▸ w.2⟩,
      fun z ↦ Subtype.ext (by field_simp [hc]; ring), fun w ↦ Subtype.ext (hmul w.1)⟩
  rw [Nat.card_congr e₁, Nat.card_congr e₂, natCard_ne_zero_isSquare, natCard_not_isSquare]

private lemma isSymm_border_sum [Field F] [Fintype F]
    (r : ℕ) (B : {B : Matrix (Fin m) (Fin m) F // B.IsSymm}) :
    (∑ y : Fin m → F,
      (Nat.card {z : F // (headBorder z y B.1).IsSymm ∧ (headBorder z y B.1).rank = r + 1} : ℚ)) =
      (if B.1.rank = r + 1 then (Fintype.card F : ℚ) ^ (r + 1) else 0) +
      (if B.1.rank = r then (Fintype.card F : ℚ) ^ r * ((Fintype.card F : ℚ) - 1) else 0) +
      (if B.1.rank + 2 = r + 1 then
        (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) ^ m - (Fintype.card F : ℚ) ^ B.1.rank)
        else 0) := by
  classical
  rw [sum_piecewise_range B.1 _
      ((if B.1.rank = r + 1 then 1 else 0) +
        (if B.1.rank = r then (Fintype.card F : ℚ) - 1 else 0))
      (if B.1.rank + 2 = r + 1 then (Fintype.card F : ℚ) else 0)]
  · by_cases h1 : B.1.rank = r + 1 <;> by_cases h2 : B.1.rank = r <;>
      by_cases h3 : B.1.rank + 2 = r + 1 <;> simp [h1, h2, h3]; ring
  · rintro y ⟨u, hu⟩
    let z₀ := u ⬝ᵥ (B.1 *ᵥ u)
    rw [natCard_split_at_rat z₀]; simp only [isSymm_headBorder_iff, B.2, true_and]
    rw [rank_border_of_mem_range_eq B.2 hu.symm rfl]; congr 1
    by_cases hr : B.1.rank = r
    · rw [Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ and_iff_left_of_imp fun hzz ↦ by
          rw [rank_border_of_mem_range_ne B.2 hu.symm hzz, hr]),
        natCard_ne_point, Nat.cast_sub Fintype.card_pos]; simp [hr]
    · have : IsEmpty {z : F // z ≠ z₀ ∧ (headBorder z y B.1).rank = r + 1} := ⟨fun z ↦ hr (by
        have := rank_border_of_mem_range_ne B.2 hu.symm z.2.1; have := z.2.2; omega)⟩; simp [hr]
  · intro y hy
    rw [natCard_headBorder_const_iff (fun A ↦ A.IsSymm ∧ A.rank = r + 1) (B.1.rank + 2 = r + 1)
      fun z ↦ by simp [rank_border_of_not_mem_range B.2 z hy, B.2]]

/-- MacWilliams counting formula: over any finite field `F` of order `q`, the number of
symmetric `m × m` matrices over `F` of rank `r` equals `symmRankCount q r m`. -/
theorem natCard_isSymm_rank_eq [Field F] [Fintype F] (m r : ℕ) :
    (Nat.card {A : Matrix (Fin m) (Fin m) F // A.IsSymm ∧ A.rank = r} : ℚ) =
      symmRankCount (Fintype.card F) r m := by
  classical
  have hzero : ∀ n : ℕ, (Nat.card {A : Matrix (Fin n) (Fin n) F // A.IsSymm ∧ A.rank = 0} : ℚ) =
      1 := fun n ↦ by
    rw [Nat.card_congr ⟨fun _ ↦ (), fun _ ↦ ⟨0, isSymm_zero, rank_zero⟩,
        fun A ↦ Subtype.ext (eq_zero_of_rank_eq_zero' A.2.2).symm, fun _ ↦ rfl⟩,
      Nat.card_unique]; simp
  induction m generalizing r with
  | zero => cases r with
    | zero => rw [hzero 0, symmRankCount_zero]
    | succ r =>
      rw [@Nat.card_of_isEmpty _ ⟨fun A : {A : Matrix (Fin 0) (Fin 0) F // A.IsSymm ∧
          A.rank = r + 1} ↦ by have := rank_fin0_eq_zero A.1; have := A.2.2; omega⟩,
        Nat.cast_zero, symmRankCount_def, prod_range_sub_pow_eq_zero (Nat.zero_lt_succ r), mul_zero]
  | succ m ih => cases r with
    | zero => rw [hzero (m + 1), symmRankCount_zero]
    | succ r =>
      set q := Fintype.card F
      rw [natCard_eq_sum_headBorder m (fun A ↦ A.IsSymm ∧ A.rank = r + 1) (fun _ h ↦ h.1),
        Finset.sum_congr rfl fun B _ ↦ isSymm_border_sum r B, Finset.sum_add_distrib,
        Finset.sum_add_distrib, sum_symm_ite (fun B ↦ B.rank = r + 1),
        sum_symm_ite (fun B ↦ B.rank = r), ih (r + 1), ih r]
      cases r with
      | zero =>
        rw [Finset.sum_eq_zero (fun B _ ↦ by simp [show B.1.rank + 2 ≠ 0 + 1 by omega]), add_zero,
          Nat.zero_add, symmRankCount_zero, symmRankCount_def, symmRankCount_def,
          show 1 / 2 = 0 by decide, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
          Finset.prod_empty, Finset.prod_range_one, Finset.prod_range_one, pow_zero, Nat.sub_zero,
          Nat.sub_zero, pow_succ' (q : ℚ) m]; ring
      | succ r' =>
        have hcongr : ∀ B : {B : Matrix (Fin m) (Fin m) F // B.IsSymm},
            (if B.1.rank + 2 = r' + 2 then (q : ℚ) * ((q : ℚ) ^ m - (q : ℚ) ^ B.1.rank) else 0) =
              if B.1.rank = r' then (q : ℚ) * ((q : ℚ) ^ m - (q : ℚ) ^ r') else 0 := fun B ↦ by
          by_cases h : B.1.rank = r' <;> simp [h]
        rw [Finset.sum_congr rfl fun B _ ↦ hcongr B, sum_symm_ite (fun B ↦ B.rank = r'), ih r']
        simpa [show r' + 2 - 1 = r' + 1 by omega, show r' + 2 - 2 = r' by omega] using
          (symmRankCount_succ (q := q) (r := r' + 2) (m := m) Fintype.one_lt_card (by omega)).symm

private lemma sum_symm_sub_ite [Fintype F] [DecidableEq F]
    (P Q : Matrix (Fin m) (Fin m) F → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ B, P B → B.IsSymm) (hQ : ∀ B, Q B → B.IsSymm) (c : ℚ) :
    (∑ B : {B : Matrix (Fin m) (Fin m) F // B.IsSymm},
      ((if P B.1 then c else 0) - (if Q B.1 then c else 0))) =
      c * ((Nat.card {B : Matrix (Fin m) (Fin m) F // P B} : ℚ) -
        (Nat.card {B : Matrix (Fin m) (Fin m) F // Q B} : ℚ)) := by
  have hcard : ∀ (R : Matrix (Fin m) (Fin m) F → Prop), (∀ B, R B → B.IsSymm) →
      Nat.card {B : Matrix (Fin m) (Fin m) F // B.IsSymm ∧ R B} =
        Nat.card {B : Matrix (Fin m) (Fin m) F // R B} := fun R hR ↦
    Nat.card_congr ⟨fun B ↦ ⟨B.1, B.2.2⟩, fun B ↦ ⟨B.1, hR B.1 B.2, B.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Finset.sum_sub_distrib, sum_symm_ite P, sum_symm_ite Q, hcard P hP, hcard Q hQ, mul_sub]

private lemma hypSubEll_border_mem [Field F] [Finite F] [Invertible (2 : F)]
    [DecidablePred (IsHyperbolicSymm (F := F) (m := m))]
    [DecidablePred (IsEllipticSymm (F := F) (m := m))]
    {t : ℕ} {B : {B : Matrix (Fin m) (Fin m) F // B.IsSymm}} {y u : Fin m → F}
    (hu : B.1.mulVecLin u = y) :
    (Nat.card {z : F // IsHyperbolicSymm (headBorder z y B.1) ∧
        (headBorder z y B.1).rank = 2 * (t + 1)} : ℚ) -
      (Nat.card {z : F // IsEllipticSymm (headBorder z y B.1) ∧
        (headBorder z y B.1).rank = 2 * (t + 1)} : ℚ) =
      (if IsHyperbolicSymm B.1 ∧ B.1.rank = 2 * (t + 1) then 1 else 0) -
        (if IsEllipticSymm B.1 ∧ B.1.rank = 2 * (t + 1) then 1 else 0) := by
  let z₀ := u ⬝ᵥ (B.1 *ᵥ u)
  have hr_eq := rank_border_of_mem_range_eq B.2 hu.symm (rfl : z₀ = _)
  have hite : ∀ (Q₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) F → Prop)
      (Q₂ : Matrix (Fin m) (Fin m) F → Prop)
      [Decidable (Q₁ (headBorder z₀ y B.1) ∧ (headBorder z₀ y B.1).rank = 2 * (t + 1))]
      [Decidable (Q₂ B.1 ∧ B.1.rank = 2 * (t + 1))],
      (B.1.rank = 2 * (t + 1) → (Q₁ (headBorder z₀ y B.1) ↔ Q₂ B.1)) →
      (if Q₁ (headBorder z₀ y B.1) ∧ (headBorder z₀ y B.1).rank = 2 * (t + 1) then (1 : ℚ) else 0) =
        if Q₂ B.1 ∧ B.1.rank = 2 * (t + 1) then 1 else 0 := fun Q₁ Q₂ _ _ hq ↦ by
    split_ifs <;> try rfl
    · rename_i h1 h2; have hr := hr_eq.symm.trans h1.2; exact absurd ⟨(hq hr).mp h1.1, hr⟩ h2
    · rename_i h1 h2; exact absurd ⟨(hq h2.2).mpr h2.1, hr_eq.trans h2.2⟩ h1
  have h0_H := fun [Decidable (IsHyperbolicSymm (headBorder z₀ y B.1) ∧
      (headBorder z₀ y B.1).rank = 2 * (t + 1))] ↦ hite IsHyperbolicSymm IsHyperbolicSymm
    fun _ ↦ isHyperbolicSymm_border_of_mem_range_eq_iff B.2 ⟨t + 1, by omega⟩ hu.symm rfl
  have h0_E := fun [Decidable (IsEllipticSymm (headBorder z₀ y B.1) ∧
      (headBorder z₀ y B.1).rank = 2 * (t + 1))] ↦ hite IsEllipticSymm IsEllipticSymm
    fun _ ↦ isEllipticSymm_border_of_mem_range_eq_iff B.2 ⟨t + 1, by omega⟩ hu.symm rfl
  classical
  rw [natCard_split_at_rat z₀ (fun z ↦ IsHyperbolicSymm (headBorder z y B.1) ∧
      (headBorder z y B.1).rank = 2 * (t + 1)), natCard_split_at_rat z₀ (fun z ↦
      IsEllipticSymm (headBorder z y B.1) ∧ (headBorder z y B.1).rank = 2 * (t + 1)), h0_H, h0_E]
  have hne_eq : Nat.card {z : F // z ≠ z₀ ∧ IsHyperbolicSymm (headBorder z y B.1) ∧
        (headBorder z y B.1).rank = 2 * (t + 1)} = Nat.card {z : F // z ≠ z₀ ∧
        IsEllipticSymm (headBorder z y B.1) ∧ (headBorder z y B.1).rank = 2 * (t + 1)} := by
    by_cases hr : B.1.rank + 1 = 2 * (t + 1)
    · have hodd : Odd B.1.rank := ⟨t, by omega⟩
      obtain ⟨P, δ, hδ, hP, hcongr⟩ := B.2.exists_isUnit_congr_canonicalDiag
      let c : F := (-1 : F) ^ (t + 1) * δ
      have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hδ
      have hcz : ∀ z : F, (-1 : F) ^ ((B.1.rank + 1) / 2) * (z - u ⬝ᵥ (B.1 *ᵥ u)) * δ =
          c * (z - z₀) := fun z ↦ by
        rw [show (B.1.rank + 1) / 2 = t + 1 by omega]; simp only [c, z₀]; ring
      have heq_sub : ∀ (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) F → Prop) (R : F → Prop),
          (∀ z (hzz : z ≠ z₀), Q (headBorder z y B.1) ↔ R z) →
          Nat.card {z : F // z ≠ z₀ ∧ Q (headBorder z y B.1) ∧
            (headBorder z y B.1).rank = 2 * (t + 1)} = Nat.card {z : F // z ≠ z₀ ∧ R z} :=
        fun Q R hQR ↦ Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ and_congr_right fun hzz ↦ by
          rw [rank_border_of_mem_range_ne B.2 hu.symm hzz, hr, hQR z hzz]; simp)
      rw [heq_sub IsHyperbolicSymm (fun z ↦ IsSquare (c * (z - z₀))) (fun z hzz ↦ by
            rw [isHyperbolicSymm_border_of_mem_range_ne_iff
              B.2 hodd hu.symm hzz hδ hP hcongr, hcz]),
        heq_sub IsEllipticSymm (fun z ↦ ¬ IsSquare (c * (z - z₀))) (fun z hzz ↦ by
            rw [isEllipticSymm_border_of_mem_range_ne_iff
              B.2 hodd hu.symm hzz hδ hP hcongr, hcz]),
        natCard_ne_sq_eq_nonsq z₀ c hc]
    · have hempty : ∀ Q : Matrix (Fin (m + 1)) (Fin (m + 1)) F → Prop,
          Nat.card {z : F // z ≠ z₀ ∧ Q (headBorder z y B.1) ∧
            (headBorder z y B.1).rank = 2 * (t + 1)} = 0 := fun Q ↦
        @Nat.card_of_isEmpty _ ⟨fun z ↦ hr (by
          have := rank_border_of_mem_range_ne B.2 hu.symm z.2.1; have := z.2.2.2; omega)⟩
      rw [hempty IsHyperbolicSymm, hempty IsEllipticSymm]
  linarith [congrArg (Nat.cast (R := ℚ)) hne_eq]

private lemma hypSubEll_border_sum [Field F] [Fintype F] [Invertible (2 : F)]
    [DecidablePred (IsHyperbolicSymm (F := F) (m := m))]
    [DecidablePred (IsEllipticSymm (F := F) (m := m))]
    (t : ℕ) (B : {B : Matrix (Fin m) (Fin m) F // B.IsSymm}) :
    (∑ y : Fin m → F,
      ((Nat.card {z : F // IsHyperbolicSymm (headBorder z y B.1) ∧
          (headBorder z y B.1).rank = 2 * (t + 1)} : ℚ) -
       (Nat.card {z : F // IsEllipticSymm (headBorder z y B.1) ∧
          (headBorder z y B.1).rank = 2 * (t + 1)} : ℚ))) =
      ((if IsHyperbolicSymm B.1 ∧ B.1.rank = 2 * (t + 1) then
          (Fintype.card F : ℚ) ^ (2 * (t + 1)) else 0) -
       (if IsEllipticSymm B.1 ∧ B.1.rank = 2 * (t + 1) then
          (Fintype.card F : ℚ) ^ (2 * (t + 1)) else 0)) +
      ((if IsHyperbolicSymm B.1 ∧ B.1.rank = 2 * t then
          (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) ^ m - (Fintype.card F : ℚ) ^ (2 * t))
          else 0) -
       (if IsEllipticSymm B.1 ∧ B.1.rank = 2 * t then
          (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) ^ m - (Fintype.card F : ℚ) ^ (2 * t))
          else 0)) := by
  rw [sum_piecewise_range B.1 _
      ((if IsHyperbolicSymm B.1 ∧ B.1.rank = 2 * (t + 1) then 1 else 0) -
       (if IsEllipticSymm B.1 ∧ B.1.rank = 2 * (t + 1) then 1 else 0))
      ((if IsHyperbolicSymm B.1 ∧ B.1.rank = 2 * t then (Fintype.card F : ℚ) else 0) -
       (if IsEllipticSymm B.1 ∧ B.1.rank = 2 * t then (Fintype.card F : ℚ) else 0))]
  · by_cases hr1 : B.1.rank = 2 * (t + 1) <;> by_cases hr0 : B.1.rank = 2 * t <;>
      by_cases hH : IsHyperbolicSymm B.1 <;> by_cases hE : IsEllipticSymm B.1 <;>
      simp [hr1, hr0, hH, hE] <;> ring
  · rintro y ⟨u, hu⟩; exact hypSubEll_border_mem hu
  · intro y hy
    by_cases hr : B.1.rank = 2 * t
    · have hev : Even B.1.rank := ⟨t, by omega⟩
      rw [natCard_headBorder_const_iff (fun A ↦ IsHyperbolicSymm A ∧ A.rank = 2 * (t + 1))
            (IsHyperbolicSymm B.1) (fun z ↦ by
              simp [rank_border_of_not_mem_range B.2 z hy, hr,
                show 2 * t + 2 = 2 * (t + 1) by omega,
                isHyperbolicSymm_border_of_not_mem_range B.2 hev z hy]),
          natCard_headBorder_const_iff (fun A ↦ IsEllipticSymm A ∧ A.rank = 2 * (t + 1))
            (IsEllipticSymm B.1) (fun z ↦ by
              simp [rank_border_of_not_mem_range B.2 z hy, hr,
                show 2 * t + 2 = 2 * (t + 1) by omega,
                isEllipticSymm_border_of_not_mem_range B.2 hev z hy])]; simp [hr]
    · have hempty : ∀ Q : Matrix (Fin (m + 1)) (Fin (m + 1)) F → Prop,
          (Nat.card {z : F // Q (headBorder z y B.1) ∧ (headBorder z y B.1).rank = 2 * (t + 1)} :
            ℚ) = 0 := fun Q ↦ by
        rw [@Nat.card_of_isEmpty _ ⟨fun z ↦ hr (by
          have := rank_border_of_not_mem_range B.2 z.1 hy; have := z.2.2; omega)⟩, Nat.cast_zero]
      rw [hempty IsHyperbolicSymm, hempty IsEllipticSymm]; simp [hr]

/-- Schmidt signed-difference counting formula: over an odd finite field `F` of order `q`, the
difference between the counts of hyperbolic and elliptic symmetric `m × m` matrices of rank `2 * t`
equals `symmHyperbolicSubEllipticCount q t m`. -/
theorem natCard_isHyperbolicSymm_sub_isEllipticSymm [Field F] [Fintype F] [Invertible (2 : F)]
    (m t : ℕ) :
    (Nat.card {A : Matrix (Fin m) (Fin m) F // IsHyperbolicSymm A ∧ A.rank = 2 * t} : ℚ) -
      (Nat.card {A : Matrix (Fin m) (Fin m) F // IsEllipticSymm A ∧ A.rank = 2 * t} : ℚ) =
      symmHyperbolicSubEllipticCount (Fintype.card F) t m := by
  classical
  have hzero : ∀ n : ℕ, (Nat.card {A : Matrix (Fin n) (Fin n) F // IsHyperbolicSymm A ∧
      A.rank = 0} : ℚ) - (Nat.card {A : Matrix (Fin n) (Fin n) F // IsEllipticSymm A ∧
      A.rank = 0} : ℚ) = 1 := fun n ↦ by
    rw [Nat.card_congr ⟨fun _ ↦ (), fun _ ↦ ⟨0, isHyperbolicSymm_zero, rank_zero⟩,
        fun A ↦ Subtype.ext (eq_zero_of_rank_eq_zero' A.2.2).symm, fun _ ↦ rfl⟩,
      Nat.card_unique, @Nat.card_of_isEmpty _ ⟨fun A : {A : Matrix (Fin n) (Fin n) F //
        IsEllipticSymm A ∧ A.rank = 0} ↦ A.2.1.rank_ne_zero A.2.2⟩]; simp
  induction m generalizing t with
  | zero => cases t with
    | zero => simpa using hzero 0
    | succ t =>
      have hempty : ∀ Q : Matrix (Fin 0) (Fin 0) F → Prop,
          (Nat.card {A : Matrix (Fin 0) (Fin 0) F // Q A ∧ A.rank = 2 * (t + 1)} : ℚ) = 0 :=
        fun Q ↦ by rw [@Nat.card_of_isEmpty _ ⟨fun A ↦ by
          have := rank_fin0_eq_zero A.1; have := A.2.2; omega⟩, Nat.cast_zero]
      rw [hempty IsHyperbolicSymm, hempty IsEllipticSymm, sub_zero,
        symmHyperbolicSubEllipticCount_def, prod_range_pow_sub_pow_eq_zero (by omega), zero_div]
  | succ m ih => cases t with
    | zero => simpa using hzero (m + 1)
    | succ t =>
      set q := Fintype.card F
      rw [natCard_eq_sum_headBorder m (fun A ↦ IsHyperbolicSymm A ∧ A.rank = 2 * (t + 1))
          (fun _ h ↦ h.1.isSymm), natCard_eq_sum_headBorder m
          (fun A ↦ IsEllipticSymm A ∧ A.rank = 2 * (t + 1)) (fun _ h ↦ h.1.isSymm),
        ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl fun B _ ↦ hypSubEll_border_sum t B, Finset.sum_add_distrib,
        sum_symm_sub_ite (fun B ↦ IsHyperbolicSymm B ∧ B.rank = 2 * (t + 1))
          (fun B ↦ IsEllipticSymm B ∧ B.rank = 2 * (t + 1)) (fun _ h ↦ h.1.isSymm)
          (fun _ h ↦ h.1.isSymm) ((q : ℚ) ^ (2 * (t + 1))),
        sum_symm_sub_ite (fun B ↦ IsHyperbolicSymm B ∧ B.rank = 2 * t)
          (fun B ↦ IsEllipticSymm B ∧ B.rank = 2 * t) (fun _ h ↦ h.1.isSymm)
          (fun _ h ↦ h.1.isSymm) ((q : ℚ) * ((q : ℚ) ^ m - (q : ℚ) ^ (2 * t))), ih (t + 1), ih t]
      simpa [Nat.add_sub_cancel] using (symmHyperbolicSubEllipticCount_succ
        (Fintype.one_lt_card (α := F)) (by omega : 1 ≤ t + 1) (m := m)).symm

private lemma natCard_isHyperbolicSymm_add_isEllipticSymm [Field F] [Finite F]
    [Invertible (2 : F)] (m t : ℕ) :
    (Nat.card {A : Matrix (Fin m) (Fin m) F // IsHyperbolicSymm A ∧ A.rank = 2 * t} : ℚ) +
      (Nat.card {A : Matrix (Fin m) (Fin m) F // IsEllipticSymm A ∧ A.rank = 2 * t} : ℚ) =
      (Nat.card {A : Matrix (Fin m) (Fin m) F // A.IsSymm ∧ A.rank = 2 * t} : ℚ) := by
  classical
  let e : {A : Matrix (Fin m) (Fin m) F // IsHyperbolicSymm A ∧ A.rank = 2 * t} ⊕
      {A : Matrix (Fin m) (Fin m) F // IsEllipticSymm A ∧ A.rank = 2 * t} ≃
      {A : Matrix (Fin m) (Fin m) F // A.IsSymm ∧ A.rank = 2 * t} :=
    { toFun := Sum.elim (fun A ↦ ⟨A.1, A.2.1.isSymm, A.2.2⟩) (fun A ↦ ⟨A.1, A.2.1.isSymm, A.2.2⟩)
      invFun := fun A ↦ if h : IsHyperbolicSymm A.1 then Sum.inl ⟨A.1, h, A.2.2⟩
        else Sum.inr ⟨A.1,
          (isHyperbolicSymm_or_isEllipticSymm_of_even A.2.1 ⟨t, by omega⟩).resolve_left h, A.2.2⟩
      left_inv := fun x ↦ by rcases x with ⟨A, hA, _⟩ | ⟨A, hA, _⟩ <;>
        [simp [hA]; simp [show ¬ IsHyperbolicSymm A from fun h ↦ h.not_isEllipticSymm hA]]
      right_inv := fun A ↦ by by_cases h : IsHyperbolicSymm A.1 <;> simp [h] }
  have hc := Nat.card_congr e; rw [Nat.card_sum] at hc; exact_mod_cast hc

/-- Schmidt hyperbolic counting formula: over an odd finite field `F` of order `q`, the number of
hyperbolic symmetric `m × m` matrices of rank `2 * t` equals `symmHyperbolicCount q t m`. -/
theorem natCard_isHyperbolicSymm_rank_eq [Field F] [Fintype F] [Invertible (2 : F)] (m t : ℕ) :
    (Nat.card {A : Matrix (Fin m) (Fin m) F // IsHyperbolicSymm A ∧ A.rank = 2 * t} : ℚ) =
      symmHyperbolicCount (Fintype.card F) t m := by
  have hadd := natCard_isHyperbolicSymm_add_isEllipticSymm (F := F) m t
  have hsub := natCard_isHyperbolicSymm_sub_isEllipticSymm (F := F) m t
  rw [natCard_isSymm_rank_eq, symmRankCount_even_eq Fintype.one_lt_card] at hadd
  rw [symmHyperbolicCount_def]; linarith

/-- Schmidt elliptic counting formula: over an odd finite field `F` of order `q`, the number of
elliptic symmetric `m × m` matrices of rank `2 * t` equals `symmEllipticCount q t m`. -/
theorem natCard_isEllipticSymm_rank_eq [Field F] [Fintype F] [Invertible (2 : F)] (m t : ℕ) :
    (Nat.card {A : Matrix (Fin m) (Fin m) F // IsEllipticSymm A ∧ A.rank = 2 * t} : ℚ) =
      symmEllipticCount (Fintype.card F) t m := by
  have hadd := natCard_isHyperbolicSymm_add_isEllipticSymm (F := F) m t
  have hsub := natCard_isHyperbolicSymm_sub_isEllipticSymm (F := F) m t
  rw [natCard_isSymm_rank_eq, symmRankCount_even_eq Fintype.one_lt_card] at hadd
  rw [symmEllipticCount_def]; linarith

end EnumerativeProofs

end EnumerativeCounting

end Matrix
