module

public import PaperLib.LinearAlgebra.Matrix.SmithNormalForm
public import PaperLib.Optimization.Control.ContinuousBehavioral.DiffOperator
public import PaperLib.Optimization.Control.ContinuousBehavioral.ProperRational

import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Kernel Behaviors, Behavioral Inclusion, Elimination, and State-Space Realization

Core behavioral systems theory for continuous-time linear time-invariant systems governed by
polynomial matrix differential operators `polyDiffOp R` on `SmoothTrajectory (Fin k → ℝ)`:

1. **Kernel and image behaviors**: `kernelBehavior`, `imageBehavior`, `_def`/`_iff` APIs, and
   closure under zero, identity, multiplication, unimodular rows, row stacking, and reindexing.
2. **Full-row-rank surjectivity and unimodular reduction**: diagonal, full-row-rank, and
   polynomial-invertible operator surjectivity and unimodular left row reduction.
3. **Behavioral inclusion**: `kernelBehavior R₁ ≤ kernelBehavior R₂ ↔ ∃ M, R₂ = M * R₁`.
4. **Latent-variable elimination and lattice joins**: projection to external kernel behaviors,
   full-row-rank pair reduction, and closure under submodule supremum.
5. **State-space to input-output realization**: elimination of state `x` from `(A, B, C, D)`
   yielding polynomial-invertible `P` and proper transfer matrix `P⁻¹ Q`.
6. **Concrete witnesses over `ℝ`**: inclusion/non-inclusion, latent elimination, and the double
   integrator state-space realization.

## Main declarations

* `PaperLib.ContinuousBehavioral.kernelBehavior`,
  `PaperLib.ContinuousBehavioral.kernelBehavior_def`,
  `PaperLib.ContinuousBehavioral.mem_kernelBehavior_iff`,
  `PaperLib.ContinuousBehavioral.kernelBehavior_zero`,
  `PaperLib.ContinuousBehavioral.kernelBehavior_one`,
  `PaperLib.ContinuousBehavioral.kernelBehavior_mul_left_le`,
  `PaperLib.ContinuousBehavioral.kernelBehavior_unit_mul`,
  `PaperLib.ContinuousBehavioral.kernelBehavior_stackRows`,
  `PaperLib.ContinuousBehavioral.kernelBehavior_reindex`
* `PaperLib.ContinuousBehavioral.imageBehavior`,
  `PaperLib.ContinuousBehavioral.imageBehavior_def`,
  `PaperLib.ContinuousBehavioral.mem_imageBehavior_iff`
* `PaperLib.ContinuousBehavioral.surjective_polyDiffOp_rectDiagonal`,
  `PaperLib.ContinuousBehavioral.surjective_polyDiffOp_of_linearIndependent`,
  `PaperLib.ContinuousBehavioral.surjective_polyDiffOp_of_isPolyInvertible`,
  `PaperLib.ContinuousBehavioral.exists_unimodular_row_reduction`
* `PaperLib.ContinuousBehavioral.kernelBehavior_le_iff_exists_mul_eq`
* `PaperLib.ContinuousBehavioral.exists_kernelBehavior_eq_proj_latent`,
  `PaperLib.ContinuousBehavioral.exists_fullRowRank_reduction_pair`,
  `PaperLib.ContinuousBehavioral.exists_kernelBehavior_eq_sup`
* `PaperLib.ContinuousBehavioral.exists_ioForm_of_stateSpace`
-/

public section

open scoped Matrix Polynomial

namespace PaperLib.ContinuousBehavioral

open PaperLib.Matrix SmoothTrajectory

/-! ### Kernel and image behaviors -/

section Behaviors

/-- The kernel behavior `ker R(d/dt) ≤ SmoothTrajectory (Fin k → ℝ)` cut out by a polynomial
matrix `R : Matrix (Fin r) (Fin k) ℝ[X]`. -/
@[expose] noncomputable def kernelBehavior {r k : ℕ} (R : Matrix (Fin r) (Fin k) ℝ[X]) :
    Submodule ℝ (SmoothTrajectory (Fin k → ℝ)) :=
  LinearMap.ker (polyDiffOp R)

/-- Definitional equation for `PaperLib.ContinuousBehavioral.kernelBehavior`. -/
theorem kernelBehavior_def {r k : ℕ} (R : Matrix (Fin r) (Fin k) ℝ[X]) :
    kernelBehavior R = LinearMap.ker (polyDiffOp R) := rfl

@[simp, grind =]
theorem mem_kernelBehavior_iff {r k : ℕ} (R : Matrix (Fin r) (Fin k) ℝ[X])
    (w : SmoothTrajectory (Fin k → ℝ)) :
    w ∈ kernelBehavior R ↔ polyDiffOp R w = 0 := Iff.rfl

@[simp]
theorem kernelBehavior_zero {r k : ℕ} :
    kernelBehavior (0 : Matrix (Fin r) (Fin k) ℝ[X]) = ⊤ := by ext w; simp

@[simp]
theorem kernelBehavior_one {r : ℕ} :
    kernelBehavior (1 : Matrix (Fin r) (Fin r) ℝ[X]) = ⊥ := by ext w; simp

/-- Left multiplication by a polynomial matrix enlarges the kernel behavior. -/
theorem kernelBehavior_mul_left_le {r₁ r₂ k : ℕ} (M : Matrix (Fin r₂) (Fin r₁) ℝ[X])
    (R : Matrix (Fin r₁) (Fin k) ℝ[X]) : kernelBehavior R ≤ kernelBehavior (M * R) := by
  intro w hw; rw [mem_kernelBehavior_iff] at hw ⊢; rw [polyDiffOp_mul, hw, map_zero]

/-- Left multiplication by a unimodular polynomial matrix preserves the kernel behavior. -/
@[simp]
theorem kernelBehavior_unit_mul {r k : ℕ} (U : GL (Fin r) ℝ[X])
    (R : Matrix (Fin r) (Fin k) ℝ[X]) :
    kernelBehavior ((U : Matrix (Fin r) (Fin r) ℝ[X]) * R) = kernelBehavior R := by
  refine le_antisymm ?_ (kernelBehavior_mul_left_le _ R)
  have hle := kernelBehavior_mul_left_le (↑U⁻¹ : Matrix (Fin r) (Fin r) ℝ[X])
    ((U : Matrix (Fin r) (Fin r) ℝ[X]) * R)
  rwa [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at hle

/-- The kernel behavior of vertically stacked matrices is the intersection of their kernels. -/
theorem kernelBehavior_stackRows {r₁ r₂ k : ℕ} (R₁ : Matrix (Fin r₁) (Fin k) ℝ[X])
    (R₂ : Matrix (Fin r₂) (Fin k) ℝ[X]) :
    kernelBehavior (stackRows R₁ R₂) = kernelBehavior R₁ ⊓ kernelBehavior R₂ := by
  ext w; rw [mem_kernelBehavior_iff, Submodule.mem_inf, mem_kernelBehavior_iff,
    mem_kernelBehavior_iff, stackRows_def, polyDiffOp_fromRows_eq_zero_iff]

/-- Membership in the kernel behavior of a row- and column-reindexed polynomial matrix. -/
theorem mem_kernelBehavior_reindex_iff {r r' k k' : ℕ} (R : Matrix (Fin r) (Fin k) ℝ[X])
    (e₁ : Fin r ≃ Fin r') (e₂ : Fin k ≃ Fin k') (w : SmoothTrajectory (Fin k' → ℝ)) :
    w ∈ kernelBehavior (R.reindex e₁ e₂) ↔
      ofFn (fun j ↦ w.coord (e₂ j)) ∈ kernelBehavior R := by
  rw [mem_kernelBehavior_iff, mem_kernelBehavior_iff, polyDiffOp_reindex_eq_zero_iff]

/-- Reindexing rows of a polynomial matrix preserves its kernel behavior. -/
theorem kernelBehavior_reindex {r r' k : ℕ} (R : Matrix (Fin r) (Fin k) ℝ[X])
    (e : Fin r ≃ Fin r') :
    kernelBehavior (R.reindex e (Equiv.refl (Fin k))) = kernelBehavior R := by
  ext w; rw [mem_kernelBehavior_reindex_iff]; simp

/-- The image behavior `im M(d/dt) ≤ SmoothTrajectory (Fin k → ℝ)` parametrized by a polynomial
matrix `M : Matrix (Fin k) (Fin l) ℝ[X]`. -/
@[expose] noncomputable def imageBehavior {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ[X]) :
    Submodule ℝ (SmoothTrajectory (Fin k → ℝ)) :=
  LinearMap.range (polyDiffOp M)

/-- Definitional equation for `PaperLib.ContinuousBehavioral.imageBehavior`. -/
theorem imageBehavior_def {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ[X]) :
    imageBehavior M = LinearMap.range (polyDiffOp M) := rfl

@[grind =]
theorem mem_imageBehavior_iff {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ[X])
    (w : SmoothTrajectory (Fin k → ℝ)) :
    w ∈ imageBehavior M ↔ ∃ ℓ : SmoothTrajectory (Fin l → ℝ), polyDiffOp M ℓ = w := Iff.rfl

end Behaviors

/-! ### Full-row-rank surjectivity and unimodular reduction -/

section Surjectivity

/-- Every rectangular diagonal differential operator of shape `r ≤ p` with nonzero diagonal
polynomials is surjective on smooth trajectories. -/
theorem surjective_polyDiffOp_rectDiagonal {r p : ℕ} (hrp : r ≤ p) {d : Fin r → ℝ[X]}
    (hd : ∀ i, d i ≠ 0) :
    Function.Surjective (polyDiffOp (Matrix.rectDiagonal r p d)) := by
  intro f
  choose g hg using fun i : Fin r ↦ surjective_evalPoly_of_ne_zero (hd i) (f.coord i)
  let w : SmoothTrajectory (Fin p → ℝ) :=
    ofFn fun j ↦ if hj : (j : ℕ) < r then g ⟨j, hj⟩ else 0
  refine ⟨w, ?_⟩
  ext t i
  rw [polyDiffOp_apply, Finset.sum_eq_single (Fin.castLE hrp i)]
  · rw [Matrix.rectDiagonal_apply_same r p d i (Fin.castLE hrp i) rfl i.isLt]
    have hcoord : w.coord (Fin.castLE hrp i) = g i := by ext s; simp [w, i.isLt]
    rw [hcoord, hg i, coord_apply]
  · intro j _ hj
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
    rw [Matrix.rectDiagonal_apply_ne r p d hne, evalPoly_zero, _root_.zero_apply]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- Every polynomial matrix differential operator whose rows are linearly independent over `ℝ[X]`
is surjective on smooth trajectories. -/
theorem surjective_polyDiffOp_of_linearIndependent {r p : ℕ} (G : Matrix (Fin r) (Fin p) ℝ[X])
    (hG : LinearIndependent ℝ[X] G.row) : Function.Surjective (polyDiffOp G) := by
  obtain ⟨r', hr'r, hr'p, U, V, d, hd_ne, hSNF⟩ := Matrix.exists_mul_mul_eq_rectDiagonal G
  have hr_eq : r' = r := by
    by_contra hne; have hlt : r' < r := lt_of_le_of_ne hr'r hne
    have hUG : (U : Matrix (Fin r) (Fin r) ℝ[X]) * G =
        Matrix.rectDiagonal r p d * (↑V⁻¹ : Matrix (Fin p) (Fin p) ℝ[X]) := by
      simpa [Matrix.mul_assoc] using congrArg (· * (↑V⁻¹ : Matrix (Fin p) (Fin p) ℝ[X])) hSNF
    have hrow0 : ∑ k : Fin r, (U : Matrix (Fin r) (Fin r) ℝ[X]) ⟨r', hlt⟩ k • G.row k = 0 := by
      funext j; have hcell := congrFun (congrFun hUG ⟨r', hlt⟩) j
      have hmul0 : (Matrix.rectDiagonal r p d * (↑V⁻¹ : Matrix (Fin p) (Fin p) ℝ[X]))
          ⟨r', hlt⟩ j = 0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun l _ ↦ by
          rw [Matrix.rectDiagonal_apply_of_ge r p d le_rfl, zero_mul]
      rw [hmul0, Matrix.mul_apply] at hcell; simpa [smul_eq_mul] using hcell
    have hUk0 := (Fintype.linearIndependent_iff.mp hG) _ hrow0
    have h1 : ((U : Matrix (Fin r) (Fin r) ℝ[X]) *
        (↑U⁻¹ : Matrix (Fin r) (Fin r) ℝ[X])) ⟨r', hlt⟩ ⟨r', hlt⟩ = 1 := by simp
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun k _ ↦ by rw [hUk0 k, zero_mul]] at h1
    exact zero_ne_one h1
  subst hr_eq; intro f
  obtain ⟨z, hz⟩ := surjective_polyDiffOp_rectDiagonal hr'p hd_ne
    (polyDiffOp (U : Matrix (Fin r') (Fin r') ℝ[X]) f)
  refine ⟨polyDiffOp (V : Matrix (Fin p) (Fin p) ℝ[X]) z, (polyDiffOpEquiv U).injective ?_⟩
  rw [polyDiffOpEquiv_apply, polyDiffOpEquiv_apply, ← polyDiffOp_mul, ← polyDiffOp_mul, hSNF, hz]

/-- Every polynomial-invertible square matrix induces a surjective differential operator. -/
theorem surjective_polyDiffOp_of_isPolyInvertible {p : ℕ} (P : Matrix (Fin p) (Fin p) ℝ[X])
    (hP : IsPolyInvertible P) : Function.Surjective (polyDiffOp P) := by
  rw [isPolyInvertible_iff_det_ne_zero] at hP
  have hli : LinearIndependent ℝ[X] P.row :=
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mpr
      ⟨Function.Embedding.refl _, by change P.det ≠ 0; exact hP⟩
  exact surjective_polyDiffOp_of_linearIndependent P hli

private lemma stackRows_rectDiagonal_zero_reindex {g p r : ℕ} (hrg : r ≤ g)
    (d : Fin r → ℝ[X]) :
    (stackRows (Matrix.rectDiagonal r p d)
        (0 : Matrix (Fin (g - r)) (Fin p) ℝ[X])).reindex
      (finCongr (Nat.add_sub_cancel' hrg)) (Equiv.refl _) = Matrix.rectDiagonal g p d := by
  funext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq]
  by_cases hi : (i : ℕ) < r
  · have hsymm : (finCongr (Nat.add_sub_cancel' hrg)).symm i = Fin.castAdd (g - r) ⟨i, hi⟩ := by
      ext; rfl
    rw [hsymm, stackRows_castAdd]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [Matrix.rectDiagonal_apply_same r p d ⟨i, hi⟩ j hij hi,
        Matrix.rectDiagonal_apply_same g p d i j hij hi]
    · rw [Matrix.rectDiagonal_apply_ne r p d hij, Matrix.rectDiagonal_apply_ne g p d hij]
  · have hlt : (i : ℕ) - r < g - r := by omega
    have hsymm : (finCongr (Nat.add_sub_cancel' hrg)).symm i =
        Fin.natAdd r ⟨(i : ℕ) - r, hlt⟩ := by ext; dsimp; omega
    rw [hsymm, stackRows_natAdd, Matrix.zero_apply,
      Matrix.rectDiagonal_apply_of_ge g p d (Nat.le_of_not_lt hi)]

private lemma reindex_refl_mul {a b c d : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin a) (Fin c) R) (e : Fin a ≃ Fin b) (B : Matrix (Fin c) (Fin d) R) :
    A.reindex e (Equiv.refl (Fin c)) * B = (A * B).reindex e (Equiv.refl (Fin d)) := by
  funext i j; simp [Matrix.mul_apply]

/-- Unimodular left row reduction of an arbitrary `g × p` polynomial matrix `G` to a
full-row-rank matrix `G'` of shape `r × p` (`r ≤ min g p`) stacked above zero rows. -/
theorem exists_unimodular_row_reduction {g p : ℕ} (G : Matrix (Fin g) (Fin p) ℝ[X]) :
    ∃ (r : ℕ) (hrg : r ≤ g) (_ : r ≤ p) (U : GL (Fin g) ℝ[X])
      (G' : Matrix (Fin r) (Fin p) ℝ[X]),
      LinearIndependent ℝ[X] G'.row ∧
      (U : Matrix (Fin g) (Fin g) ℝ[X]) * G =
        (stackRows G' (0 : Matrix (Fin (g - r)) (Fin p) ℝ[X])).reindex
          (finCongr (Nat.add_sub_cancel' hrg)) (Equiv.refl _) := by
  obtain ⟨r, hrg, hrp, U, V, d, hd_ne, hSNF⟩ := Matrix.exists_mul_mul_eq_rectDiagonal G
  let Vinv : Matrix (Fin p) (Fin p) ℝ[X] := (↑V⁻¹ : Matrix (Fin p) (Fin p) ℝ[X])
  let G' : Matrix (Fin r) (Fin p) ℝ[X] := Matrix.rectDiagonal r p d * Vinv
  refine ⟨r, hrg, hrp, U, G', ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hvec : c ᵥ* (Matrix.rectDiagonal r p d * Vinv) = 0 := by
      funext j
      simpa [G', Matrix.vecMul, dotProduct, smul_eq_mul] using congrFun hc j
    have hD : c ᵥ* Matrix.rectDiagonal r p d = 0 := by
      have h1 := congrArg (· ᵥ* (V : Matrix (Fin p) (Fin p) ℝ[X])) hvec
      rwa [Matrix.vecMul_vecMul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
        Matrix.zero_vecMul] at h1
    have hi := congrFun hD (Fin.castLE hrp i)
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single i] at hi
    · rw [Matrix.rectDiagonal_apply_same r p d i (Fin.castLE hrp i) rfl i.isLt,
        Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_right (hd_ne i)
    · intro k _ hki
      rw [Matrix.rectDiagonal_apply_ne r p d (fun h ↦ hki (Fin.ext h)), mul_zero]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  · have hUG : (U : Matrix (Fin g) (Fin g) ℝ[X]) * G = Matrix.rectDiagonal g p d * Vinv := by
      simpa [Vinv, Matrix.mul_assoc] using congrArg (· * Vinv) hSNF
    rw [hUG, ← stackRows_rectDiagonal_zero_reindex hrg d, reindex_refl_mul,
      stackRows_mul, Matrix.zero_mul]

end Surjectivity

/-! ### Behavioral inclusion theorem -/

section Inclusion

private lemma evalPoly_entry_eq_zero_of_ker_le {r₁ r₂ k : ℕ}
    {D : Matrix (Fin r₁) (Fin k) ℝ[X]} {R₂' : Matrix (Fin r₂) (Fin k) ℝ[X]}
    (hD_le : kernelBehavior D ≤ kernelBehavior R₂') (j : Fin k) (u : SmoothTrajectory ℝ)
    (hu : ∀ i' : Fin r₁, evalPoly (D i' j) u = 0) (i : Fin r₂) :
    evalPoly (R₂' i j) u = 0 := by
  let z : SmoothTrajectory (Fin k → ℝ) := ofFn fun m ↦ if m = j then u else 0
  have hcj : z.coord j = u := by ext s; simp [z]
  have hcm (m : Fin k) (hmj : m ≠ j) : z.coord m = 0 := by ext s; simp [z, hmj]
  have hz_D : z ∈ kernelBehavior D := by
    rw [mem_kernelBehavior_iff]; ext t i'; rw [polyDiffOp_apply, Finset.sum_eq_single j]
    · rw [hcj, hu i', _root_.zero_apply, _root_.zero_apply, Pi.zero_apply]
    · intro m _ hmj; rw [hcm m hmj, map_zero, _root_.zero_apply]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  have hz_R₂' := (mem_kernelBehavior_iff R₂' z).mp (hD_le hz_D)
  ext t; have hi := congrFun (congrArg (fun f : SmoothTrajectory (Fin r₂ → ℝ) ↦ f t) hz_R₂') i
  rw [polyDiffOp_apply, Finset.sum_eq_single j] at hi
  · rwa [hcj, _root_.zero_apply] at hi
  · intro m _ hmj; rw [hcm m hmj, map_zero, _root_.zero_apply]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- **Behavioral inclusion theorem.** For polynomial matrices `R₁`, `R₂` with the same number of
columns, `kernelBehavior R₁ ≤ kernelBehavior R₂` if and only if `R₂ = M * R₁` for some polynomial
matrix `M`. -/
theorem kernelBehavior_le_iff_exists_mul_eq {r₁ r₂ k : ℕ}
    (R₁ : Matrix (Fin r₁) (Fin k) ℝ[X]) (R₂ : Matrix (Fin r₂) (Fin k) ℝ[X]) :
    kernelBehavior R₁ ≤ kernelBehavior R₂ ↔
      ∃ M : Matrix (Fin r₂) (Fin r₁) ℝ[X], R₂ = M * R₁ := by
  constructor
  · intro hle
    obtain ⟨r, hrr₁, hrk, U, V, d, hd_ne, hSNF⟩ := Matrix.exists_mul_mul_eq_rectDiagonal R₁
    let D : Matrix (Fin r₁) (Fin k) ℝ[X] := Matrix.rectDiagonal r₁ k d
    let R₂' : Matrix (Fin r₂) (Fin k) ℝ[X] := R₂ * (V : Matrix (Fin k) (Fin k) ℝ[X])
    have hD_le : kernelBehavior D ≤ kernelBehavior R₂' := by
      intro z hz; rw [mem_kernelBehavior_iff] at hz ⊢
      let w : SmoothTrajectory (Fin k → ℝ) := polyDiffOp (V : Matrix (Fin k) (Fin k) ℝ[X]) z
      have hU_w : polyDiffOp (U : Matrix (Fin r₁) (Fin r₁) ℝ[X]) (polyDiffOp R₁ w) = 0 := by
        rw [← polyDiffOp_mul, show w = polyDiffOp (V : Matrix (Fin k) (Fin k) ℝ[X]) z from rfl,
          ← polyDiffOp_mul, hSNF]; exact hz
      have hR₁_w : polyDiffOp R₁ w = 0 :=
        (polyDiffOpEquiv U).injective (by simpa [polyDiffOpEquiv_apply] using hU_w)
      rw [polyDiffOp_mul]
      exact (mem_kernelBehavior_iff R₂ w).mp (hle ((mem_kernelBehavior_iff R₁ w).mpr hR₁_w))
    have hdvd (i : Fin r₂) (j : Fin k) (hj : (j : ℕ) < r) : d ⟨j, hj⟩ ∣ R₂' i j := by
      refine dvd_of_ker_evalPoly_le (hd_ne ⟨j, hj⟩) fun u hu ↦ ?_
      rw [LinearMap.mem_ker] at hu ⊢
      refine evalPoly_entry_eq_zero_of_ker_le hD_le j u (fun i' ↦ ?_) i
      dsimp only [D]
      by_cases hij : (i' : ℕ) = (j : ℕ)
      · have hi'r : (i' : ℕ) < r := hij ▸ hj
        rw [Matrix.rectDiagonal_apply_same r₁ k d i' j hij hi'r,
          show (⟨i', hi'r⟩ : Fin r) = ⟨j, hj⟩ from Fin.ext hij, hu]
      · rw [Matrix.rectDiagonal_apply_ne r₁ k d hij, evalPoly_zero]
    have hzero (i : Fin r₂) (j : Fin k) (hj : r ≤ (j : ℕ)) : R₂' i j = 0 := by
      refine eq_zero_of_forall_evalPoly_eq_zero fun u ↦
        evalPoly_entry_eq_zero_of_ker_le hD_le j u (fun i' ↦ ?_) i
      dsimp only [D]
      by_cases hij : (i' : ℕ) = (j : ℕ)
      · rw [Matrix.rectDiagonal_apply_of_ge r₁ k d (hij ▸ hj), evalPoly_zero]
      · rw [Matrix.rectDiagonal_apply_ne r₁ k d hij, evalPoly_zero]
    let Q : Matrix (Fin r₂) (Fin r₁) ℝ[X] := Matrix.of fun i i' ↦
      if h : (i' : ℕ) < r then R₂' i (Fin.castLE hrk ⟨i', h⟩) / d ⟨i', h⟩ else 0
    have hQD : Q * D = R₂' := by
      funext i j; rw [Matrix.mul_apply]
      by_cases hj : (j : ℕ) < r
      · rw [Finset.sum_eq_single (Fin.castLE hrr₁ ⟨j, hj⟩)]
        · have hcast : (Fin.castLE hrr₁ ⟨j, hj⟩ : Fin r₁).1 < r := hj
          have hcast_k : Fin.castLE hrk ⟨(Fin.castLE hrr₁ ⟨j, hj⟩ : Fin r₁).1, hcast⟩ = j :=
            Fin.ext rfl
          dsimp only [Q, D]
          rw [Matrix.of_apply, dite_eq_left hcast, hcast_k,
            Matrix.rectDiagonal_apply_same r₁ k d (Fin.castLE hrr₁ ⟨j, hj⟩) j rfl hj]
          have hrem := EuclideanDomain.div_add_mod (R₂' i j) (d ⟨j, hj⟩)
          rw [EuclideanDomain.mod_eq_zero.mpr (hdvd i j hj), add_zero, mul_comm] at hrem
          exact hrem
        · intro i' _ hi'; dsimp only [D]
          rw [Matrix.rectDiagonal_apply_ne r₁ k d (fun h ↦ hi' (Fin.ext h)), mul_zero]
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
      · rw [hzero i j (Nat.le_of_not_lt hj)]
        refine Finset.sum_eq_zero fun i' _ ↦ ?_; dsimp only [D]
        by_cases hij : (i' : ℕ) = (j : ℕ)
        · rw [Matrix.rectDiagonal_apply_of_ge r₁ k d (hij ▸ Nat.le_of_not_lt hj), mul_zero]
        · rw [Matrix.rectDiagonal_apply_ne r₁ k d hij, mul_zero]
    refine ⟨Q * (U : Matrix (Fin r₁) (Fin r₁) ℝ[X]), ?_⟩
    calc R₂ = R₂' * (↑V⁻¹ : Matrix (Fin k) (Fin k) ℝ[X]) := by simp [R₂', Matrix.mul_assoc]
      _ = (Q * D) * (↑V⁻¹ : Matrix (Fin k) (Fin k) ℝ[X]) := by rw [hQD]
      _ = (Q * ((U : Matrix (Fin r₁) (Fin r₁) ℝ[X]) * R₁ *
            (V : Matrix (Fin k) (Fin k) ℝ[X]))) * (↑V⁻¹ : Matrix (Fin k) (Fin k) ℝ[X]) := by
          rw [hSNF]
      _ = (Q * (U : Matrix (Fin r₁) (Fin r₁) ℝ[X])) * R₁ := by
          simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · rintro ⟨M, rfl⟩; exact kernelBehavior_mul_left_le M R₁

end Inclusion

/-! ### Latent-variable elimination and lattice joins -/

section Elimination

private lemma polyDiffOp_stackRows_eq_append {r₁ r₂ k : ℕ}
    (A₁ : Matrix (Fin r₁) (Fin k) ℝ[X]) (A₂ : Matrix (Fin r₂) (Fin k) ℝ[X])
    (w : SmoothTrajectory (Fin k → ℝ)) :
    polyDiffOp (stackRows A₁ A₂) w = (polyDiffOp A₁ w).append (polyDiffOp A₂ w) := by
  ext t i
  refine Fin.addCases (motive := fun idx ↦
    polyDiffOp (stackRows A₁ A₂) w t idx =
      ((polyDiffOp A₁ w).append (polyDiffOp A₂ w)) t idx) (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · rw [polyDiffOp_apply, append_apply, Fin.append_left, polyDiffOp_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [stackRows_castAdd]
  · rw [polyDiffOp_apply, append_apply, Fin.append_right, polyDiffOp_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [stackRows_natAdd]

private lemma append_eq_append_iff {m p : ℕ}
    (u₁ u₂ : SmoothTrajectory (Fin m → ℝ)) (y₁ y₂ : SmoothTrajectory (Fin p → ℝ)) :
    u₁.append y₁ = u₂.append y₂ ↔ u₁ = u₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg splitLeft h, by simpa using congrArg splitRight h⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma polyDiffOp_reindex_refl_eq_iff {r r' k l : ℕ}
    (A : Matrix (Fin r) (Fin k) ℝ[X]) (B : Matrix (Fin r) (Fin l) ℝ[X])
    (e : Fin r ≃ Fin r') (w : SmoothTrajectory (Fin k → ℝ))
    (z : SmoothTrajectory (Fin l → ℝ)) :
    polyDiffOp (A.reindex e (Equiv.refl (Fin k))) w =
        polyDiffOp (B.reindex e (Equiv.refl (Fin l))) z ↔
      polyDiffOp A w = polyDiffOp B z := by
  have hre {m : ℕ} (M : Matrix (Fin r) (Fin m) ℝ[X]) (u : SmoothTrajectory (Fin m → ℝ)) :
      polyDiffOp (M.reindex e (Equiv.refl (Fin m))) u =
        ofFn fun i' ↦ (polyDiffOp M u).coord (e.symm i') := by rw [polyDiffOp_reindex]; simp
  rw [hre A w, hre B z]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext t i; simpa using congrFun (congrArg (fun f : SmoothTrajectory (Fin r' → ℝ) ↦ f t) h) (e i)

private lemma stackRows_split_reindex {g r m : ℕ} (hrg : r ≤ g)
    (A : Matrix (Fin g) (Fin m) ℝ[X]) :
    let e := finCongr (Nat.add_sub_cancel' hrg)
    let A₁ : Matrix (Fin r) (Fin m) ℝ[X] :=
      Matrix.of fun i j ↦ A (e (Fin.castAdd (g - r) i)) j
    let A₂ : Matrix (Fin (g - r)) (Fin m) ℝ[X] :=
      Matrix.of fun i j ↦ A (e (Fin.natAdd r i)) j
    (stackRows A₁ A₂).reindex e (Equiv.refl _) = A := by
  intro e A₁ A₂
  funext i j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq]
  obtain ⟨idx, hidx⟩ := e.surjective i
  rw [← hidx, Equiv.symm_apply_apply]
  induction idx using Fin.addCases with
  | left i₁ => rw [stackRows_castAdd]; rfl
  | right i₂ => rw [stackRows_natAdd]; rfl

/-- **Latent-variable elimination.** Eliminating the latent trajectory `ℓ` from
`R(d/dt) w = M(d/dt) ℓ` yields an external kernel behavior `kernelBehavior R_ext` with
`r' ≤ r` rows. -/
theorem exists_kernelBehavior_eq_proj_latent {r k q : ℕ}
    (R : Matrix (Fin r) (Fin k) ℝ[X]) (M : Matrix (Fin r) (Fin q) ℝ[X]) :
    ∃ (r' : ℕ) (_ : r' ≤ r) (R_ext : Matrix (Fin r') (Fin k) ℝ[X]),
      ∀ w : SmoothTrajectory (Fin k → ℝ),
        (∃ ℓ : SmoothTrajectory (Fin q → ℝ), polyDiffOp R w = polyDiffOp M ℓ) ↔
          w ∈ kernelBehavior R_ext := by
  obtain ⟨r₀, hr₀r, _, U, M', hM'_li, hUM⟩ := exists_unimodular_row_reduction M
  let e := finCongr (Nat.add_sub_cancel' hr₀r)
  let UR := (U : Matrix (Fin r) (Fin r) ℝ[X]) * R
  let R₁ := Matrix.of fun (i : Fin r₀) (j : Fin k) ↦ UR (e (Fin.castAdd (r - r₀) i)) j
  let R_ext := Matrix.of fun (i : Fin (r - r₀)) (j : Fin k) ↦ UR (e (Fin.natAdd r₀ i)) j
  have hUR := stackRows_split_reindex hr₀r UR
  refine ⟨r - r₀, Nat.sub_le r r₀, R_ext, fun w ↦ ?_⟩
  have heq (ℓ : SmoothTrajectory (Fin q → ℝ)) : polyDiffOp R w = polyDiffOp M ℓ ↔
      polyDiffOp R₁ w = polyDiffOp M' ℓ ∧ polyDiffOp R_ext w = 0 := by
    have hU_iff : polyDiffOp R w = polyDiffOp M ℓ ↔
        polyDiffOp UR w = polyDiffOp ((U : Matrix (Fin r) (Fin r) ℝ[X]) * M) ℓ := by
      rw [polyDiffOp_mul, polyDiffOp_mul]
      exact ⟨fun h ↦ by rw [h], fun h ↦ (polyDiffOpEquiv U).injective h⟩
    rw [hU_iff, ← hUR, hUM, polyDiffOp_reindex_refl_eq_iff, polyDiffOp_stackRows_eq_append,
      polyDiffOp_stackRows_eq_append, append_eq_append_iff, polyDiffOp_zero]
  refine ⟨fun ⟨ℓ, hℓ⟩ ↦ (mem_kernelBehavior_iff R_ext w).mpr ((heq ℓ).mp hℓ).2, fun hw ↦ ?_⟩
  rw [mem_kernelBehavior_iff] at hw
  obtain ⟨ℓ, hℓ⟩ := surjective_polyDiffOp_of_linearIndependent M' hM'_li (polyDiffOp R₁ w)
  exact ⟨ℓ, (heq ℓ).mpr ⟨hℓ.symm, hw⟩⟩

/-- **Full-row-rank pair reduction.** Given `G : Matrix (Fin g) (Fin p) ℝ[X]` and
`H : Matrix (Fin g) (Fin m) ℝ[X]`, a unimodular left transformation reduces `G` to a full-row-rank
block `G'` above zero and splits `H` into `(H', H'')`, so `polyDiffOp G y = polyDiffOp H u` is
solvable for `y` if and only if `u ∈ kernelBehavior H''`. -/
theorem exists_fullRowRank_reduction_pair {g p m : ℕ}
    (G : Matrix (Fin g) (Fin p) ℝ[X]) (H : Matrix (Fin g) (Fin m) ℝ[X]) :
    ∃ (r : ℕ) (hrg : r ≤ g) (_ : r ≤ p) (U : GL (Fin g) ℝ[X])
      (G' : Matrix (Fin r) (Fin p) ℝ[X]) (H' : Matrix (Fin r) (Fin m) ℝ[X])
      (H'' : Matrix (Fin (g - r)) (Fin m) ℝ[X]),
      LinearIndependent ℝ[X] G'.row ∧
      (U : Matrix (Fin g) (Fin g) ℝ[X]) * G =
        (stackRows G' 0).reindex (finCongr (Nat.add_sub_cancel' hrg)) (Equiv.refl _) ∧
      (U : Matrix (Fin g) (Fin g) ℝ[X]) * H =
        (stackRows H' H'').reindex (finCongr (Nat.add_sub_cancel' hrg)) (Equiv.refl _) ∧
      ∀ u : SmoothTrajectory (Fin m → ℝ),
        (∃ y : SmoothTrajectory (Fin p → ℝ), polyDiffOp G y = polyDiffOp H u) ↔
          u ∈ kernelBehavior H'' := by
  obtain ⟨r, hrg, hrp, U, G', hG'_li, hUG⟩ := exists_unimodular_row_reduction G
  let e := finCongr (Nat.add_sub_cancel' hrg)
  let UH : Matrix (Fin g) (Fin m) ℝ[X] := (U : Matrix (Fin g) (Fin g) ℝ[X]) * H
  let H' : Matrix (Fin r) (Fin m) ℝ[X] :=
    Matrix.of fun i j ↦ UH (e (Fin.castAdd (g - r) i)) j
  let H'' : Matrix (Fin (g - r)) (Fin m) ℝ[X] :=
    Matrix.of fun i j ↦ UH (e (Fin.natAdd r i)) j
  have hUH : (stackRows H' H'').reindex e (Equiv.refl _) = UH :=
    stackRows_split_reindex hrg UH
  refine ⟨r, hrg, hrp, U, G', H', H'', hG'_li, hUG, hUH.symm, fun u ↦ ?_⟩
  have heq (y : SmoothTrajectory (Fin p → ℝ)) :
      polyDiffOp G y = polyDiffOp H u ↔ polyDiffOp G' y = polyDiffOp H' u ∧
        (0 : SmoothTrajectory (Fin (g - r) → ℝ)) = polyDiffOp H'' u := by
    have hU_iff : polyDiffOp G y = polyDiffOp H u ↔
        polyDiffOp ((U : Matrix (Fin g) (Fin g) ℝ[X]) * G) y = polyDiffOp UH u := by
      rw [polyDiffOp_mul, polyDiffOp_mul]
      exact ⟨fun h ↦ by rw [h], fun h ↦ (polyDiffOpEquiv U).injective h⟩
    rw [hU_iff, hUG, ← hUH, polyDiffOp_reindex_refl_eq_iff, polyDiffOp_stackRows_eq_append,
      polyDiffOp_stackRows_eq_append, append_eq_append_iff, polyDiffOp_zero]
  refine ⟨fun ⟨y, hy⟩ ↦ (mem_kernelBehavior_iff H'' u).mpr ((heq y).mp hy).2.symm, fun hu ↦ ?_⟩
  rw [mem_kernelBehavior_iff] at hu
  obtain ⟨y, hy⟩ := surjective_polyDiffOp_of_linearIndependent G' hG'_li (polyDiffOp H' u)
  exact ⟨y, (heq y).mpr ⟨hy, hu.symm⟩⟩

/-- The supremum (sum) of two kernel behaviors is again a kernel behavior. -/
theorem exists_kernelBehavior_eq_sup {r₁ r₂ m : ℕ}
    (A₁ : Matrix (Fin r₁) (Fin m) ℝ[X]) (A₂ : Matrix (Fin r₂) (Fin m) ℝ[X]) :
    ∃ (r_sup : ℕ) (A_sup : Matrix (Fin r_sup) (Fin m) ℝ[X]),
      kernelBehavior A_sup = kernelBehavior A₁ ⊔ kernelBehavior A₂ := by
  let R : Matrix (Fin (r₁ + r₂)) (Fin m) ℝ[X] := stackRows 0 A₂
  let M : Matrix (Fin (r₁ + r₂)) (Fin m) ℝ[X] := stackRows A₁ A₂
  obtain ⟨r_sup, _, A_sup, hA⟩ := exists_kernelBehavior_eq_proj_latent R M
  refine ⟨r_sup, A_sup, ?_⟩; ext u; rw [← hA u, Submodule.mem_sup]
  have hstack (u₁ : SmoothTrajectory (Fin m → ℝ)) :
      polyDiffOp R u = polyDiffOp M u₁ ↔
        polyDiffOp A₁ u₁ = 0 ∧ polyDiffOp A₂ (u - u₁) = 0 := by
    rw [polyDiffOp_stackRows_eq_append, polyDiffOp_stackRows_eq_append, append_eq_append_iff,
      polyDiffOp_zero, eq_comm (a := (0 : SmoothTrajectory (Fin r₁ → ℝ))), map_sub, sub_eq_zero]
  constructor
  · rintro ⟨u₁, hu₁⟩; obtain ⟨h1, h2⟩ := (hstack u₁).mp hu₁
    exact ⟨u₁, (mem_kernelBehavior_iff A₁ u₁).mpr h1, u - u₁,
      (mem_kernelBehavior_iff A₂ (u - u₁)).mpr h2, add_sub_cancel u₁ u⟩
  · rintro ⟨u₁, hu₁, u₂, hu₂, hadd⟩
    rw [eq_sub_of_add_eq' hadd, mem_kernelBehavior_iff] at hu₂
    exact ⟨u₁, (hstack u₁).mpr ⟨(mem_kernelBehavior_iff A₁ u₁).mp hu₁, hu₂⟩⟩

end Elimination

/-! ### State-space to input-output realization -/

section StateSpaceRealization

private lemma charmatrix_eq_X_smul_one_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.charmatrix A =
      (Polynomial.X : ℝ[X]) • (1 : Matrix (Fin n) (Fin n) ℝ[X]) - A.map Polynomial.C := by
  funext i j
  rw [Matrix.charmatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.map_apply, smul_eq_mul]
  by_cases hij : i = j <;> simp [hij]

private lemma isPolyInvertible_charmatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsPolyInvertible (Matrix.charmatrix A) := by
  rw [isPolyInvertible_iff_det_ne_zero]
  exact A.charpoly_monic.ne_zero

private lemma map_mul_ratFunc {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ[X])
    (B : Matrix (Fin b) (Fin c) ℝ[X]) (f : ℝ[X] →+* RatFunc ℝ) :
    (A * B).map f = A.map f * B.map f := by
  funext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_C_ratFunc {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    (M.map Polynomial.C).map (algebraMap ℝ[X] (RatFunc ℝ)) =
      M.map (algebraMap ℝ (RatFunc ℝ)) := by
  funext i j; simp [IsScalarTower.algebraMap_eq ℝ ℝ[X] (RatFunc ℝ)]

private lemma polyDiffOp_append_split {n p : ℕ}
    (U : Matrix (Fin (n + p)) (Fin (n + p)) ℝ[X])
    (z₁ : SmoothTrajectory (Fin n → ℝ)) (z₂ : SmoothTrajectory (Fin p → ℝ)) :
    let U₁₁ : Matrix (Fin n) (Fin n) ℝ[X] :=
      Matrix.of fun i j ↦ U (Fin.castAdd p i) (Fin.castAdd p j)
    let U₁₂ : Matrix (Fin n) (Fin p) ℝ[X] :=
      Matrix.of fun i j ↦ U (Fin.castAdd p i) (Fin.natAdd n j)
    let U₂₁ : Matrix (Fin p) (Fin n) ℝ[X] :=
      Matrix.of fun i j ↦ U (Fin.natAdd n i) (Fin.castAdd p j)
    let U₂₂ : Matrix (Fin p) (Fin p) ℝ[X] :=
      Matrix.of fun i j ↦ U (Fin.natAdd n i) (Fin.natAdd n j)
    polyDiffOp U (z₁.append z₂) =
      (polyDiffOp U₁₁ z₁ + polyDiffOp U₁₂ z₂).append
        (polyDiffOp U₂₁ z₁ + polyDiffOp U₂₂ z₂) := by
  intro U₁₁ U₁₂ U₂₁ U₂₂
  ext t i
  refine Fin.addCases (motive := fun idx ↦
    polyDiffOp U (z₁.append z₂) t idx = ((polyDiffOp U₁₁ z₁ + polyDiffOp U₁₂ z₂).append
      (polyDiffOp U₂₁ z₁ + polyDiffOp U₂₂ z₂)) t idx) (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · rw [append_apply, Fin.append_left, polyDiffOp_apply, Fin.sum_univ_add, _root_.add_apply,
      Pi.add_apply, polyDiffOp_apply, polyDiffOp_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · rw [coord_append_castAdd]; rfl
    · rw [coord_append_natAdd]; rfl
  · rw [append_apply, Fin.append_right, polyDiffOp_apply, Fin.sum_univ_add, _root_.add_apply,
      Pi.add_apply, polyDiffOp_apply, polyDiffOp_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · rw [coord_append_castAdd]; rfl
    · rw [coord_append_natAdd]; rfl

private lemma exists_unimodular_stateSpace_reduction {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    ∃ (hr1 : n ≤ n + p) (U : GL (Fin (n + p)) ℝ[X]) (G' : Matrix (Fin n) (Fin n) ℝ[X]),
      LinearIndependent ℝ[X] G'.row ∧
      (U : Matrix (Fin (n + p)) (Fin (n + p)) ℝ[X]) *
          stackRows (Matrix.charmatrix A) (-(C.map Polynomial.C)) =
        (stackRows G' (0 : Matrix (Fin (n + p - n)) (Fin n) ℝ[X])).reindex
          (finCongr (Nat.add_sub_cancel' hr1)) (Equiv.refl _) := by
  let E : Matrix (Fin n) (Fin n) ℝ[X] := Matrix.charmatrix A
  let M₁ : Matrix (Fin (n + p)) (Fin n) ℝ[X] := stackRows E (-(C.map Polynomial.C))
  obtain ⟨r, hr1, hr2, U, G', hG'_li, hUM⟩ := exists_unimodular_row_reduction M₁
  have hr_eq : r = n := by
    by_contra hne
    have hlt : r < n := lt_of_le_of_ne hr2 hne
    let f : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
    have hle_fin : Module.finrank (RatFunc ℝ) (LinearMap.range (G'.map f).mulVecLin) ≤ r :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun (RatFunc ℝ))
    have hsum := (G'.map f).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hsum
    have hpos : 0 < Module.finrank (RatFunc ℝ) (LinearMap.ker (G'.map f).mulVecLin) := by omega
    obtain ⟨⟨v, hv_ker⟩, hv_ne⟩ := @exists_ne _ (Module.finrank_pos_iff.mp hpos) 0
    have hv_G' : (G'.map f) *ᵥ v = 0 := hv_ker
    have hUM_map : ((U : Matrix (Fin (n + p)) (Fin (n + p)) ℝ[X]) * M₁).map f *ᵥ v = 0 := by
      rw [hUM]; funext i; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      obtain ⟨idx, hidx⟩ := (finCongr (Nat.add_sub_cancel' hr1)).surjective i
      induction idx using Fin.addCases with
      | left i₁ =>
        have hrow := congrFun hv_G' i₁; rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        rw [← hrow]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, ← hidx,
          Equiv.symm_apply_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq, stackRows_castAdd,
          Matrix.map_apply]
      | right i₂ =>
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, ← hidx,
          Equiv.symm_apply_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq, stackRows_natAdd,
          Matrix.zero_apply, map_zero, zero_mul]
    have hM₁_v : M₁.map f *ᵥ v = 0 := by
      have hmul : (U : Matrix (Fin (n + p)) (Fin (n + p)) ℝ[X]).map f *ᵥ (M₁.map f *ᵥ v) = 0 := by
        rwa [Matrix.mulVec_mulVec, ← map_mul_ratFunc _ M₁ f]
      have hUinv : (↑U⁻¹ : Matrix (Fin (n + p)) (Fin (n + p)) ℝ[X]).map f *
          (U : Matrix (Fin (n + p)) (Fin (n + p)) ℝ[X]).map f = 1 := by
        rw [← map_mul_ratFunc _ _ f, Units.inv_mul]; exact f.mapMatrix.map_one
      have hinv := congrArg ((↑U⁻¹ : Matrix (Fin (n + p)) (Fin (n + p)) ℝ[X]).map f).mulVec hmul
      rwa [Matrix.mulVec_mulVec, hUinv, Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    have hE_v : E.map f *ᵥ v = 0 := by
      funext i; have hi := congrFun hM₁_v (Fin.castAdd p i)
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi ⊢; rw [← hi]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [M₁, stackRows_castAdd]
    have hv_zero : v = 0 := by
      have h1 := congrArg (ratInv E).mulVec hE_v
      rwa [Matrix.mulVec_mulVec, ratInv_mul (isPolyInvertible_charmatrix A),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact hv_ne (Subtype.ext hv_zero)
  subst hr_eq; exact ⟨hr1, U, G', hG'_li, hUM⟩

private lemma stateSpace_eq_iff_polyDiffOp {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ)
    (u : SmoothTrajectory (Fin m → ℝ)) (y : SmoothTrajectory (Fin p → ℝ))
    (x : SmoothTrajectory (Fin n → ℝ)) :
    ((∀ t : ℝ, _root_.deriv x t = A *ᵥ x t + B *ᵥ u t) ∧
      (∀ t : ℝ, y t = C *ᵥ x t + D *ᵥ u t)) ↔
      polyDiffOp (stackRows (Matrix.charmatrix A) (-(C.map Polynomial.C))) x =
        (polyDiffOp (B.map Polynomial.C) u).append (polyDiffOp (D.map Polynomial.C) u - y) := by
  have h1 : (∀ t : ℝ, _root_.deriv x t = A *ᵥ x t + B *ᵥ u t) ↔
      polyDiffOp (Matrix.charmatrix A) x = polyDiffOp (B.map Polynomial.C) u := by
    refine ⟨fun hx ↦ ?_, fun hx t ↦ ?_⟩
    · ext t i
      have hsub : _root_.deriv x t - A *ᵥ x t = B *ᵥ u t := sub_eq_of_eq_add' (hx t)
      rw [← polyDiffOp_X_smul_one_sub A x t, ← charmatrix_eq_X_smul_one_sub A,
        ← polyDiffOp_map_C B u t] at hsub; exact congrFun hsub i
    · have hsub := congrArg (fun g : SmoothTrajectory (Fin n → ℝ) ↦ g t) hx
      rw [charmatrix_eq_X_smul_one_sub A, polyDiffOp_X_smul_one_sub A x t,
        polyDiffOp_map_C B u t] at hsub; exact eq_add_of_sub_eq' hsub
  have h2 : (∀ t : ℝ, y t = C *ᵥ x t + D *ᵥ u t) ↔
      polyDiffOp (-(C.map Polynomial.C)) x = polyDiffOp (D.map Polynomial.C) u - y := by
    have hneg (t : ℝ) : polyDiffOp (-(C.map Polynomial.C)) x t = -(C *ᵥ x t) := by
      rw [polyDiffOp_neg, _root_.neg_apply, polyDiffOp_map_C]
    refine ⟨fun hy ↦ ?_, fun hy t ↦ ?_⟩
    · ext t i; have hsub : -(C *ᵥ x t) = D *ᵥ u t - y t := by rw [hy t]; abel
      rw [← hneg t, ← polyDiffOp_map_C D u t] at hsub; exact congrFun hsub i
    · have hsub := congrArg (fun g : SmoothTrajectory (Fin p → ℝ) ↦ g t) hy
      rw [hneg t, _root_.sub_apply, polyDiffOp_map_C D u t] at hsub
      rw [neg_eq_iff_eq_neg.mp hsub]; abel
  rw [h1, h2, ← append_eq_append_iff, ← polyDiffOp_stackRows_eq_append]

private lemma polyDiffOp_stackRows_zero_reindex {n p : ℕ} (hr1 : n ≤ n + p)
    (G' : Matrix (Fin n) (Fin n) ℝ[X]) (x : SmoothTrajectory (Fin n → ℝ)) :
    polyDiffOp ((stackRows G' (0 : Matrix (Fin (n + p - n)) (Fin n) ℝ[X])).reindex
      (finCongr (Nat.add_sub_cancel' hr1)) (Equiv.refl _)) x =
      (polyDiffOp G' x).append (0 : SmoothTrajectory (Fin p → ℝ)) := by
  ext t i
  refine Fin.addCases (motive := fun idx ↦
    polyDiffOp ((stackRows G' 0).reindex (finCongr (Nat.add_sub_cancel' hr1))
      (Equiv.refl _)) x t idx = ((polyDiffOp G' x).append 0) t idx) (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
  · rw [append_apply, Fin.append_left, polyDiffOp_apply, polyDiffOp_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : (finCongr (Nat.add_sub_cancel' hr1)).symm (Fin.castAdd p i₁) =
        Fin.castAdd (n + p - n) i₁ := by ext; simp
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq,
      hs, stackRows_castAdd]
  · rw [append_apply, Fin.append_right, polyDiffOp_apply, _root_.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hs : (finCongr (Nat.add_sub_cancel' hr1)).symm (Fin.natAdd n i₂) =
        Fin.natAdd n ⟨i₂, by omega⟩ := by ext; simp
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq,
      hs, stackRows_natAdd, Matrix.zero_apply, evalPoly_zero, _root_.zero_apply]

/-- **State-space to input-output realization.** Every continuous-time linear state-space system
`x' = A x + B u`, `y = C x + D u` admits an input-output representation `P(d/dt) y = Q(d/dt) u`
with `P` polynomial-invertible and `P⁻¹ Q` a proper rational matrix. -/
theorem exists_ioForm_of_stateSpace {n m p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (D : Matrix (Fin p) (Fin m) ℝ) :
    ∃ (P : Matrix (Fin p) (Fin p) ℝ[X]) (Q : Matrix (Fin p) (Fin m) ℝ[X]),
      IsPolyInvertible P ∧
      IsProperRatFunc (ratInv P * Q.map (algebraMap ℝ[X] (RatFunc ℝ))) ∧
      ∀ (u : SmoothTrajectory (Fin m → ℝ)) (y : SmoothTrajectory (Fin p → ℝ)),
        (∃ x : SmoothTrajectory (Fin n → ℝ),
          (∀ t : ℝ, _root_.deriv x t = A *ᵥ x t + B *ᵥ u t) ∧
          (∀ t : ℝ, y t = C *ᵥ x t + D *ᵥ u t)) ↔
        polyDiffOp P y = polyDiffOp Q u := by
  let E : Matrix (Fin n) (Fin n) ℝ[X] := Matrix.charmatrix A
  let C_poly : Matrix (Fin p) (Fin n) ℝ[X] := C.map Polynomial.C
  let M₁ : Matrix (Fin (n + p)) (Fin n) ℝ[X] := stackRows E (-C_poly)
  obtain ⟨hr1, U, G', hG'_li, hUM⟩ := exists_unimodular_stateSpace_reduction A C
  let f : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  have hE_inv : IsPolyInvertible E := isPolyInvertible_charmatrix A
  let U_sum : Matrix (Fin n ⊕ Fin p) (Fin n ⊕ Fin p) ℝ[X] :=
    (U : Matrix (Fin (n + p)) (Fin (n + p)) ℝ[X]).submatrix finSumFinEquiv finSumFinEquiv
  let U₁₁ := U_sum.toBlocks₁₁; let U₁₂ := U_sum.toBlocks₁₂
  let U₂₁ := U_sum.toBlocks₂₁; let U₂₂ := U_sum.toBlocks₂₂
  have hUM_sum : U_sum * Matrix.fromRows E (-C_poly) =
      Matrix.fromRows G' (0 : Matrix (Fin p) (Fin n) ℝ[X]) := by
    funext i j
    have hmul : (U_sum * Matrix.fromRows E (-C_poly)) i j =
        ((U : Matrix (Fin (n + p)) (Fin (n + p)) ℝ[X]) * M₁) (finSumFinEquiv i) j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Fintype.sum_equiv finSumFinEquiv _ _ fun k ↦ ?_
      rcases k with k₁ | k₂ <;> simp [U_sum, M₁, stackRows_castAdd, stackRows_natAdd]
    rw [hmul, hUM, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.coe_refl, id_eq]
    rcases i with i₁ | i₂
    · have hs : (finCongr (Nat.add_sub_cancel' hr1)).symm (finSumFinEquiv (Sum.inl i₁)) =
          Fin.castAdd (n + p - n) i₁ := by ext; simp
      rw [hs, stackRows_castAdd, Matrix.fromRows_apply_inl]
    · have hs : (finCongr (Nat.add_sub_cancel' hr1)).symm (finSumFinEquiv (Sum.inr i₂)) =
          Fin.natAdd n ⟨i₂, by omega⟩ := by ext; simp
      rw [hs, stackRows_natAdd, Matrix.zero_apply, Matrix.fromRows_apply_inr,
        Matrix.zero_apply]
  have hU_from : U_sum = Matrix.fromBlocks U₁₁ U₁₂ U₂₁ U₂₂ :=
    (Matrix.fromBlocks_toBlocks U_sum).symm
  have hrows : Matrix.fromRows (U₁₁ * E + U₁₂ * (-C_poly)) (U₂₁ * E + U₂₂ * (-C_poly)) =
      Matrix.fromRows G' (0 : Matrix (Fin p) (Fin n) ℝ[X]) := by
    rw [← Matrix.fromBlocks_mul_fromRows, ← hU_from]; exact hUM_sum
  have htop : U₁₁ * E + U₁₂ * (-C_poly) = G' := by simpa using congrArg Matrix.toRows₁ hrows
  have hbot : U₂₁ * E + U₂₂ * (-C_poly) = 0 := by simpa using congrArg Matrix.toRows₂ hrows
  have hblk_mul : U_sum * Matrix.fromBlocks E 0 (-C_poly) 1 = Matrix.fromBlocks G' U₁₂ 0 U₂₂ := by
    rw [hU_from]; simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, zero_add, Matrix.mul_one,
      htop, hbot]
  have hU₂₁_eq : U₂₁ * E = U₂₂ * C_poly := by
    have h := hbot; rwa [Matrix.mul_neg, add_neg_eq_zero] at h
  have hdet_U₂₂ : U₂₂.det ≠ 0 := by
    have hdet := congrArg Matrix.det hblk_mul
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
      Matrix.det_fromBlocks_zero₂₁] at hdet
    have hU_ne : U_sum.det ≠ 0 := by
      rw [show U_sum.det = (U : Matrix (Fin (n + p)) (Fin (n + p)) ℝ[X]).det from
        Matrix.det_reindex_self finSumFinEquiv.symm _]
      exact (Matrix.isUnits_det_units U).ne_zero
    exact right_ne_zero_of_mul (hdet ▸ mul_ne_zero hU_ne A.charpoly_monic.ne_zero)
  let P : Matrix (Fin p) (Fin p) ℝ[X] := U₂₂
  let Q : Matrix (Fin p) (Fin m) ℝ[X] := U₂₁ * B.map Polynomial.C + U₂₂ * D.map Polynomial.C
  have hP_inv : IsPolyInvertible P := isPolyInvertible_iff_det_ne_zero.mpr hdet_U₂₂
  refine ⟨P, Q, hP_inv, ?_, ?_⟩
  · have hU₂₁_map : U₂₁.map f * E.map f = P.map f * C.map (algebraMap ℝ (RatFunc ℝ)) := by
      rw [← map_C_ratFunc C, ← map_mul_ratFunc U₂₁ E f, hU₂₁_eq, map_mul_ratFunc P C_poly f]
    have hU₂₁_inv : ratInv P * U₂₁.map f =
        C.map (algebraMap ℝ (RatFunc ℝ)) * ratInv E := by
      have h1 := congrArg (· * ratInv E) hU₂₁_map
      rw [Matrix.mul_assoc, mul_ratInv hE_inv, Matrix.mul_one] at h1
      have h2 := congrArg (ratInv P * ·) h1
      rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, ratInv_mul hP_inv, Matrix.one_mul] at h2
    have hQ_map : Q.map f = U₂₁.map f * B.map (algebraMap ℝ (RatFunc ℝ)) +
        P.map f * D.map (algebraMap ℝ (RatFunc ℝ)) := by
      have hadd : Q.map f = (U₂₁ * B.map Polynomial.C).map f +
          (U₂₂ * D.map Polynomial.C).map f := by
        funext i j; simp only [Q, Matrix.map_apply, Matrix.add_apply, map_add]
      rw [hadd, map_mul_ratFunc _ _ f, map_mul_ratFunc _ _ f, map_C_ratFunc B, map_C_ratFunc D]
    rw [hQ_map, Matrix.mul_add, ← Matrix.mul_assoc, hU₂₁_inv, ← Matrix.mul_assoc,
      ratInv_mul hP_inv, Matrix.one_mul, ratInv_def]
    dsimp only [E]; exact isProperRatFunc_c_mul_charmatrix_inv_mul_b_add_d A B C D
  · intro u y
    let z₁ := polyDiffOp (B.map Polynomial.C) u; let z₂ := polyDiffOp (D.map Polynomial.C) u - y
    let rhs := z₁.append z₂
    have heq_x (x : SmoothTrajectory (Fin n → ℝ)) : polyDiffOp M₁ x = rhs ↔
        polyDiffOp G' x = polyDiffOp U₁₁ z₁ + polyDiffOp U₁₂ z₂ ∧
          (0 : SmoothTrajectory (Fin p → ℝ)) = polyDiffOp U₂₁ z₁ + polyDiffOp U₂₂ z₂ := by
      have hU_iff : polyDiffOp M₁ x = rhs ↔
          polyDiffOp ((U : Matrix (Fin (n + p)) (Fin (n + p)) ℝ[X]) * M₁) x =
            polyDiffOp (U : Matrix (Fin (n + p)) (Fin (n + p)) ℝ[X]) rhs := by
        rw [polyDiffOp_mul]; exact ⟨fun h ↦ by rw [h], fun h ↦ (polyDiffOpEquiv U).injective h⟩
      rw [hU_iff, hUM, polyDiffOp_stackRows_zero_reindex hr1 G' x,
        polyDiffOp_append_split U z₁ z₂, append_eq_append_iff]; rfl
    have hbot_iff : (0 : SmoothTrajectory (Fin p → ℝ)) = polyDiffOp U₂₁ z₁ + polyDiffOp U₂₂ z₂ ↔
        polyDiffOp P y = polyDiffOp Q u := by
      have hcalc : polyDiffOp U₂₁ z₁ + polyDiffOp U₂₂ z₂ = polyDiffOp Q u - polyDiffOp P y := by
        dsimp [z₁, z₂, P, Q]; rw [map_sub, ← polyDiffOp_mul, ← polyDiffOp_mul, polyDiffOp_add,
          add_sub_assoc]
      rw [hcalc, eq_comm, sub_eq_zero, eq_comm]
    refine ⟨fun ⟨x, hx⟩ ↦ hbot_iff.mp ((heq_x x).mp
      ((stateSpace_eq_iff_polyDiffOp A B C D u y x).mp hx)).2, fun hPQ ↦ ?_⟩
    obtain ⟨x, hx⟩ := surjective_polyDiffOp_of_linearIndependent G' hG'_li
      (polyDiffOp U₁₁ z₁ + polyDiffOp U₁₂ z₂)
    exact ⟨x, (stateSpace_eq_iff_polyDiffOp A B C D u y x).mpr
      ((heq_x x).mpr ⟨hx, hbot_iff.mpr hPQ⟩)⟩

end StateSpaceRealization

/-! ### Concrete witnesses over `ℝ` -/

section Witnesses

/-- Positive behavioral inclusion witness over `ℝ`: for `R₁ = ![![X, -1]]` and
`R₂ = ![![X ^ 2, -X]]`, `kernelBehavior R₁ ≤ kernelBehavior R₂`. -/
theorem kernelBehavior_le_witness_real :
    let R₁ : Matrix (Fin 1) (Fin 2) ℝ[X] := Matrix.of ![![Polynomial.X, -1]]
    let R₂ : Matrix (Fin 1) (Fin 2) ℝ[X] := Matrix.of ![![Polynomial.X ^ 2, -Polynomial.X]]
    kernelBehavior R₁ ≤ kernelBehavior R₂ := by
  intro R₁ R₂
  rw [kernelBehavior_le_iff_exists_mul_eq]
  refine ⟨Matrix.of ![![Polynomial.X]], ?_⟩
  funext i j; fin_cases i; fin_cases j <;> simp [R₁, R₂, Matrix.mul_apply, pow_two]

/-- Negative behavioral inclusion witness over `ℝ`: `kernelBehavior ![![X, -1]]` is not
contained in `kernelBehavior ![![1, 0]]`. -/
theorem not_kernelBehavior_le_witness_real :
    let R₁ : Matrix (Fin 1) (Fin 2) ℝ[X] := Matrix.of ![![Polynomial.X, -1]]
    let R₃ : Matrix (Fin 1) (Fin 2) ℝ[X] := Matrix.of ![![1, 0]]
    ¬ (kernelBehavior R₁ ≤ kernelBehavior R₃) := by
  intro R₁ R₃ hle
  let w : SmoothTrajectory (Fin 2 → ℝ) := ofFn ![expTraj 0, 0]
  have h0 : w.coord 0 = expTraj 0 := by ext s; simp [w]
  have h1 : w.coord 1 = 0 := by ext s; simp [w]
  have hw₁ : w ∈ kernelBehavior R₁ := by
    rw [mem_kernelBehavior_iff]; ext t i; fin_cases i; dsimp
    rw [polyDiffOp_apply, Fin.sum_univ_two, h0, h1, show R₁ 0 0 = Polynomial.X from rfl,
      show R₁ 0 1 = -1 from rfl, map_zero, _root_.zero_apply, add_zero, evalPoly_expTraj]
    simp
  have hw₃ := (mem_kernelBehavior_iff R₃ w).mp (hle hw₁)
  have hval := congrFun (congrArg (fun f : SmoothTrajectory (Fin 1 → ℝ) ↦ f 0) hw₃) 0
  rw [polyDiffOp_apply, Fin.sum_univ_two, h0, h1] at hval
  simp [R₃] at hval

/-- Latent-variable elimination witness over `ℝ`: `[X, -1; 0, X + 1/4] u = [0; 1] ℓ` eliminates
the latent trajectory `ℓ` to the external behavior `[X, -1] u = 0`. -/
theorem latent_elimination_witness_real :
    let R : Matrix (Fin 2) (Fin 2) ℝ[X] :=
      Matrix.of ![![Polynomial.X, -1], ![0, Polynomial.X + Polynomial.C (1 / 4)]]
    let M : Matrix (Fin 2) (Fin 1) ℝ[X] := Matrix.of ![![0], ![1]]
    let R_ext : Matrix (Fin 1) (Fin 2) ℝ[X] := Matrix.of ![![Polynomial.X, -1]]
    ∀ u : SmoothTrajectory (Fin 2 → ℝ),
      (∃ ℓ : SmoothTrajectory (Fin 1 → ℝ), polyDiffOp R u = polyDiffOp M ℓ) ↔
        u ∈ kernelBehavior R_ext := by
  intro R M R_ext u
  constructor
  · rintro ⟨ℓ, hℓ⟩; rw [mem_kernelBehavior_iff]; ext t i; fin_cases i
    have hrow := congrFun (congrArg (fun f : SmoothTrajectory (Fin 2 → ℝ) ↦ f t) hℓ) 0
    rw [polyDiffOp_apply, polyDiffOp_apply, Fin.sum_univ_two, Fin.sum_univ_one] at hrow
    rw [polyDiffOp_apply, Fin.sum_univ_two]; simpa [R, M, R_ext] using hrow
  · intro hu; rw [mem_kernelBehavior_iff] at hu
    let ℓ : SmoothTrajectory (Fin 1 → ℝ) :=
      ofFn ![evalPoly (Polynomial.X + Polynomial.C (1 / 4)) (u.coord 1)]
    refine ⟨ℓ, ?_⟩; ext t i; fin_cases i
    · have hrow := congrFun (congrArg (fun f : SmoothTrajectory (Fin 1 → ℝ) ↦ f t) hu) 0
      rw [polyDiffOp_apply, Fin.sum_univ_two] at hrow
      rw [polyDiffOp_apply, polyDiffOp_apply, Fin.sum_univ_two, Fin.sum_univ_one]
      simpa [R, M, R_ext] using hrow
    · have hℓ0 : ℓ.coord 0 = evalPoly (Polynomial.X + Polynomial.C (1 / 4)) (u.coord 1) := by
        ext s; simp [ℓ]
      rw [polyDiffOp_apply, polyDiffOp_apply, Fin.sum_univ_two, Fin.sum_univ_one, hℓ0]
      simp [R, M]

private lemma coord_deriv_apply {k : ℕ} (x : SmoothTrajectory (Fin k → ℝ)) (j : Fin k) (t : ℝ) :
    _root_.deriv x t j = derivLM (x.coord j) t := by
  rw [← derivLM_apply x t, ← coord_apply (derivLM x) j t, coord_derivLM]

/-- State-space to input-output witness over `ℝ`: the double integrator `x₁' = x₂`, `x₂' = u`,
`y = x₁` realizes as `P(d/dt) y = Q(d/dt) u` with `P = ![![X ^ 2]]` and `Q = ![![1]]`,
polynomial-invertible `P`, and proper rational transfer matrix `P⁻¹ Q`. -/
theorem ioForm_doubleIntegrator_witness_real :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let P : Matrix (Fin 1) (Fin 1) ℝ[X] := Matrix.of ![![Polynomial.X ^ 2]]
    let Q : Matrix (Fin 1) (Fin 1) ℝ[X] := 1
    IsPolyInvertible P ∧
      IsProperRatFunc (ratInv P * Q.map (algebraMap ℝ[X] (RatFunc ℝ))) ∧
      ∀ (u y : SmoothTrajectory (Fin 1 → ℝ)),
        (∃ x : SmoothTrajectory (Fin 2 → ℝ),
          (∀ t : ℝ, _root_.deriv x t = A *ᵥ x t + B *ᵥ u t) ∧
          (∀ t : ℝ, y t = C *ᵥ x t + D *ᵥ u t)) ↔
        polyDiffOp P y = polyDiffOp Q u := by
  intro A B C D P Q
  have hP_ne : P.det ≠ 0 := by rw [Matrix.det_unique]; exact pow_ne_zero 2 Polynomial.X_ne_zero
  have hP_inv : IsPolyInvertible P := isPolyInvertible_iff_det_ne_zero.mpr hP_ne
  have hP00 : P 0 0 = Polynomial.X * Polynomial.X := by simp [P, pow_two]
  have hQ00 : Q 0 0 = 1 := rfl
  refine ⟨hP_inv, ?_, fun u y ↦ ?_⟩
  · rw [isProperRatFunc_iff]; intro i j; fin_cases i; fin_cases j; dsimp
    have hinv00 : ratInv P 0 0 = 1 / algebraMap ℝ[X] (RatFunc ℝ) (Polynomial.X ^ 2) := by
      have hmul := congrFun (congrFun (mul_ratInv hP_inv) 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.one_apply_eq] at hmul
      exact eq_one_div_of_mul_eq_one_right hmul
    have hQ1 : Q.map (algebraMap ℝ[X] (RatFunc ℝ)) = 1 :=
      (algebraMap ℝ[X] (RatFunc ℝ)).mapMatrix.map_one
    rw [hQ1, Matrix.mul_one, hinv00, ← map_one (algebraMap ℝ[X] (RatFunc ℝ))]
    exact PaperLib.RatFunc.isProper_div_of_natDegree_le (pow_ne_zero 2 Polynomial.X_ne_zero)
      (by simp)
  · constructor
    · rintro ⟨x, hx, hy⟩
      have hx0 : derivLM (x.coord 0) = x.coord 1 := by
        ext t; have ht := congrFun (hx t) 0; rw [coord_deriv_apply x 0 t] at ht
        simpa [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using ht
      have hx1 : derivLM (x.coord 1) = u.coord 0 := by
        ext t; have ht := congrFun (hx t) 1; rw [coord_deriv_apply x 1 t] at ht
        simpa [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using ht
      have hy0 : y.coord 0 = x.coord 0 := by
        ext t; simpa [C, D, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hy t) 0
      ext t i; fin_cases i; dsimp
      rw [polyDiffOp_apply, polyDiffOp_apply, Fin.sum_univ_one, Fin.sum_univ_one,
        hP00, hQ00, evalPoly_mul, evalPoly_X, evalPoly_X, evalPoly_one, hy0, hx0, hx1]
    · intro hPQ
      let x : SmoothTrajectory (Fin 2 → ℝ) := ofFn ![y.coord 0, derivLM (y.coord 0)]
      have hx0 : x.coord 0 = y.coord 0 := by ext s; simp [x]
      have hx1 : x.coord 1 = derivLM (y.coord 0) := by ext s; simp [x]
      refine ⟨x, fun t ↦ ?_, fun t ↦ ?_⟩
      · ext i; fin_cases i <;> dsimp
        · rw [coord_deriv_apply x 0 t, hx0, ← hx1]
          simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        · have h0 := congrFun (congrArg (fun f : SmoothTrajectory (Fin 1 → ℝ) ↦ f t) hPQ) 0
          rw [polyDiffOp_apply, polyDiffOp_apply, Fin.sum_univ_one, Fin.sum_univ_one,
            hP00, hQ00, evalPoly_mul, evalPoly_X, evalPoly_X, evalPoly_one] at h0
          rw [coord_deriv_apply x 1 t, hx1, h0]
          simp [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · ext i; fin_cases i; simp [C, D, dotProduct, Fin.sum_univ_two, x]

end Witnesses

end PaperLib.ContinuousBehavioral
