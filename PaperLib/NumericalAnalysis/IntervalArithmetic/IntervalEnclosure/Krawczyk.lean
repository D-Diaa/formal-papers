module

public import PaperLib.NumericalAnalysis.IntervalArithmetic.IntervalEnclosure.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Interval Enclosures and the Krawczyk Existence and Uniqueness Theorem

This module builds certified root-finding theory on top of
`PaperLib.NumericalAnalysis.IntervalArithmetic.IntervalEnclosure.Basic`:

1. **Map and Jacobian interval enclosures**: `IsIntervalEnclosure`, `jacobianMatrix`,
   `IsJacobianEnclosureOn`, and `IsJacobianEnclosure`.
2. **The Krawczyk operator (`krawczyk`)**:
   `K_{x₀, Y}(I) = [x₀] - Y ⬝ BoxF([x₀]) + (1 - Y * BoxJ(I)) * (I - [x₀])`,
   with coordinatewise evaluation (`krawczyk_coord`), containment characterization
   (`krawczyk_subset_iff`), and enclosure soundness (`mem_krawczyk`).
3. **Krawczyk existence and uniqueness theorems**:
   - `exists_root_of_krawczyk_subset_of_mem` / `exists_root_of_krawczyk_subset`: existence of a
     root `xStar ∈ I.toSet` when `krawczyk BoxF BoxJ x₀ Y I ⊆ I` and `Y.det ≠ 0`, proved via
     coordinatewise mean value theorem, `IntervalMatrix.rowMix`, and Brouwer's fixed-point theorem
     (`TauCeti.brouwerFixedPoint_compactConvex_continuousOn`).
   - `subsingleton_root_of_idSubLeftMul_eig` and
     `subsingleton_root_of_idSubLeftMul_infNorm_lt_one`: root uniqueness in `I.toSet` when no
     matrix in `1 - Y * BoxJ(I)` has `1` as an eigenvalue, and in particular when
     `(IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm < 1`.
   - `existsUnique_root_of_krawczyk`: combined existence and uniqueness (`∃! xStar, ...`).
4. **EuclideanSpace bridge**: `euclideanToFun`, `euclideanJacobianMatrix`,
   `exists_root_of_krawczyk_euclidean`, `subsingleton_root_of_krawczyk_euclidean`, and
   `existsUnique_root_of_krawczyk_euclidean`, lifting Krawczyk certification directly to maps on
   `EuclideanSpace ℝ (Fin n)`.

## Main definitions

- `PaperLib.IntervalEnclosure.IsIntervalEnclosure`, `PaperLib.IntervalEnclosure.jacobianMatrix`,
  `PaperLib.IntervalEnclosure.IsJacobianEnclosureOn`,
  `PaperLib.IntervalEnclosure.IsJacobianEnclosure`.
- `PaperLib.IntervalEnclosure.krawczyk`, `PaperLib.IntervalEnclosure.euclideanToFun`,
  `PaperLib.IntervalEnclosure.euclideanJacobianMatrix`.

## Main results

- `PaperLib.IntervalEnclosure.krawczyk_coord`, `PaperLib.IntervalEnclosure.krawczyk_subset_iff`,
  `PaperLib.IntervalEnclosure.mem_krawczyk`.
- `PaperLib.IntervalEnclosure.exists_root_of_krawczyk_subset_of_mem`,
  `PaperLib.IntervalEnclosure.exists_root_of_krawczyk_subset`,
  `PaperLib.IntervalEnclosure.mem_krawczyk_of_root_of_mem`,
  `PaperLib.IntervalEnclosure.mem_krawczyk_of_root`,
  `PaperLib.IntervalEnclosure.exists_root_mem_krawczyk_of_subset_of_mem`,
  `PaperLib.IntervalEnclosure.exists_root_mem_krawczyk_of_subset`,
  `PaperLib.IntervalEnclosure.subsingleton_root_of_idSubLeftMul_eig`,
  `PaperLib.IntervalEnclosure.subsingleton_root_of_idSubLeftMul_infNorm_lt_one`,
  `PaperLib.IntervalEnclosure.existsUnique_root_of_krawczyk_of_mem`,
  `PaperLib.IntervalEnclosure.existsUnique_root_of_krawczyk`.
- `PaperLib.IntervalEnclosure.exists_root_of_krawczyk_euclidean`,
  `PaperLib.IntervalEnclosure.mem_krawczyk_euclidean_of_root`,
  `PaperLib.IntervalEnclosure.exists_root_mem_krawczyk_euclidean_of_subset`,
  `PaperLib.IntervalEnclosure.subsingleton_root_of_krawczyk_euclidean`,
  `PaperLib.IntervalEnclosure.existsUnique_root_of_krawczyk_euclidean`.

## References

- R. Krawczyk, *Newton-Algorithmen zur Bestimmung von Nullstellen mit Fehlerschranken*,
  Computing 4 (1969), 187–201 (DOI: `10.1007/bf02234767`).
- R. E. Moore, *A Test for Existence of Solutions to Nonlinear Systems*, SIAM J. Numer. Anal. 14
  (1977), 611–615 (DOI: `10.1137/0714040`).
- A. Neumaier, *Interval Methods for Systems of Equations*, Cambridge University Press, 1990
  (DOI: `10.1017/cbo9780511526473`).
- W. Tucker, *Validated Numerics: A Short Introduction to Rigorous Computations*, Princeton
  University Press, 2011 (DOI: `10.1515/9781400838974`).
-/

public section

noncomputable section

open scoped Matrix

namespace PaperLib.IntervalEnclosure

/-! ### Map and Jacobian enclosures -/

/-- Predicate asserting that `BoxF` is an interval enclosure of `F : (Fin n → ℝ) → (Fin n → ℝ)`:
for every interval box `I` and every `x` enclosed by `I`, `F x` is enclosed by `BoxF I`. -/
def IsIntervalEnclosure {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (BoxF : IntervalBox n → IntervalBox n) : Prop :=
  ∀ (I : IntervalBox n) (x : Fin n → ℝ), I.mem x → (BoxF I).mem (F x)

/-- Definitional characterization of `IsIntervalEnclosure`. -/
theorem isIntervalEnclosure_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (BoxF : IntervalBox n → IntervalBox n) :
    IsIntervalEnclosure F BoxF ↔
      ∀ (I : IntervalBox n) (x : Fin n → ℝ), I.mem x → (BoxF I).mem (F x) := by rfl

/-- Characterization of `IsIntervalEnclosure`. -/
theorem isIntervalEnclosure_iff {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (BoxF : IntervalBox n → IntervalBox n) :
    IsIntervalEnclosure F BoxF ↔
      ∀ (I : IntervalBox n) (x : Fin n → ℝ), I.mem x → (BoxF I).mem (F x) := by rfl

/-- An interval enclosure `BoxF` of `F` encloses `F x` whenever `I` encloses `x`. -/
theorem IsIntervalEnclosure.mem {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {BoxF : IntervalBox n → IntervalBox n} (hF : IsIntervalEnclosure F BoxF)
    {I : IntervalBox n} {x : Fin n → ℝ} (hx : I.mem x) : (BoxF I).mem (F x) :=
  hF I x hx

/-- An interval enclosure `BoxF` of `F` encloses `F x` in `BoxF (IntervalBox.point x)`. -/
theorem IsIntervalEnclosure.mem_point {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {BoxF : IntervalBox n → IntervalBox n} (hF : IsIntervalEnclosure F BoxF)
    (x : Fin n → ℝ) : (BoxF (IntervalBox.point x)).mem (F x) :=
  hF (IntervalBox.point x) x ((IntervalBox.mem_point x x).mpr rfl)

/-- The Jacobian matrix of `F : (Fin n → ℝ) → (Fin n → ℝ)` at `x`, represented with respect to
the standard basis `Pi.basisFun ℝ (Fin n)`. -/
def jacobianMatrix {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
    (fderiv ℝ F x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))

/-- Definitional expansion of `jacobianMatrix`. -/
theorem jacobianMatrix_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    jacobianMatrix F x =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
        (fderiv ℝ F x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by rfl

@[simp, grind =] theorem jacobianMatrix_mulVec {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (x v : Fin n → ℝ) : jacobianMatrix F x *ᵥ v = fderiv ℝ F x v := by
  ext i
  simp [jacobianMatrix_def]

@[simp, grind =] theorem jacobianMatrix_apply {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (i j : Fin n) :
    jacobianMatrix F x i j = fderiv ℝ F x (Pi.single j 1) i := by
  rw [jacobianMatrix_def, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  rfl

/-- Predicate asserting that an interval matrix `M` encloses `jacobianMatrix F x` for every
`x` enclosed by `I`. -/
def IsJacobianEnclosureOn {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (M : IntervalMatrix n n) (I : IntervalBox n) : Prop :=
  ∀ x : Fin n → ℝ, I.mem x → M.mem (jacobianMatrix F x)

/-- Definitional characterization of `IsJacobianEnclosureOn`. -/
theorem isJacobianEnclosureOn_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (M : IntervalMatrix n n) (I : IntervalBox n) :
    IsJacobianEnclosureOn F M I ↔
      ∀ x : Fin n → ℝ, I.mem x → M.mem (jacobianMatrix F x) := by rfl

/-- Characterization of `IsJacobianEnclosureOn`. -/
theorem isJacobianEnclosureOn_iff {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (M : IntervalMatrix n n) (I : IntervalBox n) :
    IsJacobianEnclosureOn F M I ↔
      ∀ x : Fin n → ℝ, I.mem x → M.mem (jacobianMatrix F x) := by rfl

/-- If `M` encloses `jacobianMatrix F` on `I`, then `M` encloses `jacobianMatrix F x` whenever
`I` encloses `x`. -/
theorem IsJacobianEnclosureOn.mem {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {M : IntervalMatrix n n} {I : IntervalBox n} (hJ : IsJacobianEnclosureOn F M I)
    {x : Fin n → ℝ} (hx : I.mem x) : M.mem (jacobianMatrix F x) :=
  hJ x hx

/-- Predicate asserting that `BoxJ` encloses `jacobianMatrix F` on every interval box `I`. -/
def IsJacobianEnclosure {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (BoxJ : IntervalBox n → IntervalMatrix n n) : Prop :=
  ∀ I : IntervalBox n, IsJacobianEnclosureOn F (BoxJ I) I

/-- Definitional characterization of `IsJacobianEnclosure`. -/
theorem isJacobianEnclosure_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (BoxJ : IntervalBox n → IntervalMatrix n n) :
    IsJacobianEnclosure F BoxJ ↔ ∀ I : IntervalBox n, IsJacobianEnclosureOn F (BoxJ I) I := by
  rfl

/-- Characterization of `IsJacobianEnclosure`. -/
theorem isJacobianEnclosure_iff {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (BoxJ : IntervalBox n → IntervalMatrix n n) :
    IsJacobianEnclosure F BoxJ ↔
      ∀ (I : IntervalBox n) (x : Fin n → ℝ), I.mem x → (BoxJ I).mem (jacobianMatrix F x) := by
  rfl

/-- Restricting a global Jacobian enclosure `BoxJ` to a box `I`. -/
theorem IsJacobianEnclosure.on {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {BoxJ : IntervalBox n → IntervalMatrix n n} (hJ : IsJacobianEnclosure F BoxJ)
    (I : IntervalBox n) : IsJacobianEnclosureOn F (BoxJ I) I :=
  hJ I

/-- A global Jacobian enclosure `BoxJ` encloses `jacobianMatrix F x` whenever `I` encloses `x`. -/
theorem IsJacobianEnclosure.mem {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {BoxJ : IntervalBox n → IntervalMatrix n n} (hJ : IsJacobianEnclosure F BoxJ)
    {I : IntervalBox n} {x : Fin n → ℝ} (hx : I.mem x) :
    (BoxJ I).mem (jacobianMatrix F x) :=
  hJ I x hx

/-! ### The Krawczyk operator -/

/-- The Krawczyk interval operator centered at `x₀` with preconditioner `Y`:
`[x₀] - Y ⬝ BoxF([x₀]) + (1 - Y * BoxJ(I)) * (I - [x₀])`. -/
def krawczyk {n : ℕ} (BoxF : IntervalBox n → IntervalBox n)
    (BoxJ : IntervalBox n → IntervalMatrix n n) (x₀ : Fin n → ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) (I : IntervalBox n) : IntervalBox n :=
  IntervalBox.point x₀ - IntervalBox.matMulBox Y (BoxF (IntervalBox.point x₀)) +
    (IntervalMatrix.idSubLeftMul Y (BoxJ I)).mulVecBox (I - IntervalBox.point x₀)

/-- Definitional expansion of `krawczyk`. -/
theorem krawczyk_def {n : ℕ} (BoxF : IntervalBox n → IntervalBox n)
    (BoxJ : IntervalBox n → IntervalMatrix n n) (x₀ : Fin n → ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) (I : IntervalBox n) :
    krawczyk BoxF BoxJ x₀ Y I =
      IntervalBox.point x₀ - IntervalBox.matMulBox Y (BoxF (IntervalBox.point x₀)) +
        (IntervalMatrix.idSubLeftMul Y (BoxJ I)).mulVecBox (I - IntervalBox.point x₀) := by rfl

@[simp, grind =] theorem krawczyk_coord {n : ℕ} (BoxF : IntervalBox n → IntervalBox n)
    (BoxJ : IntervalBox n → IntervalMatrix n n) (x₀ : Fin n → ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) (I : IntervalBox n) (i : Fin n) :
    (krawczyk BoxF BoxJ x₀ Y I).coord i =
      RealInterval.singleton (x₀ i) -
        ∑ j : Fin n, Y i j • (BoxF (IntervalBox.point x₀)).coord j +
        ∑ k : Fin n,
          (RealInterval.singleton (if i = k then 1 else 0) -
            ∑ j : Fin n, Y i j • (BoxJ I).entry j k) *
          (I.coord k - RealInterval.singleton (x₀ k)) := by
  simp only [krawczyk_def, IntervalBox.add_coord, IntervalBox.sub_coord, IntervalBox.point_coord,
    IntervalBox.matMulBox_coord, IntervalMatrix.mulVecBox_coord, IntervalMatrix.idSubLeftMul_entry,
    IntervalMatrix.leftMul_entry]

/-- Endpoint characterization of `krawczyk BoxF BoxJ x₀ Y I ⊆ J`. -/
theorem krawczyk_subset_iff {n : ℕ} (BoxF : IntervalBox n → IntervalBox n)
    (BoxJ : IntervalBox n → IntervalMatrix n n) (x₀ : Fin n → ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) (I J : IntervalBox n) :
    krawczyk BoxF BoxJ x₀ Y I ⊆ J ↔
      ∀ i : Fin n, (J.coord i).lo ≤ ((krawczyk BoxF BoxJ x₀ Y I).coord i).lo ∧
        ((krawczyk BoxF BoxJ x₀ Y I).coord i).hi ≤ (J.coord i).hi := by
  simp only [IntervalBox.subset_iff, RealInterval.subset_iff]

/-- Soundness of the Krawczyk operator: if `y₀ ∈ BoxF([x₀])`, `B ∈ 1 - Y * BoxJ(I)`, and
`x ∈ I`, then `x₀ - Y *ᵥ y₀ + B *ᵥ (x - x₀) ∈ krawczyk BoxF BoxJ x₀ Y I`. -/
theorem mem_krawczyk {n : ℕ} {BoxF : IntervalBox n → IntervalBox n}
    {BoxJ : IntervalBox n → IntervalMatrix n n} {x₀ : Fin n → ℝ}
    {Y : Matrix (Fin n) (Fin n) ℝ} {I : IntervalBox n} {y₀ : Fin n → ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hy₀ : (BoxF (IntervalBox.point x₀)).mem y₀)
    (hB : (IntervalMatrix.idSubLeftMul Y (BoxJ I)).mem B) (hx : I.mem x) :
    (krawczyk BoxF BoxJ x₀ Y I).mem (x₀ - Y *ᵥ y₀ + B *ᵥ (x - x₀)) := by
  rw [krawczyk_def]
  exact IntervalBox.mem_add
    (IntervalBox.mem_sub ((IntervalBox.mem_point x₀ x₀).mpr rfl) (IntervalBox.mem_matMulBox Y hy₀))
    (IntervalMatrix.mem_mulVecBox hB
      (IntervalBox.mem_sub hx ((IntervalBox.mem_point x₀ x₀).mpr rfl)))

/-! ### Krawczyk existence and uniqueness theorems -/

private lemma exists_mem_idSubLeftMul_mulVec_sub {n : ℕ} {I : IntervalBox n}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF_diff : ∀ z ∈ I.toSet, DifferentiableAt ℝ F z)
    {BoxJ : IntervalBox n → IntervalMatrix n n}
    (hJ_enc : IsJacobianEnclosureOn F (BoxJ I) I) (Y : Matrix (Fin n) (Fin n) ℝ)
    {x y : Fin n → ℝ} (hx : x ∈ I.toSet) (hy : y ∈ I.toSet) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      (IntervalMatrix.idSubLeftMul Y (BoxJ I)).mem B ∧
        (x - y) - Y *ᵥ (F x - F y) = B *ᵥ (x - y) := by
  let γ : ℝ → Fin n → ℝ := fun t ↦ y + t • (x - y)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ I.toSet := fun t ht ↦ by
    have hconv : (1 - t) • y + t • x ∈ I.toSet :=
      I.convex_toSet hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hEq : (1 - t) • y + t • x = γ t := by
      ext k; simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    rwa [← hEq]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - y) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (x - y)).const_add y
  have hcoord : ∀ i : Fin n, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      ((Y * jacobianMatrix F (γ t)) *ᵥ (x - y)) i = (Y *ᵥ F x) i - (Y *ᵥ F y) i := by
    intro i
    let φ : ℝ → ℝ := fun t ↦ (Y *ᵥ F (γ t)) i
    let φ' : ℝ → ℝ := fun t ↦ ((Y * jacobianMatrix F (γ t)) *ᵥ (x - y)) i
    have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
      intro t ht
      have hFγ : HasDerivAt (fun s ↦ F (γ s)) (fderiv ℝ F (γ t) (x - y)) t :=
        (hF_diff (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      have hsum : HasDerivAt (fun s ↦ ∑ j : Fin n, Y i j * F (γ s) j)
          (∑ j : Fin n, Y i j * (fderiv ℝ F (γ t) (x - y)) j) t :=
        HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.mp hFγ j).const_mul (Y i j)
      have hval : (∑ j : Fin n, Y i j * (fderiv ℝ F (γ t) (x - y)) j) = φ' t := by
        calc (∑ j : Fin n, Y i j * (fderiv ℝ F (γ t) (x - y)) j)
            = (Y *ᵥ (fderiv ℝ F (γ t) (x - y))) i := by rfl
          _ = (Y *ᵥ (jacobianMatrix F (γ t) *ᵥ (x - y))) i := by rw [jacobianMatrix_mulVec]
          _ = φ' t := by rw [Matrix.mulVec_mulVec]
      exact hval ▸ hsum
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := fun t ht ↦
      (hφ_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one hφ_cont
      fun t ht ↦ hφ_deriv t (Set.Ioo_subset_Icc_self ht)
    refine ⟨t, ht, ?_⟩
    have hγ0 : γ 0 = y := by simp [γ]
    have hγ1 : γ 1 = x := by simp [γ]
    simpa [φ, φ', hγ0, hγ1] using hslope
  choose t ht hslope using hcoord
  let A : Fin n → Matrix (Fin n) (Fin n) ℝ := fun i ↦ 1 - Y * jacobianMatrix F (γ (t i))
  have hA_mem : ∀ i : Fin n, (IntervalMatrix.idSubLeftMul Y (BoxJ I)).mem (A i) := fun i ↦
    IntervalMatrix.mem_idSubLeftMul Y
      (hJ_enc.mem (IntervalBox.mem_toSet.mp (hγ_mem (t i) (Set.Ioo_subset_Icc_self (ht i)))))
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ A i i j
  refine ⟨B, IntervalMatrix.rowMix hA_mem, ?_⟩
  ext i
  have hB_row : (B *ᵥ (x - y)) i = (A i *ᵥ (x - y)) i := by
    simp [B, Matrix.mulVec, dotProduct]
  rw [hB_row, Pi.sub_apply, Matrix.mulVec_sub]
  simp only [A, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  rw [hslope i]

/-- **Krawczyk existence theorem** (basepoint-enclosure form): if `F` is Fréchet differentiable on
`I.toSet`, `(BoxF (IntervalBox.point x₀)).mem (F x₀)`, `BoxJ I` encloses `jacobianMatrix F` on `I`,
`I.mem x₀`, `Y.det ≠ 0`, and `krawczyk BoxF BoxJ x₀ Y I ⊆ I`, then `F` has a root in `I.toSet`. -/
theorem exists_root_of_krawczyk_subset_of_mem {n : ℕ} {I : IntervalBox n}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF_diff : ∀ x ∈ I.toSet, DifferentiableAt ℝ F x)
    {BoxF : IntervalBox n → IntervalBox n} {BoxJ : IntervalBox n → IntervalMatrix n n}
    {x₀ : Fin n → ℝ} (hFx₀ : (BoxF (IntervalBox.point x₀)).mem (F x₀))
    (hJ_enc : IsJacobianEnclosureOn F (BoxJ I) I) (hx₀ : I.mem x₀)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.det ≠ 0)
    (hK : krawczyk BoxF BoxJ x₀ Y I ⊆ I) :
    ∃ xStar ∈ I.toSet, F xStar = 0 := by
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ x - Y *ᵥ F x
  have hg_cont : ContinuousOn g I.toSet := by
    refine continuousOn_id.sub (continuousOn_pi.2 fun i ↦ ?_)
    change ContinuousOn (fun x ↦ ∑ j : Fin n, Y i j * F x j) I.toSet
    exact continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul
      ((continuous_apply j).comp_continuousOn fun x hx ↦
        (hF_diff x hx).continuousAt.continuousWithinAt)
  have hg_maps : Set.MapsTo g I.toSet I.toSet := by
    intro x hx
    obtain ⟨B, hB, hMVT⟩ :=
      exists_mem_idSubLeftMul_mulVec_sub hF_diff hJ_enc Y hx (IntervalBox.mem_toSet.mpr hx₀)
    have hgx : g x = x₀ - Y *ᵥ F x₀ + B *ᵥ (x - x₀) := by
      have hlin : (x - x₀) - Y *ᵥ (F x - F x₀) = g x - (x₀ - Y *ᵥ F x₀) := by
        rw [Matrix.mulVec_sub]
        ext i; simp only [g, Pi.sub_apply]; ring
      rw [hlin] at hMVT
      exact eq_add_of_sub_eq' hMVT
    rw [IntervalBox.mem_toSet, hgx]
    exact IntervalBox.mem_of_subset hK (mem_krawczyk hFx₀ hB (IntervalBox.mem_toSet.mp hx))
  obtain ⟨xStar, hxStar, hfix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn
    I.isCompact_toSet I.convex_toSet I.nonempty_toSet hg_cont hg_maps
  have hY0 : Y *ᵥ F xStar = 0 := sub_eq_self.mp hfix
  exact ⟨xStar, hxStar, Matrix.eq_zero_of_mulVec_eq_zero hY hY0⟩

/-- **Krawczyk existence theorem**: if `F` is Fréchet differentiable on `I.toSet`, `BoxF` encloses
`F`, `BoxJ I` encloses `jacobianMatrix F` on `I`, `I.mem x₀`, `Y.det ≠ 0`, and
`krawczyk BoxF BoxJ x₀ Y I ⊆ I`, then `F` has a root in `I.toSet`. -/
theorem exists_root_of_krawczyk_subset {n : ℕ} {I : IntervalBox n}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF_diff : ∀ x ∈ I.toSet, DifferentiableAt ℝ F x)
    {BoxF : IntervalBox n → IntervalBox n} {BoxJ : IntervalBox n → IntervalMatrix n n}
    (hF_enc : IsIntervalEnclosure F BoxF) (hJ_enc : IsJacobianEnclosureOn F (BoxJ I) I)
    {x₀ : Fin n → ℝ} (hx₀ : I.mem x₀) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.det ≠ 0)
    (hK : krawczyk BoxF BoxJ x₀ Y I ⊆ I) :
    ∃ xStar ∈ I.toSet, F xStar = 0 :=
  exists_root_of_krawczyk_subset_of_mem hF_diff (hF_enc.mem_point x₀) hJ_enc hx₀ hY hK

/-- Any root `xStar ∈ I.toSet` of `F` necessarily lies in the Krawczyk box
`krawczyk BoxF BoxJ x₀ Y I` (basepoint-enclosure form). -/
theorem mem_krawczyk_of_root_of_mem {n : ℕ} {I : IntervalBox n}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF_diff : ∀ x ∈ I.toSet, DifferentiableAt ℝ F x)
    {BoxF : IntervalBox n → IntervalBox n} {BoxJ : IntervalBox n → IntervalMatrix n n}
    {x₀ : Fin n → ℝ} (hFx₀ : (BoxF (IntervalBox.point x₀)).mem (F x₀))
    (hJ_enc : IsJacobianEnclosureOn F (BoxJ I) I) (hx₀ : I.mem x₀)
    (Y : Matrix (Fin n) (Fin n) ℝ) {xStar : Fin n → ℝ} (hxStar : xStar ∈ I.toSet)
    (hFxStar : F xStar = 0) :
    (krawczyk BoxF BoxJ x₀ Y I).mem xStar := by
  obtain ⟨B, hB, hMVT⟩ :=
    exists_mem_idSubLeftMul_mulVec_sub hF_diff hJ_enc Y hxStar (IntervalBox.mem_toSet.mpr hx₀)
  have hxEq : xStar = x₀ - Y *ᵥ F x₀ + B *ᵥ (xStar - x₀) := by
    rw [hFxStar, zero_sub, Matrix.mulVec_neg] at hMVT
    ext i
    have hi := congrFun hMVT i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at hi ⊢
    linarith
  rw [hxEq]
  exact mem_krawczyk hFx₀ hB (IntervalBox.mem_toSet.mp hxStar)

/-- Any root `xStar ∈ I.toSet` of `F` necessarily lies in the Krawczyk box
`krawczyk BoxF BoxJ x₀ Y I`. -/
theorem mem_krawczyk_of_root {n : ℕ} {I : IntervalBox n}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF_diff : ∀ x ∈ I.toSet, DifferentiableAt ℝ F x)
    {BoxF : IntervalBox n → IntervalBox n} {BoxJ : IntervalBox n → IntervalMatrix n n}
    (hF_enc : IsIntervalEnclosure F BoxF) (hJ_enc : IsJacobianEnclosureOn F (BoxJ I) I)
    {x₀ : Fin n → ℝ} (hx₀ : I.mem x₀) (Y : Matrix (Fin n) (Fin n) ℝ)
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ I.toSet) (hFxStar : F xStar = 0) :
    (krawczyk BoxF BoxJ x₀ Y I).mem xStar :=
  mem_krawczyk_of_root_of_mem hF_diff (hF_enc.mem_point x₀) hJ_enc hx₀ Y hxStar hFxStar

/-- Sharpened Krawczyk existence theorem (basepoint-enclosure form): if
`krawczyk BoxF BoxJ x₀ Y I ⊆ I`, then `F` has a root lying directly inside
`(krawczyk BoxF BoxJ x₀ Y I).toSet`. -/
theorem exists_root_mem_krawczyk_of_subset_of_mem {n : ℕ} {I : IntervalBox n}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF_diff : ∀ x ∈ I.toSet, DifferentiableAt ℝ F x)
    {BoxF : IntervalBox n → IntervalBox n} {BoxJ : IntervalBox n → IntervalMatrix n n}
    {x₀ : Fin n → ℝ} (hFx₀ : (BoxF (IntervalBox.point x₀)).mem (F x₀))
    (hJ_enc : IsJacobianEnclosureOn F (BoxJ I) I) (hx₀ : I.mem x₀)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.det ≠ 0)
    (hK : krawczyk BoxF BoxJ x₀ Y I ⊆ I) :
    ∃ xStar ∈ (krawczyk BoxF BoxJ x₀ Y I).toSet, F xStar = 0 := by
  obtain ⟨xStar, hxStar, hFxStar⟩ :=
    exists_root_of_krawczyk_subset_of_mem hF_diff hFx₀ hJ_enc hx₀ hY hK
  exact ⟨xStar, IntervalBox.mem_toSet.mpr
    (mem_krawczyk_of_root_of_mem hF_diff hFx₀ hJ_enc hx₀ Y hxStar hFxStar), hFxStar⟩

/-- Sharpened Krawczyk existence theorem: if `krawczyk BoxF BoxJ x₀ Y I ⊆ I`, then `F` has a
root lying directly inside `(krawczyk BoxF BoxJ x₀ Y I).toSet`. -/
theorem exists_root_mem_krawczyk_of_subset {n : ℕ} {I : IntervalBox n}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF_diff : ∀ x ∈ I.toSet, DifferentiableAt ℝ F x)
    {BoxF : IntervalBox n → IntervalBox n} {BoxJ : IntervalBox n → IntervalMatrix n n}
    (hF_enc : IsIntervalEnclosure F BoxF) (hJ_enc : IsJacobianEnclosureOn F (BoxJ I) I)
    {x₀ : Fin n → ℝ} (hx₀ : I.mem x₀) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.det ≠ 0)
    (hK : krawczyk BoxF BoxJ x₀ Y I ⊆ I) :
    ∃ xStar ∈ (krawczyk BoxF BoxJ x₀ Y I).toSet, F xStar = 0 :=
  exists_root_mem_krawczyk_of_subset_of_mem hF_diff (hF_enc.mem_point x₀) hJ_enc hx₀ hY hK

/-- **Krawczyk uniqueness theorem (spectral criterion)**: if no matrix in
`(IntervalMatrix.idSubLeftMul Y (BoxJ I)).toSet` fixes a nonzero vector, then `F` has at most one
root in `I.toSet`. -/
theorem subsingleton_root_of_idSubLeftMul_eig {n : ℕ} {I : IntervalBox n}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF_diff : ∀ x ∈ I.toSet, DifferentiableAt ℝ F x)
    {BoxJ : IntervalBox n → IntervalMatrix n n}
    (hJ_enc : IsJacobianEnclosureOn F (BoxJ I) I) {Y : Matrix (Fin n) (Fin n) ℝ}
    (hEig : ∀ B ∈ (IntervalMatrix.idSubLeftMul Y (BoxJ I)).toSet,
      ∀ v : Fin n → ℝ, B *ᵥ v = v → v = 0) :
    ∀ x ∈ I.toSet, ∀ y ∈ I.toSet, F x = 0 → F y = 0 → x = y := by
  intro x hx y hy hFx hFy
  obtain ⟨B, hB, hMVT⟩ := exists_mem_idSubLeftMul_mulVec_sub hF_diff hJ_enc Y hx hy
  have hfix : B *ᵥ (x - y) = x - y := by
    rw [← hMVT, hFx, hFy, sub_zero, Matrix.mulVec_zero, sub_zero]
  exact sub_eq_zero.mp (hEig B (IntervalMatrix.mem_toSet.mpr hB) (x - y) hfix)

/-- **Krawczyk uniqueness theorem**: if `F` is Fréchet differentiable on `I.toSet`, `BoxJ I`
encloses `jacobianMatrix F` on `I`, and `(IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm < 1`,
then `F` has at most one root in `I.toSet`. -/
theorem subsingleton_root_of_idSubLeftMul_infNorm_lt_one {n : ℕ} {I : IntervalBox n}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF_diff : ∀ x ∈ I.toSet, DifferentiableAt ℝ F x)
    {BoxJ : IntervalBox n → IntervalMatrix n n}
    (hJ_enc : IsJacobianEnclosureOn F (BoxJ I) I) {Y : Matrix (Fin n) (Fin n) ℝ}
    (hnorm : (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm < 1) :
    ∀ x ∈ I.toSet, ∀ y ∈ I.toSet, F x = 0 → F y = 0 → x = y := by
  refine subsingleton_root_of_idSubLeftMul_eig hF_diff hJ_enc (Y := Y) fun B hB v hv ↦ ?_
  by_contra hv0
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hle : ‖v‖ ≤ (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm * ‖v‖ := by
    simpa [hv] using IntervalMatrix.norm_mulVec_le_infNorm (IntervalMatrix.mem_toSet.mp hB) v
  have hlt : (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm * ‖v‖ < 1 * ‖v‖ :=
    mul_lt_mul_of_pos_right hnorm hpos
  linarith

/-- **Krawczyk existence and uniqueness theorem** (basepoint-enclosure form): if
`krawczyk BoxF BoxJ x₀ Y I ⊆ I` and `(IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm < 1`
alongside the differentiability, basepoint and Jacobian enclosure, and invertibility hypotheses,
then `F` has a unique root in `I.toSet`. -/
theorem existsUnique_root_of_krawczyk_of_mem {n : ℕ} {I : IntervalBox n}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF_diff : ∀ x ∈ I.toSet, DifferentiableAt ℝ F x)
    {BoxF : IntervalBox n → IntervalBox n} {BoxJ : IntervalBox n → IntervalMatrix n n}
    {x₀ : Fin n → ℝ} (hFx₀ : (BoxF (IntervalBox.point x₀)).mem (F x₀))
    (hJ_enc : IsJacobianEnclosureOn F (BoxJ I) I) (hx₀ : I.mem x₀)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.det ≠ 0)
    (hK : krawczyk BoxF BoxJ x₀ Y I ⊆ I)
    (hnorm : (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm < 1) :
    ∃! xStar : Fin n → ℝ, xStar ∈ I.toSet ∧ F xStar = 0 := by
  obtain ⟨xStar, hxStar, hFxStar⟩ :=
    exists_root_of_krawczyk_subset_of_mem hF_diff hFx₀ hJ_enc hx₀ hY hK
  refine ⟨xStar, ⟨hxStar, hFxStar⟩, fun y ⟨hy, hFy⟩ ↦ ?_⟩
  exact subsingleton_root_of_idSubLeftMul_infNorm_lt_one hF_diff hJ_enc hnorm y hy xStar hxStar
    hFy hFxStar

/-- **Krawczyk existence and uniqueness theorem**: if `krawczyk BoxF BoxJ x₀ Y I ⊆ I` and
`(IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm < 1` alongside the differentiability, enclosure,
basepoint, and invertibility hypotheses, then `F` has a unique root in `I.toSet`. -/
theorem existsUnique_root_of_krawczyk {n : ℕ} {I : IntervalBox n}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF_diff : ∀ x ∈ I.toSet, DifferentiableAt ℝ F x)
    {BoxF : IntervalBox n → IntervalBox n} {BoxJ : IntervalBox n → IntervalMatrix n n}
    (hF_enc : IsIntervalEnclosure F BoxF) (hJ_enc : IsJacobianEnclosureOn F (BoxJ I) I)
    {x₀ : Fin n → ℝ} (hx₀ : I.mem x₀) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.det ≠ 0)
    (hK : krawczyk BoxF BoxJ x₀ Y I ⊆ I)
    (hnorm : (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm < 1) :
    ∃! xStar : Fin n → ℝ, xStar ∈ I.toSet ∧ F xStar = 0 :=
  existsUnique_root_of_krawczyk_of_mem hF_diff (hF_enc.mem_point x₀) hJ_enc hx₀ hY hK hnorm

/-! ### EuclideanSpace bridge -/

/-- Coordinate map `(Fin n → ℝ) → (Fin n → ℝ)` induced by
`F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` via `WithLp.toLp 2` and `WithLp.ofLp`. -/
def euclideanToFun {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℝ) : Fin n → ℝ :=
  WithLp.ofLp (F (WithLp.toLp 2 x))

/-- Definitional expansion of `euclideanToFun`. -/
theorem euclideanToFun_def {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℝ) : euclideanToFun F x = WithLp.ofLp (F (WithLp.toLp 2 x)) := by rfl

@[simp, grind =] theorem euclideanToFun_apply {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    euclideanToFun F x i = F (WithLp.toLp 2 x) i := by rfl

@[simp, grind =] theorem euclideanToFun_ofLp {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanToFun F (WithLp.ofLp x) = WithLp.ofLp (F x) := by rfl

/-- Zeroes of `euclideanToFun F` at `WithLp.ofLp x` correspond to zeroes of `F` at `x`. -/
theorem euclideanToFun_eq_zero_iff {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanToFun F (WithLp.ofLp x) = 0 ↔ F x = 0 := by
  simp only [euclideanToFun_ofLp]
  exact ⟨fun h ↦ WithLp.ofLp_injective 2 h, fun h ↦ congrArg WithLp.ofLp h⟩

/-- Differentiability of `euclideanToFun F` at `x` is equivalent to differentiability of `F` at
`WithLp.toLp 2 x`. -/
theorem differentiableAt_euclideanToFun_iff {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (euclideanToFun F) x ↔ DifferentiableAt ℝ F (WithLp.toLp 2 x) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hcomp : euclideanToFun F = fun y ↦ e (F (e.symm y)) := rfl
  have hF : F = fun z ↦ e.symm (euclideanToFun F (e z)) := rfl
  constructor
  · intro h
    rw [hF]
    have hx' : e (WithLp.toLp 2 x) = x := rfl
    have h1 : DifferentiableAt ℝ (euclideanToFun F) (e (WithLp.toLp 2 x)) := hx'.symm ▸ h
    exact e.symm.toContinuousLinearMap.differentiableAt.comp (WithLp.toLp 2 x)
      (h1.comp (WithLp.toLp 2 x) e.toContinuousLinearMap.differentiableAt)
  · intro h
    rw [hcomp]
    have hx' : e.symm x = WithLp.toLp 2 x := rfl
    have h1 : DifferentiableAt ℝ F (e.symm x) := hx'.symm ▸ h
    exact e.toContinuousLinearMap.differentiableAt.comp x
      (h1.comp x e.symm.toContinuousLinearMap.differentiableAt)

/-- Jacobian matrix of `F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` at `x`,
defined as the Jacobian matrix of the induced coordinate map `euclideanToFun F` at
`WithLp.ofLp x`. -/
def euclideanJacobianMatrix {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  jacobianMatrix (euclideanToFun F) (WithLp.ofLp x)

/-- Definitional expansion of `euclideanJacobianMatrix`. -/
theorem euclideanJacobianMatrix_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanJacobianMatrix F x = jacobianMatrix (euclideanToFun F) (WithLp.ofLp x) := by rfl

@[simp, grind =] theorem euclideanJacobianMatrix_toLp {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) :
    euclideanJacobianMatrix F (WithLp.toLp 2 x) = jacobianMatrix (euclideanToFun F) x := by rfl

private lemma fderiv_euclideanToFun {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (v : Fin n → ℝ) :
    fderiv ℝ (euclideanToFun F) (WithLp.ofLp x) v =
      WithLp.ofLp (fderiv ℝ F x (WithLp.toLp 2 v)) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  by_cases hF : DifferentiableAt ℝ F x
  · have hcomp : euclideanToFun F = fun y ↦ e (F (e.symm y)) := by rfl
    have hf : HasFDerivAt (euclideanToFun F)
        (e.toContinuousLinearMap.comp ((fderiv ℝ F x).comp e.symm.toContinuousLinearMap))
        (WithLp.ofLp x) := by
      rw [hcomp]
      exact e.toContinuousLinearMap.hasFDerivAt.comp (WithLp.ofLp x)
        (hF.hasFDerivAt.comp (WithLp.ofLp x) e.symm.toContinuousLinearMap.hasFDerivAt)
    rw [hf.fderiv]
    rfl
  · have hF' : ¬ DifferentiableAt ℝ (euclideanToFun F) (WithLp.ofLp x) := by
      rw [differentiableAt_euclideanToFun_iff]
      exact hF
    rw [fderiv_zero_of_not_differentiableAt hF, fderiv_zero_of_not_differentiableAt hF']
    simp

/-- Action of `euclideanJacobianMatrix F x` on `WithLp.ofLp v` agrees with `fderiv ℝ F x v`. -/
@[simp, grind =] theorem euclideanJacobianMatrix_mulVec {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) :
    euclideanJacobianMatrix F x *ᵥ WithLp.ofLp v = WithLp.ofLp (fderiv ℝ F x v) := by
  rw [euclideanJacobianMatrix_def, jacobianMatrix_mulVec, fderiv_euclideanToFun]

/-- Entry `(i, j)` of `euclideanJacobianMatrix F x` is the `i`-th coordinate of
`fderiv ℝ F x (EuclideanSpace.single j 1)`. -/
@[simp, grind =] theorem euclideanJacobianMatrix_apply {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    euclideanJacobianMatrix F x i j = fderiv ℝ F x (EuclideanSpace.single j 1) i := by
  rw [euclideanJacobianMatrix_def, jacobianMatrix_apply, fderiv_euclideanToFun]
  rfl

/-- Equivalence between `IsJacobianEnclosureOn (euclideanToFun F) M I` and pointwise
enclosure of `euclideanJacobianMatrix F x` for `WithLp.ofLp x ∈ I.toSet`. -/
theorem isJacobianEnclosureOn_euclideanToFun_iff {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (M : IntervalMatrix n n) (I : IntervalBox n) :
    IsJacobianEnclosureOn (euclideanToFun F) M I ↔
      ∀ x : EuclideanSpace ℝ (Fin n), WithLp.ofLp x ∈ I.toSet →
        M.mem (euclideanJacobianMatrix F x) := by
  constructor
  · intro hJ x hx
    rw [euclideanJacobianMatrix_def]
    exact hJ.mem (IntervalBox.mem_toSet.mp hx)
  · intro hJ x hx
    simpa [euclideanJacobianMatrix_toLp] using hJ (WithLp.toLp 2 x) (IntervalBox.mem_toSet.mpr hx)

/-- **Krawczyk existence theorem on `EuclideanSpace ℝ (Fin n)`**. -/
theorem exists_root_of_krawczyk_euclidean {n : ℕ} {I : IntervalBox n}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_diff : ∀ x : EuclideanSpace ℝ (Fin n), WithLp.ofLp x ∈ I.toSet → DifferentiableAt ℝ F x)
    {BoxF : IntervalBox n → IntervalBox n} {BoxJ : IntervalBox n → IntervalMatrix n n}
    (hF_enc : IsIntervalEnclosure (euclideanToFun F) BoxF)
    (hJ_enc : ∀ x : EuclideanSpace ℝ (Fin n), WithLp.ofLp x ∈ I.toSet →
      (BoxJ I).mem (euclideanJacobianMatrix F x))
    {x₀ : Fin n → ℝ} (hx₀ : I.mem x₀) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.det ≠ 0)
    (hK : krawczyk BoxF BoxJ x₀ Y I ⊆ I) :
    ∃ xStar : EuclideanSpace ℝ (Fin n), WithLp.ofLp xStar ∈ I.toSet ∧ F xStar = 0 := by
  have hdiff : ∀ x ∈ I.toSet, DifferentiableAt ℝ (euclideanToFun F) x := fun x hx ↦
    (differentiableAt_euclideanToFun_iff F x).mpr (hF_diff (WithLp.toLp 2 x) hx)
  have hJ : IsJacobianEnclosureOn (euclideanToFun F) (BoxJ I) I :=
    (isJacobianEnclosureOn_euclideanToFun_iff F (BoxJ I) I).mpr hJ_enc
  obtain ⟨yStar, hyStar, hFyStar⟩ :=
    exists_root_of_krawczyk_subset hdiff hF_enc hJ hx₀ hY hK
  refine ⟨WithLp.toLp 2 yStar, hyStar, ?_⟩
  exact (euclideanToFun_eq_zero_iff F (WithLp.toLp 2 yStar)).mp hFyStar

/-- Any root `xStar` of `F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` with
`WithLp.ofLp xStar ∈ I.toSet` lies in `krawczyk BoxF BoxJ x₀ Y I`. -/
theorem mem_krawczyk_euclidean_of_root {n : ℕ} {I : IntervalBox n}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_diff : ∀ x : EuclideanSpace ℝ (Fin n), WithLp.ofLp x ∈ I.toSet → DifferentiableAt ℝ F x)
    {BoxF : IntervalBox n → IntervalBox n} {BoxJ : IntervalBox n → IntervalMatrix n n}
    (hF_enc : IsIntervalEnclosure (euclideanToFun F) BoxF)
    (hJ_enc : ∀ x : EuclideanSpace ℝ (Fin n), WithLp.ofLp x ∈ I.toSet →
      (BoxJ I).mem (euclideanJacobianMatrix F x))
    {x₀ : Fin n → ℝ} (hx₀ : I.mem x₀) (Y : Matrix (Fin n) (Fin n) ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : WithLp.ofLp xStar ∈ I.toSet)
    (hFxStar : F xStar = 0) :
    (krawczyk BoxF BoxJ x₀ Y I).mem (WithLp.ofLp xStar) :=
  mem_krawczyk_of_root
    (fun x hx ↦ (differentiableAt_euclideanToFun_iff F x).mpr (hF_diff (WithLp.toLp 2 x) hx))
    hF_enc ((isJacobianEnclosureOn_euclideanToFun_iff F (BoxJ I) I).mpr hJ_enc) hx₀ Y hxStar
    ((euclideanToFun_eq_zero_iff F xStar).mpr hFxStar)

/-- Sharpened Euclidean Krawczyk existence theorem: if `krawczyk BoxF BoxJ x₀ Y I ⊆ I`, then `F`
has a root whose underlying tuple lies in `(krawczyk BoxF BoxJ x₀ Y I).toSet`. -/
theorem exists_root_mem_krawczyk_euclidean_of_subset {n : ℕ} {I : IntervalBox n}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_diff : ∀ x : EuclideanSpace ℝ (Fin n), WithLp.ofLp x ∈ I.toSet → DifferentiableAt ℝ F x)
    {BoxF : IntervalBox n → IntervalBox n} {BoxJ : IntervalBox n → IntervalMatrix n n}
    (hF_enc : IsIntervalEnclosure (euclideanToFun F) BoxF)
    (hJ_enc : ∀ x : EuclideanSpace ℝ (Fin n), WithLp.ofLp x ∈ I.toSet →
      (BoxJ I).mem (euclideanJacobianMatrix F x))
    {x₀ : Fin n → ℝ} (hx₀ : I.mem x₀) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.det ≠ 0)
    (hK : krawczyk BoxF BoxJ x₀ Y I ⊆ I) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      WithLp.ofLp xStar ∈ (krawczyk BoxF BoxJ x₀ Y I).toSet ∧ F xStar = 0 := by
  obtain ⟨xStar, hxStar, hFxStar⟩ :=
    exists_root_of_krawczyk_euclidean hF_diff hF_enc hJ_enc hx₀ hY hK
  exact ⟨xStar, IntervalBox.mem_toSet.mpr
    (mem_krawczyk_euclidean_of_root hF_diff hF_enc hJ_enc hx₀ Y hxStar hFxStar), hFxStar⟩

/-- **Krawczyk uniqueness theorem on `EuclideanSpace ℝ (Fin n)`**. -/
theorem subsingleton_root_of_krawczyk_euclidean {n : ℕ} {I : IntervalBox n}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_diff : ∀ x : EuclideanSpace ℝ (Fin n), WithLp.ofLp x ∈ I.toSet → DifferentiableAt ℝ F x)
    {BoxJ : IntervalBox n → IntervalMatrix n n}
    (hJ_enc : ∀ x : EuclideanSpace ℝ (Fin n), WithLp.ofLp x ∈ I.toSet →
      (BoxJ I).mem (euclideanJacobianMatrix F x))
    {Y : Matrix (Fin n) (Fin n) ℝ} (hnorm : (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm < 1) :
    ∀ x : EuclideanSpace ℝ (Fin n), WithLp.ofLp x ∈ I.toSet →
      ∀ y : EuclideanSpace ℝ (Fin n), WithLp.ofLp y ∈ I.toSet → F x = 0 → F y = 0 → x = y := by
  intro x hx y hy hFx hFy
  have hdiff : ∀ z ∈ I.toSet, DifferentiableAt ℝ (euclideanToFun F) z := fun z hz ↦
    (differentiableAt_euclideanToFun_iff F z).mpr (hF_diff (WithLp.toLp 2 z) hz)
  have hJ : IsJacobianEnclosureOn (euclideanToFun F) (BoxJ I) I :=
    (isJacobianEnclosureOn_euclideanToFun_iff F (BoxJ I) I).mpr hJ_enc
  have hxy : WithLp.ofLp x = WithLp.ofLp y :=
    subsingleton_root_of_idSubLeftMul_infNorm_lt_one hdiff hJ hnorm (WithLp.ofLp x) hx
      (WithLp.ofLp y) hy ((euclideanToFun_eq_zero_iff F x).mpr hFx)
      ((euclideanToFun_eq_zero_iff F y).mpr hFy)
  exact WithLp.ofLp_injective 2 hxy

/-- **Krawczyk existence and uniqueness theorem on `EuclideanSpace ℝ (Fin n)`**. -/
theorem existsUnique_root_of_krawczyk_euclidean {n : ℕ} {I : IntervalBox n}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF_diff : ∀ x : EuclideanSpace ℝ (Fin n), WithLp.ofLp x ∈ I.toSet → DifferentiableAt ℝ F x)
    {BoxF : IntervalBox n → IntervalBox n} {BoxJ : IntervalBox n → IntervalMatrix n n}
    (hF_enc : IsIntervalEnclosure (euclideanToFun F) BoxF)
    (hJ_enc : ∀ x : EuclideanSpace ℝ (Fin n), WithLp.ofLp x ∈ I.toSet →
      (BoxJ I).mem (euclideanJacobianMatrix F x))
    {x₀ : Fin n → ℝ} (hx₀ : I.mem x₀) {Y : Matrix (Fin n) (Fin n) ℝ} (hY : Y.det ≠ 0)
    (hK : krawczyk BoxF BoxJ x₀ Y I ⊆ I)
    (hnorm : (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm < 1) :
    ∃! xStar : EuclideanSpace ℝ (Fin n), WithLp.ofLp xStar ∈ I.toSet ∧ F xStar = 0 := by
  obtain ⟨xStar, hxStar, hFxStar⟩ :=
    exists_root_of_krawczyk_euclidean hF_diff hF_enc hJ_enc hx₀ hY hK
  refine ⟨xStar, ⟨hxStar, hFxStar⟩, fun y ⟨hy, hFy⟩ ↦ ?_⟩
  exact subsingleton_root_of_krawczyk_euclidean hF_diff hJ_enc hnorm y hy xStar hxStar hFy hFxStar

/-! ### Concrete certification and sharpness witnesses -/

section Witnesses

private lemma hasFDerivAt_finOne_of_hasDerivAt {f : ℝ → ℝ} {f' : ℝ} {x : Fin 1 → ℝ}
    (hf : HasDerivAt f f' (x 0)) :
    HasFDerivAt (fun y : Fin 1 → ℝ ↦ ![f (y 0)])
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).smulRight
        ![f']) x := by
  have hproj : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
  have h0 : HasFDerivAt (fun y : Fin 1 → ℝ ↦ f (y 0))
      (ContinuousLinearMap.toSpanSingleton ℝ f' ∘L
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) x :=
    hf.hasFDerivAt.comp x hproj
  have hpi : HasFDerivAt (fun y : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ f (y 0))
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        ContinuousLinearMap.toSpanSingleton ℝ f' ∘L
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) x :=
    hasFDerivAt_pi.mpr fun _ ↦ h0
  convert hpi using 1
  · ext y i; obtain rfl := Fin.eq_zero i; rfl
  · ext v i; obtain rfl := Fin.eq_zero i; simp [ContinuousLinearMap.smulRight_apply]

private lemma jacobianMatrix_finOne_of_hasDerivAt {f : ℝ → ℝ} {f' : ℝ} {x : Fin 1 → ℝ}
    (hf : HasDerivAt f f' (x 0)) :
    jacobianMatrix (fun y : Fin 1 → ℝ ↦ ![f (y 0)]) x 0 0 = f' := by
  rw [jacobianMatrix_apply, (hasFDerivAt_finOne_of_hasDerivAt hf).fderiv]
  simp [ContinuousLinearMap.smulRight_apply]

private lemma infNorm_finOne_eq (M : IntervalMatrix 1 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : (M.entry 0 0).absMax = r) : M.infNorm = r := by
  apply le_antisymm
  · refine (IntervalMatrix.infNorm_le_iff hr0).mpr fun i ↦ ?_
    obtain rfl := Fin.eq_zero i
    simpa [Fin.sum_univ_one] using hr.le
  · have hrow : r = ∑ j : Fin 1, (M.entry 0 j).absMax := by
      simpa [Fin.sum_univ_one] using hr.symm
    exact hrow.trans_le (M.rowSum_le_infNorm 0)

private lemma isIntervalEnclosure_finOne {F : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    {BoxF : IntervalBox 1 → IntervalBox 1}
    (h : ∀ (J : IntervalBox 1) (x : Fin 1 → ℝ),
      (J.coord 0).mem (x 0) → ((BoxF J).coord 0).mem (F x 0)) :
    IsIntervalEnclosure F BoxF := by
  intro J x hx
  rw [IntervalBox.mem_def]
  intro i
  obtain rfl := Fin.eq_zero i
  exact h J x ((IntervalBox.mem_def _ _).mp hx 0)

private lemma isJacobianEnclosureOn_finOne {F : (Fin 1 → ℝ) → (Fin 1 → ℝ)}
    {M : IntervalMatrix 1 1} {I : IntervalBox 1}
    (h : ∀ x : Fin 1 → ℝ, (I.coord 0).mem (x 0) → (M.entry 0 0).mem (jacobianMatrix F x 0 0)) :
    IsJacobianEnclosureOn F M I := by
  intro x hx
  rw [IntervalMatrix.mem_def]
  intro i j
  obtain rfl := Fin.eq_zero i
  obtain rfl := Fin.eq_zero j
  exact h x ((IntervalBox.mem_def _ _).mp hx 0)

/-- Positive Krawczyk certification of the unique root `√2` of `x ↦ ![x 0 ^ 2 - 2]` in `[1, 2]`,
with `x₀ = ![3 / 2]`, `Y = Matrix.of ![![1 / 3]]`, `BoxF([x₀]) = [1 / 4, 1 / 4]`,
`BoxJ(I) = [2, 4]`, `krawczyk BoxF BoxJ x₀ Y I = [5 / 4, 19 / 12] ⊆ [1, 2]`, and contraction norm
`1 / 3 < 1`. -/
private theorem exists_krawczyk_sqrtTwo_witness :
    let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦ ![x 0 ^ 2 - 2]
    let I : IntervalBox 1 := ⟨![⟨1, 2, by norm_num⟩]⟩
    ∃ (BoxF : IntervalBox 1 → IntervalBox 1) (BoxJ : IntervalBox 1 → IntervalMatrix 1 1)
      (x₀ : Fin 1 → ℝ) (Y : Matrix (Fin 1) (Fin 1) ℝ),
      x₀ = ![3 / 2] ∧ Y = Matrix.of ![![1 / 3]] ∧
        (BoxF (IntervalBox.point x₀)).coord 0 = ⟨1 / 4, 1 / 4, by norm_num⟩ ∧
        (BoxJ I).entry 0 0 = ⟨2, 4, by norm_num⟩ ∧
        IsIntervalEnclosure F BoxF ∧ IsJacobianEnclosureOn F (BoxJ I) I ∧
        I.mem x₀ ∧ Y.det ≠ 0 ∧
        krawczyk BoxF BoxJ x₀ Y I = ⟨![⟨5 / 4, 19 / 12, by norm_num⟩]⟩ ∧
        krawczyk BoxF BoxJ x₀ Y I ⊆ I ∧
        (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm = 1 / 3 ∧
        (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm < 1 ∧
        (∃! xStar : Fin 1 → ℝ, xStar ∈ I.toSet ∧ F xStar = 0) ∧
        ![Real.sqrt 2] ∈ I.toSet ∧ F ![Real.sqrt 2] = 0 := by
  intro F I
  let BoxF : IntervalBox 1 → IntervalBox 1 := fun J ↦
    ⟨![J.coord 0 * J.coord 0 - RealInterval.singleton 2]⟩
  let BoxJ : IntervalBox 1 → IntervalMatrix 1 1 := fun J ↦ ⟨![![(2 : ℝ) • J.coord 0]]⟩
  let x₀ : Fin 1 → ℝ := ![3 / 2]
  let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / 3]]
  have hF_diff : ∀ x : Fin 1 → ℝ, DifferentiableAt ℝ F x := fun x ↦
    (hasFDerivAt_finOne_of_hasDerivAt
      (((hasDerivAt_pow 2 (x 0)).sub_const 2))).differentiableAt
  have hF_enc : IsIntervalEnclosure F BoxF := isIntervalEnclosure_finOne fun J x hx0 ↦ by
    simpa [F, BoxF, sq] using RealInterval.mem_sub
      (RealInterval.mem_mul hx0 hx0) ((RealInterval.mem_singleton 2 2).mpr rfl)
  have hJ_enc : IsJacobianEnclosureOn F (BoxJ I) I := isJacobianEnclosureOn_finOne fun x hx0 ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 2) (2 * x 0) (x 0) := by
      simpa using (hasDerivAt_pow 2 (x 0)).sub_const 2
    dsimp only [F]
    rw [jacobianMatrix_finOne_of_hasDerivAt hd]
    simpa [BoxJ] using RealInterval.mem_smul hx0
  have hx₀_mem : I.mem x₀ := (IntervalBox.mem_def _ _).mpr fun i ↦ by
    obtain rfl := Fin.eq_zero i; norm_num [I, x₀, RealInterval.mem_def]
  have hY_det : Y.det ≠ 0 := by norm_num [Y]
  have hK_eq : krawczyk BoxF BoxJ x₀ Y I = ⟨![⟨5 / 4, 19 / 12, by norm_num⟩]⟩ := by
    ext i <;> (obtain rfl := Fin.eq_zero i; norm_num [krawczyk_coord, Fin.sum_univ_one,
      BoxF, BoxJ, x₀, Y, I, RealInterval.smul_lo_of_nonneg, RealInterval.smul_hi_of_nonneg])
  have hK_sub : krawczyk BoxF BoxJ x₀ Y I ⊆ I := by
    rw [hK_eq, IntervalBox.subset_iff]
    intro i; obtain rfl := Fin.eq_zero i; norm_num [I]
  have hnorm_eq : (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm = 1 / 3 := by
    refine infNorm_finOne_eq _ (by norm_num) ?_
    norm_num [IntervalMatrix.idSubLeftMul_entry, IntervalMatrix.leftMul_entry, Fin.sum_univ_one,
      RealInterval.absMax_def, RealInterval.smul_lo_of_nonneg, RealInterval.smul_hi_of_nonneg,
      BoxJ, Y, I]
  have hnorm_lt : (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm < 1 := by linarith
  have huniq : ∃! xStar : Fin 1 → ℝ, xStar ∈ I.toSet ∧ F xStar = 0 :=
    existsUnique_root_of_krawczyk (fun x _ ↦ hF_diff x) hF_enc hJ_enc hx₀_mem hY_det hK_sub hnorm_lt
  have hsqrt_mem : ![Real.sqrt 2] ∈ I.toSet := by
    rw [IntervalBox.mem_toSet, IntervalBox.mem_def]; intro i; fin_cases i
    rw [RealInterval.mem_def]; dsimp [I]
    constructor
    · rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    · have h2le4 : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
      calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt h2le4
        _ = 2 := Real.sqrt_sq (by norm_num)
  have hsqrt_zero : F ![Real.sqrt 2] = 0 := by
    ext i; fin_cases i; simp [F]
  refine ⟨BoxF, BoxJ, x₀, Y, rfl, rfl, ?_, ?_, hF_enc, hJ_enc, hx₀_mem, hY_det,
    hK_eq, hK_sub, hnorm_eq, hnorm_lt, huniq, hsqrt_mem, hsqrt_zero⟩
  · ext <;> norm_num [BoxF, x₀]
  · ext <;> norm_num [BoxJ, I, RealInterval.smul_lo_of_nonneg, RealInterval.smul_hi_of_nonneg]

/-- Sharpness of `krawczyk ⊆ I`: for `F(x) = x^2 + 1` on `I = [1/2, 1]` with `x₀ = 1/2`,
`Y = (1/2)`, `BoxF([x₀]) = [5/4, 5/4]`, `BoxJ(I) = [1, 2]`, the contraction condition
`infNorm = 1/2 < 1` holds, yet `krawczyk BoxF BoxJ x₀ Y I = [-1/8, 1/8] ⊈ [1/2, 1]` and `F` has no
root anywhere. -/
private theorem exists_krawczyk_subset_sharpness_witness :
    let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦ ![x 0 ^ 2 + 1]
    let I : IntervalBox 1 := ⟨![⟨1 / 2, 1, by norm_num⟩]⟩
    ∃ (BoxF : IntervalBox 1 → IntervalBox 1) (BoxJ : IntervalBox 1 → IntervalMatrix 1 1)
      (x₀ : Fin 1 → ℝ) (Y : Matrix (Fin 1) (Fin 1) ℝ),
      x₀ = ![1 / 2] ∧ Y = Matrix.of ![![1 / 2]] ∧
        (BoxF (IntervalBox.point x₀)).coord 0 = ⟨5 / 4, 5 / 4, by norm_num⟩ ∧
        (BoxJ I).entry 0 0 = ⟨1, 2, by norm_num⟩ ∧
        (∀ x : Fin 1 → ℝ, DifferentiableAt ℝ F x) ∧
        IsIntervalEnclosure F BoxF ∧ IsJacobianEnclosureOn F (BoxJ I) I ∧
        I.mem x₀ ∧ Y.det ≠ 0 ∧
        (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm = 1 / 2 ∧
        (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm < 1 ∧
        krawczyk BoxF BoxJ x₀ Y I = ⟨![⟨-1 / 8, 1 / 8, by norm_num⟩]⟩ ∧
        ¬ (krawczyk BoxF BoxJ x₀ Y I ⊆ I) ∧
        ∀ x : Fin 1 → ℝ, F x ≠ 0 := by
  intro F I
  let BoxF : IntervalBox 1 → IntervalBox 1 := fun J ↦
    ⟨![J.coord 0 * J.coord 0 + RealInterval.singleton 1]⟩
  let BoxJ : IntervalBox 1 → IntervalMatrix 1 1 := fun J ↦ ⟨![![(2 : ℝ) • J.coord 0]]⟩
  let x₀ : Fin 1 → ℝ := ![1 / 2]
  let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / 2]]
  have hF_diff : ∀ x : Fin 1 → ℝ, DifferentiableAt ℝ F x := fun x ↦
    (hasFDerivAt_finOne_of_hasDerivAt
      (((hasDerivAt_pow 2 (x 0)).add_const 1))).differentiableAt
  have hF_enc : IsIntervalEnclosure F BoxF := isIntervalEnclosure_finOne fun J x hx0 ↦ by
    simpa [F, BoxF, sq] using RealInterval.mem_add
      (RealInterval.mem_mul hx0 hx0) ((RealInterval.mem_singleton 1 1).mpr rfl)
  have hJ_enc : IsJacobianEnclosureOn F (BoxJ I) I := isJacobianEnclosureOn_finOne fun x hx0 ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * x 0) (x 0) := by
      simpa using (hasDerivAt_pow 2 (x 0)).add_const 1
    dsimp only [F]
    rw [jacobianMatrix_finOne_of_hasDerivAt hd]
    simpa [BoxJ] using RealInterval.mem_smul hx0
  have hx₀_mem : I.mem x₀ := (IntervalBox.mem_def _ _).mpr fun i ↦ by
    fin_cases i; norm_num [I, x₀, RealInterval.mem_def]
  have hY_det : Y.det ≠ 0 := by norm_num [Y]
  have hnorm_eq : (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm = 1 / 2 := by
    refine infNorm_finOne_eq _ (by norm_num) ?_
    norm_num [IntervalMatrix.idSubLeftMul_entry, IntervalMatrix.leftMul_entry, Fin.sum_univ_one,
      RealInterval.absMax_def, RealInterval.smul_lo_of_nonneg, RealInterval.smul_hi_of_nonneg,
      BoxJ, Y, I]
  have hnorm_lt : (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm < 1 := by linarith
  have hK_eq : krawczyk BoxF BoxJ x₀ Y I = ⟨![⟨-1 / 8, 1 / 8, by norm_num⟩]⟩ := by
    ext i <;> (obtain rfl := Fin.eq_zero i; norm_num [krawczyk_coord, Fin.sum_univ_one,
      BoxF, BoxJ, x₀, Y, I, RealInterval.smul_lo_of_nonneg, RealInterval.smul_hi_of_nonneg])
  have hK_not_sub : ¬ (krawczyk BoxF BoxJ x₀ Y I ⊆ I) := by
    rw [hK_eq, IntervalBox.subset_iff]
    intro h
    have h0 := h 0
    norm_num [I] at h0
  have hno_root : ∀ x : Fin 1 → ℝ, F x ≠ 0 := fun x hx ↦ by
    have h0 := congrFun hx 0
    dsimp [F] at h0
    nlinarith [sq_nonneg (x 0)]
  refine ⟨BoxF, BoxJ, x₀, Y, rfl, rfl, ?_, ?_, hF_diff, hF_enc, hJ_enc, hx₀_mem, hY_det,
    hnorm_eq, hnorm_lt, hK_eq, hK_not_sub, hno_root⟩
  · ext <;> norm_num [BoxF, x₀]
  · ext <;> norm_num [BoxJ, I, RealInterval.smul_lo_of_nonneg, RealInterval.smul_hi_of_nonneg]

private noncomputable def negPartInterval (I : RealInterval) : RealInterval :=
  ⟨min 0 I.lo, min 0 I.hi, min_le_min le_rfl I.le⟩

private noncomputable def posPartInterval (I : RealInterval) : RealInterval :=
  ⟨max 0 I.lo, max 0 I.hi, max_le_max le_rfl I.le⟩

private lemma mem_negPartInterval {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    (negPartInterval I).mem (min 0 x) := by
  have hx' := (RealInterval.mem_def _ _).mp hx
  exact (RealInterval.mem_def _ _).mpr ⟨min_le_min le_rfl hx'.1, min_le_min le_rfl hx'.2⟩

private lemma mem_posPartInterval {I : RealInterval} {x : ℝ} (hx : I.mem x) :
    (posPartInterval I).mem (max 0 x) := by
  have hx' := (RealInterval.mem_def _ _).mp hx
  exact (RealInterval.mem_def _ _).mpr ⟨max_le_max le_rfl hx'.1, max_le_max le_rfl hx'.2⟩

private lemma hasDerivAt_zero_of_norm_le_sq {f : ℝ → ℝ} {c : ℝ} (hc0 : f c = 0)
    (hbd : ∀ᶠ s in nhdsWithin c {c}ᶜ, |f s| ≤ |s - c| ^ 2) : HasDerivAt f 0 c := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun s : ℝ ↦ |s - c|)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_nhdsWithin_of_forall fun _ h ↦ h, hbd] with s hne hs
    have hne0 : |s - c| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    rw [slope_def_field, hc0, sub_zero, Real.norm_eq_abs, abs_div]
    calc |f s| / |s - c| ≤ |s - c| ^ 2 / |s - c| := div_le_div_of_nonneg_right hs (abs_nonneg _)
      _ = |s - c| := by rw [sq, mul_div_cancel_right₀ _ hne0]
  · have hcont : Continuous fun s : ℝ ↦ |s - c| :=
      continuous_abs.comp (continuous_id.sub continuous_const)
    have ht : Filter.Tendsto (fun s : ℝ ↦ |s - c|) (nhdsWithin c {c}ᶜ) (nhds |c - c|) :=
      hcont.continuousWithinAt.tendsto
    simpa using ht

private lemma piecewise_hasDerivAt (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        if s < -1 / 2 then -(s + 1 / 2) ^ 2 else if s ≤ 1 / 2 then 0 else (s - 1 / 2) ^ 2)
      (if t < -1 / 2 then -2 * (t + 1 / 2) else if t ≤ 1 / 2 then 0 else 2 * (t - 1 / 2)) t := by
  let f : ℝ → ℝ := fun s ↦
    if s < -1 / 2 then -(s + 1 / 2) ^ 2 else if s ≤ 1 / 2 then 0 else (s - 1 / 2) ^ 2
  change HasDerivAt f _ t
  rcases lt_trichotomy t (-1 / 2) with ht1 | rfl | ht1
  · have hEq : f =ᶠ[nhds t] fun s ↦ -(s + 1 / 2) ^ 2 := by
      filter_upwards [isOpen_Iio.mem_nhds ht1] with s hs
      dsimp only [f]
      rw [ite_eq_left (Set.mem_Iio.mp hs)]
    have hd : HasDerivAt (fun s : ℝ ↦ -(s + 1 / 2) ^ 2) (-2 * (t + 1 / 2)) t := by
      have hd0 := (((hasDerivAt_id t).add_const (1 / 2 : ℝ)).fun_pow 2).fun_neg
      dsimp only [id_eq] at hd0
      convert hd0 using 1
      ring
    rw [ite_eq_left ht1]
    exact hd.congr_of_eventuallyEq hEq
  · rw [ite_eq_right (by norm_num : ¬ (-1 / 2 : ℝ) < -1 / 2),
      ite_eq_left (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    refine hasDerivAt_zero_of_norm_le_sq (by norm_num [f]) ?_
    filter_upwards [nhdsWithin_le_nhds
      (isOpen_Iio.mem_nhds (by norm_num : (-1 / 2 : ℝ) < 1 / 2))] with s hs
    have hlt : s < 1 / 2 := hs
    dsimp only [f]
    split_ifs with h1 h2
    · rw [abs_neg, abs_of_nonneg (sq_nonneg _), sq_abs, show s - (-1 / 2) = s + 1 / 2 by ring]
    · rw [abs_zero]; exact sq_nonneg _
    · linarith
  · rcases lt_trichotomy t (1 / 2) with ht2 | rfl | ht2
    · have hEq : f =ᶠ[nhds t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ht1, ht2⟩] with s hs
        dsimp only [f]
        rw [ite_eq_right (not_lt_of_gt hs.1), ite_eq_left (le_of_lt hs.2)]
      have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
      rw [ite_eq_right (not_lt_of_gt ht1), ite_eq_left (le_of_lt ht2)]
      exact hd.congr_of_eventuallyEq hEq
    · rw [ite_eq_right (by norm_num : ¬ (1 / 2 : ℝ) < -1 / 2),
        ite_eq_left (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2)]
      refine hasDerivAt_zero_of_norm_le_sq (by norm_num [f]) ?_
      filter_upwards [nhdsWithin_le_nhds
        (isOpen_Ioi.mem_nhds (by norm_num : (-1 / 2 : ℝ) < 1 / 2))] with s hs
      have hgt : -1 / 2 < s := hs
      dsimp only [f]
      split_ifs with h1 h2
      · linarith
      · rw [abs_zero]; exact sq_nonneg _
      · rw [abs_of_nonneg (sq_nonneg _), sq_abs]
    · have hEq : f =ᶠ[nhds t] fun s ↦ (s - 1 / 2) ^ 2 := by
        filter_upwards [isOpen_Ioi.mem_nhds ht2] with s hs
        dsimp only [f]
        rw [ite_eq_right (not_lt_of_gt (by linarith [Set.mem_Ioi.mp hs])),
          ite_eq_right (not_le_of_gt (Set.mem_Ioi.mp hs))]
      have hd : HasDerivAt (fun s : ℝ ↦ (s - 1 / 2) ^ 2) (2 * (t - 1 / 2)) t := by
        have hd0 := ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).fun_pow 2
        dsimp only [id_eq] at hd0
        convert hd0 using 1
        ring
      rw [ite_eq_right (not_lt_of_gt (by linarith)), ite_eq_right (not_le_of_gt ht2)]
      exact hd.congr_of_eventuallyEq hEq

/-- Sharpness of `infNorm < 1`: a `C^1` piecewise function on `[-1, 1]` vanishing on
`[-1/2, 1/2]` satisfies `krawczyk BoxF BoxJ ![0] 1 [-1, 1] = [-1, 1] ⊆ [-1, 1]` and
`infNorm = 1`, while having distinct roots `![-1/2]` and `![1/2]` in `[-1, 1]`. -/
private theorem exists_krawczyk_infNorm_sharpness_witness :
    let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦
      ![if x 0 < -1 / 2 then -(x 0 + 1 / 2) ^ 2 else if x 0 ≤ 1 / 2 then 0 else (x 0 - 1 / 2) ^ 2]
    let I : IntervalBox 1 := ⟨![⟨-1, 1, by norm_num⟩]⟩
    ∃ (BoxF : IntervalBox 1 → IntervalBox 1) (BoxJ : IntervalBox 1 → IntervalMatrix 1 1)
      (x₀ : Fin 1 → ℝ) (Y : Matrix (Fin 1) (Fin 1) ℝ),
      x₀ = ![0] ∧ Y = Matrix.of ![![1]] ∧
        (BoxF (IntervalBox.point x₀)).coord 0 = 0 ∧
        (BoxJ I).entry 0 0 = ⟨0, 1, by norm_num⟩ ∧
        ContDiff ℝ 1 F ∧ (∀ x : Fin 1 → ℝ, DifferentiableAt ℝ F x) ∧
        IsIntervalEnclosure F BoxF ∧ IsJacobianEnclosureOn F (BoxJ I) I ∧
        I.mem x₀ ∧ Y.det ≠ 0 ∧
        krawczyk BoxF BoxJ x₀ Y I = I ∧ krawczyk BoxF BoxJ x₀ Y I ⊆ I ∧
        (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm = 1 ∧
        ¬ ((IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm < 1) ∧
        ![-1 / 2] ∈ I.toSet ∧ ![(1 / 2 : ℝ)] ∈ I.toSet ∧
        F ![-1 / 2] = 0 ∧ F ![(1 / 2 : ℝ)] = 0 ∧ ![-1 / 2] ≠ ![(1 / 2 : ℝ)] := by
  intro F I
  let BoxF : IntervalBox 1 → IntervalBox 1 := fun J ↦
    let N := negPartInterval (J.coord 0 + RealInterval.singleton (1 / 2))
    let P := posPartInterval (J.coord 0 - RealInterval.singleton (1 / 2))
    ⟨![-(N * N) + P * P]⟩
  let derivInterval : RealInterval → RealInterval := fun J ↦
    let lo := if J.hi < -1 / 2 then -2 * (J.hi + 1 / 2)
      else if 1 / 2 < J.lo then 2 * (J.lo - 1 / 2) else 0
    let hi := max 0 (max (-2 * (J.lo + 1 / 2)) (2 * (J.hi - 1 / 2)))
    ⟨lo, hi, by
      dsimp only [lo, hi]
      split_ifs with h1 h2
      · exact le_trans (by linarith [J.le]) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (by linarith [J.le]) (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_max_left _ _⟩
  let BoxJ : IntervalBox 1 → IntervalMatrix 1 1 := fun J ↦ ⟨![![derivInterval (J.coord 0)]]⟩
  let x₀ : Fin 1 → ℝ := ![0]
  let Y : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  have hF_diff : ∀ x : Fin 1 → ℝ, DifferentiableAt ℝ F x := fun x ↦
    (hasFDerivAt_finOne_of_hasDerivAt (piecewise_hasDerivAt (x 0))).differentiableAt
  have hF_c1 : ContDiff ℝ 1 F := by
    let f' : ℝ → ℝ := fun t ↦
      if t < -1 / 2 then -2 * (t + 1 / 2) else if t ≤ 1 / 2 then 0 else 2 * (t - 1 / 2)
    have hf'_cont : Continuous f' := by
      refine Continuous.if (fun a ha ↦ ?_) (by fun_prop)
        (Continuous.if (fun a ha ↦ ?_) continuous_const (by fun_prop))
      · have ha' : a = -1 / 2 := frontier_lt_subset_eq continuous_id continuous_const ha
        subst ha'; norm_num
      · have ha' : a = 1 / 2 := frontier_le_subset_eq continuous_id continuous_const ha
        subst ha'; norm_num
    have hF_fderiv : Continuous fun x : Fin 1 → ℝ ↦ fderiv ℝ F x := by
      have hEq : (fun x : Fin 1 → ℝ ↦ fderiv ℝ F x) = fun x ↦
          ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1) |>.smulRight ![f' (x 0)] := by
        ext x
        rw [(hasFDerivAt_finOne_of_hasDerivAt (piecewise_hasDerivAt (x 0))).fderiv]
      rw [hEq]
      refine (ContinuousLinearMap.smulRightL ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1))).continuous.comp ?_
      exact continuous_pi fun i ↦ by
        obtain rfl := Fin.eq_zero i
        exact hf'_cont.comp (continuous_apply 0)
    exact contDiff_one_iff_fderiv.mpr ⟨fun x ↦ hF_diff x, hF_fderiv⟩
  have hF_enc : IsIntervalEnclosure F BoxF := isIntervalEnclosure_finOne fun J x hx0 ↦ by
    have hxN : (negPartInterval (J.coord 0 + RealInterval.singleton (1 / 2))).mem
        (min 0 (x 0 + 1 / 2)) :=
      mem_negPartInterval
        (RealInterval.mem_add hx0 ((RealInterval.mem_singleton (1 / 2) (1 / 2)).mpr rfl))
    have hxP : (posPartInterval (J.coord 0 - RealInterval.singleton (1 / 2))).mem
        (max 0 (x 0 - 1 / 2)) :=
      mem_posPartInterval
        (RealInterval.mem_sub hx0 ((RealInterval.mem_singleton (1 / 2) (1 / 2)).mpr rfl))
    have hval : F x 0 =
        -(min 0 (x 0 + 1 / 2) * min 0 (x 0 + 1 / 2)) +
          max 0 (x 0 - 1 / 2) * max 0 (x 0 - 1 / 2) := by
      dsimp [F]
      split_ifs with h1 h2
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    dsimp only [BoxF]
    let N := negPartInterval (J.coord 0 + RealInterval.singleton (1 / 2))
    let P := posPartInterval (J.coord 0 - RealInterval.singleton (1 / 2))
    change (-(N * N) + P * P).mem (F x 0)
    rw [hval]
    exact RealInterval.mem_add (RealInterval.mem_neg (RealInterval.mem_mul hxN hxN))
      (RealInterval.mem_mul hxP hxP)
  have hJ_enc : IsJacobianEnclosureOn F (BoxJ I) I := isJacobianEnclosureOn_finOne fun x hx0 ↦ by
    dsimp only [F]
    rw [jacobianMatrix_finOne_of_hasDerivAt (piecewise_hasDerivAt (x 0))]
    have hx0' := (RealInterval.mem_def _ _).mp hx0
    dsimp only [BoxJ, derivInterval]
    change (RealInterval.mk _ _ _).mem _
    rw [RealInterval.mem_mk]
    refine ⟨by split_ifs <;> linarith [hx0'.1, hx0'.2], ?_⟩
    split_ifs with h1 h2
    · exact le_trans (by linarith [hx0'.1, hx0'.2]) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_max_left _ _
    · exact le_trans (by linarith [hx0'.1, hx0'.2]) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hx₀_mem : I.mem x₀ := (IntervalBox.mem_def _ _).mpr fun i ↦ by
    obtain rfl := Fin.eq_zero i; norm_num [I, x₀, RealInterval.mem_def]
  have hY_det : Y.det ≠ 0 := by norm_num [Y]
  have hBoxF0 : (BoxF (IntervalBox.point x₀)).coord 0 = 0 := by
    ext <;> norm_num [BoxF, x₀, negPartInterval, posPartInterval]
  have hBoxJI : (BoxJ I).entry 0 0 = ⟨0, 1, by norm_num⟩ := by
    ext <;> norm_num [BoxJ, derivInterval, I]
  have hK_eq : krawczyk BoxF BoxJ x₀ Y I = I := by
    ext i <;> (obtain rfl := Fin.eq_zero i; norm_num [krawczyk_coord, Fin.sum_univ_one,
      hBoxF0, hBoxJI, x₀, Y, I, RealInterval.smul_lo_of_nonneg, RealInterval.smul_hi_of_nonneg])
  have hK_sub : krawczyk BoxF BoxJ x₀ Y I ⊆ I := by rw [hK_eq]; exact IntervalBox.subset_refl I
  have hnorm_eq : (IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm = 1 := by
    refine infNorm_finOne_eq _ zero_le_one ?_
    norm_num [IntervalMatrix.idSubLeftMul_entry, IntervalMatrix.leftMul_entry, Fin.sum_univ_one,
      RealInterval.absMax_def, RealInterval.smul_lo_of_nonneg, RealInterval.smul_hi_of_nonneg,
      hBoxJI, Y]
  have hnorm_nlt : ¬ ((IntervalMatrix.idSubLeftMul Y (BoxJ I)).infNorm < 1) := by linarith
  have hm_mem : ![-1 / 2] ∈ I.toSet := by
    rw [IntervalBox.mem_toSet, IntervalBox.mem_def]
    intro i; fin_cases i; norm_num [I, RealInterval.mem_def]
  have hp_mem : ![(1 / 2 : ℝ)] ∈ I.toSet := by
    rw [IntervalBox.mem_toSet, IntervalBox.mem_def]
    intro i; fin_cases i; norm_num [I, RealInterval.mem_def]
  have hm_zero : F ![-1 / 2] = 0 := by ext i; fin_cases i; norm_num [F]
  have hp_zero : F ![(1 / 2 : ℝ)] = 0 := by ext i; fin_cases i; norm_num [F]
  have hne : (![-1 / 2] : Fin 1 → ℝ) ≠ ![(1 / 2 : ℝ)] := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  exact ⟨BoxF, BoxJ, x₀, Y, rfl, rfl, hBoxF0, hBoxJI, hF_c1, hF_diff, hF_enc, hJ_enc,
    hx₀_mem, hY_det, hK_eq, hK_sub, hnorm_eq, hnorm_nlt, hm_mem, hp_mem, hm_zero, hp_zero, hne⟩

end Witnesses

end PaperLib.IntervalEnclosure
