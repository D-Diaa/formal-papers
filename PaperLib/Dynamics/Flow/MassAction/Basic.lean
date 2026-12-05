module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Mass-Action Chemical Reaction Networks, Stoichiometry, and Symmetry

Foundational definitions for finite chemical reaction networks (`n` species, `m` reactions) under
mass-action kinetics on `Fin n → ℝ`, `Matrix (Fin n) (Fin m) ℝ`, `Submodule ℝ (Fin n → ℝ)`,
`HasDerivAt`, and `ContDiff`, together with species/reaction permutation invariance, Jacobian
calculus, stoichiometric compatibility invariance, Stiemke's theorem, and linear Lyapunov
obstructions. All results are proved under standard Lean axioms.

## Main definitions

- **Networks & stoichiometry**: `PaperLib.MassAction.ReactionNetwork`,
  `PaperLib.MassAction.complexMolecularity`, `stoichMatrixInt`, `stoichMatrix`, `sourceMatrix`,
  `stoichSubspace`, `rank`, `IsTrivialSpecies`, `HasNoTrivialSpecies`, `IsSourceMolecularityLe`,
  `IsTargetMolecularityLe`, `IsQuadratic`, `IsBimolecular`, `IsTrimolecular`, `IsTetramolecular`.
- **Mass-action ODEs & orbits**: `PaperLib.MassAction.posOrthant`,
  `PaperLib.MassAction.nonnegOrthant`, `stoichClass`, `posStoichClass`,
  `PaperLib.MassAction.monomial`, `vectorField`, `IsSolution`, `IsPositiveSolution`,
  `IsNonnegSolution`, `IsPeriodicOrbit`, `IsPositivePeriodicOrbit`, `AdmitsPeriodicOrbit`,
  `IsIsolatedPeriodicOrbit`, `AdmitsIsolatedPeriodicOrbit`, `IsEquilibrium`, `IsPosEquilibrium`,
  `IsDynamicallyNontrivial`.
- **Permutations & Jacobian**: `permuteSpecies`, `permuteReactions`,
  `PaperLib.MassAction.monomialPartial`, `jacobianMatrix`.

## Main results

- **Permutations**: `permuteSpecies_vectorField`, `permuteSpecies_isPeriodicOrbit_iff`,
  `permuteSpecies_isIsolatedPeriodicOrbit_iff`, `permuteReactions_vectorField`,
  `permuteReactions_isPeriodicOrbit_iff`.
- **Smoothness, Jacobian & Stiemke**: `contDiff_vectorField`, `hasFDerivAt_vectorField`,
  `fderiv_vectorField_eq_jacobianMatrix`, `jacobianMatrix_eq_mul_of_mem_posOrthant`,
  `sub_zero_mem_stoichSubspace_of_isSolution`,
  `isDynamicallyNontrivial_iff_range_transpose_inter_nonneg`,
  `not_isPosEquilibrium_of_not_isDynamicallyNontrivial`,
  `not_isPositivePeriodicOrbit_of_not_isDynamicallyNontrivial`.

## References

- M. Feinberg, *Foundations of Chemical Reaction Network Theory*, Springer, 2019,
  `doi:10.1007/978-3-030-03858-8`.
- F. Horn and R. Jackson, *General mass action kinetics*, Archive for Rational Mechanics and
  Analysis (1972), `doi:10.1007/bf00251225`.
- V.-S. Chellaboina, S. P. Bhat, W. M. Haddad, and D. S. Bernstein, *Modeling and analysis of
  mass-action kinetics*, IEEE Control Systems (2009), `doi:10.1109/mcs.2009.932926`.
-/

public section

namespace PaperLib.MassAction
open scoped Matrix Topology

/-! ### Reaction Networks, Stoichiometry, and Molecularity -/

/-- A chemical reaction network on `n` species and `m` reactions. -/
@[ext] structure ReactionNetwork (n m : ℕ) where
  /-- Source complex vector `a_{i, j} = source j i` of reaction `j`. -/
  source : Fin m → Fin n → ℕ
  /-- Target complex vector `a_{i, j} + c_{i, j} = target j i` of reaction `j`. -/
  target : Fin m → Fin n → ℕ

/-- Total molecularity `∑ i, a i` of a complex `a : Fin n → ℕ`. -/
@[expose] def complexMolecularity {n : ℕ} (a : Fin n → ℕ) : ℕ := ∑ i, a i

theorem complexMolecularity_def {n : ℕ} (a : Fin n → ℕ) : complexMolecularity a = ∑ i, a i := rfl

@[simp, grind =] theorem complexMolecularity_zero {n : ℕ} :
    complexMolecularity (0 : Fin n → ℕ) = 0 := by simp [complexMolecularity_def]

namespace ReactionNetwork
section BasicDefs
variable {n m : ℕ} (N : ReactionNetwork n m)

/-- The integer stoichiometric matrix `S_{i, j} = target j i - source j i` of `N`. -/
@[expose] def stoichMatrixInt : Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of fun i j ↦ (N.target j i : ℤ) - (N.source j i : ℤ)

theorem stoichMatrixInt_def :
    N.stoichMatrixInt = Matrix.of fun i j ↦ (N.target j i : ℤ) - (N.source j i : ℤ) := rfl

@[grind =] theorem stoichMatrixInt_apply (i : Fin n) (j : Fin m) :
    N.stoichMatrixInt i j = (N.target j i : ℤ) - (N.source j i : ℤ) := rfl

/-- The real stoichiometric matrix `S_{i, j} = target j i - source j i` of `N`. -/
@[expose] def stoichMatrix : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (N.target j i : ℝ) - (N.source j i : ℝ)

theorem stoichMatrix_def :
    N.stoichMatrix = Matrix.of fun i j ↦ (N.target j i : ℝ) - (N.source j i : ℝ) := rfl

@[grind =] theorem stoichMatrix_apply (i : Fin n) (j : Fin m) :
    N.stoichMatrix i j = (N.target j i : ℝ) - (N.source j i : ℝ) := rfl

theorem stoichMatrix_eq_map_stoichMatrixInt :
    N.stoichMatrix = N.stoichMatrixInt.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [stoichMatrix_apply, stoichMatrixInt_apply]

/-- The real source-complex matrix `A_{i, j} = source j i` of `N`. -/
@[expose] def sourceMatrix : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (N.source j i : ℝ)

theorem sourceMatrix_def : N.sourceMatrix = Matrix.of fun i j ↦ (N.source j i : ℝ) := rfl

@[grind =] theorem sourceMatrix_apply (i : Fin n) (j : Fin m) :
    N.sourceMatrix i j = (N.source j i : ℝ) := rfl

/-- The stoichiometric subspace `S = im(N.stoichMatrix)` inside `Fin n → ℝ`. -/
@[expose] noncomputable def stoichSubspace : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range N.stoichMatrix.mulVecLin

theorem stoichSubspace_def : N.stoichSubspace = LinearMap.range N.stoichMatrix.mulVecLin := rfl

@[grind =] theorem mem_stoichSubspace_iff (v : Fin n → ℝ) :
    v ∈ N.stoichSubspace ↔ ∃ u : Fin m → ℝ, N.stoichMatrix *ᵥ u = v := Iff.rfl

/-- Orthogonality characterization of `N.stoichSubspace`. -/
theorem mem_stoichSubspace_iff_forall_dotProduct_eq_zero (v : Fin n → ℝ) :
    v ∈ N.stoichSubspace ↔ ∀ w : Fin n → ℝ, N.stoichMatrixᵀ *ᵥ w = 0 → w ⬝ᵥ v = 0 := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]; constructor
  · intro h w hw
    let φ : Module.Dual ℝ (Fin n → ℝ) :=
      { toFun := (w ⬝ᵥ ·), map_add' := dotProduct_add w,
        map_smul' := fun c x ↦ dotProduct_smul c w x }
    refine h φ ?_; rw [Submodule.mem_dualAnnihilator]; rintro _ ⟨u, rfl⟩
    change w ⬝ᵥ (N.stoichMatrix *ᵥ u) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hw, zero_dotProduct]
  · intro h φ hφ; rw [Submodule.mem_dualAnnihilator] at hφ
    let w : Fin n → ℝ := fun i ↦ φ (Pi.single i 1)
    have hφ_eq (x : Fin n → ℝ) : φ x = w ⬝ᵥ x := by
      conv_lhs => rw [show x = ∑ i, x i • Pi.single i (1 : ℝ) by
        ext i; simp [Finset.sum_apply, Pi.single_apply]]
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, w]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hφ_eq v]; refine h w (funext fun j ↦ ?_)
    have hj : φ (N.stoichMatrix *ᵥ Pi.single j 1) = 0 := hφ _ ⟨Pi.single j 1, rfl⟩
    rw [hφ_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hj
    simpa [dotProduct, Pi.single_apply] using hj

/-- The stoichiometric rank `r = dim(N.stoichSubspace)` of `N`. -/
@[expose] noncomputable def rank : ℕ := Module.finrank ℝ N.stoichSubspace

theorem rank_def : N.rank = Module.finrank ℝ N.stoichSubspace := rfl

theorem rank_le_n : N.rank ≤ n :=
  (Submodule.finrank_le N.stoichSubspace).trans (Module.finrank_fin_fun ℝ).le

theorem rank_le_m : N.rank ≤ m :=
  (LinearMap.finrank_range_le N.stoichMatrix.mulVecLin).trans (Module.finrank_fin_fun ℝ).le

/-- Species `i` is trivial if its net stoichiometry vanishes in every reaction. -/
@[expose] def IsTrivialSpecies (i : Fin n) : Prop := ∀ j, N.target j i = N.source j i

theorem isTrivialSpecies_def (i : Fin n) :
    N.IsTrivialSpecies i = ∀ j, N.target j i = N.source j i := rfl

@[grind =] theorem isTrivialSpecies_iff (i : Fin n) :
    N.IsTrivialSpecies i ↔ ∀ j, N.target j i = N.source j i := Iff.rfl

theorem isTrivialSpecies_iff_stoichMatrix_eq_zero (i : Fin n) :
    N.IsTrivialSpecies i ↔ ∀ j, N.stoichMatrix i j = 0 := by
  simp [isTrivialSpecies_iff, stoichMatrix_apply, sub_eq_zero, Nat.cast_inj]

/-- A network has no trivial species if every species changes in at least one reaction. -/
@[expose] def HasNoTrivialSpecies : Prop := ∀ i, ¬ N.IsTrivialSpecies i

theorem hasNoTrivialSpecies_def : N.HasNoTrivialSpecies = ∀ i, ¬ N.IsTrivialSpecies i := rfl

@[grind =] theorem hasNoTrivialSpecies_iff :
    N.HasNoTrivialSpecies ↔ ∀ i, ¬ N.IsTrivialSpecies i := Iff.rfl

/-- Every reaction of `N` has source molecularity at most `d`. -/
@[expose] def IsSourceMolecularityLe (d : ℕ) : Prop := ∀ j, complexMolecularity (N.source j) ≤ d

theorem isSourceMolecularityLe_def (d : ℕ) :
    N.IsSourceMolecularityLe d = ∀ j, complexMolecularity (N.source j) ≤ d := rfl

@[grind =] theorem isSourceMolecularityLe_iff (d : ℕ) :
    N.IsSourceMolecularityLe d ↔ ∀ j, complexMolecularity (N.source j) ≤ d := Iff.rfl

/-- Every reaction of `N` has target molecularity at most `d`. -/
@[expose] def IsTargetMolecularityLe (d : ℕ) : Prop := ∀ j, complexMolecularity (N.target j) ≤ d

theorem isTargetMolecularityLe_def (d : ℕ) :
    N.IsTargetMolecularityLe d = ∀ j, complexMolecularity (N.target j) ≤ d := rfl

@[grind =] theorem isTargetMolecularityLe_iff (d : ℕ) :
    N.IsTargetMolecularityLe d ↔ ∀ j, complexMolecularity (N.target j) ≤ d := Iff.rfl

/-- A network is quadratic if every reaction has source molecularity at most `2`. -/
@[expose] def IsQuadratic : Prop := N.IsSourceMolecularityLe 2

theorem isQuadratic_def : N.IsQuadratic = N.IsSourceMolecularityLe 2 := rfl

@[simp, grind =] theorem isQuadratic_iff : N.IsQuadratic ↔ N.IsSourceMolecularityLe 2 := Iff.rfl

/-- A network is bimolecular if every source and target complex has molecularity at most `2`. -/
@[expose] def IsBimolecular : Prop := N.IsSourceMolecularityLe 2 ∧ N.IsTargetMolecularityLe 2

theorem isBimolecular_def :
    N.IsBimolecular = (N.IsSourceMolecularityLe 2 ∧ N.IsTargetMolecularityLe 2) := rfl

@[grind =] theorem isBimolecular_iff :
    N.IsBimolecular ↔ N.IsSourceMolecularityLe 2 ∧ N.IsTargetMolecularityLe 2 := Iff.rfl

theorem IsBimolecular.isQuadratic {N : ReactionNetwork n m} (h : N.IsBimolecular) :
    N.IsQuadratic := h.1

/-- A network is trimolecular if every source and target complex has molecularity at most `3`. -/
@[expose] def IsTrimolecular : Prop := N.IsSourceMolecularityLe 3 ∧ N.IsTargetMolecularityLe 3

theorem isTrimolecular_def :
    N.IsTrimolecular = (N.IsSourceMolecularityLe 3 ∧ N.IsTargetMolecularityLe 3) := rfl

@[grind =] theorem isTrimolecular_iff :
    N.IsTrimolecular ↔ N.IsSourceMolecularityLe 3 ∧ N.IsTargetMolecularityLe 3 := Iff.rfl

theorem IsBimolecular.isTrimolecular {N : ReactionNetwork n m} (h : N.IsBimolecular) :
    N.IsTrimolecular := ⟨fun j ↦ (h.1 j).trans (by decide), fun j ↦ (h.2 j).trans (by decide)⟩

/-- A network is tetramolecular if every source and target complex has molecularity at most `4`. -/
@[expose] def IsTetramolecular : Prop := N.IsSourceMolecularityLe 4 ∧ N.IsTargetMolecularityLe 4

theorem isTetramolecular_def :
    N.IsTetramolecular = (N.IsSourceMolecularityLe 4 ∧ N.IsTargetMolecularityLe 4) := rfl

@[grind =] theorem isTetramolecular_iff :
    N.IsTetramolecular ↔ N.IsSourceMolecularityLe 4 ∧ N.IsTargetMolecularityLe 4 := Iff.rfl

theorem IsTrimolecular.isTetramolecular {N : ReactionNetwork n m} (h : N.IsTrimolecular) :
    N.IsTetramolecular := ⟨fun j ↦ (h.1 j).trans (by decide), fun j ↦ (h.2 j).trans (by decide)⟩
end BasicDefs
end ReactionNetwork

/-! ### Orthants, Stoichiometric Classes, Vector Field, Equilibria, and Periodic Orbits -/

section DynamicsDefs
variable {n m : ℕ}

/-- The strictly positive orthant `ℝ_{> 0}^n` in `Fin n → ℝ`. -/
@[expose] def posOrthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 < x i}

theorem posOrthant_def (n : ℕ) : posOrthant n = {x | ∀ i, 0 < x i} := rfl

@[grind =] theorem mem_posOrthant_iff (x : Fin n → ℝ) :
    x ∈ posOrthant n ↔ ∀ i, 0 < x i := Iff.rfl

theorem isOpen_posOrthant (n : ℕ) : IsOpen (posOrthant n) := by
  rw [show posOrthant n = ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ x i) ⁻¹' Set.Ioi 0 by
    ext x; simp [mem_posOrthant_iff]]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

/-- The nonnegative orthant `ℝ_{≥ 0}^n` in `Fin n → ℝ`. -/
@[expose] def nonnegOrthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

theorem nonnegOrthant_def (n : ℕ) : nonnegOrthant n = {x | ∀ i, 0 ≤ x i} := rfl

@[grind =] theorem mem_nonnegOrthant_iff (x : Fin n → ℝ) :
    x ∈ nonnegOrthant n ↔ ∀ i, 0 ≤ x i := Iff.rfl

theorem posOrthant_subset_nonnegOrthant (n : ℕ) : posOrthant n ⊆ nonnegOrthant n :=
  fun _ hx i ↦ (hx i).le

theorem isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) := by
  rw [show nonnegOrthant n = ⋂ i : Fin n, (fun x : Fin n → ℝ ↦ x i) ⁻¹' Set.Ici 0 by
    ext x; simp [mem_nonnegOrthant_iff]]
  exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)

/-- Mass-action monomial `∏ i, x i ^ a i` associated with a complex `a : Fin n → ℕ`. -/
@[expose] def monomial (a : Fin n → ℕ) (x : Fin n → ℝ) : ℝ := ∏ i, x i ^ a i

theorem monomial_def (a : Fin n → ℕ) (x : Fin n → ℝ) : monomial a x = ∏ i, x i ^ a i := rfl

@[simp, grind =] theorem monomial_zero (x : Fin n → ℝ) : monomial (0 : Fin n → ℕ) x = 1 := by
  simp [monomial_def]

theorem monomial_pos_of_mem_posOrthant {a : Fin n → ℕ} {x : Fin n → ℝ}
    (hx : x ∈ posOrthant n) : 0 < monomial a x := Finset.prod_pos fun i _ ↦ pow_pos (hx i) _

theorem monomial_nonneg_of_mem_nonnegOrthant {a : Fin n → ℕ} {x : Fin n → ℝ}
    (hx : x ∈ nonnegOrthant n) : 0 ≤ monomial a x :=
  Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _

theorem monomial_eq_zero_iff (a : Fin n → ℕ) (x : Fin n → ℝ) :
    monomial a x = 0 ↔ ∃ i, x i = 0 ∧ 0 < a i := by
  rw [monomial_def, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨i, _, hi⟩ ↦ ?_, fun ⟨i, hxi, hai⟩ ↦ ⟨i, Finset.mem_univ i, by simp [hxi, hai.ne']⟩⟩
  rcases pow_eq_zero_iff'.mp hi with ⟨hxi, hai⟩; exact ⟨i, hxi, Nat.pos_of_ne_zero hai⟩

namespace ReactionNetwork
variable (N : ReactionNetwork n m)

/-- The nonnegative stoichiometric compatibility class `(x₀ + S) ∩ ℝ_{≥ 0}^n`. -/
@[expose] def stoichClass (x₀ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ nonnegOrthant n | x - x₀ ∈ N.stoichSubspace}

theorem stoichClass_def (x₀ : Fin n → ℝ) :
    N.stoichClass x₀ = {x ∈ nonnegOrthant n | x - x₀ ∈ N.stoichSubspace} := rfl

@[grind =] theorem mem_stoichClass_iff (x₀ x : Fin n → ℝ) :
    x ∈ N.stoichClass x₀ ↔ x ∈ nonnegOrthant n ∧ x - x₀ ∈ N.stoichSubspace := Iff.rfl

/-- The positive stoichiometric compatibility class `(x₀ + S) ∩ ℝ_{> 0}^n`. -/
@[expose] def posStoichClass (x₀ : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ posOrthant n | x - x₀ ∈ N.stoichSubspace}

theorem posStoichClass_def (x₀ : Fin n → ℝ) :
    N.posStoichClass x₀ = {x ∈ posOrthant n | x - x₀ ∈ N.stoichSubspace} := rfl

@[grind =] theorem mem_posStoichClass_iff (x₀ x : Fin n → ℝ) :
    x ∈ N.posStoichClass x₀ ↔ x ∈ posOrthant n ∧ x - x₀ ∈ N.stoichSubspace := Iff.rfl

theorem posStoichClass_subset_stoichClass (x₀ : Fin n → ℝ) :
    N.posStoichClass x₀ ⊆ N.stoichClass x₀ :=
  fun _ hx ↦ ⟨posOrthant_subset_nonnegOrthant n hx.1, hx.2⟩

/-- The mass-action vector field `f_κ(x) = S *ᵥ (j ↦ κ j * x^{a_{\cdot, j}})` of `N`. -/
@[expose] def vectorField (κ : Fin m → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ∑ j, N.stoichMatrix i j * (κ j * monomial (N.source j) x)

theorem vectorField_def (κ : Fin m → ℝ) :
    N.vectorField κ = fun x i ↦ ∑ j, N.stoichMatrix i j * (κ j * monomial (N.source j) x) := rfl

@[grind =] theorem vectorField_apply (κ : Fin m → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    N.vectorField κ x i = ∑ j, N.stoichMatrix i j * (κ j * monomial (N.source j) x) := rfl

theorem vectorField_eq_mulVec (κ : Fin m → ℝ) (x : Fin n → ℝ) :
    N.vectorField κ x = N.stoichMatrix *ᵥ (fun j ↦ κ j * monomial (N.source j) x) := by
  ext i; simp [vectorField_apply, Matrix.mulVec, dotProduct]

theorem vectorField_mem_stoichSubspace (κ : Fin m → ℝ) (x : Fin n → ℝ) :
    N.vectorField κ x ∈ N.stoichSubspace := ⟨_, (N.vectorField_eq_mulVec κ x).symm⟩

/-- A global solution `γ : ℝ → Fin n → ℝ` of `γ' = N.vectorField κ γ`. -/
@[expose] def IsSolution (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) : Prop :=
  ∀ t, HasDerivAt γ (N.vectorField κ (γ t)) t

theorem isSolution_def (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) :
    N.IsSolution κ γ = ∀ t, HasDerivAt γ (N.vectorField κ (γ t)) t := rfl

@[grind =] theorem isSolution_iff (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) :
    N.IsSolution κ γ ↔ ∀ t, HasDerivAt γ (N.vectorField κ (γ t)) t := Iff.rfl

/-- A global solution remaining strictly in `posOrthant n`. -/
@[expose] def IsPositiveSolution (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) : Prop :=
  N.IsSolution κ γ ∧ ∀ t, γ t ∈ posOrthant n

theorem isPositiveSolution_def (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) :
    N.IsPositiveSolution κ γ = (N.IsSolution κ γ ∧ ∀ t, γ t ∈ posOrthant n) := rfl

@[grind =] theorem isPositiveSolution_iff (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) :
    N.IsPositiveSolution κ γ ↔ N.IsSolution κ γ ∧ ∀ t, γ t ∈ posOrthant n := Iff.rfl

/-- A global solution remaining in `nonnegOrthant n`. -/
@[expose] def IsNonnegSolution (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) : Prop :=
  N.IsSolution κ γ ∧ ∀ t, γ t ∈ nonnegOrthant n

theorem isNonnegSolution_def (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) :
    N.IsNonnegSolution κ γ = (N.IsSolution κ γ ∧ ∀ t, γ t ∈ nonnegOrthant n) := rfl

@[grind =] theorem isNonnegSolution_iff (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) :
    N.IsNonnegSolution κ γ ↔ N.IsSolution κ γ ∧ ∀ t, γ t ∈ nonnegOrthant n := Iff.rfl

theorem IsPositiveSolution.isNonnegSolution {N : ReactionNetwork n m} {κ : Fin m → ℝ}
    {γ : ℝ → Fin n → ℝ} (h : N.IsPositiveSolution κ γ) : N.IsNonnegSolution κ γ :=
  ⟨h.1, fun t ↦ posOrthant_subset_nonnegOrthant n (h.2 t)⟩

/-- A nonconstant periodic solution of the mass-action ODE in `nonnegOrthant n`. -/
@[expose] def IsPeriodicOrbit (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) : Prop :=
  N.IsNonnegSolution κ γ ∧ (∃ T > 0, Function.Periodic γ T) ∧ ¬ ∃ c, ∀ t, γ t = c

theorem isPeriodicOrbit_def (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) : N.IsPeriodicOrbit κ γ =
    (N.IsNonnegSolution κ γ ∧ (∃ T > 0, Function.Periodic γ T) ∧ ¬ ∃ c, ∀ t, γ t = c) := rfl

@[grind =] theorem isPeriodicOrbit_iff (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) :
    N.IsPeriodicOrbit κ γ ↔
      N.IsNonnegSolution κ γ ∧ (∃ T > 0, Function.Periodic γ T) ∧ ¬ ∃ c, ∀ t, γ t = c := Iff.rfl

/-- A nonconstant periodic solution of the mass-action ODE in `posOrthant n`. -/
@[expose] def IsPositivePeriodicOrbit (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) : Prop :=
  N.IsPositiveSolution κ γ ∧ (∃ T > 0, Function.Periodic γ T) ∧ ¬ ∃ c, ∀ t, γ t = c

theorem isPositivePeriodicOrbit_def (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) :
    N.IsPositivePeriodicOrbit κ γ =
      (N.IsPositiveSolution κ γ ∧ (∃ T > 0, Function.Periodic γ T) ∧ ¬ ∃ c, ∀ t, γ t = c) := rfl

@[grind =] theorem isPositivePeriodicOrbit_iff (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) :
    N.IsPositivePeriodicOrbit κ γ ↔
      N.IsPositiveSolution κ γ ∧ (∃ T > 0, Function.Periodic γ T) ∧ ¬ ∃ c, ∀ t, γ t = c := Iff.rfl

theorem IsPositivePeriodicOrbit.isPeriodicOrbit {N : ReactionNetwork n m} {κ : Fin m → ℝ}
    {γ : ℝ → Fin n → ℝ} (h : N.IsPositivePeriodicOrbit κ γ) : N.IsPeriodicOrbit κ γ :=
  ⟨h.1.isNonnegSolution, h.2⟩

/-- `N` admits a periodic orbit for some positive rate vector `κ`. -/
@[expose] def AdmitsPeriodicOrbit : Prop :=
  ∃ κ : Fin m → ℝ, (∀ j, 0 < κ j) ∧ ∃ γ, N.IsPeriodicOrbit κ γ

theorem admitsPeriodicOrbit_def :
    N.AdmitsPeriodicOrbit = ∃ κ : Fin m → ℝ, (∀ j, 0 < κ j) ∧ ∃ γ, N.IsPeriodicOrbit κ γ := rfl

@[grind =] theorem admitsPeriodicOrbit_iff :
    N.AdmitsPeriodicOrbit ↔ ∃ κ : Fin m → ℝ, (∀ j, 0 < κ j) ∧ ∃ γ, N.IsPeriodicOrbit κ γ :=
  Iff.rfl

/-- A periodic orbit `γ` isolated within `N.stoichClass (γ 0)`. -/
@[expose] def IsIsolatedPeriodicOrbit (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) : Prop :=
  N.IsPeriodicOrbit κ γ ∧ ∃ ε > 0, ∀ γ', N.IsPeriodicOrbit κ γ' →
    (∀ t, γ' t ∈ N.stoichClass (γ 0)) → (∃ t₀, ‖γ' t₀ - γ 0‖ < ε) → Set.range γ' = Set.range γ

theorem isIsolatedPeriodicOrbit_def (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) :
    N.IsIsolatedPeriodicOrbit κ γ = (N.IsPeriodicOrbit κ γ ∧ ∃ ε > 0, ∀ γ',
      N.IsPeriodicOrbit κ γ' → (∀ t, γ' t ∈ N.stoichClass (γ 0)) →
        (∃ t₀, ‖γ' t₀ - γ 0‖ < ε) → Set.range γ' = Set.range γ) := rfl

@[grind =] theorem isIsolatedPeriodicOrbit_iff (κ : Fin m → ℝ) (γ : ℝ → Fin n → ℝ) :
    N.IsIsolatedPeriodicOrbit κ γ ↔ N.IsPeriodicOrbit κ γ ∧ ∃ ε > 0, ∀ γ',
      N.IsPeriodicOrbit κ γ' → (∀ t, γ' t ∈ N.stoichClass (γ 0)) →
        (∃ t₀, ‖γ' t₀ - γ 0‖ < ε) → Set.range γ' = Set.range γ := Iff.rfl

/-- `N` admits an isolated periodic orbit for some positive rate vector `κ`. -/
@[expose] def AdmitsIsolatedPeriodicOrbit : Prop :=
  ∃ κ : Fin m → ℝ, (∀ j, 0 < κ j) ∧ ∃ γ, N.IsIsolatedPeriodicOrbit κ γ

theorem admitsIsolatedPeriodicOrbit_def : N.AdmitsIsolatedPeriodicOrbit =
    ∃ κ : Fin m → ℝ, (∀ j, 0 < κ j) ∧ ∃ γ, N.IsIsolatedPeriodicOrbit κ γ := rfl

@[grind =] theorem admitsIsolatedPeriodicOrbit_iff : N.AdmitsIsolatedPeriodicOrbit ↔
    ∃ κ : Fin m → ℝ, (∀ j, 0 < κ j) ∧ ∃ γ, N.IsIsolatedPeriodicOrbit κ γ := Iff.rfl

theorem AdmitsIsolatedPeriodicOrbit.admitsPeriodicOrbit {N : ReactionNetwork n m}
    (h : N.AdmitsIsolatedPeriodicOrbit) : N.AdmitsPeriodicOrbit :=
  let ⟨κ, hκ, γ, hγ⟩ := h; ⟨κ, hκ, γ, hγ.1⟩

/-- Equilibrium condition `N.vectorField κ x = 0`. -/
@[expose] def IsEquilibrium (κ : Fin m → ℝ) (x : Fin n → ℝ) : Prop := N.vectorField κ x = 0

theorem isEquilibrium_def (κ : Fin m → ℝ) (x : Fin n → ℝ) :
    N.IsEquilibrium κ x = (N.vectorField κ x = 0) := rfl

@[simp, grind =] theorem isEquilibrium_iff (κ : Fin m → ℝ) (x : Fin n → ℝ) :
    N.IsEquilibrium κ x ↔ N.vectorField κ x = 0 := Iff.rfl

/-- Positive equilibrium condition `x ∈ posOrthant n ∧ N.IsEquilibrium κ x`. -/
@[expose] def IsPosEquilibrium (κ : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ posOrthant n ∧ N.IsEquilibrium κ x

theorem isPosEquilibrium_def (κ : Fin m → ℝ) (x : Fin n → ℝ) :
    N.IsPosEquilibrium κ x = (x ∈ posOrthant n ∧ N.IsEquilibrium κ x) := rfl

@[grind =] theorem isPosEquilibrium_iff (κ : Fin m → ℝ) (x : Fin n → ℝ) :
    N.IsPosEquilibrium κ x ↔ x ∈ posOrthant n ∧ N.IsEquilibrium κ x := Iff.rfl

/-- A network is dynamically nontrivial if `ker(N.stoichMatrix)` contains a positive vector. -/
@[expose] def IsDynamicallyNontrivial : Prop :=
  ∃ u : Fin m → ℝ, (∀ j, 0 < u j) ∧ N.stoichMatrix *ᵥ u = 0

theorem isDynamicallyNontrivial_def :
    N.IsDynamicallyNontrivial = ∃ u : Fin m → ℝ, (∀ j, 0 < u j) ∧ N.stoichMatrix *ᵥ u = 0 := rfl

@[grind =] theorem isDynamicallyNontrivial_iff :
    N.IsDynamicallyNontrivial ↔ ∃ u : Fin m → ℝ, (∀ j, 0 < u j) ∧ N.stoichMatrix *ᵥ u = 0 :=
  Iff.rfl
end ReactionNetwork
end DynamicsDefs

/-! ### Species and Reaction Permutations -/

namespace ReactionNetwork
section Permutations
variable {n m : ℕ} (N : ReactionNetwork n m)

/-- Relabel the species of `N` by a permutation `σ : Equiv.Perm (Fin n)`. -/
@[expose] def permuteSpecies (σ : Equiv.Perm (Fin n)) : ReactionNetwork n m where
  source j i := N.source j (σ.symm i)
  target j i := N.target j (σ.symm i)

@[simp, grind =] theorem permuteSpecies_source (σ : Equiv.Perm (Fin n)) (j : Fin m) (i : Fin n) :
    (N.permuteSpecies σ).source j i = N.source j (σ.symm i) := rfl

@[simp, grind =] theorem permuteSpecies_target (σ : Equiv.Perm (Fin n)) (j : Fin m) (i : Fin n) :
    (N.permuteSpecies σ).target j i = N.target j (σ.symm i) := rfl

@[simp] theorem permuteSpecies_stoichMatrix (σ : Equiv.Perm (Fin n)) :
    (N.permuteSpecies σ).stoichMatrix = N.stoichMatrix.submatrix σ.symm id := by
  ext i j; simp [stoichMatrix_apply]

@[simp] theorem permuteSpecies_id : N.permuteSpecies 1 = N := by ext j i <;> rfl

theorem permuteSpecies_mul (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    N.permuteSpecies (σ₁ * σ₂) = (N.permuteSpecies σ₂).permuteSpecies σ₁ := by ext j i <;> rfl

private theorem permuteSpecies_symm_self (σ : Equiv.Perm (Fin n)) :
    (N.permuteSpecies σ).permuteSpecies σ.symm = N := by ext j i <;> simp

/-- Species permutation commutes with the mass-action vector field. -/
theorem permuteSpecies_vectorField (σ : Equiv.Perm (Fin n)) (κ : Fin m → ℝ) (x : Fin n → ℝ) :
    (N.permuteSpecies σ).vectorField κ (x ∘ σ.symm) = (N.vectorField κ x) ∘ σ.symm := by
  ext i; simp only [vectorField_apply, permuteSpecies_stoichMatrix, Matrix.submatrix_apply, id_eq,
    Function.comp_apply, monomial_def]
  simp_rw [fun j ↦ show ∏ k, x (σ.symm k) ^ (N.permuteSpecies σ).source j k =
    ∏ k, x k ^ N.source j k from σ.symm.prod_comp fun k ↦ x k ^ N.source j k]

private theorem norm_comp_perm {n : ℕ} (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ‖x ∘ σ‖ = ‖x‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ norm_le_pi_norm x (σ i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (x ∘ σ))).mpr fun i ↦ by
      simpa using norm_le_pi_norm (x ∘ σ) (σ.symm i))

@[simp] theorem permuteSpecies_rank (σ : Equiv.Perm (Fin n)) :
    (N.permuteSpecies σ).rank = N.rank := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := (· ∘ σ.symm), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := (· ∘ σ), left_inv := fun x ↦ funext fun i ↦ by simp,
      right_inv := fun x ↦ funext fun i ↦ by simp }
  have hsub : (N.permuteSpecies σ).stoichSubspace = N.stoichSubspace.map e.toLinearMap := by
    ext v; simp only [mem_stoichSubspace_iff, Submodule.mem_map]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨N.stoichMatrix *ᵥ u, ⟨u, rfl⟩,
        hu ▸ funext fun i ↦ by simp [e, Matrix.mulVec, dotProduct]⟩,
      fun ⟨_, ⟨u, rfl⟩, hw⟩ ↦ ⟨u, hw ▸ funext fun i ↦ by simp [e, Matrix.mulVec, dotProduct]⟩⟩
  rw [rank_def, rank_def, hsub]; exact e.finrank_map_eq N.stoichSubspace

theorem permuteSpecies_isSourceMolecularityLe (σ : Equiv.Perm (Fin n)) (d : ℕ) :
    (N.permuteSpecies σ).IsSourceMolecularityLe d ↔ N.IsSourceMolecularityLe d :=
  forall_congr' fun j ↦ by
    simp only [complexMolecularity_def, permuteSpecies_source]; rw [σ.symm.sum_comp]

theorem permuteSpecies_isTargetMolecularityLe (σ : Equiv.Perm (Fin n)) (d : ℕ) :
    (N.permuteSpecies σ).IsTargetMolecularityLe d ↔ N.IsTargetMolecularityLe d :=
  forall_congr' fun j ↦ by
    simp only [complexMolecularity_def, permuteSpecies_target]; rw [σ.symm.sum_comp]

theorem permuteSpecies_isQuadratic (σ : Equiv.Perm (Fin n)) :
    (N.permuteSpecies σ).IsQuadratic ↔ N.IsQuadratic := N.permuteSpecies_isSourceMolecularityLe σ 2

theorem permuteSpecies_isBimolecular (σ : Equiv.Perm (Fin n)) :
    (N.permuteSpecies σ).IsBimolecular ↔ N.IsBimolecular := by
  simp only [isBimolecular_iff, permuteSpecies_isSourceMolecularityLe,
    permuteSpecies_isTargetMolecularityLe]

theorem permuteSpecies_isTrimolecular (σ : Equiv.Perm (Fin n)) :
    (N.permuteSpecies σ).IsTrimolecular ↔ N.IsTrimolecular := by
  simp only [isTrimolecular_iff, permuteSpecies_isSourceMolecularityLe,
    permuteSpecies_isTargetMolecularityLe]

theorem permuteSpecies_isTetramolecular (σ : Equiv.Perm (Fin n)) :
    (N.permuteSpecies σ).IsTetramolecular ↔ N.IsTetramolecular := by
  simp only [isTetramolecular_iff, permuteSpecies_isSourceMolecularityLe,
    permuteSpecies_isTargetMolecularityLe]

theorem permuteSpecies_hasNoTrivialSpecies (σ : Equiv.Perm (Fin n)) :
    (N.permuteSpecies σ).HasNoTrivialSpecies ↔ N.HasNoTrivialSpecies := by
  simp only [hasNoTrivialSpecies_iff, isTrivialSpecies_iff, permuteSpecies_target,
    permuteSpecies_source]
  exact ⟨fun h i hj ↦ h (σ i) (fun j ↦ by simpa using hj j),
    fun h i hj ↦ h (σ.symm i) hj⟩

theorem permuteSpecies_isDynamicallyNontrivial (σ : Equiv.Perm (Fin n)) :
    (N.permuteSpecies σ).IsDynamicallyNontrivial ↔ N.IsDynamicallyNontrivial :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ funext fun i ↦ by simpa [Matrix.mulVec, dotProduct] using congrFun h (σ i),
     fun h ↦ funext fun i ↦ by simpa [Matrix.mulVec, dotProduct] using congrFun h (σ.symm i)⟩

/-- Transport of mass-action solutions under species permutation. -/
theorem permuteSpecies_isSolution_iff (σ : Equiv.Perm (Fin n)) (κ : Fin m → ℝ)
    (γ : ℝ → Fin n → ℝ) :
    (N.permuteSpecies σ).IsSolution κ (fun t ↦ γ t ∘ σ.symm) ↔ N.IsSolution κ γ := by
  simp only [isSolution_iff]; constructor <;> intro h t <;> rw [hasDerivAt_pi] <;> intro i
  · have hi := (hasDerivAt_pi.mp (h t)) (σ i)
    have hvf := congrFun (N.permuteSpecies_vectorField σ κ (γ t)) (σ i)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hvf hi; rwa [← hvf]
  · have hi := (hasDerivAt_pi.mp (h t)) (σ.symm i)
    have hvf := congrFun (N.permuteSpecies_vectorField σ κ (γ t)) i
    change HasDerivAt (fun x ↦ γ x (σ.symm i))
      ((N.permuteSpecies σ).vectorField κ (γ t ∘ σ.symm) i) t
    rw [hvf]; exact hi

private theorem permuteSpecies_isPeriodicOrbit {N : ReactionNetwork n m} (σ : Equiv.Perm (Fin n))
    {κ : Fin m → ℝ} {γ : ℝ → Fin n → ℝ} (h : N.IsPeriodicOrbit κ γ) :
    (N.permuteSpecies σ).IsPeriodicOrbit κ (fun t ↦ γ t ∘ σ.symm) := by
  obtain ⟨T, hT, hper⟩ := h.2.1
  refine ⟨⟨(N.permuteSpecies_isSolution_iff σ κ γ).mpr h.1.1, fun t i ↦ h.1.2 t (σ.symm i)⟩,
    ⟨T, hT, fun t ↦ funext fun i ↦ congrFun (hper t) (σ.symm i)⟩,
    fun ⟨c, hc⟩ ↦ h.2.2 ⟨c ∘ σ, fun t ↦ funext fun i ↦ by simpa using congrFun (hc t) (σ i)⟩⟩

theorem permuteSpecies_isPeriodicOrbit_iff (σ : Equiv.Perm (Fin n)) (κ : Fin m → ℝ)
    (γ : ℝ → Fin n → ℝ) :
    (N.permuteSpecies σ).IsPeriodicOrbit κ (fun t ↦ γ t ∘ σ.symm) ↔ N.IsPeriodicOrbit κ γ := by
  refine ⟨fun h ↦ ?_, permuteSpecies_isPeriodicOrbit σ⟩
  have h1 := permuteSpecies_isPeriodicOrbit σ.symm h
  rw [N.permuteSpecies_symm_self σ] at h1; convert h1 using 2 with t; ext i; simp

private theorem permuteSpecies_isIsolatedPeriodicOrbit {N : ReactionNetwork n m}
    (σ : Equiv.Perm (Fin n)) {κ : Fin m → ℝ} {γ : ℝ → Fin n → ℝ}
    (h : N.IsIsolatedPeriodicOrbit κ γ) :
    (N.permuteSpecies σ).IsIsolatedPeriodicOrbit κ (fun t ↦ γ t ∘ σ.symm) := by
  obtain ⟨ε, hε, hiso⟩ := h.2
  refine ⟨permuteSpecies_isPeriodicOrbit σ h.1, ε, hε, fun γ' hγ' hclass ⟨t₀, ht₀⟩ ↦ ?_⟩
  have hγ'_inv : N.IsPeriodicOrbit κ (fun t ↦ γ' t ∘ σ) := by
    have h1 := permuteSpecies_isPeriodicOrbit σ.symm hγ'
    simpa [N.permuteSpecies_symm_self σ] using h1
  have hclass_inv : ∀ t, (γ' t ∘ σ) ∈ N.stoichClass (γ 0) := fun t ↦
    let ⟨u, hu⟩ := (hclass t).2
    ⟨fun i ↦ by simpa using (hclass t).1 (σ i), u, funext fun i ↦ by
      simpa [Matrix.mulVec, dotProduct] using congrFun hu (σ i)⟩
  have hnorm_inv : ‖(γ' t₀ ∘ σ) - γ 0‖ < ε := by
    rwa [← norm_comp_perm (γ' t₀ - (γ 0 ∘ σ.symm)) σ, show (γ' t₀ - (γ 0 ∘ σ.symm)) ∘ σ =
      (γ' t₀ ∘ σ) - γ 0 by ext i; simp] at ht₀
  have hrng := hiso (fun t ↦ γ' t ∘ σ) hγ'_inv hclass_inv ⟨t₀, hnorm_inv⟩
  ext x; constructor
  · rintro ⟨t, rfl⟩; obtain ⟨s, hs⟩ : γ' t ∘ σ ∈ Set.range γ := hrng ▸ ⟨t, rfl⟩
    exact ⟨s, funext fun i ↦ by simpa using congrFun hs (σ.symm i)⟩
  · rintro ⟨s, rfl⟩; obtain ⟨t, ht⟩ : γ s ∈ Set.range (fun t ↦ γ' t ∘ σ) := hrng.symm ▸ ⟨s, rfl⟩
    exact ⟨t, funext fun i ↦ by simpa using congrFun ht (σ.symm i)⟩

theorem permuteSpecies_isIsolatedPeriodicOrbit_iff (σ : Equiv.Perm (Fin n)) (κ : Fin m → ℝ)
    (γ : ℝ → Fin n → ℝ) :
    (N.permuteSpecies σ).IsIsolatedPeriodicOrbit κ (fun t ↦ γ t ∘ σ.symm) ↔
      N.IsIsolatedPeriodicOrbit κ γ := by
  refine ⟨fun h ↦ ?_, permuteSpecies_isIsolatedPeriodicOrbit σ⟩
  have h1 := permuteSpecies_isIsolatedPeriodicOrbit σ.symm h
  rw [N.permuteSpecies_symm_self σ] at h1; convert h1 using 2 with t; ext i; simp

theorem permuteSpecies_admitsPeriodicOrbit_iff (σ : Equiv.Perm (Fin n)) :
    (N.permuteSpecies σ).AdmitsPeriodicOrbit ↔ N.AdmitsPeriodicOrbit :=
  exists_congr fun κ ↦ and_congr_right fun _ ↦ ⟨fun ⟨γ, hγ⟩ ↦
    ⟨fun t ↦ γ t ∘ σ, (N.permuteSpecies_isPeriodicOrbit_iff σ κ _).mp
      (by convert hγ using 2 with t; ext i; simp)⟩,
    fun ⟨γ, hγ⟩ ↦ ⟨fun t ↦ γ t ∘ σ.symm, (N.permuteSpecies_isPeriodicOrbit_iff σ κ γ).mpr hγ⟩⟩

theorem permuteSpecies_admitsIsolatedPeriodicOrbit_iff (σ : Equiv.Perm (Fin n)) :
    (N.permuteSpecies σ).AdmitsIsolatedPeriodicOrbit ↔ N.AdmitsIsolatedPeriodicOrbit :=
  exists_congr fun κ ↦ and_congr_right fun _ ↦ ⟨fun ⟨γ, hγ⟩ ↦
    ⟨fun t ↦ γ t ∘ σ, (N.permuteSpecies_isIsolatedPeriodicOrbit_iff σ κ _).mp
      (by convert hγ using 2 with t; ext i; simp)⟩,
    fun ⟨γ, hγ⟩ ↦
      ⟨fun t ↦ γ t ∘ σ.symm, (N.permuteSpecies_isIsolatedPeriodicOrbit_iff σ κ γ).mpr hγ⟩⟩

/-- Relabel the reactions of `N` by a permutation `τ : Equiv.Perm (Fin m)`. -/
@[expose] def permuteReactions (τ : Equiv.Perm (Fin m)) : ReactionNetwork n m where
  source j := N.source (τ.symm j)
  target j := N.target (τ.symm j)

@[simp, grind =] theorem permuteReactions_source (τ : Equiv.Perm (Fin m)) (j : Fin m) :
    (N.permuteReactions τ).source j = N.source (τ.symm j) := rfl

@[simp, grind =] theorem permuteReactions_target (τ : Equiv.Perm (Fin m)) (j : Fin m) :
    (N.permuteReactions τ).target j = N.target (τ.symm j) := rfl

@[simp] theorem permuteReactions_stoichMatrix (τ : Equiv.Perm (Fin m)) :
    (N.permuteReactions τ).stoichMatrix = N.stoichMatrix.submatrix id τ.symm := by
  ext i j; simp [stoichMatrix_apply]

@[simp] theorem permuteReactions_id : N.permuteReactions 1 = N := by ext j i <;> rfl

theorem permuteReactions_mul (τ₁ τ₂ : Equiv.Perm (Fin m)) :
    N.permuteReactions (τ₁ * τ₂) = (N.permuteReactions τ₂).permuteReactions τ₁ := by ext j i <;> rfl

/-- Reaction permutation preserves the mass-action vector field when rates are permuted. -/
theorem permuteReactions_vectorField (τ : Equiv.Perm (Fin m)) (κ : Fin m → ℝ) (x : Fin n → ℝ) :
    (N.permuteReactions τ).vectorField (κ ∘ τ.symm) x = N.vectorField κ x := by
  ext i; simp only [vectorField_apply, permuteReactions_stoichMatrix, Matrix.submatrix_apply,
    id_eq, Function.comp_apply, permuteReactions_source]
  exact τ.symm.sum_comp fun j ↦ N.stoichMatrix i j * (κ j * monomial (N.source j) x)

@[simp] theorem permuteReactions_stoichSubspace (τ : Equiv.Perm (Fin m)) :
    (N.permuteReactions τ).stoichSubspace = N.stoichSubspace := by
  ext v; simp only [mem_stoichSubspace_iff]; exact
    ⟨fun ⟨u, hu⟩ ↦ ⟨u ∘ τ, hu ▸ funext fun i ↦ by simpa [Matrix.mulVec, dotProduct] using
      (τ.symm.sum_comp fun j ↦ N.stoichMatrix i j * u (τ j)).symm⟩,
     fun ⟨u, hu⟩ ↦ ⟨u ∘ τ.symm, hu ▸ funext fun i ↦ by
      simpa [Matrix.mulVec, dotProduct] using τ.symm.sum_comp fun j ↦ N.stoichMatrix i j * u j⟩⟩

@[simp] theorem permuteReactions_rank (τ : Equiv.Perm (Fin m)) :
    (N.permuteReactions τ).rank = N.rank := by
  rw [rank_def, rank_def, N.permuteReactions_stoichSubspace τ]

theorem permuteReactions_isSourceMolecularityLe (τ : Equiv.Perm (Fin m)) (d : ℕ) :
    (N.permuteReactions τ).IsSourceMolecularityLe d ↔ N.IsSourceMolecularityLe d :=
  ⟨fun h j ↦ by simpa using h (τ j), fun h j ↦ h (τ.symm j)⟩

theorem permuteReactions_isTargetMolecularityLe (τ : Equiv.Perm (Fin m)) (d : ℕ) :
    (N.permuteReactions τ).IsTargetMolecularityLe d ↔ N.IsTargetMolecularityLe d :=
  ⟨fun h j ↦ by simpa using h (τ j), fun h j ↦ h (τ.symm j)⟩

theorem permuteReactions_isQuadratic (τ : Equiv.Perm (Fin m)) :
    (N.permuteReactions τ).IsQuadratic ↔ N.IsQuadratic :=
  N.permuteReactions_isSourceMolecularityLe τ 2

theorem permuteReactions_isBimolecular (τ : Equiv.Perm (Fin m)) :
    (N.permuteReactions τ).IsBimolecular ↔ N.IsBimolecular := by
  simp only [isBimolecular_iff, permuteReactions_isSourceMolecularityLe,
    permuteReactions_isTargetMolecularityLe]

theorem permuteReactions_isTrimolecular (τ : Equiv.Perm (Fin m)) :
    (N.permuteReactions τ).IsTrimolecular ↔ N.IsTrimolecular := by
  simp only [isTrimolecular_iff, permuteReactions_isSourceMolecularityLe,
    permuteReactions_isTargetMolecularityLe]

theorem permuteReactions_isTetramolecular (τ : Equiv.Perm (Fin m)) :
    (N.permuteReactions τ).IsTetramolecular ↔ N.IsTetramolecular := by
  simp only [isTetramolecular_iff, permuteReactions_isSourceMolecularityLe,
    permuteReactions_isTargetMolecularityLe]

theorem permuteReactions_hasNoTrivialSpecies (τ : Equiv.Perm (Fin m)) :
    (N.permuteReactions τ).HasNoTrivialSpecies ↔ N.HasNoTrivialSpecies := by
  simp only [hasNoTrivialSpecies_iff, isTrivialSpecies_iff, permuteReactions_target,
    permuteReactions_source]
  exact forall_congr' fun _ ↦ not_congr ⟨fun h j ↦ by simpa using h (τ j), fun h j ↦ h (τ.symm j)⟩

theorem permuteReactions_isDynamicallyNontrivial (τ : Equiv.Perm (Fin m)) :
    (N.permuteReactions τ).IsDynamicallyNontrivial ↔ N.IsDynamicallyNontrivial := by
  constructor
  · rintro ⟨u, hu, hSu⟩; refine ⟨u ∘ τ, fun j ↦ hu (τ j), funext fun i ↦ ?_⟩
    have hi := congrFun hSu i
    simp only [Matrix.mulVec, dotProduct, permuteReactions_stoichMatrix, Matrix.submatrix_apply,
      id_eq, Pi.zero_apply] at hi
    have hsum := τ.symm.sum_comp fun j ↦ N.stoichMatrix i j * u (τ j)
    simp only [Equiv.apply_symm_apply] at hsum
    simpa [Matrix.mulVec, dotProduct] using hsum.symm.trans hi
  · rintro ⟨u, hu, hSu⟩; exact ⟨u ∘ τ.symm, fun j ↦ hu (τ.symm j), funext fun i ↦ by
      have hi := congrFun hSu i; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      simpa [Matrix.mulVec, dotProduct] using
        (τ.symm.sum_comp fun j ↦ N.stoichMatrix i j * u j).trans hi⟩

theorem permuteReactions_isSolution_iff (τ : Equiv.Perm (Fin m)) (κ : Fin m → ℝ)
    (γ : ℝ → Fin n → ℝ) :
    (N.permuteReactions τ).IsSolution (κ ∘ τ.symm) γ ↔ N.IsSolution κ γ := by
  simp [isSolution_iff, N.permuteReactions_vectorField]

theorem permuteReactions_isPeriodicOrbit_iff (τ : Equiv.Perm (Fin m)) (κ : Fin m → ℝ)
    (γ : ℝ → Fin n → ℝ) :
    (N.permuteReactions τ).IsPeriodicOrbit (κ ∘ τ.symm) γ ↔ N.IsPeriodicOrbit κ γ := by
  rw [isPeriodicOrbit_iff, isPeriodicOrbit_iff, isNonnegSolution_iff, isNonnegSolution_iff,
    permuteReactions_isSolution_iff]

theorem permuteReactions_isIsolatedPeriodicOrbit_iff (τ : Equiv.Perm (Fin m)) (κ : Fin m → ℝ)
    (γ : ℝ → Fin n → ℝ) :
    (N.permuteReactions τ).IsIsolatedPeriodicOrbit (κ ∘ τ.symm) γ ↔
      N.IsIsolatedPeriodicOrbit κ γ := by
  simp only [isIsolatedPeriodicOrbit_iff, permuteReactions_isPeriodicOrbit_iff, stoichClass_def,
    permuteReactions_stoichSubspace]

theorem permuteReactions_admitsPeriodicOrbit_iff (τ : Equiv.Perm (Fin m)) :
    (N.permuteReactions τ).AdmitsPeriodicOrbit ↔ N.AdmitsPeriodicOrbit :=
  ⟨fun ⟨κ, hκ, γ, hγ⟩ ↦ ⟨κ ∘ τ, fun j ↦ hκ (τ j), γ,
    (N.permuteReactions_isPeriodicOrbit_iff τ (κ ∘ τ) γ).mp (by convert hγ using 2; ext j; simp)⟩,
   fun ⟨κ, hκ, γ, hγ⟩ ↦
     ⟨κ ∘ τ.symm, fun j ↦ hκ (τ.symm j), γ, (N.permuteReactions_isPeriodicOrbit_iff τ κ γ).mpr hγ⟩⟩

theorem permuteReactions_admitsIsolatedPeriodicOrbit_iff (τ : Equiv.Perm (Fin m)) :
    (N.permuteReactions τ).AdmitsIsolatedPeriodicOrbit ↔ N.AdmitsIsolatedPeriodicOrbit :=
  ⟨fun ⟨κ, hκ, γ, hγ⟩ ↦ ⟨κ ∘ τ, fun j ↦ hκ (τ j), γ,
    (N.permuteReactions_isIsolatedPeriodicOrbit_iff τ (κ ∘ τ) γ).mp
      (by convert hγ using 2; ext j; simp)⟩,
   fun ⟨κ, hκ, γ, hγ⟩ ↦ ⟨κ ∘ τ.symm, fun j ↦ hκ (τ.symm j), γ,
     (N.permuteReactions_isIsolatedPeriodicOrbit_iff τ κ γ).mpr hγ⟩⟩
end Permutations
end ReactionNetwork

/-! ### Smoothness, Fréchet Derivative, and Jacobian Matrix -/

section Calculus
variable {n m : ℕ}

/-- Coordinate partial derivative `∂_{x_k} (∏ i, x i ^ a i)` of a mass-action monomial. -/
@[expose] def monomialPartial (a : Fin n → ℕ) (k : Fin n) (x : Fin n → ℝ) : ℝ :=
  (a k : ℝ) * x k ^ (a k - 1) * ∏ j ∈ Finset.univ.erase k, x j ^ a j

theorem monomialPartial_def (a : Fin n → ℕ) (k : Fin n) (x : Fin n → ℝ) : monomialPartial a k x =
    (a k : ℝ) * x k ^ (a k - 1) * ∏ j ∈ Finset.univ.erase k, x j ^ a j := rfl

theorem monomialPartial_eq_of_mem_posOrthant {a : Fin n → ℕ} (k : Fin n) {x : Fin n → ℝ}
    (hx : x ∈ posOrthant n) : monomialPartial a k x = monomial a x * (a k : ℝ) / x k := by
  rw [monomialPartial_def, monomial_def]; cases hk : a k with
  | zero => simp
  | succ c =>
    have hmul : x k ^ c * x k * ∏ j ∈ Finset.univ.erase k, x j ^ a j = ∏ j, x j ^ a j := by
      rw [mul_comm (x k ^ c) (x k), ← pow_succ', ← hk,
        Finset.mul_prod_erase Finset.univ (fun j ↦ x j ^ a j) (Finset.mem_univ k)]
    refine eq_div_of_mul_eq (hx k).ne' ?_
    rw [Nat.add_sub_cancel, show ((↑(c + 1) : ℝ) * x k ^ c * ∏ j ∈ Finset.univ.erase k, x j ^ a j) *
      x k = (↑(c + 1) : ℝ) * (x k ^ c * x k * ∏ j ∈ Finset.univ.erase k, x j ^ a j) by ring,
      hmul, mul_comm]

theorem contDiff_monomial (a : Fin n → ℕ) : ContDiff ℝ ⊤ (monomial a) := by
  change ContDiff ℝ ⊤ (fun x : Fin n → ℝ ↦ ∏ i ∈ Finset.univ, (fun y : Fin n → ℝ ↦ y i ^ a i) x)
  exact contDiff_prod fun i _ ↦ (contDiff_pi.mp contDiff_id i).pow (a i)

private theorem hasFDerivAt_monomial_aux (a : Fin n → ℕ) (x : Fin n → ℝ) :
    HasFDerivAt (monomial a) (∑ k : Fin n, monomialPartial a k x •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k) x := by
  have hprod (s : Finset (Fin n)) :
      HasFDerivAt (fun y : Fin n → ℝ ↦ ∏ k ∈ s, y k ^ a k)
        (∑ k ∈ s, ((a k : ℝ) * x k ^ (a k - 1) * ∏ j ∈ s.erase k, x j ^ a j) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k) x := by
    induction s using Finset.induction_on with
    | empty => simpa using hasFDerivAt_const (1 : ℝ) x
    | @insert k s hks ih =>
      have hk : HasFDerivAt (fun y : Fin n → ℝ ↦ y k ^ a k) (((a k : ℝ) * x k ^ (a k - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k) x := by
        simpa [nsmul_eq_mul, smul_smul] using
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt).pow (a k)
      have hmul := hk.mul ih; simp_rw [Finset.prod_insert hks]
      refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sum_apply,
        ContinuousLinearMap.proj_apply, Finset.sum_insert hks, Finset.erase_insert hks]
      have hsum : ∑ i ∈ s, x k ^ a k * (((↑(a i) : ℝ) * x i ^ (a i - 1) *
            ∏ j ∈ s.erase i, x j ^ a j) * v i) =
          ∑ i ∈ s, ((↑(a i) : ℝ) * x i ^ (a i - 1) *
            ∏ j ∈ (insert k s).erase i, x j ^ a j) * v i := Finset.sum_congr rfl fun i hi ↦ by
        have hne : k ≠ i := fun h ↦ hks (h ▸ hi)
        rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [hks])]; ring
      rw [Finset.mul_sum, hsum]; ring
  exact hprod Finset.univ

namespace ReactionNetwork
variable (N : ReactionNetwork n m)

/-- The `n × n` Jacobian matrix `J(x)_{i, k} = ∂(f_κ)_i / ∂x_k` of `N.vectorField κ` at `x`. -/
@[expose] def jacobianMatrix (κ : Fin m → ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k ↦ ∑ j, N.stoichMatrix i j * (κ j * monomialPartial (N.source j) k x)

theorem jacobianMatrix_def (κ : Fin m → ℝ) (x : Fin n → ℝ) : N.jacobianMatrix κ x =
    Matrix.of fun i k ↦ ∑ j, N.stoichMatrix i j * (κ j * monomialPartial (N.source j) k x) := rfl

@[grind =] theorem jacobianMatrix_apply (κ : Fin m → ℝ) (x : Fin n → ℝ) (i k : Fin n) :
    N.jacobianMatrix κ x i k =
      ∑ j, N.stoichMatrix i j * (κ j * monomialPartial (N.source j) k x) := rfl

/-- The mass-action vector field is `C^∞` on `Fin n → ℝ`. -/
theorem contDiff_vectorField (κ : Fin m → ℝ) : ContDiff ℝ ⊤ (N.vectorField κ) :=
  contDiff_pi' fun _ ↦ ContDiff.sum fun j _ ↦
    contDiff_const.mul (contDiff_const.mul (contDiff_monomial (N.source j)))

/-- Exact Fréchet derivative of `N.vectorField κ` at `x : Fin n → ℝ`. -/
theorem hasFDerivAt_vectorField (κ : Fin m → ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (N.vectorField κ) (N.jacobianMatrix κ x).mulVecLin.toContinuousLinearMap x := by
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  have hterm (j : Fin m) (_ : j ∈ Finset.univ) :
      HasFDerivAt (fun y : Fin n → ℝ ↦ N.stoichMatrix i j * (κ j * monomial (N.source j) y))
        ((N.stoichMatrix i j * κ j) • ∑ k : Fin n, monomialPartial (N.source j) k x •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k) x := by
    simpa [mul_assoc, smul_smul] using
      ((hasFDerivAt_monomial_aux (N.source j) x).const_mul (κ j)).const_mul (N.stoichMatrix i j)
  refine (HasFDerivAt.fun_sum hterm).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_comp,
    LinearMap.coe_toContinuousLinearMap', Function.comp_apply, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, jacobianMatrix_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

theorem fderiv_vectorField_eq_jacobianMatrix (κ : Fin m → ℝ) (x : Fin n → ℝ) :
    fderiv ℝ (N.vectorField κ) x = (N.jacobianMatrix κ x).mulVecLin.toContinuousLinearMap :=
  (N.hasFDerivAt_vectorField κ x).fderiv

theorem fderiv_vectorField_apply (κ : Fin m → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ (N.vectorField κ) x v = N.jacobianMatrix κ x *ᵥ v := by
  rw [N.fderiv_vectorField_eq_jacobianMatrix κ x]; rfl

theorem jacobianMatrix_apply_of_mem_posOrthant (κ : Fin m → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ posOrthant n) (i k : Fin n) :
    N.jacobianMatrix κ x i k =
      (∑ j, N.stoichMatrix i j * (κ j * monomial (N.source j) x) * (N.source j k : ℝ)) / x k := by
  simp only [jacobianMatrix_apply, monomialPartial_eq_of_mem_posOrthant k hx, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Matrix factorization `J(x) = S * diag(κ_j x^{a_j}) * Aᵀ * diag(x_k⁻¹)` on `posOrthant n`. -/
theorem jacobianMatrix_eq_mul_of_mem_posOrthant (κ : Fin m → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ posOrthant n) :
    N.jacobianMatrix κ x =
      N.stoichMatrix * Matrix.diagonal (fun j ↦ κ j * monomial (N.source j) x) *
        N.sourceMatrixᵀ * Matrix.diagonal (fun k ↦ (x k)⁻¹) := by
  ext i k; rw [N.jacobianMatrix_apply_of_mem_posOrthant κ hx i k]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, sourceMatrix_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, div_eq_mul_inv]
end ReactionNetwork
end Calculus

/-! ### Stoichiometric Invariance, Stiemke's Theorem, and Lyapunov Obstruction -/

namespace ReactionNetwork
section InvarianceAndStiemke
variable {n m : ℕ} (N : ReactionNetwork n m)

/-- Every solution `γ` of a mass-action ODE remains in `γ 0 + N.stoichSubspace`. -/
theorem sub_zero_mem_stoichSubspace_of_isSolution {κ : Fin m → ℝ} {γ : ℝ → Fin n → ℝ}
    (hγ : N.IsSolution κ γ) (t : ℝ) : γ t - γ 0 ∈ N.stoichSubspace := by
  rw [N.mem_stoichSubspace_iff_forall_dotProduct_eq_zero]; intro w hw
  have hg_deriv (s : ℝ) : HasDerivAt (fun r ↦ w ⬝ᵥ γ r) 0 s := by
    have hcomp := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((hasDerivAt_pi.mp (hγ s)) i).const_mul (w i)
    have hzero : ∑ i, w i * N.vectorField κ (γ s) i = 0 := by
      change w ⬝ᵥ N.vectorField κ (γ s) = 0
      rw [N.vectorField_eq_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hw,
        zero_dotProduct]
    rw [hzero] at hcomp; exact hcomp
  rw [dotProduct_sub]; exact sub_eq_zero.mpr (is_const_of_deriv_eq_zero
    (fun s ↦ (hg_deriv s).differentiableAt) (fun s ↦ (hg_deriv s).deriv) t 0)

theorem mem_stoichClass_of_isNonnegSolution {κ : Fin m → ℝ} {γ : ℝ → Fin n → ℝ}
    (hγ : N.IsNonnegSolution κ γ) (t : ℝ) : γ t ∈ N.stoichClass (γ 0) :=
  ⟨hγ.2 t, N.sub_zero_mem_stoichSubspace_of_isSolution hγ.1 t⟩

theorem mem_posStoichClass_of_isPositiveSolution {κ : Fin m → ℝ} {γ : ℝ → Fin n → ℝ}
    (hγ : N.IsPositiveSolution κ γ) (t : ℝ) : γ t ∈ N.posStoichClass (γ 0) :=
  ⟨hγ.2 t, N.sub_zero_mem_stoichSubspace_of_isSolution hγ.1 t⟩

theorem apply_eq_const_of_isTrivialSpecies {κ : Fin m → ℝ} {γ : ℝ → Fin n → ℝ}
    (hγ : N.IsSolution κ γ) {i : Fin n} (hi : N.IsTrivialSpecies i) (t : ℝ) : γ t i = γ 0 i := by
  have hderiv (s : ℝ) : HasDerivAt (fun r ↦ γ r i) 0 s := by
    have hs := (hasDerivAt_pi.mp (hγ s)) i; rw [vectorField_apply] at hs
    simpa [stoichMatrix_apply, (N.isTrivialSpecies_iff i).mp hi] using hs
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- **Stiemke's theorem for chemical reaction networks**: `ker(S) ∩ ℝ_{> 0}^m ≠ ∅` iff
`im(Sᵀ) ∩ ℝ_{≥ 0}^n = {0}`. -/
theorem isDynamicallyNontrivial_iff_range_transpose_inter_nonneg : N.IsDynamicallyNontrivial ↔
    ∀ w : Fin n → ℝ, (∀ j, 0 ≤ (N.stoichMatrixᵀ *ᵥ w) j) → N.stoichMatrixᵀ *ᵥ w = 0 := by
  constructor
  · rintro ⟨u, hu, hSu⟩ w hw
    have hsum : ∑ j, u j * (N.stoichMatrixᵀ *ᵥ w) j = 0 := by
      change u ⬝ᵥ (N.stoichMatrixᵀ *ᵥ w) = 0
      rw [dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hSu,
        dotProduct_zero]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hu j).le (hw j)).mp hsum
    ext j; exact (mul_eq_zero.mp (hterm j (Finset.mem_univ j))).resolve_left (hu j).ne'
  · intro h
    obtain ⟨u, hu, h_orth⟩ :=
      (LinearMap.range N.stoichMatrixᵀ.mulVecLin).exists_pos_dotProduct_eq_zero_iff.mpr
        fun y ⟨w, hw⟩ h0 ↦ by
          have hw_eq : N.stoichMatrixᵀ *ᵥ w = y := hw
          rw [← hw_eq]
          exact h w fun j ↦ hw_eq.symm ▸ h0 j
    refine ⟨u, hu, ?_⟩
    ext i
    have hi := h_orth (N.stoichMatrixᵀ *ᵥ Pi.single i 1) ⟨Pi.single i 1, rfl⟩
    rw [dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec] at hi
    simpa [dotProduct, Pi.single_apply] using hi

omit N in
private theorem exists_lyapunov_covector {N : ReactionNetwork n m}
    (h : ¬ N.IsDynamicallyNontrivial) :
    ∃ w : Fin n → ℝ, (∀ j, 0 ≤ (N.stoichMatrixᵀ *ᵥ w) j) ∧
      ∃ j₀, 0 < (N.stoichMatrixᵀ *ᵥ w) j₀ := by
  rw [N.isDynamicallyNontrivial_iff_range_transpose_inter_nonneg] at h; push Not at h
  rcases h with ⟨w, hw0, hne⟩
  have hj₀ : ∃ j₀, (N.stoichMatrixᵀ *ᵥ w) j₀ ≠ 0 := by by_contra! hall; exact hne (funext hall)
  rcases hj₀ with ⟨j₀, hj₀⟩; exact ⟨w, hw0, j₀, lt_of_le_of_ne (hw0 j₀) hj₀.symm⟩

/-- **Linear Lyapunov obstruction (equilibria)**: a dynamically trivial network with positive
rate constants admits no positive equilibrium. -/
theorem not_isPosEquilibrium_of_not_isDynamicallyNontrivial
    {N : ReactionNetwork n m} (h : ¬ N.IsDynamicallyNontrivial) {κ : Fin m → ℝ}
    (hκ : ∀ j, 0 < κ j) {x : Fin n → ℝ} : ¬ N.IsPosEquilibrium κ x := by
  rintro ⟨hx, heq⟩; obtain ⟨w, hw0, j₀, hj₀⟩ := exists_lyapunov_covector h
  have hsum0 : ∑ j, (N.stoichMatrixᵀ *ᵥ w) j * (κ j * monomial (N.source j) x) = 0 := by
    have hdot : w ⬝ᵥ N.vectorField κ x = 0 := by rw [heq, dotProduct_zero]
    rwa [N.vectorField_eq_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hdot
  exact (Finset.sum_pos' (fun j _ ↦ mul_nonneg (hw0 j)
    (mul_nonneg (hκ j).le (monomial_pos_of_mem_posOrthant hx).le))
    ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (mul_pos (hκ j₀) (monomial_pos_of_mem_posOrthant hx))⟩).ne'
    hsum0

/-- **Linear Lyapunov obstruction (positive periodic orbits)**: a dynamically trivial network with
positive rate constants admits no positive periodic orbit. -/
theorem not_isPositivePeriodicOrbit_of_not_isDynamicallyNontrivial
    {N : ReactionNetwork n m} (h : ¬ N.IsDynamicallyNontrivial) {κ : Fin m → ℝ}
    (hκ : ∀ j, 0 < κ j) {γ : ℝ → Fin n → ℝ} : ¬ N.IsPositivePeriodicOrbit κ γ := by
  rintro ⟨⟨hsol, hpos⟩, ⟨T, hT, hper⟩, _⟩; obtain ⟨w, hw0, j₀, hj₀⟩ := exists_lyapunov_covector h
  have hL_deriv (t : ℝ) : HasDerivAt (fun s ↦ w ⬝ᵥ γ s)
      (∑ j, (N.stoichMatrixᵀ *ᵥ w) j * (κ j * monomial (N.source j) (γ t))) t := by
    have hc := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((hasDerivAt_pi.mp (hsol t)) i).const_mul (w i)
    have hrew : ∑ i, w i * N.vectorField κ (γ t) i =
        ∑ j, (N.stoichMatrixᵀ *ᵥ w) j * (κ j * monomial (N.source j) (γ t)) := by
      change w ⬝ᵥ N.vectorField κ (γ t) = _
      rw [N.vectorField_eq_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; rfl
    rw [hrew] at hc; exact hc
  have hL_pos (t : ℝ) :
      0 < ∑ j, (N.stoichMatrixᵀ *ᵥ w) j * (κ j * monomial (N.source j) (γ t)) :=
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (hw0 j)
      (mul_nonneg (hκ j).le (monomial_pos_of_mem_posOrthant (hpos t)).le))
      ⟨j₀, Finset.mem_univ j₀,
        mul_pos hj₀ (mul_pos (hκ j₀) (monomial_pos_of_mem_posOrthant (hpos t)))⟩
  have heq : w ⬝ᵥ γ T = w ⬝ᵥ γ 0 := by simp [show γ T = γ 0 from by simpa using hper 0]
  exact (strictMono_of_hasDerivAt_pos hL_deriv hL_pos hT).ne heq.symm
end InvarianceAndStiemke
end ReactionNetwork
end PaperLib.MassAction
