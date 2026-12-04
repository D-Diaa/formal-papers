/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P4.VectorSchwartz
public import TauCeti.Analysis.Fourier.Torus.Smooth
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Vector-Valued Smooth Functions on the Torus `𝕋ᵈ` (`𝒮(𝕋ᵈ, E)`)

This module defines the locally convex topological vector space `VectorTorusSmooth d E`
(`𝒮(𝕋ᵈ, E) = C^∞(𝕋ᵈ, E)`) of smooth functions on the unit torus `UnitAddTorus (Fin d)` valued in
a Hausdorff locally convex `ℂ`-vector space `E`, endowed with its canonical seminorm family
`sup_{x ∈ 𝕋ᵈ} q (∂^α f(x))`, and proves Theorem C.5.1.30(1)–(3) for `𝒮(𝕋ᵈ, E)`:
locally convex Hausdorff structure, completeness when `E` is complete, Fréchet structure when `E`
is Fréchet, continuous partial differentiation `partialDerivCLM`, and non-vacuity witnesses.

## Main declarations

* `LocallyConvex.VectorTorusSmooth`, `LocallyConvex.VectorTorusSmooth.toTorusFun`
* `LocallyConvex.VectorTorusSmooth.seminorm`, `LocallyConvex.VectorTorusSmooth.withSeminorms`,
  `LocallyConvex.VectorTorusSmooth.instT2Space`,
  `LocallyConvex.VectorTorusSmooth.instCompleteSpace`,
  `LocallyConvex.VectorTorusSmooth.isFrechetSpace`,
  `LocallyConvex.VectorTorusSmooth.partialDerivCLM`
* `LocallyConvex.VectorTorusSmooth.const`, `LocallyConvex.vectorTorusSmooth_frechet_witness`

## Source correspondence

Corresponds to Theorem C.5.1.30(1)–(3) for `𝒮(𝕋ᵈ, E)` in Section C.5.1.
-/

@[expose] public section

open Filter Set Topology Bornology
open scoped BigOperators ComplexOrder NNReal Pointwise Topology Uniformity

namespace LocallyConvex

section VectorTorusSmoothSpace

/-- A **vector-valued smooth function on the unit torus `𝕋ᵈ = UnitAddTorus (Fin d)`** valued in a
locally convex `ℂ`-vector space `E` (`VectorTorusSmooth d E`, written `𝒮(𝕋ᵈ, E)` or `C^∞(𝕋ᵈ, E)`):
a `ℤᵈ`-periodic smooth family of continuous functions `deriv α : (Fin d → ℝ) → E` linked by strong
coordinate partial derivatives `∂_j (deriv α) = deriv (α + Pi.single j 1)`. -/
structure VectorTorusSmooth (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [TopologicalSpace E] where
  /-- The `α`-th partial derivative of the lift to `ℝᵈ`. -/
  deriv : (Fin d → ℕ) → (Fin d → ℝ) → E
  /-- Each partial derivative is continuous on `ℝᵈ`. -/
  continuous_deriv : ∀ α : Fin d → ℕ, Continuous (deriv α)
  /-- Each partial derivative is `ℤᵈ`-periodic on `ℝᵈ`. -/
  periodic_deriv : ∀ (α : Fin d → ℕ) (m : Fin d → ℤ) (x : Fin d → ℝ),
    deriv α (x + fun i ↦ (m i : ℝ)) = deriv α x
  /-- Coordinate partial derivative relation `∂_j (∂^α f) = ∂^{α + e_j} f`. -/
  hasPartialDeriv : ∀ (α : Fin d → ℕ) (j : Fin d) (x : Fin d → ℝ),
    HasRealPartialDerivAt j (deriv α) (deriv (α + Pi.single j 1) x) x

namespace VectorTorusSmooth

section Algebraic

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [TopologicalSpace E]

/-- Extensionality for `VectorTorusSmooth` via the derivative jet. -/
@[ext] theorem ext_deriv {f g : VectorTorusSmooth d E} (h : f.deriv = g.deriv) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact h

/-- In a Hausdorff space, two smooth torus functions are equal iff their `0`-th derivatives
agree on `ℝᵈ`. -/
theorem ext [T2Space E] {f g : VectorTorusSmooth d E} (h : ∀ x, f.deriv 0 x = g.deriv 0 x) :
    f = g :=
  ext_deriv (eq_deriv_of_deriv_zero_eq f.hasPartialDeriv g.hasPartialDeriv (funext h))

/-- Descent of a `VectorTorusSmooth d E` to a continuous function `UnitAddTorus (Fin d) → E`. -/
noncomputable def toTorusFun (f : VectorTorusSmooth d E) : UnitAddTorus (Fin d) → E :=
  Classical.choose (TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq
    (f.continuous_deriv 0) (fun m x ↦ f.periodic_deriv 0 m x))

/-- Continuity of `toTorusFun f`. -/
theorem continuous_toTorusFun (f : VectorTorusSmooth d E) : Continuous f.toTorusFun :=
  (Classical.choose_spec (TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq
    (f.continuous_deriv 0) (fun m x ↦ f.periodic_deriv 0 m x))).1

/-- Lift identity: `f.toTorusFun (fun i ↦ (x i : UnitAddCircle)) = f.deriv 0 x`. -/
@[simp] theorem toTorusFun_coe (f : VectorTorusSmooth d E) (x : Fin d → ℝ) :
    f.toTorusFun (fun i ↦ (x i : UnitAddCircle)) = f.deriv 0 x :=
  (Classical.choose_spec (TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq
    (f.continuous_deriv 0) (fun m x ↦ f.periodic_deriv 0 m x))).2 x

omit [Module ℝ E] in
/-- Every continuous `ℤᵈ`-periodic function `u : (Fin d → ℝ) → E` has bounded seminorm image on
`ℝᵈ` (because its values agree with its values on the compact unit cube `[0, 1]ᵈ`). -/
theorem bddAbove_seminorm_of_periodic {u : (Fin d → ℝ) → E} (hu_cont : Continuous u)
    (hu_per : ∀ m : Fin d → ℤ, ∀ x : Fin d → ℝ, u (x + fun i ↦ (m i : ℝ)) = u x)
    {q : Seminorm ℂ E} (hq : Continuous q) :
    BddAbove (Set.range fun x : Fin d → ℝ ↦ q (u x)) := by
  let cube : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1
  have hcube_comp : IsCompact cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := (hcube_comp.image (hq.comp hu_cont)).isBounded.exists_norm_le
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨x, rfl⟩
  let m : Fin d → ℤ := fun i ↦ -⌊x i⌋
  let y : Fin d → ℝ := x + fun i ↦ (m i : ℝ)
  have hy_mem : y ∈ cube := by
    intro i _
    simp only [y, m, Pi.add_apply, Int.cast_neg, ← sub_eq_add_neg]
    exact ⟨Int.fract_nonneg (x i), (Int.fract_lt_one (x i)).le⟩
  have hux : u x = u y := (hu_per m x).symm
  dsimp only
  rw [hux]
  have h1 := hC (q (u y)) ⟨y, hy_mem, rfl⟩
  rw [Real.norm_of_nonneg (apply_nonneg q _)] at h1
  exact h1.trans (le_max_left C 0)

/-- Zero vector-valued smooth torus function. -/
instance instZero : Zero (VectorTorusSmooth d E) where
  zero :=
    { deriv := fun _ _ ↦ 0
      continuous_deriv := fun _ ↦ continuous_const
      periodic_deriv := fun _ _ _ ↦ rfl
      hasPartialDeriv := fun _ j x ↦ hasRealPartialDerivAt_const j 0 x }

@[simp] theorem deriv_zero (α : Fin d → ℕ) (x : Fin d → ℝ) :
    (0 : VectorTorusSmooth d E).deriv α x = 0 := rfl

/-- Addition of vector-valued smooth torus functions. -/
instance instAdd [ContinuousAdd E] : Add (VectorTorusSmooth d E) where
  add f g :=
    { deriv := fun α x ↦ f.deriv α x + g.deriv α x
      continuous_deriv := fun α ↦ (f.continuous_deriv α).add (g.continuous_deriv α)
      periodic_deriv := fun α m x ↦ by rw [f.periodic_deriv, g.periodic_deriv]
      hasPartialDeriv := fun α j x ↦ (f.hasPartialDeriv α j x).add (g.hasPartialDeriv α j x) }

@[simp] theorem deriv_add [ContinuousAdd E] (f g : VectorTorusSmooth d E) (α : Fin d → ℕ)
    (x : Fin d → ℝ) : (f + g).deriv α x = f.deriv α x + g.deriv α x := rfl

/-- Negation of vector-valued smooth torus functions. -/
instance instNeg [ContinuousNeg E] : Neg (VectorTorusSmooth d E) where
  neg f :=
    { deriv := fun α x ↦ -f.deriv α x
      continuous_deriv := fun α ↦ (f.continuous_deriv α).neg
      periodic_deriv := fun α m x ↦ by rw [f.periodic_deriv]
      hasPartialDeriv := fun α j x ↦ (f.hasPartialDeriv α j x).neg }

@[simp] theorem deriv_neg [ContinuousNeg E] (f : VectorTorusSmooth d E) (α : Fin d → ℕ)
    (x : Fin d → ℝ) : (-f).deriv α x = -f.deriv α x := rfl

/-- Subtraction of vector-valued smooth torus functions. -/
instance instSub [IsTopologicalAddGroup E] : Sub (VectorTorusSmooth d E) where
  sub f g :=
    { deriv := fun α x ↦ f.deriv α x - g.deriv α x
      continuous_deriv := fun α ↦ (f.continuous_deriv α).sub (g.continuous_deriv α)
      periodic_deriv := fun α m x ↦ by rw [f.periodic_deriv, g.periodic_deriv]
      hasPartialDeriv := fun α j x ↦ by
        have h := (f.hasPartialDeriv α j x).add (g.hasPartialDeriv α j x).neg
        simpa [sub_eq_add_neg] using h }

@[simp] theorem deriv_sub [IsTopologicalAddGroup E] (f g : VectorTorusSmooth d E) (α : Fin d → ℕ)
    (x : Fin d → ℝ) : (f - g).deriv α x = f.deriv α x - g.deriv α x := rfl

/-- `ℂ`-scalar multiplication on vector-valued smooth torus functions. -/
instance instSMulComplex [SMulCommClass ℂ ℝ E] [ContinuousConstSMul ℂ E] :
    SMul ℂ (VectorTorusSmooth d E) where
  smul c f :=
    { deriv := fun α x ↦ c • f.deriv α x
      continuous_deriv := fun α ↦ (continuous_const_smul c).comp (f.continuous_deriv α)
      periodic_deriv := fun α m x ↦ by rw [f.periodic_deriv]
      hasPartialDeriv := fun α j x ↦ (f.hasPartialDeriv α j x).const_smul c }

@[simp] theorem deriv_smul [SMulCommClass ℂ ℝ E] [ContinuousConstSMul ℂ E] (c : ℂ)
    (f : VectorTorusSmooth d E) (α : Fin d → ℕ) (x : Fin d → ℝ) :
    (c • f).deriv α x = c • f.deriv α x := rfl

/-- `ℝ`-scalar multiplication on vector-valued smooth torus functions. -/
instance instSMulReal [SMulCommClass ℂ ℝ E] [ContinuousConstSMul ℂ E] :
    SMul ℝ (VectorTorusSmooth d E) where
  smul r f := (r : ℂ) • f

@[simp] theorem deriv_smul_real [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E]
    [ContinuousConstSMul ℂ E] (r : ℝ) (f : VectorTorusSmooth d E) (α : Fin d → ℕ) (x : Fin d → ℝ) :
    (r • f).deriv α x = r • f.deriv α x := by
  change (r : ℂ) • f.deriv α x = r • f.deriv α x
  exact algebraMap_smul ℂ r (f.deriv α x)

/-- `AddCommGroup` structure on `VectorTorusSmooth d E`. -/
instance instAddCommGroup [IsTopologicalAddGroup E] : AddCommGroup (VectorTorusSmooth d E) where
  add_assoc _ _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ add_assoc _ _ _)
  zero_add _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ zero_add _)
  add_zero _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ neg_add_cancel _)
  sub_eq_add_neg _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ sub_eq_add_neg _ _)
  add_comm _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ add_comm _ _)

/-- `Module ℂ` structure on `VectorTorusSmooth d E`. -/
instance instModuleComplex [IsTopologicalAddGroup E] [SMulCommClass ℂ ℝ E]
    [ContinuousConstSMul ℂ E] : Module ℂ (VectorTorusSmooth d E) where
  one_smul _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ one_smul ℂ _)
  mul_smul _ _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ mul_smul _ _ _)
  smul_zero _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ smul_zero _)
  smul_add _ _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ smul_add _ _ _)
  add_smul _ _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ add_smul _ _ _)
  zero_smul _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ zero_smul ℂ _)

/-- `Module ℝ` structure on `VectorTorusSmooth d E`. -/
instance instModuleReal [IsTopologicalAddGroup E] [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E]
    [ContinuousConstSMul ℂ E] : Module ℝ (VectorTorusSmooth d E) where
  one_smul _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ by
    rw [deriv_smul_real, one_smul])
  mul_smul _ _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ by
    simp only [deriv_smul_real, mul_smul])
  smul_zero _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ by
    rw [deriv_smul_real, deriv_zero, smul_zero])
  smul_add _ _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ by
    simp only [deriv_smul_real, deriv_add, smul_add])
  add_smul _ _ _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ by
    simp only [deriv_smul_real, deriv_add, add_smul])
  zero_smul _ := ext_deriv (funext fun _ ↦ funext fun _ ↦ by
    rw [deriv_smul_real, deriv_zero, zero_smul])

/-- Scalar tower `ℝ → ℂ → VectorTorusSmooth d E`. -/
instance instIsScalarTowerRealComplex [IsTopologicalAddGroup E] [IsScalarTower ℝ ℂ E]
    [SMulCommClass ℂ ℝ E] [ContinuousConstSMul ℂ E] :
    IsScalarTower ℝ ℂ (VectorTorusSmooth d E) where
  smul_assoc r c f := ext_deriv (funext fun α ↦ funext fun x ↦ by
    simp only [deriv_smul_real, deriv_smul, smul_assoc])

end Algebraic

/-! ### Canonical seminorms and locally convex topology on `VectorTorusSmooth d E` -/

/-- Index type for the canonical seminorm family on `VectorTorusSmooth d E`. -/
abbrev SeminormIndex (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] :=
  {q : Seminorm ℂ E // Continuous q} × (Fin d → ℕ)

section SeminormFunAux

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [TopologicalSpace E]

/-- Supremum seminorm value `sSup { q (f.deriv α x) | x : Fin d → ℝ }`. -/
noncomputable def seminormFun (q : Seminorm ℂ E) (α : Fin d → ℕ)
    (f : VectorTorusSmooth d E) : ℝ :=
  sSup (Set.range fun x : Fin d → ℝ ↦ q (f.deriv α x))

theorem bddAbove_seminorm (q : Seminorm ℂ E) (hq : Continuous q) (α : Fin d → ℕ)
    (f : VectorTorusSmooth d E) :
    BddAbove (Set.range fun x : Fin d → ℝ ↦ q (f.deriv α x)) :=
  bddAbove_seminorm_of_periodic (f.continuous_deriv α) (f.periodic_deriv α) hq

theorem seminormFun_nonneg (q : Seminorm ℂ E) (hq : Continuous q) (α : Fin d → ℕ)
    (f : VectorTorusSmooth d E) : 0 ≤ seminormFun q α f :=
  le_csSup_of_le (bddAbove_seminorm q hq α f) ⟨0, rfl⟩ (apply_nonneg q _)

theorem le_seminormFun (q : Seminorm ℂ E) (hq : Continuous q) (α : Fin d → ℕ)
    (f : VectorTorusSmooth d E) (x : Fin d → ℝ) :
    q (f.deriv α x) ≤ seminormFun q α f :=
  le_csSup (bddAbove_seminorm q hq α f) ⟨x, rfl⟩

theorem seminormFun_le_iff (q : Seminorm ℂ E) (hq : Continuous q) (α : Fin d → ℕ)
    (f : VectorTorusSmooth d E) {C : ℝ} :
    seminormFun q α f ≤ C ↔ ∀ x : Fin d → ℝ, q (f.deriv α x) ≤ C := by
  refine ⟨fun h x ↦ (le_seminormFun q hq α f x).trans h, fun h ↦ ?_⟩
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)

end SeminormFunAux

section SeminormsBasic

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [SMulCommClass ℂ ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]

/-- Canonical `ℂ`-seminorm `p_{q, α}(f) = sup_{x ∈ 𝕋ᵈ} q (∂^α f(x))` on `VectorTorusSmooth d E`. -/
noncomputable def seminorm (q : Seminorm ℂ E) (hq : Continuous q) (α : Fin d → ℕ) :
    Seminorm ℂ (VectorTorusSmooth d E) :=
  Seminorm.ofSMulLE (seminormFun q α)
    (le_antisymm ((seminormFun_le_iff q hq α 0).mpr fun x ↦ by simp)
      (seminormFun_nonneg q hq α 0))
    (fun f g ↦ (seminormFun_le_iff q hq α (f + g)).mpr fun x ↦
      (map_add_le_add q _ _).trans
        (add_le_add (le_seminormFun q hq α f x) (le_seminormFun q hq α g x)))
    (fun c f ↦ (seminormFun_le_iff q hq α (c • f)).mpr fun x ↦ by
      rw [deriv_smul, map_smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_seminormFun q hq α f x) (norm_nonneg c))

/-- Evaluation of `VectorTorusSmooth.seminorm`. -/
@[simp] theorem seminorm_apply (q : Seminorm ℂ E) (hq : Continuous q) (α : Fin d → ℕ)
    (f : VectorTorusSmooth d E) :
    seminorm q hq α f = seminormFun q α f := rfl

/-- Pointwise bound from `VectorTorusSmooth.seminorm`. -/
theorem le_seminorm (q : Seminorm ℂ E) (hq : Continuous q) (α : Fin d → ℕ)
    (f : VectorTorusSmooth d E) (x : Fin d → ℝ) :
    q (f.deriv α x) ≤ seminorm q hq α f :=
  le_seminormFun q hq α f x

/-- Upper bound characterization for `VectorTorusSmooth.seminorm`. -/
theorem seminorm_le_iff (q : Seminorm ℂ E) (hq : Continuous q) (α : Fin d → ℕ)
    (f : VectorTorusSmooth d E) {C : ℝ} :
    seminorm q hq α f ≤ C ↔ ∀ x : Fin d → ℝ, q (f.deriv α x) ≤ C :=
  seminormFun_le_iff q hq α f

end SeminormsBasic

/-- Full canonical seminorm family on `VectorTorusSmooth d E`. -/
noncomputable def seminormFamily (d : ℕ) (E : Type*) [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [SMulCommClass ℂ ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul ℂ E] :
    SeminormFamily ℂ (VectorTorusSmooth d E) (SeminormIndex d E) :=
  fun i ↦ seminorm i.1.1 i.1.2 i.2

section SeminormsTopology

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [SMulCommClass ℂ ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℂ E]

/-- Indexing lemma for `VectorTorusSmooth.seminormFamily`. -/
@[simp] theorem seminormFamily_apply (i : SeminormIndex d E) :
    seminormFamily d E i = seminorm i.1.1 i.1.2 i.2 := rfl

/-- Canonical topological space structure on `VectorTorusSmooth d E`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (VectorTorusSmooth d E) :=
  (seminormFamily d E).moduleFilterBasis.topology

/-- `VectorTorusSmooth d E` carries `WithSeminorms (seminormFamily d E)`. -/
theorem withSeminorms : WithSeminorms (seminormFamily d E) := ⟨rfl⟩

/-- `VectorTorusSmooth d E` is a topological additive group. -/
noncomputable instance instIsTopologicalAddGroup :
    IsTopologicalAddGroup (VectorTorusSmooth d E) :=
  withSeminorms.isTopologicalAddGroup

/-- Canonical uniform space structure on `VectorTorusSmooth d E`. -/
noncomputable instance instUniformSpace : UniformSpace (VectorTorusSmooth d E) :=
  IsTopologicalAddGroup.rightUniformSpace (VectorTorusSmooth d E)

/-- `VectorTorusSmooth d E` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (VectorTorusSmooth d E) :=
  isUniformAddGroup_of_addCommGroup

/-- `VectorTorusSmooth d E` has continuous `ℂ`-scalar multiplication. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (VectorTorusSmooth d E) :=
  withSeminorms.continuousSMul

/-- `VectorTorusSmooth d E` is polynormable over `ℂ`. -/
instance instPolynormableSpace : PolynormableSpace ℂ (VectorTorusSmooth d E) :=
  withSeminorms.toPolynormableSpace

/-- `VectorTorusSmooth d E` is a real locally convex topological vector space. -/
instance instLocallyConvexSpace [IsScalarTower ℝ ℂ E] :
    LocallyConvexSpace ℝ (VectorTorusSmooth d E) :=
  withSeminorms.toLocallyConvexSpace

/-- `VectorTorusSmooth d E` is Hausdorff whenever `E` is Hausdorff and polynormable. -/
instance instT2Space [PolynormableSpace ℂ E] [T2Space E] : T2Space (VectorTorusSmooth d E) := by
  rw [t2Space_iff_disjoint_nhds]
  intro f g hne
  have hex : ∃ α x, f.deriv α x ≠ g.deriv α x := by
    by_contra hall
    push Not at hall
    exact hne (ext_deriv (funext fun α ↦ funext fun x ↦ hall α x))
  obtain ⟨α, x, hfx⟩ := hex
  have hE_ws := PolynormableSpace.withSeminorms ℂ E
  have hsep : ∃ (q : Seminorm ℂ E) (hq : Continuous q), 0 < q (f.deriv α x - g.deriv α x) := by
    by_contra hall
    push Not at hall
    have hsub0 : f.deriv α x - g.deriv α x = 0 := by
      have htend : Tendsto (fun _ : ℕ ↦ f.deriv α x - g.deriv α x) atTop (𝓝 (0 : E)) := by
        rw [hE_ws.tendsto_nhds _ _]
        rintro ⟨q, hq⟩ ε hε
        refine Eventually.of_forall fun _ ↦ ?_
        have hle : q (f.deriv α x - g.deriv α x) ≤ 0 := hall q hq
        simpa using hle.trans_lt hε
      exact tendsto_nhds_unique tendsto_const_nhds htend
    exact hfx (sub_eq_zero.mp hsub0)
  obtain ⟨q, hq, hq_pos⟩ := hsep
  let r : ℝ := q (f.deriv α x - g.deriv α x) / 2
  have hr : 0 < r := half_pos hq_pos
  let p := seminorm q hq α
  have hp_cont : Continuous p := withSeminorms.continuous_seminorm (⟨q, hq⟩, α)
  refine Filter.disjoint_iff.mpr ⟨{h | p (h - f) < r}, ?_, {h | p (h - g) < r}, ?_, ?_⟩
  · exact (hp_cont.comp (continuous_sub_right f)).tendsto f
      (by simpa [sub_self] using Iio_mem_nhds hr)
  · exact (hp_cont.comp (continuous_sub_right g)).tendsto g
      (by simpa [sub_self] using Iio_mem_nhds hr)
  · rw [Set.disjoint_iff]
    rintro h ⟨hf_lt, hg_lt⟩
    change p (h - f) < r at hf_lt
    change p (h - g) < r at hg_lt
    have htri : q (f.deriv α x - g.deriv α x) ≤ p (f - g) := le_seminorm q hq α (f - g) x
    have hfg : p (f - g) ≤ p (h - f) + p (h - g) := by
      have hrew : f - g = -(h - f) + (h - g) := by abel
      rw [hrew]
      exact (map_add_le_add p _ _).trans (by rw [map_neg_eq_map])
    have : q (f.deriv α x - g.deriv α x) < 2 * r := by linarith
    dsimp only [r] at this
    linarith

/-- Any generating seminorm family `p : ι → Seminorm ℂ E` on `E` induces a generating seminorm
family `(i, α) ↦ seminorm (p i) (hp.continuous_seminorm i) α` on `VectorTorusSmooth d E`. -/
theorem withSeminorms_of_withSeminorms {ι : Type*} {p : SeminormFamily ℂ E ι}
    (hp : WithSeminorms p) :
    WithSeminorms (fun j : ι × (Fin d → ℕ) ↦
      seminorm (p j.1) (hp.continuous_seminorm j.1) j.2) := by
  classical
  refine withSeminorms.congr ?_ ?_
  · rintro ⟨i, α⟩
    refine ⟨{(⟨p i, hp.continuous_seminorm i⟩, α)}, 1, ?_⟩
    simp [seminormFamily]
  · rintro ⟨⟨q, hq⟩, α⟩
    obtain ⟨s, C, _, hs⟩ := Seminorm.bound_of_continuous hp q hq
    refine ⟨s.image (fun i ↦ (i, α)), C, Seminorm.le_def.mpr fun f ↦ ?_⟩
    change seminormFun q α f ≤ _
    rw [seminormFun_le_iff q hq α f]
    intro x
    have hqx : q (f.deriv α x) ≤ (C : ℝ) * (s.sup p) (f.deriv α x) := hs (f.deriv α x)
    have hsup : (s.sup p) (f.deriv α x) ≤
        (s.image (fun i ↦ (i, α))).sup
          (fun j : ι × (Fin d → ℕ) ↦ seminorm (p j.1) (hp.continuous_seminorm j.1) j.2) f := by
      refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun i₀ hi₀ ↦ ?_
      have hmem : (i₀, α) ∈ s.image (fun i ↦ (i, α)) :=
        Finset.mem_image_of_mem (fun i ↦ (i, α)) hi₀
      have hle_sup := Finset.le_sup
        (f := fun j : ι × (Fin d → ℕ) ↦ seminorm (p j.1) (hp.continuous_seminorm j.1) j.2) hmem
      exact (le_seminorm (p i₀) (hp.continuous_seminorm i₀) α f x).trans
        (Seminorm.le_def.mp hle_sup f)
    exact hqx.trans (mul_le_mul_of_nonneg_left hsup C.coe_nonneg)

/-- **Partial differentiation is a continuous `ℂ`-linear operator** on `VectorTorusSmooth d E`. -/
noncomputable def partialDerivCLM (j : Fin d) :
    VectorTorusSmooth d E →L[ℂ] VectorTorusSmooth d E :=
  ContinuousLinearMap.mk
    { toFun := fun f ↦
        { deriv := fun α ↦ f.deriv (α + Pi.single j 1)
          continuous_deriv := fun α ↦ f.continuous_deriv (α + Pi.single j 1)
          periodic_deriv := fun α m x ↦ f.periodic_deriv (α + Pi.single j 1) m x
          hasPartialDeriv := fun α i x ↦ by
            have h := f.hasPartialDeriv (α + Pi.single j 1) i x
            have hcomm : α + Pi.single j 1 + Pi.single i 1 = α + Pi.single i 1 + Pi.single j 1 := by
              abel
            rwa [hcomm] at h }
      map_add' := fun _ _ ↦ ext_deriv rfl
      map_smul' := fun _ _ ↦ ext_deriv rfl }
    (WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _ fun ⟨⟨q, hq⟩, α⟩ ↦ by
      refine ⟨{(⟨q, hq⟩, α + Pi.single j 1)}, 1, Seminorm.le_def.mpr fun f ↦ ?_⟩
      simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, seminormFamily,
        seminorm_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact le_rfl)

/-- Evaluation of `VectorTorusSmooth.partialDerivCLM`. -/
@[simp] theorem partialDerivCLM_deriv (j : Fin d) (f : VectorTorusSmooth d E) (α : Fin d → ℕ)
    (x : Fin d → ℝ) : (partialDerivCLM j f).deriv α x = f.deriv (α + Pi.single j 1) x := rfl

end SeminormsTopology

/-! ### Completeness and Fréchet structure of `VectorTorusSmooth d E` (Theorem C.5.1.30(2)–(3)) -/

section Completeness

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]

/-- **Completeness of `VectorTorusSmooth d E`** (Theorem C.5.1.30(2)):
if `E` is a complete Hausdorff locally convex `ℂ`-vector space, then `VectorTorusSmooth d E` is
complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (VectorTorusSmooth d E) := by
  have : LocallyConvexSpace ℂ E := LocallyConvexSpace.of_real
  have : PolynormableSpace ℂ E := LocallyConvexSpace.toPolynormableSpace
  have hE_ws := PolynormableSpace.withSeminorms ℂ E
  refine ⟨fun {l} hl ↦ ?_⟩
  have : l.NeBot := hl.1
  have hcauchy_pt : ∀ (α : Fin d → ℕ) (x : Fin d → ℝ),
      Cauchy (l.map fun f : VectorTorusSmooth d E ↦ f.deriv α x) := by
    intro α x
    let ev : VectorTorusSmooth d E →ₗ[ℂ] E :=
      { toFun := fun f ↦ f.deriv α x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hcont : Continuous ev :=
      WithSeminorms.continuous_of_isBounded withSeminorms hE_ws ev fun ⟨q, hq⟩ ↦ by
        refine ⟨{(⟨q, hq⟩, α)}, 1, Seminorm.le_def.mpr fun f ↦ ?_⟩
        simpa [ev, seminormFamily] using le_seminorm q hq α f x
    exact hl.map (uniformContinuous_of_continuousAt_zero ev.toAddMonoidHom hcont.continuousAt)
  choose g hg_lim using fun α x ↦ CompleteSpace.complete (hcauchy_pt α x)
  have hsem_cauchy : ∀ (q : Seminorm ℂ E) (hq : Continuous q) (α : Fin d → ℕ)
      {ε : ℝ} (_ : 0 < ε),
      ∃ s ∈ l, ∀ f ∈ s, ∀ f' ∈ s, seminorm q hq α (f - f') < ε := by
    intro q hq α ε hε
    have hU : {p : VectorTorusSmooth d E × VectorTorusSmooth d E |
        seminorm q hq α (p.2 - p.1) < ε} ∈ uniformity (VectorTorusSmooth d E) := by
      rw [uniformity_eq_comap_nhds_zero, Filter.mem_comap]
      refine ⟨(seminorm q hq α).ball 0 ε, ?_, fun _ hp ↦ by
        rwa [Set.mem_preimage, Seminorm.mem_ball_zero] at hp⟩
      have hmem := withSeminorms.hasBasis_zero_ball.mem_of_mem
        (i := ({(⟨q, hq⟩, α)}, ε)) hε
      simpa [seminormFamily, Finset.sup_singleton] using hmem
    obtain ⟨s, hs, hsub⟩ := (cauchy_iff.mp hl).2 _ hU
    exact ⟨s, hs, fun f hf f' hf' ↦ hsub (mk_mem_prod hf' hf)⟩
  have hsem_lim : ∀ (q : Seminorm ℂ E) (hq : Continuous q) (α : Fin d → ℕ)
      {ε : ℝ} (_ : 0 < ε),
      ∀ᶠ f in l, ∀ x : Fin d → ℝ, q (f.deriv α x - g α x) ≤ ε := by
    intro q hq α ε hε
    obtain ⟨s, hs, hss⟩ := hsem_cauchy q hq α hε
    filter_upwards [hs] with f hf x
    have htend : Tendsto (fun f' : VectorTorusSmooth d E ↦ q (f.deriv α x - f'.deriv α x)) l
        (𝓝 (q (f.deriv α x - g α x))) :=
      (hq.tendsto _).comp (tendsto_const_nhds.sub (hg_lim α x))
    refine le_of_tendsto htend ?_
    filter_upwards [hs] with f' hf'
    exact (le_seminorm q hq α (f - f') x).trans (hss f hf f' hf').le
  have hunif : ∀ α : Fin d → ℕ,
      TendstoUniformly (fun f : VectorTorusSmooth d E ↦ f.deriv α) (g α) l := by
    intro α U hU
    rw [uniformity_eq_comap_nhds_zero E, Filter.mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨⟨S, r⟩, hr, hSr⟩ := hE_ws.hasBasis_zero_ball.mem_iff.mp hV
    have hAll : ∀ᶠ f in l, ∀ q ∈ S, ∀ x : Fin d → ℝ, q.1 (f.deriv α x - g α x) ≤ r / 2 :=
      (Filter.eventually_all_finset S).mpr fun q _ ↦ hsem_lim q.1 q.2 α (half_pos hr)
    filter_upwards [hAll] with f hf x
    apply hVU
    apply hSr
    rw [Seminorm.mem_ball_zero]
    exact Seminorm.finset_sup_apply_lt hr fun q hq ↦ lt_of_le_of_lt (hf q hq x) (half_lt_self hr)
  have hg_cont : ∀ α : Fin d → ℕ, Continuous (g α) := fun α ↦
    (hunif α).continuous (Filter.Frequently.of_forall fun f : VectorTorusSmooth d E ↦
      f.continuous_deriv α)
  have hg_per : ∀ (α : Fin d → ℕ) (m : Fin d → ℤ) (x : Fin d → ℝ),
      g α (x + fun i ↦ (m i : ℝ)) = g α x := fun α m x ↦ by
    have h1 := hg_lim α (x + fun i ↦ (m i : ℝ))
    have h2 := hg_lim α x
    have hcongr : (fun f : VectorTorusSmooth d E ↦ f.deriv α (x + fun i ↦ (m i : ℝ))) =
        (fun f : VectorTorusSmooth d E ↦ f.deriv α x) :=
      funext fun f ↦ f.periodic_deriv α m x
    rw [hcongr] at h1
    exact tendsto_nhds_unique h1 h2
  have hg_deriv : ∀ (α : Fin d → ℕ) (j : Fin d) (x : Fin d → ℝ),
      HasRealPartialDerivAt j (g α) (g (α + Pi.single j 1) x) x := fun α j x ↦
    hasRealPartialDerivAt_of_tendstoUniformly
      (fun f y ↦ f.hasPartialDeriv α j y)
      (fun f ↦ f.continuous_deriv (α + Pi.single j 1))
      (fun y ↦ hg_lim α y)
      (hunif (α + Pi.single j 1))
      (hg_cont (α + Pi.single j 1)) x
  let f_lim : VectorTorusSmooth d E :=
    { deriv := g
      continuous_deriv := hg_cont
      periodic_deriv := hg_per
      hasPartialDeriv := hg_deriv }
  refine ⟨f_lim, ?_⟩
  change Tendsto id l (𝓝 f_lim)
  rw [withSeminorms.tendsto_nhds _ _]
  rintro ⟨⟨q, hq⟩, α⟩ ε hε
  filter_upwards [hsem_lim q hq α (half_pos hε)] with f hf
  have hle : seminorm q hq α (f - f_lim) ≤ ε / 2 :=
    (seminorm_le_iff q hq α (f - f_lim)).mpr hf
  exact lt_of_le_of_lt hle (half_lt_self hε)

end Completeness

section Frechet

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
  [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℂ E] [T2Space E]

/-- **Fréchet structure of `VectorTorusSmooth d E`** (Theorem C.5.1.30(3)):
if `E` is a Fréchet space over `ℂ`, then `VectorTorusSmooth d E` is a Fréchet space over `ℂ`. -/
theorem isFrechetSpace [hE : IsFrechetSpace ℂ E] :
    IsFrechetSpace ℂ (VectorTorusSmooth d E) := by
  have : CompleteSpace E := hE.completeSpace
  have : LocallyConvexSpace ℝ E := hE.locallyConvexSpace
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have : PolynormableSpace ℂ E := hE.polynormableSpace
  obtain ⟨p, _, hp_ws⟩ := hE.exists_monotone_nat
  have hws_cnt := withSeminorms_of_withSeminorms (d := d) hp_ws
  exact IsFrechetSpace.of_withSeminorms hws_cnt

end Frechet

end VectorTorusSmooth

end VectorTorusSmoothSpace

/-! ### Non-vacuity witness -/

section Witnesses

/-- Constant function on `𝕋ᵈ` as a `VectorTorusSmooth d E` element. -/
def VectorTorusSmooth.const {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [TopologicalSpace E] (v : E) : VectorTorusSmooth d E where
  deriv α _ := if α = 0 then v else 0
  continuous_deriv α := by by_cases h : α = 0 <;> simp [h, continuous_const]
  periodic_deriv α _ _ := by by_cases h : α = 0 <;> simp [h]
  hasPartialDeriv α j x := by
    have hne : α + Pi.single j 1 ≠ 0 := by
      intro h0
      have := congr_fun h0 j
      simp at this
    by_cases hα : α = 0
    · subst hα
      simp only [↓reduceIte]
      rw [ite_eq_right hne]
      exact hasRealPartialDerivAt_const j v x
    · simp only [hα, ↓reduceIte]
      rw [ite_eq_right hne]
      exact hasRealPartialDerivAt_const j 0 x

/-- Concrete non-vacuity witness: `VectorTorusSmooth 2 ℂ` is a nontrivial Fréchet space over `ℂ`. -/
theorem vectorTorusSmooth_frechet_witness :
    Nontrivial (VectorTorusSmooth 2 ℂ) ∧ IsFrechetSpace ℂ (VectorTorusSmooth 2 ℂ) := by
  have : IsFrechetSpace ℂ ℂ := IsFrechetSpace.of_normed
  refine ⟨⟨VectorTorusSmooth.const 0, VectorTorusSmooth.const 1, fun h ↦ ?_⟩,
    VectorTorusSmooth.isFrechetSpace⟩
  have := congr_arg (fun f : VectorTorusSmooth 2 ℂ ↦ f.deriv 0 0) h
  simp [VectorTorusSmooth.const] at this

end Witnesses

end LocallyConvex
