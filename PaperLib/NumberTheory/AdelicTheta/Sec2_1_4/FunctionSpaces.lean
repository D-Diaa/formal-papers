/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_1_4.ArchSchwartzDual
public import PaperLib.NumberTheory.AdelicTheta.Sec2_1_4.FinPlaceTensor
public import PaperLib.NumberTheory.AdelicTheta.Sec2_1_4.InductiveTensorLF
public import PaperLib.NumberTheory.AdelicTheta.Sec2_1_4.LocalBruhat

/-!
# Adelic and $S$-Adelic Schwartz--Bruhat Function Spaces

This module defines the genuine function-space carriers `SAdelicSchwartz F S` on
`SAdele F S = F_∞ × F_{S_f}` and `GlobalAdelicSchwartz F` on `𝔸[F] = F_∞ × 𝔸_F^f`, constructs
their canonical inductive-tensor locally convex topologies via `sAdelicFromTensorCLE F S` and
`adelicFromTensorCLE F`, and establishes the separate-continuity universal properties
`SAdelicSchwartz.continuous_iff_continuous_pure` and
`GlobalAdelicSchwartz.continuous_iff_continuous_pure`.

## Main declarations

* `NumberField.AdelicSchwartz.evalTensorToFun`,
  `NumberField.AdelicSchwartz.evalTensorToFun_injective_of_basis`:
  evaluation map sending pure inductive tensors `f ⊗ₜ g` to `(x_∞, x_f) ↦ f(x_∞) * g(x_f)` and
  its injectivity whenever `LocalBruhatSpace V` admits a `ℂ`-basis.
* `NumberField.AdelicSchwartz.SAdelicSchwartz`, `NumberField.AdelicSchwartz.SAdelicSchwartz.pure`,
  `NumberField.AdelicSchwartz.sAdelicFromTensorCLE`:
  the $S$-adelic Schwartz--Bruhat space as a subspace of `SAdele F S → ℂ` with its canonical
  inductive-tensor locally convex topology.
* `NumberField.AdelicSchwartz.GlobalAdelicSchwartz`,
  `NumberField.AdelicSchwartz.GlobalAdelicSchwartz.pure`,
  `NumberField.AdelicSchwartz.adelicFromTensorCLE`:
  the global adelic Schwartz--Bruhat space as a subspace of `𝔸[F] → ℂ` with its canonical
  inductive-tensor locally convex topology.
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped ComplexOrder NumberField NumberField.AdeleRing TensorProduct Uniformity

namespace NumberField.AdelicSchwartz

/-! ### 1. Evaluation Bridge -/

section EvaluationBridge

variable {F : Type*} [Field F] [NumberField F]
variable {V : Type*} [TopologicalSpace V]

/-- Canonical `ℂ`-linear evaluation map
`InductiveTensor ℂ (ArchSchwartz F) (LocalBruhatSpace V) →ₗ[ℂ] (InfiniteAdeleRing F × V → ℂ)`,
sending pure tensors `f ⊗ₜ g` to `(x_∞, x_f) ↦ archSchwartzEval f x_∞ * g x_f`. -/
noncomputable def evalTensorToFun :
    InductiveTensor ℂ (ArchSchwartz F) (LocalBruhatSpace V) →ₗ[ℂ]
      (NumberField.InfiniteAdeleRing F × V → ℂ) :=
  let B : ArchSchwartz F →ₗ[ℂ] LocalBruhatSpace V →ₗ[ℂ]
      (NumberField.InfiniteAdeleRing F × V → ℂ) :=
    { toFun := fun f ↦
        { toFun := fun g x ↦ archSchwartzEval f x.1 * g x.2
          map_add' := fun g₁ g₂ ↦ funext fun x ↦ by
            simp [LocalBruhatSpace.add_apply, mul_add]
          map_smul' := fun c g ↦ funext fun x ↦ by
            simp only [LocalBruhatSpace.smul_apply, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
            ring }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ funext fun x ↦ by
        simp [archSchwartzEval_add, add_mul]
      map_smul' := fun c f ↦ LinearMap.ext fun g ↦ funext fun x ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, archSchwartzEval_smul, Pi.smul_apply,
          smul_eq_mul, LinearMap.smul_apply, RingHom.id_apply]
        ring }
  (TensorProduct.lift B).comp (InductiveTensor.equiv (𝕜 := ℂ)).toLinearMap

@[simp]
theorem evalTensorToFun_tmul (f : ArchSchwartz F) (g : LocalBruhatSpace V)
    (x : NumberField.InfiniteAdeleRing F × V) :
    evalTensorToFun (F := F) (V := V) (InductiveTensor.tmul f g) x =
      archSchwartzEval f x.1 * g x.2 := rfl

private lemma evalTensorToFun_equiv_directSum {κ : Type*}
    (b : Module.Basis κ ℂ (LocalBruhatSpace V))
    (t : InductiveTensor ℂ (ArchSchwartz F) (LocalBruhatSpace V))
    (x_inf : NumberField.InfiniteAdeleRing F) (x_f : V) :
    let e := inductiveTensorEquivDirectSumCLE (𝕜 := ℂ) (E := ArchSchwartz F) b rfl
    evalTensorToFun (F := F) (V := V) t (x_inf, x_f) =
      ∑ k ∈ (e t).toFinsupp.support,
        archSchwartzEval ((e t).toFinsupp k) x_inf * b k x_f := by
  classical
  let e := inductiveTensorEquivDirectSumCLE (𝕜 := ℂ) (E := ArchSchwartz F) b rfl
  let z : DirectSumLC ℂ κ (ArchSchwartz F) := e t
  have hz_sum :
      z = ∑ k ∈ z.toFinsupp.support, DirectSumLC.single (𝕜 := ℂ) k (z.toFinsupp k) :=
    (DirectSumLC.sum_single_eval (𝕜 := ℂ) z).symm
  have ht' := congrArg (evalTensorToFun (F := F) (V := V) ∘ e.symm) hz_sum
  simp only [Function.comp_apply, map_sum] at ht'
  rw [e.symm_apply_apply t] at ht'
  have hpt := congrFun ht' (x_inf, x_f)
  rw [Finset.sum_apply] at hpt
  refine hpt.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  change evalTensorToFun (F := F) (V := V)
    ((inductiveTensorEquivDirectSumCLE (𝕜 := ℂ) (E := ArchSchwartz F) b rfl).symm
      (DirectSumLC.single (𝕜 := ℂ) k (z.toFinsupp k))) (x_inf, x_f) = _
  rw [inductiveTensorEquivDirectSumCLE_symm_single, evalTensorToFun_tmul]

/-- Injectivity of `evalTensorToFun` whenever `LocalBruhatSpace V` admits a `ℂ`-basis (hence for
every Hausdorff group with `HasCountableCompactOpenBasis`). -/
theorem evalTensorToFun_injective_of_basis {κ : Type*}
    (b : Module.Basis κ ℂ (LocalBruhatSpace V)) :
    Injective (evalTensorToFun (F := F) (V := V)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro t ht
  let e := inductiveTensorEquivDirectSumCLE (𝕜 := ℂ) (E := ArchSchwartz F) b rfl
  let z : DirectSumLC ℂ κ (ArchSchwartz F) := e t
  apply e.injective
  rw [map_zero]
  apply DirectSumLC.ext
  refine Finsupp.ext fun k ↦ ?_
  rw [DirectSumLC.toFinsupp_zero, Finsupp.zero_apply]
  refine (archSchwartzEval_injective (F := F)) ?_
  ext x_inf
  rw [archSchwartzEval_zero]
  have hfun : ∀ x_f : V, (∑ j ∈ z.toFinsupp.support,
      archSchwartzEval (z.toFinsupp j) x_inf • b j) x_f = 0 := fun x_f ↦ by
    have h0 := congrFun ht (x_inf, x_f)
    rw [evalTensorToFun_equiv_directSum (F := F) (V := V) b t x_inf x_f] at h0
    rw [LocalBruhatSpace.finset_sum_apply]
    simpa [LocalBruhatSpace.smul_apply] using h0
  have hzero : ∑ j ∈ z.toFinsupp.support, archSchwartzEval (z.toFinsupp j) x_inf • b j = 0 :=
    LocalBruhatSpace.ext_apply hfun
  have hcoeff := (linearIndependent_iff'.mp b.linearIndependent) z.toFinsupp.support
    (fun j ↦ archSchwartzEval (z.toFinsupp j) x_inf) hzero
  by_cases hk : k ∈ z.toFinsupp.support
  · exact hcoeff k hk
  · rw [Finsupp.notMem_support_iff.mp hk, archSchwartzEval_zero]

/-- Linear equivalence from `InductiveTensor ℂ (ArchSchwartz F) (LocalBruhatSpace V)` onto the
range of `evalTensorToFun` inside `InfiniteAdeleRing F × V → ℂ`. -/
noncomputable def evalTensorRangeEquiv {κ : Type*}
    (b : Module.Basis κ ℂ (LocalBruhatSpace V)) :
    InductiveTensor ℂ (ArchSchwartz F) (LocalBruhatSpace V) ≃ₗ[ℂ]
      LinearMap.range (evalTensorToFun (F := F) (V := V)) :=
  LinearEquiv.ofInjective (evalTensorToFun (F := F) (V := V))
    (evalTensorToFun_injective_of_basis b)

end EvaluationBridge

/-! ### 2. Genuine Function-Space Carriers `SAdelicSchwartz` and `GlobalAdelicSchwartz` -/

section FunctionSpaces

variable (F : Type*) [Field F] [NumberField F]

/-- The $S$-adelic Schwartz--Bruhat space $\mathcal{S}(\mathbb{A}_{F, S})$ realized genuinely as
the $\mathbb{C}$-subspace of functions `SAdele F S → ℂ` spanned by pure products
`(x_∞, x_f) ↦ archSchwartzEval f_∞ x_∞ * f_f x_f` (`f_∞ ∈ ArchSchwartz F`,
`f_f ∈ LocalBruhatSpace (FiniteSAdele F S)`), equipped with the inductive tensor locally convex
topology. -/
@[ext]
structure SAdelicSchwartz
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))) where
  /-- The underlying $\mathbb{C}$-valued function on $\mathbb{A}_{F, S}$. -/
  toFun : SAdele F S → ℂ
  /-- Membership in the algebraic tensor span of archimedean Schwartz functions and finite-$S$
  Schwartz--Bruhat functions. -/
  mem_range : toFun ∈ LinearMap.range (evalTensorToFun (F := F) (V := FiniteSAdele F S))

/-- The global adelic Schwartz--Bruhat space $\mathcal{S}(\mathbb{A}_F)$ realized genuinely as
the $\mathbb{C}$-subspace of functions `𝔸[F] → ℂ` spanned by pure products
`(x_∞, x_f) ↦ archSchwartzEval f_∞ x_∞ * f_f x_f` (`f_∞ ∈ ArchSchwartz F`,
`f_f ∈ LocalBruhatSpace (FiniteAdeleRing (𝓞 F) F)`), equipped with the inductive tensor locally
convex topology. -/
@[ext]
structure GlobalAdelicSchwartz where
  /-- The underlying $\mathbb{C}$-valued function on $\mathbb{A}_F$. -/
  toFun : 𝔸[F] → ℂ
  /-- Membership in the algebraic tensor span of archimedean Schwartz functions and global finite
  Schwartz--Bruhat functions. -/
  mem_range :
    toFun ∈ LinearMap.range
      (evalTensorToFun (F := F) (V := IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))

section SAdelicInstances

variable {F} {S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}

/-- Coercion of `SAdelicSchwartz F S` to functions `SAdele F S → ℂ`. -/
instance : FunLike (SAdelicSchwartz F S) (SAdele F S) ℂ where
  coe f := f.toFun
  coe_injective _ _ h := SAdelicSchwartz.ext h

/-- Definitional coercion formula for `SAdelicSchwartz F S`. -/
theorem SAdelicSchwartz.coe_def (f : SAdelicSchwartz F S) :
    (f : SAdele F S → ℂ) = f.toFun := rfl

/-- Pointwise extensionality for `SAdelicSchwartz F S`. -/
theorem SAdelicSchwartz.ext_apply {f g : SAdelicSchwartz F S} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.coe_injective (funext h)

/-- Zero function in `SAdelicSchwartz F S`. -/
instance : Zero (SAdelicSchwartz F S) := ⟨⟨0, Submodule.zero_mem _⟩⟩

/-- Pointwise addition on `SAdelicSchwartz F S`. -/
instance : Add (SAdelicSchwartz F S) := ⟨fun f g ↦ ⟨f.1 + g.1, Submodule.add_mem _ f.2 g.2⟩⟩

/-- Pointwise negation on `SAdelicSchwartz F S`. -/
instance : Neg (SAdelicSchwartz F S) := ⟨fun f ↦ ⟨-f.1, Submodule.neg_mem _ f.2⟩⟩

/-- Pointwise subtraction on `SAdelicSchwartz F S`. -/
instance : Sub (SAdelicSchwartz F S) := ⟨fun f g ↦ ⟨f.1 - g.1, Submodule.sub_mem _ f.2 g.2⟩⟩

/-- Natural-number scalar multiplication on `SAdelicSchwartz F S`. -/
instance : SMul ℕ (SAdelicSchwartz F S) :=
  ⟨fun n f ↦ ⟨n • f.1, Submodule.smul_of_tower_mem _ n f.2⟩⟩

/-- Integer scalar multiplication on `SAdelicSchwartz F S`. -/
instance : SMul ℤ (SAdelicSchwartz F S) :=
  ⟨fun n f ↦ ⟨n • f.1, Submodule.smul_of_tower_mem _ n f.2⟩⟩

/-- Complex scalar multiplication on `SAdelicSchwartz F S`. -/
instance : SMul ℂ (SAdelicSchwartz F S) := ⟨fun c f ↦ ⟨c • f.1, Submodule.smul_mem _ c f.2⟩⟩

/-- Real scalar multiplication on `SAdelicSchwartz F S`. -/
instance : SMul ℝ (SAdelicSchwartz F S) :=
  ⟨fun r f ↦ ⟨(r : ℂ) • f.1, Submodule.smul_mem _ (r : ℂ) f.2⟩⟩

@[simp] theorem SAdelicSchwartz.zero_apply (x : SAdele F S) :
    (0 : SAdelicSchwartz F S) x = 0 := rfl

@[simp] theorem SAdelicSchwartz.add_apply (f g : SAdelicSchwartz F S) (x : SAdele F S) :
    (f + g) x = f x + g x := rfl

@[simp] theorem SAdelicSchwartz.neg_apply (f : SAdelicSchwartz F S) (x : SAdele F S) :
    (-f) x = -f x := rfl

@[simp] theorem SAdelicSchwartz.sub_apply (f g : SAdelicSchwartz F S) (x : SAdele F S) :
    (f - g) x = f x - g x := rfl

@[simp] theorem SAdelicSchwartz.smul_apply (c : ℂ) (f : SAdelicSchwartz F S) (x : SAdele F S) :
    (c • f) x = c * f x := rfl

@[simp] theorem SAdelicSchwartz.real_smul_apply (r : ℝ) (f : SAdelicSchwartz F S)
    (x : SAdele F S) : (r • f) x = (r : ℂ) * f x := rfl

/-- Additive commutative group structure on `SAdelicSchwartz F S`. -/
instance : AddCommGroup (SAdelicSchwartz F S) :=
  Function.Injective.addCommGroup SAdelicSchwartz.toFun
    (fun _ _ h ↦ SAdelicSchwartz.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex module structure on `SAdelicSchwartz F S`. -/
instance : Module ℂ (SAdelicSchwartz F S) :=
  Function.Injective.module ℂ
    { toFun := SAdelicSchwartz.toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ SAdelicSchwartz.ext h) (fun _ _ ↦ rfl)

/-- Real module structure on `SAdelicSchwartz F S` via `ℝ ↪ ℂ`. -/
instance : Module ℝ (SAdelicSchwartz F S) where
  one_smul _ := SAdelicSchwartz.ext_apply fun _ ↦ by simp
  mul_smul _ _ _ := SAdelicSchwartz.ext_apply fun _ ↦ by simp [mul_assoc]
  smul_zero _ := SAdelicSchwartz.ext_apply fun _ ↦ by simp
  smul_add _ _ _ := SAdelicSchwartz.ext_apply fun _ ↦ by simp
  add_smul _ _ _ := SAdelicSchwartz.ext_apply fun _ ↦ by simp [add_mul]
  zero_smul _ := SAdelicSchwartz.ext_apply fun _ ↦ by simp

/-- Scalar tower `IsScalarTower ℝ ℂ (SAdelicSchwartz F S)`. -/
instance : IsScalarTower ℝ ℂ (SAdelicSchwartz F S) where
  smul_assoc _ _ _ := SAdelicSchwartz.ext_apply fun _ ↦ by simp [mul_assoc]

/-- Pure product element $f_\infty \otimes f_f$ in `SAdelicSchwartz F S`. -/
noncomputable def SAdelicSchwartz.pure (f : ArchSchwartz F)
    (g : LocalBruhatSpace (FiniteSAdele F S)) : SAdelicSchwartz F S :=
  ⟨fun x ↦ archSchwartzEval f x.1 * g x.2, ⟨InductiveTensor.tmul f g, rfl⟩⟩

@[simp]
theorem SAdelicSchwartz.pure_apply (f : ArchSchwartz F)
    (g : LocalBruhatSpace (FiniteSAdele F S)) (x : SAdele F S) :
    SAdelicSchwartz.pure f g x = archSchwartzEval f x.1 * g x.2 := rfl

@[simp]
theorem SAdelicSchwartz.pure_add_left (f₁ f₂ : ArchSchwartz F)
    (g : LocalBruhatSpace (FiniteSAdele F S)) :
    SAdelicSchwartz.pure (f₁ + f₂) g =
      SAdelicSchwartz.pure f₁ g + SAdelicSchwartz.pure f₂ g :=
  SAdelicSchwartz.ext_apply fun x ↦ by
    rw [SAdelicSchwartz.pure_apply, SAdelicSchwartz.add_apply, SAdelicSchwartz.pure_apply,
      SAdelicSchwartz.pure_apply, archSchwartzEval_add, add_mul]

@[simp]
theorem SAdelicSchwartz.pure_add_right (f : ArchSchwartz F)
    (g₁ g₂ : LocalBruhatSpace (FiniteSAdele F S)) :
    SAdelicSchwartz.pure f (g₁ + g₂) =
      SAdelicSchwartz.pure f g₁ + SAdelicSchwartz.pure f g₂ :=
  SAdelicSchwartz.ext_apply fun x ↦ by
    rw [SAdelicSchwartz.pure_apply, SAdelicSchwartz.add_apply, SAdelicSchwartz.pure_apply,
      SAdelicSchwartz.pure_apply, LocalBruhatSpace.add_apply, mul_add]

@[simp]
theorem SAdelicSchwartz.pure_smul_left (c : ℂ) (f : ArchSchwartz F)
    (g : LocalBruhatSpace (FiniteSAdele F S)) :
    SAdelicSchwartz.pure (c • f) g = c • SAdelicSchwartz.pure f g :=
  SAdelicSchwartz.ext_apply fun x ↦ by
    rw [SAdelicSchwartz.pure_apply, SAdelicSchwartz.smul_apply, SAdelicSchwartz.pure_apply,
      archSchwartzEval_smul, mul_assoc]

@[simp]
theorem SAdelicSchwartz.pure_smul_right (c : ℂ) (f : ArchSchwartz F)
    (g : LocalBruhatSpace (FiniteSAdele F S)) :
    SAdelicSchwartz.pure f (c • g) = c • SAdelicSchwartz.pure f g :=
  SAdelicSchwartz.ext_apply fun x ↦ by
    rw [SAdelicSchwartz.pure_apply, SAdelicSchwartz.smul_apply, SAdelicSchwartz.pure_apply,
      LocalBruhatSpace.smul_apply, mul_left_comm]

variable (F S) in
/-- Canonical algebraic `ℂ`-linear equivalence between the inductive tensor product and the
function space `SAdelicSchwartz F S`. -/
noncomputable def sAdelicFromTensorLE :
    InductiveTensor ℂ (ArchSchwartz F) (LocalBruhatSpace (FiniteSAdele F S)) ≃ₗ[ℂ]
      SAdelicSchwartz F S :=
  (evalTensorRangeEquiv (F := F) (bruhatBasis (FiniteSAdele F S))).trans
    { toFun := fun ⟨f, hf⟩ ↦ ⟨f, hf⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨f, hf⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem sAdelicFromTensorLE_tmul (f : ArchSchwartz F)
    (g : LocalBruhatSpace (FiniteSAdele F S)) :
    sAdelicFromTensorLE F S (InductiveTensor.tmul f g) = SAdelicSchwartz.pure f g := by
  ext x; rfl

@[simp]
theorem sAdelicFromTensorLE_symm_pure (f : ArchSchwartz F)
    (g : LocalBruhatSpace (FiniteSAdele F S)) :
    (sAdelicFromTensorLE F S).symm (SAdelicSchwartz.pure f g) = InductiveTensor.tmul f g := by
  rw [← sAdelicFromTensorLE_tmul, LinearEquiv.symm_apply_apply]

/-- The inductive-tensor locally convex topology on `SAdelicSchwartz F S`. -/
@[instance_reducible]
noncomputable instance SAdelicSchwartz.instTopologicalSpace :
    TopologicalSpace (SAdelicSchwartz F S) :=
  TopologicalSpace.coinduced (sAdelicFromTensorLE F S) inferInstance

private theorem sAdelic_top_eq_induced :
    SAdelicSchwartz.instTopologicalSpace (F := F) (S := S) =
      TopologicalSpace.induced (sAdelicFromTensorLE F S).symm inferInstance :=
  (congrFun ((sAdelicFromTensorLE F S).toEquiv.induced_symm) inferInstance).symm

/-- Additive topological group structure on `SAdelicSchwartz F S`. -/
instance SAdelicSchwartz.instIsTopologicalAddGroup :
    IsTopologicalAddGroup (SAdelicSchwartz F S) := by
  rw [sAdelic_top_eq_induced]
  exact isTopologicalAddGroup_induced (sAdelicFromTensorLE F S).symm.toLinearMap.toAddMonoidHom

/-- Canonical additive uniform structure on `SAdelicSchwartz F S`. -/
noncomputable instance SAdelicSchwartz.instUniformSpace : UniformSpace (SAdelicSchwartz F S) :=
  IsTopologicalAddGroup.rightUniformSpace (SAdelicSchwartz F S)

/-- Uniform additive group structure on `SAdelicSchwartz F S`. -/
instance SAdelicSchwartz.instIsUniformAddGroup : IsUniformAddGroup (SAdelicSchwartz F S) :=
  isUniformAddGroup_of_addCommGroup

/-- Continuous real scalar multiplication on `SAdelicSchwartz F S`. -/
instance SAdelicSchwartz.instContinuousSMulReal : ContinuousSMul ℝ (SAdelicSchwartz F S) := by
  rw [sAdelic_top_eq_induced]
  exact continuousSMul_induced ((sAdelicFromTensorLE F S).symm.toLinearMap.restrictScalars ℝ)

/-- Continuous complex scalar multiplication on `SAdelicSchwartz F S`. -/
instance SAdelicSchwartz.instContinuousSMulComplex : ContinuousSMul ℂ (SAdelicSchwartz F S) := by
  rw [sAdelic_top_eq_induced]
  exact continuousSMul_induced (sAdelicFromTensorLE F S).symm.toLinearMap

/-- Real locally convex space structure on `SAdelicSchwartz F S`. -/
instance SAdelicSchwartz.instLocallyConvexSpaceReal :
    LocallyConvexSpace ℝ (SAdelicSchwartz F S) := by
  rw [sAdelic_top_eq_induced]
  exact LocallyConvexSpace.induced ((sAdelicFromTensorLE F S).symm.toLinearMap.restrictScalars ℝ)

/-- Complex locally convex space structure on `SAdelicSchwartz F S`. -/
instance SAdelicSchwartz.instLocallyConvexSpaceComplex :
    LocallyConvexSpace ℂ (SAdelicSchwartz F S) := LocallyConvexSpace.of_real

/-- Complex polynormable space structure on `SAdelicSchwartz F S`. -/
instance SAdelicSchwartz.instPolynormableSpaceComplex :
    PolynormableSpace ℂ (SAdelicSchwartz F S) := LocallyConvexSpace.toPolynormableSpace

variable (F S) in
/-- Canonical continuous linear equivalence identifying `InductiveTensor ℂ (ArchSchwartz F)
(LocalBruhatSpace (FiniteSAdele F S))` with `SAdelicSchwartz F S`. -/
noncomputable def sAdelicFromTensorCLE :
    InductiveTensor ℂ (ArchSchwartz F) (LocalBruhatSpace (FiniteSAdele F S)) ≃L[ℂ]
      SAdelicSchwartz F S where
  toLinearEquiv := sAdelicFromTensorLE F S
  continuous_toFun := continuous_coinduced_rng
  continuous_invFun := by
    change @Continuous (SAdelicSchwartz F S)
      (InductiveTensor ℂ (ArchSchwartz F) (LocalBruhatSpace (FiniteSAdele F S)))
      SAdelicSchwartz.instTopologicalSpace inferInstance (sAdelicFromTensorLE F S).symm
    rw [sAdelic_top_eq_induced]
    exact continuous_induced_dom

@[simp]
theorem sAdelicFromTensorCLE_tmul (f : ArchSchwartz F)
    (g : LocalBruhatSpace (FiniteSAdele F S)) :
    sAdelicFromTensorCLE F S (InductiveTensor.tmul f g) = SAdelicSchwartz.pure f g := rfl

@[simp]
theorem sAdelicFromTensorCLE_symm_pure (f : ArchSchwartz F)
    (g : LocalBruhatSpace (FiniteSAdele F S)) :
    (sAdelicFromTensorCLE F S).symm (SAdelicSchwartz.pure f g) = InductiveTensor.tmul f g := by
  rw [← sAdelicFromTensorCLE_tmul, ContinuousLinearEquiv.symm_apply_apply]

/-- Universal property for continuous linear maps out of `SAdelicSchwartz F S`. -/
theorem SAdelicSchwartz.continuous_iff_continuous_pure {G : Type*} [AddCommGroup G] [Module ℂ G]
    [Module ℝ G] [IsScalarTower ℝ ℂ G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G] (T : SAdelicSchwartz F S →ₗ[ℂ] G) :
    Continuous T ↔
      (∀ g : LocalBruhatSpace (FiniteSAdele F S),
        Continuous (fun f : ArchSchwartz F ↦ T (SAdelicSchwartz.pure f g))) ∧
      (∀ f : ArchSchwartz F, Continuous
        (fun g : LocalBruhatSpace (FiniteSAdele F S) ↦ T (SAdelicSchwartz.pure f g))) := by
  let e := sAdelicFromTensorCLE F S
  have hcomp : Continuous T ↔ Continuous (T.comp e.toLinearMap) :=
    ⟨fun h ↦ h.comp e.continuous, fun h ↦ by
      have hT : (T : SAdelicSchwartz F S → G) = (T.comp e.toLinearMap) ∘ e.symm := by
        ext x; simp
      rw [hT]; exact h.comp e.symm.continuous⟩
  rw [hcomp]
  let B : ArchSchwartz F →ₗ[ℂ] LocalBruhatSpace (FiniteSAdele F S) →ₗ[ℂ] G :=
    { toFun := fun f ↦
        { toFun := fun g ↦ T (SAdelicSchwartz.pure f g)
          map_add' := fun g₁ g₂ ↦ by simp
          map_smul' := fun c g ↦ by simp }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ by simp
      map_smul' := fun c f ↦ LinearMap.ext fun g ↦ by simp }
  have hlift : T.comp e.toLinearMap =
      (TensorProduct.lift B).comp (InductiveTensor.equiv (𝕜 := ℂ)).toLinearMap := by
    refine LinearMap.ext fun ⟨t⟩ ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul f g =>
      change T (sAdelicFromTensorCLE F S (InductiveTensor.tmul f g)) = B f g
      rw [sAdelicFromTensorCLE_tmul]; rfl
    | add x y ihx ihy =>
      change T (e (InductiveTensor.mk x + InductiveTensor.mk y)) =
        TensorProduct.lift B (x + y)
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) ihx ihy
  rw [hlift]
  exact InductiveTensor.continuous_lift_iff B

end SAdelicInstances

section GlobalAdelicInstances

variable {F}

/-- Coercion of `GlobalAdelicSchwartz F` to functions `𝔸[F] → ℂ`. -/
instance : FunLike (GlobalAdelicSchwartz F) 𝔸[F] ℂ where
  coe f := f.toFun
  coe_injective _ _ h := GlobalAdelicSchwartz.ext h

/-- Definitional coercion formula for `GlobalAdelicSchwartz F`. -/
theorem GlobalAdelicSchwartz.coe_def (f : GlobalAdelicSchwartz F) : (f : 𝔸[F] → ℂ) = f.toFun := rfl

/-- Pointwise extensionality for `GlobalAdelicSchwartz F`. -/
theorem GlobalAdelicSchwartz.ext_apply {f g : GlobalAdelicSchwartz F} (h : ∀ x, f x = g x) :
    f = g :=
  DFunLike.coe_injective (funext h)

/-- Zero function in `GlobalAdelicSchwartz F`. -/
instance : Zero (GlobalAdelicSchwartz F) := ⟨⟨0, Submodule.zero_mem _⟩⟩

/-- Pointwise addition on `GlobalAdelicSchwartz F`. -/
instance : Add (GlobalAdelicSchwartz F) := ⟨fun f g ↦ ⟨f.1 + g.1, Submodule.add_mem _ f.2 g.2⟩⟩

/-- Pointwise negation on `GlobalAdelicSchwartz F`. -/
instance : Neg (GlobalAdelicSchwartz F) := ⟨fun f ↦ ⟨-f.1, Submodule.neg_mem _ f.2⟩⟩

/-- Pointwise subtraction on `GlobalAdelicSchwartz F`. -/
instance : Sub (GlobalAdelicSchwartz F) := ⟨fun f g ↦ ⟨f.1 - g.1, Submodule.sub_mem _ f.2 g.2⟩⟩

/-- Natural-number scalar multiplication on `GlobalAdelicSchwartz F`. -/
instance : SMul ℕ (GlobalAdelicSchwartz F) :=
  ⟨fun n f ↦ ⟨n • f.1, Submodule.smul_of_tower_mem _ n f.2⟩⟩

/-- Integer scalar multiplication on `GlobalAdelicSchwartz F`. -/
instance : SMul ℤ (GlobalAdelicSchwartz F) :=
  ⟨fun n f ↦ ⟨n • f.1, Submodule.smul_of_tower_mem _ n f.2⟩⟩

/-- Complex scalar multiplication on `GlobalAdelicSchwartz F`. -/
instance : SMul ℂ (GlobalAdelicSchwartz F) := ⟨fun c f ↦ ⟨c • f.1, Submodule.smul_mem _ c f.2⟩⟩

/-- Real scalar multiplication on `GlobalAdelicSchwartz F`. -/
instance : SMul ℝ (GlobalAdelicSchwartz F) :=
  ⟨fun r f ↦ ⟨(r : ℂ) • f.1, Submodule.smul_mem _ (r : ℂ) f.2⟩⟩

@[simp] theorem GlobalAdelicSchwartz.zero_apply (x : 𝔸[F]) :
    (0 : GlobalAdelicSchwartz F) x = 0 := rfl

@[simp] theorem GlobalAdelicSchwartz.add_apply (f g : GlobalAdelicSchwartz F) (x : 𝔸[F]) :
    (f + g) x = f x + g x := rfl

@[simp] theorem GlobalAdelicSchwartz.neg_apply (f : GlobalAdelicSchwartz F) (x : 𝔸[F]) :
    (-f) x = -f x := rfl

@[simp] theorem GlobalAdelicSchwartz.sub_apply (f g : GlobalAdelicSchwartz F) (x : 𝔸[F]) :
    (f - g) x = f x - g x := rfl

@[simp] theorem GlobalAdelicSchwartz.smul_apply (c : ℂ) (f : GlobalAdelicSchwartz F)
    (x : 𝔸[F]) : (c • f) x = c * f x := rfl

@[simp] theorem GlobalAdelicSchwartz.real_smul_apply (r : ℝ) (f : GlobalAdelicSchwartz F)
    (x : 𝔸[F]) : (r • f) x = (r : ℂ) * f x := rfl

/-- Additive commutative group structure on `GlobalAdelicSchwartz F`. -/
instance : AddCommGroup (GlobalAdelicSchwartz F) :=
  Function.Injective.addCommGroup GlobalAdelicSchwartz.toFun
    (fun _ _ h ↦ GlobalAdelicSchwartz.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex module structure on `GlobalAdelicSchwartz F`. -/
instance : Module ℂ (GlobalAdelicSchwartz F) :=
  Function.Injective.module ℂ
    { toFun := GlobalAdelicSchwartz.toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ GlobalAdelicSchwartz.ext h) (fun _ _ ↦ rfl)

/-- Real module structure on `GlobalAdelicSchwartz F` via `ℝ ↪ ℂ`. -/
instance : Module ℝ (GlobalAdelicSchwartz F) where
  one_smul _ := GlobalAdelicSchwartz.ext_apply fun _ ↦ by simp
  mul_smul _ _ _ := GlobalAdelicSchwartz.ext_apply fun _ ↦ by simp [mul_assoc]
  smul_zero _ := GlobalAdelicSchwartz.ext_apply fun _ ↦ by simp
  smul_add _ _ _ := GlobalAdelicSchwartz.ext_apply fun _ ↦ by simp
  add_smul _ _ _ := GlobalAdelicSchwartz.ext_apply fun _ ↦ by simp [add_mul]
  zero_smul _ := GlobalAdelicSchwartz.ext_apply fun _ ↦ by simp

/-- Scalar tower `IsScalarTower ℝ ℂ (GlobalAdelicSchwartz F)`. -/
instance : IsScalarTower ℝ ℂ (GlobalAdelicSchwartz F) where
  smul_assoc _ _ _ := GlobalAdelicSchwartz.ext_apply fun _ ↦ by simp [mul_assoc]

/-- Pure product element $f_\infty \otimes f_f$ in `GlobalAdelicSchwartz F`. -/
noncomputable def GlobalAdelicSchwartz.pure (f : ArchSchwartz F)
    (g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) :
    GlobalAdelicSchwartz F :=
  ⟨fun x ↦ archSchwartzEval f x.1 * g x.2, ⟨InductiveTensor.tmul f g, rfl⟩⟩

@[simp]
theorem GlobalAdelicSchwartz.pure_apply (f : ArchSchwartz F)
    (g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) (x : 𝔸[F]) :
    GlobalAdelicSchwartz.pure f g x = archSchwartzEval f x.1 * g x.2 := rfl

@[simp]
theorem GlobalAdelicSchwartz.pure_add_left (f₁ f₂ : ArchSchwartz F)
    (g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) :
    GlobalAdelicSchwartz.pure (f₁ + f₂) g =
      GlobalAdelicSchwartz.pure f₁ g + GlobalAdelicSchwartz.pure f₂ g :=
  GlobalAdelicSchwartz.ext_apply fun x ↦ by
    rw [GlobalAdelicSchwartz.pure_apply, GlobalAdelicSchwartz.add_apply,
      GlobalAdelicSchwartz.pure_apply, GlobalAdelicSchwartz.pure_apply, archSchwartzEval_add,
      add_mul]

@[simp]
theorem GlobalAdelicSchwartz.pure_add_right (f : ArchSchwartz F)
    (g₁ g₂ : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) :
    GlobalAdelicSchwartz.pure f (g₁ + g₂) =
      GlobalAdelicSchwartz.pure f g₁ + GlobalAdelicSchwartz.pure f g₂ :=
  GlobalAdelicSchwartz.ext_apply fun x ↦ by
    rw [GlobalAdelicSchwartz.pure_apply, GlobalAdelicSchwartz.add_apply,
      GlobalAdelicSchwartz.pure_apply, GlobalAdelicSchwartz.pure_apply,
      LocalBruhatSpace.add_apply, mul_add]

@[simp]
theorem GlobalAdelicSchwartz.pure_smul_left (c : ℂ) (f : ArchSchwartz F)
    (g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) :
    GlobalAdelicSchwartz.pure (c • f) g = c • GlobalAdelicSchwartz.pure f g :=
  GlobalAdelicSchwartz.ext_apply fun x ↦ by
    rw [GlobalAdelicSchwartz.pure_apply, GlobalAdelicSchwartz.smul_apply,
      GlobalAdelicSchwartz.pure_apply, archSchwartzEval_smul, mul_assoc]

@[simp]
theorem GlobalAdelicSchwartz.pure_smul_right (c : ℂ) (f : ArchSchwartz F)
    (g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) :
    GlobalAdelicSchwartz.pure f (c • g) = c • GlobalAdelicSchwartz.pure f g :=
  GlobalAdelicSchwartz.ext_apply fun x ↦ by
    rw [GlobalAdelicSchwartz.pure_apply, GlobalAdelicSchwartz.smul_apply,
      GlobalAdelicSchwartz.pure_apply, LocalBruhatSpace.smul_apply, mul_left_comm]

variable (F) in
/-- Canonical algebraic `ℂ`-linear equivalence between the global inductive tensor product and
the function space `GlobalAdelicSchwartz F`. -/
noncomputable def adelicFromTensorLE :
    InductiveTensor ℂ (ArchSchwartz F)
      (LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) ≃ₗ[ℂ]
        GlobalAdelicSchwartz F :=
  (evalTensorRangeEquiv
    (F := F) (bruhatBasis (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F))).trans
    { toFun := fun ⟨f, hf⟩ ↦ ⟨f, hf⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨f, hf⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem adelicFromTensorLE_tmul (f : ArchSchwartz F)
    (g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) :
    adelicFromTensorLE F (InductiveTensor.tmul f g) = GlobalAdelicSchwartz.pure f g := by
  ext x; rfl

@[simp]
theorem adelicFromTensorLE_symm_pure (f : ArchSchwartz F)
    (g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) :
    (adelicFromTensorLE F).symm (GlobalAdelicSchwartz.pure f g) = InductiveTensor.tmul f g := by
  rw [← adelicFromTensorLE_tmul, LinearEquiv.symm_apply_apply]

/-- The inductive-tensor locally convex topology on `GlobalAdelicSchwartz F`. -/
@[instance_reducible]
noncomputable instance GlobalAdelicSchwartz.instTopologicalSpace :
    TopologicalSpace (GlobalAdelicSchwartz F) :=
  TopologicalSpace.coinduced (adelicFromTensorLE F) inferInstance

private theorem adelic_top_eq_induced :
    GlobalAdelicSchwartz.instTopologicalSpace (F := F) =
      TopologicalSpace.induced (adelicFromTensorLE F).symm inferInstance :=
  (congrFun ((adelicFromTensorLE F).toEquiv.induced_symm) inferInstance).symm

/-- Additive topological group structure on `GlobalAdelicSchwartz F`. -/
instance GlobalAdelicSchwartz.instIsTopologicalAddGroup :
    IsTopologicalAddGroup (GlobalAdelicSchwartz F) := by
  rw [adelic_top_eq_induced]
  exact isTopologicalAddGroup_induced (adelicFromTensorLE F).symm.toLinearMap.toAddMonoidHom

/-- Canonical additive uniform structure on `GlobalAdelicSchwartz F`. -/
noncomputable instance GlobalAdelicSchwartz.instUniformSpace :
    UniformSpace (GlobalAdelicSchwartz F) :=
  IsTopologicalAddGroup.rightUniformSpace (GlobalAdelicSchwartz F)

/-- Uniform additive group structure on `GlobalAdelicSchwartz F`. -/
instance GlobalAdelicSchwartz.instIsUniformAddGroup :
    IsUniformAddGroup (GlobalAdelicSchwartz F) :=
  isUniformAddGroup_of_addCommGroup

/-- Continuous real scalar multiplication on `GlobalAdelicSchwartz F`. -/
instance GlobalAdelicSchwartz.instContinuousSMulReal :
    ContinuousSMul ℝ (GlobalAdelicSchwartz F) := by
  rw [adelic_top_eq_induced]
  exact continuousSMul_induced ((adelicFromTensorLE F).symm.toLinearMap.restrictScalars ℝ)

/-- Continuous complex scalar multiplication on `GlobalAdelicSchwartz F`. -/
instance GlobalAdelicSchwartz.instContinuousSMulComplex :
    ContinuousSMul ℂ (GlobalAdelicSchwartz F) := by
  rw [adelic_top_eq_induced]
  exact continuousSMul_induced (adelicFromTensorLE F).symm.toLinearMap

/-- Real locally convex space structure on `GlobalAdelicSchwartz F`. -/
instance GlobalAdelicSchwartz.instLocallyConvexSpaceReal :
    LocallyConvexSpace ℝ (GlobalAdelicSchwartz F) := by
  rw [adelic_top_eq_induced]
  exact LocallyConvexSpace.induced ((adelicFromTensorLE F).symm.toLinearMap.restrictScalars ℝ)

/-- Complex locally convex space structure on `GlobalAdelicSchwartz F`. -/
instance GlobalAdelicSchwartz.instLocallyConvexSpaceComplex :
    LocallyConvexSpace ℂ (GlobalAdelicSchwartz F) := LocallyConvexSpace.of_real

/-- Complex polynormable space structure on `GlobalAdelicSchwartz F`. -/
instance GlobalAdelicSchwartz.instPolynormableSpaceComplex :
    PolynormableSpace ℂ (GlobalAdelicSchwartz F) := LocallyConvexSpace.toPolynormableSpace

variable (F) in
/-- Canonical continuous linear equivalence identifying
`InductiveTensor ℂ (ArchSchwartz F) (LocalBruhatSpace (FiniteAdeleRing (𝓞 F) F))` with
`GlobalAdelicSchwartz F`. -/
noncomputable def adelicFromTensorCLE :
    InductiveTensor ℂ (ArchSchwartz F)
      (LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) ≃L[ℂ]
        GlobalAdelicSchwartz F where
  toLinearEquiv := adelicFromTensorLE F
  continuous_toFun := continuous_coinduced_rng
  continuous_invFun := by
    change @Continuous (GlobalAdelicSchwartz F)
      (InductiveTensor ℂ (ArchSchwartz F)
        (LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)))
      GlobalAdelicSchwartz.instTopologicalSpace inferInstance (adelicFromTensorLE F).symm
    rw [adelic_top_eq_induced]
    exact continuous_induced_dom

@[simp]
theorem adelicFromTensorCLE_tmul (f : ArchSchwartz F)
    (g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) :
    adelicFromTensorCLE F (InductiveTensor.tmul f g) = GlobalAdelicSchwartz.pure f g := rfl

@[simp]
theorem adelicFromTensorCLE_symm_pure (f : ArchSchwartz F)
    (g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F)) :
    (adelicFromTensorCLE F).symm (GlobalAdelicSchwartz.pure f g) = InductiveTensor.tmul f g := by
  rw [← adelicFromTensorCLE_tmul, ContinuousLinearEquiv.symm_apply_apply]

/-- Universal property for continuous linear maps out of `GlobalAdelicSchwartz F`. -/
theorem GlobalAdelicSchwartz.continuous_iff_continuous_pure {G : Type*} [AddCommGroup G]
    [Module ℂ G] [Module ℝ G] [IsScalarTower ℝ ℂ G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [ContinuousSMul ℝ G] [LocallyConvexSpace ℝ G]
    (T : GlobalAdelicSchwartz F →ₗ[ℂ] G) :
    Continuous T ↔
      (∀ g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F),
        Continuous (fun f : ArchSchwartz F ↦ T (GlobalAdelicSchwartz.pure f g))) ∧
      (∀ f : ArchSchwartz F,
        Continuous (fun g : LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) ↦
          T (GlobalAdelicSchwartz.pure f g))) := by
  let e := adelicFromTensorCLE F
  have hcomp : Continuous T ↔ Continuous (T.comp e.toLinearMap) :=
    ⟨fun h ↦ h.comp e.continuous, fun h ↦ by
      have hT : (T : GlobalAdelicSchwartz F → G) = (T.comp e.toLinearMap) ∘ e.symm := by
        ext x; simp
      rw [hT]; exact h.comp e.symm.continuous⟩
  rw [hcomp]
  let B : ArchSchwartz F →ₗ[ℂ]
      LocalBruhatSpace (IsDedekindDomain.FiniteAdeleRing (𝓞 F) F) →ₗ[ℂ] G :=
    { toFun := fun f ↦
        { toFun := fun g ↦ T (GlobalAdelicSchwartz.pure f g)
          map_add' := fun g₁ g₂ ↦ by simp
          map_smul' := fun c g ↦ by simp }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ by simp
      map_smul' := fun c f ↦ LinearMap.ext fun g ↦ by simp }
  have hlift : T.comp e.toLinearMap =
      (TensorProduct.lift B).comp (InductiveTensor.equiv (𝕜 := ℂ)).toLinearMap := by
    refine LinearMap.ext fun ⟨t⟩ ↦ ?_
    induction t using TensorProduct.inductionOn with
    | tmul f g =>
      change T (adelicFromTensorCLE F (InductiveTensor.tmul f g)) = B f g
      rw [adelicFromTensorCLE_tmul]; rfl
    | add x y ihx ihy =>
      change T (e (InductiveTensor.mk x + InductiveTensor.mk y)) =
        TensorProduct.lift B (x + y)
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) ihx ihy
  rw [hlift]
  exact InductiveTensor.continuous_lift_iff B

end GlobalAdelicInstances

end FunctionSpaces

end NumberField.AdelicSchwartz
