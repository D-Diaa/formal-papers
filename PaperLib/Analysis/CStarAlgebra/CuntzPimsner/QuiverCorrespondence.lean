/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CStarAlgebra.CuntzPimsner.Correspondence
public import PaperLib.Analysis.CStarAlgebra.CuntzPimsner.ModuleCompletion
public import PaperLib.Analysis.CStarAlgebra.CuntzPimsner.TopologicalQuiver
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UrysohnsLemma

/-!
# The Quiver `C*`-Correspondence and Muhly–Tomforde's Theorem

Constructs `PreQuiverModule E`, its completion `QuiverModule E`, `toCorrespondence E`
(`(X_E, C₀(E^0))`), `mulOp E` (`σ_E`), the finite-rank partition formula, and Muhly–Tomforde's
theorems on `ker φ_E` and `J_{X_E} = C₀(E.regSet)`. All results use standard Lean axioms.

## Main definitions

* `PaperLib.TopologicalQuiver.PreQuiverModule`, `PaperLib.TopologicalQuiver.QuiverModule`,
  `PaperLib.TopologicalQuiver.coeQuiverModule`: pre-Hilbert module, completion, and inclusion.
* `PaperLib.TopologicalQuiver.bcfMulOp`, `PaperLib.TopologicalQuiver.leftAct`,
  `PaperLib.TopologicalQuiver.mulOp`, `PaperLib.TopologicalQuiver.toCorrespondence`: multiplication
  representations and quiver `C*`-correspondence `(X_E, C₀(E.Vertex, ℂ))`.
* `PaperLib.TopologicalQuiver.pullbackFinSource`, `PaperLib.TopologicalQuiver.pullbackRegSource`.

## Main results

* `PaperLib.TopologicalQuiver.dense_span_leftAct_range`, `PaperLib.TopologicalQuiver.leftAct_one`,
  `PaperLib.TopologicalQuiver.right_smul_one`, `PaperLib.TopologicalQuiver.leftAct_eq_zero_iff`,
  `PaperLib.TopologicalQuiver.mul_leftAct_eq_zero_iff`,
  `PaperLib.TopologicalQuiver.leftAct_eq_mulOp_pullbackRegSource`: nondegeneracy, unitality,
  and kernel characterizations for `φ_E`.
* `PaperLib.TopologicalQuiver.exists_partition_rankOne_sum_mulOp`,
  `PaperLib.TopologicalQuiver.mulOp_mem_compactIdeal_of_isLocalHomeomorphAt`,
  `PaperLib.TopologicalQuiver.leftAct_mem_compactIdeal_iff`,
  `PaperLib.TopologicalQuiver.mem_katsuraIdeal_toCorrespondence_iff`,
  `PaperLib.TopologicalQuiver.exists_mem_and_notMem_katsuraIdeal_twoVertexQuiver`: rank-one
  decomposition, compactness, Katsura ideal `J_{X_E} = C₀(E.regSet)`, and witness.

## References

* P. S. Muhly and M. Tomforde, "Topological Quivers", *Internat. J. Math.* **16** (2005), 693–755,
  `doi:10.1142/s0129167x05003077`.
* T. Katsura, "On $C^*$-algebras associated with $C^*$-correspondences", *J. Funct. Anal.* **217**
  (2004), 366–401, `doi:10.1016/j.jfa.2004.03.010`.
* N. J. Fowler, P. S. Muhly, and I. Raeburn, "Representations of Cuntz–Pimsner algebras",
  *Indiana Univ. Math. J.* **52** (2003), 569–606, `doi:10.1512/iumj.2003.52.2125`.
* E. C. Lance, *Hilbert $C^*$-Modules*, CUP (1995), `doi:10.1017/cbo9780511526206`;
  K. R. Davidson, *$C^*$-Algebras by Example*, AMS (1996), `doi:10.1090/fim/006`.
-/

public section

open scoped CompactlySupported ComplexOrder CStarAlgebra InnerProductSpace Topology ZeroAtInfty
open BoundedContinuousFunction Filter MeasureTheory MulOpposite Topology PaperLib
  PaperLib.CStarAlgebra PaperLib.CStarModule _root_.CStarAlgebra _root_.CStarModule
  _root_.CStarModule.AdjointableEnd

universe u

namespace PaperLib.TopologicalQuiver

/-! ### Spectral Order on Vertex Algebras and `PreQuiverModule E` -/

/-- Canonical `C*`-algebraic spectral partial order on the vertex algebra `C₀(E.Vertex, ℂ)`. -/
noncomputable scoped instance instPartialOrderVertexC0 (E : TopologicalQuiver.{u}) :
    PartialOrder C₀(E.Vertex, ℂ) := _root_.CStarAlgebra.spectralOrder C₀(E.Vertex, ℂ)

/-- Canonical `StarOrderedRing` structure on the vertex algebra `C₀(E.Vertex, ℂ)`. -/
scoped instance instStarOrderedRingVertexC0 (E : TopologicalQuiver.{u}) :
    StarOrderedRing C₀(E.Vertex, ℂ) := _root_.CStarAlgebra.spectralOrderedRing C₀(E.Vertex, ℂ)

/-- Compactly supported multiplication `(h • ξ)(e) = h(e) * ξ(e)` for a continuous function `h` on
`E.Edge` and `ξ : C_c(E.Edge, ℂ)`. -/
noncomputable def mulCC {E : TopologicalQuiver.{u}} (h : E.Edge → ℂ) (hh : Continuous h)
    (ξ : C_c(E.Edge, ℂ)) : C_c(E.Edge, ℂ) :=
  ⟨⟨fun e ↦ h e * ξ e, hh.mul ξ.continuous⟩, ξ.hasCompactSupport.mul_left⟩

@[simp, grind =] lemma mulCC_apply {E : TopologicalQuiver.{u}} (h : E.Edge → ℂ) (hh : Continuous h)
    (ξ : C_c(E.Edge, ℂ)) (e : E.Edge) : mulCC h hh ξ e = h e * ξ e := by unfold mulCC; rfl

/-- The pre-Hilbert right `C₀(E.Vertex, ℂ)`-module `C_c(E.Edge, ℂ)` associated to a topological
quiver `E`, equipped with the quiver inner product `⟪ξ, η⟫ = op (E.innerFun ξ η)` and module
norm `‖ξ‖ = √‖E.innerFun ξ ξ‖`. -/
@[ext]
structure PreQuiverModule (E : TopologicalQuiver.{u}) : Type u where
  /-- Underlying compactly supported continuous function on `E.Edge`. -/
  toFun : C_c(E.Edge, ℂ)

namespace PreQuiverModule

section Basic
variable {E : TopologicalQuiver.{u}}

/-- Function coercion on `PreQuiverModule E`. -/
instance instFunLike : FunLike (PreQuiverModule E) E.Edge ℂ where
  coe ξ := ξ.toFun
  coe_injective ξ η h := by cases ξ; cases η; congr 1; exact DFunLike.coe_injective h

@[simp, grind =] lemma coe_toFun (ξ : PreQuiverModule E) : (ξ.toFun : E.Edge → ℂ) = ξ := by rfl
@[simp, grind =] lemma mk_apply (ξ : C_c(E.Edge, ℂ)) (e : E.Edge) :
    (⟨ξ⟩ : PreQuiverModule E) e = ξ e := by rfl

lemma toFun_injective : Function.Injective (toFun : PreQuiverModule E → C_c(E.Edge, ℂ)) :=
  fun ξ η h ↦ by cases ξ; cases η; congr

/-- Zero element of `PreQuiverModule E`. -/
noncomputable instance instZero : Zero (PreQuiverModule E) := ⟨⟨0⟩⟩
/-- Addition on `PreQuiverModule E`. -/
noncomputable instance instAdd : Add (PreQuiverModule E) := ⟨fun ξ η ↦ ⟨ξ.toFun + η.toFun⟩⟩
/-- Negation on `PreQuiverModule E`. -/
noncomputable instance instNeg : Neg (PreQuiverModule E) := ⟨fun ξ ↦ ⟨-ξ.toFun⟩⟩
/-- Subtraction on `PreQuiverModule E`. -/
noncomputable instance instSub : Sub (PreQuiverModule E) := ⟨fun ξ η ↦ ⟨ξ.toFun - η.toFun⟩⟩
/-- Natural-number scalar multiplication on `PreQuiverModule E`. -/
noncomputable instance instSMulNat : SMul ℕ (PreQuiverModule E) := ⟨fun n ξ ↦ ⟨n • ξ.toFun⟩⟩
/-- Integer scalar multiplication on `PreQuiverModule E`. -/
noncomputable instance instSMulInt : SMul ℤ (PreQuiverModule E) := ⟨fun n ξ ↦ ⟨n • ξ.toFun⟩⟩
/-- Complex scalar multiplication on `PreQuiverModule E`. -/
noncomputable instance instSMulComplex : SMul ℂ (PreQuiverModule E) := ⟨fun c ξ ↦ ⟨c • ξ.toFun⟩⟩

@[simp, grind =] lemma toFun_zero : (0 : PreQuiverModule E).toFun = 0 := by rfl
@[simp, grind =] lemma toFun_add (ξ η : PreQuiverModule E) :
    (ξ + η).toFun = ξ.toFun + η.toFun := by rfl
@[simp, grind =] lemma toFun_smul_complex (c : ℂ) (ξ : PreQuiverModule E) :
    (c • ξ).toFun = c • ξ.toFun := by rfl
@[simp, grind =] lemma zero_apply (e : E.Edge) : (0 : PreQuiverModule E) e = 0 := by rfl
@[simp, grind =] lemma add_apply (ξ η : PreQuiverModule E) (e : E.Edge) :
    (ξ + η) e = ξ e + η e := by rfl
@[simp, grind =] lemma smul_complex_apply (c : ℂ) (ξ : PreQuiverModule E) (e : E.Edge) :
    (c • ξ) e = c * ξ e := by rfl

/-- Additive commutative group structure on `PreQuiverModule E`. -/
noncomputable instance instAddCommGroup : AddCommGroup (PreQuiverModule E) :=
  toFun_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Forgetting `PreQuiverModule` to `C_c(E.Edge, ℂ)` as an additive monoid homomorphism. -/
@[expose]
noncomputable def toFunAddHom : PreQuiverModule E →+ C_c(E.Edge, ℂ) := ⟨⟨toFun, rfl⟩, fun _ _ ↦ rfl⟩

/-- Complex vector space structure on `PreQuiverModule E`. -/
noncomputable instance instModuleComplex : Module ℂ (PreQuiverModule E) :=
  toFun_injective.module ℂ toFunAddHom fun _ _ ↦ rfl

/-- Right action of `C₀(E.Vertex, ℂ)` on `PreQuiverModule E` via `MulOpposite`:
`(op f • ξ) e = ξ e * f (E.range e)`. -/
noncomputable instance instSMulCoeffOp : SMul (C₀(E.Vertex, ℂ))ᵐᵒᵖ (PreQuiverModule E) where
  smul f ξ := ⟨⟨⟨fun e ↦ ξ e * (unop f) (E.range e),
    ξ.toFun.continuous.mul ((unop f).continuous.comp E.continuous_range)⟩,
    ξ.toFun.hasCompactSupport.mul_right⟩⟩

@[simp, grind =] lemma right_smul_apply (f : C₀(E.Vertex, ℂ)) (ξ : PreQuiverModule E)
    (e : E.Edge) : (op f • ξ) e = ξ e * f (E.range e) := by rfl

/-- `C₀(E.Vertex, ℂ)ᵐᵒᵖ`-valued inner product on `PreQuiverModule E`:
`⟪ξ, η⟫ = op (E.innerFun ξ.toFun η.toFun)`. -/
noncomputable instance instInnerCoeffOp : Inner (C₀(E.Vertex, ℂ))ᵐᵒᵖ (PreQuiverModule E) :=
  ⟨fun ξ η ↦ op (E.innerFun ξ.toFun η.toFun)⟩

lemma inner_def (ξ η : PreQuiverModule E) :
    inner (C₀(E.Vertex, ℂ))ᵐᵒᵖ ξ η = op (E.innerFun ξ.toFun η.toFun) := by rfl
@[simp, grind =] lemma unop_inner (ξ η : PreQuiverModule E) :
    unop (inner (C₀(E.Vertex, ℂ))ᵐᵒᵖ ξ η) = E.innerFun ξ.toFun η.toFun := by rfl

/-- Hilbert `C*`-module norm on `PreQuiverModule E`: `‖ξ‖ = √‖E.innerFun ξ.toFun ξ.toFun‖`. -/
noncomputable instance instNorm : Norm (PreQuiverModule E) :=
  ⟨fun ξ ↦ √‖E.innerFun ξ.toFun ξ.toFun‖⟩
lemma norm_def (ξ : PreQuiverModule E) : ‖ξ‖ = √‖E.innerFun ξ.toFun ξ.toFun‖ := by rfl

end Basic

section CStarModule
variable {E : TopologicalQuiver.{u}}

private lemma innerFun_right_smul (ξ η : PreQuiverModule E) (f : C₀(E.Vertex, ℂ)) :
    E.innerFun ξ.toFun (op f • η).toFun = E.innerFun ξ.toFun η.toFun * f := by
  let _ : MeasurableSpace E.Edge := borel E.Edge
  ext v; rw [E.innerFun_apply, mul_apply, E.innerFun_apply]
  have hae : ∀ᵐ e ∂(E.fiberMeasure v), e ∈ E.range ⁻¹' {v} :=
    ae_iff.mpr (E.fiberMeasure_compl_range_preimage v)
  have hcon : (fun e ↦ star (ξ.toFun e) * (η.toFun e * f (E.range e))) =ᵐ[E.fiberMeasure v]
      fun e ↦ (star (ξ.toFun e) * η.toFun e) * f v :=
    hae.mono fun e (hre : E.range e = v) ↦ by dsimp only; rw [hre, mul_assoc]
  change ∫ e, star (ξ.toFun e) * (η.toFun e * f (E.range e)) ∂E.fiberMeasure v =
    (∫ e, star (ξ.toFun e) * η.toFun e ∂E.fiberMeasure v) * f v
  rw [MeasureTheory.integral_congr_ae hcon, MeasureTheory.integral_mul_const]

private lemma innerFun_self_eq_star_mul_self (ξ : PreQuiverModule E) :
    ∃ g : C₀(E.Vertex, ℂ), E.innerFun ξ.toFun ξ.toFun = star g * g := by
  let r : E.Vertex → ℝ := fun v ↦ (E.innerFun ξ.toFun ξ.toFun v).re
  have hr_tend : Tendsto r (cocompact E.Vertex) (𝓝 0) := by
    change Tendsto (Complex.re ∘ ⇑(E.innerFun ξ.toFun ξ.toFun)) (cocompact E.Vertex) (𝓝 0)
    simpa using (Complex.continuous_re.tendsto 0).comp (zero_at_infty (E.innerFun ξ.toFun ξ.toFun))
  have hsqrt : Tendsto (Real.sqrt ∘ r) (cocompact E.Vertex) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0).comp hr_tend
  refine ⟨⟨⟨fun v ↦ (Real.sqrt (r v) : ℂ), Complex.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (Complex.continuous_re.comp
        (E.innerFun ξ.toFun ξ.toFun).continuous))⟩, by
      change Tendsto (Complex.ofReal ∘ Real.sqrt ∘ r) (cocompact E.Vertex) (𝓝 0)
      simpa using (Complex.continuous_ofReal.tendsto 0).comp hsqrt⟩, ?_⟩
  ext v; have hnn := E.innerFun_self_nonneg_apply ξ.toFun v
  change E.innerFun ξ.toFun ξ.toFun v =
    star ((Real.sqrt (r v) : ℝ) : ℂ) * ((Real.sqrt (r v) : ℝ) : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn.1]
  exact Complex.ext rfl hnn.2

/-- Pre-Hilbert `C*`-module structure on `PreQuiverModule E` over `(C₀(E.Vertex, ℂ))ᵐᵒᵖ`. -/
noncomputable instance instCStarModule :
    _root_.CStarModule (C₀(E.Vertex, ℂ))ᵐᵒᵖ (PreQuiverModule E) where
  inner_add_right {ξ η₁ η₂} := by
    rw [inner_def, inner_def, inner_def]
    change op (E.innerFun ξ.toFun (η₁.toFun + η₂.toFun)) = _; rw [E.innerFun_add_right, op_add]
  inner_self_nonneg {ξ} := by
    rw [inner_def, MulOpposite.op_nonneg]
    obtain ⟨g, hg⟩ := innerFun_self_eq_star_mul_self ξ; rw [hg]; exact star_mul_self_nonneg g
  inner_self {ξ} := by
    rw [inner_def, op_eq_zero_iff, E.innerFun_self_eq_zero_iff]
    exact ⟨fun h ↦ toFun_injective h, fun h ↦ by subst h; rfl⟩
  inner_op_smul_right {f ξ η} := by
    rcases MulOpposite.op_surjective f with ⟨f, rfl⟩
    rw [inner_def, inner_def, innerFun_right_smul, op_mul]
  inner_smul_right_complex {z ξ η} := by
    rw [inner_def, inner_def, toFun_smul_complex, E.innerFun_smul_right, op_smul]
  star_inner ξ η := by rw [inner_def, inner_def, ← op_star, E.star_innerFun]
  norm_eq_sqrt_norm_inner_self ξ := by rw [norm_def, inner_def, MulOpposite.norm_op]

/-- Normed additive commutative group structure on `PreQuiverModule E`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (PreQuiverModule E) :=
  NormedAddCommGroup.ofCore (_root_.CStarModule.normedSpaceCore (C₀(E.Vertex, ℂ))ᵐᵒᵖ)
/-- Complex normed space structure on `PreQuiverModule E`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (PreQuiverModule E) :=
  NormedSpace.ofCore (_root_.CStarModule.normedSpaceCore (C₀(E.Vertex, ℂ))ᵐᵒᵖ)

end CStarModule
end PreQuiverModule

/-! ### Banach Completion `QuiverModule E` -/

/-- The right Hilbert `C₀(E.Vertex, ℂ)`-module `X_E` associated to a topological quiver `E`,
defined as the Banach completion of `PreQuiverModule E`. -/
abbrev QuiverModule (E : TopologicalQuiver.{u}) : Type u :=
  CStarModule.Completion (C₀(E.Vertex, ℂ))ᵐᵒᵖ (PreQuiverModule E)

section QuiverModuleAPI
variable (E : TopologicalQuiver.{u})

/-- Canonical `ℂ`-linear inclusion of `C_c(E.Edge, ℂ)` into `QuiverModule E`. -/
noncomputable def coeQuiverModule : C_c(E.Edge, ℂ) →ₗ[ℂ] QuiverModule E where
  toFun ξ := coeCLM (C₀(E.Vertex, ℂ))ᵐᵒᵖ ⟨ξ⟩
  map_add' ξ η := map_add (coeCLM (C₀(E.Vertex, ℂ))ᵐᵒᵖ) (⟨ξ⟩ : PreQuiverModule E) ⟨η⟩
  map_smul' c ξ := by
    rw [RingHom.id_apply]; exact map_smul (coeCLM (C₀(E.Vertex, ℂ))ᵐᵒᵖ) c (⟨ξ⟩ : PreQuiverModule E)

lemma coeQuiverModule_apply (ξ : C_c(E.Edge, ℂ)) :
    E.coeQuiverModule ξ = coeCLM (C₀(E.Vertex, ℂ))ᵐᵒᵖ (⟨ξ⟩ : PreQuiverModule E) := by
  unfold coeQuiverModule; rfl

lemma coeCLM_eq_coeQuiverModule (ξ : PreQuiverModule E) :
    coeCLM (C₀(E.Vertex, ℂ))ᵐᵒᵖ ξ = E.coeQuiverModule ξ.toFun := by cases ξ; rfl

/-- The image of `C_c(E.Edge, ℂ)` under `coeQuiverModule` is dense in `QuiverModule E`. -/
lemma denseRange_coeQuiverModule :
    DenseRange (E.coeQuiverModule : C_c(E.Edge, ℂ) → QuiverModule E) := by
  have heq : Set.range (E.coeQuiverModule : C_c(E.Edge, ℂ) → QuiverModule E) =
      Set.range (coeCLM (C₀(E.Vertex, ℂ))ᵐᵒᵖ : PreQuiverModule E → QuiverModule E) := by
    ext x; exact ⟨fun ⟨ξ, h⟩ ↦ ⟨⟨ξ⟩, h⟩, fun ⟨⟨ξ⟩, h⟩ ↦ ⟨ξ, h⟩⟩
  rw [DenseRange, heq]; exact denseRange_coeCLM

/-- Injectivity of `coeQuiverModule : C_c(E.Edge, ℂ) →ₗ[ℂ] QuiverModule E`. -/
lemma coeQuiverModule_injective :
    Function.Injective (E.coeQuiverModule : C_c(E.Edge, ℂ) → QuiverModule E) :=
  fun _ _ h ↦ congrArg PreQuiverModule.toFun
    ((isometry_coeCLM (A := (C₀(E.Vertex, ℂ))ᵐᵒᵖ) (E₀ := PreQuiverModule E)).injective h)

@[simp, grind =] lemma norm_coeQuiverModule (ξ : C_c(E.Edge, ℂ)) :
    ‖E.coeQuiverModule ξ‖ = √‖E.innerFun ξ ξ‖ := by
  rw [coeQuiverModule_apply, norm_coeCLM, PreQuiverModule.norm_def]

@[simp, grind =] lemma inner_coeQuiverModule (ξ η : C_c(E.Edge, ℂ)) :
    ⟪E.coeQuiverModule ξ, E.coeQuiverModule η⟫_(C₀(E.Vertex, ℂ))ᵐᵒᵖ = op (E.innerFun ξ η) := by
  rw [coeQuiverModule_apply, coeQuiverModule_apply, inner_coeCLM]; rfl

@[simp, grind =] lemma right_smul_coeQuiverModule (f : C₀(E.Vertex, ℂ)) (ξ : C_c(E.Edge, ℂ)) :
    op f • E.coeQuiverModule ξ =
      E.coeQuiverModule (mulCC (fun e ↦ f (E.range e))
        (f.continuous.comp E.continuous_range) ξ) := by
  rw [coeQuiverModule_apply, smul_coeCLM, coeQuiverModule_apply]
  congr 1; apply PreQuiverModule.toFun_injective; ext e; simp [mul_comm]

end QuiverModuleAPI

/-! ### Left Multiplication Operators, `φ_E`, `σ_E`, and `toCorrespondence` -/

section LeftActionAndSigma
variable (E : TopologicalQuiver.{u})

/-- Left multiplication by a bounded continuous function `h : E.Edge →ᵇ ℂ` on
`PreQuiverModule E`. -/
noncomputable def preMul (h : E.Edge →ᵇ ℂ) : PreQuiverModule E →ₗ[ℂ] PreQuiverModule E where
  toFun ξ := ⟨mulCC h h.continuous ξ.toFun⟩
  map_add' ξ η := PreQuiverModule.toFun_injective (by ext e; simp [mul_add])
  map_smul' c ξ := PreQuiverModule.toFun_injective (by ext e; simp [mul_left_comm])

@[simp] lemma preMul_apply (h : E.Edge →ᵇ ℂ) (ξ : PreQuiverModule E) (e : E.Edge) :
    preMul E h ξ e = h e * ξ e := by unfold preMul; rfl

private lemma norm_innerFun_self_apply (p : C_c(E.Edge, ℂ)) (v : E.Vertex) :
    ‖E.innerFun p p v‖ = (E.innerFun p p v).re := by
  have hnn := E.innerFun_self_nonneg_apply p v
  rw [Complex.norm_eq_sqrt_sq_add_sq, hnn.2, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hnn.1]

private lemma innerFun_self_re_eq_integral (v : E.Vertex) (p : C_c(E.Edge, ℂ)) :
    (E.innerFun p p v).re =
      @MeasureTheory.integral E.Edge ℝ _ _ (borel E.Edge) (E.fiberMeasure v)
        (fun e ↦ Complex.normSq (p e)) := by
  let _ : MeasurableSpace E.Edge := borel E.Edge
  rw [E.innerFun_apply]
  change (∫ e, star (p e) * p e ∂E.fiberMeasure v).re = _
  have hcon : (fun e ↦ star (p e) * p e) = fun e ↦ (Complex.normSq (p e) : ℂ) := by
    ext e; simpa [Complex.star_def, mul_comm] using Complex.mul_conj (p e)
  rw [hcon, integral_complex_ofReal, Complex.ofReal_re]

private lemma norm_preMul_le (h : E.Edge →ᵇ ℂ) (ξ : PreQuiverModule E) :
    ‖preMul E h ξ‖ ≤ ‖h‖ * ‖ξ‖ := by
  let _ : MeasurableSpace E.Edge := borel E.Edge; have _ : BorelSpace E.Edge := ⟨rfl⟩
  have _ : ∀ v, IsFiniteMeasureOnCompacts (E.fiberMeasure v) :=
    E.isFiniteMeasureOnCompacts_fiberMeasure
  have hsq : ‖preMul E h ξ‖ ^ 2 ≤ (‖h‖ * ‖ξ‖) ^ 2 := by
    rw [PreQuiverModule.norm_def, Real.sq_sqrt (norm_nonneg _), mul_pow,
      PreQuiverModule.norm_def, Real.sq_sqrt (norm_nonneg _),
      ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le (by positivity)]
    intro v; change ‖E.innerFun (preMul E h ξ).toFun (preMul E h ξ).toFun v‖ ≤
      ‖h‖ ^ 2 * ‖E.innerFun ξ.toFun ξ.toFun‖
    have hi_sq (p : C_c(E.Edge, ℂ)) :
        Integrable (fun e ↦ Complex.normSq (p e)) (E.fiberMeasure v) :=
      (Complex.continuous_normSq.comp p.continuous).integrable_of_hasCompactSupport
        (p.hasCompactSupport.comp_left Complex.normSq_zero)
    have hint1 : Integrable (fun e ↦ Complex.normSq (h e * ξ e)) (E.fiberMeasure v) :=
      hi_sq (preMul E h ξ).toFun
    have hint2 : Integrable (fun e ↦ ‖h‖ ^ 2 * Complex.normSq (ξ e)) (E.fiberMeasure v) :=
      (hi_sq ξ.toFun).const_mul (‖h‖ ^ 2)
    calc ‖E.innerFun (preMul E h ξ).toFun (preMul E h ξ).toFun v‖
        = @MeasureTheory.integral E.Edge ℝ _ _ (borel E.Edge) (E.fiberMeasure v)
            (fun e ↦ Complex.normSq (h e * ξ e)) :=
          (E.norm_innerFun_self_apply _ v).trans (E.innerFun_self_re_eq_integral v _)
      _ ≤ @MeasureTheory.integral E.Edge ℝ _ _ (borel E.Edge) (E.fiberMeasure v)
            (fun e ↦ ‖h‖ ^ 2 * Complex.normSq (ξ e)) :=
          MeasureTheory.integral_mono hint1 hint2 fun e ↦ by
            rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (h.norm_coe_le_norm e) 2) (Complex.normSq_nonneg _)
      _ = ‖h‖ ^ 2 * ‖E.innerFun ξ.toFun ξ.toFun v‖ := by
          rw [MeasureTheory.integral_const_mul, E.norm_innerFun_self_apply ξ.toFun v,
            E.innerFun_self_re_eq_integral v ξ.toFun]; rfl
      _ ≤ ‖h‖ ^ 2 * ‖E.innerFun ξ.toFun ξ.toFun‖ := by
          gcongr; exact (E.innerFun ξ.toFun ξ.toFun).toBCF.norm_coe_le_norm v
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

private lemma inner_preMul_left (h : E.Edge →ᵇ ℂ) (ξ η : PreQuiverModule E) :
    ⟪preMul E h ξ, η⟫_(C₀(E.Vertex, ℂ))ᵐᵒᵖ = ⟪ξ, preMul E (star h) η⟫_(C₀(E.Vertex, ℂ))ᵐᵒᵖ := by
  let _ : MeasurableSpace E.Edge := borel E.Edge
  apply MulOpposite.unop_injective; ext v
  simp only [PreQuiverModule.unop_inner, E.innerFun_apply]
  exact MeasureTheory.integral_congr_ae (.of_forall fun e ↦ by
    change star (h e * ξ e) * η e = star (ξ e) * (star (h e) * η e); rw [star_mul, mul_assoc])

/-- Continuous `⋆`-homomorphism `C₀(E.Vertex, ℂ) →⋆ₙₐ[ℂ] (E.Edge →ᵇ ℂ)` given by precomposition
with `E.source`. -/
noncomputable def compSourceHom : C₀(E.Vertex, ℂ) →⋆ₙₐ[ℂ] (E.Edge →ᵇ ℂ) where
  toFun f := f.toBCF.compContinuous ⟨E.source, E.continuous_source⟩
  map_smul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_star' _ := by ext; rfl
@[simp, grind =] lemma compSourceHom_apply (f : C₀(E.Vertex, ℂ)) (e : E.Edge) :
    E.compSourceHom f e = f (E.source e) := by unfold compSourceHom; rfl

/-- Canonical embedding `C₀(E.Edge, ℂ) →⋆ₙₐ[ℂ] (E.Edge →ᵇ ℂ)` as a nonunital `⋆`-homomorphism. -/
noncomputable def edgeToBCFHom : C₀(E.Edge, ℂ) →⋆ₙₐ[ℂ] (E.Edge →ᵇ ℂ) where
  toFun g := g.toBCF
  map_smul' _ _ := by ext; rfl
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_star' _ := by ext; rfl
@[simp, grind =] lemma edgeToBCFHom_apply (g : C₀(E.Edge, ℂ)) (e : E.Edge) :
    E.edgeToBCFHom g e = g e := by unfold edgeToBCFHom; rfl

/-- Pointwise multiplication by `h : E.Edge →ᵇ ℂ` on `QuiverModule E`, as a unital
`⋆`-algebra homomorphism
`(E.Edge →ᵇ ℂ) →⋆ₐ[ℂ] AdjointableEnd (C₀(E.Vertex, ℂ))ᵐᵒᵖ (QuiverModule E)`. -/
noncomputable def bcfMulOp :
    (E.Edge →ᵇ ℂ) →⋆ₐ[ℂ] AdjointableEnd (C₀(E.Vertex, ℂ))ᵐᵒᵖ (QuiverModule E) where
  toFun h := Completion.extendAdjointableEnd (preMul E h) (preMul E (star h)) ‖h‖
    (norm_preMul_le E h) (fun ξ ↦ by simpa [norm_star] using norm_preMul_le E (star h) ξ)
    (inner_preMul_left E h)
  map_one' := AdjointableMap.ext fun x ↦
    Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun ξ ↦ by
      rw [Completion.extendAdjointableEnd_coeCLM, AdjointableMap.one_apply]
      exact congrArg _ (PreQuiverModule.toFun_injective <| by ext; simp)
  map_mul' h₁ h₂ := AdjointableMap.ext fun x ↦
    Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun ξ ↦ by
      rw [AdjointableMap.mul_apply, Completion.extendAdjointableEnd_coeCLM,
        Completion.extendAdjointableEnd_coeCLM, Completion.extendAdjointableEnd_coeCLM]
      exact congrArg _ (PreQuiverModule.toFun_injective <| by
        ext e; change (h₁ * h₂) e * ξ e = h₁ e * (h₂ e * ξ e); simp [mul_assoc])
  map_zero' := AdjointableMap.ext fun x ↦
    Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun ξ ↦ by
      rw [Completion.extendAdjointableEnd_coeCLM, AdjointableMap.zero_apply,
        show preMul E 0 ξ = 0 from PreQuiverModule.toFun_injective (by ext; simp), map_zero]
  map_add' h₁ h₂ := AdjointableMap.ext fun x ↦
    Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun ξ ↦ by
      rw [AdjointableMap.add_apply, Completion.extendAdjointableEnd_coeCLM,
        Completion.extendAdjointableEnd_coeCLM, Completion.extendAdjointableEnd_coeCLM, ← map_add]
      exact congrArg _ (PreQuiverModule.toFun_injective <| by
        ext e; change (h₁ + h₂) e * ξ e = h₁ e * ξ e + h₂ e * ξ e; simp [add_mul])
  commutes' c := AdjointableMap.ext fun x ↦
    Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun ξ ↦ by
      rw [Completion.extendAdjointableEnd_coeCLM, Algebra.algebraMap_eq_smul_one]
      change _ = (c • (1 : AdjointableEnd (C₀(E.Vertex, ℂ))ᵐᵒᵖ (QuiverModule E))) _
      rw [AdjointableMap.smul_apply', AdjointableMap.one_apply, ← map_smul]
      exact congrArg _ (PreQuiverModule.toFun_injective <| by ext; simp)
  map_star' h := AdjointableMap.ext fun x ↦
    Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun ξ ↦ by
      rw [AdjointableMap.star_apply, Completion.adjoint_extendAdjointableEnd_coeCLM,
        Completion.extendAdjointableEnd_coeCLM]

@[simp, grind =] lemma bcfMulOp_coeCLM (h : E.Edge →ᵇ ℂ) (ξ : PreQuiverModule E) :
    E.bcfMulOp h (coeCLM (C₀(E.Vertex, ℂ))ᵐᵒᵖ ξ) = coeCLM (C₀(E.Vertex, ℂ))ᵐᵒᵖ (preMul E h ξ) :=
  Completion.extendAdjointableEnd_coeCLM (preMul E h) (preMul E (star h)) ‖h‖
    (norm_preMul_le E h) (fun η ↦ by simpa [norm_star] using norm_preMul_le E (star h) η)
    (inner_preMul_left E h) ξ

lemma norm_bcfMulOp_le (h : E.Edge →ᵇ ℂ) : ‖E.bcfMulOp h‖ ≤ ‖h‖ :=
  Completion.opNorm_extendAdjointableEnd_le (preMul E h) (preMul E (star h)) ‖h‖
    (norm_nonneg _) (norm_preMul_le E h)
    (fun η ↦ by simpa [norm_star] using norm_preMul_le E (star h) η) (inner_preMul_left E h)

/-- Left action `φ_E : C₀(E.Vertex, ℂ) →⋆ₙₐ[ℂ] AdjointableEnd (C₀(E.Vertex, ℂ))ᵐᵒᵖ (QuiverModule E)`
of the vertex algebra on the quiver module, defined by `(φ_E(f) ξ)(e) = f(E.source e) * ξ(e)`. -/
noncomputable def leftAct :
    C₀(E.Vertex, ℂ) →⋆ₙₐ[ℂ] AdjointableEnd (C₀(E.Vertex, ℂ))ᵐᵒᵖ (QuiverModule E) :=
  (E.bcfMulOp : (E.Edge →ᵇ ℂ) →⋆ₐ[ℂ] _).toNonUnitalStarAlgHom.comp E.compSourceHom

/-- Multiplication representation
`σ_E : C₀(E.Edge, ℂ) →⋆ₙₐ[ℂ] AdjointableEnd (C₀(E.Vertex, ℂ))ᵐᵒᵖ (QuiverModule E)` on the quiver
module, defined by `(σ_E(g) ξ)(e) = g(e) * ξ(e)`. -/
noncomputable def mulOp :
    C₀(E.Edge, ℂ) →⋆ₙₐ[ℂ] AdjointableEnd (C₀(E.Vertex, ℂ))ᵐᵒᵖ (QuiverModule E) :=
  (E.bcfMulOp : (E.Edge →ᵇ ℂ) →⋆ₐ[ℂ] _).toNonUnitalStarAlgHom.comp E.edgeToBCFHom

lemma leftAct_def (f : C₀(E.Vertex, ℂ)) :
    E.leftAct f = E.bcfMulOp (E.compSourceHom f) := by unfold leftAct; rfl
lemma mulOp_def (g : C₀(E.Edge, ℂ)) :
    E.mulOp g = E.bcfMulOp (E.edgeToBCFHom g) := by unfold mulOp; rfl

lemma norm_leftAct_le (f : C₀(E.Vertex, ℂ)) : ‖E.leftAct f‖ ≤ ‖f‖ :=
  (E.norm_bcfMulOp_le _).trans <| by
    simpa [compSourceHom, ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
      BoundedContinuousFunction.norm_compContinuous_le f.toBCF ⟨E.source, E.continuous_source⟩

lemma norm_mulOp_le (g : C₀(E.Edge, ℂ)) : ‖E.mulOp g‖ ≤ ‖g‖ :=
  (E.norm_bcfMulOp_le _).trans (ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := g)).le

@[simp, grind =] lemma leftAct_coeQuiverModule (f : C₀(E.Vertex, ℂ)) (ξ : C_c(E.Edge, ℂ)) :
    E.leftAct f (E.coeQuiverModule ξ) =
      E.coeQuiverModule (mulCC (fun x ↦ f (E.source x))
        (f.continuous.comp E.continuous_source) ξ) := by
  rw [leftAct_def, coeQuiverModule_apply, E.bcfMulOp_coeCLM, coeQuiverModule_apply]
  exact congrArg (coeCLM (C₀(E.Vertex, ℂ))ᵐᵒᵖ) (PreQuiverModule.toFun_injective <| by ext e; simp)

@[simp, grind =] lemma mulOp_coeQuiverModule (g : C₀(E.Edge, ℂ)) (ξ : C_c(E.Edge, ℂ)) :
    E.mulOp g (E.coeQuiverModule ξ) = E.coeQuiverModule (mulCC g g.continuous ξ) := by
  rw [mulOp_def, coeQuiverModule_apply, E.bcfMulOp_coeCLM, coeQuiverModule_apply]
  exact congrArg (coeCLM (C₀(E.Vertex, ℂ))ᵐᵒᵖ) (PreQuiverModule.toFun_injective <| by ext e; simp)

@[grind =] lemma mulOp_coe_cc (ζ ξ : C_c(E.Edge, ℂ)) :
    E.mulOp (ζ : C₀(E.Edge, ℂ)) (E.coeQuiverModule ξ) = E.coeQuiverModule (ζ * ξ) := by
  rw [mulOp_coeQuiverModule]; rfl

@[grind =] lemma mulOp_coeQuiverModule_smul (g : C₀(E.Edge, ℂ)) (ξ : C_c(E.Edge, ℂ)) :
    E.mulOp g (E.coeQuiverModule ξ) = E.coeQuiverModule (g • ξ) := by
  rw [mulOp_coeQuiverModule]; rfl

/-- Whenever `g ∈ C₀(E.Edge, ℂ)` agrees pointwise with `f ∘ E.source`, we have
`φ_E(f) = σ_E(g)`. -/
theorem leftAct_eq_mulOp_of_eq (f : C₀(E.Vertex, ℂ)) (g : C₀(E.Edge, ℂ))
    (h : ∀ e, f (E.source e) = g e) : E.leftAct f = E.mulOp g := by
  rw [leftAct_def, mulOp_def]; congr 1; ext e; simpa using h e

/-- The `C*`-correspondence `(X_E, C₀(E.Vertex, ℂ))` associated to a topological quiver `E`. -/
@[expose, reducible] noncomputable def toCorrespondence : CStarCorrespondence.{u} where
  Coeff := C₀(E.Vertex, ℂ)
  Carrier := QuiverModule E
  leftAct := E.leftAct

@[simp] lemma toCorrespondence_coeff : E.toCorrespondence.Coeff = C₀(E.Vertex, ℂ) := rfl
@[simp] lemma toCorrespondence_carrier : E.toCorrespondence.Carrier = QuiverModule E := rfl
@[simp] lemma toCorrespondence_leftAct : E.toCorrespondence.leftAct = E.leftAct := rfl

@[simp, grind =] lemma rightInner_toCorrespondence_coeQuiverModule (ξ η : C_c(E.Edge, ℂ)) :
    E.toCorrespondence.rightInner (E.coeQuiverModule ξ) (E.coeQuiverModule η) =
      E.innerFun ξ η := by
  rw [CStarCorrespondence.rightInner_def, E.inner_coeQuiverModule, unop_op]

/-- Nondegeneracy of the quiver `C*`-correspondence: the linear span of `{φ_E(f) x | f, x}` is
dense in `QuiverModule E`. -/
theorem dense_span_leftAct_range :
    Dense (Submodule.span ℂ
      (⋃ f : C₀(E.Vertex, ℂ), Set.range (E.leftAct f)) : Set (QuiverModule E)) := by
  refine E.denseRange_coeQuiverModule.mono fun y hy ↦ ?_
  obtain ⟨ξ, rfl⟩ := hy
  obtain ⟨χ, hχ_eq, hχ_comp, _, _⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (ξ.hasCompactSupport.image E.continuous_source) isOpen_univ (Set.subset_univ _)
  let χ_cc : C_c(E.Vertex, ℝ) := ⟨χ, hχ_comp⟩
  let f : C₀(E.Vertex, ℂ) :=
    (⟨⟨fun v ↦ (χ_cc v : ℂ), Complex.continuous_ofReal.comp χ_cc.continuous⟩,
      χ_cc.hasCompactSupport.comp_left Complex.ofReal_zero⟩ : C_c(E.Vertex, ℂ))
  have hmem : E.coeQuiverModule ξ ∈ Set.range (E.leftAct f) := ⟨E.coeQuiverModule ξ, by
    rw [E.leftAct_coeQuiverModule]; congr 1; ext e
    by_cases he : e ∈ tsupport ξ
    · change (χ (E.source e) : ℂ) * ξ e = ξ e; simp [hχ_eq ⟨e, he, rfl⟩]
    · simp [image_eq_zero_of_notMem_tsupport he]⟩
  exact Submodule.subset_span (R := ℂ) (Set.mem_iUnion.mpr ⟨f, hmem⟩)

/-- When `E.Vertex` is compact, the unit function `1 ∈ C₀(E.Vertex, ℂ)` acts as the identity
operator on the left of `QuiverModule E`. -/
@[simp] theorem leftAct_one [CompactSpace E.Vertex] :
    E.leftAct (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (1 : C(E.Vertex, ℂ))) =
      1 := by rw [leftAct_def, ← map_one E.bcfMulOp]; exact congrArg E.bcfMulOp (by ext; simp)

/-- When `E.Vertex` is compact, the unit function `1 ∈ C₀(E.Vertex, ℂ)` acts as the identity
on the right of `QuiverModule E`. -/
@[simp] theorem right_smul_one [CompactSpace E.Vertex] (x : QuiverModule E) :
    op (ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (1 : C(E.Vertex, ℂ))) • x = x := by
  refine Completion.induction_on x
    (isClosed_eq (continuous_const_smul _) continuous_id) fun ξ ↦ ?_
  rw [smul_coeCLM]; congr 1; apply PreQuiverModule.toFun_injective; ext e; simp

end LeftActionAndSigma

/-! ### Kernel of `φ_E` and Pullbacks Along `E.source` -/

section KernelAndSourceComp

private lemma exists_cc_one_at (X : Type*) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {x₀ : X} {U : Set X} (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ χ : C_c(X, ℝ), χ x₀ = 1 ∧ tsupport χ ⊆ U ∧ ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨χ, hχ_eq, hχ_comp, hχ_supp, hχ_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton hU
      (Set.singleton_subset_iff.mpr hx₀)
  exact ⟨⟨χ, hχ_comp⟩, hχ_eq rfl, hχ_supp, hχ_Icc⟩

private lemma exists_cc_complex_one_at (X : Type*) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {x₀ : X} {U : Set X} (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ ξ : C_c(X, ℂ), ξ x₀ = 1 ∧ tsupport ξ ⊆ U := by
  obtain ⟨χ, hχ1, hχ_supp, _⟩ := exists_cc_one_at X hU hx₀
  let ξfun : X → ℂ := fun x ↦ (χ x : ℂ)
  have hξ_tsupp : tsupport ξfun ⊆ tsupport χ :=
    closure_minimal (fun _ hx ↦ subset_tsupport _ (Complex.ofReal_ne_zero.mp hx))
      (isClosed_tsupport χ)
  exact ⟨⟨⟨ξfun, Complex.continuous_ofReal.comp χ.continuous⟩,
    χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport ξfun) hξ_tsupp⟩,
    by change (χ x₀ : ℂ) = 1; simp [hχ1], hξ_tsupp.trans hχ_supp⟩

/-- Kernel characterization for the left action `φ_E`: `φ_E(f) = 0` if and only if `f` vanishes
outside `E.sinkSet` (i.e. `f ∈ C₀(E.sinkSet)`). -/
theorem leftAct_eq_zero_iff (E : TopologicalQuiver.{u}) (f : C₀(E.Vertex, ℂ)) :
    E.leftAct f = 0 ↔ ∀ v ∉ E.sinkSet, f v = 0 := by
  constructor
  · intro hf v hv
    have hv_cl : v ∈ closure (Set.range E.source) := not_not.mp hv
    by_contra hfv
    obtain ⟨w, hwW, e, rfl⟩ := (mem_closure_iff.mp hv_cl) {w | f w ≠ 0}
      ((isClosed_singleton (x := (0 : ℂ))).preimage f.continuous |>.isOpen_compl) hfv
    obtain ⟨ξ, hξ1, _⟩ := exists_cc_complex_one_at E.Edge isOpen_univ (Set.mem_univ e)
    have hact := DFunLike.congr_fun hf (E.coeQuiverModule ξ)
    rw [E.leftAct_coeQuiverModule, AdjointableMap.zero_apply, ← map_zero E.coeQuiverModule] at hact
    have heval := DFunLike.congr_fun (E.coeQuiverModule_injective hact) e
    change f (E.source e) * ξ e = 0 at heval; rw [hξ1, mul_one] at heval; exact hwW heval
  · intro hf
    refine AdjointableMap.ext fun x ↦
      Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun ξ ↦ ?_
    rw [AdjointableMap.zero_apply, E.coeCLM_eq_coeQuiverModule, E.leftAct_coeQuiverModule,
      show mulCC (fun x ↦ f (E.source x)) (f.continuous.comp E.continuous_source) ξ.toFun = 0
        from by ext e; simp [hf (E.source e) fun hm ↦ hm (subset_closure ⟨e, rfl⟩)], map_zero]

/-- Ideal annihilation characterization for `ker φ_E`: `a * b = 0` for all `b ∈ ker φ_E` if and
only if `a` vanishes on `closure E.sinkSet`. -/
theorem mul_leftAct_eq_zero_iff (E : TopologicalQuiver.{u}) (a : C₀(E.Vertex, ℂ)) :
    (∀ b : C₀(E.Vertex, ℂ), E.leftAct b = 0 → a * b = 0) ↔
      ∀ v ∈ closure E.sinkSet, a v = 0 := by
  constructor
  · intro h v hv
    refine closure_minimal (fun v hv ↦ ?_) (isClosed_eq a.continuous continuous_const) hv
    obtain ⟨b_cc, hb1, hb_supp⟩ := exists_cc_complex_one_at E.Vertex E.isOpen_sinkSet hv
    let b : C₀(E.Vertex, ℂ) := (b_cc : C₀(E.Vertex, ℂ))
    have hb_ker : E.leftAct b = 0 := (E.leftAct_eq_zero_iff b).mpr fun w hw ↦
      image_eq_zero_of_notMem_tsupport (fun hm ↦ hw (hb_supp hm))
    have hmul := DFunLike.congr_fun (h b hb_ker) v
    change a v * b_cc v = 0 at hmul; simpa [hb1] using hmul
  · intro ha b hb; rw [E.leftAct_eq_zero_iff] at hb; ext v; change a v * b v = 0
    by_cases hv : v ∈ E.sinkSet; · simp [ha v (subset_closure hv)]
    · simp [hb v hv]

private lemma isCompact_of_subset_finSet (E : TopologicalQuiver.{u}) {K : Set E.Vertex}
    (hK : IsCompact K) (hK_fin : K ⊆ E.finSet) : IsCompact (E.source ⁻¹' K) := by
  have hex : ∀ v : K, ∃ V, IsOpen V ∧ (v : E.Vertex) ∈ V ∧ IsCompact (E.source ⁻¹' closure V) :=
    fun v ↦ let ⟨V, hVo, hvV, _, hKs, _⟩ := hK_fin v.2; ⟨V, hVo, hvV, hKs⟩
  choose V hV_open hvV hK_sV using hex
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hV_open
    fun w hw ↦ Set.mem_iUnion.mpr ⟨⟨w, hw⟩, hvV ⟨w, hw⟩⟩
  refine (t.isCompact_biUnion fun v _ ↦ hK_sV v).of_isClosed_subset
    (hK.isClosed.preimage E.continuous_source) fun e he ↦ ?_
  obtain ⟨v, hvt, hvmem⟩ := Set.mem_iUnion₂.mp (ht he)
  exact Set.mem_iUnion₂.mpr ⟨v, hvt, subset_closure hvmem⟩

/-- For any `f ∈ C₀(E.Vertex, ℂ)` vanishing outside `E.finSet`, precomposition `f ∘ E.source`
vanishes at infinity on `E.Edge`, giving a canonical element of `C₀(E.Edge, ℂ)`. -/
noncomputable def pullbackFinSource (E : TopologicalQuiver.{u}) (f : C₀(E.Vertex, ℂ))
    (hf : ∀ v ∉ E.finSet, f v = 0) : C₀(E.Edge, ℂ) where
  toFun e := f (E.source e)
  continuous_toFun := f.continuous.comp E.continuous_source
  zero_at_infty' := Metric.tendsto_nhds.mpr fun ε hε ↦ by
    let K : Set E.Vertex := {v | ε ≤ ‖f v‖}
    have hlt : ∀ᶠ v in cocompact E.Vertex, ‖f v‖ < ε := by
      simpa [Real.dist_eq, dist_zero_right] using Metric.tendsto_nhds.mp (zero_at_infty f) ε hε
    obtain ⟨C, hC_comp, hCK⟩ := Filter.mem_cocompact.mp (Filter.eventually_iff.mp hlt)
    have hK_comp : IsCompact K :=
      hC_comp.of_isClosed_subset (isClosed_le continuous_const f.continuous.norm) fun v hv ↦ by
        by_contra hvC; exact not_lt_of_ge hv (show ‖f v‖ < ε from hCK hvC)
    have hK_fin : K ⊆ E.finSet := fun v hv ↦ by
      by_contra hv_fin; exact hε.not_ge (by simpa [K, hf v hv_fin] using hv)
    filter_upwards [(isCompact_of_subset_finSet E hK_comp hK_fin).compl_mem_cocompact] with e he
    simpa [Real.dist_eq, dist_zero_right] using lt_of_not_ge he

@[simp, grind =] lemma pullbackFinSource_apply (E : TopologicalQuiver.{u}) (f : C₀(E.Vertex, ℂ))
    (hf : ∀ v ∉ E.finSet, f v = 0) (e : E.Edge) :
    E.pullbackFinSource f hf e = f (E.source e) := by unfold pullbackFinSource; rfl

/-- On `E.finSet`, `φ_E(f) = σ_E(f ∘ s_E)`. -/
theorem leftAct_eq_mulOp_pullbackFinSource (E : TopologicalQuiver.{u}) (f : C₀(E.Vertex, ℂ))
    (hf : ∀ v ∉ E.finSet, f v = 0) : E.leftAct f = E.mulOp (E.pullbackFinSource f hf) :=
  E.leftAct_eq_mulOp_of_eq f (E.pullbackFinSource f hf) fun _ ↦ rfl

/-- Every `e` where `pullbackFinSource E f hf e ≠ 0` is a local homeomorphism point of `E.range`. -/
theorem isLocalHomeomorphAt_of_pullbackFinSource_ne_zero (E : TopologicalQuiver.{u})
    (f : C₀(E.Vertex, ℂ)) (hf : ∀ v ∉ E.finSet, f v = 0) {e : E.Edge}
    (he : E.pullbackFinSource f hf e ≠ 0) : IsLocalHomeomorphAt E.range e := by
  have hs_fin : E.source e ∈ E.finSet := by by_contra hmem; exact he (hf (E.source e) hmem)
  obtain ⟨_, _, hsV, _, _, hloc⟩ := hs_fin; exact hloc e hsV

/-- For `f ∈ C₀(E.Vertex, ℂ)` vanishing outside `E.regSet`, precomposition `f ∘ E.source` defines
a canonical element of `C₀(E.Edge, ℂ)`. -/
noncomputable def pullbackRegSource (E : TopologicalQuiver.{u}) (f : C₀(E.Vertex, ℂ))
    (hf : ∀ v ∉ E.regSet, f v = 0) : C₀(E.Edge, ℂ) :=
  E.pullbackFinSource f fun v hv ↦ hf v fun hreg ↦ hv ((E.mem_regSet_iff v).mp hreg).1

@[simp, grind =] lemma pullbackRegSource_apply (E : TopologicalQuiver.{u}) (f : C₀(E.Vertex, ℂ))
    (hf : ∀ v ∉ E.regSet, f v = 0) (e : E.Edge) :
    E.pullbackRegSource f hf e = f (E.source e) := by unfold pullbackRegSource; rfl

/-- Every `e` where `E.pullbackRegSource f hf e ≠ 0` is a local homeomorphism point of `E.range`. -/
theorem isLocalHomeomorphAt_of_pullbackRegSource_ne_zero (E : TopologicalQuiver.{u})
    (f : C₀(E.Vertex, ℂ)) (hf : ∀ v ∉ E.regSet, f v = 0) {e : E.Edge}
    (he : E.pullbackRegSource f hf e ≠ 0) : IsLocalHomeomorphAt E.range e :=
  E.isLocalHomeomorphAt_of_pullbackFinSource_ne_zero f
    (fun v hv ↦ hf v fun hr ↦ hv ((E.mem_regSet_iff v).mp hr).1) he

/-- For `f ∈ C₀(E.regSet)`, `φ_E(f) = σ_E(f ∘ s_E)`. -/
theorem leftAct_eq_mulOp_pullbackRegSource (E : TopologicalQuiver.{u}) (f : C₀(E.Vertex, ℂ))
    (hf : ∀ v ∉ E.regSet, f v = 0) : E.leftAct f = E.mulOp (E.pullbackRegSource f hf) :=
  E.leftAct_eq_mulOp_of_eq f (E.pullbackRegSource f hf) fun _ ↦ rfl

end KernelAndSourceComp

/-! ### Partition-of-Unity Rank-One Formula for `σ_E` and `finSet` Necessity -/

section CompactnessCore

/-- Explicit finite-rank partition-of-unity decomposition for `σ_E(η)` when `η ∈ C_c(E.Edge, ℂ)`
has support locally injective under `E.range`: there exist open sets `U i` on which `E.range` is
injective and functions `ξ i, ω i ∈ C_c(E.Edge, ℂ)` supported in `U i` such that
`σ_E(η) = ∑ i, θ_{ξ_i, ω_i}` and the fiber atom formula holds on `C_c(E.Edge, ℂ)`. -/
theorem exists_partition_rankOne_sum_mulOp (E : TopologicalQuiver.{u}) (η : C_c(E.Edge, ℂ))
    (hloc : ∀ e ∈ tsupport η, ∃ U : Set E.Edge, IsOpen U ∧ e ∈ U ∧ Set.InjOn E.range U) :
    ∃ (m : ℕ) (U : Fin m → Set E.Edge) (χ : Fin m → C_c(E.Edge, ℝ)) (ξ ω : Fin m → C_c(E.Edge, ℂ)),
      (∀ i, IsOpen (U i) ∧ Set.InjOn E.range (U i)) ∧ (∀ i e, 0 ≤ χ i e) ∧
      (∀ e ∈ tsupport η, ∑ i : Fin m, χ i e = 1) ∧
      (∀ i, tsupport (ξ i) ⊆ U i ∧ tsupport (ω i) ⊆ U i) ∧
      (∀ i e, ξ i e = η e * (Real.sqrt (χ i e) : ℂ)) ∧
      (∀ (i : Fin m) (e : E.Edge) (h : C_c(E.Edge, ℂ)),
        ξ i e * E.innerFun (ω i) h (E.range e) = ξ i e * (Real.sqrt (χ i e) : ℂ) * h e) ∧
      E.mulOp (η : C₀(E.Edge, ℂ)) = ∑ i : Fin m, AdjointableMap.rankOne (C₀(E.Vertex, ℂ))ᵐᵒᵖ
        (E.coeQuiverModule (ξ i)) (E.coeQuiverModule (ω i)) := by
  choose U0 hU0_open he0U hU0_inj using fun e : tsupport η ↦ hloc e.1 e.2
  obtain ⟨t, ht⟩ := η.hasCompactSupport.elim_finite_subcover U0 hU0_open
    fun e he ↦ Set.mem_iUnion.mpr ⟨⟨e, he⟩, he0U ⟨e, he⟩⟩
  let m := t.card; let eFin : Fin m ≃ t := (Finset.equivFin t).symm
  let U : Fin m → Set E.Edge := fun i ↦ U0 (eFin i).1
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ hU0_open _
  have hU_inj : ∀ i, Set.InjOn E.range (U i) := fun i ↦ hU0_inj _
  have hKU : tsupport η ⊆ ⋃ i : Fin m, U i := fun e he ↦ by
    obtain ⟨x, hxt, hx⟩ := Set.mem_iUnion₂.mp (ht he)
    exact Set.mem_iUnion.mpr ⟨(Finset.equivFin t) ⟨x, hxt⟩, by simpa [U, eFin] using hx⟩
  obtain ⟨χ, hχ_nn, hχ_supp, _, hχ_eq⟩ :=
    TopologicalQuiver.exists_compactlySupported_partitionOfUnity η.hasCompactSupport U hU_open hKU
  let ξfun : Fin m → E.Edge → ℂ := fun i e ↦ η e * (Real.sqrt (χ i e) : ℂ)
  let ξ : Fin m → C_c(E.Edge, ℂ) := fun i ↦ ⟨⟨ξfun i,
    η.continuous.mul (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (χ i).continuous))⟩,
    η.hasCompactSupport.mul_right⟩
  classical
  let ωrfun : Fin m → E.Edge → ℝ := fun i e ↦
    if e ∈ U i then Real.sqrt (χ i e) * (E.fiberMeasure (E.range e) {e}).toReal⁻¹ else 0
  have hωr_cont : ∀ i, Continuous (ωrfun i) := fun i ↦ continuous_iff_continuousAt.mpr fun e ↦ by
    by_cases heU : e ∈ U i
    · have hcontOn : ContinuousOn
          (fun x ↦ Real.sqrt (χ i x) * (E.fiberMeasure (E.range x) {x}).toReal⁻¹) (U i) :=
        (Real.continuous_sqrt.comp (χ i).continuous).continuousOn.mul <|
          (E.continuousOn_fiberMeasure_singleton_toReal (hU_open i) (hU_inj i)).inv₀ fun x hx ↦
            ENNReal.toReal_ne_zero.mpr
              ⟨(E.fiberMeasure_singleton_pos (hU_open i) (hU_inj i) hx).ne',
                (E.fiberMeasure_singleton_lt_top x).ne⟩
      refine (hcontOn.continuousAt ((hU_open i).mem_nhds heU)).congr ?_
      filter_upwards [(hU_open i).mem_nhds heU] with x hx; simp [ωrfun, hx]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport (χ i)).isOpen_compl.mem_nhds
        (fun hm ↦ heU (hχ_supp i hm))] with x hx
      simp [ωrfun, image_eq_zero_of_notMem_tsupport hx]
  let ωfun : Fin m → E.Edge → ℂ := fun i e ↦ (ωrfun i e : ℂ)
  have hω_tsupp : ∀ i, tsupport (ωfun i) ⊆ tsupport (χ i) := fun i ↦ closure_minimal (fun e he ↦ by
      by_contra hns; exact he (by simp [ωfun, ωrfun, image_eq_zero_of_notMem_tsupport hns]))
    (isClosed_tsupport (χ i))
  let ω : Fin m → C_c(E.Edge, ℂ) := fun i ↦
    ⟨⟨ωfun i, Complex.continuous_ofReal.comp (hωr_cont i)⟩,
      (χ i).hasCompactSupport.of_isClosed_subset (isClosed_tsupport (ωfun i)) (hω_tsupp i)⟩
  have hξ_tsupp : ∀ i, tsupport (ξ i) ⊆ U i := fun i ↦
    (closure_minimal (fun e (he : e ∈ Function.support (ξfun i)) ↦ by
      by_contra hns; exact he (by simp [ξfun, image_eq_zero_of_notMem_tsupport hns]))
      (isClosed_tsupport (χ i))).trans (hχ_supp i)
  have hatom : ∀ (i : Fin m) (e : E.Edge) (h : C_c(E.Edge, ℂ)),
      ξ i e * E.innerFun (ω i) h (E.range e) = ξ i e * (Real.sqrt (χ i e) : ℂ) * h e := by
    intro i e h; by_cases heU : e ∈ U i
    · have hzero : ∀ x ∉ U i, star (ω i x) * h x = 0 := fun x hx ↦ by
        change star (ωrfun i x : ℂ) * h x = 0; simp [ωrfun, hx]
      rw [E.innerFun_apply, E.edgeIntegral_eq_atom_mul (hU_inj i) hzero heU]
      have hpos : 0 < (E.fiberMeasure (E.range e) {e}).toReal :=
        ENNReal.toReal_pos (E.fiberMeasure_singleton_pos (hU_open i) (hU_inj i) heU).ne'
          (E.fiberMeasure_singleton_lt_top e).ne
      have hωe : star (ω i e) =
          ((Real.sqrt (χ i e) * (E.fiberMeasure (E.range e) {e}).toReal⁻¹ : ℝ) : ℂ) := by
        change star ((ωrfun i e : ℝ) : ℂ) = _
        rw [Complex.star_def, Complex.conj_ofReal]; simp [ωrfun, heU]
      have hmul_inv : ((E.fiberMeasure (E.range e) {e}).toReal : ℂ) *
          ((E.fiberMeasure (E.range e) {e}).toReal : ℂ)⁻¹ = 1 :=
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')
      rw [hωe]; push_cast
      calc ξ i e * ((E.fiberMeasure (E.range e) {e}).toReal *
            (Real.sqrt (χ i e) * ((E.fiberMeasure (E.range e) {e}).toReal : ℂ)⁻¹ * h e))
          = ξ i e * (Real.sqrt (χ i e) : ℂ) * (((E.fiberMeasure (E.range e) {e}).toReal : ℂ) *
              ((E.fiberMeasure (E.range e) {e}).toReal : ℂ)⁻¹) * h e := by ring
        _ = ξ i e * (Real.sqrt (χ i e) : ℂ) * h e := by rw [hmul_inv, mul_one]
    · simp [ξ, ξfun, image_eq_zero_of_notMem_tsupport (fun hm ↦ heU (hχ_supp i hm))]
  refine ⟨m, U, χ, ξ, ω, fun i ↦ ⟨hU_open i, hU_inj i⟩, hχ_nn, hχ_eq,
    fun i ↦ ⟨hξ_tsupp i, (hω_tsupp i).trans (hχ_supp i)⟩, fun _ _ ↦ rfl, hatom, ?_⟩
  apply AdjointableMap.ext; intro x
  refine Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun f ↦ ?_
  rw [E.coeCLM_eq_coeQuiverModule, E.mulOp_coe_cc]
  have hrhs : (∑ i : Fin m, AdjointableMap.rankOne (C₀(E.Vertex, ℂ))ᵐᵒᵖ
        (E.coeQuiverModule (ξ i)) (E.coeQuiverModule (ω i))) (E.coeQuiverModule f.toFun) =
      E.coeQuiverModule (∑ i : Fin m, mulCC (fun e ↦ E.innerFun (ω i) f.toFun (E.range e))
        ((E.innerFun (ω i) f.toFun).continuous.comp E.continuous_range) (ξ i)) := by
    let evalCLM : AdjointableEnd (C₀(E.Vertex, ℂ))ᵐᵒᵖ (QuiverModule E) →+ QuiverModule E :=
      ⟨⟨fun T ↦ T (E.coeQuiverModule f.toFun), rfl⟩, fun _ _ ↦ rfl⟩
    change evalCLM (∑ i : Fin m, _) = _; rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change AdjointableMap.rankOne (C₀(E.Vertex, ℂ))ᵐᵒᵖ (E.coeQuiverModule (ξ i))
        (E.coeQuiverModule (ω i)) (E.coeQuiverModule f.toFun) = _
    rw [AdjointableMap.rankOne_apply, E.inner_coeQuiverModule, E.right_smul_coeQuiverModule]
  rw [hrhs]; congr 1; ext e
  rw [CompactlySupportedContinuousMap.sum_apply, CompactlySupportedContinuousMap.mul_apply]
  have hterm : ∀ i : Fin m, mulCC (fun x ↦ E.innerFun (ω i) f.toFun (E.range x))
      ((E.innerFun (ω i) f.toFun).continuous.comp E.continuous_range) (ξ i) e =
      η e * (χ i e : ℂ) * f.toFun e := fun i ↦ by
    change E.innerFun (ω i) f.toFun (E.range e) * ξ i e = _; rw [mul_comm, hatom i e f.toFun]
    change (η e * (Real.sqrt (χ i e) : ℂ)) * (Real.sqrt (χ i e) : ℂ) * f.toFun e = _
    rw [mul_assoc (η e), ← Complex.ofReal_mul, Real.mul_self_sqrt (hχ_nn i e)]
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  by_cases heK : e ∈ tsupport η
  · rw [show ∑ i : Fin m, (χ i e : ℂ) = 1 by exact_mod_cast hχ_eq e heK, mul_one]
  · simp [image_eq_zero_of_notMem_tsupport heK]

private noncomputable def fiberSeminorm (E : TopologicalQuiver.{u}) (v : E.Vertex)
    (p : C_c(E.Edge, ℂ)) : ℝ := Real.sqrt (E.innerFun p p v).re
private lemma fiberSeminorm_nonneg (E : TopologicalQuiver.{u}) (v : E.Vertex)
    (p : C_c(E.Edge, ℂ)) : 0 ≤ fiberSeminorm E v p := Real.sqrt_nonneg _
private lemma fiberSeminorm_sq (E : TopologicalQuiver.{u}) (v : E.Vertex) (p : C_c(E.Edge, ℂ)) :
    (fiberSeminorm E v p) ^ 2 = @MeasureTheory.integral E.Edge ℝ _ _ (borel E.Edge)
      (E.fiberMeasure v) (fun e ↦ Complex.normSq (p e)) := by
  rw [fiberSeminorm, Real.sq_sqrt (E.innerFun_self_nonneg_apply p v).1,
    E.innerFun_self_re_eq_integral]
private lemma fiberSeminorm_le_norm (E : TopologicalQuiver.{u}) (v : E.Vertex)
    (p : C_c(E.Edge, ℂ)) : fiberSeminorm E v p ≤ ‖E.coeQuiverModule p‖ := by
  rw [fiberSeminorm, norm_coeQuiverModule, ← E.norm_innerFun_self_apply]
  exact Real.sqrt_le_sqrt ((E.innerFun p p).toBCF.norm_coe_le_norm v)
private lemma fiberSeminorm_smul (E : TopologicalQuiver.{u}) (v : E.Vertex) (c : ℂ)
    (p : C_c(E.Edge, ℂ)) : fiberSeminorm E v (c • p) = ‖c‖ * fiberSeminorm E v p := by
  let _ : MeasurableSpace E.Edge := borel E.Edge
  have hsq : fiberSeminorm E v (c • p) ^ 2 = (‖c‖ * fiberSeminorm E v p) ^ 2 := by
    rw [fiberSeminorm_sq, mul_pow, fiberSeminorm_sq]
    have hfun : (fun e ↦ Complex.normSq ((c • p) e)) = fun e ↦ ‖c‖ ^ 2 * Complex.normSq (p e) := by
      ext e; change Complex.normSq (c * p e) = _; rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq]
    rw [hfun, MeasureTheory.integral_const_mul]
  exact (pow_left_inj₀ (fiberSeminorm_nonneg E v _)
    (mul_nonneg (norm_nonneg c) (fiberSeminorm_nonneg E v p)) two_ne_zero).mp hsq

private lemma fiberSeminorm_add_le (E : TopologicalQuiver.{u}) (v : E.Vertex)
    (p q : C_c(E.Edge, ℂ)) :
    fiberSeminorm E v (p + q) ≤ fiberSeminorm E v p + fiberSeminorm E v q := by
  let _ : MeasurableSpace E.Edge := borel E.Edge; have _ : BorelSpace E.Edge := ⟨rfl⟩
  have _ : IsFiniteMeasureOnCompacts (E.fiberMeasure v) :=
    E.isFiniteMeasureOnCompacts_fiberMeasure v
  have hre : ‖E.innerFun p q v‖ ≤ fiberSeminorm E v p * fiberSeminorm E v q := by
    let fA : E.Edge → ℝ := fun e ↦ Complex.normSq (p e)
    let fB : E.Edge → ℝ := fun e ↦ ‖p e‖ * ‖q e‖
    let fC : E.Edge → ℝ := fun e ↦ Complex.normSq (q e)
    have hi_sq (r : C_c(E.Edge, ℂ)) :
        Integrable (fun e ↦ Complex.normSq (r e)) (E.fiberMeasure v) :=
      (Complex.continuous_normSq.comp r.continuous).integrable_of_hasCompactSupport
        (r.hasCompactSupport.comp_left Complex.normSq_zero)
    have hp_i : Integrable fA (E.fiberMeasure v) := hi_sq p
    have hq_i : Integrable fC (E.fiberMeasure v) := hi_sq q
    have hpq_i : Integrable fB (E.fiberMeasure v) :=
      ((continuous_norm.comp p.continuous).mul
        (continuous_norm.comp q.continuous)).integrable_of_hasCompactSupport
          (p.hasCompactSupport.comp_left norm_zero |>.mul_right)
    let A := ∫ e, fA e ∂E.fiberMeasure v; let B := ∫ e, fB e ∂E.fiberMeasure v
    let C := ∫ e, fC e ∂E.fiberMeasure v
    have hA_nn : 0 ≤ A := MeasureTheory.integral_nonneg fun _ ↦ Complex.normSq_nonneg _
    have hB_nn : 0 ≤ B := MeasureTheory.integral_nonneg fun _ ↦ by positivity
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t ↦ by
      have h1 : Integrable (fun e ↦ t ^ 2 * fA e) (E.fiberMeasure v) := hp_i.const_mul (t ^ 2)
      have h2 : Integrable (fun e ↦ 2 * t * fB e) (E.fiberMeasure v) := hpq_i.const_mul (2 * t)
      have h12 : Integrable (fun e ↦ t ^ 2 * fA e - 2 * t * fB e) (E.fiberMeasure v) := h1.sub h2
      have hpt : (fun e ↦ (t * ‖p e‖ - ‖q e‖) ^ 2) =
          fun e ↦ (t ^ 2 * fA e - 2 * t * fB e) + fC e := by
        ext e; dsimp only [fA, fB, fC]
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]; ring
      have hi : ∫ e, (t * ‖p e‖ - ‖q e‖) ^ 2 ∂E.fiberMeasure v = t ^ 2 * A - 2 * t * B + C := by
        rw [hpt, MeasureTheory.integral_add h12 hq_i, MeasureTheory.integral_sub h1 h2,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      rw [← hi]; exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
    have hCS : B ^ 2 ≤ A * C := by
      rcases eq_or_lt_of_le hA_nn with hA0 | hApos
      · have hB0 : B = 0 := by
          by_contra hBne
          have hBpos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hBne)
          have ht := hquad ((C + 1) / (2 * B)); rw [← hA0] at ht
          have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBpos.ne']
          linarith
        rw [hB0, ← hA0]; simp
      · have ht := hquad (B / A)
        have h1 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
          field_simp [hApos.ne']; ring
        rw [h1] at ht; linarith [(div_le_iff₀ hApos).mp (sub_nonneg.mp ht)]
    have hnorm_le_B : ‖E.innerFun p q v‖ ≤ B := by
      rw [E.innerFun_apply]; change ‖∫ e, star (p e) * q e ∂E.fiberMeasure v‖ ≤ B
      exact (MeasureTheory.norm_integral_le_integral_norm _).trans_eq
        (by congr 1; ext e; simp [fB])
    have hAB : Real.sqrt A * Real.sqrt C = fiberSeminorm E v p * fiberSeminorm E v q := by
      dsimp only [A, C, fA, fC]
      rw [← fiberSeminorm_sq E v p, ← fiberSeminorm_sq E v q,
        Real.sqrt_sq (fiberSeminorm_nonneg E v p), Real.sqrt_sq (fiberSeminorm_nonneg E v q)]
    exact hnorm_le_B.trans (by rw [← hAB, ← Real.sqrt_mul hA_nn]; exact Real.le_sqrt_of_sq_le hCS)
  have hpq_sq : fiberSeminorm E v (p + q) ^ 2 ≤
      (fiberSeminorm E v p + fiberSeminorm E v q) ^ 2 := by
    rw [fiberSeminorm, Real.sq_sqrt (E.innerFun_self_nonneg_apply (p + q) v).1]
    have hexp : E.innerFun (p + q) (p + q) v =
        E.innerFun p p v + E.innerFun p q v + E.innerFun q p v + E.innerFun q q v := by
      rw [E.innerFun_add_left, E.innerFun_add_right, E.innerFun_add_right]
      simp only [add_apply]; ring
    have hqp : (E.innerFun q p v).re = (E.innerFun p q v).re := by
      have hst : E.innerFun q p v = star (E.innerFun p q v) := by rw [← E.star_innerFun]; rfl
      rw [hst, Complex.star_def, Complex.conj_re]
    have hre_sum : (E.innerFun (p + q) (p + q) v).re =
        fiberSeminorm E v p ^ 2 + 2 * (E.innerFun p q v).re + fiberSeminorm E v q ^ 2 := by
      rw [hexp]; simp only [Complex.add_re, hqp]
      rw [fiberSeminorm, Real.sq_sqrt (E.innerFun_self_nonneg_apply p v).1,
        fiberSeminorm, Real.sq_sqrt (E.innerFun_self_nonneg_apply q v).1]; ring
    nlinarith [hre, Complex.re_le_norm (E.innerFun p q v)]
  exact (pow_le_pow_iff_left₀ (fiberSeminorm_nonneg E v _)
    (add_nonneg (fiberSeminorm_nonneg E v p) (fiberSeminorm_nonneg E v q)) two_ne_zero).mp hpq_sq

private lemma fiberSeminorm_sum_le (E : TopologicalQuiver.{u}) (v : E.Vertex) {n : ℕ}
    (p : Fin n → C_c(E.Edge, ℂ)) :
    fiberSeminorm E v (∑ i : Fin n, p i) ≤ ∑ i : Fin n, fiberSeminorm E v (p i) := by
  induction n with
  | zero => simp [fiberSeminorm]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    exact (fiberSeminorm_add_le E v _ _).trans (by gcongr; exact ih fun i ↦ p i.castSucc)

private lemma integral_pos_of_cc_nonneg_pos (E : TopologicalQuiver.{u}) {v : E.Vertex}
    {h : C_c(E.Edge, ℝ)} (h_nn : ∀ e, 0 ≤ h e) {e₀ : E.Edge} (hr : E.range e₀ = v)
    (he₀ : 0 < h e₀) :
    0 < @MeasureTheory.integral E.Edge ℝ _ _ (borel E.Edge) (E.fiberMeasure v) h := by
  let _ : MeasurableSpace E.Edge := borel E.Edge; have _ : BorelSpace E.Edge := ⟨rfl⟩
  have _ : IsFiniteMeasureOnCompacts (E.fiberMeasure v) :=
    E.isFiniteMeasureOnCompacts_fiberMeasure v
  refine lt_of_le_of_ne (MeasureTheory.integral_nonneg h_nn) fun h0 ↦ ?_
  have hae := (MeasureTheory.integral_eq_zero_iff_of_nonneg h_nn
    (h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport)).mp h0.symm
  have he₀_supp : e₀ ∈ (E.fiberMeasure v).support := by rw [E.support_fiberMeasure v]; exact hr
  have hpos : 0 < E.fiberMeasure v {e | 0 < h e} :=
    (MeasureTheory.Measure.mem_support_iff_forall e₀).mp he₀_supp _
      ((isOpen_lt continuous_const h.continuous).mem_nhds he₀)
  exact hpos.ne' (measure_mono_null (fun _ (he : 0 < h _) ↦ he.ne') hae)

private lemma norm_coeQuiverModule_mono_of_normSq_le (E : TopologicalQuiver.{u}) {c : ℝ}
    (hc : 0 ≤ c) (p q : C_c(E.Edge, ℂ))
    (hle : ∀ e, c ^ 2 * Complex.normSq (p e) ≤ Complex.normSq (q e)) :
    c * ‖E.coeQuiverModule p‖ ≤ ‖E.coeQuiverModule q‖ := by
  let _ : MeasurableSpace E.Edge := borel E.Edge; have _ : BorelSpace E.Edge := ⟨rfl⟩
  have _ : ∀ v, IsFiniteMeasureOnCompacts (E.fiberMeasure v) :=
    E.isFiniteMeasureOnCompacts_fiberMeasure
  rw [norm_coeQuiverModule, norm_coeQuiverModule, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.sqrt_le_sqrt ?_
  by_cases hc0 : c = 0
  · simp [hc0]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc0
  rw [← le_div_iff₀' hc2, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (by positivity)]
  intro v; rw [le_div_iff₀' hc2]; change c ^ 2 * ‖E.innerFun p p v‖ ≤ ‖E.innerFun q q‖
  refine (?_ : c ^ 2 * ‖E.innerFun p p v‖ ≤ ‖E.innerFun q q v‖).trans
    ((E.innerFun q q).toBCF.norm_coe_le_norm v)
  rw [norm_innerFun_self_apply, norm_innerFun_self_apply, innerFun_self_re_eq_integral,
    innerFun_self_re_eq_integral, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_mono
    (((Complex.continuous_normSq.comp p.continuous).const_mul _).integrable_of_hasCompactSupport
      ((p.hasCompactSupport.comp_left Complex.normSq_zero).mul_left))
    ((Complex.continuous_normSq.comp q.continuous).integrable_of_hasCompactSupport
      (q.hasCompactSupport.comp_left Complex.normSq_zero)) hle

private lemma integral_sq_ge_inv_of_unit_integral (E : TopologicalQuiver.{u}) {v : E.Vertex}
    {χ₀ f : C_c(E.Edge, ℝ)} {M : ℝ} (hM : 0 < M) (hχ₀_Icc : ∀ e, χ₀ e ∈ Set.Icc (0 : ℝ) 1)
    (hχ₀_le : @MeasureTheory.integral E.Edge ℝ _ _ (borel E.Edge) (E.fiberMeasure v) χ₀ ≤ M)
    (hχf : ∀ e, χ₀ e * f e = f e)
    (hf_int : @MeasureTheory.integral E.Edge ℝ _ _ (borel E.Edge) (E.fiberMeasure v) f = 1) :
    M⁻¹ ≤ @MeasureTheory.integral E.Edge ℝ _ _ (borel E.Edge) (E.fiberMeasure v)
      (fun e ↦ f e ^ 2) := by
  let _ : MeasurableSpace E.Edge := borel E.Edge; have _ : BorelSpace E.Edge := ⟨rfl⟩
  have _ : IsFiniteMeasureOnCompacts (E.fiberMeasure v) :=
    E.isFiniteMeasureOnCompacts_fiberMeasure v
  have hi (g : C_c(E.Edge, ℝ)) : Integrable (fun e ↦ g e) (E.fiberMeasure v) :=
    g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hi2 (g : C_c(E.Edge, ℝ)) : Integrable (fun e ↦ g e ^ 2) (E.fiberMeasure v) :=
    (g.continuous.pow 2).integrable_of_hasCompactSupport
      (by simpa [sq] using g.hasCompactSupport.mul_right)
  have hχ_i := hi χ₀; have hχ2_i := hi2 χ₀; have hf_i := hi f; have hf2_i := hi2 f
  have hquad : 0 ≤ ∫ e, (M⁻¹ * χ₀ e - f e) ^ 2 ∂E.fiberMeasure v :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hpt : (fun e ↦ (M⁻¹ * χ₀ e - f e) ^ 2) =
      fun e ↦ ((M⁻¹) ^ 2 * χ₀ e ^ 2 - 2 * M⁻¹ * f e) + f e ^ 2 := by
    ext e; linear_combination -2 * M⁻¹ * hχf e
  have h1_i : Integrable (fun e ↦ (M⁻¹) ^ 2 * χ₀ e ^ 2) (E.fiberMeasure v) :=
    hχ2_i.const_mul ((M⁻¹) ^ 2)
  have h2_i : Integrable (fun e ↦ 2 * M⁻¹ * f e) (E.fiberMeasure v) := hf_i.const_mul (2 * M⁻¹)
  have h12_i : Integrable (fun e ↦ (M⁻¹) ^ 2 * χ₀ e ^ 2 - 2 * M⁻¹ * f e) (E.fiberMeasure v) :=
    h1_i.sub h2_i
  rw [hpt, MeasureTheory.integral_add h12_i hf2_i, MeasureTheory.integral_sub h1_i h2_i,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    show ∫ e, f e ∂E.fiberMeasure v = 1 from hf_int] at hquad
  have hχ_sq_le : ∫ e, χ₀ e ^ 2 ∂E.fiberMeasure v ≤ M :=
    (MeasureTheory.integral_mono hχ2_i hχ_i fun e ↦ by
      nlinarith [(hχ₀_Icc e).1, (hχ₀_Icc e).2]).trans hχ₀_le
  have hM2_le := mul_le_mul_of_nonneg_left hχ_sq_le (sq_nonneg M⁻¹)
  have hsimp : (M⁻¹) ^ 2 * M - 2 * M⁻¹ * 1 = -M⁻¹ := by field_simp [hM.ne']; ring
  linarith

private lemma isCompact_preimage_source_of_approx_rankOne (E : TopologicalQuiver.{u})
    {a : C₀(E.Vertex, ℂ)} {δ : ℝ} (hδ : 0 < δ) {V : Set E.Vertex}
    (ha_clV : ∀ v ∈ closure V, δ / 2 ≤ ‖a v‖) {n : ℕ} (ξ η : Fin n → C_c(E.Edge, ℂ))
    (hT : ∀ g : C_c(E.Edge, ℂ),
      ‖E.leftAct a (E.coeQuiverModule g) -
          ∑ i : Fin n, op (E.innerFun (η i) g) • E.coeQuiverModule (ξ i)‖ ≤
        (δ / 8) * ‖E.coeQuiverModule g‖) :
    IsCompact (E.source ⁻¹' closure V) := by
  let K_ξ : Set E.Edge := ⋃ i : Fin n, tsupport (ξ i)
  have hK_ξ_comp : IsCompact K_ξ := isCompact_iUnion fun i ↦ (ξ i).hasCompactSupport
  refine hK_ξ_comp.of_isClosed_subset (isClosed_closure.preimage E.continuous_source) ?_
  intro e₀ he₀; by_contra he₀_nmem
  let W : Set E.Edge := K_ξᶜ ∩ E.source ⁻¹' {v | δ / 3 < ‖a v‖}
  have hW_open : IsOpen W := hK_ξ_comp.isClosed.isOpen_compl.inter
    ((isOpen_lt continuous_const a.continuous.norm).preimage E.continuous_source)
  obtain ⟨g, hg1, hg_supp⟩ := exists_cc_complex_one_at E.Edge hW_open
    ⟨he₀_nmem, lt_of_lt_of_le (by linarith) (ha_clV _ he₀)⟩
  have hg_norm_pos : 0 < ‖E.coeQuiverModule g‖ := by
    rw [norm_coeQuiverModule, Real.sqrt_pos, norm_pos_iff]; intro h0
    have := DFunLike.congr_fun ((E.innerFun_self_eq_zero_iff g).mp h0) e₀; simp [hg1] at this
  let u : C_c(E.Edge, ℂ) := mulCC (fun e ↦ a (E.source e)) (a.continuous.comp E.continuous_source) g
  let w : C_c(E.Edge, ℂ) :=
    ∑ i : Fin n, (op (E.innerFun (η i) g) • (⟨ξ i⟩ : PreQuiverModule E)).toFun
  have hw_eq :
      (∑ i : Fin n, op (E.innerFun (η i) g) • E.coeQuiverModule (ξ i)) = E.coeQuiverModule w := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeQuiverModule_apply, smul_coeCLM, coeQuiverModule_apply]
  have hu_le_sub : ‖E.coeQuiverModule u‖ ≤ ‖E.coeQuiverModule (u - w)‖ := by
    simpa using norm_coeQuiverModule_mono_of_normSq_le E zero_le_one u (u - w) fun e ↦ by
      by_cases heK : e ∈ K_ξ
      · have hg0 : g e = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ (hg_supp hm).1 heK)
        change 1 ^ 2 * Complex.normSq (a (E.source e) * g e) ≤ Complex.normSq (u e - w e)
        simp [hg0, Complex.normSq_nonneg]
      · have hw0 : w e = 0 := by
          rw [CompactlySupportedContinuousMap.sum_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hξ0 : ξ i e = 0 :=
            image_eq_zero_of_notMem_tsupport (fun hm ↦ heK (Set.mem_iUnion.mpr ⟨i, hm⟩))
          change ξ i e * E.innerFun (η i) g (E.range e) = 0; simp [hξ0]
        change 1 ^ 2 * Complex.normSq (u e) ≤ Complex.normSq (u e - w e); simp [hw0]
  have hlower_u : (δ / 3) * ‖E.coeQuiverModule g‖ ≤ ‖E.coeQuiverModule u‖ :=
    norm_coeQuiverModule_mono_of_normSq_le E (by positivity) g u fun e ↦ by
      by_cases heW : e ∈ W
      · change (δ / 3) ^ 2 * Complex.normSq (g e) ≤ Complex.normSq (a (E.source e) * g e)
        rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (a (E.source e))]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hδ.le (by norm_num))
          heW.2.le 2) (Complex.normSq_nonneg (g e))
      · have hg0 : g e = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ heW (hg_supp hm))
        change (δ / 3) ^ 2 * Complex.normSq (g e) ≤ Complex.normSq (a (E.source e) * g e)
        simp [hg0]
  have hcomb : (δ / 3) * ‖E.coeQuiverModule g‖ ≤ (δ / 8) * ‖E.coeQuiverModule g‖ :=
    hlower_u.trans <| hu_le_sub.trans <| by
      rw [map_sub, ← E.leftAct_coeQuiverModule a g, ← hw_eq]; exact hT g
  linarith [le_of_mul_le_mul_right hcomb hg_norm_pos]

private lemma dipole_exists_of_range_eq (E : TopologicalQuiver.{u}) {K₀ : Set E.Edge}
    (χ₀ : C_c(E.Edge, ℝ)) (hχ₀_eq : Set.EqOn χ₀ 1 K₀) (hχ₀_Icc : ∀ e, χ₀ e ∈ Set.Icc (0 : ℝ) 1)
    {M : ℝ} (hM_pos : 0 < M) {U : Set E.Edge} (hU_open : IsOpen U) (hU_K₀ : U ⊆ interior K₀)
    {e₁ e₂ : E.Edge} (he₁ : e₁ ∈ U) (he₂ : e₂ ∈ U) (hne : e₁ ≠ e₂)
    (hr_eq : E.range e₁ = E.range e₂)
    (hχ₀_le : @MeasureTheory.integral E.Edge ℝ _ _ (borel E.Edge)
      (E.fiberMeasure (E.range e₁)) χ₀ ≤ M)
    {n : ℕ} (η : Fin n → C_c(E.Edge, ℂ)) {η_tol : ℝ} (hη_tol_pos : 0 < η_tol) {e₀ : E.Edge}
    (hU_η : ∀ e ∈ U, ∀ i : Fin n, ‖η i e - η i e₀‖ < η_tol) :
    ∃ (F : ℝ) (g : C_c(E.Edge, ℂ)), 2 / M ≤ F ∧ 0 < F ∧ tsupport g ⊆ U ∧
      ‖E.coeQuiverModule g‖ ≤ Real.sqrt (2 * F) ∧ fiberSeminorm E (E.range e₁) g = Real.sqrt F ∧
      ∀ i : Fin n, ‖E.innerFun (η i) g (E.range e₁)‖ ≤ 2 * η_tol := by
  let _ : MeasurableSpace E.Edge := borel E.Edge; have _ : BorelSpace E.Edge := ⟨rfl⟩
  have _ : ∀ w, IsFiniteMeasureOnCompacts (E.fiberMeasure w) :=
    E.isFiniteMeasureOnCompacts_fiberMeasure
  let v : E.Vertex := E.range e₁
  obtain ⟨O₁, O₂, hO₁, hO₂, he₁O₁, he₂O₂, hO_disj⟩ := t2_separation hne
  obtain ⟨h₁, hh₁_1, hh₁_supp, hh₁_Icc⟩ := exists_cc_one_at E.Edge (hU_open.inter hO₁) ⟨he₁, he₁O₁⟩
  obtain ⟨h₂, hh₂_1, hh₂_supp, hh₂_Icc⟩ := exists_cc_one_at E.Edge (hU_open.inter hO₂) ⟨he₂, he₂O₂⟩
  let I₁ : ℝ := ∫ e, h₁ e ∂E.fiberMeasure v; let I₂ : ℝ := ∫ e, h₂ e ∂E.fiberMeasure v
  have hI₁_pos : 0 < I₁ :=
    integral_pos_of_cc_nonneg_pos E (fun e ↦ (hh₁_Icc e).1) rfl (by simp [hh₁_1])
  have hI₂_pos : 0 < I₂ :=
    integral_pos_of_cc_nonneg_pos E (fun e ↦ (hh₂_Icc e).1) hr_eq.symm (by simp [hh₂_1])
  let f₁ : C_c(E.Edge, ℝ) := I₁⁻¹ • h₁; let f₂ : C_c(E.Edge, ℝ) := I₂⁻¹ • h₂
  have hf₁_nn : ∀ e, 0 ≤ f₁ e := fun e ↦ mul_nonneg (inv_nonneg.mpr hI₁_pos.le) (hh₁_Icc e).1
  have hf₂_nn : ∀ e, 0 ≤ f₂ e := fun e ↦ mul_nonneg (inv_nonneg.mpr hI₂_pos.le) (hh₂_Icc e).1
  have hsupp {h : C_c(E.Edge, ℝ)} {I : ℝ} {O : Set E.Edge} (hs : tsupport h ⊆ U ∩ O) :
      tsupport (I⁻¹ • h) ⊆ U ∩ O :=
    (closure_minimal (fun _ he ↦ subset_tsupport _ (mul_ne_zero_iff.mp he).2)
      (isClosed_tsupport h)).trans hs
  have hf₁_supp : tsupport f₁ ⊆ U ∩ O₁ := hsupp hh₁_supp
  have hf₂_supp : tsupport f₂ ⊆ U ∩ O₂ := hsupp hh₂_supp
  have hint {h : C_c(E.Edge, ℝ)} {I : ℝ} (hI : I = ∫ e, h e ∂E.fiberMeasure v) (hpos : 0 < I) :
      ∫ e, (I⁻¹ • h) e ∂E.fiberMeasure v = 1 := by
    change ∫ e, I⁻¹ * h e ∂E.fiberMeasure v = 1
    rw [MeasureTheory.integral_const_mul, ← hI, inv_mul_cancel₀ hpos.ne']
  have hf₁_int : ∫ e, f₁ e ∂E.fiberMeasure v = 1 := hint rfl hI₁_pos
  have hf₂_int : ∫ e, f₂ e ∂E.fiberMeasure v = 1 := hint rfl hI₂_pos
  have hsq {f : C_c(E.Edge, ℝ)} {O : Set E.Edge} (hfs : tsupport f ⊆ U ∩ O)
      (hfi : ∫ e, f e ∂E.fiberMeasure v = 1) : M⁻¹ ≤ ∫ e, f e ^ 2 ∂E.fiberMeasure v :=
    integral_sq_ge_inv_of_unit_integral E hM_pos hχ₀_Icc hχ₀_le (fun e ↦ by
      by_cases he : e ∈ U ∩ O
      · rw [show χ₀ e = 1 from hχ₀_eq (interior_subset (hU_K₀ he.1)), one_mul]
      · simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ he (hfs hm))]) hfi
  have hf₁_sq := hsq hf₁_supp hf₁_int; have hf₂_sq := hsq hf₂_supp hf₂_int
  let g₀ : C_c(E.Edge, ℂ) := ⟨⟨fun e ↦ ((f₁ e - f₂ e : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (f₁.continuous.sub f₂.continuous)⟩,
    (f₁.hasCompactSupport.sub f₂.hasCompactSupport).comp_left Complex.ofReal_zero⟩
  let F : ℝ := (E.innerFun g₀ g₀ v).re
  have hF_ge : 2 / M ≤ F := by
    rw [show F = (E.innerFun g₀ g₀ v).re from rfl, E.innerFun_self_re_eq_integral]
    have hpt : (fun e ↦ Complex.normSq (g₀ e)) = fun e ↦ f₁ e ^ 2 + f₂ e ^ 2 := by
      ext e; change Complex.normSq ((f₁ e - f₂ e : ℝ) : ℂ) = _; rw [Complex.normSq_ofReal]
      by_cases he₁' : e ∈ U ∩ O₁
      · rw [image_eq_zero_of_notMem_tsupport
          (fun hm ↦ hO_disj.notMem_of_mem_left he₁'.2 (hf₂_supp hm).2)]; ring
      · rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ he₁' (hf₁_supp hm))]; ring
    have hf2_i (f : C_c(E.Edge, ℝ)) : Integrable (fun e ↦ f e ^ 2) (E.fiberMeasure v) :=
      (f.continuous.pow 2).integrable_of_hasCompactSupport
        (by simpa [sq] using f.hasCompactSupport.mul_right)
    rw [hpt, MeasureTheory.integral_add (hf2_i f₁) (hf2_i f₂)]; linarith [div_eq_mul_inv (2 : ℝ) M]
  have hF_pos : 0 < F := lt_of_lt_of_le (by positivity) hF_ge
  let N : Set E.Vertex := {w | (E.innerFun g₀ g₀ w).re < 2 * F}
  obtain ⟨ψ, hψ_one, hψ_supp, hψ_Icc⟩ := exists_cc_one_at E.Vertex
    (isOpen_lt (Complex.continuous_re.comp (E.innerFun g₀ g₀).continuous) continuous_const)
    (show F < 2 * F by linarith)
  let g : C_c(E.Edge, ℂ) := mulCC (fun e ↦ (ψ (E.range e) : ℂ))
    (Complex.continuous_ofReal.comp (ψ.continuous.comp E.continuous_range)) g₀
  have hg_norm : ‖E.coeQuiverModule g‖ ≤ Real.sqrt (2 * F) := by
    rw [norm_coeQuiverModule]; refine Real.sqrt_le_sqrt ?_
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le (by positivity)]
    intro w; change ‖E.innerFun g g w‖ ≤ 2 * F
    rw [E.norm_innerFun_self_apply, E.innerFun_self_re_eq_integral]
    have hae : ∀ᵐ e ∂(E.fiberMeasure w), e ∈ E.range ⁻¹' {w} :=
      ae_iff.mpr (E.fiberMeasure_compl_range_preimage w)
    have hcongr : (fun e ↦ Complex.normSq (g e)) =ᵐ[E.fiberMeasure w]
        fun e ↦ ψ w ^ 2 * Complex.normSq (g₀ e) := hae.mono fun e (hre : E.range e = w) ↦ by
      change Complex.normSq ((ψ (E.range e) : ℂ) * g₀ e) = _
      rw [hre, Complex.normSq_mul, Complex.normSq_ofReal, sq]
    rw [MeasureTheory.integral_congr_ae hcongr, MeasureTheory.integral_const_mul,
      ← E.innerFun_self_re_eq_integral]
    by_cases hwN : w ∈ N
    · have hw_lt : (E.innerFun g₀ g₀ w).re < 2 * F := hwN
      have hψ_sq : ψ w ^ 2 ≤ 1 := by nlinarith [(hψ_Icc w).1, (hψ_Icc w).2]
      exact (mul_le_mul_of_nonneg_right hψ_sq
        (E.innerFun_self_nonneg_apply g₀ w).1).trans (by linarith)
    · simp [image_eq_zero_of_notMem_tsupport (fun hm ↦ hwN (hψ_supp hm)), hF_pos.le]
  have hae_v : ∀ᵐ e ∂(E.fiberMeasure v), e ∈ E.range ⁻¹' {v} :=
    ae_iff.mpr (E.fiberMeasure_compl_range_preimage v)
  have hg_fiber_v : fiberSeminorm E v g = Real.sqrt F := by
    rw [fiberSeminorm]; congr 1
    rw [show F = (E.innerFun g₀ g₀ v).re from rfl, E.innerFun_apply, E.innerFun_apply]
    refine congrArg Complex.re (MeasureTheory.integral_congr_ae <|
      hae_v.mono fun e (hre : E.range e = v) ↦ by
        change star ((ψ (E.range e) : ℂ) * g₀ e) * ((ψ (E.range e) : ℂ) * g₀ e) = _
        rw [hre, hψ_one]; simp)
  have hf_int (f : C_c(E.Edge, ℝ)) : Integrable (fun e ↦ f e) (E.fiberMeasure v) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hf₁_i := hf_int f₁; have hf₂_i := hf_int f₂
  refine ⟨F, g, hF_ge, hF_pos, ?_, hg_norm, hg_fiber_v, fun i ↦ ?_⟩
  · refine (closure_minimal (fun e (he : e ∈ Function.support g) ↦ ?_)
      ((isClosed_tsupport f₁).union (isClosed_tsupport f₂))).trans
      (Set.union_subset (hf₁_supp.trans Set.inter_subset_left)
        (hf₂_supp.trans Set.inter_subset_left))
    by_contra heU; exact he (by simp [g, g₀,
      image_eq_zero_of_notMem_tsupport (fun hm ↦ heU (Or.inl hm)),
      image_eq_zero_of_notMem_tsupport (fun hm ↦ heU (Or.inr hm))])
  · have hg₀_zero : ∫ e, g₀ e ∂E.fiberMeasure v = 0 := by
      change ∫ e, ((f₁ e - f₂ e : ℝ) : ℂ) ∂E.fiberMeasure v = 0
      rw [integral_complex_ofReal, MeasureTheory.integral_sub hf₁_i hf₂_i,
        hf₁_int, hf₂_int, sub_self, Complex.ofReal_zero]
    have hsub_eq : E.innerFun (η i) g v =
        ∫ e, (star (η i e) - star (η i e₀)) * g₀ e ∂E.fiberMeasure v := by
      rw [E.innerFun_apply]
      change ∫ e, star (η i e) * g e ∂E.fiberMeasure v = _
      have hg_eq_g₀ : (fun e ↦ star (η i e) * g e) =ᵐ[E.fiberMeasure v]
          fun e ↦ star (η i e) * g₀ e := hae_v.mono fun e (hre : E.range e = v) ↦ by
        change star (η i e) * ((ψ (E.range e) : ℂ) * g₀ e) = _; rw [hre, hψ_one]; simp
      have hsplit : (fun e ↦ (star (η i e) - star (η i e₀)) * g₀ e) =
          fun e ↦ star (η i e) * g₀ e - star (η i e₀) * g₀ e := by ext e; ring
      have hi1 : Integrable (fun e ↦ star (η i e) * g₀ e) (E.fiberMeasure v) :=
        ((η i).continuous.star.mul g₀.continuous).integrable_of_hasCompactSupport
          g₀.hasCompactSupport.mul_left
      have hi2 : Integrable (fun e ↦ star (η i e₀) * g₀ e) (E.fiberMeasure v) :=
        (g₀.continuous.const_mul _).integrable_of_hasCompactSupport g₀.hasCompactSupport.mul_left
      rw [MeasureTheory.integral_congr_ae hg_eq_g₀, hsplit, MeasureTheory.integral_sub hi1 hi2,
        MeasureTheory.integral_const_mul, hg₀_zero, mul_zero, sub_zero]
    rw [hsub_eq]
    have hlhs_i : Integrable (fun e ↦ ‖(star (η i e) - star (η i e₀)) * g₀ e‖) (E.fiberMeasure v) :=
      ((((η i).continuous.star.sub continuous_const).mul
        g₀.continuous).norm).integrable_of_hasCompactSupport
          (g₀.hasCompactSupport.mul_left.comp_left norm_zero)
    have hrhs_i : Integrable (fun e ↦ η_tol * (f₁ e + f₂ e)) (E.fiberMeasure v) :=
      (hf₁_i.add hf₂_i).const_mul η_tol
    refine ((MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono hlhs_i hrhs_i fun e ↦ ?_)).trans ?_
    · by_cases heU : e ∈ U
      · have hη_lt : ‖star (η i e) - star (η i e₀)‖ ≤ η_tol := by
          rw [← star_sub, norm_star]; exact (hU_η e heU i).le
        have hg₀_abs : ‖g₀ e‖ ≤ f₁ e + f₂ e := by
          change ‖((f₁ e - f₂ e : ℝ) : ℂ)‖ ≤ f₁ e + f₂ e; rw [Complex.norm_real, Real.norm_eq_abs]
          exact (abs_sub (f₁ e) (f₂ e)).trans_eq
            (by rw [abs_of_nonneg (hf₁_nn e), abs_of_nonneg (hf₂_nn e)])
        rw [norm_mul]; exact mul_le_mul hη_lt hg₀_abs (norm_nonneg _) hη_tol_pos.le
      · simp [g₀, image_eq_zero_of_notMem_tsupport (fun hm ↦ heU (hf₁_supp hm).1),
          image_eq_zero_of_notMem_tsupport (fun hm ↦ heU (hf₂_supp hm).1)]
    · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hf₁_i hf₂_i,
        hf₁_int, hf₂_int]; linarith

private lemma isLocalHomeomorphAt_of_approx_rankOne (E : TopologicalQuiver.{u})
    {a : C₀(E.Vertex, ℂ)} {δ : ℝ} (hδ : 0 < δ) {V : Set E.Vertex} (hV_open : IsOpen V)
    (ha_clV : ∀ v ∈ closure V, δ / 2 ≤ ‖a v‖) {n : ℕ} (ξ η : Fin n → C_c(E.Edge, ℂ))
    (hT : ∀ g : C_c(E.Edge, ℂ),
      ‖E.leftAct a (E.coeQuiverModule g) -
          ∑ i : Fin n, op (E.innerFun (η i) g) • E.coeQuiverModule (ξ i)‖ ≤
        (δ / 8) * ‖E.coeQuiverModule g‖)
    {e₀ : E.Edge} (he₀ : e₀ ∈ E.source ⁻¹' V) : IsLocalHomeomorphAt E.range e₀ := by
  rw [E.isLocalHomeomorphAt_range_iff_exists_injOn]
  obtain ⟨K₀, hK₀, hK₀_nhds⟩ := exists_compact_mem_nhds e₀
  obtain ⟨χ₀_map, hχ₀_eq, hχ₀_comp, _, hχ₀_Icc⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK₀ isOpen_univ (Set.subset_univ K₀)
  let χ₀ : C_c(E.Edge, ℝ) := ⟨χ₀_map, hχ₀_comp⟩
  let χ₀c : C_c(E.Edge, ℂ) := ⟨⟨fun e ↦ (χ₀ e : ℂ), Complex.continuous_ofReal.comp χ₀.continuous⟩,
    χ₀.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  let _ : MeasurableSpace E.Edge := borel E.Edge; have _ : BorelSpace E.Edge := ⟨rfl⟩
  have _ : ∀ w, IsFiniteMeasureOnCompacts (E.fiberMeasure w) :=
    E.isFiniteMeasureOnCompacts_fiberMeasure
  have hI₀_eq : ∀ w, (E.edgeIntegral w χ₀c).re = ∫ e, χ₀ e ∂E.fiberMeasure w := fun w ↦ by
    change (∫ e, (χ₀ e : ℂ) ∂E.fiberMeasure w).re = _
    rw [integral_complex_ofReal, Complex.ofReal_re]
  let M : ℝ := (E.edgeIntegral (E.range e₀) χ₀c).re + 1
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ (E.edgeIntegral (E.range e₀) χ₀c).re :=
      (hI₀_eq _).symm ▸ MeasureTheory.integral_nonneg fun e ↦ (hχ₀_Icc e).1
    linarith
  let W_r : Set E.Vertex := {w | (E.edgeIntegral w χ₀c).re < M}
  let C_ξ : ℝ := ∑ i : Fin n, ‖E.coeQuiverModule (ξ i)‖
  have hC_ξ_nn : 0 ≤ C_ξ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let η_tol : ℝ := (δ / 8) * Real.sqrt (2 / M) / (2 * (C_ξ + 1))
  have hη_tol_pos : 0 < η_tol := by positivity
  let U : Set E.Edge := interior K₀ ∩ (E.source ⁻¹' V) ∩ (E.range ⁻¹' W_r) ∩
    ⋂ i : Fin n, {e | ‖η i e - η i e₀‖ < η_tol}
  have hU_open : IsOpen U :=
    ((isOpen_interior.inter (hV_open.preimage E.continuous_source)).inter
      ((isOpen_lt (Complex.continuous_re.comp (E.continuous_integral χ₀c))
        continuous_const).preimage E.continuous_range)).inter
      (isOpen_iInter_of_finite fun i ↦
        isOpen_lt ((η i).continuous.sub continuous_const).norm continuous_const)
  refine ⟨U, hU_open, ⟨⟨⟨mem_interior_iff_mem_nhds.mpr hK₀_nhds, he₀⟩, by change _ < M; linarith⟩,
    Set.mem_iInter.mpr fun _ ↦ by simpa using hη_tol_pos⟩, fun e₁ he₁ e₂ he₂ hr_eq ↦ ?_⟩
  by_contra hne; let v : E.Vertex := E.range e₁
  obtain ⟨F, g, hF_ge, hF_pos, hg_supp, hg_norm, hg_fiber_v, hη_bound⟩ :=
    dipole_exists_of_range_eq E χ₀ hχ₀_eq hχ₀_Icc hM_pos hU_open (fun _ he ↦ he.1.1.1) he₁ he₂ hne
      hr_eq ((hI₀_eq v).symm.trans_le he₁.1.2.le) η hη_tol_pos
      (fun _ he i ↦ Set.mem_iInter.mp he.2 i)
  have hae_v : ∀ᵐ e ∂(E.fiberMeasure v), e ∈ E.range ⁻¹' {v} :=
    ae_iff.mpr (E.fiberMeasure_compl_range_preimage v)
  let u : C_c(E.Edge, ℂ) := mulCC (fun e ↦ a (E.source e)) (a.continuous.comp E.continuous_source) g
  let s_i : Fin n → C_c(E.Edge, ℂ) := fun i ↦
    (op (E.innerFun (η i) g) • (⟨ξ i⟩ : PreQuiverModule E)).toFun
  let w : C_c(E.Edge, ℂ) := ∑ i : Fin n, s_i i
  have hu_ge : (δ / 2) * Real.sqrt F ≤ fiberSeminorm E v u := by
    rw [← hg_fiber_v]
    have hsq : ((δ / 2) * fiberSeminorm E v g) ^ 2 ≤ fiberSeminorm E v u ^ 2 := by
      rw [mul_pow, fiberSeminorm_sq, fiberSeminorm_sq, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono
        (((Complex.continuous_normSq.comp g.continuous).const_mul _).integrable_of_hasCompactSupport
          ((g.hasCompactSupport.comp_left Complex.normSq_zero).mul_left))
        ((Complex.continuous_normSq.comp u.continuous).integrable_of_hasCompactSupport
          (u.hasCompactSupport.comp_left Complex.normSq_zero)) fun e ↦ ?_
      by_cases heU : e ∈ U
      · change (δ / 2) ^ 2 * Complex.normSq (g e) ≤ Complex.normSq (a (E.source e) * g e)
        rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (a (E.source e))]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (div_nonneg hδ.le (by norm_num))
            (ha_clV _ (subset_closure heU.1.1.2)) 2)
          (Complex.normSq_nonneg (g e))
      · have hg0 : g e = 0 := image_eq_zero_of_notMem_tsupport (fun hm ↦ heU (hg_supp hm))
        change (δ / 2) ^ 2 * Complex.normSq (g e) ≤ Complex.normSq (a (E.source e) * g e)
        simp [hg0]
    exact (pow_le_pow_iff_left₀ (mul_nonneg (by positivity) (fiberSeminorm_nonneg E v g))
      (fiberSeminorm_nonneg E v u) two_ne_zero).mp hsq
  have hw_le : fiberSeminorm E v w ≤ (δ / 8) * Real.sqrt F := by
    have hterm_le : ∀ i : Fin n,
        fiberSeminorm E v (s_i i) ≤ 2 * η_tol * ‖E.coeQuiverModule (ξ i)‖ := fun i ↦ by
      let c_i : ℂ := E.innerFun (η i) g v
      have heq_smul : fiberSeminorm E v (s_i i) = fiberSeminorm E v (c_i • ξ i) := by
        refine (pow_left_inj₀ (fiberSeminorm_nonneg E v _) (fiberSeminorm_nonneg E v _)
          two_ne_zero).mp ?_
        rw [fiberSeminorm_sq, fiberSeminorm_sq]
        refine MeasureTheory.integral_congr_ae (hae_v.mono fun e (hre : E.range e = v) ↦ by
          change Complex.normSq (ξ i e * E.innerFun (η i) g (E.range e)) =
            Complex.normSq (c_i * ξ i e)
          rw [hre, mul_comm])
      rw [heq_smul, fiberSeminorm_smul]
      exact mul_le_mul (hη_bound i) (fiberSeminorm_le_norm E v (ξ i))
        (fiberSeminorm_nonneg E v _) (by positivity)
    have hC_le : C_ξ / (C_ξ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc fiberSeminorm E v w ≤ ∑ i : Fin n, fiberSeminorm E v (s_i i) := fiberSeminorm_sum_le E v _
      _ ≤ ∑ i : Fin n, 2 * η_tol * ‖E.coeQuiverModule (ξ i)‖ :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (δ / 8) * Real.sqrt (2 / M) * (C_ξ / (C_ξ + 1)) := by
          rw [← Finset.mul_sum]; change 2 * η_tol * C_ξ = _
          dsimp only [η_tol]; field_simp [show C_ξ + 1 ≠ 0 by linarith]
      _ ≤ (δ / 8) * Real.sqrt (2 / M) * 1 := mul_le_mul_of_nonneg_left hC_le (by positivity)
      _ ≤ (δ / 8) * Real.sqrt F := by rw [mul_one]; gcongr
  have htri : fiberSeminorm E v u ≤ fiberSeminorm E v (u - w) + fiberSeminorm E v w := by
    simpa [sub_add_cancel] using fiberSeminorm_add_le E v (u - w) w
  have hsub_le : fiberSeminorm E v (u - w) ≤ (δ / 8) * Real.sqrt (2 * F) := by
    refine (fiberSeminorm_le_norm E v (u - w)).trans ?_
    have hw_eq : (∑ i : Fin n, op (E.innerFun (η i) g) • E.coeQuiverModule (ξ i)) =
        E.coeQuiverModule w := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coeQuiverModule_apply, smul_coeCLM, coeQuiverModule_apply]
    rw [map_sub, ← E.leftAct_coeQuiverModule a g, ← hw_eq]
    exact (hT g).trans (mul_le_mul_of_nonneg_left hg_norm (by positivity))
  have hfinal : (3 * δ / 8) * Real.sqrt F ≤ (δ / 8) * (Real.sqrt 2 * Real.sqrt F) := by
    rw [← Real.sqrt_mul (by norm_num) F]; linarith
  have h3_le : 3 ≤ Real.sqrt 2 :=
    le_of_mul_le_mul_right (by linarith : 3 * ((δ / 8) * Real.sqrt F) ≤
      Real.sqrt 2 * ((δ / 8) * Real.sqrt F)) (by positivity)
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

private lemma forall_mem_finSet_of_approx_rankOne (E : TopologicalQuiver.{u})
    (a : C₀(E.Vertex, ℂ))
    (happrox : ∀ ε > 0, ∃ (n : ℕ) (ξ η : Fin n → C_c(E.Edge, ℂ)),
      ∀ g : C_c(E.Edge, ℂ),
        ‖E.leftAct a (E.coeQuiverModule g) -
            ∑ i : Fin n, op (E.innerFun (η i) g) • E.coeQuiverModule (ξ i)‖ ≤
          ε * ‖E.coeQuiverModule g‖) :
    ∀ v ∉ E.finSet, a v = 0 := by
  intro v₀ hv₀_nfin; by_contra hav₀; apply hv₀_nfin
  let δ : ℝ := ‖a v₀‖; have hδ : 0 < δ := norm_pos_iff.mpr hav₀
  obtain ⟨K_V, hK_V, hK_V_nhds⟩ := exists_compact_mem_nhds v₀
  let V : Set E.Vertex := interior K_V ∩ {v | δ / 2 < ‖a v‖}
  have hV_open : IsOpen V := isOpen_interior.inter (isOpen_lt continuous_const a.continuous.norm)
  have ha_clV : ∀ v ∈ closure V, δ / 2 ≤ ‖a v‖ := fun v hv ↦ closure_minimal
    (fun _ (hw : _ ∈ V) ↦ hw.2.le) (isClosed_le continuous_const a.continuous.norm) hv
  obtain ⟨n, ξ, η, hT⟩ := happrox (δ / 8) (by positivity)
  exact ⟨V, hV_open, ⟨mem_interior_iff_mem_nhds.mpr hK_V_nhds, by change δ / 2 < δ; linarith⟩,
    hK_V.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.inter_subset_left.trans interior_subset) hK_V.isClosed),
    isCompact_preimage_source_of_approx_rankOne E hδ ha_clV ξ η hT,
    fun _ he₀ ↦ isLocalHomeomorphAt_of_approx_rankOne E hδ hV_open ha_clV ξ η hT he₀⟩

end CompactnessCore

/-! ### Muhly–Tomforde's Theorem: Compactness of `σ_E`, `φ_E`, and Katsura's Ideal `J_{X_E}` -/

section MuhlyTomforde

/-- If `g ∈ C₀(E.Edge, ℂ)` is such that `E.range` is a local homeomorphism at every edge where
`g e ≠ 0`, then `σ_E(g)` belongs to `compactIdeal (C₀(E.Vertex, ℂ))ᵐᵒᵖ (QuiverModule E)`. -/
theorem mulOp_mem_compactIdeal_of_isLocalHomeomorphAt (E : TopologicalQuiver.{u})
    (g : C₀(E.Edge, ℂ)) (hloc : ∀ e, g e ≠ 0 → IsLocalHomeomorphAt E.range e) :
    E.mulOp g ∈ compactIdeal (C₀(E.Vertex, ℂ))ᵐᵒᵖ (QuiverModule E) := by
  rw [mem_compactIdeal_iff, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨ζ, hζ_norm, hζ_supp⟩ :=
    TopologicalQuiver.exists_compactlySupported_norm_sub_lt g (half_pos hε)
  obtain ⟨m, _, _, ξ, ω, _, _, _, _, _, _, hsum⟩ := E.exists_partition_rankOne_sum_mulOp ζ
    fun e he ↦ (E.isLocalHomeomorphAt_range_iff_exists_injOn e).mp (hloc e (hζ_supp he))
  refine ⟨E.mulOp (ζ : C₀(E.Edge, ℂ)), ?_, ?_⟩
  · rw [hsum]; exact Submodule.sum_mem _ fun i _ ↦ rankOne_mem_finiteRankSubmodule _ _
  · rw [dist_eq_norm, ← map_sub]
    exact ((E.norm_mulOp_le _).trans hζ_norm).trans_lt (half_lt_self hε)

private lemma exists_dense_rankOne_approx (E : TopologicalQuiver.{u})
    {T : AdjointableEnd (C₀(E.Vertex, ℂ))ᵐᵒᵖ (QuiverModule E)}
    (hT : T ∈ compactIdeal (C₀(E.Vertex, ℂ))ᵐᵒᵖ (QuiverModule E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (ξ η : Fin n → C_c(E.Edge, ℂ)),
      ‖T - ∑ i : Fin n, AdjointableMap.rankOne (C₀(E.Vertex, ℂ))ᵐᵒᵖ
        (E.coeQuiverModule (ξ i)) (E.coeQuiverModule (η i))‖ ≤ ε := by
  classical
  let rk : QuiverModule E → QuiverModule E →
      AdjointableEnd (C₀(E.Vertex, ℂ))ᵐᵒᵖ (QuiverModule E) :=
    AdjointableMap.rankOne (C₀(E.Vertex, ℂ))ᵐᵒᵖ
  rw [mem_compactIdeal_iff, Metric.mem_closure_iff] at hT
  obtain ⟨K, hK, hTK⟩ := hT (ε / 2) (half_pos hε)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hK
  let eqv := Fintype.equivFin c.support; let n := Fintype.card c.support
  let u : Fin n → QuiverModule E := fun i ↦ c (eqv.symm i) • (eqv.symm i).1.1
  let v : Fin n → QuiverModule E := fun i ↦ (eqv.symm i).1.2
  have hK_sum : K = ∑ i : Fin n, rk (u i) (v i) := by
    rw [← hc, Finsupp.sum, ← Finset.sum_coe_sort c.support]
    exact (Fintype.sum_equiv eqv.symm _ _ fun _ ↦ AdjointableMap.rankOne_smul_left _ _ _).symm
  let B : ℝ := 1 + ∑ i : Fin n, (‖u i‖ + ‖v i‖ + 1)
  have hB_pos : 0 < B := by positivity
  let δ : ℝ := min 1 ((ε / 2) / B)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (half_pos hε) hB_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hdense (w : QuiverModule E) : ∃ ζ : C_c(E.Edge, ℂ), ‖w - E.coeQuiverModule ζ‖ < δ := by
    simpa [dist_eq_norm] using Metric.mem_closure_iff.mp (E.denseRange_coeQuiverModule w) δ hδ_pos
  choose ξ hξ using fun i : Fin n ↦ hdense (u i)
  choose η hη using fun i : Fin n ↦ hdense (v i)
  refine ⟨n, ξ, η, ?_⟩
  have hdiff_i : ∀ i : Fin n,
      ‖rk (u i) (v i) - rk (E.coeQuiverModule (ξ i)) (E.coeQuiverModule (η i))‖ ≤
        δ * (‖u i‖ + ‖v i‖ + 1) := fun i ↦ by
    have h1 := AdjointableMap.rankOne_add_left (A := (C₀(E.Vertex, ℂ))ᵐᵒᵖ)
      (u i - E.coeQuiverModule (ξ i)) (E.coeQuiverModule (ξ i)) (v i)
    have h2 := AdjointableMap.rankOne_add_right (A := (C₀(E.Vertex, ℂ))ᵐᵒᵖ)
      (E.coeQuiverModule (ξ i)) (v i - E.coeQuiverModule (η i)) (E.coeQuiverModule (η i))
    rw [sub_add_cancel] at h1 h2
    have hsplit : rk (u i) (v i) - rk (E.coeQuiverModule (ξ i)) (E.coeQuiverModule (η i)) =
        rk (u i - E.coeQuiverModule (ξ i)) (v i) +
          rk (E.coeQuiverModule (ξ i)) (v i - E.coeQuiverModule (η i)) := by
      dsimp only [rk]; rw [h1, h2]; abel
    have hξ_norm : ‖E.coeQuiverModule (ξ i)‖ ≤ ‖u i‖ + 1 := by
      have := norm_sub_norm_le (E.coeQuiverModule (ξ i)) (u i)
      rw [norm_sub_rev] at this; linarith [(hξ i).le, hδ_le1]
    rw [hsplit]; refine (norm_add_le _ _).trans ?_
    have hn1 := (AdjointableMap.norm_rankOne_le (A := (C₀(E.Vertex, ℂ))ᵐᵒᵖ)
      (u i - E.coeQuiverModule (ξ i)) (v i)).trans
      (mul_le_mul_of_nonneg_right (hξ i).le (norm_nonneg _))
    have hn2 := (AdjointableMap.norm_rankOne_le (A := (C₀(E.Vertex, ℂ))ᵐᵒᵖ)
      (E.coeQuiverModule (ξ i)) (v i - E.coeQuiverModule (η i))).trans
      (mul_le_mul hξ_norm (hη i).le (norm_nonneg _) (by positivity))
    linarith
  have hsum_le :
      ‖K - ∑ i : Fin n, rk (E.coeQuiverModule (ξ i)) (E.coeQuiverModule (η i))‖ ≤ ε / 2 := by
    rw [hK_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦ hdiff_i i).trans ?_
    rw [← Finset.mul_sum]
    calc δ * ∑ i : Fin n, (‖u i‖ + ‖v i‖ + 1)
        ≤ ((ε / 2) / B) * B := mul_le_mul (min_le_right _ _) (by dsimp [B]; linarith)
          (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = ε / 2 := div_mul_cancel₀ _ hB_pos.ne'
  rw [dist_eq_norm] at hTK
  let S := ∑ i : Fin n, rk (E.coeQuiverModule (ξ i)) (E.coeQuiverModule (η i))
  calc ‖T - S‖ = ‖(T - K) + (K - S)‖ := by abel_nf
    _ ≤ ‖T - K‖ + ‖K - S‖ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hTK.le hsum_le
    _ = ε := add_halves ε

/-- Characterization of when `φ_E(a)` is compact: `φ_E(a) ∈ K(X_E)` if and only if `a` vanishes
outside `E.finSet` (`a ∈ C₀(E.finSet)`). -/
theorem leftAct_mem_compactIdeal_iff (E : TopologicalQuiver.{u}) (a : C₀(E.Vertex, ℂ)) :
    E.leftAct a ∈ compactIdeal (C₀(E.Vertex, ℂ))ᵐᵒᵖ (QuiverModule E) ↔
      ∀ v ∉ E.finSet, a v = 0 := by
  refine ⟨fun ha ↦ forall_mem_finSet_of_approx_rankOne E a fun ε hε ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨n, ξ, η, hnorm⟩ := exists_dense_rankOne_approx E ha hε
    let rk : QuiverModule E → QuiverModule E →
        AdjointableEnd (C₀(E.Vertex, ℂ))ᵐᵒᵖ (QuiverModule E) :=
      AdjointableMap.rankOne (C₀(E.Vertex, ℂ))ᵐᵒᵖ
    refine ⟨n, ξ, η, fun g ↦ ?_⟩
    have happ : (∑ i : Fin n, rk (E.coeQuiverModule (ξ i)) (E.coeQuiverModule (η i)))
        (E.coeQuiverModule g) = ∑ i : Fin n, op (E.innerFun (η i) g) • E.coeQuiverModule (ξ i) := by
      let ev : AdjointableEnd (C₀(E.Vertex, ℂ))ᵐᵒᵖ (QuiverModule E) →+ QuiverModule E :=
        ⟨⟨fun S ↦ S (E.coeQuiverModule g), rfl⟩, fun _ _ ↦ rfl⟩
      change ev _ = _; rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change rk (E.coeQuiverModule (ξ i)) (E.coeQuiverModule (η i)) (E.coeQuiverModule g) = _
      rw [AdjointableMap.rankOne_apply, E.inner_coeQuiverModule]
    rw [← happ, ← AdjointableMap.sub_apply']
    exact ((E.leftAct a - ∑ i : Fin n, rk (E.coeQuiverModule (ξ i)) (E.coeQuiverModule (η i)))
      |>.le_opNorm (E.coeQuiverModule g)).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  · rw [E.leftAct_eq_mulOp_pullbackFinSource a ha]
    exact E.mulOp_mem_compactIdeal_of_isLocalHomeomorphAt _
      fun _ he ↦ E.isLocalHomeomorphAt_of_pullbackFinSource_ne_zero a ha he

/-- **Muhly–Tomforde's Theorem** (`J_{X_E} = C₀(E.regSet)`): a vertex function
`f ∈ C₀(E.Vertex, ℂ)` belongs to Katsura's ideal `E.toCorrespondence.katsuraIdeal` if and only if
`f` vanishes outside `E.regSet`. -/
theorem mem_katsuraIdeal_toCorrespondence_iff (E : TopologicalQuiver.{u})
    (f : C₀(E.Vertex, ℂ)) :
    f ∈ E.toCorrespondence.katsuraIdeal ↔ ∀ v ∉ E.regSet, f v = 0 := by
  rw [CStarCorrespondence.mem_katsuraIdeal_iff, E.toCorrespondence_leftAct,
    E.leftAct_mem_compactIdeal_iff, E.mul_leftAct_eq_zero_iff]
  exact ⟨fun ⟨hfin, hsink⟩ v hv ↦ by
      rw [E.mem_regSet_iff] at hv
      by_cases hv_fin : v ∈ E.finSet
      · exact hsink v (by by_contra hns; exact hv ⟨hv_fin, hns⟩)
      · exact hfin v hv_fin,
    fun hreg ↦ ⟨fun v hv ↦ hreg v (by rw [E.mem_regSet_iff]; exact fun hr ↦ hv hr.1),
      fun v hv ↦ hreg v (by rw [E.mem_regSet_iff]; exact fun hr ↦ hr.2 hv)⟩⟩

end MuhlyTomforde

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Non-vacuity witness: the quiver Hilbert `C*`-module of `twoVertexQuiver` is nontrivial. -/
instance instNontrivialQuiverModuleTwoVertex : Nontrivial (QuiverModule twoVertexQuiver) := by
  have _ : CompactSpace twoVertexQuiver.Edge := inferInstanceAs (CompactSpace PUnit)
  refine ⟨⟨0, twoVertexQuiver.coeQuiverModule ⟨1, HasCompactSupport.of_compactSpace _⟩, fun h ↦ ?_⟩⟩
  have h' : twoVertexQuiver.coeQuiverModule ⟨1, HasCompactSupport.of_compactSpace _⟩ =
      twoVertexQuiver.coeQuiverModule 0 := by rw [map_zero]; exact h.symm
  exact zero_ne_one
    (DFunLike.congr_fun (twoVertexQuiver.coeQuiverModule_injective h') PUnit.unit).symm

/-- Separation witness on `twoVertexQuiver`: Katsura's ideal is both nonzero and proper. -/
theorem exists_mem_and_notMem_katsuraIdeal_twoVertexQuiver :
    (∃ f : C₀(twoVertexQuiver.Vertex, ℂ),
      f ≠ 0 ∧ f ∈ twoVertexQuiver.toCorrespondence.katsuraIdeal) ∧
    (∃ g : C₀(twoVertexQuiver.Vertex, ℂ),
      g ∉ twoVertexQuiver.toCorrespondence.katsuraIdeal) := by
  have _ : CompactSpace twoVertexQuiver.Vertex := inferInstanceAs (CompactSpace Bool)
  have _ : DiscreteTopology twoVertexQuiver.Vertex := inferInstanceAs (DiscreteTopology Bool)
  let f : C₀(twoVertexQuiver.Vertex, ℂ) := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
    ⟨fun b : Bool ↦ if b then 0 else 1, continuous_of_discreteTopology⟩
  let g : C₀(twoVertexQuiver.Vertex, ℂ) := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty
    ⟨fun b : Bool ↦ if b then 1 else 0, continuous_of_discreteTopology⟩
  refine ⟨⟨f, fun h0 ↦ one_ne_zero (DFunLike.congr_fun h0 (false : Bool)), ?_⟩, ⟨g, ?_⟩⟩
  · rw [twoVertexQuiver.mem_katsuraIdeal_toCorrespondence_iff, regSet_twoVertexQuiver]
    rintro (_ | _) hv <;> [exact absurd rfl hv; rfl]
  · rw [twoVertexQuiver.mem_katsuraIdeal_toCorrespondence_iff, regSet_twoVertexQuiver]
    exact fun hg ↦ one_ne_zero (hg (true : Bool) Bool.noConfusion)

end Witnesses

end PaperLib.TopologicalQuiver
