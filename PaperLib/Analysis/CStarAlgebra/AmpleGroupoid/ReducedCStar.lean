/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.AmpleGroupoid.SourceL2
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Reduced Groupoid C*-Algebras of Hausdorff Ample Groupoids

For a Hausdorff ample groupoid `C` (an étale locally compact Hausdorff topological groupoid whose
topology admits a basis of compact open bisections), we construct the reduced groupoid
`C*`-algebra `C*_r(G)` as the operator-norm completion of the complex Steinberg `*-algebra`
`SteinbergAlgebra ℂ C` in its reduced regular representation, together with Renault's faithful
contractive completely positive conditional expectation onto `C_0(G^{(0)}, ℂ)`.

## Main definitions

* `AmpleGroupoid.leftRegularRep`: for each unit `x : C`, the `*-representation`
  `π_x : SteinbergAlgebra ℂ C →⋆ₙₐ[ℂ] (SourceL2 C x →L[ℂ] SourceL2 C x)` acting by left
  convolution on `ℓ²(G_x)`.
* `AmpleGroupoid.sourceL1Norm`, `AmpleGroupoid.rangeL1Norm`, `AmpleGroupoid.iNorm`: the fiber
  `ℓ¹`-norms and Hahn's `I`-norm on `SteinbergAlgebra ℂ C`.
* `AmpleGroupoid.reducedGroupoidNorm`: the reduced norm `‖f‖_r = sup_x ‖π_x(f)‖`.
* `AmpleGroupoid.reducedRegularRep`: the faithful `*-homomorphism` into the `ℓ^∞`-direct product
  `∏^∞_{x} B(ℓ²(G_x))`.
* `AmpleGroupoid.ReducedGroupoidCStar`: the reduced groupoid `C*`-algebra `C*_r(G)`, equipped with
  canonical `NonUnitalCStarAlgebra`, `PartialOrder`, and `StarOrderedRing` instances.
* `AmpleGroupoid.conditionalExpectation` and `AmpleGroupoid.conditionalExpectationCP`: Renault's
  faithful contractive completely positive conditional expectation
  `E : ReducedGroupoidCStar C → C_0(C, ℂ)` extending restriction to the unit space.

## Main results

* `AmpleGroupoid.norm_leftRegularRep_le_iNorm`: Schur's test `‖π_x(f)‖ ≤ ‖f‖_I`.
* `AmpleGroupoid.reducedRegularRep_injective` and `AmpleGroupoid.reducedGroupoidNorm_eq_zero_iff`:
  faithfulness of the reduced regular representation on `SteinbergAlgebra ℂ C`.
* `AmpleGroupoid.reducedGroupoidNorm_star_mul_self`: the `C*`-identity `‖f* * f‖_r = ‖f‖_r ^ 2`.
* `AmpleGroupoid.ReducedGroupoidCStar.isUnital_of_compact`: `C*_r(G)` is unital when `G^{(0)}` is
  compact.
* `AmpleGroupoid.rep_comp_rightTranslateUnitary`: equivariance of `a.rep` under right translation.
* `AmpleGroupoid.conditionalExpectation_faithful`: `E(a* a) = 0 → a = 0`.
* `AmpleGroupoid.conditionalExpectation_map_cstarMatrix_nonneg`: complete positivity of `E`.

## References

* J. Renault, *A Groupoid Approach to C*-Algebras*, Springer LNM 793 (1980).
* A. L. T. Paterson, *Groupoids, Inverse Semigroups, and their Operator Algebras*, Birkhäuser
  (1999).
* B. Steinberg, *A groupoid approach to discrete inverse semigroup algebras*, Adv. Math. 223
  (2010), 689–727.
* A. Sims, *Hausdorff étale groupoids and their C*-algebras*, CRM Barcelona (2020).
-/

public section

open CategoryTheory
open scoped InnerProductSpace ZeroAtInfty ENNReal NNReal CStarAlgebra MatrixOrder ComplexOrder

namespace AmpleGroupoid

universe u v

/-! ### Left regular `*-representations` of the complex Steinberg algebra -/

section LeftRegularRep

variable {C : Type u} [Category.{v} C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)]

private lemma finite_sourceFiber_support [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    (f : SteinbergAlgebra ℂ C) (x : C) :
    (Function.support fun γ : SourceFiber C x ↦ f γ.1).Finite :=
  ((finite_sourceFiber_inter_of_isCompact (x := x) f.isCompact_support).preimage
    Subtype.val_injective.injOn).subset fun γ hγ ↦ ⟨hγ, γ.2⟩

private lemma finite_rangeFiber_support [IsEtaleGroupoid C] [T2Space (Quiver.Total C)]
    (f : SteinbergAlgebra ℂ C) (x : C) :
    (Function.support fun γ : RangeFiber C x ↦ f γ.1).Finite :=
  ((finite_rangeFiber_inter_of_isCompact (x := x) f.isCompact_support).preimage
    Subtype.val_injective.injOn).subset fun γ hγ ↦ ⟨hγ, γ.2⟩

private lemma finite_support_quotient_left [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (f : SteinbergAlgebra ℂ C) {x : C} (γ : SourceFiber C x) :
    (Function.support fun β : SourceFiber C x ↦
      f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))).Finite := by
  have heq : (Function.support fun β : SourceFiber C x ↦
      f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))) =
      (quotientLeftEquiv γ) ⁻¹' (Function.support fun α : RangeFiber C γ.1.right ↦ f α.1) := by
    ext β; simp [Function.mem_support, quotientLeftEquiv_apply]
  rw [heq]
  exact (finite_rangeFiber_support f γ.1.right).preimage (quotientLeftEquiv γ).injective.injOn

private lemma finite_support_quotient_right [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (f : SteinbergAlgebra ℂ C) {x : C} (β : SourceFiber C x) :
    (Function.support fun γ : SourceFiber C x ↦
      f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))).Finite := by
  have heq : (Function.support fun γ : SourceFiber C x ↦
      f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))) =
      (quotientRightEquiv β) ⁻¹' (Function.support fun α : SourceFiber C β.1.right ↦ f α.1) := by
    ext γ; simp [Function.mem_support, quotientRightEquiv_apply]
  rw [heq]
  exact (finite_sourceFiber_support f β.1.right).preimage (quotientRightEquiv β).injective.injOn

private noncomputable def leftRegularOp [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (x : C) (f : SteinbergAlgebra ℂ C) : SourceL2 C x →L[ℂ] SourceL2 C x :=
  let h := SteinbergAlgebra.exists_disjoint_bisection_decomposition f
  ∑ i : Fin h.choose, h.choose_spec.choose i • bisectionOp x (h.choose_spec.choose_spec.choose i)

private lemma leftRegularOp_apply_coord [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (x : C) (f : SteinbergAlgebra ℂ C) (ξ : SourceL2 C x) (γ : SourceFiber C x) :
    leftRegularOp x f ξ γ =
      ∑ᶠ β : SourceFiber C x,
        f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) * ξ β := by
  classical
  set h := SteinbergAlgebra.exists_disjoint_bisection_decomposition f
  set n := h.choose; set c := h.choose_spec.choose; set U := h.choose_spec.choose_spec.choose
  have hf : f = ∑ i : Fin n, c i • SteinbergAlgebra.indicator ℂ (U i) :=
    h.choose_spec.choose_spec.choose_spec.2
  have hsum_eval : leftRegularOp x f ξ γ = ∑ i : Fin n, c i * bisectionOp x (U i) ξ γ := by
    change (∑ i : Fin n, c i • bisectionOp x (U i)) ξ γ = _
    rw [sum_apply]
    have hcoe : ∀ (s : Finset (Fin n)) (g : Fin n → SourceL2 C x),
        (∑ i ∈ s, g i) γ = ∑ i ∈ s, g i γ := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hcoe]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hsum_eval]
  have hfin : ∀ i : Fin n,
      (Function.support fun β : SourceFiber C x ↦
        SteinbergAlgebra.indicator ℂ (U i)
          (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) * ξ β).Finite := fun i ↦
    (finite_support_quotient_left (SteinbergAlgebra.indicator ℂ (U i)) γ).subset fun β hβ h0 ↦
      hβ (by simp [h0])
  have hfin_ci : ∀ i : Fin n,
      (Function.support fun β : SourceFiber C x ↦
        c i * (SteinbergAlgebra.indicator ℂ (U i)
          (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) * ξ β)).Finite := fun i ↦
    (hfin i).subset fun β hβ h0 ↦ hβ (by dsimp only at h0 ⊢; rw [h0, mul_zero])
  have hterm : ∀ i : Fin n, c i * bisectionOp x (U i) ξ γ =
      ∑ᶠ β : SourceFiber C x, c i * (SteinbergAlgebra.indicator ℂ (U i)
        (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) * ξ β) := fun i ↦ by
    simpa only [bisectionOp_apply_coord, smul_eq_mul] using smul_finsum' (c i) (hfin i)
  simp_rw [hterm]
  rw [← finsum_sum_comm Finset.univ
    (fun (β : SourceFiber C x) (i : Fin n) ↦ c i * (SteinbergAlgebra.indicator ℂ (U i)
      (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) * ξ β))
    (fun i _ ↦ hfin_ci i)]
  refine finsum_congr fun β ↦ ?_
  rw [hf, SteinbergAlgebra.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [SteinbergAlgebra.smul_apply, mul_assoc]

private lemma leftRegularOp_indicator [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (x : C) (U : CompactOpenBisection C) :
    leftRegularOp x (SteinbergAlgebra.indicator ℂ U) = bisectionOp x U := by
  ext ξ γ; rw [leftRegularOp_apply_coord, bisectionOp_apply_coord]

private lemma leftRegularOp_add [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (x : C) (f g : SteinbergAlgebra ℂ C) :
    leftRegularOp x (f + g) = leftRegularOp x f + leftRegularOp x g := by
  ext ξ γ
  simp only [add_apply, SourceL2.add_apply]
  have hff : (Function.support fun β : SourceFiber C x ↦
      f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) * ξ β).Finite :=
    (finite_support_quotient_left f γ).subset fun β hβ h0 ↦ hβ (by simp [h0])
  have hfg : (Function.support fun β : SourceFiber C x ↦
      g (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) * ξ β).Finite :=
    (finite_support_quotient_left g γ).subset fun β hβ h0 ↦ hβ (by simp [h0])
  rw [leftRegularOp_apply_coord, leftRegularOp_apply_coord, leftRegularOp_apply_coord,
    ← finsum_add_distrib hff hfg]
  exact finsum_congr fun β ↦ by rw [SteinbergAlgebra.add_apply, add_mul]

private lemma leftRegularOp_zero [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (x : C) : leftRegularOp x (0 : SteinbergAlgebra ℂ C) = 0 := by
  ext ξ γ; simp only [zero_apply, SourceL2.zero_apply]; rw [leftRegularOp_apply_coord]; simp

private lemma leftRegularOp_smul [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (x : C) (c : ℂ) (f : SteinbergAlgebra ℂ C) :
    leftRegularOp x (c • f) = c • leftRegularOp x f := by
  ext ξ γ
  simp only [smul_apply, SourceL2.smul_apply]
  have hff : (Function.support fun β : SourceFiber C x ↦
      f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) * ξ β).Finite :=
    (finite_support_quotient_left f γ).subset fun β hβ h0 ↦ hβ (by simp [h0])
  have hsmul : c * ∑ᶠ β : SourceFiber C x,
      f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) * ξ β =
      ∑ᶠ β : SourceFiber C x,
        c * (f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) * ξ β) := by
    simpa only [smul_eq_mul] using smul_finsum' c hff
  rw [leftRegularOp_apply_coord, leftRegularOp_apply_coord, hsmul]
  exact finsum_congr fun β ↦ by rw [SteinbergAlgebra.smul_apply, mul_assoc]

private lemma leftRegularOp_mul [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (x : C) (f g : SteinbergAlgebra ℂ C) :
    leftRegularOp x (f * g) = leftRegularOp x f * leftRegularOp x g := by
  induction f using SteinbergAlgebra.induction_on_indicator with
  | hzero => simp [leftRegularOp_zero]
  | hadd f₁ f₂ ih₁ ih₂ => rw [add_mul, leftRegularOp_add, leftRegularOp_add, add_mul, ih₁, ih₂]
  | hind c U =>
    induction g using SteinbergAlgebra.induction_on_indicator with
    | hzero => simp [leftRegularOp_zero]
    | hadd g₁ g₂ ih₁ ih₂ => rw [mul_add, leftRegularOp_add, leftRegularOp_add, mul_add, ih₁, ih₂]
    | hind d V =>
      rw [smul_mul_smul_comm, SteinbergAlgebra.indicator_mul_indicator,
        leftRegularOp_smul, leftRegularOp_smul, leftRegularOp_smul,
        leftRegularOp_indicator, leftRegularOp_indicator, leftRegularOp_indicator,
        smul_mul_smul_comm, bisectionOp_mul]

private lemma leftRegularOp_star [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (x : C) (f : SteinbergAlgebra ℂ C) :
    leftRegularOp x (star f) = star (leftRegularOp x f) := by
  induction f using SteinbergAlgebra.induction_on_indicator with
  | hzero => simp [leftRegularOp_zero]
  | hadd f₁ f₂ ih₁ ih₂ =>
    rw [star_add, leftRegularOp_add, leftRegularOp_add, star_add, ih₁, ih₂]
  | hind c U =>
    rw [star_smul, SteinbergAlgebra.star_indicator, leftRegularOp_smul, leftRegularOp_smul,
      leftRegularOp_indicator, leftRegularOp_indicator, star_smul, bisectionOp_star]

/-- For each unit `x : C`, the left regular `*-representation`
`π_x : SteinbergAlgebra ℂ C →⋆ₙₐ[ℂ] (SourceL2 C x →L[ℂ] SourceL2 C x)` acting by left
convolution on `ℓ²(G_x)`. -/
noncomputable def leftRegularRep [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (x : C) : SteinbergAlgebra ℂ C →⋆ₙₐ[ℂ] (SourceL2 C x →L[ℂ] SourceL2 C x) where
  toFun := leftRegularOp x
  map_smul' := leftRegularOp_smul x
  map_zero' := leftRegularOp_zero x
  map_add' := leftRegularOp_add x
  map_mul' := leftRegularOp_mul x
  map_star' := leftRegularOp_star x

theorem leftRegularRep_apply_coord [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (x : C) (f : SteinbergAlgebra ℂ C) (ξ : SourceL2 C x) (γ : SourceFiber C x) :
    leftRegularRep x f ξ γ =
      ∑ᶠ β : SourceFiber C x,
        f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) * ξ β :=
  leftRegularOp_apply_coord x f ξ γ

@[simp]
theorem leftRegularRep_indicator [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (x : C) (U : CompactOpenBisection C) :
    leftRegularRep x (SteinbergAlgebra.indicator ℂ U) = bisectionOp x U :=
  leftRegularOp_indicator x U

theorem inner_leftRegularRep_sourceBasis [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (x : C) (f : SteinbergAlgebra ℂ C) (γ β : SourceFiber C x) :
    ⟪sourceBasis x γ, leftRegularRep x f (sourceBasis x β)⟫_ℂ =
      f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) := by
  rw [inner_sourceBasis_left, leftRegularRep_apply_coord, finsum_eq_single _ β]
  · simp
  · intro β' hβ'; simp [sourceBasis_apply_ne x hβ']

theorem inner_leftRegularRep_unit [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (x : C) (f : SteinbergAlgebra ℂ C) :
    ⟪sourceBasis x (SourceFiber.unit x),
      leftRegularRep x f (sourceBasis x (SourceFiber.unit x))⟫_ℂ = f (unitArrow x) := by
  rw [inner_leftRegularRep_sourceBasis]
  congr 1
  exact (mulArrow_congr rfl (invArrow_unitArrow x) (by simp) (by simp)).trans
    (mulArrow_unitArrow (unitArrow x))

theorem leftRegularRep_comp_rightTranslateUnitary [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]
    (f : SteinbergAlgebra ℂ C) (γ : Quiver.Total C) :
    leftRegularRep γ.left f ∘L
        (rightTranslateUnitary γ : SourceL2 C γ.right →L[ℂ] SourceL2 C γ.left) =
      (rightTranslateUnitary γ : SourceL2 C γ.right →L[ℂ] SourceL2 C γ.left) ∘L
        leftRegularRep γ.right f := by
  ext ξ β
  simp only [ContinuousLinearMap.comp_apply]
  change leftRegularRep γ.left f (rightTranslateUnitary γ ξ) β =
    rightTranslateUnitary γ (leftRegularRep γ.right f ξ) β
  rw [rightTranslateUnitary_apply_coord, leftRegularRep_apply_coord, leftRegularRep_apply_coord,
    ← finsum_comp_equiv (rightTranslateEquiv γ)]
  refine finsum_congr fun η ↦ ?_
  have h1 : rightTranslateUnitary γ ξ (rightTranslateEquiv γ η) = ξ η := by
    rw [rightTranslateUnitary_apply_coord]; simp
  rw [h1]
  congr 2
  have hcomp1 : (invArrow γ).left = (invArrow η.1).right := by
    rw [invArrow_left, invArrow_right, η.2]
  have hinv : invArrow (rightTranslateEquiv γ η).1 =
      mulArrow (invArrow γ) (invArrow η.1) hcomp1 := by
    rw [rightTranslateEquiv_apply, invArrow_mulArrow]
  have hcomp2 : β.1.left = (invArrow γ).right := by rw [invArrow_right, β.2]
  calc
    mulArrow β.1 (invArrow (rightTranslateEquiv γ η).1)
        (β.2.trans (rightTranslateEquiv γ η).2.symm)
        = mulArrow β.1 (mulArrow (invArrow γ) (invArrow η.1) hcomp1)
            (by rw [mulArrow_right, invArrow_right, β.2]) := mulArrow_congr rfl hinv _ _
    _ = mulArrow (mulArrow β.1 (invArrow γ) hcomp2) (invArrow η.1)
          (by rw [mulArrow_left, invArrow_left, invArrow_right, η.2]) :=
        (mulArrow_assoc _ _ _ _ _).symm
    _ = mulArrow ((rightTranslateEquiv γ).symm β).1 (invArrow η.1)
          (((rightTranslateEquiv γ).symm β).2.trans η.2.symm) :=
      mulArrow_congr (rightTranslateEquiv_symm_apply γ β).symm rfl _ _

end LeftRegularRep

/-! ### The `I`-norm and Schur's test -/

section INorm

section BasicINorm

variable {C : Type u} [Category.{v} C] [TopologicalSpace (Quiver.Total C)]

/-- The supremum of the source-fiber `ℓ¹`-norms `sup_x ∑_{γ ∈ G_x} ‖f(γ)‖`. -/
noncomputable def sourceL1Norm (f : SteinbergAlgebra ℂ C) : ℝ :=
  ⨆ x : C, ∑ᶠ γ : SourceFiber C x, ‖f γ.1‖

/-- The supremum of the range-fiber `ℓ¹`-norms `sup_x ∑_{γ ∈ G^x} ‖f(γ)‖`. -/
noncomputable def rangeL1Norm (f : SteinbergAlgebra ℂ C) : ℝ :=
  ⨆ x : C, ∑ᶠ γ : RangeFiber C x, ‖f γ.1‖

/-- Hahn's `I`-norm `‖f‖_I = max(sup_x ∑_{γ ∈ G_x} ‖f(γ)‖, sup_x ∑_{γ ∈ G^x} ‖f(γ)‖)` on
`SteinbergAlgebra ℂ C`. -/
noncomputable def iNorm (f : SteinbergAlgebra ℂ C) : ℝ :=
  max (sourceL1Norm f) (rangeL1Norm f)

theorem sourceL1Norm_def (f : SteinbergAlgebra ℂ C) :
    sourceL1Norm f = ⨆ x : C, ∑ᶠ γ : SourceFiber C x, ‖f γ.1‖ := by rfl

theorem rangeL1Norm_def (f : SteinbergAlgebra ℂ C) :
    rangeL1Norm f = ⨆ x : C, ∑ᶠ γ : RangeFiber C x, ‖f γ.1‖ := by rfl

theorem iNorm_def (f : SteinbergAlgebra ℂ C) :
    iNorm f = max (sourceL1Norm f) (rangeL1Norm f) := by rfl

theorem sourceL1Norm_nonneg (f : SteinbergAlgebra ℂ C) : 0 ≤ sourceL1Norm f :=
  Real.iSup_nonneg fun _ ↦ finsum_nonneg fun _ ↦ norm_nonneg _

theorem rangeL1Norm_nonneg (f : SteinbergAlgebra ℂ C) : 0 ≤ rangeL1Norm f :=
  Real.iSup_nonneg fun _ ↦ finsum_nonneg fun _ ↦ norm_nonneg _

theorem iNorm_nonneg (f : SteinbergAlgebra ℂ C) : 0 ≤ iNorm f :=
  le_max_of_le_left (sourceL1Norm_nonneg f)

private lemma finsum_sourceFiber_indicator_le [T2Space (Quiver.Total C)]
    (U : CompactOpenBisection C) (x : C) :
    ∑ᶠ γ : SourceFiber C x, ‖SteinbergAlgebra.indicator ℂ U γ.1‖ ≤ 1 := by
  by_cases h : ∃ γ : SourceFiber C x, γ.1 ∈ U
  · rcases h with ⟨γ₀, hγ₀⟩
    rw [finsum_eq_single _ γ₀]
    · simp [SteinbergAlgebra.indicator_apply_of_mem ℂ hγ₀]
    · intro γ hγ
      have hnot : γ.1 ∉ U := fun hmem ↦
        hγ (Subtype.ext (U.injOn_source hmem hγ₀ (γ.2.trans γ₀.2.symm)))
      simp [SteinbergAlgebra.indicator_apply_of_notMem ℂ hnot]
  · push Not at h
    rw [finsum_eq_zero_of_forall_eq_zero fun γ ↦ by
      simp [SteinbergAlgebra.indicator_apply_of_notMem ℂ (h γ)]]
    norm_num

private lemma finsum_rangeFiber_indicator_le [T2Space (Quiver.Total C)]
    (U : CompactOpenBisection C) (x : C) :
    ∑ᶠ γ : RangeFiber C x, ‖SteinbergAlgebra.indicator ℂ U γ.1‖ ≤ 1 := by
  by_cases h : ∃ γ : RangeFiber C x, γ.1 ∈ U
  · rcases h with ⟨γ₀, hγ₀⟩
    rw [finsum_eq_single _ γ₀]
    · simp [SteinbergAlgebra.indicator_apply_of_mem ℂ hγ₀]
    · intro γ hγ
      have hnot : γ.1 ∉ U := fun hmem ↦
        hγ (Subtype.ext (U.injOn_target hmem hγ₀ (γ.2.trans γ₀.2.symm)))
      simp [SteinbergAlgebra.indicator_apply_of_notMem ℂ hnot]
  · push Not at h
    rw [finsum_eq_zero_of_forall_eq_zero fun γ ↦ by
      simp [SteinbergAlgebra.indicator_apply_of_notMem ℂ (h γ)]]
    norm_num

theorem iNorm_indicator_le_one [T2Space (Quiver.Total C)] (U : CompactOpenBisection C) :
    iNorm (SteinbergAlgebra.indicator ℂ U) ≤ 1 :=
  max_le (Real.iSup_le (finsum_sourceFiber_indicator_le U) zero_le_one)
    (Real.iSup_le (finsum_rangeFiber_indicator_le U) zero_le_one)

end BasicINorm

variable {C : Type u} [Category.{v} C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]

private lemma finsum_rangeFiber_eq_sourceFiber_star (f : SteinbergAlgebra ℂ C) (x : C) :
    ∑ᶠ γ : RangeFiber C x, ‖f γ.1‖ = ∑ᶠ γ : SourceFiber C x, ‖(star f) γ.1‖ := by
  let e : SourceFiber C x ≃ RangeFiber C x :=
    { toFun := fun γ ↦ ⟨invArrow γ.1, by simp [γ.2]⟩
      invFun := fun γ ↦ ⟨invArrow γ.1, by simp [γ.2]⟩
      left_inv := fun γ ↦ Subtype.ext (invArrow_invArrow γ.1)
      right_inv := fun γ ↦ Subtype.ext (invArrow_invArrow γ.1) }
  rw [← finsum_comp_equiv e]
  exact finsum_congr fun γ ↦ by simp [e, SteinbergAlgebra.star_apply]

theorem rangeL1Norm_eq_sourceL1Norm_star (f : SteinbergAlgebra ℂ C) :
    rangeL1Norm f = sourceL1Norm (star f) := by
  simp only [rangeL1Norm, sourceL1Norm, finsum_rangeFiber_eq_sourceFiber_star]

theorem bddAbove_sourceL1 (f : SteinbergAlgebra ℂ C) :
    BddAbove (Set.range fun x : C ↦ ∑ᶠ γ : SourceFiber C x, ‖f γ.1‖) := by
  obtain ⟨n, c, U, -, hf⟩ := SteinbergAlgebra.exists_disjoint_bisection_decomposition f
  refine ⟨∑ i : Fin n, ‖c i‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hfin_u : ∀ i : Fin n,
      (Function.support fun γ : SourceFiber C x ↦
        ‖SteinbergAlgebra.indicator ℂ (U i) γ.1‖).Finite := fun i ↦
    (finite_sourceFiber_support (SteinbergAlgebra.indicator ℂ (U i)) x).subset fun γ hγ ↦ by
      simpa only [Function.mem_support, norm_ne_zero_iff] using hγ
  have hfin : ∀ i : Fin n,
      (Function.support fun γ : SourceFiber C x ↦
        ‖c i‖ * ‖SteinbergAlgebra.indicator ℂ (U i) γ.1‖).Finite := fun i ↦
    (hfin_u i).subset fun γ hγ h0 ↦ hγ (by dsimp only at h0 ⊢; rw [h0, mul_zero])
  have hfin_f : (Function.support fun γ : SourceFiber C x ↦ ‖f γ.1‖).Finite :=
    (finite_sourceFiber_support f x).subset fun γ hγ ↦ by
      simpa only [Function.mem_support, norm_ne_zero_iff] using hγ
  have hle : ∀ γ : SourceFiber C x,
      ‖f γ.1‖ ≤ ∑ i : Fin n, ‖c i‖ * ‖SteinbergAlgebra.indicator ℂ (U i) γ.1‖ := fun γ ↦ by
    rw [hf, SteinbergAlgebra.sum_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [SteinbergAlgebra.smul_apply, norm_mul])
  have hsum_fin : (Function.support fun γ : SourceFiber C x ↦
      ∑ i : Fin n, ‖c i‖ * ‖SteinbergAlgebra.indicator ℂ (U i) γ.1‖).Finite :=
    (Set.finite_iUnion fun i : Fin n ↦ hfin i).subset fun γ hγ ↦ by
      by_contra hnot
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at hnot
      exact hγ (Finset.sum_eq_zero fun i _ ↦ hnot i)
  calc
    ∑ᶠ γ : SourceFiber C x, ‖f γ.1‖
        ≤ ∑ᶠ γ : SourceFiber C x,
            ∑ i : Fin n, ‖c i‖ * ‖SteinbergAlgebra.indicator ℂ (U i) γ.1‖ :=
      finsum_le_finsum hfin_f hsum_fin hle
    _ = ∑ i : Fin n, ∑ᶠ γ : SourceFiber C x,
          ‖c i‖ * ‖SteinbergAlgebra.indicator ℂ (U i) γ.1‖ :=
      finsum_sum_comm Finset.univ
        (fun (γ : SourceFiber C x) (i : Fin n) ↦
          ‖c i‖ * ‖SteinbergAlgebra.indicator ℂ (U i) γ.1‖) (fun i _ ↦ hfin i)
    _ ≤ ∑ i : Fin n, ‖c i‖ := Finset.sum_le_sum fun i _ ↦ by
      rw [show ∑ᶠ γ : SourceFiber C x, ‖c i‖ * ‖SteinbergAlgebra.indicator ℂ (U i) γ.1‖ =
          ‖c i‖ * ∑ᶠ γ : SourceFiber C x, ‖SteinbergAlgebra.indicator ℂ (U i) γ.1‖ from
        by simpa only [smul_eq_mul] using (smul_finsum' ‖c i‖ (hfin_u i)).symm]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (finsum_sourceFiber_indicator_le (U i) x) (norm_nonneg (c i))

theorem bddAbove_rangeL1 (f : SteinbergAlgebra ℂ C) :
    BddAbove (Set.range fun x : C ↦ ∑ᶠ γ : RangeFiber C x, ‖f γ.1‖) := by
  simpa only [finsum_rangeFiber_eq_sourceFiber_star] using bddAbove_sourceL1 (star f)

theorem finsum_sourceFiber_norm_le_sourceL1Norm (f : SteinbergAlgebra ℂ C) (x : C) :
    ∑ᶠ γ : SourceFiber C x, ‖f γ.1‖ ≤ sourceL1Norm f :=
  le_ciSup (bddAbove_sourceL1 f) x

theorem finsum_rangeFiber_norm_le_rangeL1Norm (f : SteinbergAlgebra ℂ C) (x : C) :
    ∑ᶠ γ : RangeFiber C x, ‖f γ.1‖ ≤ rangeL1Norm f :=
  le_ciSup (bddAbove_rangeL1 f) x

private lemma sum_le_finsum_of_nonneg {ι : Type*} (s : Finset ι) {g : ι → ℝ}
    (hg : ∀ i, 0 ≤ g i) (hfin : (Function.support g).Finite) :
    ∑ i ∈ s, g i ≤ ∑ᶠ i, g i := by
  classical
  rw [finsum_eq_sum _ hfin]
  calc
    ∑ i ∈ s, g i = ∑ i ∈ s ∩ hfin.toFinset, g i := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun i hi hnot ↦ ?_
      have hnotm : i ∉ hfin.toFinset := fun hm ↦ hnot (Finset.mem_inter.mpr ⟨hi, hm⟩)
      simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hnotm
    _ ≤ ∑ i ∈ hfin.toFinset, g i :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i _ _ ↦ hg i

/-- Schur's test in geometric-mean form:
`‖π_x(f)‖² ≤ rangeL1Norm f * sourceL1Norm f` for every unit `x : C` and `f ∈ SteinbergAlgebra ℂ C`.
-/
theorem norm_leftRegularRep_sq_le (x : C) (f : SteinbergAlgebra ℂ C) :
    ‖leftRegularRep x f‖ ^ 2 ≤ rangeL1Norm f * sourceL1Norm f := by
  classical
  have hM : 0 ≤ rangeL1Norm f * sourceL1Norm f :=
    mul_nonneg (rangeL1Norm_nonneg f) (sourceL1Norm_nonneg f)
  suffices hbound : ∀ ξ : SourceL2 C x,
      ‖leftRegularRep x f ξ‖ ^ 2 ≤ rangeL1Norm f * sourceL1Norm f * ‖ξ‖ ^ 2 by
    have hop : ‖leftRegularRep x f‖ ≤ √(rangeL1Norm f * sourceL1Norm f) :=
      ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun ξ ↦ by
        have h1 : ‖leftRegularRep x f ξ‖ ^ 2 ≤ (√(rangeL1Norm f * sourceL1Norm f) * ‖ξ‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hM]; exact hbound ξ
        nlinarith [norm_nonneg (leftRegularRep x f ξ),
          mul_nonneg (Real.sqrt_nonneg (rangeL1Norm f * sourceL1Norm f)) (norm_nonneg ξ)]
    have hsq := mul_self_le_mul_self (norm_nonneg _) hop
    rwa [← sq, ← sq, Real.sq_sqrt hM] at hsq
  intro ξ
  rw [SourceL2.norm_sq_eq_tsum]
  refine (SourceL2.summable_norm_sq (leftRegularRep x f ξ)).tsum_le_of_sum_le fun F ↦ ?_
  let B : Finset (SourceFiber C x) := F.biUnion fun γ ↦ (finite_support_quotient_left f γ).toFinset
  have hcoord_sq : ∀ γ ∈ F, ‖leftRegularRep x f ξ γ‖ ^ 2 ≤ rangeL1Norm f * ∑ β ∈ B,
      ‖f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))‖ * ‖ξ β‖ ^ 2 := by
    intro γ hγF
    have hsuppB : (Function.support fun β : SourceFiber C x ↦
        f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm)) * ξ β) ⊆ (B : Set _) := fun β hβ ↦
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨γ, hγF,
        (finite_support_quotient_left f γ).mem_toFinset.mpr fun h0 ↦ hβ (by simp [h0])⟩)
    have hnorm : ‖leftRegularRep x f ξ γ‖ ≤
        ∑ β ∈ B, ‖f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))‖ * ‖ξ β‖ := by
      rw [leftRegularRep_apply_coord, finsum_eq_sum_of_support_subset _ hsuppB]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ by rw [norm_mul])
    have hcs : (∑ β ∈ B, ‖f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))‖ * ‖ξ β‖) ^ 2 ≤
        (∑ β ∈ B, ‖f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))‖) *
          (∑ β ∈ B, ‖f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))‖ * ‖ξ β‖ ^ 2) := by
      have hrew : ∑ β ∈ B, ‖f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))‖ * ‖ξ β‖ =
          ∑ β ∈ B, √‖f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))‖ *
            (√‖f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))‖ * ‖ξ β‖) :=
        Finset.sum_congr rfl fun β _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      rw [hrew]
      refine (Finset.sum_mul_sq_le_sq_mul_sq B _ _).trans_eq ?_
      congr 1
      · exact Finset.sum_congr rfl fun β _ ↦ Real.sq_sqrt (norm_nonneg _)
      · exact Finset.sum_congr rfl fun β _ ↦ by rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    have hrow : ∑ β ∈ B, ‖f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))‖ ≤
        rangeL1Norm f := by
      have hrow_eq : ∑ᶠ β : SourceFiber C x,
            ‖f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))‖ =
          ∑ᶠ α : RangeFiber C γ.1.right, ‖f α.1‖ := by
        simpa only [quotientLeftEquiv_apply] using
          finsum_comp_equiv (quotientLeftEquiv γ) (f := fun α : RangeFiber C γ.1.right ↦ ‖f α.1‖)
      have hfin_row : (Function.support fun β : SourceFiber C x ↦
          ‖f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))‖).Finite :=
        (finite_support_quotient_left f γ).subset fun β hβ ↦ by
          simpa only [Function.mem_support, norm_ne_zero_iff] using hβ
      exact (sum_le_finsum_of_nonneg B (fun _ ↦ norm_nonneg _) hfin_row).trans
        (hrow_eq.le.trans (finsum_rangeFiber_norm_le_rangeL1Norm f γ.1.right))
    have hsq1 : ‖leftRegularRep x f ξ γ‖ ^ 2 ≤
        (∑ β ∈ B, ‖f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))‖ * ‖ξ β‖) ^ 2 := by
      nlinarith [norm_nonneg (leftRegularRep x f ξ γ)]
    exact hsq1.trans (hcs.trans (mul_le_mul_of_nonneg_right hrow
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (sq_nonneg _))))
  calc
    ∑ γ ∈ F, ‖leftRegularRep x f ξ γ‖ ^ 2
        ≤ ∑ γ ∈ F, rangeL1Norm f * ∑ β ∈ B,
            ‖f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))‖ * ‖ξ β‖ ^ 2 :=
      Finset.sum_le_sum hcoord_sq
    _ = rangeL1Norm f * ∑ β ∈ B,
          (∑ γ ∈ F, ‖f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))‖) * ‖ξ β‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      exact congrArg (rangeL1Norm f * ·) (Finset.sum_congr rfl fun β _ ↦ by rw [Finset.sum_mul])
    _ ≤ rangeL1Norm f * ∑ β ∈ B, sourceL1Norm f * ‖ξ β‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦
        mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (rangeL1Norm_nonneg f)
      have hcol_eq : ∑ᶠ γ : SourceFiber C x,
            ‖f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))‖ =
          ∑ᶠ α : SourceFiber C β.1.right, ‖f α.1‖ := by
        simpa only [quotientRightEquiv_apply] using
          finsum_comp_equiv (quotientRightEquiv β) (f := fun α : SourceFiber C β.1.right ↦ ‖f α.1‖)
      have hfin_col : (Function.support fun γ : SourceFiber C x ↦
          ‖f (mulArrow γ.1 (invArrow β.1) (γ.2.trans β.2.symm))‖).Finite :=
        (finite_support_quotient_right f β).subset fun γ hγ ↦ by
          simpa only [Function.mem_support, norm_ne_zero_iff] using hγ
      exact (sum_le_finsum_of_nonneg F (fun _ ↦ norm_nonneg _) hfin_col).trans
        (hcol_eq.le.trans (finsum_sourceFiber_norm_le_sourceL1Norm f β.1.right))
    _ = rangeL1Norm f * sourceL1Norm f * ∑ β ∈ B, ‖ξ β‖ ^ 2 := by rw [← Finset.mul_sum, mul_assoc]
    _ ≤ rangeL1Norm f * sourceL1Norm f * ‖ξ‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hM
      rw [SourceL2.norm_sq_eq_tsum]
      exact (SourceL2.summable_norm_sq ξ).sum_le_tsum B (fun _ _ ↦ sq_nonneg _)

/-- Schur's test: every left regular representation `π_x` is bounded by the `I`-norm. -/
theorem norm_leftRegularRep_le_iNorm (x : C) (f : SteinbergAlgebra ℂ C) :
    ‖leftRegularRep x f‖ ≤ iNorm f := by
  have h1 : rangeL1Norm f * sourceL1Norm f ≤ iNorm f ^ 2 := by
    rw [sq]
    exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (sourceL1Norm_nonneg f) (iNorm_nonneg f)
  nlinarith [(norm_leftRegularRep_sq_le x f).trans h1,
    norm_nonneg (leftRegularRep x f), iNorm_nonneg f]

end INorm

/-! ### The reduced norm, reduced regular representation, and `ReducedGroupoidCStar` -/

section ReducedCStarDef

variable {C : Type u} [Category.{v} C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]

/-- The reduced groupoid `C*`-norm `‖f‖_r = sup_{x : C} ‖π_x(f)‖` on `SteinbergAlgebra ℂ C`. -/
noncomputable def reducedGroupoidNorm (f : SteinbergAlgebra ℂ C) : ℝ :=
  ⨆ x : C, ‖leftRegularRep x f‖

theorem reducedGroupoidNorm_def (f : SteinbergAlgebra ℂ C) :
    reducedGroupoidNorm f = ⨆ x : C, ‖leftRegularRep x f‖ := by rfl

theorem bddAbove_norm_leftRegularRep (f : SteinbergAlgebra ℂ C) :
    BddAbove (Set.range fun x : C ↦ ‖leftRegularRep x f‖) :=
  ⟨iNorm f, by rintro _ ⟨x, rfl⟩; exact norm_leftRegularRep_le_iNorm x f⟩

theorem reducedGroupoidNorm_nonneg (f : SteinbergAlgebra ℂ C) : 0 ≤ reducedGroupoidNorm f :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

theorem norm_leftRegularRep_le_reducedGroupoidNorm (x : C) (f : SteinbergAlgebra ℂ C) :
    ‖leftRegularRep x f‖ ≤ reducedGroupoidNorm f :=
  le_ciSup (bddAbove_norm_leftRegularRep f) x

theorem reducedGroupoidNorm_le_iNorm (f : SteinbergAlgebra ℂ C) :
    reducedGroupoidNorm f ≤ iNorm f :=
  Real.iSup_le (fun x ↦ norm_leftRegularRep_le_iNorm x f) (iNorm_nonneg f)

theorem norm_apply_le_reducedGroupoidNorm (f : SteinbergAlgebra ℂ C) (γ : Quiver.Total C) :
    ‖f γ‖ ≤ reducedGroupoidNorm f := by
  let γ' : SourceFiber C γ.left := ⟨γ, rfl⟩
  have hinner : ⟪sourceBasis γ.left γ',
      leftRegularRep γ.left f (sourceBasis γ.left (SourceFiber.unit γ.left))⟫_ℂ = f γ := by
    rw [inner_leftRegularRep_sourceBasis]
    congr 1
    exact (mulArrow_congr rfl (invArrow_unitArrow γ.left) (by simp [γ']) (by simp [γ'])).trans
      (mulArrow_unitArrow γ)
  rw [← hinner]
  calc
    ‖⟪sourceBasis γ.left γ',
        leftRegularRep γ.left f (sourceBasis γ.left (SourceFiber.unit γ.left))⟫_ℂ‖
        ≤ ‖sourceBasis γ.left γ'‖ *
          ‖leftRegularRep γ.left f (sourceBasis γ.left (SourceFiber.unit γ.left))‖ :=
      norm_inner_le_norm _ _
    _ = ‖leftRegularRep γ.left f (sourceBasis γ.left (SourceFiber.unit γ.left))‖ := by
      simp [norm_sourceBasis]
    _ ≤ ‖leftRegularRep γ.left f‖ * ‖sourceBasis γ.left (SourceFiber.unit γ.left)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖leftRegularRep γ.left f‖ := by simp [norm_sourceBasis]
    _ ≤ reducedGroupoidNorm f := norm_leftRegularRep_le_reducedGroupoidNorm γ.left f

variable (C)

/-- The reduced regular `*-representation` of `SteinbergAlgebra ℂ C` into the `ℓ^∞`-direct
product `∏^∞_{x : C} B(ℓ²(G_x))`. -/
noncomputable def reducedRegularRep :
    SteinbergAlgebra ℂ C →⋆ₙₐ[ℂ] lp (fun x : C ↦ (SourceL2 C x →L[ℂ] SourceL2 C x)) ∞ where
  toFun f := ⟨fun x ↦ leftRegularRep x f, memℓp_infty (bddAbove_norm_leftRegularRep f)⟩
  map_smul' c f := lp.ext (funext fun x ↦ map_smul (leftRegularRep x) c f)
  map_zero' := lp.ext (funext fun x ↦ map_zero (leftRegularRep x))
  map_add' f g := lp.ext (funext fun x ↦ map_add (leftRegularRep x) f g)
  map_mul' f g := lp.ext (funext fun x ↦ map_mul (leftRegularRep x) f g)
  map_star' f := lp.ext (funext fun x ↦ map_star (leftRegularRep x) f)

variable {C}

@[simp]
theorem reducedRegularRep_apply (f : SteinbergAlgebra ℂ C) (x : C) :
    reducedRegularRep C f x = leftRegularRep x f := by rfl

theorem norm_reducedRegularRep (f : SteinbergAlgebra ℂ C) :
    ‖reducedRegularRep C f‖ = reducedGroupoidNorm f := by
  rw [lp.norm_eq_ciSup]; rfl

theorem reducedRegularRep_injective : Function.Injective (reducedRegularRep C) := by
  intro f g hfg
  ext γ
  have h0 : reducedRegularRep C (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  have hn : reducedGroupoidNorm (f - g) = 0 := by rw [← norm_reducedRegularRep, h0, norm_zero]
  have hle : ‖(f - g) γ‖ ≤ 0 := hn ▸ norm_apply_le_reducedGroupoidNorm (f - g) γ
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

theorem reducedGroupoidNorm_eq_zero_iff (f : SteinbergAlgebra ℂ C) :
    reducedGroupoidNorm f = 0 ↔ f = 0 := by
  rw [← norm_reducedRegularRep, norm_eq_zero]
  exact ⟨fun h ↦ reducedRegularRep_injective (h.trans (map_zero _).symm), fun h ↦ by simp [h]⟩

theorem reducedGroupoidNorm_star_mul_self (f : SteinbergAlgebra ℂ C) :
    reducedGroupoidNorm (star f * f) = reducedGroupoidNorm f ^ 2 := by
  rw [← norm_reducedRegularRep, ← norm_reducedRegularRep, map_mul, map_star,
    CStarRing.norm_star_mul_self, sq]

theorem reducedGroupoidNorm_mul_le (f g : SteinbergAlgebra ℂ C) :
    reducedGroupoidNorm (f * g) ≤ reducedGroupoidNorm f * reducedGroupoidNorm g := by
  rw [← norm_reducedRegularRep, ← norm_reducedRegularRep, ← norm_reducedRegularRep, map_mul]
  exact norm_mul_le _ _

theorem reducedGroupoidNorm_add_le (f g : SteinbergAlgebra ℂ C) :
    reducedGroupoidNorm (f + g) ≤ reducedGroupoidNorm f + reducedGroupoidNorm g := by
  rw [← norm_reducedRegularRep, ← norm_reducedRegularRep, ← norm_reducedRegularRep, map_add]
  exact norm_add_le _ _

theorem reducedGroupoidNorm_star (f : SteinbergAlgebra ℂ C) :
    reducedGroupoidNorm (star f) = reducedGroupoidNorm f := by
  rw [← norm_reducedRegularRep, ← norm_reducedRegularRep, map_star, norm_star]

theorem reducedGroupoidNorm_smul (c : ℂ) (f : SteinbergAlgebra ℂ C) :
    reducedGroupoidNorm (c • f) = ‖c‖ * reducedGroupoidNorm f := by
  have h := map_smul (reducedRegularRep C) c f
  rw [← norm_reducedRegularRep, ← norm_reducedRegularRep, h, norm_smul]

theorem reducedGroupoidNorm_indicator_le_one (U : CompactOpenBisection C) :
    reducedGroupoidNorm (SteinbergAlgebra.indicator ℂ U) ≤ 1 :=
  (reducedGroupoidNorm_le_iNorm _).trans (iNorm_indicator_le_one U)

variable (C)

/-- The closed `*-subalgebra` of `∏^∞_{x : C} B(ℓ²(G_x))` generated by the image of the
Steinberg `*-algebra` under the reduced regular representation. -/
@[expose] noncomputable def reducedGroupoidSubalgebra :
    NonUnitalStarSubalgebra ℂ
      (lp (fun x : C ↦ (SourceL2 C x →L[ℂ] SourceL2 C x)) ∞) :=
  (reducedRegularRep C).range.topologicalClosure

/-- The reduced groupoid `C*`-algebra `C*_r(G)` of a Hausdorff ample groupoid `C`, defined as the
operator-norm completion of `SteinbergAlgebra ℂ C` inside `∏^∞_{x : C} B(ℓ²(G_x))`. -/
@[expose] def ReducedGroupoidCStar : Type (max u v) :=
  reducedGroupoidSubalgebra C

namespace ReducedGroupoidCStar

noncomputable instance instNonUnitalCStarAlgebra :
    NonUnitalCStarAlgebra (ReducedGroupoidCStar C) :=
  have : IsClosed (reducedGroupoidSubalgebra C :
      Set (lp (fun x : C ↦ (SourceL2 C x →L[ℂ] SourceL2 C x)) ∞)) :=
    NonUnitalStarSubalgebra.isClosed_topologicalClosure (reducedRegularRep C).range
  inferInstanceAs (NonUnitalCStarAlgebra (reducedGroupoidSubalgebra C))

noncomputable instance instPartialOrder : PartialOrder (ReducedGroupoidCStar C) :=
  CStarAlgebra.spectralOrder (ReducedGroupoidCStar C)

instance instStarOrderedRing : StarOrderedRing (ReducedGroupoidCStar C) :=
  CStarAlgebra.spectralOrderedRing (ReducedGroupoidCStar C)

variable {C}

/-- The canonical `*-representation` of `ReducedGroupoidCStar C` on `ℓ²(G_x)` obtained by
evaluating at the coordinate `x : C`. -/
noncomputable def rep (x : C) :
    ReducedGroupoidCStar C →⋆ₙₐ[ℂ] (SourceL2 C x →L[ℂ] SourceL2 C x) where
  toFun a := a.1 x
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

@[ext]
theorem ext {a b : ReducedGroupoidCStar C} (h : ∀ x : C, rep x a = rep x b) : a = b :=
  Subtype.ext (lp.ext (funext h))

theorem norm_rep_le (a : ReducedGroupoidCStar C) (x : C) : ‖rep x a‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero a.1 x

theorem norm_eq_iSup_rep (a : ReducedGroupoidCStar C) : ‖a‖ = ⨆ x : C, ‖rep x a‖ :=
  lp.norm_eq_ciSup a.1

theorem continuous_rep (x : C) : Continuous (rep x : ReducedGroupoidCStar C → _) := by
  refine continuous_iff_continuousAt.mpr fun a ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun b hb ↦ ?_⟩
  rw [dist_eq_norm] at hb ⊢
  rw [← map_sub]
  exact (norm_rep_le (b - a) x).trans_lt hb

variable (C)

/-- The canonical dense `*-embedding` of the complex Steinberg algebra into the reduced groupoid
`C*`-algebra `ReducedGroupoidCStar C`. -/
noncomputable def toReducedCStar :
    SteinbergAlgebra ℂ C →⋆ₙₐ[ℂ] ReducedGroupoidCStar C where
  toFun f := (⟨reducedRegularRep C f,
    NonUnitalStarSubalgebra.le_topologicalClosure _ ⟨f, rfl⟩⟩ : reducedGroupoidSubalgebra C)
  map_smul' c f := Subtype.ext (map_smul (reducedRegularRep C) c f)
  map_zero' := Subtype.ext (map_zero (reducedRegularRep C))
  map_add' f g := Subtype.ext (map_add (reducedRegularRep C) f g)
  map_mul' f g := Subtype.ext (map_mul (reducedRegularRep C) f g)
  map_star' f := Subtype.ext (map_star (reducedRegularRep C) f)

variable {C}

@[simp]
theorem rep_toReducedCStar (x : C) (f : SteinbergAlgebra ℂ C) :
    rep x (toReducedCStar C f) = leftRegularRep x f := by rfl

theorem norm_toReducedCStar (f : SteinbergAlgebra ℂ C) :
    ‖toReducedCStar C f‖ = reducedGroupoidNorm f :=
  norm_reducedRegularRep f

theorem toReducedCStar_injective : Function.Injective (toReducedCStar C) := fun _ _ hfg ↦
  reducedRegularRep_injective (congrArg Subtype.val hfg)

theorem denseRange_toReducedCStar : DenseRange (toReducedCStar C) := by
  intro a
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨f, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp a.2 ε hε
  exact ⟨toReducedCStar C f, ⟨f, rfl⟩, hy⟩

/-- Extension of identities from the dense Steinberg subalgebra `toReducedCStar C` to all of
`ReducedGroupoidCStar C`. -/
theorem eq_on_of_toReducedCStar {X : Type*} [TopologicalSpace X] [T2Space X]
    {F G : ReducedGroupoidCStar C → X} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f : SteinbergAlgebra ℂ C, F (toReducedCStar C f) = G (toReducedCStar C f)) :
    ∀ a : ReducedGroupoidCStar C, F a = G a :=
  fun a ↦ congrFun (denseRange_toReducedCStar.equalizer hF hG (funext h)) a

section CompactUnitSpace

variable [CompactSpace C]

variable (C)

/-- When the unit space `C` is compact, the image of `SteinbergAlgebra.unitOfCompact ℂ C` is a
two-sided multiplicative identity in `ReducedGroupoidCStar C`. -/
noncomputable def unitOfCompact : ReducedGroupoidCStar C :=
  toReducedCStar C (SteinbergAlgebra.unitOfCompact ℂ C)

variable {C}

@[simp]
theorem unitOfCompact_mul (a : ReducedGroupoidCStar C) : unitOfCompact C * a = a :=
  eq_on_of_toReducedCStar (F := fun b ↦ unitOfCompact C * b) (G := fun b ↦ b)
    (continuous_const.mul continuous_id) continuous_id
    (fun f ↦ by rw [unitOfCompact, ← map_mul, SteinbergAlgebra.unitOfCompact_mul]) a

@[simp]
theorem mul_unitOfCompact (a : ReducedGroupoidCStar C) : a * unitOfCompact C = a :=
  eq_on_of_toReducedCStar (F := fun b ↦ b * unitOfCompact C) (G := fun b ↦ b)
    (continuous_id.mul continuous_const) continuous_id
    (fun f ↦ by rw [unitOfCompact, ← map_mul, SteinbergAlgebra.mul_unitOfCompact]) a

@[simp]
theorem star_unitOfCompact : star (unitOfCompact C) = unitOfCompact C := by
  rw [unitOfCompact, ← map_star, SteinbergAlgebra.star_unitOfCompact]

theorem isUnital_of_compact : IsUnital (ReducedGroupoidCStar C) :=
  ⟨unitOfCompact C, fun a ↦ ⟨unitOfCompact_mul a, mul_unitOfCompact a⟩⟩

end CompactUnitSpace

end ReducedGroupoidCStar

variable {C}

/-- Every element `a ∈ C*_r(G)` intertwines the left regular representations along right
translation `U_γ : ℓ²(G_{r(γ)}) ≃ₗᵢ[ℂ] ℓ²(G_{s(γ)})`. -/
theorem rep_comp_rightTranslateUnitary (a : ReducedGroupoidCStar C) (γ : Quiver.Total C) :
    ReducedGroupoidCStar.rep γ.left a ∘L
        (rightTranslateUnitary γ : SourceL2 C γ.right →L[ℂ] SourceL2 C γ.left) =
      (rightTranslateUnitary γ : SourceL2 C γ.right →L[ℂ] SourceL2 C γ.left) ∘L
        ReducedGroupoidCStar.rep γ.right a := by
  let U : SourceL2 C γ.right →L[ℂ] SourceL2 C γ.left := rightTranslateUnitary γ
  have hL : Continuous (fun b : ReducedGroupoidCStar C ↦
      ReducedGroupoidCStar.rep γ.left b ∘L U) :=
    ((ContinuousLinearMap.compL ℂ (SourceL2 C γ.right) (SourceL2 C γ.left)
      (SourceL2 C γ.left)).flip U).continuous.comp (ReducedGroupoidCStar.continuous_rep γ.left)
  have hR : Continuous (fun b : ReducedGroupoidCStar C ↦
      U ∘L ReducedGroupoidCStar.rep γ.right b) :=
    (ContinuousLinearMap.compL ℂ (SourceL2 C γ.right) (SourceL2 C γ.right)
      (SourceL2 C γ.left) U).continuous.comp (ReducedGroupoidCStar.continuous_rep γ.right)
  exact ReducedGroupoidCStar.eq_on_of_toReducedCStar hL hR (fun f ↦ by
    rw [ReducedGroupoidCStar.rep_toReducedCStar, ReducedGroupoidCStar.rep_toReducedCStar]
    exact leftRegularRep_comp_rightTranslateUnitary f γ) a

end ReducedCStarDef

/-! ### Renault's faithful conditional expectation -/

section C0Embedding

variable {C : Type u} [TopologicalSpace C]

private noncomputable def c0ToLinfty : C₀(C, ℂ) →⋆ₙₐ[ℂ] lp (fun _ : C ↦ ℂ) ∞ where
  toFun g := ⟨fun x ↦ g x, memℓp_infty ⟨‖g‖, by
    rintro _ ⟨x, rfl⟩; exact ZeroAtInftyContinuousMap.norm_coe_le_norm g x⟩⟩
  map_smul' _ _ := lp.ext rfl
  map_zero' := lp.ext rfl
  map_add' _ _ := lp.ext rfl
  map_mul' _ _ := lp.ext rfl
  map_star' _ := lp.ext rfl

private lemma c0ToLinfty_injective : Function.Injective (c0ToLinfty (C := C)) := by
  intro f g hfg
  ext x
  exact congrArg (fun F : lp (fun _ : C ↦ ℂ) ∞ ↦ F x) hfg

end C0Embedding

section ConditionalExpectation

variable {C : Type u} [Category.{v} C] [IsGroupoid C] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] [IsAmpleGroupoid C] [T2Space (Quiver.Total C)]

private noncomputable def conditionalExpectationFun (a : ReducedGroupoidCStar C) (x : C) : ℂ :=
  ⟪sourceBasis x (SourceFiber.unit x),
    ReducedGroupoidCStar.rep x a (sourceBasis x (SourceFiber.unit x))⟫_ℂ

private lemma norm_conditionalExpectationFun_le (a : ReducedGroupoidCStar C) (x : C) :
    ‖conditionalExpectationFun a x‖ ≤ ‖a‖ := by
  unfold conditionalExpectationFun
  calc
    ‖⟪sourceBasis x (SourceFiber.unit x),
        ReducedGroupoidCStar.rep x a (sourceBasis x (SourceFiber.unit x))⟫_ℂ‖
        ≤ ‖sourceBasis x (SourceFiber.unit x)‖ *
          ‖ReducedGroupoidCStar.rep x a (sourceBasis x (SourceFiber.unit x))‖ :=
      norm_inner_le_norm _ _
    _ = ‖ReducedGroupoidCStar.rep x a (sourceBasis x (SourceFiber.unit x))‖ := by
      simp [norm_sourceBasis]
    _ ≤ ‖ReducedGroupoidCStar.rep x a‖ * ‖sourceBasis x (SourceFiber.unit x)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖ReducedGroupoidCStar.rep x a‖ := by simp [norm_sourceBasis]
    _ ≤ ‖a‖ := ReducedGroupoidCStar.norm_rep_le a x

private lemma conditionalExpectationFun_toReducedCStar (f : SteinbergAlgebra ℂ C) (x : C) :
    conditionalExpectationFun (ReducedGroupoidCStar.toReducedCStar C f) x = f (unitArrow x) := by
  unfold conditionalExpectationFun
  rw [ReducedGroupoidCStar.rep_toReducedCStar]
  exact inner_leftRegularRep_unit x f

private noncomputable def restrictToUnitC0 (f : SteinbergAlgebra ℂ C) : C₀(C, ℂ) where
  toFun x := f (unitArrow x)
  continuous_toFun := f.isLocallyConstant.continuous.comp isOpenEmbedding_unitArrow.continuous
  zero_at_infty' := by
    have hK : IsCompact (Quiver.Total.left '' Function.support (f : Quiver.Total C → ℂ)) :=
      f.isCompact_support.image TauCeti.IsTopologicalGroupoid.continuous_source
    have hev : ∀ᶠ x in Filter.cocompact C, f (unitArrow x) = 0 := by
      filter_upwards [Filter.mem_cocompact.mpr ⟨_, hK, Set.Subset.rfl⟩] with x hx
      by_contra hne
      exact hx ⟨unitArrow x, hne, rfl⟩
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma exists_c0_eq_conditionalExpectationFun (a : ReducedGroupoidCStar C) :
    ∃ g : C₀(C, ℂ), ∀ x : C, g x = conditionalExpectationFun a x := by
  have happrox : ∀ n : ℕ, ∃ f : SteinbergAlgebra ℂ C,
      ‖ReducedGroupoidCStar.toReducedCStar C f - a‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨f, rfl⟩, hf⟩ := Metric.mem_closure_iff.mp
      (ReducedGroupoidCStar.denseRange_toReducedCStar a) _ (by positivity : (0 : ℝ) < 1 / (n + 1))
    rw [dist_comm, dist_eq_norm] at hf
    exact ⟨f, hf⟩
  choose f hf using happrox
  have hdiff : ∀ m n : ℕ, ‖restrictToUnitC0 (f m) - restrictToUnitC0 (f n)‖ ≤
      ‖ReducedGroupoidCStar.toReducedCStar C (f m) -
        ReducedGroupoidCStar.toReducedCStar C (f n)‖ := fun m n ↦ by
    rw [ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)]
    intro x
    have hval : (restrictToUnitC0 (f m) - restrictToUnitC0 (f n)) x =
        conditionalExpectationFun (ReducedGroupoidCStar.toReducedCStar C (f m) -
          ReducedGroupoidCStar.toReducedCStar C (f n)) x := by
      change f m (unitArrow x) - f n (unitArrow x) = _
      rw [← map_sub, conditionalExpectationFun_toReducedCStar, SteinbergAlgebra.sub_apply]
    rw [hval]
    exact norm_conditionalExpectationFun_le _ x
  have hcauchy : CauchySeq (fun n ↦ restrictToUnitC0 (f n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have htri : ‖ReducedGroupoidCStar.toReducedCStar C (f m) -
        ReducedGroupoidCStar.toReducedCStar C (f n)‖ ≤
        ‖ReducedGroupoidCStar.toReducedCStar C (f m) - a‖ +
          ‖ReducedGroupoidCStar.toReducedCStar C (f n) - a‖ := by
      simpa only [sub_sub_sub_cancel_right] using
        norm_sub_le (ReducedGroupoidCStar.toReducedCStar C (f m) - a)
          (ReducedGroupoidCStar.toReducedCStar C (f n) - a)
    have hm' : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    linarith [hdiff m n, hf m, hf n]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨g, fun x ↦ eq_of_forall_dist_le fun ε hε ↦ ?_⟩
  rw [Metric.tendsto_atTop] at hg
  obtain ⟨N₁, hN₁⟩ := hg (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
  let N := max N₁ N₂
  have h1 : ‖g x - restrictToUnitC0 (f N) x‖ < ε / 2 := by
    have hlt := hN₁ N (le_max_left _ _)
    rw [dist_comm, dist_eq_norm] at hlt
    exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (g - restrictToUnitC0 (f N)) x).trans_lt hlt
  have h2 : ‖restrictToUnitC0 (f N) x - conditionalExpectationFun a x‖ < ε / 2 := by
    have hval : restrictToUnitC0 (f N) x - conditionalExpectationFun a x =
        conditionalExpectationFun (ReducedGroupoidCStar.toReducedCStar C (f N) - a) x := by
      change f N (unitArrow x) - conditionalExpectationFun a x = _
      rw [← conditionalExpectationFun_toReducedCStar]
      unfold conditionalExpectationFun; simp [map_sub]
    rw [hval]
    have hleN : 1 / ((N : ℝ) + 1) ≤ 1 / ((N₂ : ℝ) + 1) := by gcongr; exact le_max_right _ _
    exact (norm_conditionalExpectationFun_le _ x).trans_lt ((hf N).trans_le (hleN.trans hN₂.le))
  rw [dist_eq_norm]
  have htri : ‖g x - conditionalExpectationFun a x‖ ≤
      ‖g x - restrictToUnitC0 (f N) x‖ +
        ‖restrictToUnitC0 (f N) x - conditionalExpectationFun a x‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (g x - restrictToUnitC0 (f N) x)
      (restrictToUnitC0 (f N) x - conditionalExpectationFun a x)
  linarith

private noncomputable def conditionalExpectationC0 (a : ReducedGroupoidCStar C) : C₀(C, ℂ) where
  toFun := conditionalExpectationFun a
  continuous_toFun := by
    obtain ⟨g, hg⟩ := exists_c0_eq_conditionalExpectationFun a
    rw [show conditionalExpectationFun a = (g : C → ℂ) from funext fun x ↦ (hg x).symm]
    exact g.continuous
  zero_at_infty' := by
    obtain ⟨g, hg⟩ := exists_c0_eq_conditionalExpectationFun a
    rw [show conditionalExpectationFun a = (g : C → ℂ) from funext fun x ↦ (hg x).symm]
    exact g.zero_at_infty'

variable (C)

/-- Renault's canonical conditional expectation `E : C*_r(G) →L[ℂ] C_0(G^{(0)}, ℂ)`, given at
each unit `x : C` by the diagonal matrix coefficient `a ↦ ⟪δ_{1_x}, π_x(a) δ_{1_x}⟫`. -/
noncomputable def conditionalExpectation : ReducedGroupoidCStar C →L[ℂ] C₀(C, ℂ) :=
  LinearMap.mkContinuous
    { toFun := conditionalExpectationC0
      map_add' := fun a b ↦ by
        ext x
        change conditionalExpectationFun (a + b) x =
          conditionalExpectationFun a x + conditionalExpectationFun b x
        unfold conditionalExpectationFun; simp [map_add]
      map_smul' := fun c a ↦ by
        ext x
        change conditionalExpectationFun (c • a) x = c * conditionalExpectationFun a x
        unfold conditionalExpectationFun; simp [map_smul] }
    1
    (fun a ↦ by
      rw [one_mul, ZeroAtInftyContinuousMap.norm_le (norm_nonneg a)]
      exact norm_conditionalExpectationFun_le a)

variable {C}

theorem conditionalExpectation_apply (a : ReducedGroupoidCStar C) (x : C) :
    conditionalExpectation C a x =
      ⟪sourceBasis x (SourceFiber.unit x),
        ReducedGroupoidCStar.rep x a (sourceBasis x (SourceFiber.unit x))⟫_ℂ :=
  by rfl

@[simp]
theorem conditionalExpectation_toReducedCStar (f : SteinbergAlgebra ℂ C) (x : C) :
    conditionalExpectation C (ReducedGroupoidCStar.toReducedCStar C f) x = f (unitArrow x) :=
  conditionalExpectationFun_toReducedCStar f x

theorem norm_conditionalExpectation_le (a : ReducedGroupoidCStar C) :
    ‖conditionalExpectation C a‖ ≤ ‖a‖ := by
  rw [ZeroAtInftyContinuousMap.norm_le (norm_nonneg a)]
  exact norm_conditionalExpectationFun_le a

theorem opNorm_conditionalExpectation_le : ‖conditionalExpectation C‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma continuous_conditionalExpectation_eval (x : C) :
    Continuous (fun b : ReducedGroupoidCStar C ↦ conditionalExpectation C b x) :=
  continuous_const.inner
    ((ContinuousLinearMap.apply ℂ (SourceL2 C x)
      (sourceBasis x (SourceFiber.unit x))).continuous.comp
      (ReducedGroupoidCStar.continuous_rep x))

theorem conditionalExpectation_star (a : ReducedGroupoidCStar C) :
    conditionalExpectation C (star a) = star (conditionalExpectation C a) := by
  ext x
  change ⟪sourceBasis x (SourceFiber.unit x),
      ReducedGroupoidCStar.rep x (star a) (sourceBasis x (SourceFiber.unit x))⟫_ℂ =
    star ⟪sourceBasis x (SourceFiber.unit x),
      ReducedGroupoidCStar.rep x a (sourceBasis x (SourceFiber.unit x))⟫_ℂ
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simpa only [starRingEnd_apply] using
    (inner_conj_symm (ReducedGroupoidCStar.rep x a (sourceBasis x (SourceFiber.unit x)))
      (sourceBasis x (SourceFiber.unit x))).symm

/-- Left diagonal bimodularity of Renault's conditional expectation. -/
theorem conditionalExpectation_mul_diagonal_left {d : SteinbergAlgebra ℂ C}
    (hd : d ∈ SteinbergAlgebra.diagonalSubalgebra ℂ C) (a : ReducedGroupoidCStar C) (x : C) :
    conditionalExpectation C (ReducedGroupoidCStar.toReducedCStar C d * a) x =
      d (unitArrow x) * conditionalExpectation C a x :=
  ReducedGroupoidCStar.eq_on_of_toReducedCStar
    (F := fun b ↦ conditionalExpectation C (ReducedGroupoidCStar.toReducedCStar C d * b) x)
    (G := fun b ↦ d (unitArrow x) * conditionalExpectation C b x)
    ((continuous_conditionalExpectation_eval x).comp (continuous_const.mul continuous_id))
    (continuous_const.mul (continuous_conditionalExpectation_eval x))
    (fun f ↦ by
      rw [← map_mul, conditionalExpectation_toReducedCStar, conditionalExpectation_toReducedCStar,
        SteinbergAlgebra.mul_apply_of_mem_diagonal_left hd f (unitArrow x), unitArrow_right]) a

/-- Right diagonal bimodularity of Renault's conditional expectation. -/
theorem conditionalExpectation_mul_diagonal_right (a : ReducedGroupoidCStar C)
    {d : SteinbergAlgebra ℂ C} (hd : d ∈ SteinbergAlgebra.diagonalSubalgebra ℂ C) (x : C) :
    conditionalExpectation C (a * ReducedGroupoidCStar.toReducedCStar C d) x =
      conditionalExpectation C a x * d (unitArrow x) :=
  ReducedGroupoidCStar.eq_on_of_toReducedCStar
    (F := fun b ↦ conditionalExpectation C (b * ReducedGroupoidCStar.toReducedCStar C d) x)
    (G := fun b ↦ conditionalExpectation C b x * d (unitArrow x))
    ((continuous_conditionalExpectation_eval x).comp (continuous_id.mul continuous_const))
    ((continuous_conditionalExpectation_eval x).mul continuous_const)
    (fun f ↦ by
      rw [← map_mul, conditionalExpectation_toReducedCStar, conditionalExpectation_toReducedCStar,
        SteinbergAlgebra.mul_apply_of_mem_diagonal_right f hd (unitArrow x), unitArrow_left]) a

/-- Renault's faithfulness theorem: `E(a* a) = 0` implies `a = 0` in `C*_r(G)`. -/
theorem conditionalExpectation_faithful {a : ReducedGroupoidCStar C}
    (ha : conditionalExpectation C (star a * a) = 0) : a = 0 := by
  refine ReducedGroupoidCStar.ext fun x ↦ ?_
  rw [map_zero]
  refine clm_eq_zero_of_apply_sourceBasis (C := C) fun γ ↦ ?_
  have hnorm_sq : ‖ReducedGroupoidCStar.rep x a (sourceBasis x γ)‖ ^ 2 = 0 := by
    have heq_src : ∀ (y : C) (h : y = x) (η : SourceFiber C y),
        ‖ReducedGroupoidCStar.rep y a (sourceBasis y η)‖ =
          ‖ReducedGroupoidCStar.rep x a (sourceBasis x ⟨η.1, η.2.trans h⟩)‖ := by
      rintro y rfl η; rfl
    rw [← heq_src γ.1.left γ.2 ⟨γ.1, rfl⟩, ← rightTranslateUnitary_unit γ]
    have hinter := congrArg (fun T : SourceL2 C γ.1.right →L[ℂ] SourceL2 C γ.1.left ↦
        T (sourceBasis γ.1.right (SourceFiber.unit γ.1.right)))
      (rep_comp_rightTranslateUnitary a γ.1)
    change ‖(ReducedGroupoidCStar.rep γ.1.left a ∘L
        (rightTranslateUnitary γ.1 : SourceL2 C γ.1.right →L[ℂ] SourceL2 C γ.1.left))
        (sourceBasis γ.1.right (SourceFiber.unit γ.1.right))‖ ^ 2 = 0
    rw [hinter]
    change ‖rightTranslateUnitary γ.1 (ReducedGroupoidCStar.rep γ.1.right a
        (sourceBasis γ.1.right (SourceFiber.unit γ.1.right)))‖ ^ 2 = 0
    rw [(rightTranslateUnitary γ.1).norm_map]
    have hinner :
        (‖ReducedGroupoidCStar.rep γ.1.right a
            (sourceBasis γ.1.right (SourceFiber.unit γ.1.right))‖ ^ 2 : ℂ) =
          conditionalExpectation C (star a * a) γ.1.right := by
      rw [conditionalExpectation_apply, map_mul, map_star, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      norm_cast
    have hzero : conditionalExpectation C (star a * a) γ.1.right = 0 := by rw [ha]; rfl
    rw [hzero] at hinner
    exact_mod_cast hinner
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

theorem conditionalExpectation_star_mul_self_eq_zero_iff (a : ReducedGroupoidCStar C) :
    conditionalExpectation C (star a * a) = 0 ↔ a = 0 :=
  ⟨conditionalExpectation_faithful, fun h ↦ by simp [h]⟩

/-- For positive `a ∈ C*_r(G)`, `E(a)` takes nonnegative real values at every unit `x : C`. -/
theorem conditionalExpectation_nonneg_apply {a : ReducedGroupoidCStar C} (ha : 0 ≤ a) (x : C) :
    0 ≤ conditionalExpectation C a x := by
  have hsqrt : star (CFC.sqrt a) * CFC.sqrt a = a := by
    rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self a ha]
  rw [← hsqrt, conditionalExpectation_apply, map_mul, map_star, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp [Complex.le_def, ← Complex.ofReal_pow]

theorem conditionalExpectation_eq_zero_iff_of_nonneg {a : ReducedGroupoidCStar C} (ha : 0 ≤ a) :
    conditionalExpectation C a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hsqrt : star (CFC.sqrt a) * CFC.sqrt a = a := by
      rw [(CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self a ha]
    rw [← hsqrt] at h ⊢
    simp [conditionalExpectation_faithful h]
  · rintro rfl; simp

variable (C)

/-- Complete positivity of Renault's conditional expectation: for every `k : ℕ`, applying
`conditionalExpectation C` entrywise preserves positivity in `CStarMatrix (Fin k) (Fin k)`. -/
theorem conditionalExpectation_map_cstarMatrix_nonneg
    [PartialOrder C₀(C, ℂ)] [StarOrderedRing C₀(C, ℂ)] (k : ℕ)
    (M : CStarMatrix (Fin k) (Fin k) (ReducedGroupoidCStar C)) (hM : 0 ≤ M) :
    0 ≤ M.map (conditionalExpectation C) := by
  rw [StarOrderedRing.nonneg_iff] at hM
  induction hM using AddSubmonoid.closure_induction with
  | zero =>
    have h0 : (0 : CStarMatrix (Fin k) (Fin k) (ReducedGroupoidCStar C)).map
        (conditionalExpectation C) = 0 := by
      ext i j; simp
    rw [h0]
  | add M₁ M₂ _ _ ih₁ ih₂ =>
    have hadd : (M₁ + M₂).map (conditionalExpectation C) =
        M₁.map (conditionalExpectation C) + M₂.map (conditionalExpectation C) := by
      ext i j; simp
    rw [hadd]
    exact add_nonneg ih₁ ih₂
  | mem M hM =>
    rcases hM with ⟨B, rfl⟩
    set N : CStarMatrix (Fin k) (Fin k) C₀(C, ℂ) :=
      (star B * B).map (conditionalExpectation C)
    have hpos_x : ∀ x : C,
        (Matrix.of fun i j : Fin k ↦ (CStarMatrix.ofMatrix.symm N i j) x).PosSemidef := by
      intro x
      let v : Fin k → Fin k → SourceL2 C x := fun l i ↦
        ReducedGroupoidCStar.rep x (CStarMatrix.ofMatrix.symm B l i)
          (sourceBasis x (SourceFiber.unit x))
      have hmat_eq : (Matrix.of fun i j : Fin k ↦ (CStarMatrix.ofMatrix.symm N i j) x) =
          ∑ l : Fin k, Matrix.of fun i j ↦ ⟪v l i, v l j⟫_ℂ := by
        ext i j
        have hMij : CStarMatrix.ofMatrix.symm (star B * B) i j =
            ∑ l : Fin k, star (CStarMatrix.ofMatrix.symm B l i) *
              CStarMatrix.ofMatrix.symm B l j := rfl
        change conditionalExpectation C (CStarMatrix.ofMatrix.symm (star B * B) i j) x =
          (∑ l : Fin k, Matrix.of fun i j ↦ ⟪v l i, v l j⟫_ℂ) i j
        rw [hMij, map_sum, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Matrix.of_apply, conditionalExpectation_apply, map_mul, map_star,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, v]
      rw [hmat_eq]
      refine Matrix.posSemidef_sum Finset.univ fun l _ ↦
        Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
      · ext i j; simp [Matrix.conjTranspose_apply]
      · have hinner :
            star w ⬝ᵥ (Matrix.of fun i j : Fin k ↦ ⟪v l i, v l j⟫_ℂ).mulVec w =
              ⟪∑ i : Fin k, w i • v l i, ∑ j : Fin k, w j • v l j⟫_ℂ := by
          rw [sum_inner]
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.of_apply, inner_smul_left, inner_smul_right, starRingEnd_apply]
          ring
        rw [hinner, inner_self_eq_norm_sq_to_K]
        simp [Complex.le_def, ← Complex.ofReal_pow]
    have hex_sqrt : ∀ x : C, ∃ X : Matrix (Fin k) (Fin k) ℂ,
        X.conjTranspose * X =
          Matrix.of fun i j : Fin k ↦ (CStarMatrix.ofMatrix.symm N i j) x := by
      intro x
      obtain ⟨X, hX, -, hXsq⟩ :=
        CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
          (hpos_x x).isHermitian (QuasispectrumRestricts.nnreal_of_nonneg (hpos_x x).nonneg)
      exact ⟨X, by rwa [← Matrix.star_eq_conjTranspose, hX.star_eq]⟩
    choose X hX using hex_sqrt
    have hX_bdd : ∀ l j : Fin k, BddAbove (Set.range fun x : C ↦ ‖X x l j‖) := by
      intro l j
      refine ⟨√‖CStarMatrix.ofMatrix.symm N j j‖, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hdiag : ((X x).conjTranspose * X x) j j = (CStarMatrix.ofMatrix.symm N j j) x := by
        simpa only [Matrix.of_apply] using congrFun (congrFun (hX x) j) j
      have hsq : ‖X x l j‖ ^ 2 ≤ ‖CStarMatrix.ofMatrix.symm N j j‖ := by
        have hsum : ∑ r : Fin k, ‖X x r j‖ ^ 2 = ((CStarMatrix.ofMatrix.symm N j j) x).re := by
          rw [← hdiag, Matrix.mul_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp [Matrix.conjTranspose_apply, Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
        have hle1 : ‖X x l j‖ ^ 2 ≤ ∑ r : Fin k, ‖X x r j‖ ^ 2 :=
          Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖X x r j‖) (Finset.mem_univ l)
        have hle2 : ((CStarMatrix.ofMatrix.symm N j j) x).re ≤
            ‖(CStarMatrix.ofMatrix.symm N j j) x‖ := Complex.re_le_norm _
        have hle3 : ‖(CStarMatrix.ofMatrix.symm N j j) x‖ ≤ ‖CStarMatrix.ofMatrix.symm N j j‖ :=
          ZeroAtInftyContinuousMap.norm_coe_le_norm _ x
        linarith
      nlinarith [norm_nonneg (X x l j), Real.sqrt_nonneg ‖CStarMatrix.ofMatrix.symm N j j‖,
        Real.sq_sqrt (norm_nonneg (CStarMatrix.ofMatrix.symm N j j))]
    let _ : PartialOrder (lp (fun _ : C ↦ ℂ) ∞) := CStarAlgebra.spectralOrder _
    have _ : StarOrderedRing (lp (fun _ : C ↦ ℂ) ∞) := CStarAlgebra.spectralOrderedRing _
    let R : CStarMatrix (Fin k) (Fin k) (lp (fun _ : C ↦ ℂ) ∞) :=
      CStarMatrix.ofMatrix (Matrix.of fun l j ↦ ⟨fun x ↦ X x l j, memℓp_infty (hX_bdd l j)⟩)
    let Φ : CStarMatrix (Fin k) (Fin k) C₀(C, ℂ) →⋆ₙₐ[ℂ]
        CStarMatrix (Fin k) (Fin k) (lp (fun _ : C ↦ ℂ) ∞) :=
      CStarMatrix.mapₙₐ (c0ToLinfty (C := C))
    have hΦ_inj : Function.Injective Φ := by
      intro A₁ A₂ hA
      exact CStarMatrix.ofMatrix.symm.injective <| Matrix.ext fun i j ↦
        c0ToLinfty_injective (congrArg (fun M ↦ CStarMatrix.ofMatrix.symm M i j) hA)
    have hΦN : Φ N = star R * R := by
      have hlp_sum : ∀ (s : Finset (Fin k)) (g : Fin k → lp (fun _ : C ↦ ℂ) ∞) (x : C),
          ((∑ l ∈ s, g l : lp (fun _ : C ↦ ℂ) ∞) : C → ℂ) x = ∑ l ∈ s, g l x := fun s g x ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]
      refine CStarMatrix.ofMatrix.symm.injective <| Matrix.ext fun i j ↦ lp.ext <| funext fun x ↦ ?_
      have hRij : CStarMatrix.ofMatrix.symm (star R * R) i j =
          ∑ l : Fin k, star (CStarMatrix.ofMatrix.symm R l i) *
            CStarMatrix.ofMatrix.symm R l j := rfl
      change (CStarMatrix.ofMatrix.symm N i j) x = (CStarMatrix.ofMatrix.symm (star R * R) i j) x
      rw [hRij, hlp_sum]
      have hterm : ∑ l : Fin k,
            ((star (CStarMatrix.ofMatrix.symm R l i) * CStarMatrix.ofMatrix.symm R l j :
              lp (fun _ : C ↦ ℂ) ∞) : C → ℂ) x =
          ∑ l : Fin k, star (X x l i) * X x l j :=
        Finset.sum_congr rfl fun l _ ↦ rfl
      rw [hterm]
      simpa only [Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using
        (congrFun (congrFun (hX x) i) j).symm
    have hnonneg : 0 ≤ Φ N := by
      rw [hΦN]
      exact star_mul_self_nonneg R
    rw [← map_zero Φ] at hnonneg
    exact (NonUnitalStarAlgHom.map_le_map_iff Φ hΦ_inj).mp hnonneg

/-- Renault's conditional expectation bundled as a `Mathlib` `CompletelyPositiveMap` whenever
`C₀(C, ℂ)` is equipped with its `C*`-order. -/
noncomputable def conditionalExpectationCP [PartialOrder C₀(C, ℂ)] [StarOrderedRing C₀(C, ℂ)] :
    ReducedGroupoidCStar C →CP C₀(C, ℂ) where
  toLinearMap := (conditionalExpectation C).toLinearMap
  map_cstarMatrix_nonneg' k M hM := conditionalExpectation_map_cstarMatrix_nonneg C k M hM

@[simp]
theorem conditionalExpectationCP_apply [PartialOrder C₀(C, ℂ)] [StarOrderedRing C₀(C, ℂ)]
    (a : ReducedGroupoidCStar C) :
    conditionalExpectationCP C a = conditionalExpectation C a := by rfl

variable {C}

end ConditionalExpectation

/-! ### Non-vacuity witnesses -/

section Witnesses

theorem ReducedGroupoidCStar.nontrivial_of_nonempty {C : Type u} [Category.{v} C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] [IsAmpleGroupoid C]
    [T2Space (Quiver.Total C)] [Nonempty C] :
    Nontrivial (ReducedGroupoidCStar C) := by
  have : Nontrivial (SteinbergAlgebra ℂ C) := SteinbergAlgebra.nontrivial_of_nonempty
  obtain ⟨f, g, hfg⟩ := exists_pair_ne (SteinbergAlgebra ℂ C)
  exact ⟨⟨ReducedGroupoidCStar.toReducedCStar C f, ReducedGroupoidCStar.toReducedCStar C g,
    fun heq ↦ hfg (ReducedGroupoidCStar.toReducedCStar_injective heq)⟩⟩

/-- Concrete non-vacuity witness: the discrete group `ℤ/2ℤ` viewed as a one-object Hausdorff ample
groupoid has a nontrivial unital reduced groupoid `C*`-algebra equipped with Renault's faithful
conditional expectation. -/
theorem exists_nontrivial_reducedGroupoidCStar_faithful :
    ∃ (C : Type) (instCat : Category.{0} C) (instGrp : IsGroupoid C)
      (instTopC : TopologicalSpace C) (instTopT : TopologicalSpace (Quiver.Total C))
      (_ : @IsAmpleGroupoid C instCat instGrp instTopC instTopT)
      (_ : @T2Space (Quiver.Total C) instTopT),
      let _ := instCat; let _ := instGrp; let _ := instTopC; let _ := instTopT
      Nontrivial (ReducedGroupoidCStar C) ∧
      IsUnital (ReducedGroupoidCStar C) ∧
      ∃ a : ReducedGroupoidCStar C, a ≠ 0 ∧ conditionalExpectation C (star a * a) ≠ 0 := by
  let G := Multiplicative (ZMod 2)
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : T2Space (Quiver.Total (SingleObj G)) := SteinbergAlgebra.t2Space_total_singleObj G
  have : CompactSpace (SingleObj G) := Finite.compactSpace
  have hnt : Nontrivial (ReducedGroupoidCStar (SingleObj G)) :=
    ReducedGroupoidCStar.nontrivial_of_nonempty
  obtain ⟨a, ha_ne⟩ := exists_ne (0 : ReducedGroupoidCStar (SingleObj G))
  refine ⟨SingleObj G, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hnt, ReducedGroupoidCStar.isUnital_of_compact, a, ha_ne,
    fun h0 ↦ ha_ne (conditionalExpectation_faithful h0)⟩

end Witnesses

end AmpleGroupoid
