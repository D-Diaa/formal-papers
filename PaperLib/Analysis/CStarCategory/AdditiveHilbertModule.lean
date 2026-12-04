module

public import PaperLib.Analysis.CStarCategory.Adjointable
public import PaperLib.Analysis.CStarCategory.FunctorCategory
public import PaperLib.Analysis.CStarCategory.MatrixAlgebra

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Additive-Hull Extension and Unitary Equivalence for Right Hilbert Modules

This module develops Gram-matrix positivity for right Hilbert modules over a (possibly non-unital)
complex $C^*$-category `A`, extends right Hilbert modules from `A` to the intrinsic additive hull
`A.additiveHull`, restricts right Hilbert modules from `A.additiveHull` to `A`, and constructs the
unitary equivalence `A.hilbCategory ≃ᵤ A.additiveHull.hilbCategory`.

## Main declarations

* `CStarCategory.endMatrixToOp`, `CStarCategory.endMatrixToOp_injective`,
  `CStarCategory.norm_endMatrixToOp`, `CStarCategory.LargeRightHilbertModule.gramMatrix`,
  `CStarCategory.LargeRightHilbertModule.gramMatrix_nonneg`,
  `CStarCategory.RightHilbertModule.gramMatrix`,
  `CStarCategory.RightHilbertModule.gramMatrix_nonneg`
* `CStarCategory.LargeRightHilbertModule.AdditiveHullSpace`,
  `CStarCategory.LargeRightHilbertModule.extendAdditiveHull`,
  `CStarCategory.RightHilbertModule.extendAdditiveHull`
* `CStarCategory.LargeRightHilbertModule.restrictAdditiveHull`,
  `CStarCategory.RightHilbertModule.restrictAdditiveHull`
* `CStarCategory.extendAdditiveHullHilbFunctor`,
  `CStarCategory.restrictAdditiveHullHilbFunctor`,
  `CStarCategory.hilbAdditiveHullEquiv`
* `CStarCategory.gramMatrix_nonneg_complex_witness`,
  `CStarCategory.not_nonneg_endMatrix_complex_witness`
-/

@[expose] public section

namespace CStarCategory

open Filter Topology
open LargeRightHilbertModule (DirectSumSpace)

universe u v

/-! ### Representation of finite matrix algebras and Gram-matrix positivity -/

section GramMatrix
/-- Spectral partial order on `A.endMatrixAlgebra xs`. -/
noncomputable instance instPartialOrderEndMatrix (A : CStarCategory.{u, v}) (xs : List A.Obj) :
    PartialOrder (A.endMatrixAlgebra xs) := CStarAlgebra.spectralOrder (A.endMatrixAlgebra xs)
/-- Star-ordered ring structure on `A.endMatrixAlgebra xs`. -/
noncomputable instance instStarOrderedRingEndMatrix (A : CStarCategory.{u, v}) (xs : List A.Obj) :
    StarOrderedRing (A.endMatrixAlgebra xs) := CStarAlgebra.spectralOrderedRing _
/-- Finite direct sum of representable modules along `xs`. -/
noncomputable abbrev repDS (A : CStarCategory.{u, v}) (xs : List A.Obj) : RightHilbertModule A :=
  RightHilbertModule.directSum fun i : Fin xs.length ↦ A.repModule (xs.get i)
/-- Coordinate family of large representable modules along `xs`. -/
noncomputable abbrev repFam (A : CStarCategory.{u, v}) (xs : List A.Obj) :
    Fin xs.length → LargeRightHilbertModule.{u, v} A :=
  fun i ↦ (A.repModule (xs.get i)).toLargeRightHilbertModule
lemma directSum_rep_norm_le {A : CStarCategory.{u, v}} (xs : List A.Obj) (y : A.Obj)
    (v u : (repDS A xs).carrier y) (N : A.endMatrixAlgebra xs)
    (hv : ∀ i : Fin xs.length, (v : DirectSumSpace (repFam A xs) y).toFun i =
        ∑ j : Fin xs.length, A.comp (N.entry i j)
          ((u : DirectSumSpace (repFam A xs) y).toFun j)) :
    ‖v‖ ≤ (∑ i : Fin xs.length, ∑ j : Fin xs.length, ‖N.entry i j‖) * ‖u‖ := by
  have hc : ∀ i, ‖(v : DirectSumSpace (repFam A xs) y).toFun i‖ ≤
      (∑ j, ‖N.entry i j‖) * ‖u‖ := fun i ↦ by
    rw [hv i, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (A.norm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (DirectSumSpace.norm_coord_le (repFam A xs) y u j)
        (norm_nonneg _)))
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)), (repDS A xs).norm_sq_eq v,
    Finset.sum_mul]
  change ‖∑ i, (repFam A xs i).inner ((v : DirectSumSpace (repFam A xs) y).toFun i) _‖ ≤ _
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦ ?_).trans
    (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
  rw [(repFam A xs i).norm_inner_self]; exact pow_le_pow_left₀ (norm_nonneg _) (hc i) 2
/-- Action of `M : A.endMatrixAlgebra xs` on `directSum (repModule ∘ xs.get)`. -/
noncomputable def endMatrixActionCLM (A : CStarCategory.{u, v}) (xs : List A.Obj)
    (M : A.endMatrixAlgebra xs) (y : A.Obj) :
    (repDS A xs).carrier y →L[ℂ] (repDS A xs).carrier y :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (⟨fun i ↦ ∑ j, A.comp (M.entry i j)
        ((u : DirectSumSpace (repFam A xs) y).toFun j)⟩ : DirectSumSpace (repFam A xs) y)
      map_add' := fun u v ↦ DirectSumSpace.ext fun i ↦ by
        let u' : DirectSumSpace (repFam A xs) y := u; let v' : DirectSumSpace (repFam A xs) y := v
        change ∑ j, A.comp (M.entry i j) (u'.toFun j + v'.toFun j) = _
        exact (Finset.sum_congr rfl fun _ _ ↦ A.comp_add _ _ _).trans Finset.sum_add_distrib
      map_smul' := fun c u ↦ DirectSumSpace.ext fun i ↦ by
        let u' : DirectSumSpace (repFam A xs) y := u
        change ∑ j, A.comp (M.entry i j) (c • u'.toFun j) = _
        exact (Finset.sum_congr rfl fun _ _ ↦ A.comp_smul _ _ _).trans Finset.smul_sum.symm }
    (∑ i, ∑ j, ‖M.entry i j‖) (fun u ↦ directSum_rep_norm_le xs y _ u M fun _ ↦ rfl)
/-- Canonical representation of `A.endMatrixAlgebra xs` on `directSum (repModule ∘ xs.get)`. -/
noncomputable def endMatrixToOp (A : CStarCategory.{u, v}) (xs : List A.Obj) :
    A.endMatrixAlgebra xs →⋆ₙₐ[ℂ] (A.hilbCategory).Hom (repDS A xs) (repDS A xs) where
  toFun M := AdjointableOp.ofAdjoint (endMatrixActionCLM A xs M) (endMatrixActionCLM A xs (star M))
    (fun {x y} u v ↦ by
      let uF : ∀ j, A.Hom y (xs.get j) := fun j ↦ (u : DirectSumSpace (repFam A xs) y).toFun j
      let vF : ∀ i, A.Hom x (xs.get i) := fun i ↦ (v : DirectSumSpace (repFam A xs) x).toFun i
      change ∑ i, A.comp (A.starHom (∑ j, A.comp (M.entry i j) (uF j))) (vF i) =
        ∑ j, A.comp (A.starHom (uF j)) (∑ i, A.comp ((star M).entry j i) (vF i))
      simp_rw [CStarCategory.starHom_sum, sum_comp, comp_sum, A.starHom_comp, A.comp_assoc,
        endMatrixAlgebra_star_def, AdditiveHullHom.starHom_entry]; exact Finset.sum_comm)
    ⟨∑ i, ∑ j, ‖M.entry i j‖, fun y ↦ ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (fun u ↦ directSum_rep_norm_le xs y _ u M fun _ ↦ rfl)⟩
  map_zero' := AdjointableOp.ext fun y u ↦ DirectSumSpace.ext fun i ↦ by
    rw [AdjointableOp.zero_app, zero_apply, AdjointableOp.ofAdjoint_app]
    change ∑ j, A.comp (0 : A.Hom (xs.get j) (xs.get i))
      ((u : DirectSumSpace (repFam A xs) y).toFun j) = 0
    exact Finset.sum_eq_zero fun _ _ ↦ A.zero_comp _
  map_add' M N := AdjointableOp.ext fun y u ↦ DirectSumSpace.ext fun i ↦ by
    rw [AdjointableOp.add_app, add_apply, AdjointableOp.ofAdjoint_app,
      AdjointableOp.ofAdjoint_app, AdjointableOp.ofAdjoint_app]
    change ∑ j, A.comp (M.entry i j + N.entry i j) _ = _
    exact (Finset.sum_congr rfl fun _ _ ↦ A.add_comp _ _ _).trans Finset.sum_add_distrib
  map_smul' c M := AdjointableOp.ext fun y u ↦ DirectSumSpace.ext fun i ↦ by
    let uF : ∀ j, A.Hom y (xs.get j) := fun j ↦ (u : DirectSumSpace (repFam A xs) y).toFun j
    rw [AdjointableOp.smul_app, _root_.smul_apply, AdjointableOp.ofAdjoint_app,
      AdjointableOp.ofAdjoint_app]
    change ∑ j, A.comp (c • M.entry i j) (uF j) = c • ∑ j, A.comp (M.entry i j) (uF j)
    exact (Finset.sum_congr rfl fun _ _ ↦ A.smul_comp _ _ _).trans Finset.smul_sum.symm
  map_mul' M N := AdjointableOp.ext fun y u ↦ DirectSumSpace.ext fun k ↦ by
    let uF : ∀ i, A.Hom y (xs.get i) := fun i ↦ (u : DirectSumSpace (repFam A xs) y).toFun i
    change ((AdjointableOp.ofAdjoint (endMatrixActionCLM A xs (M * N))
          (endMatrixActionCLM A xs (star (M * N))) _ _).app y u :
        DirectSumSpace (repFam A xs) y).toFun k =
      ((AdjointableOp.comp (AdjointableOp.ofAdjoint (endMatrixActionCLM A xs M)
          (endMatrixActionCLM A xs (star M)) _ _)
        (AdjointableOp.ofAdjoint (endMatrixActionCLM A xs N)
          (endMatrixActionCLM A xs (star N)) _ _)).app y u :
        DirectSumSpace (repFam A xs) y).toFun k
    rw [AdjointableOp.comp_app, AdjointableOp.ofAdjoint_app, AdjointableOp.ofAdjoint_app,
      AdjointableOp.ofAdjoint_app]
    change ∑ i, A.comp ((M * N).entry k i) (uF i) =
      ∑ j, A.comp (M.entry k j) (∑ i, A.comp (N.entry j i) (uF i))
    simp_rw [endMatrixAlgebra_mul_def, AdditiveHullHom.comp_entry, sum_comp, comp_sum,
      A.comp_assoc]; exact Finset.sum_comm
  map_star' M := AdjointableOp.ext fun y u ↦ by
    change (AdjointableOp.ofAdjoint (endMatrixActionCLM A xs (star M))
        (endMatrixActionCLM A xs (star (star M))) _ _).app y u =
      (AdjointableOp.symm (AdjointableOp.ofAdjoint (endMatrixActionCLM A xs M)
        (endMatrixActionCLM A xs (star M)) _ _)).app y u
    rw [AdjointableOp.symm_app]
    exact (congrArg (· u) (AdjointableOp.ofAdjoint_app
      (app := endMatrixActionCLM A xs (star M)) y)).trans
      (congrArg (· u) (AdjointableOp.ofAdjoint_adj
        (app := endMatrixActionCLM A xs M) y)).symm
@[simp, grind =] lemma endMatrixToOp_app_toFun (A : CStarCategory.{u, v}) (xs : List A.Obj)
    (M : A.endMatrixAlgebra xs) (y : A.Obj) (u : (repDS A xs).carrier y) (i : Fin xs.length) :
    ((endMatrixToOp A xs M).app y u : DirectSumSpace (repFam A xs) y).toFun i =
      ∑ j : Fin xs.length, A.comp (M.entry i j) ((u : DirectSumSpace (repFam A xs) y).toFun j) :=
  congrArg (fun f : (repDS A xs).carrier y →L[ℂ] (repDS A xs).carrier y ↦
    (f u : DirectSumSpace (repFam A xs) y).toFun i)
    (AdjointableOp.ofAdjoint_app (app := endMatrixActionCLM A xs M) y)
@[simp, grind =] lemma endMatrixToOp_adj_toFun (A : CStarCategory.{u, v}) (xs : List A.Obj)
    (M : A.endMatrixAlgebra xs) (y : A.Obj) (u : (repDS A xs).carrier y) (i : Fin xs.length) :
    ((endMatrixToOp A xs M).adj y u : DirectSumSpace (repFam A xs) y).toFun i =
      ∑ j : Fin xs.length,
        A.comp ((star M).entry i j) ((u : DirectSumSpace (repFam A xs) y).toFun j) :=
  congrArg (fun f : (repDS A xs).carrier y →L[ℂ] (repDS A xs).carrier y ↦
    (f u : DirectSumSpace (repFam A xs) y).toFun i)
    (AdjointableOp.ofAdjoint_adj (app := endMatrixActionCLM A xs M) y)
/-- Injectivity of the representation `endMatrixToOp A xs`. -/
theorem endMatrixToOp_injective (A : CStarCategory.{u, v}) (xs : List A.Obj) :
    Function.Injective (endMatrixToOp A xs) := by
  classical
  rw [injective_iff_map_eq_zero]; intro M hM; ext i j
  let s : (repFam A xs j).carrier (xs.get i) := A.starHom (M.entry i j)
  let u : (repDS A xs).carrier (xs.get i) := DirectSumSpace.single (repFam A xs) (xs.get i) j s
  have hi := congrArg (fun T : (A.hilbCategory).Hom _ _ ↦
    ((T.app (xs.get i) u : DirectSumSpace (repFam A xs) (xs.get i))).toFun i) hM
  rw [endMatrixToOp_app_toFun, AdjointableOp.zero_app, zero_apply] at hi
  change ∑ k, A.comp (M.entry i k)
    ((DirectSumSpace.single (repFam A xs) (xs.get i) j s).toFun k) = _ at hi
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ hkj ↦ by
    rw [DirectSumSpace.single_apply_ne (repFam A xs) (xs.get i) hkj s]; exact A.comp_zero _,
    DirectSumSpace.single_apply_same (repFam A xs) (xs.get i) j s] at hi
  exact A.comp_star_self_eq_zero_iff.mp hi
/-- `endMatrixToOp A xs` is isometric on `A.endMatrixAlgebra xs`. -/
@[simp, grind =] theorem norm_endMatrixToOp (A : CStarCategory.{u, v}) (xs : List A.Obj)
    (M : A.endMatrixAlgebra xs) : ‖endMatrixToOp A xs M‖ = ‖M‖ :=
  NonUnitalStarAlgHom.norm_map (endMatrixToOp A xs) (endMatrixToOp_injective A xs) M

namespace LargeRightHilbertModule
variable {A : CStarCategory.{u, v}} (E : LargeRightHilbertModule.{u, v} A)
/-- Gram matrix `E.gramMatrix xs e : A.endMatrixAlgebra xs` (`\label{lem:csc-gram-matrix-pos}`,
`\label{matrixpos}`). -/
def gramMatrix (xs : List A.Obj) (e : ∀ i : Fin xs.length, E.carrier (xs.get i)) :
    A.endMatrixAlgebra xs := ⟨fun i j ↦ E.inner (e i) (e j)⟩
lemma gramMatrix_def (xs : List A.Obj) (e : ∀ i : Fin xs.length, E.carrier (xs.get i)) :
    E.gramMatrix xs e = ⟨fun i j ↦ E.inner (e i) (e j)⟩ := rfl
@[simp, grind =] lemma gramMatrix_entry (xs : List A.Obj)
    (e : ∀ i : Fin xs.length, E.carrier (xs.get i)) (i j : Fin xs.length) :
    (E.gramMatrix xs e).entry i j = E.inner (e i) (e j) := rfl
lemma inner_endMatrixToOp_gramMatrix (xs : List A.Obj)
    (e : ∀ i : Fin xs.length, E.carrier (xs.get i)) (y : A.Obj) (f : (repDS A xs).carrier y) :
    (repDS A xs).inner f ((endMatrixToOp A xs (E.gramMatrix xs e)).app y f) =
      E.inner (∑ i, E.act (e i) ((f : DirectSumSpace (repFam A xs) y).toFun i))
        (∑ j, E.act (e j) ((f : DirectSumSpace (repFam A xs) y).toFun j)) := by
  let fF : ∀ i, A.Hom y (xs.get i) := fun i ↦ (f : DirectSumSpace (repFam A xs) y).toFun i
  change ∑ i, A.comp (A.starHom (fF i))
      (((endMatrixToOp A xs (E.gramMatrix xs e)).app y f : DirectSumSpace _ y).toFun i) =
    E.inner (∑ i, E.act (e i) (fF i)) (∑ j, E.act (e j) (fF j))
  simp_rw [endMatrixToOp_app_toFun, gramMatrix_entry, E.inner_sum_left, E.inner_sum_right, comp_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    change A.comp (A.starHom (fF i)) (A.comp (E.inner (e i) (e j)) (fF j)) =
      E.inner (E.act (e i) (fF i)) (E.act (e j) (fF j))
    rw [E.inner_act_left, E.inner_act_right]
/-- Positivity of Gram matrices (`\label{lem:csc-gram-matrix-pos}`, `\label{matrixpos}`). -/
theorem gramMatrix_nonneg (xs : List A.Obj) (e : ∀ i : Fin xs.length, E.carrier (xs.get i)) :
    0 ≤ E.gramMatrix xs e := by
  rw [← NonUnitalStarAlgHom.map_le_map_iff (endMatrixToOp A xs) (endMatrixToOp_injective A xs),
    map_zero, AdjointableOp.nonneg_iff_inner_nonneg]
  intro y f; rw [inner_endMatrixToOp_gramMatrix]; exact E.inner_self_nonneg _
end LargeRightHilbertModule

namespace RightHilbertModule
variable {A : CStarCategory.{u, v}} (E : RightHilbertModule A)
/-- Gram matrix `E.gramMatrix xs e : A.endMatrixAlgebra xs` (`\label{lem:csc-gram-matrix-pos}`,
`\label{matrixpos}`). -/
def gramMatrix (xs : List A.Obj) (e : ∀ i : Fin xs.length, E.carrier (xs.get i)) :
    A.endMatrixAlgebra xs := E.toLargeRightHilbertModule.gramMatrix xs e
lemma gramMatrix_def (xs : List A.Obj) (e : ∀ i : Fin xs.length, E.carrier (xs.get i)) :
    E.gramMatrix xs e = E.toLargeRightHilbertModule.gramMatrix xs e := rfl
@[simp, grind =] lemma gramMatrix_entry (xs : List A.Obj)
    (e : ∀ i : Fin xs.length, E.carrier (xs.get i)) (i j : Fin xs.length) :
    (E.gramMatrix xs e).entry i j = E.inner (e i) (e j) := rfl
/-- Positivity of Gram matrices (`\label{lem:csc-gram-matrix-pos}`, `\label{matrixpos}`). -/
theorem gramMatrix_nonneg (xs : List A.Obj) (e : ∀ i : Fin xs.length, E.carrier (xs.get i)) :
    0 ≤ E.gramMatrix xs e := E.toLargeRightHilbertModule.gramMatrix_nonneg xs e
end RightHilbertModule
end GramMatrix

/-! ### Extending right Hilbert modules from `A` to `A.additiveHull` -/
lemma fin1_univ : (Finset.univ : Finset (Fin 1)) = {0} := by ext p; simp [Fin.eq_zero p]

section ExtendAdditiveHull
lemma additiveHull_nonneg_of_endMatrix {A : CStarCategory.{u, v}} {xs : List A.Obj}
    {M : A.endMatrixAlgebra xs} (hM : 0 ≤ M) :
    let xs' : A.additiveHull.Obj := xs; let M' : A.additiveHull.Hom xs' xs' := M; 0 ≤ M' := by
  intro xs' M'; obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  rw [endMatrixAlgebra_mul_def, endMatrixAlgebra_star_def] at hB
  rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]; let B' : A.additiveHull.Hom xs' xs' := B
  exact ⟨B', by rw [BanachStarCategory.end_mul_def, BanachStarCategory.end_star_def]; exact hB⟩

namespace LargeRightHilbertModule
/-- Fiber space of `E.extendAdditiveHull` at `xs : List A.Obj`, normed by
`√‖E.gramMatrix xs e.toFun‖`
(`\label{prop:csc-module-additive-extension}`, `\label{addextend}`). -/
structure AdditiveHullSpace {A : CStarCategory.{u, v}}
    (E : LargeRightHilbertModule.{u, v} A) (xs : List A.Obj) : Type v where
  /-- Coordinate evaluation at `i : Fin xs.length`. -/
  toFun : ∀ i : Fin xs.length, E.carrier (xs.get i)

namespace AdditiveHullSpace
variable {A : CStarCategory.{u, v}} (E : LargeRightHilbertModule.{u, v} A) (xs : List A.Obj)

@[ext] theorem ext {E : LargeRightHilbertModule.{u, v} A} {xs : List A.Obj}
    {u v : AdditiveHullSpace E xs} (h : ∀ i, u.toFun i = v.toFun i) : u = v := by
  cases u; cases v; congr; exact funext h
lemma toFun_injective : Function.Injective (fun u : AdditiveHullSpace E xs ↦ u.toFun) :=
  fun _ _ h ↦ ext (congrFun h)

section PreNorm
/-- Underlying `AddCommGroup` on `AdditiveHullSpace E xs` prior to norm completion. -/
@[instance_reducible] def instAddCommGroup : AddCommGroup (AdditiveHullSpace E xs) :=
  let _ : Zero (AdditiveHullSpace E xs) := ⟨⟨0⟩⟩
  let _ : Add (AdditiveHullSpace E xs) := ⟨fun u v ↦ ⟨u.toFun + v.toFun⟩⟩
  let _ : Neg (AdditiveHullSpace E xs) := ⟨fun u ↦ ⟨-u.toFun⟩⟩
  let _ : Sub (AdditiveHullSpace E xs) := ⟨fun u v ↦ ⟨u.toFun - v.toFun⟩⟩
  let _ : SMul ℕ (AdditiveHullSpace E xs) := ⟨fun k u ↦ ⟨k • u.toFun⟩⟩
  let _ : SMul ℤ (AdditiveHullSpace E xs) := ⟨fun k u ↦ ⟨k • u.toFun⟩⟩
  (toFun_injective E xs).addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
attribute [local instance] instAddCommGroup
/-- Additive homomorphism sending `u : AdditiveHullSpace E xs` to `u.toFun`. -/
def toFunAddHom : AdditiveHullSpace E xs →+ (∀ i : Fin xs.length, E.carrier (xs.get i)) :=
  ⟨⟨fun u ↦ u.toFun, rfl⟩, fun _ _ ↦ rfl⟩
/-- Complex scalar module structure on `AdditiveHullSpace E xs`. -/
@[instance_reducible] def instModuleComplex : Module ℂ (AdditiveHullSpace E xs) :=
  let _ : SMul ℂ (AdditiveHullSpace E xs) := ⟨fun c u ↦ ⟨c • u.toFun⟩⟩
  Function.Injective.module ℂ (toFunAddHom E xs) (toFun_injective E xs) (fun _ _ ↦ rfl)
/-- Gram-matrix norm `√‖E.gramMatrix xs u.toFun‖` on `AdditiveHullSpace E xs`. -/
@[instance_reducible] noncomputable def instNorm : Norm (AdditiveHullSpace E xs) :=
  ⟨fun u ↦ √‖E.gramMatrix xs u.toFun‖⟩
attribute [local instance] instModuleComplex instNorm
private lemma norm_coord_le_pre (u : AdditiveHullSpace E xs) (i : Fin xs.length) :
    ‖u.toFun i‖ ≤ ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).mp ?_
  rw [E.norm_sq_eq]
  change ‖(E.gramMatrix xs u.toFun).entry i i‖ ≤ √‖E.gramMatrix xs u.toFun‖ ^ 2
  rw [Real.sq_sqrt (norm_nonneg _)]; exact AdditiveHullHom.norm_entry_le _ i i

private lemma repSumOp_norm_bound (u : AdditiveHullSpace E xs) (y : A.Obj)
    (f : (repDS A xs).carrier y) :
    ‖∑ i, E.act (u.toFun i) ((f : DirectSumSpace (repFam A xs) y).toFun i)‖ ≤
      (∑ i, ‖u.toFun i‖) * ‖f‖ := by
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (E.norm_act_le _ _).trans
    (mul_le_mul_of_nonneg_left (DirectSumSpace.norm_coord_le _ y f i) (norm_nonneg _)))

private noncomputable def repSumOp (u : AdditiveHullSpace E xs) :
    LargeAdjointableOp (repDS A xs).toLargeRightHilbertModule E :=
  LargeAdjointableOp.ofAdjoint
    (fun y ↦ LinearMap.mkContinuous
      { toFun := fun f ↦ ∑ i, E.act (u.toFun i) ((f : DirectSumSpace (repFam A xs) y).toFun i)
        map_add' := fun _ _ ↦
          (Finset.sum_congr rfl fun _ _ ↦ E.act_add_right _ _ _).trans Finset.sum_add_distrib
        map_smul' := fun _ _ ↦
          (Finset.sum_congr rfl fun _ _ ↦ E.act_smul_right _ _ _).trans Finset.smul_sum.symm }
      (∑ i, ‖u.toFun i‖) (fun f ↦ repSumOp_norm_bound E xs u y f))
    (fun y ↦ LinearMap.mkContinuous
      { toFun := fun e ↦ (⟨fun i ↦ E.inner (u.toFun i) e⟩ : DirectSumSpace (repFam A xs) y)
        map_add' := fun _ _ ↦ DirectSumSpace.ext fun _ ↦ E.inner_add_right _ _ _
        map_smul' := fun _ _ ↦ DirectSumSpace.ext fun _ ↦ E.inner_smul_right _ _ _ }
      (∑ i, ‖u.toFun i‖) fun e ↦ by
        let w : DirectSumSpace (repFam A xs) y := ⟨fun i ↦ E.inner (u.toFun i) e⟩
        change √‖∑ i, (repFam A xs i).inner (w.toFun i) (w.toFun i)‖ ≤
          (∑ i, ‖u.toFun i‖) * ‖e‖
        refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (mul_nonneg (Finset.sum_nonneg
          fun _ _ ↦ norm_nonneg _) (norm_nonneg _)) two_ne_zero).mp ?_
        rw [Real.sq_sqrt (norm_nonneg _), Finset.sum_mul]
        refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun i _ ↦ ?_).trans
          (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        rw [(repFam A xs i).norm_inner_self]
        exact pow_le_pow_left₀ (norm_nonneg _) (E.norm_inner_le _ _) 2)
    (fun {x y} f e ↦ by
      change E.inner (∑ i, E.act (u.toFun i) ((f : DirectSumSpace (repFam A xs) y).toFun i)) e =
        ∑ i, A.comp (A.starHom ((f : DirectSumSpace (repFam A xs) y).toFun i))
          (E.inner (u.toFun i) e)
      rw [E.inner_sum_left]; exact Finset.sum_congr rfl fun _ _ ↦ E.inner_act_left _ _ _)
    ⟨∑ i, ‖u.toFun i‖, fun y ↦ ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (fun f ↦ repSumOp_norm_bound E xs u y f)⟩
private lemma repSumOp_add (u v : AdditiveHullSpace E xs) :
    repSumOp E xs (u + v) = repSumOp E xs u + repSumOp E xs v :=
  LargeAdjointableOp.ext fun y f ↦ by
    rw [LargeAdjointableOp.add_app, add_apply]; dsimp only [repSumOp]
    simp only [LargeAdjointableOp.ofAdjoint_app]; change ∑ i, E.act (u.toFun i + v.toFun i) _ = _
    exact (Finset.sum_congr rfl fun _ _ ↦ E.act_add_left _ _ _).trans Finset.sum_add_distrib
private lemma repSumOp_smul (c : ℂ) (u : AdditiveHullSpace E xs) :
    repSumOp E xs (c • u) = c • repSumOp E xs u := LargeAdjointableOp.ext fun y f ↦ by
  rw [LargeAdjointableOp.smul_app, _root_.smul_apply]; dsimp only [repSumOp]
  simp only [LargeAdjointableOp.ofAdjoint_app]; change ∑ i, E.act (c • u.toFun i) _ = _
  exact (Finset.sum_congr rfl fun _ _ ↦ E.act_smul_left _ _ _).trans Finset.smul_sum.symm
private lemma norm_eq_repSumOp (u : AdditiveHullSpace E xs) : ‖u‖ = ‖repSumOp E xs u‖ := by
  have hcomp : (repSumOp E xs u).symm.comp (repSumOp E xs u) =
      (endMatrixToOp A xs (E.gramMatrix xs u.toFun)).toLarge :=
    LargeAdjointableOp.ext fun y f ↦ by
      change ((repSumOp E xs u).adj y ((repSumOp E xs u).app y f) :
          DirectSumSpace (repFam A xs) y) =
        ((endMatrixToOp A xs (E.gramMatrix xs u.toFun)).app y f : DirectSumSpace (repFam A xs) y)
      refine DirectSumSpace.ext fun i ↦ ?_
      dsimp only [repSumOp]; rw [LargeAdjointableOp.ofAdjoint_adj, LargeAdjointableOp.ofAdjoint_app]
      change E.inner (u.toFun i) (∑ j, E.act (u.toFun j) _) = _
      rw [endMatrixToOp_app_toFun, E.inner_sum_right]
      exact Finset.sum_congr rfl fun j _ ↦ E.inner_act_right _ _ _
  exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp <| by
    calc ‖u‖ ^ 2 = ‖E.gramMatrix xs u.toFun‖ := Real.sq_sqrt (norm_nonneg _)
      _ = ‖endMatrixToOp A xs (E.gramMatrix xs u.toFun)‖ := (norm_endMatrixToOp A xs _).symm
      _ = ‖(repSumOp E xs u).symm.comp (repSumOp E xs u)‖ := by rw [hcomp]; rfl
      _ = ‖repSumOp E xs u‖ ^ 2 := LargeAdjointableOp.norm_star_comp_self _

theorem normedSpaceCore : NormedSpace.Core ℂ (AdditiveHullSpace E xs) where
  norm_nonneg _ := Real.sqrt_nonneg _
  norm_eq_zero_iff u := ⟨fun hu ↦ ext fun i ↦
    norm_eq_zero.mp (le_antisymm ((norm_coord_le_pre E xs u i).trans_eq hu) (norm_nonneg _)),
    fun hu ↦ by
      subst hu; change √‖E.gramMatrix xs (0 : AdditiveHullSpace E xs).toFun‖ = 0
      rw [show E.gramMatrix xs (0 : AdditiveHullSpace E xs).toFun = 0 from
        AdditiveHullHom.ext (funext fun _ ↦ funext fun _ ↦ E.inner_zero_left _)]; simp⟩
  norm_smul c u := by
    rw [norm_eq_repSumOp E xs (c • u), norm_eq_repSumOp E xs u, repSumOp_smul, norm_smul]
  norm_triangle u v := by
    rw [norm_eq_repSumOp E xs (u + v), norm_eq_repSumOp E xs u, norm_eq_repSumOp E xs v,
      repSumOp_add]; exact norm_add_le _ _

@[instance_reducible] noncomputable def normedAddCommGroup :
    NormedAddCommGroup (AdditiveHullSpace E xs) :=
  @NormedAddCommGroup.ofCore ℂ (AdditiveHullSpace E xs) _ (instAddCommGroup E xs)
    (instModuleComplex E xs) (instNorm E xs) (normedSpaceCore E xs)

@[instance_reducible] noncomputable def normedSpace :
    @NormedSpace ℂ (AdditiveHullSpace E xs) _
      (normedAddCommGroup E xs).toSeminormedAddCommGroup :=
  @NormedSpace.ofCore ℂ (AdditiveHullSpace E xs) _
    (normedAddCommGroup E xs).toSeminormedAddCommGroup (instModuleComplex E xs)
    (normedSpaceCore E xs)
end PreNorm

attribute [instance] normedAddCommGroup normedSpace
@[simp, grind =] lemma toFun_zero : (0 : AdditiveHullSpace E xs).toFun = 0 := rfl
@[simp, grind =] lemma toFun_add (u v : AdditiveHullSpace E xs) :
    (u + v).toFun = u.toFun + v.toFun := rfl
@[simp, grind =] lemma toFun_neg (u : AdditiveHullSpace E xs) : (-u).toFun = -u.toFun := rfl
@[simp, grind =] lemma toFun_sub (u v : AdditiveHullSpace E xs) :
    (u - v).toFun = u.toFun - v.toFun := rfl
@[simp, grind =] lemma toFun_smul (c : ℂ) (u : AdditiveHullSpace E xs) :
    (c • u).toFun = c • u.toFun := rfl
@[simp, grind =] lemma toFun_sum {ι : Type*} (s : Finset ι) (f : ι → AdditiveHullSpace E xs) :
    (∑ i ∈ s, f i).toFun = ∑ i ∈ s, (f i).toFun := map_sum (toFunAddHom E xs) f s
/-- Coordinate insertion into `AdditiveHullSpace E xs`. -/
def single (i : Fin xs.length) (v : E.carrier (xs.get i)) : AdditiveHullSpace E xs :=
  ⟨fun j ↦ if h : j = i then h ▸ v else 0⟩
@[simp, grind =] lemma single_apply_same (i : Fin xs.length) (v : E.carrier (xs.get i)) :
    (single E xs i v).toFun i = v := by simp [single]
@[simp, grind =] lemma single_apply_ne {i j : Fin xs.length} (hij : j ≠ i)
    (v : E.carrier (xs.get i)) : (single E xs i v).toFun j = 0 := by simp [single, hij]
lemma eq_sum_single (u : AdditiveHullSpace E xs) :
    u = ∑ i : Fin xs.length, single E xs i (u.toFun i) := by
  ext j; simp only [toFun_sum, Finset.sum_apply, single]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij.symm]) (by simp)]; simp
lemma norm_single (i : Fin xs.length) (v : E.carrier (xs.get i)) :
    ‖single E xs i v‖ = ‖v‖ := by
  change √‖E.gramMatrix xs (single E xs i v).toFun‖ = ‖v‖
  have hle : ‖E.gramMatrix xs (single E xs i v).toFun‖ ≤ ‖E.inner v v‖ :=
    (AdditiveHullHom.norm_le_sum_norm_entry _).trans_eq <| by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun _ _ hri ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [hri],
        Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun _ _ hci ↦ by simp [hci]]; simp
  have hge : ‖E.inner v v‖ ≤ ‖E.gramMatrix xs (single E xs i v).toFun‖ := by
    simpa using AdditiveHullHom.norm_entry_le (E.gramMatrix xs (single E xs i v).toFun) i i
  rw [le_antisymm hle hge, E.norm_inner_self, Real.sqrt_sq (norm_nonneg v)]
lemma norm_coord_le (u : AdditiveHullSpace E xs) (i : Fin xs.length) :
    ‖u.toFun i‖ ≤ ‖u‖ :=
  norm_coord_le_pre E xs u i
lemma norm_le_sum (u : AdditiveHullSpace E xs) :
    ‖u‖ ≤ ∑ i : Fin xs.length, ‖u.toFun i‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg u)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) two_ne_zero).mp ?_
  change √‖E.gramMatrix xs u.toFun‖ ^ 2 ≤ (∑ i : Fin xs.length, ‖u.toFun i‖) ^ 2
  rw [Real.sq_sqrt (norm_nonneg _)]
  calc ‖E.gramMatrix xs u.toFun‖
      ≤ ∑ i, ∑ j, ‖(E.gramMatrix xs u.toFun).entry i j‖ :=
        AdditiveHullHom.norm_le_sum_norm_entry _
    _ ≤ ∑ i, ∑ j, ‖u.toFun i‖ * ‖u.toFun j‖ :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ E.norm_inner_le _ _
    _ = (∑ i, ‖u.toFun i‖) ^ 2 := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]

/-- Matrix right action of `AdditiveHullHom A xs ys` on `AdditiveHullSpace E ys`. -/
def act {E : LargeRightHilbertModule.{u, v} A} {xs ys : List A.Obj}
    (e : AdditiveHullSpace E ys) (M : AdditiveHullHom A xs ys) : AdditiveHullSpace E xs :=
  ⟨fun i ↦ ∑ j : Fin ys.length, E.act (e.toFun j) (M.entry j i)⟩

/-- Matrix-valued inner product on `AdditiveHullSpace E`. -/
def inner {E : LargeRightHilbertModule.{u, v} A} {xs ys : List A.Obj}
    (f : AdditiveHullSpace E ys) (e : AdditiveHullSpace E xs) : AdditiveHullHom A xs ys :=
  ⟨fun j i ↦ E.inner (f.toFun j) (e.toFun i)⟩
lemma act_add_left {xs ys : List A.Obj} (e₁ e₂ : AdditiveHullSpace E ys)
    (M : AdditiveHullHom A xs ys) : act (e₁ + e₂) M = act e₁ M + act e₂ M :=
  ext fun _ ↦ by simp only [act, toFun_add, Pi.add_apply, E.act_add_left, Finset.sum_add_distrib]
lemma act_smul_left {xs ys : List A.Obj} (c : ℂ) (e : AdditiveHullSpace E ys)
    (M : AdditiveHullHom A xs ys) : act (c • e) M = c • act e M :=
  ext fun _ ↦ by simp only [act, toFun_smul, Pi.smul_apply, E.act_smul_left, Finset.smul_sum]
lemma act_add_right {xs ys : List A.Obj} (e : AdditiveHullSpace E ys)
    (M₁ M₂ : AdditiveHullHom A xs ys) : act e (M₁ + M₂) = act e M₁ + act e M₂ :=
  ext fun _ ↦ by simp only [act, toFun_add, Pi.add_apply, AdditiveHullHom.add_entry,
    E.act_add_right, Finset.sum_add_distrib]
lemma act_smul_right {xs ys : List A.Obj} (c : ℂ) (e : AdditiveHullSpace E ys)
    (M : AdditiveHullHom A xs ys) : act e (c • M) = c • act e M :=
  ext fun _ ↦ by simp only [act, toFun_smul, Pi.smul_apply, AdditiveHullHom.smul_entry,
    E.act_smul_right, Finset.smul_sum]
lemma act_comp {ws xs ys : List A.Obj} (e : AdditiveHullSpace E ys)
    (M : AdditiveHullHom A xs ys) (N : AdditiveHullHom A ws xs) :
    act (act e M) N = act e (AdditiveHullHom.comp A M N) := ext fun k ↦ by
  change ∑ i, E.act (∑ j, E.act (e.toFun j) (M.entry j i)) (N.entry i k) =
    ∑ j, E.act (e.toFun j) ((AdditiveHullHom.comp A M N).entry j k)
  simp only [AdditiveHullHom.comp_entry, E.act_sum_left, E.act_sum_right, E.act_comp]
  exact Finset.sum_comm
lemma inner_add_right {xs ys : List A.Obj} (f : AdditiveHullSpace E ys)
    (e₁ e₂ : AdditiveHullSpace E xs) : inner f (e₁ + e₂) = inner f e₁ + inner f e₂ :=
  AdditiveHullHom.ext (funext fun _ ↦ funext fun _ ↦ E.inner_add_right _ _ _)
lemma inner_smul_right {xs ys : List A.Obj} (c : ℂ) (f : AdditiveHullSpace E ys)
    (e : AdditiveHullSpace E xs) : inner f (c • e) = c • inner f e :=
  AdditiveHullHom.ext (funext fun _ ↦ funext fun _ ↦ E.inner_smul_right _ _ _)
lemma inner_symm {xs ys : List A.Obj} (f : AdditiveHullSpace E ys)
    (e : AdditiveHullSpace E xs) : inner f e = AdditiveHullHom.starHom A (inner e f) :=
  AdditiveHullHom.ext (funext fun _ ↦ funext fun _ ↦ E.inner_symm _ _)
lemma inner_act_right {ws xs ys : List A.Obj} (f : AdditiveHullSpace E ys)
    (e : AdditiveHullSpace E xs) (M : AdditiveHullHom A ws xs) :
    inner f (act e M) = AdditiveHullHom.comp A (inner f e) M :=
  AdditiveHullHom.ext (funext fun k ↦ funext fun l ↦ by
    change E.inner (f.toFun k) (∑ j : Fin xs.length, E.act (e.toFun j) (M.entry j l)) =
      ∑ j : Fin xs.length, A.comp (E.inner (f.toFun k) (e.toFun j)) (M.entry j l)
    rw [E.inner_sum_right]; exact Finset.sum_congr rfl fun _ _ ↦ E.inner_act_right _ _ _)
lemma inner_self_eq_zero {xs : List A.Obj} (e : AdditiveHullSpace E xs)
    (he : inner e e = 0) : e = 0 := ext fun i ↦
  E.inner_self_eq_zero (e.toFun i) (congrArg (fun M : AdditiveHullHom A xs xs ↦ M.entry i i) he)

instance completeSpace : CompleteSpace (AdditiveHullSpace E xs) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hci : ∀ i : Fin xs.length, CauchySeq (fun k ↦ (u k).toFun i) := fun i ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      ⟨N, fun m hm k hk ↦ (dist_eq_norm _ _).trans_lt
        ((norm_coord_le E xs (u m - u k) i).trans_lt
        ((dist_eq_norm (u m) (u k)).symm ▸ hN m hm k hk))⟩
  choose l hl using fun i ↦ cauchySeq_tendsto_of_complete (hci i)
  have hM := Metric.tendsto_atTop.mp (show Tendsto (fun k ↦ ∑ i : Fin xs.length,
      ‖(u k).toFun i - l i‖) atTop (𝓝 0) from by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_iff_norm_sub_tendsto_zero.mp (hl i))
  refine ⟨⟨l⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hM ε hε
  refine ⟨N, fun k hk ↦ (dist_eq_norm (u k) ⟨l⟩).trans_lt (lt_of_le_of_lt ?_ (by
    simpa [Real.dist_0_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
      using hN k hk))⟩
  conv_lhs => rw [eq_sum_single E xs (u k - ⟨l⟩)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_single E xs i _).le)
end AdditiveHullSpace
/-- Canonical extension of a large right Hilbert `A`-module `E` to a large right Hilbert
`A.additiveHull`-module `E_⊕` (`\label{prop:csc-module-additive-extension}`,
`\label{addextend}`). -/
noncomputable def extendAdditiveHull {A : CStarCategory.{u, v}}
    (E : LargeRightHilbertModule.{u, v} A) : LargeRightHilbertModule.{u, v} A.additiveHull where
  carrier xs := AdditiveHullSpace E xs
  instNormedAddCommGroup xs := AdditiveHullSpace.normedAddCommGroup E xs
  instNormedSpace xs := AdditiveHullSpace.normedSpace E xs
  instCompleteSpace xs := AdditiveHullSpace.completeSpace E xs
  act := AdditiveHullSpace.act; act_add_left _ _ _ := AdditiveHullSpace.act_add_left E _ _ _
  act_smul_left _ _ _ := AdditiveHullSpace.act_smul_left E _ _ _
  act_add_right _ _ _ := AdditiveHullSpace.act_add_right E _ _ _
  act_smul_right _ _ _ := AdditiveHullSpace.act_smul_right E _ _ _
  act_comp _ _ _ := AdditiveHullSpace.act_comp E _ _ _; inner := AdditiveHullSpace.inner
  inner_add_right _ _ _ := AdditiveHullSpace.inner_add_right E _ _ _
  inner_smul_right _ _ _ := AdditiveHullSpace.inner_smul_right E _ _ _
  inner_symm _ _ := AdditiveHullSpace.inner_symm E _ _
  inner_act_right _ _ _ := AdditiveHullSpace.inner_act_right E _ _ _
  inner_self_nonneg {xs} e := additiveHull_nonneg_of_endMatrix (E.gramMatrix_nonneg xs e.toFun)
  inner_self_eq_zero _ he := AdditiveHullSpace.inner_self_eq_zero E _ he
  norm_sq_eq {xs} e := by
    let xsL : List A.Obj := xs; exact Real.sq_sqrt (norm_nonneg (E.gramMatrix xsL e.toFun))

section
variable {A : CStarCategory.{u, v}} (E : LargeRightHilbertModule.{u, v} A)
lemma extendAdditiveHull_carrier (xs : List A.Obj) :
    E.extendAdditiveHull.carrier xs = AdditiveHullSpace E xs := rfl
@[simp, grind =] lemma extendAdditiveHull_act_toFun {xs ys : List A.Obj}
    (e : AdditiveHullSpace E ys) (M : AdditiveHullHom A xs ys) (i : Fin xs.length) :
    ((E.extendAdditiveHull.act (x := xs) (y := ys) e M : AdditiveHullSpace E xs)).toFun i =
      ∑ j : Fin ys.length, E.act (e.toFun j) (M.entry j i) := rfl
@[simp, grind =] lemma extendAdditiveHull_inner_entry {xs ys : List A.Obj}
    (f : AdditiveHullSpace E ys) (e : AdditiveHullSpace E xs)
    (j : Fin ys.length) (i : Fin xs.length) :
    ((E.extendAdditiveHull.inner (x := xs) (y := ys) f e : AdditiveHullHom A xs ys)).entry j i =
      E.inner (f.toFun j) (e.toFun i) := rfl
@[simp, grind =] lemma extendAdditiveHull_inner_self {xs : List A.Obj}
    (e : AdditiveHullSpace E xs) :
    (E.extendAdditiveHull.inner (x := xs) (y := xs) e e : A.endMatrixAlgebra xs) =
      E.gramMatrix xs e.toFun := rfl
lemma extendAdditiveHull_norm_sq {xs : List A.Obj} (e : AdditiveHullSpace E xs) :
    ‖(e : E.extendAdditiveHull.carrier xs)‖ ^ 2 = ‖E.gramMatrix xs e.toFun‖ :=
  Real.sq_sqrt (norm_nonneg _)
lemma extendAdditiveHull_norm_coord_le {xs : List A.Obj} (e : AdditiveHullSpace E xs)
    (i : Fin xs.length) : ‖e.toFun i‖ ≤ ‖(e : E.extendAdditiveHull.carrier xs)‖ :=
  AdditiveHullSpace.norm_coord_le E xs e i
lemma extendAdditiveHull_norm_le_sum {xs : List A.Obj} (e : AdditiveHullSpace E xs) :
    ‖(e : E.extendAdditiveHull.carrier xs)‖ ≤ ∑ i : Fin xs.length, ‖e.toFun i‖ :=
  AdditiveHullSpace.norm_le_sum E xs e
end
end LargeRightHilbertModule
open LargeRightHilbertModule (AdditiveHullSpace)
namespace RightHilbertModule
section
variable {A : CStarCategory.{u, v}}
/-- Singleton vector in `AdditiveHullSpace E [y]`. -/
def singletonVec (E : LargeRightHilbertModule.{u, v} A) (y : A.Obj) (v : E.carrier y) :
    AdditiveHullSpace E [y] :=
  ⟨fun k ↦ (by simp [Fin.eq_zero k] : y = ([y] : List A.Obj).get k) ▸ v⟩
lemma norm_singletonVec (E : LargeRightHilbertModule.{u, v} A) (y : A.Obj) (v : E.carrier y) :
    ‖(singletonVec E y v : E.extendAdditiveHull.carrier [y])‖ = ‖v‖ :=
  (congrArg norm (AdditiveHullSpace.ext fun k ↦ by rw [Fin.eq_zero k]; rfl :
    singletonVec E y v = AdditiveHullSpace.single E [y] 0 v)).trans
    (AdditiveHullSpace.norm_single E [y] 0 v)
/-- Single-row embedding matrix in `AdditiveHullHom A xs [xs.get k]`. -/
def singleRowHom (xs : List A.Obj) (k : Fin xs.length) (a : A.Hom (xs.get k) (xs.get k)) :
    AdditiveHullHom A xs [xs.get k] :=
  ⟨fun r i ↦ if hi : i = k then
    AdditiveHullHom.castHom (congrArg xs.get hi.symm) (by simp [Fin.eq_zero r]) a else 0⟩
lemma singleRowHom_entry_same (xs : List A.Obj) (k : Fin xs.length)
    (a : A.Hom (xs.get k) (xs.get k)) (r : Fin ([xs.get k] : List A.Obj).length) :
    (singleRowHom xs k a).entry r k =
      AdditiveHullHom.castHom rfl (by simp [Fin.eq_zero r]) a := by simp [singleRowHom]
lemma singleRowHom_entry_ne (xs : List A.Obj) {k i : Fin xs.length} (hik : i ≠ k)
    (a : A.Hom (xs.get k) (xs.get k)) (r : Fin ([xs.get k] : List A.Obj).length) :
    (singleRowHom xs k a).entry r i = 0 := by simp [singleRowHom, hik]
/-- Continuous linear map wrapping `singletonVec`. -/
noncomputable def singletonVecCLM (E : LargeRightHilbertModule.{u, v} A) (y : A.Obj) :
    E.carrier y →L[ℂ] AdditiveHullSpace E [y] :=
  LinearMap.mkContinuous
    { toFun := singletonVec E y
      map_add' := fun _ _ ↦ AdditiveHullSpace.ext fun k ↦ by rw [Fin.eq_zero k]; rfl
      map_smul' := fun _ _ ↦ AdditiveHullSpace.ext fun k ↦ by rw [Fin.eq_zero k]; rfl }
    1 fun v ↦ by change ‖singletonVec E y v‖ ≤ 1 * ‖v‖; rw [norm_singletonVec, one_mul]
end
/-- Small right Hilbert `A.additiveHull`-module `E.extendAdditiveHull` (`E_⊕`) extending
`E : RightHilbertModule A` (`\label{prop:csc-module-additive-extension}`, `\label{addextend}`). -/
noncomputable def extendAdditiveHull {A : CStarCategory.{u, v}} (E : RightHilbertModule A) :
    RightHilbertModule A.additiveHull where
  toLargeRightHilbertModule := E.toLargeRightHilbertModule.extendAdditiveHull
  isSmallGenerated := by
    obtain ⟨ι, objOf, gen, hgen⟩ := E.isSmallGenerated
    let EL := E.toLargeRightHilbertModule; let EAdd := EL.extendAdditiveHull
    let objOf' : ι → A.additiveHull.Obj := fun i ↦ A.toAdditiveHull.obj (objOf i)
    let gen' : ∀ i : ι, EAdd.carrier (objOf' i) := fun i ↦ singletonVec EL (objOf i) (gen i)
    refine ⟨ι, objOf', gen', eq_top_iff.mpr fun xs e _ ↦ ?_⟩
    let xs' : List A.Obj := xs; let e' : AdditiveHullSpace EL xs' := e
    let M := EAdd.generatedSubmodule objOf' gen'; let φ := singletonVecCLM EL
    have hφ_act : ∀ {x y : A.Obj} (v : EL.carrier y) (a : A.Hom x y),
        φ x (EL.act v a) = EAdd.act (x := A.toAdditiveHull.obj x)
          (y := A.toAdditiveHull.obj y) (φ y v) (A.toAdditiveHull.map a) := fun v a ↦
      AdditiveHullSpace.ext fun i ↦ by
        rw [Fin.eq_zero i]
        change EL.act v a = ∑ j : Fin 1, EL.act ((singletonVec EL _ v).toFun j)
          ((A.toAdditiveHull.map a : AdditiveHullHom A _ _).entry j (0 : Fin 1))
        rw [fin1_univ, Finset.sum_singleton]; rfl
    let N : HilbertSubmodule EL :=
      { sub := fun y ↦ (M.sub (A.toAdditiveHull.obj y)).comap (φ y).toLinearMap
        isClosed_sub := fun y ↦
          (M.isClosed_sub (A.toAdditiveHull.obj y)).preimage (φ y).continuous
        act_mem := fun {x y} {v} a hv ↦ by
          change φ x (EL.act v a) ∈ M.sub (A.toAdditiveHull.obj x)
          rw [hφ_act]; exact M.act_mem (A.toAdditiveHull.map a) hv }
    have hsub : EL.generatedSubmodule objOf gen ≤ N :=
      sInf_le fun i ↦ EAdd.mem_generatedSubmodule objOf' gen' i
    rw [hgen] at hsub
    have hsingle_mem : ∀ (k : Fin xs'.length) (v : EL.carrier (xs'.get k)),
        (AdditiveHullSpace.single EL xs' k v : EAdd.carrier xs) ∈ M.sub xs := fun k v ↦ by
      obtain ⟨f, a, rfl⟩ := EL.exists_act_eq v
      have h_eq : (AdditiveHullSpace.single EL xs' k (EL.act f a) : EAdd.carrier xs) =
          EAdd.act (x := xs) (y := A.toAdditiveHull.obj (xs'.get k))
            (φ (xs'.get k) f) (singleRowHom xs' k a) := AdditiveHullSpace.ext fun i ↦ by
        change (AdditiveHullSpace.single EL xs' k (EL.act f a)).toFun i =
          ∑ j : Fin 1, EL.act ((singletonVec EL (xs'.get k) f).toFun j)
            ((singleRowHom xs' k a).entry j i)
        rw [fin1_univ, Finset.sum_singleton]
        by_cases hik : i = k
        · subst hik; rw [AdditiveHullSpace.single_apply_same, singleRowHom_entry_same]; rfl
        · rw [AdditiveHullSpace.single_apply_ne EL xs' hik, singleRowHom_entry_ne xs' hik,
            EL.act_zero_right]
      rw [h_eq]; exact M.act_mem _ (hsub (xs'.get k) trivial)
    change e' ∈ M.sub xs; rw [AdditiveHullSpace.eq_sum_single EL xs' e']
    exact Submodule.sum_mem _ fun k _ ↦ hsingle_mem k _

section
variable {A : CStarCategory.{u, v}} (E : RightHilbertModule A)
@[simp, grind =] lemma extendAdditiveHull_toLargeRightHilbertModule :
    E.extendAdditiveHull.toLargeRightHilbertModule =
      E.toLargeRightHilbertModule.extendAdditiveHull := rfl
lemma extendAdditiveHull_carrier (xs : List A.Obj) :
    E.extendAdditiveHull.carrier xs = AdditiveHullSpace E.toLargeRightHilbertModule xs := rfl
lemma extendAdditiveHull_act_toFun {xs ys : List A.Obj}
    (e : AdditiveHullSpace E.toLargeRightHilbertModule ys) (M : AdditiveHullHom A xs ys)
    (i : Fin xs.length) : ((E.extendAdditiveHull.act (x := xs) (y := ys) e M :
      AdditiveHullSpace E.toLargeRightHilbertModule xs)).toFun i =
      ∑ j : Fin ys.length, E.act (e.toFun j) (M.entry j i) := rfl
lemma extendAdditiveHull_inner_entry {xs ys : List A.Obj}
    (f : AdditiveHullSpace E.toLargeRightHilbertModule ys)
    (e : AdditiveHullSpace E.toLargeRightHilbertModule xs) (j : Fin ys.length) (i : Fin xs.length) :
    ((E.extendAdditiveHull.inner (x := xs) (y := ys) f e : AdditiveHullHom A xs ys)).entry j i =
      E.inner (f.toFun j) (e.toFun i) := rfl
lemma extendAdditiveHull_inner_self {xs : List A.Obj}
    (e : AdditiveHullSpace E.toLargeRightHilbertModule xs) :
    (E.extendAdditiveHull.inner (x := xs) (y := xs) e e : A.endMatrixAlgebra xs) =
      E.gramMatrix xs e.toFun := rfl
lemma extendAdditiveHull_norm_coord_le {xs : List A.Obj}
    (e : AdditiveHullSpace E.toLargeRightHilbertModule xs) (i : Fin xs.length) :
    ‖e.toFun i‖ ≤ ‖(e : E.extendAdditiveHull.carrier xs)‖ :=
  E.toLargeRightHilbertModule.extendAdditiveHull_norm_coord_le e i
lemma extendAdditiveHull_norm_le_sum {xs : List A.Obj}
    (e : AdditiveHullSpace E.toLargeRightHilbertModule xs) :
    ‖(e : E.extendAdditiveHull.carrier xs)‖ ≤ ∑ i : Fin xs.length, ‖e.toFun i‖ :=
  E.toLargeRightHilbertModule.extendAdditiveHull_norm_le_sum e
end
end RightHilbertModule
end ExtendAdditiveHull
open LargeRightHilbertModule (AdditiveHullSpace)
/-! ### Restriction from `A.additiveHull` and unitary equivalence `Hilb(A) ≃ᵤ Hilb(A_⊕)` -/
section RestrictAndEquivalence
/-- `(0, 0)`-entry extraction from `AdditiveHullHom A [x] [y]`. -/
def addHom00 {A : CStarCategory.{u, v}} {x y : A.Obj} (M : AdditiveHullHom A [x] [y]) : A.Hom x y :=
  M.entry 0 0
lemma addHom00_comp_toAdditiveHull {A : CStarCategory.{u, v}} {w x y : A.Obj}
    (g : AdditiveHullHom A [x] [y]) (a : A.Hom w x) :
    addHom00 (AdditiveHullHom.comp A g (A.toAdditiveHull.map a : AdditiveHullHom A [w] [x])) =
      A.comp (addHom00 g) a := by
  let ma : AdditiveHullHom A [w] [x] := A.toAdditiveHull.map a
  change (AdditiveHullHom.comp A g ma).entry (0 : Fin 1) (0 : Fin 1) = _
  rw [AdditiveHullHom.comp_entry, fin1_univ, Finset.sum_singleton]; rfl
lemma addHom00_star_mul_self {A : CStarCategory.{u, v}} {x : A.Obj}
    (B : A.additiveHull.Hom (A.toAdditiveHull.obj x) (A.toAdditiveHull.obj x)) :
    addHom00 (star B * B : AdditiveHullHom A [x] [x]) =
      A.comp (A.starHom (addHom00 B)) (addHom00 B) := by
  let B' : AdditiveHullHom A [x] [x] := B
  change (AdditiveHullHom.comp A (AdditiveHullHom.starHom A B') B').entry
    (0 : Fin 1) (0 : Fin 1) = _
  rw [AdditiveHullHom.comp_entry, fin1_univ, Finset.sum_singleton,
    AdditiveHullHom.starHom_entry]; rfl
lemma toAdditiveHull_map_addHom00 {A : CStarCategory.{u, v}} {x : A.Obj}
    (M : A.additiveHull.Hom (A.toAdditiveHull.obj x) (A.toAdditiveHull.obj x)) :
    A.toAdditiveHull.map (addHom00 M) = M := by
  let M' : AdditiveHullHom A [x] [x] := M
  refine AdditiveHullHom.ext (funext fun j ↦ funext fun i ↦ ?_)
  rw [Fin.eq_zero j, Fin.eq_zero i]
  change (A.toAdditiveHull.map (addHom00 M') : AdditiveHullHom A [x] [x]).entry (0 : Fin 1)
    (0 : Fin 1) = M'.entry 0 0; rfl
namespace LargeRightHilbertModule
/-- Restriction of a large right Hilbert `A.additiveHull`-module `M` along `A.toAdditiveHull` to a
large right Hilbert `A`-module (`\label{prop:csc-module-additive-extension}`,
`\label{extensionequivalence}`). -/
noncomputable def restrictAdditiveHull {A : CStarCategory.{u, v}}
    (M : LargeRightHilbertModule.{u, v} A.additiveHull) : LargeRightHilbertModule.{u, v} A where
  carrier x := M.carrier (A.toAdditiveHull.obj x)
  instNormedAddCommGroup x := M.instNormedAddCommGroup (A.toAdditiveHull.obj x)
  instNormedSpace x := M.instNormedSpace (A.toAdditiveHull.obj x)
  instCompleteSpace x := M.instCompleteSpace (A.toAdditiveHull.obj x)
  act e a := M.act e (A.toAdditiveHull.map a)
  act_add_left _ _ _ := M.act_add_left _ _ _
  act_smul_left _ _ _ := M.act_smul_left _ _ _
  act_add_right _ _ _ := by rw [A.toAdditiveHull.map_add, M.act_add_right]
  act_smul_right _ _ _ := by rw [A.toAdditiveHull.map_smul, M.act_smul_right]
  act_comp _ _ _ := by rw [A.toAdditiveHull.map_comp, M.act_comp]
  inner f e := addHom00 (M.inner f e)
  inner_add_right _ _ _ := congrArg addHom00 (M.inner_add_right _ _ _)
  inner_smul_right _ _ _ := congrArg addHom00 (M.inner_smul_right _ _ _)
  inner_symm _ _ := congrArg addHom00 (M.inner_symm _ _)
  inner_act_right {w x y} f e a :=
    (congrArg addHom00 (M.inner_act_right f e (A.toAdditiveHull.map a))).trans
      (addHom00_comp_toAdditiveHull (M.inner f e) a)
  inner_self_nonneg {x} f := by
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (M.inner_self_nonneg f)
    have h00 : addHom00 (M.inner f f) = A.comp (A.starHom (addHom00 B)) (addHom00 B) :=
      (congrArg addHom00 hB).trans (addHom00_star_mul_self B)
    change 0 ≤ addHom00 (M.inner f f); rw [h00]; exact A.star_comp_self_nonneg _
  inner_self_eq_zero {x} f hf := M.inner_self_eq_zero f <| AdditiveHullHom.ext
    (funext fun j ↦ funext fun i ↦ by rw [Fin.eq_zero j, Fin.eq_zero i]; exact hf)
  norm_sq_eq {x} f := (M.norm_sq_eq f).trans
    ((congrArg norm (toAdditiveHull_map_addHom00 (M.inner f f)).symm).trans
      (A.toAdditiveHull_norm_map _))
section
variable {A : CStarCategory.{u, v}} (M : LargeRightHilbertModule.{u, v} A.additiveHull)
@[simp, grind =] lemma restrictAdditiveHull_carrier (x : A.Obj) :
    M.restrictAdditiveHull.carrier x = M.carrier (A.toAdditiveHull.obj x) := rfl
@[simp, grind =] lemma restrictAdditiveHull_act {x y : A.Obj}
    (e : M.carrier (A.toAdditiveHull.obj y)) (a : A.Hom x y) :
    M.restrictAdditiveHull.act (x := x) (y := y) e a = M.act e (A.toAdditiveHull.map a) := rfl
@[simp, grind =] lemma restrictAdditiveHull_inner {x y : A.Obj}
    (f : M.carrier (A.toAdditiveHull.obj y)) (e : M.carrier (A.toAdditiveHull.obj x)) :
    M.restrictAdditiveHull.inner (x := x) (y := y) f e = addHom00 (M.inner f e) := rfl
end
end LargeRightHilbertModule
namespace RightHilbertModule
section
variable {A : CStarCategory.{u, v}}
/-- Single-column embedding matrix in `AdditiveHullHom A [xs.get k] xs`. -/
def singleColHom (xs : List A.Obj) (k : Fin xs.length) (a : A.Hom (xs.get k) (xs.get k)) :
    AdditiveHullHom A [xs.get k] xs :=
  ⟨fun j r ↦ if hj : j = k then
    AdditiveHullHom.castHom (by simp [Fin.eq_zero r]) (congrArg xs.get hj.symm) a else 0⟩
/-- Singleton inclusion into `AdditiveHullHom A [x] [y]`. -/
noncomputable def toAddHom {x y : A.Obj} (a : A.Hom x y) : AdditiveHullHom A [x] [y] :=
  A.toAdditiveHull.map a
lemma singleColHom_comp_toAdditiveHull (xs : List A.Obj) (j : Fin xs.length)
    (s : A.Hom (xs.get j) (xs.get j)) {w : A.Obj} (t : A.Hom w (xs.get j)) :
    AdditiveHullHom.comp A (singleColHom xs j s) (toAddHom t) =
      (⟨fun l r ↦ if hl : l = j then AdditiveHullHom.castHom (by simp [Fin.eq_zero r])
        (congrArg xs.get hl.symm) (A.comp s t) else 0⟩ : AdditiveHullHom A [w] xs) := by
  ext l r; rw [AdditiveHullHom.comp_entry, fin1_univ, Finset.sum_singleton]
  by_cases hl : l = j
  · subst hl; simp only [singleColHom, ↓reduceDIte]; rw [Fin.eq_zero r]; rfl
  · simp only [singleColHom, hl, ↓reduceDIte, A.zero_comp]
lemma comp_singleColHom_eq_sum {ws xs : List A.Obj} (f : AdditiveHullHom A ws xs)
    (k : Fin ws.length) (a : A.Hom (ws.get k) (ws.get k))
    (s : ∀ j : Fin xs.length, A.Hom (xs.get j) (xs.get j))
    (t : ∀ j : Fin xs.length, A.Hom (ws.get k) (xs.get j))
    (hfac : ∀ j : Fin xs.length, A.comp (f.entry j k) a = A.comp (s j) (t j)) :
    AdditiveHullHom.comp A f (singleColHom ws k a) = ∑ j : Fin xs.length,
      AdditiveHullHom.comp A (singleColHom xs j (s j)) (toAddHom (t j)) := by
  ext l r; rw [AdditiveHullHom.comp_entry, AdditiveHullHom.sum_entry]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun i _ hik ↦ by
    change A.comp (f.entry l i) (if hi : i = k then _ else 0) = 0; simp [hik, A.comp_zero]]
  simp_rw [singleColHom_comp_toAdditiveHull]
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l) fun j _ hjl ↦ by simp [Ne.symm hjl]]
  change A.comp (f.entry l k) (if hk : k = k then
    AdditiveHullHom.castHom (by simp [Fin.eq_zero r]) rfl a else 0) = _
  rw [Fin.eq_zero r]; simpa using hfac l
end
/-- Restriction of a small right Hilbert `A.additiveHull`-module `M` along `A.toAdditiveHull` to a
small right Hilbert `A`-module (`\label{prop:csc-module-additive-extension}`,
`\label{extensionequivalence}`). -/
noncomputable def restrictAdditiveHull {A : CStarCategory.{u, v}}
    (M : RightHilbertModule A.additiveHull) : RightHilbertModule A where
  toLargeRightHilbertModule := M.toLargeRightHilbertModule.restrictAdditiveHull
  isSmallGenerated := by
    obtain ⟨ι, objOf, gen, hgen⟩ := M.isSmallGenerated
    let ML := M.toLargeRightHilbertModule; let MR := ML.restrictAdditiveHull
    let sc (xs : A.additiveHull.Obj) (k : Fin (xs : List A.Obj).length)
        (a : A.Hom ((xs : List A.Obj).get k) ((xs : List A.Obj).get k)) :
        A.additiveHull.Hom (A.toAdditiveHull.obj ((xs : List A.Obj).get k)) xs :=
      singleColHom xs k a
    let ι' := Σ (i : ι) (k : Fin (objOf i : List A.Obj).length),
      A.Hom ((objOf i : List A.Obj).get k) ((objOf i : List A.Obj).get k)
    let objOf' : ι' → A.Obj := fun p ↦ (objOf p.1 : List A.Obj).get p.2.1
    let gen' : ∀ p : ι', MR.carrier (objOf' p) :=
      fun p ↦ ML.act (gen p.1) (sc (objOf p.1) p.2.1 p.2.2)
    refine ⟨ι', objOf', gen', eq_top_iff.mpr fun x m _ ↦ ?_⟩
    let N := MR.generatedSubmodule objOf' gen'
    let Nsub (xs : A.additiveHull.Obj) : Submodule ℂ (ML.carrier xs) :=
      ⨅ (k : Fin (xs : List A.Obj).length)
        (a : A.Hom ((xs : List A.Obj).get k) ((xs : List A.Obj).get k)),
        (N.sub ((xs : List A.Obj).get k)).comap (ML.actCLMRight (sc xs k a)).toLinearMap
    let Ntilde : HilbertSubmodule ML :=
      { sub := Nsub
        isClosed_sub := fun xs ↦ by
          dsimp only [Nsub]; simp only [Submodule.coe_iInf]
          exact isClosed_iInter fun k ↦ isClosed_iInter fun a ↦
            (N.isClosed_sub ((xs : List A.Obj).get k)).preimage (ML.actCLMRight _).continuous
        act_mem := fun {ws xs} {m₀} f hm₀ ↦ by
          dsimp only [Nsub] at hm₀ ⊢; simp only [Submodule.mem_iInf] at hm₀ ⊢
          intro k a; let wsL : List A.Obj := ws; let xsL : List A.Obj := xs
          let f' : AdditiveHullHom A wsL xsL := f
          choose s t _ _ hfac _ using fun j : Fin xsL.length ↦
            A.exists_comp_left_eq (A.comp (f'.entry j k) a)
          have h_eq : ML.act (ML.act m₀ f) (sc ws k a) = ∑ j : Fin xsL.length,
              MR.act (ML.act m₀ (sc xs j (s j))) (t j) := by
            rw [ML.act_comp, show A.additiveHull.comp f (sc ws k a) = ∑ j : Fin xsL.length,
              A.additiveHull.comp (sc xs j (s j)) (A.toAdditiveHull.map (t j)) from
              comp_singleColHom_eq_sum f' k a s t hfac, ML.act_sum_right]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [← ML.act_comp]; rfl
          change ML.act (ML.act m₀ f) (sc ws k a) ∈ N.sub ((ws : List A.Obj).get k)
          rw [h_eq]; exact Submodule.sum_mem _ fun j _ ↦ N.act_mem (t j) (hm₀ j (s j)) }
    have hsub : ML.generatedSubmodule objOf gen ≤ Ntilde := sInf_le fun i ↦ by
      dsimp only [Ntilde, Nsub]; simp only [Submodule.mem_iInf]
      exact fun k a ↦ MR.mem_generatedSubmodule objOf' gen' ⟨i, k, a⟩
    rw [hgen] at hsub; obtain ⟨n, b, rfl⟩ := MR.exists_act_eq m
    let xA : A.additiveHull.Obj := A.toAdditiveHull.obj x
    have hn : ML.act n (sc xA (0 : Fin 1) b) ∈ N.sub x := by
      have hmem : (n : ML.carrier xA) ∈ Nsub xA := @hsub xA (n : ML.carrier xA) Submodule.mem_top
      exact (Submodule.mem_iInf (p := fun a : A.Hom (([x] : List A.Obj).get (0 : Fin 1))
        (([x] : List A.Obj).get (0 : Fin 1)) ↦ (N.sub x).comap
          (ML.actCLMRight (sc xA (0 : Fin 1) a)).toLinearMap)).mp
        ((Submodule.mem_iInf (p := fun k : Fin ([x] : List A.Obj).length ↦
          ⨅ a : A.Hom (([x] : List A.Obj).get k) (([x] : List A.Obj).get k),
            (N.sub (([x] : List A.Obj).get k)).comap
              (ML.actCLMRight (sc xA k a)).toLinearMap)).mp hmem (0 : Fin 1)) b
    exact (congrArg (ML.act n) (AdditiveHullHom.ext (funext fun j ↦ funext fun r ↦ by
      rw [Fin.eq_zero j, Fin.eq_zero r]; rfl) :
      (sc xA (0 : Fin 1) b : AdditiveHullHom A [x] [x]) = toAddHom b)) ▸ hn

section
variable {A : CStarCategory.{u, v}} (M : RightHilbertModule A.additiveHull)
@[simp, grind =] lemma restrictAdditiveHull_toLargeRightHilbertModule :
    M.restrictAdditiveHull.toLargeRightHilbertModule =
      M.toLargeRightHilbertModule.restrictAdditiveHull := rfl
lemma restrictAdditiveHull_carrier (x : A.Obj) :
    M.restrictAdditiveHull.carrier x = M.carrier (A.toAdditiveHull.obj x) := rfl
lemma restrictAdditiveHull_act {x y : A.Obj}
    (e : M.carrier (A.toAdditiveHull.obj y)) (a : A.Hom x y) :
    M.restrictAdditiveHull.act (x := x) (y := y) e a = M.act e (A.toAdditiveHull.map a) := rfl
lemma restrictAdditiveHull_inner {x y : A.Obj} (f : M.carrier (A.toAdditiveHull.obj y))
    (e : M.carrier (A.toAdditiveHull.obj x)) :
    M.restrictAdditiveHull.inner (x := x) (y := y) f e = addHom00 (M.inner f e) := rfl
end
end RightHilbertModule

section
variable {A : CStarCategory.{u, v}} {E F : RightHilbertModule A}
lemma endMatrixToOp_gramMatrix_le (T : AdjointableOp E F) (xs : List A.Obj)
    (u : AdditiveHullSpace E.toLargeRightHilbertModule xs) :
    endMatrixToOp A xs (F.gramMatrix xs fun i ↦ T.app (xs.get i) (u.toFun i)) ≤
      (‖T‖ ^ 2) • endMatrixToOp A xs (E.gramMatrix xs u.toFun) := by
  rw [← sub_nonneg, AdjointableOp.nonneg_iff_inner_nonneg]; intro y f
  let g : ∀ i, A.Hom y (xs.get i) := fun i ↦ (f : DirectSumSpace (repFam A xs) y).toFun i
  rw [← Complex.coe_smul (‖T‖ ^ 2), AdjointableOp.sub_app, sub_apply, AdjointableOp.smul_app,
    _root_.smul_apply, (repDS A xs).inner_sub_right, (repDS A xs).inner_smul_right, sub_nonneg]
  dsimp only [RightHilbertModule.gramMatrix]
  rw [E.toLargeRightHilbertModule.inner_endMatrixToOp_gramMatrix xs u.toFun y f,
    F.toLargeRightHilbertModule.inner_endMatrixToOp_gramMatrix xs _ y f]
  have hmap : (∑ i, F.act (T.app (xs.get i) (u.toFun i)) (g i)) =
      T.app y (∑ i, E.act (u.toFun i) (g i)) := by simp_rw [map_sum, T.map_act]
  exact (le_of_eq (congrArg₂ F.inner hmap hmap)).trans
    (AdjointableOp.inner_app_self_le_norm_sq_smul T y _)
lemma extendAdditiveHull_norm_map_le (T : AdjointableOp E F) (xs : List A.Obj)
    (u : AdditiveHullSpace E.toLargeRightHilbertModule xs) :
    ‖(⟨fun i ↦ T.app (xs.get i) (u.toFun i)⟩ :
        AdditiveHullSpace F.toLargeRightHilbertModule xs)‖ ≤ ‖T‖ * ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg T) (norm_nonneg u)) two_ne_zero).mp ?_
  rw [mul_pow, F.toLargeRightHilbertModule.extendAdditiveHull_norm_sq,
    E.toLargeRightHilbertModule.extendAdditiveHull_norm_sq, ← norm_endMatrixToOp A xs,
    ← norm_endMatrixToOp A xs]
  simpa only [RightHilbertModule.gramMatrix_def, norm_smul,
    Real.norm_of_nonneg (sq_nonneg ‖T‖)] using CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (endMatrixToOp_gramMatrix_le T xs u) (by
      rw [← map_zero (endMatrixToOp A xs),
        NonUnitalStarAlgHom.map_le_map_iff _ (endMatrixToOp_injective A xs)]
      exact F.gramMatrix_nonneg xs _)
/-- Component bounded linear extension of `T` to `AdditiveHullSpace`. -/
noncomputable def extendAppCLM (T : AdjointableOp E F) (xs : List A.Obj) :
    AdditiveHullSpace E.toLargeRightHilbertModule xs →L[ℂ]
      AdditiveHullSpace F.toLargeRightHilbertModule xs :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun i ↦ T.app (xs.get i) (u.toFun i)⟩
      map_add' := fun _ _ ↦ AdditiveHullSpace.ext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ AdditiveHullSpace.ext fun _ ↦ map_smul _ _ _ }
    ‖T‖ fun u ↦ extendAdditiveHull_norm_map_le T xs u
/-- Extension of an adjointable operator `T` from `A` to `A.additiveHull`. -/
noncomputable def extendOpFun (T : (A.hilbCategory).Hom E F) :
    (A.additiveHull.hilbCategory).Hom E.extendAdditiveHull F.extendAdditiveHull :=
  AdjointableOp.ofAdjoint
    (fun xs : A.additiveHull.Obj ↦ (extendAppCLM T xs :
      E.extendAdditiveHull.carrier xs →L[ℂ] F.extendAdditiveHull.carrier xs))
    (fun xs : A.additiveHull.Obj ↦ (extendAppCLM T.symm xs :
      F.extendAdditiveHull.carrier xs →L[ℂ] E.extendAdditiveHull.carrier xs))
    (fun {xs ys} f e ↦ AdditiveHullHom.ext (funext fun j ↦ funext fun i ↦ by
      let xsL : List A.Obj := xs; let ysL : List A.Obj := ys
      let f' : AdditiveHullSpace E.toLargeRightHilbertModule ysL := f
      let e' : AdditiveHullSpace F.toLargeRightHilbertModule xsL := e
      change F.inner (T.app (ysL.get j) (f'.toFun j)) (e'.toFun i) =
        E.inner (f'.toFun j) (T.symm.app (xsL.get i) (e'.toFun i))
      rw [AdjointableOp.symm_app]; exact T.isAdjoint _ _))
    ⟨‖T‖, fun xs ↦ let xsL : List A.Obj := xs
      ContinuousLinearMap.opNorm_le_bound (extendAppCLM T xsL) (norm_nonneg T)
        fun u ↦ extendAdditiveHull_norm_map_le T xsL u⟩
lemma extendOpFun_app_toFun (T : (A.hilbCategory).Hom E F) (xs : List A.Obj)
    (u : AdditiveHullSpace E.toLargeRightHilbertModule xs) (i : Fin xs.length) :
    ((extendOpFun T).app xs u : AdditiveHullSpace F.toLargeRightHilbertModule xs).toFun i =
      T.app (xs.get i) (u.toFun i) :=
  congrArg (fun g : AdditiveHullSpace E.toLargeRightHilbertModule xs →L[ℂ]
      AdditiveHullSpace F.toLargeRightHilbertModule xs ↦ (g u).toFun i)
    (AdjointableOp.ofAdjoint_app (E := E.extendAdditiveHull) (F := F.extendAdditiveHull) xs)
lemma extendOpFun_adj_toFun (T : (A.hilbCategory).Hom E F) (xs : List A.Obj)
    (v : AdditiveHullSpace F.toLargeRightHilbertModule xs) (i : Fin xs.length) :
    ((extendOpFun T).adj xs v : AdditiveHullSpace E.toLargeRightHilbertModule xs).toFun i =
      T.adj (xs.get i) (v.toFun i) :=
  (congrArg (fun g : AdditiveHullSpace F.toLargeRightHilbertModule xs →L[ℂ]
      AdditiveHullSpace E.toLargeRightHilbertModule xs ↦ (g v).toFun i)
    (AdjointableOp.ofAdjoint_adj (E := E.extendAdditiveHull) (F := F.extendAdditiveHull) xs)).trans
    (AdjointableOp.symm_app T (xs.get i) (v.toFun i))
end
/-- Functor `Hilb(A) → Hilb(A_⊕)` extending right Hilbert modules and operators along
`A ↪ A.additiveHull` (`\label{prop:csc-module-additive-extension}`,
`\label{extensionequivalence}`). -/
noncomputable def extendAdditiveHullHilbFunctor (A : CStarCategory.{u, v}) :
    CStarFunctor A.hilbCategory A.additiveHull.hilbCategory where
  obj E := E.extendAdditiveHull; map T := extendOpFun T
  map_add {E F} T₁ T₂ := AdjointableOp.ext fun xs u ↦ AdditiveHullSpace.ext fun i ↦
    let xsL : List A.Obj := xs; let u' : AdditiveHullSpace E.toLargeRightHilbertModule xsL := u
    (extendOpFun_app_toFun (T₁ + T₂) xsL u' i).trans <|
      (congrArg (· (u'.toFun i)) (AdjointableOp.add_app T₁ T₂ (xsL.get i))).trans <|
      (congrArg₂ (· + ·) (extendOpFun_app_toFun T₁ xsL u' i).symm
        (extendOpFun_app_toFun T₂ xsL u' i).symm).trans
        (congrArg (fun z : AdditiveHullSpace F.toLargeRightHilbertModule xsL ↦ z.toFun i)
          (congrArg (· u) (AdjointableOp.add_app (extendOpFun T₁) (extendOpFun T₂) xs))).symm
  map_smul {E _F} c T := AdjointableOp.ext fun xs u ↦ AdditiveHullSpace.ext fun i ↦
    let xsL : List A.Obj := xs; let u' : AdditiveHullSpace E.toLargeRightHilbertModule xsL := u
    (extendOpFun_app_toFun (c • T) xsL u' i).trans <|
      (congrArg (· (u'.toFun i)) (AdjointableOp.smul_app c T (xsL.get i))).trans <|
      (congrArg (c • ·) (extendOpFun_app_toFun T xsL u' i).symm).trans
        (congrArg (fun z : AdditiveHullSpace _ xsL ↦ z.toFun i)
          (congrArg (· u) (AdjointableOp.smul_app c (extendOpFun T) xs))).symm
  map_comp {E _F G} S T := AdjointableOp.ext fun xs u ↦ AdditiveHullSpace.ext fun i ↦
    let xsL : List A.Obj := xs; let u' : AdditiveHullSpace E.toLargeRightHilbertModule xsL := u
    (extendOpFun_app_toFun (S.comp T) xsL u' i).trans <|
      (AdjointableOp.comp_app S T (xsL.get i) (u'.toFun i)).trans <|
      (congrArg (S.app (xsL.get i)) (extendOpFun_app_toFun T xsL u' i)).symm.trans <|
      (extendOpFun_app_toFun S xsL ((extendOpFun T).app xsL u') i).symm.trans
        (congrArg (fun z : AdditiveHullSpace G.toLargeRightHilbertModule xsL ↦ z.toFun i)
          (AdjointableOp.comp_app (extendOpFun S) (extendOpFun T) xs u)).symm
  map_starHom {E F} T := AdjointableOp.ext fun xs u ↦ AdditiveHullSpace.ext fun i ↦
    let xsL : List A.Obj := xs; let u' : AdditiveHullSpace F.toLargeRightHilbertModule xsL := u
    (extendOpFun_app_toFun T.symm xsL u' i).trans <|
      (AdjointableOp.symm_app T (xsL.get i) (u'.toFun i)).trans <|
      (extendOpFun_adj_toFun T xsL u' i).symm.trans
        (congrArg (fun z : AdditiveHullSpace E.toLargeRightHilbertModule xsL ↦ z.toFun i)
          (AdjointableOp.symm_app (extendOpFun T) xs u)).symm
@[simp, grind =] lemma extendAdditiveHullHilbFunctor_obj (A : CStarCategory.{u, v})
    (E : RightHilbertModule A) :
    (extendAdditiveHullHilbFunctor A).obj E = E.extendAdditiveHull := rfl
lemma extendAdditiveHullHilbFunctor_map_app_toFun (A : CStarCategory.{u, v})
    {E F : RightHilbertModule A} (T : (A.hilbCategory).Hom E F) (xs : List A.Obj)
    (u : AdditiveHullSpace E.toLargeRightHilbertModule xs) (i : Fin xs.length) :
    (((extendAdditiveHullHilbFunctor A).map T).app xs u :
      AdditiveHullSpace F.toLargeRightHilbertModule xs).toFun i =
      T.app (xs.get i) (u.toFun i) := extendOpFun_app_toFun T xs u i
lemma extendAdditiveHullHilbFunctor_isUnital (A : CStarCategory.{u, v}) :
    (extendAdditiveHullHilbFunctor A).IsUnitalFunctor := fun E ↦ AdjointableOp.ext fun xs u ↦ by
  let xsL : List A.Obj := xs; let u' : AdditiveHullSpace E.toLargeRightHilbertModule xsL := u
  exact AdditiveHullSpace.ext fun i ↦ (extendOpFun_app_toFun (AdjointableOp.id E) xsL u' i).trans
    ((AdjointableOp.id_app (E := E) (x := xsL.get i) (u'.toFun i)).trans
      (congrArg (fun z : AdditiveHullSpace E.toLargeRightHilbertModule xsL ↦ z.toFun i)
        (AdjointableOp.id_app (E := E.extendAdditiveHull) (x := xs) u)).symm)

section
variable {A : CStarCategory.{u, v}} {M N : RightHilbertModule A.additiveHull}
/-- Restriction of an adjointable operator `S` from `A.additiveHull` to `A`. -/
noncomputable def restrictOpFun (S : (A.additiveHull.hilbCategory).Hom M N) :
    (A.hilbCategory).Hom M.restrictAdditiveHull N.restrictAdditiveHull :=
  AdjointableOp.ofAdjoint
    (fun x ↦ (S.app (A.toAdditiveHull.obj x) :
      M.restrictAdditiveHull.carrier x →L[ℂ] N.restrictAdditiveHull.carrier x))
    (fun x ↦ (S.adj (A.toAdditiveHull.obj x) :
      N.restrictAdditiveHull.carrier x →L[ℂ] M.restrictAdditiveHull.carrier x))
    (fun {_ _} f e ↦ congrArg addHom00 (S.isAdjoint f e))
    (let ⟨C, hC⟩ := S.bdd; ⟨C, fun x ↦ hC (A.toAdditiveHull.obj x)⟩)
lemma restrictOpFun_app_apply (S : (A.additiveHull.hilbCategory).Hom M N) (x : A.Obj)
    (e : M.restrictAdditiveHull.carrier x) :
    (restrictOpFun S).app x e = S.app (A.toAdditiveHull.obj x) e :=
  congrArg (· e) (AdjointableOp.ofAdjoint_app
    (E := M.restrictAdditiveHull) (F := N.restrictAdditiveHull) x)
lemma restrictOpFun_adj_apply (S : (A.additiveHull.hilbCategory).Hom M N) (x : A.Obj)
    (e : N.restrictAdditiveHull.carrier x) :
    (restrictOpFun S).adj x e = S.adj (A.toAdditiveHull.obj x) e :=
  congrArg (· e) (AdjointableOp.ofAdjoint_adj
    (E := M.restrictAdditiveHull) (F := N.restrictAdditiveHull) x)
end
/-- Functor `Hilb(A_⊕) → Hilb(A)` restricting right Hilbert modules and adjointable operators
along `A ↪ A.additiveHull` (`\label{prop:csc-module-additive-extension}`,
`\label{extensionequivalence}`). -/
noncomputable def restrictAdditiveHullHilbFunctor (A : CStarCategory.{u, v}) :
    CStarFunctor A.additiveHull.hilbCategory A.hilbCategory where
  obj M := M.restrictAdditiveHull; map S := restrictOpFun S
  map_add {M _N} S₁ S₂ := AdjointableOp.ext fun x e ↦
    let e' : M.carrier (A.toAdditiveHull.obj x) := e
    (restrictOpFun_app_apply (S₁ + S₂) x e).trans <|
      (congrArg (· e') (AdjointableOp.add_app S₁ S₂ (A.toAdditiveHull.obj x))).trans <|
      (congrArg₂ (· + ·) (restrictOpFun_app_apply S₁ x e).symm
        (restrictOpFun_app_apply S₂ x e).symm).trans
        (congrArg (· e) (AdjointableOp.add_app (restrictOpFun S₁) (restrictOpFun S₂) x)).symm
  map_smul {M _N} c S := AdjointableOp.ext fun x e ↦
    let e' : M.carrier (A.toAdditiveHull.obj x) := e
    (restrictOpFun_app_apply (c • S) x e).trans <|
      (congrArg (· e') (AdjointableOp.smul_app c S (A.toAdditiveHull.obj x))).trans <|
      (congrArg (c • ·) (restrictOpFun_app_apply S x e).symm).trans
        (congrArg (· e) (AdjointableOp.smul_app c (restrictOpFun S) x)).symm
  map_comp {M _N _P} S T := AdjointableOp.ext fun x e ↦
    let e' : M.carrier (A.toAdditiveHull.obj x) := e
    (restrictOpFun_app_apply (S.comp T) x e).trans <|
      (AdjointableOp.comp_app S T (A.toAdditiveHull.obj x) e').trans <|
      (congrArg (S.app (A.toAdditiveHull.obj x)) (restrictOpFun_app_apply T x e).symm).trans <|
      (restrictOpFun_app_apply S x ((restrictOpFun T).app x e)).symm.trans
        (AdjointableOp.comp_app (restrictOpFun S) (restrictOpFun T) x e).symm
  map_starHom {_M N} S := AdjointableOp.ext fun x e ↦
    let e' : N.carrier (A.toAdditiveHull.obj x) := e
    (restrictOpFun_app_apply S.symm x e).trans <|
      (AdjointableOp.symm_app S (A.toAdditiveHull.obj x) e').trans <|
      (restrictOpFun_adj_apply S x e).symm.trans
        (AdjointableOp.symm_app (restrictOpFun S) x e).symm
@[simp, grind =] lemma restrictAdditiveHullHilbFunctor_obj (A : CStarCategory.{u, v})
    (M : RightHilbertModule A.additiveHull) :
    (restrictAdditiveHullHilbFunctor A).obj M = M.restrictAdditiveHull := rfl
lemma restrictAdditiveHullHilbFunctor_map_app_apply (A : CStarCategory.{u, v})
    {M N : RightHilbertModule A.additiveHull} (S : (A.additiveHull.hilbCategory).Hom M N)
    (x : A.Obj) (e : M.restrictAdditiveHull.carrier x) :
    ((restrictAdditiveHullHilbFunctor A).map S).app x e = S.app (A.toAdditiveHull.obj x) e :=
  restrictOpFun_app_apply S x e
lemma restrictAdditiveHullHilbFunctor_isUnital (A : CStarCategory.{u, v}) :
    (restrictAdditiveHullHilbFunctor A).IsUnitalFunctor := fun M ↦ AdjointableOp.ext fun x e ↦
  (restrictOpFun_app_apply (AdjointableOp.id M) x e).trans <|
    (AdjointableOp.id_app (E := M) (x := A.toAdditiveHull.obj x) e).trans
      (AdjointableOp.id_app (E := M.restrictAdditiveHull) (x := x) e).symm

section
variable {A : CStarCategory.{u, v}}
private lemma approxUnit_neBot {A : CStarCategory.{u, v}} (x : A.Obj) :
    (CStarAlgebra.approximateUnit (A.Hom x x)).NeBot :=
  (CStarAlgebra.increasingApproximateUnit (A.Hom x x)).toIsApproximateUnit.neBot
lemma norm_singleRowHom_le (xs : List A.Obj) (k : Fin xs.length)
    (a : A.Hom (xs.get k) (xs.get k)) :
    ‖RightHilbertModule.singleRowHom xs k a‖ ≤ ‖a‖ := by
  refine (AdditiveHullHom.norm_le_sum_norm_entry _).trans_eq ?_
  rw [fin1_univ, Finset.sum_singleton, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
    fun i _ hik ↦ by rw [RightHilbertModule.singleRowHom_entry_ne xs hik, norm_zero],
    RightHilbertModule.singleRowHom_entry_same]; rfl
/-- Continuous linear map wrapping `RightHilbertModule.singleRowHom`. -/
noncomputable def singleRowHomCLM (xs : List A.Obj) (k : Fin xs.length) :
    A.Hom (xs.get k) (xs.get k) →L[ℂ] AdditiveHullHom A xs [xs.get k] :=
  LinearMap.mkContinuous
    { toFun := RightHilbertModule.singleRowHom xs k
      map_add' := fun _ _ ↦ by ext r i; by_cases hi : i = k <;>
        simp [RightHilbertModule.singleRowHom, hi]
      map_smul' := fun _ _ ↦ by ext r i; by_cases hi : i = k <;>
        simp [RightHilbertModule.singleRowHom, hi] }
    1 fun a ↦ (norm_singleRowHom_le xs k a).trans_eq (one_mul _).symm
lemma toAdditiveHull_comp_singleRowHom (xs : List A.Obj) (k : Fin xs.length)
    (a b : A.Hom (xs.get k) (xs.get k)) :
    AdditiveHullHom.comp A (RightHilbertModule.toAddHom a)
        (RightHilbertModule.singleRowHom xs k b) =
      RightHilbertModule.singleRowHom xs k (A.comp a b) := by
  ext r i; rw [AdditiveHullHom.comp_entry, fin1_univ, Finset.sum_singleton]
  by_cases hi : i = k
  · subst hi; simp only [RightHilbertModule.singleRowHom_entry_same, RightHilbertModule.toAddHom,
      toAdditiveHull_map_entry]; rw [Fin.eq_zero r]; rfl
  · simp only [RightHilbertModule.singleRowHom_entry_ne xs hi, A.comp_zero]
lemma tendsto_comp_singleRowAddHom (xs : List A.Obj) (k : Fin xs.length)
    (a : A.Hom (xs.get k) (xs.get k)) :
    Tendsto (fun u ↦ AdditiveHullHom.comp A (RightHilbertModule.toAddHom a)
        (RightHilbertModule.singleRowHom xs k u))
      (CStarAlgebra.approximateUnit (A.Hom (xs.get k) (xs.get k)))
      (𝓝 (RightHilbertModule.singleRowHom xs k a)) :=
  ((singleRowHomCLM xs k).continuous.tendsto a |>.comp (A.tendsto_comp_approxUnit_right a
    (CStarAlgebra.increasingApproximateUnit _).toIsApproximateUnit)).congr
    fun u ↦ (toAdditiveHull_comp_singleRowHom xs k a u).symm
/-- Canonical coordinate inclusion `M.carrier [xs.get k] → M.carrier xs`. -/
noncomputable def embedCoord (M : RightHilbertModule A.additiveHull) (xs : A.additiveHull.Obj)
    (k : Fin (xs : List A.Obj).length)
    (m : M.restrictAdditiveHull.carrier ((xs : List A.Obj).get k)) : M.carrier xs :=
  let h := M.restrictAdditiveHull.exists_act_eq m
  M.act (h.choose : M.carrier (A.toAdditiveHull.obj ((xs : List A.Obj).get k)))
    (RightHilbertModule.singleRowHom xs k h.choose_spec.choose :
      A.additiveHull.Hom xs (A.toAdditiveHull.obj ((xs : List A.Obj).get k)))
lemma tendsto_embedCoord (M : RightHilbertModule A.additiveHull) (xs : A.additiveHull.Obj)
    (k : Fin (xs : List A.Obj).length)
    (m : M.restrictAdditiveHull.carrier ((xs : List A.Obj).get k)) :
    Tendsto (fun u ↦ M.act (m : M.carrier (A.toAdditiveHull.obj ((xs : List A.Obj).get k)))
        (RightHilbertModule.singleRowHom xs k u :
          A.additiveHull.Hom xs (A.toAdditiveHull.obj ((xs : List A.Obj).get k))))
      (CStarAlgebra.approximateUnit (A.Hom ((xs : List A.Obj).get k) ((xs : List A.Obj).get k)))
      (𝓝 (embedCoord M xs k m)) := by
  let h := M.restrictAdditiveHull.exists_act_eq m
  let xsL : List A.Obj := xs; let yA : A.additiveHull.Obj := A.toAdditiveHull.obj (xsL.get k)
  exact ((M.toLargeRightHilbertModule.actCLM (x := xs) (y := yA) h.choose).continuous.tendsto _
      |>.comp (tendsto_comp_singleRowAddHom xsL k h.choose_spec.choose)).congr fun u ↦
    ((congrArg (fun z : M.carrier yA ↦ M.act z (RightHilbertModule.singleRowHom xsL k u :
      A.additiveHull.Hom xs yA)) h.choose_spec.choose_spec).symm.trans
      (M.act_comp (h.choose : M.carrier yA) (A.toAdditiveHull.map h.choose_spec.choose) _)).symm
lemma embedCoord_act (M : RightHilbertModule A.additiveHull) (xs : A.additiveHull.Obj)
    (k : Fin (xs : List A.Obj).length)
    (n : M.restrictAdditiveHull.carrier ((xs : List A.Obj).get k))
    (a : A.Hom ((xs : List A.Obj).get k) ((xs : List A.Obj).get k)) :
    embedCoord M xs k (M.restrictAdditiveHull.act n a) =
      M.act (n : M.carrier (A.toAdditiveHull.obj ((xs : List A.Obj).get k)))
        (RightHilbertModule.singleRowHom xs k a :
          A.additiveHull.Hom xs (A.toAdditiveHull.obj ((xs : List A.Obj).get k))) := by
  let xsL : List A.Obj := xs; let yA : A.additiveHull.Obj := A.toAdditiveHull.obj (xsL.get k)
  have := approxUnit_neBot (xsL.get k)
  exact tendsto_nhds_unique (tendsto_embedCoord M xs k _)
    (((M.toLargeRightHilbertModule.actCLM (x := xs) (y := yA) n).continuous.tendsto _
      |>.comp (tendsto_comp_singleRowAddHom xsL k a)).congr fun _ ↦
      (M.act_comp (n : M.carrier yA) (A.toAdditiveHull.map a) _).symm)
lemma embedCoord_add (M : RightHilbertModule A.additiveHull) (xs : A.additiveHull.Obj)
    (k : Fin (xs : List A.Obj).length)
    (m₁ m₂ : M.restrictAdditiveHull.carrier ((xs : List A.Obj).get k)) :
    embedCoord M xs k (m₁ + m₂) = embedCoord M xs k m₁ + embedCoord M xs k m₂ := by
  have := approxUnit_neBot ((xs : List A.Obj).get k)
  exact tendsto_nhds_unique (tendsto_embedCoord M xs k (m₁ + m₂))
    (((tendsto_embedCoord M xs k m₁).add (tendsto_embedCoord M xs k m₂)).congr fun _ ↦
      (M.act_add_left (m₁ : M.carrier (A.toAdditiveHull.obj ((xs : List A.Obj).get k)))
        m₂ _).symm)
lemma embedCoord_smul (M : RightHilbertModule A.additiveHull) (xs : A.additiveHull.Obj)
    (k : Fin (xs : List A.Obj).length) (c : ℂ)
    (m : M.restrictAdditiveHull.carrier ((xs : List A.Obj).get k)) :
    embedCoord M xs k (c • m) = c • embedCoord M xs k m := by
  have := approxUnit_neBot ((xs : List A.Obj).get k)
  exact tendsto_nhds_unique (tendsto_embedCoord M xs k (c • m))
    (((tendsto_embedCoord M xs k m).const_smul c).congr fun _ ↦
      (M.act_smul_left c (m : M.carrier (A.toAdditiveHull.obj ((xs : List A.Obj).get k))) _).symm)
private lemma inner_embedCoord_entry (M : RightHilbertModule A.additiveHull)
    {xs ys : A.additiveHull.Obj} (j' j : Fin (ys : List A.Obj).length)
    (i' i : Fin (xs : List A.Obj).length)
    (m' : M.restrictAdditiveHull.carrier ((ys : List A.Obj).get j'))
    (m : M.restrictAdditiveHull.carrier ((xs : List A.Obj).get i')) :
    ((M.inner (embedCoord M ys j' m') (embedCoord M xs i' m) : AdditiveHullHom A xs ys)).entry j
        i =
      if hj : j = j' then if hi : i = i' then
        AdditiveHullHom.castHom (congrArg (xs : List A.Obj).get hi.symm)
          (congrArg (ys : List A.Obj).get hj.symm) (M.restrictAdditiveHull.inner m' m)
        else 0 else 0 := by
  classical
  let xsL : List A.Obj := xs; let ysL : List A.Obj := ys
  obtain ⟨n', b', rfl⟩ := M.restrictAdditiveHull.exists_act_eq m'
  obtain ⟨n, b, rfl⟩ := M.restrictAdditiveHull.exists_act_eq m
  let n'M : M.carrier (A.toAdditiveHull.obj (ysL.get j')) := n'
  let nM : M.carrier (A.toAdditiveHull.obj (xsL.get i')) := n
  let mn : AdditiveHullHom A [xsL.get i'] [ysL.get j'] := M.inner n'M nM
  have h3 := congrArg (fun H : AdditiveHullHom A xsL ysL ↦ H.entry j i) <|
    (congrArg₂ M.inner (embedCoord_act M ys j' n' b') (embedCoord_act M xs i' n b)).trans <|
    (M.inner_act_left n'M _ (RightHilbertModule.singleRowHom ysL j' b' :
      A.additiveHull.Hom ys (A.toAdditiveHull.obj (ysL.get j')))).trans
    (congrArg (A.additiveHull.comp _) (M.inner_act_right n'M nM _))
  change ((M.inner (embedCoord M ys j' (M.restrictAdditiveHull.act n' b'))
      (embedCoord M xs i' (M.restrictAdditiveHull.act n b)) : AdditiveHullHom A xsL ysL)).entry
      j i = _
  rw [h3]; change (AdditiveHullHom.comp A
      (AdditiveHullHom.starHom A (RightHilbertModule.singleRowHom ysL j' b'))
      (AdditiveHullHom.comp A mn (RightHilbertModule.singleRowHom xsL i' b))).entry j i = _
  rw [AdditiveHullHom.comp_entry, fin1_univ, Finset.sum_singleton, AdditiveHullHom.comp_entry,
    AdditiveHullHom.starHom_entry, fin1_univ, Finset.sum_singleton]
  by_cases hj : j = j'
  · subst hj; by_cases hi : i = i'
    · subst hi; simp only [RightHilbertModule.singleRowHom_entry_same, ↓reduceDIte]
      change A.comp (A.starHom b') (A.comp (mn.entry (0 : Fin 1) (0 : Fin 1)) b) =
        M.restrictAdditiveHull.inner (M.restrictAdditiveHull.act n' b')
          (M.restrictAdditiveHull.act n b)
      rw [M.restrictAdditiveHull.inner_act_left, M.restrictAdditiveHull.inner_act_right]; rfl
    · simp only [RightHilbertModule.singleRowHom_entry_ne xsL hi, hi, ↓reduceDIte, A.comp_zero]
  · simp only [RightHilbertModule.singleRowHom_entry_ne ysL hj, hj, ↓reduceDIte,
      A.starHom_zero, A.zero_comp]
/-- Component map of the counit `(M|_A)_⊕ → M`. -/
noncomputable def counitMap (M : RightHilbertModule A.additiveHull) (xs : A.additiveHull.Obj)
    (u : M.restrictAdditiveHull.extendAdditiveHull.carrier xs) : M.carrier xs :=
  ∑ i : Fin (xs : List A.Obj).length, embedCoord M xs i
    ((u : AdditiveHullSpace M.restrictAdditiveHull.toLargeRightHilbertModule xs).toFun i)
lemma counitMap_inner (M : RightHilbertModule A.additiveHull) {xs ys : A.additiveHull.Obj}
    (f : M.restrictAdditiveHull.extendAdditiveHull.carrier ys)
    (e : M.restrictAdditiveHull.extendAdditiveHull.carrier xs) :
    M.inner (counitMap M ys f) (counitMap M xs e) =
      M.restrictAdditiveHull.extendAdditiveHull.inner f e := by
  classical
  let xsL : List A.Obj := xs; let ysL : List A.Obj := ys
  let f' : AdditiveHullSpace M.restrictAdditiveHull.toLargeRightHilbertModule ysL := f
  let e' : AdditiveHullSpace M.restrictAdditiveHull.toLargeRightHilbertModule xsL := e
  refine AdditiveHullHom.ext (funext fun j ↦ funext fun i ↦ ?_)
  let Fterm : Fin ysL.length → M.carrier ys := fun j' ↦ embedCoord M ys j' (f'.toFun j')
  let Eterm : Fin xsL.length → M.carrier xs := fun i' ↦ embedCoord M xs i' (e'.toFun i')
  have hL : (M.inner (∑ j', Fterm j') (∑ i', Eterm i') : AdditiveHullHom A xsL ysL).entry j i =
      ∑ j', ((M.inner (Fterm j') (∑ i', Eterm i') : A.additiveHull.Hom xs ys) :
        AdditiveHullHom A xsL ysL).entry j i :=
    (congrArg (fun H : AdditiveHullHom A xsL ysL ↦ H.entry j i)
      (M.inner_sum_left Finset.univ Fterm _)).trans (AdditiveHullHom.sum_entry Finset.univ _ j i)
  have hR (j') : ((M.inner (Fterm j') (∑ i', Eterm i') : A.additiveHull.Hom xs ys) :
        AdditiveHullHom A xsL ysL).entry j i =
      ∑ i', ((M.inner (Fterm j') (Eterm i') : A.additiveHull.Hom xs ys) :
        AdditiveHullHom A xsL ysL).entry j i :=
    (congrArg (fun H : AdditiveHullHom A xsL ysL ↦ H.entry j i)
      (M.inner_sum_right Finset.univ (Fterm j') Eterm)).trans
      (AdditiveHullHom.sum_entry Finset.univ _ j i)
  have hij := fun j' i' ↦ inner_embedCoord_entry M j' j i' i (f'.toFun j') (e'.toFun i')
  refine hL.trans ?_
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun j' _ hjj' ↦ by
      rw [hR j']; exact Finset.sum_eq_zero fun i' _ ↦ by rw [hij j' i']; simp [Ne.symm hjj'],
    hR j, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun i' _ hii' ↦ by
      rw [hij j i']; simp [Ne.symm hii'], hij j i]
  simp only [↓reduceDIte, AdditiveHullHom.castHom_rfl]; rfl
lemma counitMap_surjective (M : RightHilbertModule A.additiveHull) (xs : A.additiveHull.Obj) :
    Function.Surjective (counitMap M xs) := by
  let xsL : List A.Obj := xs; let E := M.restrictAdditiveHull.extendAdditiveHull
  let L : E.carrier xs →ₗᵢ[ℂ] M.carrier xs :=
    { toFun := counitMap M xs
      map_add' := fun _ _ ↦ (Finset.sum_congr rfl fun i _ ↦
        embedCoord_add M xs i _ _).trans Finset.sum_add_distrib
      map_smul' := fun c _ ↦ (Finset.sum_congr rfl fun i _ ↦
        embedCoord_smul M xs i c _).trans Finset.smul_sum.symm
      norm_map' := fun u ↦ by
        rw [M.norm_eq_sqrt_norm_inner, E.norm_eq_sqrt_norm_inner]
        exact congrArg (fun H ↦ √‖H‖) (counitMap_inner M u u) }
  have hclosed : IsClosed (Set.range (counitMap M xs)) :=
    ((completeSpace_iff_isComplete_range L.isometry.isUniformInducing).mp inferInstance).isClosed
  intro w; obtain ⟨w', F, rfl⟩ := M.exists_act_eq w; let F' : AdditiveHullHom A xsL xsL := F
  let colVec (i : Fin xsL.length) : AdditiveHullHom A [xsL.get i] xsL :=
    ⟨fun j r ↦ AdditiveHullHom.castHom (by simp [Fin.eq_zero r]) rfl (F'.entry j i)⟩
  let l (i : Fin xsL.length) := CStarAlgebra.approximateUnit (A.Hom (xsL.get i) (xsL.get i))
  have hl : ∀ i, (l i).IsApproximateUnit := fun i ↦
    (CStarAlgebra.increasingApproximateUnit _).toIsApproximateUnit
  have : (Filter.pi l).NeBot := Filter.pi_neBot.mpr fun i ↦ (hl i).neBot
  let approxF (u : ∀ i : Fin xsL.length, A.Hom (xsL.get i) (xsL.get i)) :
      AdditiveHullHom A xsL xsL :=
    ∑ i, AdditiveHullHom.comp A (colVec i) (RightHilbertModule.singleRowHom xsL i (u i))
  have h_entry : ∀ u j k, (approxF u).entry j k = A.comp (F'.entry j k) (u k) := fun u j k ↦ by
    rw [AdditiveHullHom.sum_entry,
      Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun i _ hik ↦ by
        rw [AdditiveHullHom.comp_entry, fin1_univ, Finset.sum_singleton,
          RightHilbertModule.singleRowHom_entry_ne xsL hik.symm, A.comp_zero],
      AdditiveHullHom.comp_entry, fin1_univ, Finset.sum_singleton,
      RightHilbertModule.singleRowHom_entry_same]; rfl
  have hF_lim : Tendsto approxF (Filter.pi l) (𝓝 F') := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun u ↦
      (AdditiveHullHom.norm_le_sum_norm_entry (approxF u - F')).trans_eq
        (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [AdditiveHullHom.sub_entry, h_entry])) ?_
    rw [show (0 : ℝ) = ∑ _j : Fin xsL.length, ∑ _k : Fin xsL.length, (0 : ℝ) by simp]
    exact tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun k _ ↦
      (tendsto_iff_norm_sub_tendsto_zero.mp (A.tendsto_comp_approxUnit_right
        (F'.entry j k) (hl k))).comp (Filter.tendsto_eval_pi l k)
  refine hclosed.mem_of_tendsto
    (((M.toLargeRightHilbertModule.actCLM (x := xs) (y := xs) w').continuous.tendsto F').comp
      hF_lim) (Eventually.of_forall fun u ↦ ?_)
  let colVecA (i : Fin xsL.length) : A.additiveHull.Hom (A.toAdditiveHull.obj (xsL.get i)) xs :=
    colVec i
  refine ⟨(⟨fun i ↦ M.act (M.act w' (colVecA i)) (A.toAdditiveHull.map (u i))⟩ :
    AdditiveHullSpace M.restrictAdditiveHull.toLargeRightHilbertModule xsL), ?_⟩
  let approxFA : Fin xsL.length → A.additiveHull.Hom xs xs :=
    fun i ↦ A.additiveHull.comp (colVecA i) (RightHilbertModule.singleRowHom xsL i (u i))
  exact (Finset.sum_congr rfl fun i _ ↦ (embedCoord_act M xs i _ (u i)).trans
    (M.act_comp w' _ _)).trans ((M.toLargeRightHilbertModule.act_sum_right Finset.univ w'
      approxFA).symm.trans (congrArg (M.act w') (rfl : ∑ i, approxFA i = approxF u)))
/-- Component map of the unit `E → (E_⊕)|_A`. -/
def unitMap (E : RightHilbertModule A) (x : A.Obj) (v : E.carrier x) :
    E.extendAdditiveHull.restrictAdditiveHull.carrier x :=
  RightHilbertModule.singletonVec E.toLargeRightHilbertModule x v
lemma unitMap_surjective (E : RightHilbertModule A) (x : A.Obj) :
    Function.Surjective (unitMap E x) := fun u ↦ by
  let u' : AdditiveHullSpace E.toLargeRightHilbertModule [x] := u
  exact ⟨u'.toFun ⟨0, by simp⟩, AdditiveHullSpace.ext fun k ↦ by rw [Fin.eq_zero k]; rfl⟩
lemma unitMap_inner (E : RightHilbertModule A) {x y : A.Obj} (f : E.carrier y) (e : E.carrier x) :
    E.extendAdditiveHull.restrictAdditiveHull.inner (unitMap E y f) (unitMap E x e) =
      E.inner f e := rfl
end
/-- Unitary equivalence `Hilb(A) ≃ᵤ Hilb(A_⊕)` between categories of right Hilbert modules
`A` and its intrinsic additive hull `A.additiveHull` (`\label{prop:csc-module-additive-extension}`,
`\label{extensionequivalence}`). -/
noncomputable def hilbAdditiveHullEquiv (A : CStarCategory.{u, v}) :
    UnitaryEquivalence A.hilbCategory A.additiveHull.hilbCategory where
  functor := extendAdditiveHullHilbFunctor A; inverse := restrictAdditiveHullHilbFunctor A
  isUnital_functor := extendAdditiveHullHilbFunctor_isUnital A
  isUnital_inverse := restrictAdditiveHullHilbFunctor_isUnital A
  unitIso E := AdjointableOp.unitaryIsoOfSurjectiveInnerPreserving (E := E)
    (F := E.extendAdditiveHull.restrictAdditiveHull) (unitMap E) (unitMap_surjective E)
    (unitMap_inner E)
  unitIso_naturality {E F} T := AdjointableOp.ext fun x v ↦ AdditiveHullSpace.ext fun k ↦ by
    have hL := congrArg (fun z : F.extendAdditiveHull.restrictAdditiveHull.carrier x ↦
        (z : AdditiveHullSpace F.toLargeRightHilbertModule [x]).toFun k)
      ((AdjointableOp.comp_app _ T x v).trans <|
        AdjointableOp.unitaryIsoOfSurjectiveInnerPreserving_hom_app
          (unitMap F) (unitMap_surjective F) (unitMap_inner F) x (T.app x v))
    have hR3 := congrArg (fun z : E.extendAdditiveHull.restrictAdditiveHull.carrier x ↦
        (z : AdditiveHullSpace E.toLargeRightHilbertModule [x]).toFun k)
      (AdjointableOp.unitaryIsoOfSurjectiveInnerPreserving_hom_app
        (unitMap E) (unitMap_surjective E) (unitMap_inner E) x v)
    let ηE := (AdjointableOp.unitaryIsoOfSurjectiveInnerPreserving
      (unitMap E) (unitMap_surjective E) (unitMap_inner E)).hom
    have hR1 := congrArg (fun z : F.extendAdditiveHull.restrictAdditiveHull.carrier x ↦
        (z : AdditiveHullSpace F.toLargeRightHilbertModule [x]).toFun k)
      ((AdjointableOp.comp_app ((restrictAdditiveHullHilbFunctor A).map
        ((extendAdditiveHullHilbFunctor A).map T)) ηE x v).trans <|
        restrictAdditiveHullHilbFunctor_map_app_apply A
          ((extendAdditiveHullHilbFunctor A).map T) x (ηE.app x v))
    refine hL.trans (Eq.symm (hR1.trans ((extendAdditiveHullHilbFunctor_map_app_toFun A T [x]
      (ηE.app x v) k).trans (by rw [hR3, Fin.eq_zero k]; rfl))))
  counitIso M := AdjointableOp.unitaryIsoOfSurjectiveInnerPreserving
    (E := M.restrictAdditiveHull.extendAdditiveHull) (F := M)
    (counitMap M) (counitMap_surjective M) (counitMap_inner M)
  counitIso_naturality {M N} S := AdjointableOp.ext fun xs u ↦ by
    let xsL : List A.Obj := xs
    let u' : AdditiveHullSpace M.restrictAdditiveHull.toLargeRightHilbertModule xsL := u
    have hL := (AdjointableOp.comp_app _ ((extendAdditiveHullHilbFunctor A).map
      ((restrictAdditiveHullHilbFunctor A).map S)) xs u).trans <|
      AdjointableOp.unitaryIsoOfSurjectiveInnerPreserving_hom_app
        (counitMap N) (counitMap_surjective N) (counitMap_inner N) xs _
    have hR := (AdjointableOp.comp_app S _ xs u).trans <| congrArg (S.app xs) <|
      AdjointableOp.unitaryIsoOfSurjectiveInnerPreserving_hom_app
        (counitMap M) (counitMap_surjective M) (counitMap_inner M) xs u
    have hL2 : counitMap N xs (((extendAdditiveHullHilbFunctor A).map
        ((restrictAdditiveHullHilbFunctor A).map S)).app xs u) =
        ∑ i : Fin xsL.length, embedCoord N xs i
          (S.app (A.toAdditiveHull.obj (xsL.get i)) (u'.toFun i)) :=
      Finset.sum_congr rfl fun i _ ↦ congrArg (embedCoord N xs i)
        ((extendAdditiveHullHilbFunctor_map_app_toFun A
          ((restrictAdditiveHullHilbFunctor A).map S) xsL u' i).trans
          (restrictAdditiveHullHilbFunctor_map_app_apply A S (xsL.get i) (u'.toFun i)))
    refine hL.trans (hL2.trans ((Finset.sum_congr rfl fun i _ ↦ ?_).trans
      ((map_sum (S.app xs) _ _).symm.trans hR.symm)))
    have := approxUnit_neBot (xsL.get i)
    exact tendsto_nhds_unique
      (tendsto_embedCoord N xs i (S.app (A.toAdditiveHull.obj (xsL.get i)) (u'.toFun i)))
      (((S.app xs).continuous.tendsto _ |>.comp (tendsto_embedCoord M xs i (u'.toFun i))).congr
        fun _ ↦ S.map_act _ _)
end RestrictAndEquivalence

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses
/-- Positive `[Nontrivial]` witness: over `ofCStarAlgebra ℂ`, the 2×2 Gram matrix of `(1, 2)` in
`repModule` has nontrivial off-diagonal entry and is positive in `endMatrixAlgebra`, its
additive-hull extension has nontrivial fiber, and `Hilb(A) ≃ᵤ Hilb(A_⊕)` holds. -/
theorem gramMatrix_nonneg_complex_witness :
    let A := ofCStarAlgebra.{0, 0} ℂ; let x0 : A.Obj := PUnit.unit
    let E := A.repModule x0; let xs : List A.Obj := [x0, x0]
    let e : ∀ i : Fin xs.length, E.carrier (xs.get i) :=
      fun i ↦ if i = 0 then (1 : ℂ) else (2 : ℂ)
    Nontrivial (E.carrier x0) ∧ (E.gramMatrix xs e).entry 0 1 = (2 : ℂ) ∧
      0 ≤ E.gramMatrix xs e ∧
      Nontrivial (E.extendAdditiveHull.carrier (xs : A.additiveHull.Obj)) ∧
      Nonempty (UnitaryEquivalence A.hilbCategory A.additiveHull.hilbCategory) := by
  intro A x0 E xs e
  have hnt : Nontrivial (E.extendAdditiveHull.carrier (xs : A.additiveHull.Obj)) :=
    ⟨⟨(AdditiveHullSpace.single E.toLargeRightHilbertModule xs 0 (1 : ℂ) :
        AdditiveHullSpace E.toLargeRightHilbertModule xs),
      (0 : AdditiveHullSpace E.toLargeRightHilbertModule xs), fun h ↦ one_ne_zero
        (show (1 : ℂ) = 0 from
          congrArg (fun u : AdditiveHullSpace E.toLargeRightHilbertModule xs ↦ u.toFun 0) h)⟩⟩
  refine ⟨inferInstanceAs (Nontrivial ℂ), ?_, E.gramMatrix_nonneg xs e, hnt,
    ⟨hilbAdditiveHullEquiv A⟩⟩
  simp only [RightHilbertModule.gramMatrix_entry, e]
  change star (1 : ℂ) * (2 : ℂ) = 2; norm_num
/-- Negative `[Nontrivial]` witness: in the nontrivial 2×2 matrix $C^*$-algebra
`(ofCStarAlgebra ℂ).endMatrixAlgebra [(), ()]`, `diag(-1, 0)` is not positive. -/
theorem not_nonneg_endMatrix_complex_witness :
    let A := ofCStarAlgebra.{0, 0} ℂ; let x0 : A.Obj := PUnit.unit
    let xs : List A.Obj := [x0, x0]
    let M : A.endMatrixAlgebra xs := ⟨fun j i ↦ if j = 0 ∧ i = 0 then (-1 : ℂ) else 0⟩
    Nontrivial (A.endMatrixAlgebra xs) ∧ ¬ (0 ≤ M) := by
  intro A x0 xs M
  refine ⟨⟨⟨M, 0, fun h ↦ neg_ne_zero.mpr one_ne_zero (show (-1 : ℂ) = 0 from
    congrArg (fun N : A.endMatrixAlgebra xs ↦ N.entry 0 0) h)⟩⟩, fun hM ↦ ?_⟩
  rw [← NonUnitalStarAlgHom.map_le_map_iff (endMatrixToOp A xs) (endMatrixToOp_injective A xs),
    map_zero, AdjointableOp.nonneg_iff_inner_nonneg] at hM
  let u : (repDS A xs).carrier x0 := DirectSumSpace.single (repFam A xs) x0 0 (1 : ℂ)
  have hu := hM x0 u
  have h_eq : (repDS A xs).inner u ((endMatrixToOp A xs M).app x0 u) = (-1 : ℂ) := by
    let u' : DirectSumSpace (repFam A xs) x0 := u
    have h0 : u'.toFun 0 = (1 : ℂ) :=
      DirectSumSpace.single_apply_same (repFam A xs) x0 0 (1 : ℂ)
    have h1 : u'.toFun 1 = (0 : ℂ) :=
      DirectSumSpace.single_apply_ne (repFam A xs) x0 (by decide : (1 : Fin 2) ≠ 0) (1 : ℂ)
    change ∑ i : Fin 2, A.comp (A.starHom (u'.toFun i))
      (((endMatrixToOp A xs M).app x0 u : DirectSumSpace (repFam A xs) x0).toFun i) = (-1 : ℂ)
    rw [Fin.sum_univ_two, endMatrixToOp_app_toFun, endMatrixToOp_app_toFun]
    change A.comp (A.starHom (u'.toFun 0 : A.Hom x0 (xs.get 0)))
        (∑ j : Fin 2, A.comp (M.entry 0 j) (u'.toFun j : A.Hom x0 (xs.get j))) +
      A.comp (A.starHom (u'.toFun 1 : A.Hom x0 (xs.get 1)))
        (∑ j : Fin 2, A.comp (M.entry 1 j) (u'.toFun j : A.Hom x0 (xs.get j))) = (-1 : ℂ)
    rw [Fin.sum_univ_two, Fin.sum_univ_two,
      show (u'.toFun 0 : A.Hom x0 (xs.get 0)) = (1 : ℂ) from h0,
      show (u'.toFun 1 : A.Hom x0 (xs.get 1)) = (0 : ℂ) from h1]
    change star (1 : ℂ) * ((-1 : ℂ) * 1 + 0 * 0) + star (0 : ℂ) * (0 * 1 + 0 * 0) = (-1 : ℂ)
    norm_num
  rw [h_eq] at hu; obtain ⟨b, hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hu
  rw [BanachStarCategory.end_mul_def, BanachStarCategory.end_star_def] at hb
  let z : ℂ := b; have hre := congrArg Complex.re (show (-1 : ℂ) = star z * z from hb)
  simp only [Complex.neg_re, Complex.one_re, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, neg_mul, sub_neg_eq_add] at hre; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
end Witnesses
end CStarCategory
