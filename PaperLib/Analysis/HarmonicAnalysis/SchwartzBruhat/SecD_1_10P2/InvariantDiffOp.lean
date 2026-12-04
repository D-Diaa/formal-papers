/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_10P2.ElementaryModel
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.RealVectorSpace
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Coordinate-Free Lie Algebra and Invariant Differential Operators

This module constructs the coordinate-free Lie algebra `ElemLieAlgebra G` (`L(G)`), the
coordinate-free smooth function subalgebra `smoothSubalgebra G` (`C^\infty(G)`), the Lie derivative
operators `lieDerivEnd`, the commutative `ℂ`-algebra `InvariantDiffOp G` (`\mathrm{Diff}(G)`) of
translation-invariant differential operators, and its monomial basis operators `basisDiffOp` with
their spanning theorem and model-group identification.

## Main declarations

* Coordinate-free Lie algebra: `SchwartzBruhat.ElemLieAlgebra`,
  `SchwartzBruhat.ElemLieAlgebra.map`, `SchwartzBruhat.ElemLieAlgebra.congr`,
  `SchwartzBruhat.ElemLieAlgebra.prodEquiv`, `SchwartzBruhat.ElemLieAlgebra.instUniqueDiscrete`,
  `SchwartzBruhat.existsUnique_freq_of_real_circle_hom`,
  `SchwartzBruhat.euclidLieAlgebraEquiv`, `SchwartzBruhat.torusLieAlgebraEquiv`,
  `SchwartzBruhat.modelLieAlgebraEquiv`, `SchwartzBruhat.modelLieBasis`,
  `SchwartzBruhat.finrank_modelLieAlgebra`.
* Coordinate-free smooth functions: `SchwartzBruhat.GroupSmooth`,
  `SchwartzBruhat.groupSmooth_comp_continuousAddEquiv`,
  `SchwartzBruhat.groupSmooth_iff_elemSmooth`,
  `SchwartzBruhat.GroupSmooth.continuous_of_modelGroup`,
  `SchwartzBruhat.smoothSubalgebra`, `SchwartzBruhat.translateSmooth`.
* Lie derivatives and invariant differential operators: `SchwartzBruhat.lieDeriv`,
  `SchwartzBruhat.lieDerivEnd`, `SchwartzBruhat.lieDerivEnd_comm`,
  `SchwartzBruhat.lieDerivEnd_mul`, `SchwartzBruhat.translateSmooth_lieDerivEnd`,
  `SchwartzBruhat.InvariantDiffOp`, `SchwartzBruhat.instCommRingInvariantDiffOp`,
  `SchwartzBruhat.lieDerivOp`, `SchwartzBruhat.basisDiffOp`,
  `SchwartzBruhat.span_range_basisDiffOp_eq_top`,
  `SchwartzBruhat.basisDiffOp_modelLieBasis_apply`.

## Source correspondence

* Coordinate-free Lie algebra $L(G)$, smooth subalgebra $C^\infty(G)$, and commutative algebra of
  translation-invariant differential operators $\mathrm{Diff}(G)$ with basis monomials
  $\partial^\alpha$.
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators ContDiff

namespace SchwartzBruhat

/-! ### 1. Coordinate-free Lie algebra `ElemLieAlgebra G` -/

section ElemLieAlgebra

/-- The coordinate-free Lie algebra `L(G)` of one-parameter additive subgroups `ℝ →ₜ+ G` of a
topological additive abelian group `G`. -/
structure ElemLieAlgebra (G : Type*) [AddCommGroup G] [TopologicalSpace G] where
  /-- The underlying continuous additive homomorphism `ℝ →ₜ+ G`. -/
  toContinuousAddMonoidHom : ℝ →ₜ+ G

namespace ElemLieAlgebra

section Basic

variable {G H K : Type*} [AddCommGroup G] [TopologicalSpace G]
  [AddCommGroup H] [TopologicalSpace H] [AddCommGroup K] [TopologicalSpace K]

/-- `FunLike` coercion of `ElemLieAlgebra G` to `ℝ → G`. -/
instance instFunLike : FunLike (ElemLieAlgebra G) ℝ G where
  coe X := X.toContinuousAddMonoidHom
  coe_injective X Y h := by cases X; cases Y; congr; exact DFunLike.coe_injective h

/-- Two elements of `ElemLieAlgebra G` are equal iff they agree on every real parameter. -/
@[ext]
theorem ext {X Y : ElemLieAlgebra G} (h : ∀ t : ℝ, X t = Y t) : X = Y :=
  DFunLike.ext X Y h

/-- Every element of `ElemLieAlgebra G` is a continuous map `ℝ → G`. -/
instance instContinuousMapClass : ContinuousMapClass (ElemLieAlgebra G) ℝ G where
  map_continuous X := X.toContinuousAddMonoidHom.continuous

/-- Every element of `ElemLieAlgebra G` is an additive monoid homomorphism `ℝ →+ G`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (ElemLieAlgebra G) ℝ G where
  map_add X := X.toContinuousAddMonoidHom.map_add'
  map_zero X := X.toContinuousAddMonoidHom.map_zero'

@[simp, grind =]
theorem coe_mk (f : ℝ →ₜ+ G) : ⇑(mk f) = ⇑f := rfl

@[simp, grind =]
theorem mk_apply (f : ℝ →ₜ+ G) (t : ℝ) : (mk f) t = f t := rfl

@[simp, grind =]
theorem toContinuousAddMonoidHom_apply (X : ElemLieAlgebra G) (t : ℝ) :
    X.toContinuousAddMonoidHom t = X t := rfl

/-- Pointwise zero on `ElemLieAlgebra G`. -/
instance instZero : Zero (ElemLieAlgebra G) := ⟨⟨0⟩⟩

@[simp, grind =]
theorem zero_apply (t : ℝ) : (0 : ElemLieAlgebra G) t = 0 := rfl

/-- Real scalar multiplication on `ElemLieAlgebra G` by precomposition `(c • X) t = X (c * t)`. -/
instance instSMulReal : SMul ℝ (ElemLieAlgebra G) where
  smul c X :=
    ⟨{ toFun := fun t ↦ X (c * t)
       map_zero' := by simp
       map_add' := fun s t ↦ by rw [mul_add, map_add]
       continuous_toFun := (map_continuous X).comp (by fun_prop) }⟩

@[simp, grind =]
theorem smul_apply (c : ℝ) (X : ElemLieAlgebra G) (t : ℝ) : (c • X) t = X (c * t) := rfl

section TopologicalGroup

variable [IsTopologicalAddGroup G] [IsTopologicalAddGroup H] [IsTopologicalAddGroup K]

/-- Pointwise addition on `ElemLieAlgebra G`. -/
instance instAdd : Add (ElemLieAlgebra G) :=
  ⟨fun X Y ↦ ⟨X.toContinuousAddMonoidHom + Y.toContinuousAddMonoidHom⟩⟩

/-- Pointwise negation on `ElemLieAlgebra G`. -/
instance instNeg : Neg (ElemLieAlgebra G) := ⟨fun X ↦ ⟨-X.toContinuousAddMonoidHom⟩⟩

/-- Pointwise subtraction on `ElemLieAlgebra G`. -/
instance instSub : Sub (ElemLieAlgebra G) :=
  ⟨fun X Y ↦ ⟨X.toContinuousAddMonoidHom - Y.toContinuousAddMonoidHom⟩⟩

/-- Natural-number scalar multiplication on `ElemLieAlgebra G`. -/
instance instSMulNat : SMul ℕ (ElemLieAlgebra G) := ⟨fun n X ↦ ⟨n • X.toContinuousAddMonoidHom⟩⟩

/-- Integer scalar multiplication on `ElemLieAlgebra G`. -/
instance instSMulInt : SMul ℤ (ElemLieAlgebra G) := ⟨fun n X ↦ ⟨n • X.toContinuousAddMonoidHom⟩⟩

/-- Pointwise additive group structure on `ElemLieAlgebra G`. -/
instance instAddCommGroup : AddCommGroup (ElemLieAlgebra G) :=
  Function.Injective.addCommGroup toContinuousAddMonoidHom
    (fun X Y h ↦ by cases X; cases Y; congr)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =]
theorem add_apply (X Y : ElemLieAlgebra G) (t : ℝ) : (X + Y) t = X t + Y t := rfl

@[simp, grind =]
theorem neg_apply (X : ElemLieAlgebra G) (t : ℝ) : (-X) t = -X t := rfl

@[simp, grind =]
theorem sub_apply (X Y : ElemLieAlgebra G) (t : ℝ) : (X - Y) t = X t - Y t := rfl

@[simp, grind =]
theorem sum_apply {ι : Type*} (s : Finset ι) (X : ι → ElemLieAlgebra G) (t : ℝ) :
    (∑ i ∈ s, X i) t = ∑ i ∈ s, X i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Real vector space structure on `ElemLieAlgebra G` via `(c • X) t = X (c * t)`. -/
instance instModuleReal : Module ℝ (ElemLieAlgebra G) where
  one_smul X := by ext t; simp
  mul_smul a b X := by
    ext t
    simp only [smul_apply]
    exact congrArg X (by ring)
  smul_zero a := by ext t; simp
  smul_add a X Y := by ext t; simp
  add_smul a b X := by ext t; simp [add_mul]
  zero_smul X := by ext t; simp

/-- Covariant functoriality of `ElemLieAlgebra` along continuous additive homomorphisms. -/
def map (f : G →ₜ+ H) : ElemLieAlgebra G →ₗ[ℝ] ElemLieAlgebra H where
  toFun X := ⟨f.comp X.toContinuousAddMonoidHom⟩
  map_add' X Y := by ext t; exact map_add f (X t) (Y t)
  map_smul' c X := by ext t; simp

@[simp, grind =]
theorem map_apply (f : G →ₜ+ H) (X : ElemLieAlgebra G) (t : ℝ) :
    map f X t = f (X t) := rfl

@[simp]
theorem map_id : map (ContinuousAddMonoidHom.id G) = LinearMap.id := by ext X t; rfl

@[simp]
theorem map_comp (g : H →ₜ+ K) (f : G →ₜ+ H) :
    map (g.comp f) = (map g).comp (map f) := by ext X t; rfl

/-- Functorial `ℝ`-linear equivalence induced by a topological additive group isomorphism. -/
def congr (e : G ≃ₜ+ H) : ElemLieAlgebra G ≃ₗ[ℝ] ElemLieAlgebra H :=
  LinearEquiv.ofLinearMap
    (map ⟨e.toAddEquiv.toAddMonoidHom, e.continuous⟩)
    (map ⟨e.symm.toAddEquiv.toAddMonoidHom, e.symm.continuous⟩)
    (by ext X t; exact e.apply_symm_apply (X t))
    (by ext Y t; exact e.symm_apply_apply (Y t))

@[simp, grind =]
theorem congr_apply (e : G ≃ₜ+ H) (X : ElemLieAlgebra G) (t : ℝ) :
    congr e X t = e (X t) := rfl

@[simp, grind =]
theorem congr_symm_apply (e : G ≃ₜ+ H) (Y : ElemLieAlgebra H) (t : ℝ) :
    (congr e).symm Y t = e.symm (Y t) := rfl

/-- `ElemLieAlgebra` commutes with binary products of topological additive groups. -/
def prodEquiv : ElemLieAlgebra (G × H) ≃ₗ[ℝ] ElemLieAlgebra G × ElemLieAlgebra H where
  toFun X := (map (ContinuousAddMonoidHom.fst G H) X, map (ContinuousAddMonoidHom.snd G H) X)
  invFun P :=
    ⟨{ toFun := fun t ↦ (P.1 t, P.2 t)
       map_zero' := by ext <;> simp
       map_add' := fun s t ↦ by ext <;> simp
       continuous_toFun := (map_continuous P.1).prodMk (map_continuous P.2) }⟩
  left_inv X := ext fun _ ↦ Prod.ext rfl rfl
  right_inv P := Prod.ext (ext fun _ ↦ rfl) (ext fun _ ↦ rfl)
  map_add' _ _ := Prod.ext (ext fun _ ↦ rfl) (ext fun _ ↦ rfl)
  map_smul' _ _ := Prod.ext (ext fun _ ↦ by simp) (ext fun _ ↦ by simp)

@[simp, grind =]
theorem prodEquiv_apply_fst (X : ElemLieAlgebra (G × H)) (t : ℝ) :
    (prodEquiv X).1 t = (X t).1 := rfl

@[simp, grind =]
theorem prodEquiv_apply_snd (X : ElemLieAlgebra (G × H)) (t : ℝ) :
    (prodEquiv X).2 t = (X t).2 := rfl

@[simp, grind =]
theorem prodEquiv_symm_apply (P : ElemLieAlgebra G × ElemLieAlgebra H) (t : ℝ) :
    prodEquiv.symm P t = (P.1 t, P.2 t) := rfl

end TopologicalGroup

end Basic

/-! #### Computation on discrete groups, `ℝ^m`, `𝕋^n`, and `ModelGroup` -/

/-- Any continuous one-parameter subgroup of a discrete additive group is trivial because `ℝ` is
connected. -/
instance instUniqueDiscrete (D : Type*) [AddCommGroup D] [TopologicalSpace D]
    [DiscreteTopology D] : Unique (ElemLieAlgebra D) where
  default := 0
  uniq X := ext fun t ↦ by
    have hX : X t = X 0 :=
      isPreconnected_univ.constant (map_continuous X).continuousOn trivial trivial
    rw [hX, map_zero, zero_apply]

@[simp]
theorem apply_eq_zero_of_discrete {D : Type*} [AddCommGroup D] [TopologicalSpace D]
    [DiscreteTopology D] (X : ElemLieAlgebra D) (t : ℝ) : X t = 0 := by
  have hX : X t = X 0 :=
    isPreconnected_univ.constant (map_continuous X).continuousOn trivial trivial
  rw [hX, map_zero]

end ElemLieAlgebra

/-- Every continuous multiplicative character `Multiplicative ℝ →ₜ* Circle` has the unique form
`t ↦ Circle.exp (w * t)` for a real frequency `w`. -/
theorem existsUnique_freq_of_real_circle_hom (φ : Multiplicative ℝ →ₜ* Circle) :
    ∃! w : ℝ, ∀ t : ℝ, φ (Multiplicative.ofAdd t) = Circle.exp (w * t) := by
  let f : C(ℝ, Circle) :=
    φ.toContinuousMap.comp ⟨Multiplicative.ofAdd, continuous_ofAdd⟩
  have hf0 : Circle.exp 0 = f 0 := by simp [f]
  obtain ⟨Θ, ⟨hΘ0, hΘlift⟩, hΘuniq⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 0 hf0
  have hΘexp (t : ℝ) : Circle.exp (Θ t) = φ (Multiplicative.ofAdd t) := congrFun hΘlift t
  have hΘadd (s t : ℝ) : Θ (s + t) = Θ s + Θ t := by
    obtain ⟨c, hc⟩ := Circle.exists_forall_eq_add_of_exp_eq
      (G := fun u ↦ Θ (s + u)) (Θ.continuous.comp (by fun_prop))
      (G' := fun u ↦ Θ s + Θ u) (by fun_prop) fun u ↦ by
        rw [hΘexp (s + u), ofAdd_add, map_mul, ← hΘexp s, ← hΘexp u, Circle.exp_add]
    have hc0 := hc 0
    rw [add_zero, hΘ0, add_zero] at hc0
    rw [hc t]
    linarith
  let Θhom : ℝ →+ ℝ := { toFun := Θ, map_zero' := hΘ0, map_add' := hΘadd }
  have hΘlin (t : ℝ) : Θ t = Θ 1 * t := by
    simpa [Θhom, smul_eq_mul, mul_comm] using map_real_smul Θhom Θ.continuous t 1
  refine ⟨Θ 1, fun t ↦ by rw [← hΘlin t, hΘexp], fun w hw ↦ ?_⟩
  let Ω : C(ℝ, ℝ) := ⟨fun t ↦ w * t, by fun_prop⟩
  have hΩeq : Ω = Θ := hΘuniq Ω ⟨by simp [Ω], funext fun t ↦ (hw t).symm⟩
  simpa [Ω] using congrFun (congrArg DFunLike.coe hΩeq) 1

/-- Canonical `ℝ`-linear isomorphism `(Fin m → ℝ) ≃ₗ[ℝ] ElemLieAlgebra (Fin m → ℝ)`. -/
def euclidLieAlgebraEquiv (m : ℕ) : (Fin m → ℝ) ≃ₗ[ℝ] ElemLieAlgebra (Fin m → ℝ) where
  toFun v :=
    ⟨{ toFun := fun t ↦ t • v
       map_zero' := zero_smul ℝ v
       map_add' := fun s t ↦ add_smul s t v
       continuous_toFun := by fun_prop }⟩
  invFun X := X 1
  left_inv v := one_smul ℝ v
  right_inv X := ElemLieAlgebra.ext fun t ↦ funext fun i ↦ by
    have h := map_real_smul X.toContinuousAddMonoidHom.toAddMonoidHom (map_continuous X) t 1
    change t * X 1 i = X t i
    simpa [Pi.smul_apply, smul_eq_mul] using (congrFun h i).symm
  map_add' v w := ElemLieAlgebra.ext fun t ↦ funext fun i ↦ mul_add t (v i) (w i)
  map_smul' c v := ElemLieAlgebra.ext fun t ↦ funext fun i ↦ by
    change t * (c * v i) = c * t * v i
    rw [← mul_assoc, mul_comm t c]

@[simp, grind =]
theorem euclidLieAlgebraEquiv_apply (m : ℕ) (v : Fin m → ℝ) (t : ℝ) :
    euclidLieAlgebraEquiv m v t = t • v := rfl

@[simp, grind =]
theorem euclidLieAlgebraEquiv_symm_apply (m : ℕ) (X : ElemLieAlgebra (Fin m → ℝ)) :
    (euclidLieAlgebraEquiv m).symm X = X 1 := rfl

/-- Canonical `ℝ`-linear isomorphism `(Fin n → ℝ) ≃ₗ[ℝ] ElemLieAlgebra (UnitAddTorus (Fin n))`. -/
noncomputable def torusLieAlgebraEquiv (n : ℕ) :
    (Fin n → ℝ) ≃ₗ[ℝ] ElemLieAlgebra (UnitAddTorus (Fin n)) where
  toFun w :=
    ⟨{ toFun := fun t j ↦ ((t * w j : ℝ) : UnitAddCircle)
       map_zero' := by ext j; simp
       map_add' := fun s t ↦ by ext j; simp [add_mul]
       continuous_toFun := continuous_pi fun j ↦
         (QuotientAddGroup.continuous_mk
           (N := AddSubgroup.zmultiples (1 : ℝ))).comp (by fun_prop) }⟩
  invFun X j :=
    (existsUnique_freq_of_real_circle_hom
      ⟨{ toFun := fun t ↦ AddCircle.toCircle (X (Multiplicative.toAdd t) j)
         map_one' := by simp
         map_mul' := fun s t ↦ by rw [toAdd_mul, map_add, Pi.add_apply, AddCircle.toCircle_add] },
       AddCircle.continuous_toCircle.comp
         ((continuous_apply j).comp ((map_continuous X).comp continuous_toAdd))⟩).choose /
      (2 * Real.pi)
  left_inv w := funext fun j ↦ by
    let φ : Multiplicative ℝ →ₜ* Circle :=
      ⟨{ toFun := fun t ↦ AddCircle.toCircle (((Multiplicative.toAdd t * w j : ℝ) : UnitAddCircle))
         map_one' := by simp
         map_mul' := fun s t ↦ by
           rw [toAdd_mul, add_mul, QuotientAddGroup.mk_add, AddCircle.toCircle_add] },
       AddCircle.continuous_toCircle.comp
         ((QuotientAddGroup.continuous_mk (N := AddSubgroup.zmultiples (1 : ℝ))).comp
           (by fun_prop))⟩
    have hw_eq : (existsUnique_freq_of_real_circle_hom φ).choose = 2 * Real.pi * w j := by
      refine (existsUnique_freq_of_real_circle_hom φ).unique
        (existsUnique_freq_of_real_circle_hom φ).choose_spec.1 (fun t ↦ ?_)
      change AddCircle.toCircle (((t * w j : ℝ) : UnitAddCircle)) =
        Circle.exp (2 * Real.pi * w j * t)
      rw [AddCircle.toCircle_apply_mk, div_one]; ring_nf
    change (existsUnique_freq_of_real_circle_hom φ).choose / (2 * Real.pi) = w j
    rw [hw_eq, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  right_inv X := ElemLieAlgebra.ext fun t ↦ funext fun j ↦ by
    let φ : Multiplicative ℝ →ₜ* Circle :=
      ⟨{ toFun := fun s ↦ AddCircle.toCircle (X (Multiplicative.toAdd s) j)
         map_one' := by simp
         map_mul' := fun s₁ s₂ ↦ by
           rw [toAdd_mul, map_add, Pi.add_apply, AddCircle.toCircle_add] },
       AddCircle.continuous_toCircle.comp
         ((continuous_apply j).comp ((map_continuous X).comp continuous_toAdd))⟩
    have hspec := (existsUnique_freq_of_real_circle_hom φ).choose_spec.1 t
    refine AddCircle.injective_toCircle one_ne_zero ?_
    change AddCircle.toCircle
      (((t * ((existsUnique_freq_of_real_circle_hom φ).choose / (2 * Real.pi)) : ℝ) :
        UnitAddCircle)) = φ (Multiplicative.ofAdd t)
    rw [AddCircle.toCircle_apply_mk, div_one, hspec]
    congr 1; field_simp [Real.two_pi_pos.ne']
  map_add' w₁ w₂ := ElemLieAlgebra.ext fun t ↦ funext fun j ↦ by
    change (((t * (w₁ j + w₂ j) : ℝ) : UnitAddCircle)) =
      ((t * w₁ j : ℝ) : UnitAddCircle) + ((t * w₂ j : ℝ) : UnitAddCircle)
    rw [mul_add, QuotientAddGroup.mk_add]
  map_smul' c w := ElemLieAlgebra.ext fun t ↦ funext fun j ↦ by
    change (((t * (c * w j) : ℝ) : UnitAddCircle)) = (((c * t * w j : ℝ) : UnitAddCircle))
    exact congrArg QuotientAddGroup.mk (by rw [← mul_assoc, mul_comm t c])

@[simp, grind =]
theorem torusLieAlgebraEquiv_apply (n : ℕ) (w : Fin n → ℝ) (t : ℝ) (j : Fin n) :
    torusLieAlgebraEquiv n w t j = ((t * w j : ℝ) : UnitAddCircle) := rfl

/-- Canonical `ℝ`-linear isomorphism
`((Fin m → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] ElemLieAlgebra (ModelGroup m n r F)` when `F` is discrete. -/
noncomputable def modelLieAlgebraEquiv (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] :
    ((Fin m → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] ElemLieAlgebra (ModelGroup m n r F) :=
  ((euclidLieAlgebraEquiv m).prodCongr
    ((torusLieAlgebraEquiv n).trans
      ((LinearEquiv.prodUnique (R := ℝ) (M := ElemLieAlgebra (UnitAddTorus (Fin n)))
        (M₂ := ElemLieAlgebra ((Fin r → ℤ) × F))).symm.trans
        ElemLieAlgebra.prodEquiv.symm))).trans
    ElemLieAlgebra.prodEquiv.symm

@[simp, grind =]
theorem modelLieAlgebraEquiv_apply (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]
    (vw : (Fin m → ℝ) × (Fin n → ℝ)) (t : ℝ) :
    modelLieAlgebraEquiv m n r F vw t =
      (t • vw.1, fun j ↦ ((t * vw.2 j : ℝ) : UnitAddCircle), 0, 0) :=
  rfl

/-- Standard `(Fin m ⊕ Fin n)`-indexed basis of `ElemLieAlgebra (ModelGroup m n r F)`. -/
noncomputable def modelLieBasis (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] :
    Module.Basis (Fin m ⊕ Fin n) ℝ (ElemLieAlgebra (ModelGroup m n r F)) :=
  ((Pi.basisFun ℝ (Fin m)).prod (Pi.basisFun ℝ (Fin n))).map (modelLieAlgebraEquiv m n r F)

@[simp, grind =]
theorem modelLieBasis_inl_apply (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] (i : Fin m) (t : ℝ) :
    modelLieBasis m n r F (Sum.inl i) t = (t • Pi.single i (1 : ℝ), 0, 0, 0) := by
  simp only [modelLieBasis, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl,
    comp_apply, LinearMap.inl_apply, Pi.basisFun_apply, modelLieAlgebraEquiv_apply]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ext j; simp

@[simp, grind =]
theorem modelLieBasis_inr_apply (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] (j : Fin n) (t : ℝ) :
    modelLieBasis m n r F (Sum.inr j) t =
      (0, fun k ↦ ((t * (Pi.single j (1 : ℝ) : Fin n → ℝ) k : ℝ) : UnitAddCircle), 0, 0) := by
  simp only [modelLieBasis, Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr,
    comp_apply, LinearMap.inr_apply, Pi.basisFun_apply, modelLieAlgebraEquiv_apply, smul_zero]

/-- `ElemLieAlgebra (ModelGroup m n r F)` is finite-dimensional over `ℝ` when `F` is discrete. -/
instance instFiniteDimensionalModelLieAlgebra (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] :
    FiniteDimensional ℝ (ElemLieAlgebra (ModelGroup m n r F)) :=
  (modelLieBasis m n r F).finiteDimensional_of_finite

/-- Exact real dimension `finrank ℝ L(ℝ^m × 𝕋^n × ℤ^r × F) = m + n` for discrete `F`. -/
theorem finrank_modelLieAlgebra (m n r : ℕ) (F : Type*)
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F] :
    Module.finrank ℝ (ElemLieAlgebra (ModelGroup m n r F)) = m + n := by
  rw [Module.finrank_eq_card_basis (modelLieBasis m n r F), Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

end ElemLieAlgebra

/-! ### 2. Coordinate-free smooth functions `smoothSubalgebra G` (`C^\infty(G)`) -/

section SmoothSubalgebra

/-- Coordinate-free smoothness along one-parameter subgroups: `f : G → ℂ` satisfies
`GroupSmooth f` if for every basepoint `g₀ : G` and finite family `X : Fin k → ElemLieAlgebra G`,
the map `(u : Fin k → ℝ) ↦ f (g₀ + ∑ i, X i (u i))` is `C^∞` over `ℝ`. On any elementary abelian
Lie group (`G ≃ₜ+ ModelGroup m n r F` with discrete `F`), `GroupSmooth` is equivalent to
`ElemSmooth` and in particular implies continuity on `G`. -/
def GroupSmooth {G : Type*} [AddCommGroup G] [TopologicalSpace G] (f : G → ℂ) : Prop :=
  ∀ (g₀ : G) (k : ℕ) (X : Fin k → ElemLieAlgebra G),
    ContDiff ℝ (∞ : ℕ∞ω) (fun u : Fin k → ℝ ↦ f (g₀ + ∑ i : Fin k, X i (u i)))

/-- Definitional unfolding of `GroupSmooth`. -/
theorem groupSmooth_def {G : Type*} [AddCommGroup G] [TopologicalSpace G] (f : G → ℂ) :
    GroupSmooth f ↔ ∀ (g₀ : G) (k : ℕ) (X : Fin k → ElemLieAlgebra G),
      ContDiff ℝ (∞ : ℕ∞ω) (fun u : Fin k → ℝ ↦ f (g₀ + ∑ i : Fin k, X i (u i))) :=
  Iff.rfl

/-- Constant complex-valued functions satisfy `GroupSmooth`. -/
theorem groupSmooth_const {G : Type*} [AddCommGroup G] [TopologicalSpace G] (c : ℂ) :
    GroupSmooth (fun _ : G ↦ c) := fun _ _ _ ↦ contDiff_const

/-- `GroupSmooth` is closed under pointwise addition. -/
theorem GroupSmooth.add {G : Type*} [AddCommGroup G] [TopologicalSpace G] {f h : G → ℂ}
    (hf : GroupSmooth f) (hh : GroupSmooth h) : GroupSmooth (f + h) :=
  fun g₀ k X ↦ (hf g₀ k X).add (hh g₀ k X)

/-- `GroupSmooth` is closed under pointwise negation. -/
theorem GroupSmooth.neg {G : Type*} [AddCommGroup G] [TopologicalSpace G] {f : G → ℂ}
    (hf : GroupSmooth f) : GroupSmooth (-f) := fun g₀ k X ↦ (hf g₀ k X).neg

/-- `GroupSmooth` is closed under pointwise multiplication. -/
theorem GroupSmooth.mul {G : Type*} [AddCommGroup G] [TopologicalSpace G] {f h : G → ℂ}
    (hf : GroupSmooth f) (hh : GroupSmooth h) : GroupSmooth (f * h) :=
  fun g₀ k X ↦ (hf g₀ k X).mul (hh g₀ k X)

/-- `GroupSmooth` is closed under complex scalar multiplication. -/
theorem GroupSmooth.smul {G : Type*} [AddCommGroup G] [TopologicalSpace G] {f : G → ℂ}
    (hf : GroupSmooth f) (c : ℂ) : GroupSmooth (c • f) := fun g₀ k X ↦ (hf g₀ k X).const_smul c

/-- `GroupSmooth` is invariant under precomposition by a continuous additive group isomorphism. -/
theorem groupSmooth_comp_continuousAddEquiv {G H : Type*}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (e : G ≃ₜ+ H) {f : H → ℂ} :
    GroupSmooth (f ∘ e) ↔ GroupSmooth f := by
  refine ⟨fun hfe h₀ k Y ↦ ?_, fun hf g₀ k X ↦ ?_⟩
  · convert hfe (e.symm h₀) k (fun i ↦ (ElemLieAlgebra.congr e).symm (Y i)) using 1
    funext u
    simp only [comp_apply, map_add, map_sum, ElemLieAlgebra.congr_symm_apply, e.apply_symm_apply]
  · convert hf (e g₀) k (fun i ↦ ElemLieAlgebra.congr e (X i)) using 1
    funext u
    simp only [comp_apply, map_add, map_sum, ElemLieAlgebra.congr_apply]

/-- On `ModelGroup m n r F` with discrete `F`, coordinate-free smoothness `GroupSmooth f` is
equivalent to coordinate smoothness `ElemSmooth f`. -/
theorem groupSmooth_iff_elemSmooth {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]
    {f : ModelGroup m n r F → ℂ} :
    GroupSmooth f ↔ ElemSmooth f := by
  refine ⟨fun hf a b ↦ ?_, fun hf g₀ k X ↦ ?_⟩
  · let Lsum : ((Fin m → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin (m + n) → ℝ) :=
      (∑ i : Fin m, ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin n → ℝ))).smulRight
        (Pi.single (finSumFinEquiv (Sum.inl i)) (1 : ℝ))) +
      (∑ j : Fin n, ((ContinuousLinearMap.proj (R := ℝ) j).comp
          (ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin n → ℝ))).smulRight
        (Pi.single (finSumFinEquiv (Sum.inr j)) (1 : ℝ)))
    let g₀ : ModelGroup m n r F := (0, 0, a, b)
    let X : Fin (m + n) → ElemLieAlgebra (ModelGroup m n r F) :=
      fun idx ↦ modelLieBasis m n r F (finSumFinEquiv.symm idx)
    have hsmooth := (hf g₀ (m + n) X).comp Lsum.contDiff
    have hne (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    have hL_inl (q : (Fin m → ℝ) × (Fin n → ℝ)) (i : Fin m) :
        Lsum q (finSumFinEquiv (Sum.inl i)) = q.1 i := by
      simp [Lsum, sum_apply, Finset.sum_apply, Pi.single_apply, hne]
    have hL_inr (q : (Fin m → ℝ) × (Fin n → ℝ)) (j : Fin n) :
        Lsum q (finSumFinEquiv (Sum.inr j)) = q.2 j := by
      simp [Lsum, sum_apply, Finset.sum_apply, Pi.single_apply, fun x ↦ (hne x j).symm]
    have heq : (fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦
          f (q.1, fun j ↦ (q.2 j : UnitAddCircle), a, b)) =
        (fun u : Fin (m + n) → ℝ ↦ f (g₀ + ∑ idx : Fin (m + n), X idx (u idx))) ∘ Lsum := by
      funext q; dsimp only [comp_apply]; congr 1
      have hsum :
          ∑ idx : Fin (m + n), X idx (Lsum q idx) =
            (∑ i : Fin m, modelLieBasis m n r F (Sum.inl i) (q.1 i)) +
              ∑ j : Fin n, modelLieBasis m n r F (Sum.inr j) (q.2 j) := by
        rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
        congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [X, finSumFinEquiv.symm_apply_apply, hL_inl]
        · exact Finset.sum_congr rfl fun j _ ↦ by
            simp only [X, finSumFinEquiv.symm_apply_apply, hL_inr]
      rw [hsum]
      have hfst :
          (g₀ + ((∑ i : Fin m, modelLieBasis m n r F (Sum.inl i) (q.1 i)) +
            ∑ j : Fin n, modelLieBasis m n r F (Sum.inr j) (q.2 j))).1 = q.1 := by
        ext i₀; simp [g₀, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      have hsnd :
          (g₀ + ((∑ i : Fin m, modelLieBasis m n r F (Sum.inl i) (q.1 i)) +
            ∑ j : Fin n, modelLieBasis m n r F (Sum.inr j) (q.2 j))).2.1 =
            fun j ↦ (q.2 j : UnitAddCircle) := by
        ext j₀
        have h1 : (∑ i : Fin m, modelLieBasis m n r F (Sum.inl i) (q.1 i)).2.1 j₀ = 0 := by
          simp [Prod.snd_sum]
        have h2 : (∑ j : Fin n, modelLieBasis m n r F (Sum.inr j) (q.2 j)).2.1 j₀ =
            (q.2 j₀ : UnitAddCircle) := by
          rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Finset.sum_eq_single j₀]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj.symm]
          · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
        have hadd : (g₀ + ((∑ i : Fin m, modelLieBasis m n r F (Sum.inl i) (q.1 i)) +
            ∑ j : Fin n, modelLieBasis m n r F (Sum.inr j) (q.2 j))).2.1 j₀ =
          g₀.2.1 j₀ + ((∑ i : Fin m, modelLieBasis m n r F (Sum.inl i) (q.1 i)).2.1 j₀ +
            (∑ j : Fin n, modelLieBasis m n r F (Sum.inr j) (q.2 j)).2.1 j₀) := rfl
        rw [hadd, h1, h2]
        simp [g₀]
      have htrd :
          (g₀ + ((∑ i : Fin m, modelLieBasis m n r F (Sum.inl i) (q.1 i)) +
            ∑ j : Fin n, modelLieBasis m n r F (Sum.inr j) (q.2 j))).2.2 = (a, b) := by
        simp [g₀, Prod.snd_sum]
      exact (Prod.ext hfst (Prod.ext hsnd htrd)).symm
    rwa [heq]
  · rcases g₀ with ⟨x₀, z₀, a₀, b₀⟩
    obtain ⟨y₀, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z₀
    let vw : Fin k → (Fin m → ℝ) × (Fin n → ℝ) :=
      fun idx ↦ (modelLieAlgebraEquiv m n r F).symm (X idx)
    have hX (idx : Fin k) (t : ℝ) :
        X idx t = (t • (vw idx).1, fun j ↦ ((t * (vw idx).2 j : ℝ) : UnitAddCircle), 0, 0) := by
      have h := (modelLieAlgebraEquiv m n r F).apply_symm_apply (X idx)
      exact (congrArg (fun Y ↦ Y t) h).symm
    let L₁ : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ) :=
      ∑ idx : Fin k, (ContinuousLinearMap.proj (R := ℝ) idx).smulRight (vw idx).1
    let L₂ : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ∑ idx : Fin k, (ContinuousLinearMap.proj (R := ℝ) idx).smulRight (vw idx).2
    have raff : ContDiff ℝ (∞ : ℕ∞ω) (fun u : Fin k → ℝ ↦ (x₀ + L₁ u, y₀ + L₂ u)) :=
      (contDiff_const.add L₁.contDiff).prodMk (contDiff_const.add L₂.contDiff)
    have hcomp := (hf a₀ b₀).comp raff
    have heq : (fun u : Fin k → ℝ ↦
          f ((x₀, fun j ↦ (y₀ j : UnitAddCircle), a₀, b₀) + ∑ idx : Fin k, X idx (u idx))) =
        (fun q : (Fin m → ℝ) × (Fin n → ℝ) ↦
          f (q.1, fun j ↦ (q.2 j : UnitAddCircle), a₀, b₀)) ∘
          fun u : Fin k → ℝ ↦ (x₀ + L₁ u, y₀ + L₂ u) := by
      funext u; dsimp only [comp_apply]; congr 1
      have hsum_eq : ∑ idx : Fin k, X idx (u idx) =
          (∑ idx : Fin k, u idx • (vw idx).1,
            ∑ idx : Fin k, (fun j ↦ ((u idx * (vw idx).2 j : ℝ) : UnitAddCircle)), 0, 0) := by
        simp_rw [hX]; ext1; · simp [Prod.fst_sum]
        ext1 <;> simp [Prod.fst_sum, Prod.snd_sum]
      rw [hsum_eq]
      refine Prod.ext (by simp [L₁, sum_apply])
        (Prod.ext ?_ (Prod.ext (add_zero a₀) (add_zero b₀)))
      ext j; simp [L₂, sum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rwa [heq]

/-- Every `GroupSmooth` function on `ModelGroup m n r F` (with discrete `F`) is continuous. -/
theorem GroupSmooth.continuous_of_modelGroup {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]
    {f : ModelGroup m n r F → ℂ} (hf : GroupSmooth f) : Continuous f := by
  have helem : ElemSmooth f := groupSmooth_iff_elemSmooth.mp hf
  let e : ModelGroup m n r F ≃ₜ ((Fin m → ℝ) × UnitAddTorus (Fin n)) × ((Fin r → ℤ) × F) :=
    ⟨⟨fun p ↦ ((p.1, p.2.1), p.2.2), fun q ↦ (q.1.1, q.1.2, q.2), fun _ ↦ rfl, fun _ ↦ rfl⟩,
      by fun_prop, by fun_prop⟩
  have hcont : Continuous
      (fun q : ((Fin m → ℝ) × UnitAddTorus (Fin n)) × ((Fin r → ℤ) × F) ↦ f (e.symm q)) :=
    continuous_prod_of_discrete_right.mpr fun ab ↦ helem.continuous_slice ab.1 ab.2
  exact hcont.comp e.continuous

/-- The `ℂ`-subalgebra `C^\infty(G)` of complex-valued functions on `G` smooth along all
one-parameter subgroups. -/
def smoothSubalgebra (G : Type*) [AddCommGroup G] [TopologicalSpace G] :
    Subalgebra ℂ (G → ℂ) where
  carrier := {f | GroupSmooth f}
  mul_mem' hf hh := hf.mul hh
  one_mem' := groupSmooth_const 1
  add_mem' hf hh := hf.add hh
  zero_mem' := groupSmooth_const 0
  algebraMap_mem' c := groupSmooth_const c

@[simp, grind =]
theorem mem_smoothSubalgebra {G : Type*} [AddCommGroup G] [TopologicalSpace G] {f : G → ℂ} :
    f ∈ smoothSubalgebra G ↔ GroupSmooth f :=
  Iff.rfl

/-- Left translation `(translateSmooth g₁ f) g = f (g₁ + g)` as a `ℂ`-algebra automorphism of
`smoothSubalgebra G`. -/
def translateSmooth {G : Type*} [AddCommGroup G] [TopologicalSpace G] (g₁ : G) :
    smoothSubalgebra G ≃ₐ[ℂ] smoothSubalgebra G where
  toFun f := ⟨fun g ↦ f.1 (g₁ + g), fun g₀ k X ↦ by simpa [add_assoc] using f.2 (g₁ + g₀) k X⟩
  invFun f := ⟨fun g ↦ f.1 (-g₁ + g), fun g₀ k X ↦ by simpa [add_assoc] using f.2 (-g₁ + g₀) k X⟩
  left_inv f := by ext g; simp
  right_inv f := by ext g; simp
  map_mul' _ _ := by ext; rfl
  map_add' _ _ := by ext; rfl
  commutes' _ := by ext; rfl

@[simp, grind =]
theorem translateSmooth_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (g₁ : G) (f : smoothSubalgebra G) (g : G) :
    (translateSmooth g₁ f : G → ℂ) g = (f : G → ℂ) (g₁ + g) := rfl

end SmoothSubalgebra

/-! ### 3. Lie derivatives and invariant differential operators `InvariantDiffOp G` -/

section InvariantDiffOp

/-- Directional Lie derivative `(lieDeriv X f) g = deriv (t ↦ f (g + X t)) 0` along
`X : ElemLieAlgebra G`. -/
noncomputable def lieDeriv {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (X : ElemLieAlgebra G) (f : G → ℂ) (g : G) : ℂ :=
  deriv (fun t : ℝ ↦ f (g + X t)) 0

/-- Definitional unfolding of `lieDeriv`. -/
theorem lieDeriv_def {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (X : ElemLieAlgebra G) (f : G → ℂ) (g : G) :
    lieDeriv X f g = deriv (fun t : ℝ ↦ f (g + X t)) 0 := rfl

private lemma hasDerivAt_groupSmooth_curve {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {f : G → ℂ} (hf : GroupSmooth f) (X : ElemLieAlgebra G) (g : G) :
    HasDerivAt (fun t : ℝ ↦ f (g + X t)) (lieDeriv X f g) 0 := by
  refine DifferentiableAt.hasDerivAt ?_
  have hcomp := ((hf g 1 (fun _ ↦ X)).comp
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.contDiff).differentiable (by simp) 0
  have heq : (fun t : ℝ ↦ f (g + X t)) =
      (fun u : Fin 1 → ℝ ↦ f (g + ∑ i : Fin 1, (fun _ ↦ X) i (u i))) ∘
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm := by funext t; simp
  rwa [heq]

/-- `lieDeriv X` preserves `GroupSmooth` for every topological additive group `G`. -/
theorem GroupSmooth.lieDeriv {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {f : G → ℂ} (hf : GroupSmooth f) (X : ElemLieAlgebra G) :
    GroupSmooth (SchwartzBruhat.lieDeriv X f) := by
  intro g₀ k Y
  let Z : Fin (k + 1) → ElemLieAlgebra G := Fin.cons X Y
  let F : (Fin (k + 1) → ℝ) → ℂ := fun w ↦ f (g₀ + ∑ j : Fin (k + 1), Z j (w j))
  have hF : ContDiff ℝ (∞ : ℕ∞ω) F := hf g₀ (k + 1) Z
  let ins0 : (Fin k → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
    (0 : (Fin k → ℝ) →L[ℝ] ℝ).finCons (ContinuousLinearMap.id ℝ (Fin k → ℝ))
  have hDF : ContDiff ℝ (∞ : ℕ∞ω)
      (fun u : Fin k → ℝ ↦ fderiv ℝ F (ins0 u) (Pi.single 0 (1 : ℝ))) :=
    ((contDiff_infty_iff_fderiv.mp hF).2.comp ins0.contDiff).clm_apply contDiff_const
  have heq_fun : (fun u : Fin k → ℝ ↦ SchwartzBruhat.lieDeriv X f (g₀ + ∑ i : Fin k, Y i (u i))) =
      fun u : Fin k → ℝ ↦ fderiv ℝ F (ins0 u) (Pi.single 0 (1 : ℝ)) := by
    funext u
    let lineMap : ℝ →L[ℝ] (Fin (k + 1) → ℝ) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single 0 (1 : ℝ))
    have hline : ∀ t : ℝ,
        f ((g₀ + ∑ i : Fin k, Y i (u i)) + X t) = F (ins0 u + lineMap t) := by
      intro t
      dsimp [F, Z, ins0, lineMap]
      rw [Fin.sum_univ_succ]
      congr 1
      simp only [Fin.consEquivL_apply, zero_apply, Fin.cons_zero, Fin.cons_succ,
        Pi.single_eq_same, mul_one, zero_add]
      have htail : ∑ i : Fin k, Y i (u i + t * (Pi.single 0 (1 : ℝ) : Fin (k + 1) → ℝ) i.succ) =
          ∑ i : Fin k, Y i (u i) := Finset.sum_congr rfl fun i _ ↦ by simp
      rw [htail, add_assoc, add_comm (X t)]
    change deriv (fun t : ℝ ↦ f ((g₀ + ∑ i : Fin k, Y i (u i)) + X t)) 0 = _
    simp_rw [hline]
    have hd1 : HasDerivAt (fun t : ℝ ↦ ins0 u + lineMap t) (Pi.single 0 (1 : ℝ)) 0 := by
      simpa [lineMap] using (lineMap.hasDerivAt (x := (0 : ℝ))).const_add (ins0 u)
    have hdF : HasFDerivAt F (fderiv ℝ F (ins0 u)) (ins0 u + lineMap 0) := by
      simpa [lineMap] using (hF.differentiable (by simp) (ins0 u)).hasFDerivAt
    exact (hdF.comp_hasDerivAt 0 hd1).deriv
  rwa [heq_fun]

/-- Directional Lie derivative along `X : ElemLieAlgebra G` as a `ℂ`-linear endomorphism of
`smoothSubalgebra G`. -/
noncomputable def lieDerivEnd {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (X : ElemLieAlgebra G) : Module.End ℂ (smoothSubalgebra G) where
  toFun f := ⟨lieDeriv X f.1, f.2.lieDeriv X⟩
  map_add' f h := by
    ext g
    exact ((hasDerivAt_groupSmooth_curve f.2 X g).add
      (hasDerivAt_groupSmooth_curve h.2 X g)).deriv
  map_smul' c f := by
    ext g
    exact ((hasDerivAt_groupSmooth_curve f.2 X g).const_smul c).deriv

@[simp, grind =]
theorem lieDerivEnd_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (X : ElemLieAlgebra G) (f : smoothSubalgebra G) (g : G) :
    (lieDerivEnd X f : G → ℂ) g = lieDeriv X f g := rfl

@[simp]
theorem lieDerivEnd_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G] :
    lieDerivEnd (0 : ElemLieAlgebra G) = 0 := by ext f g; simp [lieDeriv]

/-- Real scalar homogeneity `lieDerivEnd (c • X) = (c : ℂ) • lieDerivEnd X`. -/
theorem lieDerivEnd_smul {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (c : ℝ) (X : ElemLieAlgebra G) :
    lieDerivEnd (c • X) = (c : ℂ) • lieDerivEnd X := by
  ext f g
  simp only [LinearMap.smul_apply, Subalgebra.coe_smul, Pi.smul_apply, lieDerivEnd_apply,
    lieDeriv, ElemLieAlgebra.smul_apply]
  simpa [mul_zero, Complex.real_smul] using
    deriv_comp_mul_left (c := c) (f := fun s : ℝ ↦ (f : G → ℂ) (g + X s)) (x := 0)

/-- Additivity of `lieDerivEnd` in the Lie algebra element `X + Y`. -/
theorem lieDerivEnd_add {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (X Y : ElemLieAlgebra G) :
    lieDerivEnd (X + Y) = lieDerivEnd X + lieDerivEnd Y := by
  ext f g
  let Z : Fin 2 → ElemLieAlgebra G := ![X, Y]
  let F : (Fin 2 → ℝ) → ℂ := fun u ↦ (f : G → ℂ) (g + ∑ i : Fin 2, Z i (u i))
  have hF : DifferentiableAt ℝ F 0 := (f.2 g 2 Z).differentiable (by simp) 0
  have hpath (v : Fin 2 → ℝ) : HasDerivAt (fun t : ℝ ↦ F (t • v)) (fderiv ℝ F 0 v) 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hdF : HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • v) := by simpa using hF.hasFDerivAt
    exact hdF.comp_hasDerivAt 0 hp
  have hXY : lieDeriv (X + Y) f g = fderiv ℝ F 0 ![1, 1] := by
    have hfun : (fun t : ℝ ↦ (f : G → ℂ) (g + (X + Y) t)) = fun t : ℝ ↦ F (t • ![1, 1]) := by
      funext t; simp [F, Z, Fin.sum_univ_two]
    rw [lieDeriv, hfun]; exact (hpath ![1, 1]).deriv
  have hX : lieDeriv X f g = fderiv ℝ F 0 ![1, 0] := by
    have hfun : (fun t : ℝ ↦ (f : G → ℂ) (g + X t)) = fun t : ℝ ↦ F (t • ![1, 0]) := by
      funext t; simp [F, Z, Fin.sum_univ_two]
    rw [lieDeriv, hfun]; exact (hpath ![1, 0]).deriv
  have hY : lieDeriv Y f g = fderiv ℝ F 0 ![0, 1] := by
    have hfun : (fun t : ℝ ↦ (f : G → ℂ) (g + Y t)) = fun t : ℝ ↦ F (t • ![0, 1]) := by
      funext t; simp [F, Z, Fin.sum_univ_two]
    rw [lieDeriv, hfun]; exact (hpath ![0, 1]).deriv
  have hv : (![1, 1] : Fin 2 → ℝ) = ![1, 0] + ![0, 1] := by ext i; fin_cases i <;> simp
  simp only [LinearMap.add_apply, Subalgebra.coe_add, Pi.add_apply, lieDerivEnd_apply]
  rw [hXY, hX, hY, hv, map_add]

/-- Any two Lie derivatives `lieDerivEnd X` and `lieDerivEnd Y` commute on `smoothSubalgebra G`. -/
theorem lieDerivEnd_comm {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (X Y : ElemLieAlgebra G) :
    lieDerivEnd X * lieDerivEnd Y = lieDerivEnd Y * lieDerivEnd X := by
  ext f g
  let Z : Fin 2 → ElemLieAlgebra G := ![X, Y]
  let F : (Fin 2 → ℝ) → ℂ := fun u ↦ (f : G → ℂ) (g + ∑ i : Fin 2, Z i (u i))
  have hF : ContDiff ℝ (∞ : ℕ∞ω) F := f.2 g 2 Z
  have hY_at (s : ℝ) : lieDeriv Y f (g + X s) = fderiv ℝ F ![s, 0] ![0, 1] := by
    have hp : HasDerivAt (fun t : ℝ ↦ (![s, t] : Fin 2 → ℝ)) ![0, 1] 0 := by
      have hfun : (fun t : ℝ ↦ (![s, t] : Fin 2 → ℝ)) =
          fun t : ℝ ↦ ![s, 0] + t • ![0, 1] := by funext t; ext i; fin_cases i <;> simp
      rw [hfun]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (![0, 1] : Fin 2 → ℝ)).const_add ![s, 0]
    have hdF : HasFDerivAt F (fderiv ℝ F ![s, 0]) (![s, 0]) :=
      (hF.differentiable (by simp) ![s, 0]).hasFDerivAt
    have heq : (fun t : ℝ ↦ (f : G → ℂ) ((g + X s) + Y t)) = F ∘ fun t : ℝ ↦ ![s, t] := by
      funext t; simp [F, Z, Fin.sum_univ_two, add_assoc]
    rw [lieDeriv, heq, (hdF.comp_hasDerivAt 0 hp).deriv]
  have hX_at (t : ℝ) : lieDeriv X f (g + Y t) = fderiv ℝ F ![0, t] ![1, 0] := by
    have hp : HasDerivAt (fun s : ℝ ↦ (![s, t] : Fin 2 → ℝ)) ![1, 0] 0 := by
      have hfun : (fun s : ℝ ↦ (![s, t] : Fin 2 → ℝ)) =
          fun s : ℝ ↦ ![0, t] + s • ![1, 0] := by funext s; ext i; fin_cases i <;> simp
      rw [hfun]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (![1, 0] : Fin 2 → ℝ)).const_add ![0, t]
    have hdF : HasFDerivAt F (fderiv ℝ F ![0, t]) (![0, t]) :=
      (hF.differentiable (by simp) ![0, t]).hasFDerivAt
    have heq : (fun s : ℝ ↦ (f : G → ℂ) ((g + Y t) + X s)) = F ∘ fun s : ℝ ↦ ![s, t] := by
      funext s; simp [F, Z, Fin.sum_univ_two, add_assoc, add_comm (Y t) (X s)]
    rw [lieDeriv, heq, (hdF.comp_hasDerivAt 0 hp).deriv]
  have hdDF : DifferentiableAt ℝ (fderiv ℝ F) 0 :=
    (hF.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero 0
  have hzero : (![0, 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
  have h2nd (v w : Fin 2 → ℝ) (γ : ℝ → Fin 2 → ℝ)
      (hγ : HasDerivAt γ v 0) (hγ0 : γ 0 = 0) :
      deriv (fun s : ℝ ↦ fderiv ℝ F (γ s) w) 0 = fderiv ℝ (fderiv ℝ F) 0 v w := by
    have hdG : HasFDerivAt (fun u : Fin 2 → ℝ ↦ fderiv ℝ F u w)
        (fderiv ℝ (fun u ↦ fderiv ℝ F u w) 0) (γ 0) := by
      rw [hγ0]; exact (hdDF.clm_apply (differentiableAt_const _)).hasFDerivAt
    change deriv ((fun u : Fin 2 → ℝ ↦ fderiv ℝ F u w) ∘ γ) 0 = _
    rw [(hdG.comp_hasDerivAt 0 hγ).deriv, fderiv_clm_apply hdDF (differentiableAt_const _)]
    simp
  have hXY : lieDeriv X (lieDeriv Y f) g = fderiv ℝ (fderiv ℝ F) 0 ![1, 0] ![0, 1] := by
    rw [lieDeriv, funext hY_at]
    refine h2nd ![1, 0] ![0, 1] (fun s ↦ ![s, 0]) ?_ hzero
    have hfun : (fun s : ℝ ↦ (![s, 0] : Fin 2 → ℝ)) = fun s : ℝ ↦ s • ![1, 0] := by
      funext s; ext i; fin_cases i <;> simp
    rw [hfun]; simpa using (hasDerivAt_id (0 : ℝ)).smul_const (![1, 0] : Fin 2 → ℝ)
  have hYX : lieDeriv Y (lieDeriv X f) g = fderiv ℝ (fderiv ℝ F) 0 ![0, 1] ![1, 0] := by
    rw [lieDeriv, funext hX_at]
    refine h2nd ![0, 1] ![1, 0] (fun t ↦ ![0, t]) ?_ hzero
    have hfun : (fun t : ℝ ↦ (![0, t] : Fin 2 → ℝ)) = fun t : ℝ ↦ t • ![0, 1] := by
      funext t; ext i; fin_cases i <;> simp
    rw [hfun]; simpa using (hasDerivAt_id (0 : ℝ)).smul_const (![0, 1] : Fin 2 → ℝ)
  change lieDeriv X (lieDeriv Y f) g = lieDeriv Y (lieDeriv X f) g
  rw [hXY, hYX]
  exact ((hF.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt.isSymmSndFDerivAt
    (by simp)).eq ![1, 0] ![0, 1]

/-- Leibniz product rule for `lieDerivEnd X` on `smoothSubalgebra G`. -/
theorem lieDerivEnd_mul {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (X : ElemLieAlgebra G) (f h : smoothSubalgebra G) :
    lieDerivEnd X (f * h) = f * lieDerivEnd X h + lieDerivEnd X f * h := by
  ext g
  have hmul := (hasDerivAt_groupSmooth_curve f.2 X g).mul (hasDerivAt_groupSmooth_curve h.2 X g)
  have hd : deriv (fun t : ℝ ↦ (f : G → ℂ) (g + X t) * (h : G → ℂ) (g + X t)) 0 =
      lieDeriv X f g * (h : G → ℂ) (g + X 0) + (f : G → ℂ) (g + X 0) * lieDeriv X h g :=
    hmul.deriv
  simpa [lieDerivEnd_apply, lieDeriv, add_comm] using hd

/-- Left translation commutes with every `lieDerivEnd X`. -/
theorem translateSmooth_lieDerivEnd {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (g₁ : G) (X : ElemLieAlgebra G) (f : smoothSubalgebra G) :
    translateSmooth g₁ (lieDerivEnd X f) = lieDerivEnd X (translateSmooth g₁ f) := by
  ext g; simp [lieDeriv, add_assoc]

/-- The `ℂ`-algebra `Diff(G)` of translation-invariant linear differential operators on `G`,
defined as the `ℂ`-subalgebra of `Module.End ℂ (smoothSubalgebra G)` generated by all Lie
derivatives `{lieDerivEnd X | X : ElemLieAlgebra G}`. -/
noncomputable def InvariantDiffOp (G : Type*) [AddCommGroup G] [TopologicalSpace G] :
    Subalgebra ℂ (Module.End ℂ (smoothSubalgebra G)) :=
  Algebra.adjoin ℂ (Set.range (lieDerivEnd (G := G)))

/-- Definitional unfolding of `InvariantDiffOp`. -/
theorem invariantDiffOp_def (G : Type*) [AddCommGroup G] [TopologicalSpace G] :
    InvariantDiffOp G = Algebra.adjoin ℂ (Set.range (lieDerivEnd (G := G))) := rfl

/-- `InvariantDiffOp G` is a commutative `ℂ`-algebra because its generating Lie derivatives
commute pairwise. -/
noncomputable instance instCommRingInvariantDiffOp (G : Type*) [AddCommGroup G]
    [TopologicalSpace G] : CommRing (InvariantDiffOp G) where
  __ := (InvariantDiffOp G).toRing
  mul_comm D₁ D₂ := Subtype.ext <|
    Algebra.adjoin_induction₂ (s := Set.range (lieDerivEnd (G := G)))
      (p := fun A B _ _ ↦ A * B = B * A)
      (by rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩; exact lieDerivEnd_comm X Y)
      (fun r₁ r₂ ↦ by rw [← map_mul, mul_comm, map_mul])
      (fun r _ _ ↦ Algebra.commutes r _)
      (fun r _ _ ↦ (Algebra.commutes r _).symm)
      (fun _ _ _ _ _ _ hA hB ↦ by rw [add_mul, mul_add, hA, hB])
      (fun _ _ _ _ _ _ hA hB ↦ by rw [mul_add, add_mul, hA, hB])
      (fun _ _ _ _ _ _ hAC hBC ↦ by rw [mul_assoc, hBC, ← mul_assoc, hAC, mul_assoc])
      (fun _ _ _ _ _ _ hAB hAC ↦ by rw [← mul_assoc, hAB, mul_assoc, hAC, ← mul_assoc])
      D₁.2 D₂.2

/-- Every invariant differential operator commutes with left translations on
`smoothSubalgebra G`. -/
theorem translateSmooth_invariantDiffOp {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (g₁ : G) (D : InvariantDiffOp G) (f : smoothSubalgebra G) :
    translateSmooth g₁ (D.1 f) = D.1 (translateSmooth g₁ f) := by
  refine Algebra.adjoin_induction (s := Set.range (lieDerivEnd (G := G)))
    (p := fun E _ ↦ ∀ h : smoothSubalgebra G,
      translateSmooth g₁ (E h) = E (translateSmooth g₁ h))
    (by rintro _ ⟨X, rfl⟩ h; exact translateSmooth_lieDerivEnd g₁ X h)
    (fun c h ↦ by simp [Algebra.algebraMap_eq_smul_one])
    (fun E₁ E₂ _ _ ih₁ ih₂ h ↦ by simp [ih₁ h, ih₂ h])
    (fun E₁ E₂ _ _ ih₁ ih₂ h ↦ by
      change translateSmooth g₁ (E₁ (E₂ h)) = E₁ (E₂ (translateSmooth g₁ h))
      rw [ih₁ (E₂ h), ih₂ h])
    D.2 f

/-- The generator `lieDerivEnd X` bundled as an element of `InvariantDiffOp G`. -/
noncomputable def lieDerivOp {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (X : ElemLieAlgebra G) : InvariantDiffOp G :=
  ⟨lieDerivEnd X, Algebra.subset_adjoin ⟨X, rfl⟩⟩

@[simp, grind =]
theorem coe_lieDerivOp {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (X : ElemLieAlgebra G) :
    (lieDerivOp X : Module.End ℂ (smoothSubalgebra G)) = lieDerivEnd X := rfl

@[simp]
theorem lieDerivOp_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G] :
    lieDerivOp (0 : ElemLieAlgebra G) = 0 := by ext; simp

/-- Additivity of `lieDerivOp` in `X + Y`. -/
theorem lieDerivOp_add {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (X Y : ElemLieAlgebra G) :
    lieDerivOp (X + Y) = lieDerivOp X + lieDerivOp Y :=
  Subtype.ext (lieDerivEnd_add X Y)

/-- Real scalar homogeneity `lieDerivOp (c • X) = (c : ℂ) • lieDerivOp X`. -/
theorem lieDerivOp_smul {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (c : ℝ) (X : ElemLieAlgebra G) :
    lieDerivOp (c • X) = (c : ℂ) • lieDerivOp X :=
  Subtype.ext (lieDerivEnd_smul c X)

/-- Finite sum expansion of `lieDerivOp`. -/
theorem lieDerivOp_sum {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    {ι : Type*} (s : Finset ι) (X : ι → ElemLieAlgebra G) :
    lieDerivOp (∑ i ∈ s, X i) = ∑ i ∈ s, lieDerivOp (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, lieDerivOp_add, ih]

/-- Multi-index monomial differential operator `∂^α = ∏ i, (lieDerivOp (X i)) ^ (α i)` in the
commutative algebra `InvariantDiffOp G`. -/
noncomputable def basisDiffOp {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {ι : Type*} [Fintype ι] (X : ι → ElemLieAlgebra G) (α : ι → ℕ) : InvariantDiffOp G :=
  ∏ i : ι, lieDerivOp (X i) ^ α i

/-- Definitional unfolding of `basisDiffOp`. -/
theorem basisDiffOp_def {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {ι : Type*} [Fintype ι] (X : ι → ElemLieAlgebra G) (α : ι → ℕ) :
    basisDiffOp X α = ∏ i : ι, lieDerivOp (X i) ^ α i := rfl

@[simp, grind =]
theorem basisDiffOp_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {ι : Type*} [Fintype ι] (X : ι → ElemLieAlgebra G) :
    basisDiffOp X 0 = 1 := by simp [basisDiffOp]

@[simp, grind =]
theorem basisDiffOp_add {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {ι : Type*} [Fintype ι] (X : ι → ElemLieAlgebra G) (α β : ι → ℕ) :
    basisDiffOp X (α + β) = basisDiffOp X α * basisDiffOp X β := by
  simp [basisDiffOp, pow_add, Finset.prod_mul_distrib]

@[simp, grind =]
theorem basisDiffOp_single {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → ElemLieAlgebra G) (i : ι) (k : ℕ) :
    basisDiffOp X (Pi.single i k) = lieDerivOp (X i) ^ k := by
  rw [basisDiffOp, Finset.prod_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Spanning theorem for `InvariantDiffOp G`**: for any finite `ℝ`-basis `b` of
`ElemLieAlgebra G`, the monomial differential operators `basisDiffOp b α` (`α : ι → ℕ`) span
`InvariantDiffOp G` over `ℂ`. -/
theorem span_range_basisDiffOp_eq_top {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ (ElemLieAlgebra G)) :
    Submodule.span ℂ (Set.range (basisDiffOp b)) = ⊤ := by
  classical
  let S_sub : Submodule ℂ (InvariantDiffOp G) := Submodule.span ℂ (Set.range (basisDiffOp b))
  have hone : (1 : InvariantDiffOp G) ∈ S_sub :=
    Submodule.subset_span ⟨0, basisDiffOp_zero b⟩
  have hmul {D₁ D₂ : InvariantDiffOp G} (h₁ : D₁ ∈ S_sub) (h₂ : D₂ ∈ S_sub) :
      D₁ * D₂ ∈ S_sub := by
    have hle : S_sub * S_sub ≤ S_sub := by
      rw [Submodule.span_mul_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨α + β, basisDiffOp_add b α β⟩
    exact hle (Submodule.mul_mem_mul h₁ h₂)
  let A_sub : Subalgebra ℂ (Module.End ℂ (smoothSubalgebra G)) :=
    { carrier := {E | ∃ hE : E ∈ InvariantDiffOp G, (⟨E, hE⟩ : InvariantDiffOp G) ∈ S_sub}
      mul_mem' := by rintro _ _ ⟨h₁, hs₁⟩ ⟨h₂, hs₂⟩; exact ⟨mul_mem h₁ h₂, hmul hs₁ hs₂⟩
      one_mem' := ⟨one_mem _, hone⟩
      add_mem' := by rintro _ _ ⟨h₁, hs₁⟩ ⟨h₂, hs₂⟩; exact ⟨add_mem h₁ h₂, S_sub.add_mem hs₁ hs₂⟩
      zero_mem' := ⟨zero_mem _, S_sub.zero_mem⟩
      algebraMap_mem' := fun c ↦ by
        refine ⟨(InvariantDiffOp G).algebraMap_mem c, ?_⟩
        rw [show (⟨algebraMap ℂ (Module.End ℂ (smoothSubalgebra G)) c,
            (InvariantDiffOp G).algebraMap_mem c⟩ : InvariantDiffOp G) = c • 1 from by
          ext; simp [Algebra.algebraMap_eq_smul_one]]
        exact S_sub.smul_mem c hone }
  have hadj : InvariantDiffOp G ≤ A_sub := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨Y, rfl⟩
    refine ⟨(lieDerivOp Y).2, ?_⟩
    have hop : lieDerivOp Y = ∑ i : ι, (b.repr Y i : ℂ) • basisDiffOp b (Pi.single i 1) := by
      conv_lhs => rw [← b.sum_repr Y]
      rw [lieDerivOp_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [lieDerivOp_smul, basisDiffOp_single, pow_one]
    change lieDerivOp Y ∈ S_sub
    rw [hop]
    exact S_sub.sum_mem fun i _ ↦
      S_sub.smul_mem (b.repr Y i : ℂ) (Submodule.subset_span ⟨Pi.single i 1, rfl⟩)
  rw [eq_top_iff]
  rintro ⟨E, hE⟩ _
  exact (hadj hE).2

/-! #### Identification of `basisDiffOp (modelLieBasis m n r F)` with `elemPartialDeriv` -/

private lemma lieDeriv_modelLieBasis_inl {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]
    (i : Fin m) {f : ModelGroup m n r F → ℂ} :
    lieDeriv (modelLieBasis m n r F (Sum.inl i)) f = elemRealLineDeriv i f := by
  funext ⟨x, z, a, b⟩
  change deriv (fun t : ℝ ↦ f ((x, z, a, b) + modelLieBasis m n r F (Sum.inl i) t)) 0 = _
  have hfun : (fun t : ℝ ↦ f ((x, z, a, b) + modelLieBasis m n r F (Sum.inl i) t)) =
      fun t : ℝ ↦ f (x + t • Pi.single i (1 : ℝ), z, a, b) := by funext t; simp
  rw [hfun]; rfl

private lemma lieDeriv_modelLieBasis_inr {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]
    (j : Fin n) {f : ModelGroup m n r F → ℂ} (hf : ElemSmooth f) :
    lieDeriv (modelLieBasis m n r F (Sum.inr j)) f = elemTorusLineDeriv j f := by
  funext ⟨x, z, a, b⟩
  obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
  let F_y : (Fin n → ℝ) → ℂ := fun y' ↦ f (x, fun k ↦ (y' k : UnitAddCircle), a, b)
  have hF_y : DifferentiableAt ℝ F_y y :=
    ((hf a b).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y
  have hrhs : elemTorusLineDeriv j f (x, fun k ↦ (y k : UnitAddCircle), a, b) =
      fderiv ℝ F_y y (Pi.single j (1 : ℝ)) :=
    UnitAddTorus.lineDeriv_coe y (Pi.single j (1 : ℝ)) hF_y
  have hlhs : lieDeriv (modelLieBasis m n r F (Sum.inr j)) f
      (x, fun k ↦ (y k : UnitAddCircle), a, b) = fderiv ℝ F_y y (Pi.single j (1 : ℝ)) := by
    have hp : HasDerivAt (fun t : ℝ ↦ y + t • Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ))).const_add y
    have hdF : HasFDerivAt F_y (fderiv ℝ F_y y) (y + (0 : ℝ) • Pi.single j (1 : ℝ)) := by
      simpa using hF_y.hasFDerivAt
    have heq : (fun t : ℝ ↦ f ((x, fun k ↦ (y k : UnitAddCircle), a, b) +
          modelLieBasis m n r F (Sum.inr j) t)) =
        F_y ∘ fun t : ℝ ↦ y + t • Pi.single j (1 : ℝ) := by
      funext t
      simp only [modelLieBasis_inr_apply, F_y, comp_apply]
      congr 1
      refine Prod.ext (add_zero x) (Prod.ext ?_ (Prod.ext (add_zero a) (add_zero b)))
      ext k; simp
    rw [lieDeriv, heq, (hdF.comp_hasDerivAt 0 hp).deriv]
  exact hlhs.trans hrhs.symm

/-- On `ModelGroup m n r F` with discrete `F`, the coordinate-free basis differential operator
`basisDiffOp (modelLieBasis m n r F) (Sum.elim β μ)` agrees pointwise with the concrete mixed
partial derivative `elemPartialDeriv β μ`. -/
theorem basisDiffOp_modelLieBasis_apply {m n r : ℕ} {F : Type*}
    [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]
    (β : Fin m → ℕ) (μ : Fin n → ℕ)
    (f : smoothSubalgebra (ModelGroup m n r F)) (p : ModelGroup m n r F) :
    (((basisDiffOp (modelLieBasis m n r F) (Sum.elim β μ)).1 f :
        ModelGroup m n r F → ℂ) p) =
      elemPartialDeriv β μ f p := by
  have hpow_inl (i : Fin m) (k : ℕ) (h : smoothSubalgebra (ModelGroup m n r F)) :
      (((lieDerivOp (modelLieBasis m n r F (Sum.inl i)) ^ k).1 h :
          ModelGroup m n r F → ℂ)) = (elemRealLineDeriv i)^[k] h := by
    induction k generalizing h with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Function.iterate_succ_apply']
      change lieDeriv (modelLieBasis m n r F (Sum.inl i))
        (((lieDerivOp (modelLieBasis m n r F (Sum.inl i)) ^ k).1 h :
          ModelGroup m n r F → ℂ)) = _
      rw [ih h, lieDeriv_modelLieBasis_inl]
  have hpow_inr (j : Fin n) (k : ℕ) (h : smoothSubalgebra (ModelGroup m n r F)) :
      (((lieDerivOp (modelLieBasis m n r F (Sum.inr j)) ^ k).1 h :
          ModelGroup m n r F → ℂ)) = (elemTorusLineDeriv j)^[k] h := by
    induction k generalizing h with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Function.iterate_succ_apply']
      let hk := (lieDerivOp (modelLieBasis m n r F (Sum.inr j)) ^ k).1 h
      change lieDeriv (modelLieBasis m n r F (Sum.inr j)) (hk : ModelGroup m n r F → ℂ) = _
      rw [lieDeriv_modelLieBasis_inr j (groupSmooth_iff_elemSmooth.mp hk.2), ih h]
  have hprod_fin : ∀ {d : ℕ} (ops : Fin d → InvariantDiffOp (ModelGroup m n r F))
      (step : Fin d → (ModelGroup m n r F → ℂ) → (ModelGroup m n r F → ℂ))
      (hagree : ∀ idx (h : smoothSubalgebra (ModelGroup m n r F)),
        ((ops idx).1 h : ModelGroup m n r F → ℂ) = step idx h)
      (h : smoothSubalgebra (ModelGroup m n r F)),
      (((∏ idx : Fin d, ops idx).1 h : ModelGroup m n r F → ℂ)) =
        Fin.foldl d (fun acc idx ↦ step idx acc) h := by
    intro d
    induction d with
    | zero => intro _ _ _ _; simp
    | succ d ih =>
      intro ops step hagree h
      rw [Fin.prod_univ_castSucc, mul_comm, Fin.foldl_succ_last]
      change ((ops (Fin.last d)).1 ((∏ i : Fin d, ops i.castSucc).1 h) :
        ModelGroup m n r F → ℂ) = _
      rw [hagree (Fin.last d), ih (fun i ↦ ops i.castSucc) (fun i ↦ step i.castSucc)
        (fun i h' ↦ hagree i.castSucc h') h]
  have hsplit :
      basisDiffOp (modelLieBasis m n r F) (Sum.elim β μ) =
        (∏ i : Fin m, lieDerivOp (modelLieBasis m n r F (Sum.inl i)) ^ β i) *
          (∏ j : Fin n, lieDerivOp (modelLieBasis m n r F (Sum.inr j)) ^ μ j) := by
    rw [basisDiffOp, Fintype.prod_sum_type]; rfl
  rw [hsplit]
  change (((∏ i : Fin m, lieDerivOp (modelLieBasis m n r F (Sum.inl i)) ^ β i).1
    ((∏ j : Fin n, lieDerivOp (modelLieBasis m n r F (Sum.inr j)) ^ μ j).1 f) :
      ModelGroup m n r F → ℂ) p) = _
  have h1 := hprod_fin
    (fun i : Fin m ↦ lieDerivOp (modelLieBasis m n r F (Sum.inl i)) ^ β i)
    (fun i g ↦ (elemRealLineDeriv i)^[β i] g)
    (fun i h ↦ hpow_inl i (β i) h)
    ((∏ j : Fin n, lieDerivOp (modelLieBasis m n r F (Sum.inr j)) ^ μ j).1 f)
  have h2 := hprod_fin
    (fun j : Fin n ↦ lieDerivOp (modelLieBasis m n r F (Sum.inr j)) ^ μ j)
    (fun j g ↦ (elemTorusLineDeriv j)^[μ j] g)
    (fun j h ↦ hpow_inr j (μ j) h)
    f
  rw [elemPartialDeriv_def]
  exact congrFun (h1.trans (congrArg (elemRealPartialDeriv β) h2)) p

end InvariantDiffOp

end SchwartzBruhat
