module

public import PaperLib.RepresentationTheory.Semilinear.Schur
public import Mathlib.Algebra.SkewMonoidAlgebra.Lift

/-!
# Skew Monoid Algebras, Twisted Reynolds Averaging, and Semilinear Maschke Theory

Given a `k`-algebra `A` (not necessarily commutative) equipped with a `k`-compatible multiplicative
semiring action of a monoid `G`, `A`-semilinear `k`-representations of `G` on `(k, A)`-scalar-tower
modules `V` correspond bijectively to `k`-algebra homomorphisms
`SkewMonoidAlgebra A G →ₐ[k] Module.End k V` extending the scalar action of `A`. Pulling back the
endomorphism action turns `V` into a left module over `SkewMonoidAlgebra A G`, identifying
`SkewMonoidAlgebra A G`-submodules order-isomorphically with `G`-stable `A`-submodules and
`SkewMonoidAlgebra A G`-linear maps with `A`-linear `G`-intertwiners.

When `G` is a finite group whose order `Nat.card G` maps to a two-sided unit in a (possibly
noncommutative) ring `A`, its inverse `(↑hu.unit⁻¹ : A)` is central in `A` and fixed by `G`. This
enables a twisted Reynolds averaging operator `Representation.semilinearReynolds` on `A`-linear
maps, yielding relative semilinear Maschke splitting over arbitrary rings `A`, unconditional
complemented-submodule splitting and `IsSemisimpleModule (SkewMonoidAlgebra D G) V` over division
rings `D` with `(Nat.card G : D) ≠ 0`, and a concrete characteristic-`2` modular non-splitting
counterexample on `ZMod 2 × ZMod 2` when `(Nat.card G : A) = 0`.

## Main declarations

* `Representation.toSkewAlgHom`, `Representation.ofSkewAlgHom`, `Representation.skewAlgHomEquiv`:
  bijection between `A`-semilinear `k`-representations of `G` on `V` and `k`-algebra homomorphisms
  `SkewMonoidAlgebra A G →ₐ[k] Module.End k V` extending `Algebra.lsmul k k V`.
* `Representation.toSkewModule`, `Representation.isScalarTower_toSkewModule`,
  `Representation.isScalarTower_coeff_toSkewModule`: induced left `SkewMonoidAlgebra A G`-module
  structure on `V` and its `k`- and `A`-scalar towers.
* `Representation.toSkewSubmodule`, `Representation.ofSkewSubmodule`,
  `Representation.skewSubmoduleOrderIso`: carrier-preserving order isomorphism between
  `SkewMonoidAlgebra A G`-submodules of `V` and `G`-stable `A`-submodules of `V`.
* `Representation.map_toSkewAlgHom_iff`, `Representation.toSkewLinearMap`,
  `Representation.ofSkewLinearMap`, `Representation.skewLinearMapEquiv`,
  `Representation.skewLinearMapLinearEquiv`: equivalence (and `k`-linear isomorphism) between
  `SkewMonoidAlgebra A G`-linear maps and `A`-linear `G`-intertwiners.
* `Representation.commute_inv_natCard_unit`, `Representation.smul_inv_natCard_unit`,
  `Representation.semilinearReynolds`: centrality and `G`-invariance of `(|G| · 1_A)⁻¹` and the
  twisted Reynolds averaging operator on `V₁ →ₗ[A] V₂`.
* `Representation.semilinearMaschkeEquiv`,
  `Representation.exists_isSemilinearSubmodule_isCompl_of_retraction`: relative semilinear Maschke
  splitting of `G`-stable `A`-submodules admitting an `A`-linear retraction.
* `Representation.exists_isSemilinearSubmodule_isCompl_of_divisionRing`,
  `Representation.isSemisimpleModule_toSkewModule`: unconditional `G`-stable complementation and
  skew group algebra semisimplicity over division rings `D` with `(Nat.card G : D) ≠ 0`.
* `Representation.trivialMulSemiringAction`, `Representation.modularShearRep`,
  `Representation.exists_modular_nonsplit_semilinear`: characteristic-`2` modular non-splitting
  witness on `ZMod 2 × ZMod 2` when `(Nat.card G : A) = 0`.
-/

public section

namespace Representation

/-! ### 1. Skew monoid algebra equivalence for semilinear representations -/

section SkewAlgHom

variable {k G V : Type*} (A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
  [Monoid G] [MulSemiringAction G A] [SMulCommClass G k A]
  [AddCommMonoid V] [Module k V] [Module A V] [IsScalarTower k A V]

/-- Universal extension of an `A`-semilinear `k`-representation `ρ : Representation k G V` to a
`k`-algebra homomorphism `SkewMonoidAlgebra A G →ₐ[k] Module.End k V` sending `single g a` to
`v ↦ a • ρ g v`. -/
noncomputable def toSkewAlgHom (ρ : Representation k G V) [IsSemilinear A ρ] :
    SkewMonoidAlgebra A G →ₐ[k] Module.End k V :=
  SkewMonoidAlgebra.liftNCAlgHom (Algebra.lsmul k k V) ρ fun {a g} ↦
    LinearMap.ext fun v ↦ (IsSemilinear.apply_smul g a v).symm

/-- Definitional expansion of `Representation.toSkewAlgHom`. -/
theorem toSkewAlgHom_def (ρ : Representation k G V) [IsSemilinear A ρ] :
    ρ.toSkewAlgHom A =
      SkewMonoidAlgebra.liftNCAlgHom (Algebra.lsmul k k V) ρ (fun {a g} ↦
        LinearMap.ext fun v ↦ (IsSemilinear.apply_smul g a v).symm) :=
  (rfl)

/-- Action of `Representation.toSkewAlgHom` on a basis monomial `SkewMonoidAlgebra.single g a`. -/
@[simp, grind =]
theorem toSkewAlgHom_single (ρ : Representation k G V) [IsSemilinear A ρ]
    (g : G) (a : A) (v : V) :
    ρ.toSkewAlgHom A (SkewMonoidAlgebra.single g a) v = a • ρ g v := by
  change (SkewMonoidAlgebra.liftNC (Algebra.lsmul k k V).toRingHom.toAddMonoidHom ρ
    (SkewMonoidAlgebra.single g a)) v = a • ρ g v
  rw [SkewMonoidAlgebra.liftNC_single]
  rfl

/-- Evaluation of `Representation.toSkewAlgHom` on `SkewMonoidAlgebra.single 1 a` as left scalar
multiplication by `a`. -/
@[simp]
theorem toSkewAlgHom_single_one (ρ : Representation k G V) [IsSemilinear A ρ] (a : A) :
    ρ.toSkewAlgHom A (SkewMonoidAlgebra.single 1 a) = Algebra.lsmul k k V a := by
  ext v
  simp

/-- Pointwise evaluation of `Representation.toSkewAlgHom` on `SkewMonoidAlgebra.single 1 a`. -/
theorem toSkewAlgHom_single_one_apply (ρ : Representation k G V) [IsSemilinear A ρ]
    (a : A) (v : V) :
    ρ.toSkewAlgHom A (SkewMonoidAlgebra.single 1 a) v = a • v := by
  simp

/-- Evaluation of `Representation.toSkewAlgHom` on `SkewMonoidAlgebra.single g 1` recovers `ρ g`.
-/
@[simp]
theorem toSkewAlgHom_single_one_right (ρ : Representation k G V) [IsSemilinear A ρ] (g : G) :
    ρ.toSkewAlgHom A (SkewMonoidAlgebra.single g 1) = ρ g := by
  ext v
  simp

/-- Evaluation of `Representation.toSkewAlgHom` on `SkewMonoidAlgebra.of A G g` recovers `ρ g`. -/
theorem toSkewAlgHom_of (ρ : Representation k G V) [IsSemilinear A ρ] (g : G) :
    ρ.toSkewAlgHom A (SkewMonoidAlgebra.of A G g) = ρ g := by
  simp

/-- Pointwise evaluation of `Representation.toSkewAlgHom` on `SkewMonoidAlgebra.of A G g`. -/
theorem toSkewAlgHom_of_apply (ρ : Representation k G V) [IsSemilinear A ρ] (g : G) (v : V) :
    ρ.toSkewAlgHom A (SkewMonoidAlgebra.of A G g) v = ρ g v := by
  simp

end SkewAlgHom

section OfSkewAlgHom

variable {k G A V : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [Monoid G] [MulSemiringAction G A] [SMulCommClass G k A]
  [AddCommMonoid V] [Module k V]

/-- Recovery of the underlying `k`-linear representation `Representation k G V` from a `k`-algebra
homomorphism `F : SkewMonoidAlgebra A G →ₐ[k] Module.End k V`, sending `g` to
`F (SkewMonoidAlgebra.single g 1)`. -/
noncomputable def ofSkewAlgHom (F : SkewMonoidAlgebra A G →ₐ[k] Module.End k V) :
    Representation k G V where
  toFun g := F (SkewMonoidAlgebra.single g 1)
  map_one' := by
    rw [SkewMonoidAlgebra.single_one_one, map_one]
  map_mul' g h := by
    rw [← map_mul, SkewMonoidAlgebra.single_mul_single, smul_one, mul_one]

/-- Definitional expansion of `Representation.ofSkewAlgHom`. -/
theorem ofSkewAlgHom_def (F : SkewMonoidAlgebra A G →ₐ[k] Module.End k V) (g : G) :
    ofSkewAlgHom F g = F (SkewMonoidAlgebra.single g 1) :=
  (rfl)

/-- Pointwise action of `Representation.ofSkewAlgHom`. -/
@[simp, grind =]
theorem ofSkewAlgHom_apply (F : SkewMonoidAlgebra A G →ₐ[k] Module.End k V) (g : G) (v : V) :
    ofSkewAlgHom F g v = F (SkewMonoidAlgebra.single g 1) v :=
  (rfl)

end OfSkewAlgHom

section SkewAlgHomEquiv

variable {k G V : Type*} (A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
  [Monoid G] [MulSemiringAction G A] [SMulCommClass G k A]
  [AddCommMonoid V] [Module k V] [Module A V] [IsScalarTower k A V]

variable {A} in
/-- `ofSkewAlgHom F` is `A`-semilinear whenever `F` extends `Algebra.lsmul k k V` on
`SkewMonoidAlgebra.single 1`. -/
theorem isSemilinear_ofSkewAlgHom (F : SkewMonoidAlgebra A G →ₐ[k] Module.End k V)
    (hF : ∀ a : A, F (SkewMonoidAlgebra.single 1 a) = Algebra.lsmul k k V a) :
    IsSemilinear A (ofSkewAlgHom F) where
  apply_smul g a v := by
    have hmul :
        SkewMonoidAlgebra.single g (1 : A) * SkewMonoidAlgebra.single (1 : G) a =
          SkewMonoidAlgebra.single (1 : G) (g • a) * SkewMonoidAlgebra.single g (1 : A) := by
      simp [SkewMonoidAlgebra.single_mul_single]
    have h := congrArg (fun φ : Module.End k V ↦ φ v) (congrArg F hmul)
    simpa only [ofSkewAlgHom_apply, map_mul, mul_apply_eq_comp, hF, Algebra.lsmul_apply] using h

/-- Left-inverse identity `ofSkewAlgHom (ρ.toSkewAlgHom A) = ρ`. -/
@[simp]
theorem ofSkewAlgHom_toSkewAlgHom (ρ : Representation k G V) [IsSemilinear A ρ] :
    ofSkewAlgHom (ρ.toSkewAlgHom A) = ρ := by
  ext g v
  simp

variable {A} in
/-- Right-inverse identity `(ofSkewAlgHom F).toSkewAlgHom A = F` for algebra homomorphisms
extending `Algebra.lsmul k k V`. -/
theorem toSkewAlgHom_ofSkewAlgHom (F : SkewMonoidAlgebra A G →ₐ[k] Module.End k V)
    (hF : ∀ a : A, F (SkewMonoidAlgebra.single 1 a) = Algebra.lsmul k k V a) :
    let _ := isSemilinear_ofSkewAlgHom F hF
    (ofSkewAlgHom F).toSkewAlgHom A = F := by
  let _ := isSemilinear_ofSkewAlgHom F hF
  apply AlgHom.toAddMonoidHom_injective
  refine SkewMonoidAlgebra.addHom_ext fun g a ↦ LinearMap.ext fun v ↦ ?_
  have hdecomp : SkewMonoidAlgebra.single g a =
      SkewMonoidAlgebra.single (1 : G) a * SkewMonoidAlgebra.single g (1 : A) := by
    simp [SkewMonoidAlgebra.single_mul_single]
  change (ofSkewAlgHom F).toSkewAlgHom A (SkewMonoidAlgebra.single g a) v =
    F (SkewMonoidAlgebra.single g a) v
  rw [toSkewAlgHom_single, ofSkewAlgHom_apply, hdecomp, map_mul, mul_apply_eq_comp, hF,
    Algebra.lsmul_apply]

/-- Equivalence between `A`-semilinear `k`-representations of `G` on `V` and `k`-algebra
homomorphisms `SkewMonoidAlgebra A G →ₐ[k] Module.End k V` extending the scalar action of `A` on
`V`. -/
noncomputable def skewAlgHomEquiv :
    {ρ : Representation k G V // IsSemilinear A ρ} ≃
      {F : SkewMonoidAlgebra A G →ₐ[k] Module.End k V //
        ∀ a : A, F (SkewMonoidAlgebra.single 1 a) = Algebra.lsmul k k V a} where
  toFun ρ :=
    let _ := ρ.2
    ⟨ρ.1.toSkewAlgHom A, ρ.1.toSkewAlgHom_single_one A⟩
  invFun F := ⟨ofSkewAlgHom F.1, isSemilinear_ofSkewAlgHom F.1 F.2⟩
  left_inv ρ := by
    let _ := ρ.2
    exact Subtype.ext (ofSkewAlgHom_toSkewAlgHom A ρ.1)
  right_inv F := Subtype.ext (toSkewAlgHom_ofSkewAlgHom F.1 F.2)

/-- Forward action of `Representation.skewAlgHomEquiv`. -/
@[simp]
theorem skewAlgHomEquiv_apply (ρ : {ρ : Representation k G V // IsSemilinear A ρ}) :
    let _ := ρ.2
    (skewAlgHomEquiv A ρ).1 = ρ.1.toSkewAlgHom A :=
  (rfl)

/-- Inverse action of `Representation.skewAlgHomEquiv`. -/
@[simp]
theorem skewAlgHomEquiv_symm_apply
    (F : {F : SkewMonoidAlgebra A G →ₐ[k] Module.End k V //
      ∀ a : A, F (SkewMonoidAlgebra.single 1 a) = Algebra.lsmul k k V a}) :
    ((skewAlgHomEquiv A).symm F).1 = ofSkewAlgHom F.1 :=
  (rfl)

/-! ### 2. Induced `SkewMonoidAlgebra A G`-modules, submodules, and linear maps -/

/-- Left `SkewMonoidAlgebra A G`-module structure on `V` induced by an `A`-semilinear
representation `ρ` via `Module.compHom`. Activate locally via `let _ := ρ.toSkewModule A` since a
carrier `V` may carry multiple representations. -/
@[instance_reducible]
noncomputable def toSkewModule (ρ : Representation k G V) [IsSemilinear A ρ] :
    Module (SkewMonoidAlgebra A G) V :=
  Module.compHom V (ρ.toSkewAlgHom A).toRingHom

/-- Definitional expansion of `Representation.toSkewModule`. -/
theorem toSkewModule_def (ρ : Representation k G V) [IsSemilinear A ρ] :
    ρ.toSkewModule A = Module.compHom V (ρ.toSkewAlgHom A).toRingHom :=
  (rfl)

/-- Scalar action formula for `Representation.toSkewModule`. -/
theorem toSkewModule_smul (ρ : Representation k G V) [IsSemilinear A ρ]
    (x : SkewMonoidAlgebra A G) (v : V) :
    let _ := ρ.toSkewModule A
    x • v = ρ.toSkewAlgHom A x v :=
  (rfl)

/-- Action of a basis monomial `SkewMonoidAlgebra.single g a` under `Representation.toSkewModule`.
-/
theorem toSkewModule_single_smul (ρ : Representation k G V) [IsSemilinear A ρ]
    (g : G) (a : A) (v : V) :
    let _ := ρ.toSkewModule A
    SkewMonoidAlgebra.single g a • v = a • ρ g v := by
  let _ := ρ.toSkewModule A
  change ρ.toSkewAlgHom A (SkewMonoidAlgebra.single g a) v = a • ρ g v
  exact ρ.toSkewAlgHom_single A g a v

/-- Action of `SkewMonoidAlgebra.single 1 a` under `Representation.toSkewModule` agrees with scalar
multiplication by `a`. -/
theorem toSkewModule_single_one_smul (ρ : Representation k G V) [IsSemilinear A ρ]
    (a : A) (v : V) :
    let _ := ρ.toSkewModule A
    SkewMonoidAlgebra.single (1 : G) a • v = a • v := by
  let _ := ρ.toSkewModule A
  simpa using toSkewModule_single_smul A ρ 1 a v

/-- Action of `SkewMonoidAlgebra.of A G g` under `Representation.toSkewModule` agrees with `ρ g`.
-/
theorem toSkewModule_of_smul (ρ : Representation k G V) [IsSemilinear A ρ]
    (g : G) (v : V) :
    let _ := ρ.toSkewModule A
    SkewMonoidAlgebra.of A G g • v = ρ g v := by
  let _ := ρ.toSkewModule A
  simpa using toSkewModule_single_smul A ρ g 1 v

/-- `ρ.toSkewModule A` forms a scalar tower with the ground `k`-module structure on `V`. -/
theorem isScalarTower_toSkewModule (ρ : Representation k G V) [IsSemilinear A ρ] :
    let _ := ρ.toSkewModule A
    IsScalarTower k (SkewMonoidAlgebra A G) V := by
  let _ := ρ.toSkewModule A
  exact IsScalarTower.of_algebraMap_smul fun r v ↦ by
    change ρ.toSkewAlgHom A (algebraMap k (SkewMonoidAlgebra A G) r) v = r • v
    rw [AlgHom.commutes, Module.algebraMap_end_apply]

/-- `ρ.toSkewModule A` forms a scalar tower with the coefficient `A`-module structure on `V`. -/
theorem isScalarTower_coeff_toSkewModule (ρ : Representation k G V) [IsSemilinear A ρ] :
    let _ := ρ.toSkewModule A
    IsScalarTower A (SkewMonoidAlgebra A G) V := by
  let _ := ρ.toSkewModule A
  refine ⟨fun a x v ↦ ?_⟩
  have hax : a • x = SkewMonoidAlgebra.single (1 : G) a * x := by
    ext g
    simp [SkewMonoidAlgebra.coeff_single_one_mul]
  rw [hax, mul_smul, toSkewModule_single_one_smul]

/-- Promotion of a `G`-stable `A`-submodule `U : Submodule A V` to a `SkewMonoidAlgebra A G`-
submodule of `V` with the exact same carrier. -/
noncomputable def toSkewSubmodule (ρ : Representation k G V) [IsSemilinear A ρ]
    (U : Submodule A V) (hU : ρ.IsSemilinearSubmodule U) :
    let _ := ρ.toSkewModule A
    Submodule (SkewMonoidAlgebra A G) V :=
  let _ := ρ.toSkewModule A
  { carrier := U
    add_mem' := U.add_mem'
    zero_mem' := U.zero_mem'
    smul_mem' := fun x v hv ↦ by
      change ρ.toSkewAlgHom A x v ∈ U
      induction x using SkewMonoidAlgebra.induction_on with
      | zero => simp
      | single g a =>
        rw [toSkewAlgHom_single]
        exact U.smul_mem a ((isSemilinearSubmodule_iff ρ U).mp hU g v hv)
      | add x y hx hy =>
        rw [map_add, LinearMap.add_apply]
        exact U.add_mem hx hy }

/-- Underlying carrier of `Representation.toSkewSubmodule`. -/
@[simp]
theorem coe_toSkewSubmodule (ρ : Representation k G V) [IsSemilinear A ρ]
    (U : Submodule A V) (hU : ρ.IsSemilinearSubmodule U) :
    (ρ.toSkewSubmodule A U hU : Set V) = U :=
  (rfl)

/-- Membership characterization for `Representation.toSkewSubmodule`. -/
@[simp, grind =]
theorem mem_toSkewSubmodule_iff (ρ : Representation k G V) [IsSemilinear A ρ]
    (U : Submodule A V) (hU : ρ.IsSemilinearSubmodule U) (v : V) :
    v ∈ ρ.toSkewSubmodule A U hU ↔ v ∈ U :=
  Iff.rfl

/-- Underlying `A`-submodule of a `SkewMonoidAlgebra A G`-submodule of `V`. -/
noncomputable def ofSkewSubmodule (ρ : Representation k G V) [IsSemilinear A ρ]
    (W : @Submodule (SkewMonoidAlgebra A G) V _ _ (ρ.toSkewModule A)) :
    Submodule A V :=
  let _ := ρ.toSkewModule A
  { carrier := W
    add_mem' := W.add_mem'
    zero_mem' := W.zero_mem'
    smul_mem' := fun a v hv ↦ by
      have hmem := W.smul_mem (SkewMonoidAlgebra.single (1 : G) a) hv
      change ρ.toSkewAlgHom A (SkewMonoidAlgebra.single (1 : G) a) v ∈ W at hmem
      simpa using hmem }

/-- Underlying carrier of `Representation.ofSkewSubmodule`. -/
@[simp]
theorem coe_ofSkewSubmodule (ρ : Representation k G V) [IsSemilinear A ρ]
    (W : @Submodule (SkewMonoidAlgebra A G) V _ _ (ρ.toSkewModule A)) :
    (ρ.ofSkewSubmodule A W : Set V) = W :=
  (rfl)

/-- Membership characterization for `Representation.ofSkewSubmodule`. -/
@[simp, grind =]
theorem mem_ofSkewSubmodule_iff (ρ : Representation k G V) [IsSemilinear A ρ]
    (W : @Submodule (SkewMonoidAlgebra A G) V _ _ (ρ.toSkewModule A)) (v : V) :
    v ∈ ρ.ofSkewSubmodule A W ↔ v ∈ W :=
  Iff.rfl

/-- Every `SkewMonoidAlgebra A G`-submodule of `V` restricts to a `G`-stable `A`-submodule. -/
theorem isSemilinearSubmodule_ofSkewSubmodule (ρ : Representation k G V) [IsSemilinear A ρ]
    (W : @Submodule (SkewMonoidAlgebra A G) V _ _ (ρ.toSkewModule A)) :
    ρ.IsSemilinearSubmodule (ρ.ofSkewSubmodule A W) := by
  let _ := ρ.toSkewModule A
  rw [isSemilinearSubmodule_iff]
  intro g v hv
  have hmem := W.smul_mem (SkewMonoidAlgebra.single g (1 : A)) hv
  change ρ.toSkewAlgHom A (SkewMonoidAlgebra.single g (1 : A)) v ∈ W at hmem
  simpa using hmem

/-- Carrier-preserving order isomorphism between `SkewMonoidAlgebra A G`-submodules of `V` and
`G`-stable `A`-submodules of `V`. -/
noncomputable def skewSubmoduleOrderIso (ρ : Representation k G V) [IsSemilinear A ρ] :
    (@Submodule (SkewMonoidAlgebra A G) V _ _ (ρ.toSkewModule A)) ≃o
      {U : Submodule A V // ρ.IsSemilinearSubmodule U} :=
  let _ := ρ.toSkewModule A
  { toFun := fun W ↦ ⟨ρ.ofSkewSubmodule A W, ρ.isSemilinearSubmodule_ofSkewSubmodule A W⟩
    invFun := fun U ↦ ρ.toSkewSubmodule A U.1 U.2
    left_inv := fun _ ↦ SetLike.ext fun _ ↦ Iff.rfl
    right_inv := fun _ ↦ Subtype.ext (SetLike.ext fun _ ↦ Iff.rfl)
    map_rel_iff' := Iff.rfl }

/-- Forward action of `Representation.skewSubmoduleOrderIso`. -/
@[simp]
theorem skewSubmoduleOrderIso_apply_coe (ρ : Representation k G V) [IsSemilinear A ρ]
    (W : @Submodule (SkewMonoidAlgebra A G) V _ _ (ρ.toSkewModule A)) :
    (ρ.skewSubmoduleOrderIso A W).1 = ρ.ofSkewSubmodule A W :=
  (rfl)

/-- Inverse action of `Representation.skewSubmoduleOrderIso`. -/
@[simp]
theorem skewSubmoduleOrderIso_symm_apply (ρ : Representation k G V) [IsSemilinear A ρ]
    (U : {U : Submodule A V // ρ.IsSemilinearSubmodule U}) :
    (ρ.skewSubmoduleOrderIso A).symm U = ρ.toSkewSubmodule A U.1 U.2 :=
  (rfl)

/-- Two `G`-stable `A`-submodules are complementary in `Submodule A V` if and only if their
promoted `SkewMonoidAlgebra A G`-submodules are complementary in
`Submodule (SkewMonoidAlgebra A G) V`. -/
theorem isCompl_toSkewSubmodule_iff (ρ : Representation k G V) [IsSemilinear A ρ]
    {U₁ U₂ : Submodule A V} (hU₁ : ρ.IsSemilinearSubmodule U₁)
    (hU₂ : ρ.IsSemilinearSubmodule U₂) :
    let _ := ρ.toSkewModule A
    IsCompl (ρ.toSkewSubmodule A U₁ hU₁) (ρ.toSkewSubmodule A U₂ hU₂) ↔ IsCompl U₁ U₂ := by
  let _ := ρ.toSkewModule A
  constructor
  · rintro ⟨hdisj, hcodisj⟩
    refine ⟨disjoint_iff_inf_le.mpr fun v hv ↦ ?_, codisjoint_iff_le_sup.mpr fun v _ ↦ ?_⟩
    · have h0 : v ∈ (⊥ : Submodule (SkewMonoidAlgebra A G) V) := hdisj.le_bot hv
      rw [Submodule.mem_bot] at h0 ⊢
      exact h0
    · have htop : v ∈ ρ.toSkewSubmodule A U₁ hU₁ ⊔ ρ.toSkewSubmodule A U₂ hU₂ :=
        hcodisj.top_le Submodule.mem_top
      rcases Submodule.mem_sup.mp htop with ⟨x, hx, y, hy, rfl⟩
      exact Submodule.mem_sup.mpr ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨hdisj, hcodisj⟩
    refine ⟨disjoint_iff_inf_le.mpr fun v hv ↦ ?_, codisjoint_iff_le_sup.mpr fun v _ ↦ ?_⟩
    · have h0 : v ∈ (⊥ : Submodule A V) := hdisj.le_bot hv
      rw [Submodule.mem_bot] at h0 ⊢
      exact h0
    · have htop : v ∈ U₁ ⊔ U₂ := hcodisj.top_le Submodule.mem_top
      rcases Submodule.mem_sup.mp htop with ⟨x, hx, y, hy, rfl⟩
      exact Submodule.mem_sup.mpr ⟨x, hx, y, hy, rfl⟩

end SkewAlgHomEquiv

section SkewLinearMaps

variable {k G V₁ V₂ : Type*} (A : Type*) [CommSemiring k] [Semiring A] [Algebra k A]
  [Monoid G] [MulSemiringAction G A] [SMulCommClass G k A]
  [AddCommMonoid V₁] [Module k V₁] [Module A V₁] [IsScalarTower k A V₁]
  [AddCommMonoid V₂] [Module k V₂] [Module A V₂] [IsScalarTower k A V₂]

/-- An additive map `f : V₁ →+ V₂` commutes with the `SkewMonoidAlgebra A G`-actions of `ρ₁` and
`ρ₂` if and only if it is `A`-linear and `G`-equivariant. -/
theorem map_toSkewAlgHom_iff (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (f : V₁ →+ V₂) :
    (∀ (x : SkewMonoidAlgebra A G) (v : V₁),
      f (ρ₁.toSkewAlgHom A x v) = ρ₂.toSkewAlgHom A x (f v)) ↔
      (∀ (a : A) (v : V₁), f (a • v) = a • f v) ∧
        ∀ (g : G) (v : V₁), f (ρ₁ g v) = ρ₂ g (f v) := by
  constructor
  · intro hf
    refine ⟨fun a v ↦ ?_, fun g v ↦ ?_⟩
    · simpa using hf (SkewMonoidAlgebra.single 1 a) v
    · simpa using hf (SkewMonoidAlgebra.single g 1) v
  · rintro ⟨ha, hg⟩ x v
    induction x using SkewMonoidAlgebra.induction_on with
    | zero => simp
    | single g a =>
      rw [toSkewAlgHom_single, toSkewAlgHom_single, ha, hg]
    | add x y hx hy =>
      rw [map_add, LinearMap.add_apply, map_add, hx, hy, map_add, LinearMap.add_apply]

/-- Promotion of an `A`-linear `G`-intertwining map `f : V₁ →ₗ[A] V₂` to a
`SkewMonoidAlgebra A G`-linear map between `ρ₁.toSkewModule A` and `ρ₂.toSkewModule A`. -/
noncomputable def toSkewLinearMap (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂]
    (f : V₁ →ₗ[A] V₂) (hf : IsSemilinearIntertwining ρ₁ ρ₂ f) :
    let _ := ρ₁.toSkewModule A
    let _ := ρ₂.toSkewModule A
    V₁ →ₗ[SkewMonoidAlgebra A G] V₂ :=
  let _ := ρ₁.toSkewModule A
  let _ := ρ₂.toSkewModule A
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun x v ↦
      (map_toSkewAlgHom_iff A ρ₁ ρ₂ f.toAddMonoidHom).mpr
        ⟨f.map_smul, (isSemilinearIntertwining_iff ρ₁ ρ₂ f).mp hf⟩ x v }

/-- Pointwise evaluation of `Representation.toSkewLinearMap`. -/
@[simp, grind =]
theorem toSkewLinearMap_apply (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂]
    (f : V₁ →ₗ[A] V₂) (hf : IsSemilinearIntertwining ρ₁ ρ₂ f) (v : V₁) :
    toSkewLinearMap A ρ₁ ρ₂ f hf v = f v :=
  (rfl)

/-- Underlying `A`-linear map of a `SkewMonoidAlgebra A G`-linear map between `ρ₁.toSkewModule A`
and `ρ₂.toSkewModule A`. -/
noncomputable def ofSkewLinearMap (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂]
    (F : @LinearMap (SkewMonoidAlgebra A G) (SkewMonoidAlgebra A G) _ _ (RingHom.id _)
      V₁ V₂ _ _ (ρ₁.toSkewModule A) (ρ₂.toSkewModule A)) :
    V₁ →ₗ[A] V₂ :=
  let _ := ρ₁.toSkewModule A
  let _ := ρ₂.toSkewModule A
  { toFun := F
    map_add' := F.map_add
    map_smul' := fun a v ↦
      ((map_toSkewAlgHom_iff A ρ₁ ρ₂ F.toAddMonoidHom).mp F.map_smul).1 a v }

/-- Pointwise evaluation of `Representation.ofSkewLinearMap`. -/
@[simp, grind =]
theorem ofSkewLinearMap_apply (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂]
    (F : @LinearMap (SkewMonoidAlgebra A G) (SkewMonoidAlgebra A G) _ _ (RingHom.id _)
      V₁ V₂ _ _ (ρ₁.toSkewModule A) (ρ₂.toSkewModule A)) (v : V₁) :
    ofSkewLinearMap A ρ₁ ρ₂ F v = F v :=
  (rfl)

/-- Every `SkewMonoidAlgebra A G`-linear map between `ρ₁.toSkewModule A` and `ρ₂.toSkewModule A`
is an `A`-linear `G`-intertwiner. -/
theorem isSemilinearIntertwining_ofSkewLinearMap
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂]
    (F : @LinearMap (SkewMonoidAlgebra A G) (SkewMonoidAlgebra A G) _ _ (RingHom.id _)
      V₁ V₂ _ _ (ρ₁.toSkewModule A) (ρ₂.toSkewModule A)) :
    IsSemilinearIntertwining ρ₁ ρ₂ (ofSkewLinearMap A ρ₁ ρ₂ F) := by
  let _ := ρ₁.toSkewModule A
  let _ := ρ₂.toSkewModule A
  rw [isSemilinearIntertwining_iff]
  exact ((map_toSkewAlgHom_iff A ρ₁ ρ₂ F.toAddMonoidHom).mp F.map_smul).2

/-- Equivalence between `SkewMonoidAlgebra A G`-linear maps `V₁ → V₂` and `A`-linear
`G`-intertwiners `{f : V₁ →ₗ[A] V₂ // IsSemilinearIntertwining ρ₁ ρ₂ f}`. -/
noncomputable def skewLinearMapEquiv (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] :
    (@LinearMap (SkewMonoidAlgebra A G) (SkewMonoidAlgebra A G) _ _ (RingHom.id _)
      V₁ V₂ _ _ (ρ₁.toSkewModule A) (ρ₂.toSkewModule A)) ≃
      {f : V₁ →ₗ[A] V₂ // IsSemilinearIntertwining ρ₁ ρ₂ f} :=
  let _ := ρ₁.toSkewModule A
  let _ := ρ₂.toSkewModule A
  { toFun := fun F ↦ ⟨ofSkewLinearMap A ρ₁ ρ₂ F, isSemilinearIntertwining_ofSkewLinearMap A ρ₁ ρ₂ F⟩
    invFun := fun f ↦ toSkewLinearMap A ρ₁ ρ₂ f.1 f.2
    left_inv := fun _ ↦ LinearMap.ext fun _ ↦ rfl
    right_inv := fun _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl) }

/-- Underlying `A`-linear map of `Representation.skewLinearMapEquiv`. -/
@[simp]
theorem skewLinearMapEquiv_apply_coe (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂]
    (F : @LinearMap (SkewMonoidAlgebra A G) (SkewMonoidAlgebra A G) _ _ (RingHom.id _)
      V₁ V₂ _ _ (ρ₁.toSkewModule A) (ρ₂.toSkewModule A)) :
    (skewLinearMapEquiv A ρ₁ ρ₂ F).1 = ofSkewLinearMap A ρ₁ ρ₂ F :=
  (rfl)

/-- Inverse action of `Representation.skewLinearMapEquiv`. -/
@[simp]
theorem skewLinearMapEquiv_symm_apply (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂]
    (f : {f : V₁ →ₗ[A] V₂ // IsSemilinearIntertwining ρ₁ ρ₂ f}) :
    (skewLinearMapEquiv A ρ₁ ρ₂).symm f = toSkewLinearMap A ρ₁ ρ₂ f.1 f.2 :=
  (rfl)

/-- Scalar multiplication by `SkewMonoidAlgebra A G` via `ρ₂.toSkewModule A` commutes with the
ground `k`-module structure on `V₂`. -/
theorem smulCommClass_toSkewModule (ρ₂ : Representation k G V₂) [IsSemilinear A ρ₂] :
    let _ := ρ₂.toSkewModule A
    SMulCommClass (SkewMonoidAlgebra A G) k V₂ := by
  let _ := ρ₂.toSkewModule A
  refine ⟨fun x r v ↦ ?_⟩
  rw [toSkewModule_smul, (ρ₂.toSkewAlgHom A x).map_smul, toSkewModule_smul]

/-- `k`-linear isomorphism between `SkewMonoidAlgebra A G`-linear maps `V₁ → V₂` and
`semilinearIntertwiningSubmodule k A ρ₁ ρ₂` when `A`- and `k`-scalars commute on `V₂`. -/
noncomputable def skewLinearMapLinearEquiv
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] [SMulCommClass A k V₂] :
    let _ := ρ₁.toSkewModule A
    let _ := ρ₂.toSkewModule A
    let _ := smulCommClass_toSkewModule A ρ₂
    (@LinearMap (SkewMonoidAlgebra A G) (SkewMonoidAlgebra A G) _ _ (RingHom.id _)
      V₁ V₂ _ _ (ρ₁.toSkewModule A) (ρ₂.toSkewModule A)) ≃ₗ[k]
      semilinearIntertwiningSubmodule k A ρ₁ ρ₂ :=
  let _ := ρ₁.toSkewModule A
  let _ := ρ₂.toSkewModule A
  let _ := smulCommClass_toSkewModule A ρ₂
  { toFun := fun F ↦
      ⟨ofSkewLinearMap A ρ₁ ρ₂ F,
        (mem_semilinearIntertwiningSubmodule_iff).mpr
          (isSemilinearIntertwining_ofSkewLinearMap A ρ₁ ρ₂ F)⟩
    invFun := fun f ↦
      toSkewLinearMap A ρ₁ ρ₂ f.1 ((mem_semilinearIntertwiningSubmodule_iff).mp f.2)
    left_inv := fun _ ↦ LinearMap.ext fun _ ↦ rfl
    right_inv := fun _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
    map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
    map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl) }

/-- Underlying `A`-linear map of `Representation.skewLinearMapLinearEquiv`. -/
@[simp]
theorem coe_skewLinearMapLinearEquiv_apply
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] [SMulCommClass A k V₂]
    (F : @LinearMap (SkewMonoidAlgebra A G) (SkewMonoidAlgebra A G) _ _ (RingHom.id _)
      V₁ V₂ _ _ (ρ₁.toSkewModule A) (ρ₂.toSkewModule A)) :
    ((skewLinearMapLinearEquiv A ρ₁ ρ₂ F : semilinearIntertwiningSubmodule k A ρ₁ ρ₂) :
      V₁ →ₗ[A] V₂) = ofSkewLinearMap A ρ₁ ρ₂ F :=
  (rfl)

/-- Inverse action of `Representation.skewLinearMapLinearEquiv`. -/
@[simp]
theorem skewLinearMapLinearEquiv_symm_apply
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] [SMulCommClass A k V₂]
    (f : semilinearIntertwiningSubmodule k A ρ₁ ρ₂) :
    let _ := ρ₁.toSkewModule A
    let _ := ρ₂.toSkewModule A
    let _ := smulCommClass_toSkewModule A ρ₂
    (skewLinearMapLinearEquiv A ρ₁ ρ₂).symm f =
      toSkewLinearMap A ρ₁ ρ₂ f.1 ((mem_semilinearIntertwiningSubmodule_iff).mp f.2) :=
  (rfl)

end SkewLinearMaps

/-! ### 3. Twisted Reynolds averaging operator -/

section UnitCardCentral

variable {G A : Type*} [Ring A]

/-- If `(Nat.card G : A)` is a two-sided unit `hu` in a (possibly noncommutative) ring `A`, then
its inverse `(↑hu.unit⁻¹ : A)` commutes with every element of `A`. -/
theorem commute_inv_natCard_unit (hu : IsUnit (Nat.card G : A)) (a : A) :
    Commute (↑hu.unit⁻¹ : A) a :=
  (Nat.cast_commute (Nat.card G) a).units_inv_left

end UnitCardCentral

section UnitCardSmul

variable {G A : Type*} [Ring A] [Monoid G] [MulSemiringAction G A]

/-- If `(Nat.card G : A)` is a two-sided unit `hu` in a ring `A` carrying a multiplicative
semiring action of `G`, then `(↑hu.unit⁻¹ : A)` is fixed by every `g : G`. -/
theorem smul_inv_natCard_unit (hu : IsUnit (Nat.card G : A)) (g : G) :
    g • (↑hu.unit⁻¹ : A) = (↑hu.unit⁻¹ : A) := by
  have hcast : g • (hu.unit : A) = (hu.unit : A) := by
    rw [IsUnit.unit_spec]
    exact map_natCast (MulSemiringAction.toRingHom G A g) (Nat.card G)
  have hmul : (hu.unit : A) * (g • (↑hu.unit⁻¹ : A)) = 1 :=
    calc
      (hu.unit : A) * (g • (↑hu.unit⁻¹ : A))
        = (g • (hu.unit : A)) * (g • (↑hu.unit⁻¹ : A)) := by rw [hcast]
      _ = g • ((hu.unit : A) * (↑hu.unit⁻¹ : A)) := (smul_mul' g _ _).symm
      _ = 1 := by simp
  calc
    g • (↑hu.unit⁻¹ : A)
      = ((↑hu.unit⁻¹ : A) * (hu.unit : A)) * (g • (↑hu.unit⁻¹ : A)) := by simp
    _ = (↑hu.unit⁻¹ : A) * ((hu.unit : A) * (g • (↑hu.unit⁻¹ : A))) := mul_assoc _ _ _
    _ = (↑hu.unit⁻¹ : A) := by rw [hmul, mul_one]

end UnitCardSmul

section Reynolds

variable {k G A V₁ V₂ : Type*} [Ring k] [Ring A] [Group G] [MulSemiringAction G A]
  [AddCommGroup V₁] [Module k V₁] [Module A V₁]
  [AddCommGroup V₂] [Module k V₂] [Module A V₂]

/-- Twisted Reynolds averaging operator sending an `A`-linear map `f : V₁ →ₗ[A] V₂` between
`A`-semilinear representations of a finite group `G` (with `hu : IsUnit (Nat.card G : A)`) to
`v ↦ (↑hu.unit⁻¹ : A) • ∑ g : G, ρ₂ g (f (ρ₁ g⁻¹ v))`. -/
noncomputable def semilinearReynolds [Finite G] (hu : IsUnit (Nat.card G : A))
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (f : V₁ →ₗ[A] V₂) : V₁ →ₗ[A] V₂ :=
  let _ := Fintype.ofFinite G
  { toFun := fun v ↦ (↑hu.unit⁻¹ : A) • ∑ g : G, ρ₂ g (f (ρ₁ g⁻¹ v))
    map_add' := fun v w ↦ by
      simp only [map_add, Finset.sum_add_distrib, smul_add]
    map_smul' := fun a v ↦ by
      have hterm : ∀ g : G, ρ₂ g (f (ρ₁ g⁻¹ (a • v))) = a • ρ₂ g (f (ρ₁ g⁻¹ v)) := fun g ↦ by
        rw [IsSemilinear.apply_smul, map_smul, IsSemilinear.apply_smul, smul_inv_smul]
      simp only [hterm, ← Finset.smul_sum, ← mul_smul, (commute_inv_natCard_unit hu a).eq,
        RingHom.id_apply] }

/-- Definitional expansion of `Representation.semilinearReynolds`. -/
theorem semilinearReynolds_def [Finite G] (hu : IsUnit (Nat.card G : A))
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (f : V₁ →ₗ[A] V₂) (v : V₁) :
    let _ := Fintype.ofFinite G
    semilinearReynolds hu ρ₁ ρ₂ f v = (↑hu.unit⁻¹ : A) • ∑ g : G, ρ₂ g (f (ρ₁ g⁻¹ v)) :=
  (rfl)

/-- Pointwise formula for `semilinearReynolds` under any `[Fintype G]` instance. -/
@[simp, grind =]
theorem semilinearReynolds_apply [Fintype G] (hu : IsUnit (Nat.card G : A))
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (f : V₁ →ₗ[A] V₂) (v : V₁) :
    semilinearReynolds hu ρ₁ ρ₂ f v =
      (↑hu.unit⁻¹ : A) • ∑ g : G, ρ₂ g (f (ρ₁ g⁻¹ v)) := by
  change (↑hu.unit⁻¹ : A) • @Finset.sum G V₂ _ (@Finset.univ G (Fintype.ofFinite G)) _ = _
  congr 2
  exact Subsingleton.elim (α := Fintype G) (Fintype.ofFinite G) ‹Fintype G› ▸ rfl

/-- The twisted Reynolds average `semilinearReynolds hu ρ₁ ρ₂ f` is an `A`-linear
`G`-intertwiner. -/
theorem isSemilinearIntertwining_semilinearReynolds [Finite G] (hu : IsUnit (Nat.card G : A))
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (f : V₁ →ₗ[A] V₂) :
    IsSemilinearIntertwining ρ₁ ρ₂ (semilinearReynolds hu ρ₁ ρ₂ f) := by
  let _ := Fintype.ofFinite G
  rw [isSemilinearIntertwining_iff]
  intro h v
  rw [semilinearReynolds_apply, semilinearReynolds_apply,
    IsSemilinear.apply_smul, smul_inv_natCard_unit hu h, map_sum]
  congr 1
  refine Fintype.sum_bijective (h⁻¹ * ·) (Group.mulLeft_bijective h⁻¹) _ _ fun g ↦ ?_
  rw [mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp,
    ρ₂.self_inv_apply]

/-- `semilinearReynolds` fixes every map `f : V₁ →ₗ[A] V₂` that is already an `A`-linear
`G`-intertwiner. -/
theorem semilinearReynolds_eq_self_of_intertwining [Finite G] (hu : IsUnit (Nat.card G : A))
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] {f : V₁ →ₗ[A] V₂}
    (hf : IsSemilinearIntertwining ρ₁ ρ₂ f) :
    semilinearReynolds hu ρ₁ ρ₂ f = f := by
  let _ := Fintype.ofFinite G
  ext v
  rw [semilinearReynolds_apply]
  have hterm : ∀ g : G, ρ₂ g (f (ρ₁ g⁻¹ v)) = f v := fun g ↦ by
    rw [← (isSemilinearIntertwining_iff ρ₁ ρ₂ f).mp hf g (ρ₁ g⁻¹ v), ρ₁.self_inv_apply]
  have hsum : (∑ g : G, ρ₂ g (f (ρ₁ g⁻¹ v))) = (Nat.card G : A) • f v := by
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
      Nat.cast_smul_eq_nsmul]
  rw [hsum, ← mul_smul, hu.val_inv_mul, one_smul]

/-- Idempotence of the twisted Reynolds operator. -/
@[simp]
theorem semilinearReynolds_idem [Finite G] (hu : IsUnit (Nat.card G : A))
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂)
    [IsSemilinear A ρ₁] [IsSemilinear A ρ₂] (f : V₁ →ₗ[A] V₂) :
    semilinearReynolds hu ρ₁ ρ₂ (semilinearReynolds hu ρ₁ ρ₂ f) =
      semilinearReynolds hu ρ₁ ρ₂ f :=
  semilinearReynolds_eq_self_of_intertwining hu
    (isSemilinearIntertwining_semilinearReynolds hu ρ₁ ρ₂ f)

end Reynolds

/-! ### 4. Semilinear Maschke splitting and complete reducibility over division rings -/

section RelativeMaschke

variable {k G A V : Type*} [Ring k] [Ring A] [Group G] [Finite G] [MulSemiringAction G A]
  [AddCommGroup V] [Module k V] [Module A V] [SMul k A] [IsScalarTower k A V]

/-- Averaging an `A`-linear retraction `p : V →ₗ[A] U` onto a `G`-stable `A`-submodule `U` yields
an `A`-linear `G`-equivariant retraction onto `U`. -/
theorem semilinearReynolds_comp_subtype (hu : IsUnit (Nat.card G : A))
    (ρ : Representation k G V) [IsSemilinear A ρ]
    {U : Submodule A V} (hU : ρ.IsSemilinearSubmodule U)
    {p : V →ₗ[A] U} (hp : p.comp U.subtype = LinearMap.id) :
    (semilinearReynolds hu ρ (ρ.semilinearSubrep hU) p).comp U.subtype = LinearMap.id := by
  let _ := Fintype.ofFinite G
  ext u
  have hp_apply : ∀ x : U, p x.1 = x := fun x ↦ DFunLike.congr_fun hp x
  have hterm : ∀ g : G, ρ.semilinearSubrep hU g (p (ρ g⁻¹ u.1)) = u := fun g ↦ by
    have hmem : ρ g⁻¹ u.1 ∈ U := (isSemilinearSubmodule_iff ρ U).mp hU g⁻¹ u.1 u.2
    have hp_g : p (ρ g⁻¹ u.1) = ⟨ρ g⁻¹ u.1, hmem⟩ := hp_apply ⟨ρ g⁻¹ u.1, hmem⟩
    rw [hp_g]
    apply Subtype.ext
    rw [coe_semilinearSubrep_apply, ρ.self_inv_apply]
  rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply, semilinearReynolds_apply]
  have hsum : (∑ g : G, ρ.semilinearSubrep hU g (p (ρ g⁻¹ u.1))) = (Nat.card G : A) • u := by
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
      Nat.cast_smul_eq_nsmul]
  rw [hsum, ← mul_smul, hu.val_inv_mul, one_smul]

/-- Existence of an `A`-linear `G`-intertwining retraction onto any `G`-stable `A`-submodule `U`
that admits an `A`-linear retraction when `IsUnit (Nat.card G : A)`. -/
theorem exists_isSemilinearIntertwining_retraction (hu : IsUnit (Nat.card G : A))
    (ρ : Representation k G V) [IsSemilinear A ρ]
    {U : Submodule A V} (hU : ρ.IsSemilinearSubmodule U)
    (hp : ∃ p : V →ₗ[A] U, p.comp U.subtype = LinearMap.id) :
    ∃ q : V →ₗ[A] U,
      IsSemilinearIntertwining ρ (ρ.semilinearSubrep hU) q ∧ q.comp U.subtype = LinearMap.id := by
  rcases hp with ⟨p, hp⟩
  exact ⟨semilinearReynolds hu ρ (ρ.semilinearSubrep hU) p,
    isSemilinearIntertwining_semilinearReynolds hu ρ (ρ.semilinearSubrep hU) p,
    semilinearReynolds_comp_subtype hu ρ hU hp⟩

end RelativeMaschke

section SemilinearComplEquiv

variable {k G A V : Type*} [Ring k] [Ring A] [Monoid G]
  [AddCommGroup V] [Module k V] [Module A V] [SMul k A] [IsScalarTower k A V]

/-- Direct-sum decomposition
`SemilinearEquiv A ((ρ.semilinearSubrep hU).prod (ρ.semilinearSubrep hW)) ρ` induced by
complementary `G`-stable `A`-submodules `U` and `W` (`IsCompl U W`), sending `(u, w)` to
`u + w`. -/
noncomputable def semilinearMaschkeEquiv (ρ : Representation k G V)
    {U W : Submodule A V} (hU : ρ.IsSemilinearSubmodule U) (hW : ρ.IsSemilinearSubmodule W)
    (hCompl : IsCompl U W) :
    SemilinearEquiv A ((ρ.semilinearSubrep hU).prod (ρ.semilinearSubrep hW)) ρ where
  toLinearEquiv := Submodule.prodEquivOfIsCompl U W hCompl
  isIntertwining' g x := by
    change (ρ.semilinearSubrep hU g x.1 : V) + (ρ.semilinearSubrep hW g x.2 : V) =
      ρ g ((x.1 : V) + (x.2 : V))
    rw [coe_semilinearSubrep_apply, coe_semilinearSubrep_apply, map_add]

/-- Underlying `A`-linear equivalence of `Representation.semilinearMaschkeEquiv`. -/
theorem semilinearMaschkeEquiv_def (ρ : Representation k G V)
    {U W : Submodule A V} (hU : ρ.IsSemilinearSubmodule U) (hW : ρ.IsSemilinearSubmodule W)
    (hCompl : IsCompl U W) :
    (semilinearMaschkeEquiv ρ hU hW hCompl).toLinearEquiv =
      Submodule.prodEquivOfIsCompl U W hCompl :=
  (rfl)

/-- Pointwise evaluation of `Representation.semilinearMaschkeEquiv`. -/
@[simp, grind =]
theorem semilinearMaschkeEquiv_apply (ρ : Representation k G V)
    {U W : Submodule A V} (hU : ρ.IsSemilinearSubmodule U) (hW : ρ.IsSemilinearSubmodule W)
    (hCompl : IsCompl U W) (x : U × W) :
    semilinearMaschkeEquiv ρ hU hW hCompl x = (x.1 : V) + (x.2 : V) :=
  (rfl)

/-- Inverse of `Representation.semilinearMaschkeEquiv` on elements of the first summand `U`. -/
@[simp, grind =]
theorem semilinearMaschkeEquiv_symm_apply_left (ρ : Representation k G V)
    {U W : Submodule A V} (hU : ρ.IsSemilinearSubmodule U) (hW : ρ.IsSemilinearSubmodule W)
    (hCompl : IsCompl U W) (u : U) :
    (semilinearMaschkeEquiv ρ hU hW hCompl).symm (u : V) = (u, 0) := by
  rw [← SemilinearEquiv.coe_toLinearEquiv, SemilinearEquiv.toLinearEquiv_symm,
    semilinearMaschkeEquiv_def, Submodule.prodEquivOfIsCompl_symm_apply_left]

/-- Inverse of `Representation.semilinearMaschkeEquiv` on elements of the second summand `W`. -/
@[simp, grind =]
theorem semilinearMaschkeEquiv_symm_apply_right (ρ : Representation k G V)
    {U W : Submodule A V} (hU : ρ.IsSemilinearSubmodule U) (hW : ρ.IsSemilinearSubmodule W)
    (hCompl : IsCompl U W) (w : W) :
    (semilinearMaschkeEquiv ρ hU hW hCompl).symm (w : V) = (0, w) := by
  rw [← SemilinearEquiv.coe_toLinearEquiv, SemilinearEquiv.toLinearEquiv_symm,
    semilinearMaschkeEquiv_def, Submodule.prodEquivOfIsCompl_symm_apply_right]

end SemilinearComplEquiv

section RelativeMaschkeCompl

variable {k G A V : Type*} [Ring k] [Ring A] [Group G] [Finite G] [MulSemiringAction G A]
  [AddCommGroup V] [Module k V] [Module A V] [SMul k A] [IsScalarTower k A V]

/-- Relative semilinear Maschke theorem: if `(Nat.card G : A)` is a unit in `A` and `U` is a
`G`-stable `A`-submodule admitting an `A`-linear retraction `p : V →ₗ[A] U`, then `U` admits a
`G`-stable `A`-submodule complement `W` (`IsCompl U W`) together with the direct-sum isomorphism
`SemilinearEquiv A ((ρ.semilinearSubrep hU).prod (ρ.semilinearSubrep hW)) ρ`. -/
theorem exists_isSemilinearSubmodule_isCompl_of_retraction (hu : IsUnit (Nat.card G : A))
    (ρ : Representation k G V) [IsSemilinear A ρ]
    {U : Submodule A V} (hU : ρ.IsSemilinearSubmodule U)
    (hp : ∃ p : V →ₗ[A] U, p.comp U.subtype = LinearMap.id) :
    ∃ (W : Submodule A V) (hW : ρ.IsSemilinearSubmodule W),
      IsCompl U W ∧
        Nonempty (SemilinearEquiv A ((ρ.semilinearSubrep hU).prod (ρ.semilinearSubrep hW)) ρ) := by
  rcases exists_isSemilinearIntertwining_retraction hu ρ hU hp with ⟨q, hq_int, hq_ret⟩
  have hCompl : IsCompl U (LinearMap.ker q) :=
    LinearMap.isCompl_of_proj fun u ↦ DFunLike.congr_fun hq_ret u
  exact ⟨LinearMap.ker q, hq_int.ker, hCompl, ⟨semilinearMaschkeEquiv ρ hU hq_int.ker hCompl⟩⟩

end RelativeMaschkeCompl

section DivisionRingMaschke

variable {k D G V : Type*} [Ring k] [DivisionRing D] [Group G] [Finite G] [MulSemiringAction G D]
  [AddCommGroup V] [Module k V] [Module D V] [SMul k D] [IsScalarTower k D V]

/-- Semilinear Maschke theorem over a division ring `D`: if `(Nat.card G : D) ≠ 0`, every
`G`-stable `D`-subspace `U` of `V` admits a `G`-stable `D`-subspace complement `W` (`IsCompl U W`)
and a direct-sum `SemilinearEquiv D ((ρ.semilinearSubrep hU).prod (ρ.semilinearSubrep hW)) ρ`. -/
theorem exists_isSemilinearSubmodule_isCompl_of_divisionRing
    (hcard : (Nat.card G : D) ≠ 0) (ρ : Representation k G V) [IsSemilinear D ρ]
    {U : Submodule D V} (hU : ρ.IsSemilinearSubmodule U) :
    ∃ (W : Submodule D V) (hW : ρ.IsSemilinearSubmodule W),
      IsCompl U W ∧
        Nonempty (SemilinearEquiv D ((ρ.semilinearSubrep hU).prod (ρ.semilinearSubrep hW)) ρ) := by
  rcases U.exists_isCompl with ⟨U', hUU'⟩
  exact exists_isSemilinearSubmodule_isCompl_of_retraction (IsUnit.mk0 (Nat.card G : D) hcard)
    ρ hU ⟨U.projectionOnto U' hUU', Submodule.projectionOnto_comp_subtype hUU'⟩

end DivisionRingMaschke

section SemisimpleSkewModule

variable {k D G V : Type*} [CommRing k] [DivisionRing D] [Algebra k D]
  [Group G] [Finite G] [MulSemiringAction G D] [SMulCommClass G k D]
  [AddCommGroup V] [Module k V] [Module D V] [IsScalarTower k D V]

/-- Complete reducibility of semilinear representations over division rings of coprime
characteristic: if `(Nat.card G : D) ≠ 0`, then `V` equipped with `ρ.toSkewModule D` is a
semisimple left module over the skew group algebra `SkewMonoidAlgebra D G`. -/
theorem isSemisimpleModule_toSkewModule (hcard : (Nat.card G : D) ≠ 0)
    (ρ : Representation k G V) [IsSemilinear D ρ] :
    let _ := ρ.toSkewModule D
    IsSemisimpleModule (SkewMonoidAlgebra D G) V := by
  let _ := ρ.toSkewModule D
  rw [isSemisimpleModule_iff]
  refine ⟨fun W ↦ ?_⟩
  have hW_semi : ρ.IsSemilinearSubmodule (ρ.ofSkewSubmodule D W) :=
    ρ.isSemilinearSubmodule_ofSkewSubmodule D W
  rcases exists_isSemilinearSubmodule_isCompl_of_divisionRing hcard ρ hW_semi with
    ⟨U', hU', hCompl, -⟩
  refine ⟨ρ.toSkewSubmodule D U' hU', ?_⟩
  have hEq : ρ.toSkewSubmodule D (ρ.ofSkewSubmodule D W) hW_semi = W :=
    SetLike.ext fun _ ↦ Iff.rfl
  rw [← hEq]
  exact (ρ.isCompl_toSkewSubmodule_iff D hW_semi hU').mpr hCompl

end SemisimpleSkewModule

/-! ### 5. Modular non-splitting counterexample when `(Nat.card G : A) = 0` -/

section ModularWitness

/-- Trivial multiplicative semiring action of a monoid `G` on a semiring `A` (`g • a = a`). Used
locally via `let` to model untwisted modular representations inside the `IsSemilinear` framework
without registering global orphan instances. -/
@[instance_reducible]
def trivialMulSemiringAction (G A : Type*) [Monoid G] [Semiring A] : MulSemiringAction G A where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- Scalar action formula for `Representation.trivialMulSemiringAction`. -/
theorem trivialMulSemiringAction_smul (G A : Type*) [Monoid G] [Semiring A] (g : G) (a : A) :
    let _ := trivialMulSemiringAction G A
    g • a = a :=
  (rfl)

/-- Characteristic-`2` upper-triangular shear endomorphisms `(x, y) ↦ (x + g * y, y)` of
`ZMod 2 × ZMod 2` indexed by `g : Multiplicative (ZMod 2)`. -/
def modularShearEnd (g : Multiplicative (ZMod 2)) :
    Module.End (ZMod 2) (ZMod 2 × ZMod 2) where
  toFun p := (p.1 + Multiplicative.toAdd g * p.2, p.2)
  map_add' _ _ := Prod.ext (by dsimp; ring) rfl
  map_smul' _ _ := Prod.ext (by dsimp; ring) (by dsimp)

/-- Pointwise evaluation of `Representation.modularShearEnd`. -/
@[simp, grind =]
theorem modularShearEnd_apply (g : Multiplicative (ZMod 2)) (p : ZMod 2 × ZMod 2) :
    modularShearEnd g p = (p.1 + Multiplicative.toAdd g * p.2, p.2) :=
  (rfl)

/-- Characteristic-`2` modular shear representation of `Multiplicative (ZMod 2)` on
`ZMod 2 × ZMod 2` sending `g` to `(x, y) ↦ (x + toAdd g * y, y)`. -/
def modularShearRep : Representation (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2) where
  toFun := modularShearEnd
  map_one' := LinearMap.ext fun p ↦ Prod.ext (by simp) rfl
  map_mul' g h := LinearMap.ext fun p ↦ Prod.ext
    (by
      rw [mul_apply_eq_comp]
      dsimp [modularShearEnd]
      ring) rfl

/-- Definitional expansion of `Representation.modularShearRep`. -/
theorem modularShearRep_def (g : Multiplicative (ZMod 2)) :
    modularShearRep g = modularShearEnd g :=
  (rfl)

/-- Pointwise evaluation of `Representation.modularShearRep`. -/
@[simp, grind =]
theorem modularShearRep_apply (g : Multiplicative (ZMod 2)) (p : ZMod 2 × ZMod 2) :
    modularShearRep g p = (p.1 + Multiplicative.toAdd g * p.2, p.2) :=
  (rfl)

/-- Modular non-splitting witness on nontrivial `ZMod 2 × ZMod 2` when `(Nat.card G : A) = 0`:
under the trivial `Multiplicative (ZMod 2)`-action on `ZMod 2`, `modularShearRep` is `ZMod 2`-
semilinear and the `x`-axis `ker (LinearMap.snd ...)` is `G`-stable and admits a `ZMod 2`-linear
retraction, yet admits no `G`-stable `ZMod 2`-subspace complement. -/
theorem exists_modular_nonsplit_semilinear :
    let _ := trivialMulSemiringAction (Multiplicative (ZMod 2)) (ZMod 2)
    Nontrivial (ZMod 2 × ZMod 2) ∧
      (Nat.card (Multiplicative (ZMod 2)) : ZMod 2) = 0 ∧
      IsSemilinear (ZMod 2) modularShearRep ∧
      modularShearRep.IsSemilinearSubmodule
        (LinearMap.ker (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))) ∧
      (∃ p : (ZMod 2 × ZMod 2) →ₗ[ZMod 2]
          LinearMap.ker (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)),
        p.comp (LinearMap.ker (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))).subtype =
          LinearMap.id) ∧
      ¬ ∃ W : Submodule (ZMod 2) (ZMod 2 × ZMod 2),
          modularShearRep.IsSemilinearSubmodule W ∧
          IsCompl (LinearMap.ker (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))) W := by
  let _ := trivialMulSemiringAction (Multiplicative (ZMod 2)) (ZMod 2)
  let U : Submodule (ZMod 2) (ZMod 2 × ZMod 2) :=
    LinearMap.ker (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact ZMod.natCast_self 2
  · exact ⟨fun g a v ↦ map_smul (modularShearRep g) a v⟩
  · rw [isSemilinearSubmodule_iff]
    intro g v hv
    rw [LinearMap.mem_ker, LinearMap.snd_apply] at hv ⊢
    exact hv
  · refine ⟨{ toFun := fun v ↦ ⟨(v.1, 0), rfl⟩
              map_add' := fun v w ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
              map_smul' := fun r v ↦ Subtype.ext (Prod.ext rfl (mul_zero r).symm) }, ?_⟩
    refine LinearMap.ext fun u ↦ Subtype.ext ?_
    ext
    · rfl
    · exact (u.2 : u.1.2 = 0).symm
  · rintro ⟨W, hW, hCompl⟩
    have htop : (0, (1 : ZMod 2)) ∈ U ⊔ W := by
      rw [hCompl.sup_eq_top]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp htop with ⟨u, hu, w, hw, huw⟩
    have hu2 : u.2 = 0 := hu
    have hw2 : w.2 = 1 := by
      have := congrArg Prod.snd huw
      dsimp at this
      rw [hu2, zero_add] at this
      exact this
    let γ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    have hγw : modularShearRep γ w ∈ W :=
      (isSemilinearSubmodule_iff modularShearRep W).mp hW γ w hw
    have hdiff : modularShearRep γ w - w ∈ W := W.sub_mem hγw hw
    have hdiff_eq : modularShearRep γ w - w = (1, 0) := by
      rw [modularShearRep_apply]
      ext
      · dsimp [γ]
        rw [hw2]
        ring
      · exact sub_self w.2
    rw [hdiff_eq] at hdiff
    have hmemU : ((1 : ZMod 2), (0 : ZMod 2)) ∈ U := rfl
    have hzero : ((1 : ZMod 2), (0 : ZMod 2)) ∈ (⊥ : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) :=
      hCompl.disjoint.le_bot ⟨hmemU, hdiff⟩
    rw [Submodule.mem_bot] at hzero
    exact one_ne_zero (congrArg Prod.fst hzero)

end ModularWitness

end Representation
