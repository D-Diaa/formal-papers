module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import TauCeti.Algebra.Lie.Heisenberg.Basic

import Mathlib.LinearAlgebra.ExteriorPower.Basis
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-!
# Coinduced Lie Modules and Shapiro's Lemma for Chevalley–Eilenberg Cohomology

This module defines the coinduced Lie module `LieModule.Coind R L W` of an `R`-module `W`
along a Lie algebra `L` over an arbitrary commutative ring `R`, identifies its degree-`0`
Chevalley–Eilenberg cohomology with `W`, constructs the Chevalley–Eilenberg boundary operator on
`UniversalEnvelopingAlgebra R L ⊗[R] ⋀[R]^• L`, and proves Shapiro's Lemma over any field `K`
of arbitrary characteristic and for Lie algebras `L` of arbitrary dimension.

1. **Coinduced Lie module (`LieModule.Coind`)**:
   For an `R`-module `W`, `LieModule.Coind R L W` wraps `UniversalEnvelopingAlgebra R L →ₗ[R] W`
   with the left `L`-action `(⁅x, f⁆) u = -f (UniversalEnvelopingAlgebra.ι R x * u)`.
   We supply `LieModule.Coind.coindEquiv`, functoriality `LieModule.Coind.map`, the invariant
   identification `LieModule.Coind.maxTrivSubmoduleEquiv`, and the degree-`0` cohomology
   equivalence `LieModule.Coind.cohomologyZeroEquiv`.
2. **Chevalley–Eilenberg / Koszul complex and Shapiro's Lemma**:
   We identify `L [⋀^Fin k]→ₗ[R] Coind R L W` with
   `(UniversalEnvelopingAlgebra R L ⊗[R] ⋀[R]^k L) →ₗ[R] W` (`LieModule.cochainEquivTensorDual`)
   and dualize the differential on the universal cochain into the boundary operator
   `LieModule.ceBoundary R L k`. Over any field `K`, choosing a well-ordered vector-space basis
   of `L` yields a characteristic-free Koszul contracting homotopy on `U(L) ⊗[K] ⋀[K]^• L` by
   well-founded recursion on total PBW-plus-exterior filtration degree, proving
   `LieModule.exists_d_eq_of_d_eq_zero` and
   `LieModule.cohomology_succ_coind_subsingleton`.
3. **Concrete witnesses**:
   We instantiate degree-`0` nontriviality and positive-degree vanishing on `TauCeti.heisenberg ℚ`
   and verify nontriviality of the `Coind` action over any `[Nontrivial R]`.

## Main declarations

* `LieModule.Coind`: the coinduced Lie module `Hom_R(U(L), W)`.
* `LieModule.Coind.coindEquiv`: `R`-linear equivalence with `U(L) →ₗ[R] W`.
* `LieModule.Coind.map`: functoriality of `Coind` in the coefficient module `W`.
* `LieModule.Coind.maxTrivSubmoduleEquiv`: `maxTrivSubmodule R L (Coind R L W) ≃ₗ[R] W`.
* `LieModule.Coind.cohomologyZeroEquiv`: `cohomology R L (Coind R L W) 0 ≃ₗ[R] W`.
* `LieModule.cochainEquivTensorDual`, `LieModule.ceBoundary`,
  `LieModule.ceBoundary_comp_ceBoundary`: duality with `U(L) ⊗[R] ⋀[R]^• L` and its boundary.
* `LieModule.exists_d_eq_of_d_eq_zero`, `LieModule.cohomology_succ_coind_subsingleton`:
  Shapiro's Lemma for Chevalley–Eilenberg cohomology in all positive degrees over any field `K`.

## Source correspondence

- C. Chevalley and S. Eilenberg, *Cohomology theory of Lie groups and Lie algebras*, Trans. Amer.
  Math. Soc. 63 (1948), 85–124; C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge
  Univ. Press, 1994, Section 7.7.
-/

@[expose] public section

open scoped TensorProduct

namespace LieModule

/-! ### 1. Coinduced Lie modules `LieModule.Coind` -/

section CoindDef

universe u v w

/-- The coinduced Lie module `Hom_R(U(L), W)` of an `R`-module `W`, equipped with the left
`L`-action `(⁅x, f⁆) u = -f (UniversalEnvelopingAlgebra.ι R x * u)`. -/
@[ext]
structure Coind (R : Type u) (L : Type v) (W : Type w)
    [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup W] [Module R W] where
  /-- Underlying `R`-linear map from `UniversalEnvelopingAlgebra R L` to `W`. -/
  toLinearMap : UniversalEnvelopingAlgebra R L →ₗ[R] W

variable {R : Type u} {L : Type v} {W : Type w}
variable [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup W] [Module R W]

namespace Coind

/-- Function coercion for `Coind R L W` as a linear map on `U(L)`. -/
instance instFunLike :
    FunLike (Coind R L W) (UniversalEnvelopingAlgebra R L) W where
  coe f := f.toLinearMap
  coe_injective _ _ h := Coind.ext (LinearMap.ext (congrFun h))

/-- `LinearMapClass` instance for `Coind R L W`. -/
instance instLinearMapClass :
    LinearMapClass (Coind R L W) R (UniversalEnvelopingAlgebra R L) W where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

/-- Pointwise evaluation of the underlying linear map of `Coind`. -/
@[simp]
theorem toLinearMap_apply (f : Coind R L W) (u : UniversalEnvelopingAlgebra R L) :
    f.toLinearMap u = f u :=
  rfl

/-- Pointwise evaluation of a constructed `Coind.mk` element. -/
@[simp]
theorem mk_apply (φ : UniversalEnvelopingAlgebra R L →ₗ[R] W) (u : UniversalEnvelopingAlgebra R L) :
    (⟨φ⟩ : Coind R L W) u = φ u :=
  rfl

/-- Extensionality for `Coind` via pointwise evaluation on `UniversalEnvelopingAlgebra R L`. -/
theorem ext_apply {f g : Coind R L W} (h : ∀ u, f u = g u) : f = g :=
  Coind.ext (LinearMap.ext h)

/-- Pointwise additive commutative group structure on `Coind R L W`. -/
instance instAddCommGroup : AddCommGroup (Coind R L W) where
  zero := ⟨0⟩
  add f g := ⟨f.toLinearMap + g.toLinearMap⟩
  neg f := ⟨-f.toLinearMap⟩
  sub f g := ⟨f.toLinearMap - g.toLinearMap⟩
  nsmul n f := ⟨n • f.toLinearMap⟩
  zsmul z f := ⟨z • f.toLinearMap⟩
  add_assoc f g h := Coind.ext (add_assoc f.toLinearMap g.toLinearMap h.toLinearMap)
  zero_add f := Coind.ext (zero_add f.toLinearMap)
  add_zero f := Coind.ext (add_zero f.toLinearMap)
  nsmul_zero f := Coind.ext (zero_nsmul f.toLinearMap)
  nsmul_succ n f := Coind.ext (succ_nsmul f.toLinearMap n)
  zsmul_zero' f := Coind.ext (zero_zsmul f.toLinearMap)
  zsmul_succ' n f := Coind.ext (SubNegMonoid.zsmul_succ' n f.toLinearMap)
  zsmul_neg' n f := Coind.ext (SubNegMonoid.zsmul_neg' n f.toLinearMap)
  neg_add_cancel f := Coind.ext (neg_add_cancel f.toLinearMap)
  add_comm f g := Coind.ext (add_comm f.toLinearMap g.toLinearMap)
  sub_eq_add_neg f g := Coind.ext (sub_eq_add_neg f.toLinearMap g.toLinearMap)

/-- Definitional equation for `0` in `Coind R L W`. -/
theorem zero_def : (0 : Coind R L W) = ⟨0⟩ := rfl

/-- Evaluation of `0 : Coind R L W`. -/
@[simp]
theorem zero_apply (u : UniversalEnvelopingAlgebra R L) : (0 : Coind R L W) u = 0 := rfl

/-- Definitional equation for addition in `Coind R L W`. -/
theorem add_def (f g : Coind R L W) : f + g = ⟨f.toLinearMap + g.toLinearMap⟩ := rfl

/-- Evaluation of `f + g` in `Coind R L W`. -/
@[simp]
theorem add_apply (f g : Coind R L W) (u : UniversalEnvelopingAlgebra R L) :
    (f + g) u = f u + g u := rfl

/-- Definitional equation for negation in `Coind R L W`. -/
theorem neg_def (f : Coind R L W) : -f = ⟨-f.toLinearMap⟩ := rfl

/-- Evaluation of `-f` in `Coind R L W`. -/
@[simp]
theorem neg_apply (f : Coind R L W) (u : UniversalEnvelopingAlgebra R L) :
    (-f) u = -f u := rfl

/-- Definitional equation for subtraction in `Coind R L W`. -/
theorem sub_def (f g : Coind R L W) : f - g = ⟨f.toLinearMap - g.toLinearMap⟩ := rfl

/-- Evaluation of `f - g` in `Coind R L W`. -/
@[simp]
theorem sub_apply (f g : Coind R L W) (u : UniversalEnvelopingAlgebra R L) :
    (f - g) u = f u - g u := rfl

/-- Definitional equation for integer scalar multiplication in `Coind R L W`. -/
theorem zsmul_def (z : ℤ) (f : Coind R L W) : z • f = ⟨z • f.toLinearMap⟩ := rfl

/-- Evaluation of `z • f` in `Coind R L W`. -/
@[simp]
theorem zsmul_apply (z : ℤ) (f : Coind R L W) (u : UniversalEnvelopingAlgebra R L) :
    (z • f) u = z • f u := rfl

/-- Evaluation of a finite sum in `Coind R L W`. -/
@[simp]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Coind R L W)
    (u : UniversalEnvelopingAlgebra R L) :
    (∑ i ∈ s, f i) u = ∑ i ∈ s, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Pointwise `R`-module structure on `Coind R L W`. -/
instance instModule : Module R (Coind R L W) where
  smul r f := ⟨r • f.toLinearMap⟩
  one_smul f := Coind.ext (one_smul R f.toLinearMap)
  mul_smul r s f := Coind.ext (mul_smul r s f.toLinearMap)
  smul_zero r := Coind.ext (smul_zero r)
  smul_add r f g := Coind.ext (smul_add r f.toLinearMap g.toLinearMap)
  add_smul r s f := Coind.ext (add_smul r s f.toLinearMap)
  zero_smul f := Coind.ext (zero_smul R f.toLinearMap)

/-- Definitional equation for scalar multiplication in `Coind R L W`. -/
theorem smul_def (r : R) (f : Coind R L W) : r • f = ⟨r • f.toLinearMap⟩ := rfl

/-- Evaluation of `r • f` in `Coind R L W`. -/
@[simp]
theorem smul_apply (r : R) (f : Coind R L W) (u : UniversalEnvelopingAlgebra R L) :
    (r • f) u = r • f u := rfl

/-- Left Lie bracket action on `Coind R L W` defined by `(⁅x, f⁆) u = -f (ι x * u)`. -/
instance instBracket : Bracket L (Coind R L W) where
  bracket x f := ⟨-f.toLinearMap ∘ₗ LinearMap.mulLeft R (UniversalEnvelopingAlgebra.ι R x)⟩

/-- Definitional equation for the Lie bracket on `Coind R L W`. -/
theorem lie_def (x : L) (f : Coind R L W) :
    ⁅x, f⁆ = ⟨-f.toLinearMap ∘ₗ LinearMap.mulLeft R (UniversalEnvelopingAlgebra.ι R x)⟩ := rfl

/-- Evaluation of the Lie bracket action on `Coind R L W`:
`(⁅x, f⁆) u = -f (UniversalEnvelopingAlgebra.ι R x * u)`. -/
@[simp]
theorem lie_apply (x : L) (f : Coind R L W) (u : UniversalEnvelopingAlgebra R L) :
    ⁅x, f⁆ u = -f (UniversalEnvelopingAlgebra.ι R x * u) := rfl

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `LieRingModule` instance on `Coind R L W`. -/
instance instLieRingModule : LieRingModule L (Coind R L W) where
  add_lie x y f := by
    apply ext_apply
    intro u
    simp only [lie_apply, map_add, add_mul, add_apply, neg_add_rev]
    abel
  lie_add x f g := by
    apply ext_apply
    intro u
    simp only [lie_apply, add_apply, neg_add_rev]
    abel
  leibniz_lie x y f := by
    apply ext_apply
    intro u
    simp only [lie_apply, add_apply, neg_neg, LieHom.map_lie,
      LieRing.of_associative_ring_bracket, sub_mul, map_sub]
    rw [← mul_assoc, ← mul_assoc]
    abel

/-- `LieModule` instance on `Coind R L W`. -/
instance instLieModule : LieModule R L (Coind R L W) where
  smul_lie r x f := by
    apply ext_apply
    intro u
    simp only [lie_apply, map_smul, smul_mul_assoc, smul_apply, smul_neg]
  lie_smul r x f := by
    apply ext_apply
    intro u
    simp only [lie_apply, smul_apply, smul_neg]

variable (R L W) in
/-- The underlying `R`-linear equivalence between `Coind R L W` and
`UniversalEnvelopingAlgebra R L →ₗ[R] W`. -/
def coindEquiv : Coind R L W ≃ₗ[R] (UniversalEnvelopingAlgebra R L →ₗ[R] W) where
  toFun f := f.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional equation for `Coind.coindEquiv`. -/
theorem coindEquiv_def (f : Coind R L W) : coindEquiv R L W f = f.toLinearMap := rfl

/-- Applying `Coind.coindEquiv` returns the underlying linear map. -/
@[simp]
theorem coindEquiv_apply (f : Coind R L W) : coindEquiv R L W f = f.toLinearMap := rfl

/-- Applying `(Coind.coindEquiv).symm` wraps a linear map in `Coind`. -/
@[simp]
theorem coindEquiv_symm_apply (f : UniversalEnvelopingAlgebra R L →ₗ[R] W) :
    (coindEquiv R L W).symm f = ⟨f⟩ := rfl

section Map

variable {W' : Type*} [AddCommGroup W'] [Module R W']
variable {W'' : Type*} [AddCommGroup W''] [Module R W'']

/-- Functorial pushforward on coinduced Lie modules induced by an `R`-linear map
`g : W →ₗ[R] W'`. -/
def map (g : W →ₗ[R] W') : Coind R L W →ₗ⁅R,L⁆ Coind R L W' where
  toFun f := ⟨g ∘ₗ f.toLinearMap⟩
  map_add' _ _ := Coind.ext (LinearMap.ext fun u ↦ map_add g _ _)
  map_smul' _ _ := Coind.ext (LinearMap.ext fun u ↦ map_smul g _ _)
  map_lie' {x f} := by
    apply ext_apply
    intro u
    simp

/-- Definitional equation for `Coind.map`. -/
theorem map_def (g : W →ₗ[R] W') (f : Coind R L W) :
    map g f = ⟨g ∘ₗ f.toLinearMap⟩ := rfl

/-- Evaluation of `Coind.map g f` at `u : UniversalEnvelopingAlgebra R L`. -/
@[simp]
theorem map_apply (g : W →ₗ[R] W') (f : Coind R L W) (u : UniversalEnvelopingAlgebra R L) :
    map g f u = g (f u) := rfl

/-- Functoriality of `Coind.map` on the identity linear map. -/
@[simp]
theorem map_id : map (LinearMap.id : W →ₗ[R] W) = (LieModuleHom.id : Coind R L W →ₗ⁅R,L⁆ _) := by
  ext f u
  rfl

/-- Functoriality of `Coind.map` under composition of linear maps. -/
@[simp]
theorem map_comp (h : W' →ₗ[R] W'') (g : W →ₗ[R] W') :
    map (h.comp g) = (map (R := R) (L := L) h).comp (map g) := by
  ext f u
  rfl

end Map

/-! ### 2. Degree-`0` cohomology of `Coind` -/

private theorem apply_mul_eq_counit_smul_of_mem_maxTrivSubmodule
    (f : maxTrivSubmodule R L (Coind R L W)) (u v : UniversalEnvelopingAlgebra R L) :
    f.1 (u * v) = Coalgebra.counit (R := R) u • f.1 v := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
  | ι x =>
    have hf := (mem_maxTrivSubmodule R L (Coind R L W) f.1).mp f.2 x
    have h0 : ⁅x, f.1⁆ v = 0 := by rw [hf, zero_apply]
    rw [lie_apply, neg_eq_zero] at h0
    rw [h0, TauCeti.UniversalEnvelopingAlgebra.counit_ι, zero_smul]
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, map_smul,
      Bialgebra.counit_one, smul_eq_mul, mul_one]
  | add a b ha hb =>
    rw [add_mul, map_add, map_add, add_smul, ha, hb]
  | mul a b ha hb =>
    rw [mul_assoc, ha, hb, Bialgebra.counit_mul, mul_smul]

variable (R L W) in
/-- Evaluation at `1` identifies the `L`-invariant submodule `maxTrivSubmodule R L (Coind R L W)`
with `W`; its inverse sends `w` to `u ↦ Coalgebra.counit (R := R) u • w`. -/
noncomputable def maxTrivSubmoduleEquiv :
    maxTrivSubmodule R L (Coind R L W) ≃ₗ[R] W where
  toFun f := f.1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w :=
    ⟨⟨(LinearMap.toSpanSingleton R W w).comp (Coalgebra.counit (R := R))⟩,
      (mem_maxTrivSubmodule R L (Coind R L W) _).mpr fun x ↦ by
        apply ext_apply
        intro u
        simp only [lie_apply, mk_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
          Bialgebra.counit_mul, zero_apply, neg_eq_zero]
        rw [TauCeti.UniversalEnvelopingAlgebra.counit_ι, zero_mul, zero_smul]⟩
  left_inv f := Subtype.ext <| ext_apply fun u ↦ by
    have h := apply_mul_eq_counit_smul_of_mem_maxTrivSubmodule f u 1
    rw [mul_one] at h
    change Coalgebra.counit (R := R) u • f.1 1 = f.1 u
    exact h.symm
  right_inv w := by
    change Coalgebra.counit (R := R) (1 : UniversalEnvelopingAlgebra R L) • w = w
    simp

/-- Definitional equation for `Coind.maxTrivSubmoduleEquiv`. -/
theorem maxTrivSubmoduleEquiv_def (f : maxTrivSubmodule R L (Coind R L W)) :
    maxTrivSubmoduleEquiv R L W f = f.1 1 := rfl

/-- Evaluating `Coind.maxTrivSubmoduleEquiv` on an invariant map returns its value at `1`. -/
@[simp]
theorem maxTrivSubmoduleEquiv_apply (f : maxTrivSubmodule R L (Coind R L W)) :
    maxTrivSubmoduleEquiv R L W f = f.1 1 := rfl

/-- Evaluating the inverse of `Coind.maxTrivSubmoduleEquiv` at `u` returns
`Coalgebra.counit (R := R) u • w`. -/
@[simp]
theorem maxTrivSubmoduleEquiv_symm_apply (w : W) (u : UniversalEnvelopingAlgebra R L) :
    ((maxTrivSubmoduleEquiv R L W).symm w).1 u = Coalgebra.counit (R := R) u • w := rfl

end Coind

end CoindDef

section CoindZero

universe u v w

/-- Canonical `R`-linear equivalence identifying degree-`0` Chevalley–Eilenberg cohomology
`cohomology R L M 0` with the invariant submodule `maxTrivSubmodule R L M`. -/
noncomputable def cohomologyZeroEquivMaxTriv (R : Type u) (L : Type v) (M : Type w)
    [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    TauCeti.LieModule.Cohomology.cohomology R L M 0 ≃ₗ[R] maxTrivSubmodule R L M := by
  let C := TauCeti.LieModule.Cohomology.cochainComplex R L M
  have hd0 : (C.sc' 0 0 1).g.hom = TauCeti.LieModule.Cohomology.d R L M 0 := by
    change (C.d 0 1).hom = _
    rw [TauCeti.LieModule.Cohomology.cochainComplex_d_succ]
    rfl
  let eIso : C.homology 0 ≅ (C.sc' 0 0 1).moduleCatLeftHomologyData.K :=
    C.isoHomologyπ₀.symm ≪≫ C.cyclesIsoSc' 0 0 1 (by simp) (by simp) ≪≫
      (C.sc' 0 0 1).moduleCatCyclesIso
  let eHom : C.homology 0 ≃ₗ[R] (C.sc' 0 0 1).moduleCatLeftHomologyData.K :=
    eIso.toLinearEquiv
  let eEq : LinearMap.ker (C.sc' 0 0 1).g.hom ≃ₗ[R]
      LinearMap.ker (TauCeti.LieModule.Cohomology.d R L M 0) :=
    LinearEquiv.ofEq _ _ (congrArg LinearMap.ker hd0)
  let eKer : TauCeti.LieModule.Cohomology.cohomology R L M 0 ≃ₗ[R]
      LinearMap.ker (TauCeti.LieModule.Cohomology.d R L M 0) :=
    eHom.trans eEq
  let eMax : LinearMap.ker (TauCeti.LieModule.Cohomology.d R L M 0) ≃ₗ[R]
      maxTrivSubmodule R L M :=
    { toFun ω := ⟨ω.1 ![], (mem_maxTrivSubmodule R L M _).mpr fun x ↦ by
        have h0 : TauCeti.LieModule.Cohomology.d R L M 0 ω.1 = 0 := LinearMap.mem_ker.mp ω.2
        have h1 := congrArg (fun η : L [⋀^Fin 1]→ₗ[R] M ↦ η ![x]) h0
        rw [TauCeti.LieModule.Cohomology.d_zero_apply] at h1
        exact h1⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun m := ⟨AlternatingMap.constOfIsEmpty R L (Fin 0) m.1,
        LinearMap.mem_ker.mpr <| AlternatingMap.ext fun v ↦ by
          rw [TauCeti.LieModule.Cohomology.d_zero_apply]
          exact (mem_maxTrivSubmodule R L M m.1).mp m.2 (v 0)⟩
      left_inv ω := Subtype.ext <| AlternatingMap.ext fun v ↦
        congrArg ω.1 (Subsingleton.elim ![] v)
      right_inv _ := rfl }
  exact eKer.trans eMax

/-- Degree-`0` Chevalley–Eilenberg cohomology of `L` with coefficients in `Coind R L W` is
canonically `R`-linearly equivalent to `W`. -/
noncomputable def Coind.cohomologyZeroEquiv (R : Type u) (L : Type v) (W : Type w)
    [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup W] [Module R W] :
    TauCeti.LieModule.Cohomology.cohomology R L (Coind R L W) 0 ≃ₗ[R] W :=
  (cohomologyZeroEquivMaxTriv R L (Coind R L W)).trans (Coind.maxTrivSubmoduleEquiv R L W)

/-- Definitional equation for `Coind.cohomologyZeroEquiv`. -/
theorem Coind.cohomologyZeroEquiv_def (R : Type u) (L : Type v) (W : Type w)
    [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup W] [Module R W] :
    Coind.cohomologyZeroEquiv R L W =
      (cohomologyZeroEquivMaxTriv R L (Coind R L W)).trans (Coind.maxTrivSubmoduleEquiv R L W) :=
  rfl

end CoindZero

/-! ### 3. Duality with `U(L) ⊗[R] ⋀[R]^• L` and the Chevalley–Eilenberg boundary -/

section DualCE

universe u v w

variable (R : Type u) (L : Type v) (W : Type w)
variable [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup W] [Module R W]

/-- Canonical `R`-linear equivalence identifying `k`-cochains `L [⋀^Fin k]→ₗ[R] Coind R L W` with
`R`-linear maps `(UniversalEnvelopingAlgebra R L ⊗[R] ⋀[R]^k L) →ₗ[R] W`. -/
noncomputable def cochainEquivTensorDual (k : ℕ) :
    (L [⋀^Fin k]→ₗ[R] Coind R L W) ≃ₗ[R]
      ((UniversalEnvelopingAlgebra R L ⊗[R] ⋀[R]^k L) →ₗ[R] W) :=
  (exteriorPower.alternatingMapLinearEquiv).trans
    ((LinearEquiv.congrRight (Coind.coindEquiv R L W)).trans
      ((LinearMap.lflip (R₀ := R)).trans
        (TensorProduct.lift.equiv (.id R) _ _ _)))

variable {R L W}

/-- Definitional equation for `cochainEquivTensorDual`. -/
theorem cochainEquivTensorDual_def (k : ℕ) :
    cochainEquivTensorDual R L W k =
      (exteriorPower.alternatingMapLinearEquiv).trans
        ((LinearEquiv.congrRight (Coind.coindEquiv R L W)).trans
          ((LinearMap.lflip (R₀ := R)).trans
            (TensorProduct.lift.equiv (.id R) _ _ _))) :=
  rfl

/-- Evaluating `cochainEquivTensorDual k ω` on `u ⊗ₜ exteriorPower.ιMulti R k v` returns
`ω v u`. -/
@[simp]
theorem cochainEquivTensorDual_apply_tmul_ιMulti {k : ℕ}
    (ω : L [⋀^Fin k]→ₗ[R] Coind R L W) (u : UniversalEnvelopingAlgebra R L) (v : Fin k → L) :
    cochainEquivTensorDual R L W k ω (u ⊗ₜ exteriorPower.ιMulti R k v) = ω v u := by
  simp only [cochainEquivTensorDual, LinearEquiv.trans_apply, TensorProduct.lift.equiv_apply,
    LinearMap.lflip_apply, LinearMap.flip_apply]
  change (Coind.coindEquiv R L W
    (exteriorPower.alternatingMapLinearEquiv ω (exteriorPower.ιMulti R k v))) u = ω v u
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- Evaluating the inverse of `cochainEquivTensorDual k` at `v` and `u` returns
`F (u ⊗ₜ exteriorPower.ιMulti R k v)`. -/
@[simp]
theorem cochainEquivTensorDual_symm_apply_apply {k : ℕ}
    (F : (UniversalEnvelopingAlgebra R L ⊗[R] ⋀[R]^k L) →ₗ[R] W)
    (v : Fin k → L) (u : UniversalEnvelopingAlgebra R L) :
    (cochainEquivTensorDual R L W k).symm F v u = F (u ⊗ₜ exteriorPower.ιMulti R k v) := by
  have h := cochainEquivTensorDual_apply_tmul_ιMulti
    ((cochainEquivTensorDual R L W k).symm F) u v
  rw [(cochainEquivTensorDual R L W k).apply_symm_apply] at h
  exact h.symm

private theorem compAlternatingMap_d {M N : Type*}
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (f : M →ₗ⁅R,L⁆ N) (k : ℕ) (ω : L [⋀^Fin k]→ₗ[R] M) :
    f.toLinearMap.compAlternatingMap (TauCeti.LieModule.Cohomology.d R L M k ω) =
      TauCeti.LieModule.Cohomology.d R L N k (f.toLinearMap.compAlternatingMap ω) := by
  ext v
  cases k with
  | zero =>
    simp only [LinearMap.compAlternatingMap_apply, TauCeti.LieModule.Cohomology.d_zero_apply,
      LieModuleHom.coe_toLinearMap, LieModuleHom.map_lie]
  | succ k =>
    simp only [LinearMap.compAlternatingMap_apply, TauCeti.LieModule.Cohomology.d_succ_apply,
      LieModuleHom.coe_toLinearMap, map_add, map_sum, map_zsmul, LieModuleHom.map_lie]

variable (R L)

/-- The Chevalley–Eilenberg / Koszul boundary map
`(U(L) ⊗[R] ⋀[R]^(k + 1) L) →ₗ[R] (U(L) ⊗[R] ⋀[R]^k L)`, defined as the dual of the
Chevalley–Eilenberg coboundary `TauCeti.LieModule.Cohomology.d` on the universal cochain. -/
noncomputable def ceBoundary (k : ℕ) :
    (UniversalEnvelopingAlgebra R L ⊗[R] ⋀[R]^(k + 1) L) →ₗ[R]
      (UniversalEnvelopingAlgebra R L ⊗[R] ⋀[R]^k L) :=
  cochainEquivTensorDual R L _ (k + 1)
    (TauCeti.LieModule.Cohomology.d R L _ k ((cochainEquivTensorDual R L _ k).symm LinearMap.id))

/-- Definitional equation for `ceBoundary`. -/
theorem ceBoundary_def (k : ℕ) :
    ceBoundary R L k =
      cochainEquivTensorDual R L _ (k + 1)
        (TauCeti.LieModule.Cohomology.d R L _ k
          ((cochainEquivTensorDual R L _ k).symm LinearMap.id)) :=
  rfl

variable {R L}

/-- Duality between `TauCeti.LieModule.Cohomology.d` on `Coind R L W` and precomposition with
`ceBoundary R L k`. -/
theorem cochainEquivTensorDual_d (k : ℕ) (ω : L [⋀^Fin k]→ₗ[R] Coind R L W) :
    cochainEquivTensorDual R L W (k + 1)
        (TauCeti.LieModule.Cohomology.d R L (Coind R L W) k ω) =
      (cochainEquivTensorDual R L W k ω).comp (ceBoundary R L k) := by
  let F := cochainEquivTensorDual R L W k ω
  let idC := (cochainEquivTensorDual R L (UniversalEnvelopingAlgebra R L ⊗[R] ⋀[R]^k L) k).symm
    LinearMap.id
  have hcomp : (Coind.map (R := R) (L := L) F).toLinearMap.compAlternatingMap idC = ω := by
    ext v u
    simp [idC, F]
  apply TensorProduct.ext'
  intro u x
  refine LinearMap.congr_fun (exteriorPower.linearMap_ext (R := R) (M := L) (n := k + 1) (N := W)
    (f := (cochainEquivTensorDual R L W (k + 1)
      (TauCeti.LieModule.Cohomology.d R L (Coind R L W) k ω)).comp
        (TensorProduct.mk R _ _ u))
    (g := ((cochainEquivTensorDual R L W k ω).comp (ceBoundary R L k)).comp
        (TensorProduct.mk R _ _ u)) ?_) x
  ext v
  have hd := compAlternatingMap_d (Coind.map (R := R) (L := L) F) k idC
  rw [hcomp] at hd
  have hvu := congrArg (fun η : L [⋀^Fin (k + 1)]→ₗ[R] Coind R L W ↦ η v u) hd.symm
  simpa only [LinearMap.compAlternatingMap_apply, LieModuleHom.coe_toLinearMap, Coind.map_apply,
    LinearMap.comp_apply, TensorProduct.mk_apply, cochainEquivTensorDual_apply_tmul_ιMulti,
    ceBoundary] using hvu

/-- Consecutive Chevalley–Eilenberg boundary maps compose to zero. -/
@[simp]
theorem ceBoundary_comp_ceBoundary (k : ℕ) :
    (ceBoundary R L k).comp (ceBoundary R L (k + 1)) = 0 := by
  let idC := (cochainEquivTensorDual R L (UniversalEnvelopingAlgebra R L ⊗[R] ⋀[R]^k L) k).symm
    LinearMap.id
  have hce : cochainEquivTensorDual R L (UniversalEnvelopingAlgebra R L ⊗[R] ⋀[R]^k L) (k + 1)
      (TauCeti.LieModule.Cohomology.d R L _ k idC) = ceBoundary R L k := rfl
  have hd := cochainEquivTensorDual_d (R := R) (L := L) (k + 1)
    (TauCeti.LieModule.Cohomology.d R L _ k idC)
  rw [TauCeti.LieModule.Cohomology.d_d, map_zero, hce] at hd
  exact hd.symm

/-- Explicit value of `ceBoundary R L 0` on `u ⊗ₜ exteriorPower.ιMulti R 1 v`. -/
theorem ceBoundary_zero_tmul_ιMulti (u : UniversalEnvelopingAlgebra R L) (v : Fin 1 → L) :
    ceBoundary R L 0 (u ⊗ₜ exteriorPower.ιMulti R 1 v) =
      -((UniversalEnvelopingAlgebra.ι R (v 0) * u) ⊗ₜ[R] exteriorPower.ιMulti R 0 ![]) := by
  rw [ceBoundary_def, cochainEquivTensorDual_apply_tmul_ιMulti,
    TauCeti.LieModule.Cohomology.d_zero_apply, Coind.lie_apply,
    cochainEquivTensorDual_symm_apply_apply, LinearMap.id_apply]

/-- Explicit value of `ceBoundary R L (k + 1)` on `u ⊗ₜ exteriorPower.ιMulti R (k + 2) v`. -/
theorem ceBoundary_succ_tmul_ιMulti (k : ℕ) (u : UniversalEnvelopingAlgebra R L)
    (v : Fin (k + 2) → L) :
    ceBoundary R L (k + 1) (u ⊗ₜ exteriorPower.ιMulti R (k + 2) v) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
        ((UniversalEnvelopingAlgebra.ι R (v i) * u) ⊗ₜ[R]
          exteriorPower.ιMulti R (k + 1) (i.removeNth v)) +
      ∑ i : Fin (k + 1), ∑ j ≥ i, (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
        (u ⊗ₜ[R] exteriorPower.ιMulti R (k + 1)
          (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v)))) := by
  rw [ceBoundary_def, cochainEquivTensorDual_apply_tmul_ιMulti,
    TauCeti.LieModule.Cohomology.d_succ_apply]
  simp only [Coind.add_apply, Coind.sum_apply, Coind.zsmul_apply, Coind.lie_apply,
    cochainEquivTensorDual_symm_apply_apply, LinearMap.id_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_neg, ← neg_zsmul, ← mul_neg_one ((-1 : ℤ) ^ (i : ℕ)), ← pow_succ]

variable (R L)

/-- The canonical augmentation map `(U(L) ⊗[R] ⋀[R]^0 L) →ₗ[R] R`, sending `u ⊗ₜ 1` to
`Coalgebra.counit (R := R) u`. -/
noncomputable def augZero : (UniversalEnvelopingAlgebra R L ⊗[R] ⋀[R]^0 L) →ₗ[R] R :=
  (TensorProduct.AlgebraTensorModule.rid R R R).toLinearMap.comp
    (TensorProduct.map (Coalgebra.counit (R := R)) (exteriorPower.zeroEquiv R L).toLinearMap)

/-- Definitional equation for `augZero`. -/
theorem augZero_def :
    augZero R L =
      (TensorProduct.AlgebraTensorModule.rid R R R).toLinearMap.comp
        (TensorProduct.map (Coalgebra.counit (R := R)) (exteriorPower.zeroEquiv R L).toLinearMap) :=
  rfl

variable {R L}

/-- Evaluating `augZero` on `u ⊗ₜ exteriorPower.ιMulti R 0 v` yields
`Coalgebra.counit (R := R) u`. -/
@[simp]
theorem augZero_tmul_ιMulti (u : UniversalEnvelopingAlgebra R L) (v : Fin 0 → L) :
    augZero R L (u ⊗ₜ exteriorPower.ιMulti R 0 v) = Coalgebra.counit (R := R) u := by
  rw [augZero_def, LinearMap.comp_apply, TensorProduct.map_tmul]
  change (TensorProduct.AlgebraTensorModule.rid R R R)
      (Coalgebra.counit (R := R) u ⊗ₜ[R]
        (exteriorPower.zeroEquiv R L) (exteriorPower.ιMulti R 0 v)) =
    Coalgebra.counit (R := R) u
  rw [exteriorPower.zeroEquiv_ιMulti, TensorProduct.AlgebraTensorModule.rid_tmul, smul_eq_mul,
    one_mul]

/-- `augZero` vanishes on the image of `ceBoundary R L 0`. -/
@[simp]
theorem augZero_comp_ceBoundary_zero : (augZero R L).comp (ceBoundary R L 0) = 0 := by
  apply TensorProduct.ext'
  intro u x
  refine LinearMap.congr_fun (exteriorPower.linearMap_ext (R := R) (M := L) (n := 1) (N := R)
    (f := ((augZero R L).comp (ceBoundary R L 0)).comp (TensorProduct.mk R _ _ u))
    (g := 0) ?_) x
  ext v
  rw [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    TensorProduct.mk_apply, ceBoundary_zero_tmul_ιMulti, map_neg, augZero_tmul_ιMulti,
    Bialgebra.counit_mul, TauCeti.UniversalEnvelopingAlgebra.counit_ι, zero_mul, neg_zero]
  rfl

/-- Pointwise form of `augZero_comp_ceBoundary_zero`. -/
@[simp]
theorem augZero_ceBoundary_zero (z : UniversalEnvelopingAlgebra R L ⊗[R] ⋀[R]^1 L) :
    augZero R L (ceBoundary R L 0 z) = 0 :=
  LinearMap.congr_fun augZero_comp_ceBoundary_zero z

end DualCE

/-! ### 4. Characteristic-free Koszul contracting homotopy over a field -/

section KoszulHomotopy

open TauCeti.UniversalEnvelopingAlgebra

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]
variable {I : Type*} [LinearOrder I]

local notation "CE" => fun k ↦ (UniversalEnvelopingAlgebra K L ⊗[K] ⋀[K]^k L)
local notation "sEmb" => Set.powersetCard.ofFinEmbEquiv.symm

private def eraseCard {n : ℕ} (s : Set.powersetCard I (n + 1)) (i : Fin (n + 1)) :
    Set.powersetCard I n :=
  ⟨s.val.erase (sEmb s i), by
    rw [Set.powersetCard.mem_iff, Set.powersetCard.ofFinEmbEquiv_symm_apply,
      Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem s.val s.prop i), s.prop,
      Nat.add_sub_cancel]⟩

private def insertCard {n : ℕ} (s : Set.powersetCard I n) (j : I) (hj : j ∉ s.val) :
    Set.powersetCard I (n + 1) :=
  ⟨insert j s.val, by rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hj, s.prop]⟩

private theorem orderEmbOfFin_eraseCard {n : ℕ} (s : Set.powersetCard I (n + 1))
    (i : Fin (n + 1)) : ⇑(sEmb (eraseCard s i)) = i.removeNth (sEmb s) := by
  symm
  refine Finset.orderEmbOfFin_unique (eraseCard s i).prop (fun q ↦ ?_)
    ((sEmb s).strictMono.comp (Fin.strictMono_succAbove i))
  rw [Fin.removeNth_apply]
  exact Finset.mem_erase.mpr
    ⟨(sEmb s).injective.ne (Fin.succAbove_ne i q), Finset.orderEmbOfFin_mem s.val s.prop _⟩

private theorem orderEmbOfFin_insertCard_zero {n : ℕ} (s : Set.powersetCard I n) (j : I)
    (hj : ∀ a ∈ s.val, j < a) (hnot : j ∉ s.val) : sEmb (insertCard s j hnot) 0 = j := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  have hne : (insertCard s j hnot).val.Nonempty := ⟨j, Finset.mem_insert_self j s.val⟩
  have h0 : (insertCard s j hnot).val.orderEmbOfFin (insertCard s j hnot).prop
      ⟨0, Nat.zero_lt_succ n⟩ = (insertCard s j hnot).val.min' hne :=
    Finset.orderEmbOfFin_zero _ (Nat.zero_lt_succ n)
  change (insertCard s j hnot).val.orderEmbOfFin (insertCard s j hnot).prop
    ⟨0, Nat.zero_lt_succ n⟩ = j
  rw [h0]
  refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self j s.val)) ?_
  refine Finset.le_min' _ hne j fun a ha ↦ ?_
  rcases Finset.mem_insert.mp ha with rfl | has
  · exact le_rfl
  · exact (hj a has).le

private theorem orderEmbOfFin_insertCard_succ {n : ℕ} (s : Set.powersetCard I n) (j : I)
    (hj : ∀ a ∈ s.val, j < a) (hnot : j ∉ s.val) (p : Fin n) :
    sEmb (insertCard s j hnot) p.succ = sEmb s p := by
  have hrem : ⇑(sEmb s) = Fin.removeNth 0 (sEmb (insertCard s j hnot)) := by
    symm
    refine Finset.orderEmbOfFin_unique s.prop (fun q ↦ ?_)
      ((sEmb (insertCard s j hnot)).strictMono.comp (Fin.strictMono_succAbove 0))
    rw [Fin.removeNth_apply, Fin.succAbove_zero]
    have hmem : sEmb (insertCard s j hnot) q.succ ∈ (insertCard s j hnot).val := by
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
      exact Finset.orderEmbOfFin_mem _ _ q.succ
    rcases Finset.mem_insert.mp hmem with hq | hq
    · exfalso
      have hlt : sEmb (insertCard s j hnot) 0 < sEmb (insertCard s j hnot) q.succ :=
        (sEmb (insertCard s j hnot)).strictMono (Fin.succ_pos q)
      rw [orderEmbOfFin_insertCard_zero s j hj hnot, hq] at hlt
      exact lt_irrefl j hlt
    · exact hq
  exact congrFun hrem.symm p

private theorem pbwBasis_mem_pbwFiltration (b : Module.Basis I K L) (α : I →₀ ℕ) :
    b.pbwBasis α ∈ pbwFiltration K L α.degree := by
  rw [b.mem_pbwFiltration_iff_pbwBasis_repr]
  intro β hβ
  rw [b.pbwBasis.repr_self, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hβ
  rw [hβ]

private theorem sort_toMultiset_add_single_one (α : I →₀ ℕ) (j : I) :
    (j :: α.toMultiset.sort (· ≤ ·)).insertionSort (· ≤ ·) =
      (α + Finsupp.single j 1).toMultiset.sort (· ≤ ·) := by
  let word := j :: α.toMultiset.sort (· ≤ ·)
  have hm : ((word.insertionSort (· ≤ ·) : List I) : Multiset I) =
      (α + Finsupp.single j 1).toMultiset := by
    rw [Multiset.coe_eq_coe.mpr (List.perm_insertionSort _ _)]
    change (j :: α.toMultiset.sort (· ≤ ·) : Multiset I) = (α + Finsupp.single j 1).toMultiset
    rw [← Multiset.cons_coe, Multiset.sort_eq, Finsupp.toMultiset_add_single_one]
  have hsort : (word.insertionSort (· ≤ ·) : Multiset I).sort (· ≤ ·) =
      word.insertionSort (· ≤ ·) := by
    rw [Multiset.coe_sort, List.mergeSort_eq_self (· ≤ ·) (List.pairwise_insertionSort _ _)]
  rw [← hsort, hm]

private theorem ι_mul_pbwBasis_sub_mem_pbwFiltration (b : Module.Basis I K L) (α : I →₀ ℕ)
    (j : I) :
    UniversalEnvelopingAlgebra.ι K (b j) * b.pbwBasis α - b.pbwBasis (α + Finsupp.single j 1) ∈
      pbwFiltration K L α.degree := by
  rw [b.pbwBasis_apply α, b.pbwBasis_apply (α + Finsupp.single j 1),
    ← pbwMonomial_cons, ← sort_toMultiset_add_single_one α j]
  have h := pbwMonomial_sub_insertionSort_mem_pbwFiltrationPrevious K L (· ≤ ·) b
    (j :: α.toMultiset.sort (· ≤ ·))
  rwa [List.length_cons, pbwFiltrationPrevious_succ, Multiset.length_sort,
    Finsupp.card_toMultiset_eq_degree] at h

private theorem ι_mul_pbwBasis_of_le (b : Module.Basis I K L) (α : I →₀ ℕ) (j : I)
    (hj : ∀ i ∈ α.support, j ≤ i) :
    UniversalEnvelopingAlgebra.ι K (b j) * b.pbwBasis α =
      b.pbwBasis (α + Finsupp.single j 1) := by
  rw [b.pbwBasis_apply α, b.pbwBasis_apply (α + Finsupp.single j 1),
    ← pbwMonomial_cons, ← sort_toMultiset_add_single_one α j]
  have hpair : (j :: α.toMultiset.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_cons.mpr ⟨fun i hi ↦ by
      rw [Multiset.mem_sort, Finsupp.mem_toMultiset] at hi; exact hj i hi,
      Multiset.pairwise_sort _ _⟩
  rw [(List.perm_insertionSort (· ≤ ·) (j :: α.toMultiset.sort (· ≤ ·))).eq_of_sortedLE
    (List.pairwise_insertionSort _ _).sortedLE hpair.sortedLE]

private theorem counit_pbwBasis_of_ne_zero (b : Module.Basis I K L) {α : I →₀ ℕ}
    (hα : α ≠ 0) : Coalgebra.counit (R := K) (b.pbwBasis α) = 0 := by
  rw [b.pbwBasis_apply α]
  have hlen : (α.toMultiset.sort (· ≤ ·)).length ≠ 0 := by
    rw [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree, ne_eq, Finsupp.degree_eq_zero_iff]
    exact hα
  obtain ⟨i, rest, hword⟩ :=
    List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero hlen))
  rw [hword, pbwMonomial_cons, Bialgebra.counit_mul,
    TauCeti.UniversalEnvelopingAlgebra.counit_ι, zero_mul]

private noncomputable def ceBasis (b : Module.Basis I K L) (k : ℕ) :
    Module.Basis ((I →₀ ℕ) × Set.powersetCard I k) K (CE k) :=
  b.pbwBasis.tensorProduct (b.exteriorPower k)

private theorem ceBasis_apply (b : Module.Basis I K L) (k : ℕ) (α : I →₀ ℕ)
    (s : Set.powersetCard I k) : ceBasis b k (α, s) = b.pbwBasis α ⊗ₜ[K] b.exteriorPower k s :=
  Module.Basis.tensorProduct_apply b.pbwBasis (b.exteriorPower k) α s

private noncomputable def ceFiltration (b : Module.Basis I K L) (k D : ℕ) : Submodule K (CE k) :=
  Submodule.span K (ceBasis b k '' {e | e.1.degree + k ≤ D})

private theorem mem_ceFiltration_iff (b : Module.Basis I K L) {k D : ℕ} {z : CE k} :
    z ∈ ceFiltration b k D ↔ ∀ e ∈ ((ceBasis b k).repr z).support, e.1.degree + k ≤ D := by
  rw [ceFiltration, Module.Basis.mem_span_image]; simp [Set.subset_def]

private theorem tmul_mem_ceFiltration (b : Module.Basis I K L) {k d D : ℕ}
    {u : UniversalEnvelopingAlgebra K L} (hu : u ∈ pbwFiltration K L d)
    (w : ⋀[K]^k L) (hd : d + k ≤ D) : u ⊗ₜ[K] w ∈ ceFiltration b k D := by
  rw [mem_ceFiltration_iff]
  rintro ⟨α, s⟩ hmem
  rw [Finsupp.mem_support_iff, ceBasis, Module.Basis.tensorProduct_repr_tmul_apply,
    smul_eq_mul, mul_ne_zero_iff] at hmem
  have hdeg := (b.mem_pbwFiltration_iff_pbwBasis_repr.mp hu) α
    (Finsupp.mem_support_iff.mpr hmem.2)
  exact le_trans (Nat.add_le_add_right hdeg k) hd

private noncomputable def koszulHomotopyOnBasis (b : Module.Basis I K L) (k : ℕ)
    (e : (I →₀ ℕ) × Set.powersetCard I k) : CE (k + 1) :=
  if hne : (e.1.support ∪ e.2.val).Nonempty then
    let j₀ := (e.1.support ∪ e.2.val).min' hne
    if hj : j₀ ∈ e.2.val then 0
    else -ceBasis b (k + 1) (e.1 - Finsupp.single j₀ 1, insertCard e.2 j₀ hj)
  else 0

private noncomputable def koszulHomotopy (b : Module.Basis I K L) (k : ℕ) :
    CE k →ₗ[K] CE (k + 1) :=
  (ceBasis b k).constr K (koszulHomotopyOnBasis b k)

private theorem koszulHomotopy_ceBasis_eq_zero_of_mem (b : Module.Basis I K L) (k : ℕ)
    (α : I →₀ ℕ) (s : Set.powersetCard I k) (hne : (α.support ∪ s.val).Nonempty)
    (hj : (α.support ∪ s.val).min' hne ∈ s.val) :
    koszulHomotopy b k (ceBasis b k (α, s)) = 0 := by
  rw [koszulHomotopy, Module.Basis.constr_basis, koszulHomotopyOnBasis,
    dite_eq_left hne, dite_eq_left hj]

private theorem koszulHomotopy_ceBasis_eq_neg_of_notMem (b : Module.Basis I K L) (k : ℕ)
    (α : I →₀ ℕ) (s : Set.powersetCard I k) (hne : (α.support ∪ s.val).Nonempty)
    (hj : (α.support ∪ s.val).min' hne ∉ s.val) :
    koszulHomotopy b k (ceBasis b k (α, s)) =
      -ceBasis b (k + 1)
        (α - Finsupp.single ((α.support ∪ s.val).min' hne) 1,
          insertCard s ((α.support ∪ s.val).min' hne) hj) := by
  rw [koszulHomotopy, Module.Basis.constr_basis, koszulHomotopyOnBasis,
    dite_eq_left hne, dite_eq_right hj]

private theorem tsub_add_single_one_eq_self {α : I →₀ ℕ} {j : I} (hj : j ∈ α.support) :
    (α - Finsupp.single j 1) + Finsupp.single j 1 = α := by
  refine tsub_add_cancel_of_le fun i ↦ ?_
  by_cases hi : i = j
  · subst hi; rw [Finsupp.single_eq_same]; exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  · rw [Finsupp.single_eq_of_ne hi]; exact Nat.zero_le _

private theorem sub_single_one_degree {α : I →₀ ℕ} {j : I} (hj : j ∈ α.support) :
    (α - Finsupp.single j 1).degree + 1 = α.degree := by
  have hdeg := congrArg Finsupp.degree (tsub_add_single_one_eq_self hj)
  rw [map_add, Finsupp.degree_single] at hdeg
  exact hdeg

private theorem koszulHomotopy_mem_ceFiltration (b : Module.Basis I K L) {k D : ℕ}
    {z : CE k} (hz : z ∈ ceFiltration b k D) :
    koszulHomotopy b k z ∈ ceFiltration b (k + 1) D := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨α, s⟩, hdeg, rfl⟩
    simp only [Set.mem_ofPred_eq] at hdeg
    by_cases hne : (α.support ∪ s.val).Nonempty
    · let j₀ := (α.support ∪ s.val).min' hne
      by_cases hj : j₀ ∈ s.val
      · rw [koszulHomotopy_ceBasis_eq_zero_of_mem b k α s hne hj]; exact Submodule.zero_mem _
      · rw [koszulHomotopy_ceBasis_eq_neg_of_notMem b k α s hne hj]
        refine Submodule.neg_mem _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
        have hjα : j₀ ∈ α.support :=
          (Finset.mem_union.mp (Finset.min'_mem _ hne)).resolve_right hj
        have hsub : (α - Finsupp.single j₀ 1).degree + 1 = α.degree := sub_single_one_degree hjα
        change (α - Finsupp.single j₀ 1).degree + (k + 1) ≤ D
        omega
    · rw [koszulHomotopy, Module.Basis.constr_basis, koszulHomotopyOnBasis, dite_eq_right hne]
      exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

private noncomputable def koszulDefect (b : Module.Basis I K L) : (n : ℕ) → CE n →ₗ[K] CE n
  | 0 => LinearMap.id - (ceBoundary K L 0).comp (koszulHomotopy b 0)
  | k + 1 => LinearMap.id -
      ((ceBoundary K L (k + 1)).comp (koszulHomotopy b (k + 1)) +
        (koszulHomotopy b k).comp (ceBoundary K L k))

private theorem ceBoundary_ceBasis_sub_mem (b : Module.Basis I K L) (k : ℕ) (α : I →₀ ℕ)
    (s : Set.powersetCard I (k + 1)) :
    ceBoundary K L k (ceBasis b (k + 1) (α, s)) -
        ∑ i : Fin (k + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) •
          ceBasis b k (α + Finsupp.single (sEmb s i) 1, eraseCard s i) ∈
      ceFiltration b k (α.degree + k) := by
  have hext (i : Fin (k + 1)) :
      exteriorPower.ιMulti K k (i.removeNth (b ∘ sEmb s)) = b.exteriorPower k (eraseCard s i) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, orderEmbOfFin_eraseCard]; rfl
  have hterm (i : Fin (k + 1)) :
      (-1 : ℤ) ^ ((i : ℕ) + 1) •
          ((UniversalEnvelopingAlgebra.ι K (b (sEmb s i)) * b.pbwBasis α) ⊗ₜ[K]
            exteriorPower.ιMulti K k (i.removeNth (b ∘ sEmb s))) -
        (-1 : ℤ) ^ ((i : ℕ) + 1) •
          ceBasis b k (α + Finsupp.single (sEmb s i) 1, eraseCard s i) ∈
        ceFiltration b k (α.degree + k) := by
    rw [hext i, ceBasis_apply, ← zsmul_sub, ← TensorProduct.sub_tmul]
    exact zsmul_mem
      (tmul_mem_ceFiltration b (ι_mul_pbwBasis_sub_mem_pbwFiltration b α _) _ le_rfl) _
  cases k with
  | zero =>
    rw [ceBasis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      ceBoundary_zero_tmul_ιMulti, Fin.sum_univ_one]
    have hrem : (0 : Fin 1).removeNth (b ∘ sEmb s) = ![] := Subsingleton.elim _ _
    simpa only [Fin.val_zero, zero_add, pow_one, neg_one_zsmul, Function.comp_apply,
      hrem] using hterm 0
  | succ m =>
    rw [ceBasis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      ceBoundary_succ_tmul_ιMulti]
    have hsum1 :
        ∑ i : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
            ((UniversalEnvelopingAlgebra.ι K (b (sEmb s i)) * b.pbwBasis α) ⊗ₜ[K]
              exteriorPower.ιMulti K (m + 1) (i.removeNth (b ∘ sEmb s))) -
          ∑ i : Fin (m + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) •
            ceBasis b (m + 1) (α + Finsupp.single (sEmb s i) 1, eraseCard s i) ∈
          ceFiltration b (m + 1) (α.degree + (m + 1)) := by
      rw [← Finset.sum_sub_distrib]; exact Submodule.sum_mem _ fun i _ ↦ hterm i
    have hsum2 :
        ∑ i : Fin (m + 1), ∑ j ≥ i, (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ) + 1) •
            (b.pbwBasis α ⊗ₜ[K] exteriorPower.ιMulti K (m + 1)
              (Matrix.vecCons ⁅(b ∘ sEmb s) i.castSucc, (b ∘ sEmb s) j.succ⁆
                (j.removeNth (i.castSucc.removeNth (b ∘ sEmb s))))) ∈
          ceFiltration b (m + 1) (α.degree + (m + 1)) :=
      Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦
        zsmul_mem (tmul_mem_ceFiltration b (pbwBasis_mem_pbwFiltration b α) _ le_rfl) _
    rw [add_sub_right_comm]; exact Submodule.add_mem _ hsum1 hsum2

private theorem min_eq_of_le_all {S : Finset I} (hS : S.Nonempty) {j : I}
    (hjmem : j ∈ S) (hjle : ∀ a ∈ S, j ≤ a) : S.min' hS = j :=
  le_antisymm (Finset.min'_le S j hjmem) (Finset.le_min' S hS j hjle)

private theorem min_union_add_single_erase {n : ℕ} (α : I →₀ ℕ)
    (s : Set.powersetCard I (n + 1)) (hne : (α.support ∪ s.val).Nonempty)
    (x : I) (hx : (α.support ∪ s.val).min' hne ≤ x) (p : Fin (n + 1))
    (hmem : (α.support ∪ s.val).min' hne ∈ (α + Finsupp.single x 1).support ∪ (eraseCard s p).val)
    (hne' : ((α + Finsupp.single x 1).support ∪ (eraseCard s p).val).Nonempty) :
    ((α + Finsupp.single x 1).support ∪ (eraseCard s p).val).min' hne' =
      (α.support ∪ s.val).min' hne := by
  refine min_eq_of_le_all hne' hmem fun a ha ↦ ?_
  rcases Finset.mem_union.mp ha with ha1 | ha2
  · rcases Finset.mem_union.mp (Finsupp.support_add ha1) with haα | ha1'
    · exact Finset.min'_le _ a (Finset.mem_union_left _ haα)
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ha1')]; exact hx
  · exact Finset.min'_le _ a (Finset.mem_union_right _ (Finset.erase_subset _ _ ha2))

private theorem koszulDefect_mem_ceFiltration_zero (b : Module.Basis I K L)
    (α : I →₀ ℕ) (s : Set.powersetCard I 0) (hpos : 0 < α.degree + 0) :
    koszulDefect b 0 (ceBasis b 0 (α, s)) ∈ ceFiltration b 0 (α.degree + 0 - 1) := by
  have hαne : α ≠ 0 := fun h ↦ by simp [h] at hpos
  have hs0 : s.val = ∅ := Finset.card_eq_zero.mp s.prop
  have hne : (α.support ∪ s.val).Nonempty := by
    simpa [hs0] using Finsupp.support_nonempty_iff.mpr hαne
  let j₀ := (α.support ∪ s.val).min' hne
  have hjnot : j₀ ∉ s.val := by simp [hs0]
  have hjα : j₀ ∈ α.support := by
    have h := Finset.min'_mem (α.support ∪ s.val) hne; simpa [j₀, hs0] using h
  have hle : ∀ i ∈ (α - Finsupp.single j₀ 1).support, j₀ ≤ i := fun i hi ↦
    Finset.min'_le _ i (Finset.mem_union_left _ (Finsupp.support_mono tsub_le_self hi))
  have hemb : sEmb (insertCard s j₀ hjnot) 0 = j₀ :=
    orderEmbOfFin_insertCard_zero s j₀ (fun a ha ↦ by simp [hs0] at ha) hjnot
  have h0 : exteriorPower.ιMulti K 0 ![] = b.exteriorPower 0 s := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    exact congrArg (exteriorPower.ιMulti K 0) (Subsingleton.elim ![] _)
  have hcalc : ceBoundary K L 0 (koszulHomotopy b 0 (ceBasis b 0 (α, s))) = ceBasis b 0 (α, s) := by
    rw [koszulHomotopy_ceBasis_eq_neg_of_notMem b 0 α s hne hjnot, map_neg, ceBasis_apply,
      exteriorPower.basis_apply, exteriorPower.ιMulti_family, ceBoundary_zero_tmul_ιMulti,
      neg_neg, Function.comp_apply, hemb, ι_mul_pbwBasis_of_le b _ j₀ hle,
      tsub_add_single_one_eq_self hjα, h0, ← ceBasis_apply]
  rw [koszulDefect, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hcalc, sub_self]
  exact Submodule.zero_mem _

private theorem koszulDefect_mem_ceFiltration_succ_mem (b : Module.Basis I K L) (k : ℕ)
    (α : I →₀ ℕ) (s : Set.powersetCard I (k + 1)) (hne : (α.support ∪ s.val).Nonempty)
    (hj : (α.support ∪ s.val).min' hne ∈ s.val) :
    koszulDefect b (k + 1) (ceBasis b (k + 1) (α, s)) ∈ ceFiltration b (k + 1) (α.degree + k) := by
  let j₀ := (α.support ∪ s.val).min' hne
  have hj0 : sEmb s 0 = j₀ := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    have hmin_eq : s.val.orderEmbOfFin s.prop ⟨0, Nat.succ_pos k⟩ = s.val.min' ⟨j₀, hj⟩ :=
      Finset.orderEmbOfFin_zero _ (Nat.succ_pos k)
    change s.val.orderEmbOfFin s.prop ⟨0, Nat.succ_pos k⟩ = j₀
    rw [hmin_eq]
    exact min_eq_of_le_all _ hj fun a ha ↦ Finset.min'_le _ a (Finset.mem_union_right _ ha)
  have hk1 : ceBoundary K L (k + 1) (koszulHomotopy b (k + 1) (ceBasis b (k + 1) (α, s))) = 0 := by
    rw [koszulHomotopy_ceBasis_eq_zero_of_mem b (k + 1) α s hne hj, map_zero]
  have hbd_h := koszulHomotopy_mem_ceFiltration b (ceBoundary_ceBasis_sub_mem b k α s)
  rw [map_sub, map_sum] at hbd_h
  have hsum :
      (∑ i : Fin (k + 1), koszulHomotopy b k ((-1 : ℤ) ^ ((i : ℕ) + 1) •
        ceBasis b k (α + Finsupp.single (sEmb s i) 1, eraseCard s i))) =
      ceBasis b (k + 1) (α, s) := by
    rw [Fin.sum_univ_succ]
    have hzero :
        koszulHomotopy b k ((-1 : ℤ) ^ (((0 : Fin (k + 1)) : ℕ) + 1) •
          ceBasis b k (α + Finsupp.single (sEmb s 0) 1, eraseCard s 0)) =
        ceBasis b (k + 1) (α, s) := by
      have hjmem0 : j₀ ∈ (α + Finsupp.single j₀ 1).support ∪ (eraseCard s 0).val :=
        Finset.mem_union_left _ (by simp)
      have hne0 : ((α + Finsupp.single j₀ 1).support ∪ (eraseCard s 0).val).Nonempty := ⟨j₀, hjmem0⟩
      have hmin0 := min_union_add_single_erase α s hne j₀ le_rfl 0 hjmem0 hne0
      have hjnot0 : ((α + Finsupp.single j₀ 1).support ∪ (eraseCard s 0).val).min' hne0 ∉
          (eraseCard s 0).val := by
        rw [hmin0, show (α.support ∪ s.val).min' hne = sEmb s 0 from hj0.symm]
        exact Finset.notMem_erase _ _
      have harg0 :
          (α + Finsupp.single j₀ 1 - Finsupp.single
              (((α + Finsupp.single j₀ 1).support ∪ (eraseCard s 0).val).min' hne0) 1,
            insertCard (eraseCard s 0)
              (((α + Finsupp.single j₀ 1).support ∪ (eraseCard s 0).val).min' hne0) hjnot0) =
            (α, s) := by
        refine Prod.ext (by dsimp only; rw [hmin0, add_tsub_cancel_right]) (Subtype.ext ?_)
        change insert (((α + Finsupp.single j₀ 1).support ∪ (eraseCard s 0).val).min' hne0)
          (s.val.erase (sEmb s 0)) = s.val
        rw [hmin0, show (α.support ∪ s.val).min' hne = sEmb s 0 from hj0.symm,
          Set.powersetCard.ofFinEmbEquiv_symm_apply]
        exact Finset.insert_erase (Finset.orderEmbOfFin_mem s.val s.prop 0)
      rw [map_zsmul, hj0, Fin.val_zero, zero_add, pow_one, neg_one_zsmul,
        koszulHomotopy_ceBasis_eq_neg_of_notMem b k _ _ hne0 hjnot0, neg_neg, harg0]
    have htail :
        (∑ p : Fin k, koszulHomotopy b k ((-1 : ℤ) ^ ((p.succ : ℕ) + 1) •
          ceBasis b k (α + Finsupp.single (sEmb s p.succ) 1, eraseCard s p.succ))) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      let si := sEmb s p.succ
      have hsi_mem : si ∈ s.val := by
        dsimp [si]; rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
        exact Finset.orderEmbOfFin_mem s.val s.prop p.succ
      have hj_mem : j₀ ∈ (eraseCard s p.succ).val := by
        rw [← hj0, Set.powersetCard.ofFinEmbEquiv_symm_apply]
        exact Finset.mem_erase.mpr
          ⟨(sEmb s).injective.ne (Fin.succ_ne_zero p).symm, Finset.orderEmbOfFin_mem s.val s.prop 0⟩
      have hnep : ((α + Finsupp.single si 1).support ∪ (eraseCard s p.succ).val).Nonempty :=
        ⟨j₀, Finset.mem_union_right _ hj_mem⟩
      have hminp := min_union_add_single_erase α s hne si
        (Finset.min'_le _ si (Finset.mem_union_right _ hsi_mem)) p.succ
        (Finset.mem_union_right _ hj_mem) hnep
      have hj_min_mem : ((α + Finsupp.single si 1).support ∪ (eraseCard s p.succ).val).min' hnep ∈
          (eraseCard s p.succ).val := by rw [hminp]; exact hj_mem
      rw [map_zsmul, koszulHomotopy_ceBasis_eq_zero_of_mem b k _ _ hnep hj_min_mem, zsmul_zero]
    rw [hzero, htail, add_zero]
  rw [koszulDefect, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, hk1, zero_add]
  rw [hsum] at hbd_h; rw [← neg_sub]; exact Submodule.neg_mem _ hbd_h

private theorem koszulDefect_mem_ceFiltration_succ_notMem (b : Module.Basis I K L) (k : ℕ)
    (α : I →₀ ℕ) (s : Set.powersetCard I (k + 1)) (hne : (α.support ∪ s.val).Nonempty)
    (hj : (α.support ∪ s.val).min' hne ∉ s.val) :
    koszulDefect b (k + 1) (ceBasis b (k + 1) (α, s)) ∈ ceFiltration b (k + 1) (α.degree + k) := by
  let j₀ := (α.support ∪ s.val).min' hne
  have hjα : j₀ ∈ α.support := (Finset.mem_union.mp (Finset.min'_mem _ hne)).resolve_right hj
  have hjlt : ∀ a ∈ s.val, j₀ < a := fun a ha ↦
    lt_of_le_of_ne (Finset.min'_le _ a (Finset.mem_union_right _ ha))
      fun heq ↦ hj (by change j₀ ∈ s.val; rwa [heq])
  let α' := α - Finsupp.single j₀ 1
  have hαdeg : α'.degree + 1 = α.degree := sub_single_one_degree hjα
  have hαadd : α' + Finsupp.single j₀ 1 = α := tsub_add_single_one_eq_self hjα
  let sIns := insertCard s j₀ hj
  have h1_err := ceBoundary_ceBasis_sub_mem b (k + 1) α' sIns
  rw [show α'.degree + (k + 1) = α.degree + k by omega] at h1_err
  have h1_eq : ceBoundary K L (k + 1) (koszulHomotopy b (k + 1) (ceBasis b (k + 1) (α, s))) =
      -ceBoundary K L (k + 1) (ceBasis b (k + 2) (α', sIns)) := by
    rw [koszulHomotopy_ceBasis_eq_neg_of_notMem b (k + 1) α s hne hj, map_neg]
  have h2_err := koszulHomotopy_mem_ceFiltration b (ceBoundary_ceBasis_sub_mem b k α s)
  rw [map_sub, map_sum] at h2_err
  let T1 := -∑ i : Fin (k + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) • ceBasis b (k + 1)
    (α' + Finsupp.single (sEmb sIns i) 1, eraseCard sIns i)
  let T2 := ∑ p : Fin (k + 1), koszulHomotopy b k ((-1 : ℤ) ^ ((p : ℕ) + 1) • ceBasis b k
    (α + Finsupp.single (sEmb s p) 1, eraseCard s p))
  have hsum_eq : T1 + T2 = ceBasis b (k + 1) (α, s) := by
    dsimp only [T1, T2]
    rw [Fin.sum_univ_succ, neg_add, add_assoc]
    have hT0 :
        -((-1 : ℤ) ^ (((0 : Fin (k + 2)) : ℕ) + 1) • ceBasis b (k + 1)
            (α' + Finsupp.single (sEmb sIns 0) 1, eraseCard sIns 0)) =
          ceBasis b (k + 1) (α, s) := by
      have her0 : eraseCard sIns 0 = s := by
        refine Subtype.ext ?_
        change (insert j₀ s.val).erase (sEmb sIns 0) = s.val
        rw [orderEmbOfFin_insertCard_zero s j₀ hjlt hj, Finset.erase_insert hj]
      rw [orderEmbOfFin_insertCard_zero s j₀ hjlt hj, hαadd, her0, Fin.val_zero, zero_add,
        pow_one, neg_one_zsmul, neg_neg]
    have hTtail :
        (-∑ p : Fin (k + 1), (-1 : ℤ) ^ ((p.succ : ℕ) + 1) • ceBasis b (k + 1)
            (α' + Finsupp.single (sEmb sIns p.succ) 1, eraseCard sIns p.succ)) +
          (∑ p : Fin (k + 1), koszulHomotopy b k ((-1 : ℤ) ^ ((p : ℕ) + 1) • ceBasis b k
            (α + Finsupp.single (sEmb s p) 1, eraseCard s p))) = 0 := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      let sp := sEmb s p
      have hsp_mem : sp ∈ s.val := by
        dsimp [sp]; rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
        exact Finset.orderEmbOfFin_mem s.val s.prop p
      have hj_add_mem : j₀ ∈ (α + Finsupp.single sp 1).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply]
        exact Nat.ne_of_gt (Nat.add_pos_left
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hjα)) _)
      have hne_p : ((α + Finsupp.single sp 1).support ∪ (eraseCard s p).val).Nonempty :=
        ⟨j₀, Finset.mem_union_left _ hj_add_mem⟩
      have hmin_p := min_union_add_single_erase α s hne sp (hjlt sp hsp_mem).le p
        (Finset.mem_union_left _ hj_add_mem) hne_p
      have hjnot_p : ((α + Finsupp.single sp 1).support ∪ (eraseCard s p).val).min' hne_p ∉
          (eraseCard s p).val := by rw [hmin_p]; exact fun h ↦ hj (Finset.erase_subset _ _ h)
      have hjne : j₀ ≠ sp := (hjlt sp hsp_mem).ne
      have harg_p :
          (α + Finsupp.single sp 1 - Finsupp.single
              (((α + Finsupp.single sp 1).support ∪ (eraseCard s p).val).min' hne_p) 1,
            insertCard (eraseCard s p)
              (((α + Finsupp.single sp 1).support ∪ (eraseCard s p).val).min' hne_p) hjnot_p) =
            (α' + Finsupp.single (sEmb sIns p.succ) 1, eraseCard sIns p.succ) := by
        refine Prod.ext ?_ (Subtype.ext ?_)
        · dsimp only; rw [hmin_p, orderEmbOfFin_insertCard_succ s j₀ hjlt hj p]
          change (α + Finsupp.single sp 1) - Finsupp.single j₀ 1 = α' + Finsupp.single sp 1
          ext i; simp only [α', Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
          by_cases hij : j₀ = i
          · subst hij; have hji : sp ≠ j₀ := hjne.symm; simp [hji]
          · by_cases his : sp = i <;> simp [hij, his]
        · change insert (((α + Finsupp.single sp 1).support ∪ (eraseCard s p).val).min' hne_p)
            (s.val.erase sp) = (insert j₀ s.val).erase (sEmb sIns p.succ)
          rw [hmin_p, orderEmbOfFin_insertCard_succ s j₀ hjlt hj p]
          change insert j₀ (s.val.erase sp) = (insert j₀ s.val).erase sp
          rw [Finset.erase_insert_of_ne hjne]
      have hsign : (-1 : ℤ) ^ ((p.succ : ℕ) + 1) = -(-1 : ℤ) ^ ((p : ℕ) + 1) := by
        rw [Fin.val_succ, add_right_comm, pow_succ, mul_neg_one]
      rw [map_zsmul, koszulHomotopy_ceBasis_eq_neg_of_notMem b k _ _ hne_p hjnot_p,
        harg_p, hsign, neg_zsmul, smul_neg, neg_add_cancel]
    rw [hTtail, add_zero, hT0]
  have h1' : ceBoundary K L (k + 1) (koszulHomotopy b (k + 1) (ceBasis b (k + 1) (α, s))) -
      T1 ∈ ceFiltration b (k + 1) (α.degree + k) := by
    rw [h1_eq]; dsimp only [T1]
    have hrew :
        -ceBoundary K L (k + 1) (ceBasis b (k + 2) (α', sIns)) -
            -∑ i : Fin (k + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) • ceBasis b (k + 1)
              (α' + Finsupp.single (sEmb sIns i) 1, eraseCard sIns i) =
          -(ceBoundary K L (k + 1) (ceBasis b (k + 2) (α', sIns)) -
            ∑ i : Fin (k + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) • ceBasis b (k + 1)
              (α' + Finsupp.single (sEmb sIns i) 1, eraseCard sIns i)) := by abel
    rw [hrew]; exact Submodule.neg_mem _ h1_err
  have hcomb :
      (ceBoundary K L (k + 1) (koszulHomotopy b (k + 1) (ceBasis b (k + 1) (α, s))) +
          koszulHomotopy b k (ceBoundary K L k (ceBasis b (k + 1) (α, s)))) -
        (T1 + T2) ∈ ceFiltration b (k + 1) (α.degree + k) := by
    rw [add_sub_add_comm]; exact Submodule.add_mem _ h1' h2_err
  rw [hsum_eq] at hcomb
  rw [koszulDefect, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, ← neg_sub]
  exact Submodule.neg_mem _ hcomb

private theorem koszulDefect_mem_ceFiltration (b : Module.Basis I K L) :
    ∀ (n : ℕ) (e : (I →₀ ℕ) × Set.powersetCard I n), 0 < e.1.degree + n →
      koszulDefect b n (ceBasis b n e) ∈ ceFiltration b n (e.1.degree + n - 1)
  | 0, ⟨α, s⟩, hpos => koszulDefect_mem_ceFiltration_zero b α s hpos
  | k + 1, ⟨α, s⟩, _ => by
    have hne : (α.support ∪ s.val).Nonempty := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [s.prop]; exact Nat.succ_pos k)
      exact ⟨a, Finset.mem_union_right _ ha⟩
    dsimp only; rw [show α.degree + (k + 1) - 1 = α.degree + k by omega]
    by_cases hj : (α.support ∪ s.val).min' hne ∈ s.val
    · exact koszulDefect_mem_ceFiltration_succ_mem b k α s hne hj
    · exact koszulDefect_mem_ceFiltration_succ_notMem b k α s hne hj

private noncomputable def contractingHomotopyOnBasis (b : Module.Basis I K L) (n : ℕ) :
    (I →₀ ℕ) × Set.powersetCard I n → CE (n + 1) :=
  (InvImage.wf (fun e : (I →₀ ℕ) × Set.powersetCard I n ↦ e.1.degree + n)
    Nat.lt_wfRel.wf).fix fun e rec ↦
    if _he : e.1.degree + n = 0 then 0
    else koszulHomotopy b n (ceBasis b n e) +
      ((ceBasis b n).repr (koszulDefect b n (ceBasis b n e))).sum fun e' c ↦
        if hlt : e'.1.degree + n < e.1.degree + n then c • rec e' hlt else 0

private theorem contractingHomotopyOnBasis_eq_of_pos (b : Module.Basis I K L) (n : ℕ)
    {e : (I →₀ ℕ) × Set.powersetCard I n} (hpos : 0 < e.1.degree + n) :
    contractingHomotopyOnBasis b n e = koszulHomotopy b n (ceBasis b n e) +
      ((ceBasis b n).repr (koszulDefect b n (ceBasis b n e))).sum fun e' c ↦
        if _hlt : e'.1.degree + n < e.1.degree + n then c • contractingHomotopyOnBasis b n e'
        else 0 := by
  rw [contractingHomotopyOnBasis, WellFounded.fix_eq, dite_eq_right (Nat.ne_of_gt hpos)]

private noncomputable def contractingHomotopy (b : Module.Basis I K L) (n : ℕ) :
    CE n →ₗ[K] CE (n + 1) :=
  (ceBasis b n).constr K (contractingHomotopyOnBasis b n)

private theorem contractingHomotopy_ceBasis_eq_of_pos (b : Module.Basis I K L) (n : ℕ)
    {e : (I →₀ ℕ) × Set.powersetCard I n} (hpos : 0 < e.1.degree + n) :
    contractingHomotopy b n (ceBasis b n e) =
      koszulHomotopy b n (ceBasis b n e) +
        contractingHomotopy b n (koszulDefect b n (ceBasis b n e)) := by
  rw [contractingHomotopy, Module.Basis.constr_basis, contractingHomotopyOnBasis_eq_of_pos b n hpos]
  congr 1
  have hmem := (mem_ceFiltration_iff b).mp (koszulDefect_mem_ceFiltration b n e hpos)
  have hconstr : (ceBasis b n).constr K (contractingHomotopyOnBasis b n)
        (koszulDefect b n (ceBasis b n e)) =
      ((ceBasis b n).repr (koszulDefect b n (ceBasis b n e))).sum fun e' c ↦
        c • contractingHomotopyOnBasis b n e' := by rw [Module.Basis.constr_apply]
  rw [hconstr]
  refine Finset.sum_congr rfl fun e' he' ↦ ?_
  exact dite_eq_left (Nat.lt_of_le_of_lt (hmem e' he') (Nat.sub_lt hpos Nat.one_pos))

private theorem ceBasis_sum_repr (b : Module.Basis I K L) (k : ℕ) (y : CE k) :
    ((ceBasis b k).repr y).sum (fun e c ↦ c • ceBasis b k e) = y := by
  simpa [Finsupp.linearCombination_apply] using (ceBasis b k).linearCombination_repr y

private theorem ceFiltration_zero_aug_eq_zero (b : Module.Basis I K L)
    {y : CE 0} (hy : augZero K L y = 0) :
    contractingHomotopy b 0 y =
      koszulHomotopy b 0 y + contractingHomotopy b 0 (koszulDefect b 0 y) := by
  have hsub0 : ∀ s t : Set.powersetCard I 0, s = t := fun s t ↦
    Subtype.ext (by simp [Finset.card_eq_zero.mp s.prop, Finset.card_eq_zero.mp t.prop])
  have hcoord : (0, ⟨∅, Finset.card_empty⟩) ∉ ((ceBasis b 0).repr y).support := by
    intro hmem
    have haug := congrArg (augZero K L) (ceBasis_sum_repr b 0 y)
    rw [hy, map_finsuppSum] at haug
    have hterm : ∀ e ∈ ((ceBasis b 0).repr y).support,
        augZero K L ((ceBasis b 0).repr y e • ceBasis b 0 e) =
          if e = (0, ⟨∅, Finset.card_empty⟩) then (ceBasis b 0).repr y e else 0 := by
      rintro ⟨α, s⟩ _
      rw [map_smul, ceBasis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      have hs : s = ⟨∅, Finset.card_empty⟩ := hsub0 s _
      have hv : (b ∘ sEmb s) = ![] := Subsingleton.elim _ _
      rw [hv, augZero_tmul_ιMulti]
      by_cases hα : α = 0
      · subst hα; simp [hs, b.pbwBasis_zero]
      · simp [Prod.ext_iff, hα, counit_pbwBasis_of_ne_zero b hα]
    rw [Finsupp.sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hmem] at haug
    exact (Finsupp.mem_support_iff.mp hmem) haug
  conv_lhs => rw [← ceBasis_sum_repr b 0 y]
  conv_rhs => rw [← ceBasis_sum_repr b 0 y]
  simp only [Finsupp.sum, map_sum, map_smul]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hpos : 0 < e.1.degree + 0 := by
    rcases e with ⟨α, s⟩
    have hα : α ≠ 0 := fun h ↦ by apply hcoord; rwa [h, hsub0 s ⟨∅, Finset.card_empty⟩] at he
    simpa [Nat.pos_iff_ne_zero, Finsupp.degree_eq_zero_iff] using hα
  rw [contractingHomotopy_ceBasis_eq_of_pos b 0 hpos, smul_add]

private theorem contractingHomotopy_ceBoundary_h (b : Module.Basis I K L) (k : ℕ) (z : CE (k + 1)) :
    contractingHomotopy b k (ceBoundary K L k (koszulHomotopy b k (ceBoundary K L k z))) =
      koszulHomotopy b k (ceBoundary K L k z) := by
  let y := ceBoundary K L k z
  have hy_eq : contractingHomotopy b k y =
      koszulHomotopy b k y + contractingHomotopy b k (koszulDefect b k y) := by
    cases k with
    | zero => exact ceFiltration_zero_aug_eq_zero b (augZero_ceBoundary_zero z)
    | succ m =>
      conv_lhs => rw [← ceBasis_sum_repr b (m + 1) y]
      conv_rhs => rw [← ceBasis_sum_repr b (m + 1) y]
      simp only [Finsupp.sum, map_sum, map_smul]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [contractingHomotopy_ceBasis_eq_of_pos b (m + 1) (Nat.add_pos_right _ (Nat.succ_pos m)),
        smul_add]
  have hdef : ceBoundary K L k (koszulHomotopy b k y) = y - koszulDefect b k y := by
    cases k with
    | zero => simp [koszulDefect]
    | succ m =>
      have h0 : ceBoundary K L m y = 0 := LinearMap.congr_fun (ceBoundary_comp_ceBoundary m) z
      simp [koszulDefect, h0]
  rw [hdef, map_sub, hy_eq, add_sub_cancel_right]

private theorem ceBoundary_contractingHomotopy_add_of_mem (b : Module.Basis I K L) (k : ℕ) :
    ∀ (D : ℕ) (z : CE (k + 1)), z ∈ ceFiltration b (k + 1) D →
      ceBoundary K L (k + 1) (contractingHomotopy b (k + 1) z) +
        contractingHomotopy b k (ceBoundary K L k z) = z := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨e, heD, rfl⟩
      have hpos : 0 < e.1.degree + (k + 1) := Nat.add_pos_right _ (Nat.succ_pos k)
      have hlt : e.1.degree + (k + 1) - 1 < D := lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos) heD
      have hF' : ceBoundary K L (k + 1)
            (contractingHomotopy b (k + 1) (koszulDefect b (k + 1) (ceBasis b (k + 1) e))) =
          koszulDefect b (k + 1) (ceBasis b (k + 1) e) -
            contractingHomotopy b k
              (ceBoundary K L k (koszulDefect b (k + 1) (ceBasis b (k + 1) e))) :=
        eq_sub_of_add_eq (ih _ hlt _ (koszulDefect_mem_ceFiltration b (k + 1) e hpos))
      rw [contractingHomotopy_ceBasis_eq_of_pos b (k + 1) hpos, map_add]
      have hbd0 : ceBoundary K L k (ceBoundary K L (k + 1)
          (koszulHomotopy b (k + 1) (ceBasis b (k + 1) e))) = 0 :=
        LinearMap.congr_fun (ceBoundary_comp_ceBoundary k) _
      have hF_def : koszulDefect b (k + 1) (ceBasis b (k + 1) e) = ceBasis b (k + 1) e -
          (ceBoundary K L (k + 1) (koszulHomotopy b (k + 1) (ceBasis b (k + 1) e)) +
            koszulHomotopy b k (ceBoundary K L k (ceBasis b (k + 1) e))) := rfl
      have hsub : ceBoundary K L (k + 1) (koszulHomotopy b (k + 1) (ceBasis b (k + 1) e)) +
            ceBoundary K L (k + 1)
              (contractingHomotopy b (k + 1) (koszulDefect b (k + 1) (ceBasis b (k + 1) e))) +
            contractingHomotopy b k (ceBoundary K L k (ceBasis b (k + 1) e)) =
          ceBasis b (k + 1) e - koszulHomotopy b k (ceBoundary K L k (ceBasis b (k + 1) e)) +
            contractingHomotopy b k (ceBoundary K L k
              (ceBoundary K L (k + 1) (koszulHomotopy b (k + 1) (ceBasis b (k + 1) e)) +
                koszulHomotopy b k (ceBoundary K L k (ceBasis b (k + 1) e)))) := by
        rw [hF', hF_def, map_sub, map_add, map_sub, map_add]; abel
      rw [hsub, map_add, hbd0, zero_add, contractingHomotopy_ceBoundary_h, sub_add_cancel]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add]; rw [add_add_add_comm, hx, hy]
    | smul c x _ hx => simp only [map_smul, ← smul_add, hx]

private theorem ceBoundary_contractingHomotopy_add (b : Module.Basis I K L) (k : ℕ)
    (z : CE (k + 1)) :
    ceBoundary K L (k + 1) (contractingHomotopy b (k + 1) z) +
      contractingHomotopy b k (ceBoundary K L k z) = z := by
  let D := ((ceBasis b (k + 1)).repr z).support.sup fun e ↦ e.1.degree + (k + 1)
  refine ceBoundary_contractingHomotopy_add_of_mem b k D z ?_
  rw [mem_ceFiltration_iff]
  exact fun e he ↦ Finset.le_sup
    (f := fun e : (I →₀ ℕ) × Set.powersetCard I (k + 1) ↦ e.1.degree + (k + 1)) he

end KoszulHomotopy

/-! ### 5. Shapiro's Lemma over any field `K` -/

section Shapiro

/-- **Cocycle splitting for coinduced modules**: over any field `K` (of any characteristic, for any
Lie algebra `L`), every Chevalley–Eilenberg `(k + 1)`-cocycle with coefficients in `Coind K L W`
is a coboundary. -/
theorem exists_d_eq_of_d_eq_zero {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]
    {W : Type*} [AddCommGroup W] [Module K W] {k : ℕ}
    (ω : L [⋀^Fin (k + 1)]→ₗ[K] Coind K L W)
    (hω : TauCeti.LieModule.Cohomology.d K L (Coind K L W) (k + 1) ω = 0) :
    ∃ η : L [⋀^Fin k]→ₗ[K] Coind K L W,
      TauCeti.LieModule.Cohomology.d K L (Coind K L W) k η = ω := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  let : LinearOrder (Module.Basis.ofVectorSpaceIndex K L) := linearOrderOfSTO WellOrderingRel
  let Ω := cochainEquivTensorDual K L W (k + 1) ω
  have hΩ : Ω.comp (ceBoundary K L (k + 1)) = 0 := by
    rw [← cochainEquivTensorDual_d, hω, map_zero]
  refine ⟨(cochainEquivTensorDual K L W k).symm (Ω.comp (contractingHomotopy b k)), ?_⟩
  apply (cochainEquivTensorDual K L W (k + 1)).injective
  rw [cochainEquivTensorDual_d, LinearEquiv.apply_symm_apply]
  refine LinearMap.ext fun z ↦ ?_
  have hz := ceBoundary_contractingHomotopy_add b k z
  have h1 : Ω (ceBoundary K L (k + 1) (contractingHomotopy b (k + 1) z)) = 0 :=
    LinearMap.congr_fun hΩ (contractingHomotopy b (k + 1) z)
  have h2 := congrArg Ω hz
  rw [map_add, h1, zero_add] at h2
  exact h2

/-- **Shapiro's Lemma**: over any field `K` (of arbitrary characteristic, for any Lie algebra `L`
and any `K`-vector space `W`), positive-degree Chevalley–Eilenberg cohomology of `L` with
coefficients in the coinduced module `Coind K L W` vanishes. -/
theorem cohomology_succ_coind_subsingleton (K : Type*) [Field K] (L : Type*) [LieRing L]
    [LieAlgebra K L] (W : Type*) [AddCommGroup W] [Module K W] (k : ℕ) :
    Subsingleton (TauCeti.LieModule.Cohomology.cohomology K L (Coind K L W) (k + 1)) := by
  let C := TauCeti.LieModule.Cohomology.cochainComplex K L (Coind K L W)
  have hex : (C.sc' k (k + 1) (k + 2)).Exact := by
    rw [CategoryTheory.ShortComplex.moduleCat_exact_iff]
    intro ω hω
    have hf : (C.sc' k (k + 1) (k + 2)).f = ModuleCat.ofHom
        (TauCeti.LieModule.Cohomology.d K L (Coind K L W) k) :=
      TauCeti.LieModule.Cohomology.cochainComplex_d_succ K L (Coind K L W) k
    have hg : (C.sc' k (k + 1) (k + 2)).g = ModuleCat.ofHom
        (TauCeti.LieModule.Cohomology.d K L (Coind K L W) (k + 1)) :=
      TauCeti.LieModule.Cohomology.cochainComplex_d_succ K L (Coind K L W) (k + 1)
    rw [hg] at hω
    rw [hf]
    exact exists_d_eq_of_d_eq_zero ω hω
  have hisZero : CategoryTheory.Limits.IsZero (C.homology (k + 1)) :=
    (CategoryTheory.ShortComplex.exact_iff_isZero_homology _).mp
      ((CategoryTheory.ShortComplex.exact_iff_of_iso
        (C.isoSc' k (k + 1) (k + 2) (by simp) (by simp))).mpr hex)
  refine ⟨fun a b ↦ ?_⟩
  have hid : CategoryTheory.CategoryStruct.id (C.homology (k + 1)) = 0 := hisZero.eq_of_src _ _
  have ha : a = 0 := by simpa using congrArg (fun f : C.homology (k + 1) ⟶ _ ↦ f a) hid
  have hb : b = 0 := by simpa using congrArg (fun f : C.homology (k + 1) ⟶ _ ↦ f b) hid
  exact ha.trans hb.symm

end Shapiro

/-! ### 6. Concrete witnesses on `TauCeti.heisenberg ℚ` and `[Nontrivial R]` -/

section Witness

/-- Over any nontrivial commutative ring `R`, the coinduced action of `heisenbergX R` on
`Coind R (TauCeti.heisenberg R) R` is nontrivial. -/
theorem heisenberg_coind_bracket_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ f : Coind R (TauCeti.heisenberg R) R, ⁅TauCeti.heisenbergX R, f⁆ ≠ 0 := by
  let f : Coind R (TauCeti.heisenberg R) R :=
    ⟨(TauCeti.heisenbergBasis R).pbwBasis.coord (Finsupp.single 0 1)⟩
  refine ⟨f, fun h ↦ ?_⟩
  have h1 := congrArg (fun g : Coind R (TauCeti.heisenberg R) R ↦ g 1) h
  rw [Coind.lie_apply, mul_one, Coind.zero_apply] at h1
  have hpbw : UniversalEnvelopingAlgebra.ι R (TauCeti.heisenbergX R) =
      (TauCeti.heisenbergBasis R).pbwBasis (Finsupp.single 0 1) := by
    rw [Module.Basis.pbwBasis_single, pow_one, TauCeti.heisenbergBasis_zero]
  change -((TauCeti.heisenbergBasis R).pbwBasis.coord (Finsupp.single 0 1)
    (UniversalEnvelopingAlgebra.ι R (TauCeti.heisenbergX R))) = 0 at h1
  rw [hpbw, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h1
  exact one_ne_zero (neg_eq_zero.mp h1)

/-- On the three-dimensional rational Heisenberg Lie algebra `TauCeti.heisenberg ℚ` with
coefficients in `Coind ℚ (TauCeti.heisenberg ℚ) ℚ`, degree-`0` cohomology is nontrivial. -/
theorem heisenberg_cohomology_zero_coind_nontrivial :
    Nontrivial
      (TauCeti.LieModule.Cohomology.cohomology ℚ (TauCeti.heisenberg ℚ)
        (Coind ℚ (TauCeti.heisenberg ℚ) ℚ) 0) :=
  (Coind.cohomologyZeroEquiv ℚ (TauCeti.heisenberg ℚ) ℚ).symm.injective.nontrivial

/-- On the three-dimensional rational Heisenberg Lie algebra `TauCeti.heisenberg ℚ`, all positive
Chevalley–Eilenberg cohomology groups with coinduced coefficients vanish. -/
theorem heisenberg_cohomology_succ_coind_subsingleton (k : ℕ) :
    Subsingleton
      (TauCeti.LieModule.Cohomology.cohomology ℚ (TauCeti.heisenberg ℚ)
        (Coind ℚ (TauCeti.heisenberg ℚ) ℚ) (k + 1)) :=
  cohomology_succ_coind_subsingleton ℚ (TauCeti.heisenberg ℚ) ℚ k

end Witness

end LieModule
