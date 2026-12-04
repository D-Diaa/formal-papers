/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.RepresentationType.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.CategoryTheory.Preadditive.Indecomposable
public import TauCeti.RepresentationTheory.Quiver.Kronecker.PathAlgebra
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Representation
public import TauCeti.RepresentationTheory.Quiver.Representation.FiniteDimensional

import PaperLib.RepresentationTheory.RepresentationType.AuslanderRingelTachikawa
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
import TauCeti.CategoryTheory.Adjunction.Additive
import TauCeti.CategoryTheory.Functor.RingEquivEnd

/-!
# The Three-Kronecker Quiver, Generic Representation, and Ringel's Functor

This module constructs the canonical representation-theoretic witnesses on the generalized
Kronecker quiver `TauCeti.Quiver.Kronecker (Fin 3)` (`• ⇉ •` with three arrows `0, 1, 2`) over a
field `k`, proving that its finite-dimensional path algebra (`finrank = 5`) violates all four
representation-finiteness conditions `(RF1)`–`(RF4)`:

1. **The `1`-parameter family `scalarRep k lam` (`M_λ`)**: `1`-dimensional at both vertices with
   arrow actions `0 ↦ lam • 𝟙`, `1 ↦ 0`, `2 ↦ 𝟙`. Every `scalarRep k lam` is pointwise
   finite-dimensional and indecomposable (a brick with `1`-dimensional endomorphism algebra), and
   `scalarRep k lam ≅ scalarRep k mu ↔ lam = mu`. When `[Infinite k]`, transporting along
   `TauCeti.quiverRepEquivalence` refutes `(RF3)` (`not_isRepresentationFinite_threeKronecker`) and
   `(RF4)` (`not_hasFinitelyManyIndecomposables_threeKronecker`).
2. **The generic representation `genericRep k` (`G`)**: `RatFunc k` at both vertices with arrow
   actions `0 ↦ mulLeft RatFunc.X`, `1 ↦ 0`, `2 ↦ 𝟙`. Its endomorphism `k`-algebra is isomorphic
   to `RatFunc k` (`endGenericRepAlgEquiv`), making `genericRep k` indecomposable and
   infinite-dimensional, and its path-algebra module `genericMod k` is a generic module
   (`isGeneric_genericMod`), refuting `(RF2)`
   (`not_everyIndecomposableFiniteDimensional_threeKronecker`) over **every** field `k`!
3. **Ringel's functor `ringelFunctor k`**: the additive functor
   `ModuleCat (FreeAlgebra k (Fin 2)) ⥤ QuiverRep k (Kronecker (Fin 3))` sending a left
   `k⟨X, Y⟩`-module `M` to `(M, M)` with arrow actions `(X·-, Y·-, id_M)`. We prove that
   `ringelFunctor k` is full, faithful, additive, preserves and reflects short exact sequences
   (`ringelFunctor_shortExact_iff`), and induces an isomorphism of endomorphism rings so that `M`
   is superdecomposable over `FreeAlgebra k (Fin 2)` if and only if its image `ringelMod k M` over
   the `3`-Kronecker path algebra is superdecomposable (`isSuperdecomposable_ringelMod_iff`).
   Combined with Vitória's superdecomposable injective hull of `FreeAlgebra k (Fin 2)` from
   `Basic.lean`, this produces a superdecomposable module over the finite-dimensional `3`-Kronecker
   path algebra (`exists_isSuperdecomposable_threeKronecker`), refutes `(RF1)`
   (`not_isPureSemisimple_threeKronecker`) over every field `k`, and instantiates the unconditional
   Auslander–Ringel–Tachikawa `TFAE` of `(RF1)`–`(RF4)` (`rf_tfae_threeKronecker`) over every field.

## Main declarations

- `TauCeti.Quiver.Kronecker.scalarRep`, `TauCeti.Quiver.Kronecker.isFinDim_scalarRep`,
  `TauCeti.Quiver.Kronecker.indecomposable_scalarRep`,
  `TauCeti.Quiver.Kronecker.nonempty_iso_scalarRep_iff`,
  `TauCeti.Quiver.Kronecker.not_isRepresentationFinite_threeKronecker`,
  `TauCeti.Quiver.Kronecker.not_hasFinitelyManyIndecomposables_threeKronecker`
- `TauCeti.Quiver.Kronecker.genericRep`, `TauCeti.Quiver.Kronecker.not_isFinDim_genericRep`,
  `TauCeti.Quiver.Kronecker.endGenericRepAlgEquiv`,
  `TauCeti.Quiver.Kronecker.indecomposable_genericRep`,
  `TauCeti.Quiver.Kronecker.genericMod`, `TauCeti.Quiver.Kronecker.isGeneric_genericMod`,
  `TauCeti.Quiver.Kronecker.not_everyIndecomposableFiniteDimensional_threeKronecker`
- `TauCeti.Quiver.Kronecker.ringelFunctor`, `TauCeti.Quiver.Kronecker.ringelMod`,
  `TauCeti.Quiver.Kronecker.ringelFunctor_shortExact_iff`,
  `TauCeti.Quiver.Kronecker.isSuperdecomposable_ringelMod_iff`,
  `TauCeti.Quiver.Kronecker.exists_isSuperdecomposable_threeKronecker`,
  `TauCeti.Quiver.Kronecker.not_isPureSemisimple_threeKronecker`,
  `TauCeti.Quiver.Kronecker.rf_tfae_threeKronecker`
-/

public section

namespace TauCeti.Quiver.Kronecker

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat

universe u

/-- Over a ring satisfying the strong rank condition, the path algebra of the `3`-Kronecker quiver
has rank `5` (`2` trivial paths and `3` arrows). -/
theorem finrank_pathAlgebra_three (k : Type u) [Semiring k] [StrongRankCondition k] :
    Module.finrank k (pathAlgebra k (Kronecker (Fin 3))) = 5 := by
  rw [finrank_pathAlgebra k, Fintype.card_fin]

/-! ### 1. The `1`-Parameter Scalar Family `M_λ` -/

section ScalarFamily

/-- The arrow action `(lam • 𝟙, 0, 𝟙)` of the `1`-parameter family `M_λ` on the `3`-Kronecker
quiver. -/
def scalarArrowMap (k : Type u) [Field k] (lam : k) :
    Fin 3 → (ModuleCat.of k k ⟶ ModuleCat.of k k)
  | 0 => lam • 𝟙 (ModuleCat.of k k)
  | 1 => 0
  | 2 => 𝟙 (ModuleCat.of k k)

@[simp, grind =]
theorem scalarArrowMap_zero (k : Type u) [Field k] (lam : k) :
    scalarArrowMap k lam 0 = lam • 𝟙 (ModuleCat.of k k) :=
  (rfl)

@[simp, grind =]
theorem scalarArrowMap_one (k : Type u) [Field k] (lam : k) :
    scalarArrowMap k lam 1 = 0 :=
  (rfl)

@[simp, grind =]
theorem scalarArrowMap_two (k : Type u) [Field k] (lam : k) :
    scalarArrowMap k lam 2 = 𝟙 (ModuleCat.of k k) :=
  (rfl)

/-- **The `1`-parameter scalar representation `M_λ`** of the `3`-Kronecker quiver, placing the
`1`-dimensional vector space `k` at both vertices with arrow actions `(lam • 𝟙, 0, 𝟙)`. -/
@[expose]
def scalarRep (k : Type u) [Field k] (lam : k) :
    QuiverRep.{u, 0, 0, u} k (Kronecker (Fin 3)) :=
  kroneckerRep k (ModuleCat.of k k) (ModuleCat.of k k) (scalarArrowMap k lam)

theorem scalarRep_def (k : Type u) [Field k] (lam : k) :
    scalarRep k lam =
      kroneckerRep k (ModuleCat.of k k) (ModuleCat.of k k) (scalarArrowMap k lam) :=
  rfl

theorem scalarRep_map_zero {k : Type u} [Field k] (lam : k) :
    (scalarRep k lam).map (arrowPath (0 : Fin 3)) = lam • 𝟙 (ModuleCat.of k k) :=
  kroneckerRep_map_arrowPath _ _ _ 0

@[simp]
theorem scalarRep_map_zero_apply {k : Type u} [Field k] (lam x : k) :
    ((scalarRep k lam).map (arrowPath (0 : Fin 3))).hom x = lam * x := by
  rw [scalarRep_map_zero]
  exact smul_eq_mul lam x

theorem scalarRep_map_one {k : Type u} [Field k] (lam : k) :
    (scalarRep k lam).map (arrowPath (1 : Fin 3)) = 0 :=
  kroneckerRep_map_arrowPath _ _ _ 1

@[simp]
theorem scalarRep_map_one_apply {k : Type u} [Field k] (lam x : k) :
    ((scalarRep k lam).map (arrowPath (1 : Fin 3))).hom x = 0 := by
  rw [scalarRep_map_one]
  rfl

theorem scalarRep_map_two {k : Type u} [Field k] (lam : k) :
    (scalarRep k lam).map (arrowPath (2 : Fin 3)) = 𝟙 (ModuleCat.of k k) :=
  kroneckerRep_map_arrowPath _ _ _ 2

@[simp]
theorem scalarRep_map_two_apply {k : Type u} [Field k] (lam x : k) :
    ((scalarRep k lam).map (arrowPath (2 : Fin 3))).hom x = x := by
  rw [scalarRep_map_two]
  rfl

/-- Every scalar representation `M_λ` is pointwise finite-dimensional. -/
theorem isFinDim_scalarRep (k : Type u) [Field k] (lam : k) :
    IsFinDim k (Kronecker (Fin 3)) (scalarRep k lam) := by
  refine isFinDim_iff.mpr fun v ↦ ?_
  cases v <;> exact inferInstanceAs (FiniteDimensional k k)

private theorem scalarRep_hom_tgt_eq_src {k : Type u} [Field k] {lam mu : k}
    (e : scalarRep k lam ⟶ scalarRep k mu) :
    e.app (tgt : Paths (Kronecker (Fin 3))) = e.app (src : Paths (Kronecker (Fin 3))) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : k) ↦ ?_)
  have hnat : (e.app (tgt : Paths (Kronecker (Fin 3)))).hom
        (((scalarRep k lam).map (arrowPath (2 : Fin 3))).hom x) =
      ((scalarRep k mu).map (arrowPath (2 : Fin 3))).hom
        ((e.app (src : Paths (Kronecker (Fin 3)))).hom x) :=
    congrArg (fun g ↦ (ModuleCat.Hom.hom g) x) (e.naturality (arrowPath (2 : Fin 3)))
  rw [scalarRep_map_two_apply] at hnat
  exact hnat.trans (scalarRep_map_two_apply mu _)

/-- Every scalar representation `M_λ` is indecomposable (its endomorphisms embed faithfully into the
field `k` by evaluating the source component at `1`). -/
theorem indecomposable_scalarRep (k : Type u) [Field k] (lam : k) :
    Indecomposable (scalarRep k lam) := by
  let eval1 : (scalarRep k lam ⟶ scalarRep k lam) → k :=
    fun e ↦ ((e.app (src : Paths (Kronecker (Fin 3)))).hom : k →ₗ[k] k) (1 : k)
  refine indecomposable_of_injective_of_isLocalRing eval1 (fun e e' heq ↦ ?_) rfl rfl fun e ↦ ?_
  · let f : k →ₗ[k] k := (e.app (src : Paths (Kronecker (Fin 3)))).hom
    let f' : k →ₗ[k] k := (e'.app (src : Paths (Kronecker (Fin 3)))).hom
    have hsrc : e.app (src : Paths (Kronecker (Fin 3))) =
        e'.app (src : Paths (Kronecker (Fin 3))) := by
      refine ModuleCat.hom_ext (LinearMap.ext fun (x : k) ↦ ?_)
      change f x = f' x
      have hx : x = x • (1 : k) := (mul_one x).symm
      rw [hx, f.map_smul, f'.map_smul]
      exact congrArg (x • ·) heq
    exact kroneckerRep_hom_ext hsrc
      (by rw [scalarRep_hom_tgt_eq_src e, scalarRep_hom_tgt_eq_src e', hsrc])
  · let f : k →ₗ[k] k := (e.app (src : Paths (Kronecker (Fin 3)))).hom
    change f (f 1) = f 1 * f 1
    have hf : f (f 1) = f (f 1 • (1 : k)) := by rw [smul_eq_mul, mul_one]
    rw [hf, f.map_smul, smul_eq_mul]

/-- Two scalar representations `M_λ` and `M_μ` are isomorphic if and only if `λ = μ`. -/
@[simp]
theorem nonempty_iso_scalarRep_iff {k : Type u} [Field k] {lam mu : k} :
    Nonempty (scalarRep k lam ≅ scalarRep k mu) ↔ lam = mu := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨Iso.refl _⟩⟩
  let f : k →ₗ[k] k := (e.hom.app (src : Paths (Kronecker (Fin 3)))).hom
  have hnat : (e.hom.app (tgt : Paths (Kronecker (Fin 3)))).hom
        (((scalarRep k lam).map (arrowPath (0 : Fin 3))).hom (1 : k)) =
      ((scalarRep k mu).map (arrowPath (0 : Fin 3))).hom (f 1) :=
    congrArg (fun g ↦ (ModuleCat.Hom.hom g) (1 : k))
      (e.hom.naturality (arrowPath (0 : Fin 3)))
  rw [scalarRep_hom_tgt_eq_src e.hom, scalarRep_map_zero_apply, mul_one] at hnat
  have hnat' : f lam = mu * f 1 := hnat.trans (scalarRep_map_zero_apply mu (f 1))
  have hf1_ne : f 1 ≠ 0 := by
    intro h0
    let finv : k →ₗ[k] k := (e.inv.app (src : Paths (Kronecker (Fin 3)))).hom
    have hcomp : e.hom.app (src : Paths (Kronecker (Fin 3))) ≫
        e.inv.app (src : Paths (Kronecker (Fin 3))) = 𝟙 _ := by
      change (e.hom ≫ e.inv).app (src : Paths (Kronecker (Fin 3))) = _
      rw [e.hom_inv_id]
      rfl
    have hinv : finv (f 1) = (1 : k) :=
      congrArg (fun g : ModuleCat.of k k ⟶ ModuleCat.of k k ↦ g.hom (1 : k)) hcomp
    rw [h0, map_zero] at hinv
    exact zero_ne_one hinv
  have hflam : f lam = lam * f 1 := by
    have : f (lam • (1 : k)) = lam • f 1 := f.map_smul lam 1
    simpa [smul_eq_mul] using this
  exact mul_right_cancel₀ hf1_ne (hflam.symm.trans hnat')

/-- The path-algebra module associated to `scalarRep k lam` via `TauCeti.quiverRepEquivalence`. -/
noncomputable def scalarMod (k : Type u) [Field k] (lam : k) :
    ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 3))) :=
  (quiverRepEquivalence.{u, 0, 0, u} k (Kronecker (Fin 3))).functor.obj (scalarRep k lam)

/-- Over an infinite field `k`, the `3`-Kronecker path algebra is not representation-finite
(`¬ RF3`), witnessed by the `1`-parameter family `scalarMod k`. -/
theorem not_isRepresentationFinite_threeKronecker (k : Type u) [Field k] [Infinite k] :
    ¬ Algebra.IsRepresentationFinite k (pathAlgebra k (Kronecker (Fin 3))) := by
  let E := quiverRepEquivalence.{u, 0, 0, u} k (Kronecker (Fin 3))
  refine Algebra.not_isRepresentationFinite_of_infinite (M := scalarMod k)
    (fun lam ↦ module_finite_quiverRepEquivalenceFunctorObj_of_isFinDim k _ _
      (isFinDim_scalarRep k lam))
    (fun lam ↦ E.functor.indecomposable_obj_of_map_bijective (indecomposable_scalarRep k lam)
      (E.fullyFaithfulFunctor.map_bijective _ _))
    fun lam mu hne ⟨e⟩ ↦ hne (nonempty_iso_scalarRep_iff.mp ⟨E.fullyFaithfulFunctor.preimageIso e⟩)

/-- Over an infinite field `k`, the `3`-Kronecker path algebra has infinitely many isomorphism
classes of indecomposable modules (`¬ RF4`). -/
theorem not_hasFinitelyManyIndecomposables_threeKronecker (k : Type u) [Field k] [Infinite k] :
    ¬ Algebra.HasFinitelyManyIndecomposables (pathAlgebra k (Kronecker (Fin 3))) :=
  fun h ↦ not_isRepresentationFinite_threeKronecker k h.isRepresentationFinite

end ScalarFamily

/-! ### 2. The Generic Representation `G` -/

section GenericModule

/-- Multiplication by `RatFunc.X` as a `k`-linear endomorphism of `RatFunc k`. -/
noncomputable def ratFuncMulX (k : Type u) [Field k] : RatFunc k →ₗ[k] RatFunc k where
  toFun x := RatFunc.X * x
  map_add' := mul_add RatFunc.X
  map_smul' c x := by
    simp only [RingHom.id_apply, Algebra.smul_def]
    ring

@[simp, grind =]
theorem ratFuncMulX_apply {k : Type u} [Field k] (x : RatFunc k) :
    ratFuncMulX k x = RatFunc.X * x :=
  (rfl)

/-- Arrow actions `(mulLeft X, 0, 𝟙)` of the generic representation `G` on `RatFunc k`. -/
noncomputable def genericArrowMap (k : Type u) [Field k] :
    Fin 3 → (ModuleCat.of k (RatFunc k) ⟶ ModuleCat.of k (RatFunc k))
  | 0 => ModuleCat.ofHom (ratFuncMulX k)
  | 1 => 0
  | 2 => 𝟙 (ModuleCat.of k (RatFunc k))

@[simp]
theorem genericArrowMap_zero (k : Type u) [Field k] :
    genericArrowMap k 0 = ModuleCat.ofHom (ratFuncMulX k) :=
  (rfl)

@[simp]
theorem genericArrowMap_one (k : Type u) [Field k] :
    genericArrowMap k 1 = 0 :=
  (rfl)

@[simp]
theorem genericArrowMap_two (k : Type u) [Field k] :
    genericArrowMap k 2 = 𝟙 (ModuleCat.of k (RatFunc k)) :=
  (rfl)

/-- **The generic representation `G`** of the `3`-Kronecker quiver: `RatFunc k` at both vertices
with arrow actions `0 ↦ mulLeft X`, `1 ↦ 0`, `2 ↦ 𝟙`. -/
@[expose]
noncomputable def genericRep (k : Type u) [Field k] :
    QuiverRep.{u, 0, 0, u} k (Kronecker (Fin 3)) :=
  kroneckerRep k (ModuleCat.of k (RatFunc k)) (ModuleCat.of k (RatFunc k)) (genericArrowMap k)

theorem genericRep_def (k : Type u) [Field k] :
    genericRep k =
      kroneckerRep k (ModuleCat.of k (RatFunc k)) (ModuleCat.of k (RatFunc k))
        (genericArrowMap k) :=
  rfl

theorem genericRep_obj_src (k : Type u) [Field k] :
    (genericRep k).obj (src : Paths (Kronecker (Fin 3))) = ModuleCat.of k (RatFunc k) :=
  rfl

theorem genericRep_obj_tgt (k : Type u) [Field k] :
    (genericRep k).obj (tgt : Paths (Kronecker (Fin 3))) = ModuleCat.of k (RatFunc k) :=
  rfl

theorem genericRep_map_zero (k : Type u) [Field k] :
    (genericRep k).map (arrowPath (0 : Fin 3)) = ModuleCat.ofHom (ratFuncMulX k) :=
  kroneckerRep_map_arrowPath _ _ _ 0

@[simp]
theorem genericRep_map_zero_apply {k : Type u} [Field k] (x : RatFunc k) :
    ((genericRep k).map (arrowPath (0 : Fin 3))).hom x = RatFunc.X * x := by
  rw [genericRep_map_zero]
  rfl

theorem genericRep_map_one (k : Type u) [Field k] :
    (genericRep k).map (arrowPath (1 : Fin 3)) = 0 :=
  kroneckerRep_map_arrowPath _ _ _ 1

@[simp]
theorem genericRep_map_one_apply {k : Type u} [Field k] (x : RatFunc k) :
    ((genericRep k).map (arrowPath (1 : Fin 3))).hom x = 0 := by
  rw [genericRep_map_one]
  rfl

theorem genericRep_map_two (k : Type u) [Field k] :
    (genericRep k).map (arrowPath (2 : Fin 3)) = 𝟙 (ModuleCat.of k (RatFunc k)) :=
  kroneckerRep_map_arrowPath _ _ _ 2

@[simp]
theorem genericRep_map_two_apply {k : Type u} [Field k] (x : RatFunc k) :
    ((genericRep k).map (arrowPath (2 : Fin 3))).hom x = x := by
  rw [genericRep_map_two]
  rfl

/-- The generic representation `G` is not pointwise finite-dimensional. -/
theorem not_isFinDim_genericRep (k : Type u) [Field k] :
    ¬ IsFinDim k (Kronecker (Fin 3)) (genericRep k) := by
  intro hfd
  have hsrc : FiniteDimensional k ((genericRep k).obj (src : Paths (Kronecker (Fin 3)))) :=
    isFinDim_iff.mp hfd (src : Paths (Kronecker (Fin 3)))
  exact Module.not_finiteDimensional_ratFunc k hsrc

private theorem genericRep_end_tgt_eq_src {k : Type u} [Field k]
    (e : genericRep k ⟶ genericRep k) :
    e.app (tgt : Paths (Kronecker (Fin 3))) = e.app (src : Paths (Kronecker (Fin 3))) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (x : RatFunc k) ↦ ?_)
  have hnat : (e.app (tgt : Paths (Kronecker (Fin 3)))).hom
        (((genericRep k).map (arrowPath (2 : Fin 3))).hom x) =
      ((genericRep k).map (arrowPath (2 : Fin 3))).hom
        ((e.app (src : Paths (Kronecker (Fin 3)))).hom x) :=
    congrArg (fun g ↦ (ModuleCat.Hom.hom g) x) (e.naturality (arrowPath (2 : Fin 3)))
  rw [genericRep_map_two_apply] at hnat
  exact hnat.trans (genericRep_map_two_apply _)

private noncomputable def genericRepSrcEnd {k : Type u} [Field k]
    (e : genericRep k ⟶ genericRep k) : RatFunc k →ₗ[k] RatFunc k :=
  (e.app (src : Paths (Kronecker (Fin 3)))).hom

private theorem genericRep_end_apply_eq_mulLeft {k : Type u} [Field k]
    (e : genericRep k ⟶ genericRep k) (x : RatFunc k) :
    genericRepSrcEnd e x = genericRepSrcEnd e 1 * x := by
  apply Module.ratFunc_linearMap_eq_mulLeft (genericRepSrcEnd e)
  intro y
  have hnat : (e.app (tgt : Paths (Kronecker (Fin 3)))).hom
        (((genericRep k).map (arrowPath (0 : Fin 3))).hom y) =
      ((genericRep k).map (arrowPath (0 : Fin 3))).hom (genericRepSrcEnd e y) :=
    congrArg (fun g ↦ (ModuleCat.Hom.hom g) y) (e.naturality (arrowPath (0 : Fin 3)))
  rw [genericRep_end_tgt_eq_src e, genericRep_map_zero_apply] at hnat
  exact hnat.trans (genericRep_map_zero_apply (genericRepSrcEnd e y))

/-- Multiplication by `q : RatFunc k` as a morphism `genericRep k ⟶ genericRep k`. -/
noncomputable def genericRepScalarEnd {k : Type u} [Field k] (q : RatFunc k) :
    genericRep k ⟶ genericRep k :=
  kroneckerRepHom (ModuleCat.ofHom (LinearMap.mulLeft k q))
    (ModuleCat.ofHom (LinearMap.mulLeft k q)) fun i ↦ by
      fin_cases i
      · refine ModuleCat.hom_ext (LinearMap.ext fun (x : RatFunc k) ↦ ?_)
        change q * (RatFunc.X * x) = RatFunc.X * (q * x)
        ring
      · refine ModuleCat.hom_ext (LinearMap.ext fun (x : RatFunc k) ↦ ?_)
        simp
      · refine ModuleCat.hom_ext (LinearMap.ext fun (x : RatFunc k) ↦ ?_)
        rfl

@[simp]
theorem genericRepScalarEnd_app_src_apply {k : Type u} [Field k] (q x : RatFunc k) :
    ((genericRepScalarEnd q).app (src : Paths (Kronecker (Fin 3)))).hom x = q * x := by
  rw [genericRepScalarEnd, kroneckerRepHom_app_src]
  rfl

@[simp]
theorem genericRepScalarEnd_app_tgt_apply {k : Type u} [Field k] (q x : RatFunc k) :
    ((genericRepScalarEnd q).app (tgt : Paths (Kronecker (Fin 3)))).hom x = q * x := by
  rw [genericRepScalarEnd, kroneckerRepHom_app_tgt]
  rfl

/-- **The endomorphism `k`-algebra of `genericRep k` is isomorphic to `RatFunc k`.** -/
noncomputable def endGenericRepAlgEquiv (k : Type u) [Field k] :
    End (genericRep k) ≃ₐ[k] RatFunc k :=
  AlgEquiv.ofBijective
    { toFun := fun e ↦ genericRepSrcEnd e.asHom 1
      map_one' := rfl
      map_mul' := fun e₁ e₂ ↦ genericRep_end_apply_eq_mulLeft e₁.asHom _
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun c ↦ by
        change c • (1 : RatFunc k) = algebraMap k (RatFunc k) c
        exact (Algebra.algebraMap_eq_smul_one c).symm }
    ⟨fun e₁ e₂ heq ↦ End.ext (by
      have hsrc : e₁.asHom.app (src : Paths (Kronecker (Fin 3))) =
          e₂.asHom.app (src : Paths (Kronecker (Fin 3))) :=
        ModuleCat.hom_ext (LinearMap.ext fun (x : RatFunc k) ↦ by
          change genericRepSrcEnd e₁.asHom x = genericRepSrcEnd e₂.asHom x
          rw [genericRep_end_apply_eq_mulLeft e₁.asHom, genericRep_end_apply_eq_mulLeft e₂.asHom]
          exact congrArg (· * x) heq)
      exact kroneckerRep_hom_ext hsrc
        (by rw [genericRep_end_tgt_eq_src e₁.asHom, genericRep_end_tgt_eq_src e₂.asHom, hsrc])),
     fun q ↦ ⟨End.of (genericRepScalarEnd q), by
       change ((genericRepScalarEnd q).app (src : Paths (Kronecker (Fin 3)))).hom (1 : RatFunc k) =
         q
       rw [genericRepScalarEnd_app_src_apply, mul_one]⟩⟩

@[simp]
theorem endGenericRepAlgEquiv_apply {k : Type u} [Field k] (e : End (genericRep k)) :
    endGenericRepAlgEquiv k e =
      ((e.asHom.app (src : Paths (Kronecker (Fin 3)))).hom : RatFunc k →ₗ[k] RatFunc k)
        (1 : RatFunc k) :=
  (rfl)

@[simp]
theorem endGenericRepAlgEquiv_symm_apply {k : Type u} [Field k] (q : RatFunc k) :
    (endGenericRepAlgEquiv k).symm q = End.of (genericRepScalarEnd q) := by
  apply (endGenericRepAlgEquiv k).injective
  rw [AlgEquiv.apply_symm_apply, endGenericRepAlgEquiv_apply]
  change q = ((genericRepScalarEnd q).app (src : Paths (Kronecker (Fin 3)))).hom (1 : RatFunc k)
  rw [genericRepScalarEnd_app_src_apply, mul_one]

/-- The generic representation `G` is indecomposable (its endomorphism ring is the field
`RatFunc k`, hence local). -/
theorem indecomposable_genericRep (k : Type u) [Field k] :
    Indecomposable (genericRep k) :=
  indecomposable_of_injective_of_isLocalRing
    (fun f : genericRep k ⟶ genericRep k ↦ endGenericRepAlgEquiv k (End.of f))
    (fun _ _ h ↦ congrArg End.asHom ((endGenericRepAlgEquiv k).injective h))
    (map_zero (endGenericRepAlgEquiv k))
    (map_one (endGenericRepAlgEquiv k))
    (fun f ↦ by
      have hm := map_mul (endGenericRepAlgEquiv k) (End.of f) (End.of f)
      exact hm)

/-- **The generic `3`-Kronecker module `G_mod`**, obtained by transporting `genericRep k` across
`TauCeti.quiverRepEquivalence`. -/
noncomputable def genericMod (k : Type u) [Field k] :
    ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 3))) :=
  (quiverRepEquivalence.{u, 0, 0, u} k (Kronecker (Fin 3))).functor.obj (genericRep k)

/-- **The endomorphism ring of `genericMod k` is isomorphic to `RatFunc k`.** -/
noncomputable def genericModEndRingEquiv (k : Type u) [Field k] :
    Module.End (pathAlgebra k (Kronecker (Fin 3))) (genericMod k) ≃+* RatFunc k := by
  let E := quiverRepEquivalence.{u, 0, 0, u} k (Kronecker (Fin 3))
  exact (genericMod k).endRingEquiv.symm.trans
    ((E.fullyFaithfulFunctor.ringEquivEnd (genericRep k)).symm.trans
      (endGenericRepAlgEquiv k).toRingEquiv)

/-- **Existence of a generic module over the `3`-Kronecker path algebra**: over **every** field
`k`, `genericMod k` is a generic module (`Module.IsGeneric`) of endolength `2` over its
endomorphism division ring `RatFunc k`. -/
theorem isGeneric_genericMod (k : Type u) [Field k] :
    Module.IsGeneric k (pathAlgebra k (Kronecker (Fin 3))) (genericMod k) := by
  let Q := Kronecker (Fin 3)
  let A := pathAlgebra k Q
  let E := quiverRepEquivalence.{u, 0, 0, u} k Q
  have hind_cat : Indecomposable (genericMod k) :=
    E.functor.indecomposable_obj_of_map_bijective (indecomposable_genericRep k)
      (E.fullyFaithfulFunctor.map_bijective _ _)
  have hind_mod : IsIndecomposableModule A (genericMod k) :=
    (indecomposable_iff_isIndecomposableModule (genericMod k)).mp hind_cat
  have hnot_fd : ¬ FiniteDimensional k (genericMod k) := by
    intro hfd
    have hfin : IsFinDim k Q (E.inverse.obj (genericMod k)) := by
      rw [quiverRepEquivalence_inverse]
      exact isFinDim_quiverRepFunctor_obj k Q (genericMod k) hfd
    exact not_isFinDim_genericRep k (hfin.of_iso (E.unitIso.app (genericRep k)).symm)
  -- Identify `M_as = QuiverRep.asModule k Q (genericRep k)` with `RatFunc k × RatFunc k`
  -- using the vertex projections and inclusions `QuiverRep.toVertex` / `QuiverRep.ofVertex`.
  let M_as := QuiverRep.asModule k Q (genericRep k)
  let hIso : ModuleCat.of A M_as ≅ genericMod k :=
    (QuiverRep.asModuleShrinkEquiv.{u, 0, 0, u} k Q (genericRep k)).symm.toModuleIso ≪≫
      (quiverRepEquivalenceFunctorObjShrinkIso.{u, 0, 0, u} k Q (genericRep k)).symm
  let vSrcEquiv : QuiverRep.vertexSpace k Q (genericRep k) src ≃ₗ[k] RatFunc k :=
    LinearEquiv.refl k (RatFunc k)
  let vTgtEquiv : QuiverRep.vertexSpace k Q (genericRep k) tgt ≃ₗ[k] RatFunc k :=
    LinearEquiv.refl k (RatFunc k)
  let toProd : M_as ≃ₗ[k] (RatFunc k × RatFunc k) :=
    { toFun := fun z ↦
        (vSrcEquiv (QuiverRep.toVertex k Q (genericRep k) src z),
         vTgtEquiv (QuiverRep.toVertex k Q (genericRep k) tgt z))
      invFun := fun p ↦
        QuiverRep.ofVertex k Q (genericRep k) src (vSrcEquiv.symm p.1) +
        QuiverRep.ofVertex k Q (genericRep k) tgt (vTgtEquiv.symm p.2)
      left_inv := fun z ↦ by
        have hsum := QuiverRep.sum_ofVertex_toVertex k Q (genericRep k) z
        rw [Kronecker.sum_univ] at hsum
        exact hsum
      right_inv := fun ⟨p₁, p₂⟩ ↦ by
        simp only [map_add, QuiverRep.toVertex_ofVertex,
          QuiverRep.toVertex_ofVertex_of_ne k Q (genericRep k) src_ne_tgt,
          QuiverRep.toVertex_ofVertex_of_ne k Q (genericRep k) src_ne_tgt.symm,
          add_zero, zero_add]
        rfl
      map_add' := fun x y ↦ Prod.ext (by simp) (by simp)
      map_smul' := fun c x ↦ Prod.ext (by simp) (by simp) }
  -- Transport `q • ·` on `RatFunc k × RatFunc k` back to `M_as` along `toProd`.
  let coordMul (q : RatFunc k) : M_as →ₗ[k] M_as :=
    toProd.symm.toLinearMap.comp
      (((LinearMap.mulLeft k q).prodMap (LinearMap.mulLeft k q)).comp toProd.toLinearMap)
  have htoProd_coordMul : ∀ (q : RatFunc k) (z : M_as),
      toProd (coordMul q z) = (q * (toProd z).1, q * (toProd z).2) := fun q z ↦ by
    simp only [coordMul, LinearMap.comp_apply, LinearEquiv.coe_coe, toProd.apply_symm_apply]
    rfl
  -- Show `coordMul q` commutes with every basis path `PathAlgebra.ofPath p`.
  have hcomm_path : ∀ (q : RatFunc k) (p : Quiver.TotalPath Q) (z : M_as),
      coordMul q ((PathAlgebra.ofPath p : A) • z) =
        (PathAlgebra.ofPath p : A) • coordMul q z := by
    intro q x z
    apply toProd.injective
    rw [htoProd_coordMul]
    rcases totalPath_eq_or x with rfl | ⟨e, rfl⟩ | rfl
    · have hact : ∀ w : M_as,
          toProd ((PathAlgebra.ofPath ⟨tgt, tgt, _root_.Quiver.Path.nil⟩ : A) • w) =
            (0, (toProd w).2) := fun w ↦ by
        rw [QuiverRep.ofPath_smul, QuiverRep.mapₗ_nil, LinearMap.id_apply]
        refine Prod.ext ?_ ?_
        · change vSrcEquiv (QuiverRep.toVertex k Q (genericRep k) src
            (QuiverRep.ofVertex k Q (genericRep k) tgt _)) = 0
          rw [QuiverRep.toVertex_ofVertex_of_ne k Q (genericRep k) src_ne_tgt, map_zero]
        · change vTgtEquiv (QuiverRep.toVertex k Q (genericRep k) tgt
            (QuiverRep.ofVertex k Q (genericRep k) tgt _)) = _
          rw [QuiverRep.toVertex_ofVertex]
          rfl
      rw [hact z, hact (coordMul q z), htoProd_coordMul]
      exact Prod.ext (mul_zero q) rfl
    · have hact : ∀ w : M_as,
          toProd ((PathAlgebra.ofPath ⟨src, tgt, arrowPath e⟩ : A) • w) =
            (0, vTgtEquiv (QuiverRep.mapₗ k Q (genericRep k) (arrowPath e)
              (vSrcEquiv.symm (toProd w).1))) := fun w ↦ by
        rw [QuiverRep.ofPath_smul]
        refine Prod.ext ?_ ?_
        · change vSrcEquiv (QuiverRep.toVertex k Q (genericRep k) src
            (QuiverRep.ofVertex k Q (genericRep k) tgt _)) = 0
          rw [QuiverRep.toVertex_ofVertex_of_ne k Q (genericRep k) src_ne_tgt, map_zero]
        · change vTgtEquiv (QuiverRep.toVertex k Q (genericRep k) tgt
            (QuiverRep.ofVertex k Q (genericRep k) tgt _)) = _
          rw [QuiverRep.toVertex_ofVertex]
          rfl
      rw [hact z, hact (coordMul q z), htoProd_coordMul]
      refine Prod.ext (mul_zero q) ?_
      fin_cases e
      · have h0 : ∀ y : RatFunc k,
            vTgtEquiv (QuiverRep.mapₗ k Q (genericRep k) (arrowPath (0 : Fin 3))
              (vSrcEquiv.symm y)) = RatFunc.X * y := genericRep_map_zero_apply
        change q * vTgtEquiv (QuiverRep.mapₗ k Q (genericRep k) (arrowPath (0 : Fin 3))
            (vSrcEquiv.symm (toProd z).1)) =
          vTgtEquiv (QuiverRep.mapₗ k Q (genericRep k) (arrowPath (0 : Fin 3))
            (vSrcEquiv.symm (q * (toProd z).1)))
        rw [h0, h0]
        ring
      · have h1 : ∀ y : RatFunc k,
            vTgtEquiv (QuiverRep.mapₗ k Q (genericRep k) (arrowPath (1 : Fin 3))
              (vSrcEquiv.symm y)) = 0 := genericRep_map_one_apply
        change q * vTgtEquiv (QuiverRep.mapₗ k Q (genericRep k) (arrowPath (1 : Fin 3))
            (vSrcEquiv.symm (toProd z).1)) =
          vTgtEquiv (QuiverRep.mapₗ k Q (genericRep k) (arrowPath (1 : Fin 3))
            (vSrcEquiv.symm (q * (toProd z).1)))
        rw [h1, h1, mul_zero]
      · have h2 : ∀ y : RatFunc k,
            vTgtEquiv (QuiverRep.mapₗ k Q (genericRep k) (arrowPath (2 : Fin 3))
              (vSrcEquiv.symm y)) = y := genericRep_map_two_apply
        change q * vTgtEquiv (QuiverRep.mapₗ k Q (genericRep k) (arrowPath (2 : Fin 3))
            (vSrcEquiv.symm (toProd z).1)) =
          vTgtEquiv (QuiverRep.mapₗ k Q (genericRep k) (arrowPath (2 : Fin 3))
            (vSrcEquiv.symm (q * (toProd z).1)))
        rw [h2, h2]
    · have hact : ∀ w : M_as,
          toProd ((PathAlgebra.ofPath ⟨src, src, _root_.Quiver.Path.nil⟩ : A) • w) =
            ((toProd w).1, 0) := fun w ↦ by
        rw [QuiverRep.ofPath_smul, QuiverRep.mapₗ_nil, LinearMap.id_apply]
        refine Prod.ext ?_ ?_
        · change vSrcEquiv (QuiverRep.toVertex k Q (genericRep k) src
            (QuiverRep.ofVertex k Q (genericRep k) src _)) = _
          rw [QuiverRep.toVertex_ofVertex]
          rfl
        · change vTgtEquiv (QuiverRep.toVertex k Q (genericRep k) tgt
            (QuiverRep.ofVertex k Q (genericRep k) src _)) = 0
          rw [QuiverRep.toVertex_ofVertex_of_ne k Q (genericRep k) src_ne_tgt.symm, map_zero]
      rw [hact z, hact (coordMul q z), htoProd_coordMul]
      exact Prod.ext rfl (mul_zero q)
  have hcomm_alg : ∀ (q : RatFunc k) (r : A) (z : M_as),
      coordMul q (r • z) = r • coordMul q z := by
    intro q r
    induction r using PathAlgebra.induction_linear with
    | zero =>
      intro z
      rw [zero_smul, zero_smul]
      exact (coordMul q).map_zero
    | add r₁ r₂ ih₁ ih₂ =>
      intro z
      rw [add_smul, add_smul]
      exact ((coordMul q).map_add (r₁ • z) (r₂ • z)).trans (congrArg₂ (· + ·) (ih₁ z) (ih₂ z))
    | single p c =>
      intro z
      have hsc : PathAlgebra.single p c = c • PathAlgebra.ofPath p := by
        rw [PathAlgebra.ofPath_eq_single, PathAlgebra.smul_single, mul_one]
      rw [hsc, smul_assoc, smul_assoc, (coordMul q).map_smul]
      exact congrArg (c • ·) (hcomm_path q p z)
  let psi (q : RatFunc k) : Module.End A M_as :=
    { toFun := coordMul q
      map_add' := (coordMul q).map_add
      map_smul' := fun r z ↦ hcomm_alg q r z }
  -- Embed `Submodule (Module.End A M_as) M_as` order-isomorphically into
  -- `Submodule (RatFunc k) (RatFunc k × RatFunc k)`.
  let emb : Submodule (Module.End A M_as) M_as ↪o
      Submodule (RatFunc k) (RatFunc k × RatFunc k) :=
    { toFun := fun U ↦
        { carrier := toProd '' U
          add_mem' := by
            rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
            exact ⟨x + y, U.add_mem hx hy, toProd.map_add x y⟩
          zero_mem' := ⟨0, U.zero_mem, toProd.map_zero⟩
          smul_mem' := by
            rintro q _ ⟨x, hx, rfl⟩
            exact ⟨psi q x, U.smul_mem (psi q) hx, htoProd_coordMul q x⟩ }
      inj' := fun U V hUV ↦ SetLike.ext fun x ↦ by
        constructor
        · intro hx
          obtain ⟨y, hy, hyx⟩ := (SetLike.ext_iff.mp hUV (toProd x)).mp ⟨x, hx, rfl⟩
          exact (toProd.injective hyx) ▸ hy
        · intro hx
          obtain ⟨y, hy, hyx⟩ := (SetLike.ext_iff.mp hUV (toProd x)).mpr ⟨x, hx, rfl⟩
          exact (toProd.injective hyx) ▸ hy
      map_rel_iff' := by
        intro U V
        constructor
        · intro h x hx
          obtain ⟨y, hy, hyx⟩ := h ⟨x, hx, rfl⟩
          exact (toProd.injective hyx) ▸ hy
        · rintro h _ ⟨x, hx, rfl⟩
          exact ⟨x, h hx, rfl⟩ }
  have hNoethProd : WellFounded ((· > ·) :
      Submodule (RatFunc k) (RatFunc k × RatFunc k) →
        Submodule (RatFunc k) (RatFunc k × RatFunc k) → Prop) :=
    isNoetherian_iff.mp inferInstance
  have hArtProd : WellFounded ((· < ·) :
      Submodule (RatFunc k) (RatFunc k × RatFunc k) →
        Submodule (RatFunc k) (RatFunc k × RatFunc k) → Prop) :=
    (inferInstance : IsArtinian (RatFunc k) (RatFunc k × RatFunc k))
  have hGenericAs : Module.IsGeneric k A (ModuleCat.of A M_as) :=
    Module.isGeneric_iff.mpr
      ⟨hind_mod.of_linearEquiv hIso.symm.toLinearEquiv,
       fun hfd ↦ hnot_fd (Module.Finite.equiv (hIso.toLinearEquiv.restrictScalars k)),
       isNoetherian_iff.mpr (RelHomClass.wellFounded emb.dual.ltEmbedding hNoethProd),
       RelHomClass.wellFounded emb.ltEmbedding hArtProd⟩
  exact hGenericAs.of_linearEquiv hIso.toLinearEquiv

/-- Over **every** field `k`, the `3`-Kronecker path algebra violates `(RF2)`: not every
indecomposable module is finite-dimensional (witnessed by the generic module `genericMod k`). -/
theorem not_everyIndecomposableFiniteDimensional_threeKronecker (k : Type u) [Field k] :
    ¬ Algebra.EveryIndecomposableFiniteDimensional k (pathAlgebra k (Kronecker (Fin 3))) := by
  intro h2
  have hg := isGeneric_genericMod k
  exact hg.not_finiteDimensional
    (Algebra.everyIndecomposableFiniteDimensional_iff.mp h2
      (genericMod k) hg.isIndecomposableModule)

end GenericModule

/-! ### 3. Ringel's Functor on `FreeAlgebra k (Fin 2)` -/

section RingelFunctor

/-- `k`-linear action of a generator `i : Fin 2` of `FreeAlgebra k (Fin 2)` on a module
`M : ModuleCat.{u} (FreeAlgebra k (Fin 2))`. -/
def freeAlgGenEnd {k : Type u} [Field k] (M : ModuleCat.{u} (FreeAlgebra k (Fin 2)))
    (i : Fin 2) : ModuleCat.of k M ⟶ ModuleCat.of k M :=
  ModuleCat.ofHom
    { toFun := fun m ↦ FreeAlgebra.ι k i • m
      map_add' := fun x y ↦ smul_add (FreeAlgebra.ι k i) x y
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        calc
          FreeAlgebra.ι k i • (c • x)
              = (FreeAlgebra.ι k i * algebraMap k (FreeAlgebra k (Fin 2)) c) • x := by
                rw [← algebraMap_smul (FreeAlgebra k (Fin 2)) c x, mul_smul]
          _ = (algebraMap k (FreeAlgebra k (Fin 2)) c * FreeAlgebra.ι k i) • x := by
                rw [Algebra.commutes]
          _ = c • (FreeAlgebra.ι k i • x) := by
                rw [mul_smul, algebraMap_smul] }

@[simp, grind =]
theorem freeAlgGenEnd_apply {k : Type u} [Field k] (M : ModuleCat.{u} (FreeAlgebra k (Fin 2)))
    (i : Fin 2) (m : M) :
    (freeAlgGenEnd M i).hom m = FreeAlgebra.ι k i • m :=
  (rfl)

/-- Arrow actions `(X·-, Y·-, id_M)` of Ringel's `3`-Kronecker representation on a
`FreeAlgebra k (Fin 2)`-module `M`. -/
def ringelArrowMap {k : Type u} [Field k] (M : ModuleCat.{u} (FreeAlgebra k (Fin 2))) :
    Fin 3 → (ModuleCat.of k M ⟶ ModuleCat.of k M)
  | 0 => freeAlgGenEnd M 0
  | 1 => freeAlgGenEnd M 1
  | 2 => 𝟙 (ModuleCat.of k M)

@[simp]
theorem ringelArrowMap_zero {k : Type u} [Field k] (M : ModuleCat.{u} (FreeAlgebra k (Fin 2))) :
    ringelArrowMap M 0 = freeAlgGenEnd M 0 :=
  (rfl)

@[simp]
theorem ringelArrowMap_one {k : Type u} [Field k] (M : ModuleCat.{u} (FreeAlgebra k (Fin 2))) :
    ringelArrowMap M 1 = freeAlgGenEnd M 1 :=
  (rfl)

@[simp]
theorem ringelArrowMap_two {k : Type u} [Field k] (M : ModuleCat.{u} (FreeAlgebra k (Fin 2))) :
    ringelArrowMap M 2 = 𝟙 (ModuleCat.of k M) :=
  (rfl)

/-- Underlying `k`-linear morphism of `ModuleCat.of k M ⟶ ModuleCat.of k N` induced by a
`FreeAlgebra k (Fin 2)`-module morphism `f : M ⟶ N`. -/
def restrictFreeAlgHom {k : Type u} [Field k] {M N : ModuleCat.{u} (FreeAlgebra k (Fin 2))}
    (f : M ⟶ N) : ModuleCat.of k M ⟶ ModuleCat.of k N :=
  ModuleCat.ofHom (f.hom.restrictScalars k)

@[simp, grind =]
theorem restrictFreeAlgHom_apply {k : Type u} [Field k]
    {M N : ModuleCat.{u} (FreeAlgebra k (Fin 2))} (f : M ⟶ N) (m : M) :
    (restrictFreeAlgHom f).hom m = f.hom m :=
  (rfl)

/-- Naturality of `restrictFreeAlgHom` along each of the three arrows of Ringel's functor. -/
theorem ringelArrowMap_naturality {k : Type u} [Field k]
    {M N : ModuleCat.{u} (FreeAlgebra k (Fin 2))} (f : M ⟶ N) (a : Fin 3) :
    ringelArrowMap M a ≫ restrictFreeAlgHom f = restrictFreeAlgHom f ≫ ringelArrowMap N a := by
  fin_cases a
  · refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
    exact f.hom.map_smul (FreeAlgebra.ι k 0) m
  · refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
    exact f.hom.map_smul (FreeAlgebra.ι k 1) m
  · refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
    rfl

/-- **Ringel's functor** `ModuleCat (FreeAlgebra k (Fin 2)) ⥤ QuiverRep k (Kronecker (Fin 3))`,
sending a left `k⟨X, Y⟩`-module `M` to `(M, M)` with arrow actions `(X·-, Y·-, id_M)`. -/
@[expose]
def ringelFunctor (k : Type u) [Field k] :
    ModuleCat.{u} (FreeAlgebra k (Fin 2)) ⥤ QuiverRep.{u, 0, 0, u} k (Kronecker (Fin 3)) where
  obj M := kroneckerRep k (ModuleCat.of k M) (ModuleCat.of k M) (ringelArrowMap M)
  map f := kroneckerRepHom (restrictFreeAlgHom f) (restrictFreeAlgHom f)
    (ringelArrowMap_naturality f)
  map_id M := by
    refine kroneckerRep_hom_ext ?_ ?_
    · rw [kroneckerRepHom_app_src]
      exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
    · rw [kroneckerRepHom_app_tgt]
      exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
  map_comp f g := by
    refine kroneckerRep_hom_ext ?_ ?_
    · change (kroneckerRepHom _ _ _).app (src : Paths (Kronecker (Fin 3))) =
        (kroneckerRepHom _ _ _).app (src : Paths (Kronecker (Fin 3))) ≫
          (kroneckerRepHom _ _ _).app (src : Paths (Kronecker (Fin 3)))
      rw [kroneckerRepHom_app_src, kroneckerRepHom_app_src, kroneckerRepHom_app_src]
      exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
    · change (kroneckerRepHom _ _ _).app (tgt : Paths (Kronecker (Fin 3))) =
        (kroneckerRepHom _ _ _).app (tgt : Paths (Kronecker (Fin 3))) ≫
          (kroneckerRepHom _ _ _).app (tgt : Paths (Kronecker (Fin 3)))
      rw [kroneckerRepHom_app_tgt, kroneckerRepHom_app_tgt, kroneckerRepHom_app_tgt]
      exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

@[simp]
theorem ringelFunctor_obj_src {k : Type u} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin 2))) :
    ((ringelFunctor k).obj M).obj (src : Paths (Kronecker (Fin 3))) = ModuleCat.of k M :=
  rfl

@[simp]
theorem ringelFunctor_obj_tgt {k : Type u} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin 2))) :
    ((ringelFunctor k).obj M).obj (tgt : Paths (Kronecker (Fin 3))) = ModuleCat.of k M :=
  rfl

@[simp]
theorem ringelFunctor_map_app_src {k : Type u} [Field k]
    {M N : ModuleCat.{u} (FreeAlgebra k (Fin 2))} (f : M ⟶ N) :
    ((ringelFunctor k).map f).app (src : Paths (Kronecker (Fin 3))) = restrictFreeAlgHom f :=
  kroneckerRepHom_app_src _ _ _

@[simp]
theorem ringelFunctor_map_app_tgt {k : Type u} [Field k]
    {M N : ModuleCat.{u} (FreeAlgebra k (Fin 2))} (f : M ⟶ N) :
    ((ringelFunctor k).map f).app (tgt : Paths (Kronecker (Fin 3))) = restrictFreeAlgHom f :=
  kroneckerRepHom_app_tgt _ _ _

theorem ringelFunctor_obj_map_zero {k : Type u} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin 2))) :
    ((ringelFunctor k).obj M).map (arrowPath (0 : Fin 3)) = freeAlgGenEnd M 0 :=
  kroneckerRep_map_arrowPath _ _ _ 0

theorem ringelFunctor_obj_map_one {k : Type u} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin 2))) :
    ((ringelFunctor k).obj M).map (arrowPath (1 : Fin 3)) = freeAlgGenEnd M 1 :=
  kroneckerRep_map_arrowPath _ _ _ 1

theorem ringelFunctor_obj_map_two {k : Type u} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin 2))) :
    ((ringelFunctor k).obj M).map (arrowPath (2 : Fin 3)) = 𝟙 (ModuleCat.of k M) :=
  kroneckerRep_map_arrowPath _ _ _ 2

private theorem ringelFunctor_hom_tgt_eq_src {k : Type u} [Field k]
    {M N : ModuleCat.{u} (FreeAlgebra k (Fin 2))}
    (e : (ringelFunctor k).obj M ⟶ (ringelFunctor k).obj N) :
    e.app (tgt : Paths (Kronecker (Fin 3))) = e.app (src : Paths (Kronecker (Fin 3))) := by
  have hnat := kroneckerRep_hom_naturality e 2
  rw [ringelArrowMap_two, ringelArrowMap_two] at hnat
  exact ModuleCat.hom_ext (LinearMap.ext fun (m : M) ↦
    congrArg (fun η : ModuleCat.of k M ⟶ ModuleCat.of k N ↦ η.hom m) hnat)

/-- A `k`-linear map `g : M →ₗ[k] N` intertwining the actions of both generators `ι 0` and `ι 1`
is `FreeAlgebra k (Fin 2)`-linear. -/
private theorem freeAlg_map_smul_of_gen {k : Type u} [Field k]
    {M N : ModuleCat.{u} (FreeAlgebra k (Fin 2))}
    (g : (ModuleCat.of k M : Type u) →ₗ[k] (ModuleCat.of k N : Type u))
    (hgen : ∀ (i : Fin 2) (m : M), g (FreeAlgebra.ι k i • m) = FreeAlgebra.ι k i • g m)
    (r : FreeAlgebra k (Fin 2)) : ∀ m : M, g (r • m) = r • g m := by
  induction r using FreeAlgebra.induction with
  | grade0 c =>
    intro m
    have hm : (algebraMap k (FreeAlgebra k (Fin 2)) c) • m = c • m := algebraMap_smul _ c m
    have hn : (algebraMap k (FreeAlgebra k (Fin 2)) c) • g m = c • g m :=
      algebraMap_smul _ c (g m)
    rw [hm, hn]
    exact g.map_smul c m
  | grade1 i =>
    intro m
    exact hgen i m
  | mul a b iha ihb =>
    intro m
    rw [mul_smul, iha (b • m), ihb m, mul_smul]
  | add a b iha ihb =>
    intro m
    rw [add_smul, g.map_add, iha m, ihb m, add_smul]

/-- Ringel's functor is **faithful**. -/
instance ringelFunctor_faithful (k : Type u) [Field k] : (ringelFunctor k).Faithful where
  map_injective {M N} f g hfg := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
    have hsrc : ((ringelFunctor k).map f).app (src : Paths (Kronecker (Fin 3))) =
        ((ringelFunctor k).map g).app (src : Paths (Kronecker (Fin 3))) :=
      congrArg (fun η ↦ η.app (src : Paths (Kronecker (Fin 3)))) hfg
    rw [ringelFunctor_map_app_src, ringelFunctor_map_app_src] at hsrc
    exact congrArg (fun η : ModuleCat.of k M ⟶ ModuleCat.of k N ↦ η.hom m) hsrc

/-- Ringel's functor is **full**: every morphism `(M, M) ⟶ (N, N)` in `QuiverRep` has identical
source and target components (forced by arrow `2` acting as the identity) that intertwine both free
generators `X` and `Y` (forced by arrows `0` and `1`), hence comes from a `k⟨X, Y⟩`-module
homomorphism. -/
instance ringelFunctor_full (k : Type u) [Field k] : (ringelFunctor k).Full where
  map_surjective {M N} e := by
    let g : (ModuleCat.of k M : Type u) →ₗ[k] (ModuleCat.of k N : Type u) :=
      (e.app (src : Paths (Kronecker (Fin 3)))).hom
    have hgen : ∀ (i : Fin 2) (m : M), g (FreeAlgebra.ι k i • m) = FreeAlgebra.ι k i • g m := by
      intro i m
      fin_cases i
      · have hnat := congrArg (fun η : ModuleCat.of k M ⟶ ModuleCat.of k N ↦ η.hom m)
          (kroneckerRep_hom_naturality e 0)
        rw [ringelArrowMap_zero, ringelArrowMap_zero, ringelFunctor_hom_tgt_eq_src e] at hnat
        exact hnat
      · have hnat := congrArg (fun η : ModuleCat.of k M ⟶ ModuleCat.of k N ↦ η.hom m)
          (kroneckerRep_hom_naturality e 1)
        rw [ringelArrowMap_one, ringelArrowMap_one, ringelFunctor_hom_tgt_eq_src e] at hnat
        exact hnat
    let f : M ⟶ N := ModuleCat.ofHom
      { toFun := g
        map_add' := g.map_add
        map_smul' := fun r m ↦ freeAlg_map_smul_of_gen g hgen r m }
    refine ⟨f, kroneckerRep_hom_ext ?_ ?_⟩
    · rw [ringelFunctor_map_app_src]
      exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
    · rw [ringelFunctor_map_app_tgt, ringelFunctor_hom_tgt_eq_src e]
      exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- Ringel's functor is **fully faithful** (bundled `Functor.FullyFaithful`). -/
noncomputable def ringelFunctorFullyFaithful (k : Type u) [Field k] :
    (ringelFunctor k).FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful (ringelFunctor k)

/-- Ringel's functor is **additive**. -/
instance ringelFunctor_additive (k : Type u) [Field k] : (ringelFunctor k).Additive where
  map_add {M N} {f g} := by
    refine kroneckerRep_hom_ext ?_ ?_
    · change ((ringelFunctor k).map (f + g)).app (src : Paths (Kronecker (Fin 3))) =
        ((ringelFunctor k).map f).app (src : Paths (Kronecker (Fin 3))) +
          ((ringelFunctor k).map g).app (src : Paths (Kronecker (Fin 3)))
      rw [ringelFunctor_map_app_src, ringelFunctor_map_app_src, ringelFunctor_map_app_src]
      exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)
    · change ((ringelFunctor k).map (f + g)).app (tgt : Paths (Kronecker (Fin 3))) =
        ((ringelFunctor k).map f).app (tgt : Paths (Kronecker (Fin 3))) +
          ((ringelFunctor k).map g).app (tgt : Paths (Kronecker (Fin 3)))
      rw [ringelFunctor_map_app_tgt, ringelFunctor_map_app_tgt, ringelFunctor_map_app_tgt]
      exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- **Ringel's functor preserves and reflects short exact sequences**: a short complex `S` in
`ModuleCat (FreeAlgebra k (Fin 2))` is short exact if and only if `(S.map (ringelFunctor k))` is
short exact in `QuiverRep k (Kronecker (Fin 3))`. -/
theorem ringelFunctor_shortExact_iff {k : Type u} [Field k]
    (S : ShortComplex (ModuleCat.{u} (FreeAlgebra k (Fin 2)))) :
    (S.map (ringelFunctor k)).ShortExact ↔ S.ShortExact := by
  have hJR : JointlyReflectIsomorphisms
      (fun v : Paths (Kronecker (Fin 3)) ↦
        (evaluation (Paths (Kronecker (Fin 3))) (ModuleCat.{u} k)).obj v) :=
    ⟨fun f _ ↦ by
      have : ∀ v, IsIso (f.app v) := fun v ↦ inferInstanceAs
        (IsIso (((evaluation (Paths (Kronecker (Fin 3))) (ModuleCat.{u} k)).obj v).map f))
      exact NatIso.isIso_of_isIso_app f⟩
  have hVertexIff : ∀ v : Paths (Kronecker (Fin 3)),
      (((S.map (ringelFunctor k)).map
        ((evaluation (Paths (Kronecker (Fin 3))) (ModuleCat.{u} k)).obj v)).ShortExact ↔
        S.ShortExact) := by
    intro v
    let ev := (evaluation (Paths (Kronecker (Fin 3))) (ModuleCat.{u} k)).obj v
    let Sv := (S.map (ringelFunctor k)).map ev
    have hX : ∀ M : ModuleCat.{u} (FreeAlgebra k (Fin 2)),
        ev.obj ((ringelFunctor k).obj M) = ModuleCat.of k M := fun M ↦ by
      cases v <;> rfl
    have hf_app : ∀ (M N : ModuleCat.{u} (FreeAlgebra k (Fin 2))) (φ : M ⟶ N),
        ev.map ((ringelFunctor k).map φ) =
          (eqToIso (hX M)).hom ≫ restrictFreeAlgHom φ ≫ (eqToIso (hX N)).inv := fun M N φ ↦ by
      cases v
      · change ((ringelFunctor k).map φ).app (src : Paths (Kronecker (Fin 3))) =
          𝟙 _ ≫ restrictFreeAlgHom φ ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, ringelFunctor_map_app_src]
      · change ((ringelFunctor k).map φ).app (tgt : Paths (Kronecker (Fin 3))) =
          𝟙 _ ≫ restrictFreeAlgHom φ ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id, ringelFunctor_map_app_tgt]
    let Sres : ShortComplex (ModuleCat.{u} k) :=
      ShortComplex.mk (restrictFreeAlgHom S.f) (restrictFreeAlgHom S.g)
        (ModuleCat.hom_ext (LinearMap.ext fun x ↦
          congrArg (fun η : S.X₁ ⟶ S.X₃ ↦ η.hom x) S.zero))
    let eIso : Sv ≅ Sres :=
      ShortComplex.isoMk (eqToIso (hX S.X₁)) (eqToIso (hX S.X₂)) (eqToIso (hX S.X₃))
        (by
          change (eqToIso (hX S.X₁)).hom ≫ restrictFreeAlgHom S.f =
            ev.map ((ringelFunctor k).map S.f) ≫ (eqToIso (hX S.X₂)).hom
          rw [hf_app S.X₁ S.X₂ S.f, Category.assoc, Category.assoc, Iso.inv_hom_id,
            Category.comp_id])
        (by
          change (eqToIso (hX S.X₂)).hom ≫ restrictFreeAlgHom S.g =
            ev.map ((ringelFunctor k).map S.g) ≫ (eqToIso (hX S.X₃)).hom
          rw [hf_app S.X₂ S.X₃ S.g, Category.assoc, Category.assoc, Iso.inv_hom_id,
            Category.comp_id])
    rw [ShortComplex.shortExact_iff_of_iso eIso]
    refine ⟨fun hSv ↦ ?_, fun hS ↦ ?_⟩
    · have hex : Function.Exact (S.f.hom : S.X₁ → S.X₂) (S.g.hom : S.X₂ → S.X₃) :=
        (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact Sres).mp hSv.exact
      have hinj : Function.Injective (S.f.hom : S.X₁ → S.X₂) := hSv.moduleCat_injective_f
      have hsurj : Function.Surjective (S.g.hom : S.X₂ → S.X₃) := hSv.moduleCat_surjective_g
      exact
        { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr hex
          mono_f := (ModuleCat.mono_iff_injective S.f).mpr hinj
          epi_g := (ModuleCat.epi_iff_surjective S.g).mpr hsurj }
    · have hex : Function.Exact (Sres.f.hom : S.X₁ → S.X₂) (Sres.g.hom : S.X₂ → S.X₃) :=
        (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
      have hinj : Function.Injective (Sres.f.hom : S.X₁ → S.X₂) := hS.moduleCat_injective_f
      have hsurj : Function.Surjective (Sres.g.hom : S.X₂ → S.X₃) := hS.moduleCat_surjective_g
      exact
        { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact Sres).mpr hex
          mono_f := (ModuleCat.mono_iff_injective Sres.f).mpr hinj
          epi_g := (ModuleCat.epi_iff_surjective Sres.g).mpr hsurj }
  rw [hJR.shortExact_iff]
  exact ⟨fun h ↦ (hVertexIff ((Paths.of (Kronecker (Fin 3))).obj src)).mp (h _),
    fun h v ↦ (hVertexIff v).mpr h⟩

/-- The `3`-Kronecker path-algebra module associated to a `FreeAlgebra k (Fin 2)`-module `M` by
composing `ringelFunctor k` with `TauCeti.quiverRepEquivalence`. -/
noncomputable def ringelMod (k : Type u) [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin 2))) :
    ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 3))) :=
  (quiverRepEquivalence.{u, 0, 0, u} k (Kronecker (Fin 3))).functor.obj ((ringelFunctor k).obj M)

/-- Composing the fully faithful additive functor `ringelFunctor k` with `quiverRepEquivalence`
induces a ring isomorphism of endomorphism rings `Module.End (FreeAlgebra k (Fin 2)) M ≃+*
Module.End (pathAlgebra k (Kronecker (Fin 3))) (ringelMod k M)`. -/
noncomputable def ringelModEndRingEquiv (k : Type u) [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin 2))) :
    Module.End (FreeAlgebra k (Fin 2)) M ≃+*
      Module.End (pathAlgebra k (Kronecker (Fin 3))) (ringelMod k M) := by
  let E := quiverRepEquivalence.{u, 0, 0, u} k (Kronecker (Fin 3))
  let e1 : End M ≃+* End ((ringelFunctor k).obj M) :=
    (ringelFunctorFullyFaithful k).ringEquivEnd M
  let e2 : End ((ringelFunctor k).obj M) ≃+* End (ringelMod k M) :=
    E.fullyFaithfulFunctor.ringEquivEnd ((ringelFunctor k).obj M)
  exact M.endRingEquiv.symm.trans (e1.trans (e2.trans (ringelMod k M).endRingEquiv))

/-- **Ringel's functor preserves and reflects superdecomposability**: a
`FreeAlgebra k (Fin 2)`-module `M` is superdecomposable if and only if its image `ringelMod k M`
over the `3`-Kronecker path algebra is superdecomposable. -/
theorem isSuperdecomposable_ringelMod_iff {k : Type u} [Field k]
    (M : ModuleCat.{u} (FreeAlgebra k (Fin 2))) :
    Module.IsSuperdecomposable (pathAlgebra k (Kronecker (Fin 3))) (ringelMod k M) ↔
      Module.IsSuperdecomposable (FreeAlgebra k (Fin 2)) M :=
  (Module.isSuperdecomposable_iff_of_endRingEquiv (ringelModEndRingEquiv k M)).symm

/-- **Existence of a superdecomposable module over a finite-dimensional algebra**: over **every**
field `k`, the `5`-dimensional path algebra of the `3`-Kronecker quiver admits a superdecomposable
left module (constructed as the Ringel-functor image of an injective envelope of `k⟨X, Y⟩`). -/
theorem exists_isSuperdecomposable_threeKronecker (k : Type u) [Field k] :
    ∃ N : ModuleCat.{u} (pathAlgebra k (Kronecker (Fin 3))),
      Module.IsSuperdecomposable (pathAlgebra k (Kronecker (Fin 3))) N := by
  obtain ⟨M, hM⟩ := FreeAlgebra.exists_isSuperdecomposable k
  exact ⟨ringelMod k M, (isSuperdecomposable_ringelMod_iff M).mpr hM⟩

/-- Over **every** field `k`, the `3`-Kronecker path algebra is not left pure-semisimple
(`¬ RF1`). -/
theorem not_isPureSemisimple_threeKronecker (k : Type u) [Field k] :
    ¬ Algebra.IsPureSemisimple (pathAlgebra k (Kronecker (Fin 3))) := by
  intro hps
  obtain ⟨N, hN⟩ := exists_isSuperdecomposable_threeKronecker k
  exact hps.not_isSuperdecomposable N hN

/-- Over **every** field `k`, all four representation-finiteness conditions `(RF1)`–`(RF4)` are
unconditionally equivalent for the `3`-Kronecker path algebra (by the Auslander–Ringel–Tachikawa
theorem `Algebra.rf_tfae`). -/
theorem rf_tfae_threeKronecker (k : Type u) [Field k] :
    List.TFAE
      [Algebra.IsPureSemisimple (pathAlgebra k (Kronecker (Fin 3))),
       Algebra.EveryIndecomposableFiniteDimensional k (pathAlgebra k (Kronecker (Fin 3))),
       Algebra.IsRepresentationFinite k (pathAlgebra k (Kronecker (Fin 3))),
       Algebra.HasFinitelyManyIndecomposables (pathAlgebra k (Kronecker (Fin 3)))] :=
  Algebra.rf_tfae k (pathAlgebra k (Kronecker (Fin 3)))

end RingelFunctor

end TauCeti.Quiver.Kronecker
