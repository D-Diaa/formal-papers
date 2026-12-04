/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Fibration
public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Basic

import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.HomotopyInvariance

/-!
# Fibration Base Change and Unconditional Fibre-Homotopy Invariance

Constructs base-change functoriality and unconditional fibre-homotopy invariance for fibration DG
local systems on Moore-path replacements, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Base change on Moore-path replacement fibres**: for any commutative square
   `p'.comp h = f.comp p` of continuous maps with `f b = b'`,
   `PaperLib.MooreReplacement.Fiber.pullbackMap` acts by `(e, γ) ↦ (h e, γ.map f)` and strictly
   intertwines the Moore loop action along `TauCeti.MooreLoopSpace.map f hf`, satisfying identity,
   composition, and identity-base coherences.
2. **Base-change functoriality for fibration DG local systems**: pushing normalized cubical chains
   forward along `pullbackMap` yields
   `PaperLib.AlgebraicTopology.Homotopy.fibrationLocalSystemPullbackHom` into the pulled-back DG
   local system `(DGLocalSystem.pullback R f hf).obj ...`, satisfying identity, composition, and
   identity-base coherences.
3. **Unconditional fibre-homotopy invariance**: for arbitrary continuous maps `p : C(E, B)` and
   `q : C(E', B)` (with no fibration hypothesis), any `Φ : TauCeti.FiberHomotopyEquiv p q` induces
   `PaperLib.FiberHomotopyEquiv.mooreReplacementFiberHomotopyEquiv` on Moore-path replacement
   fibres and a quasi-isomorphism
   `PaperLib.AlgebraicTopology.Homotopy.isQuasiIso_fibrationLocalSystemMap_of_fiberHomotopyEquiv`
   in `DGLocalSystem B b R`, together with an explicit `[Nontrivial R]` separation witness over `ℝ`
   (`PaperLib.AlgebraicTopology.Homotopy.exists_fiberHomotopyEquiv_isQuasiIso_not_isIso`) showing
   that quasi-isomorphisms need not be categorical isomorphisms.

## Main definitions

* `PaperLib.MooreReplacement.Fiber.pullbackMap`: base-change map between Moore-path replacement
  fibres induced by a commutative square of continuous maps.
* `PaperLib.AlgebraicTopology.Homotopy.fibrationLocalSystemPullbackHom`: base-change morphism of
  fibration DG local systems into the pulled-back DG local system.
* `PaperLib.FiberHomotopyEquiv.mooreReplacementFiberHomotopyEquiv`: homotopy equivalence of
  Moore-path replacement fibres induced by a fibre homotopy equivalence.
* `PaperLib.AlgebraicTopology.Homotopy.fstRealFiberHomotopyEquivPUnit`: explicit fibre homotopy
  equivalence over `ℝ` between `ℝ × ℝ → ℝ` and `ℝ × Unit → ℝ`.

## Main results

* `PaperLib.MooreReplacement.Fiber.pullbackMap_act`,
  `PaperLib.MooreReplacement.Fiber.pullbackMap_id`,
  `PaperLib.MooreReplacement.Fiber.pullbackMap_comp`,
  `PaperLib.MooreReplacement.Fiber.pullbackMap_id_base`: equivariance and functoriality of
  `pullbackMap`.
* `PaperLib.AlgebraicTopology.Homotopy.restrictScalarsEquiv_fibrationLocalSystemPullbackHom`,
  `PaperLib.AlgebraicTopology.Homotopy.restrictScalarsEquiv_fibrationLocalSystemPullbackHom_lof`,
  `PaperLib.AlgebraicTopology.Homotopy.fibrationLocalSystemPullbackHom_id_base`,
  `PaperLib.AlgebraicTopology.Homotopy.fibrationLocalSystemPullbackHom_id`,
  `PaperLib.AlgebraicTopology.Homotopy.fibrationLocalSystemPullbackHom_id_eq`,
  `PaperLib.AlgebraicTopology.Homotopy.fibrationLocalSystemPullbackHom_comp`: scalar-restriction
  formulas and functorial coherences for `fibrationLocalSystemPullbackHom`.
* `PaperLib.FiberHomotopyEquiv.coe_mooreReplacementFiberHomotopyEquiv`,
  `PaperLib.FiberHomotopyEquiv.coe_mooreReplacementFiberHomotopyEquiv_symm`,
  `PaperLib.AlgebraicTopology.Homotopy.isQuasiIso_fibrationLocalSystemMap_of_fiberHomotopyEquiv`:
  unconditional quasi-isomorphism invariance under fibre homotopy equivalences.
* `PaperLib.AlgebraicTopology.Homotopy.exists_fiberHomotopyEquiv_isQuasiIso_not_isIso`: explicit
  witness over `ℝ` separating `DGRightModuleCat.IsQuasiIso` from `IsIso`.

## References

* G. W. Whitehead, *Elements of Homotopy Theory* (1978), Graduate Texts in Mathematics **61**,
  Springer-Verlag, New York, Chapter I, §7 and Chapter IV, doi:10.1007/978-1-4612-6318-0,
  ISBN 0-387-90336-4, MR516508.
* Y. Félix, S. Halperin, and J.-C. Thomas, *Rational Homotopy Theory* (2001), Graduate Texts in
  Mathematics **205**, Springer-Verlag, New York, Part I, §§3–6, doi:10.1007/978-1-4613-0105-9,
  ISBN 0-387-95068-0, MR1802847.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Sections 3.H and 4.3, ISBN 0-521-79540-0, Zbl 1044.55001.
* J.-F. Barraud, M. Damian, V. Humilière, and A. Oancea, *Morse Homology with Differential Graded
  Coefficients*, Progress in Mathematics **360**, Birkhäuser (2025), §7.1.

## Tags

Moore path replacement, fibration, DG local system, base change, fibre homotopy equivalence,
quasi-isomorphism
-/

public section

noncomputable section

namespace PaperLib

namespace MooreReplacement.Fiber

open ContinuousMap MulOpposite TauCeti TauCeti.MooreReplacement TauCeti.MooreReplacement.Fiber

/-- Base-change map on replacement fibres for `p'.comp h = f.comp p` and `f b = b'`. -/
def pullbackMap {E E' B B' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    [TopologicalSpace B] [TopologicalSpace B'] {p : C(E, B)} {p' : C(E', B')} {b : B} {b' : B'}
    (h : C(E, E')) (f : C(B, B')) (hh : p'.comp h = f.comp p) (hf : f b = b') :
    C(TauCeti.MooreReplacement.Fiber p b, TauCeti.MooreReplacement.Fiber p' b') where
  toFun x := ⟨TauCeti.MooreReplacement.mk (h x.val.point) (x.val.path.map f)
      (by rw [MoorePath.source_map, source_path, ← ContinuousMap.comp_apply, ← hh,
        ContinuousMap.comp_apply]), by rw [path_mk, MoorePath.target_map, target_path_val, hf]⟩
  continuous_toFun := (continuous_mk (h.continuous.comp (continuous_point.comp continuous_val))
    ((MoorePath.continuous_map f).comp (continuous_path.comp continuous_val)) fun x ↦ by
      dsimp only [Function.comp_apply]
      rw [MoorePath.source_map, source_path, ← ContinuousMap.comp_apply, ← hh,
        ContinuousMap.comp_apply]).subtype_mk _

section PullbackMapAPI

variable {E E' E'' B B' B'' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace E''] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  {p : C(E, B)} {p' : C(E', B')} {p'' : C(E'', B'')} {b : B} {b' : B'} {b'' : B''}

/-- Pointwise unfolding formula for `pullbackMap`. -/
theorem pullbackMap_def (h : C(E, E')) (f : C(B, B')) (hh : p'.comp h = f.comp p) (hf : f b = b')
    (x : TauCeti.MooreReplacement.Fiber p b) : pullbackMap h f hh hf x =
      ⟨TauCeti.MooreReplacement.mk (h x.val.point) (x.val.path.map f)
        (by rw [MoorePath.source_map, source_path, ← ContinuousMap.comp_apply,
          ← hh, ContinuousMap.comp_apply]),
        by rw [path_mk, MoorePath.target_map, target_path_val, hf]⟩ := by rfl

/-- The total-space point coordinate of `pullbackMap h f hh hf x` is `h x.val.point`. -/
@[simp, grind =] theorem point_pullbackMap (h : C(E, E')) (f : C(B, B')) (hh : p'.comp h = f.comp p)
    (hf : f b = b') (x : TauCeti.MooreReplacement.Fiber p b) :
    (pullbackMap h f hh hf x).val.point = h x.val.point := by
  rw [val_eq_subtypeVal]
  exact point_mk _ _ _

/-- The Moore path coordinate of `pullbackMap h f hh hf x` is `x.val.path.map f`. -/
@[simp, grind =] theorem path_pullbackMap (h : C(E, E')) (f : C(B, B')) (hh : p'.comp h = f.comp p)
    (hf : f b = b') (x : TauCeti.MooreReplacement.Fiber p b) :
    (pullbackMap h f hh hf x).val.path = x.val.path.map f := by
  rw [val_eq_subtypeVal]
  exact path_mk _ _ _

/-- `pullbackMap` intertwines the Moore loop actions along `MooreLoopSpace.map f hf`. -/
theorem pullbackMap_act (h : C(E, E')) (f : C(B, B')) (hh : p'.comp h = f.comp p)
    (hf : f b = b') (x : TauCeti.MooreReplacement.Fiber p b) (ω : MooreLoopSpace B b) :
    pullbackMap h f hh hf (x.act ω) =
      (pullbackMap h f hh hf x).act (MooreLoopSpace.map f hf ω) :=
  ext (TauCeti.MooreReplacement.ext (by simp) (by simp))

/-- Identity maps on total and base spaces induce the identity map on replacement fibres. -/
theorem pullbackMap_id (hh : p.comp (.id E) = (ContinuousMap.id B).comp p)
    (hf : ContinuousMap.id B b = b) :
    pullbackMap (.id E) (.id B) hh hf = .id (TauCeti.MooreReplacement.Fiber p b) :=
  ContinuousMap.ext fun _ ↦ ext (TauCeti.MooreReplacement.ext (by simp) (by simp))

/-- Pasting commuting squares composes the induced maps on replacement fibres. -/
theorem pullbackMap_comp (h : C(E, E')) (h' : C(E', E'')) (f : C(B, B')) (f' : C(B', B''))
    (hh : p'.comp h = f.comp p) (hh' : p''.comp h' = f'.comp p') (hf : f b = b')
    (hf' : f' b' = b'') : pullbackMap (h'.comp h) (f'.comp f)
      (by rw [← ContinuousMap.comp_assoc, hh', ContinuousMap.comp_assoc, hh,
        ContinuousMap.comp_assoc]) (by rw [ContinuousMap.comp_apply, hf, hf']) =
      (pullbackMap h' f' hh' hf').comp (pullbackMap h f hh hf) :=
  ContinuousMap.ext fun _ ↦ ext (TauCeti.MooreReplacement.ext (by simp) (by simp))

/-- Over the identity base map `ContinuousMap.id B`, `pullbackMap` reduces to `Fiber.map`. -/
@[simp] theorem pullbackMap_id_base {q : C(E', B)} (h : C(E, E'))
    (hh : q.comp h = (ContinuousMap.id B).comp p) (hf : ContinuousMap.id B b = b) :
    pullbackMap h (.id B) hh hf = map h (hh.trans p.id_comp) :=
  ContinuousMap.ext fun _ ↦ ext (TauCeti.MooreReplacement.ext (by simp) (by simp))

end PullbackMapAPI

end MooreReplacement.Fiber

namespace AlgebraicTopology.Homotopy

open CategoryTheory ContinuousMap MulOpposite unitInterval TauCeti

section BaseChange

universe u

variable {E E' E'' B B' B'' : Type u} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace E''] [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  {p : C(E, B)} {p' : C(E', B')} {p'' : C(E'', B'')} {b : B} {b' : B'} {b'' : B''}
  (R : Type*) [CommRing R]

private theorem restrictScalarsEquiv_eqToHom {R₀ A₁ A₂ : Type*} [CommRing R₀] [Ring A₁]
    [Ring A₂] [Algebra R₀ A₁] [Algebra R₀ A₂] {𝒜₁ : ℤ → Submodule R₀ A₁}
    {𝒜₂ : ℤ → Submodule R₀ A₂} [GradedAlgebra 𝒜₁] [GradedAlgebra 𝒜₂] {d₁ : A₁ →ₗ[R₀] A₁}
    {d₂ : A₂ →ₗ[R₀] A₂} {hA₁ : IsDGAlgebra 𝒜₁ d₁} {hA₂ : IsDGAlgebra 𝒜₂ d₂}
    {φ₁ φ₂ : DGAlgHom hA₁ hA₂} (hφ : φ₁ = φ₂) (M : DGRightModuleCat hA₂)
    (hObj : (DGRightModuleCat.restrictScalars φ₁).obj M =
      (DGRightModuleCat.restrictScalars φ₂).obj M) (y) :
    DGRightModuleCat.restrictScalarsEquiv φ₂ M (eqToHom hObj y) =
      DGRightModuleCat.restrictScalarsEquiv φ₁ M y := by
  subst hφ
  rw [Subsingleton.elim hObj rfl, eqToHom_refl, DGRightModuleCat.id_apply]

/-- Base-change morphism of fibration DG local systems for `p'.comp h = f.comp p`, `f b = b'`. -/
def fibrationLocalSystemPullbackHom (h : C(E, E')) (f : C(B, B')) (hh : p'.comp h = f.comp p)
    (hf : f b = b') : fibrationLocalSystem R p b ⟶
      (DGLocalSystem.pullback R f hf).obj (fibrationLocalSystem R p' b') :=
  let N := fibrationLocalSystem R p' b'
  let φ := loopChainMap R f hf
  let fb := PaperLib.MooreReplacement.Fiber.pullbackMap h f hh hf
  let _ : SetLike.GradedSMul
      (InternalGrading.ofDecomposition (cubicalChainGrading (MooreLoopSpace B b) R)).opposite.piece
      (IsDGRightModule.restrictScalarsGrading (ℳ := N.grading) φ) :=
    gradedSMul_restrictScalarsGrading φ
  ({ toLinearMap :=
       { toFun := fun x ↦ DGRightModule.RestrictScalars.mk
           (cubicalChainModuleLinearMap (G := MooreLoopSpace B b) (G' := MooreLoopSpace B' b')
             R fb x)
         map_add' := fun x y ↦ DGRightModule.RestrictScalars.ext (map_add _ x y)
         map_smul' := fun a x ↦ DGRightModule.RestrictScalars.ext <| by
           rw [RingHom.id_apply, ← op_unop a, DGRightModule.RestrictScalars.val_op_smul]
           change cubicalChainModuleLinearMap (G := MooreLoopSpace B b)
               (G' := MooreLoopSpace B' b') R fb (op a.unop • x) =
             op (φ a.unop) •
               cubicalChainModuleLinearMap (G := MooreLoopSpace B b)
                 (G' := MooreLoopSpace B' b') R fb x
           have hφ : cubicalChainSumMap R (MooreLoopSpace.map f hf).toContinuousMap =
               φ.toAlgHom.toLinearMap :=
             DirectSum.linearMap_ext R fun q ↦ LinearMap.ext fun w ↦ by
               rw [LinearMap.comp_apply, LinearMap.comp_apply, cubicalChainSumMap_lof,
                 AlgHom.toLinearMap_apply]
               exact (loopChainMap_lof R f hf q w).symm
           rw [cubicalChainModuleLinearMap_op_smul_map fb (MooreLoopSpace.map f hf).toContinuousMap
             (fun ω y ↦ PaperLib.MooreReplacement.Fiber.pullbackMap_act h f hh hf y ω) a.unop x,
             hφ]
           rfl }
     map_mem' := fun {_ x} hx ↦ by
       rw [IsDGRightModule.mem_restrictScalarsGrading_iff]
       dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
       rw [DGRightModule.RestrictScalars.linearEquiv_apply]
       exact cubicalChainModuleLinearMap_mem (G' := MooreLoopSpace B' b') fb hx
     map_d' := fun x ↦ DGRightModule.RestrictScalars.ext <| by
       dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
       exact (IsDGRightModule.val_restrictScalarsDifferential _ _).trans
         (cubicalChainModuleDifferential_linearMap fb x) } :
    fibrationLocalSystem R p b ⟶ DGRightModuleCat.of (N.isDGRightModule.restrictScalars φ)) ≫
    (DGRightModuleCat.restrictScalarsObjIso φ N).inv

/-- Under `restrictScalarsEquiv` and `cubicalChainModuleEquiv`, `fibrationLocalSystemPullbackHom`
acts by `cubicalChainSumMap R (PaperLib.MooreReplacement.Fiber.pullbackMap h f hh hf)`. -/
@[grind =] theorem restrictScalarsEquiv_fibrationLocalSystemPullbackHom (h : C(E, E'))
    (f : C(B, B')) (hh : p'.comp h = f.comp p) (hf : f b = b') (x : fibrationLocalSystem R p b) :
    cubicalChainModuleEquiv _ (MooreLoopSpace B' b') R
      (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R f hf) (fibrationLocalSystem R p' b')
        (fibrationLocalSystemPullbackHom R h f hh hf x)) =
      cubicalChainSumMap R (PaperLib.MooreReplacement.Fiber.pullbackMap h f hh hf)
        (cubicalChainModuleEquiv _ (MooreLoopSpace B b) R x) := by
  rw [fibrationLocalSystemPullbackHom, DGRightModuleCat.comp_apply,
    DGRightModuleCat.restrictScalarsObjIso_inv_apply, LinearEquiv.apply_symm_apply]
  exact cubicalChainModuleEquiv_linearMap _ x

/-- Action of `fibrationLocalSystemPullbackHom` on a degree-`n` normalized cubical chain
generator. -/
@[grind =] theorem restrictScalarsEquiv_fibrationLocalSystemPullbackHom_lof (h : C(E, E'))
    (f : C(B, B')) (hh : p'.comp h = f.comp p) (hf : f b = b') {n : ℕ}
    (c : NormalizedCubicalChain (MooreReplacement.Fiber p b) R n) :
    DGRightModuleCat.restrictScalarsEquiv (loopChainMap R f hf) (fibrationLocalSystem R p' b')
      (fibrationLocalSystemPullbackHom R h f hh hf
        (cubicalChainModuleLof _ (MooreLoopSpace B b) R n c)) =
      cubicalChainModuleLof _ (MooreLoopSpace B' b') R n
        (NormalizedCubicalChain.map R
          (PaperLib.MooreReplacement.Fiber.pullbackMap h f hh hf) n c) :=
  (cubicalChainModuleEquiv _ (MooreLoopSpace B' b') R).injective <| by
    rw [restrictScalarsEquiv_fibrationLocalSystemPullbackHom, cubicalChainModuleEquiv_lof,
      cubicalChainSumMap_lof, cubicalChainModuleEquiv_lof]

/-- Over `f = .id B`, `fibrationLocalSystemPullbackHom` recovers `fibrationLocalSystemMap`. -/
theorem fibrationLocalSystemPullbackHom_id_base {q : C(E', B)} (h : C(E, E')) (hh : q.comp h = p) :
    fibrationLocalSystemPullbackHom R (b := b) h (.id B) (hh.trans p.id_comp.symm)
      (ContinuousMap.id_apply b) ≫ (DGLocalSystem.pullbackId R).hom.app (fibrationLocalSystem R q b)
      = fibrationLocalSystemMap R h hh :=
  DGRightModuleCat.hom_ext (M := fibrationLocalSystem R p b) (N := fibrationLocalSystem R q b)
    fun x ↦ (cubicalChainModuleEquiv _ _ R).injective <| by
      rw [DGRightModuleCat.comp_apply, DGLocalSystem.pullbackId_hom_app,
        DGRightModuleCat.comp_apply, DGRightModuleCat.restrictScalarsIdApp_hom_apply,
        restrictScalarsEquiv_eqToHom (loopChainMap_id R),
        restrictScalarsEquiv_fibrationLocalSystemPullbackHom,
        PaperLib.MooreReplacement.Fiber.pullbackMap_id_base, fibrationLocalSystemMap_apply,
        cubicalChainModuleEquiv_linearMap]

/-- Identity maps induce `(DGLocalSystem.pullbackId R).inv.app _` via pullback. -/
theorem fibrationLocalSystemPullbackHom_id (p : C(E, B)) (b : B) :
    fibrationLocalSystemPullbackHom R (.id E) (.id B) (p.comp_id.trans p.id_comp.symm)
      (ContinuousMap.id_apply b) ≫ (DGLocalSystem.pullbackId R).hom.app (fibrationLocalSystem R p b)
      = 𝟙 (fibrationLocalSystem R p b) := by
  rw [fibrationLocalSystemPullbackHom_id_base R (.id E) p.comp_id, fibrationLocalSystemMap_id]

/-- On identity maps, `fibrationLocalSystemPullbackHom` equals the inverse pullback identity
coherence `(DGLocalSystem.pullbackId R).inv.app (fibrationLocalSystem R p b)`. -/
@[simp] theorem fibrationLocalSystemPullbackHom_id_eq (p : C(E, B)) (b : B) :
    fibrationLocalSystemPullbackHom R (.id E) (.id B) (p.comp_id.trans p.id_comp.symm)
      (ContinuousMap.id_apply b) =
        (DGLocalSystem.pullbackId R).inv.app (fibrationLocalSystem R p b) := by
  rw [← cancel_mono ((DGLocalSystem.pullbackId R).hom.app (fibrationLocalSystem R p b)),
    fibrationLocalSystemPullbackHom_id, Iso.inv_hom_id_app]
  rfl

/-- Compatibility of `fibrationLocalSystemPullbackHom` with square composition. -/
theorem fibrationLocalSystemPullbackHom_comp (h : C(E, E')) (h' : C(E', E'')) (f : C(B, B'))
    (f' : C(B', B'')) (hh : p'.comp h = f.comp p) (hh' : p''.comp h' = f'.comp p') (hf : f b = b')
    (hf' : f' b' = b'') : fibrationLocalSystemPullbackHom R (h'.comp h) (f'.comp f)
      (by rw [← ContinuousMap.comp_assoc, hh', ContinuousMap.comp_assoc, hh,
        ContinuousMap.comp_assoc]) (by rw [ContinuousMap.comp_apply, hf, hf']) ≫
      (DGLocalSystem.pullbackComp R f' f hf' hf).hom.app (fibrationLocalSystem R p'' b'') =
    fibrationLocalSystemPullbackHom R h f hh hf ≫
      (DGLocalSystem.pullback R f hf).map (fibrationLocalSystemPullbackHom R h' f' hh' hf') :=
  DGRightModuleCat.hom_ext (M := fibrationLocalSystem R p b)
    (N := (DGLocalSystem.pullback R f hf).obj
      ((DGLocalSystem.pullback R f' hf').obj (fibrationLocalSystem R p'' b''))) fun x ↦
    (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R f hf) _).injective <|
    (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R f' hf') _).injective <|
    (cubicalChainModuleEquiv _ (MooreLoopSpace B'' b'') R).injective <| by
      rw [DGRightModuleCat.comp_apply, DGLocalSystem.pullbackComp_hom_app,
        DGRightModuleCat.comp_apply, DGRightModuleCat.restrictScalarsCompApp_hom_apply,
        restrictScalarsEquiv_eqToHom (loopChainMap_comp R f' f hf' hf),
        restrictScalarsEquiv_fibrationLocalSystemPullbackHom,
        PaperLib.MooreReplacement.Fiber.pullbackMap_comp, cubicalChainSumMap_comp,
        LinearMap.comp_apply,
        DGRightModuleCat.comp_apply (M := fibrationLocalSystem R p b)
          (N := (DGLocalSystem.pullback R f hf).obj (fibrationLocalSystem R p' b'))
          (P := (DGLocalSystem.pullback R f hf).obj
            ((DGLocalSystem.pullback R f' hf').obj (fibrationLocalSystem R p'' b''))),
        DGRightModuleCat.restrictScalars_map_apply,
        restrictScalarsEquiv_fibrationLocalSystemPullbackHom,
        restrictScalarsEquiv_fibrationLocalSystemPullbackHom]

end BaseChange

end AlgebraicTopology.Homotopy

namespace FiberHomotopyEquiv

open ContinuousMap unitInterval TauCeti

private def mooreReplacementFiberHomotopyMap {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : C(E, B)} {f₀ f₁ : C(E, E)} (H : HomotopyWith f₀ f₁ fun f ↦ p.comp f = p) (b : B) :
    C(I × TauCeti.MooreReplacement.Fiber p b, TauCeti.MooreReplacement.Fiber p b) where
  toFun y := ⟨TauCeti.MooreReplacement.mk (H (y.1, y.2.val.point)) y.2.val.path
      (y.2.val.source_path.trans (apply_homotopyWith H y.1 y.2.val.point).symm),
    by rw [TauCeti.MooreReplacement.path_mk, TauCeti.MooreReplacement.Fiber.target_path_val]⟩
  continuous_toFun := (TauCeti.MooreReplacement.continuous_mk
    (H.continuous.comp (continuous_fst.prodMk (TauCeti.MooreReplacement.continuous_point.comp
      (TauCeti.MooreReplacement.Fiber.continuous_val.comp continuous_snd))))
    (TauCeti.MooreReplacement.continuous_path.comp
      (TauCeti.MooreReplacement.Fiber.continuous_val.comp continuous_snd)) fun y ↦
        y.2.val.source_path.trans (apply_homotopyWith H y.1 y.2.val.point).symm).subtype_mk _

private def mooreReplacementFiberHomotopy {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : C(E, B)} {f₀ f₁ : C(E, E)} (H : HomotopyWith f₀ f₁ fun f ↦ p.comp f = p)
    (h₀ : p.comp f₀ = p) (h₁ : p.comp f₁ = p) (b : B) :
    Homotopy (TauCeti.MooreReplacement.Fiber.map f₀ h₀ (b := b))
      (TauCeti.MooreReplacement.Fiber.map f₁ h₁ (b := b)) where
  toContinuousMap := mooreReplacementFiberHomotopyMap H b
  map_zero_left x := TauCeti.MooreReplacement.Fiber.ext <| by
    change (mooreReplacementFiberHomotopyMap H b (0, x)).val = _
    rw [TauCeti.MooreReplacement.Fiber.val_eq_subtypeVal]
    exact TauCeti.MooreReplacement.ext
      ((TauCeti.MooreReplacement.point_mk _ _ _).trans (by simp [H.apply_zero]))
      ((TauCeti.MooreReplacement.path_mk _ _ _).trans (by simp))
  map_one_left x := TauCeti.MooreReplacement.Fiber.ext <| by
    change (mooreReplacementFiberHomotopyMap H b (1, x)).val = _
    rw [TauCeti.MooreReplacement.Fiber.val_eq_subtypeVal]
    exact TauCeti.MooreReplacement.ext
      ((TauCeti.MooreReplacement.point_mk _ _ _).trans (by simp [H.apply_one]))
      ((TauCeti.MooreReplacement.path_mk _ _ _).trans (by simp))

/-- Any `Φ : TauCeti.FiberHomotopyEquiv p q` between arbitrary continuous maps `p : C(E, B)` and
`q : C(E', B)` induces a homotopy equivalence on Moore-path replacement fibres. -/
@[expose] def mooreReplacementFiberHomotopyEquiv {E E' B : Type*} [TopologicalSpace E]
    [TopologicalSpace E'] [TopologicalSpace B] {p : C(E, B)} {q : C(E', B)}
    (Φ : TauCeti.FiberHomotopyEquiv p q) (b : B) :
    TauCeti.MooreReplacement.Fiber p b ≃ₕ TauCeti.MooreReplacement.Fiber q b where
  toFun := TauCeti.MooreReplacement.Fiber.map Φ.toFun Φ.comp_toFun
  invFun := TauCeti.MooreReplacement.Fiber.map Φ.invFun Φ.comp_invFun
  left_inv := by
    rw [← TauCeti.MooreReplacement.Fiber.map_comp, ← TauCeti.MooreReplacement.Fiber.map_id]
    exact Φ.left_inv.map fun H ↦ mooreReplacementFiberHomotopy H _ _ b
  right_inv := by
    rw [← TauCeti.MooreReplacement.Fiber.map_comp, ← TauCeti.MooreReplacement.Fiber.map_id]
    exact Φ.right_inv.map fun H ↦ mooreReplacementFiberHomotopy H _ _ b

/-- The underlying forward map of `mooreReplacementFiberHomotopyEquiv Φ b` is
`TauCeti.MooreReplacement.Fiber.map Φ.toFun Φ.comp_toFun`. -/
@[simp] theorem coe_mooreReplacementFiberHomotopyEquiv {E E' B : Type*} [TopologicalSpace E]
    [TopologicalSpace E'] [TopologicalSpace B] {p : C(E, B)} {q : C(E', B)}
    (Φ : TauCeti.FiberHomotopyEquiv p q) (b : B) :
    ⇑(mooreReplacementFiberHomotopyEquiv Φ b) =
      TauCeti.MooreReplacement.Fiber.map Φ.toFun Φ.comp_toFun :=
  rfl

/-- The underlying inverse map of `mooreReplacementFiberHomotopyEquiv Φ b` is
`TauCeti.MooreReplacement.Fiber.map Φ.invFun Φ.comp_invFun`. -/
@[simp] theorem coe_mooreReplacementFiberHomotopyEquiv_symm {E E' B : Type*} [TopologicalSpace E]
    [TopologicalSpace E'] [TopologicalSpace B] {p : C(E, B)} {q : C(E', B)}
    (Φ : TauCeti.FiberHomotopyEquiv p q) (b : B) :
    ⇑(mooreReplacementFiberHomotopyEquiv Φ b).symm =
      TauCeti.MooreReplacement.Fiber.map Φ.invFun Φ.comp_invFun :=
  rfl

end FiberHomotopyEquiv

namespace AlgebraicTopology.Homotopy

open CategoryTheory ContinuousMap MulOpposite unitInterval TauCeti

section FiberHomotopyInvariance

universe u

/-- Unconditional fibre-homotopy invariance of `fibrationLocalSystemMap` (no fibration needed). -/
theorem isQuasiIso_fibrationLocalSystemMap_of_fiberHomotopyEquiv {E E' B : Type u}
    [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B] (R : Type u) [CommRing R]
    {p : C(E, B)} {q : C(E', B)} (Φ : TauCeti.FiberHomotopyEquiv p q) (b : B) :
    DGRightModuleCat.IsQuasiIso (fibrationLocalSystemMap R Φ.toFun Φ.comp_toFun (b := b)) :=
  isQuasiIso_of_apply_eq (G' := MooreLoopSpace B b) R
    (fibrationLocalSystemMap R Φ.toFun Φ.comp_toFun (b := b))
    (PaperLib.FiberHomotopyEquiv.mooreReplacementFiberHomotopyEquiv Φ b) fun x ↦
      fibrationLocalSystemMap_apply R _ _ x

/-- Explicit fibre homotopy equivalence over `ℝ` between `ℝ × ℝ → ℝ` and `ℝ × Unit → ℝ`. -/
@[expose] def fstRealFiberHomotopyEquivPUnit :
    FiberHomotopyEquiv (ContinuousMap.fst : C(ℝ × ℝ, ℝ)) (ContinuousMap.fst : C(ℝ × Unit, ℝ)) :=
  { toFun := ⟨fun x ↦ (x.1, ()), continuous_fst.prodMk continuous_const⟩,
    invFun := ⟨fun x ↦ (x.1, 0), continuous_fst.prodMk continuous_const⟩,
    comp_toFun := rfl, comp_invFun := rfl,
    right_inv := ⟨HomotopyWith.refl (.id (ℝ × Unit)) rfl⟩,
    left_inv := ⟨{ toFun := fun z ↦ (z.2.1, (z.1 : ℝ) * z.2.2),
                   continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
                     ((continuous_subtype_val.comp continuous_fst).mul
                       (continuous_snd.comp continuous_snd)),
                   map_zero_left := fun x ↦ Prod.ext rfl (zero_mul x.2),
                   map_one_left := fun x ↦ Prod.ext rfl (one_mul x.2),
                   prop' := fun _ ↦ rfl }⟩ }

/-- Separation witness over `ℝ`: for `[Nontrivial R]`, `fstRealFiberHomotopyEquivPUnit` induces
a `DGRightModuleCat.IsQuasiIso` that is not `IsIso`. -/
theorem exists_fiberHomotopyEquiv_isQuasiIso_not_isIso (R : Type) [CommRing R] [Nontrivial R] :
    DGRightModuleCat.IsQuasiIso (fibrationLocalSystemMap R fstRealFiberHomotopyEquivPUnit.toFun
        fstRealFiberHomotopyEquivPUnit.comp_toFun (b := (0 : ℝ))) ∧
      ¬ IsIso (fibrationLocalSystemMap R fstRealFiberHomotopyEquivPUnit.toFun
        fstRealFiberHomotopyEquivPUnit.comp_toFun (b := (0 : ℝ))) := by
  let f := fstRealFiberHomotopyEquivPUnit
  let φ := fibrationLocalSystemMap R f.toFun f.comp_toFun (b := (0 : ℝ))
  refine ⟨isQuasiIso_fibrationLocalSystemMap_of_fiberHomotopyEquiv R f 0, fun hIso ↦ ?_⟩
  let _ : IsIso φ := hIso
  -- Two distinct 0-cubes in the replacement fibre over `0 ∈ ℝ` collapse to the same chain.
  let p : C(ℝ × ℝ, ℝ) := ContinuousMap.fst
  let x₀ : MooreReplacement.Fiber p 0 := MooreLiftingFunction.fiberIncl p 0 ⟨(0, 0), rfl⟩
  let x₁ : MooreReplacement.Fiber p 0 := MooreLiftingFunction.fiberIncl p 0 ⟨(0, 1), rfl⟩
  let c₀ : fibrationLocalSystem R p 0 :=
    cubicalChainModuleLof _ _ R 0 (NormalizedCubicalChain.ofCube _ R (SingularCube.point x₀))
  let c₁ : fibrationLocalSystem R p 0 :=
    cubicalChainModuleLof _ _ R 0 (NormalizedCubicalChain.ofCube _ R (SingularCube.point x₁))
  have hmap : MooreReplacement.Fiber.map f.toFun f.comp_toFun x₀ =
      MooreReplacement.Fiber.map f.toFun f.comp_toFun x₁ :=
    MooreReplacement.Fiber.ext (MooreReplacement.ext
      (by rw [MooreReplacement.Fiber.point_map, MooreReplacement.Fiber.point_map]
          exact Prod.ext (by simp [x₀, x₁, p, f, fstRealFiberHomotopyEquivPUnit]) rfl)
      (by simp [x₀, x₁, p]))
  have hφ : φ c₀ = φ c₁ := by
    rw [fibrationLocalSystemMap_apply, fibrationLocalSystemMap_apply,
      cubicalChainModuleLinearMap_lof, cubicalChainModuleLinearMap_lof,
      NormalizedCubicalChain.map_ofCube, NormalizedCubicalChain.map_ofCube,
      show (MooreReplacement.Fiber.map f.toFun f.comp_toFun).comp (SingularCube.point x₀) =
          (MooreReplacement.Fiber.map f.toFun f.comp_toFun).comp (SingularCube.point x₁) from
        ContinuousMap.ext fun t ↦ by
          rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, SingularCube.point_apply,
            SingularCube.point_apply, hmap]]
  have hc : c₀ = c₁ := by
    have key := congrArg (inv φ) hφ
    rwa [← DGRightModuleCat.comp_apply, ← DGRightModuleCat.comp_apply, IsIso.hom_inv_id,
      DGRightModuleCat.id_apply, DGRightModuleCat.id_apply] at key
  have hcube : NormalizedCubicalChain.ofCube (MooreReplacement.Fiber p 0) R (SingularCube.point x₀)
      = NormalizedCubicalChain.ofCube (MooreReplacement.Fiber p 0) R (SingularCube.point x₁) := by
    simpa [c₀, c₁, DirectSum.lof_eq_of, DirectSum.of_eq_same] using
      congrArg (fun z ↦ cubicalChainModuleEquiv _ _ R z 0) hc
  rw [NormalizedCubicalChain.ofCube_def, NormalizedCubicalChain.ofCube_def, Submodule.Quotient.eq,
    CubicalChain.degenerate_zero, Submodule.mem_bot, sub_eq_zero] at hcube
  have hne : SingularCube.point x₀ ≠ SingularCube.point x₁ := fun hpt ↦ zero_ne_one (α := ℝ) <| by
    simpa [SingularCube.point_apply, x₀, x₁, MooreLiftingFunction.val_fiberIncl,
      MooreReplacement.point_incl] using
      congrArg (fun z : MooreReplacement.Fiber p 0 ↦ z.val.point.2)
        (DFunLike.congr_fun hpt Fin.elim0)
  have hval := Finsupp.ext_iff.1 hcube (SingularCube.point x₁)
  rw [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same] at hval
  exact one_ne_zero hval.symm

end FiberHomotopyInvariance

end AlgebraicTopology.Homotopy

end PaperLib

end
