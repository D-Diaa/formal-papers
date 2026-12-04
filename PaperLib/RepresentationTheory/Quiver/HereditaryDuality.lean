module

public import PaperLib.RepresentationTheory.HallAlgebra.EulerForm
public import PaperLib.RepresentationTheory.Quiver.StandardResolution
public import PaperLib.RepresentationTheory.Tilting.TorsionPair.TauRigid
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Basic
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Sequence
public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Translate
public import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
public import TauCeti.Algebra.Homology.Ext.Realization
public import TauCeti.RepresentationTheory.Quiver.Acyclic.PathAlgebra

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Module.AuslanderReiten.DoubleTranspose.Minimal
import TauCeti.Algebra.Module.AuslanderReiten.DoubleTranspose.Recovery
import TauCeti.Algebra.Module.AuslanderReiten.HomCokernel
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Left Hereditary Path Algebras and Auslander–Reiten Duality

Opposite quiver path algebras, left hereditariness of finite quiver path algebras and their
opposites, totalized Auslander–Reiten translations `arTransObj` (`τ`) and `arInvTransObj` (`τ⁻¹`),
and hereditary Auslander–Reiten `Ext¹` duality and `(τ⁻ᵗ, τᵗ)` adjunctions:

1. **Opposite path algebra and left hereditariness**: `OpQuiver Q`, path reversal
   `revPathToOrig`/`origPathToRev`, algebra isomorphism
   `opPathAlgebraEquiv : pathAlgebra k (OpQuiver Q) ≃ₐ[k] (pathAlgebra k Q)ᵐᵒᵖ`, and instances
   `instIsHereditaryPathAlgebra` and `instIsHereditaryPathAlgebraOp`.
2. **Minimal projective presentations over left hereditary rings**:
   `ker_eq_bot_of_isSuperfluous_of_isHereditary` proving injectivity of the presenting map in a
   minimal projective presentation.
3. **Totalized Auslander–Reiten translations**: `arTransObj` and `arInvTransObj` on
   `ModuleCat.{u} Λ`, vanishing/indecomposability characterizations, and mutual inverse recovery
   `nonempty_iso_arInvTransObj_arTransObj` / `nonempty_iso_arTransObj_arInvTransObj`.
4. **Hereditary Auslander–Reiten duality and adjunction**:
   `hereditaryARExtDualEquiv : (N ⟶ arTransObj k M) ≃ₗ[k] Module.Dual k (Ext M N 1)`,
   `hereditaryARAdjEquiv : (arInvTransObj k Y ⟶ X) ≃ₗ[k] (Y ⟶ arTransObj k X)`, and the
   iterated `(τ⁻ᵗ, τᵗ)` adjunction `hereditaryARAdjIterEquiv`.

## Main declarations

* `RepresentationTheory.Quiver.OpQuiver`, `RepresentationTheory.Quiver.opQuiverEquiv`,
  `RepresentationTheory.Quiver.opPathAlgebraEquiv`,
  `RepresentationTheory.Quiver.instIsHereditaryPathAlgebra`,
  `RepresentationTheory.Quiver.instIsHereditaryPathAlgebraOp`.
* `RepresentationTheory.Quiver.ker_eq_bot_of_isSuperfluous_of_isHereditary`.
* `RepresentationTheory.Quiver.arTransObj`, `RepresentationTheory.Quiver.arInvTransObj`,
  `RepresentationTheory.Quiver.isZero_arTransObj_iff`,
  `RepresentationTheory.Quiver.indecomposable_arTransObj_iff`,
  `RepresentationTheory.Quiver.isZero_arInvTransObj_iff`,
  `RepresentationTheory.Quiver.indecomposable_arInvTransObj_iff`,
  `RepresentationTheory.Quiver.nonempty_iso_arInvTransObj_arTransObj`,
  `RepresentationTheory.Quiver.nonempty_iso_arTransObj_arInvTransObj`.
* `RepresentationTheory.Quiver.hereditaryARExtDualEquiv`,
  `RepresentationTheory.Quiver.hereditaryARAdjEquiv`,
  `RepresentationTheory.Quiver.hereditaryARAdjIterEquiv`.

## Source correspondence

* M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge Univ. Press (1995), Ch. IV (§IV.1–IV.3) and Ch. VIII.
-/

public section

namespace RepresentationTheory.Quiver

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti PaperLib
open scoped BigOperators ZeroObject ModuleCat

universe u v w

/-! ### 1. Opposite Quivers, Path Algebras, and Hereditariness -/

section OppositePathAlgebra

/-- The opposite quiver `OpQuiver Q` with reversed arrows `(a ⟶ b) = (b.val ⟶ a.val)`. -/
@[ext] structure OpQuiver (Q : Type v) : Type v where
  /-- Constructor wrapping a vertex of `Q`. -/
  of ::
  /-- Underlying vertex in `Q`. -/
  val : Q

instance instQuiverOpQuiver (Q : Type v) [_root_.Quiver.{w} Q] :
    _root_.Quiver.{w} (OpQuiver Q) where
  Hom a b := @_root_.Quiver.Hom Q _ b.val a.val

/-- Vertex bijection `OpQuiver Q ≃ Q`. -/
@[expose] def opQuiverEquiv (Q : Type v) : OpQuiver Q ≃ Q :=
  ⟨OpQuiver.val, OpQuiver.of, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFiniteOpQuiver (Q : Type v) [Finite Q] : Finite (OpQuiver Q) :=
  Finite.of_equiv Q (opQuiverEquiv Q).symm

instance instFiniteHomOpQuiver (Q : Type v) [_root_.Quiver.{w} Q]
    [∀ a b : Q, Finite (a ⟶ b)] (a b : OpQuiver Q) : Finite (a ⟶ b) :=
  inferInstanceAs (Finite (@_root_.Quiver.Hom Q _ b.val a.val))

/-- Reversal of a directed path in `OpQuiver Q` to a directed path in `Q`. -/
@[expose] def revPathToOrig {Q : Type v} [_root_.Quiver.{w} Q] {a : OpQuiver Q} :
    ∀ {b : OpQuiver Q}, _root_.Quiver.Path a b → @_root_.Quiver.Path Q _ b.val a.val
  | _, .nil => .nil
  | _, .cons p f => (_root_.Quiver.Hom.toPath (V := Q) f).comp (revPathToOrig p)

/-- `revPathToOrig` reverses path composition. -/
theorem revPathToOrig_comp {Q : Type v} [_root_.Quiver.{w} Q] {a b c : OpQuiver Q}
    (p : _root_.Quiver.Path a b) (q : _root_.Quiver.Path b c) :
    revPathToOrig (p.comp q) = (revPathToOrig q).comp (revPathToOrig p) := by
  induction q with
  | nil => simp [revPathToOrig]
  | cons q f ih =>
    rw [_root_.Quiver.Path.comp_cons, revPathToOrig, revPathToOrig, ih,
      _root_.Quiver.Path.comp_assoc]

/-- Reversal of a directed path in `Q` to a directed path in `OpQuiver Q`. -/
@[expose] def origPathToRev {Q : Type v} [_root_.Quiver.{w} Q] {a : Q} :
    ∀ {b : Q}, _root_.Quiver.Path a b → @_root_.Quiver.Path (OpQuiver Q) _ ⟨b⟩ ⟨a⟩
  | _, .nil => .nil
  | _, .cons p f => (_root_.Quiver.Hom.toPath (V := OpQuiver Q) f).comp (origPathToRev p)

/-- `origPathToRev` reverses path composition. -/
theorem origPathToRev_comp {Q : Type v} [_root_.Quiver.{w} Q] {a b c : Q}
    (p : _root_.Quiver.Path a b) (q : _root_.Quiver.Path b c) :
    origPathToRev (p.comp q) = (origPathToRev q).comp (origPathToRev p) := by
  induction q with
  | nil => simp [origPathToRev]
  | cons q f ih =>
    rw [_root_.Quiver.Path.comp_cons, origPathToRev, origPathToRev, ih,
      _root_.Quiver.Path.comp_assoc]

/-- Reversing a path in `Q` twice recovers the original path. -/
@[simp] theorem revPathToOrig_origPathToRev {Q : Type v} [_root_.Quiver.{w} Q] {a b : Q}
    (p : _root_.Quiver.Path a b) : revPathToOrig (origPathToRev p) = p := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    rw [origPathToRev, revPathToOrig_comp, ih]; simp [revPathToOrig, _root_.Quiver.Hom.toPath]

/-- Reversing a path in `OpQuiver Q` twice recovers the original path. -/
@[simp] theorem origPathToRev_revPathToOrig {Q : Type v} [_root_.Quiver.{w} Q]
    {a b : OpQuiver Q} (p : _root_.Quiver.Path a b) : origPathToRev (revPathToOrig p) = p := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    rw [revPathToOrig, origPathToRev_comp, ih]; simp [origPathToRev, _root_.Quiver.Hom.toPath]

/-- Algebra isomorphism `pathAlgebra k (OpQuiver Q) ≃ₐ[k] (pathAlgebra k Q)ᵐᵒᵖ`. -/
noncomputable def opPathAlgebraEquiv (k : Type u) [Field k] (Q : Type v)
    [_root_.Quiver.{w} Q] [Finite Q] : pathAlgebra k (OpQuiver Q) ≃ₐ[k] (pathAlgebra k Q)ᵐᵒᵖ := by
  let _ := Fintype.ofFinite Q; let _ := Fintype.ofFinite (OpQuiver Q)
  let f : pathAlgebra k (OpQuiver Q) →ₐ[k] (pathAlgebra k Q)ᵐᵒᵖ := PathAlgebra.liftAlgHom k
    (fun x ↦ MulOpposite.op (PathAlgebra.ofPath ⟨x.2.1.val, x.1.val, revPathToOrig x.2.2⟩))
    (fun {a b c} p q ↦ by
      dsimp only; rw [← MulOpposite.op_mul, revPathToOrig_comp]
      have hm := PathAlgebra.ofPath_mul_ofPath (k := k) (Q := Q)
        ⟨a.val, c.val, revPathToOrig q⟩ ⟨b.val, a.val, revPathToOrig p⟩
      rw [TauCeti.Quiver.TotalPath.mul?_mk, Option.elim_some] at hm
      exact congrArg MulOpposite.op hm)
    (fun {x y} h ↦ by
      rcases x with ⟨xa, xb, xp⟩; rcases y with ⟨ya, yb, yp⟩; dsimp only; rw [← MulOpposite.op_mul]
      have hne : xa.val ≠ yb.val := fun heq ↦ h (by
        rcases xa with ⟨xa⟩; rcases yb with ⟨yb⟩; exact congrArg OpQuiver.of heq.symm)
      have hm := PathAlgebra.ofPath_mul_ofPath (k := k) (Q := Q)
        ⟨yb.val, ya.val, revPathToOrig yp⟩ ⟨xb.val, xa.val, revPathToOrig xp⟩
      rw [TauCeti.Quiver.TotalPath.mul?_eq_none hne, Option.elim_none] at hm
      exact (congrArg MulOpposite.op hm).trans MulOpposite.op_zero)
    (by
      have hsum : (∑ a : OpQuiver Q, MulOpposite.op (PathAlgebra.ofPath ⟨a.val, a.val,
          revPathToOrig (_root_.Quiver.Path.nil : _root_.Quiver.Path a a)⟩ : pathAlgebra k Q)) =
          ∑ b : Q, MulOpposite.op (PathAlgebra.vertexIdempotent k b) := by
        rw [← (opQuiverEquiv Q).sum_comp]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp [revPathToOrig]
        rw [PathAlgebra.ofPath_eq_single, ← PathAlgebra.vertexIdempotent_eq_single]; rfl
      rw [hsum, ← Finset.op_sum Finset.univ, ← PathAlgebra.one_def]; rfl)
  let g0 : pathAlgebra k Q →ₐ[k] (pathAlgebra k (OpQuiver Q))ᵐᵒᵖ := PathAlgebra.liftAlgHom k
    (fun x ↦ MulOpposite.op (PathAlgebra.ofPath ⟨⟨x.2.1⟩, ⟨x.1⟩, origPathToRev x.2.2⟩))
    (fun {a b c} p q ↦ by
      dsimp only; rw [← MulOpposite.op_mul, origPathToRev_comp]
      have hm := PathAlgebra.ofPath_mul_ofPath (k := k) (Q := OpQuiver Q)
        ⟨⟨a⟩, ⟨c⟩, origPathToRev q⟩ ⟨⟨b⟩, ⟨a⟩, origPathToRev p⟩
      rw [TauCeti.Quiver.TotalPath.mul?_mk, Option.elim_some] at hm
      exact congrArg MulOpposite.op hm)
    (fun {x y} h ↦ by
      rcases x with ⟨xa, xb, xp⟩; rcases y with ⟨ya, yb, yp⟩; dsimp only; rw [← MulOpposite.op_mul]
      have hne : (⟨xa⟩ : OpQuiver Q) ≠ ⟨yb⟩ := fun heq ↦ h (congrArg OpQuiver.val heq.symm)
      have hm := PathAlgebra.ofPath_mul_ofPath (k := k) (Q := OpQuiver Q)
        ⟨⟨yb⟩, ⟨ya⟩, origPathToRev yp⟩ ⟨⟨xb⟩, ⟨xa⟩, origPathToRev xp⟩
      rw [TauCeti.Quiver.TotalPath.mul?_eq_none hne, Option.elim_none] at hm
      exact (congrArg MulOpposite.op hm).trans MulOpposite.op_zero)
    (by
      have hsum : (∑ a : Q, MulOpposite.op (PathAlgebra.ofPath ⟨(⟨a⟩ : OpQuiver Q), ⟨a⟩,
          origPathToRev (_root_.Quiver.Path.nil : _root_.Quiver.Path a a)⟩ :
          pathAlgebra k (OpQuiver Q))) =
          ∑ b : OpQuiver Q, MulOpposite.op (PathAlgebra.vertexIdempotent k b) := by
        rw [← (opQuiverEquiv Q).symm.sum_comp]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp [origPathToRev]
        rw [PathAlgebra.ofPath_eq_single, ← PathAlgebra.vertexIdempotent_eq_single]; rfl
      rw [hsum, ← Finset.op_sum Finset.univ, ← PathAlgebra.one_def]; rfl)
  refine AlgEquiv.ofAlgHom f (AlgHom.opComm g0) ?_ ?_
  · apply AlgHom.unop.injective; refine PathAlgebra.algHom_ext k fun ⟨a, b, p⟩ ↦ ?_
    simp [f, g0, revPathToOrig_origPathToRev]
  · refine PathAlgebra.algHom_ext k fun ⟨a, b, p⟩ ↦ ?_
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; simp [f, g0, origPathToRev_revPathToOrig]

/-- Over any finite quiver `Q`, `pathAlgebra k Q` is left hereditary. -/
instance instIsHereditaryPathAlgebra (k : Type u) [Field k] (Q : Type v) [_root_.Quiver.{w} Q]
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] : Ring.IsHereditary (pathAlgebra k Q) :=
  (isHereditary_moduleCat_iff.{max u v w} (pathAlgebra k Q)).mp <|
    (isHereditary_iff _).mpr fun X ↦
      TauCeti.QuiverRep.hasProjectiveDimensionLT_two_moduleCat.{u, v, w, max u v w} X

/-- Over any finite quiver `Q`, `(pathAlgebra k Q)ᵐᵒᵖ` is left hereditary. -/
instance instIsHereditaryPathAlgebraOp (k : Type u) [Field k] (Q : Type v) [_root_.Quiver.{w} Q]
    [Finite Q] [∀ i j : Q, Finite (i ⟶ j)] : Ring.IsHereditary (pathAlgebra k Q)ᵐᵒᵖ := by
  have hOp : IsHereditary (ModuleCat.{max u v w} (pathAlgebra k (OpQuiver Q))) :=
    (isHereditary_moduleCat_iff.{max u v w} (pathAlgebra k (OpQuiver Q))).mpr
      (instIsHereditaryPathAlgebra k (OpQuiver Q))
  let eqv := ModuleCat.restrictScalarsEquivalenceOfRingEquiv (opPathAlgebraEquiv k Q).toRingEquiv
  refine (isHereditary_moduleCat_iff.{max u v w} (pathAlgebra k Q)ᵐᵒᵖ).mp ?_
  rw [isHereditary_iff_projective_of_mono]; intro X Y f _ _
  let : Mono (eqv.functor.map f) := eqv.functor.map_mono f
  let : Projective (eqv.functor.obj Y) := (eqv.map_projective_iff Y).mpr ‹Projective Y›
  exact (eqv.map_projective_iff X).mp
    ((isHereditary_iff_projective_of_mono _).mp hOp (eqv.functor.map f))

end OppositePathAlgebra

/-! ### 2. Minimal Projective Presentations over Left Hereditary Rings -/

section MinimalProjectivePresentation

/-- Over any left hereditary ring `Λ`, a minimal projective presentation `p : P₁ →ₗ[Λ] P₀`
(`IsSuperfluous (ker p)`) is injective (`ker p = ⊥`). -/
theorem ker_eq_bot_of_isSuperfluous_of_isHereditary {Λ : Type u} [Ring Λ] [Ring.IsHereditary Λ]
    {P₀ P₁ : Type u} [AddCommGroup P₀] [Module Λ P₀] [Module.Projective Λ P₀]
    [AddCommGroup P₁] [Module Λ P₁] {p : P₁ →ₗ[Λ] P₀}
    (hsup : IsSuperfluous (LinearMap.ker p)) : LinearMap.ker p = ⊥ := by
  have : Module.Projective Λ (LinearMap.range p) :=
    Ring.IsHereditary.projective_of_submodule' (LinearMap.range p)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p.rangeRestrict LinearMap.id
    p.surjective_rangeRestrict
  have hrs : LinearMap.range s = ⊤ := hsup.eq_top_of_sup_eq_top <| by
    rw [eq_top_iff]; intro x _
    have hx : x - s (p.rangeRestrict x) ∈ LinearMap.ker p := by
      rw [LinearMap.mem_ker, map_sub]
      have h1 := congrArg Subtype.val (LinearMap.congr_fun hs (p.rangeRestrict x))
      simpa using sub_eq_zero.mpr h1.symm
    rw [show x = (x - s (p.rangeRestrict x)) + s (p.rangeRestrict x) by abel]
    exact Submodule.add_mem_sup hx ⟨p.rangeRestrict x, rfl⟩
  rw [eq_bot_iff]; intro x hx; obtain ⟨y, rfl⟩ : x ∈ LinearMap.range s := hrs ▸ Submodule.mem_top
  have hy0 : y = 0 := Subtype.ext <| by
    have h1 := congrArg Subtype.val (LinearMap.congr_fun hs y)
    simpa [LinearMap.mem_ker.mp hx] using h1.symm
  rw [hy0, map_zero]; exact Submodule.zero_mem ⊥

end MinimalProjectivePresentation

/-! ### 3. Totalized Auslander–Reiten Translations `τ` and `τ⁻¹` -/

section TotalARTranslations

variable (k : Type u) [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- Totalized Auslander–Reiten translation `τ M` on `ModuleCat.{u} Λ` (yielding `0` when `M` is
not finitely generated). -/
noncomputable def arTransObj (M : ModuleCat.{u} Λ) : ModuleCat.{u} Λ :=
  @dite _ (Module.Finite Λ M) (Classical.propDecidable _)
    (fun h ↦ @ModuleCat.arTranslate k Λ _ _ _ _ M h) (fun _ ↦ 0)

/-- Definitional unfolding of `arTransObj`. -/
theorem arTransObj_def (M : ModuleCat.{u} Λ) :
    arTransObj k M = @dite _ (Module.Finite Λ M) (Classical.propDecidable _)
      (fun h ↦ @ModuleCat.arTranslate k Λ _ _ _ _ M h) (fun _ ↦ 0) := by rfl

/-- On finitely generated modules, `arTransObj k M` agrees with `ModuleCat.arTranslate k M`. -/
@[simp] theorem arTransObj_of_finite (M : ModuleCat.{u} Λ) [Module.Finite Λ M] :
    arTransObj k M = ModuleCat.arTranslate k M := by
  rw [arTransObj_def, dite_eq_left ‹Module.Finite Λ M›]

instance instFiniteArTransObj (M : ModuleCat.{u} Λ) : Module.Finite Λ (arTransObj k M) := by
  by_cases h : Module.Finite Λ M
  · rw [arTransObj_def, dite_eq_left h]; infer_instance
  · rw [arTransObj_def, dite_eq_right h]
    have hsub := ModuleCat.subsingleton_of_isZero (isZero_zero (ModuleCat.{u} Λ))
    exact ⟨⟨∅, by rw [eq_top_iff]; intro x _; rw [hsub.elim x 0]; exact Submodule.zero_mem _⟩⟩

instance instFiniteDimensionalArTransObj (M : ModuleCat.{u} Λ) :
    FiniteDimensional k (arTransObj k M) := Module.Finite.trans Λ (arTransObj k M)

/-- Iterates `(arTransObj k)^[t] M` are finite-dimensional when `M` is finite-dimensional. -/
theorem finiteDimensional_iterate_arTransObj (t : ℕ) (M : ModuleCat.{u} Λ)
    [FiniteDimensional k M] : FiniteDimensional k ((arTransObj k)^[t] M) := by
  induction t generalizing M with
  | zero => exact ‹FiniteDimensional k M›
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih (arTransObj k M)

/-- Totalized inverse Auslander–Reiten translation `τ⁻¹ M` on `ModuleCat.{u} Λ`. -/
noncomputable def arInvTransObj (M : ModuleCat.{u} Λ) : ModuleCat.{u} Λ :=
  ModuleCat.finDimDualLeft k (arTransObj k (ModuleCat.finDimDual k M))

/-- Definitional unfolding of `arInvTransObj`. -/
theorem arInvTransObj_def (M : ModuleCat.{u} Λ) :
    arInvTransObj k M = ModuleCat.finDimDualLeft k (arTransObj k (ModuleCat.finDimDual k M)) :=
  (rfl)

instance instFiniteDimensionalArInvTransObj (M : ModuleCat.{u} Λ) :
    FiniteDimensional k (arInvTransObj k M) := by rw [arInvTransObj_def]; infer_instance

/-- Iterates `(arInvTransObj k)^[t] M` are finite-dimensional when `M` is finite-dimensional. -/
theorem finiteDimensional_iterate_arInvTransObj (t : ℕ) (M : ModuleCat.{u} Λ)
    [FiniteDimensional k M] : FiniteDimensional k ((arInvTransObj k)^[t] M) := by
  induction t generalizing M with
  | zero => exact ‹FiniteDimensional k M›
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih (arInvTransObj k M)

/-- Isomorphic finite-dimensional modules have isomorphic `arTransObj`. -/
theorem nonempty_iso_arTransObj_of_iso {M N : ModuleCat.{u} Λ} [FiniteDimensional k M]
    [FiniteDimensional k N] (e : M ≅ N) : Nonempty (arTransObj k M ≅ arTransObj k N) := by
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  let : Module.Finite Λ N := Module.Finite.of_restrictScalars_finite k Λ N
  rw [arTransObj_of_finite k M, arTransObj_of_finite k N]
  exact ModuleCat.nonempty_iso_arTranslate_of_iso k e

/-- `arTransObj k M` is zero if and only if `M` is projective (for finite-dimensional `M`). -/
theorem isZero_arTransObj_iff (M : ModuleCat.{u} Λ) [FiniteDimensional k M] :
    IsZero (arTransObj k M) ↔ Projective M := by
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  rw [arTransObj_of_finite k M]; exact ModuleCat.isZero_arTranslate_iff k M

/-- For indecomposable finite-dimensional `M`, `arTransObj k M` is indecomposable iff `M` is not
projective. -/
theorem indecomposable_arTransObj_iff (M : ModuleCat.{u} Λ) [FiniteDimensional k M]
    (hiM : Indecomposable M) : Indecomposable (arTransObj k M) ↔ ¬ Projective M := by
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  rw [arTransObj_of_finite k M]; exact ModuleCat.indecomposable_arTranslate_iff k M hiM

private noncomputable def finDimDualIsoOfIso {M N : ModuleCat.{u} Λ} (e : M ≅ N) :
    ModuleCat.finDimDual k M ≅ ModuleCat.finDimDual k N :=
  ⟨ModuleCat.finDimDualMap k e.inv, ModuleCat.finDimDualMap k e.hom,
    by rw [← ModuleCat.finDimDualMap_comp, e.hom_inv_id, ModuleCat.finDimDualMap_id],
    by rw [← ModuleCat.finDimDualMap_comp, e.inv_hom_id, ModuleCat.finDimDualMap_id]⟩

private noncomputable def finDimDualLeftIsoOfIso {M N : ModuleCat.{u} Λᵐᵒᵖ} (e : M ≅ N) :
    ModuleCat.finDimDualLeft k M ≅ ModuleCat.finDimDualLeft k N :=
  ⟨ModuleCat.finDimDualLeftMap k e.inv, ModuleCat.finDimDualLeftMap k e.hom,
    by rw [← ModuleCat.finDimDualLeftMap_comp, e.hom_inv_id, ModuleCat.finDimDualLeftMap_id],
    by rw [← ModuleCat.finDimDualLeftMap_comp, e.inv_hom_id, ModuleCat.finDimDualLeftMap_id]⟩

/-- Isomorphic finite-dimensional modules have isomorphic `arInvTransObj`. -/
theorem nonempty_iso_arInvTransObj_of_iso {M N : ModuleCat.{u} Λ} [FiniteDimensional k M]
    [FiniteDimensional k N] (e : M ≅ N) : Nonempty (arInvTransObj k M ≅ arInvTransObj k N) :=
  let ⟨e'⟩ := nonempty_iso_arTransObj_of_iso k (finDimDualIsoOfIso k e)
  ⟨finDimDualLeftIsoOfIso k e'⟩

private lemma injective_iff_projective_finDimDual (M : ModuleCat.{u} Λ) [FiniteDimensional k M] :
    Injective M ↔ Projective (ModuleCat.finDimDual k M) := by
  let Q := ModuleCat.finDimDual k M
  let eM := ((ModuleCat.finDimDualEvalIso k M).toLinearEquiv.restrictScalars k).trans
    (ModuleCat.finDimDualLeftEquiv k Q)
  have hmod := eM.moduleInjective_iff_projective_of_dual (A := Λ) fun a x φ ↦ by
    change ModuleCat.finDimDualLeftEquiv k Q ((ModuleCat.finDimDualEval k M).hom (a • x)) φ =
      ModuleCat.finDimDualLeftEquiv k Q ((ModuleCat.finDimDualEval k M).hom x)
        (MulOpposite.op a • φ)
    rw [ModuleCat.finDimDualEval_apply, ModuleCat.finDimDualEval_apply,
      ModuleCat.finDimDualEquiv_smul, MulOpposite.unop_op]
  exact (Module.injective_iff_injective_object Λ M).symm.trans
    (hmod.trans (IsProjective.iff_projective (R := Λᵐᵒᵖ) Q))

omit [FiniteDimensional k Λ] in
private lemma isZero_finDimDualLeft_iff (Z : ModuleCat.{u} Λᵐᵒᵖ) :
    IsZero (ModuleCat.finDimDualLeft k Z) ↔ IsZero Z := by
  rw [ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton,
    (ModuleCat.finDimDualLeftEquiv k Z).toEquiv.subsingleton_congr]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ ⟨fun φ ψ ↦ LinearMap.ext fun x ↦ ?_⟩⟩
  · by_contra hne; let b := Module.Basis.ofVectorSpace k Z
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp (fun h0 ↦ sub_ne_zero.mpr hne
      (b.repr.injective (h0.trans (map_zero _).symm)))
    exact hj (congrArg (fun f : Module.Dual k Z ↦ f (x - y)) (h.elim (b.coord j) 0))
  · rw [h.elim x 0, map_zero, map_zero]

/-- `arInvTransObj k M` is zero if and only if `M` is injective (for finite-dimensional `M`). -/
theorem isZero_arInvTransObj_iff (M : ModuleCat.{u} Λ) [FiniteDimensional k M] :
    IsZero (arInvTransObj k M) ↔ Injective M := by
  rw [arInvTransObj_def, isZero_finDimDualLeft_iff k, isZero_arTransObj_iff k,
    injective_iff_projective_finDimDual k]

omit [FiniteDimensional k Λ] in
private noncomputable def homFinDimDualLeftLinearEquiv (X : ModuleCat.{u} Λ)
    (Z : ModuleCat.{u} Λᵐᵒᵖ) :
    (X ⟶ ModuleCat.finDimDualLeft k Z) ≃ₗ[k] (Z ⟶ ModuleCat.finDimDual k X) :=
  { ModuleCat.homFinDimDualLeftEquiv k X Z with
    map_add' := fun _ _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
      (ModuleCat.finDimDualEquiv k X).injective <| LinearMap.ext fun _ ↦ rfl
    map_smul' := fun c f ↦ by
      apply ModuleCat.hom_ext; ext z; apply (ModuleCat.finDimDualEquiv k X).injective; ext x
      change ModuleCat.finDimDualLeftEquiv k Z ((c • f).hom x) z =
        ModuleCat.finDimDualEquiv k X (((c • (ModuleCat.homFinDimDualLeftEquiv k X Z f)).hom) z) x
      have h1 : (c • f).hom x = (algebraMap k Λ c) • f.hom x := rfl
      have h2 : (c • (ModuleCat.homFinDimDualLeftEquiv k X Z f)).hom z =
          (algebraMap k Λᵐᵒᵖ c) • (ModuleCat.homFinDimDualLeftEquiv k X Z f).hom z := rfl
      rw [h1, h2, ModuleCat.finDimDualLeftEquiv_smul, ModuleCat.finDimDualEquiv_smul]
      change ModuleCat.finDimDualLeftEquiv k Z (f.hom x) ((algebraMap k Λᵐᵒᵖ c) • z) =
        ModuleCat.finDimDualLeftEquiv k Z (f.hom ((algebraMap k Λ c) • x)) z
      rw [f.hom.map_smul, ModuleCat.finDimDualLeftEquiv_smul]; rfl }

omit [FiniteDimensional k Λ] in
private lemma finDimDualLeftMap_zero (Z W : ModuleCat.{u} Λᵐᵒᵖ) :
    ModuleCat.finDimDualLeftMap k (0 : Z ⟶ W) = 0 := by
  apply ModuleCat.hom_ext; ext ψ; apply (ModuleCat.finDimDualLeftEquiv k Z).injective; ext z
  rw [ModuleCat.finDimDualLeftMap_apply]
  change ModuleCat.finDimDualLeftEquiv k W ψ 0 = ModuleCat.finDimDualLeftEquiv k Z 0 z; simp

omit [FiniteDimensional k Λ] in
private lemma indecomposable_finDimDual_iff (M : ModuleCat.{u} Λ) [FiniteDimensional k M] :
    Indecomposable (ModuleCat.finDimDual k M) ↔ Indecomposable M := by
  set Z := ModuleCat.finDimDual k M; let eM := ModuleCat.finDimDualEvalIso k M
  let eZ := ModuleCat.finDimDualLeftEvalIso k Z
  let eqv : (M ⟶ M) ≃ (Z ⟶ Z) :=
    { toFun := ModuleCat.finDimDualMap k
      invFun := fun v ↦ eM.hom ≫ ModuleCat.finDimDualLeftMap k v ≫ eM.inv
      left_inv := fun u ↦ by
        dsimp only
        have h : u ≫ eM.hom =
            eM.hom ≫ ModuleCat.finDimDualLeftMap k (ModuleCat.finDimDualMap k u) :=
          ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
            (ModuleCat.finDimDualLeftEquiv k Z).injective <| LinearMap.ext fun _ ↦ rfl
        rw [← Category.assoc, ← h, Category.assoc, eM.hom_inv_id, Category.comp_id]
      right_inv := fun v ↦ by
        dsimp only
        have h : v ≫ eZ.hom =
            eZ.hom ≫ ModuleCat.finDimDualMap k (ModuleCat.finDimDualLeftMap k v) :=
          ModuleCat.hom_ext <| LinearMap.ext fun _ ↦
            (ModuleCat.finDimDualEquiv k _).injective <| LinearMap.ext fun _ ↦ rfl
        have he0 : eZ.hom ≫ ModuleCat.finDimDualMap k eM.hom = 𝟙 Z := ModuleCat.hom_ext <|
          LinearMap.ext fun _ ↦ (ModuleCat.finDimDualEquiv k M).injective <|
            LinearMap.ext fun _ ↦ rfl
        have he1 : ModuleCat.finDimDualMap k eM.hom = eZ.inv := by
          rw [← Category.id_comp (ModuleCat.finDimDualMap k eM.hom), ← eZ.inv_hom_id,
            Category.assoc, he0, Category.comp_id]
        have he2 : ModuleCat.finDimDualMap k eM.inv = eZ.hom := by
          have hcomp : ModuleCat.finDimDualMap k eM.inv ≫ eZ.inv = 𝟙 _ := by
            rw [← he1, ← ModuleCat.finDimDualMap_comp, eM.hom_inv_id, ModuleCat.finDimDualMap_id]
          rw [← Category.comp_id (ModuleCat.finDimDualMap k eM.inv), ← eZ.inv_hom_id,
            ← Category.assoc, hcomp, Category.id_comp]
        rw [ModuleCat.finDimDualMap_comp, ModuleCat.finDimDualMap_comp, he1, he2, ← h,
          Category.assoc, eZ.hom_inv_id, Category.comp_id] }
  rw [TauCeti.indecomposable_iff_idempotent_eq_zero_or_id,
    TauCeti.indecomposable_iff_idempotent_eq_zero_or_id]
  have h0 : ¬ IsZero Z ↔ ¬ IsZero M := not_congr <| by
    rw [← isZero_finDimDualLeft_iff k Z]
    exact ⟨fun h ↦ h.of_iso eM, fun h ↦ h.of_iso eM.symm⟩
  have hsq : ∀ u : M ⟶ M, eqv (u ≫ u) = eqv u ≫ eqv u := fun u ↦ ModuleCat.finDimDualMap_comp k u u
  have hz0 : eqv 0 = 0 := ModuleCat.finDimDualMap_zero k M M
  have hid1 : eqv (𝟙 M) = 𝟙 Z := ModuleCat.finDimDualMap_id k M
  refine and_congr h0 ⟨fun h u hu ↦ ?_, fun h v hv ↦ ?_⟩
  · rcases h (eqv u) (by rw [← hsq, hu]) with hz | hid
    · left; exact eqv.injective (hz.trans hz0.symm)
    · right; exact eqv.injective (hid.trans hid1.symm)
  · obtain ⟨u, rfl⟩ := eqv.surjective v
    rcases h u (eqv.injective (by rw [hsq, hv])) with rfl | rfl
    · left; exact hz0
    · right; exact hid1

/-- For indecomposable finite-dimensional `M`, `arInvTransObj k M` is indecomposable iff `M` is not
injective. -/
theorem indecomposable_arInvTransObj_iff (M : ModuleCat.{u} Λ) [FiniteDimensional k M]
    (hiM : Indecomposable M) : Indecomposable (arInvTransObj k M) ↔ ¬ Injective M := by
  rw [arInvTransObj_def]; have hiD := (indecomposable_finDimDual_iff k M).mpr hiM
  let Z := arTransObj k (ModuleCat.finDimDual k M); have hiso := ModuleCat.finDimDualLeftEvalIso k Z
  have h1 : Indecomposable (ModuleCat.finDimDualLeft k Z) ↔ Indecomposable Z :=
    ⟨fun h ↦ ((indecomposable_finDimDual_iff k _).mpr h).of_iso hiso.symm,
     fun h ↦ (indecomposable_finDimDual_iff k _).mp (h.of_iso hiso)⟩
  rw [h1, indecomposable_arTransObj_iff k _ hiD, injective_iff_projective_finDimDual k]

/-- Inverse recovery `arInvTransObj k (arTransObj k M) ≅ M` for non-projective indecomposable
finite-dimensional modules `M`. -/
theorem nonempty_iso_arInvTransObj_arTransObj (M : ModuleCat.{u} Λ) [FiniteDimensional k M]
    (hiM : Indecomposable M) (hpM : ¬ Projective M) :
    Nonempty (arInvTransObj k (arTransObj k M) ≅ M) := by
  let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  let : IsArtinianRing Λᵐᵒᵖ := IsArtinianRing.of_finite k Λᵐᵒᵖ
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  obtain ⟨P, hP⟩ := FiniteProjectivePresentation.exists_isMinimal (M := M)
  obtain ⟨eT⟩ := ModuleCat.nonempty_iso_arTranslate k M P hP
  have eT' : arTransObj k M ≅ ModuleCat.of Λ (AuslanderReitenTranslate k P.p) :=
    eqToIso (arTransObj_of_finite k M) ≪≫ eT
  let N := ModuleCat.finDimDual k (arTransObj k M)
  let : Module.Finite Λᵐᵒᵖ N := Module.Finite.of_restrictScalars_finite k Λᵐᵒᵖ N
  obtain ⟨Q, hQ⟩ := FiniteProjectivePresentation.exists_isMinimal (M := N)
  let pairEquiv := ((eT'.symm.toLinearEquiv.restrictScalars k).trans
    ((ModuleCat.finDimDualEvalIso k (arTransObj k M)).toLinearEquiv.restrictScalars k)).trans
    (ModuleCat.finDimDualLeftEquiv k N)
  have hpair (a : Λ) (y : AuslanderReitenTranslate k P.p) (x : N) :
      pairEquiv (a • y) x = pairEquiv y (MulOpposite.op a • x) := by
    change ModuleCat.finDimDualLeftEquiv k N
      ((ModuleCat.finDimDualEval k (arTransObj k M)).hom (eT'.inv.hom (a • y))) x =
      ModuleCat.finDimDualLeftEquiv k N
        ((ModuleCat.finDimDualEval k (arTransObj k M)).hom (eT'.inv.hom y)) (MulOpposite.op a • x)
    rw [eT'.inv.hom.map_smul, (ModuleCat.finDimDualEval k (arTransObj k M)).hom.map_smul,
      ModuleCat.finDimDualLeftEquiv_smul]
  obtain ⟨r⟩ := P.nonempty_linearEquiv_rightTranspose_dual_translate hP Q hQ pairEquiv hpair
    ((indecomposable_iff_isIndecomposableModule M).mp hiM)
    (fun h ↦ hpM ((IsProjective.iff_projective M).mp h))
  obtain ⟨eQ⟩ := ModuleCat.nonempty_iso_arTranslate k N Q hQ
  have eQ' : arTransObj k N ≅ ModuleCat.of Λᵐᵒᵖ (AuslanderReitenTranslate k Q.p) :=
    eqToIso (arTransObj_of_finite k N) ≪≫ eQ
  let rtEquiv := Q.rightTransposeEquiv
  have hrt_smul : ∀ (c : k) (t : AuslanderReitenTranspose Q.p),
      r (rtEquiv.symm (c • t)) = c • r (rtEquiv.symm t) := fun c t ↦ by
    have h1 : rtEquiv.symm (c • t) = (algebraMap k Λ c) • rtEquiv.symm t := rtEquiv.injective <| by
      rw [rtEquiv.apply_symm_apply, rtEquiv.map_smulₛₗ, rtEquiv.apply_symm_apply]
      exact (algebraMap_smul Λᵐᵒᵖᵐᵒᵖ c t).symm
    rw [h1, r.map_smul]; exact algebraMap_smul Λ c _
  let eΛ : ModuleCat.finDimDual k M ≃ₗ[Λᵐᵒᵖ] AuslanderReitenTranslate k Q.p :=
    { toFun := fun φ ↦
        { toFun := fun t ↦ ModuleCat.finDimDualEquiv k M φ (r (rtEquiv.symm t))
          map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add]
          map_smul' := fun c t ↦ by
            change ModuleCat.finDimDualEquiv k M φ (r (rtEquiv.symm (c • t))) = _
            rw [hrt_smul, map_smul]; rfl }
      invFun := fun ψ ↦ (ModuleCat.finDimDualEquiv k M).symm
        { toFun := fun m ↦ ψ (rtEquiv (r.symm m))
          map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add]
          map_smul' := fun c m ↦ by
            change ψ (rtEquiv (r.symm (c • m))) = _
            rw [← algebraMap_smul Λ c m, r.symm.map_smul, rtEquiv.map_smulₛₗ,
              show (RingHomClass.toRingHom (RingEquiv.opOp Λ)) (algebraMap k Λ c) •
                rtEquiv (r.symm m) = c • rtEquiv (r.symm m) from algebraMap_smul Λᵐᵒᵖᵐᵒᵖ c _,
              map_smul]; rfl }
      left_inv := fun φ ↦ (ModuleCat.finDimDualEquiv k M).injective <| LinearMap.ext fun m ↦ by
        change ModuleCat.finDimDualEquiv k M φ (r (rtEquiv.symm (rtEquiv (r.symm m)))) =
          ModuleCat.finDimDualEquiv k M φ m
        rw [rtEquiv.symm_apply_apply, r.apply_symm_apply]
      right_inv := fun ψ ↦ LinearMap.ext fun t ↦ by
        change ψ (rtEquiv (r.symm (r (rtEquiv.symm t)))) = ψ t
        rw [r.symm_apply_apply, rtEquiv.apply_symm_apply]
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun a φ ↦ LinearMap.ext fun t ↦ by
        rw [AuslanderReitenTranslate.smul_apply]
        change ModuleCat.finDimDualEquiv k M (a • φ) (r (rtEquiv.symm t)) =
          ModuleCat.finDimDualEquiv k M φ (r (rtEquiv.symm (MulOpposite.op a • t)))
        rw [ModuleCat.finDimDualEquiv_smul]; congr 1; rw [← r.map_smul]; congr 1
        apply rtEquiv.injective
        rw [rtEquiv.apply_symm_apply, rtEquiv.map_smulₛₗ, rtEquiv.apply_symm_apply]; rfl }
  exact ⟨finDimDualLeftIsoOfIso k (eQ' ≪≫ eΛ.toModuleIso.symm) ≪≫
    (ModuleCat.finDimDualEvalIso k M).symm⟩

/-- Inverse recovery `arTransObj k (arInvTransObj k N) ≅ N` for non-injective indecomposable
finite-dimensional modules `N`. -/
theorem nonempty_iso_arTransObj_arInvTransObj (N : ModuleCat.{u} Λ) [FiniteDimensional k N]
    (hiN : Indecomposable N) (hinj : ¬ Injective N) :
    Nonempty (arTransObj k (arInvTransObj k N) ≅ N) := by
  let : Module.Finite Λ N := Module.Finite.of_restrictScalars_finite k Λ N
  obtain ⟨M, _, hiM, hpM, ⟨e⟩⟩ := ModuleCat.exists_nonempty_iso_arTranslate k N hiN hinj
  let : FiniteDimensional k M := Module.Finite.trans Λ M
  have e' : arTransObj k M ≅ N := eqToIso (arTransObj_of_finite k M) ≪≫ e
  obtain ⟨r⟩ := nonempty_iso_arInvTransObj_arTransObj k M hiM hpM
  obtain ⟨s⟩ := nonempty_iso_arInvTransObj_of_iso k e'.symm
  obtain ⟨a⟩ := nonempty_iso_arTransObj_of_iso k (s ≪≫ r)
  exact ⟨a ≪≫ e'⟩

end TotalARTranslations

/-! ### 4. Hereditary Auslander–Reiten Duality and `(τ⁻ᵗ, τᵗ)` Adjunctions -/

section HereditaryDualityAndAdjunction

variable (k : Type u) [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

private def homCongrMod {R : Type u} [Ring R] [Algebra k R] {X X' Y Y' : ModuleCat.{u} R}
    (eX : X ≅ X') (eY : Y ≅ Y') : (X ⟶ Y) ≃ₗ[k] (X' ⟶ Y') where
  toFun f := eX.inv ≫ f ≫ eY.hom
  invFun g := eX.hom ≫ g ≫ eY.inv
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by simp [Preadditive.comp_add, Preadditive.add_comp]
  map_smul' c f := by
    apply ModuleCat.hom_ext; ext x
    change eY.hom.hom ((c • f).hom (eX.inv.hom x)) = (c • (eX.inv ≫ f ≫ eY.hom)).hom x
    have h1 : (c • f).hom (eX.inv.hom x) = (algebraMap k R c) • f.hom (eX.inv.hom x) := rfl
    rw [h1, eY.hom.hom.map_smul]; rfl

private def precompMod {R : Type u} [Ring R] [Algebra k R] {A B : ModuleCat.{u} R} (f : A ⟶ B)
    (C : ModuleCat.{u} R) : (B ⟶ C) →ₗ[k] (A ⟶ C) :=
  ⟨⟨fun u ↦ f ≫ u, fun _ _ ↦ Preadditive.comp_add _ _ _ _ _ _⟩,
    fun _ _ ↦ by apply ModuleCat.hom_ext; ext; rfl⟩

private def postcompMod {R : Type u} [Ring R] [Algebra k R] (A : ModuleCat.{u} R)
    {B C : ModuleCat.{u} R} (g : B ⟶ C) : (A ⟶ B) →ₗ[k] (A ⟶ C) :=
  ⟨⟨fun v ↦ v ≫ g, fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _⟩, fun c v ↦ by
    apply ModuleCat.hom_ext; ext a; change g.hom ((c • v).hom a) = (c • (v ≫ g)).hom a
    have h1 : (c • v).hom a = (algebraMap k R c) • v.hom a := rfl
    rw [h1, g.hom.map_smul]; rfl⟩

omit [FiniteDimensional k Λ] in
private noncomputable def translateStableHomEquiv
    {P₀ P₁ : Type u} [AddCommGroup P₀] [Module Λ P₀] [Module.Finite Λ P₀] [Module.Projective Λ P₀]
    [AddCommGroup P₁] [Module Λ P₁] [Module.Finite Λ P₁] [Module.Projective Λ P₁]
    (f : P₁ →ₗ[Λ] P₀) (hker : LinearMap.ker f = ⊥) (N T : ModuleCat.{u} Λ)
    (eT : T ≅ ModuleCat.of Λ (AuslanderReitenTranslate k f)) :
    (N ⟶ T) ≃ₗ[k]
      ((ExactStructure.abelian (ModuleCat.{u} Λ)).injectiveStableFunctor.obj N ⟶
        (ExactStructure.abelian (ModuleCat.{u} Λ)).injectiveStableFunctor.obj
          (ModuleCat.of Λ (AuslanderReitenTranslate k f))) := by
  let T₀ : ModuleCat.{u} Λ := ModuleCat.of Λ (AuslanderReitenTranslate k f)
  let F := (ExactStructure.abelian (ModuleCat.{u} Λ)).injectiveStableFunctor
  let q : (N ⟶ T) →ₗ[k] (F.obj N ⟶ F.obj T₀) :=
    { toFun := fun g ↦ F.map (g ≫ eT.hom)
      map_add' := fun _ _ ↦ by rw [Preadditive.add_comp, F.map_add]
      map_smul' := fun c g ↦ by
        have h1 : (c • g) ≫ eT.hom =
            @SMul.smul k (N ⟶ T₀) (Linear.homModule N T₀).toSMul c (g ≫ eT.hom) := by
          apply ModuleCat.hom_ext; apply LinearMap.ext; intro n
          have h2 : (@SMul.smul k (N ⟶ T₀) (Linear.homModule N T₀).toSMul c (g ≫ eT.hom)).hom n =
              (algebraMap k Λ c) • (g ≫ eT.hom).hom n := rfl
          rw [h2]; exact eT.hom.hom.map_smul _ _
        rw [h1]; exact F.map_smul c (g ≫ eT.hom) }
  refine LinearEquiv.ofBijective q ⟨LinearMap.ker_eq_bot.mp ?_, fun y ↦ ?_⟩
  · ext g; rw [LinearMap.mem_ker, Submodule.mem_bot]; change F.map (g ≫ eT.hom) = 0 ↔ g = 0
    have hzero : F.map (g ≫ eT.hom) = 0 ↔ F.map (ModuleCat.ofHom (g ≫ eT.hom).hom) = 0 := Iff.rfl
    rw [hzero, LinearMap.auslanderReitenTranslate_injectiveStableFunctor_map_eq_zero_iff f N _]
    have hsub0 : (LinearMap.ker f).subtype = 0 := by ext ⟨x, hx⟩; rw [hker] at hx; exact hx
    rw [hsub0]
    have hdual0 : LinearMap.range (((0 : LinearMap.ker f →ₗ[Λ] P₁).lcomp k N).dualMap) = ⊥ := by
      rw [eq_bot_iff]; rintro _ ⟨ψ, rfl⟩; ext φ
      change ψ ((0 : LinearMap.ker f →ₗ[Λ] P₁).lcomp k N φ) = 0
      rw [show (0 : LinearMap.ker f →ₗ[Λ] P₁).lcomp k N φ = 0 by ext z; simp, map_zero]
    rw [hdual0, Submodule.mem_bot]; refine ⟨fun h0 ↦ ?_, fun hg0 ↦ by rw [hg0]; simp⟩
    have h1 := congrArg (nakayamaHomEquiv k Λ P₁ N) h0
    rw [LinearEquiv.apply_symm_apply, map_zero] at h1
    have hcomp0 : g ≫ eT.hom = 0 := ModuleCat.hom_ext <| LinearMap.ext fun n ↦
      LinearMap.auslanderReitenTranslateToNakayama_injective f
        (by simpa using LinearMap.congr_fun h1 n)
    exact (cancel_mono eT.hom).mp (by simpa using hcomp0)
  · obtain ⟨g, rfl⟩ := F.map_surjective y
    exact ⟨g ≫ eT.inv, by change F.map ((g ≫ eT.inv) ≫ eT.hom) = F.map g; simp⟩

/-- **Hereditary Auslander–Reiten `Ext¹` Duality**: over a finite-dimensional left hereditary
`k`-algebra `Λ`, `(N ⟶ arTransObj k M) ≃ₗ[k] Module.Dual k (Ext M N 1)` for every
finite-dimensional `M` and arbitrary `N`. -/
noncomputable def hereditaryARExtDualEquiv [Ring.IsHereditary Λ] (M N : ModuleCat.{u} Λ)
    [FiniteDimensional k M] : (N ⟶ arTransObj k M) ≃ₗ[k] Module.Dual k (Ext M N 1) := by
  let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  let P : FiniteProjectivePresentation M := .minimal
  have hP : IsMinimalProjectivePresentation P.p P.π :=
    FiniteProjectivePresentation.isMinimal_minimal
  let : Module.Finite Λ P.P₀ := P.finite₀; let : Module.Projective Λ P.P₀ := P.projective₀
  let : Module.Finite Λ P.P₁ := P.finite₁; let : Module.Projective Λ P.P₁ := P.projective₁
  have hker := ker_eq_bot_of_isSuperfluous_of_isHereditary hP.isSuperfluous_ker
  let isoM : arTransObj k M ≅ ModuleCat.of Λ (AuslanderReitenTranslate k P.p) :=
    eqToIso (arTransObj_of_finite k M) ≪≫
      Classical.choice (ModuleCat.nonempty_iso_arTranslate k M P hP)
  let eCokM : ModuleCat.of Λ (P.P₀ ⧸ LinearMap.range P.p) ≅ M :=
    (P.exact.linearEquivOfSurjective P.surjective).toModuleIso
  let eExt : Ext (ModuleCat.of Λ (P.P₀ ⧸ LinearMap.range P.p)) N 1 ≃ₗ[k] Ext M N 1 :=
    (((linearExtFunctor k (ModuleCat.{u} Λ) 1).flip.obj N).mapIso eCokM.symm.op).toLinearEquiv
  exact ((translateStableHomEquiv k P.p hker N (arTransObj k M) isoM).trans
    (LinearMap.auslanderReitenExtEquiv (k := k) P.p N)).trans (LinearEquiv.dualMap eExt.symm)

omit [FiniteDimensional k Λ] in
private noncomputable def snakeHomCokernelEquiv
    {P₀ P₁ I₀ I₁ X Y : ModuleCat.{u} Λ}
    [Projective P₀] [Injective I₀]
    {f : P₁ ⟶ P₀} {π : P₀ ⟶ X} (hfp : f ≫ π = 0) (hf_mono : Mono f) (hπ_epi : Epi π)
    (hP_ex : (ShortComplex.mk f π hfp).Exact)
    {ι : Y ⟶ I₀} {g : I₀ ⟶ I₁} (hιg : ι ≫ g = 0) (hι_mono : Mono ι) (hg_epi : Epi g)
    (hI_ex : (ShortComplex.mk ι g hιg).Exact) :
    ((P₁ ⟶ Y) ⧸ LinearMap.range (precompMod k f Y)) ≃ₗ[k]
      ((X ⟶ I₁) ⧸ LinearMap.range (postcompMod k X g)) := by
  have hS_P : (ShortComplex.mk f π hfp).ShortExact :=
    { exact := hP_ex, mono_f := hf_mono, epi_g := hπ_epi }
  have hS_I : (ShortComplex.mk ι g hιg).ShortExact :=
    { exact := hI_ex, mono_f := hι_mono, epi_g := hg_epi }
  have hex_lift : ∀ α : P₁ ⟶ Y, ∃ γ : X ⟶ I₁, ∃ β : P₀ ⟶ I₀,
      f ≫ β = α ≫ ι ∧ β ≫ g = π ≫ γ := fun α ↦ by
    obtain ⟨β, hβ⟩ := Injective.factors (α ≫ ι) f
    obtain ⟨γ, hγ⟩ := hS_P.exact.desc' (β ≫ g)
      (by rw [← Category.assoc, hβ, Category.assoc, hιg, comp_zero])
    exact ⟨γ, β, hβ, hγ.symm⟩
  choose γ_of β_of hβ_of hγ_of using hex_lift
  have hwd : ∀ (α₁ α₂ : P₁ ⟶ Y) (γ₁ γ₂ : X ⟶ I₁) (β₁ β₂ : P₀ ⟶ I₀),
      f ≫ β₁ = α₁ ≫ ι → β₁ ≫ g = π ≫ γ₁ → f ≫ β₂ = α₂ ≫ ι → β₂ ≫ g = π ≫ γ₂ →
      α₁ - α₂ ∈ LinearMap.range (precompMod k f Y) →
      γ₁ - γ₂ ∈ LinearMap.range (postcompMod k X g) := by
    intro α₁ α₂ γ₁ γ₂ β₁ β₂ hb1 hg1 hb2 hg2 ⟨u, hu⟩; change f ≫ u = α₁ - α₂ at hu
    obtain ⟨δ, hδ⟩ := hS_P.exact.desc' (β₁ - β₂ - u ≫ ι) (by
      rw [Preadditive.comp_sub, Preadditive.comp_sub, hb1, hb2, ← Category.assoc, hu,
        Preadditive.sub_comp, sub_self])
    refine ⟨δ, ?_⟩; change δ ≫ g = γ₁ - γ₂
    rw [← cancel_epi π, ← Category.assoc, hδ, Preadditive.sub_comp, Preadditive.sub_comp,
      Category.assoc, hιg, comp_zero, sub_zero, hg1, hg2, Preadditive.comp_sub]
  let φ_raw : (P₁ ⟶ Y) →ₗ[k] ((X ⟶ I₁) ⧸ LinearMap.range (postcompMod k X g)) :=
    { toFun := fun α ↦ Submodule.Quotient.mk (γ_of α)
      map_add' := fun α₁ α₂ ↦ by
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
        exact hwd (α₁ + α₂) (α₁ + α₂) (γ_of (α₁ + α₂)) (γ_of α₁ + γ_of α₂)
          (β_of (α₁ + α₂)) (β_of α₁ + β_of α₂) (hβ_of _) (hγ_of _)
          (by rw [Preadditive.comp_add, hβ_of, hβ_of, Preadditive.add_comp])
          (by rw [Preadditive.add_comp, hγ_of, hγ_of, Preadditive.comp_add]) ⟨0, by simp⟩
      map_smul' := fun c α ↦ by
        change Submodule.Quotient.mk (γ_of (c • α)) = c • Submodule.Quotient.mk (γ_of α)
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
        have hsmul1 : ∀ {U V W : ModuleCat.{u} Λ} (u : U ⟶ V) (v : V ⟶ W),
            u ≫ (c • v) = c • (u ≫ v) := fun _ _ ↦ by apply ModuleCat.hom_ext; ext; rfl
        have hsmul2 : ∀ {U V W : ModuleCat.{u} Λ} (u : U ⟶ V) (v : V ⟶ W),
            (c • u) ≫ v = c • (u ≫ v) := fun u v ↦ by
          apply ModuleCat.hom_ext; ext x
          change v.hom ((algebraMap k Λ c) • u.hom x) = _; rw [v.hom.map_smul]; rfl
        exact hwd (c • α) (c • α) (γ_of (c • α)) (c • γ_of α) (β_of (c • α)) (c • β_of α)
          (hβ_of _) (hγ_of _) (by rw [hsmul1, hβ_of, hsmul2])
          (by rw [hsmul2, hγ_of, hsmul1]) ⟨0, by simp⟩ }
  have hker : LinearMap.ker φ_raw = LinearMap.range (precompMod k f Y) := by
    ext α; rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk (γ_of α) = 0 ↔ _; rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨fun ⟨δ, hδ⟩ ↦ ?_, fun hmem ↦ by
      simpa using hwd α 0 (γ_of α) 0 (β_of α) 0 (hβ_of α) (hγ_of α)
        (by simp) (by simp) (by simpa using hmem)⟩
    change δ ≫ g = γ_of α at hδ
    obtain ⟨u, hu⟩ := hS_I.exact.lift' (β_of α - π ≫ δ)
      (by rw [Preadditive.sub_comp, Category.assoc, hδ, hγ_of, sub_self])
    refine ⟨u, ?_⟩; change f ≫ u = α
    rw [← cancel_mono ι, Category.assoc, hu, Preadditive.comp_sub, ← Category.assoc, hfp,
      zero_comp, sub_zero, hβ_of]
  have hsurj : Function.Surjective φ_raw := fun q ↦ by
    induction q using Submodule.Quotient.induction_on with | _ γ =>
    let β : P₀ ⟶ I₀ := Projective.factorThru (π ≫ γ) g
    have hβ : β ≫ g = π ≫ γ := Projective.factorThru_comp (π ≫ γ) g
    obtain ⟨α, hα⟩ := hS_I.exact.lift' (f ≫ β)
      (by rw [Category.assoc, hβ, ← Category.assoc, hfp, zero_comp])
    refine ⟨α, ?_⟩; change Submodule.Quotient.mk (γ_of α) = Submodule.Quotient.mk γ
    rw [Submodule.Quotient.eq]
    exact hwd α α (γ_of α) γ (β_of α) β (hβ_of α) (hγ_of α) hα.symm hβ ⟨0, by simp⟩
  exact (Submodule.quotEquivOfEq _ _ hker).symm.trans (φ_raw.quotKerEquivOfSurjective hsurj)

omit [FiniteDimensional k Λ] in
private noncomputable def homTranslateIsoToLinearEquiv {R : Type u} [Ring R] [Algebra k R]
    (A T : ModuleCat.{u} R)
    {M₀ M₁ : Type u} [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁]
    (p : M₁ →ₗ[R] M₀) (eT : T ≅ ModuleCat.of R (AuslanderReitenTranslate k p)) :
    (A ⟶ T) ≃ₗ[k] (A →ₗ[R] AuslanderReitenTranslate k p) where
  toFun φ := (φ ≫ eT.hom).hom
  invFun ψ := ModuleCat.ofHom ψ ≫ eT.inv
  left_inv φ := ModuleCat.hom_ext <| LinearMap.ext fun a ↦
    ConcreteCategory.congr_hom eT.hom_inv_id (φ.hom a)
  right_inv ψ := LinearMap.ext fun a ↦ LinearMap.ext fun t ↦
    congrArg (fun u : AuslanderReitenTranslate k p ↦ u t)
      (ConcreteCategory.congr_hom eT.inv_hom_id (ψ a))
  map_add' φ₁ φ₂ := by
    ext a t
    change eT.hom.hom (φ₁.hom a + φ₂.hom a) t = eT.hom.hom (φ₁.hom a) t + eT.hom.hom (φ₂.hom a) t
    rw [eT.hom.hom.map_add]; rfl
  map_smul' c φ := by
    ext a t; change eT.hom.hom (c • φ.hom a) t = c * eT.hom.hom (φ.hom a) t
    have h1 : (c • φ.hom a : T) = (algebraMap k R c) • φ.hom a := rfl
    rw [h1, eT.hom.hom.map_smul, IsScalarTower.algebraMap_smul R c]; rfl

/-- **Hereditary `(τ⁻¹, τ)` Adjunction**: over a finite-dimensional algebra `Λ` with both `Λ` and
`Λᵐᵒᵖ` left hereditary, `(arInvTransObj k Y ⟶ X) ≃ₗ[k] (Y ⟶ arTransObj k X)` for all
finite-dimensional `X, Y : ModuleCat.{u} Λ`. -/
noncomputable def hereditaryARAdjEquiv [Ring.IsHereditary Λ] [Ring.IsHereditary Λᵐᵒᵖ]
    (Y X : ModuleCat.{u} Λ) [FiniteDimensional k Y] [FiniteDimensional k X] :
    (arInvTransObj k Y ⟶ X) ≃ₗ[k] (Y ⟶ arTransObj k X) := by
  let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  let : IsArtinianRing Λᵐᵒᵖ := IsArtinianRing.of_finite k Λᵐᵒᵖ
  let : Module.Finite Λ X := Module.Finite.of_restrictScalars_finite k Λ X
  let DY := ModuleCat.finDimDual k Y; let DX := ModuleCat.finDimDual k X
  let : Module.Finite Λᵐᵒᵖ DY := Module.Finite.of_restrictScalars_finite k Λᵐᵒᵖ DY
  let P : FiniteProjectivePresentation X := .minimal
  have hP : IsMinimalProjectivePresentation P.p P.π :=
    FiniteProjectivePresentation.isMinimal_minimal
  let Q : FiniteProjectivePresentation DY := .minimal
  have hQ : IsMinimalProjectivePresentation Q.p Q.π :=
    FiniteProjectivePresentation.isMinimal_minimal
  let : Module.Finite Λ P.P₀ := P.finite₀; let : Module.Projective Λ P.P₀ := P.projective₀
  let : Module.Finite Λ P.P₁ := P.finite₁; let : Module.Projective Λ P.P₁ := P.projective₁
  let : Module.Finite Λᵐᵒᵖ Q.P₀ := Q.finite₀; let : Module.Projective Λᵐᵒᵖ Q.P₀ := Q.projective₀
  let : Module.Finite Λᵐᵒᵖ Q.P₁ := Q.finite₁; let : Module.Projective Λᵐᵒᵖ Q.P₁ := Q.projective₁
  let : FiniteDimensional k Q.P₀ := Module.Finite.trans Λᵐᵒᵖ Q.P₀
  let : FiniteDimensional k Q.P₁ := Module.Finite.trans Λᵐᵒᵖ Q.P₁
  have hPker := ker_eq_bot_of_isSuperfluous_of_isHereditary hP.isSuperfluous_ker
  have hQker := ker_eq_bot_of_isSuperfluous_of_isHereditary hQ.isSuperfluous_ker
  let fP : P.P₁ ⟶ P.P₀ := ModuleCat.ofHom P.p; let πP : P.P₀ ⟶ X := ModuleCat.ofHom P.π
  have hfP_mono : Mono fP := (ModuleCat.mono_iff_injective fP).mpr (LinearMap.ker_eq_bot.mp hPker)
  have hπP_epi : Epi πP := (ModuleCat.epi_iff_surjective πP).mpr P.surjective
  have hfpP : fP ≫ πP = 0 := ModuleCat.hom_ext P.exact.linearMap_comp_eq_zero
  have hP_ex : (ShortComplex.mk fP πP hfpP).Exact :=
    (ShortComplex.moduleCat_exact_iff _).mpr fun x hx ↦ (P.exact x).mp hx
  let fQ : Q.P₁ ⟶ Q.P₀ := ModuleCat.ofHom Q.p
  let πQ : Q.P₀ ⟶ DY := ModuleCat.ofHom (X := Q.P₀) (Y := DY) Q.π
  have hfpQ : fQ ≫ πQ = 0 := ModuleCat.hom_ext Q.exact.linearMap_comp_eq_zero
  let I₀ := ModuleCat.finDimDualLeft k Q.P₀; let I₁ := ModuleCat.finDimDualLeft k Q.P₁
  let : Injective I₀ := (Module.injective_iff_injective_object Λ I₀).mp
    (((ModuleCat.finDimDualLeftEquiv k Q.P₀).moduleInjective_iff_projective_of_dual
      (fun a q z ↦ ModuleCat.finDimDualLeftEquiv_smul k Q.P₀ a q z)).mpr Q.projective₀)
  let eY : Y ≅ ModuleCat.finDimDualLeft k DY := ModuleCat.finDimDualEvalIso k Y
  let ιY : Y ⟶ I₀ := eY.hom ≫ ModuleCat.finDimDualLeftMap k πQ
  let gI : I₀ ⟶ I₁ := ModuleCat.finDimDualLeftMap k fQ
  have hιg : ιY ≫ gI = 0 := by
    dsimp only [ιY, gI]
    rw [Category.assoc, ← ModuleCat.finDimDualLeftMap_comp, hfpQ, finDimDualLeftMap_zero, comp_zero]
  have hι_mono : Mono ιY := by
    let : Mono (ModuleCat.finDimDualLeftMap k πQ) := (ModuleCat.mono_iff_injective _).mpr
      fun ψ₁ ψ₂ h ↦ (ModuleCat.finDimDualLeftEquiv k DY).injective <| by
        ext z; obtain ⟨q₀, rfl⟩ := Q.surjective z
        have h1 := LinearMap.congr_fun (congrArg (ModuleCat.finDimDualLeftEquiv k Q.P₀) h) q₀
        rwa [ModuleCat.finDimDualLeftMap_apply, ModuleCat.finDimDualLeftMap_apply] at h1
    exact mono_comp _ _
  have hg_epi : Epi gI := (ModuleCat.epi_iff_surjective gI).mpr fun ψ ↦ by
    have hinjQ : Function.Injective (Q.p.restrictScalars k) := by
      change Function.Injective Q.p; exact LinearMap.ker_eq_bot.mp hQker
    obtain ⟨s, hs⟩ := LinearMap.exists_leftInverse_of_injective (Q.p.restrictScalars k)
      (LinearMap.ker_eq_bot.mpr hinjQ)
    refine ⟨(ModuleCat.finDimDualLeftEquiv k Q.P₀).symm
      ((ModuleCat.finDimDualLeftEquiv k Q.P₁ ψ).comp s), ?_⟩
    apply (ModuleCat.finDimDualLeftEquiv k Q.P₁).injective; ext q₁
    exact congrArg (ModuleCat.finDimDualLeftEquiv k Q.P₁ ψ) (LinearMap.congr_fun hs q₁)
  have hI_ex : (ShortComplex.mk ιY gI hιg).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]; intro ψ₀ hψ₀
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (Q.π.restrictScalars k)
      (LinearMap.range_eq_top.mpr Q.surjective)
    let ψDY := (ModuleCat.finDimDualLeftEquiv k DY).symm
      ((ModuleCat.finDimDualLeftEquiv k Q.P₀ ψ₀).comp s)
    refine ⟨eY.inv.hom ψDY, ?_⟩
    change (ModuleCat.finDimDualLeftMap k πQ).hom (eY.hom.hom (eY.inv.hom ψDY)) = ψ₀
    rw [show eY.hom.hom (eY.inv.hom ψDY) = ψDY from ConcreteCategory.congr_hom eY.inv_hom_id ψDY]
    apply (ModuleCat.finDimDualLeftEquiv k Q.P₀).injective; ext q₀
    have hker_s : Q.π (s (Q.π q₀) - q₀) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr (LinearMap.congr_fun hs (Q.π q₀))
    obtain ⟨q₁, hq₁⟩ := (Q.exact (s (Q.π q₀) - q₀)).mp hker_s
    have hz : ModuleCat.finDimDualLeftEquiv k Q.P₀ ψ₀ (s (Q.π q₀) - q₀) = 0 := by
      rw [← hq₁]
      exact LinearMap.congr_fun (congrArg (ModuleCat.finDimDualLeftEquiv k Q.P₁) hψ₀) q₁
    rwa [map_sub, sub_eq_zero] at hz
  let eSnake := snakeHomCokernelEquiv k hfpP hfP_mono hπP_epi hP_ex hιg hι_mono hg_epi hI_ex
  let homLin {R : Type u} [Ring R] [Algebra k R] (A B : ModuleCat.{u} R) :
      (A ⟶ B) ≃ₗ[k] (A →ₗ[R] B) :=
    { toFun := ModuleCat.Hom.hom, invFun := ModuleCat.ofHom,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eCokLeft : ((P.P₁ ⟶ Y) ⧸ LinearMap.range (precompMod k fP Y)) ≃ₗ[k]
      ((P.P₁ →ₗ[Λ] Y) ⧸ LinearMap.range (P.p.lcomp k Y)) :=
    Submodule.Quotient.equiv _ _ (homLin P.P₁ Y) <| by
      ext h; simp only [Submodule.mem_map, LinearMap.mem_range]; refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a.hom, rfl⟩
      · rintro ⟨a, rfl⟩; exact ⟨fP ≫ ModuleCat.ofHom a, ⟨ModuleCat.ofHom a, rfl⟩, rfl⟩
  let u₀ := (homFinDimDualLeftLinearEquiv k X Q.P₀).trans (homLin Q.P₀ DX)
  let u₁ := (homFinDimDualLeftLinearEquiv k X Q.P₁).trans (homLin Q.P₁ DX)
  let eCokRight : ((X ⟶ I₁) ⧸ LinearMap.range (postcompMod k X gI)) ≃ₗ[k]
      ((Q.P₁ →ₗ[Λᵐᵒᵖ] DX) ⧸ LinearMap.range (Q.p.lcomp k DX)) :=
    Submodule.Quotient.equiv _ _ u₁ <| by
      ext h; simp only [Submodule.mem_map, LinearMap.mem_range]; refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨u₀ a, LinearMap.ext fun _ ↦ (ModuleCat.finDimDualEquiv k X).injective <|
          LinearMap.ext fun _ ↦ rfl⟩
      · rintro ⟨b, rfl⟩; refine ⟨_, ⟨u₀.symm b, rfl⟩, ?_⟩
        ext q₁; rw [← u₀.apply_symm_apply b]
        exact (ModuleCat.finDimDualEquiv k X).injective <| LinearMap.ext fun _ ↦ rfl
  let isoX : arTransObj k X ≅ ModuleCat.of Λ (AuslanderReitenTranslate k P.p) :=
    eqToIso (arTransObj_of_finite k X) ≪≫
      Classical.choice (ModuleCat.nonempty_iso_arTranslate k X P hP)
  let eRightHom := (homTranslateIsoToLinearEquiv k Y (arTransObj k X) P.p isoX).trans
    (LinearMap.auslanderReitenHomCokernelDualEquiv (k := k) (N := Y) P.p).symm
  let Z := arTransObj k DY
  let isoDY : Z ≅ ModuleCat.of Λᵐᵒᵖ (AuslanderReitenTranslate k Q.p) :=
    eqToIso (arTransObj_of_finite k DY) ≪≫
      Classical.choice (ModuleCat.nonempty_iso_arTranslate k DY Q hQ)
  let eLeftHom := ((homCongrMod k (Iso.refl _) (ModuleCat.finDimDualEvalIso k X)).trans
    ((homFinDimDualLeftLinearEquiv k (ModuleCat.finDimDualLeft k Z) DX).trans
      (homTranslateIsoToLinearEquiv k DX (ModuleCat.finDimDual k (ModuleCat.finDimDualLeft k Z))
        Q.p ((ModuleCat.finDimDualLeftEvalIso k Z).symm ≪≫ isoDY)))).trans
    (LinearMap.auslanderReitenHomCokernelDualEquiv (k := k) (N := DX) Q.p).symm
  exact (eLeftHom.trans (LinearEquiv.dualMap ((eCokLeft.symm.trans eSnake).trans eCokRight))).trans
    eRightHom.symm

/-- Iterated hereditary `(τ⁻ᵗ, τᵗ)` adjunction:
`((arInvTransObj k)^[t] Y ⟶ X) ≃ₗ[k] (Y ⟶ (arTransObj k)^[t] X)` for all `t : ℕ` and all
finite-dimensional `X, Y : ModuleCat.{u} Λ`. -/
noncomputable def hereditaryARAdjIterEquiv [Ring.IsHereditary Λ] [Ring.IsHereditary Λᵐᵒᵖ]
    (t : ℕ) (Y X : ModuleCat.{u} Λ) [FiniteDimensional k Y] [FiniteDimensional k X] :
    ((arInvTransObj k)^[t] Y ⟶ X) ≃ₗ[k] (Y ⟶ (arTransObj k)^[t] X) := by
  induction t generalizing Y X with
  | zero => exact LinearEquiv.refl k (Y ⟶ X)
  | succ t ih =>
    have := finiteDimensional_iterate_arTransObj k t X
    have h1 := Function.iterate_succ_apply (arInvTransObj k) t Y
    have h2 := Function.iterate_succ_apply' (arTransObj k) t X
    exact ((homCongrMod k (eqToIso h1) (Iso.refl X)).trans (ih (arInvTransObj k Y) X)).trans
      ((hereditaryARAdjEquiv k Y ((arTransObj k)^[t] X)).trans
        (homCongrMod k (Iso.refl Y) (eqToIso h2.symm)))

end HereditaryDualityAndAdjunction

end RepresentationTheory.Quiver
