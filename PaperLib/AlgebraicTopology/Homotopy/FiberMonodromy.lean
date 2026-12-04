module

public import PaperLib.AlgebraicTopology.Homotopy.FiberSequence
public import PaperLib.AlgebraicTopology.Homotopy.SimpleSpace.FreeHomotopy
public import PaperLib.Topology.Homotopy.HomotopyLimit
public import TauCeti.Topology.Homotopy.HurewiczFibration.MappingPath

import Mathlib.Topology.Order.ProjIcc

/-!
# Homotopy Fiber Monodromy Actions and Barratt--Puppe Orbit Exactness

For `p : C(E, B)` with basepoint `b₀ : B`, the reversed mapping-path pullback
`TauCeti.MappingPathPullback p b₀` pairs `w : BasedPathSpace B b₀` with `e : E` satisfying
`w 1 = p e`, identifying homeomorphically with `TauCeti.MappingPathFiber p b₀`
(`TauCeti.mappingPathFiberEquivPullback`) and with `HomotopyPullback (.const PUnit b₀) p`
(`TauCeti.MappingPathPullback.homeomorphHomotopyPullback`).

In both the free (`ContinuousMap.FreeHomotopySet`) and pointed (`TauCeti.PointedHomotopySet`)
settings, `[W, Ω B]` (resp. `[W, Ω B]_*`) acts naturally on the left on
`[W, MappingPathPullback p b₀]` via `(ℓ, (w, e)) ↦ (ℓ ⬝ w, e)` and equivalently on
`[W, MappingPathFiber p b₀]_*` via `(ℓ, (e, γ)) ↦ (e, γ ⬝ ℓ⁻¹)`. The **Barratt--Puppe orbit
theorem** identifies fibers of `snd_*` and `proj_*` with monodromy orbits and transfers to strict
fibers `{e // p e = b₀}` for Hurewicz fibrations (`TauCeti.IsHurewiczFibration`).

## Main declarations

* `TauCeti.BasedPathSpace`, `TauCeti.MappingPathPullback`,
  `TauCeti.mappingPathFiberEquivPullback`,
  `TauCeti.MappingPathPullback.pointedHomotopyEquivMappingPathFiber`,
  `TauCeti.MappingPathPullback.homeomorphHomotopyPullback`.
* `ContinuousMap.FreeHomotopySet.instGroupLoop`, `TauCeti.fiberMonodromyMap`,
  `TauCeti.BasedMap.fiberMonodromyMap`, `TauCeti.fiberMonodromyAct`,
  `TauCeti.PointedHomotopySet.fiberMonodromyAct`,
  `ContinuousMap.FreeHomotopySet.instMulActionMappingPathPullback`,
  `TauCeti.PointedHomotopySet.instMulActionLoopMappingPathPullback`,
  `TauCeti.PointedHomotopySet.instMulActionLoopMappingPathFiber`.
* `ContinuousMap.FreeHomotopySet.mapRight_snd_eq_iff`,
  `TauCeti.PointedHomotopySet.mapRight_snd_eq_iff`,
  `TauCeti.PointedHomotopySet.mapRight_proj_eq_iff`,
  `TauCeti.IsHurewiczFibration.strictFiberEquivPullback`,
  `ContinuousMap.FreeHomotopySet.mapRight_subtypeVal_eq_iff`.
-/

public section

noncomputable section

open Function Set Topology Topology.Homotopy unitInterval

universe u v

/-! ### 0. Shared path-family homotopy helpers -/

section SharedPathFamilies

private def transAssocPhi : C(I, I) :=
  ⟨fun t ↦ ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩,
    by fun_prop⟩

private def pathTruncTail {W E : Type*} [TopologicalSpace W] [TopologicalSpace E]
    (H : C(I × W, E)) (s : I) (w : W) : Path (H (1, w)) (H (s, w)) where
  toFun u := H (σ ⟨(σ s : ℝ) * (u : ℝ), unitInterval.mul_mem (σ s).2 u.2⟩, w)
  continuous_toFun := H.continuous.comp (by fun_prop)
  source' := congrArg (fun t : I ↦ H (t, w)) ((congrArg σ (Subtype.ext (by simp))).trans symm_zero)
  target' := congrArg (fun t : I ↦ H (t, w))
    ((congrArg σ (Subtype.ext (by simp))).trans (symm_symm s))

private theorem homotopicRel_empty_iff {W X : Type*} [TopologicalSpace W] [TopologicalSpace X]
    {f g : C(W, X)} : f.HomotopicRel g ∅ ↔ f.Homotopic g :=
  ⟨fun ⟨H⟩ ↦ ⟨H.toHomotopy⟩,
    fun ⟨H⟩ ↦ ⟨{ toHomotopy := H, prop' := fun _ _ h ↦ False.elim h }⟩⟩

private def pathFamMap {W B : Type*} [TopologicalSpace W] [TopologicalSpace B]
    {a b : W → B} (γ : ∀ w, Path (a w) (b w)) (hγ : Continuous ↿γ) : C(W × I, B) := ⟨↿γ, hγ⟩

private abbrev pathFamProp {W B : Type*} [TopologicalSpace W] [TopologicalSpace B]
    (b₀ : B) (endpt : W → B) (S : Set W) (F : C(W × I, B)) : Prop :=
  (∀ w, F (w, 0) = b₀) ∧ (∀ w, F (w, 1) = endpt w) ∧ (∀ w ∈ S, ∀ t, F (w, t) = b₀)

private theorem pathFam_trans_assoc_homotopicWith {W B : Type*} [TopologicalSpace W]
    [TopologicalSpace B] {b₀ : B} {a₁ a₂ endpt : W → B} {S : Set W}
    (α : ∀ w, Path b₀ (a₁ w)) (hα : Continuous ↿α)
    (β : ∀ w, Path (a₁ w) (a₂ w)) (hβ : Continuous ↿β)
    (γ : ∀ w, Path (a₂ w) (endpt w)) (hγ : Continuous ↿γ)
    (hS : ∀ w ∈ S, (∀ t, α w t = b₀) ∧ (∀ t, β w t = b₀) ∧ (∀ t, γ w t = b₀)) :
    ContinuousMap.HomotopicWith
      (pathFamMap (fun w ↦ ((α w).trans (β w)).trans (γ w))
        (Path.trans_continuous_family _ (Path.trans_continuous_family _ hα _ hβ) _ hγ))
      (pathFamMap (fun w ↦ (α w).trans ((β w).trans (γ w)))
        (Path.trans_continuous_family _ hα _ (Path.trans_continuous_family _ hβ _ hγ)))
      (pathFamProp b₀ endpt S) := by
  let qRhs := fun w ↦ (α w).trans ((β w).trans (γ w))
  have hqRhs : Continuous ↿qRhs :=
    Path.trans_continuous_family _ hα _ (Path.trans_continuous_family _ hβ _ hγ)
  exact ⟨{
    toFun swt := qRhs swt.2.1 (Set.Icc.convexComb swt.2.2 (transAssocPhi swt.2.2) (σ swt.1))
    continuous_toFun := hqRhs.comp <| (continuous_fst.comp continuous_snd).prodMk
      (Set.Icc.continuous_convexComb_prod.comp ((continuous_snd.comp continuous_snd).prodMk
        ((transAssocPhi.continuous.comp (continuous_snd.comp continuous_snd)).prodMk
          (unitInterval.continuous_symm.comp continuous_fst))))
    map_zero_left wt := by
      change qRhs wt.1 (Set.Icc.convexComb wt.2 (transAssocPhi wt.2) (σ 0)) = _
      rw [symm_zero, Set.Icc.convexComb_one]
      exact congrArg (· wt.2) (Path.Homotopy.trans_assoc_reparam (α wt.1) (β wt.1) (γ wt.1)).symm
    map_one_left wt := by
      change qRhs wt.1 (Set.Icc.convexComb wt.2 (transAssocPhi wt.2) (σ 1)) = _
      rw [symm_one, Set.Icc.convexComb_zero]; rfl
    prop' s := ⟨fun w ↦ by
        change qRhs w (Set.Icc.convexComb 0 (transAssocPhi 0) (σ s)) = b₀
        rw [show transAssocPhi 0 = 0 from Subtype.ext Path.Homotopy.transAssocReparamAux_zero,
          Set.Icc.convexComb_eq]; exact (qRhs w).source,
      fun w ↦ by
        change qRhs w (Set.Icc.convexComb 1 (transAssocPhi 1) (σ s)) = endpt w
        rw [show transAssocPhi 1 = 1 from Subtype.ext Path.Homotopy.transAssocReparamAux_one,
          Set.Icc.convexComb_eq]; exact (qRhs w).target,
      fun w hw t ↦ by
        obtain ⟨ha, hb, hc⟩ := hS w hw; change qRhs w _ = b₀
        simp only [qRhs, Path.trans_apply]; split_ifs <;> [exact ha _; exact hb _; exact hc _]⟩ }⟩

private theorem pathFam_reflSymmTrans_homotopicWith {W B : Type*} [TopologicalSpace W]
    [TopologicalSpace B] {b₀ : B} {a₁ : W → B} {S : Set W}
    (α : ∀ w, Path b₀ (a₁ w)) (hα : Continuous ↿α)
    (γ : ∀ w, Path b₀ (a₁ w)) (hγ : Continuous ↿γ) (ha₁ : Continuous a₁)
    (hS : ∀ w ∈ S, (∀ t, α w t = b₀) ∧ (∀ t, γ w t = b₀)) :
    ContinuousMap.HomotopicWith
      (pathFamMap (fun w ↦ (α w).trans ((γ w).symm.trans (γ w)))
        (Path.trans_continuous_family _ hα _
          (Path.trans_continuous_family _ (Path.symm_continuous_family _ hγ) _ hγ)))
      (pathFamMap (fun w ↦ (α w).trans (Path.refl (a₁ w)))
        (Path.trans_continuous_family _ hα _ (ha₁.comp continuous_fst)))
      (pathFamProp b₀ a₁ S) := by
  let tFam : ∀ q : I × W, Path (a₁ q.2) (a₁ q.2) := fun q ↦
    { toFun u := γ q.2 (σ ⟨Path.Homotopy.reflTransSymmAux (σ q.1, u),
        Path.Homotopy.reflTransSymmAux_mem_I _⟩)
      continuous_toFun := (γ q.2).continuous.comp (by fun_prop)
      source' := by simp [Path.Homotopy.reflTransSymmAux, symm_zero]
      target' := by
        have h : (⟨Path.Homotopy.reflTransSymmAux (σ q.1, 1),
            Path.Homotopy.reflTransSymmAux_mem_I _⟩ : I) = 0 := Subtype.ext <| by
          simp [Path.Homotopy.reflTransSymmAux]; norm_num
        rw [h, symm_zero]; exact (γ q.2).target }
  have htFam : Continuous ↿tFam :=
    hγ.comp ((continuous_snd.comp continuous_fst).prodMk <|
      unitInterval.continuous_symm.comp <| Continuous.subtype_mk
        (Path.Homotopy.continuous_reflTransSymmAux.comp
          ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk
            continuous_snd)) _)
  have hfam : Continuous ↿fun q : I × W ↦ (α q.2).trans (tFam q) :=
    Path.trans_continuous_family (fun q : I × W ↦ α q.2)
      (hα.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) tFam htFam
  exact ⟨{
    toFun swt := ((α swt.2.1).trans (tFam (swt.1, swt.2.1))) swt.2.2
    continuous_toFun := hfam.comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))
    map_zero_left wt := by
      change ((α wt.1).trans (tFam (0, wt.1))) wt.2 =
        ((α wt.1).trans ((γ wt.1).symm.trans (γ wt.1))) wt.2
      rw [Path.trans_apply, Path.trans_apply]; split_ifs
      · rfl
      · change (Path.Homotopy.reflSymmTrans (γ wt.1)) (σ 0, _) = _
        rw [symm_zero]; exact (Path.Homotopy.reflSymmTrans (γ wt.1)).apply_one _
    map_one_left wt := by
      change ((α wt.1).trans (tFam (1, wt.1))) wt.2 = ((α wt.1).trans (Path.refl _)) wt.2
      rw [Path.trans_apply, Path.trans_apply]; split_ifs
      · rfl
      · change (Path.Homotopy.reflSymmTrans (γ wt.1)) (σ 1, _) = _
        rw [symm_one]; exact (Path.Homotopy.reflSymmTrans (γ wt.1)).apply_zero _
    prop' s := ⟨fun w ↦ ((α w).trans (tFam (s, w))).source,
      fun w ↦ ((α w).trans (tFam (s, w))).target,
      fun w hw t ↦ by
        obtain ⟨ha, hc⟩ := hS w hw; change ((α w).trans (tFam (s, w))) t = b₀
        rw [Path.trans_apply]; split_ifs <;> [exact ha _; exact hc _]⟩ }⟩

private theorem pathFam_delayReflRight_homotopicWith {W B : Type*} [TopologicalSpace W]
    [TopologicalSpace B] {b₀ : B} {endpt : W → B} {S : Set W}
    (α : ∀ w, Path b₀ (endpt w)) (hα : Continuous ↿α) (he : Continuous endpt)
    (hS : ∀ w ∈ S, ∀ t, α w t = b₀) :
    ContinuousMap.HomotopicWith
      (pathFamMap (fun w ↦ (α w).trans (Path.refl (endpt w)))
        (Path.trans_continuous_family _ hα _ (he.comp continuous_fst)))
      (pathFamMap α hα) (pathFamProp b₀ endpt S) :=
  ⟨{ toFun swt := Path.delayReflRight swt.1 (α swt.2.1) swt.2.2
     continuous_toFun := hα.comp ((continuous_fst.comp continuous_snd).prodMk
       (unitInterval.continuous_qRight.comp
         ((continuous_snd.comp continuous_snd).prodMk continuous_fst)))
     map_zero_left wt := by rw [Path.delayReflRight_zero]; rfl
     map_one_left wt := by rw [Path.delayReflRight_one]; rfl
     prop' s := ⟨fun w ↦ (Path.delayReflRight s (α w)).source,
       fun w ↦ (Path.delayReflRight s (α w)).target, fun w hw t ↦ hS w hw _⟩ }⟩

end SharedPathFamilies

/-! ### 1. Based path space and reversed mapping-path pullback -/

namespace TauCeti

section BasedPathSpace
variable (B : Type*) [TopologicalSpace B] (b₀ : B)

/-- The **based path space** `PB = {w : C(I, B) // w 0 = b₀}` of paths starting at `b₀`. -/
abbrev BasedPathSpace := {w : C(I, B) // w 0 = b₀}

namespace BasedPathSpace
variable {B b₀}

/-- Extensionality for points of `BasedPathSpace B b₀`. -/
@[ext] theorem ext {w₁ w₂ : BasedPathSpace B b₀} (h : w₁.1 = w₂.1) : w₁ = w₂ := Subtype.ext h

variable (B b₀) in
/-- The constant path at `b₀` in `BasedPathSpace B b₀`. -/
def basepoint : BasedPathSpace B b₀ := ⟨ContinuousMap.const I b₀, rfl⟩

/-- Pointwise evaluation of `BasedPathSpace.basepoint B b₀`. -/
@[simp, grind =] theorem basepoint_apply (t : I) : (basepoint B b₀).1 t = b₀ := by
  rw [basepoint]; rfl

instance instInhabited : Inhabited (BasedPathSpace B b₀) := ⟨basepoint B b₀⟩

variable (B b₀) in
/-- The final-endpoint evaluation `w ↦ w 1` on `BasedPathSpace B b₀`. -/
def endpoint : C(BasedPathSpace B b₀, B) :=
  ⟨fun w ↦ w.1 1, continuous_subtype_val.eval continuous_const⟩

/-- Evaluation of `BasedPathSpace.endpoint`. -/
@[simp, grind =] theorem endpoint_apply (w : BasedPathSpace B b₀) : endpoint B b₀ w = w.1 1 := by
  rw [endpoint]; rfl

/-- Interpret `w : BasedPathSpace B b₀` as a `Path b₀ (endpoint B b₀ w)`. -/
def toPath (w : BasedPathSpace B b₀) : Path b₀ (endpoint B b₀ w) :=
  ⟨w.1, w.2, (endpoint_apply w).symm⟩

/-- Pointwise evaluation of `BasedPathSpace.toPath`. -/
@[simp, grind =] theorem toPath_apply (w : BasedPathSpace B b₀) (t : I) : w.toPath t = w.1 t := by
  rw [toPath]; rfl

end BasedPathSpace
end BasedPathSpace

section MappingPathPullback
variable {W E B : Type*} [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace B]

/-- The **reversed mapping-path pullback** `PB ×_B E = {(w, e) : BasedPathSpace B b₀ × E //
w 1 = p e}` associated to `p : C(E, B)` and `b₀ : B`. -/
abbrev MappingPathPullback (p : C(E, B)) (b₀ : B) :=
  {q : BasedPathSpace B b₀ × E // q.1.1 1 = p q.2}

namespace MappingPathPullback
variable {p : C(E, B)} {b₀ : B} {e₀ : E}

/-- Extensionality for points of `MappingPathPullback p b₀`. -/
@[ext] theorem ext {q₁ q₂ : MappingPathPullback p b₀} (h₁ : q₁.1.1.1 = q₂.1.1.1)
    (h₂ : q₁.1.2 = q₂.1.2) : q₁ = q₂ :=
  Subtype.ext (Prod.ext (BasedPathSpace.ext h₁) h₂)

variable (p b₀) in
/-- First projection `MappingPathPullback p b₀ → BasedPathSpace B b₀`. -/
def fst : C(MappingPathPullback p b₀, BasedPathSpace B b₀) :=
  ⟨fun q ↦ q.1.1, continuous_subtype_val.fst⟩

/-- Evaluation of `MappingPathPullback.fst`. -/
@[simp, grind =] theorem fst_apply (q : MappingPathPullback p b₀) : fst p b₀ q = q.1.1 := by
  rw [fst]; rfl

variable (p b₀) in
/-- Fiber-to-total-space projection `MappingPathPullback p b₀ → E`. -/
def snd : C(MappingPathPullback p b₀, E) := ⟨fun q ↦ q.1.2, continuous_subtype_val.snd⟩

/-- Evaluation of `MappingPathPullback.snd`. -/
@[simp, grind =] theorem snd_apply (q : MappingPathPullback p b₀) : snd p b₀ q = q.1.2 := by
  rw [snd]; rfl

/-- Canonical basepoint `(const b₀, e₀)` of `MappingPathPullback p b₀` when `p e₀ = b₀`. -/
def basepoint (p : C(E, B)) (hp : p e₀ = b₀) : MappingPathPullback p b₀ :=
  ⟨(BasedPathSpace.basepoint B b₀, e₀), (BasedPathSpace.basepoint_apply 1).trans hp.symm⟩

/-- Underlying `(BasedPathSpace B b₀ × E)` pair of `MappingPathPullback.basepoint`. -/
@[simp, grind =] theorem basepoint_val (p : C(E, B)) (hp : p e₀ = b₀) :
    (basepoint p hp).1 = (BasedPathSpace.basepoint B b₀, e₀) := by rw [basepoint]

/-- `MappingPathPullback.snd` maps `basepoint p hp` to `e₀`. -/
@[grind =] theorem snd_basepoint (p : C(E, B)) (hp : p e₀ = b₀) :
    snd p b₀ (basepoint p hp) = e₀ := by rw [snd_apply, basepoint_val]

end MappingPathPullback

/-- Explicit homeomorphism `MappingPathFiber p b₀ ≃ₜ MappingPathPullback p b₀` reversing path
orientation via `(e, γ) ↦ (γ ∘ σ, e)`. -/
def mappingPathFiberEquivPullback (p : C(E, B)) (b₀ : B) :
    MappingPathFiber p b₀ ≃ₜ MappingPathPullback p b₀ where
  toFun q :=
    ⟨(⟨q.1.2.comp ⟨σ, continuous_symm⟩, (congrArg q.1.2 symm_zero).trans q.2.2⟩, q.1.1),
      (congrArg q.1.2 symm_one).trans q.2.1⟩
  invFun q :=
    ⟨(q.1.2, q.1.1.1.comp ⟨σ, continuous_symm⟩),
      (congrArg q.1.1.1 symm_zero).trans q.2, (congrArg q.1.1.1 symm_one).trans q.1.1.2⟩
  left_inv q :=
    Subtype.ext <| Prod.ext rfl (ContinuousMap.ext fun t ↦ congrArg q.1.2 (symm_symm t))
  right_inv q :=
    MappingPathPullback.ext (ContinuousMap.ext fun t ↦ congrArg q.1.1.1 (symm_symm t)) rfl
  continuous_toFun :=
    (((ContinuousMap.continuous_precomp ⟨σ, continuous_symm⟩).comp
        continuous_subtype_val.snd).subtype_mk _ |>.prodMk continuous_subtype_val.fst).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.snd.prodMk
      ((ContinuousMap.continuous_precomp ⟨σ, continuous_symm⟩).comp
        (continuous_subtype_val.comp continuous_subtype_val.fst))).subtype_mk _

/-- Underlying pair of `mappingPathFiberEquivPullback p b₀ q`. -/
@[simp, grind =] theorem mappingPathFiberEquivPullback_apply_val (p : C(E, B)) (b₀ : B)
    (q : MappingPathFiber p b₀) :
    (mappingPathFiberEquivPullback p b₀ q).val =
      (⟨q.1.2.comp ⟨σ, continuous_symm⟩, (congrArg q.1.2 symm_zero).trans q.2.2⟩, q.1.1) := by
  rw [mappingPathFiberEquivPullback]; rfl

/-- Underlying pair of `(mappingPathFiberEquivPullback p b₀).symm q`. -/
@[simp, grind =] theorem mappingPathFiberEquivPullback_symm_apply_val (p : C(E, B)) (b₀ : B)
    (q : MappingPathPullback p b₀) :
    ((mappingPathFiberEquivPullback p b₀).symm q).val =
      (q.1.2, q.1.1.1.comp ⟨σ, continuous_symm⟩) := by
  rw [mappingPathFiberEquivPullback]; rfl

/-- Compatibility of `mappingPathFiberEquivPullback` with source projections. -/
@[simp, grind =] theorem snd_comp_mappingPathFiberEquivPullback (p : C(E, B)) (b₀ : B) :
    (MappingPathPullback.snd p b₀).comp (mappingPathFiberEquivPullback p b₀ :
      C(MappingPathFiber p b₀, MappingPathPullback p b₀)) = MappingPathFiber.proj p b₀ := by
  ext q; rw [ContinuousMap.comp_apply, MappingPathPullback.snd_apply]; simp

/-- Compatibility of `(mappingPathFiberEquivPullback p b₀).symm` with source projections. -/
@[simp, grind =] theorem proj_comp_mappingPathFiberEquivPullback_symm (p : C(E, B)) (b₀ : B) :
    (MappingPathFiber.proj p b₀).comp ((mappingPathFiberEquivPullback p b₀).symm :
      C(MappingPathPullback p b₀, MappingPathFiber p b₀)) = MappingPathPullback.snd p b₀ := by
  ext q; rw [ContinuousMap.comp_apply, MappingPathFiber.proj_apply]; simp

/-- `mappingPathFiberEquivPullback` preserves canonical basepoints. -/
@[simp, grind =] theorem mappingPathFiberEquivPullback_basepoint {e₀ : E} {b₀ : B}
    (p : C(E, B)) (hp : p e₀ = b₀) :
    mappingPathFiberEquivPullback p b₀ (MappingPathFiber.basepoint p hp) =
      MappingPathPullback.basepoint p hp := by
  have hval := MappingPathFiber.basepoint_val p hp
  apply MappingPathPullback.ext
  · ext t
    calc ((mappingPathFiberEquivPullback p b₀ (MappingPathFiber.basepoint p hp)).val.1.1) t
        = (MappingPathFiber.basepoint p hp).val.2 (σ t) := by
            rw [mappingPathFiberEquivPullback_apply_val]; rfl
      _ = b₀ := congrArg (fun x : E × C(I, B) ↦ x.2 (σ t)) hval
      _ = (MappingPathPullback.basepoint p hp).val.1.1 t := by
            rw [MappingPathPullback.basepoint_val, BasedPathSpace.basepoint_apply]
  · calc (mappingPathFiberEquivPullback p b₀ (MappingPathFiber.basepoint p hp)).val.2
        = (MappingPathFiber.basepoint p hp).val.1 := by rw [mappingPathFiberEquivPullback_apply_val]
      _ = e₀ := congrArg Prod.fst hval
      _ = (MappingPathPullback.basepoint p hp).val.2 := by rw [MappingPathPullback.basepoint_val]

/-- `(mappingPathFiberEquivPullback p b₀).symm` preserves canonical basepoints. -/
@[simp, grind =] theorem mappingPathFiberEquivPullback_symm_basepoint {e₀ : E} {b₀ : B}
    (p : C(E, B)) (hp : p e₀ = b₀) :
    (mappingPathFiberEquivPullback p b₀).symm (MappingPathPullback.basepoint p hp) =
      MappingPathFiber.basepoint p hp :=
  (congrArg (mappingPathFiberEquivPullback p b₀).symm
    (mappingPathFiberEquivPullback_basepoint p hp)).symm.trans
    ((mappingPathFiberEquivPullback p b₀).left_inv _)

/-- Pointed homotopy equivalence `MappingPathPullback p b₀ ≃_* MappingPathFiber p b₀`. -/
def MappingPathPullback.pointedHomotopyEquivMappingPathFiber {e₀ : E} {b₀ : B}
    (p : C(E, B)) (hp : p e₀ = b₀) :
    PointedHomotopyEquiv (MappingPathPullback p b₀) (MappingPathPullback.basepoint p hp)
      (MappingPathFiber p b₀) (MappingPathFiber.basepoint p hp) where
  toFun := (mappingPathFiberEquivPullback p b₀).symm
  map_basepoint_toFun := mappingPathFiberEquivPullback_symm_basepoint p hp
  invFun := mappingPathFiberEquivPullback p b₀
  map_basepoint_invFun := mappingPathFiberEquivPullback_basepoint p hp
  left_inv := by
    have h : ((mappingPathFiberEquivPullback p b₀ :
        C(MappingPathFiber p b₀, MappingPathPullback p b₀)).comp
        ((mappingPathFiberEquivPullback p b₀).symm :
          C(MappingPathPullback p b₀, MappingPathFiber p b₀))) = ContinuousMap.id _ :=
      ContinuousMap.ext (mappingPathFiberEquivPullback p b₀).apply_symm_apply
    rw [h]; exact ContinuousMap.HomotopicRel.refl _
  right_inv := by
    have h : (((mappingPathFiberEquivPullback p b₀).symm :
        C(MappingPathPullback p b₀, MappingPathFiber p b₀)).comp
        (mappingPathFiberEquivPullback p b₀ :
          C(MappingPathFiber p b₀, MappingPathPullback p b₀))) = ContinuousMap.id _ :=
      ContinuousMap.ext (mappingPathFiberEquivPullback p b₀).symm_apply_apply
    rw [h]; exact ContinuousMap.HomotopicRel.refl _

/-- Forward map of `MappingPathPullback.pointedHomotopyEquivMappingPathFiber`. -/
@[simp, grind =] theorem MappingPathPullback.pointedHomotopyEquivMappingPathFiber_toFun
    {e₀ : E} {b₀ : B} (p : C(E, B)) (hp : p e₀ = b₀) :
    (MappingPathPullback.pointedHomotopyEquivMappingPathFiber p hp).toFun =
      (mappingPathFiberEquivPullback p b₀).symm := by
  rw [MappingPathPullback.pointedHomotopyEquivMappingPathFiber]

/-- Inverse map of `MappingPathPullback.pointedHomotopyEquivMappingPathFiber`. -/
@[simp, grind =] theorem MappingPathPullback.pointedHomotopyEquivMappingPathFiber_invFun
    {e₀ : E} {b₀ : B} (p : C(E, B)) (hp : p e₀ = b₀) :
    (MappingPathPullback.pointedHomotopyEquivMappingPathFiber p hp).invFun =
      mappingPathFiberEquivPullback p b₀ := by
  rw [MappingPathPullback.pointedHomotopyEquivMappingPathFiber]

end MappingPathPullback

section HomotopyPullbackBridge
variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-- Explicit homeomorphism `MappingPathPullback p b₀ ≃ₜ HomotopyPullback (.const PUnit b₀) p`. -/
def MappingPathPullback.homeomorphHomotopyPullback (p : C(E, B)) (b₀ : B) :
    MappingPathPullback p b₀ ≃ₜ _root_.HomotopyPullback (ContinuousMap.const PUnit.{v + 1} b₀) p
    where
  toFun q := ⟨(PUnit.unit, q.1.2, q.1.1.1), q.1.1.2, q.2⟩
  invFun r := ⟨(⟨r.1.2.2, r.2.1⟩, r.1.2.1), r.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_const.prodMk (continuous_subtype_val.snd.prodMk
    (continuous_subtype_val.comp continuous_subtype_val.fst))).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.snd.snd.subtype_mk _).prodMk
      continuous_subtype_val.snd.fst).subtype_mk _

/-- Underlying triple of `MappingPathPullback.homeomorphHomotopyPullback`. -/
@[simp, grind =] theorem MappingPathPullback.homeomorphHomotopyPullback_val (p : C(E, B))
    (b₀ : B) (q : MappingPathPullback p b₀) :
    (MappingPathPullback.homeomorphHomotopyPullback p b₀ q).val =
      (PUnit.unit, q.1.2, q.1.1.1) := by rw [MappingPathPullback.homeomorphHomotopyPullback]; rfl

/-- `HomotopyPullback.snd` agrees with `MappingPathPullback.snd` along
`homeomorphHomotopyPullback`. -/
@[simp, grind =] theorem MappingPathPullback.snd_comp_homeomorphHomotopyPullback (p : C(E, B))
    (b₀ : B) :
    (_root_.HomotopyPullback.snd (ContinuousMap.const PUnit.{v + 1} b₀) p).comp
      (MappingPathPullback.homeomorphHomotopyPullback p b₀ :
        C(MappingPathPullback p b₀,
          _root_.HomotopyPullback (ContinuousMap.const PUnit.{v + 1} b₀) p)) =
      MappingPathPullback.snd p b₀ := by
  ext q
  rw [ContinuousMap.comp_apply, ContinuousMap.coe_ofClass, _root_.HomotopyPullback.snd_apply,
    MappingPathPullback.snd_apply, MappingPathPullback.homeomorphHomotopyPullback_val]

end HomotopyPullbackBridge
end TauCeti

/-! ### 2. Free and pointed loop-group monodromy actions -/

namespace ContinuousMap

section FreeLoopOperations
variable {W B B' : Type*} [TopologicalSpace W] [TopologicalSpace B] [TopologicalSpace B']
  {b₀ : B} {b₀' : B'}

/-- Pointwise loop concatenation `(u ⬝ v)(w) = u(w) ⬝ v(w)` on `C(W, Ω B b₀)`. -/
def loopTrans (u v : C(W, Ω B b₀)) : C(W, Ω B b₀) :=
  ⟨fun w ↦ (u w).trans (v w), u.continuous.path_trans v.continuous⟩

/-- Evaluation of `ContinuousMap.loopTrans`. -/
@[simp, grind =] theorem loopTrans_apply (u v : C(W, Ω B b₀)) (w : W) :
    loopTrans u v w = (u w).trans (v w) := by rw [loopTrans]; rfl

/-- Pointwise loop reversal `(u⁻¹)(w) = (u(w))⁻¹` on `C(W, Ω B b₀)`. -/
def loopSymm (u : C(W, Ω B b₀)) : C(W, Ω B b₀) :=
  ⟨fun w ↦ (u w).symm, Path.continuous_symm.comp u.continuous⟩

/-- Evaluation of `ContinuousMap.loopSymm`. -/
@[simp, grind =] theorem loopSymm_apply (u : C(W, Ω B b₀)) (w : W) :
    loopSymm u w = (u w).symm := by rw [loopSymm]; rfl

/-- Postcomposition along `f.loopMap hf` distributes over `ContinuousMap.loopTrans`. -/
@[simp, grind =] theorem comp_loopMap_loopTrans (f : C(B, B')) (hf : f b₀ = b₀')
    (u v : C(W, Ω B b₀)) :
    (f.loopMap hf).comp (loopTrans u v) =
      loopTrans ((f.loopMap hf).comp u) ((f.loopMap hf).comp v) := by ext w t; simp

end FreeLoopOperations

namespace FreeHomotopySet

section FreeLoopGroup
variable {V W B B' : Type*} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace B]
  [TopologicalSpace B'] {b₀ : B} {b₀' : B'}

/-- Pointwise loop concatenation preserves free homotopy. -/
theorem loopTrans_homotopic {u₁ u₂ v₁ v₂ : C(W, Ω B b₀)}
    (hu : u₁.Homotopic u₂) (hv : v₁.Homotopic v₂) :
    (loopTrans u₁ v₁).Homotopic (loopTrans u₂ v₂) := by
  obtain ⟨Fu⟩ := hu; obtain ⟨Fv⟩ := hv
  exact ⟨{ toFun sw := (Fu sw).trans (Fv sw)
           continuous_toFun := Fu.continuous.path_trans Fv.continuous
           map_zero_left w := by simp, map_one_left w := by simp }⟩

/-- Pointwise loop reversal preserves free homotopy. -/
theorem loopSymm_homotopic {u₁ u₂ : C(W, Ω B b₀)} (hu : u₁.Homotopic u₂) :
    (loopSymm u₁).Homotopic (loopSymm u₂) := by
  obtain ⟨Fu⟩ := hu
  exact ⟨{ toFun sw := (Fu sw).symm, continuous_toFun := Path.continuous_symm.comp Fu.continuous
           map_zero_left w := by simp, map_one_left w := by simp }⟩

/-- Pointwise loop concatenation descended to `[W, Ω B]`. -/
def loopMul (a b : FreeHomotopySet W (Ω B b₀)) : FreeHomotopySet W (Ω B b₀) :=
  Quotient.map₂ (sa := freeHomotopySetoid W (Ω B b₀)) (sb := freeHomotopySetoid W (Ω B b₀))
    (sc := freeHomotopySetoid W (Ω B b₀)) loopTrans
    (fun _ _ hu _ _ hv ↦ loopTrans_homotopic hu hv) a b

/-- Pointwise loop reversal descended to `[W, Ω B]`. -/
def loopInv (a : FreeHomotopySet W (Ω B b₀)) : FreeHomotopySet W (Ω B b₀) :=
  Quotient.map (sa := freeHomotopySetoid W (Ω B b₀)) (sb := freeHomotopySetoid W (Ω B b₀))
    loopSymm (fun _ _ hu ↦ loopSymm_homotopic hu) a

/-- Group multiplication on `[W, Ω B]` induced by pointwise loop concatenation. -/
@[expose, instance_reducible] def instMulLoop : Mul (FreeHomotopySet W (Ω B b₀)) := ⟨loopMul⟩
attribute [instance] instMulLoop

/-- Group identity `1 = [const (refl b₀)]` on `[W, Ω B]`. -/
@[expose, instance_reducible] def instOneLoop : One (FreeHomotopySet W (Ω B b₀)) :=
  ⟨mk (ContinuousMap.const W (Path.refl b₀))⟩
attribute [instance] instOneLoop

/-- Group inversion on `[W, Ω B]` induced by pointwise loop reversal. -/
@[expose, instance_reducible] def instInvLoop : Inv (FreeHomotopySet W (Ω B b₀)) := ⟨loopInv⟩
attribute [instance] instInvLoop

/-- The identity element `1` of `FreeHomotopySet W (Ω B b₀)`. -/
theorem one_loop_def :
    (1 : FreeHomotopySet W (Ω B b₀)) = mk (ContinuousMap.const W (Path.refl b₀)) := rfl

/-- Multiplication of classes in `FreeHomotopySet W (Ω B b₀)` via `ContinuousMap.loopTrans`. -/
@[simp, grind =] theorem mk_mul_mk_loop (u v : C(W, Ω B b₀)) :
    mk u * mk v = mk (loopTrans u v) := by change loopMul (mk u) (mk v) = _; rw [loopMul]; rfl

/-- Inversion of a class in `FreeHomotopySet W (Ω B b₀)` via `ContinuousMap.loopSymm`. -/
@[simp, grind =] theorem inv_mk_loop (u : C(W, Ω B b₀)) : (mk u)⁻¹ = mk (loopSymm u) := by
  change loopInv (mk u) = _; rw [loopInv]; rfl

/-- Group structure on `[W, Ω B]` induced by pointwise loop concatenation and reversal. -/
instance instGroupLoop : Group (FreeHomotopySet W (Ω B b₀)) where
  mul_assoc a b c := by
    induction a using ind with | h u => induction b using ind with | h v =>
    induction c using ind with | h z =>
    simp only [mk_mul_mk_loop, mk_eq_mk_iff]
    let hrep := Path.reparamHomotopy (X := B) (x := b₀) (y := b₀) transAssocPhi
      transAssocPhi.continuous (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
      (Subtype.ext Path.Homotopy.transAssocReparamAux_one)
    exact ⟨{
      toFun sw := hrep (σ sw.1, (loopTrans u (loopTrans v z)) sw.2)
      continuous_toFun := hrep.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          ((loopTrans u (loopTrans v z)).continuous.comp continuous_snd))
      map_zero_left w := by
        change hrep (σ 0, (loopTrans u (loopTrans v z)) w) = _
        rw [symm_zero, hrep.apply_one]
        exact (Path.Homotopy.trans_assoc_reparam (u w) (v w) (z w)).symm
      map_one_left w := by
        change hrep (σ 1, _) = _; rw [symm_one]; exact hrep.apply_zero _ }⟩
  one_mul a := by
    induction a using ind with | h u =>
    rw [one_loop_def, mk_mul_mk_loop, mk_eq_mk_iff]
    exact ⟨{ toFun sw := Path.delayReflLeft sw.1 (u sw.2)
             continuous_toFun := Path.continuous_delayReflLeft.comp
               (continuous_fst.prodMk (u.continuous.comp continuous_snd))
             map_zero_left w := Path.delayReflLeft_zero (u w)
             map_one_left w := Path.delayReflLeft_one (u w) }⟩
  mul_one a := by
    induction a using ind with | h u =>
    rw [one_loop_def, mk_mul_mk_loop, mk_eq_mk_iff]
    exact ⟨{ toFun sw := Path.delayReflRight sw.1 (u sw.2)
             continuous_toFun := Path.continuous_delayReflRight.comp
               (continuous_fst.prodMk (u.continuous.comp continuous_snd))
             map_zero_left w := Path.delayReflRight_zero (u w)
             map_one_left w := Path.delayReflRight_one (u w) }⟩
  inv_mul_cancel a := by
    induction a using ind with | h u =>
    rw [inv_mk_loop, mk_mul_mk_loop, one_loop_def, mk_eq_mk_iff]
    exact ⟨{ toFun sw := (Path.Homotopy.reflSymmTrans (u sw.2)).eval (σ sw.1)
             continuous_toFun := Path.continuous_uncurry_iff.1 <|
               (Path.symm_continuous_family u (Path.continuous_uncurry_iff.2 u.continuous)).comp
                 ((continuous_snd.comp continuous_fst).prodMk <| Continuous.subtype_mk
                   (Path.Homotopy.continuous_reflTransSymmAux.comp
                     ((unitInterval.continuous_symm.comp
                       (continuous_fst.comp continuous_fst)).prodMk continuous_snd)) _)
             map_zero_left w := by
               change (Path.Homotopy.reflSymmTrans (u w)).eval (σ 0) = _
               rw [symm_zero, loopTrans_apply, loopSymm_apply]
               exact (Path.Homotopy.reflSymmTrans (u w)).eval_one
             map_one_left w := by
               change (Path.Homotopy.reflSymmTrans (u w)).eval (σ 1) = _
               rw [symm_one]; exact (Path.Homotopy.reflSymmTrans (u w)).eval_zero }⟩

/-- Group homomorphism `f^* : [W, Ω B] →* [V, Ω B]` induced by precomposition along `f`. -/
def loopMapLeftHom (f : C(V, W)) :
    FreeHomotopySet W (Ω B b₀) →* FreeHomotopySet V (Ω B b₀) where
  toFun := mapLeft f
  map_one' := rfl
  map_mul' a b := by
    induction a using ind with | h u => induction b using ind with | h v =>
    rw [mk_mul_mk_loop, mapLeft_mk, mapLeft_mk, mapLeft_mk, mk_mul_mk_loop]; rfl

/-- Evaluation of `FreeHomotopySet.loopMapLeftHom`. -/
@[simp, grind =] theorem loopMapLeftHom_apply (f : C(V, W)) (a : FreeHomotopySet W (Ω B b₀)) :
    loopMapLeftHom f a = mapLeft f a := by rw [loopMapLeftHom]; rfl

/-- Group homomorphism `(Ω f)_* : [W, Ω B] →* [W, Ω B']` induced by `f : C(B, B')`. -/
def loopMapRightHom (f : C(B, B')) (hf : f b₀ = b₀') :
    FreeHomotopySet W (Ω B b₀) →* FreeHomotopySet W (Ω B' b₀') where
  toFun := mapRight (f.loopMap hf)
  map_one' := by rw [one_loop_def, mapRight_mk, one_loop_def]; congr 1; ext w t; simp
  map_mul' a b := by
    induction a using ind with | h u => induction b using ind with | h v =>
    rw [mk_mul_mk_loop, mapRight_mk, mapRight_mk, mapRight_mk, mk_mul_mk_loop,
      comp_loopMap_loopTrans]

/-- Evaluation of `FreeHomotopySet.loopMapRightHom`. -/
@[simp, grind =] theorem loopMapRightHom_apply (f : C(B, B')) (hf : f b₀ = b₀')
    (a : FreeHomotopySet W (Ω B b₀)) : loopMapRightHom f hf a = mapRight (f.loopMap hf) a := by
  rw [loopMapRightHom]; rfl

end FreeLoopGroup
end FreeHomotopySet
end ContinuousMap

namespace TauCeti

section FiberPullbackLoopAction
variable {W E B : Type*} [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace B]
  {p : C(E, B)} {b₀ : B}

/-- Interpret the path component of `q : MappingPathPullback p b₀` as `Path b₀ (p q.1.2)`. -/
def MappingPathPullback.toPath (q : MappingPathPullback p b₀) : Path b₀ (p q.1.2) :=
  (BasedPathSpace.toPath q.1.1).cast rfl (q.2.symm.trans (BasedPathSpace.endpoint_apply q.1.1).symm)

/-- Pointwise evaluation of `MappingPathPullback.toPath`. -/
@[simp, grind =] theorem MappingPathPullback.toPath_apply (q : MappingPathPullback p b₀) (t : I) :
    q.toPath t = q.1.1.1 t := by
  rw [MappingPathPullback.toPath]; exact BasedPathSpace.toPath_apply _ t

/-- Pointwise loop-monodromy action `ℓ • (w, e) = (ℓ ⬝ w, e)` on `MappingPathPullback p b₀`. -/
def fiberMonodromyPoint (ℓ : Ω B b₀) (q : MappingPathPullback p b₀) : MappingPathPullback p b₀ :=
  ⟨(⟨(ℓ.trans q.toPath).toContinuousMap, (ℓ.trans q.toPath).source⟩, q.1.2),
    (ℓ.trans q.toPath).target⟩

/-- Continuity of the monodromy map `Ω B b₀ × MappingPathPullback p b₀ → MappingPathPullback`. -/
theorem continuous_fiberMonodromyPoint :
    Continuous fun z : Ω B b₀ × MappingPathPullback p b₀ ↦ fiberMonodromyPoint z.1 z.2 := by
  have hℓ : Continuous ↿fun z : Ω B b₀ × MappingPathPullback p b₀ ↦ z.1 :=
    Path.continuous_uncurry_iff.2 continuous_fst
  have hq : Continuous ↿fun z : Ω B b₀ × MappingPathPullback p b₀ ↦ z.2.toPath :=
    (continuous_subtype_val.comp ((MappingPathPullback.fst p b₀).continuous.comp
      (continuous_snd.comp continuous_fst))).eval continuous_snd
  exact (((ContinuousMap.continuous_of_continuous_uncurry _
    (Path.trans_continuous_family _ hℓ _ hq)).subtype_mk _).prodMk
    ((MappingPathPullback.snd p b₀).continuous.comp continuous_snd)).subtype_mk _

/-- Continuous-map monodromy action `(u, g) ↦ (w ↦ (u w ⬝ g w.1, g w.2))` on maps
`C(W, MappingPathPullback p b₀)`. -/
def fiberMonodromyMap (u : C(W, Ω B b₀)) (g : C(W, MappingPathPullback p b₀)) :
    C(W, MappingPathPullback p b₀) :=
  ⟨fun w ↦ fiberMonodromyPoint (u w) (g w),
    continuous_fiberMonodromyPoint.comp (u.continuous.prodMk g.continuous)⟩

/-- Pointwise evaluation of `TauCeti.fiberMonodromyMap`. -/
@[simp, grind =] theorem fiberMonodromyMap_apply (u : C(W, Ω B b₀))
    (g : C(W, MappingPathPullback p b₀)) (w : W) :
    fiberMonodromyMap u g w = fiberMonodromyPoint (u w) (g w) := by rw [fiberMonodromyMap]; rfl

/-- `MappingPathPullback.snd` is strictly invariant under `fiberMonodromyMap`. -/
@[simp, grind =] theorem snd_comp_fiberMonodromyMap (u : C(W, Ω B b₀))
    (g : C(W, MappingPathPullback p b₀)) :
    (MappingPathPullback.snd p b₀).comp (fiberMonodromyMap u g) =
      (MappingPathPullback.snd p b₀).comp g := by ext w; simp [fiberMonodromyPoint]

private theorem liftPathHomotopicWith_pullback {S : Set W}
    {f₀ f₁ : C(W, MappingPathPullback p b₀)}
    {γ₀ γ₁ : ∀ w : W, Path b₀ (p ((MappingPathPullback.snd p b₀) (f₀ w)))}
    {hγ₀ : Continuous ↿γ₀} {hγ₁ : Continuous ↿γ₁}
    (hsnd : (MappingPathPullback.snd p b₀).comp f₁ = (MappingPathPullback.snd p b₀).comp f₀)
    (h0 : ∀ w t, γ₀ w t = (f₀ w).1.1.1 t) (h1 : ∀ w t, γ₁ w t = (f₁ w).1.1.1 t)
    (hS : ∀ w ∈ S, ∀ t, (f₀ w).1.1.1 t = b₀)
    (H : ContinuousMap.HomotopicWith (pathFamMap γ₀ hγ₀) (pathFamMap γ₁ hγ₁)
      (pathFamProp b₀ (fun w ↦ p ((MappingPathPullback.snd p b₀) (f₀ w))) S)) :
    f₀.HomotopicRel f₁ S := by
  obtain ⟨H⟩ := H
  let pathFam : I × W → C(I, B) := fun sw ↦
    ⟨fun t ↦ H (sw.1, (sw.2, t)),
      H.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩
  have hpathFam : Continuous pathFam := ContinuousMap.continuous_of_continuous_uncurry pathFam <|
    H.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  exact ⟨{
    toFun sw := ⟨(⟨pathFam sw, (H.prop sw.1).1 sw.2⟩, (f₀ sw.2).1.2), (H.prop sw.1).2.1 sw.2⟩
    continuous_toFun := ((hpathFam.subtype_mk _).prodMk
      ((MappingPathPullback.snd p b₀).continuous.comp
        (f₀.continuous.comp continuous_snd))).subtype_mk _
    map_zero_left w := MappingPathPullback.ext
      (ContinuousMap.ext fun t ↦ (H.apply_zero (w, t)).trans (h0 w t)) rfl
    map_one_left w := MappingPathPullback.ext
      (ContinuousMap.ext fun t ↦ (H.apply_one (w, t)).trans (h1 w t))
      (DFunLike.congr_fun hsnd w).symm
    prop' s w hw := MappingPathPullback.ext
      (ContinuousMap.ext fun t ↦ ((H.prop s).2.2 w hw t).trans (hS w hw t).symm) rfl }⟩

/-- Relative-homotopy congruence of `fiberMonodromyMap`. -/
theorem fiberMonodromyMap_homotopicRel {S : Set W}
    {u₁ u₂ : C(W, Ω B b₀)} {g₁ g₂ : C(W, MappingPathPullback p b₀)}
    (hu : u₁.HomotopicRel u₂ S) (hg : g₁.HomotopicRel g₂ S) :
    (fiberMonodromyMap u₁ g₁).HomotopicRel (fiberMonodromyMap u₂ g₂) S := by
  obtain ⟨Fu⟩ := hu; obtain ⟨Fg⟩ := hg
  exact ⟨{
    toFun sw := fiberMonodromyPoint (Fu sw) (Fg sw)
    continuous_toFun := continuous_fiberMonodromyPoint.comp (Fu.continuous.prodMk Fg.continuous)
    map_zero_left w := congrArg₂ fiberMonodromyPoint (Fu.apply_zero w) (Fg.apply_zero w)
    map_one_left w := congrArg₂ fiberMonodromyPoint (Fu.apply_one w) (Fg.apply_one w)
    prop' s w hw := congrArg₂ fiberMonodromyPoint (Fu.eq_fst s hw) (Fg.eq_fst s hw) }⟩

private theorem continuous_toPath_comp (g : C(W, MappingPathPullback p b₀)) :
    Continuous ↿fun w : W ↦ (g w).toPath :=
  (continuous_subtype_val.comp ((MappingPathPullback.fst p b₀).continuous.comp
    (g.continuous.comp continuous_fst))).eval continuous_snd

private theorem fiberMonodromyMap_one_homotopicRel {S : Set W}
    (g : C(W, MappingPathPullback p b₀))
    (hgS : ∀ w ∈ S, (g w).1.1 = BasedPathSpace.basepoint B b₀) :
    (fiberMonodromyMap (ContinuousMap.const W (Path.refl b₀)) g).HomotopicRel g S := by
  have hg := continuous_toPath_comp g
  have hS : ∀ w ∈ S, ∀ t, (g w).toPath t = b₀ := fun w hw t ↦ by
    change (g w).1.1.1 t = b₀; rw [hgS w hw, BasedPathSpace.basepoint_apply]
  have hdl : Continuous fun q : (I × W) × I ↦ Path.delayReflLeft q.1.1 (g q.1.2).toPath q.2 :=
    Path.delayReflLeft_continuous_family (fun q : I × W ↦ (g q.2).toPath)
      (hg.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)) ContinuousMap.fst
  exact ⟨{
    toFun sw := ⟨(⟨(Path.delayReflLeft sw.1 (g sw.2).toPath).toContinuousMap,
      (Path.delayReflLeft sw.1 (g sw.2).toPath).source⟩, (g sw.2).1.2),
      (Path.delayReflLeft sw.1 (g sw.2).toPath).target⟩
    continuous_toFun := (((ContinuousMap.continuous_of_continuous_uncurry
      (fun sw : I × W ↦ (Path.delayReflLeft sw.1 (g sw.2).toPath).toContinuousMap)
      hdl).subtype_mk _).prodMk ((MappingPathPullback.snd p b₀).continuous.comp
        (g.continuous.comp continuous_snd))).subtype_mk _
    map_zero_left w := MappingPathPullback.ext
      (ContinuousMap.ext fun t ↦ congrArg (· t) (Path.delayReflLeft_zero (g w).toPath)) rfl
    map_one_left w := MappingPathPullback.ext
      (ContinuousMap.ext fun t ↦ congrArg (· t) (Path.delayReflLeft_one (g w).toPath)) rfl
    prop' s w hw := MappingPathPullback.ext (ContinuousMap.ext fun t ↦ by
      change (g w).toPath _ = ((Path.refl b₀).trans (g w).toPath) t
      rw [hS w hw, Path.trans_apply]; split_ifs <;> [rfl; exact (hS w hw _).symm]) rfl }⟩

private theorem fiberMonodromyMap_mul_homotopicRel {S : Set W}
    (u v : C(W, Ω B b₀)) (g : C(W, MappingPathPullback p b₀))
    (huS : ∀ w ∈ S, u w = Path.refl b₀) (hvS : ∀ w ∈ S, v w = Path.refl b₀)
    (hgS : ∀ w ∈ S, (g w).1.1 = BasedPathSpace.basepoint B b₀) :
    (fiberMonodromyMap (ContinuousMap.loopTrans u v) g).HomotopicRel
      (fiberMonodromyMap u (fiberMonodromyMap v g)) S := by
  have hu : Continuous ↿fun w : W ↦ u w := Path.continuous_uncurry_iff.2 u.continuous
  have hv : Continuous ↿fun w : W ↦ v w := Path.continuous_uncurry_iff.2 v.continuous
  have hg := continuous_toPath_comp g
  refine liftPathHomotopicWith_pullback (S := S)
    (f₀ := fiberMonodromyMap (ContinuousMap.loopTrans u v) g)
    (f₁ := fiberMonodromyMap u (fiberMonodromyMap v g))
    (γ₀ := fun w ↦ ((u w).trans (v w)).trans (g w).toPath)
    (γ₁ := fun w ↦ (u w).trans ((v w).trans (g w).toPath))
    (hγ₀ := Path.trans_continuous_family _ (Path.trans_continuous_family _ hu _ hv) _ hg)
    (hγ₁ := Path.trans_continuous_family _ hu _ (Path.trans_continuous_family _ hv _ hg))
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun w hw t ↦ by
      change (((u w).trans (v w)).trans (g w).toPath) t = b₀
      rw [huS w hw, hvS w hw, Path.trans_apply]; split_ifs
      · simp
      · change (g w).1.1.1 _ = b₀; rw [hgS w hw, BasedPathSpace.basepoint_apply])
    (pathFam_trans_assoc_homotopicWith (fun w ↦ u w) hu (fun w ↦ v w) hv
      (fun w ↦ (g w).toPath) hg fun w hw ↦
        ⟨fun t ↦ by rw [huS w hw]; rfl, fun t ↦ by rw [hvS w hw]; rfl,
          fun t ↦ by change (g w).1.1.1 t = b₀; rw [hgS w hw, BasedPathSpace.basepoint_apply]⟩)

/-- Free-homotopy monodromy action `[W, Ω B] × [W, MappingPathPullback p b₀] →
[W, MappingPathPullback p b₀]`. -/
def fiberMonodromyAct (a : ContinuousMap.FreeHomotopySet W (Ω B b₀))
    (g : ContinuousMap.FreeHomotopySet W (MappingPathPullback p b₀)) :
    ContinuousMap.FreeHomotopySet W (MappingPathPullback p b₀) :=
  Quotient.map₂ (sa := ContinuousMap.freeHomotopySetoid W (Ω B b₀))
    (sb := ContinuousMap.freeHomotopySetoid W (MappingPathPullback p b₀))
    (sc := ContinuousMap.freeHomotopySetoid W (MappingPathPullback p b₀))
    fiberMonodromyMap
    (fun _ _ hu _ _ hg ↦ homotopicRel_empty_iff.1 <| fiberMonodromyMap_homotopicRel
      (homotopicRel_empty_iff.2 hu) (homotopicRel_empty_iff.2 hg)) a g

end FiberPullbackLoopAction
end TauCeti

namespace ContinuousMap.FreeHomotopySet

section FreeFiberMonodromy
variable {V W E B : Type*} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace E]
  [TopologicalSpace B] {p : C(E, B)} {b₀ : B}

/-- Scalar multiplication of `[W, Ω B]` on `[W, MappingPathPullback p b₀]`. -/
@[expose, instance_reducible] def instSMulLoopMappingPathPullback :
    SMul (FreeHomotopySet W (Ω B b₀)) (FreeHomotopySet W (TauCeti.MappingPathPullback p b₀)) :=
  ⟨TauCeti.fiberMonodromyAct⟩
attribute [instance] instSMulLoopMappingPathPullback

/-- Representative formula for the monodromy action on
`FreeHomotopySet W (MappingPathPullback p b₀)`. -/
@[simp, grind =] theorem smul_mk (u : C(W, Ω B b₀))
    (g : C(W, TauCeti.MappingPathPullback p b₀)) :
    mk u • mk g = mk (TauCeti.fiberMonodromyMap u g) := by
  change TauCeti.fiberMonodromyAct (mk u) (mk g) = _; rw [TauCeti.fiberMonodromyAct]; rfl

/-- Left `MulAction` of `[W, Ω B]` on `[W, MappingPathPullback p b₀]`. -/
instance instMulActionMappingPathPullback :
    MulAction (FreeHomotopySet W (Ω B b₀))
      (FreeHomotopySet W (TauCeti.MappingPathPullback p b₀)) where
  one_smul g := by
    induction g using ind with | h g =>
    rw [one_loop_def, smul_mk, mk_eq_mk_iff]
    exact homotopicRel_empty_iff.1 <|
      TauCeti.fiberMonodromyMap_one_homotopicRel g (fun _ h ↦ False.elim h)
  mul_smul a b g := by
    induction a using ind with | h u => induction b using ind with | h v =>
    induction g using ind with | h g =>
    rw [mk_mul_mk_loop, smul_mk, smul_mk, smul_mk, mk_eq_mk_iff]
    exact homotopicRel_empty_iff.1 <|
      TauCeti.fiberMonodromyMap_mul_homotopicRel u v g
        (fun _ h ↦ False.elim h) (fun _ h ↦ False.elim h) (fun _ h ↦ False.elim h)

/-- Naturality of the free monodromy action under domain precomposition `mapLeft`. -/
theorem mapLeft_smul (f : C(V, W)) (ε : FreeHomotopySet W (Ω B b₀))
    (g : FreeHomotopySet W (TauCeti.MappingPathPullback p b₀)) :
    mapLeft f (ε • g) = mapLeft f ε • mapLeft f g := by
  induction ε using ind with | h u => induction g using ind with | h g =>
  rw [smul_mk, mapLeft_mk, mapLeft_mk, mapLeft_mk, smul_mk]; rfl

/-- Invariance of `MappingPathPullback.snd` under the free monodromy action. -/
@[simp, grind =] theorem mapRight_snd_smul (ε : FreeHomotopySet W (Ω B b₀))
    (g : FreeHomotopySet W (TauCeti.MappingPathPullback p b₀)) :
    mapRight (TauCeti.MappingPathPullback.snd p b₀) (ε • g) =
      mapRight (TauCeti.MappingPathPullback.snd p b₀) g := by
  induction ε using ind with | h u => induction g using ind with | h g =>
  rw [smul_mk, mapRight_mk, mapRight_mk, TauCeti.snd_comp_fiberMonodromyMap]

end FreeFiberMonodromy
end ContinuousMap.FreeHomotopySet

namespace TauCeti

namespace BasedMap

section PointedFiberActionMaps
variable {W E B : Type*} [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace B]
  {w₀ : W} {p : C(E, B)} {b₀ : B} {e₀ : E}

/-- Pointed monodromy action `(u, g) ↦ (w ↦ (u w ⬝ g w.1, g w.2))` on based maps into
`MappingPathPullback p b₀`. -/
def fiberMonodromyMap (p : C(E, B)) (hp : p e₀ = b₀)
    (u : BasedMap W (Ω B b₀) w₀ (Path.refl b₀))
    (g : BasedMap W (MappingPathPullback p b₀) w₀ (MappingPathPullback.basepoint p hp)) :
    BasedMap W (MappingPathPullback p b₀) w₀ (MappingPathPullback.basepoint p hp) :=
  ⟨TauCeti.fiberMonodromyMap u.1 g.1,
    MappingPathPullback.ext (ContinuousMap.ext fun t ↦ by
      change ((u.1 w₀).trans (g.1 w₀).toPath) t = b₀
      rw [Path.trans_apply]; split_ifs
      · change u.1 w₀ _ = b₀; rw [u.2]; rfl
      · change (g.1 w₀).1.1.1 _ = b₀; rw [g.2]; rfl)
      (congrArg (MappingPathPullback.snd p b₀) g.2)⟩

/-- Pointwise evaluation of `BasedMap.fiberMonodromyMap`. -/
@[simp, grind =] theorem fiberMonodromyMap_apply (p : C(E, B)) (hp : p e₀ = b₀)
    (u : BasedMap W (Ω B b₀) w₀ (Path.refl b₀))
    (g : BasedMap W (MappingPathPullback p b₀) w₀ (MappingPathPullback.basepoint p hp)) (w : W) :
    (BasedMap.fiberMonodromyMap p hp u g).1 w = fiberMonodromyPoint (u.1 w) (g.1 w) := by
  rw [BasedMap.fiberMonodromyMap]; exact TauCeti.fiberMonodromyMap_apply u.1 g.1 w

private def loopActFiberPath (ℓ : Ω B b₀) (q : MappingPathFiber p b₀) : Path (p q.1.1) b₀ :=
  (⟨q.1.2, q.2.1, q.2.2⟩ : Path (p q.1.1) b₀).trans ℓ.symm

/-- Pointwise monodromy action `(ℓ, (e, γ)) ↦ (e, γ ⬝ ℓ⁻¹)` on `MappingPathFiber p b₀`. -/
def loopActMappingPathFiber (ℓ : Ω B b₀) (q : MappingPathFiber p b₀) : MappingPathFiber p b₀ :=
  ⟨(q.1.1, (loopActFiberPath ℓ q).toContinuousMap),
    (loopActFiberPath ℓ q).source, (loopActFiberPath ℓ q).target⟩

/-- Continuity of `loopActMappingPathFiber`. -/
theorem continuous_loopActMappingPathFiber :
    Continuous fun z : Ω B b₀ × MappingPathFiber p b₀ ↦ loopActMappingPathFiber z.1 z.2 := by
  have hq : Continuous ↿fun z : Ω B b₀ × MappingPathFiber p b₀ ↦
      (⟨z.2.1.2, z.2.2.1, z.2.2.2⟩ : Path (p z.2.1.1) b₀) :=
    (continuous_subtype_val.snd.comp (continuous_snd.comp continuous_fst)).eval continuous_snd
  have hℓ : Continuous ↿fun z : Ω B b₀ × MappingPathFiber p b₀ ↦ z.1.symm :=
    Path.symm_continuous_family (fun z : Ω B b₀ × MappingPathFiber p b₀ ↦ z.1)
      (Path.continuous_uncurry_iff.2 continuous_fst)
  exact ((continuous_subtype_val.fst.comp continuous_snd).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry
      (fun z : Ω B b₀ × MappingPathFiber p b₀ ↦ (loopActFiberPath z.1 z.2).toContinuousMap)
      (Path.trans_continuous_family _ hq _ hℓ))).subtype_mk _

private theorem mappingPathFiberEquivPullback_symm_act (ℓ : Ω B b₀)
    (q : MappingPathPullback p b₀) :
    (mappingPathFiberEquivPullback p b₀).symm (fiberMonodromyPoint ℓ q) =
      loopActMappingPathFiber ℓ ((mappingPathFiberEquivPullback p b₀).symm q) := by
  apply Subtype.ext; rw [mappingPathFiberEquivPullback_symm_apply_val]
  exact Prod.ext rfl (ContinuousMap.ext fun t ↦ congrArg (· t) (Path.trans_symm ℓ q.toPath))

/-- Pointwise monodromy action `(u, g) ↦ (w ↦ (g w.1, g w.2 ⬝ (u w)⁻¹))` on based maps into
`MappingPathFiber p b₀`. -/
def mappingPathFiberAct (p : C(E, B)) (hp : p e₀ = b₀)
    (u : BasedMap W (Ω B b₀) w₀ (Path.refl b₀))
    (g : BasedMap W (MappingPathFiber p b₀) w₀ (MappingPathFiber.basepoint p hp)) :
    BasedMap W (MappingPathFiber p b₀) w₀ (MappingPathFiber.basepoint p hp) :=
  ⟨⟨fun w ↦ loopActMappingPathFiber (u.1 w) (g.1 w),
      continuous_loopActMappingPathFiber.comp (u.1.continuous.prodMk g.1.continuous)⟩,
    Subtype.ext <| by
      rw [MappingPathFiber.basepoint_val]
      refine Prod.ext (by change (g.1 w₀).1.1 = e₀; rw [g.2, MappingPathFiber.basepoint_val])
        (ContinuousMap.ext fun t ↦ ?_)
      change (loopActFiberPath (u.1 w₀) (g.1 w₀)) t = b₀
      rw [loopActFiberPath, Path.trans_apply]; split_ifs
      · change (g.1 w₀).1.2 _ = b₀; rw [g.2, MappingPathFiber.basepoint_val]; rfl
      · rw [u.2]; rfl⟩

/-- Underlying `(E × C(I, B))` pair of `BasedMap.mappingPathFiberAct p hp u g` at `w : W`. -/
@[simp, grind =] theorem mappingPathFiberAct_val (p : C(E, B)) (hp : p e₀ = b₀)
    (u : BasedMap W (Ω B b₀) w₀ (Path.refl b₀))
    (g : BasedMap W (MappingPathFiber p b₀) w₀ (MappingPathFiber.basepoint p hp)) (w : W) :
    ((mappingPathFiberAct p hp u g).1 w).val =
      ((g.1 w).1.1, ((⟨(g.1 w).1.2, (g.1 w).2.1, (g.1 w).2.2⟩ :
        Path (p (g.1 w).1.1) b₀).trans (u.1 w).symm).toContinuousMap) := by
  rw [mappingPathFiberAct]; rfl

end PointedFiberActionMaps
end BasedMap

namespace PointedHomotopySet

section PointedFiberMonodromy
variable {V W E B : Type*} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace E]
  [TopologicalSpace B] {v₀ : V} {w₀ : W} {p : C(E, B)} {b₀ : B} {e₀ : E}

/-- Pointed homotopy monodromy action `[W, Ω B]_* × [W, MappingPathPullback p b₀]_* →
[W, MappingPathPullback p b₀]_*`. -/
def fiberMonodromyAct (p : C(E, B)) (hp : p e₀ = b₀)
    (a : PointedHomotopySet W w₀ (Ω B b₀) (Path.refl b₀))
    (g : PointedHomotopySet W w₀ (MappingPathPullback p b₀)
      (MappingPathPullback.basepoint p hp)) :
    PointedHomotopySet W w₀ (MappingPathPullback p b₀)
      (MappingPathPullback.basepoint p hp) :=
  Quotient.map₂ (sa := pointedHomotopySetoid w₀ (Path.refl b₀))
    (sb := pointedHomotopySetoid w₀ (MappingPathPullback.basepoint p hp))
    (sc := pointedHomotopySetoid w₀ (MappingPathPullback.basepoint p hp))
    (BasedMap.fiberMonodromyMap p hp)
    (fun _ _ hu _ _ hg ↦ pointedHomotopySetoid_iff.mpr <|
      fiberMonodromyMap_homotopicRel
        (pointedHomotopySetoid_iff.mp hu) (pointedHomotopySetoid_iff.mp hg)) a g

/-- Pointed scalar multiplication of `[W, Ω B]_*` on `[W, MappingPathPullback p b₀]_*`. -/
@[expose, instance_reducible] def instSMulLoopMappingPathPullback (p : C(E, B)) (hp : p e₀ = b₀) :
    SMul (PointedHomotopySet W w₀ (Ω B b₀) (Path.refl b₀))
      (PointedHomotopySet W w₀ (MappingPathPullback p b₀)
        (MappingPathPullback.basepoint p hp)) := ⟨fiberMonodromyAct p hp⟩
attribute [instance] instSMulLoopMappingPathPullback

/-- Representative formula for the pointed monodromy action on `MappingPathPullback p b₀`. -/
@[simp, grind =] theorem smul_mk_mappingPathPullback (hp : p e₀ = b₀)
    (u : BasedMap W (Ω B b₀) w₀ (Path.refl b₀))
    (g : BasedMap W (MappingPathPullback p b₀) w₀ (MappingPathPullback.basepoint p hp)) :
    mk u • mk g = mk (BasedMap.fiberMonodromyMap p hp u g) := by
  change fiberMonodromyAct p hp (mk u) (mk g) = _
  rw [fiberMonodromyAct, mk_def, mk_def, mk_def]; rfl

/-- Left `MulAction` of `[W, Ω B]_*` on `[W, MappingPathPullback p b₀]_*`. -/
instance instMulActionLoopMappingPathPullback (hp : p e₀ = b₀) :
    MulAction (PointedHomotopySet W w₀ (Ω B b₀) (Path.refl b₀))
      (PointedHomotopySet W w₀ (MappingPathPullback p b₀)
        (MappingPathPullback.basepoint p hp)) where
  one_smul g := by
    induction g with | hmk g =>
    rw [one_loop_def, const_def, smul_mk_mappingPathPullback, mk_eq_mk_iff]
    exact fiberMonodromyMap_one_homotopicRel g.1 fun w hw ↦ by
      rw [mem_singleton_iff.mp hw, g.2, MappingPathPullback.basepoint_val]
  mul_smul a b g := by
    induction a with | hmk u => induction b with | hmk v => induction g with | hmk g =>
    rw [mk_mul_mk_loop, smul_mk_mappingPathPullback, smul_mk_mappingPathPullback,
      smul_mk_mappingPathPullback, mk_eq_mk_iff]
    have htr : (u.loopTrans v).1 = ContinuousMap.loopTrans u.1 v.1 :=
      ContinuousMap.ext fun w ↦ by rw [BasedMap.loopTrans_apply, ContinuousMap.loopTrans_apply]
    change (TauCeti.fiberMonodromyMap (u.loopTrans v).1 g.1).HomotopicRel _ {w₀}
    rw [htr]
    exact fiberMonodromyMap_mul_homotopicRel u.1 v.1 g.1
      (fun w hw ↦ by rw [mem_singleton_iff.mp hw, u.2])
      (fun w hw ↦ by rw [mem_singleton_iff.mp hw, v.2])
      (fun w hw ↦ by rw [mem_singleton_iff.mp hw, g.2, MappingPathPullback.basepoint_val])

/-- Naturality of the pointed `MappingPathPullback` monodromy action under `mapLeft`. -/
theorem mapLeft_smul_mappingPathPullback (hp : p e₀ = b₀) (f : C(V, W)) (hf : f v₀ = w₀)
    (ε : PointedHomotopySet W w₀ (Ω B b₀) (Path.refl b₀))
    (g : PointedHomotopySet W w₀ (MappingPathPullback p b₀)
      (MappingPathPullback.basepoint p hp)) :
    mapLeft f hf (ε • g) = mapLeft f hf ε • mapLeft f hf g := by
  induction ε with | hmk u => induction g with | hmk g =>
  rw [smul_mk_mappingPathPullback, mapLeft_mk, mapLeft_mk, mapLeft_mk,
    smul_mk_mappingPathPullback]
  congr 1

/-- Invariance of `MappingPathPullback.snd` under the pointed monodromy action. -/
@[simp, grind =] theorem mapRight_snd_smul (hp : p e₀ = b₀)
    (ε : PointedHomotopySet W w₀ (Ω B b₀) (Path.refl b₀))
    (g : PointedHomotopySet W w₀ (MappingPathPullback p b₀)
      (MappingPathPullback.basepoint p hp)) :
    mapRight (MappingPathPullback.snd p b₀) (MappingPathPullback.snd_basepoint p hp) (ε • g) =
      mapRight (MappingPathPullback.snd p b₀) (MappingPathPullback.snd_basepoint p hp) g := by
  induction ε with | hmk u => induction g with | hmk g =>
  rw [smul_mk_mappingPathPullback, mapRight_mk, mapRight_mk]
  congr 1; apply Subtype.ext; ext w
  rw [BasedMap.map_apply, BasedMap.map_apply, BasedMap.fiberMonodromyMap_apply]; rfl

/-- Transported monodromy action `[W, Ω B]_* × [W, MappingPathFiber p b₀]_* →
[W, MappingPathFiber p b₀]_*`. -/
def mappingPathFiberSmul (p : C(E, B)) (hp : p e₀ = b₀)
    (a : PointedHomotopySet W w₀ (Ω B b₀) (Path.refl b₀))
    (g : PointedHomotopySet W w₀ (MappingPathFiber p b₀) (MappingPathFiber.basepoint p hp)) :
    PointedHomotopySet W w₀ (MappingPathFiber p b₀) (MappingPathFiber.basepoint p hp) :=
  let φ :=
    (MappingPathPullback.pointedHomotopyEquivMappingPathFiber p hp).pointedHomotopySetCongrRight
      W w₀
  φ (a • φ.symm g)

/-- Pointed scalar multiplication of `[W, Ω B]_*` on `[W, MappingPathFiber p b₀]_*`. -/
@[expose, instance_reducible] def instSMulLoopMappingPathFiber (p : C(E, B)) (hp : p e₀ = b₀) :
    SMul (PointedHomotopySet W w₀ (Ω B b₀) (Path.refl b₀))
      (PointedHomotopySet W w₀ (MappingPathFiber p b₀) (MappingPathFiber.basepoint p hp)) :=
  ⟨mappingPathFiberSmul p hp⟩
attribute [instance] instSMulLoopMappingPathFiber

/-- Intertwining of the pointed monodromy action along `pointedHomotopyEquivMappingPathFiber`. -/
@[grind =] theorem pointedHomotopyEquivMappingPathFiber_smul (hp : p e₀ = b₀)
    (ε : PointedHomotopySet W w₀ (Ω B b₀) (Path.refl b₀))
    (g : PointedHomotopySet W w₀ (MappingPathPullback p b₀)
      (MappingPathPullback.basepoint p hp)) :
    (MappingPathPullback.pointedHomotopyEquivMappingPathFiber p hp).pointedHomotopySetCongrRight
        W w₀ (ε • g) =
      ε • ((MappingPathPullback.pointedHomotopyEquivMappingPathFiber p hp
        ).pointedHomotopySetCongrRight W w₀ g) := by
  change _ = mappingPathFiberSmul p hp ε _
  dsimp only [mappingPathFiberSmul]; rw [Equiv.symm_apply_apply]

/-- Representative formula for the pointed monodromy action on `MappingPathFiber p b₀`. -/
@[simp, grind =] theorem smul_mk_mappingPathFiber (hp : p e₀ = b₀)
    (u : BasedMap W (Ω B b₀) w₀ (Path.refl b₀))
    (g : BasedMap W (MappingPathFiber p b₀) w₀ (MappingPathFiber.basepoint p hp)) :
    mk u • mk g = mk (BasedMap.mappingPathFiberAct p hp u g) := by
  change mappingPathFiberSmul p hp (mk u) (mk g) = _
  dsimp only [mappingPathFiberSmul]
  rw [PointedHomotopyEquiv.pointedHomotopySetCongrRight_symm_apply, mapRight_mk,
    smul_mk_mappingPathPullback, PointedHomotopyEquiv.pointedHomotopySetCongrRight_apply,
    mapRight_mk]
  congr 1; apply Subtype.ext; apply ContinuousMap.ext; intro w
  rw [BasedMap.map_apply, BasedMap.fiberMonodromyMap_apply, BasedMap.map_apply,
    MappingPathPullback.pointedHomotopyEquivMappingPathFiber_toFun,
    MappingPathPullback.pointedHomotopyEquivMappingPathFiber_invFun]
  change (mappingPathFiberEquivPullback p b₀).symm
      (fiberMonodromyPoint (u.1 w) (mappingPathFiberEquivPullback p b₀ (g.1 w))) =
    BasedMap.loopActMappingPathFiber (u.1 w) (g.1 w)
  rw [BasedMap.mappingPathFiberEquivPullback_symm_act,
    (mappingPathFiberEquivPullback p b₀).symm_apply_apply]

/-- Left `MulAction` of `[W, Ω B]_*` on `[W, MappingPathFiber p b₀]_*`. -/
instance instMulActionLoopMappingPathFiber (hp : p e₀ = b₀) :
    MulAction (PointedHomotopySet W w₀ (Ω B b₀) (Path.refl b₀))
      (PointedHomotopySet W w₀ (MappingPathFiber p b₀) (MappingPathFiber.basepoint p hp)) where
  one_smul g := by
    change mappingPathFiberSmul p hp 1 g = g
    dsimp only [mappingPathFiberSmul]; rw [one_smul, Equiv.apply_symm_apply]
  mul_smul a b g := by
    change mappingPathFiberSmul p hp (a * b) g =
      mappingPathFiberSmul p hp a (mappingPathFiberSmul p hp b g)
    dsimp only [mappingPathFiberSmul]; rw [Equiv.symm_apply_apply, mul_smul]

/-- Naturality of the pointed `MappingPathFiber` monodromy action under `mapLeft`. -/
theorem mapLeft_smul (hp : p e₀ = b₀) (f : C(V, W)) (hf : f v₀ = w₀)
    (ε : PointedHomotopySet W w₀ (Ω B b₀) (Path.refl b₀))
    (g : PointedHomotopySet W w₀ (MappingPathFiber p b₀) (MappingPathFiber.basepoint p hp)) :
    mapLeft f hf (ε • g) = mapLeft f hf ε • mapLeft f hf g := by
  induction ε with | hmk u => induction g with | hmk g =>
  rw [smul_mk_mappingPathFiber, mapLeft_mk, mapLeft_mk, mapLeft_mk, smul_mk_mappingPathFiber]
  congr 1

/-- Invariance of `MappingPathFiber.proj` under the pointed monodromy action. -/
@[simp, grind =] theorem mapRight_proj_smul (hp : p e₀ = b₀)
    (ε : PointedHomotopySet W w₀ (Ω B b₀) (Path.refl b₀))
    (g : PointedHomotopySet W w₀ (MappingPathFiber p b₀) (MappingPathFiber.basepoint p hp)) :
    mapRight (MappingPathFiber.proj p b₀) (MappingPathFiber.proj_basepoint p hp) (ε • g) =
      mapRight (MappingPathFiber.proj p b₀) (MappingPathFiber.proj_basepoint p hp) g := by
  induction ε with | hmk u => induction g with | hmk g =>
  rw [smul_mk_mappingPathFiber, mapRight_mk, mapRight_mk]
  congr 1; apply Subtype.ext; ext w
  rw [BasedMap.map_apply, BasedMap.map_apply, MappingPathFiber.proj_apply,
    MappingPathFiber.proj_apply, BasedMap.mappingPathFiberAct_val]

end PointedFiberMonodromy
end PointedHomotopySet
end TauCeti

/-! ### 3. Barratt--Puppe orbit exactness and Hurewicz ordinary-fiber corollary -/

section OrbitExactness
open TauCeti

private theorem mappingPathPullback_orbit_homotopicRel {W E B : Type*} [TopologicalSpace W]
    [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)} {b₀ : B} {S : Set W}
    (g₁ g₂ : C(W, MappingPathPullback p b₀))
    (H : ContinuousMap.HomotopyRel ((MappingPathPullback.snd p b₀).comp g₁)
      ((MappingPathPullback.snd p b₀).comp g₂) S)
    (hS : ∀ w ∈ S, g₁ w = g₂ w ∧ (g₁ w).1.1 = BasedPathSpace.basepoint B b₀) :
    ∃ u : C(W, Ω B b₀), (∀ w ∈ S, u w = Path.refl b₀) ∧
      (fiberMonodromyMap u g₁).HomotopicRel g₂ S := by
  let α : ∀ w, Path b₀ (p (g₂ w).1.2) := fun w ↦ (g₂ w).toPath
  let Hw : ∀ w, Path (g₁ w).1.2 (g₂ w).1.2 := fun w ↦
    ⟨⟨fun t ↦ H (t, w), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.apply_zero w, H.apply_one w⟩
  let β : ∀ w, Path (p (g₂ w).1.2) (p (g₁ w).1.2) := fun w ↦ ((Hw w).map p.continuous).symm
  let γ : ∀ w, Path b₀ (p (g₁ w).1.2) := fun w ↦ (g₁ w).toPath
  have hα : Continuous ↿α := continuous_toPath_comp g₂
  have hγ : Continuous ↿γ := continuous_toPath_comp g₁
  have hβ : Continuous ↿β :=
    Path.symm_continuous_family (fun w ↦ (Hw w).map p.continuous)
      (p.continuous.comp (H.continuous.comp (continuous_snd.prodMk continuous_fst)))
  have hαβ : Continuous ↿fun w ↦ (α w).trans (β w) := Path.trans_continuous_family _ hα _ hβ
  let u : C(W, Ω B b₀) := ⟨fun w ↦ ((α w).trans (β w)).trans (γ w).symm,
    Path.continuous_uncurry_iff.1 <|
      Path.trans_continuous_family _ hαβ _ (Path.symm_continuous_family _ hγ)⟩
  have hConstS (w : W) (hw : w ∈ S) :
      (∀ t, γ w t = b₀) ∧ (∀ t, α w t = b₀) ∧ (∀ t, β w t = b₀) := by
    obtain ⟨hg12, hbp⟩ := hS w hw
    refine ⟨fun t ↦ by change (g₁ w).1.1.1 t = b₀; rw [hbp, BasedPathSpace.basepoint_apply],
      fun t ↦ by change (g₂ w).1.1.1 t = b₀; rw [← hg12, hbp, BasedPathSpace.basepoint_apply],
      fun t ↦ by
        change p (H (σ t, w)) = b₀; rw [H.eq_fst _ hw]
        exact (g₁ w).2.symm.trans (by rw [hbp, BasedPathSpace.basepoint_apply])⟩
  have hαβS : ∀ w ∈ S, ∀ t, ((α w).trans (β w)) t = b₀ := fun w hw t ↦ by
    obtain ⟨_, ha', hb'⟩ := hConstS w hw
    rw [Path.trans_apply]; split_ifs <;> [exact ha' _; exact hb' _]
  have huS : ∀ w ∈ S, u w = Path.refl b₀ := fun w hw ↦ by
    ext t; change (((α w).trans (β w)).trans (γ w).symm) t = b₀
    rw [Path.trans_apply]; split_ifs <;> [exact hαβS w hw _; exact (hConstS w hw).1 (σ _)]
  refine ⟨u, huS, ?_⟩
  let f3 : C(W, MappingPathPullback p b₀) :=
    ⟨fun w ↦ ⟨(⟨((α w).trans (β w)).toContinuousMap, ((α w).trans (β w)).source⟩, (g₁ w).1.2),
        ((α w).trans (β w)).target⟩,
      (((ContinuousMap.continuous_of_continuous_uncurry _ hαβ).subtype_mk _).prodMk
        ((MappingPathPullback.snd p b₀).continuous.comp g₁.continuous)).subtype_mk _⟩
  let rFam : ∀ w, Path b₀ (p (g₂ w).1.2) := fun w ↦ (α w).trans (Path.refl (p (g₂ w).1.2))
  have hrFam : Continuous ↿rFam :=
    Path.trans_continuous_family α hα (fun w ↦ Path.refl (p (g₂ w).1.2))
      (p.continuous.comp ((MappingPathPullback.snd p b₀).continuous.comp
        (g₂.continuous.comp continuous_fst)))
  let f4 : C(W, MappingPathPullback p b₀) :=
    ⟨fun w ↦ ⟨(⟨(rFam w).toContinuousMap, (rFam w).source⟩, (g₂ w).1.2), (rFam w).target⟩,
      (((ContinuousMap.continuous_of_continuous_uncurry
        (fun w ↦ (rFam w).toContinuousMap) hrFam).subtype_mk _).prodMk
        ((MappingPathPullback.snd p b₀).continuous.comp g₂.continuous)).subtype_mk _⟩
  have hp1 : Continuous fun w ↦ p ((MappingPathPullback.snd p b₀) (g₁ w)) :=
    p.continuous.comp ((MappingPathPullback.snd p b₀).continuous.comp g₁.continuous)
  have h123 : (fiberMonodromyMap u g₁).HomotopicRel f3 S :=
    liftPathHomotopicWith_pullback (S := S) (f₀ := fiberMonodromyMap u g₁) (f₁ := f3)
      rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun w hw t ↦ by
        change ((u w).trans (γ w)) t = b₀
        rw [huS w hw, Path.trans_apply]; split_ifs <;> [rfl; exact (hConstS w hw).1 _]) <|
      (pathFam_trans_assoc_homotopicWith (fun w ↦ (α w).trans (β w)) hαβ
        (fun w ↦ (γ w).symm) (Path.symm_continuous_family _ hγ) γ hγ fun w hw ↦
          ⟨hαβS w hw, fun t ↦ (hConstS w hw).1 (σ t), (hConstS w hw).1⟩).trans
      ((pathFam_reflSymmTrans_homotopicWith (fun w ↦ (α w).trans (β w)) hαβ γ hγ hp1
        fun w hw ↦ ⟨hαβS w hw, (hConstS w hw).1⟩).trans
        (pathFam_delayReflRight_homotopicWith (fun w ↦ (α w).trans (β w)) hαβ hp1 hαβS))
  let tailP : ∀ q : I × W, Path (p (g₂ q.2).1.2) (p (H q)) := fun q ↦
    ((pathTruncTail H.toContinuousMap q.1 q.2).map p.continuous).cast
      (congrArg p (H.apply_one q.2)).symm rfl
  let qSlide : ∀ q : I × W, Path b₀ (p (H q)) := fun q ↦ (α q.2).trans (tailP q)
  have hqSlide : Continuous ↿qSlide :=
    Path.trans_continuous_family (fun q : I × W ↦ α q.2)
      (hα.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      tailP (p.continuous.comp (H.continuous.comp (by fun_prop)))
  have h4 : f3.HomotopicRel f4 S := ⟨{
    toFun sw := ⟨(⟨(qSlide sw).toContinuousMap, (qSlide sw).source⟩, H sw), (qSlide sw).target⟩
    continuous_toFun := (((ContinuousMap.continuous_of_continuous_uncurry
      (fun sw : I × W ↦ (qSlide sw).toContinuousMap) hqSlide).subtype_mk _).prodMk
      H.continuous).subtype_mk _
    map_zero_left w := MappingPathPullback.ext (ContinuousMap.ext fun t ↦ by
      change ((α w).trans (tailP (0, w))) t = ((α w).trans (β w)) t
      rw [Path.trans_apply, Path.trans_apply]; split_ifs
      · rfl
      · exact congrArg (fun r : I ↦ p (H (r, w))) (congrArg σ (Subtype.ext (by simp))))
      (H.apply_zero w)
    map_one_left w := MappingPathPullback.ext (ContinuousMap.ext fun t ↦ by
      change ((α w).trans (tailP (1, w))) t = ((α w).trans (Path.refl _)) t
      rw [Path.trans_apply, Path.trans_apply]; split_ifs
      · rfl
      · exact (congrArg (fun r : I ↦ p (H (r, w)))
          ((congrArg σ (Subtype.ext (by simp))).trans symm_zero)).trans
          (congrArg p (H.apply_one w))) (H.apply_one w)
    prop' s w hw := MappingPathPullback.ext (ContinuousMap.ext fun t ↦ by
      obtain ⟨_, _, hb'⟩ := hConstS w hw
      change ((α w).trans (tailP (s, w))) t = ((α w).trans (β w)) t
      rw [Path.trans_apply, Path.trans_apply]; split_ifs
      · rfl
      · change p (pathTruncTail H.toContinuousMap s w _) = β w _
        have hs' : ∀ v : I, p (H (v, w)) = b₀ := fun v ↦ by
          rw [H.eq_fst v hw]; exact (g₁ w).2.symm.trans (by rw [(hS w hw).2]; rfl)
        exact (hs' _).trans (hb' _).symm) (H.eq_fst s hw) }⟩
  have h5 : f4.HomotopicRel g₂ S :=
    liftPathHomotopicWith_pullback (S := S) (f₀ := f4) (f₁ := g₂)
      rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun w hw t ↦ by
        obtain ⟨_, ha', _⟩ := hConstS w hw
        change ((α w).trans (Path.refl _)) t = b₀
        rw [Path.trans_apply]; split_ifs <;> [exact ha' _; exact (g₂ w).2.symm.trans (ha' 1)])
      (pathFam_delayReflRight_homotopicWith α hα
        (p.continuous.comp ((MappingPathPullback.snd p b₀).continuous.comp g₂.continuous))
        (fun w hw ↦ (hConstS w hw).2.1))
  exact h123.trans (h4.trans h5)

/-- **Barratt--Puppe orbit exactness (free setting)**: `snd_*(g₁) = snd_*(g₂)` iff `g₁, g₂` lie in
the same `[W, Ω B]`-monodromy orbit. -/
theorem ContinuousMap.FreeHomotopySet.mapRight_snd_eq_iff {W E B : Type*} [TopologicalSpace W]
    [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)} {b₀ : B}
    {g₁ g₂ : ContinuousMap.FreeHomotopySet W (MappingPathPullback p b₀)} :
    ContinuousMap.FreeHomotopySet.mapRight (MappingPathPullback.snd p b₀) g₁ =
        ContinuousMap.FreeHomotopySet.mapRight (MappingPathPullback.snd p b₀) g₂ ↔
      ∃ ε : ContinuousMap.FreeHomotopySet W (Ω B b₀), ε • g₁ = g₂ := by
  refine ⟨fun h ↦ ?_,
    fun ⟨ε, hε⟩ ↦ hε ▸ (ContinuousMap.FreeHomotopySet.mapRight_snd_smul ε g₁).symm⟩
  induction g₁ using ContinuousMap.FreeHomotopySet.ind with | h g₁ =>
  induction g₂ using ContinuousMap.FreeHomotopySet.ind with | h g₂ =>
  rw [ContinuousMap.FreeHomotopySet.mapRight_mk, ContinuousMap.FreeHomotopySet.mapRight_mk,
    ContinuousMap.FreeHomotopySet.mk_eq_mk_iff, ← homotopicRel_empty_iff] at h
  obtain ⟨H⟩ := h
  obtain ⟨u, _, hu⟩ := mappingPathPullback_orbit_homotopicRel g₁ g₂ H (fun _ h ↦ False.elim h)
  exact ⟨ContinuousMap.FreeHomotopySet.mk u,
    (ContinuousMap.FreeHomotopySet.smul_mk u g₁).trans
      (ContinuousMap.FreeHomotopySet.mk_eq_mk_iff.mpr (homotopicRel_empty_iff.1 hu))⟩

/-- **Barratt--Puppe orbit exactness (pointed `MappingPathPullback`)**: `snd_*(g₁) = snd_*(g₂)`
iff `g₁, g₂` lie in the same `[W, Ω B]_*`-monodromy orbit. -/
theorem TauCeti.PointedHomotopySet.mapRight_snd_eq_iff {W E B : Type*} [TopologicalSpace W]
    [TopologicalSpace E] [TopologicalSpace B] {w₀ : W} {e₀ : E} {b₀ : B} {p : C(E, B)}
    (hp : p e₀ = b₀)
    {g₁ g₂ : PointedHomotopySet W w₀ (MappingPathPullback p b₀)
      (MappingPathPullback.basepoint p hp)} :
    PointedHomotopySet.mapRight (MappingPathPullback.snd p b₀)
        (MappingPathPullback.snd_basepoint p hp) g₁ =
      PointedHomotopySet.mapRight (MappingPathPullback.snd p b₀)
        (MappingPathPullback.snd_basepoint p hp) g₂ ↔
      ∃ ε : PointedHomotopySet W w₀ (Ω B b₀) (Path.refl b₀), ε • g₁ = g₂ := by
  refine ⟨fun h ↦ ?_,
    fun ⟨ε, hε⟩ ↦ hε ▸ (PointedHomotopySet.mapRight_snd_smul hp ε g₁).symm⟩
  induction g₁ with | hmk g₁ =>
  induction g₂ with | hmk g₂ =>
  rw [PointedHomotopySet.mapRight_mk, PointedHomotopySet.mapRight_mk,
    PointedHomotopySet.mk_eq_mk_iff] at h
  obtain ⟨H⟩ := h
  have H' : ContinuousMap.HomotopyRel ((MappingPathPullback.snd p b₀).comp g₁.1)
      ((MappingPathPullback.snd p b₀).comp g₂.1) {w₀} :=
    H.cast (ContinuousMap.ext (BasedMap.map_apply _ _ g₁))
      (ContinuousMap.ext (BasedMap.map_apply _ _ g₂))
  obtain ⟨u, huS, hu⟩ := mappingPathPullback_orbit_homotopicRel g₁.1 g₂.1 H' fun w hw ↦ by
    rw [mem_singleton_iff.mp hw, g₁.2, g₂.2]; exact ⟨rfl, rfl⟩
  exact ⟨PointedHomotopySet.mk ⟨u, huS w₀ (mem_singleton w₀)⟩,
    (PointedHomotopySet.smul_mk_mappingPathPullback hp _ g₁).trans
      (PointedHomotopySet.mk_eq_mk_iff.mpr hu)⟩

/-- **Barratt--Puppe orbit exactness (pointed `MappingPathFiber`)**: `proj_*(g₁) = proj_*(g₂)`
iff `g₁, g₂` lie in the same `[W, Ω B]_*`-monodromy orbit. -/
theorem TauCeti.PointedHomotopySet.mapRight_proj_eq_iff {W E B : Type*} [TopologicalSpace W]
    [TopologicalSpace E] [TopologicalSpace B] {w₀ : W} {e₀ : E} {b₀ : B} {p : C(E, B)}
    (hp : p e₀ = b₀)
    {g₁ g₂ : PointedHomotopySet W w₀ (MappingPathFiber p b₀) (MappingPathFiber.basepoint p hp)} :
    PointedHomotopySet.mapRight (MappingPathFiber.proj p b₀)
        (MappingPathFiber.proj_basepoint p hp) g₁ =
      PointedHomotopySet.mapRight (MappingPathFiber.proj p b₀)
        (MappingPathFiber.proj_basepoint p hp) g₂ ↔
      ∃ ε : PointedHomotopySet W w₀ (Ω B b₀) (Path.refl b₀), ε • g₁ = g₂ := by
  refine ⟨fun h ↦ ?_,
    fun ⟨ε, hε⟩ ↦ hε ▸ (PointedHomotopySet.mapRight_proj_smul hp ε g₁).symm⟩
  let φ :=
    (MappingPathPullback.pointedHomotopyEquivMappingPathFiber p hp).pointedHomotopySetCongrRight
      W w₀
  have hproj (g : PointedHomotopySet W w₀ (MappingPathPullback p b₀)
      (MappingPathPullback.basepoint p hp)) :
      PointedHomotopySet.mapRight (MappingPathPullback.snd p b₀)
          (MappingPathPullback.snd_basepoint p hp) g =
        PointedHomotopySet.mapRight (MappingPathFiber.proj p b₀)
          (MappingPathFiber.proj_basepoint p hp) (φ g) := by
    rw [PointedHomotopyEquiv.pointedHomotopySetCongrRight_apply, PointedHomotopySet.mapRight_comp]
    exact (congrFun (PointedHomotopySet.mapRight_eq_of_homotopicRel _ _
      (by rw [MappingPathPullback.pointedHomotopyEquivMappingPathFiber_toFun,
            proj_comp_mappingPathFiberEquivPullback_symm]; exact .refl _)) g).symm
  have hsnd : PointedHomotopySet.mapRight (MappingPathPullback.snd p b₀)
        (MappingPathPullback.snd_basepoint p hp) (φ.symm g₁) =
      PointedHomotopySet.mapRight (MappingPathPullback.snd p b₀)
        (MappingPathPullback.snd_basepoint p hp) (φ.symm g₂) := by
    rw [hproj, hproj, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]
  obtain ⟨ε, hε⟩ := (PointedHomotopySet.mapRight_snd_eq_iff hp).mp hsnd
  refine ⟨ε, ?_⟩
  have h1 := congrArg φ hε
  rw [PointedHomotopySet.pointedHomotopyEquivMappingPathFiber_smul, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at h1
  exact h1

/-- For a Hurewicz fibration `p : C(E, B)`, the ordinary fiber `{e // p e = b₀}` is homotopy
equivalent to `MappingPathPullback p b₀` via the constant-path inclusion `e ↦ (const b₀, e)`. -/
def TauCeti.IsHurewiczFibration.strictFiberEquivPullback {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
    (hp : IsHurewiczFibration.{max u v} p) (b₀ : B) :
    ContinuousMap.HomotopyEquiv {e // p e = b₀} (MappingPathPullback p b₀) :=
  (hp.fiberHomotopyEquiv b₀).trans (mappingPathFiberEquivPullback p b₀).toHomotopyEquiv

/-- The forward map of `strictFiberEquivPullback` lies strictly over `Subtype.val`. -/
@[simp, grind =] theorem TauCeti.IsHurewiczFibration.snd_comp_strictFiberEquivPullback
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
    (hp : IsHurewiczFibration.{max u v} p) (b₀ : B) :
    (MappingPathPullback.snd p b₀).comp (hp.strictFiberEquivPullback b₀).toFun =
      ⟨Subtype.val, continuous_subtype_val⟩ := by
  ext e; rw [ContinuousMap.comp_apply, MappingPathPullback.snd_apply]
  change ((mappingPathFiberEquivPullback p b₀) ((hp.fiberHomotopyEquiv b₀) e)).1.2 = e.1
  rw [mappingPathFiberEquivPullback_apply_val]
  exact congrArg Prod.fst (hp.fiberHomotopyEquiv_apply_val b₀ e)

/-- **Hurewicz ordinary-fiber orbit corollary**: for a Hurewicz fibration `p : C(E, B)`, two free
homotopy classes `g₁, g₂ ∈ [W, {e // p e = b₀}]` have equal images in `[W, E]` under `Subtype.val`
iff their images in `[W, MappingPathPullback p b₀]` lie in the same `[W, Ω B]`-monodromy orbit. -/
theorem ContinuousMap.FreeHomotopySet.mapRight_subtypeVal_eq_iff {W : Type*} {E : Type u}
    {B : Type v} [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
    (hp : IsHurewiczFibration.{max u v} p) (b₀ : B)
    {g₁ g₂ : ContinuousMap.FreeHomotopySet W {e // p e = b₀}} :
    ContinuousMap.FreeHomotopySet.mapRight ⟨Subtype.val, continuous_subtype_val⟩ g₁ =
        ContinuousMap.FreeHomotopySet.mapRight ⟨Subtype.val, continuous_subtype_val⟩ g₂ ↔
      ∃ ε : ContinuousMap.FreeHomotopySet W (Ω B b₀),
        ε • ContinuousMap.FreeHomotopySet.mapRight (hp.strictFiberEquivPullback b₀).toFun g₁ =
          ContinuousMap.FreeHomotopySet.mapRight (hp.strictFiberEquivPullback b₀).toFun g₂ := by
  rw [← ContinuousMap.FreeHomotopySet.mapRight_snd_eq_iff]
  have hcomp (g : ContinuousMap.FreeHomotopySet W {e // p e = b₀}) :
      ContinuousMap.FreeHomotopySet.mapRight (MappingPathPullback.snd p b₀)
          (ContinuousMap.FreeHomotopySet.mapRight (hp.strictFiberEquivPullback b₀).toFun g) =
        ContinuousMap.FreeHomotopySet.mapRight ⟨Subtype.val, continuous_subtype_val⟩ g := by
    rw [← Function.comp_apply (f := ContinuousMap.FreeHomotopySet.mapRight _),
      ← ContinuousMap.FreeHomotopySet.mapRight_comp, hp.snd_comp_strictFiberEquivPullback]
  rw [hcomp, hcomp]

end OrbitExactness

