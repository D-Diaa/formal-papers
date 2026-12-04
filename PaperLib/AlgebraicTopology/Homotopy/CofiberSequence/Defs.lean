module

public import PaperLib.AlgebraicTopology.Homotopy.ReducedSuspension

/-!
# Reduced Mapping Cones and Pinch Maps

For a based continuous map `f : C(X, Y)` (`hf : f x₀ = y₀`), `TauCeti.ReducedMappingCone f hf`
(`C_* f`) is the quotient of `(I × X) ⊕ Y` identifying `(0, x) ~ y₀`, `(t, x₀) ~ y₀`, and
`(1, x) ~ f x`, pointed at `ReducedMappingCone.basepoint f hf` with cylinder map
`ReducedMappingCone.mkCyl f hf`, target inclusion `ReducedMappingCone.mkBase f hf` (`i_f`),
universal properties `ReducedMappingCone.lift` and `ReducedMappingCone.liftProd`, and pinch map
`ReducedMappingCone.pinch f hf : C(ReducedMappingCone f hf, ReducedSuspension X x₀)` (`q_f`).
When `[Unique Y]`, `ReducedMappingCone.pinchHomeomorphOfUnique` identifies `C_* f ≃ₜ Σ(X, x₀)`.

## Main declarations

* `TauCeti.ReducedMappingCone`, `TauCeti.ReducedMappingCone.instTopologicalSpace`,
  `TauCeti.ReducedMappingCone.basepoint`, `TauCeti.ReducedMappingCone.instInhabited`,
  `TauCeti.ReducedMappingCone.mkCyl`, `TauCeti.ReducedMappingCone.mkBase`,
  `TauCeti.ReducedMappingCone.mkBase_injective`, `TauCeti.ReducedMappingCone.ind`,
  `TauCeti.ReducedMappingCone.isQuotientMap_sumElim_mkCyl_mkBase`: reduced mapping cone, quotient
  topology, canonical inclusions, injectivity of `i_f`, and induction principle.
* `TauCeti.ReducedMappingCone.lift`, `TauCeti.ReducedMappingCone.hom_ext`,
  `TauCeti.ReducedMappingCone.liftProd`: universal properties on `C_* f` and `W × C_* f`.
* `TauCeti.ReducedMappingCone.pinch`, `TauCeti.ReducedMappingCone.pinchHomeomorphOfUnique`:
  based pinch map `q_f : C_* f → Σ(X, x₀)` and one-point target homeomorphism `C_* f ≃ₜ Σ(X, x₀)`.
-/

public section

noncomputable section

open Function Set Topology unitInterval

namespace TauCeti

/-! ### 1. Reduced mapping cones and pinch maps -/

private def reducedConeNormalize {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (u : BasedMap X Y x₀ y₀) (a : (I × X) ⊕ Y) : (I × X) ⊕ Y := by
  classical
  exact match a with
  | .inl p =>
    if p.1 = 0 ∨ p.2 = x₀ then .inr y₀
    else if p.1 = 1 then .inr (u.1 p.2)
    else .inl p
  | .inr y => .inr y

/-- The reduced mapping cone `C_* f` of a based continuous map `f : C(X, Y)` (`hf : f x₀ = y₀`),
formed as the quotient of `(I × X) ⊕ Y` identifying `(0, x) ~ y₀`, `(t, x₀) ~ y₀`, and
`(1, x) ~ f x`. -/
def ReducedMappingCone {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :=
  Quotient (Setoid.ker (reducedConeNormalize (⟨f, hf⟩ : BasedMap X Y x₀ y₀)))

namespace ReducedMappingCone

section Basic
variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {x₀ : X} {y₀ : Y}

/-- Quotient topology on `ReducedMappingCone f hf`. -/
@[no_expose] instance instTopologicalSpace (f : C(X, Y)) (hf : f x₀ = y₀) :
    TopologicalSpace (ReducedMappingCone f hf) :=
  inferInstanceAs
    (TopologicalSpace (Quotient (Setoid.ker (reducedConeNormalize (⟨f, hf⟩ : BasedMap X Y x₀ y₀)))))

/-- Canonical basepoint `[y₀]` of `ReducedMappingCone f hf`. -/
def basepoint (f : C(X, Y)) (hf : f x₀ = y₀) : ReducedMappingCone f hf :=
  Quotient.mk _ (.inr y₀)

/-- `ReducedMappingCone f hf` is inhabited by `ReducedMappingCone.basepoint f hf`. -/
instance instInhabited (f : C(X, Y)) (hf : f x₀ = y₀) : Inhabited (ReducedMappingCone f hf) :=
  ⟨basepoint f hf⟩

/-- Canonical quotient map `C(I × X, ReducedMappingCone f hf)` on the cone cylinder `I × X`. -/
def mkCyl (f : C(X, Y)) (hf : f x₀ = y₀) : C(I × X, ReducedMappingCone f hf) :=
  ⟨fun p ↦ Quotient.mk _ (.inl p), continuous_quot_mk.comp continuous_inl⟩

/-- Canonical target inclusion `i_f : C(Y, ReducedMappingCone f hf)`. -/
def mkBase (f : C(X, Y)) (hf : f x₀ = y₀) : C(Y, ReducedMappingCone f hf) :=
  ⟨fun y ↦ Quotient.mk _ (.inr y), continuous_quot_mk.comp continuous_inr⟩

private theorem mkCyl_eq_mkBase_iff' {f : C(X, Y)} {hf : f x₀ = y₀} {p : I × X} {y : Y} :
    mkCyl f hf p = mkBase f hf y ↔
      reducedConeNormalize (⟨f, hf⟩ : BasedMap X Y x₀ y₀) (.inl p) =
        reducedConeNormalize (⟨f, hf⟩ : BasedMap X Y x₀ y₀) (.inr y) :=
  Quotient.eq (r := Setoid.ker (reducedConeNormalize (⟨f, hf⟩ : BasedMap X Y x₀ y₀)))

/-- The target inclusion `mkBase f hf` sends the target basepoint `y₀` to `basepoint f hf`. -/
@[simp, grind =] theorem mkBase_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) :
    mkBase f hf y₀ = basepoint f hf := by
  rw [mkBase, basepoint]; rfl

/-- The bottom of the mapping cylinder `(0, x)` collapses to `basepoint f hf`. -/
@[simp, grind =] theorem mkCyl_zero (f : C(X, Y)) (hf : f x₀ = y₀) (x : X) :
    mkCyl f hf (0, x) = basepoint f hf := by
  rw [← mkBase_basepoint f hf, mkCyl_eq_mkBase_iff']
  simp [reducedConeNormalize]

/-- The basepoint fiber `(t, x₀)` in the mapping cylinder collapses to `basepoint f hf`. -/
@[simp, grind =] theorem mkCyl_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) (t : I) :
    mkCyl f hf (t, x₀) = basepoint f hf := by
  rw [← mkBase_basepoint f hf, mkCyl_eq_mkBase_iff']
  simp [reducedConeNormalize]

/-- The top of the mapping cylinder `(1, x)` is glued to `mkBase f hf (f x)`. -/
@[simp, grind =] theorem mkCyl_one (f : C(X, Y)) (hf : f x₀ = y₀) (x : X) :
    mkCyl f hf (1, x) = mkBase f hf (f x) := by
  rw [mkCyl_eq_mkBase_iff']
  by_cases hx : x = x₀
  · subst hx; simp [reducedConeNormalize, hf]
  · simp [reducedConeNormalize, hx]

/-- Injectivity equivalence for `mkBase f hf`: `mkBase f hf y₁ = mkBase f hf y₂ ↔ y₁ = y₂`. -/
@[simp, grind =] theorem mkBase_inj {f : C(X, Y)} {hf : f x₀ = y₀} {y₁ y₂ : Y} :
    mkBase f hf y₁ = mkBase f hf y₂ ↔ y₁ = y₂ :=
  (Quotient.eq (r := Setoid.ker (reducedConeNormalize (⟨f, hf⟩ : BasedMap X Y x₀ y₀)))).trans <| by
    simp [reducedConeNormalize]

/-- The target inclusion `ReducedMappingCone.mkBase f hf` is injective. -/
theorem mkBase_injective (f : C(X, Y)) (hf : f x₀ = y₀) :
    Injective (mkBase f hf) :=
  fun _ _ h ↦ mkBase_inj.1 h

/-- Characterization of when `mkBase f hf y` equals `basepoint f hf`. -/
@[simp, grind =] theorem mkBase_eq_basepoint_iff {f : C(X, Y)} {hf : f x₀ = y₀} {y : Y} :
    mkBase f hf y = basepoint f hf ↔ y = y₀ := by
  rw [← mkBase_basepoint f hf, mkBase_inj]

/-- Characterization of equality between cylinder points `mkCyl f hf (t, x)` and base points
`mkBase f hf y` in `ReducedMappingCone f hf`. -/
theorem mkCyl_eq_mkBase_iff {f : C(X, Y)} {hf : f x₀ = y₀} {t : I} {x : X} {y : Y} :
    mkCyl f hf (t, x) = mkBase f hf y ↔
      ((t = 0 ∨ x = x₀) ∧ y = y₀) ∨ (t = 1 ∧ f x = y) := by
  rw [mkCyl_eq_mkBase_iff']
  simp only [reducedConeNormalize]
  split_ifs with h0x h1
  · refine ⟨fun h ↦ .inl ⟨h0x, (Sum.inr.inj h).symm⟩, ?_⟩
    rintro (⟨-, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact h0x.elim (fun h0 ↦ absurd h0 one_ne_zero) fun hx ↦ hx ▸ congrArg Sum.inr hf.symm
  · refine ⟨fun h ↦ .inr ⟨h1, Sum.inr.inj h⟩, ?_⟩
    rintro (⟨h, -⟩ | ⟨-, rfl⟩)
    · exact absurd h h0x
    · rfl
  · constructor
    · intro h; exact nomatch h
    · rintro (⟨h, -⟩ | ⟨ht, -⟩)
      · exact absurd h h0x
      · exact absurd ht h1

/-- Induction principle for points of `ReducedMappingCone f hf`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {f : C(X, Y)} {hf : f x₀ = y₀} {motive : ReducedMappingCone f hf → Prop}
    (cyl : ∀ p : I × X, motive (mkCyl f hf p))
    (base : ∀ y : Y, motive (mkBase f hf y))
    (c : ReducedMappingCone f hf) : motive c := by
  induction c using Quotient.ind with
  | _ a =>
    cases a with
    | inl p => exact cyl p
    | inr y => exact base y

/-- `Sum.elim (mkCyl f hf) (mkBase f hf)` is a quotient map onto `ReducedMappingCone f hf`. -/
theorem isQuotientMap_sumElim_mkCyl_mkBase (f : C(X, Y)) (hf : f x₀ = y₀) :
    IsQuotientMap (Sum.elim (⇑(mkCyl f hf)) (⇑(mkBase f hf))) := by
  have h : Sum.elim (⇑(mkCyl f hf)) (⇑(mkBase f hf)) =
      Quotient.mk (Setoid.ker (reducedConeNormalize (⟨f, hf⟩ : BasedMap X Y x₀ y₀))) := by
    funext a; cases a <;> rfl
  exact h ▸ isQuotientMap_quot_mk

private theorem sumElim_reducedConeNormalize {f : C(X, Y)} (hf : f x₀ = y₀)
    {H : C(I × X, Z)} {g : C(Y, Z)}
    (h0 : ∀ x, H (0, x) = g y₀) (h1 : ∀ x, H (1, x) = g (f x)) (hx : ∀ t, H (t, x₀) = g y₀)
    (a : (I × X) ⊕ Y) :
    Sum.elim (⇑H) (⇑g) (reducedConeNormalize (⟨f, hf⟩ : BasedMap X Y x₀ y₀) a) =
      Sum.elim (⇑H) (⇑g) a := by
  cases a with
  | inl p =>
    rcases p with ⟨t, x⟩
    simp only [reducedConeNormalize, Sum.elim_inl]
    split_ifs with h0x h1p
    · rcases h0x with rfl | rfl
      · exact (h0 x).symm
      · exact (hx t).symm
    · rcases h1p with rfl
      exact (h1 x).symm
    · rfl
  | inr _ => rfl

/-- Universal property of `ReducedMappingCone f hf`: a cylinder map `H : C(I × X, Z)` and a base map
`g : C(Y, Z)` agreeing along `{0} × X`, `{1} × X`, and `I × {x₀}` descend to a continuous map
`C(ReducedMappingCone f hf, Z)`. -/
def lift {f : C(X, Y)} {hf : f x₀ = y₀} (H : C(I × X, Z)) (g : C(Y, Z))
    (h0 : ∀ x, H (0, x) = g y₀) (h1 : ∀ x, H (1, x) = g (f x)) (hx : ∀ t, H (t, x₀) = g y₀) :
    C(ReducedMappingCone f hf, Z) :=
  ⟨Quotient.lift (Sum.elim (⇑H) (⇑g)) fun a b hab ↦ by
      rw [← sumElim_reducedConeNormalize hf h0 h1 hx a,
        ← sumElim_reducedConeNormalize hf h0 h1 hx b, hab],
    Continuous.quotient_lift (H.continuous.sumElim g.continuous) _⟩

/-- Evaluation of `ReducedMappingCone.lift` on cylinder points `mkCyl f hf p`. -/
@[simp, grind =] theorem lift_mkCyl {f : C(X, Y)} {hf : f x₀ = y₀} (H : C(I × X, Z)) (g : C(Y, Z))
    (h0 : ∀ x, H (0, x) = g y₀) (h1 : ∀ x, H (1, x) = g (f x)) (hx : ∀ t, H (t, x₀) = g y₀)
    (p : I × X) :
    lift (hf := hf) H g h0 h1 hx (mkCyl f hf p) = H p := by
  rw [lift, mkCyl]; rfl

/-- Evaluation of `ReducedMappingCone.lift` on target base points `mkBase f hf y`. -/
@[simp, grind =] theorem lift_mkBase {f : C(X, Y)} {hf : f x₀ = y₀} (H : C(I × X, Z)) (g : C(Y, Z))
    (h0 : ∀ x, H (0, x) = g y₀) (h1 : ∀ x, H (1, x) = g (f x)) (hx : ∀ t, H (t, x₀) = g y₀)
    (y : Y) :
    lift (hf := hf) H g h0 h1 hx (mkBase f hf y) = g y := by
  rw [lift, mkBase]; rfl

/-- Evaluation of `ReducedMappingCone.lift` at `basepoint f hf`. -/
@[simp, grind =]
theorem lift_basepoint {f : C(X, Y)} {hf : f x₀ = y₀} (H : C(I × X, Z)) (g : C(Y, Z))
    (h0 : ∀ x, H (0, x) = g y₀) (h1 : ∀ x, H (1, x) = g (f x)) (hx : ∀ t, H (t, x₀) = g y₀) :
    lift (hf := hf) H g h0 h1 hx (basepoint f hf) = g y₀ := by
  rw [lift, basepoint]; rfl

/-- Extensionality for continuous maps out of `ReducedMappingCone f hf`. -/
@[ext] theorem hom_ext {f : C(X, Y)} {hf : f x₀ = y₀} {F G : C(ReducedMappingCone f hf, Z)}
    (cyl : ∀ p : I × X, F (mkCyl f hf p) = G (mkCyl f hf p))
    (base : ∀ y : Y, F (mkBase f hf y) = G (mkBase f hf y)) : F = G := by
  refine ContinuousMap.ext fun c ↦ ?_
  induction c with
  | cyl p => exact cyl p
  | base y => exact base y

/-- Universal property for maps out of `W × ReducedMappingCone f hf` when `W` is locally compact
(in particular `W = I` for homotopies). -/
def liftProd [LocallyCompactSpace W] {f : C(X, Y)} {hf : f x₀ = y₀}
    (H : C(W × (I × X), Z)) (g : C(W × Y, Z))
    (h0 : ∀ w x, H (w, (0, x)) = g (w, y₀))
    (h1 : ∀ w x, H (w, (1, x)) = g (w, f x))
    (hx : ∀ w t, H (w, (t, x₀)) = g (w, y₀)) :
    C(W × ReducedMappingCone f hf, Z) :=
  (ContinuousMap.uncurry (lift (hf := hf)
    ((H.comp ContinuousMap.prodSwap).curry)
    ((g.comp ContinuousMap.prodSwap).curry)
    (fun x ↦ ContinuousMap.ext fun w ↦ h0 w x)
    (fun x ↦ ContinuousMap.ext fun w ↦ h1 w x)
    (fun t ↦ ContinuousMap.ext fun w ↦ hx w t))).comp ContinuousMap.prodSwap

/-- Evaluation of `ReducedMappingCone.liftProd` on `(w, mkCyl f hf p)`. -/
@[simp, grind =] theorem liftProd_mkCyl [LocallyCompactSpace W] {f : C(X, Y)} {hf : f x₀ = y₀}
    (H : C(W × (I × X), Z)) (g : C(W × Y, Z)) (h0 : ∀ w x, H (w, (0, x)) = g (w, y₀))
    (h1 : ∀ w x, H (w, (1, x)) = g (w, f x)) (hx : ∀ w t, H (w, (t, x₀)) = g (w, y₀))
    (w : W) (p : I × X) : liftProd (hf := hf) H g h0 h1 hx (w, mkCyl f hf p) = H (w, p) := by
  rw [liftProd]; simp

/-- Evaluation of `ReducedMappingCone.liftProd` on `(w, mkBase f hf y)`. -/
@[simp, grind =] theorem liftProd_mkBase [LocallyCompactSpace W] {f : C(X, Y)} {hf : f x₀ = y₀}
    (H : C(W × (I × X), Z)) (g : C(W × Y, Z)) (h0 : ∀ w x, H (w, (0, x)) = g (w, y₀))
    (h1 : ∀ w x, H (w, (1, x)) = g (w, f x)) (hx : ∀ w t, H (w, (t, x₀)) = g (w, y₀))
    (w : W) (y : Y) : liftProd (hf := hf) H g h0 h1 hx (w, mkBase f hf y) = g (w, y) := by
  rw [liftProd]; simp

/-- Evaluation of `ReducedMappingCone.liftProd` at `(w, basepoint f hf)`. -/
@[simp, grind =] theorem liftProd_basepoint [LocallyCompactSpace W] {f : C(X, Y)} {hf : f x₀ = y₀}
    (H : C(W × (I × X), Z)) (g : C(W × Y, Z)) (h0 : ∀ w x, H (w, (0, x)) = g (w, y₀))
    (h1 : ∀ w x, H (w, (1, x)) = g (w, f x)) (hx : ∀ w t, H (w, (t, x₀)) = g (w, y₀))
    (w : W) : liftProd (hf := hf) H g h0 h1 hx (w, basepoint f hf) = g (w, y₀) := by
  rw [liftProd]; simp

end Basic

section Pinch
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- Canonical based pinch map `q_f : C(ReducedMappingCone f hf, ReducedSuspension X x₀)`
collapsing the target copy `Y` to `ReducedSuspension.basepoint x₀`. -/
def pinch (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(ReducedMappingCone f hf, ReducedSuspension X x₀) :=
  lift (hf := hf) (ReducedSuspension.mk x₀) (ContinuousMap.const Y (ReducedSuspension.basepoint x₀))
    (fun x ↦ (ReducedSuspension.mk_zero x₀ x).trans (ContinuousMap.const_apply _ y₀).symm)
    (fun x ↦ (ReducedSuspension.mk_one x₀ x).trans (ContinuousMap.const_apply _ (f x)).symm)
    (fun t ↦ (ReducedSuspension.mk_basepoint x₀ t).trans (ContinuousMap.const_apply _ y₀).symm)

/-- Explicit definitional unfolding of `ReducedMappingCone.pinch f hf`. -/
theorem pinch_def (f : C(X, Y)) (hf : f x₀ = y₀) :
    pinch f hf = lift (hf := hf) (ReducedSuspension.mk x₀)
      (ContinuousMap.const Y (ReducedSuspension.basepoint x₀))
      (fun x ↦ (ReducedSuspension.mk_zero x₀ x).trans (ContinuousMap.const_apply _ y₀).symm)
      (fun x ↦ (ReducedSuspension.mk_one x₀ x).trans (ContinuousMap.const_apply _ (f x)).symm)
      (fun t ↦ (ReducedSuspension.mk_basepoint x₀ t).trans (ContinuousMap.const_apply _ y₀).symm) :=
  by rw [pinch]

/-- Evaluation of `pinch f hf` on cylinder points `mkCyl f hf p`. -/
@[simp, grind =] theorem pinch_mkCyl (f : C(X, Y)) (hf : f x₀ = y₀) (p : I × X) :
    pinch f hf (mkCyl f hf p) = ReducedSuspension.mk x₀ p := by
  rw [pinch_def, lift_mkCyl]

/-- Evaluation of `pinch f hf` on target base points `mkBase f hf y`. -/
@[simp, grind =] theorem pinch_mkBase (f : C(X, Y)) (hf : f x₀ = y₀) (y : Y) :
    pinch f hf (mkBase f hf y) = ReducedSuspension.basepoint x₀ := by
  rw [pinch_def, lift_mkBase, ContinuousMap.const_apply]

/-- `pinch f hf` preserves the basepoint. -/
@[simp, grind =] theorem pinch_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) :
    pinch f hf (basepoint f hf) = ReducedSuspension.basepoint x₀ := by
  rw [pinch_def, lift_basepoint, ContinuousMap.const_apply]

/-- When the target `Y` is a one-point space (`[Unique Y]`), the pinch map
`ReducedMappingCone.pinch f hf` is a homeomorphism `C_* f ≃ₜ Σ(X, x₀)`. -/
def pinchHomeomorphOfUnique [Unique Y] (f : C(X, Y)) (hf : f x₀ = y₀) :
    ReducedMappingCone f hf ≃ₜ ReducedSuspension X x₀ where
  toFun := pinch f hf
  invFun := ReducedSuspension.lift (mkCyl f hf) (basepoint f hf)
    (mkCyl_zero f hf)
    (fun x ↦ (mkCyl_one f hf x).trans (by
      rw [Subsingleton.elim (f x) y₀, mkBase_basepoint]))
    (mkCyl_basepoint f hf)
  left_inv c := by
    induction c with
    | cyl p => simp
    | base y =>
      rw [pinch_mkBase, ReducedSuspension.lift_basepoint, Subsingleton.elim y y₀, mkBase_basepoint]
  right_inv s := by
    induction s with | hmk p => simp
  continuous_toFun := (pinch f hf).continuous
  continuous_invFun := (ReducedSuspension.lift _ _ _ _ _).continuous

/-- Forward evaluation of `pinchHomeomorphOfUnique f hf` agrees with `pinch f hf`. -/
@[simp, grind =] theorem pinchHomeomorphOfUnique_apply [Unique Y] (f : C(X, Y)) (hf : f x₀ = y₀)
    (c : ReducedMappingCone f hf) :
    pinchHomeomorphOfUnique f hf c = pinch f hf c := by
  rw [pinchHomeomorphOfUnique]; rfl

/-- Inverse evaluation of `pinchHomeomorphOfUnique f hf` on `ReducedSuspension.mk x₀ p`. -/
@[simp, grind =]
theorem pinchHomeomorphOfUnique_symm_mk [Unique Y] (f : C(X, Y)) (hf : f x₀ = y₀) (p : I × X) :
    (pinchHomeomorphOfUnique f hf).symm (ReducedSuspension.mk x₀ p) = mkCyl f hf p := by
  rw [pinchHomeomorphOfUnique]; simp

/-- Inverse evaluation of `pinchHomeomorphOfUnique f hf` at `ReducedSuspension.basepoint x₀`. -/
@[simp, grind =]
theorem pinchHomeomorphOfUnique_symm_basepoint [Unique Y] (f : C(X, Y)) (hf : f x₀ = y₀) :
    (pinchHomeomorphOfUnique f hf).symm (ReducedSuspension.basepoint x₀) = basepoint f hf := by
  rw [← ReducedSuspension.mk_zero x₀ x₀, pinchHomeomorphOfUnique_symm_mk, mkCyl_zero]

end Pinch

end ReducedMappingCone

end TauCeti
