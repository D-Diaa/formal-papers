module

public import TauCeti.Topology.PL.Compact
public import TauCeti.Topology.PL.Orthant.HalfSpace

import TauCeti.Topology.PL.LocalInverse

/-!
# Piecewise-Linear Equivalences Between Subsets and Automatic Inverse Regularity

This module bundles piecewise-linear equivalences `PiecewiseLinear.PLEquivOn s t` between subsets
`s ⊆ E` and `t ⊆ F` of real topological vector spaces together with the symmetric relation
`PiecewiseLinear.PLEquivOn.IsPLHomeomorphic s t`. Every `PiecewiseLinear.PLEquivOn s t` carries
ambient forward and inverse maps that restrict to mutual bijections between `s` and `t`, are
piecewise linear on `s` and `t`, and canonically induce a subspace homeomorphism `s ≃ₜ t`.

We establish closure of `PiecewiseLinear.PLEquivOn` and
`PiecewiseLinear.PLEquivOn.IsPLHomeomorphic` under identity, symmetry, composition, ambient
congruence, Cartesian products, continuous linear equivalences, and the boundary and solid orthant
flattenings. Finally, in finite-dimensional real normed spaces, we prove that any map `f`
piecewise linear on a compact convex polyhedron `P` with a set-theoretic left inverse `g` mapping
`t = f '' P` into `P` automatically forces `t` to be compact and `g` to be continuous, piecewise
linear, and piecewise affine on `t`, assembling a `PiecewiseLinear.PLEquivOn P t` without assuming
continuity or PL regularity of `g`.

## Main declarations

* `PiecewiseLinear.PLEquivOn`: bundled piecewise-linear equivalence between `s : Set E` and
  `t : Set F`, with `CoeFun`, `@[ext]`, `refl`, `symm`, `trans`, `congr`, `prodMap`, `bijOn`,
  `injOn`, `surjOn`, `image_eq`, `symm_image_eq`, `continuousOn`, `toHomeomorph`, and
  `isConnected_iff`.
* `PiecewiseLinear.PLEquivOn.IsPLHomeomorphic`,
  `PiecewiseLinear.PLEquivOn.isPLHomeomorphic_def`,
  `PiecewiseLinear.PLEquivOn.isPLHomeomorphic_iff`,
  `PiecewiseLinear.PLEquivOn.isPLHomeomorphic_iff_exists`: PL homeomorphism relation
  `Nonempty (PiecewiseLinear.PLEquivOn s t)` and its equivalence-relation, product, homeomorphism,
  and connectedness-transfer laws (`PiecewiseLinear.PLEquivOn.IsPLHomeomorphic.*`).
* `ContinuousLinearEquiv.toPLEquivOn`, `ContinuousLinearEquiv.toPLEquivOn_def`,
  `ContinuousLinearEquiv.toPLEquivOn_apply`, `ContinuousLinearEquiv.toPLEquivOn_symm_apply`,
  `PiecewiseLinear.PLEquivOn.orthantBoundaryPLEquivOn`,
  `PiecewiseLinear.PLEquivOn.orthantHalfSpacePLEquivOn`: canonical `PiecewiseLinear.PLEquivOn`
  bridges from continuous linear equivalences, orthant boundary projection/lift, and solid orthant
  half-space flattening.
* `PiecewiseLinear.PLEquivOn.rightInvOn_of_image_eq_of_leftInvOn`,
  `PiecewiseLinear.PLEquivOn.IsPLOn.isCompact_of_image_eq`,
  `PiecewiseLinear.PLEquivOn.continuousOn_inv_of_isCompact_isPLOn`,
  `PiecewiseLinear.PLEquivOn.isPLOn_inv_of_isCompact_isConvexPolyhedron`,
  `PiecewiseLinear.PLEquivOn.isPiecewiseAffineOn_inv_of_isCompact_isConvexPolyhedron`,
  `PiecewiseLinear.PLEquivOn.ofIsCompactIsConvexPolyhedron`: automatic compactness, right-inverse
  law, continuity, piecewise linearity, and piecewise affineness of left inverses on compact
  convex polyhedra in finite-dimensional real normed spaces.
* `PiecewiseLinear.PLEquivOn.isPLHomeomorphic_Icc_neg_one_one_Icc_neg_one_two`,
  `PiecewiseLinear.PLEquivOn.not_isPLHomeomorphic_Icc_zero_one_pair`: nontrivial positive and
  negative witnesses on `ℝ` exhibiting a non-affine PL equivalence `[-1, 1] ≃ [-1, 2]` and
  topological obstruction `¬ PiecewiseLinear.PLEquivOn.IsPLHomeomorphic [0, 1] {0, 1}`.
-/

public section

open Set Filter Topology TauCeti

namespace PiecewiseLinear

section PLEquivOn

variable {E F G D : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [AddCommGroup D] [Module ℝ D] [TopologicalSpace D]

/-- A piecewise-linear equivalence between subsets `s ⊆ E` and `t ⊆ F` of real topological vector
spaces, consisting of ambient forward and inverse maps that map `s` and `t` into one another, are
mutual inverses on `s` and `t`, and are piecewise linear on `s` and `t` respectively. -/
structure PLEquivOn (s : Set E) (t : Set F) where
  /-- The ambient forward map `E → F`. -/
  toFun : E → F
  /-- The ambient inverse map `F → E`. -/
  invFun : F → E
  /-- The forward map carries `s` into `t`. -/
  mapsTo_toFun : MapsTo toFun s t
  /-- The inverse map carries `t` into `s`. -/
  mapsTo_invFun : MapsTo invFun t s
  /-- `invFun` is a left inverse to `toFun` on `s`. -/
  leftInvOn' : LeftInvOn invFun toFun s
  /-- `invFun` is a right inverse to `toFun` on `t`. -/
  rightInvOn' : RightInvOn invFun toFun t
  /-- `toFun` is piecewise linear on `s`. -/
  isPLOn_toFun : IsPLOn toFun s
  /-- `invFun` is piecewise linear on `t`. -/
  isPLOn_invFun : IsPLOn invFun t

namespace PLEquivOn

/-- Two subsets `s ⊆ E` and `t ⊆ F` of real topological vector spaces are piecewise-linearly
homeomorphic when there exists a piecewise-linear equivalence `PLEquivOn s t` between them. -/
def IsPLHomeomorphic (s : Set E) (t : Set F) : Prop :=
  Nonempty (PLEquivOn s t)

/-- Propositional equality unfolding `PLEquivOn.IsPLHomeomorphic`. -/
theorem isPLHomeomorphic_def (s : Set E) (t : Set F) :
    IsPLHomeomorphic s t = Nonempty (PLEquivOn s t) :=
  (rfl)

/-- Two subsets `s` and `t` are PL homeomorphic if and only if `PLEquivOn s t` is nonempty. -/
@[simp, grind =]
theorem isPLHomeomorphic_iff {s : Set E} {t : Set F} :
    IsPLHomeomorphic s t ↔ Nonempty (PLEquivOn s t) :=
  Iff.rfl

/-- Unpacked existential characterization of `PLEquivOn.IsPLHomeomorphic`. -/
theorem isPLHomeomorphic_iff_exists {s : Set E} {t : Set F} :
    IsPLHomeomorphic s t ↔
      ∃ (f : E → F) (g : F → E),
        MapsTo f s t ∧ MapsTo g t s ∧ LeftInvOn g f s ∧ RightInvOn g f t ∧
          IsPLOn f s ∧ IsPLOn g t :=
  ⟨fun ⟨e⟩ ↦ ⟨e.toFun, e.invFun, e.mapsTo_toFun, e.mapsTo_invFun, e.leftInvOn', e.rightInvOn',
      e.isPLOn_toFun, e.isPLOn_invFun⟩,
    fun ⟨f, g, h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨⟨f, g, h₁, h₂, h₃, h₄, h₅, h₆⟩⟩⟩

variable {s : Set E} {t : Set F} {u : Set G} {w : Set D}

/-- Coercion function projecting `PLEquivOn s t` to its ambient forward map `E → F`. -/
@[coe]
def coeFn (e : PLEquivOn s t) : E → F :=
  e.toFun

/-- Coercion of a `PLEquivOn` to its ambient forward map `E → F`. -/
instance instCoeFun : CoeFun (PLEquivOn s t) (fun _ ↦ E → F) := ⟨PLEquivOn.coeFn⟩

/-- Two piecewise-linear equivalences are equal iff both their forward and inverse ambient maps
agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : PLEquivOn s t} (h₁ : ∀ x, e₁ x = e₂ x)
    (h₂ : ∀ y, e₁.invFun y = e₂.invFun y) : e₁ = e₂ := by
  cases e₁
  cases e₂
  congr
  · exact funext h₁
  · exact funext h₂

/-- Normalizes `e.toFun` to the coerced forward function `e`. -/
@[simp, grind =]
theorem toFun_eq_coe (e : PLEquivOn s t) : e.toFun = e :=
  (rfl)

/-- Coercion of `PLEquivOn.mk f g ...` to a function `E → F` equals `f`. -/
@[simp, grind =]
theorem mk_coe (f : E → F) (g : F → E) (h₁ : MapsTo f s t) (h₂ : MapsTo g t s)
    (h₃ : LeftInvOn g f s) (h₄ : RightInvOn g f t) (h₅ : IsPLOn f s) (h₆ : IsPLOn g t) :
    ((PLEquivOn.mk f g h₁ h₂ h₃ h₄ h₅ h₆ : PLEquivOn s t) : E → F) = f :=
  (rfl)

/-- The inverse piecewise-linear equivalence from `t` to `s`, obtained by swapping forward and
inverse maps. -/
def symm (e : PLEquivOn s t) : PLEquivOn t s where
  toFun := e.invFun
  invFun := e.toFun
  mapsTo_toFun := e.mapsTo_invFun
  mapsTo_invFun := e.mapsTo_toFun
  leftInvOn' := e.rightInvOn'
  rightInvOn' := e.leftInvOn'
  isPLOn_toFun := e.isPLOn_invFun
  isPLOn_invFun := e.isPLOn_toFun

/-- Explicit formula for `PLEquivOn.symm`. -/
theorem symm_def (e : PLEquivOn s t) :
    e.symm = ⟨e.invFun, e.toFun, e.mapsTo_invFun, e.mapsTo_toFun, e.rightInvOn', e.leftInvOn',
      e.isPLOn_invFun, e.isPLOn_toFun⟩ :=
  (rfl)

/-- Normalizes `e.invFun` to the coerced inverse equivalence `e.symm`. -/
@[simp, grind =]
theorem invFun_eq_symm (e : PLEquivOn s t) : e.invFun = e.symm :=
  (rfl)

/-- The forward map of `e.symm` is `e.invFun`. -/
theorem symm_toFun (e : PLEquivOn s t) : e.symm.toFun = e.invFun :=
  (rfl)

/-- The inverse map of `e.symm` is `e`. -/
theorem symm_invFun (e : PLEquivOn s t) : e.symm.invFun = e :=
  (rfl)

/-- Taking the inverse of a `PLEquivOn` twice recovers the original equivalence. -/
@[simp, grind =]
theorem symm_symm (e : PLEquivOn s t) : e.symm.symm = e :=
  (rfl)

/-- A `PLEquivOn s t` maps `s` into `t`. -/
protected theorem mapsTo (e : PLEquivOn s t) : MapsTo e s t :=
  e.mapsTo_toFun

/-- Evaluating `e : PLEquivOn s t` at `x ∈ s` lands in `t`. -/
theorem apply_mem (e : PLEquivOn s t) {x : E} (hx : x ∈ s) : e x ∈ t :=
  e.mapsTo_toFun hx

/-- Applying `e.symm` after `e` returns `x` for every `x ∈ s`. -/
@[simp, grind =]
theorem symm_apply_apply (e : PLEquivOn s t) {x : E} (hx : x ∈ s) : e.symm (e x) = x :=
  e.leftInvOn' hx

/-- Applying `e` after `e.symm` returns `y` for every `y ∈ t`. -/
@[simp, grind =]
theorem apply_symm_apply (e : PLEquivOn s t) {y : F} (hy : y ∈ t) : e (e.symm y) = y :=
  e.rightInvOn' hy

/-- `e.symm` is a left inverse to `e` on `s`. -/
protected theorem leftInvOn (e : PLEquivOn s t) : LeftInvOn e.symm e s :=
  e.leftInvOn'

/-- `e.symm` is a right inverse to `e` on `t`. -/
protected theorem rightInvOn (e : PLEquivOn s t) : RightInvOn e.symm e t :=
  e.rightInvOn'

/-- `e.symm` and `e` form an `InvOn` pair on `s` and `t`. -/
protected theorem invOn (e : PLEquivOn s t) : InvOn e.symm e s t :=
  ⟨e.leftInvOn, e.rightInvOn⟩

/-- The forward map of `e : PLEquivOn s t` is piecewise linear on `s`. -/
protected theorem isPLOn (e : PLEquivOn s t) : IsPLOn e s :=
  e.isPLOn_toFun

/-- Every `PLEquivOn s t` restricts to a bijection between `s` and `t`. -/
protected theorem bijOn (e : PLEquivOn s t) : BijOn e s t :=
  e.invOn.bijOn e.mapsTo e.symm.mapsTo

/-- Every `PLEquivOn s t` is injective on `s`. -/
protected theorem injOn (e : PLEquivOn s t) : InjOn e s :=
  e.leftInvOn.injOn

/-- Every `PLEquivOn s t` maps `s` surjectively onto `t`. -/
protected theorem surjOn (e : PLEquivOn s t) : SurjOn e s t :=
  e.bijOn.surjOn

/-- The image of `s` under `e : PLEquivOn s t` is `t`. -/
theorem image_eq (e : PLEquivOn s t) : e '' s = t :=
  e.bijOn.image_eq

/-- The image of `t` under `e.symm` is `s`. -/
theorem symm_image_eq (e : PLEquivOn s t) : e.symm '' t = s :=
  e.symm.image_eq

/-- Every `PLEquivOn s t` is continuous on `s`. -/
protected theorem continuousOn (e : PLEquivOn s t) : ContinuousOn e s :=
  e.isPLOn.continuousOn

/-- The identity piecewise-linear equivalence on a subset `s ⊆ E`. -/
def refl (s : Set E) : PLEquivOn s s where
  toFun := id
  invFun := id
  mapsTo_toFun := mapsTo_id s
  mapsTo_invFun := mapsTo_id s
  leftInvOn' _ _ := rfl
  rightInvOn' _ _ := rfl
  isPLOn_toFun := isPLOn_id s
  isPLOn_invFun := isPLOn_id s

/-- Explicit formula for `PLEquivOn.refl`. -/
theorem refl_def (s : Set E) :
    PLEquivOn.refl s =
      ⟨id, id, mapsTo_id s, mapsTo_id s, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
        isPLOn_id s, isPLOn_id s⟩ :=
  (rfl)

/-- Evaluating the identity equivalence `PLEquivOn.refl s` at `x` returns `x`. -/
@[simp, grind =]
theorem refl_apply (s : Set E) (x : E) : PLEquivOn.refl s x = x :=
  (rfl)

/-- The inverse of the identity equivalence `PLEquivOn.refl s` is itself. -/
@[simp, grind =]
theorem refl_symm (s : Set E) : (PLEquivOn.refl s).symm = PLEquivOn.refl s :=
  (rfl)

/-- Composition of piecewise-linear equivalences `e₁ : PLEquivOn s t` and `e₂ : PLEquivOn t u`. -/
def trans (e₁ : PLEquivOn s t) (e₂ : PLEquivOn t u) : PLEquivOn s u where
  toFun := e₂ ∘ e₁
  invFun := e₁.symm ∘ e₂.symm
  mapsTo_toFun := e₂.mapsTo.comp e₁.mapsTo
  mapsTo_invFun := e₁.symm.mapsTo.comp e₂.symm.mapsTo
  leftInvOn' := e₁.leftInvOn.comp e₂.leftInvOn e₁.mapsTo
  rightInvOn' := e₁.rightInvOn.comp e₂.rightInvOn e₂.symm.mapsTo
  isPLOn_toFun := e₂.isPLOn.comp e₁.isPLOn e₁.mapsTo
  isPLOn_invFun := e₁.symm.isPLOn.comp e₂.symm.isPLOn e₂.symm.mapsTo

/-- Explicit formula for `PLEquivOn.trans`. -/
theorem trans_def (e₁ : PLEquivOn s t) (e₂ : PLEquivOn t u) :
    e₁.trans e₂ =
      ⟨e₂ ∘ e₁, e₁.symm ∘ e₂.symm, e₂.mapsTo.comp e₁.mapsTo,
        e₁.symm.mapsTo.comp e₂.symm.mapsTo, e₁.leftInvOn.comp e₂.leftInvOn e₁.mapsTo,
        e₁.rightInvOn.comp e₂.rightInvOn e₂.symm.mapsTo,
        e₂.isPLOn.comp e₁.isPLOn e₁.mapsTo,
        e₁.symm.isPLOn.comp e₂.symm.isPLOn e₂.symm.mapsTo⟩ :=
  (rfl)

/-- Evaluating the composition `e₁.trans e₂` at `x` equals `e₂ (e₁ x)`. -/
@[simp, grind =]
theorem trans_apply (e₁ : PLEquivOn s t) (e₂ : PLEquivOn t u) (x : E) :
    e₁.trans e₂ x = e₂ (e₁ x) :=
  (rfl)

/-- The inverse of a composition `e₁.trans e₂` is `e₂.symm.trans e₁.symm`. -/
@[simp, grind =]
theorem trans_symm (e₁ : PLEquivOn s t) (e₂ : PLEquivOn t u) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm :=
  (rfl)

/-- Replace the ambient forward and inverse maps of `e : PLEquivOn s t` by ambient maps `f` and `g`
that agree with `e` on `s` and with `e.symm` on `t`. -/
def congr (e : PLEquivOn s t) {f : E → F} {g : F → E}
    (hf : EqOn f e s) (hg : EqOn g e.symm t) : PLEquivOn s t where
  toFun := f
  invFun := g
  mapsTo_toFun := e.mapsTo.congr hf.symm
  mapsTo_invFun := e.symm.mapsTo.congr hg.symm
  leftInvOn' x hx := by
    rw [hf hx, hg (e.apply_mem hx), e.symm_apply_apply hx]
  rightInvOn' y hy := by
    rw [hg hy, hf (e.symm.apply_mem hy), e.apply_symm_apply hy]
  isPLOn_toFun := e.isPLOn.congr hf
  isPLOn_invFun := e.symm.isPLOn.congr hg

/-- Explicit formula for `PLEquivOn.congr`. -/
theorem congr_def (e : PLEquivOn s t) {f : E → F} {g : F → E}
    (hf : EqOn f e s) (hg : EqOn g e.symm t) :
    (e.congr hf hg : E → F) = f ∧ ((e.congr hf hg).symm : F → E) = g :=
  ⟨rfl, rfl⟩

/-- Evaluating `e.congr hf hg` at `x` returns `f x`. -/
@[simp, grind =]
theorem congr_apply (e : PLEquivOn s t) {f : E → F} {g : F → E}
    (hf : EqOn f e s) (hg : EqOn g e.symm t) (x : E) :
    e.congr hf hg x = f x :=
  (rfl)

/-- Evaluating `(e.congr hf hg).symm` at `y` returns `g y`. -/
@[simp, grind =]
theorem congr_symm_apply (e : PLEquivOn s t) {f : E → F} {g : F → E}
    (hf : EqOn f e s) (hg : EqOn g e.symm t) (y : F) :
    (e.congr hf hg).symm y = g y :=
  (rfl)

/-- The canonical subspace homeomorphism `s ≃ₜ t` induced by a piecewise-linear equivalence
`e : PLEquivOn s t`. -/
def toHomeomorph (e : PLEquivOn s t) : s ≃ₜ t where
  toFun x := ⟨e x.1, e.apply_mem x.2⟩
  invFun y := ⟨e.symm y.1, e.symm.apply_mem y.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.2)
  right_inv y := Subtype.ext (e.apply_symm_apply y.2)
  continuous_toFun :=
    (e.continuousOn.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _
  continuous_invFun :=
    (e.symm.continuousOn.comp_continuous continuous_subtype_val Subtype.prop).subtype_mk _

/-- Explicit subtype evaluation of `PLEquivOn.toHomeomorph`. -/
theorem toHomeomorph_def (e : PLEquivOn s t) (x : s) :
    e.toHomeomorph x = ⟨e x.1, e.apply_mem x.2⟩ :=
  (rfl)

/-- Coercing `e.toHomeomorph x` back to `F` equals `e x`. -/
@[simp, grind =]
theorem coe_toHomeomorph_apply (e : PLEquivOn s t) (x : s) :
    (e.toHomeomorph x : F) = e x :=
  (rfl)

/-- Coercing `e.toHomeomorph.symm y` back to `E` equals `e.symm y`. -/
@[simp, grind =]
theorem coe_toHomeomorph_symm_apply (e : PLEquivOn s t) (y : t) :
    (e.toHomeomorph.symm y : E) = e.symm y :=
  (rfl)

/-- The subspace homeomorphism induced by `e.symm` is `e.toHomeomorph.symm`. -/
@[simp, grind =]
theorem toHomeomorph_symm (e : PLEquivOn s t) :
    e.symm.toHomeomorph = e.toHomeomorph.symm := by
  ext y
  rfl

/-- Connectedness of subsets is preserved and reflected across any `PLEquivOn`. -/
theorem isConnected_iff (e : PLEquivOn s t) : IsConnected s ↔ IsConnected t :=
  ⟨fun hs ↦ e.image_eq ▸ hs.image e e.continuousOn,
    fun ht ↦ e.symm_image_eq ▸ ht.image e.symm e.symm.continuousOn⟩

/-- Cartesian product of two piecewise-linear equivalences `e₁ : PLEquivOn s t` and
`e₂ : PLEquivOn u w`. -/
def prodMap (e₁ : PLEquivOn s t) (e₂ : PLEquivOn u w) : PLEquivOn (s ×ˢ u) (t ×ˢ w) where
  toFun := Prod.map e₁ e₂
  invFun := Prod.map e₁.symm e₂.symm
  mapsTo_toFun := e₁.mapsTo.prodMap e₂.mapsTo
  mapsTo_invFun := e₁.symm.mapsTo.prodMap e₂.symm.mapsTo
  leftInvOn' p hp := Prod.ext (e₁.symm_apply_apply (x := p.1) hp.1)
    (e₂.symm_apply_apply (x := p.2) hp.2)
  rightInvOn' q hq := Prod.ext (e₁.apply_symm_apply (y := q.1) hq.1)
    (e₂.apply_symm_apply (y := q.2) hq.2)
  isPLOn_toFun := e₁.isPLOn.prodMap e₂.isPLOn
  isPLOn_invFun := e₁.symm.isPLOn.prodMap e₂.symm.isPLOn

/-- Explicit evaluation of `PLEquivOn.prodMap` as `Prod.map`. -/
theorem prodMap_def (e₁ : PLEquivOn s t) (e₂ : PLEquivOn u w) :
    (e₁.prodMap e₂ : E × G → F × D) = Prod.map e₁ e₂ :=
  (rfl)

/-- Evaluating the product equivalence `e₁.prodMap e₂` at `p` equals `(e₁ p.1, e₂ p.2)`. -/
@[simp, grind =]
theorem prodMap_apply (e₁ : PLEquivOn s t) (e₂ : PLEquivOn u w) (p : E × G) :
    e₁.prodMap e₂ p = (e₁ p.1, e₂ p.2) :=
  (rfl)

/-- The inverse of a product equivalence `e₁.prodMap e₂` is `e₁.symm.prodMap e₂.symm`. -/
@[simp, grind =]
theorem prodMap_symm (e₁ : PLEquivOn s t) (e₂ : PLEquivOn u w) :
    (e₁.prodMap e₂).symm = e₁.symm.prodMap e₂.symm :=
  (rfl)

end PLEquivOn

end PLEquivOn

end PiecewiseLinear

section ContinuousLinearEquivBridge

open PiecewiseLinear (PLEquivOn)

variable {E F : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- Every continuous linear equivalence `L : E ≃L[ℝ] F` restricts to a piecewise-linear
equivalence between any subset `s ⊆ E` and its image `L '' s ⊆ F`. -/
def ContinuousLinearEquiv.toPLEquivOn (L : E ≃L[ℝ] F) (s : Set E) :
    PLEquivOn s (L '' s) where
  toFun := L
  invFun := L.symm
  mapsTo_toFun := mapsTo_image L s
  mapsTo_invFun := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  leftInvOn' x _ := L.symm_apply_apply x
  rightInvOn' y _ := L.apply_symm_apply y
  isPLOn_toFun := isPLOn_continuousAffineMap (L : E →L[ℝ] F).toContinuousAffineMap s
  isPLOn_invFun := isPLOn_continuousAffineMap (L.symm : F →L[ℝ] E).toContinuousAffineMap (L '' s)

/-- Explicit coercion formula for `ContinuousLinearEquiv.toPLEquivOn`. -/
theorem ContinuousLinearEquiv.toPLEquivOn_def (L : E ≃L[ℝ] F) (s : Set E) :
    (L.toPLEquivOn s : E → F) = L :=
  (rfl)

/-- Evaluating `L.toPLEquivOn s` at `x` equals `L x`. -/
@[simp, grind =]
theorem ContinuousLinearEquiv.toPLEquivOn_apply (L : E ≃L[ℝ] F) (s : Set E) (x : E) :
    L.toPLEquivOn s x = L x :=
  (rfl)

/-- Evaluating `(L.toPLEquivOn s).symm` at `y` equals `L.symm y`. -/
@[simp, grind =]
theorem ContinuousLinearEquiv.toPLEquivOn_symm_apply (L : E ≃L[ℝ] F) (s : Set E) (y : F) :
    (L.toPLEquivOn s).symm y = L.symm y :=
  (rfl)

end ContinuousLinearEquivBridge

namespace PiecewiseLinear

section PLEquivOn

variable {E F G D : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  [AddCommGroup D] [Module ℝ D] [TopologicalSpace D]

namespace PLEquivOn

namespace IsPLHomeomorphic

variable {s : Set E} {t : Set F} {u : Set G} {w : Set D}

/-- Piecewise-linear homeomorphism of subsets is reflexive. -/
@[refl]
theorem refl (s : Set E) : IsPLHomeomorphic s s :=
  ⟨.refl s⟩

/-- Piecewise-linear homeomorphism of subsets is symmetric. -/
@[symm]
theorem symm (h : IsPLHomeomorphic s t) : IsPLHomeomorphic t s :=
  h.map PLEquivOn.symm

/-- Symmetry equivalence for `IsPLHomeomorphic`. -/
theorem comm : IsPLHomeomorphic s t ↔ IsPLHomeomorphic t s :=
  ⟨IsPLHomeomorphic.symm, IsPLHomeomorphic.symm⟩

/-- Piecewise-linear homeomorphism of subsets is transitive. -/
@[trans]
theorem trans (h₁ : IsPLHomeomorphic s t) (h₂ : IsPLHomeomorphic t u) : IsPLHomeomorphic s u :=
  Nonempty.map2 PLEquivOn.trans h₁ h₂

/-- Piecewise-linear homeomorphism of subsets is preserved under Cartesian products. -/
theorem prod (h₁ : IsPLHomeomorphic s t) (h₂ : IsPLHomeomorphic u w) :
    IsPLHomeomorphic (s ×ˢ u) (t ×ˢ w) :=
  Nonempty.map2 PLEquivOn.prodMap h₁ h₂

/-- Piecewise-linearly homeomorphic subsets are topologically homeomorphic. -/
theorem nonempty_homeomorph (h : IsPLHomeomorphic s t) : Nonempty (s ≃ₜ t) :=
  h.map PLEquivOn.toHomeomorph

/-- Connectedness is invariant under `IsPLHomeomorphic`. -/
theorem isConnected_iff (h : IsPLHomeomorphic s t) : IsConnected s ↔ IsConnected t := by
  obtain ⟨e⟩ := h
  exact e.isConnected_iff

end IsPLHomeomorphic

end PLEquivOn

end PLEquivOn

namespace PLEquivOn

section OrthantBridges

variable {ι : Type*} [Fintype ι]

/-- Bundled piecewise-linear equivalence flattening the frontier of the nonnegative orthant in
`(ι → ℝ) × ℝ` onto the whole coordinate space `ι → ℝ`. -/
noncomputable def orthantBoundaryPLEquivOn :
    PLEquivOn (frontier (Ici (0 : (ι → ℝ) × ℝ))) (univ : Set (ι → ℝ)) where
  toFun := orthantProjection
  invFun := orthantLift
  mapsTo_toFun := mapsTo_univ _ _
  mapsTo_invFun y _ := orthantLift_mem_frontier y
  leftInvOn' _ hp := orthantLift_orthantProjection hp
  rightInvOn' y _ := orthantProjection_orthantLift y
  isPLOn_toFun := isPLOn_continuousAffineMap orthantProjection.toContinuousAffineMap _
  isPLOn_invFun := isPiecewiseAffineOn_orthantLift.isPLOn

/-- Explicit forward map of `orthantBoundaryPLEquivOn`. -/
theorem orthantBoundaryPLEquivOn_def :
    (orthantBoundaryPLEquivOn (ι := ι) : (ι → ℝ) × ℝ → (ι → ℝ)) = orthantProjection :=
  (rfl)

/-- Evaluating `orthantBoundaryPLEquivOn` at `p` in coordinate `i` equals `p.1 i - p.2`. -/
@[simp, grind =]
theorem orthantBoundaryPLEquivOn_apply (p : (ι → ℝ) × ℝ) (i : ι) :
    orthantBoundaryPLEquivOn p i = p.1 i - p.2 :=
  orthantProjection_apply p i

/-- Evaluating `orthantBoundaryPLEquivOn.symm` at `y` equals `orthantLift y`. -/
@[simp, grind =]
theorem orthantBoundaryPLEquivOn_symm_apply (y : ι → ℝ) :
    (orthantBoundaryPLEquivOn (ι := ι)).symm y = orthantLift y :=
  (rfl)

/-- Bundled piecewise-linear equivalence flattening the solid nonnegative orthant in
`(ι → ℝ) × ℝ` onto the closed upper half-space `{q | 0 ≤ q.2}`. -/
noncomputable def orthantHalfSpacePLEquivOn :
    PLEquivOn (Ici (0 : (ι → ℝ) × ℝ)) {q : (ι → ℝ) × ℝ | 0 ≤ q.2} where
  toFun := orthantFlattening
  invFun := orthantFlattening.symm
  mapsTo_toFun p hp := (mem_nonnegOrthant_iff_nonneg_orthantFlattening_snd p).mp hp
  mapsTo_invFun q hq := by
    have hq' : 0 ≤ q.2 := hq
    exact (mem_nonnegOrthant_iff_nonneg_orthantFlattening_snd (orthantFlattening.symm q)).mpr
      (by simpa only [Homeomorph.apply_symm_apply] using hq')
  leftInvOn' p _ := orthantFlattening.symm_apply_apply p
  rightInvOn' q _ := orthantFlattening.apply_symm_apply q
  isPLOn_toFun := isPiecewiseAffineOn_orthantFlattening.isPLOn.mono (subset_univ _)
  isPLOn_invFun := isPiecewiseAffineOn_orthantFlattening_symm.isPLOn.mono (subset_univ _)

/-- Explicit forward map of `orthantHalfSpacePLEquivOn`. -/
theorem orthantHalfSpacePLEquivOn_def :
    (orthantHalfSpacePLEquivOn (ι := ι) : (ι → ℝ) × ℝ → (ι → ℝ) × ℝ) = orthantFlattening :=
  (rfl)

/-- Evaluating `orthantHalfSpacePLEquivOn` at `p` equals `orthantFlattening p`. -/
@[simp, grind =]
theorem orthantHalfSpacePLEquivOn_apply (p : (ι → ℝ) × ℝ) :
    orthantHalfSpacePLEquivOn p = orthantFlattening p :=
  (rfl)

/-- Evaluating `orthantHalfSpacePLEquivOn.symm` at `q` equals `orthantFlattening.symm q`. -/
@[simp, grind =]
theorem orthantHalfSpacePLEquivOn_symm_apply (q : (ι → ℝ) × ℝ) :
    (orthantHalfSpacePLEquivOn (ι := ι)).symm q = orthantFlattening.symm q :=
  (rfl)

end OrthantBridges

section AutomaticInverse

/-- If `f '' P = t` and `g` is a left inverse of `f` on `P`, then `g` is a right inverse of `f`
on `t`. -/
theorem rightInvOn_of_image_eq_of_leftInvOn {α β : Type*} {f : α → β} {g : β → α}
    {P : Set α} {t : Set β} (him : f '' P = t) (hleft : LeftInvOn g f P) :
    RightInvOn g f t := by
  intro y hy
  rw [← him] at hy
  obtain ⟨x, hxP, rfl⟩ := hy
  rw [hleft hxP]

section TopologicalVectorSpaces

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The image `t = f '' P` of a compact set `P` under a map `f` piecewise linear on `P` is
compact. -/
theorem IsPLOn.isCompact_of_image_eq {f : E → F} {P : Set E} {t : Set F}
    (hf : IsPLOn f P) (hP_cpt : IsCompact P) (him : f '' P = t) : IsCompact t :=
  him ▸ hP_cpt.image_of_continuousOn hf.continuousOn

/-- If `P ⊆ E` is compact, `F` is Hausdorff, `f : E → F` is piecewise linear on `P` with
`f '' P = t`, and `g : F → E` maps `t` into `P` as a left inverse to `f` on `P`, then `g` is
automatically continuous on `t`. -/
theorem continuousOn_inv_of_isCompact_isPLOn [T2Space F] {f : E → F} {g : F → E}
    {P : Set E} {t : Set F} (hP_cpt : IsCompact P) (hf : IsPLOn f P) (him : f '' P = t)
    (hmaps : MapsTo g t P) (hleft : LeftInvOn g f P) : ContinuousOn g t := by
  have hright : RightInvOn g f t := rightInvOn_of_image_eq_of_leftInvOn him hleft
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro C hC
  rw [isClosed_induced_iff]
  refine ⟨f '' (P ∩ C),
    ((hP_cpt.inter_right hC).image_of_continuousOn
      (hf.continuousOn.mono inter_subset_left)).isClosed, ?_⟩
  ext ⟨y, hy⟩
  simp only [mem_preimage, mem_image, mem_inter_iff, domRestrict_apply]
  constructor
  · rintro ⟨x, ⟨hxP, hxC⟩, hfx⟩
    rwa [← hfx, hleft hxP]
  · intro hgyC
    exact ⟨g y, ⟨hmaps hy, hgyC⟩, hright hy⟩

end TopologicalVectorSpaces

section FiniteDimensional

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Automatic inverse PL regularity on compact convex polyhedra.** If `P ⊆ E` is a compact
convex polyhedron in a finite-dimensional real normed space, `f : E → F` is piecewise linear on
`P` into a finite-dimensional real normed space `F` with `f '' P = t`, and `g : F → E` maps `t`
into `P` with `LeftInvOn g f P`, then `g` is automatically piecewise linear on `t`. -/
theorem isPLOn_inv_of_isCompact_isConvexPolyhedron {f : E → F} {g : F → E}
    {P : Set E} {t : Set F} (hP_poly : IsConvexPolyhedron P) (hP_cpt : IsCompact P)
    (hf : IsPLOn f P) (him : f '' P = t) (hmaps : MapsTo g t P) (hleft : LeftInvOn g f P) :
    IsPLOn g t := by
  have hright : RightInvOn g f t := rightInvOn_of_image_eq_of_leftInvOn him hleft
  have hcont : ContinuousOn g t := continuousOn_inv_of_isCompact_isPLOn hP_cpt hf him hmaps hleft
  rw [isPLOn_iff_forall_isPLWithinAt]
  intro a ha
  refine (hf.isPLWithinAt (hmaps ha)).of_local_left_inverse hP_poly (hcont a ha) ha ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact ⟨hmaps hy, hright hy⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact hleft hz

/-- Under the hypotheses of `isPLOn_inv_of_isCompact_isConvexPolyhedron`, the inverse map `g`
admits a globally finite piecewise-affine decomposition on `t`. -/
theorem isPiecewiseAffineOn_inv_of_isCompact_isConvexPolyhedron {f : E → F} {g : F → E}
    {P : Set E} {t : Set F} (hP_poly : IsConvexPolyhedron P) (hP_cpt : IsCompact P)
    (hf : IsPLOn f P) (him : f '' P = t) (hmaps : MapsTo g t P) (hleft : LeftInvOn g f P) :
    IsPiecewiseAffineOn g t :=
  (isPLOn_inv_of_isCompact_isConvexPolyhedron hP_poly hP_cpt hf him hmaps
    hleft).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    (IsPLOn.isCompact_of_image_eq hf hP_cpt him)

/-- Construct a bundled `PLEquivOn P t` on a compact convex polyhedron `P` from a forward PL map
`f` with `f '' P = t` and a set-theoretic left inverse `g` mapping `t` into `P`, without assuming
continuity or PL regularity of `g`. -/
def ofIsCompactIsConvexPolyhedron {f : E → F} {g : F → E}
    {P : Set E} {t : Set F} (hP_poly : IsConvexPolyhedron P) (hP_cpt : IsCompact P)
    (hf : IsPLOn f P) (him : f '' P = t) (hmaps : MapsTo g t P) (hleft : LeftInvOn g f P) :
    PLEquivOn P t where
  toFun := f
  invFun := g
  mapsTo_toFun x hx := him ▸ ⟨x, hx, rfl⟩
  mapsTo_invFun := hmaps
  leftInvOn' := hleft
  rightInvOn' := rightInvOn_of_image_eq_of_leftInvOn him hleft
  isPLOn_toFun := hf
  isPLOn_invFun := isPLOn_inv_of_isCompact_isConvexPolyhedron hP_poly hP_cpt hf him hmaps hleft

/-- Explicit forward map of `PLEquivOn.ofIsCompactIsConvexPolyhedron`. -/
theorem ofIsCompactIsConvexPolyhedron_def {f : E → F} {g : F → E}
    {P : Set E} {t : Set F} (hP_poly : IsConvexPolyhedron P) (hP_cpt : IsCompact P)
    (hf : IsPLOn f P) (him : f '' P = t) (hmaps : MapsTo g t P) (hleft : LeftInvOn g f P) :
    (ofIsCompactIsConvexPolyhedron hP_poly hP_cpt hf him hmaps hleft : E → F) = f :=
  (rfl)

/-- Evaluating `PLEquivOn.ofIsCompactIsConvexPolyhedron` at `x` equals `f x`. -/
@[simp, grind =]
theorem ofIsCompactIsConvexPolyhedron_apply {f : E → F} {g : F → E}
    {P : Set E} {t : Set F} (hP_poly : IsConvexPolyhedron P) (hP_cpt : IsCompact P)
    (hf : IsPLOn f P) (him : f '' P = t) (hmaps : MapsTo g t P) (hleft : LeftInvOn g f P)
    (x : E) :
    ofIsCompactIsConvexPolyhedron hP_poly hP_cpt hf him hmaps hleft x = f x :=
  (rfl)

/-- Evaluating `(PLEquivOn.ofIsCompactIsConvexPolyhedron ...).symm` at `y` equals `g y`. -/
@[simp, grind =]
theorem ofIsCompactIsConvexPolyhedron_symm_apply {f : E → F} {g : F → E}
    {P : Set E} {t : Set F} (hP_poly : IsConvexPolyhedron P) (hP_cpt : IsCompact P)
    (hf : IsPLOn f P) (him : f '' P = t) (hmaps : MapsTo g t P) (hleft : LeftInvOn g f P)
    (y : F) :
    (ofIsCompactIsConvexPolyhedron hP_poly hP_cpt hf him hmaps hleft).symm y = g y :=
  (rfl)

end FiniteDimensional

end AutomaticInverse

section Witnesses

private lemma isConvexPolyhedron_Icc_neg_one_one : IsConvexPolyhedron (Icc (-1 : ℝ) 1) := by
  let g₁ : ℝ →ᴬ[ℝ] ℝ :=
    (-(ContinuousLinearMap.id ℝ ℝ)).toContinuousAffineMap + ContinuousAffineMap.const ℝ ℝ (-1)
  let g₂ : ℝ →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap + ContinuousAffineMap.const ℝ ℝ (-1)
  have h1 : Ici (-1 : ℝ) = {x : ℝ | g₁ x ≤ 0} := by
    ext x
    simp only [g₁, mem_Ici, mem_ofPred_eq, ContinuousAffineMap.add_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, neg_apply,
      ContinuousLinearMap.id_apply, ContinuousAffineMap.coe_const, Function.const_apply]
    constructor <;> intro h <;> linarith
  have h2 : Iic (1 : ℝ) = {x : ℝ | g₂ x ≤ 0} := by
    ext x
    simp only [g₂, mem_Iic, mem_ofPred_eq, ContinuousAffineMap.add_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.id_apply,
      ContinuousAffineMap.coe_const, Function.const_apply]
    constructor <;> intro h <;> linarith
  have hIcc : Icc (-1 : ℝ) 1 = Ici (-1 : ℝ) ∩ Iic (1 : ℝ) := by
    ext x
    rfl
  rw [hIcc, h1, h2]
  exact (isConvexPolyhedron_setOf_le g₁).inter (isConvexPolyhedron_setOf_le g₂)

/-- Positive non-vacuity witness on `ℝ`: `[-1, 1]` and `[-1, 2]` are PL homeomorphic via a
piecewise-linear equivalence (`x ↦ if x ≤ 0 then x else 2 * x`, built through
`PLEquivOn.ofIsCompactIsConvexPolyhedron`) that agrees with no continuous affine map on
`[-1, 1]`. -/
theorem isPLHomeomorphic_Icc_neg_one_one_Icc_neg_one_two :
    IsPLHomeomorphic (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 2) ∧
      ∃ e : PLEquivOn (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 2),
        ¬∃ A : ℝ →ᴬ[ℝ] ℝ, EqOn e A (Icc (-1 : ℝ) 1) := by
  let f : ℝ → ℝ := fun x ↦ if x ≤ 0 then x else 2 * x
  let g : ℝ → ℝ := fun y ↦ if y ≤ 0 then y else y / 2
  have hf : IsPLOn f (Icc (-1 : ℝ) 1) := by
    refine isPLOn_of_eqOn_Iic_of_eqOn_Ici (A := ContinuousAffineMap.id ℝ ℝ)
      (B := ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) _
    · simp [f, mem_Iic.mp hx]
    · rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hpos
      · simp [f]
      · simp [f, not_le.mpr hpos]
  have him : f '' Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 2 := by
    ext y
    simp only [mem_image, mem_Icc, f]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
      by_cases hx0 : x ≤ 0
      · simp only [hx0, ite_true]
        exact ⟨hx1, by linarith⟩
      · simp only [hx0, ite_false]
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy1, hy2⟩
      by_cases hy0 : y ≤ 0
      · exact ⟨y, ⟨hy1, by linarith⟩, by simp [hy0]⟩
      · refine ⟨y / 2, ⟨by linarith, by linarith⟩, ?_⟩
        have hy2pos : ¬(y / 2 ≤ 0) := by linarith
        simp only [hy2pos, ite_false]
        ring
  have hmaps : MapsTo g (Icc (-1 : ℝ) 2) (Icc (-1 : ℝ) 1) := by
    rintro y ⟨hy1, hy2⟩
    simp only [mem_Icc, g]
    by_cases hy0 : y ≤ 0
    · simp only [hy0, ite_true]
      exact ⟨hy1, by linarith⟩
    · simp only [hy0, ite_false]
      exact ⟨by linarith, by linarith⟩
  have hleft : LeftInvOn g f (Icc (-1 : ℝ) 1) := by
    intro x _
    simp only [f, g]
    by_cases hx0 : x ≤ 0
    · simp [hx0]
    · have h2x : ¬(2 * x ≤ 0) := by linarith
      simp only [hx0, h2x, ite_false]
      ring
  let e := ofIsCompactIsConvexPolyhedron
    isConvexPolyhedron_Icc_neg_one_one isCompact_Icc hf him hmaps hleft
  refine ⟨⟨e⟩, e, ?_⟩
  rintro ⟨A, hA⟩
  have hm1 : e (-1) = A (-1) := hA ⟨by norm_num, by norm_num⟩
  have h0 : e 0 = A 0 := hA ⟨by norm_num, by norm_num⟩
  have hp1 : e 1 = A 1 := hA ⟨by norm_num, by norm_num⟩
  have hmid : A ((2⁻¹ : ℝ) • (-1 : ℝ) + (2⁻¹ : ℝ) • (1 : ℝ)) =
      (2⁻¹ : ℝ) • A (-1) + (2⁻¹ : ℝ) • A 1 :=
    Convex.combo_affine_apply (f := (A : ℝ →ᵃ[ℝ] ℝ)) (by norm_num)
  have hmid0 : (2⁻¹ : ℝ) • (-1 : ℝ) + (2⁻¹ : ℝ) • (1 : ℝ) = 0 := by norm_num
  rw [hmid0, ← h0, ← hm1, ← hp1] at hmid
  simp only [e, ofIsCompactIsConvexPolyhedron_apply, f] at hmid
  norm_num at hmid

/-- Negative non-tautology witness on `ℝ`: the compact interval `[0, 1]` and the two-point set
`{0, 1}` are not piecewise-linearly homeomorphic. -/
theorem not_isPLHomeomorphic_Icc_zero_one_pair :
    ¬IsPLHomeomorphic (Icc (0 : ℝ) 1) ({0, 1} : Set ℝ) := by
  intro h
  have hconn : IsConnected ({0, 1} : Set ℝ) :=
    h.isConnected_iff.mp (isConnected_Icc zero_le_one)
  obtain ⟨z, -, hzIio, hzIoi⟩ := hconn.isPreconnected (Iio (2⁻¹ : ℝ)) (Ioi (2⁻¹ : ℝ))
    isOpen_Iio isOpen_Ioi
    (fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact Or.inl (by norm_num)
      · exact Or.inr (by norm_num))
    ⟨0, Or.inl rfl, by norm_num⟩
    ⟨1, Or.inr rfl, by norm_num⟩
  exact lt_asymm (a := z) hzIio hzIoi

end Witnesses

end PLEquivOn

end PiecewiseLinear
