module

public import Mathlib.CategoryTheory.Equivalence
public import PaperLib.Algebra.Order.SkewBoolean.RightNormalBand

/-!
# Presheaves of Sets over Meet-Semilattices and Equivalence with Right Normal Bands

This module develops presheaves of sets over a meet-semilattice $E$ (with total space $X$,
projection $p \colon X \to E$, and functorial restriction maps), global support
(surjectivity of $p$), the induced right normal band structure $(X, \circ)$, the natural partial
order $x \le y \iff x = y\vert_{p(x)}^{p(y)}$, compatibility $x \sim y$, the order-compatibility
characterizations, reflection of the partial order by $p$, joins over a lattice base, morphisms of
presheaves, and the equivalence of categories between presheaves of sets with global support and
right normal bands.

## Main definitions

- `PaperLib.MeetSemilatticePresheaf`, `PaperLib.MeetSemilatticePresheaf.Fiber`,
  `PaperLib.MeetSemilatticePresheaf.fiberRes`, `PaperLib.MeetSemilatticePresheaf.HasGlobalSupport`:
  presheaves of sets over meet-semilattices, fibers, fiber restrictions, and global support.
- `PaperLib.IndexedMeetSemilatticePresheaf`, `PaperLib.IndexedMeetSemilatticePresheaf.TotalSpace`,
  `PaperLib.IndexedMeetSemilatticePresheaf.instMeetSemilatticePresheaf`: fiber-indexed
  presentation of presheaves and its total-space presheaf instance.
- `PaperLib.MeetSemilatticePresheaf.bandOp`,
  `PaperLib.MeetSemilatticePresheaf.instRightNormalBand`,
  `PaperLib.MeetSemilatticePresheaf.instPartialOrder`,
  `PaperLib.MeetSemilatticePresheaf.Compatible`: induced right normal band structure, natural
  partial order, and compatibility relation.
- `PaperLib.MeetSemilatticePresheafHom`, `PaperLib.MeetSemilatticePresheafHom.id`,
  `PaperLib.MeetSemilatticePresheafHom.funLikeOfHasGlobalSupport`,
  `PaperLib.MeetSemilatticePresheafHom.comp`,
  `PaperLib.MeetSemilatticePresheafHom.toRightNormalBandHom`: presheaf morphisms and their
  underlying right normal band homomorphisms.
- `PaperLib.RightNormalBand.PresheafCarrier`,
  `PaperLib.RightNormalBand.PresheafCarrier.liftRes`,
  `PaperLib.RightNormalBand.PresheafCarrier.instMeetSemilatticePresheaf`,
  `PaperLib.RightNormalBand.PresheafCarrier.bandEquiv`,
  `PaperLib.RightNormalBand.PresheafCarrier.mapHom`: canonical presheaf associated to a right
  normal band.
- `PaperLib.GlobalSupportPresheafCat`, `PaperLib.GlobalSupportPresheafCat.of`,
  `PaperLib.baseToQuotient`, `PaperLib.quotientToBase`,
  `PaperLib.presheafToRightNormalBandFunctor`, `PaperLib.rightNormalBandToPresheafFunctor`,
  `PaperLib.presheafUnitHom`, `PaperLib.presheafUnitInv`, `PaperLib.presheafUnitIso`,
  `PaperLib.presheafCounitIso`, `PaperLib.presheafRightNormalBandEquivalence`: category of
  presheaves with global support and categorical equivalence with `PaperLib.RightNormalBandCat`.

## Main results

- `PaperLib.MeetSemilatticePresheaf.iUnion_fiber`,
  `PaperLib.MeetSemilatticePresheaf.disjoint_fiber_of_ne`,
  `PaperLib.MeetSemilatticePresheaf.hasGlobalSupport_iff`,
  `PaperLib.MeetSemilatticePresheaf.hasGlobalSupport_iff_fiber_nonempty`,
  `PaperLib.IndexedMeetSemilatticePresheaf.hasGlobalSupport_iff_nonempty`: fiber decomposition and
  characterizations of global support.
- `PaperLib.MeetSemilatticePresheaf.mul_def`, `PaperLib.MeetSemilatticePresheaf.proj_mul`,
  `PaperLib.MeetSemilatticePresheaf.greensR_iff_proj_eq`: properties of the induced band and
  its $\mathcal{R}$-relation.
- `PaperLib.MeetSemilatticePresheaf.le_def`, `PaperLib.MeetSemilatticePresheaf.proj_le_of_le`,
  `PaperLib.MeetSemilatticePresheaf.proj_mono`, `PaperLib.MeetSemilatticePresheaf.eq_res_of_le`,
  `PaperLib.MeetSemilatticePresheaf.res_le`, `PaperLib.MeetSemilatticePresheaf.mul_le_right`,
  `PaperLib.MeetSemilatticePresheaf.le_iff_eq_mul`,
  `PaperLib.MeetSemilatticePresheaf.le_iff_natLE`,
  `PaperLib.MeetSemilatticePresheaf.compatible_iff_mul_comm`,
  `PaperLib.MeetSemilatticePresheaf.compatible_iff_bandCompatible`,
  `PaperLib.MeetSemilatticePresheaf.isGLB_mul_of_compatible`,
  `PaperLib.MeetSemilatticePresheaf.compatible_of_le_of_le`,
  `PaperLib.MeetSemilatticePresheaf.le_of_compatible_of_proj_le`,
  `PaperLib.MeetSemilatticePresheaf.eq_of_le_of_le_of_proj_eq`,
  `PaperLib.MeetSemilatticePresheaf.existsUnique_le_and_proj_eq`,
  `PaperLib.MeetSemilatticePresheaf.compatible_of_isLUB`,
  `PaperLib.MeetSemilatticePresheaf.proj_isLUB_eq_sup`: order, compatibility, reflection, and join
  results.
- `PaperLib.MeetSemilatticePresheafHom.ext_of_hasGlobalSupport`,
  `PaperLib.MeetSemilatticePresheafHom.map_mul`, `PaperLib.MeetSemilatticePresheafHom.monotone`,
  `PaperLib.RightNormalBand.PresheafCarrier.hasGlobalSupport`: morphism and global support
  properties.
- `PaperLib.MeetSemilatticePresheaf.exists_nontrivial_hasGlobalSupport`,
  `PaperLib.MeetSemilatticePresheaf.exists_nontrivial_not_hasGlobalSupport`: nontrivial positive
  and negative witnesses for global support.

## References

- Ganna Kudryavtseva, *A refinement of Stone duality to skew Boolean algebras*, Algebra
  Universalis (2012), doi:10.1007/s00012-012-0192-1.
- Jonathan Leech, *Skew Boolean algebras*, Algebra Universalis (1990),
  doi:10.1007/bf01188995.
- Jonathan Leech, *Normal skew lattices*, Semigroup Forum **44** (1992), no. 1, 1–8,
  doi:10.1007/bf02574320.
- John M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press (1995),
  ISBN 0-19-851194-9, doi:10.1093/oso/9780198511946.001.0001.
-/

public section

namespace PaperLib

universe u v w u'

/-! ### Presheaves of sets over meet-semilattices -/

/-- A presheaf of sets over a meet-semilattice `E`, presented by its total space `X`,
projection `proj : X → E`, and functorial restriction maps `res x e h` for `e ≤ proj x`. -/
class MeetSemilatticePresheaf (X : Type u) (E : outParam (Type v)) [SemilatticeInf E] where
  /-- Projection assigning each section its base element in `E`. -/
  proj : X → E
  /-- Restriction of a section `x` from `proj x` to any lower base element `e ≤ proj x`. -/
  res : (x : X) → (e : E) → e ≤ proj x → X
  /-- Restriction to `e` lands in the fiber over `e`. -/
  proj_res : ∀ (x : X) (e : E) (h : e ≤ proj x), proj (res x e h) = e
  /-- Restricting a section to its own base element is the identity. -/
  res_self : ∀ (x : X), res x (proj x) le_rfl = x
  /-- Functoriality of restriction along a chain `f ≤ e ≤ proj x`. -/
  res_res : ∀ (x : X) (e f : E) (he : e ≤ proj x) (hf : f ≤ e),
    res (res x e he) f ((proj_res x e he).symm ▸ hf) = res x f (hf.trans he)

namespace MeetSemilatticePresheaf

attribute [simp, grind =] proj_res res_self

/-- The fiber of a presheaf `X` over a base element `e : E`. -/
@[expose] def Fiber (X : Type u) {E : Type v} [SemilatticeInf E] [MeetSemilatticePresheaf X E]
    (e : E) : Set X := {x : X | proj x = e}

/-- The total space `X` is the union of all its fibers. -/
theorem iUnion_fiber (X : Type u) {E : Type v} [SemilatticeInf E] [MeetSemilatticePresheaf X E] :
    (⋃ e : E, Fiber X e) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Fiber, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨proj x, rfl⟩

/-- A presheaf of sets `X` over `E` has global support if its projection `proj : X → E` is
surjective (equivalently, every fiber is nonempty). -/
@[expose] def HasGlobalSupport (X : Type u) (E : Type v) [SemilatticeInf E]
    [MeetSemilatticePresheaf X E] : Prop :=
  Function.Surjective (proj (X := X) (E := E))

section Basic
variable {X : Type u} {E : Type v} [SemilatticeInf E] [MeetSemilatticePresheaf X E]

/-- Congruence of restriction in the target base element (proof-irrelevant in the inequality). -/
theorem res_congr {x : X} {e₁ e₂ : E} (h : e₁ = e₂) (h₁ : e₁ ≤ proj x)
    (h₂ : e₂ ≤ proj x) : res x e₁ h₁ = res x e₂ h₂ := by
  subst h; rfl

/-- Restricting a section `x` to an element equal to `proj x` returns `x`. -/
theorem res_eq_self_of_eq {x : X} {e : E} (he : e = proj x) (hle : e ≤ proj x) :
    res x e hle = x := by subst he; exact res_self x

/-- Functoriality of restriction with an arbitrary proof of `f ≤ proj (res x e he)`. -/
@[simp, grind =] theorem res_res_eq (x : X) {e f : E} (he : e ≤ proj x)
    (hf : f ≤ proj (res x e he)) :
    res (res x e he) f hf = res x f ((proj_res x e he ▸ hf).trans he) :=
  res_res x e f he (proj_res x e he ▸ hf)

@[simp, grind =] theorem mem_fiber_iff {x : X} {e : E} : x ∈ Fiber X e ↔ proj x = e := Iff.rfl

/-- Fibers over distinct base elements are disjoint. -/
theorem disjoint_fiber_of_ne {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    Disjoint (Fiber X e₁) (Fiber X e₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)

/-- Restriction map between fibers `Fiber X e → Fiber X f` for `f ≤ e`. -/
@[expose] def fiberRes {e f : E} (h : f ≤ e) (x : Fiber X e) : Fiber X f :=
  ⟨res x.1 f (h.trans_eq x.2.symm), proj_res x.1 f (h.trans_eq x.2.symm)⟩

@[simp, grind =] theorem fiberRes_coe {e f : E} (h : f ≤ e) (x : Fiber X e) :
    (fiberRes h x : X) = res x.1 f (h.trans_eq x.2.symm) := rfl

@[simp, grind =] theorem fiberRes_self (e : E) (x : Fiber X e) : fiberRes (le_refl e) x = x :=
  Subtype.ext (res_eq_self_of_eq x.2.symm ((le_refl e).trans_eq x.2.symm))

@[simp, grind =] theorem fiberRes_comp {e f g : E} (hef : f ≤ e) (hfg : g ≤ f) (x : Fiber X e) :
    fiberRes hfg (fiberRes hef x) = fiberRes (hfg.trans hef) x :=
  Subtype.ext (res_res_eq x.1 (hef.trans_eq x.2.symm) _)

theorem hasGlobalSupport_iff :
    HasGlobalSupport X E ↔ Function.Surjective (proj (X := X) (E := E)) := Iff.rfl

/-- A presheaf has global support iff every fiber over `E` is nonempty. -/
theorem hasGlobalSupport_iff_fiber_nonempty :
    HasGlobalSupport X E ↔ ∀ e : E, (Fiber X e).Nonempty := Iff.rfl

end Basic
end MeetSemilatticePresheaf

/-- Fiber-indexed presentation of a presheaf of sets over a meet-semilattice `E`: a family of
fiber types `fiber e` equipped with functorial restriction maps `restrict hef : fiber e → fiber f`
for `f ≤ e`. -/
structure IndexedMeetSemilatticePresheaf (E : Type v) [SemilatticeInf E] where
  /-- The fiber type over each base element `e : E`. -/
  fiber : E → Type u
  /-- Restriction map from `fiber e` to `fiber f` for `f ≤ e`. -/
  restrict : ∀ {e f : E}, f ≤ e → fiber e → fiber f
  /-- Restriction along reflexivity is the identity. -/
  restrict_id : ∀ (e : E) (x : fiber e), restrict le_rfl x = x
  /-- Restriction is functorial along `g ≤ f ≤ e`. -/
  restrict_comp : ∀ {e f g : E} (hef : f ≤ e) (hfg : g ≤ f) (x : fiber e),
    restrict hfg (restrict hef x) = restrict (hfg.trans hef) x

namespace IndexedMeetSemilatticePresheaf
variable {E : Type v} [SemilatticeInf E]

/-- Total space `Σ e : E, P.fiber e` of an indexed presheaf over `E`. -/
abbrev TotalSpace (P : IndexedMeetSemilatticePresheaf.{u} E) : Type (max u v) := Sigma P.fiber

/-- Every fiber-indexed presheaf induces a `MeetSemilatticePresheaf` on its `TotalSpace`. -/
instance instMeetSemilatticePresheaf (P : IndexedMeetSemilatticePresheaf.{u} E) :
    MeetSemilatticePresheaf P.TotalSpace E where
  proj x := x.1
  res x e h := ⟨e, P.restrict h x.2⟩
  proj_res _ _ _ := rfl
  res_self x := Sigma.ext rfl (heq_of_eq (P.restrict_id x.1 x.2))
  res_res x _ _ he hf := Sigma.ext rfl (heq_of_eq (P.restrict_comp he hf x.2))

@[simp, grind =] theorem proj_mk (P : IndexedMeetSemilatticePresheaf.{u} E) (e : E)
    (x : P.fiber e) : MeetSemilatticePresheaf.proj (⟨e, x⟩ : P.TotalSpace) = e := rfl

@[simp, grind =] theorem res_mk (P : IndexedMeetSemilatticePresheaf.{u} E) {e f : E}
    (x : P.fiber e) (h : f ≤ e) :
    MeetSemilatticePresheaf.res (⟨e, x⟩ : P.TotalSpace) f h = ⟨f, P.restrict h x⟩ := rfl

/-- An indexed presheaf has global support iff every fiber type `P.fiber e` is nonempty. -/
theorem hasGlobalSupport_iff_nonempty (P : IndexedMeetSemilatticePresheaf.{u} E) :
    MeetSemilatticePresheaf.HasGlobalSupport P.TotalSpace E ↔
      ∀ e : E, Nonempty (P.fiber e) := by
  refine ⟨fun h e ↦ ?_, fun h e ↦ ?_⟩
  · obtain ⟨⟨e', x⟩, hx⟩ := h e
    dsimp only [proj_mk] at hx
    exact ⟨hx ▸ x⟩
  · obtain ⟨x⟩ := h e
    exact ⟨⟨e, x⟩, rfl⟩

end IndexedMeetSemilatticePresheaf

/-! ### Induced right normal band structure -/

namespace MeetSemilatticePresheaf

section Band
variable {X : Type u} {E : Type v} [SemilatticeInf E] [MeetSemilatticePresheaf X E]

/-- Binary right normal band operation $x \circ y = y\vert_{p(x) \wedge p(y)}^{p(y)}$ on a presheaf
of sets over a meet-semilattice. -/
@[expose] def bandOp (x y : X) : X := res y (proj x ⊓ proj y) inf_le_right

/-- Every presheaf of sets over a meet-semilattice carries a canonical `RightNormalBand` structure
given by `x * y = res y (proj x ⊓ proj y) inf_le_right`. -/
instance instRightNormalBand : RightNormalBand X where
  toSemigroup :=
    { mul := bandOp
      mul_assoc := fun x y z ↦ by
        change res z (proj (res y (proj x ⊓ proj y) inf_le_right) ⊓ proj z) inf_le_right =
          res (res z (proj y ⊓ proj z) inf_le_right)
            (proj x ⊓ proj (res z (proj y ⊓ proj z) inf_le_right)) inf_le_right
        rw [res_res_eq]
        exact res_congr (by rw [proj_res, proj_res, inf_assoc]) _ _ }
  mul_idem x := by
    change res x (proj x ⊓ proj x) inf_le_right = x
    exact res_eq_self_of_eq (inf_idem (proj x)) _
  mul_right_comm_band x y z := by
    change res z (proj (res y (proj x ⊓ proj y) inf_le_right) ⊓ proj z) inf_le_right =
      res z (proj (res x (proj y ⊓ proj x) inf_le_right) ⊓ proj z) inf_le_right
    exact res_congr (by rw [proj_res, proj_res, inf_comm (proj x) (proj y)]) _ _

/-- Explicit formula for the induced multiplication on a presheaf of sets. -/
theorem mul_def (x y : X) : x * y = res y (proj x ⊓ proj y) inf_le_right := rfl

/-- The projection of a presheaf converts multiplication into binary meet in the base. -/
@[simp, grind =] theorem proj_mul (x y : X) : proj (x * y) = proj x ⊓ proj y :=
  proj_res y (proj x ⊓ proj y) inf_le_right

/-- Two sections in a presheaf of sets are $\mathcal{R}$-equivalent in the induced right normal
band iff they lie in the same fiber. -/
theorem greensR_iff_proj_eq {x y : X} : RightNormalBand.GreensR x y ↔ proj x = proj y := by
  rw [RightNormalBand.greensR_iff]
  refine ⟨fun ⟨hxy, hyx⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h1 : proj x ⊓ proj y = proj y := by rw [← proj_mul, hxy]
    have h2 : proj y ⊓ proj x = proj x := by rw [← proj_mul, hyx]
    rw [inf_comm] at h2
    exact h2.symm.trans h1
  · exact ⟨by rw [mul_def]; exact res_eq_self_of_eq (by rw [h, inf_idem]) _,
      by rw [mul_def]; exact res_eq_self_of_eq (by rw [h, inf_idem]) _⟩

end Band

/-! ### Natural partial order, compatibility, reflection, and joins -/

section OrderAndCompatibility
variable {X : Type u} {E : Type v} [SemilatticeInf E] [MeetSemilatticePresheaf X E]

/-- Natural partial order on a presheaf of sets:
$x \le y \iff p(x) \le p(y) \text{ and } x = y\vert_{p(x)}^{p(y)}$. -/
@[expose, instance_reducible] def instPartialOrder : PartialOrder X where
  le x y := ∃ h : proj x ≤ proj y, x = res y (proj x) h
  le_refl x := ⟨le_rfl, (res_self x).symm⟩
  le_trans x y z hxy hyz := by
    rcases hxy with ⟨h1, hx⟩
    rcases hyz with ⟨h2, hy⟩
    refine ⟨h1.trans h2, ?_⟩
    have hres : ∀ (u v : X), u = v → ∀ (hu : proj x ≤ proj u) (hv : proj x ≤ proj v),
        res u (proj x) hu = res v (proj x) hv := by rintro u _ rfl _ _; rfl
    exact hx.trans ((hres y (res z (proj y) h2) hy h1 (by rw [proj_res]; exact h1)).trans
      (res_res_eq z h2 _))
  le_antisymm x y hxy hyx := by
    rcases hxy with ⟨h1, hx⟩
    rcases hyx with ⟨h2, _⟩
    exact hx.trans (res_eq_self_of_eq (le_antisymm h1 h2) h1)

scoped[PaperLib] attribute [instance] MeetSemilatticePresheaf.instPartialOrder

/-- Definitional characterization of the natural partial order on a presheaf of sets. -/
theorem le_def {x y : X} : x ≤ y ↔ ∃ h : proj x ≤ proj y, x = res y (proj x) h := Iff.rfl

/-- The projection preserves order: `x ≤ y → proj x ≤ proj y`. -/
theorem proj_le_of_le {x y : X} (h : x ≤ y) : proj x ≤ proj y := h.1

/-- Monotonicity of `proj` for the natural partial order. -/
theorem proj_mono : Monotone (proj (X := X) (E := E)) := fun _ _ h ↦ proj_le_of_le h

/-- If `x ≤ y`, then `x` equals the restriction of `y` to `proj x`. -/
theorem eq_res_of_le {x y : X} (h : x ≤ y) : x = res y (proj x) (proj_le_of_le h) := h.2

/-- Every restriction of `x` lies below `x` in the natural partial order. -/
theorem res_le (x : X) {e : E} (h : e ≤ proj x) : res x e h ≤ x :=
  ⟨by rw [proj_res]; exact h, (res_congr (proj_res x e h) _ h).symm⟩

/-- Every product `x * y` lies below its right factor `y` in the natural partial order. -/
theorem mul_le_right (x y : X) : x * y ≤ y := res_le y inf_le_right

/-- Two sections `x, y` of a presheaf are compatible if they admit a greatest lower bound `z`
whose projection is `proj x ⊓ proj y`. -/
@[expose] def Compatible (x y : X) : Prop :=
  ∃ z : X, IsGLB ({x, y} : Set X) z ∧ proj z = proj x ⊓ proj y

/-- Definitional unfolding of presheaf compatibility. -/
theorem compatible_def {x y : X} :
    Compatible x y ↔ ∃ z : X, IsGLB ({x, y} : Set X) z ∧ proj z = proj x ⊓ proj y := Iff.rfl

/-- Every section is compatible with itself. -/
theorem Compatible.refl (x : X) : Compatible x x :=
  ⟨x, by rw [Set.pair_eq_singleton]; exact isGLB_singleton, (inf_idem (proj x)).symm⟩

/-- Presheaf compatibility is symmetric. -/
theorem Compatible.symm {x y : X} (h : Compatible x y) : Compatible y x := by
  rcases h with ⟨z, hglb, hproj⟩
  exact ⟨z, by rwa [Set.pair_comm], by rw [hproj, inf_comm]⟩

/-- Natural partial order on a presheaf coincides with `x = x * y`. -/
theorem le_iff_eq_mul {x y : X} : x ≤ y ↔ x = x * y := by
  refine ⟨fun ⟨hle, hx⟩ ↦ ?_, fun h ↦ h ▸ mul_le_right x y⟩
  rw [mul_def]
  exact hx.trans (res_congr (inf_eq_left.mpr hle).symm hle inf_le_right)

/-- The natural partial order on a presheaf coincides with `RightNormalBand.NatLE`. -/
theorem le_iff_natLE {x y : X} : x ≤ y ↔ RightNormalBand.NatLE x y := by
  rw [le_iff_eq_mul, RightNormalBand.natLE_iff]

/-- Two elements below a common upper bound with the same projection are equal. -/
theorem eq_of_le_of_le_of_proj_eq {x y z : X} (hxz : x ≤ z) (hyz : y ≤ z)
    (hproj : proj x = proj y) : x = y := by
  rw [eq_res_of_le hxz, eq_res_of_le hyz]
  exact res_congr hproj (proj_le_of_le hxz) (proj_le_of_le hyz)

private theorem isGLB_mul_of_mul_comm {x y : X} (hcomm : x * y = y * x) :
    IsGLB ({x, y} : Set X) (x * y) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    rcases hu with rfl | rfl
    · rw [hcomm]; exact mul_le_right y u
    · exact mul_le_right x u
  · intro w hw
    have hwx : RightNormalBand.NatLE w x := le_iff_natLE.mp (hw (Set.mem_insert x {y}))
    have hwy : RightNormalBand.NatLE w y := le_iff_natLE.mp (hw (Set.mem_insert_of_mem x rfl))
    exact le_iff_natLE.mpr
      ((RightNormalBand.natLE_mul_iff_of_compatible hcomm).mpr ⟨hwx, hwy⟩)

/-- Presheaf compatibility coincides with commutativity in the induced right normal band. -/
theorem compatible_iff_mul_comm {x y : X} : Compatible x y ↔ x * y = y * x := by
  refine ⟨fun ⟨z, hglb, hproj⟩ ↦ ?_, fun hcomm ↦
    ⟨x * y, isGLB_mul_of_mul_comm hcomm, proj_mul x y⟩⟩
  have h1 : z = x * y := eq_of_le_of_le_of_proj_eq (hglb.1 (Set.mem_insert_of_mem x rfl))
    (mul_le_right x y) (hproj.trans (proj_mul x y).symm)
  have h2 : z = y * x := eq_of_le_of_le_of_proj_eq (hglb.1 (Set.mem_insert x {y}))
    (mul_le_right y x) (hproj.trans (by rw [inf_comm, ← proj_mul]))
  exact h1.symm.trans h2

/-- Presheaf compatibility coincides with `RightNormalBand.Compatible`. -/
theorem compatible_iff_bandCompatible {x y : X} :
    Compatible x y ↔ RightNormalBand.Compatible x y := by
  rw [compatible_iff_mul_comm, RightNormalBand.compatible_iff]

/-- For compatible sections `x` and `y`, their product `x * y` is their greatest lower bound in
the natural partial order. -/
theorem isGLB_mul_of_compatible {x y : X} (h : Compatible x y) :
    IsGLB ({x, y} : Set X) (x * y) :=
  isGLB_mul_of_mul_comm (compatible_iff_mul_comm.mp h)

/-- Sections with a common upper bound are compatible. -/
theorem compatible_of_le_of_le {x y z : X} (hxz : x ≤ z) (hyz : y ≤ z) : Compatible x y :=
  compatible_iff_bandCompatible.mpr
    (RightNormalBand.Compatible.of_natLE_of_natLE
      (le_iff_natLE.mp hxz) (le_iff_natLE.mp hyz))

/-- Compatible sections whose projections satisfy `proj x ≤ proj y` satisfy `x ≤ y`. -/
theorem le_of_compatible_of_proj_le {x y : X} (h : Compatible x y) (hle : proj x ≤ proj y) :
    x ≤ y := by
  rw [le_iff_eq_mul, compatible_iff_mul_comm.mp h, mul_def]
  exact (res_eq_self_of_eq (inf_eq_right.mpr hle) inf_le_right).symm

/-- Reflection of the partial order by `proj`: for every `b ≤ proj x`, there is a unique section
`y ≤ x` with `proj y = b`. -/
theorem existsUnique_le_and_proj_eq (x : X) {b : E} (hb : b ≤ proj x) :
    ∃! y : X, y ≤ x ∧ proj y = b := by
  refine ⟨res x b hb, ⟨res_le x hb, proj_res x b hb⟩, ?_⟩
  rintro y ⟨hyx, hyproj⟩
  exact eq_of_le_of_le_of_proj_eq hyx (res_le x hb) (hyproj.trans (proj_res x b hb).symm)

end OrderAndCompatibility

section LatticeBase
variable {X : Type u} {B : Type v} [Lattice B] [MeetSemilatticePresheaf X B]

/-- Any two sections admitting a least upper bound are compatible. -/
theorem compatible_of_isLUB {x y z : X} (hz : IsLUB ({x, y} : Set X) z) : Compatible x y :=
  compatible_of_le_of_le (hz.1 (Set.mem_insert x {y})) (hz.1 (Set.mem_insert_of_mem x rfl))

/-- In a presheaf over a lattice, the projection preserves binary least upper bounds:
if `z` is a least upper bound of `{x, y}`, then `proj z = proj x ⊔ proj y`. -/
theorem proj_isLUB_eq_sup {x y z : X} (hz : IsLUB ({x, y} : Set X) z) :
    proj z = proj x ⊔ proj y := by
  have hxz : x ≤ z := hz.1 (Set.mem_insert x {y})
  have hyz : y ≤ z := hz.1 (Set.mem_insert_of_mem x rfl)
  have hsup : proj x ⊔ proj y ≤ proj z := sup_le (proj_le_of_le hxz) (proj_le_of_le hyz)
  let t : X := res z (proj x ⊔ proj y) hsup
  have htz : t ≤ z := res_le z hsup
  have hpt : proj t = proj x ⊔ proj y := proj_res z (proj x ⊔ proj y) hsup
  have hxt : x ≤ t :=
    le_of_compatible_of_proj_le (compatible_of_le_of_le hxz htz) (hpt ▸ le_sup_left)
  have hyt : y ≤ t :=
    le_of_compatible_of_proj_le (compatible_of_le_of_le hyz htz) (hpt ▸ le_sup_right)
  have hzt : z ≤ t := hz.2 fun u hu ↦ hu.elim (fun h ↦ h ▸ hxt) (fun h ↦ h ▸ hyt)
  rw [← le_antisymm htz hzt, hpt]

end LatticeBase
end MeetSemilatticePresheaf

/-! ### Morphisms of presheaves of sets -/

/-- A morphism between presheaves of sets over meet-semilattices consists of a map `toFun : X → Y`
and a meet-semilattice homomorphism `baseHom : InfHom E F` commuting with projection and
restriction. -/
@[ext]
structure MeetSemilatticePresheafHom (X : Type u) (E : Type v) (Y : Type w) (F : Type u')
    [SemilatticeInf E] [SemilatticeInf F]
    [MeetSemilatticePresheaf X E] [MeetSemilatticePresheaf Y F] where
  /-- The underlying map on total spaces. -/
  toFun : X → Y
  /-- The underlying meet-semilattice homomorphism on bases. -/
  baseHom : InfHom E F
  /-- Compatibility with projections: `proj (toFun x) = baseHom (proj x)`. -/
  proj_apply' : ∀ x : X,
    MeetSemilatticePresheaf.proj (toFun x) = baseHom (MeetSemilatticePresheaf.proj x)
  /-- Compatibility with restrictions: `toFun (res x e h) = res (toFun x) (baseHom e) ...`. -/
  apply_res' : ∀ (x : X) (e : E) (h : e ≤ MeetSemilatticePresheaf.proj x),
    toFun (MeetSemilatticePresheaf.res x e h) =
      MeetSemilatticePresheaf.res (toFun x) (baseHom e)
        ((proj_apply' x).symm ▸ OrderHomClass.mono baseHom h)

namespace MeetSemilatticePresheafHom

/-- The identity morphism on a presheaf of sets. -/
@[expose] def id (X : Type u) (E : Type v) [SemilatticeInf E] [MeetSemilatticePresheaf X E] :
    MeetSemilatticePresheafHom X E X E where
  toFun := _root_.id
  baseHom := InfHom.id E
  proj_apply' _ := rfl
  apply_res' _ _ _ := rfl

section Basic
variable {X : Type u} {E : Type v} {Y : Type w} {F : Type u'}
variable [SemilatticeInf E] [SemilatticeInf F]
variable [MeetSemilatticePresheaf X E] [MeetSemilatticePresheaf Y F]

/-- Coercion of a `MeetSemilatticePresheafHom` to its underlying function on total spaces. -/
instance instCoeFun : CoeFun (MeetSemilatticePresheafHom X E Y F) (fun _ ↦ X → Y) where
  coe := MeetSemilatticePresheafHom.toFun

/-- `FunLike` instance for `MeetSemilatticePresheafHom` when the domain has global support
(so `toFun` uniquely determines `baseHom`). -/
@[expose, instance_reducible]
def funLikeOfHasGlobalSupport (hsupp : MeetSemilatticePresheaf.HasGlobalSupport X E) :
    FunLike (MeetSemilatticePresheafHom X E Y F) X Y where
  coe := MeetSemilatticePresheafHom.toFun
  coe_injective f g h := by
    have hbase : f.baseHom = g.baseHom := by
      ext e
      obtain ⟨x, rfl⟩ := hsupp e
      rw [← f.proj_apply' x, ← g.proj_apply' x]
      exact congrArg MeetSemilatticePresheaf.proj (congrFun h x)
    exact MeetSemilatticePresheafHom.ext h hbase

@[simp] theorem coe_mk (f : X → Y) (b : InfHom E F)
    (hp : ∀ x : X, MeetSemilatticePresheaf.proj (f x) = b (MeetSemilatticePresheaf.proj x))
    (hr : ∀ (x : X) (e : E) (h : e ≤ MeetSemilatticePresheaf.proj x),
      f (MeetSemilatticePresheaf.res x e h) =
        MeetSemilatticePresheaf.res (f x) (b e) ((hp x).symm ▸ OrderHomClass.mono b h))
    (x : X) : MeetSemilatticePresheafHom.mk f b hp hr x = f x := rfl

@[simp, grind =] theorem proj_apply (f : MeetSemilatticePresheafHom X E Y F) (x : X) :
    MeetSemilatticePresheaf.proj (f x) = f.baseHom (MeetSemilatticePresheaf.proj x) :=
  f.proj_apply' x

/-- A presheaf morphism commutes with restriction. -/
theorem apply_res (f : MeetSemilatticePresheafHom X E Y F) (x : X) {e : E}
    (h : e ≤ MeetSemilatticePresheaf.proj x) :
    f (MeetSemilatticePresheaf.res x e h) =
      MeetSemilatticePresheaf.res (f x) (f.baseHom e)
        ((f.proj_apply x).symm ▸ OrderHomClass.mono f.baseHom h) :=
  f.apply_res' x e h

/-- On a presheaf with global support, a morphism is uniquely determined by its map on total
spaces (the base homomorphism is forced by `proj_apply`). -/
theorem ext_of_hasGlobalSupport (hsupp : MeetSemilatticePresheaf.HasGlobalSupport X E)
    {f g : MeetSemilatticePresheafHom X E Y F} (h : ∀ x : X, f x = g x) : f = g :=
  (funLikeOfHasGlobalSupport hsupp).coe_injective (funext h)

/-- Every presheaf morphism preserves the induced right normal band multiplication. -/
@[simp, grind =] theorem map_mul (f : MeetSemilatticePresheafHom X E Y F) (x y : X) :
    f (x * y) = f x * f y := by
  rw [MeetSemilatticePresheaf.mul_def, f.apply_res, MeetSemilatticePresheaf.mul_def]
  exact MeetSemilatticePresheaf.res_congr
    (by rw [map_inf, f.proj_apply, f.proj_apply]) _ _

/-- Every presheaf morphism is monotone for the natural partial order. -/
theorem monotone (f : MeetSemilatticePresheafHom X E Y F) : Monotone f := fun x y h ↦ by
  rw [MeetSemilatticePresheaf.le_iff_eq_mul] at h ⊢
  rw [← f.map_mul, ← h]

/-- Underlying right normal band homomorphism of a presheaf morphism. -/
@[expose] def toRightNormalBandHom (f : MeetSemilatticePresheafHom X E Y F) :
    RightNormalBandHom X Y where
  toFun := f
  map_mul' := f.map_mul

@[simp, grind =] theorem toRightNormalBandHom_apply (f : MeetSemilatticePresheafHom X E Y F)
    (x : X) : f.toRightNormalBandHom x = f x := rfl

end Basic

section Comp
variable {X : Type u} {E : Type v} {Y : Type w} {F : Type u'}
variable {Z : Type*} {G : Type*} {W : Type*} {H : Type*}
variable [SemilatticeInf E] [SemilatticeInf F] [SemilatticeInf G] [SemilatticeInf H]
variable [MeetSemilatticePresheaf X E] [MeetSemilatticePresheaf Y F]
variable [MeetSemilatticePresheaf Z G] [MeetSemilatticePresheaf W H]

@[simp, grind =] theorem id_apply (x : X) : id X E x = x := rfl

@[simp, grind =] theorem id_baseHom : (id X E).baseHom = InfHom.id E := rfl

/-- Composition of morphisms of presheaves of sets. -/
@[expose] def comp (g : MeetSemilatticePresheafHom Y F Z G)
    (f : MeetSemilatticePresheafHom X E Y F) : MeetSemilatticePresheafHom X E Z G where
  toFun x := g (f x)
  baseHom := g.baseHom.comp f.baseHom
  proj_apply' x := by rw [g.proj_apply, f.proj_apply]; rfl
  apply_res' x e h := by
    rw [f.apply_res, g.apply_res]
    exact MeetSemilatticePresheaf.res_congr rfl _ _

@[simp, grind =] theorem comp_apply (g : MeetSemilatticePresheafHom Y F Z G)
    (f : MeetSemilatticePresheafHom X E Y F) (x : X) : g.comp f x = g (f x) := rfl

@[simp, grind =] theorem comp_baseHom (g : MeetSemilatticePresheafHom Y F Z G)
    (f : MeetSemilatticePresheafHom X E Y F) :
    (g.comp f).baseHom = g.baseHom.comp f.baseHom := rfl

@[simp] theorem comp_id (f : MeetSemilatticePresheafHom X E Y F) :
    f.comp (id X E) = f := MeetSemilatticePresheafHom.ext rfl rfl

@[simp] theorem id_comp (f : MeetSemilatticePresheafHom X E Y F) :
    (id Y F).comp f = f := MeetSemilatticePresheafHom.ext rfl rfl

theorem comp_assoc (h : MeetSemilatticePresheafHom Z G W H)
    (g : MeetSemilatticePresheafHom Y F Z G) (f : MeetSemilatticePresheafHom X E Y F) :
    (h.comp g).comp f = h.comp (g.comp f) := MeetSemilatticePresheafHom.ext rfl rfl

@[simp] theorem toRightNormalBandHom_id :
    (id X E).toRightNormalBandHom = RightNormalBandHom.id X := rfl

@[simp] theorem toRightNormalBandHom_comp (g : MeetSemilatticePresheafHom Y F Z G)
    (f : MeetSemilatticePresheafHom X E Y F) :
    (g.comp f).toRightNormalBandHom = g.toRightNormalBandHom.comp f.toRightNormalBandHom := rfl

end Comp
end MeetSemilatticePresheafHom

/-! ### Presheaf associated to a right normal band -/

namespace RightNormalBand

/-- Carrier wrapper equipping a right normal band `S` with its canonical presheaf structure over
$S / \gamma$, avoiding `PartialOrder` and `RightNormalBand` instance diamonds on `S`. -/
@[ext]
structure PresheafCarrier (S : Type u) where
  /-- The underlying element of `S`. -/
  val : S

namespace PresheafCarrier

section Ops
variable {S : Type u} [RightNormalBand S]

/-- Lift left multiplication by a $\gamma$-class `q : Quotient S` to a well-defined map `S → S`:
on `proj y`, `liftRes x (proj y) = y * x`. -/
@[expose] def liftRes (x : S) (q : RightNormalBand.Quotient S) : S :=
  RightNormalBand.Quotient.lift (fun y ↦ y * x)
    (fun y₁ y₂ h ↦ by
      calc
        y₁ * x = y₂ * y₁ * x := by rw [h.2]
        _ = y₁ * y₂ * x := RightNormalBand.right_normal y₂ y₁ x
        _ = y₂ * x := by rw [h.1]) q

@[simp, grind =] theorem liftRes_proj (x y : S) :
    liftRes x (RightNormalBand.proj y) = y * x := rfl

/-- Canonical presheaf of sets over `RightNormalBand.Quotient S` associated to a right normal
band `S`, with projection `x ↦ proj x.val` and restriction `res x [y] _ = ⟨y * x.val⟩`. -/
instance instMeetSemilatticePresheaf :
    MeetSemilatticePresheaf (PresheafCarrier S) (RightNormalBand.Quotient S) where
  proj x := RightNormalBand.proj x.val
  res x q _ := ⟨liftRes x.val q⟩
  proj_res x q h := by
    induction q using RightNormalBand.Quotient.ind with
    | h y =>
      change RightNormalBand.proj (y * x.val) = RightNormalBand.proj y
      rw [RightNormalBand.proj_mul]
      exact inf_eq_left.mpr h
  res_self x := PresheafCarrier.ext (RightNormalBand.mul_self x.val)
  res_res x q₁ q₂ _ hq := by
    apply PresheafCarrier.ext
    induction q₁, q₂ using RightNormalBand.Quotient.ind₂ with
    | h y₁ y₂ =>
      change y₂ * (y₁ * x.val) = y₂ * x.val
      have hy : y₁ * y₂ = y₂ := RightNormalBand.proj_le_iff_mul_eq.mp hq
      rw [← mul_assoc, RightNormalBand.right_normal, hy]

@[simp, grind =] theorem proj_mk (x : S) :
    MeetSemilatticePresheaf.proj (PresheafCarrier.mk x) = RightNormalBand.proj x := rfl

@[simp, grind =] theorem res_proj (x : PresheafCarrier S) (y : S)
    (h : RightNormalBand.proj y ≤ MeetSemilatticePresheaf.proj x) :
    MeetSemilatticePresheaf.res x (RightNormalBand.proj y) h =
      PresheafCarrier.mk (y * x.val) := rfl

@[simp, grind =] theorem mul_val (x y : PresheafCarrier S) : (x * y).val = x.val * y.val := by
  rw [MeetSemilatticePresheaf.mul_def]
  change liftRes y.val (RightNormalBand.proj x.val ⊓ RightNormalBand.proj y.val) = x.val * y.val
  rw [← RightNormalBand.proj_mul, liftRes_proj, RightNormalBand.mul_self_right]

end Ops

/-- The canonical presheaf associated to a right normal band has global support. -/
theorem hasGlobalSupport (S : Type u) [RightNormalBand S] :
    MeetSemilatticePresheaf.HasGlobalSupport (PresheafCarrier S) (RightNormalBand.Quotient S) :=
  fun q ↦ let ⟨x, hx⟩ := RightNormalBand.proj_surjective S q; ⟨⟨x⟩, hx⟩

/-- The induced right normal band structure on `PresheafCarrier S` is canonically isomorphic
to `S`. -/
@[expose] def bandEquiv (S : Type u) [RightNormalBand S] :
    RightNormalBandEquiv (PresheafCarrier S) S where
  toFun := PresheafCarrier.val
  invFun := PresheafCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := mul_val x y

section Maps
variable {S : Type u} [RightNormalBand S]

@[simp, grind =] theorem bandEquiv_apply (x : PresheafCarrier S) : bandEquiv S x = x.val := rfl

@[simp, grind =] theorem bandEquiv_symm_apply (x : S) : (bandEquiv S).symm x = ⟨x⟩ := rfl

/-- Every right normal band homomorphism `f : S → T` induces a presheaf morphism
`PresheafCarrier S → PresheafCarrier T` over `f.quotientInfHom`. -/
@[expose] def mapHom {T : Type v} [RightNormalBand T] (f : RightNormalBandHom S T) :
    MeetSemilatticePresheafHom (PresheafCarrier S) (RightNormalBand.Quotient S)
      (PresheafCarrier T) (RightNormalBand.Quotient T) where
  toFun x := ⟨f x.val⟩
  baseHom := f.quotientInfHom
  proj_apply' _ := rfl
  apply_res' x q h := by
    induction q using RightNormalBand.Quotient.ind with
    | h y => exact PresheafCarrier.ext (map_mul f y x.val)

@[simp, grind =] theorem mapHom_apply {T : Type v} [RightNormalBand T]
    (f : RightNormalBandHom S T) (x : PresheafCarrier S) : mapHom f x = ⟨f x.val⟩ := rfl

@[simp, grind =] theorem mapHom_baseHom {T : Type v} [RightNormalBand T]
    (f : RightNormalBandHom S T) : (mapHom f).baseHom = f.quotientInfHom := rfl

end Maps
end PresheafCarrier
end RightNormalBand

/-! ### Category `GlobalSupportPresheafCat` and categorical equivalence -/

/-- The category of presheaves of sets with global support over meet-semilattices. -/
structure GlobalSupportPresheafCat : Type (u + 1) where
  /-- The underlying total space. -/
  carrier : Type u
  /-- The underlying base meet-semilattice. -/
  base : Type u
  /-- Meet-semilattice structure on `base`. -/
  [semilattice : SemilatticeInf base]
  /-- Presheaf structure of `carrier` over `base`. -/
  [presheaf : MeetSemilatticePresheaf carrier base]
  /-- Global support witness: `proj : carrier → base` is surjective. -/
  globalSupport : MeetSemilatticePresheaf.HasGlobalSupport carrier base

attribute [instance] GlobalSupportPresheafCat.semilattice GlobalSupportPresheafCat.presheaf

namespace GlobalSupportPresheafCat

open CategoryTheory

/-- Coercion from an object of `GlobalSupportPresheafCat` to its total space. -/
instance instCoeSort : CoeSort GlobalSupportPresheafCat.{u} (Type u) :=
  ⟨GlobalSupportPresheafCat.carrier⟩

attribute [coe] GlobalSupportPresheafCat.carrier

/-- Bundle a presheaf with global support as an object of `GlobalSupportPresheafCat`. -/
abbrev of (X : Type u) (E : Type u) [SemilatticeInf E] [MeetSemilatticePresheaf X E]
    (h : MeetSemilatticePresheaf.HasGlobalSupport X E) : GlobalSupportPresheafCat.{u} :=
  ⟨X, E, h⟩

/-- Category structure on `GlobalSupportPresheafCat` with `MeetSemilatticePresheafHom`
morphisms. -/
instance instLargeCategory : LargeCategory.{u} GlobalSupportPresheafCat.{u} where
  Hom P Q := MeetSemilatticePresheafHom P P.base Q Q.base
  id P := MeetSemilatticePresheafHom.id P P.base
  comp f g := g.comp f
  id_comp _ := MeetSemilatticePresheafHom.comp_id _
  comp_id _ := MeetSemilatticePresheafHom.id_comp _
  assoc _ _ _ := MeetSemilatticePresheafHom.comp_assoc _ _ _

/-- Identity morphism in `GlobalSupportPresheafCat` as a `MeetSemilatticePresheafHom`. -/
@[simp, grind =] theorem id_eq (P : GlobalSupportPresheafCat.{u}) :
    (𝟙 P : P ⟶ P) = MeetSemilatticePresheafHom.id P P.base := rfl

/-- Composition in `GlobalSupportPresheafCat` as `MeetSemilatticePresheafHom.comp`. -/
@[simp, grind =] theorem comp_eq {P Q R : GlobalSupportPresheafCat.{u}}
    (f : P ⟶ Q) (g : Q ⟶ R) : f ≫ g = g.comp f := rfl

/-- Two morphisms in `GlobalSupportPresheafCat` are equal iff they agree on total spaces. -/
@[ext] theorem hom_ext {P Q : GlobalSupportPresheafCat.{u}} {f g : P ⟶ Q}
    (h : ∀ x : P, f.toFun x = g.toFun x) : f = g :=
  MeetSemilatticePresheafHom.ext_of_hasGlobalSupport P.globalSupport h

end GlobalSupportPresheafCat

section Equivalence

open CategoryTheory

/-- The base meet-semilattice of a presheaf with global support maps canonically to the
$\gamma$-quotient of its induced right normal band: $E \to X / \gamma$. -/
@[expose] noncomputable def baseToQuotient {X : Type u} {E : Type v} [SemilatticeInf E]
    [MeetSemilatticePresheaf X E] (hsupp : MeetSemilatticePresheaf.HasGlobalSupport X E) :
    InfHom E (RightNormalBand.Quotient X) where
  toFun e := RightNormalBand.proj (Classical.choose (hsupp e))
  map_inf' e₁ e₂ := by
    rw [← RightNormalBand.proj_mul, RightNormalBand.proj_eq_iff,
      MeetSemilatticePresheaf.greensR_iff_proj_eq, MeetSemilatticePresheaf.proj_mul,
      Classical.choose_spec (hsupp (e₁ ⊓ e₂)), Classical.choose_spec (hsupp e₁),
      Classical.choose_spec (hsupp e₂)]

@[simp, grind =] theorem baseToQuotient_proj {X : Type u} {E : Type v} [SemilatticeInf E]
    [MeetSemilatticePresheaf X E] (hsupp : MeetSemilatticePresheaf.HasGlobalSupport X E) (x : X) :
    baseToQuotient hsupp (MeetSemilatticePresheaf.proj x) = RightNormalBand.proj x := by
  change RightNormalBand.proj (Classical.choose (hsupp (MeetSemilatticePresheaf.proj x))) =
    RightNormalBand.proj x
  rw [RightNormalBand.proj_eq_iff, MeetSemilatticePresheaf.greensR_iff_proj_eq]
  exact Classical.choose_spec (hsupp (MeetSemilatticePresheaf.proj x))

/-- Canonical meet-semilattice homomorphism $X / \gamma \to E$ induced by `proj`. -/
@[expose] def quotientToBase (X : Type u) (E : Type v) [SemilatticeInf E]
    [MeetSemilatticePresheaf X E] : InfHom (RightNormalBand.Quotient X) E where
  toFun := RightNormalBand.Quotient.lift MeetSemilatticePresheaf.proj
    (fun _ _ h ↦ MeetSemilatticePresheaf.greensR_iff_proj_eq.mp h)
  map_inf' q₁ q₂ := by
    induction q₁, q₂ using RightNormalBand.Quotient.ind₂ with
    | h x y =>
      rw [← RightNormalBand.proj_mul, RightNormalBand.Quotient.lift_proj,
        RightNormalBand.Quotient.lift_proj, RightNormalBand.Quotient.lift_proj,
        MeetSemilatticePresheaf.proj_mul]

@[simp, grind =] theorem quotientToBase_proj {X : Type u} {E : Type v} [SemilatticeInf E]
    [MeetSemilatticePresheaf X E] (x : X) :
    quotientToBase X E (RightNormalBand.proj x) = MeetSemilatticePresheaf.proj x := rfl

/-- Forward functor from presheaves of sets with global support to right normal bands. -/
@[expose] def presheafToRightNormalBandFunctor :
    GlobalSupportPresheafCat.{u} ⥤ RightNormalBandCat.{u} where
  obj P := RightNormalBandCat.of P
  map f := f.toRightNormalBandHom
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp, grind =] theorem presheafToRightNormalBandFunctor_obj (P : GlobalSupportPresheafCat.{u}) :
    presheafToRightNormalBandFunctor.obj P = RightNormalBandCat.of P := rfl

@[simp, grind =] theorem presheafToRightNormalBandFunctor_map
    {P Q : GlobalSupportPresheafCat.{u}} (f : P ⟶ Q) :
    presheafToRightNormalBandFunctor.map f = f.toRightNormalBandHom := rfl

/-- Backward functor from right normal bands to presheaves of sets with global support. -/
@[expose] def rightNormalBandToPresheafFunctor :
    RightNormalBandCat.{u} ⥤ GlobalSupportPresheafCat.{u} where
  obj S := GlobalSupportPresheafCat.of (RightNormalBand.PresheafCarrier S)
    (RightNormalBand.Quotient S) (RightNormalBand.PresheafCarrier.hasGlobalSupport S)
  map f := RightNormalBand.PresheafCarrier.mapHom f
  map_id S := MeetSemilatticePresheafHom.ext_of_hasGlobalSupport
    (RightNormalBand.PresheafCarrier.hasGlobalSupport S) fun _ ↦ rfl
  map_comp _ _ := MeetSemilatticePresheafHom.ext_of_hasGlobalSupport
    (RightNormalBand.PresheafCarrier.hasGlobalSupport _) fun _ ↦ rfl

@[simp, grind =] theorem rightNormalBandToPresheafFunctor_obj (S : RightNormalBandCat.{u}) :
    rightNormalBandToPresheafFunctor.obj S =
      GlobalSupportPresheafCat.of (RightNormalBand.PresheafCarrier S)
        (RightNormalBand.Quotient S) (RightNormalBand.PresheafCarrier.hasGlobalSupport S) := rfl

@[simp, grind =] theorem rightNormalBandToPresheafFunctor_map
    {S T : RightNormalBandCat.{u}} (f : S ⟶ T) :
    rightNormalBandToPresheafFunctor.map f = RightNormalBand.PresheafCarrier.mapHom f := rfl

/-- Component of the unit isomorphism `P ⟶ G (F P)` on a presheaf with global support. -/
@[expose] noncomputable def presheafUnitHom (P : GlobalSupportPresheafCat.{u}) :
    MeetSemilatticePresheafHom P P.base
      (RightNormalBand.PresheafCarrier P) (RightNormalBand.Quotient P) where
  toFun x := ⟨x⟩
  baseHom := baseToQuotient P.globalSupport
  proj_apply' x := (baseToQuotient_proj P.globalSupport x).symm
  apply_res' x e h := by
    apply RightNormalBand.PresheafCarrier.ext
    have hy : MeetSemilatticePresheaf.proj (Classical.choose (P.globalSupport e)) = e :=
      Classical.choose_spec (P.globalSupport e)
    change MeetSemilatticePresheaf.res x e h = Classical.choose (P.globalSupport e) * x
    rw [MeetSemilatticePresheaf.mul_def]
    exact MeetSemilatticePresheaf.res_congr (by rw [hy, inf_eq_left.mpr h]) _ _

/-- Inverse component of the unit isomorphism `G (F P) ⟶ P`. -/
@[expose] def presheafUnitInv (P : GlobalSupportPresheafCat.{u}) :
    MeetSemilatticePresheafHom
      (RightNormalBand.PresheafCarrier P) (RightNormalBand.Quotient P) P P.base where
  toFun x := x.val
  baseHom := quotientToBase P P.base
  proj_apply' _ := rfl
  apply_res' x q h := by
    induction q using RightNormalBand.Quotient.ind with
    | h y =>
      change y * x.val = MeetSemilatticePresheaf.res x.val (MeetSemilatticePresheaf.proj y) _
      rw [MeetSemilatticePresheaf.mul_def]
      exact MeetSemilatticePresheaf.res_congr
        (inf_eq_left.mpr (OrderHomClass.mono (quotientToBase P P.base) h)) _ _

/-- Unit natural isomorphism `𝟭 GlobalSupportPresheafCat ≅ F ⋙ G`. -/
@[expose] noncomputable def presheafUnitIso :
    𝟭 GlobalSupportPresheafCat.{u} ≅
      presheafToRightNormalBandFunctor ⋙ rightNormalBandToPresheafFunctor :=
  NatIso.ofComponents
    (fun P ↦ ⟨presheafUnitHom P, presheafUnitInv P,
      GlobalSupportPresheafCat.hom_ext fun _ ↦ rfl,
      GlobalSupportPresheafCat.hom_ext fun _ ↦ rfl⟩)
    (fun _ ↦ GlobalSupportPresheafCat.hom_ext fun _ ↦ rfl)

@[simp, grind =] theorem presheafUnitIso_hom_app_apply (P : GlobalSupportPresheafCat.{u})
    (x : P) : (presheafUnitIso.hom.app P).toFun x = ⟨x⟩ := rfl

@[simp, grind =] theorem presheafUnitIso_inv_app_apply (P : GlobalSupportPresheafCat.{u})
    (x : RightNormalBand.PresheafCarrier P) : (presheafUnitIso.inv.app P).toFun x = x.val := rfl

/-- Counit natural isomorphism `G ⋙ F ≅ 𝟭 RightNormalBandCat`. -/
@[expose] def presheafCounitIso :
    rightNormalBandToPresheafFunctor ⋙ presheafToRightNormalBandFunctor ≅
      𝟭 RightNormalBandCat.{u} :=
  NatIso.ofComponents
    (fun S ↦ RightNormalBandCat.isoOfEquiv (RightNormalBand.PresheafCarrier.bandEquiv S))
    (fun _ ↦ RightNormalBandHom.ext_fun fun _ ↦ rfl)

@[simp, grind =] theorem presheafCounitIso_hom_app_apply (S : RightNormalBandCat.{u})
    (x : RightNormalBand.PresheafCarrier S) : (presheafCounitIso.hom.app S).toFun x = x.val := rfl

@[simp, grind =] theorem presheafCounitIso_inv_app_apply (S : RightNormalBandCat.{u})
    (x : S) : (presheafCounitIso.inv.app S).toFun x = ⟨x⟩ := rfl

/-- The category of presheaves of sets with global support over meet-semilattices is equivalent
to the category of right normal bands. -/
@[expose] noncomputable def presheafRightNormalBandEquivalence :
    GlobalSupportPresheafCat.{u} ≌ RightNormalBandCat.{u} where
  functor := presheafToRightNormalBandFunctor
  inverse := rightNormalBandToPresheafFunctor
  unitIso := presheafUnitIso
  counitIso := presheafCounitIso
  functor_unitIso_comp _ := RightNormalBandHom.ext_fun fun _ ↦ rfl

end Equivalence

/-! ### Nontrivial positive and negative witnesses for global support -/

namespace MeetSemilatticePresheaf

private def partialBoolFiber : Bool → Type
  | false => Bool
  | true => PEmpty

private def partialBoolPresheaf : IndexedMeetSemilatticePresheaf Bool where
  fiber := partialBoolFiber
  restrict {e f} h x := match e, f, x with
    | false, false, x => x
    | false, true, _ => absurd h (by decide)
    | true, _, x => PEmpty.elim x
  restrict_id e x := match e, x with | false, _ => rfl | true, x => PEmpty.elim x
  restrict_comp {e f g} hef hfg x := match e, f, g, x with
    | false, false, false, _ => rfl
    | false, false, true, _ => absurd hfg (by decide)
    | false, true, _, _ => absurd hef (by decide)
    | true, _, _, x => PEmpty.elim x

private def globalBoolPresheaf : IndexedMeetSemilatticePresheaf Bool where
  fiber _ := Bool
  restrict _ x := x
  restrict_id _ _ := rfl
  restrict_comp _ _ _ := rfl

/-- Positive non-vacuity witness: there exists a nontrivial presheaf over a nontrivial
meet-semilattice (`Bool`) that has global support. -/
theorem exists_nontrivial_hasGlobalSupport :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeetSemilatticePresheaf X Bool),
      HasGlobalSupport X Bool :=
  ⟨globalBoolPresheaf.TotalSpace,
    ⟨⟨⟨false, false⟩, ⟨true, false⟩,
      fun h ↦ Bool.false_ne_true (congrArg Sigma.fst h)⟩⟩,
    inferInstance,
    (globalBoolPresheaf.hasGlobalSupport_iff_nonempty).mpr fun _ ↦ ⟨false⟩⟩

/-- Negative witness: there exists a nontrivial presheaf over a nontrivial meet-semilattice
(`Bool`) that does not have global support. -/
theorem exists_nontrivial_not_hasGlobalSupport :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeetSemilatticePresheaf X Bool),
      ¬ HasGlobalSupport X Bool :=
  ⟨partialBoolPresheaf.TotalSpace,
    ⟨⟨⟨false, (false : Bool)⟩, ⟨false, (true : Bool)⟩,
      fun h ↦ Bool.false_ne_true (eq_of_heq (Sigma.mk.inj h).2)⟩⟩,
    inferInstance,
    fun hsupp ↦ let ⟨x⟩ := (partialBoolPresheaf.hasGlobalSupport_iff_nonempty).mp hsupp true
      PEmpty.elim x⟩

end MeetSemilatticePresheaf

end PaperLib
