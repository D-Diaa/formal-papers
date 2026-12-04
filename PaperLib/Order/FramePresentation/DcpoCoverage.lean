module

public import PaperLib.Order.FramePresentation.Basic
public import PaperLib.Order.FramePresentation.Preframe

/-!
# Dcpo Presentations and the Vickers–Townsend Dcpo Coverage Theorem

Develops formal directed-complete poset (dcpo) relations (`Order.DcpoRel`), universal dcpo
presentations (`Order.PresentedDcpo`) in the same universe `Type u` as the generator preorder
`G : Type u` via the smallest sub-dcpo of a presented frame and the principal Scott-open filter
embedding (`Order.ScottOpenUpperSet`), the **Vickers–Townsend Dcpo Coverage Theorem**
identifying the frame presented by a bounded distributive lattice modulo meet- and join-stable dcpo
relations with the presented dcpo, and a `[Nontrivial]` hypothesis-sharpness counterexample on
`Bool × Bool`.

## Main declarations

- `Order.DcpoRel`, `Order.DcpoRel.Holds`, `Order.DcpoRel.AllHold`, `Order.DcpoRel.IsDirected`,
  `Order.DcpoRel.toFrameRel`, `Order.DcpoRel.toFrameRels`, `Order.DcpoRel.countable_toFrameRels`:
  formal dcpo relations `(A, B)` representing `⨆↑_{a ∈ A} f a ≤ ⨆↑_{b ∈ B} f b` and their
  frame-relation translation.
- `Order.IsDcpoTypeRel`, `Order.IsDcpoCongruenceStable`: syntactic and congruence-level stability
  of a directed dcpo relation set under `(· ⊓ c)` and `(· ⊔ c)`.
- `Order.IsSubDcpo`, `Order.dcpoClosure`, `Order.ScottOpenUpperSet`,
  `Order.principalScottFilter`: sub-dcpo closure and principal Scott-open filters.
- `Order.PresentedDcpo`, `Order.PresentedDcpo.gen`, `Order.PresentedDcpo.allHold_gen`,
  `Order.PresentedDcpo.lift`, `Order.PresentedDcpo.hom_ext`, `Order.PresentedDcpo.liftEquiv`:
  universal dcpo presented by a preorder `G : Type u` and `R : Set (DcpoRel G)`.
- `Order.dcpoCoverageOrderIsoOfStable`, `Order.dcpoCoverageOrderIso`,
  `Order.dcpoCoverageOrderIso_gen`, `Order.dcpoCoverageOrderIso_symm_gen`: the Vickers–Townsend
  Dcpo Coverage Theorem.
- `Order.nonStableDcpoRels`, `Order.not_isDcpoTypeRel_nonStableDcpoRels`,
  `Order.isEmpty_presentedFrame_orderIso_presentedDcpo_nonStableDcpoRels`: `[Nontrivial]`
  hypothesis-sharpness counterexample on `Bool × Bool`.
-/

@[expose] public section

universe u

namespace Order

/-! ### Formal dcpo relations and frame translation -/

/-- A formal dcpo relation `(A, B)` over `G : Type u`, representing
`⨆↑_{a ∈ A} f a ≤ ⨆↑_{b ∈ B} f b`. -/
abbrev DcpoRel (G : Type u) : Type u := Set G × Set G

namespace DcpoRel
variable {G : Type u}

section Preorder
variable {Q : Type*} [Preorder Q]

/-- Satisfaction of a formal dcpo relation `r : DcpoRel G` in a preorder `Q` under `f : G → Q`:
every least upper bound `u` of `f '' r.2` bounds `f a` for all `a ∈ r.1`. -/
def Holds (f : G → Q) (r : DcpoRel G) : Prop :=
  ∀ ⦃u : Q⦄, IsLUB (f '' r.2) u → ∀ a ∈ r.1, f a ≤ u

lemma holds_def (f : G → Q) (r : DcpoRel G) :
    Holds f r = (∀ ⦃u : Q⦄, IsLUB (f '' r.2) u → ∀ a ∈ r.1, f a ≤ u) := rfl
@[grind =] lemma holds_iff {f : G → Q} {r : DcpoRel G} :
    Holds f r ↔ ∀ ⦃u : Q⦄, IsLUB (f '' r.2) u → ∀ a ∈ r.1, f a ≤ u := Iff.rfl

/-- Satisfaction of all dcpo relations in `R : Set (DcpoRel G)` under `f : G → Q`. -/
def AllHold (f : G → Q) (R : Set (DcpoRel G)) : Prop := ∀ r ∈ R, Holds f r

lemma allHold_def (f : G → Q) (R : Set (DcpoRel G)) : AllHold f R = (∀ r ∈ R, Holds f r) := rfl
@[grind =] lemma allHold_iff {f : G → Q} {R : Set (DcpoRel G)} :
    AllHold f R ↔ ∀ r ∈ R, Holds f r := Iff.rfl
@[simp] lemma allHold_empty (f : G → Q) : AllHold f (∅ : Set (DcpoRel G)) :=
  fun _ h ↦ False.elim (Set.notMem_empty _ h)
@[simp, grind =] lemma allHold_singleton {f : G → Q} {r : DcpoRel G} :
    AllHold f {r} ↔ Holds f r := Set.forall_mem_singleton
@[simp, grind =] lemma allHold_insert {f : G → Q} {r : DcpoRel G} {R : Set (DcpoRel G)} :
    AllHold f (insert r R) ↔ Holds f r ∧ AllHold f R := Set.forall_mem_insert
@[simp, grind =] lemma allHold_union {f : G → Q} {R₁ R₂ : Set (DcpoRel G)} :
    AllHold f (R₁ ∪ R₂) ↔ AllHold f R₁ ∧ AllHold f R₂ := Set.forall_mem_union

/-- `DcpoRel.AllHold` is antitone in `R`. -/
theorem AllHold.mono {f : G → Q} {R₁ R₂ : Set (DcpoRel G)} (hR : R₁ ⊆ R₂)
    (h : AllHold f R₂) : AllHold f R₁ := fun r hr ↦ h r (hR hr)
end Preorder

/-- Every relation in `R : Set (DcpoRel G)` has nonempty upward-directed left- and right-hand
sides in `G`. -/
def IsDirected [Preorder G] (R : Set (DcpoRel G)) : Prop :=
  ∀ r ∈ R, r.1.Nonempty ∧ DirectedOn (· ≤ ·) r.1 ∧ r.2.Nonempty ∧ DirectedOn (· ≤ ·) r.2

lemma isDirected_def [Preorder G] (R : Set (DcpoRel G)) :
    IsDirected R =
      (∀ r ∈ R, r.1.Nonempty ∧ DirectedOn (· ≤ ·) r.1 ∧ r.2.Nonempty ∧ DirectedOn (· ≤ ·) r.2) :=
  rfl
@[grind =] lemma isDirected_iff [Preorder G] {R : Set (DcpoRel G)} :
    IsDirected R ↔
      ∀ r ∈ R, r.1.Nonempty ∧ DirectedOn (· ≤ ·) r.1 ∧ r.2.Nonempty ∧ DirectedOn (· ≤ ·) r.2 :=
  Iff.rfl

/-- In a complete lattice `M`, `DcpoRel.Holds f r` is equivalent to
`(⨆ a ∈ r.1, f a) ≤ (⨆ b ∈ r.2, f b)`. -/
theorem holds_iff_iSup_le {M : Type*} [CompleteLattice M] {f : G → M} {r : DcpoRel G} :
    Holds f r ↔ (⨆ a ∈ r.1, f a) ≤ (⨆ b ∈ r.2, f b) := by
  rw [holds_iff]
  simp only [isLUB_iff_sSup_eq, sSup_image]
  exact ⟨fun h ↦ iSup₂_le fun a ha ↦ h rfl a ha,
    fun h u hu a ha ↦ hu ▸ (le_biSup (fun b ↦ f b) ha).trans h⟩

/-- In a dcpo `Q`, when `f '' r.1` and `f '' r.2` are nonempty and upward-directed,
`DcpoRel.Holds f r` is equivalent to `directedSup (f '' r.1) ... ≤ directedSup (f '' r.2) ...`. -/
theorem holds_iff_directedSup_le {Q : Type*} [PartialOrder Q] [IsDirectedComplete Q]
    {f : G → Q} {r : DcpoRel G} (hne₁ : (f '' r.1).Nonempty)
    (hdir₁ : DirectedOn (· ≤ ·) (f '' r.1)) (hne₂ : (f '' r.2).Nonempty)
    (hdir₂ : DirectedOn (· ≤ ·) (f '' r.2)) :
    Holds f r ↔ directedSup (f '' r.1) hne₁ hdir₁ ≤ directedSup (f '' r.2) hne₂ hdir₂ := by
  have hlub₁ := isLUB_directedSup hne₁ hdir₁
  have hlub₂ := isLUB_directedSup hne₂ hdir₂
  refine ⟨fun h ↦ hlub₁.2 ?_, fun h u hu a ha ↦ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact h hlub₂ a ha
  · obtain rfl : u = directedSup (f '' r.2) hne₂ hdir₂ := hu.unique hlub₂
    exact (hlub₁.1 ⟨a, ha, rfl⟩).trans h

/-- Scott-continuous maps (`ScottContinuousHom`) preserve satisfaction of dcpo relations whose
right-hand image is nonempty and upward-directed. -/
theorem Holds.comp {Q₁ Q₂ : Type*} [Preorder Q₁] [IsDirectedComplete Q₁] [PartialOrder Q₂]
    {f : G → Q₁} {r : DcpoRel G} (hr : Holds f r) (hne₂ : (f '' r.2).Nonempty)
    (hdir₂ : DirectedOn (· ≤ ·) (f '' r.2)) (h : ScottContinuousHom Q₁ Q₂) : Holds (h ∘ f) r := by
  intro u₂ hu₂ a ha
  let u₁ := directedSup (f '' r.2) hne₂ hdir₂
  have hu₁_img : IsLUB ((h ∘ f) '' r.2) (h u₁) := by
    rw [Set.image_comp]; exact h.isLUB_image hne₂ hdir₂ (isLUB_directedSup hne₂ hdir₂)
  obtain rfl : u₂ = h u₁ := hu₂.unique hu₁_img
  exact OrderHomClass.mono h (hr (isLUB_directedSup hne₂ hdir₂) a ha)

/-- Translate `r : DcpoRel G` into a formal frame inequality in `FrameRel G`. -/
def toFrameRel (r : DcpoRel G) : FrameRel G :=
  .le (.iSup fun a : r.1 ↦ .gen a.1) (.iSup fun b : r.2 ↦ .gen b.1)

lemma toFrameRel_def (r : DcpoRel G) :
    toFrameRel r = .le (.iSup fun a : r.1 ↦ .gen a.1) (.iSup fun b : r.2 ↦ .gen b.1) := rfl

lemma holds_toFrameRel_iff {M : Type*} [CompleteLattice M] {f : G → M}
    {r : DcpoRel G} : (toFrameRel r).Holds f ↔ Holds f r := by
  rw [toFrameRel_def, FrameRel.holds_le, holds_iff_iSup_le]
  simp only [FrameExpr.eval_iSup, FrameExpr.eval_gen, iSup_subtype]

/-- Translate a set of dcpo relations `R : Set (DcpoRel G)` into `Set (FrameRel G)`. -/
def toFrameRels (R : Set (DcpoRel G)) : Set (FrameRel G) := toFrameRel '' R

lemma toFrameRels_def (R : Set (DcpoRel G)) : toFrameRels R = toFrameRel '' R := rfl

/-- Countability of `DcpoRel.toFrameRels R` from countability of `R`. -/
theorem countable_toFrameRels {R : Set (DcpoRel G)} (hR : R.Countable) :
    (toFrameRels R).Countable := hR.image toFrameRel
end DcpoRel

/-- `DcpoRel.toFrameRels R` holds in a complete lattice iff `DcpoRel.AllHold f R` holds. -/
theorem FrameRel.allHold_dcpoToFrameRels_iff {G : Type u} {M : Type*}
    [CompleteLattice M] {f : G → M} {R : Set (DcpoRel G)} :
    FrameRel.AllHold f (DcpoRel.toFrameRels R) ↔ DcpoRel.AllHold f R := by
  rw [FrameRel.allHold_iff, DcpoRel.toFrameRels_def, Set.forall_mem_image, DcpoRel.allHold_iff]
  exact forall₂_congr fun _ _ ↦ DcpoRel.holds_toFrameRel_iff

/-! ### Meet- and join-stability of dcpo relation sets -/

section LatticeStability
variable {G : Type u} [Lattice G]

/-- Syntactic dcpo-type stability of `R : Set (DcpoRel G)` on a lattice `G`: every `r ∈ R` has
nonempty upward-directed left- and right-hand sides, and for every `c : G`, both
`((· ⊓ c) '' r.1, (· ⊓ c) '' r.2)` and `((· ⊔ c) '' r.1, (· ⊔ c) '' r.2)` belong to `R`. -/
def IsDcpoTypeRel (R : Set (DcpoRel G)) : Prop :=
  ∀ r ∈ R,
    (r.1.Nonempty ∧ DirectedOn (· ≤ ·) r.1 ∧ r.2.Nonempty ∧ DirectedOn (· ≤ ·) r.2) ∧
    ∀ c : G, ((· ⊓ c) '' r.1, (· ⊓ c) '' r.2) ∈ R ∧ ((· ⊔ c) '' r.1, (· ⊔ c) '' r.2) ∈ R

lemma isDcpoTypeRel_def (R : Set (DcpoRel G)) :
    IsDcpoTypeRel R =
      (∀ r ∈ R,
        (r.1.Nonempty ∧ DirectedOn (· ≤ ·) r.1 ∧ r.2.Nonempty ∧ DirectedOn (· ≤ ·) r.2) ∧
        ∀ c : G, ((· ⊓ c) '' r.1, (· ⊓ c) '' r.2) ∈ R ∧ ((· ⊔ c) '' r.1, (· ⊔ c) '' r.2) ∈ R) :=
  rfl
@[grind =] lemma isDcpoTypeRel_iff {R : Set (DcpoRel G)} :
    IsDcpoTypeRel R ↔
      ∀ r ∈ R,
        (r.1.Nonempty ∧ DirectedOn (· ≤ ·) r.1 ∧ r.2.Nonempty ∧ DirectedOn (· ≤ ·) r.2) ∧
        ∀ c : G, ((· ⊓ c) '' r.1, (· ⊓ c) '' r.2) ∈ R ∧ ((· ⊔ c) '' r.1, (· ⊔ c) '' r.2) ∈ R :=
  Iff.rfl

/-- Every `IsDcpoTypeRel` relation set has directed sides (`DcpoRel.IsDirected`). -/
theorem IsDcpoTypeRel.isDirected {R : Set (DcpoRel G)} (hR : IsDcpoTypeRel R) :
    DcpoRel.IsDirected R := fun r hr ↦ (hR r hr).1
end LatticeStability

/-! ### Sub-dcpos and Scott-open filters -/

section SubDcpo
variable {P : Type*} [PartialOrder P] [IsDirectedComplete P]

/-- A subset `S : Set P` of a dcpo `P` is a *sub-dcpo* if it is closed under least upper bounds of
nonempty upward-directed subsets. -/
def IsSubDcpo (S : Set P) : Prop :=
  ∀ ⦃D : Set P⦄, D ⊆ S → (hne : D.Nonempty) → (hdir : DirectedOn (· ≤ ·) D) →
    directedSup D hne hdir ∈ S

lemma isSubDcpo_def (S : Set P) :
    IsSubDcpo S =
      (∀ ⦃D : Set P⦄, D ⊆ S → (hne : D.Nonempty) → (hdir : DirectedOn (· ≤ ·) D) →
        directedSup D hne hdir ∈ S) := rfl
@[grind =] lemma isSubDcpo_iff {S : Set P} :
    IsSubDcpo S ↔
      ∀ ⦃D : Set P⦄, D ⊆ S → (hne : D.Nonempty) → (hdir : DirectedOn (· ≤ ·) D) →
        directedSup D hne hdir ∈ S := Iff.rfl

/-- Arbitrary intersections of sub-dcpos are sub-dcpos. -/
theorem isSubDcpo_sInter {𝒮 : Set (Set P)} (h𝒮 : ∀ S ∈ 𝒮, IsSubDcpo S) :
    IsSubDcpo (⋂₀ 𝒮) := fun _ hD hne hdir _ hS ↦
  h𝒮 _ hS (hD.trans (Set.sInter_subset_of_mem hS)) hne hdir

/-- Smallest sub-dcpo of `P` containing `A : Set P`. -/
def dcpoClosure (A : Set P) : Set P := ⋂₀ {S : Set P | A ⊆ S ∧ IsSubDcpo S}

lemma subset_dcpoClosure (A : Set P) : A ⊆ dcpoClosure A := Set.subset_sInter fun _ hS ↦ hS.1
theorem isSubDcpo_dcpoClosure (A : Set P) : IsSubDcpo (dcpoClosure A) :=
  isSubDcpo_sInter fun _ hS ↦ hS.2
theorem dcpoClosure_min {A S : Set P} (hA : A ⊆ S) (hS : IsSubDcpo S) : dcpoClosure A ⊆ S :=
  Set.sInter_subset_of_mem ⟨hA, hS⟩

/-- Any sub-dcpo `S : Set P` inherits `Order.IsDirectedComplete` with ambient directed suprema. -/
theorem IsSubDcpo.isDirectedComplete {S : Set P} (hS : IsSubDcpo S) : IsDirectedComplete S where
  exists_isLUB D hne hdir := by
    let D' : Set P := Subtype.val '' D
    have hD' : D' ⊆ S := Set.image_subset_iff.mpr fun x _ ↦ x.2
    have hne' : D'.Nonempty := hne.image Subtype.val
    have hdir' : DirectedOn (· ≤ ·) D' := directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)
    refine ⟨⟨directedSup D' hne' hdir', hS hD' hne' hdir'⟩, ?_, ?_⟩
    · intro x hx; exact (isLUB_directedSup hne' hdir').1 ⟨x, hx, rfl⟩
    · intro b hb; refine (isLUB_directedSup hne' hdir').2 ?_
      rintro _ ⟨x, hx, rfl⟩; exact hb hx

theorem IsSubDcpo.coe_directedSup {S : Set P} (hS : IsSubDcpo S) (inst : IsDirectedComplete S)
    {D : Set S} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ((@directedSup S _ inst D hne hdir : S) : P) =
      directedSup (Subtype.val '' D) (hne.image Subtype.val)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)) := by
  let D' : Set P := Subtype.val '' D
  have hD' : D' ⊆ S := Set.image_subset_iff.mpr fun x _ ↦ x.2
  have hne' : D'.Nonempty := hne.image Subtype.val
  have hdir' : DirectedOn (· ≤ ·) D' := directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)
  let u₀ : S := ⟨directedSup D' hne' hdir', hS hD' hne' hdir'⟩
  have hu₀ : IsLUB D u₀ :=
    ⟨fun x hx ↦ (isLUB_directedSup hne' hdir').1 ⟨x, hx, rfl⟩,
     fun b hb ↦ (isLUB_directedSup hne' hdir').2 (by rintro _ ⟨x, hx, rfl⟩; exact hb hx)⟩
  exact congrArg Subtype.val ((@isLUB_directedSup S _ inst D hne hdir).unique hu₀)
end SubDcpo

section ScottOpen

/-- The subtype of Scott-open upper sets of a partial order `Q`. -/
abbrev ScottOpenUpperSet (Q : Type*) [PartialOrder Q] : Type _ :=
  {U : UpperSet Q |
    ∀ ⦃D : Set Q⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      ∀ ⦃a : Q⦄, IsLUB D a → a ∈ U → ∃ d ∈ D, d ∈ U}

variable {Q : Type*} [PartialOrder Q]

/-- Principal Scott-open neighborhood filter `{U : ScottOpenUpperSet Q | q ∈ U}` in the complete
Boolean frame `Set (ScottOpenUpperSet Q)`. -/
def principalScottFilter (q : Q) : Set (ScottOpenUpperSet Q) :=
  {U : ScottOpenUpperSet Q | q ∈ (U : Set Q)}

@[simp, grind =] lemma principalScottFilter_le_iff {q₁ q₂ : Q} :
    principalScottFilter q₁ ≤ principalScottFilter q₂ ↔ q₁ ≤ q₂ := by
  refine ⟨fun h ↦ ?_, fun hle U hU ↦ U.1.upper hle hU⟩
  by_contra hnot
  let U₀ : ScottOpenUpperSet Q :=
    ⟨⟨{x : Q | ¬ x ≤ q₂}, fun _ _ hxy hx hxq ↦ hx (hxy.trans hxq)⟩,
      fun D _ _ a ha haU ↦ by
        by_contra hall
        push Not at hall
        exact haU (ha.2 fun d hd ↦ by by_contra hnd; exact hall d hd hnd)⟩
  exact h (a := U₀) hnot le_rfl

lemma principalScottFilter_injective : Function.Injective (principalScottFilter (Q := Q)) :=
  fun _ _ h ↦ le_antisymm (principalScottFilter_le_iff.mp h.le)
    (principalScottFilter_le_iff.mp h.ge)

theorem principalScottFilter_isLUB {D : Set Q} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) {u : Q} (hu : IsLUB D u) :
    (⨆ d ∈ D, principalScottFilter d) = principalScottFilter u := by
  ext U
  simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, exists_prop, principalScottFilter,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨d, hd, hdU⟩ ↦ U.1.upper (hu.1 hd) hdU, fun huU ↦ U.2 hne hdir hu huU⟩
end ScottOpen

/-! ### Universal dcpo presentations in `Type u` -/

section PresentedDcpo
variable {G : Type u} [Preorder G]

/-- Frame relations encoding monotonicity of generators and the dcpo relations `R`. -/
def dcpoAmbientRels (R : Set (DcpoRel G)) : Set (FrameRel G) :=
  posetFrameRels G ∪ DcpoRel.toFrameRels R

/-- Carrier of `PresentedDcpo R`: the smallest sub-dcpo of `PresentedFrame (dcpoAmbientRels R)`
containing `PresentedFrame.gen (dcpoAmbientRels R) g` for all `g : G`. -/
def presentedDcpoCarrier (R : Set (DcpoRel G)) : Set (PresentedFrame (dcpoAmbientRels R)) :=
  dcpoClosure (Set.range (PresentedFrame.gen (dcpoAmbientRels R)))

/-- The dcpo presented in `Type u` by a preorder `G : Type u` and dcpo relations
`R : Set (DcpoRel G)`. -/
def PresentedDcpo (R : Set (DcpoRel G)) : Type u :=
  presentedDcpoCarrier R

namespace PresentedDcpo

/-- Ambient frame element underlying `x : PresentedDcpo R`. -/
def val {R : Set (DcpoRel G)} (x : PresentedDcpo R) : PresentedFrame (dcpoAmbientRels R) :=
  Subtype.val x
lemma val_mem {R : Set (DcpoRel G)} (x : PresentedDcpo R) :
    x.val ∈ presentedDcpoCarrier R :=
  Subtype.property x
lemma val_injective (R : Set (DcpoRel G)) : Function.Injective (val (R := R)) :=
  Subtype.val_injective

instance instPartialOrder (R : Set (DcpoRel G)) : PartialOrder (PresentedDcpo R) :=
  Subtype.partialOrder _
instance instIsDirectedComplete (R : Set (DcpoRel G)) : IsDirectedComplete (PresentedDcpo R) :=
  (isSubDcpo_dcpoClosure _).isDirectedComplete

/-- Canonical monotone generator map `G →o PresentedDcpo R`. -/
def gen (R : Set (DcpoRel G)) : G →o PresentedDcpo R where
  toFun g :=
    ⟨PresentedFrame.gen (dcpoAmbientRels R) g,
      subset_dcpoClosure _ ⟨g, rfl⟩⟩
  monotone' a b hab := by
    change PresentedFrame.gen (dcpoAmbientRels R) a ≤ PresentedFrame.gen (dcpoAmbientRels R) b
    have hmono := FrameRel.allHold_posetFrameRels_iff.mp
      ((PresentedFrame.allHold_gen (dcpoAmbientRels R)).mono Set.subset_union_left)
    exact hmono hab
lemma gen_def (R : Set (DcpoRel G)) (g : G) :
    gen R g = ⟨PresentedFrame.gen (dcpoAmbientRels R) g, subset_dcpoClosure _ ⟨g, rfl⟩⟩ := rfl
@[simp, grind =] lemma val_gen (R : Set (DcpoRel G)) (g : G) :
    (gen R g).val = PresentedFrame.gen (dcpoAmbientRels R) g := rfl

/-- Induction principle on `PresentedDcpo R`: any subset containing all generators `gen R g` and
closed under `directedSup` of nonempty upward-directed subsets equals `Set.univ`. -/
theorem induction {R : Set (DcpoRel G)} {S : Set (PresentedDcpo R)}
    (hgen : ∀ g : G, gen R g ∈ S)
    (hsup : ∀ ⦃D : Set (PresentedDcpo R)⦄, D ⊆ S → (hne : D.Nonempty) →
      (hdir : DirectedOn (· ≤ ·) D) → directedSup D hne hdir ∈ S) :
    ∀ x : PresentedDcpo R, x ∈ S := by
  let S' : Set (PresentedFrame (dcpoAmbientRels R)) :=
    {y | ∃ hy : y ∈ presentedDcpoCarrier R, (⟨y, hy⟩ : PresentedDcpo R) ∈ S}
  have hS'_gen : Set.range (PresentedFrame.gen (dcpoAmbientRels R)) ⊆ S' := by
    rintro _ ⟨g, rfl⟩; exact ⟨subset_dcpoClosure _ ⟨g, rfl⟩, hgen g⟩
  have hS'_sub : IsSubDcpo S' := by
    intro D' hD' hne' hdir'
    let D : Set (PresentedDcpo R) := {x | x.val ∈ D'}
    have himg : (Subtype.val '' D : Set (PresentedFrame (dcpoAmbientRels R))) = D' := by
      ext y; refine ⟨?_, fun hy ↦ ?_⟩
      · rintro ⟨x, hx, rfl⟩; exact hx
      · obtain ⟨hyc, _⟩ := hD' hy; exact ⟨⟨y, hyc⟩, hy, rfl⟩
    have hne : D.Nonempty := by
      obtain ⟨y, hy⟩ := hne'; obtain ⟨hyc, _⟩ := hD' hy; exact ⟨⟨y, hyc⟩, hy⟩
    have hdir : DirectedOn (· ≤ ·) D := by
      intro x hx y hy
      obtain ⟨z, hz, hxz, hyz⟩ := hdir' x.val hx y.val hy
      obtain ⟨hzc, _⟩ := hD' hz
      exact ⟨⟨z, hzc⟩, hz, hxz, hyz⟩
    have hDS : D ⊆ S := fun x hx ↦ by
      obtain ⟨hyc, hxS⟩ := hD' hx
      have : x = ⟨x.val, hyc⟩ := val_injective R rfl
      rwa [this]
    have hsupD := hsup hDS hne hdir
    have hcoe : (directedSup D hne hdir).val = directedSup D' hne' hdir' := by
      have h1 := (isSubDcpo_dcpoClosure _).coe_directedSup (instIsDirectedComplete R) hne hdir
      refine h1.trans ((isLUB_directedSup _ _).unique ?_)
      convert isLUB_directedSup hne' hdir'
      exact himg
    refine ⟨hcoe ▸ (directedSup D hne hdir).val_mem, ?_⟩
    have hval : (⟨directedSup D' hne' hdir', hcoe ▸ (directedSup D hne hdir).val_mem⟩ :
        PresentedDcpo R) = directedSup D hne hdir := val_injective R hcoe.symm
    rwa [hval]
  intro x
  obtain ⟨_, hxS⟩ := dcpoClosure_min hS'_gen hS'_sub x.val_mem
  exact hxS

/-- All defining dcpo relations `R` hold for `PresentedDcpo.gen R`. -/
theorem allHold_gen (R : Set (DcpoRel G)) : DcpoRel.AllHold (gen R) R := by
  intro r hr u hu a ha
  change PresentedFrame.gen (dcpoAmbientRels R) a ≤ u.val
  have hrel : (DcpoRel.toFrameRel r).Holds (PresentedFrame.gen (dcpoAmbientRels R)) :=
    (PresentedFrame.allHold_gen (dcpoAmbientRels R)) _
      (Set.mem_union_right _ (Set.mem_image_of_mem _ hr))
  rw [DcpoRel.holds_toFrameRel_iff, DcpoRel.holds_iff_iSup_le] at hrel
  have hub : (⨆ b ∈ r.2, PresentedFrame.gen (dcpoAmbientRels R) b) ≤ u.val :=
    iSup₂_le fun b hb ↦ hu.1 ⟨b, hb, rfl⟩
  exact (le_biSup (fun x ↦ PresentedFrame.gen (dcpoAmbientRels R) x) ha).trans (hrel.trans hub)

/-- Two Scott-continuous maps out of `PresentedDcpo R` into a dcpo are equal if they agree on
all generators. -/
theorem hom_ext {Q : Type*} [PartialOrder Q] [IsDirectedComplete Q] {R : Set (DcpoRel G)}
    {h₁ h₂ : ScottContinuousHom (PresentedDcpo R) Q} (H : ∀ g : G, h₁ (gen R g) = h₂ (gen R g)) :
    h₁ = h₂ := by
  ext x
  refine induction (R := R) (S := {x | h₁ x = h₂ x}) H (fun D hD hne hdir ↦ ?_) x
  change h₁ (directedSup D hne hdir) = h₂ (directedSup D hne hdir)
  rw [h₁.map_directedSup hne hdir, h₂.map_directedSup hne hdir]
  have himg : h₁ '' D = h₂ '' D := by
    ext q; simp only [Set.mem_image]
    exact ⟨fun ⟨d, hd, hq⟩ ↦ ⟨d, hd, (hD hd) ▸ hq⟩, fun ⟨d, hd, hq⟩ ↦ ⟨d, hd, (hD hd).symm ▸ hq⟩⟩
  have hdir₂ : DirectedOn (· ≤ ·) (h₂ '' D) :=
    directedOn_image.mpr (hdir.mono fun _ _ h ↦ h₂.monotone h)
  have hlub₂ : IsLUB (h₁ '' D) (directedSup (h₂ '' D) (hne.image h₂) hdir₂) := by
    rw [himg]; exact isLUB_directedSup (hne.image h₂) hdir₂
  exact (isLUB_directedSup (hne.image h₁) _).unique hlub₂

/-- Ambient frame homomorphism into the Scott-open upper set frame induced by `f : G →o Q`. -/
noncomputable def liftAux {Q : Type*} [PartialOrder Q] [IsDirectedComplete Q]
    {R : Set (DcpoRel G)} (hR : DcpoRel.IsDirected R) (f : G →o Q)
    (hf : DcpoRel.AllHold f R) :
    FrameHom (PresentedFrame (dcpoAmbientRels R)) (Set (ScottOpenUpperSet Q)) :=
  PresentedFrame.lift (fun g ↦ principalScottFilter (f g)) <| by
    rw [dcpoAmbientRels, FrameRel.allHold_union, FrameRel.allHold_posetFrameRels_iff,
      FrameRel.allHold_dcpoToFrameRels_iff]
    refine ⟨fun _ _ hab ↦ principalScottFilter_le_iff.mpr (f.monotone hab), fun r hr ↦ ?_⟩
    obtain ⟨_, _, hne₂, hdir₂⟩ := hR r hr
    have hfne₂ : (f '' r.2).Nonempty := hne₂.image f
    have hfdir₂ : DirectedOn (· ≤ ·) (f '' r.2) :=
      directedOn_image.mpr (hdir₂.mono fun _ _ h ↦ f.monotone h)
    let u₂ := directedSup (f '' r.2) hfne₂ hfdir₂
    have hu₂_sup : (⨆ b ∈ r.2, principalScottFilter (f b)) = principalScottFilter u₂ := by
      have heq : (⨆ b ∈ r.2, principalScottFilter (f b)) =
          ⨆ q ∈ f '' r.2, principalScottFilter q := by simp only [iSup_image]
      rw [heq]; exact principalScottFilter_isLUB hfne₂ hfdir₂ (isLUB_directedSup hfne₂ hfdir₂)
    rw [DcpoRel.holds_iff_iSup_le, hu₂_sup]
    exact iSup₂_le fun a ha ↦
      principalScottFilter_le_iff.mpr (hf r hr (isLUB_directedSup hfne₂ hfdir₂) a ha)

lemma exists_lift_val {Q : Type*} [PartialOrder Q] [IsDirectedComplete Q]
    {R : Set (DcpoRel G)} (hR : DcpoRel.IsDirected R) (f : G →o Q)
    (hf : DcpoRel.AllHold f R) (x : PresentedDcpo R) :
    ∃ q : Q, liftAux hR f hf x.val = principalScottFilter q := by
  let φ := liftAux hR f hf
  let S : Set (PresentedFrame (dcpoAmbientRels R)) := {y | ∃ q : Q, φ y = principalScottFilter q}
  have hgen : Set.range (PresentedFrame.gen (dcpoAmbientRels R)) ⊆ S := by
    rintro _ ⟨g, rfl⟩
    exact ⟨f g, PresentedFrame.lift_gen _ _ g⟩
  have hsub : IsSubDcpo S := by
    intro D hD hne hdir
    let E : Set Q := {q | ∃ y ∈ D, φ y = principalScottFilter q}
    have hEne : E.Nonempty := by
      obtain ⟨y, hy⟩ := hne; obtain ⟨q, hq⟩ := hD hy; exact ⟨q, y, hy, hq⟩
    have hEdir : DirectedOn (· ≤ ·) E := by
      rintro q₁ ⟨y₁, hy₁, hq₁⟩ q₂ ⟨y₂, hy₂, hq₂⟩
      obtain ⟨y₃, hy₃, hy₁₃, hy₂₃⟩ := hdir y₁ hy₁ y₂ hy₂
      obtain ⟨q₃, hq₃⟩ := hD hy₃
      refine ⟨q₃, ⟨y₃, hy₃, hq₃⟩, ?_, ?_⟩
      · change q₁ ≤ q₃; rw [← principalScottFilter_le_iff, ← hq₁, ← hq₃]
        exact OrderHomClass.mono φ hy₁₃
      · change q₂ ≤ q₃; rw [← principalScottFilter_le_iff, ← hq₂, ← hq₃]
        exact OrderHomClass.mono φ hy₂₃
    let q₀ := directedSup E hEne hEdir
    refine ⟨q₀, ?_⟩
    have hsupD : directedSup D hne hdir = ⨆ y ∈ D, y := by
      rw [← sSup_eq_iSup]; exact ((isLUB_directedSup hne hdir).sSup_eq).symm
    have hsupE : principalScottFilter q₀ = ⨆ q ∈ E, principalScottFilter q :=
      (principalScottFilter_isLUB hEne hEdir (isLUB_directedSup hEne hEdir)).symm
    rw [hsupD, map_iSup₂, hsupE]
    refine le_antisymm (iSup₂_le fun y hy ↦ ?_) (iSup₂_le fun q hq ↦ ?_)
    · obtain ⟨q, hq⟩ := hD hy; rw [hq]; exact le_biSup principalScottFilter ⟨y, hy, hq⟩
    · obtain ⟨y, hy, hqy⟩ := hq; rw [← hqy]; exact le_biSup (fun z ↦ φ z) hy
  exact dcpoClosure_min hgen hsub x.val_mem

/-- Universal Scott-continuous lift `ScottContinuousHom (PresentedDcpo R) Q` extending
`f : G →o Q`. -/
noncomputable def lift {Q : Type*} [PartialOrder Q] [IsDirectedComplete Q]
    {R : Set (DcpoRel G)} (hR : DcpoRel.IsDirected R) (f : G →o Q)
    (hf : DcpoRel.AllHold f R) : ScottContinuousHom (PresentedDcpo R) Q :=
  let chooseVal : PresentedDcpo R → Q := fun x ↦ (exists_lift_val hR f hf x).choose
  ScottContinuousHom.mk' chooseVal <| by
    have hspec : ∀ x : PresentedDcpo R,
        liftAux hR f hf x.val = principalScottFilter (chooseVal x) :=
      fun x ↦ (exists_lift_val hR f hf x).choose_spec
    have hmono : Monotone chooseVal := fun x y hxy ↦ by
      rw [← principalScottFilter_le_iff, ← hspec x, ← hspec y]
      exact OrderHomClass.mono (liftAux hR f hf) hxy
    intro D hne hdir u hu
    have hDne : (chooseVal '' D).Nonempty := hne.image chooseVal
    have hDdir : DirectedOn (· ≤ ·) (chooseVal '' D) :=
      directedOn_image.mpr (hdir.mono fun _ _ h ↦ hmono h)
    let v := directedSup (chooseVal '' D) hDne hDdir
    have hu_amb : IsLUB (val '' D) u.val :=
      ⟨fun _ ⟨x, hx, hxq⟩ ↦ hxq ▸ hu.1 hx,
       fun b hb ↦ by
         have hcoe : (directedSup D hne hdir).val =
             directedSup (val '' D) (hne.image val)
               (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)) :=
           (isSubDcpo_dcpoClosure _).coe_directedSup (instIsDirectedComplete R) hne hdir
         have hb' : IsLUB (val '' D) (directedSup D hne hdir).val := by
           rw [hcoe]; exact isLUB_directedSup _ _
         obtain rfl : u = directedSup D hne hdir :=
           hu.unique ⟨fun x hx ↦ hb'.1 (Set.mem_image_of_mem _ hx),
             fun c hc ↦ hb'.2 (by rintro _ ⟨x, hx, rfl⟩; exact hc hx)⟩
         exact hb'.2 hb⟩
    have hEq : chooseVal u = v := by
      apply principalScottFilter_injective
      rw [← hspec u, ← hu_amb.sSup_eq, sSup_image, map_iSup₂,
        ← principalScottFilter_isLUB hDne hDdir (isLUB_directedSup hDne hDdir)]
      refine le_antisymm (iSup₂_le fun i hi ↦ ?_) (iSup₂_le fun d hd ↦ ?_)
      · rw [hspec i]; exact le_biSup principalScottFilter (Set.mem_image_of_mem chooseVal hi)
      · rcases hd with ⟨i, hi, rfl⟩; rw [← hspec i]
        exact le_biSup (fun z ↦ liftAux hR f hf z.val) hi
    rw [hEq]; exact isLUB_directedSup hDne hDdir

@[simp, grind =] lemma lift_gen {Q : Type*} [PartialOrder Q] [IsDirectedComplete Q]
    {R : Set (DcpoRel G)} (hR : DcpoRel.IsDirected R) (f : G →o Q)
    (hf : DcpoRel.AllHold f R) (g : G) :
    lift hR f hf (gen R g) = f g := by
  apply principalScottFilter_injective
  have hspec : liftAux hR f hf (gen R g).val = principalScottFilter (lift hR f hf (gen R g)) :=
    (exists_lift_val hR f hf (gen R g)).choose_spec
  rw [← hspec, val_gen]; exact PresentedFrame.lift_gen _ _ g

@[simp] lemma lift_comp_gen {Q : Type*} [PartialOrder Q] [IsDirectedComplete Q]
    {R : Set (DcpoRel G)} (hR : DcpoRel.IsDirected R) (h : ScottContinuousHom (PresentedDcpo R) Q) :
    lift hR ((OrderHom.ofClass h).comp (gen R))
      (fun r hr ↦ (allHold_gen R r hr).comp
        ((hR r hr).2.2.1.image (gen R))
        (directedOn_image.mpr ((hR r hr).2.2.2.mono fun _ _ hab ↦ (gen R).monotone hab)) h) = h :=
  hom_ext fun g ↦ lift_gen _ _ _ g

/-- Universal-property equivalence
`ScottContinuousHom (PresentedDcpo R) Q ≃ {f : G →o Q // AllHold f R}`. -/
noncomputable def liftEquiv {R : Set (DcpoRel G)} (hR : DcpoRel.IsDirected R)
    (Q : Type*) [PartialOrder Q] [IsDirectedComplete Q] :
    ScottContinuousHom (PresentedDcpo R) Q ≃ {f : G →o Q // DcpoRel.AllHold f R} where
  toFun h :=
    ⟨(OrderHom.ofClass h).comp (gen R),
      fun r hr ↦ (allHold_gen R r hr).comp
        ((hR r hr).2.2.1.image (gen R))
        (directedOn_image.mpr ((hR r hr).2.2.2.mono fun _ _ hab ↦ (gen R).monotone hab)) h⟩
  invFun f := lift hR f.1 f.2
  left_inv h := lift_comp_gen hR h
  right_inv f := Subtype.ext (OrderHom.ext _ _ (funext fun g ↦ lift_gen hR f.1 f.2 g))

@[simp, grind =] lemma liftEquiv_apply {R : Set (DcpoRel G)} (hR : DcpoRel.IsDirected R)
    {Q : Type*} [PartialOrder Q] [IsDirectedComplete Q]
    (h : ScottContinuousHom (PresentedDcpo R) Q) (g : G) :
    (liftEquiv hR Q h : G →o Q) g = h (gen R g) := rfl
@[simp, grind =] lemma liftEquiv_symm_apply {R : Set (DcpoRel G)} (hR : DcpoRel.IsDirected R)
    {Q : Type*} [PartialOrder Q] [IsDirectedComplete Q]
    (f : {f : G →o Q // DcpoRel.AllHold f R}) :
    (liftEquiv hR Q).symm f = lift hR f.1 f.2 := rfl
end PresentedDcpo
end PresentedDcpo

/-! ### Congruence-stability and the Vickers–Townsend Dcpo Coverage Theorem -/

section Coverage
variable {G : Type u} [Lattice G]

/-- Congruence-stability of `R : Set (DcpoRel G)` on a lattice `G`: `R` has directed sides and
for every `r ∈ R` and `c : G`, both `((· ⊓ c) '' r.1, (· ⊓ c) '' r.2)` and
`((· ⊔ c) '' r.1, (· ⊔ c) '' r.2)` hold under `PresentedDcpo.gen R`. -/
def IsDcpoCongruenceStable (R : Set (DcpoRel G)) : Prop :=
  DcpoRel.IsDirected R ∧
    ∀ r ∈ R, ∀ c : G,
      DcpoRel.Holds (PresentedDcpo.gen R) ((· ⊓ c) '' r.1, (· ⊓ c) '' r.2) ∧
      DcpoRel.Holds (PresentedDcpo.gen R) ((· ⊔ c) '' r.1, (· ⊔ c) '' r.2)
lemma isDcpoCongruenceStable_def (R : Set (DcpoRel G)) :
    IsDcpoCongruenceStable R =
      (DcpoRel.IsDirected R ∧
        ∀ r ∈ R, ∀ c : G,
          DcpoRel.Holds (PresentedDcpo.gen R) ((· ⊓ c) '' r.1, (· ⊓ c) '' r.2) ∧
          DcpoRel.Holds (PresentedDcpo.gen R) ((· ⊔ c) '' r.1, (· ⊔ c) '' r.2)) := rfl
@[grind =] lemma isDcpoCongruenceStable_iff {R : Set (DcpoRel G)} :
    IsDcpoCongruenceStable R ↔
      DcpoRel.IsDirected R ∧
        ∀ r ∈ R, ∀ c : G,
          DcpoRel.Holds (PresentedDcpo.gen R) ((· ⊓ c) '' r.1, (· ⊓ c) '' r.2) ∧
          DcpoRel.Holds (PresentedDcpo.gen R) ((· ⊔ c) '' r.1, (· ⊔ c) '' r.2) := Iff.rfl

/-- Every `IsDcpoTypeRel` relation set is `IsDcpoCongruenceStable`. -/
theorem IsDcpoTypeRel.isDcpoCongruenceStable {R : Set (DcpoRel G)} (hR : IsDcpoTypeRel R) :
    IsDcpoCongruenceStable R :=
  ⟨hR.isDirected, fun r hr c ↦
    ⟨PresentedDcpo.allHold_gen R _ ((hR r hr).2 c).1,
     PresentedDcpo.allHold_gen R _ ((hR r hr).2 c).2⟩⟩

lemma scottContinuous_diag {P Q : Type*} [PartialOrder P] [IsDirectedComplete P]
    [PartialOrder Q] [IsDirectedComplete Q] (f : P → P → Q)
    (hf₁ : ∀ y, ScottContinuous (fun x ↦ f x y))
    (hf₂ : ∀ x, ScottContinuous (fun y ↦ f x y)) :
    ScottContinuous (fun x ↦ f x x) := by
  have hmono : Monotone (fun x ↦ f x x) := fun x y hxy ↦
    ((hf₁ x).monotone hxy).trans ((hf₂ y).monotone hxy)
  intro D hne hdir u hu
  obtain rfl : u = directedSup D hne hdir := hu.unique (isLUB_directedSup hne hdir)
  have hDne : ((fun d ↦ f d d) '' D).Nonempty := hne.image _
  have hDdir : DirectedOn (· ≤ ·) ((fun d ↦ f d d) '' D) :=
    directedOn_image.mpr (hdir.mono fun _ _ h ↦ hmono h)
  let v := directedSup ((fun d ↦ f d d) '' D) hDne hDdir
  refine ⟨fun _ ⟨d, hd, hq⟩ ↦ hq ▸ hmono ((isLUB_directedSup hne hdir).1 hd), fun b hb ↦ ?_⟩
  have hle : f (directedSup D hne hdir) (directedSup D hne hdir) ≤ v := by
    have h1 : ∀ d₁ ∈ D, f d₁ (directedSup D hne hdir) ≤ v := fun d₁ hd₁ ↦
      (hf₂ d₁ hne hdir (isLUB_directedSup hne hdir)).2 <| by
        rintro _ ⟨d₂, hd₂, rfl⟩
        obtain ⟨d₃, hd₃, hd₁₃, hd₂₃⟩ := hdir d₁ hd₁ d₂ hd₂
        exact (((hf₁ d₂).monotone hd₁₃).trans ((hf₂ d₃).monotone hd₂₃)).trans
          ((isLUB_directedSup hDne hDdir).1 ⟨d₃, hd₃, rfl⟩)
    exact (hf₁ (directedSup D hne hdir) hne hdir (isLUB_directedSup hne hdir)).2
      (by rintro _ ⟨d₁, hd₁, rfl⟩; exact h1 d₁ hd₁)
  exact hle.trans ((isLUB_directedSup hDne hDdir).2 hb)

namespace PresentedDcpo

/-- Scott-continuous extension of `(· ⊕ c)` on `PresentedDcpo R` for a binary operation `⊕`. -/
noncomputable def binOpGen {R : Set (DcpoRel G)} (hdir : DcpoRel.IsDirected R)
    (op : G → G → G) (hmono_l : ∀ {a b} c, a ≤ b → op a c ≤ op b c)
    (hrel : ∀ r ∈ R, ∀ c, DcpoRel.Holds (gen R) ((fun g ↦ op g c) '' r.1, (fun g ↦ op g c) '' r.2))
    (c : G) : ScottContinuousHom (PresentedDcpo R) (PresentedDcpo R) :=
  lift hdir ⟨fun g ↦ gen R (op g c), fun _ _ h ↦ (gen R).monotone (hmono_l c h)⟩
    fun r hr u hu a ha ↦ by
      have hu' : IsLUB ((gen R) '' ((fun g ↦ op g c) '' r.2)) u := by rwa [Set.image_image]
      exact hrel r hr c hu' (op a c) (Set.mem_image_of_mem _ ha)

lemma binOpGen_gen {R : Set (DcpoRel G)} (hdir : DcpoRel.IsDirected R)
    (op : G → G → G) (hmono_l : ∀ {a b} c, a ≤ b → op a c ≤ op b c)
    (hrel : ∀ r ∈ R, ∀ c, DcpoRel.Holds (gen R) ((fun g ↦ op g c) '' r.1, (fun g ↦ op g c) '' r.2))
    (c g : G) : binOpGen hdir op hmono_l hrel c (gen R g) = gen R (op g c) :=
  lift_gen hdir _ _ g

/-- Scott-continuous binary extension of `op : G → G → G` on `PresentedDcpo R`. -/
noncomputable def binOpRight {R : Set (DcpoRel G)} (hdir : DcpoRel.IsDirected R)
    (op : G → G → G) (hmono_l : ∀ {a b} c, a ≤ b → op a c ≤ op b c)
    (hmono_r : ∀ a {b c}, b ≤ c → op a b ≤ op a c) (hcomm : ∀ a b, op a b = op b a)
    (hrel : ∀ r ∈ R, ∀ c, DcpoRel.Holds (gen R) ((fun g ↦ op g c) '' r.1, (fun g ↦ op g c) '' r.2))
    (x : PresentedDcpo R) : ScottContinuousHom (PresentedDcpo R) (PresentedDcpo R) :=
  let step := binOpGen hdir op hmono_l hrel
  have hmono_c : ∀ {c₁ c₂ : G}, c₁ ≤ c₂ → ∀ z, step c₁ z ≤ step c₂ z :=
    fun {c₁ c₂} hc z ↦ induction (R := R) (S := {z | step c₁ z ≤ step c₂ z})
      (fun g ↦ by change step c₁ (gen R g) ≤ step c₂ (gen R g)
                  simp only [step, binOpGen_gen]; exact (gen R).monotone (hmono_r g hc))
      (fun D hD hne hdirD ↦ by
        change step c₁ (directedSup D hne hdirD) ≤ step c₂ (directedSup D hne hdirD)
        rw [(step c₁).map_directedSup hne hdirD, (step c₂).map_directedSup hne hdirD]
        exact (isLUB_directedSup (hne.image _) _).2 <| by
          rintro _ ⟨d, hd, rfl⟩
          exact (hD hd).trans ((isLUB_directedSup (hne.image _) _).1 ⟨d, hd, rfl⟩)) z
  lift hdir ⟨fun c ↦ step c x, fun _ _ hc ↦ hmono_c hc x⟩ <| by
    refine induction (R := R) (S := {x | DcpoRel.AllHold (fun c ↦ step c x) R})
      (fun g ↦ ?_) (fun D hD hne hdirD ↦ ?_) x
    · change DcpoRel.AllHold (fun c ↦ step c (gen R g)) R
      have heq : (fun c ↦ step c (gen R g)) = (step g) ∘ (gen R) := by
        ext c; simp only [Function.comp_apply, step, binOpGen_gen, hcomm]
      rw [heq]; intro r hr
      exact (allHold_gen R r hr).comp (Q₂ := PresentedDcpo R) ((hdir r hr).2.2.1.image (gen R))
        (directedOn_image.mpr ((hdir r hr).2.2.2.mono fun _ _ hab ↦ (gen R).monotone hab))
        (step g)
    · intro r hr u hu a ha
      change step a (directedSup D hne hdirD) ≤ u
      have hle : ∀ d ∈ D, step a d ≤ u := fun d hd ↦ by
        obtain ⟨_, _, hne₂, hdir₂⟩ := hdir r hr
        have hfne : ((fun c ↦ step c d) '' r.2).Nonempty := hne₂.image _
        have hfdir : DirectedOn (· ≤ ·) ((fun c ↦ step c d) '' r.2) :=
          directedOn_image.mpr (hdir₂.mono fun _ _ hab ↦ hmono_c hab d)
        have hub : directedSup _ hfne hfdir ≤ u :=
          (isLUB_directedSup hfne hfdir).2 <| by
            rintro _ ⟨b, hb, rfl⟩
            exact (OrderHomClass.mono (step b) ((isLUB_directedSup hne hdirD).1 hd)).trans
              (hu.1 ⟨b, hb, rfl⟩)
        exact (hD hd r hr (isLUB_directedSup hfne hfdir) a ha).trans hub
      rw [(step a).map_directedSup hne hdirD]
      exact (isLUB_directedSup (hne.image _) _).2 (by rintro _ ⟨d, hd, rfl⟩; exact hle d hd)

/-- Scott-continuous extension of `(· ⊓ gen R c)` on `PresentedDcpo R`. -/
noncomputable def meetGen {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R) (c : G) :
    ScottContinuousHom (PresentedDcpo R) (PresentedDcpo R) :=
  binOpGen hR.1 (· ⊓ ·) (fun {_ _} c h ↦ inf_le_inf_right c h) (fun r hr d ↦ (hR.2 r hr d).1) c
lemma meetGen_gen {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R) (c g : G) :
    meetGen hR c (gen R g) = gen R (g ⊓ c) :=
  binOpGen_gen hR.1 (· ⊓ ·) (fun {_ _} c h ↦ inf_le_inf_right c h)
    (fun r hr d ↦ (hR.2 r hr d).1) c g

/-- Scott-continuous extension of `(· ⊓ y)` on `PresentedDcpo R`. -/
noncomputable def meetRight {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (x : PresentedDcpo R) : ScottContinuousHom (PresentedDcpo R) (PresentedDcpo R) :=
  binOpRight hR.1 (· ⊓ ·) (fun {_ _} c h ↦ inf_le_inf_right c h)
    (fun a {_ _} h ↦ inf_le_inf_left a h) inf_comm (fun r hr d ↦ (hR.2 r hr d).1) x

/-- Scott-continuous extension of `(· ⊔ gen R c)` on `PresentedDcpo R`. -/
noncomputable def supGen {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R) (c : G) :
    ScottContinuousHom (PresentedDcpo R) (PresentedDcpo R) :=
  binOpGen hR.1 (· ⊔ ·) (fun {_ _} c h ↦ sup_le_sup_right h c) (fun r hr d ↦ (hR.2 r hr d).2) c
lemma supGen_gen {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R) (c g : G) :
    supGen hR c (gen R g) = gen R (g ⊔ c) :=
  binOpGen_gen hR.1 (· ⊔ ·) (fun {_ _} c h ↦ sup_le_sup_right h c)
    (fun r hr d ↦ (hR.2 r hr d).2) c g

/-- Scott-continuous extension of `(· ⊔ y)` on `PresentedDcpo R`. -/
noncomputable def supRight {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (x : PresentedDcpo R) : ScottContinuousHom (PresentedDcpo R) (PresentedDcpo R) :=
  binOpRight hR.1 (· ⊔ ·) (fun {_ _} c h ↦ sup_le_sup_right h c)
    (fun a {_ _} h ↦ sup_le_sup_left h a) sup_comm (fun r hr d ↦ (hR.2 r hr d).2) x

lemma meetRight_gen_right {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (x : PresentedDcpo R) (c : G) : meetRight hR x (gen R c) = meetGen hR c x := by
  dsimp only [meetRight, binOpRight]; exact lift_gen hR.1 _ _ c
lemma supRight_gen_right {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (x : PresentedDcpo R) (c : G) : supRight hR x (gen R c) = supGen hR c x := by
  dsimp only [supRight, binOpRight]; exact lift_gen hR.1 _ _ c
lemma meetRight_gen_gen {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R) (a b : G) :
    meetRight hR (gen R a) (gen R b) = gen R (a ⊓ b) := by
  rw [meetRight_gen_right, meetGen_gen]
lemma supRight_gen_gen {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R) (a b : G) :
    supRight hR (gen R a) (gen R b) = gen R (a ⊔ b) := by
  rw [supRight_gen_right, supGen_gen]
lemma meetRight_gen_left {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (g : G) (y : PresentedDcpo R) : meetRight hR (gen R g) y = meetRight hR y (gen R g) :=
  (DFunLike.congr_fun
    (hom_ext (h₁ := meetRight hR (gen R g)) (h₂ := meetGen hR g) fun c ↦ by
      rw [meetRight_gen_gen, meetGen_gen, inf_comm]) y).trans (meetRight_gen_right hR y g).symm
lemma supRight_gen_left {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (g : G) (y : PresentedDcpo R) : supRight hR (gen R g) y = supRight hR y (gen R g) :=
  (DFunLike.congr_fun
    (hom_ext (h₁ := supRight hR (gen R g)) (h₂ := supGen hR g) fun c ↦ by
      rw [supRight_gen_gen, supGen_gen, sup_comm]) y).trans (supRight_gen_right hR y g).symm
lemma dcpoOp_mono_left {R : Set (DcpoRel G)}
    (op : PresentedDcpo R → ScottContinuousHom (PresentedDcpo R) (PresentedDcpo R))
    (hcomm : ∀ (g : G) (y : PresentedDcpo R), op (gen R g) y = op y (gen R g))
    {x₁ x₂ : PresentedDcpo R} (hx : x₁ ≤ x₂) (y : PresentedDcpo R) : op x₁ y ≤ op x₂ y := by
  refine induction (R := R) (S := {y | op x₁ y ≤ op x₂ y})
    (fun c ↦ ?_) (fun D hD hne hdir ↦ ?_) y
  · change op x₁ (gen R c) ≤ op x₂ (gen R c)
    rw [← hcomm, ← hcomm]; exact OrderHomClass.mono (op (gen R c)) hx
  · change op x₁ (directedSup D hne hdir) ≤ op x₂ (directedSup D hne hdir)
    rw [(op x₁).map_directedSup hne hdir, (op x₂).map_directedSup hne hdir]
    exact (isLUB_directedSup (hne.image _) _).2 <| by
      rintro _ ⟨d, hd, rfl⟩
      exact (hD hd).trans ((isLUB_directedSup (hne.image _) _).1 ⟨d, hd, rfl⟩)
lemma dcpoOp_scottContinuous_left {R : Set (DcpoRel G)}
    (op : PresentedDcpo R → ScottContinuousHom (PresentedDcpo R) (PresentedDcpo R))
    (hcomm : ∀ (g : G) (y : PresentedDcpo R), op (gen R g) y = op y (gen R g))
    (y : PresentedDcpo R) : ScottContinuous (fun x ↦ op x y) := by
  intro D hne hdir u hu
  obtain rfl : u = directedSup D hne hdir := hu.unique (isLUB_directedSup hne hdir)
  have hDne : ((fun x ↦ op x y) '' D).Nonempty := hne.image _
  have hDdir : DirectedOn (· ≤ ·) ((fun x ↦ op x y) '' D) :=
    directedOn_image.mpr (hdir.mono fun _ _ hx ↦ dcpoOp_mono_left op hcomm hx y)
  refine ⟨fun _ ⟨d, hd, hq⟩ ↦ hq ▸ dcpoOp_mono_left op hcomm ((isLUB_directedSup hne hdir).1 hd) y,
    fun b hb ↦ ?_⟩
  have hle : op (directedSup D hne hdir) y ≤ directedSup _ hDne hDdir := by
    refine induction (R := R)
      (S := {z | op (directedSup D hne hdir) z ≤
        directedSup ((fun x ↦ op x z) '' D) (hne.image _)
          (directedOn_image.mpr (hdir.mono fun _ _ hx ↦ dcpoOp_mono_left op hcomm hx z))})
      (fun c ↦ ?_) (fun E hE hEne hEdir ↦ ?_) y
    · change op (directedSup D hne hdir) (gen R c) ≤ _
      rw [← hcomm, (op (gen R c)).map_directedSup hne hdir]
      exact (isLUB_directedSup (hne.image _) _).2 <| by
        rintro _ ⟨d, hd, rfl⟩; rw [hcomm]
        exact (isLUB_directedSup (hne.image _) _).1 ⟨d, hd, rfl⟩
    · change op (directedSup D hne hdir) (directedSup E hEne hEdir) ≤ _
      rw [(op (directedSup D hne hdir)).map_directedSup hEne hEdir]
      refine (isLUB_directedSup (hEne.image _) _).2 ?_
      rintro _ ⟨e, he, rfl⟩
      refine (hE he).trans ((isLUB_directedSup (hne.image _) _).2 ?_)
      rintro _ ⟨d, hd, rfl⟩
      exact (OrderHomClass.mono (op d) ((isLUB_directedSup hEne hEdir).1 he)).trans
        ((isLUB_directedSup (hne.image _) _).1 ⟨d, hd, rfl⟩)
  exact hle.trans ((isLUB_directedSup hDne hDdir).2 hb)
lemma dcpoOp_idem {R : Set (DcpoRel G)}
    (op : PresentedDcpo R → ScottContinuousHom (PresentedDcpo R) (PresentedDcpo R))
    (hcomm : ∀ (g : G) (y : PresentedDcpo R), op (gen R g) y = op y (gen R g))
    (hidem : ∀ g : G, op (gen R g) (gen R g) = gen R g) (x : PresentedDcpo R) : op x x = x :=
  DFunLike.congr_fun
    (hom_ext (h₁ := ScottContinuousHom.mk' (fun z ↦ op z z)
        (scottContinuous_diag (fun a b ↦ op a b) (dcpoOp_scottContinuous_left op hcomm)
          (fun z ↦ (op z).scottContinuous)))
      (h₂ := ScottContinuousHom.id _) hidem) x
lemma meetRight_mono_left {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    {x₁ x₂ : PresentedDcpo R} (hx : x₁ ≤ x₂) (y : PresentedDcpo R) :
    meetRight hR x₁ y ≤ meetRight hR x₂ y :=
  dcpoOp_mono_left (meetRight hR) (meetRight_gen_left hR) hx y
lemma meetRight_scottContinuous_left {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (y : PresentedDcpo R) : ScottContinuous (fun x ↦ meetRight hR x y) :=
  dcpoOp_scottContinuous_left (meetRight hR) (meetRight_gen_left hR) y
lemma meetRight_idem {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (x : PresentedDcpo R) : meetRight hR x x = x :=
  dcpoOp_idem (meetRight hR) (meetRight_gen_left hR)
    (fun g ↦ by rw [meetRight_gen_gen, inf_idem]) x
lemma meetRight_le_left {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (x y : PresentedDcpo R) : meetRight hR x y ≤ x := by
  refine induction (R := R) (S := {y | meetRight hR x y ≤ x})
    (fun c ↦ ?_) (fun D hD hne hdir ↦ ?_) y
  · refine induction (R := R) (S := {x | meetRight hR x (gen R c) ≤ x})
      (fun g ↦ ?_) (fun D' hD' hne' hdir' ↦ ?_) x
    · change meetRight hR (gen R g) (gen R c) ≤ gen R g
      rw [meetRight_gen_gen]; exact (gen R).monotone inf_le_left
    · change meetRight hR (directedSup D' hne' hdir') (gen R c) ≤ directedSup D' hne' hdir'
      rw [← meetRight_gen_left, (meetRight hR (gen R c)).map_directedSup hne' hdir']
      refine (isLUB_directedSup (hne'.image _) _).2 ?_
      rintro _ ⟨d, hd, rfl⟩; rw [meetRight_gen_left]
      have hle_d : meetRight hR d (gen R c) ≤ d := hD' hd
      exact hle_d.trans ((isLUB_directedSup hne' hdir').1 hd)
  · change meetRight hR x (directedSup D hne hdir) ≤ x
    rw [(meetRight hR x).map_directedSup hne hdir]
    exact (isLUB_directedSup (hne.image _) _).2 (by rintro _ ⟨d, hd, rfl⟩; exact hD hd)
lemma meetRight_le_right {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (x y : PresentedDcpo R) : meetRight hR x y ≤ y := by
  refine induction (R := R) (S := {y | meetRight hR x y ≤ y})
    (fun c ↦ ?_) (fun D hD hne hdir ↦ ?_) y
  · refine induction (R := R) (S := {x | meetRight hR x (gen R c) ≤ gen R c})
      (fun g ↦ ?_) (fun D' hD' hne' hdir' ↦ ?_) x
    · change meetRight hR (gen R g) (gen R c) ≤ gen R c
      rw [meetRight_gen_gen]; exact (gen R).monotone inf_le_right
    · change meetRight hR (directedSup D' hne' hdir') (gen R c) ≤ gen R c
      rw [← meetRight_gen_left, (meetRight hR (gen R c)).map_directedSup hne' hdir']
      exact (isLUB_directedSup (hne'.image _) _).2 <| by
        rintro _ ⟨d, hd, rfl⟩; rw [meetRight_gen_left]; exact hD' hd
  · change meetRight hR x (directedSup D hne hdir) ≤ directedSup D hne hdir
    rw [(meetRight hR x).map_directedSup hne hdir]
    refine (isLUB_directedSup (hne.image _) _).2 ?_
    rintro _ ⟨d, hd, rfl⟩
    have hle_d : meetRight hR x d ≤ d := hD hd
    exact hle_d.trans ((isLUB_directedSup hne hdir).1 hd)
lemma supRight_mono_left {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    {x₁ x₂ : PresentedDcpo R} (hx : x₁ ≤ x₂) (y : PresentedDcpo R) :
    supRight hR x₁ y ≤ supRight hR x₂ y :=
  dcpoOp_mono_left (supRight hR) (supRight_gen_left hR) hx y
lemma supRight_scottContinuous_left {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (y : PresentedDcpo R) : ScottContinuous (fun x ↦ supRight hR x y) :=
  dcpoOp_scottContinuous_left (supRight hR) (supRight_gen_left hR) y
lemma supRight_idem {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (x : PresentedDcpo R) : supRight hR x x = x :=
  dcpoOp_idem (supRight hR) (supRight_gen_left hR)
    (fun g ↦ by rw [supRight_gen_gen, sup_idem]) x
lemma left_le_supRight {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (x y : PresentedDcpo R) : x ≤ supRight hR x y := by
  refine induction (R := R) (S := {y | x ≤ supRight hR x y})
    (fun c ↦ ?_) (fun D hD hne hdir ↦ ?_) y
  · refine induction (R := R) (S := {x | x ≤ supRight hR x (gen R c)})
      (fun g ↦ ?_) (fun D' hD' hne' hdir' ↦ ?_) x
    · change gen R g ≤ supRight hR (gen R g) (gen R c)
      rw [supRight_gen_gen]; exact (gen R).monotone le_sup_left
    · change directedSup D' hne' hdir' ≤ supRight hR (directedSup D' hne' hdir') (gen R c)
      rw [← supRight_gen_left hR c (directedSup D' hne' hdir'),
        (supRight hR (gen R c)).map_directedSup hne' hdir']
      exact (isLUB_directedSup hne' hdir').2 fun d hd ↦ by
        have hstep : d ≤ (supRight hR (gen R c)) d := by
          rw [supRight_gen_left hR c d]; exact hD' hd
        exact hstep.trans ((isLUB_directedSup (Set.Nonempty.image _ hne') _).1 ⟨d, hd, rfl⟩)
  · change x ≤ supRight hR x (directedSup D hne hdir)
    rw [(supRight hR x).map_directedSup hne hdir]
    let ⟨d, hd⟩ := hne
    exact (hD hd).trans ((isLUB_directedSup (Set.Nonempty.image _ hne) _).1 ⟨d, hd, rfl⟩)
lemma right_le_supRight {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (x y : PresentedDcpo R) : y ≤ supRight hR x y := by
  refine induction (R := R) (S := {y | y ≤ supRight hR x y})
    (fun c ↦ ?_) (fun D hD hne hdir ↦ ?_) y
  · refine induction (R := R) (S := {x | gen R c ≤ supRight hR x (gen R c)})
      (fun g ↦ ?_) (fun D' hD' hne' hdir' ↦ ?_) x
    · change gen R c ≤ supRight hR (gen R g) (gen R c)
      rw [supRight_gen_gen]; exact (gen R).monotone le_sup_right
    · let ⟨d, hd⟩ := hne'
      exact (hD' hd).trans (supRight_mono_left hR ((isLUB_directedSup hne' hdir').1 hd) (gen R c))
  · change directedSup D hne hdir ≤ supRight hR x (directedSup D hne hdir)
    rw [(supRight hR x).map_directedSup hne hdir]
    exact (isLUB_directedSup hne hdir).2 fun d hd ↦
      (hD hd).trans ((isLUB_directedSup (Set.Nonempty.image _ hne) _).1 ⟨d, hd, rfl⟩)
lemma meetRight_supRight_distrib {G : Type u} [DistribLattice G]
    {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R) (x y z : PresentedDcpo R) :
    meetRight hR x (supRight hR y z) =
      supRight hR (meetRight hR x y) (meetRight hR x z) := by
  have h1 : ∀ a b c : G,
      meetRight hR (gen R a) (supRight hR (gen R b) (gen R c)) =
        supRight hR (meetRight hR (gen R a) (gen R b)) (meetRight hR (gen R a) (gen R c)) :=
    fun a b c ↦ by
      rw [supRight_gen_gen, meetRight_gen_gen, meetRight_gen_gen, meetRight_gen_gen,
        supRight_gen_gen, inf_sup_left]
  have hsc : ∀ b c : G, ScottContinuous
      (fun u ↦ supRight hR (meetRight hR u (gen R b)) (meetRight hR u (gen R c))) := by
    intro b c D hne hdir u hu
    obtain rfl : u = directedSup D hne hdir := hu.unique (isLUB_directedSup hne hdir)
    let f := fun u ↦ supRight hR (meetRight hR u (gen R b)) (meetRight hR u (gen R c))
    have hf_mono : Monotone f := fun u₁ u₂ hu₁₂ ↦
      (supRight_mono_left hR (meetRight_mono_left hR hu₁₂ (gen R b)) _).trans
        (OrderHomClass.mono (supRight hR _) (meetRight_mono_left hR hu₁₂ (gen R c)))
    have hDne : (f '' D).Nonempty := hne.image f
    have hDdir : DirectedOn (· ≤ ·) (f '' D) :=
      directedOn_image.mpr (hdir.mono fun _ _ h ↦ hf_mono h)
    refine ⟨fun _ ⟨d, hd, hq⟩ ↦ hq ▸ hf_mono ((isLUB_directedSup hne hdir).1 hd), fun w hw ↦ ?_⟩
    have hle : f (directedSup D hne hdir) ≤ directedSup (f '' D) hDne hDdir := by
      have hsc_b := meetRight_scottContinuous_left hR (gen R b) hne hdir
        (isLUB_directedSup hne hdir)
      have hsc_c := meetRight_scottContinuous_left hR (gen R c) hne hdir
        (isLUB_directedSup hne hdir)
      refine (supRight_scottContinuous_left hR _
        (hne.image fun d ↦ meetRight hR d (gen R b))
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ meetRight_mono_left hR h (gen R b))) hsc_b).2
        ?_
      rintro _ ⟨_, ⟨d₁, hd₁, rfl⟩, rfl⟩
      refine ((supRight hR (meetRight hR d₁ (gen R b))).scottContinuous
        (hne.image fun d ↦ meetRight hR d (gen R c))
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ meetRight_mono_left hR h (gen R c))) hsc_c).2
        ?_
      rintro _ ⟨_, ⟨d₂, hd₂, rfl⟩, rfl⟩
      obtain ⟨d₃, hd₃, hd₁₃, hd₂₃⟩ := hdir d₁ hd₁ d₂ hd₂
      exact ((supRight_mono_left hR (meetRight_mono_left hR hd₁₃ (gen R b)) _).trans
        (OrderHomClass.mono (supRight hR _) (meetRight_mono_left hR hd₂₃ (gen R c)))).trans
        ((isLUB_directedSup hDne hDdir).1 ⟨d₃, hd₃, rfl⟩)
    exact hle.trans ((isLUB_directedSup hDne hDdir).2 hw)
  have h2 : ∀ (x : PresentedDcpo R) (b c : G),
      meetRight hR x (supRight hR (gen R b) (gen R c)) =
        supRight hR (meetRight hR x (gen R b)) (meetRight hR x (gen R c)) :=
    fun x b c ↦ DFunLike.congr_fun (hom_ext
      (h₁ := ScottContinuousHom.mk' (fun u ↦ meetRight hR u (supRight hR (gen R b) (gen R c)))
        (meetRight_scottContinuous_left hR _))
      (h₂ := ScottContinuousHom.mk' _ (hsc b c)) (fun a ↦ h1 a b c)) x
  have h3 : ∀ (x y : PresentedDcpo R) (c : G),
      meetRight hR x (supRight hR y (gen R c)) =
        supRight hR (meetRight hR x y) (meetRight hR x (gen R c)) :=
    fun x y c ↦ DFunLike.congr_fun (hom_ext
      (h₁ := (meetRight hR x).comp
        (ScottContinuousHom.mk' (fun u ↦ supRight hR u (gen R c))
          (supRight_scottContinuous_left hR _)))
      (h₂ := (ScottContinuousHom.mk' (fun u ↦ supRight hR u (meetRight hR x (gen R c)))
        (supRight_scottContinuous_left hR _)).comp (meetRight hR x))
      (fun b ↦ h2 x b c)) y
  exact DFunLike.congr_fun
    (hom_ext (h₁ := (meetRight hR x).comp (supRight hR y))
      (h₂ := (supRight hR (meetRight hR x y)).comp (meetRight hR x))
      (fun c ↦ h3 x y c)) z
lemma meetRight_gen_bot {G : Type u} [DistribLattice G] [BoundedOrder G]
    {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R) (x : PresentedDcpo R) :
    meetRight hR x (gen R ⊥) = gen R ⊥ :=
  DFunLike.congr_fun
    (hom_ext
      (h₁ := ScottContinuousHom.mk' (fun u ↦ meetRight hR u (gen R ⊥))
        (meetRight_scottContinuous_left hR _))
      (h₂ := ScottContinuousHom.const _ (gen R ⊥)) fun g ↦ by
      change meetRight hR (gen R g) (gen R ⊥) = gen R ⊥
      rw [meetRight_gen_gen, inf_bot_eq]) x
lemma gen_bot_le {G : Type u} [Preorder G] [BoundedOrder G] (R : Set (DcpoRel G))
    (x : PresentedDcpo R) : gen R ⊥ ≤ x :=
  induction (R := R) (S := {x | gen R ⊥ ≤ x}) (fun _ ↦ (gen R).monotone bot_le)
    (fun _ hD hne hdir ↦ let ⟨_, hd⟩ := hne; (hD hd).trans ((isLUB_directedSup hne hdir).1 hd)) x
lemma le_gen_top {G : Type u} [Preorder G] [BoundedOrder G] (R : Set (DcpoRel G))
    (x : PresentedDcpo R) : x ≤ gen R ⊤ :=
  induction (R := R) (S := {x | x ≤ gen R ⊤}) (fun _ ↦ (gen R).monotone le_top)
    (fun _ hD hne hdir ↦ (isLUB_directedSup hne hdir).2 hD) x

/-- Finite join-folds of lists drawn from `U : Set (PresentedDcpo R)`. -/
def finListSet {G : Type u} [DistribLattice G] [BoundedOrder G]
    {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (U : Set (PresentedDcpo R)) : Set (PresentedDcpo R) :=
  {x | ∃ l : List (PresentedDcpo R),
    (∀ u ∈ l, u ∈ U) ∧ x = l.foldr (fun a b ↦ supRight hR a b) (gen R ⊥)}

lemma finListSet_nonempty {G : Type u} [DistribLattice G] [BoundedOrder G]
    {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (U : Set (PresentedDcpo R)) : (finListSet hR U).Nonempty :=
  ⟨gen R ⊥, [], by simp, rfl⟩

lemma finListSet_directedOn {G : Type u} [DistribLattice G] [BoundedOrder G]
    {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R)
    (U : Set (PresentedDcpo R)) : DirectedOn (· ≤ ·) (finListSet hR U) := by
  let supOp (a b : PresentedDcpo R) : PresentedDcpo R := supRight hR a b
  have happend_l : ∀ l₁ l₂ : List (PresentedDcpo R),
      l₁.foldr supOp (gen R ⊥) ≤ (l₁ ++ l₂).foldr supOp (gen R ⊥) := by
    intro l₁ l₂; induction l₁ with
    | nil => exact gen_bot_le R _
    | cons a t ih => exact OrderHomClass.mono (supRight hR a) ih
  have happend_r : ∀ l₁ l₂ : List (PresentedDcpo R),
      l₂.foldr supOp (gen R ⊥) ≤ (l₁ ++ l₂).foldr supOp (gen R ⊥) := by
    intro l₁ l₂; induction l₁ with
    | nil => exact le_rfl
    | cons a t ih => exact ih.trans (right_le_supRight hR _ _)
  rintro _ ⟨l₁, hl₁, rfl⟩ _ ⟨l₂, hl₂, rfl⟩
  exact ⟨(l₁ ++ l₂).foldr supOp (gen R ⊥),
    ⟨l₁ ++ l₂, fun u hu ↦ (List.mem_append.mp hu).elim (hl₁ u) (hl₂ u), rfl⟩,
    happend_l l₁ l₂, happend_r l₁ l₂⟩

/-- Under `IsDcpoCongruenceStable R` on a bounded distributive lattice `G`, `PresentedDcpo R`
carries a `CompleteLattice` structure extending its partial order. -/
@[instance_reducible]
noncomputable def completeLatticeOfStable {G : Type u} [DistribLattice G] [BoundedOrder G]
    {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R) :
    CompleteLattice (PresentedDcpo R) :=
  let supOp (a b : PresentedDcpo R) : PresentedDcpo R := supRight hR a b
  have hmem_fold : ∀ {l : List (PresentedDcpo R)} {u : PresentedDcpo R},
      u ∈ l → u ≤ l.foldr supOp (gen R ⊥) := by
    intro l u hu; induction l with
    | nil => simp at hu
    | cons a t ih =>
      rcases List.mem_cons.mp hu with rfl | hut
      · exact left_le_supRight hR _ _
      · exact (ih hut).trans (right_le_supRight hR _ _)
  have hfold_le : ∀ {l : List (PresentedDcpo R)} {b : PresentedDcpo R},
      (∀ u ∈ l, u ≤ b) → l.foldr supOp (gen R ⊥) ≤ b := by
    intro l b hb; induction l with
    | nil => exact gen_bot_le R b
    | cons a t ih =>
      exact ((supRight_mono_left hR (hb a List.mem_cons_self) _).trans
        (OrderHomClass.mono (supRight hR b)
          (ih fun u hu ↦ hb u (List.mem_cons_of_mem a hu)))).trans_eq (supRight_idem hR b)
  { toPartialOrder := PresentedDcpo.instPartialOrder R
    sup := fun a b ↦ supRight hR a b
    le_sup_left := left_le_supRight hR
    le_sup_right := right_le_supRight hR
    sup_le := fun _ b c hac hbc ↦
      ((supRight_mono_left hR hac b).trans ((supRight hR c).monotone hbc)).trans_eq
        (supRight_idem hR c)
    inf := fun a b ↦ meetRight hR a b
    inf_le_left := meetRight_le_left hR
    inf_le_right := meetRight_le_right hR
    le_inf := fun a b c hab hac ↦
      ((meetRight_idem hR a).symm).trans_le
        (((meetRight hR a).monotone hac).trans (meetRight_mono_left hR hab c))
    sSup := fun U ↦
      directedSup (finListSet hR U) (finListSet_nonempty hR U) (finListSet_directedOn hR U)
    isLUB_sSup := fun U ↦
      ⟨fun u hu ↦ (hmem_fold (l := [u]) List.mem_cons_self).trans
          ((isLUB_directedSup (finListSet_nonempty hR U) (finListSet_directedOn hR U)).1
            ⟨[u], by simp [hu], rfl⟩),
       fun _ hb ↦ (isLUB_directedSup (finListSet_nonempty hR U) (finListSet_directedOn hR U)).2
          (by rintro _ ⟨l, hl, rfl⟩; exact hfold_le fun u hu ↦ hb (hl u hu))⟩
    sInf := fun S ↦
      directedSup (finListSet hR {b | ∀ s ∈ S, b ≤ s})
        (finListSet_nonempty hR _) (finListSet_directedOn hR _)
    isGLB_sInf := fun _ ↦
      ⟨fun _ hs ↦ (isLUB_directedSup (finListSet_nonempty hR _) (finListSet_directedOn hR _)).2
          (by rintro _ ⟨l, hl, rfl⟩; exact hfold_le fun u hu ↦ hl u hu _ hs),
       fun b hb ↦ (hmem_fold (l := [b]) List.mem_cons_self).trans
          ((isLUB_directedSup (finListSet_nonempty hR _) (finListSet_directedOn hR _)).1
            ⟨[b], fun u hu ↦ by
              simp only [List.mem_singleton] at hu; subst hu; exact fun _ hs ↦ hb hs, rfl⟩)⟩
    top := gen R ⊤
    le_top := le_gen_top R
    bot := gen R ⊥
    bot_le := gen_bot_le R }

/-- Under `IsDcpoCongruenceStable R` on a bounded distributive lattice `G`, `PresentedDcpo R`
carries an `Order.Frame` structure extending its partial order. -/
@[instance_reducible]
noncomputable def frameOfStable {G : Type u} [DistribLattice G] [BoundedOrder G]
    {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R) :
    Order.Frame (PresentedDcpo R) :=
  @Order.Frame.ofMinimalAxioms (PresentedDcpo R) (completeLatticeOfStable hR)
    (@Order.Frame.MinimalAxioms.mk (PresentedDcpo R) (completeLatticeOfStable hR) fun x U ↦ by
        change meetRight hR x
          (directedSup (finListSet hR U) (finListSet_nonempty hR U) (finListSet_directedOn hR U)) ≤
          @iSup (PresentedDcpo R) _ (completeLatticeOfStable hR).toSupSet fun u ↦
            @iSup (PresentedDcpo R) _ (completeLatticeOfStable hR).toSupSet fun _ : u ∈ U ↦
              meetRight hR x u
        rw [(meetRight hR x).map_directedSup
          (finListSet_nonempty hR U) (finListSet_directedOn hR U)]
        refine (isLUB_directedSup ((finListSet_nonempty hR U).image _) _).2 ?_
        rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
        induction l with
        | nil => simp only [List.foldr_nil, meetRight_gen_bot hR x]; exact gen_bot_le R _
        | cons a t ih =>
          simp only [List.foldr_cons, meetRight_supRight_distrib hR]
          change supRight hR (meetRight hR x a)
            (meetRight hR x (t.foldr (fun u v ↦ supRight hR u v) (gen R ⊥))) ≤ _
          have ha_le : meetRight hR x a ≤
              @iSup (PresentedDcpo R) _ (completeLatticeOfStable hR).toSupSet fun u ↦
                @iSup (PresentedDcpo R) _ (completeLatticeOfStable hR).toSupSet fun _ : u ∈ U ↦
                  meetRight hR x u :=
            (@le_iSup (PresentedDcpo R) _ (completeLatticeOfStable hR)
                (fun _ : a ∈ U ↦ meetRight hR x a) (hl a List.mem_cons_self)).trans
              (@le_iSup (PresentedDcpo R) _ (completeLatticeOfStable hR)
                (fun u ↦ @iSup (PresentedDcpo R) _ (completeLatticeOfStable hR).toSupSet
                  fun _ : u ∈ U ↦ meetRight hR x u) a)
          exact @sup_le (PresentedDcpo R) (completeLatticeOfStable hR).toSemilatticeSup _ _ _ ha_le
            (ih fun u hu ↦ hl u (List.mem_cons_of_mem a hu)))
end PresentedDcpo
private inductive FinJoin {α : Type*} [SemilatticeSup α] [OrderBot α] (U : Set α) : α → Prop
  | bot : FinJoin U ⊥
  | single {u : α} : u ∈ U → FinJoin U u
  | sup {x y : α} : FinJoin U x → FinJoin U y → FinJoin U (x ⊔ y)
/-- Inside `F := PresentedFrame (bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R)` for a bounded
distributive lattice `G`, the smallest sub-dcpo containing all generators `PresentedFrame.gen _ g`
is all of `F` (`Set.univ`). -/
theorem dcpoClosure_range_gen_eq_univ {G : Type u} [DistribLattice G] [BoundedOrder G]
    (R : Set (DcpoRel G)) :
    dcpoClosure
        (Set.range (PresentedFrame.gen (bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R))) =
      Set.univ := by
  set R_frm := bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R
  let η := PresentedFrame.gen R_frm
  let P : Set (PresentedFrame R_frm) := dcpoClosure (Set.range η)
  obtain ⟨⟨hη_top, hη_inf⟩, ⟨hη_bot, hη_sup⟩⟩ := FrameRel.allHold_bddLatticeFrameRels_iff.mp
    ((PresentedFrame.allHold_gen R_frm).mono Set.subset_union_left)
  have hP_gen : ∀ g : G, η g ∈ P := fun g ↦ subset_dcpoClosure _ ⟨g, rfl⟩
  have hP_inf_gen : ∀ (x : PresentedFrame R_frm) (c : G), x ∈ P → x ⊓ η c ∈ P := fun x c hx ↦
    dcpoClosure_min (A := Set.range η) (S := {z | z ⊓ η c ∈ P})
      (by rintro _ ⟨g, rfl⟩; change η g ⊓ η c ∈ P; rw [← hη_inf]; exact hP_gen (g ⊓ c))
      (fun D hD hne hdir ↦ by
        change directedSup D hne hdir ⊓ η c ∈ P
        rw [Order.directedSup_inf_eq (η c) hne hdir]
        exact isSubDcpo_dcpoClosure _ (Set.image_subset_iff.mpr fun d hd ↦ hD hd)
          (hne.image _) (directedOn_image.mpr (hdir.mono fun _ _ h ↦ inf_le_inf_right _ h))) hx
  have hP_inf : ∀ {x y : PresentedFrame R_frm}, x ∈ P → y ∈ P → x ⊓ y ∈ P := fun {x y} hx hy ↦
    dcpoClosure_min (A := Set.range η) (S := {z | x ⊓ z ∈ P})
      (by rintro _ ⟨c, rfl⟩; exact hP_inf_gen x c hx)
      (fun D hD hne hdir ↦ by
        change x ⊓ directedSup D hne hdir ∈ P
        rw [Order.inf_directedSup_eq x hne hdir]
        exact isSubDcpo_dcpoClosure _ (Set.image_subset_iff.mpr fun d hd ↦ hD hd)
          (hne.image _) (directedOn_image.mpr (hdir.mono fun _ _ h ↦ inf_le_inf_left _ h))) hy
  have hP_sup_gen : ∀ (x : PresentedFrame R_frm) (c : G), x ∈ P → x ⊔ η c ∈ P := fun x c hx ↦
    dcpoClosure_min (A := Set.range η) (S := {z | z ⊔ η c ∈ P})
      (by rintro _ ⟨g, rfl⟩; change η g ⊔ η c ∈ P; rw [← hη_sup]; exact hP_gen (g ⊔ c))
      (fun D hD hne hdir ↦ by
        change directedSup D hne hdir ⊔ η c ∈ P
        have hsup_eq : directedSup D hne hdir ⊔ η c =
            directedSup ((fun d ↦ d ⊔ η c) '' D) (hne.image _)
              (directedOn_image.mpr (hdir.mono fun _ _ h ↦ sup_le_sup_right h _)) :=
          ((isLUB_directedSup (hne.image _) _).unique
            ⟨by rintro _ ⟨d, hd, rfl⟩; exact sup_le_sup_right ((isLUB_directedSup hne hdir).1 hd) _,
             fun b hb ↦ sup_le
               ((isLUB_directedSup hne hdir).2 fun d hd ↦ le_sup_left.trans (hb ⟨d, hd, rfl⟩))
               (let ⟨d, hd⟩ := hne; le_sup_right.trans (hb ⟨d, hd, rfl⟩))⟩).symm
        rw [hsup_eq]; exact isSubDcpo_dcpoClosure _ (Set.image_subset_iff.mpr fun d hd ↦ hD hd)
          (hne.image _) (directedOn_image.mpr (hdir.mono fun _ _ h ↦ sup_le_sup_right h _))) hx
  have hP_sup : ∀ {x y : PresentedFrame R_frm}, x ∈ P → y ∈ P → x ⊔ y ∈ P := fun {x y} hx hy ↦
    dcpoClosure_min (A := Set.range η) (S := {z | x ⊔ z ∈ P})
      (by rintro _ ⟨c, rfl⟩; exact hP_sup_gen x c hx)
      (fun D hD hne hdir ↦ by
        change x ⊔ directedSup D hne hdir ∈ P
        have hsup_eq : x ⊔ directedSup D hne hdir =
            directedSup ((fun d ↦ x ⊔ d) '' D) (hne.image _)
              (directedOn_image.mpr (hdir.mono fun _ _ h ↦ sup_le_sup_left h _)) :=
          ((isLUB_directedSup (hne.image _) _).unique
            ⟨by rintro _ ⟨d, hd, rfl⟩; exact sup_le_sup_left ((isLUB_directedSup hne hdir).1 hd) _,
             fun b hb ↦ sup_le (let ⟨d, hd⟩ := hne; le_sup_left.trans (hb ⟨d, hd, rfl⟩))
               ((isLUB_directedSup hne hdir).2 fun d hd ↦
                 le_sup_right.trans (hb ⟨d, hd, rfl⟩))⟩).symm
        rw [hsup_eq]; exact isSubDcpo_dcpoClosure _ (Set.image_subset_iff.mpr fun d hd ↦ hD hd)
          (hne.image _) (directedOn_image.mpr (hdir.mono fun _ _ h ↦ sup_le_sup_left h _))) hy
  have hP_sSup : ∀ U ⊆ P, sSup U ∈ P := fun U hU ↦ by
    let finJoins : Set (PresentedFrame R_frm) := {z | FinJoin U z}
    have hfin_sub : finJoins ⊆ P := fun z hz ↦ by
      induction hz with
      | bot => exact hη_bot ▸ hP_gen ⊥
      | single hu => exact hU hu
      | sup _ _ ih₁ ih₂ => exact hP_sup ih₁ ih₂
    have hfin_ne : finJoins.Nonempty := ⟨⊥, FinJoin.bot⟩
    have hfin_dir : DirectedOn (· ≤ ·) finJoins := fun x hx y hy ↦
      ⟨x ⊔ y, FinJoin.sup hx hy, le_sup_left, le_sup_right⟩
    have hsSup_eq : sSup U = directedSup finJoins hfin_ne hfin_dir :=
      ((isLUB_directedSup hfin_ne hfin_dir).unique
        ⟨fun z hz ↦ by
          induction hz with
          | bot => exact bot_le
          | single hu => exact le_sSup hu
          | sup _ _ ih₁ ih₂ => exact sup_le ih₁ ih₂,
         fun b hb ↦ sSup_le fun u huU ↦ hb (FinJoin.single huU)⟩).symm
    rw [hsSup_eq]; exact isSubDcpo_dcpoClosure _ hfin_sub hfin_ne hfin_dir
  let S : Subframe (PresentedFrame R_frm) :=
    Subframe.ofSet P ⟨hη_top ▸ hP_gen ⊤, fun _ _ ↦ hP_inf, hP_sSup⟩
  have hgS : FrameRel.AllHold (fun g : G ↦ (⟨η g, hP_gen g⟩ : S)) R_frm := by
    rw [FrameRel.allHold_union, FrameRel.allHold_bddLatticeFrameRels_iff,
      FrameRel.allHold_dcpoToFrameRels_iff]
    refine ⟨⟨⟨Subtype.ext hη_top, fun a b ↦ Subtype.ext (hη_inf a b)⟩,
      ⟨Subtype.ext hη_bot, fun a b ↦ Subtype.ext (hη_sup a b)⟩⟩, fun r hr ↦ ?_⟩
    rw [DcpoRel.holds_iff_iSup_le, ← Subtype.coe_le_coe]
    have hrel := FrameRel.allHold_dcpoToFrameRels_iff.mp
      ((PresentedFrame.allHold_gen R_frm).mono Set.subset_union_right) r hr
    rw [DcpoRel.holds_iff_iSup_le] at hrel
    have hcoe_iSup : ∀ A : Set G,
        ((⨆ a ∈ A, (⟨η a, hP_gen a⟩ : S) : S) : PresentedFrame R_frm) = ⨆ a ∈ A, η a := fun A ↦ by
      rw [← sSup_image]
      change sSup (Subtype.val '' ((fun a ↦ (⟨η a, hP_gen a⟩ : S)) '' A)) = _
      rw [Set.image_image, sSup_image]
    rw [hcoe_iSup, hcoe_iSup]; exact hrel
  have hid : S.subtype.comp (PresentedFrame.lift (fun g ↦ (⟨η g, hP_gen g⟩ : S)) hgS) =
      FrameHom.id (PresentedFrame R_frm) :=
    PresentedFrame.hom_ext fun g ↦ by simp [S, η]
  ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have hx : x = S.subtype (PresentedFrame.lift (fun g ↦ (⟨η g, hP_gen g⟩ : S)) hgS x) :=
    (DFunLike.congr_fun hid x).symm
  rw [hx]; exact (PresentedFrame.lift (fun g ↦ (⟨η g, hP_gen g⟩ : S)) hgS x).2
lemma gen_allHold_of_stable {G : Type u} [DistribLattice G] [BoundedOrder G]
    {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R) :
    @FrameRel.AllHold G (PresentedDcpo R) (PresentedDcpo.frameOfStable hR).toCompleteLattice
      (PresentedDcpo.gen R) (bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R) := by
  let instFrm : Order.Frame (PresentedDcpo R) := PresentedDcpo.frameOfStable hR
  have hle : ∀ x y : PresentedDcpo R,
      @LE.le _ instFrm.toCompleteLattice.toLE x y ↔ x ≤ y := by
    intro x y
    change @LE.le _ (PresentedDcpo.frameOfStable hR).toCompleteLattice.toLE x y ↔ x ≤ y
    unfold PresentedDcpo.frameOfStable PresentedDcpo.completeLatticeOfStable; exact Iff.rfl
  rw [FrameRel.allHold_union, FrameRel.allHold_bddLatticeFrameRels_iff,
    FrameRel.allHold_dcpoToFrameRels_iff]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun r hr u hu a ha ↦ ?_⟩
  · refine @le_antisymm _ instFrm.toPartialOrder _ _
      (@le_top (PresentedDcpo R) instFrm.toCompleteLattice.toLE
        instFrm.toCompleteLattice.toOrderTop _) ?_
    exact (hle _ _).mpr (PresentedDcpo.le_gen_top R _)
  · intro a b
    have h1 : @Min.min (PresentedDcpo R) instFrm.toCompleteLattice.toMin (PresentedDcpo.gen R a)
          (PresentedDcpo.gen R b) ≤ PresentedDcpo.gen R a :=
      (hle _ _).mp (@inf_le_left (PresentedDcpo R) instFrm.toCompleteLattice.toSemilatticeInf _ _)
    have h2 : @Min.min (PresentedDcpo R) instFrm.toCompleteLattice.toMin (PresentedDcpo.gen R a)
          (PresentedDcpo.gen R b) ≤ PresentedDcpo.gen R b :=
      (hle _ _).mp (@inf_le_right (PresentedDcpo R) instFrm.toCompleteLattice.toSemilatticeInf _ _)
    refine @le_antisymm _ instFrm.toPartialOrder _ _
      (@le_inf (PresentedDcpo R) instFrm.toCompleteLattice.toSemilatticeInf _ _ _
        ((hle _ _).mpr ((PresentedDcpo.gen R).monotone inf_le_left))
        ((hle _ _).mpr ((PresentedDcpo.gen R).monotone inf_le_right))) ((hle _ _).mpr ?_)
    calc @Min.min (PresentedDcpo R) instFrm.toCompleteLattice.toMin
          (PresentedDcpo.gen R a) (PresentedDcpo.gen R b)
      _ = PresentedDcpo.meetRight hR _ _ := (PresentedDcpo.meetRight_idem hR _).symm
      _ ≤ PresentedDcpo.meetRight hR (PresentedDcpo.gen R a) (PresentedDcpo.gen R b) :=
          (PresentedDcpo.meetRight_mono_left hR h1 _).trans
            (OrderHomClass.mono (PresentedDcpo.meetRight hR _) h2)
      _ = PresentedDcpo.gen R (a ⊓ b) := PresentedDcpo.meetRight_gen_gen hR a b
  · refine @le_antisymm _ instFrm.toPartialOrder _ _
      ((hle _ _).mpr (PresentedDcpo.gen_bot_le R _))
      (@bot_le (PresentedDcpo R) instFrm.toCompleteLattice.toLE
        instFrm.toCompleteLattice.toOrderBot _)
  · intro a b
    have h1 : PresentedDcpo.gen R a ≤
          @Max.max (PresentedDcpo R) instFrm.toCompleteLattice.toMax
            (PresentedDcpo.gen R a) (PresentedDcpo.gen R b) :=
      (hle _ _).mp (@le_sup_left (PresentedDcpo R) instFrm.toCompleteLattice.toSemilatticeSup _ _)
    have h2 : PresentedDcpo.gen R b ≤
          @Max.max (PresentedDcpo R) instFrm.toCompleteLattice.toMax
            (PresentedDcpo.gen R a) (PresentedDcpo.gen R b) :=
      (hle _ _).mp (@le_sup_right (PresentedDcpo R) instFrm.toCompleteLattice.toSemilatticeSup _ _)
    refine @le_antisymm _ instFrm.toPartialOrder _ _ ((hle _ _).mpr ?_)
      (@sup_le (PresentedDcpo R) instFrm.toCompleteLattice.toSemilatticeSup _ _ _
        ((hle _ _).mpr ((PresentedDcpo.gen R).monotone le_sup_left))
        ((hle _ _).mpr ((PresentedDcpo.gen R).monotone le_sup_right)))
    calc PresentedDcpo.gen R (a ⊔ b)
      _ = PresentedDcpo.supRight hR (PresentedDcpo.gen R a) (PresentedDcpo.gen R b) :=
          (PresentedDcpo.supRight_gen_gen hR a b).symm
      _ ≤ PresentedDcpo.supRight hR _ _ :=
          (PresentedDcpo.supRight_mono_left hR h1 _).trans
            (OrderHomClass.mono (PresentedDcpo.supRight hR _) h2)
      _ = @Max.max (PresentedDcpo R) instFrm.toCompleteLattice.toMax
            (PresentedDcpo.gen R a) (PresentedDcpo.gen R b) :=
          PresentedDcpo.supRight_idem hR _
  · refine (hle _ _).mpr (PresentedDcpo.allHold_gen R r hr ?_ a ha)
    exact ⟨fun _ hx ↦ (hle _ _).mp (hu.1 hx),
      fun _ hb ↦ (hle _ _).mp (hu.2 fun _ hx ↦ (hle _ _).mpr (hb hx))⟩
lemma dcpoCoverage_left_inv {G : Type u} [DistribLattice G] [BoundedOrder G]
    {R : Set (DcpoRel G)}
    (φ : ScottContinuousHom (PresentedFrame (bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R))
      (PresentedDcpo R))
    (ψ : ScottContinuousHom (PresentedDcpo R)
      (PresentedFrame (bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R)))
    (hgen : ∀ g : G, ψ (φ (PresentedFrame.gen _ g)) = PresentedFrame.gen _ g)
    (y : PresentedFrame (bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R)) :
    ψ (φ y) = y := by
  have hy_mem : y ∈ dcpoClosure
      (Set.range (PresentedFrame.gen (bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R))) := by
    rw [dcpoClosure_range_gen_eq_univ R]; trivial
  refine dcpoClosure_min
    (A := Set.range (PresentedFrame.gen (bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R)))
    (S := {z | ψ (φ z) = z}) ?_ ?_ hy_mem
  · rintro _ ⟨g, rfl⟩; exact hgen g
  · intro D hD hne hdir
    change (ψ.comp φ) (directedSup D hne hdir) = directedSup D hne hdir
    rw [(ψ.comp φ).map_directedSup hne hdir]
    have himg : (ψ.comp φ) '' D = D := by
      ext z; simp only [Set.mem_image]
      exact ⟨fun ⟨d, hd, hq⟩ ↦ hq ▸ (hD hd : (ψ.comp φ) d = d).symm ▸ hd,
        fun hz ↦ ⟨z, hz, hD hz⟩⟩
    have hlub : IsLUB ((ψ.comp φ) '' D) (directedSup D hne hdir) := by
      rw [himg]; exact isLUB_directedSup hne hdir
    exact (isLUB_directedSup (hne.image (ψ.comp φ)) _).unique hlub
/-- Congruence-stable **Vickers–Townsend Dcpo Coverage Theorem**: for a bounded distributive
lattice `G` and a congruence-stable dcpo relation set `R`, the frame presented by
`bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R` is order-isomorphic to `PresentedDcpo R`. -/
noncomputable def dcpoCoverageOrderIsoOfStable {G : Type u} [DistribLattice G] [BoundedOrder G]
    {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R) :
    PresentedFrame (bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R) ≃o PresentedDcpo R := by
  set R_frm := bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R
  let instFrm : Order.Frame (PresentedDcpo R) := PresentedDcpo.frameOfStable hR
  have hpo : instFrm.toCompleteLattice.toPartialOrder = PresentedDcpo.instPartialOrder R := by
    change (PresentedDcpo.frameOfStable hR).toCompleteLattice.toPartialOrder = _
    unfold PresentedDcpo.frameOfStable PresentedDcpo.completeLatticeOfStable; rfl
  let φ_frm : @FrameHom (PresentedFrame R_frm) (PresentedDcpo R) _ instFrm.toCompleteLattice :=
    @PresentedFrame.lift G (PresentedDcpo R) instFrm R_frm
      (PresentedDcpo.gen R) (gen_allHold_of_stable hR)
  let φ : ScottContinuousHom (PresentedFrame R_frm) (PresentedDcpo R) :=
    ScottContinuousHom.mk' φ_frm fun d _ _ u hu ↦ by
      rw [isLUB_iff_sSup_eq] at hu; subst hu
      rw [map_sSup φ_frm d]
      have hlub :=
        @CompleteLattice.isLUB_sSup (PresentedDcpo R) instFrm.toCompleteLattice (φ_frm '' d)
      rwa [hpo] at hlub
  let ψ : ScottContinuousHom (PresentedDcpo R) (PresentedFrame R_frm) :=
    PresentedDcpo.lift hR.1
      ⟨PresentedFrame.gen R_frm,
        ((PresentedFrame.allHold_gen R_frm).mono
          Set.subset_union_left).monotone_of_bddLatticeFrameRels⟩
      (FrameRel.allHold_dcpoToFrameRels_iff.mp
        ((PresentedFrame.allHold_gen R_frm).mono Set.subset_union_right))
  have hφ_gen : ∀ g : G, φ (PresentedFrame.gen R_frm g) = PresentedDcpo.gen R g := fun g ↦
    @PresentedFrame.lift_gen G (PresentedDcpo R) instFrm R_frm
      (PresentedDcpo.gen R) (gen_allHold_of_stable hR) g
  have hψ_gen : ∀ g : G, ψ (PresentedDcpo.gen R g) = PresentedFrame.gen R_frm g := fun g ↦
    PresentedDcpo.lift_gen hR.1 _ _ g
  have hleft : ∀ y : PresentedFrame R_frm, ψ (φ y) = y :=
    dcpoCoverage_left_inv φ ψ fun g ↦ by rw [hφ_gen, hψ_gen]
  exact ⟨⟨φ, ψ, hleft, fun x ↦ DFunLike.congr_fun
      (PresentedDcpo.hom_ext (h₁ := φ.comp ψ) (h₂ := ScottContinuousHom.id _) fun g ↦ by
        dsimp only [ScottContinuousHom.comp_apply, ScottContinuousHom.id_apply]
        rw [hψ_gen, hφ_gen]) x⟩,
    fun {y₁ y₂} ↦
      ⟨fun h ↦ by rw [← hleft y₁, ← hleft y₂]; exact OrderHomClass.mono ψ h,
       fun h ↦ OrderHomClass.mono φ h⟩⟩
@[simp, grind =] lemma dcpoCoverageOrderIsoOfStable_gen {G : Type u} [DistribLattice G]
    [BoundedOrder G] {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R) (g : G) :
    dcpoCoverageOrderIsoOfStable hR
      (PresentedFrame.gen (bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R) g) =
      PresentedDcpo.gen R g := by
  unfold dcpoCoverageOrderIsoOfStable; dsimp only
  exact @PresentedFrame.lift_gen G (PresentedDcpo R) (PresentedDcpo.frameOfStable hR)
    (bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R) (PresentedDcpo.gen R)
    (gen_allHold_of_stable hR) g
@[simp, grind =] lemma dcpoCoverageOrderIsoOfStable_symm_gen {G : Type u} [DistribLattice G]
    [BoundedOrder G] {R : Set (DcpoRel G)} (hR : IsDcpoCongruenceStable R) (g : G) :
    (dcpoCoverageOrderIsoOfStable hR).symm (PresentedDcpo.gen R g) =
      PresentedFrame.gen (bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R) g := by
  unfold dcpoCoverageOrderIsoOfStable; dsimp only
  exact PresentedDcpo.lift_gen
    (Q := PresentedFrame (bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R)) hR.1 _ _ g
/-- **Vickers–Townsend Dcpo Coverage Theorem**: for a bounded distributive lattice `G` and a
meet- and join-stable dcpo relation set `R` (`IsDcpoTypeRel R`), the frame presented by
`bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R` is order-isomorphic to `PresentedDcpo R`. -/
noncomputable def dcpoCoverageOrderIso {G : Type u} [DistribLattice G] [BoundedOrder G]
    {R : Set (DcpoRel G)} (hR : IsDcpoTypeRel R) :
    PresentedFrame (bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R) ≃o PresentedDcpo R :=
  dcpoCoverageOrderIsoOfStable hR.isDcpoCongruenceStable
@[simp, grind =] lemma dcpoCoverageOrderIso_gen {G : Type u} [DistribLattice G] [BoundedOrder G]
    {R : Set (DcpoRel G)} (hR : IsDcpoTypeRel R) (g : G) :
    dcpoCoverageOrderIso hR
      (PresentedFrame.gen (bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R) g) =
      PresentedDcpo.gen R g :=
  dcpoCoverageOrderIsoOfStable_gen hR.isDcpoCongruenceStable g
@[simp, grind =] lemma dcpoCoverageOrderIso_symm_gen {G : Type u} [DistribLattice G]
    [BoundedOrder G] {R : Set (DcpoRel G)} (hR : IsDcpoTypeRel R) (g : G) :
    (dcpoCoverageOrderIso hR).symm (PresentedDcpo.gen R g) =
      PresentedFrame.gen (bddLatticeFrameRels G ∪ DcpoRel.toFrameRels R) g :=
  dcpoCoverageOrderIsoOfStable_symm_gen hR.isDcpoCongruenceStable g
end Coverage
/-! ### `[Nontrivial]` hypothesis-sharpness counterexample on `Bool × Bool` -/
section Counterexample
/-- Non-meet/join-stable singleton dcpo relation `{({(true, true)}, {(true, false)})}` on the
nontrivial 4-element Boolean diamond `Bool × Bool`. -/
def nonStableDcpoRels : Set (DcpoRel (Bool × Bool)) := {({(true, true)}, {(true, false)})}
/-- `nonStableDcpoRels` fails `IsDcpoTypeRel` because pulling back along `(false, true)` sends
`({(true, true)}, {(true, false)})` to `({(false, true)}, {(false, false)})`. -/
theorem not_isDcpoTypeRel_nonStableDcpoRels : ¬ IsDcpoTypeRel nonStableDcpoRels := by
  intro h
  have hmem := ((h ({(true, true)}, {(true, false)}) (Set.mem_singleton _)).2 (false, true)).1
  rw [nonStableDcpoRels, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  have hft : (false, true) ∈ (fun x : Bool × Bool ↦ x ⊓ (false, true)) '' {(true, true)} :=
    ⟨(true, true), Set.mem_singleton _, rfl⟩
  rw [hmem.1, Set.mem_singleton_iff] at hft
  exact Bool.false_ne_true (congrArg Prod.fst hft)
private lemma isSubframe_bot_top {L : Type*} [Order.Frame L] : IsSubframe ({⊥, ⊤} : Set L) := by
  refine ⟨Or.inr rfl, ?_, fun U hU ↦ ?_⟩
  · rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
  · by_cases htop : (⊤ : L) ∈ U
    · rw [eq_top_iff.mpr (le_sSup htop)]; exact Or.inr rfl
    · have hle : sSup U ≤ ⊥ := sSup_le fun u hu ↦ by
        rcases hU hu with rfl | rfl
        · exact le_rfl
        · exact False.elim (htop hu)
      rw [le_bot_iff.mp hle]; exact Or.inl rfl
private lemma eq_bot_or_top_nonStable :
    ∀ x : PresentedFrame
      (bddLatticeFrameRels (Bool × Bool) ∪ DcpoRel.toFrameRels nonStableDcpoRels),
      x = ⊥ ∨ x = ⊤ := by
  set R_frm := bddLatticeFrameRels (Bool × Bool) ∪ DcpoRel.toFrameRels nonStableDcpoRels
  intro x
  let S : Subframe (PresentedFrame R_frm) := Subframe.ofSet {⊥, ⊤} isSubframe_bot_top
  have hall := PresentedFrame.allHold_gen R_frm
  rw [FrameRel.allHold_union, FrameRel.allHold_bddLatticeFrameRels_iff,
    FrameRel.allHold_dcpoToFrameRels_iff, nonStableDcpoRels, DcpoRel.allHold_singleton,
    DcpoRel.holds_iff_iSup_le] at hall
  obtain ⟨⟨⟨htop, hinf⟩, ⟨hbot, hsup⟩⟩, hrel⟩ := hall
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left] at hrel
  have h10 : PresentedFrame.gen R_frm (true, false) = ⊤ := eq_top_iff.mpr (htop ▸ hrel)
  have h01 : PresentedFrame.gen R_frm (false, true) = ⊥ := by
    have hmeet : ((true, false) : Bool × Bool) ⊓ (false, true) = (false, false) := rfl
    calc PresentedFrame.gen R_frm (false, true)
      _ = ⊤ ⊓ PresentedFrame.gen R_frm (false, true) := (top_inf_eq _).symm
      _ = PresentedFrame.gen R_frm (true, false) ⊓ PresentedFrame.gen R_frm (false, true) := by
          rw [h10]
      _ = PresentedFrame.gen R_frm (false, false) := by rw [← hmeet, hinf]
      _ = ⊥ := hbot
  have hmem : ∀ p : Bool × Bool, PresentedFrame.gen R_frm p ∈ S := fun ⟨b₁, b₂⟩ ↦ by
    cases b₁ <;> cases b₂
    · change PresentedFrame.gen R_frm ⊥ ∈ S; rw [hbot]; exact Or.inl rfl
    · rw [h01]; exact Or.inl rfl
    · rw [h10]; exact Or.inr rfl
    · change PresentedFrame.gen R_frm ⊤ ∈ S; rw [htop]; exact Or.inr rfl
  let gS : Bool × Bool → S := fun p ↦ ⟨PresentedFrame.gen R_frm p, hmem p⟩
  have hgS : FrameRel.AllHold gS R_frm := by
    rw [FrameRel.allHold_union, FrameRel.allHold_bddLatticeFrameRels_iff,
      FrameRel.allHold_dcpoToFrameRels_iff, nonStableDcpoRels, DcpoRel.allHold_singleton,
      DcpoRel.holds_iff_iSup_le]
    refine ⟨⟨⟨Subtype.ext htop, fun p q ↦ Subtype.ext (hinf p q)⟩,
      ⟨Subtype.ext hbot, fun p q ↦ Subtype.ext (hsup p q)⟩⟩, ?_⟩
    simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, ← Subtype.coe_le_coe]; exact hrel
  have hid : S.subtype.comp (PresentedFrame.lift gS hgS) = FrameHom.id _ :=
    PresentedFrame.hom_ext fun p ↦ by simp [gS]
  have hx : x = S.subtype (PresentedFrame.lift gS hgS x) := (DFunLike.congr_fun hid x).symm
  rw [hx]; exact (PresentedFrame.lift gS hgS x).2
private lemma fst_allHold_bdd_nonStable :
    FrameRel.AllHold (fun p : Bool × Bool ↦ p.1)
      (bddLatticeFrameRels (Bool × Bool) ∪ DcpoRel.toFrameRels nonStableDcpoRels) := by
  rw [FrameRel.allHold_union, FrameRel.allHold_bddLatticeFrameRels_iff,
    FrameRel.allHold_dcpoToFrameRels_iff, nonStableDcpoRels, DcpoRel.allHold_singleton,
    DcpoRel.holds_iff_iSup_le]
  exact ⟨⟨⟨rfl, fun _ _ ↦ rfl⟩, ⟨rfl, fun _ _ ↦ rfl⟩⟩, by simp⟩
private lemma fst_allHold_amb_nonStable :
    FrameRel.AllHold (fun p : Bool × Bool ↦ p.1) (dcpoAmbientRels nonStableDcpoRels) := by
  rw [dcpoAmbientRels, FrameRel.allHold_union, FrameRel.allHold_posetFrameRels_iff,
    FrameRel.allHold_dcpoToFrameRels_iff, nonStableDcpoRels, DcpoRel.allHold_singleton,
    DcpoRel.holds_iff_iSup_le]
  exact ⟨fun _ _ h ↦ h.1, by simp⟩
/-- Both `PresentedFrame` and `PresentedDcpo` for `nonStableDcpoRels` are nontrivial, yet no
order isomorphism exists between them (they have cardinalities `2` and at least `3` respectively),
witnessing sharpness of `IsDcpoTypeRel` and `IsDcpoCongruenceStable` in the Vickers–Townsend
Dcpo Coverage Theorem. -/
theorem isEmpty_presentedFrame_orderIso_presentedDcpo_nonStableDcpoRels :
    IsEmpty (PresentedFrame
      (bddLatticeFrameRels (Bool × Bool) ∪ DcpoRel.toFrameRels nonStableDcpoRels) ≃o
        PresentedDcpo nonStableDcpoRels) := by
  refine ⟨fun e ↦ ?_⟩
  have hf₂ : FrameRel.AllHold (fun p : Bool × Bool ↦ p.1 || p.2)
      (dcpoAmbientRels nonStableDcpoRels) := by
    rw [dcpoAmbientRels, FrameRel.allHold_union, FrameRel.allHold_posetFrameRels_iff,
      FrameRel.allHold_dcpoToFrameRels_iff, nonStableDcpoRels, DcpoRel.allHold_singleton,
      DcpoRel.holds_iff_iSup_le]
    refine ⟨fun ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨h₁, h₂⟩ ↦ ?_, by simp⟩
    cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp_all
  let φ₁ := PresentedFrame.lift (fun p : Bool × Bool ↦ p.1) fst_allHold_amb_nonStable
  let φ₂ := PresentedFrame.lift (fun p : Bool × Bool ↦ p.1 || p.2) hf₂
  let u₀ := PresentedDcpo.gen nonStableDcpoRels (false, false)
  let u₁ := PresentedDcpo.gen nonStableDcpoRels (false, true)
  let u₂ := PresentedDcpo.gen nonStableDcpoRels (true, true)
  have h01 : u₀ < u₁ := lt_of_le_of_ne
    ((PresentedDcpo.gen nonStableDcpoRels).monotone ⟨le_rfl, Bool.false_le true⟩) fun h ↦ by
      have hEq := congrArg (fun u : PresentedDcpo nonStableDcpoRels ↦ φ₂ u.val) h
      simp only [u₀, u₁, PresentedDcpo.val_gen, φ₂, PresentedFrame.lift_gen] at hEq
      exact Bool.false_ne_true hEq
  have h12 : u₁ < u₂ := lt_of_le_of_ne
    ((PresentedDcpo.gen nonStableDcpoRels).monotone ⟨Bool.false_le true, le_rfl⟩) fun h ↦ by
      have hEq := congrArg (fun u : PresentedDcpo nonStableDcpoRels ↦ φ₁ u.val) h
      simp only [u₁, u₂, PresentedDcpo.val_gen, φ₁, PresentedFrame.lift_gen] at hEq
      exact Bool.false_ne_true hEq
  rcases eq_bot_or_top_nonStable (e.symm u₁) with h₁ | h₁
  · exact not_lt_bot (h₁ ▸ e.symm.strictMono h01)
  · exact not_top_lt (h₁ ▸ e.symm.strictMono h12)
/-- `nonStableDcpoRels` also fails `IsDcpoCongruenceStable`. -/
theorem not_isDcpoCongruenceStable_nonStableDcpoRels :
    ¬ IsDcpoCongruenceStable nonStableDcpoRels :=
  fun h ↦ isEmpty_presentedFrame_orderIso_presentedDcpo_nonStableDcpoRels.false
    (dcpoCoverageOrderIsoOfStable h)
/-- `PresentedFrame` for `nonStableDcpoRels` is `[Nontrivial]`. -/
instance instNontrivialPresentedFrameNonStableDcpoRels :
    Nontrivial (PresentedFrame
      (bddLatticeFrameRels (Bool × Bool) ∪ DcpoRel.toFrameRels nonStableDcpoRels)) := by
  let φ := PresentedFrame.lift (fun p : Bool × Bool ↦ p.1) fst_allHold_bdd_nonStable
  refine ⟨⟨⊥, ⊤, fun h ↦ Bool.false_ne_true ?_⟩⟩
  exact (map_bot φ).symm.trans ((congrArg φ h).trans (map_top φ))
/-- `PresentedDcpo nonStableDcpoRels` is `[Nontrivial]`. -/
instance instNontrivialPresentedDcpoNonStableDcpoRels :
    Nontrivial (PresentedDcpo nonStableDcpoRels) := by
  let φ := PresentedFrame.lift (fun p : Bool × Bool ↦ p.1) fst_allHold_amb_nonStable
  refine ⟨⟨PresentedDcpo.gen nonStableDcpoRels (false, false),
    PresentedDcpo.gen nonStableDcpoRels (true, false), fun h ↦ Bool.false_ne_true ?_⟩⟩
  have hEq := congrArg (fun u : PresentedDcpo nonStableDcpoRels ↦ φ u.val) h
  simp [PresentedDcpo.val_gen, φ] at hEq
end Counterexample
end Order
