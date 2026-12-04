module

public import PaperLib.Topology.EtaleGroupoid.PartialAction
public import PaperLib.Topology.EtaleGroupoid.PrefixExpansion

/-!
# Buss–Exel Globalization Correspondence for Topological Partial Actions

This module establishes the Buss–Exel bijection between topological partial actions of an inverse
semigroup $\mathcal{A}$ on an arbitrary topological space $X$ (`InverseSemigroup.PartialAction A X`)
and genuine topological actions of its prefix expansion $\mathcal{S}_{\mathcal{A}}$ on $X$
(`InverseSemigroup.GenuineAction (PrefixExpansion A) X`), together with explicit domain, image,
pointwise evaluation, orbit, and invariant-set formulas:

1. **Action lifts and restrictions (`PartialAction.toPrefixGenuineAction`,
   `GenuineAction.ofPrefixPartialAction`, `PrefixExpansion.partialActionEquivGenuineAction`)**:
   lifts any `PartialAction A X` along `PrefixExpansion.strongPremorphismEquivMulHom` to a
   `GenuineAction (PrefixExpansion A) X` and restricts any genuine action of `PrefixExpansion A`
   along `PrefixExpansion.of` to a `PartialAction A X`, proving equivalence of idempotent
   non-degeneracy via `PrefixExpansion.naturalLE_of_val`.
2. **Generator, idempotent, normal-form, and general evaluation formulas**:
   identifies the lifted action on `PrefixExpansion.of a`, on `PrefixExpansion.eps c` (acting as the
   open partial identity on `ϑ.im c`), on `PrefixExpansion.listEpsMul l a`, and on an arbitrary
   element `x : PrefixExpansion A` (`dom_toPrefixGenuineAction`, `im_toPrefixGenuineAction`,
   `act_toPrefixGenuineAction`).
3. **Orbit and invariant-set preservation**: proves that a partial action `ϑ` and its prefix
   globalization `ϑ.toPrefixGenuineAction` induce identical orbit relations, orbits, and invariant
   subsets on $X$, with concrete `[Nontrivial]` specialization to `Semigroup.BicyclicMonoid` on
   `ℕ`.

## Main declarations

- `InverseSemigroup.PartialAction.toPrefixGenuineAction`,
  `InverseSemigroup.GenuineAction.ofPrefixPartialAction`,
  `InverseSemigroup.PrefixExpansion.partialActionEquivGenuineAction`.
- `InverseSemigroup.PartialAction.oph_toPrefixGenuineAction_of`,
  `InverseSemigroup.PartialAction.dom_toPrefixGenuineAction_of`,
  `InverseSemigroup.PartialAction.im_toPrefixGenuineAction_of`,
  `InverseSemigroup.PartialAction.act_toPrefixGenuineAction_of`.
- `InverseSemigroup.PartialAction.oph_toPrefixGenuineAction_eps`,
  `InverseSemigroup.PartialAction.dom_toPrefixGenuineAction_eps`,
  `InverseSemigroup.PartialAction.im_toPrefixGenuineAction_eps`,
  `InverseSemigroup.PartialAction.act_toPrefixGenuineAction_eps`.
- `InverseSemigroup.PartialAction.dom_toPrefixGenuineAction_listEpsMul`,
  `InverseSemigroup.PartialAction.dom_toPrefixGenuineAction`,
  `InverseSemigroup.PartialAction.im_toPrefixGenuineAction`,
  `InverseSemigroup.PartialAction.act_toPrefixGenuineAction`.
- `InverseSemigroup.PartialAction.orbitRel_toPrefixGenuineAction_iff`,
  `InverseSemigroup.PartialAction.orbit_toPrefixGenuineAction`,
  `InverseSemigroup.PartialAction.isInvariant_toPrefixGenuineAction_iff`.
-/

@[expose] public section

namespace InverseSemigroup

/-! ### 1. Bijection Between `PartialAction A X` and `GenuineAction (PrefixExpansion A) X` -/

section ActionCorrespondence

open Set

variable {A X : Type*} [InverseSemigroup A] [TopologicalSpace X]

/-- **Buss–Exel globalization**: lifts a topological partial action `ϑ : PartialAction A X` to a
genuine topological action of `PrefixExpansion A` on `X`. -/
noncomputable def PartialAction.toPrefixGenuineAction (ϑ : PartialAction A X) :
    GenuineAction (PrefixExpansion A) X where
  toMulHom := PrefixExpansion.strongPremorphismEquivMulHom A (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ
    ⟨ϑ.toMap, ϑ.isStrongPremorphism⟩
  iUnion_im_idempotents' := by
    refine eq_univ_of_forall fun σ ↦ ?_
    rcases mem_iUnion₂.mp (ϑ.iUnion_im_idempotents'.symm ▸ mem_univ σ) with ⟨e, he, hσ⟩
    refine mem_iUnion.mpr ⟨PrefixExpansion.of e, mem_iUnion.mpr
      ⟨PrefixExpansion.mem_idempotents_iff.mpr he, ?_⟩⟩
    simpa only [PrefixExpansion.strongPremorphismEquivMulHom_apply, PrefixExpansion.lift_of]
      using hσ

/-- Restricts a genuine action `θ : GenuineAction (PrefixExpansion A) X` along
`PrefixExpansion.of : A → PrefixExpansion A` to a topological partial action of `A` on `X`. -/
noncomputable def GenuineAction.ofPrefixPartialAction
    (θ : GenuineAction (PrefixExpansion A) X) : PartialAction A X :=
  let ψ := (PrefixExpansion.strongPremorphismEquivMulHom A
    (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ).symm θ.toMulHom
  { toMap := ψ.1
    isPremorphism' := ψ.2.toIsPremorphism
    mono' := fun _ _ h ↦ ψ.2.mono h
    iUnion_im_idempotents' := by
      refine eq_univ_of_forall fun σ ↦ ?_
      rcases mem_iUnion₂.mp (θ.toPartialAction.iUnion_im_idempotents.symm ▸ mem_univ σ) with
        ⟨u, hu, hσ⟩
      have hu_val : u.val ∈ idempotents A := PrefixExpansion.mem_idempotents_iff.mp hu
      have hσ_of : σ ∈ θ.toPartialAction.im (PrefixExpansion.of u.val) :=
        θ.toPartialAction.im_mono (PrefixExpansion.naturalLE_of_val u) hσ
      exact mem_iUnion.mpr ⟨u.val, mem_iUnion.mpr ⟨hu_val, hσ_of⟩⟩ }

/-- Restricting `ϑ.toPrefixGenuineAction` along `PrefixExpansion.of` recovers `ϑ`. -/
@[simp, grind =]
theorem GenuineAction.ofPrefixPartialAction_toPrefixGenuineAction (ϑ : PartialAction A X) :
    ϑ.toPrefixGenuineAction.ofPrefixPartialAction = ϑ := by
  refine PartialAction.ext (funext fun a ↦ ?_)
  exact congrFun (congrArg Subtype.val
    ((PrefixExpansion.strongPremorphismEquivMulHom A
      (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ).symm_apply_apply
      ⟨ϑ.toMap, ϑ.isStrongPremorphism⟩)) a

/-- Lifting `θ.ofPrefixPartialAction` back to `PrefixExpansion A` recovers `θ`. -/
@[simp, grind =]
theorem PartialAction.toPrefixGenuineAction_ofPrefixPartialAction
    (θ : GenuineAction (PrefixExpansion A) X) :
    θ.ofPrefixPartialAction.toPrefixGenuineAction = θ := by
  refine GenuineAction.ext (DFunLike.ext _ _ fun x ↦ ?_)
  exact DFunLike.congr_fun
    ((PrefixExpansion.strongPremorphismEquivMulHom A
      (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ).apply_symm_apply
      θ.toMulHom) x

end ActionCorrespondence

section ActionEquiv

/-- **Buss–Exel partial-action correspondence**: topological partial actions of an inverse semigroup
`A` on a topological space `X` are in canonical bijection with genuine topological actions of
`PrefixExpansion A` on `X`. -/
noncomputable def PrefixExpansion.partialActionEquivGenuineAction (A X : Type*)
    [InverseSemigroup A] [TopologicalSpace X] :
    PartialAction A X ≃ GenuineAction (PrefixExpansion A) X where
  toFun := PartialAction.toPrefixGenuineAction
  invFun := GenuineAction.ofPrefixPartialAction
  left_inv := GenuineAction.ofPrefixPartialAction_toPrefixGenuineAction
  right_inv := PartialAction.toPrefixGenuineAction_ofPrefixPartialAction

/-- Forward evaluation of `PrefixExpansion.partialActionEquivGenuineAction`. -/
@[simp, grind =]
lemma PrefixExpansion.partialActionEquivGenuineAction_apply {A X : Type*} [InverseSemigroup A]
    [TopologicalSpace X] (ϑ : PartialAction A X) :
    PrefixExpansion.partialActionEquivGenuineAction A X ϑ = ϑ.toPrefixGenuineAction := rfl

/-- Inverse evaluation of `PrefixExpansion.partialActionEquivGenuineAction`. -/
@[simp, grind =]
lemma PrefixExpansion.partialActionEquivGenuineAction_symm_apply {A X : Type*} [InverseSemigroup A]
    [TopologicalSpace X] (θ : GenuineAction (PrefixExpansion A) X) :
    (PrefixExpansion.partialActionEquivGenuineAction A X).symm θ = θ.ofPrefixPartialAction := rfl

end ActionEquiv

/-! ### 2. Domain, Image, Pointwise Evaluation, and Orbit Formulas -/

namespace PartialAction

section PrefixActionFormulas

open Set

variable {A X : Type*} [InverseSemigroup A] [TopologicalSpace X] (ϑ : PartialAction A X)

@[simp, grind =]
lemma toMap_toPrefixGenuineAction_of (a : A) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).toMap (PrefixExpansion.of a) = ϑ.toMap a := by
  change (PrefixExpansion.strongPremorphismEquivMulHom A (PaperLib.OpenPartialHomeo X)ᵐᵒᵖ
    ⟨ϑ.toMap, ϑ.isStrongPremorphism⟩) (PrefixExpansion.of a) = ϑ.toMap a
  rw [PrefixExpansion.strongPremorphismEquivMulHom_apply, PrefixExpansion.lift_of]

/-- On a canonical generator `PrefixExpansion.of a`, the lifted open partial homeomorphism agrees
with `ϑ.oph a`. -/
@[simp, grind =]
theorem oph_toPrefixGenuineAction_of (a : A) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).oph (PrefixExpansion.of a) = ϑ.oph a :=
  congrArg MulOpposite.unop (ϑ.toMap_toPrefixGenuineAction_of a)

/-- Relational graph of `ϑ.toPrefixGenuineAction` on `PrefixExpansion.of a`. -/
@[simp, grind =]
theorem rel_toPrefixGenuineAction_of (a : A) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).rel (PrefixExpansion.of a) = ϑ.rel a :=
  congrArg PaperLib.OpenPartialHomeo.graph (ϑ.oph_toPrefixGenuineAction_of a)

/-- Domain of `ϑ.toPrefixGenuineAction` on a generator `PrefixExpansion.of a`. -/
@[simp, grind =]
theorem dom_toPrefixGenuineAction_of (a : A) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).dom (PrefixExpansion.of a) = ϑ.dom a :=
  congrArg SetRel.dom (ϑ.rel_toPrefixGenuineAction_of a)

/-- Image of `ϑ.toPrefixGenuineAction` on a generator `PrefixExpansion.of a`. -/
@[simp, grind =]
theorem im_toPrefixGenuineAction_of (a : A) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).im (PrefixExpansion.of a) = ϑ.im a :=
  congrArg SetRel.cod (ϑ.rel_toPrefixGenuineAction_of a)

/-- Pointwise evaluation of `ϑ.toPrefixGenuineAction` on `PrefixExpansion.of a`. -/
@[grind =]
theorem act_toPrefixGenuineAction_of (a : A) {σ : X}
    (hσ : σ ∈ (ϑ.toPrefixGenuineAction.toWeakPartialAction).dom (PrefixExpansion.of a)) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).act (PrefixExpansion.of a) σ hσ =
      ϑ.act a σ (ϑ.dom_toPrefixGenuineAction_of a ▸ hσ) := by
  simp only [WeakPartialAction.act_def, ϑ.oph_toPrefixGenuineAction_of a]

/-- Each generating idempotent `PrefixExpansion.eps c` acts via
`PaperLib.OpenPartialHomeo.ofOpen` on the open image `ϑ.im c`. -/
theorem oph_toPrefixGenuineAction_eps (c : A) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).oph (PrefixExpansion.eps c) =
      PaperLib.OpenPartialHomeo.ofOpen (ϑ.isOpen_im c) := by
  have hmul : (ϑ.toPrefixGenuineAction.toWeakPartialAction).toMap (PrefixExpansion.eps c) =
      ϑ.toMap c * star (ϑ.toMap c) := by
    change ϑ.toPrefixGenuineAction.toMulHom (PrefixExpansion.of c * PrefixExpansion.of (star c)) = _
    rw [map_mul]
    change (ϑ.toPrefixGenuineAction.toWeakPartialAction).toMap (PrefixExpansion.of c) *
      (ϑ.toPrefixGenuineAction.toWeakPartialAction).toMap (PrefixExpansion.of (star c)) = _
    rw [ϑ.toMap_toPrefixGenuineAction_of, ϑ.toMap_toPrefixGenuineAction_of,
      ϑ.isPremorphism.map_star]
  have hop : ϑ.toMap c * star (ϑ.toMap c) =
      MulOpposite.op (PaperLib.OpenPartialHomeo.ofOpen (ϑ.isOpen_im c)) := by
    change MulOpposite.op (ϑ.oph c) * star (MulOpposite.op (ϑ.oph c)) = _
    rw [OpenPartialHomeo.op_mul_star_self]
    rfl
  exact congrArg MulOpposite.unop (hmul.trans hop)

/-- Relational graph of `ϑ.toPrefixGenuineAction` on `PrefixExpansion.eps c`. -/
@[simp, grind =]
theorem rel_toPrefixGenuineAction_eps (c : A) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).rel (PrefixExpansion.eps c) =
      PaperLib.SetRel.partialId (ϑ.im c) :=
  congrArg PaperLib.OpenPartialHomeo.graph (ϑ.oph_toPrefixGenuineAction_eps c)

/-- Domain of `ϑ.toPrefixGenuineAction` on `PrefixExpansion.eps c` equals `ϑ.im c`. -/
@[simp, grind =]
theorem dom_toPrefixGenuineAction_eps (c : A) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).dom (PrefixExpansion.eps c) = ϑ.im c := by
  rw [WeakPartialAction.dom_def, ϑ.rel_toPrefixGenuineAction_eps, PaperLib.SetRel.dom_partialId]

/-- Image of `ϑ.toPrefixGenuineAction` on `PrefixExpansion.eps c` equals `ϑ.im c`. -/
@[simp, grind =]
theorem im_toPrefixGenuineAction_eps (c : A) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).im (PrefixExpansion.eps c) = ϑ.im c := by
  rw [WeakPartialAction.im_def, ϑ.rel_toPrefixGenuineAction_eps, PaperLib.SetRel.cod_partialId]

/-- Pointwise evaluation of `ϑ.toPrefixGenuineAction` on `PrefixExpansion.eps c` is the identity. -/
theorem act_toPrefixGenuineAction_eps (c : A) {σ : X}
    (hσ : σ ∈ (ϑ.toPrefixGenuineAction.toWeakPartialAction).dom (PrefixExpansion.eps c)) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).act (PrefixExpansion.eps c) σ hσ = σ :=
  (ϑ.toPrefixGenuineAction.toWeakPartialAction).act_of_mem_idempotents
    (PrefixExpansion.eps_mem_idempotents c) hσ

private lemma mem_rel_toPrefixGenuineAction_listEpsMul_iff (l : List A) (a : A) {σ τ : X} :
    (σ, τ) ∈ (ϑ.toPrefixGenuineAction.toWeakPartialAction).rel
        (PrefixExpansion.listEpsMul l a) ↔
      (σ, τ) ∈ ϑ.rel a ∧ ∀ c ∈ l, τ ∈ ϑ.im c := by
  let θ := ϑ.toPrefixGenuineAction.toWeakPartialAction
  induction l with
  | nil =>
    simp only [PrefixExpansion.listEpsMul_nil, ϑ.rel_toPrefixGenuineAction_of, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
  | cons c t ih =>
    have hmul : θ.rel (PrefixExpansion.eps c * PrefixExpansion.listEpsMul t a) =
        (θ.rel (PrefixExpansion.listEpsMul t a)).comp (θ.rel (PrefixExpansion.eps c)) :=
      congrArg (PaperLib.OpenPartialHomeo.graph ∘ MulOpposite.unop)
        (ϑ.toPrefixGenuineAction.toMulHom.map_mul _ _)
    rw [PrefixExpansion.listEpsMul_cons, hmul, ϑ.rel_toPrefixGenuineAction_eps c, SetRel.mem_comp]
    simp only [PaperLib.SetRel.mem_partialId_iff, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨υ, hσυ, hυc, rfl⟩
      rcases ih.mp hσυ with ⟨hrel, ht⟩
      exact ⟨hrel, hυc, ht⟩
    · rintro ⟨hrel, hτc, ht⟩
      exact ⟨τ, ih.mpr ⟨hrel, ht⟩, hτc, rfl⟩

/-- Relational graph characterization of `ϑ.toPrefixGenuineAction` on `PrefixExpansion A`. -/
theorem mem_rel_toPrefixGenuineAction_iff (x : PrefixExpansion A) {σ τ : X} :
    (σ, τ) ∈ (ϑ.toPrefixGenuineAction.toWeakPartialAction).rel x ↔
      (σ, τ) ∈ ϑ.rel x.val ∧ ∀ c ∈ x.subset, τ ∈ ϑ.im c := by
  obtain ⟨l, -, hl, hx⟩ := PrefixExpansion.eq_listEpsMul x
  conv_lhs => rw [hx]
  rw [ϑ.mem_rel_toPrefixGenuineAction_listEpsMul_iff l x.val]
  exact and_congr_right' (forall_congr' fun c ↦ imp_congr_left (hl c))

/-- Domain formula for `ϑ.toPrefixGenuineAction` on a normal-form product
`PrefixExpansion.listEpsMul l a`. -/
theorem dom_toPrefixGenuineAction_listEpsMul (l : List A) (a : A) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).dom (PrefixExpansion.listEpsMul l a) =
      ϑ.dom a ∩ {σ : X | ∀ hσ : σ ∈ ϑ.dom a, ϑ.act a σ hσ ∈ ⋂ c ∈ l, ϑ.im c} := by
  ext σ
  rw [WeakPartialAction.dom_def, SetRel.mem_dom]
  simp only [ϑ.mem_rel_toPrefixGenuineAction_listEpsMul_iff, ϑ.mem_rel_iff, mem_inter_iff,
    mem_ofPred_eq, mem_iInter]
  constructor
  · rintro ⟨_, ⟨hσ, rfl⟩, hl⟩
    exact ⟨hσ, fun _ c hc ↦ hl c hc⟩
  · rintro ⟨hσ, hl⟩
    exact ⟨ϑ.act a σ hσ, ⟨hσ, rfl⟩, fun c hc ↦ hl hσ c hc⟩

/-- Preimage-intersection domain formula for `PrefixExpansion.listEpsMul l a`. -/
theorem dom_toPrefixGenuineAction_listEpsMul_preimage (l : List A) (a : A) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).dom (PrefixExpansion.listEpsMul l a) =
      ϑ.dom a ∩ (ϑ.rel a).preimage (⋂ c ∈ l, ϑ.im c) := by
  ext σ
  simp only [ϑ.dom_toPrefixGenuineAction_listEpsMul, mem_inter_iff, mem_ofPred_eq,
    SetRel.mem_preimage, mem_iInter, ϑ.mem_rel_iff]
  refine and_congr_right fun hσ_dom ↦ ⟨fun h ↦ ⟨ϑ.act a σ hσ_dom, h hσ_dom, hσ_dom, rfl⟩, ?_⟩
  rintro ⟨_, hτ, _, rfl⟩ _ c hc
  exact hτ c hc

/-- Exact domain formula for `ϑ.toPrefixGenuineAction` at any `x : PrefixExpansion A`:
$\sigma \in \mathrm{dom}(\theta_x) \iff \sigma \in \mathrm{dom}(\vartheta_{x.\mathrm{val}}) \land
\forall c \in x.\mathrm{subset},\; \vartheta_{x.\mathrm{val}}(\sigma) \in
\mathrm{im}(\vartheta_c)$. -/
theorem dom_toPrefixGenuineAction (x : PrefixExpansion A) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).dom x =
      {σ : X | ∃ hσ : σ ∈ ϑ.dom x.val, ∀ c ∈ x.subset, ϑ.act x.val σ hσ ∈ ϑ.im c} := by
  ext σ
  rw [WeakPartialAction.dom_def, SetRel.mem_dom]
  simp only [ϑ.mem_rel_toPrefixGenuineAction_iff, ϑ.mem_rel_iff, mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨hσ, rfl⟩, hc⟩ ↦ ⟨hσ, hc⟩, fun ⟨hσ, hc⟩ ↦ ⟨ϑ.act x.val σ hσ, ⟨hσ, rfl⟩, hc⟩⟩

/-- Inclusion `θ.dom x ⊆ ϑ.dom x.val` for every `x : PrefixExpansion A`. -/
theorem dom_toPrefixGenuineAction_subset (x : PrefixExpansion A) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).dom x ⊆ ϑ.dom x.val := by
  intro σ hσ
  rw [ϑ.dom_toPrefixGenuineAction] at hσ
  exact hσ.1

/-- Inclusion `θ.dom (listEpsMul l a) ⊆ ϑ.dom a` for every `l : List A` and `a : A`. -/
theorem dom_toPrefixGenuineAction_listEpsMul_subset (l : List A) (a : A) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).dom (PrefixExpansion.listEpsMul l a) ⊆
      ϑ.dom a := by
  rw [ϑ.dom_toPrefixGenuineAction_listEpsMul]
  exact inter_subset_left

/-- Exact image formula for `ϑ.toPrefixGenuineAction` at any `x : PrefixExpansion A`:
$\mathrm{im}(\theta_x) = \bigcap_{c \in x.\mathrm{subset}} \mathrm{im}(\vartheta_c)$. -/
theorem im_toPrefixGenuineAction (x : PrefixExpansion A) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).im x = ⋂ c ∈ x.subset, ϑ.im c := by
  ext τ
  simp only [WeakPartialAction.im_def, SetRel.mem_cod, ϑ.mem_rel_toPrefixGenuineAction_iff,
    mem_iInter]
  refine ⟨fun ⟨_, _, hc⟩ c hcx ↦ hc c hcx, fun hc ↦ ?_⟩
  rcases hc x.val x.val_mem with ⟨σ, hστ⟩
  exact ⟨σ, hστ, hc⟩

/-- Pointwise evaluation formula for `ϑ.toPrefixGenuineAction` at any `x : PrefixExpansion A`: on
`θ.dom x`, `θ.act x` agrees with `ϑ.act x.val`. -/
theorem act_toPrefixGenuineAction (x : PrefixExpansion A) {σ : X}
    (hσ : σ ∈ (ϑ.toPrefixGenuineAction.toWeakPartialAction).dom x) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).act x σ hσ =
      ϑ.act x.val σ (ϑ.dom_toPrefixGenuineAction_subset x hσ) := by
  let θ := ϑ.toPrefixGenuineAction.toWeakPartialAction
  refine (θ.act_eq_iff_mem_rel hσ).mpr ?_
  rw [ϑ.mem_rel_toPrefixGenuineAction_iff]
  have hdom : σ ∈ {σ : X | ∃ hσ' : σ ∈ ϑ.dom x.val, ∀ c ∈ x.subset, ϑ.act x.val σ hσ' ∈ ϑ.im c} :=
    ϑ.dom_toPrefixGenuineAction x ▸ hσ
  rcases hdom with ⟨_, hc⟩
  exact ⟨ϑ.act_mem_rel x.val (ϑ.dom_toPrefixGenuineAction_subset x hσ), hc⟩

/-- Pointwise evaluation formula for `ϑ.toPrefixGenuineAction` on
`PrefixExpansion.listEpsMul l a`. -/
theorem act_toPrefixGenuineAction_listEpsMul (l : List A) (a : A) {σ : X}
    (hσ : σ ∈ (ϑ.toPrefixGenuineAction.toWeakPartialAction).dom
      (PrefixExpansion.listEpsMul l a)) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).act (PrefixExpansion.listEpsMul l a) σ hσ =
      ϑ.act a σ (ϑ.dom_toPrefixGenuineAction_listEpsMul_subset l a hσ) := by
  let θ := ϑ.toPrefixGenuineAction.toWeakPartialAction
  refine (θ.act_eq_iff_mem_rel hσ).mpr ?_
  rw [ϑ.mem_rel_toPrefixGenuineAction_listEpsMul_iff]
  have hdom := hσ
  rw [ϑ.dom_toPrefixGenuineAction_listEpsMul, mem_inter_iff, mem_ofPred_eq] at hdom
  refine ⟨ϑ.act_mem_rel a (ϑ.dom_toPrefixGenuineAction_listEpsMul_subset l a hσ), fun c hc ↦ ?_⟩
  exact mem_iInter₂.mp (hdom.2 hdom.1) c hc

/-- Orbit-relation agreement between `ϑ.toPrefixGenuineAction` and `ϑ`. -/
@[grind =]
theorem orbitRel_toPrefixGenuineAction_iff {σ τ : X} :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).OrbitRel σ τ ↔ ϑ.OrbitRel σ τ := by
  refine ⟨fun ⟨x, hσ, hact⟩ ↦ ⟨x.val, ϑ.dom_toPrefixGenuineAction_subset x hσ,
      (ϑ.act_toPrefixGenuineAction x hσ).symm.trans hact⟩,
    fun ⟨a, hσ, hact⟩ ↦ ?_⟩
  have hσ_of : σ ∈ (ϑ.toPrefixGenuineAction.toWeakPartialAction).dom (PrefixExpansion.of a) := by
    rwa [ϑ.dom_toPrefixGenuineAction_of]
  exact ⟨PrefixExpansion.of a, hσ_of, (ϑ.act_toPrefixGenuineAction_of a hσ_of).trans hact⟩

/-- Orbit agreement between `ϑ.toPrefixGenuineAction` and `ϑ`. -/
@[simp, grind =]
theorem orbit_toPrefixGenuineAction (σ : X) :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).orbit σ = ϑ.orbit σ :=
  Set.ext fun _ ↦ ϑ.orbitRel_toPrefixGenuineAction_iff

/-- Invariant-set agreement between `ϑ.toPrefixGenuineAction` and `ϑ`. -/
@[grind =]
theorem isInvariant_toPrefixGenuineAction_iff {M : Set X} :
    (ϑ.toPrefixGenuineAction.toWeakPartialAction).IsInvariant M ↔ ϑ.IsInvariant M := by
  simp only [WeakPartialAction.isInvariant_iff_forall_orbitRel,
    ϑ.orbitRel_toPrefixGenuineAction_iff]

end PrefixActionFormulas

end PartialAction

namespace GenuineAction

section OfPrefixFormulas

variable {A X : Type*} [InverseSemigroup A] [TopologicalSpace X]
  (θ : GenuineAction (PrefixExpansion A) X)

/-- Underlying open partial homeomorphism of `θ.ofPrefixPartialAction` at `a : A`. -/
@[simp, grind =]
theorem oph_ofPrefixPartialAction (a : A) :
    θ.ofPrefixPartialAction.oph a = θ.toWeakPartialAction.oph (PrefixExpansion.of a) := rfl

/-- Domain of `θ.ofPrefixPartialAction` at `a : A`. -/
@[simp, grind =]
theorem dom_ofPrefixPartialAction (a : A) :
    θ.ofPrefixPartialAction.dom a = θ.toWeakPartialAction.dom (PrefixExpansion.of a) := rfl

/-- Image of `θ.ofPrefixPartialAction` at `a : A`. -/
@[simp, grind =]
theorem im_ofPrefixPartialAction (a : A) :
    θ.ofPrefixPartialAction.im a = θ.toWeakPartialAction.im (PrefixExpansion.of a) := rfl

/-- Pointwise evaluation of `θ.ofPrefixPartialAction` at `a : A`. -/
theorem act_ofPrefixPartialAction (a : A) {σ : X}
    (hσ : σ ∈ θ.ofPrefixPartialAction.dom a) :
    θ.ofPrefixPartialAction.act a σ hσ =
      θ.toWeakPartialAction.act (PrefixExpansion.of a) σ hσ := rfl

/-- Orbit-relation agreement between `θ.ofPrefixPartialAction` and `θ`. -/
@[grind =]
theorem orbitRel_ofPrefixPartialAction_iff {σ τ : X} :
    θ.ofPrefixPartialAction.OrbitRel σ τ ↔ θ.toWeakPartialAction.OrbitRel σ τ := by
  conv_rhs => rw [← PartialAction.toPrefixGenuineAction_ofPrefixPartialAction θ]
  exact θ.ofPrefixPartialAction.orbitRel_toPrefixGenuineAction_iff.symm

/-- Orbit agreement between `θ.ofPrefixPartialAction` and `θ`. -/
@[simp, grind =]
theorem orbit_ofPrefixPartialAction (σ : X) :
    θ.ofPrefixPartialAction.orbit σ = θ.toWeakPartialAction.orbit σ :=
  Set.ext fun _ ↦ θ.orbitRel_ofPrefixPartialAction_iff

/-- Invariant-set agreement between `θ.ofPrefixPartialAction` and `θ`. -/
@[grind =]
theorem isInvariant_ofPrefixPartialAction_iff {M : Set X} :
    θ.ofPrefixPartialAction.IsInvariant M ↔ θ.toWeakPartialAction.IsInvariant M := by
  simp only [WeakPartialAction.isInvariant_iff_forall_orbitRel,
    θ.orbitRel_ofPrefixPartialAction_iff]

end OfPrefixFormulas

end GenuineAction

/-! ### 3. Concrete `[Nontrivial]` Witness -/

section NontrivialWitness

/-- Concrete `[Nontrivial]` witness: lifting `bicyclicGenuineAction.toPartialAction` to
`PrefixExpansion Semigroup.BicyclicMonoid` yields a non-trivial genuine action distinct from
`GenuineAction.trivial`. -/
theorem bicyclic_toPrefixGenuineAction_ne_trivial :
    bicyclicGenuineAction.toPartialAction.toPrefixGenuineAction ≠
      GenuineAction.trivial (PrefixExpansion Semigroup.BicyclicMonoid) ℕ := by
  intro h
  have h' : bicyclicGenuineAction.toPartialAction =
      (GenuineAction.trivial (PrefixExpansion Semigroup.BicyclicMonoid) ℕ).ofPrefixPartialAction :=
    by rw [← h, GenuineAction.ofPrefixPartialAction_toPrefixGenuineAction]
  have hdom := congrArg
    (fun ϑ : PartialAction Semigroup.BicyclicMonoid ℕ ↦ ϑ.dom Semigroup.BicyclicMonoid.p) h'
  let triv := GenuineAction.trivial (PrefixExpansion Semigroup.BicyclicMonoid) ℕ
  have h0 : (0 : ℕ) ∈ triv.ofPrefixPartialAction.dom Semigroup.BicyclicMonoid.p := by
    rw [GenuineAction.dom_ofPrefixPartialAction]
    exact GenuineAction.dom_trivial (X := ℕ)
      (PrefixExpansion.of Semigroup.BicyclicMonoid.p) ▸ Set.mem_univ 0
  rw [← hdom, dom_bicyclicGenuineAction, Set.mem_ofPred_eq, Semigroup.BicyclicMonoid.p_right] at h0
  exact Nat.not_succ_le_zero 0 h0

/-- `GenuineAction (PrefixExpansion Semigroup.BicyclicMonoid) ℕ` is nontrivial. -/
instance instNontrivialGenuineActionPrefixBicyclicNat :
    Nontrivial (GenuineAction (PrefixExpansion Semigroup.BicyclicMonoid) ℕ) :=
  ⟨⟨bicyclicGenuineAction.toPartialAction.toPrefixGenuineAction,
    GenuineAction.trivial _ _, bicyclic_toPrefixGenuineAction_ne_trivial⟩⟩

end NontrivialWitness

end InverseSemigroup
