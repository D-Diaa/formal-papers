module

public import Mathlib.Order.Filter.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import PaperLib.ModelTheory.Stability.Pregeometry
public import PaperLib.ModelTheory.Geometric.HrushovskiGroupConfigCore1

import Mathlib.Tactic

public section

namespace PaperLib.ModelTheory.Geometric.HrushovskiGroupConfig

open Filter Set

/-!
# Weil Birational Group Chunk Theorem and Hrushovski Group Configuration Theorem

Building on `PaperLib.ModelTheory.Geometric.HrushovskiGroupConfigCore1` (which develops finite
pregeometry dimension `HasPregeomDim`, algebraic independence `IsAlgIndepOver`, abstract group
configurations `GroupConfig` and `GroupConfig.IsMinimal`, generic partial bijections
`GenericEquiv`, the germ group `GermEquiv`, and generic filters `irredGenericFilter` and
`coClosedFilter`), this module develops:

1. **Weil Birational Group Chunk Theorem**:
   `WeilGroupChunk X ℱ`, its recovered subgroup `WeilGroupChunk.weilGroup ≤ GermEquiv ℱ`,
   universal property `WeilGroupChunk.existsUnique_liftHom`, uniqueness up to unique isomorphism
   `WeilGroupChunk.existsUnique_mulEquiv`, and `weil_birational_group_chunk`.
2. **Independence and Dimension in Abstract Group Configurations**:
   Dimension and algebraic independence theorems proved directly on `GroupConfig` from
   `HrushovskiGroupConfigCore1`: `GroupConfig.dim_ac`, `GroupConfig.dim_bc`, pairwise algebraic
   independence of the configuration lines, and independence of `x` from `(a, b)` over `B`.
3. **Hrushovski's Group Configuration Theorem and Pregeometry Realization**:
   Derivation of generic associativity from quadrangle compatibility and faithful germ action
   (`comp_assoc_eventually_of_germAction`, `hrushovski_group_configuration`), and pregeometry
   realizations (`hrushovski_group_config_interalgebraic`,
   `hrushovski_group_configuration_of_pregeometry`) deriving interalgebraicity, pairwise
   independence, minimal `GroupConfig cl B 1 1`, and the recovered acting group from pregeometry
   and Steinitz-exchange hypotheses.
-/

/-! ### Section 1: Weil Birational Group Chunk Theorem -/

section WeilGroupChunk

variable {X : Type*} {ℱ : Filter X}

/-- A Weil birational/generic group chunk on `(X, ℱ)`: a generically defined composition law
`mul` with generic left/right divisions `ldiv`, `rdiv` satisfying generic invertibility and
generic associativity on a generic domain `genericDomain ∈ ℱ`. -/
structure WeilGroupChunk (X : Type*) (ℱ : Filter X) where
  /-- Generic multiplication operation on `X`. -/
  mul : X → X → X
  /-- Generic left division operation on `X`. -/
  ldiv : X → X → X
  /-- Generic right division operation on `X`. -/
  rdiv : X → X → X
  /-- Generic domain of elements where left multiplication is a generic bijection. -/
  genericDomain : Set X
  genericDomain_mem : genericDomain ∈ ℱ
  tendsto_mul_left : ∀ a ∈ genericDomain, Tendsto (mul a) ℱ ℱ
  tendsto_ldiv_left : ∀ a ∈ genericDomain, Tendsto (ldiv a) ℱ ℱ
  ldiv_mul_cancel : ∀ a ∈ genericDomain, ∀ᶠ y in ℱ, ldiv a (mul a y) = y
  mul_ldiv_cancel : ∀ a ∈ genericDomain, ∀ᶠ y in ℱ, mul a (ldiv a y) = y
  rdiv_mul_cancel : ∀ a ∈ genericDomain, ∀ᶠ y in ℱ, rdiv (mul a y) y = a
  mul_assoc_left :
    ∀ a ∈ genericDomain, ∀ᶠ b in ℱ, ∀ᶠ y in ℱ, mul (mul a b) y = mul a (mul b y)

namespace WeilGroupChunk

/-- Construct a `WeilGroupChunk` from the weaker almost-everywhere axioms by shrinking the
generic domain to the locus where all left-translation axioms hold. -/
@[expose] def ofEventually (mul ldiv rdiv : X → X → X)
    (htend_mul : ∀ᶠ a in ℱ, Tendsto (mul a) ℱ ℱ)
    (htend_ldiv : ∀ᶠ a in ℱ, Tendsto (ldiv a) ℱ ℱ)
    (hldiv : ∀ᶠ a in ℱ, ∀ᶠ y in ℱ, ldiv a (mul a y) = y)
    (hmul_ldiv : ∀ᶠ a in ℱ, ∀ᶠ y in ℱ, mul a (ldiv a y) = y)
    (hrdiv : ∀ᶠ a in ℱ, ∀ᶠ y in ℱ, rdiv (mul a y) y = a)
    (hassoc : ∀ᶠ a in ℱ, ∀ᶠ b in ℱ, ∀ᶠ y in ℱ, mul (mul a b) y = mul a (mul b y)) :
    WeilGroupChunk X ℱ where
  mul := mul
  ldiv := ldiv
  rdiv := rdiv
  genericDomain :=
    {a | Tendsto (mul a) ℱ ℱ ∧ Tendsto (ldiv a) ℱ ℱ ∧
      (∀ᶠ y in ℱ, ldiv a (mul a y) = y) ∧
      (∀ᶠ y in ℱ, mul a (ldiv a y) = y) ∧
      (∀ᶠ y in ℱ, rdiv (mul a y) y = a) ∧
      (∀ᶠ b in ℱ, ∀ᶠ y in ℱ, mul (mul a b) y = mul a (mul b y))}
  genericDomain_mem :=
    htend_mul.and (htend_ldiv.and (hldiv.and (hmul_ldiv.and (hrdiv.and hassoc))))
  tendsto_mul_left := fun _ ha => ha.1
  tendsto_ldiv_left := fun _ ha => ha.2.1
  ldiv_mul_cancel := fun _ ha => ha.2.2.1
  mul_ldiv_cancel := fun _ ha => ha.2.2.2.1
  rdiv_mul_cancel := fun _ ha => ha.2.2.2.2.1
  mul_assoc_left := fun _ ha => ha.2.2.2.2.2

/-- Left multiplication by `a ∈ C.genericDomain` lands in `C.genericDomain` generically. -/
private lemma mul_mem_left (C : WeilGroupChunk X ℱ) {a : X} (ha : a ∈ C.genericDomain) :
    ∀ᶠ b in ℱ, C.mul a b ∈ C.genericDomain :=
  C.tendsto_mul_left a ha C.genericDomain_mem

/-- The generic left translation `y ↦ C.mul a y` as a `GenericEquiv ℱ`. -/
@[expose] def leftTranslation (C : WeilGroupChunk X ℱ) (a : X) (ha : a ∈ C.genericDomain) :
    GenericEquiv ℱ where
  toFun := C.mul a
  invFun := C.ldiv a
  tendsto_toFun := C.tendsto_mul_left a ha
  tendsto_invFun := C.tendsto_ldiv_left a ha
  left_inv := C.ldiv_mul_cancel a ha
  right_inv := C.mul_ldiv_cancel a ha

@[simp] theorem leftTranslation_toFun (C : WeilGroupChunk X ℱ) (a : X) (ha : a ∈ C.genericDomain) :
    (C.leftTranslation a ha).toFun = C.mul a := rfl

@[simp] theorem leftTranslation_invFun (C : WeilGroupChunk X ℱ) (a : X) (ha : a ∈ C.genericDomain) :
    (C.leftTranslation a ha).invFun = C.ldiv a := rfl

/-- The germ embedding `a ↦ [L_a]` from `C.genericDomain` into `GermEquiv ℱ`. -/
@[expose] def embed (C : WeilGroupChunk X ℱ) (a : X) (ha : a ∈ C.genericDomain) : GermEquiv ℱ :=
  GermEquiv.mk (C.leftTranslation a ha)

/-- The germ embedding is injective on `C.genericDomain` whenever `ℱ` is proper (`NeBot`). -/
theorem embed_injective [ℱ.NeBot] (C : WeilGroupChunk X ℱ)
    (a : X) (b : X) (ha : a ∈ C.genericDomain) (hb : b ∈ C.genericDomain)
    (h : C.embed a ha = C.embed b hb) : a = b := by
  have heq : ∀ᶠ y in ℱ, C.mul a y = C.mul b y := GermEquiv.mk_eq_iff.mp h
  obtain ⟨y, hy, ha', hb'⟩
      := (heq.and ((C.rdiv_mul_cancel a ha).and (C.rdiv_mul_cancel b hb))).exists
  rw [← ha', hy, hb']

/-- Generic multiplicativity of the germ embedding. -/
theorem embed_mul_eventually (C : WeilGroupChunk X ℱ) {a : X} (ha : a ∈ C.genericDomain) :
    ∀ᶠ b in ℱ, ∃ (hb : b ∈ C.genericDomain) (hab : C.mul a b ∈ C.genericDomain),
      C.embed (C.mul a b) hab = C.embed a ha * C.embed b hb := by
  filter_upwards [C.genericDomain_mem, C.mul_mem_left ha, C.mul_assoc_left a ha] with
    b hb hab hassoc
  exact ⟨hb, hab, GermEquiv.mk_eq_iff.mpr hassoc⟩

/-- The Weil group recovered from a group chunk: the subgroup of `GermEquiv ℱ` generated by
the germs of generic left translations. -/
@[expose] def weilGroup (C : WeilGroupChunk X ℱ) : Subgroup (GermEquiv ℱ) :=
  Subgroup.closure {g | ∃ (a : X) (ha : a ∈ C.genericDomain), C.embed a ha = g}

/-- The generic embedding of `C.genericDomain` into `C.weilGroup`. -/
@[expose] def weilEmbed (C : WeilGroupChunk X ℱ) (a : C.genericDomain) : C.weilGroup :=
  ⟨C.embed a.1 a.2, Subgroup.subset_closure ⟨a.1, a.2, rfl⟩⟩

@[simp] theorem coe_weilEmbed (C : WeilGroupChunk X ℱ) (a : C.genericDomain) :
    (C.weilEmbed a : GermEquiv ℱ) = C.embed a.1 a.2 := rfl

theorem weilEmbed_injective [ℱ.NeBot] (C : WeilGroupChunk X ℱ) :
    Function.Injective C.weilEmbed := by
  intro ⟨a, ha⟩ ⟨b, hb⟩ h
  exact Subtype.ext (C.embed_injective a b ha hb (congrArg Subtype.val h))

theorem weilEmbed_mul_eventually (C : WeilGroupChunk X ℱ) (a : C.genericDomain) :
    ∀ᶠ b in ℱ, ∃ (hb : b ∈ C.genericDomain) (hab : C.mul a.1 b ∈ C.genericDomain),
      C.weilEmbed ⟨C.mul a.1 b, hab⟩ = C.weilEmbed a * C.weilEmbed ⟨b, hb⟩
          := (C.embed_mul_eventually a.2).mono fun _ ⟨hb, hab, h⟩ => ⟨hb, hab, Subtype.ext h⟩

/-- Every element `C.weilEmbed a` can be written as a quotient `C.weilEmbed c * (C.weilEmbed b)⁻¹`
with `b, c` in any prescribed generic set `S ∈ ℱ`. -/
lemma exists_weilEmbed_mul_inv_mem [ℱ.NeBot] (C : WeilGroupChunk X ℱ)
    (a : C.genericDomain) {S : Set X} (hS : S ∈ ℱ) :
    ∃ (b c : C.genericDomain), b.1 ∈ S ∧ c.1 ∈ S ∧
      C.weilEmbed a = C.weilEmbed c * (C.weilEmbed b)⁻¹ := by
  have h1 : ∀ᶠ b in ℱ, b ∈ S := hS
  have h2 : ∀ᶠ b in ℱ, C.mul a.1 b ∈ S := C.tendsto_mul_left a.1 a.2 hS
  have h3 := C.weilEmbed_mul_eventually a
  obtain ⟨b, hbS, habS, hb, hab, hmul⟩ := (h1.and (h2.and h3)).exists
  exact ⟨⟨b, hb⟩, ⟨C.mul a.1 b, hab⟩, hbS, habS, by rw [hmul, mul_inv_cancel_right]⟩

/-- Every generic subset `S ∈ ℱ` generates the entire recovered Weil group `C.weilGroup`. -/
theorem closure_generic_eq_top [ℱ.NeBot] (C : WeilGroupChunk X ℱ)
    {S : Set X} (hS : S ∈ ℱ) :
    Subgroup.closure {g : C.weilGroup | ∃ a : C.genericDomain, a.1 ∈ S ∧ C.weilEmbed a = g} =
      ⊤ := by
  rw [eq_top_iff]
  rintro ⟨g, hg⟩ _
  refine Subgroup.closure_induction (p := fun g hg =>
    (⟨g, hg⟩ : C.weilGroup) ∈ Subgroup.closure
      {g : C.weilGroup | ∃ a : C.genericDomain, a.1 ∈ S ∧ C.weilEmbed a = g}) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, c, hb, hc, hEq⟩ := C.exists_weilEmbed_mul_inv_mem ⟨a, ha⟩ hS
    change C.weilEmbed ⟨a, ha⟩ ∈ _
    rw [hEq]
    exact mul_mem (Subgroup.subset_closure ⟨c, hc, rfl⟩)
      (inv_mem (Subgroup.subset_closure ⟨b, hb, rfl⟩))
  · exact one_mem _
  · intro x y hx hy ihx ihy
    exact mul_mem ihx ihy
  · intro x hx ihx
    exact inv_mem ihx

/-- Uniqueness of homomorphisms out of `C.weilGroup`: two homomorphisms agreeing on a generic
subset of `C.genericDomain` are equal. -/
theorem hom_ext_generic [ℱ.NeBot] {H : Type*} [Group H] (C : WeilGroupChunk X ℱ)
    (f1 : C.weilGroup →* H) (f2 : C.weilGroup →* H)
    (h : ∀ᶠ a in ℱ, ∀ ha : a ∈ C.genericDomain,
      f1 (C.weilEmbed ⟨a, ha⟩) = f2 (C.weilEmbed ⟨a, ha⟩)) :
    f1 = f2 := by
  have htop := C.closure_generic_eq_top h
  ext g
  have hg : g ∈ Subgroup.closure {g : C.weilGroup | ∃ a : C.genericDomain,
      a.1 ∈ {a | ∀ ha : a ∈ C.genericDomain, f1 (C.weilEmbed ⟨a, ha⟩) = f2 (C.weilEmbed ⟨a, ha⟩)} ∧
      C.weilEmbed a = g} := by
    rw [htop]
    trivial
  refine Subgroup.closure_induction (p := fun g _ => f1 g = f2 g) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨a, haS, rfl⟩
    exact haS a.2
  · simp only [map_one]
  · intro x y _ _ hx hy
    simp only [map_mul, hx, hy]
  · intro x _ hx
    simp only [map_inv, hx]

/-- Predicate characterizing when `h : H` tracks the generic action of `g : GermEquiv ℱ`
along a generic homomorphism `j : C.genericDomain → H`. -/
private def TracksGerm {H : Type*} [Group H] (C : WeilGroupChunk X ℱ)
    (j : C.genericDomain → H) (g : GermEquiv ℱ) (h : H) : Prop :=
  ∃ e : GenericEquiv ℱ, GermEquiv.mk e = g ∧
    ∀ᶠ y in ℱ, ∃ (hy : y ∈ C.genericDomain) (hey : e.toFun y ∈ C.genericDomain),
      j ⟨e.toFun y, hey⟩ = h * j ⟨y, hy⟩

private lemma tracksGerm_unique [ℱ.NeBot] {H : Type*} [Group H] (C : WeilGroupChunk X ℱ)
    (j : C.genericDomain → H) {g : GermEquiv ℱ} (h1 : H) (h2 : H)
    (ht1 : C.TracksGerm j g h1) (ht2 : C.TracksGerm j g h2) : h1 = h2 := by
  rcases ht1 with ⟨e1, he1, h_ev1⟩
  rcases ht2 with ⟨e2, he2, h_ev2⟩
  have h_eq : ∀ᶠ y in ℱ, e1.toFun y = e2.toFun y :=
    GermEquiv.mk_eq_iff.mp (he1.trans he2.symm)
  obtain ⟨y, hy_eq, ⟨hy1, hey1, hj1⟩, ⟨hy2, hey2, hj2⟩⟩ := (h_eq.and (h_ev1.and h_ev2)).exists
  have hsub : (⟨e1.toFun y, hey1⟩ : C.genericDomain) = ⟨e2.toFun y, hey2⟩ :=
    Subtype.ext hy_eq
  have hmul : h1 * j ⟨y, hy1⟩ = h2 * j ⟨y, hy1⟩ := by
    rw [← hj1, hsub, hj2]
  exact mul_right_cancel hmul

private lemma tracksGerm_one {H : Type*} [Group H] (C : WeilGroupChunk X ℱ)
    (j : C.genericDomain → H) : C.TracksGerm j 1 1 := by
  refine ⟨⟨id, id, tendsto_id, tendsto_id, Eventually.of_forall fun _ => rfl,
    Eventually.of_forall fun _ => rfl⟩, rfl, ?_⟩
  exact Eventually.mono C.genericDomain_mem fun y hy => ⟨hy, hy, (one_mul _).symm⟩

private lemma tracksGerm_mul {H : Type*} [Group H] (C : WeilGroupChunk X ℱ)
    (j : C.genericDomain → H) {g1 g2 : GermEquiv ℱ} {h1 h2 : H}
    (ht1 : C.TracksGerm j g1 h1) (ht2 : C.TracksGerm j g2 h2) :
    C.TracksGerm j (g1 * g2) (h1 * h2) := by
  rcases ht1 with ⟨e1, rfl, h1ev⟩
  rcases ht2 with ⟨e2, rfl, h2ev⟩
  refine ⟨e1.comp e2, rfl, ?_⟩
  filter_upwards [h2ev, e2.tendsto_toFun.eventually h1ev] with y ⟨hy, he2y, hj2⟩ ⟨_, he12y, hj1⟩
  refine ⟨hy, he12y, ?_⟩
  change j ⟨e1.toFun (e2.toFun y), he12y⟩ = h1 * h2 * j ⟨y, hy⟩
  rw [hj1, hj2, mul_assoc]

private lemma tracksGerm_inv {H : Type*} [Group H] (C : WeilGroupChunk X ℱ)
    (j : C.genericDomain → H) {g : GermEquiv ℱ} {h : H}
    (hg : C.TracksGerm j g h) :
    C.TracksGerm j g⁻¹ h⁻¹ := by
  rcases hg with ⟨e, rfl, htrack⟩
  refine ⟨e.symm, rfl, ?_⟩
  filter_upwards [e.tendsto_invFun htrack, e.right_inv] with y ⟨hy', hey, heq⟩ hinv
  have hy : y ∈ C.genericDomain := hinv ▸ hey
  refine ⟨hy, hy', ?_⟩
  have hsub : (⟨e.toFun (e.invFun y), hey⟩ : C.genericDomain) = ⟨y, hy⟩ := Subtype.ext hinv
  rw [hsub] at heq
  exact eq_inv_mul_of_mul_eq heq.symm

private lemma tracksGerm_embed (C : WeilGroupChunk X ℱ) {H : Type*} [Group H]
    (j : C.genericDomain → H)
    (hj : ∀ a : C.genericDomain, ∀ᶠ b in ℱ,
      ∀ (hb : b ∈ C.genericDomain) (hab : C.mul a.1 b ∈ C.genericDomain),
        j ⟨C.mul a.1 b, hab⟩ = j a * j ⟨b, hb⟩)
    (a : C.genericDomain) :
    C.TracksGerm j (C.embed a.1 a.2) (j a) := by
  refine ⟨C.leftTranslation a.1 a.2, rfl, ?_⟩
  filter_upwards [C.genericDomain_mem, C.mul_mem_left a.2, hj a] with y hy hay h
  exact ⟨hy, hay, h hy hay⟩

/-- Universal property of `C.weilGroup`: any generically multiplicative map
`j : C.genericDomain → H` into a group `H` lifts uniquely to a group homomorphism
`C.weilGroup →* H`. -/
theorem existsUnique_liftHom [ℱ.NeBot] {H : Type*} [Group H] (C : WeilGroupChunk X ℱ)
    (j : C.genericDomain → H)
    (hj : ∀ a : C.genericDomain, ∀ᶠ b in ℱ,
      ∀ (hb : b ∈ C.genericDomain) (hab : C.mul a.1 b ∈ C.genericDomain),
        j ⟨C.mul a.1 b, hab⟩ = j a * j ⟨b, hb⟩) :
    ∃! φ : C.weilGroup →* H, ∀ a : C.genericDomain, φ (C.weilEmbed a) = j a := by
  have hex : ∀ g : C.weilGroup, ∃ h : H, C.TracksGerm j g.1 h := by
    intro g
    refine Subgroup.closure_induction
      (p := fun x _ => ∃ h : H, C.TracksGerm j x h)
      (mem := ?_) (one := ?_) (mul := ?_) (inv := ?_) g.2
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨j ⟨a, ha⟩, C.tracksGerm_embed j hj ⟨a, ha⟩⟩
    · exact ⟨1, C.tracksGerm_one j⟩
    · rintro _ _ _ _ ⟨h1, ht1⟩ ⟨h2, ht2⟩
      exact ⟨h1 * h2, C.tracksGerm_mul j ht1 ht2⟩
    · rintro _ _ ⟨h, ht⟩
      exact ⟨h⁻¹, C.tracksGerm_inv j ht⟩
  let φ : C.weilGroup →* H :=
    { toFun := fun g => Classical.choose (hex g)
      map_one' :=
        C.tracksGerm_unique j _ 1 (Classical.choose_spec (hex 1)) (C.tracksGerm_one j)
      map_mul' := fun g1 g2 =>
        C.tracksGerm_unique j _ _
          (Classical.choose_spec (hex (g1 * g2)))
          (C.tracksGerm_mul j (Classical.choose_spec (hex g1)) (Classical.choose_spec (hex g2))) }
  have hφ : ∀ a : C.genericDomain, φ (C.weilEmbed a) = j a := fun a =>
    C.tracksGerm_unique j _ (j a)
      (Classical.choose_spec (hex (C.weilEmbed a)))
      (C.tracksGerm_embed j hj a)
  refine ⟨φ, hφ, fun ψ hψ => ?_⟩
  exact C.hom_ext_generic ψ φ
    (Filter.Eventually.of_forall fun a ha => (hψ ⟨a, ha⟩).trans (hφ ⟨a, ha⟩).symm)

/-- If `j : C.genericDomain → H` is generically multiplicative, injective, and generates `H`,
then `C.weilGroup` is canonically isomorphic to `H`. -/
theorem existsUnique_mulEquiv [ℱ.NeBot] {H : Type*} [Group H] (C : WeilGroupChunk X ℱ)
    (j : C.genericDomain → H)
    (hj : ∀ a : C.genericDomain, ∀ᶠ b in ℱ,
      ∀ (hb : b ∈ C.genericDomain) (hab : C.mul a.1 b ∈ C.genericDomain),
        j ⟨C.mul a.1 b, hab⟩ = j a * j ⟨b, hb⟩)
    (hinj : Function.Injective j)
    (hgen : Subgroup.closure (Set.range j) = ⊤) :
    ∃! φ : C.weilGroup ≃* H, ∀ a : C.genericDomain, φ (C.weilEmbed a) = j a := by
  obtain ⟨φ, hφ, hφ_uniq⟩ := C.existsUnique_liftHom j hj
  have hsurj : Function.Surjective φ := by
    have hrange : φ.range = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro _ ⟨a, rfl⟩
      exact ⟨C.weilEmbed a, hφ a⟩
    intro h
    have : h ∈ φ.range := by
      rw [hrange]
      trivial
    exact this
  have htracks : ∀ g : C.weilGroup, C.TracksGerm j g.1 (φ g) := by
    intro ⟨g, hg⟩
    refine Subgroup.closure_induction
      (p := fun x hx => C.TracksGerm j x (φ ⟨x, hx⟩)) ?_ ?_ ?_ ?_ hg
    · rintro x ⟨a, ha, rfl⟩
      have hval : φ ⟨C.embed a ha, Subgroup.subset_closure ⟨a, ha, rfl⟩⟩ = j ⟨a, ha⟩ :=
        hφ ⟨a, ha⟩
      rw [hval]
      exact C.tracksGerm_embed j hj ⟨a, ha⟩
    · simp only [show (⟨1, Subgroup.one_mem _⟩ : C.weilGroup) = 1 from rfl, map_one]
      exact C.tracksGerm_one j
    · intro x y hx hy ihx ihy
      have hmul : φ ⟨x * y, Subgroup.mul_mem _ hx hy⟩ = φ ⟨x, hx⟩ * φ ⟨y, hy⟩ :=
        map_mul φ ⟨x, hx⟩ ⟨y, hy⟩
      rw [hmul]
      exact C.tracksGerm_mul j ihx ihy
    · intro x hx ihx
      have hinv : φ ⟨x⁻¹, Subgroup.inv_mem _ hx⟩ = (φ ⟨x, hx⟩)⁻¹ :=
        map_inv φ ⟨x, hx⟩
      rw [hinv]
      exact C.tracksGerm_inv j ihx
  have hinj_φ : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have ht := htracks g
    rw [hg] at ht
    rcases ht with ⟨e, he, hev⟩
    apply Subtype.ext
    rw [← he]
    refine Quotient.sound ?_
    filter_upwards [hev] with y ⟨hy, hey, hy_eq⟩
    rw [one_mul] at hy_eq
    exact congrArg Subtype.val (hinj hy_eq)
  refine ⟨MulEquiv.ofBijective φ ⟨hinj_φ, hsurj⟩, hφ, ?_⟩
  intro ψ hψ
  apply MulEquiv.ext
  intro g
  exact congrArg (fun f : C.weilGroup →* H => f g) (hφ_uniq ψ.toMonoidHom hψ)

end WeilGroupChunk

/-- **Weil's Birational Group Chunk Theorem**:
Every birational/generic group chunk `C` on `(X, ℱ)` with proper generic filter `ℱ` recovers
a group `G` (`C.weilGroup`) and an injective generic embedding `ι : C.genericDomain → G`
that is generically multiplicative, whose generic subsets generate `G`, and which is unique
up to unique group isomorphism. -/
theorem weil_birational_group_chunk [ℱ.NeBot] (C : WeilGroupChunk X ℱ) :
    Function.Injective C.weilEmbed ∧
    (∀ a : C.genericDomain, ∀ᶠ b in ℱ,
      ∃ (hb : b ∈ C.genericDomain) (hab : C.mul a.1 b ∈ C.genericDomain),
        C.weilEmbed ⟨C.mul a.1 b, hab⟩ = C.weilEmbed a * C.weilEmbed ⟨b, hb⟩) ∧
    (∀ S ∈ ℱ, Subgroup.closure
      {g : C.weilGroup | ∃ a : C.genericDomain, a.1 ∈ S ∧ C.weilEmbed a = g} = ⊤) ∧
    (∀ (H : Type _) [Group H] (j : C.genericDomain → H),
      (∀ a : C.genericDomain, ∀ᶠ b in ℱ,
        ∀ (hb : b ∈ C.genericDomain) (hab : C.mul a.1 b ∈ C.genericDomain),
          j ⟨C.mul a.1 b, hab⟩ = j a * j ⟨b, hb⟩) →
      Function.Injective j →
      Subgroup.closure (Set.range j) = ⊤ →
      ∃! φ : C.weilGroup ≃* H, ∀ a : C.genericDomain, φ (C.weilEmbed a) = j a) :=
  ⟨C.weilEmbed_injective, C.weilEmbed_mul_eventually, fun _ hS => C.closure_generic_eq_top hS,
  fun _ _ j hj hinj hgen => C.existsUnique_mulEquiv j hj hinj hgen⟩

end WeilGroupChunk

/-! ### Section 2: Independence and Dimension in Abstract Group Configurations -/

section GroupConfigIndependence

variable {α : Type*}

private lemma hasPregeomDim_over_of_subset_finite {cl : ClosureOperator (Set α)}
    (hc : cl.IsPregeometry) {B B' X : Set α} {m : ℕ}
    (hBB' : B ⊆ B') (hX : HasPregeomDim cl B X m) :
    ∃ k : ℕ, HasPregeomDim cl B' X k := by
  classical
  rcases hX with ⟨I₀, ⟨_, _, hI₀_span⟩, rfl⟩
  obtain ⟨J, hJ_sub, hJ_ind, hJ_span⟩ := hc.exists_isBasisOver B' X
  have hJ_fin : J.Finite := by
    by_contra hJ_inf
    obtain ⟨F, hFJ, hF_card⟩ := Set.Infinite.exists_subset_card_eq hJ_inf (I₀.card + 1)
    have hF_ind : cl.IsIndependentOver B' (F : Set α) := hJ_ind.mono hFJ
    have hF_sub : (F : Set α) ⊆ cl (B' ∪ (I₀ : Set α)) :=
      hFJ.trans (hJ_sub.trans (hI₀_span.trans
        (cl.monotone (Set.union_subset_union_left _ hBB'))))
    have hle := hc.hasSteinitzExchange.card_le_card_of_isIndependentOver_of_subset_closure
      hF_ind hF_sub
    omega
  refine ⟨hJ_fin.toFinset.card, hJ_fin.toFinset, ?_, rfl⟩
  simpa only [Set.Finite.coe_toFinset] using cl.isBasisOver_iff.mpr ⟨hJ_sub, hJ_ind, hJ_span⟩

/-- If `dim(X / B) = m`, `dim(Y / B) = n`, and `dim(X ∪ Y / B) = m + n`, then `dim(X / B ∪ Y) = m`.
-/
theorem hasPregeomDim_over_eq_of_add {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B X Y : Set α} {m n : ℕ}
    (hX : HasPregeomDim cl B X m) (hY : HasPregeomDim cl B Y n)
    (hXY : HasPregeomDim cl B (X ∪ Y) (m + n)) :
    HasPregeomDim cl (B ∪ Y) X m := by
  obtain ⟨k, hk⟩ := hasPregeomDim_over_of_subset_finite hc Set.subset_union_left hX
  have hadd : HasPregeomDim cl B (Y ∪ X) (n + k) := hY.add hc Y X hk
  rw [Set.union_comm Y X] at hadd
  have huniq : n + k = m + n :=
    HasPregeomDim.unique hc.hasSteinitzExchange (n + k) (m + n) hadd hXY
  have hk_eq : k = m := by omega
  rwa [← hk_eq]

/-- Dimension additivity `dim(X ∪ Y / B) = dim(X / B) + dim(Y / B)` implies algebraic
independence `IsAlgIndepOver cl X Y B`. -/
theorem isAlgIndepOver_of_dim_add {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B X Y : Set α} {m n : ℕ}
    (hX : HasPregeomDim cl B X m) (hY : HasPregeomDim cl B Y n)
    (hXY : HasPregeomDim cl B (X ∪ Y) (m + n)) :
    IsAlgIndepOver cl X Y B :=
  IsAlgIndepOver.of_dim_eq hc X Y hX (hasPregeomDim_over_eq_of_add hc hX hY hXY)

namespace GroupConfig

private lemma closure_pair_eq_of_inter {cl : ClosureOperator (Set α)} {B U V W : Set α}
    (hW_uv : W ⊆ cl (B ∪ U ∪ V)) (hV_uw : V ⊆ cl (B ∪ U ∪ W)) :
    cl (B ∪ (U ∪ W)) = cl (B ∪ (U ∪ V)) := by
  apply le_antisymm
  · have hsub : B ∪ (U ∪ W) ⊆ cl (B ∪ (U ∪ V)) := by
      refine Set.union_subset (Set.subset_union_left.trans (cl.le_closure _))
        (Set.union_subset ?_ ?_)
      · exact (Set.subset_union_left.trans Set.subset_union_right).trans (cl.le_closure _)
      · simpa only [Set.union_assoc] using hW_uv
    calc cl (B ∪ (U ∪ W)) ⊆ cl (cl (B ∪ (U ∪ V))) := cl.monotone hsub
      _ = cl (B ∪ (U ∪ V)) := cl.idempotent _
  · have hsub : B ∪ (U ∪ V) ⊆ cl (B ∪ (U ∪ W)) := by
      refine Set.union_subset (Set.subset_union_left.trans (cl.le_closure _))
        (Set.union_subset ?_ ?_)
      · exact (Set.subset_union_left.trans Set.subset_union_right).trans (cl.le_closure _)
      · simpa only [Set.union_assoc] using hV_uw
    calc cl (B ∪ (U ∪ V)) ⊆ cl (cl (B ∪ (U ∪ W))) := cl.monotone hsub
      _ = cl (B ∪ (U ∪ W)) := cl.idempotent _

/-- In any group configuration, `(b, c)` and `(a, b)` have the same closure over `B`. -/
lemma closure_bc_eq_ab {cl : ClosureOperator (Set α)} {B : Set α} {n m : ℕ}
    (G : GroupConfig cl B n m) :
    cl (B ∪ (G.b ∪ G.c)) = cl (B ∪ (G.a ∪ G.b)) := by
  have h1 := closure_pair_eq_of_inter
    (by simpa only [Set.union_assoc, Set.union_comm G.a G.b] using G.c_in_ab)
    G.a_in_bc
  simpa only [Set.union_comm G.a G.b] using h1

/-- The collinear pair `(a, c)` in a group configuration has dimension `2n`. -/
theorem dim_ac {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n m : ℕ} (G : GroupConfig cl B n m) :
    HasPregeomDim cl B (G.a ∪ G.c) (n + n) :=
  G.dim_ab.of_closure_eq hc (G.a ∪ G.c) G.closure_ac_eq_ab.symm

/-- The collinear pair `(b, c)` in a group configuration has dimension `2n`. -/
theorem dim_bc {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n m : ℕ} (G : GroupConfig cl B n m) :
    HasPregeomDim cl B (G.b ∪ G.c) (n + n) :=
  G.dim_ab.of_closure_eq hc (G.b ∪ G.c) G.closure_bc_eq_ab.symm

theorem isAlgIndepOver_a_b {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n m : ℕ} (G : GroupConfig cl B n m) :
    IsAlgIndepOver cl G.a G.b B :=
  isAlgIndepOver_of_dim_add hc G.dim_a G.dim_b G.dim_ab

theorem isAlgIndepOver_a_c {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n m : ℕ} (G : GroupConfig cl B n m) :
    IsAlgIndepOver cl G.a G.c B :=
  isAlgIndepOver_of_dim_add hc G.dim_a G.dim_c (G.dim_ac hc)

theorem isAlgIndepOver_b_c {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n m : ℕ} (G : GroupConfig cl B n m) :
    IsAlgIndepOver cl G.b G.c B :=
  isAlgIndepOver_of_dim_add hc G.dim_b G.dim_c (G.dim_bc hc)

theorem isAlgIndepOver_x_y {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n m : ℕ} (G : GroupConfig cl B n m) :
    IsAlgIndepOver cl G.x G.y B :=
  isAlgIndepOver_of_dim_add hc G.dim_x G.dim_y G.dim_xy

theorem isAlgIndepOver_y_z {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n m : ℕ} (G : GroupConfig cl B n m) :
    IsAlgIndepOver cl G.y G.z B :=
  isAlgIndepOver_of_dim_add hc G.dim_y G.dim_z G.dim_yz

theorem isAlgIndepOver_x_z {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n m : ℕ} (G : GroupConfig cl B n m) :
    IsAlgIndepOver cl G.x G.z B :=
  isAlgIndepOver_of_dim_add hc G.dim_x G.dim_z G.dim_xz

/-- In any group configuration, the point `x` is algebraically independent from `(a, b)` over `B`.
-/
theorem isAlgIndepOver_x_ab {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n m : ℕ} (G : GroupConfig cl B n m) :
    IsAlgIndepOver cl G.x (G.a ∪ G.b) B := by
  have hdim : HasPregeomDim cl B (G.x ∪ (G.a ∪ G.b)) (m + (n + n)) := by
    rw [Set.union_comm G.x (G.a ∪ G.b), Nat.add_comm m (n + n)]
    exact G.dim_abx
  exact isAlgIndepOver_of_dim_add hc G.dim_x G.dim_ab hdim

theorem isAlgIndepOver_x_a {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n m : ℕ} (G : GroupConfig cl B n m) :
    IsAlgIndepOver cl G.x G.a B :=
  isAlgIndepOver_mono_right G.a (G.isAlgIndepOver_x_ab hc) Set.subset_union_left

theorem isAlgIndepOver_x_b {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n m : ℕ} (G : GroupConfig cl B n m) :
    IsAlgIndepOver cl G.x G.b B :=
  isAlgIndepOver_mono_right G.b (G.isAlgIndepOver_x_ab hc) Set.subset_union_right

theorem isAlgIndepOver_a_x {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n m : ℕ} (G : GroupConfig cl B n m) :
    IsAlgIndepOver cl G.a G.x B := by
  obtain ⟨k, hk⟩ := hasPregeomDim_over_of_subset_finite hc Set.subset_union_left G.dim_a
  exact (G.isAlgIndepOver_x_a hc).symm_of_finiteDim hc G.x G.a G.dim_x G.dim_a hk

theorem IsMinimal.swapXY {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry)
    {B : Set α} {n : ℕ} {G : GroupConfig cl B n n} (hmin : G.IsMinimal) :
    (G.swapXY hc).IsMinimal := by
  refine ⟨?_, hmin.2.2, hmin.2.1⟩
  change G.a ⊆ cl (B ∪ G.y ∪ G.x)
  simpa only [Set.union_assoc, Set.union_comm G.y G.x] using hmin.1

end GroupConfig

end GroupConfigIndependence

/-! ### Section 3: Hrushovski's Group Configuration Theorem -/

section HrushovskiGroupConfig

/-- Key derivation of Hrushovski's theorem: generic associativity of a composition law `comp` on
`(P, ℱ_P)` follows from quadrangle compatibility with a faithful generic germ action
`act : P → GenericEquiv ℱ_X` and associativity in `GermEquiv ℱ_X`. -/
theorem comp_assoc_eventually_of_germAction
    {P X : Type*} {ℱ_P : Filter P} {ℱ_X : Filter X}
    (comp : P → P → P) (domP : Set P) (hdomP : domP ∈ ℱ_P)
    (htend_comp : ∀ b ∈ domP, Tendsto (comp b) ℱ_P ℱ_P)
    (act : P → GenericEquiv ℱ_X)
    (hquad : ∀ b ∈ domP, ∀ᶠ a in ℱ_P,
      GermEquiv.mk (act (comp b a)) = GermEquiv.mk (act b) * GermEquiv.mk (act a))
    (hfaith : ∀ a1 ∈ domP, ∀ a2 ∈ domP,
      GermEquiv.mk (act a1) = GermEquiv.mk (act a2) → a1 = a2)
    {c : P} (hc : c ∈ domP) :
    ∀ᶠ b in ℱ_P, ∀ᶠ a in ℱ_P, comp (comp c b) a = comp c (comp b a) := by
  have hmem : ∀ b ∈ domP, ∀ᶠ a in ℱ_P, comp b a ∈ domP := fun b hb => htend_comp b hb hdomP
  have hgerm : ∀ b ∈ domP, ∀ᶠ a in ℱ_P, ∃ (ha : a ∈ domP) (hba : comp b a ∈ domP),
      GermEquiv.mk (act (comp b a)) = GermEquiv.mk (act b) * GermEquiv.mk (act a) := by
    intro b hb
    filter_upwards [hdomP, hmem b hb, hquad b hb] with a ha hba hq
    exact ⟨ha, hba, hq⟩
  filter_upwards [hgerm c hc] with b ⟨hb, hcb, hcb_eq⟩
  filter_upwards [hgerm (comp c b) hcb, hgerm b hb,
    (htend_comp b hb).eventually (hgerm c hc)] with
    a ⟨ha, hcba, hcba_eq⟩ ⟨_, hba, hba_eq⟩ ⟨_, hcba', hcba'_eq⟩
  apply hfaith _ hcba _ hcba'
  rw [hcba_eq, hcb_eq, hcba'_eq, hba_eq, mul_assoc]

/-- The `WeilGroupChunk` on `(P, ℱ_P)` induced by a composition law with generic divisions and a
faithful generic germ action satisfying quadrangle compatibility. -/
@[expose] def weilGroupChunkOfGermAction
    {P X : Type*} {ℱ_P : Filter P} {ℱ_X : Filter X}
    (comp compLdiv compRdiv : P → P → P) (domP : Set P) (hdomP : domP ∈ ℱ_P)
    (htend_comp : ∀ b ∈ domP, Tendsto (comp b) ℱ_P ℱ_P)
    (htend_ldiv : ∀ b ∈ domP, Tendsto (compLdiv b) ℱ_P ℱ_P)
    (hldiv : ∀ b ∈ domP, ∀ᶠ a in ℱ_P, compLdiv b (comp b a) = a)
    (hcomp_ldiv : ∀ b ∈ domP, ∀ᶠ a in ℱ_P, comp b (compLdiv b a) = a)
    (hrdiv : ∀ b ∈ domP, ∀ᶠ a in ℱ_P, compRdiv (comp b a) a = b)
    (act : P → GenericEquiv ℱ_X)
    (hquad : ∀ b ∈ domP, ∀ᶠ a in ℱ_P,
      GermEquiv.mk (act (comp b a)) = GermEquiv.mk (act b) * GermEquiv.mk (act a))
    (hfaith : ∀ a1 ∈ domP, ∀ a2 ∈ domP,
      GermEquiv.mk (act a1) = GermEquiv.mk (act a2) → a1 = a2) :
    WeilGroupChunk P ℱ_P where
  mul := comp
  ldiv := compLdiv
  rdiv := compRdiv
  genericDomain := domP
  genericDomain_mem := hdomP
  tendsto_mul_left := htend_comp
  tendsto_ldiv_left := htend_ldiv
  ldiv_mul_cancel := hldiv
  mul_ldiv_cancel := hcomp_ldiv
  rdiv_mul_cancel := hrdiv
  mul_assoc_left := fun _ hc =>
    comp_assoc_eventually_of_germAction comp domP hdomP htend_comp act hquad hfaith hc

/-- The subgroup of `GermEquiv ℱ_X` generated by the germs of the action `act` on `domP`. -/
@[expose] def actionGroup {P X : Type*} {ℱ_X : Filter X}
    (act : P → GenericEquiv ℱ_X) (domP : Set P) : Subgroup (GermEquiv ℱ_X) :=
  Subgroup.closure {g | ∃ a ∈ domP, GermEquiv.mk (act a) = g}

/-- The canonical embedding of `domP` into `actionGroup act domP`. -/
@[expose] def actionEmbed {P X : Type*} {ℱ_X : Filter X}
    (act : P → GenericEquiv ℱ_X) (domP : Set P) (a : domP) : actionGroup act domP :=
  ⟨GermEquiv.mk (act a.1), Subgroup.subset_closure ⟨a.1, a.2, rfl⟩⟩

@[simp] theorem coe_actionEmbed {P X : Type*} {ℱ_X : Filter X}
    (act : P → GenericEquiv ℱ_X) (domP : Set P) (a : domP) :
    (actionEmbed act domP a : GermEquiv ℱ_X) = GermEquiv.mk (act a.1) := rfl

theorem actionEmbed_injective {P X : Type*} {ℱ_X : Filter X}
    (act : P → GenericEquiv ℱ_X) (domP : Set P)
    (hfaith : ∀ a1 ∈ domP, ∀ a2 ∈ domP,
      GermEquiv.mk (act a1) = GermEquiv.mk (act a2) → a1 = a2) :
    Function.Injective (actionEmbed act domP) := by
  intro ⟨a1, h1⟩ ⟨a2, h2⟩ h
  exact Subtype.ext (hfaith a1 h1 a2 h2 (congrArg Subtype.val h))

/-- Parameter recovery `actParam ((act a).toFun x) x = a` generically implies faithfulness of
the germ action when `ℱ_X` is proper (`NeBot`). -/
theorem faithful_of_actParam {P X : Type*} {ℱ_X : Filter X} [ℱ_X.NeBot]
    (act : P → GenericEquiv ℱ_X) (actParam : X → X → P) (domP : Set P)
    (hparam : ∀ a ∈ domP, ∀ᶠ x in ℱ_X, actParam ((act a).toFun x) x = a) :
    ∀ a1 ∈ domP, ∀ a2 ∈ domP,
      GermEquiv.mk (act a1) = GermEquiv.mk (act a2) → a1 = a2 := by
  intro a1 h1 a2 h2 hgerm
  have heq : ∀ᶠ x in ℱ_X, (act a1).toFun x = (act a2).toFun x := GermEquiv.mk_eq_iff.mp hgerm
  obtain ⟨x, hx_eq, hx1, hx2⟩ := (heq.and ((hparam a1 h1).and (hparam a2 h2))).exists
  rw [← hx1, hx_eq, hx2]

/-- **Hrushovski's Group Configuration Theorem**:
Given a parameter space `(P, ℱ_P)` with a generic composition law `comp` and divisions
`compLdiv`, `compRdiv` (without assuming associativity of `comp`), acting faithfully by generic
partial bijections `act : P → GenericEquiv ℱ_X` on `(X, ℱ_X)` satisfying quadrangle
compatibility, `comp` is generically associative, yields a `WeilGroupChunk P ℱ_P`, and the
acting subgroup `G := actionGroup act domP ≤ GermEquiv ℱ_X` with embedding
`ι := actionEmbed act domP` is uniquely isomorphic to the Weil group of the chunk, with every
generic subset of `domP` generating `G`. -/
theorem hrushovski_group_configuration
    {P X : Type*} {ℱ_P : Filter P} {ℱ_X : Filter X} [ℱ_P.NeBot]
    (comp compLdiv compRdiv : P → P → P) (domP : Set P) (hdomP : domP ∈ ℱ_P)
    (htend_comp : ∀ b ∈ domP, Tendsto (comp b) ℱ_P ℱ_P)
    (htend_ldiv : ∀ b ∈ domP, Tendsto (compLdiv b) ℱ_P ℱ_P)
    (hldiv : ∀ b ∈ domP, ∀ᶠ a in ℱ_P, compLdiv b (comp b a) = a)
    (hcomp_ldiv : ∀ b ∈ domP, ∀ᶠ a in ℱ_P, comp b (compLdiv b a) = a)
    (hrdiv : ∀ b ∈ domP, ∀ᶠ a in ℱ_P, compRdiv (comp b a) a = b)
    (act : P → GenericEquiv ℱ_X)
    (hquad : ∀ b ∈ domP, ∀ᶠ a in ℱ_P,
      GermEquiv.mk (act (comp b a)) = GermEquiv.mk (act b) * GermEquiv.mk (act a))
    (hfaith : ∀ a1 ∈ domP, ∀ a2 ∈ domP,
      GermEquiv.mk (act a1) = GermEquiv.mk (act a2) → a1 = a2) :
    let C := weilGroupChunkOfGermAction comp compLdiv compRdiv domP hdomP htend_comp htend_ldiv
      hldiv hcomp_ldiv hrdiv act hquad hfaith
    Function.Injective (actionEmbed act domP) ∧
    (∀ b : domP, ∀ᶠ a in ℱ_P,
      ∃ (ha : a ∈ domP) (hba : comp b.1 a ∈ domP),
        actionEmbed act domP ⟨comp b.1 a, hba⟩ =
          actionEmbed act domP b * actionEmbed act domP ⟨a, ha⟩) ∧
    (∀ T ∈ ℱ_P, Subgroup.closure
      {g : actionGroup act domP | ∃ a : domP, a.1 ∈ T ∧ actionEmbed act domP a = g} = ⊤) ∧
    (∃! φ : C.weilGroup ≃* actionGroup act domP,
      ∀ a : domP, φ (C.weilEmbed a) = actionEmbed act domP a) := by
  intro C
  have hmul_ev : ∀ b : domP, ∀ᶠ a in ℱ_P,
      ∃ (ha : a ∈ domP) (hba : comp b.1 a ∈ domP),
        actionEmbed act domP ⟨comp b.1 a, hba⟩ =
          actionEmbed act domP b * actionEmbed act domP ⟨a, ha⟩ := by
    intro b
    filter_upwards [hdomP, htend_comp b.1 b.2 hdomP, hquad b.1 b.2] with a ha hba hq
    exact ⟨ha, hba, Subtype.ext hq⟩
  have hiso : ∃! φ : C.weilGroup ≃* actionGroup act domP,
      ∀ a : domP, φ (C.weilEmbed a) = actionEmbed act domP a := by
    refine C.existsUnique_mulEquiv (actionEmbed act domP) ?_
      (actionEmbed_injective act domP hfaith) ?_
    · intro b
      filter_upwards [hmul_ev b] with a ⟨_, _, h⟩ ha hba
      exact h
    · refine eq_top_iff.mpr fun ⟨g, hg⟩ _ => ?_
      refine Subgroup.closure_induction
        (p := fun g hg =>
          (⟨g, hg⟩ : actionGroup act domP) ∈ Subgroup.closure (Set.range (actionEmbed act domP)))
        ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨a, ha, rfl⟩
        exact Subgroup.subset_closure ⟨⟨a, ha⟩, rfl⟩
      · exact one_mem _
      · intro _ _ _ _ hx hy
        exact mul_mem hx hy
      · intro _ _ hx
        exact inv_mem hx
  refine ⟨actionEmbed_injective act domP hfaith, hmul_ev, ?_, hiso⟩
  intro T hT
  obtain ⟨φ, hφ, _⟩ := hiso
  have htop := (weil_birational_group_chunk.{_, 0} C).2.2.1 T hT
  rw [eq_top_iff]
  intro y _
  have hmem : φ.symm y ∈ Subgroup.closure
      {g : C.weilGroup | ∃ a : C.genericDomain, a.1 ∈ T ∧ C.weilEmbed a = g} := by
    rw [htop]
    trivial
  have hle : Subgroup.closure
      {g : C.weilGroup | ∃ a : C.genericDomain, a.1 ∈ T ∧ C.weilEmbed a = g} ≤
      Subgroup.comap φ.toMonoidHom (Subgroup.closure
        {g : actionGroup act domP | ∃ a : domP, a.1 ∈ T ∧ actionEmbed act domP a = g}) := by
    rw [Subgroup.closure_le]
    rintro g ⟨a, haT, rfl⟩
    exact Subgroup.subset_closure ⟨a, haT, (hφ a).symm⟩
  have hy : φ (φ.symm y) ∈ Subgroup.closure
      {g : actionGroup act domP | ∃ a : domP, a.1 ∈ T ∧ actionEmbed act domP a = g} := hle hmem
  simpa using hy

private lemma indep_pair_of_witness {α : Type*}
    {cl : ClosureOperator (Set α)} (hc : cl.IsPregeometry) {B : Set α}
    {u v w : α} (hu_not : u ∉ cl B) (hw_u : w ∉ cl (B ∪ {u})) (hw_uv : w ∈ cl (B ∪ {u, v})) :
    v ∉ cl (B ∪ {u}) ∧ u ≠ v ∧ u ∉ cl (B ∪ {v}) ∧
      cl.IsIndependentOver B ({u, v} : Set α) ∧ v ∉ cl B := by
  have hv_u : v ∉ cl (B ∪ {u}) := by
    intro hv
    have hsub : B ∪ {u, v} ⊆ cl (B ∪ {u}) := by
      intro t ht
      rcases ht with ht | rfl | rfl
      · exact cl.le_closure _ (Or.inl ht)
      · exact cl.le_closure _ (Or.inr rfl)
      · exact hv
    have hw : w ∈ cl (B ∪ {u}) := cl.idempotent _ ▸ cl.monotone hsub hw_uv
    exact hw_u hw
  have huv : u ≠ v := by
    rintro rfl
    exact hv_u (cl.le_closure _ (Or.inr rfl))
  have hu_v : u ∉ cl (B ∪ {v}) := by
    intro hu
    exact hv_u (hc.hasSteinitzExchange B ⟨hu, hu_not⟩)
  have hind : cl.IsIndependentOver B ({u, v} : Set α) := by
    intro t ht
    rcases ht with rfl | rfl
    · refine fun h => hu_v (cl.monotone (Set.union_subset_union_right B ?_) h)
      intro s ⟨hs, hsu⟩
      rcases hs with rfl | rfl
      · exact (hsu rfl).elim
      · rfl
    · refine fun h => hv_u (cl.monotone (Set.union_subset_union_right B ?_) h)
      intro s ⟨hs, hsv⟩
      rcases hs with rfl | rfl
      · rfl
      · exact (hsv rfl).elim
  have hv_not : v ∉ cl B := fun h => hv_u (cl.monotone Set.subset_union_left h)
  exact ⟨hv_u, huv, hu_v, hind, hv_not⟩

/-- **Pregeometry Realization of Hrushovski's Group Configuration Theorem**:
In a pregeometry `(α, cl)` over a base `B`, if binary composition/division operations
`(comp, compLdiv, compRdiv)` and action/inverse/parameter-recovery operations
`(act, actInv, actParam)` are `cl`-algebraic over `B`, then any independent triple `(a, b, x)`
satisfying the quadrangle and cancellation equations generates a minimal group configuration
`(a, b, comp b a, x, act a x, act (comp b a) x)` of dimension `(1, 1)`, with the pairwise
independence of `{x, act a x}`, `{act a x, act (comp b a) x}`, and `{x, act (comp b a) x}`
derived via Steinitz exchange. -/
theorem hrushovski_group_config_interalgebraic {α : Type*}
    (cl : ClosureOperator (Set α)) (hc : cl.IsPregeometry) (B : Set α)
    (comp compLdiv compRdiv act actInv actParam : α → α → α)
    (hcomp_alg : ∀ b a : α, comp b a ∈ cl (B ∪ {b, a}))
    (hcompLdiv_alg : ∀ b c : α, compLdiv b c ∈ cl (B ∪ {b, c}))
    (hcompRdiv_alg : ∀ c a : α, compRdiv c a ∈ cl (B ∪ {c, a}))
    (hact_alg : ∀ a x : α, act a x ∈ cl (B ∪ {a, x}))
    (hactInv_alg : ∀ a y : α, actInv a y ∈ cl (B ∪ {a, y}))
    (hactParam_alg : ∀ y x : α, actParam y x ∈ cl (B ∪ {y, x}))
    {a b x : α}
    (hind : cl.IsIndependentOver B ({a, b, x} : Set α))
    (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hLdiv_ba : compLdiv b (comp b a) = a)
    (hRdiv_ba : compRdiv (comp b a) a = b)
    (hInv_ax : actInv a (act a x) = x)
    (hInv_by : actInv b (act b (act a x)) = act a x)
    (hInv_cx : actInv (comp b a) (act (comp b a) x) = x)
    (hParam_ax : actParam (act a x) x = a)
    (hParam_by : actParam (act b (act a x)) (act a x) = b)
    (hParam_cx : actParam (act (comp b a) x) x = comp b a)
    (hquad_abx : act (comp b a) x = act b (act a x)) :
    cl.IsIndependentOver B ({x, act a x} : Set α) ∧
    cl.IsIndependentOver B ({act a x, act (comp b a) x} : Set α) ∧
    cl.IsIndependentOver B ({x, act (comp b a) x} : Set α) ∧
    (∃ cfg : GroupConfig cl B 1 1,
      cfg.a = {a} ∧ cfg.b = {b} ∧ cfg.c = {comp b a} ∧
      cfg.x = {x} ∧ cfg.y = {act a x} ∧ cfg.z = {act (comp b a) x} ∧
      cfg.IsMinimal) := by
  let c : α := comp b a
  let y : α := act a x
  let z : α := act c x
  have hnot_of_ind : ∀ {u : α} {I : Set α}, cl.IsIndependentOver B I → u ∈ I → u ∉ cl B := by
    intro u I hI hu hmem
    exact hI u hu (cl.monotone Set.subset_union_left hmem)
  have ha_not : a ∉ cl B := hnot_of_ind hind (by simp)
  have hb_not : b ∉ cl B := hnot_of_ind hind (by simp)
  have hx_not : x ∉ cl B := hnot_of_ind hind (by simp)
  have ha_x : a ∉ cl (B ∪ {x}) := by
    intro ha
    refine hind a (by simp) (cl.monotone (Set.union_subset_union_right B ?_) ha)
    rintro t rfl
    exact ⟨by simp, by simpa only [Set.mem_singleton_iff] using hax.symm⟩
  have hb_ax : b ∉ cl (B ∪ {a, x}) := by
    intro hb
    refine hind b (by simp) (cl.monotone (Set.union_subset_union_right B ?_) hb)
    rintro t (rfl | rfl)
    · exact ⟨by simp, hab⟩
    · exact ⟨by simp, hbx.symm⟩
  have ha_xy : a ∈ cl (B ∪ {x, y}) := by
    have hp : actParam y x ∈ cl (B ∪ {y, x}) := hactParam_alg y x
    rw [show y = act a x from rfl, hParam_ax] at hp
    simpa only [Set.pair_comm] using hp
  have hb_yz : b ∈ cl (B ∪ {y, z}) := by
    have hp : actParam z y ∈ cl (B ∪ {z, y}) := hactParam_alg z y
    have hpb : actParam z y = b := by
      dsimp only [c, y, z]
      rw [hquad_abx, hParam_by]
    rw [hpb] at hp
    simpa only [Set.pair_comm] using hp
  have hc_xz : c ∈ cl (B ∪ {x, z}) := by
    have hp : actParam z x ∈ cl (B ∪ {z, x}) := hactParam_alg z x
    rw [show z = act c x from rfl, show c = comp b a from rfl, hParam_cx] at hp
    simpa only [Set.pair_comm] using hp
  obtain ⟨_, hxy_ne, _, hxy_ind, hy_not⟩ :=
    indep_pair_of_witness hc hx_not ha_x ha_xy
  have hb_y : b ∉ cl (B ∪ {y}) := by
    intro hb
    have hsub : B ∪ {y} ⊆ cl (B ∪ {a, x}) := by
      intro t ht
      rcases ht with ht | rfl
      · exact cl.le_closure _ (Or.inl ht)
      · exact hact_alg a x
    exact hb_ax (cl.idempotent _ ▸ cl.monotone hsub hb)
  obtain ⟨_, hyz_ne, _, hyz_ind, hz_not⟩ :=
    indep_pair_of_witness hc hy_not hb_y hb_yz
  have hc_x : c ∉ cl (B ∪ {x}) := by
    intro hc_mem
    have hb_ca : b ∈ cl (B ∪ {c, a}) := by
      rw [show b = compRdiv c a from hRdiv_ba.symm]
      exact hcompRdiv_alg c a
    have hsub : B ∪ {c, a} ⊆ cl (B ∪ {a, x}) := by
      intro t ht
      rcases ht with ht | rfl | rfl
      · exact cl.le_closure _ (Or.inl ht)
      · exact cl.monotone (Set.union_subset_union_right B (by simp)) hc_mem
      · exact cl.le_closure _ (Or.inr (Or.inl rfl))
    exact hb_ax (cl.idempotent _ ▸ cl.monotone hsub hb_ca)
  have hc_not : c ∉ cl B := fun h => hc_x (cl.monotone Set.subset_union_left h)
  obtain ⟨_, hxz_ne, _, hxz_ind, _⟩ :=
    indep_pair_of_witness hc hx_not hc_x hc_xz
  have hab_ind : cl.IsIndependentOver B ({a, b} : Set α) := by
    intro u hu hmem
    have hu' : u ∈ ({a, b, x} : Set α) := by
      rcases hu with rfl | rfl <;> simp
    refine hind u hu' (cl.monotone ?_ hmem)
    intro v hv
    rcases hv with hv | ⟨hv1, hv2⟩
    · exact Or.inl hv
    · exact Or.inr ⟨by rcases hv1 with rfl | rfl <;> simp, hv2⟩
  have hmem_pair : ∀ {u v w : α}, u ∈ cl (B ∪ {v, w}) → ({u} : Set α) ⊆ cl (B ∪ {v} ∪ {w}) := by
    intro u v w h t ht
    rw [Set.mem_singleton_iff.mp ht]
    have heq : B ∪ ({v, w} : Set α) = B ∪ {v} ∪ {w} := by ext; simp; tauto
    rwa [← heq]
  have hmem_pair_comm : ∀ {u v w : α}, u ∈ cl (B ∪ {w, v}) →
      ({u} : Set α) ⊆ cl (B ∪ {v} ∪ {w}) := by
    intro u v w h t ht
    rw [Set.mem_singleton_iff.mp ht]
    have heq : B ∪ ({w, v} : Set α) = B ∪ {v} ∪ {w} := by ext; simp [or_left_comm]
    rwa [← heq]
  have hpair_eq : ∀ u v : α, ({u} ∪ {v} : Set α) = {u, v} := by
    intro u v; ext; simp; tauto
  have htriple_eq : ∀ u v w : α, ({u} ∪ {v} ∪ {w} : Set α) = {u, v, w} := by
    intro u v w; ext; simp; tauto
  refine ⟨hxy_ind, hyz_ind, hxz_ind, {
    a := {a}
    b := {b}
    c := {c}
    x := {x}
    y := {y}
    z := {z}
    dim_a := hasPregeomDim_singleton_of_notMem cl B a ha_not
    dim_b := hasPregeomDim_singleton_of_notMem cl B b hb_not
    dim_c := hasPregeomDim_singleton_of_notMem cl B c hc_not
    dim_x := hasPregeomDim_singleton_of_notMem cl B x hx_not
    dim_y := hasPregeomDim_singleton_of_notMem cl B y hy_not
    dim_z := hasPregeomDim_singleton_of_notMem cl B z hz_not
    c_in_ab := hmem_pair_comm (hcomp_alg b a)
    b_in_ac := hmem_pair_comm (by simpa [c, hRdiv_ba] using hcompRdiv_alg c a)
    a_in_bc := hmem_pair (by simpa [c, hLdiv_ba] using hcompLdiv_alg b c)
    y_in_ax := hmem_pair (hact_alg a x)
    x_in_ay := hmem_pair (by simpa [y, hInv_ax] using hactInv_alg a y)
    z_in_by := hmem_pair (by dsimp only [c, y, z]; rw [hquad_abx]; exact hact_alg b (act a x))
    y_in_bz := hmem_pair (by
      dsimp only [c, y, z]
      rw [hquad_abx]
      simpa [hInv_by] using hactInv_alg b (act b (act a x)))
    z_in_cx := hmem_pair (hact_alg c x)
    x_in_cz := hmem_pair (by
      dsimp only [c, z]
      simpa [hInv_cx] using hactInv_alg (comp b a) (act (comp b a) x))
    dim_ab := by
      rw [hpair_eq]
      exact hasPregeomDim_pair_of_indep cl B a b hab hab_ind
    dim_abx := by
      rw [htriple_eq]
      exact hasPregeomDim_triple_of_indep cl B a b x hab hax hbx hind
    dim_xy := by
      rw [hpair_eq]
      exact hasPregeomDim_pair_of_indep cl B x y hxy_ne hxy_ind
    dim_yz := by
      rw [hpair_eq]
      exact hasPregeomDim_pair_of_indep cl B y z hyz_ne hyz_ind
    dim_xz := by
      rw [hpair_eq]
      exact hasPregeomDim_pair_of_indep cl B x z hxz_ne hxz_ind
  }, rfl, rfl, rfl, rfl, rfl, rfl, hmem_pair ha_xy, hmem_pair hb_yz, hmem_pair hc_xz⟩

/-- The pushforward of `coClosedFilter cl B Set.univ` along `Subtype.val` is proper (`NeBot`)
whenever `α` has infinite dimension over `B`, and contains `{u | u ∉ cl (B ∪ F)}` for every
finite `F`. -/
theorem map_coClosedFilter_univ_spec {α : Type*}
    (cl : ClosureOperator (Set α)) (B : Set α)
    (hinf : ∀ F : Finset α, ¬ Set.univ ⊆ cl (B ∪ (F : Set α))) :
    (Filter.map (Subtype.val : ↥(Set.univ : Set α) → α)
      (coClosedFilter cl B Set.univ)).NeBot ∧
    ∀ F : Finset α, {u : α | u ∉ cl (B ∪ (F : Set α))} ∈
      Filter.map (Subtype.val : ↥(Set.univ : Set α) → α) (coClosedFilter cl B Set.univ) := by
  have : (coClosedFilter cl B Set.univ).NeBot := coClosedFilter_neBot cl B Set.univ hinf
  refine ⟨Filter.map_neBot, fun F => ?_⟩
  exact ⟨F, fun _ hx => hx⟩

/-- **Full Pregeometry Realization of Hrushovski's Group Configuration Theorem**:
In an infinite-dimensional pregeometry `(α, cl)` over `B` equipped with a proper generic filter `ℱ`
containing all co-closed sets, generic algebraic composition/division operations `(comp, compLdiv,
compRdiv)`, and a generic algebraic action `act : α → GenericEquiv ℱ` with algebraic parameter
recovery `actParam` satisfying quadrangle compatibility:
1. `comp` yields a `WeilGroupChunk α ℱ` whose recovered Weil group is uniquely isomorphic to
   `actionGroup act domP ≤ GermEquiv ℱ`;
2. there exists an independent generic triple `(a, b, x)` in `domP` forming a minimal
   `GroupConfig cl B 1 1` whose parameter triple `(a, b, comp b a)` satisfies
   `actionEmbed act domP (comp b a) = actionEmbed act domP b * actionEmbed act domP a`. -/
theorem hrushovski_group_configuration_of_pregeometry {α : Type*}
    (cl : ClosureOperator (Set α)) (hc : cl.IsPregeometry) (B : Set α)
    {ℱ : Filter α} [ℱ.NeBot]
    (hco : ∀ F : Finset α, {u : α | u ∉ cl (B ∪ (F : Set α))} ∈ ℱ)
    (comp compLdiv compRdiv : α → α → α) (domP : Set α) (hdomP : domP ∈ ℱ)
    (htend_comp : ∀ b ∈ domP, Tendsto (comp b) ℱ ℱ)
    (htend_ldiv : ∀ b ∈ domP, Tendsto (compLdiv b) ℱ ℱ)
    (hldiv : ∀ b ∈ domP, ∀ᶠ a in ℱ, compLdiv b (comp b a) = a)
    (hcomp_ldiv : ∀ b ∈ domP, ∀ᶠ a in ℱ, comp b (compLdiv b a) = a)
    (hrdiv : ∀ b ∈ domP, ∀ᶠ a in ℱ, compRdiv (comp b a) a = b)
    (act : α → GenericEquiv ℱ) (actParam : α → α → α)
    (hcomp_alg : ∀ b a : α, comp b a ∈ cl (B ∪ {b, a}))
    (hcompLdiv_alg : ∀ b c : α, compLdiv b c ∈ cl (B ∪ {b, c}))
    (hcompRdiv_alg : ∀ c a : α, compRdiv c a ∈ cl (B ∪ {c, a}))
    (hact_alg : ∀ a x : α, (act a).toFun x ∈ cl (B ∪ {a, x}))
    (hactInv_alg : ∀ a y : α, (act a).invFun y ∈ cl (B ∪ {a, y}))
    (hactParam_alg : ∀ y x : α, actParam y x ∈ cl (B ∪ {y, x}))
    (hparam : ∀ a ∈ domP, ∀ᶠ x in ℱ, actParam ((act a).toFun x) x = a)
    (hquad : ∀ b ∈ domP, ∀ᶠ a in ℱ,
      GermEquiv.mk (act (comp b a)) = GermEquiv.mk (act b) * GermEquiv.mk (act a)) :
    let hfaith := faithful_of_actParam act actParam domP hparam
    let C := weilGroupChunkOfGermAction comp compLdiv compRdiv domP hdomP htend_comp htend_ldiv
      hldiv hcomp_ldiv hrdiv act hquad hfaith
    (∃! φ : C.weilGroup ≃* actionGroup act domP,
      ∀ a : domP, φ (C.weilEmbed a) = actionEmbed act domP a) ∧
    ∃ (a b x : α) (ha : a ∈ domP) (hb : b ∈ domP) (hba : comp b a ∈ domP),
      cl.IsIndependentOver B ({a, b, x} : Set α) ∧ a ≠ b ∧ a ≠ x ∧ b ≠ x ∧
      (∃ cfg : GroupConfig cl B 1 1,
        cfg.a = {a} ∧ cfg.b = {b} ∧ cfg.c = {comp b a} ∧
        cfg.x = {x} ∧ cfg.y = {(act a).toFun x} ∧ cfg.z = {(act (comp b a)).toFun x} ∧
        cfg.IsMinimal) ∧
      actionEmbed act domP ⟨comp b a, hba⟩ =
        actionEmbed act domP ⟨b, hb⟩ * actionEmbed act domP ⟨a, ha⟩ := by
  intro hfaith C
  classical
  refine ⟨(hrushovski_group_configuration comp compLdiv compRdiv domP hdomP htend_comp htend_ldiv
    hldiv hcomp_ldiv hrdiv act hquad hfaith).2.2.2, ?_⟩
  have hdomP_ev : ∀ᶠ u in ℱ, u ∈ domP := hdomP
  have hB0_mem : {u : α | u ∉ cl B} ∈ ℱ := by
    simpa only [Finset.coe_empty, Set.union_empty] using hco ∅
  have hB0 : ∀ᶠ u in ℱ, u ∉ cl B := hB0_mem
  obtain ⟨b, hb, hb_not⟩ := (hdomP_ev.and hB0).exists
  have hb_ind : cl.IsIndependentOver B ({b} : Set α) :=
    cl.isIndependentOver_singleton_iff.mpr hb_not
  have ha_mem : {u : α | u ∉ cl (B ∪ {b})} ∈ ℱ := by
    simpa only [Finset.coe_singleton] using hco {b}
  have ha_set : ∀ᶠ u in ℱ, u ∉ cl (B ∪ {b}) := ha_mem
  have hba_ev : ∀ᶠ u in ℱ, comp b u ∈ domP := htend_comp b hb hdomP
  obtain ⟨a, ha, hba, hLdiv_ba, hRdiv_ba, hquad_ba, ha_not_b⟩ :=
    (hdomP_ev.and (hba_ev.and ((hldiv b hb).and ((hrdiv b hb).and
      ((hquad b hb).and ha_set))))).exists
  have hab : a ≠ b := by
    rintro rfl
    exact ha_not_b (cl.le_closure _ (Or.inr rfl))
  have hab_ind : cl.IsIndependentOver B ({a, b} : Set α) := by
    have h := hb_ind.union_singleton hc.hasSteinitzExchange ha_not_b
    rwa [Set.singleton_union, Set.pair_comm] at h
  have hquad_ev : ∀ᶠ x in ℱ, (act (comp b a)).toFun x = (act b).toFun ((act a).toFun x) :=
    GermEquiv.mk_eq_iff.mp hquad_ba
  have hx_mem : {u : α | u ∉ cl (B ∪ ({a, b} : Set α))} ∈ ℱ := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using hco {a, b}
  have hx_set : ∀ᶠ u in ℱ, u ∉ cl (B ∪ ({a, b} : Set α)) := hx_mem
  have h1 : ∀ᶠ x in ℱ, (act (comp b a)).toFun x = (act b).toFun ((act a).toFun x) := hquad_ev
  have h2 : ∀ᶠ x in ℱ, (act a).invFun ((act a).toFun x) = x := (act a).left_inv
  have h3 : ∀ᶠ x in ℱ, (act b).invFun ((act b).toFun ((act a).toFun x)) = (act a).toFun x :=
    (act a).tendsto_toFun.eventually (act b).left_inv
  have h4 : ∀ᶠ x in ℱ, (act (comp b a)).invFun ((act (comp b a)).toFun x) = x :=
    (act (comp b a)).left_inv
  have h5 : ∀ᶠ x in ℱ, actParam ((act a).toFun x) x = a := hparam a ha
  have h6 : ∀ᶠ x in ℱ, actParam ((act b).toFun ((act a).toFun x)) ((act a).toFun x) = b :=
    (act a).tendsto_toFun.eventually (hparam b hb)
  have h7 : ∀ᶠ x in ℱ, actParam ((act (comp b a)).toFun x) x = comp b a :=
    hparam (comp b a) hba
  obtain ⟨x, hquad_abx, hInv_ax, hInv_by, hInv_cx, hParam_ax, hParam_by, hParam_cx, hx_not_ab⟩ :=
    (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and hx_set))))))).exists
  have hax : a ≠ x := by
    rintro rfl
    exact hx_not_ab (cl.le_closure _ (Or.inr (Or.inl rfl)))
  have hbx : b ≠ x := by
    rintro rfl
    exact hx_not_ab (cl.le_closure _ (Or.inr (Or.inr rfl)))
  have hind : cl.IsIndependentOver B ({a, b, x} : Set α) := by
    have h_ins := hab_ind.insert hc.hasSteinitzExchange hx_not_ab
    have heq : Insert.insert x ({a, b} : Set α) = {a, b, x} := by
      ext u; simp [or_comm, or_left_comm]
    rwa [heq] at h_ins
  obtain ⟨_, _, _, hcfg⟩ := hrushovski_group_config_interalgebraic cl hc B
    comp compLdiv compRdiv (fun g y => (act g).toFun y) (fun g y => (act g).invFun y) actParam
    hcomp_alg hcompLdiv_alg hcompRdiv_alg hact_alg hactInv_alg hactParam_alg
    hind hab hax hbx hLdiv_ba hRdiv_ba hInv_ax hInv_by hInv_cx
    hParam_ax hParam_by hParam_cx hquad_abx
  exact ⟨a, b, x, ha, hb, hba, hind, hab, hax, hbx, hcfg, Subtype.ext hquad_ba⟩

end HrushovskiGroupConfig

section NonVacuity

private lemma span_isPregeometry (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    ((Submodule.gi (R := K) (M := V)).gc.closureOperator).IsPregeometry := by
  let cl := (Submodule.gi (R := K) (M := V)).gc.closureOperator
  refine ⟨?_, ?_⟩
  · intro A x hx
    change x ∈ (Submodule.span K A : Set V) at hx
    rcases Submodule.mem_span_finite_of_mem_span hx with ⟨s, hsA, hxs⟩
    exact ⟨(s : Set V), hsA, s.finite_toSet, hxs⟩
  · intro A x y ⟨hxy, hxA⟩
    change x ∈ (Submodule.span K (A ∪ {y}) : Set V) at hxy
    change x ∉ (Submodule.span K A : Set V) at hxA
    change y ∈ (Submodule.span K (A ∪ {x}) : Set V)
    rw [Set.union_comm A {y}, Set.singleton_union, SetLike.mem_coe,
      Submodule.mem_span_insert] at hxy
    rcases hxy with ⟨c, a, ha, hxy_eq⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp only [zero_smul, zero_add] at hxy_eq
      exact hxA (hxy_eq ▸ ha)
    have hy : y = c⁻¹ • x + (-c⁻¹) • a := by
      rw [hxy_eq, smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul, neg_smul, add_assoc,
        add_neg_cancel, add_zero]
    rw [hy, Set.union_comm A {x}, Set.singleton_union, SetLike.mem_coe, Submodule.mem_span_insert]
    refine ⟨c⁻¹, (-c⁻¹) • a, Submodule.smul_mem _ _ ha, rfl⟩

private lemma nonvacuity_hrushovski_group_configuration :
    ∃ (act : ℤ → GenericEquiv (Filter.cofinite : Filter ℤ)),
      (∀ a1 ∈ (Set.univ : Set ℤ), ∀ a2 ∈ Set.univ,
        GermEquiv.mk (act a1) = GermEquiv.mk (act a2) → a1 = a2) ∧
      Function.Injective (actionEmbed act Set.univ) := by
  let act : ℤ → GenericEquiv (Filter.cofinite : Filter ℤ) := fun a =>
    { toFun := fun x => a + x
      invFun := fun y => -a + y
      tendsto_toFun := (Equiv.addLeft a).injective.tendsto_cofinite
      tendsto_invFun := (Equiv.addLeft (-a)).injective.tendsto_cofinite
      left_inv := Eventually.of_forall fun x => by simp
      right_inv := Eventually.of_forall fun y => by simp }
  have hparam : ∀ a ∈ (Set.univ : Set ℤ),
      ∀ᶠ x in (Filter.cofinite : Filter ℤ), ((act a).toFun x) - x = a :=
    fun a _ => Eventually.of_forall fun x => by simp [act]
  have hfaith := faithful_of_actParam act (fun y x => y - x) Set.univ hparam
  have hres := hrushovski_group_configuration
    (P := ℤ) (X := ℤ) (ℱ_P := Filter.cofinite) (ℱ_X := Filter.cofinite)
    (fun b a => b + a) (fun b c => -b + c) (fun c a => c - a) Set.univ Filter.univ_mem
    (fun b _ => (Equiv.addLeft b).injective.tendsto_cofinite)
    (fun b _ => (Equiv.addLeft (-b)).injective.tendsto_cofinite)
    (fun b _ => Eventually.of_forall fun a => by simp)
    (fun b _ => Eventually.of_forall fun a => by simp)
    (fun b _ => Eventually.of_forall fun a => by simp)
    act (fun b _ => Eventually.of_forall fun a => by
      rw [← GermEquiv.mk_comp, GermEquiv.mk_eq_iff]
      exact Eventually.of_forall fun x => add_assoc b a x) hfaith
  exact ⟨act, hfaith, hres.1⟩

private lemma nonvacuity_hrushovski_group_config_interalgebraic :
    ∃ cfg : GroupConfig ((Submodule.gi (R := ℚ) (M := Fin 3 → ℚ)).gc.closureOperator) ∅ 1 1,
      cfg.IsMinimal := by
  let V := Fin 3 → ℚ
  let cl := (Submodule.gi (R := ℚ) (M := V)).gc.closureOperator
  have hc : cl.IsPregeometry := span_isPregeometry ℚ V
  let a : V := ![1, 0, 0]
  let b : V := ![0, 1, 0]
  let x : V := ![0, 0, 1]
  have hab : a ≠ b := fun h => by
    have := congrFun h 0
    simp [a, b] at this
  have hax : a ≠ x := fun h => by
    have := congrFun h 0
    simp [a, x] at this
  have hbx : b ≠ x := fun h => by
    have := congrFun h 1
    simp [b, x] at this
  have hind : cl.IsIndependentOver ∅ ({a, b, x} : Set V) := by
    intro u hu hmem
    change u ∈ (Submodule.span ℚ (∅ ∪ ({a, b, x} \ {u})) : Set V) at hmem
    rw [Set.empty_union] at hmem
    rcases hu with rfl | rfl | rfl
    · have hsub : ({a, b, x} \ {a} : Set V) ⊆ {b, x} := by
        rintro v ⟨rfl | rfl | rfl, hva⟩ <;> simp_all
      have hsp := Submodule.span_mono hsub hmem
      rw [Submodule.mem_span_pair] at hsp
      rcases hsp with ⟨c₁, c₂, hc_eq⟩
      have h0 := congrFun hc_eq 0
      change c₁ * 0 + c₂ * 0 = 1 at h0
      norm_num at h0
    · have hsub : ({a, b, x} \ {b} : Set V) ⊆ {a, x} := by
        rintro v ⟨rfl | rfl | rfl, hvb⟩ <;> simp_all
      have hsp := Submodule.span_mono hsub hmem
      rw [Submodule.mem_span_pair] at hsp
      rcases hsp with ⟨c₁, c₂, hc_eq⟩
      have h1 := congrFun hc_eq 1
      change c₁ * 0 + c₂ * 0 = 1 at h1
      norm_num at h1
    · have hsub : ({a, b, x} \ {x} : Set V) ⊆ {a, b} := by
        rintro v ⟨rfl | rfl | rfl, hvx⟩ <;> simp_all
      have hsp := Submodule.span_mono hsub hmem
      rw [Submodule.mem_span_pair] at hsp
      rcases hsp with ⟨c₁, c₂, hc_eq⟩
      have h2 := congrFun hc_eq 2
      change c₁ * 0 + c₂ * 0 = 1 at h2
      norm_num at h2
  have hadd_alg : ∀ u v : V, u + v ∈ cl (∅ ∪ {u, v}) := by
    intro u v
    change u + v ∈ (Submodule.span ℚ (∅ ∪ {u, v}) : Set V)
    rw [Set.empty_union]
    exact Submodule.add_mem _ (Submodule.subset_span (Or.inl rfl))
      (Submodule.subset_span (Or.inr rfl))
  have hsub_alg : ∀ u v : V, u - v ∈ cl (∅ ∪ {u, v}) := by
    intro u v
    change u - v ∈ (Submodule.span ℚ (∅ ∪ {u, v}) : Set V)
    rw [Set.empty_union]
    exact Submodule.sub_mem _ (Submodule.subset_span (Or.inl rfl))
      (Submodule.subset_span (Or.inr rfl))
  obtain ⟨_, _, _, cfg, _, _, _, _, _, _, hmin⟩ :=
    hrushovski_group_config_interalgebraic cl hc ∅
      (· + ·) (fun u v => v - u) (· - ·) (· + ·) (fun u v => v - u) (· - ·)
      (fun b' a' => hadd_alg b' a')
      (fun b' c' => by simpa only [Set.pair_comm] using hsub_alg c' b') hsub_alg
      hadd_alg (fun a' y' => by simpa only [Set.pair_comm] using hsub_alg y' a') hsub_alg
      hind hab hax hbx (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp [add_assoc])
  exact ⟨cfg, hmin⟩

private lemma nonvacuity_hrushovski_group_configuration_of_pregeometry :
    ∃ (a b x : ℕ →₀ ℚ),
      ((Submodule.gi (R := ℚ) (M := ℕ →₀ ℚ)).gc.closureOperator).IsIndependentOver ∅
        ({a, b, x} : Set (ℕ →₀ ℚ)) := by
  classical
  let V := ℕ →₀ ℚ
  let cl := (Submodule.gi (R := ℚ) (M := V)).gc.closureOperator
  have hc : cl.IsPregeometry := span_isPregeometry ℚ V
  have hinf : ∀ F : Finset V, ¬ Set.univ ⊆ cl (∅ ∪ (F : Set V)) := by
    intro F hsub
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (F.biUnion Finsupp.support)
    have hmem : Finsupp.single n (1 : ℚ) ∈ Submodule.span ℚ (F : Set V) := by
      have h0 := hsub (Set.mem_univ (Finsupp.single n (1 : ℚ)))
      change Finsupp.single n (1 : ℚ) ∈ (Submodule.span ℚ (∅ ∪ (F : Set V)) : Set V) at h0
      rwa [Set.empty_union] at h0
    have hzero : ∀ v ∈ Submodule.span ℚ (F : Set V), v n = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem u hu =>
        by_contra hnz
        exact hn (Finset.mem_biUnion.mpr ⟨u, hu, Finsupp.mem_support_iff.mpr hnz⟩)
      | zero => exact Finsupp.zero_apply
      | add u₁ u₂ _ _ hu₁ hu₂ => rw [Finsupp.coe_add, Pi.add_apply, hu₁, hu₂, add_zero]
      | smul c u _ hu => rw [Finsupp.coe_smul, Pi.smul_apply, hu, smul_zero]
    have h1 := hzero _ hmem
    rw [Finsupp.single_eq_same] at h1
    exact one_ne_zero h1
  obtain ⟨hne, hco⟩ := map_coClosedFilter_univ_spec cl ∅ hinf
  let ℱ := Filter.map (Subtype.val : ↥(Set.univ : Set V) → V) (coClosedFilter cl ∅ Set.univ)
  have : ℱ.NeBot := hne
  have htend_add : ∀ a : V, Tendsto (fun x : V => a + x) ℱ ℱ := by
    intro a S hS
    rcases hS with ⟨F, hF⟩
    refine ⟨insert a F, fun x hx => hF ⟨a + x.1, trivial⟩ ?_⟩
    intro hax
    apply hx
    change x.1 ∈ Submodule.span ℚ (∅ ∪ ((insert a F : Finset V) : Set V))
    change a + x.1 ∈ Submodule.span ℚ (∅ ∪ (F : Set V)) at hax
    rw [Set.empty_union] at hax ⊢
    have hax' := Submodule.span_mono (Set.subset_insert a (F : Set V)) hax
    have ha_sp : a ∈ Submodule.span ℚ (insert a (F : Set V)) :=
      Submodule.subset_span (Set.mem_insert a _)
    simpa only [Finset.coe_insert, add_sub_cancel_left] using Submodule.sub_mem _ hax' ha_sp
  let act : V → GenericEquiv ℱ := fun a =>
    { toFun := fun x => a + x
      invFun := fun y => y - a
      tendsto_toFun := htend_add a
      tendsto_invFun := by
        simpa only [sub_eq_add_neg, add_comm] using htend_add (-a)
      left_inv := Eventually.of_forall fun x => by simp
      right_inv := Eventually.of_forall fun y => by simp }
  have hadd_alg : ∀ u v : V, u + v ∈ cl (∅ ∪ {u, v}) := by
    intro u v
    change u + v ∈ (Submodule.span ℚ (∅ ∪ {u, v}) : Set V)
    rw [Set.empty_union]
    exact Submodule.add_mem _ (Submodule.subset_span (Or.inl rfl))
      (Submodule.subset_span (Or.inr rfl))
  have hsub_alg : ∀ u v : V, u - v ∈ cl (∅ ∪ {u, v}) := by
    intro u v
    change u - v ∈ (Submodule.span ℚ (∅ ∪ {u, v}) : Set V)
    rw [Set.empty_union]
    exact Submodule.sub_mem _ (Submodule.subset_span (Or.inl rfl))
      (Submodule.subset_span (Or.inr rfl))
  obtain ⟨_, a, b, x, _, _, _, hind, _⟩ :=
    hrushovski_group_configuration_of_pregeometry cl hc ∅ hco
      (· + ·) (fun u v => v - u) (· - ·) Set.univ Filter.univ_mem
      (fun b' _ => htend_add b')
      (fun b' _ => by simpa only [sub_eq_add_neg, add_comm] using htend_add (-b'))
      (fun b' _ => Eventually.of_forall fun a' => by simp)
      (fun b' _ => Eventually.of_forall fun a' => by simp)
      (fun b' _ => Eventually.of_forall fun a' => by simp)
      act (· - ·)
      (fun b' a' => hadd_alg b' a')
      (fun b' c' => by simpa only [Set.pair_comm] using hsub_alg c' b') hsub_alg
      (fun a' x' => hadd_alg a' x')
      (fun a' y' => by simpa only [Set.pair_comm] using hsub_alg y' a') hsub_alg
      (fun a' _ => Eventually.of_forall fun x' => by simp [act])
      (fun b' _ => Eventually.of_forall fun a' => by
        rw [← GermEquiv.mk_comp, GermEquiv.mk_eq_iff]
        exact Eventually.of_forall fun x' => add_assoc b' a' x')
  exact ⟨a, b, x, hind⟩

end NonVacuity

end PaperLib.ModelTheory.Geometric.HrushovskiGroupConfig
