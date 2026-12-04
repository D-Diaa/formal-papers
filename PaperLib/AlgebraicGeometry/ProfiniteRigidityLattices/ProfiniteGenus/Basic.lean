module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

import PaperLib.GroupTheory.Quotient.Hopfian
import TauCeti.Topology.Algebra.Group.Profinite.Completion

/-!
# Profinite Equivalence, the Profinite Genus, and Finite-Group Rigidity

This module develops profinite isomorphism (`Group.ProfinitelyIsomorphic`), equality of finite
quotient spectra (`Group.SameFiniteQuotients`), and the profinite genus (`Group.InProfiniteGenus`)
of abstract groups on top of `ProfiniteGrp.ProfiniteCompletion` and
`TauCeti.Topology.Algebra.Group.Profinite.Completion`.

We establish the Dixon–Formanek–Poland–Ribes equivalence between profinite isomorphism and having
the same finite quotients under one-sided finite generation, construct the canonical bijection
`(G →* Q) ≃ (H →* Q)` into any finite group `Q` induced by an isomorphism of profinite completions,
and prove that finite groups are profinitely rigid among residually finite groups.

## Main declarations

- `Group.SameFiniteQuotients`, `Group.ProfinitelyIsomorphic`, `Group.InProfiniteGenus`: finite
  quotient equivalence, profinite isomorphism, and membership in the profinite genus.
- `Group.ProfinitelyIsomorphic.sameFiniteQuotients`,
  `Group.profinitelyIsomorphic_iff_sameFiniteQuotients`: Dixon–Formanek–Poland–Ribes equivalence.
- `Group.homFiniteEquivOfCompletionEquiv`, `Group.ProfinitelyIsomorphic.natCard_monoidHom_eq`:
  bijection `(G →* Q) ≃ (H →* Q)` into finite groups `Q` and equality of homomorphism counts.
- `Group.ProfinitelyIsomorphic.finite_of_residuallyFinite`,
  `Group.ProfinitelyIsomorphic.nonempty_mulEquiv_of_finite`: profinite rigidity of finite groups.
-/

public section

open CategoryTheory

namespace Group

universe u v w

section Defs

/-- Two groups `G` and `H` in the same universe have the **same finite quotients** if every finite
group `Q` in that universe occurs as a surjective homomorphic image of `G` if and only if it
occurs as a surjective homomorphic image of `H`. -/
def SameFiniteQuotients (G H : Type u) [Group G] [Group H] : Prop :=
  ∀ (Q : Type u) [Group Q] [Finite Q],
    (∃ f : G →* Q, Function.Surjective f) ↔ (∃ f : H →* Q, Function.Surjective f)

/-- Definitional unfolding of `Group.SameFiniteQuotients`. -/
lemma sameFiniteQuotients_def (G H : Type u) [Group G] [Group H] : SameFiniteQuotients G H =
      (∀ (Q : Type u) [Group Q] [Finite Q],
        (∃ f : G →* Q, Function.Surjective f) ↔ (∃ f : H →* Q, Function.Surjective f)) := by rfl

/-- Logical characterization of `Group.SameFiniteQuotients`. -/
@[grind =]
theorem sameFiniteQuotients_iff {G H : Type u} [Group G] [Group H] : SameFiniteQuotients G H ↔
      ∀ (Q : Type u) [Group Q] [Finite Q],
        (∃ f : G →* Q, Function.Surjective f) ↔ (∃ f : H →* Q, Function.Surjective f) := by rfl

/-- Having the same finite quotients is reflexive. -/
@[refl]
theorem SameFiniteQuotients.refl (G : Type u) [Group G] : SameFiniteQuotients G G :=
  fun _ _ _ ↦ Iff.rfl

/-- Having the same finite quotients is symmetric. -/
@[symm]
theorem SameFiniteQuotients.symm {G H : Type u} [Group G] [Group H]
    (h : SameFiniteQuotients G H) : SameFiniteQuotients H G := fun Q _ _ ↦ (h Q).symm

/-- Symmetry equivalence for `Group.SameFiniteQuotients`. -/
theorem sameFiniteQuotients_comm {G H : Type u} [Group G] [Group H] :
    SameFiniteQuotients G H ↔ SameFiniteQuotients H G :=
  ⟨SameFiniteQuotients.symm, SameFiniteQuotients.symm⟩

/-- Having the same finite quotients is transitive. -/
@[trans]
theorem SameFiniteQuotients.trans {G H K : Type u} [Group G] [Group H] [Group K]
    (hGH : SameFiniteQuotients G H) (hHK : SameFiniteQuotients H K) :
    SameFiniteQuotients G K := fun Q _ _ ↦ (hGH Q).trans (hHK Q)

/-- Isomorphic groups in the same universe have the same finite quotients. -/
theorem _root_.MulEquiv.sameFiniteQuotients {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    SameFiniteQuotients G H := fun _ _ _ ↦
  ⟨fun ⟨f, hf⟩ ↦ ⟨f.comp e.symm.toMonoidHom, hf.comp e.symm.surjective⟩,
   fun ⟨g, hg⟩ ↦ ⟨g.comp e.toMonoidHom, hg.comp e.surjective⟩⟩

/-- Having the same finite quotients is invariant under group isomorphisms on both sides. -/
theorem sameFiniteQuotients_congr {G G' H H' : Type u} [Group G] [Group G'] [Group H] [Group H']
    (eG : G ≃* G') (eH : H ≃* H') :
    SameFiniteQuotients G H ↔ SameFiniteQuotients G' H' :=
  ⟨fun h ↦ eG.symm.sameFiniteQuotients.trans (h.trans eH.sameFiniteQuotients),
   fun h ↦ eG.sameFiniteQuotients.trans (h.trans eH.symm.sameFiniteQuotients)⟩

/-- Two groups `G` and `H` are **profinitely isomorphic** if their profinite completions are
topologically isomorphic as topological groups. -/
def ProfinitelyIsomorphic (G : Type u) (H : Type v) [Group G] [Group H] : Prop :=
  Nonempty (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
    ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H))

/-- Definitional unfolding of `Group.ProfinitelyIsomorphic`. -/
lemma profinitelyIsomorphic_def (G : Type u) (H : Type v) [Group G] [Group H] :
    ProfinitelyIsomorphic G H =
      Nonempty (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
        ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H)) := by rfl

/-- Logical characterization of `Group.ProfinitelyIsomorphic`. -/
@[grind =]
theorem profinitelyIsomorphic_iff {G : Type u} {H : Type v} [Group G] [Group H] :
    ProfinitelyIsomorphic G H ↔
      Nonempty (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
        ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H)) := by rfl

/-- Profinite isomorphism is reflexive. -/
@[refl]
theorem ProfinitelyIsomorphic.refl (G : Type u) [Group G] : ProfinitelyIsomorphic G G :=
  ⟨ContinuousMulEquiv.refl _⟩

/-- Profinite isomorphism is symmetric. -/
@[symm]
theorem ProfinitelyIsomorphic.symm {G : Type u} {H : Type v} [Group G] [Group H]
    (h : ProfinitelyIsomorphic G H) : ProfinitelyIsomorphic H G :=
  let ⟨e⟩ := profinitelyIsomorphic_iff.mp h
  profinitelyIsomorphic_iff.mpr ⟨e.symm⟩

/-- Symmetry equivalence for `Group.ProfinitelyIsomorphic`. -/
theorem profinitelyIsomorphic_comm {G : Type u} {H : Type v} [Group G] [Group H] :
    ProfinitelyIsomorphic G H ↔ ProfinitelyIsomorphic H G :=
  ⟨ProfinitelyIsomorphic.symm, ProfinitelyIsomorphic.symm⟩

/-- Profinite isomorphism is transitive across arbitrary universes. -/
@[trans]
theorem ProfinitelyIsomorphic.trans {G : Type u} {H : Type v} {K : Type w}
    [Group G] [Group H] [Group K]
    (hGH : ProfinitelyIsomorphic G H) (hHK : ProfinitelyIsomorphic H K) :
    ProfinitelyIsomorphic G K :=
  let ⟨eGH⟩ := profinitelyIsomorphic_iff.mp hGH
  let ⟨eHK⟩ := profinitelyIsomorphic_iff.mp hHK
  profinitelyIsomorphic_iff.mpr ⟨eGH.trans eHK⟩

private noncomputable def completionMapOfMulEquiv {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) :
    ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) →ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H) :=
  (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G _).symm
    ((TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv H _ (ContinuousMonoidHom.id _)).comp
      e.toMonoidHom)

private lemma completionMapOfMulEquiv_comp_symm {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) :
    (completionMapOfMulEquiv e.symm).comp (completionMapOfMulEquiv e) =
      ContinuousMonoidHom.id _ := by
  refine TauCeti.ProfiniteCompletion.continuousMonoidHom_ext G fun g ↦ ?_
  change completionMapOfMulEquiv e.symm
      (completionMapOfMulEquiv e (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g)) =
    ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g
  simp [completionMapOfMulEquiv]

private noncomputable def completionContinuousMulEquivOfMulEquiv
    {G : Type u} {H : Type v} [Group G] [Group H] (e : G ≃* H) :
    ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H) where
  toFun := completionMapOfMulEquiv e
  invFun := completionMapOfMulEquiv e.symm
  left_inv x := DFunLike.congr_fun (completionMapOfMulEquiv_comp_symm e) x
  right_inv y := DFunLike.congr_fun (completionMapOfMulEquiv_comp_symm e.symm) y
  map_mul' := (completionMapOfMulEquiv e).map_mul'
  continuous_toFun := (completionMapOfMulEquiv e).continuous
  continuous_invFun := (completionMapOfMulEquiv e.symm).continuous

/-- Isomorphic groups are profinitely isomorphic. -/
theorem _root_.MulEquiv.profinitelyIsomorphic {G : Type u} {H : Type v} [Group G] [Group H]
    (e : G ≃* H) : ProfinitelyIsomorphic G H := ⟨completionContinuousMulEquivOfMulEquiv e⟩

/-- Profinite isomorphism is invariant under group isomorphisms on both sides. -/
theorem profinitelyIsomorphic_congr {G : Type u} {G' : Type v} {H : Type w} {H' : Type*}
    [Group G] [Group G'] [Group H] [Group H'] (eG : G ≃* G') (eH : H ≃* H') :
    ProfinitelyIsomorphic G H ↔ ProfinitelyIsomorphic G' H' :=
  ⟨fun h ↦ eG.symm.profinitelyIsomorphic.trans (h.trans eH.profinitelyIsomorphic),
   fun h ↦ eG.profinitelyIsomorphic.trans (h.trans eH.symm.profinitelyIsomorphic)⟩

/-- A group `H` lies in the **profinite genus** of `G` if `H` is finitely generated, residually
finite, and profinitely isomorphic to `G`. -/
def InProfiniteGenus (G H : Type u) [Group G] [Group H] : Prop :=
  Group.FG H ∧ Group.ResiduallyFinite H ∧ ProfinitelyIsomorphic G H

/-- Definitional unfolding of `Group.InProfiniteGenus`. -/
lemma inProfiniteGenus_def (G H : Type u) [Group G] [Group H] :
    InProfiniteGenus G H = (Group.FG H ∧ Group.ResiduallyFinite H ∧ ProfinitelyIsomorphic G H) := by
  rfl

/-- Logical characterization of `Group.InProfiniteGenus`. -/
@[grind =]
theorem inProfiniteGenus_iff {G H : Type u} [Group G] [Group H] :
    InProfiniteGenus G H ↔ Group.FG H ∧ Group.ResiduallyFinite H ∧ ProfinitelyIsomorphic G H := by
  rfl

/-- A member of the profinite genus of `G` is finitely generated. -/
theorem InProfiniteGenus.fg {G H : Type u} [Group G] [Group H] (h : InProfiniteGenus G H) :
    Group.FG H := h.1

/-- A member of the profinite genus of `G` is residually finite. -/
theorem InProfiniteGenus.residuallyFinite {G H : Type u} [Group G] [Group H]
    (h : InProfiniteGenus G H) : Group.ResiduallyFinite H := h.2.1

/-- A member of the profinite genus of `G` is profinitely isomorphic to `G`. -/
theorem InProfiniteGenus.profinitelyIsomorphic {G H : Type u} [Group G] [Group H]
    (h : InProfiniteGenus G H) : ProfinitelyIsomorphic G H := h.2.2

/-- Every finitely generated residually finite group lies in its own profinite genus. -/
theorem inProfiniteGenus_self (G : Type u) [Group G] [Group.FG G] [Group.ResiduallyFinite G] :
    InProfiniteGenus G G := ⟨‹_›, ‹_›, .refl G⟩

/-- Symmetry of `Group.InProfiniteGenus` when the reference group `G` is finitely generated and
residually finite. -/
theorem InProfiniteGenus.symm {G H : Type u} [Group G] [Group H] [Group.FG G]
    [Group.ResiduallyFinite G] (h : InProfiniteGenus G H) : InProfiniteGenus H G :=
  ⟨‹_›, ‹_›, h.profinitelyIsomorphic.symm⟩

/-- Transitivity of `Group.InProfiniteGenus`. -/
@[trans]
theorem InProfiniteGenus.trans {G H K : Type u} [Group G] [Group H] [Group K]
    (hGH : InProfiniteGenus G H) (hHK : InProfiniteGenus H K) : InProfiniteGenus G K :=
  ⟨hHK.fg, hHK.residuallyFinite, hGH.profinitelyIsomorphic.trans hHK.profinitelyIsomorphic⟩

/-- If `G` is finitely generated and residually finite, any group `H` isomorphic to `G` in the
same universe lies in the profinite genus of `G`. -/
theorem _root_.MulEquiv.inProfiniteGenus {G H : Type u} [Group G] [Group H] [Group.FG G]
    [Group.ResiduallyFinite G] (e : G ≃* H) : InProfiniteGenus G H :=
  ⟨(isMulFG_congr e).mp ‹_›, e.residuallyFinite_iff.mp ‹_›, e.profinitelyIsomorphic⟩

/-- Membership in the profinite genus is invariant under group isomorphisms on both arguments. -/
theorem inProfiniteGenus_congr {G G' H H' : Type u} [Group G] [Group G'] [Group H] [Group H']
    (eG : G ≃* G') (eH : H ≃* H') :
    InProfiniteGenus G H ↔ InProfiniteGenus G' H' := by
  have hfg : Group.FG H ↔ Group.FG H' := isMulFG_congr eH
  rw [inProfiniteGenus_iff, inProfiniteGenus_iff, hfg,
    eH.residuallyFinite_iff, profinitelyIsomorphic_congr eG eH]

end Defs

section FiniteQuotientSpectrum

/-- **Profinitely isomorphic groups have the same finite quotients.** No finite-generation or
residual-finiteness assumption is needed on either group. -/
theorem ProfinitelyIsomorphic.sameFiniteQuotients {G H : Type u} [Group G] [Group H]
    (h : ProfinitelyIsomorphic G H) : SameFiniteQuotients G H := by
  obtain ⟨e⟩ := profinitelyIsomorphic_iff.mp h
  refine sameFiniteQuotients_iff.mpr fun Q _ _ ↦ ?_
  rw [← TauCeti.ProfiniteCompletion.isFiniteContinuousQuotient_iff_exists_surjective,
    ← TauCeti.ProfiniteCompletion.isFiniteContinuousQuotient_iff_exists_surjective]
  exact TauCeti.isFiniteContinuousQuotient_congr_left e

/-- Every group in the profinite genus of `G` has the same finite quotients as `G`. -/
theorem InProfiniteGenus.sameFiniteQuotients {G H : Type u} [Group G] [Group H]
    (h : InProfiniteGenus G H) : SameFiniteQuotients G H :=
  h.profinitelyIsomorphic.sameFiniteQuotients

/-- **Dixon–Formanek–Poland–Ribes characterization.** When `G` is finitely generated, `G` and `H`
are profinitely isomorphic if and only if they have the same finite quotients (with no finiteness
assumption on `H`). -/
theorem profinitelyIsomorphic_iff_sameFiniteQuotients {G H : Type u} [Group G] [Group H]
    [Group.FG G] : ProfinitelyIsomorphic G H ↔ SameFiniteQuotients G H :=
  ⟨ProfinitelyIsomorphic.sameFiniteQuotients, fun h ↦
    profinitelyIsomorphic_iff.mpr
      (TauCeti.ProfiniteCompletion.nonempty_continuousMulEquiv_of_forall_exists_surjective_iff
        (sameFiniteQuotients_iff.mp h))⟩

/-- Symmetric one-sided form of `Group.profinitelyIsomorphic_iff_sameFiniteQuotients` when `H` is
finitely generated. -/
theorem profinitelyIsomorphic_iff_sameFiniteQuotients_of_fg_right {G H : Type u}
    [Group G] [Group H] [Group.FG H] : ProfinitelyIsomorphic G H ↔ SameFiniteQuotients G H := by
  rw [profinitelyIsomorphic_comm, profinitelyIsomorphic_iff_sameFiniteQuotients,
    sameFiniteQuotients_comm]

/-- Characterization of `Group.InProfiniteGenus` via `Group.SameFiniteQuotients`, requiring no
finiteness hypothesis on the reference group `G` because `Group.InProfiniteGenus G H` already
includes `Group.FG H`. -/
theorem inProfiniteGenus_iff_sameFiniteQuotients {G H : Type u} [Group G] [Group H] :
    InProfiniteGenus G H ↔ Group.FG H ∧ Group.ResiduallyFinite H ∧ SameFiniteQuotients G H := by
  rw [inProfiniteGenus_iff]
  exact and_congr_right fun hFG ↦ and_congr_right fun _ ↦
    @profinitelyIsomorphic_iff_sameFiniteQuotients_of_fg_right G H _ _ hFG

section HomFiniteEquiv

variable {G : Type u} {H : Type v} {Q : Type w} [Group G] [Group H] [Group Q] [Finite Q]

/-- **Bijection on homomorphisms into a finite group.** A topological group isomorphism between
the profinite completions of `G` and `H` induces a canonical bijection `(G →* Q) ≃ (H →* Q)` for
every finite group `Q` (in any universe), obtained by equipping `Q` with the discrete topology `⊥`
and transporting continuous homomorphisms out of the completions along `e.symm`. -/
noncomputable def homFiniteEquivOfCompletionEquiv
    (e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H)) :
    (G →* Q) ≃ (H →* Q) :=
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  let eG := TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G Q
  let eH := TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv H Q
  let eComp :
      (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) →ₜ* Q) ≃
        (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H) →ₜ* Q) :=
    { toFun := fun F ↦ F.comp (e.symm : _ →ₜ* _)
      invFun := fun F' ↦ F'.comp (e : _ →ₜ* _)
      left_inv := fun F ↦ by ext x; simp
      right_inv := fun F' ↦ by ext y; simp }
  eG.symm.trans (eComp.trans eH)

/-- The identity completion isomorphism induces the identity bijection on `(G →* Q)`. -/
@[simp]
theorem homFiniteEquivOfCompletionEquiv_refl : homFiniteEquivOfCompletionEquiv (Q := Q)
      (ContinuousMulEquiv.refl (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G))) =
      Equiv.refl (G →* Q) := by
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  ext f g
  simp only [homFiniteEquivOfCompletionEquiv, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.refl_apply]
  rw [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply]
  change ((TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G Q).symm f)
    (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g) = f g
  exact TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn G Q f g

/-- Inverting the completion isomorphism inverts `Group.homFiniteEquivOfCompletionEquiv`. -/
@[simp]
theorem homFiniteEquivOfCompletionEquiv_symm
    (e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H)) :
    (homFiniteEquivOfCompletionEquiv (Q := Q) e).symm =
      homFiniteEquivOfCompletionEquiv (Q := Q) e.symm := by rfl

/-- Applying the inverse of `Group.homFiniteEquivOfCompletionEquiv` applies the equivalence for
`e.symm`. -/
theorem homFiniteEquivOfCompletionEquiv_symm_apply
    (e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H))
    (g : H →* Q) :
    (homFiniteEquivOfCompletionEquiv (Q := Q) e).symm g =
      homFiniteEquivOfCompletionEquiv (Q := Q) e.symm g := by rfl

/-- Composing completion isomorphisms composes `Group.homFiniteEquivOfCompletionEquiv`. -/
@[simp]
theorem homFiniteEquivOfCompletionEquiv_trans {K : Type*} [Group K]
    (e₁ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H))
    (e₂ : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of K)) :
    homFiniteEquivOfCompletionEquiv (Q := Q) (e₁.trans e₂) =
      (homFiniteEquivOfCompletionEquiv (Q := Q) e₁).trans
        (homFiniteEquivOfCompletionEquiv (Q := Q) e₂) := by
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  ext f k
  simp only [homFiniteEquivOfCompletionEquiv, Equiv.trans_apply, Equiv.coe_fn_mk,
    Equiv.symm_apply_apply]
  congr 2

/-- `Group.homFiniteEquivOfCompletionEquiv` preserves the trivial homomorphism. -/
@[simp]
theorem homFiniteEquivOfCompletionEquiv_one
    (e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H)) :
    homFiniteEquivOfCompletionEquiv (Q := Q) e 1 = 1 := by
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have h1 : (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G Q).symm 1 = 1 := by
    apply (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G Q).injective
    rw [Equiv.apply_symm_apply]
    ext g
    simp
  ext h
  simp [homFiniteEquivOfCompletionEquiv, h1]

/-- Evaluation rule for `Group.homFiniteEquivOfCompletionEquiv` on elements `g : G` and `h : H`
whose canonical images in the profinite completions correspond under `e`. -/
theorem homFiniteEquivOfCompletionEquiv_apply_of_etaFn_eq
    (e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H))
    (f : G →* Q) {g : G} {h : H}
    (he : e (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) g) =
      ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) h) :
    homFiniteEquivOfCompletionEquiv e f h = f g := by
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  simp only [homFiniteEquivOfCompletionEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply]
  change ((TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G Q).symm f)
    (e.symm (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of H) h)) = f g
  rw [← he, e.symm_apply_apply,
    TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn]

private lemma surjective_homFiniteEquivOfCompletionEquiv_of_surjective
    (e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H))
    (f : G →* Q) (hf : Function.Surjective f) :
    Function.Surjective (homFiniteEquivOfCompletionEquiv e f) := by
  intro q
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  let F := (TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv G Q).symm f
  obtain ⟨a, rfl⟩ := hf q
  have hFa : F (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) a) = f a :=
    TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_symm_apply_etaFn G Q f a
  let x : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H) :=
    e (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) a)
  have hopen : IsOpen ((fun y ↦ F (e.symm y)) ⁻¹' {f a}) :=
    (isOpen_discrete ({f a} : Set Q)).preimage (F.continuous.comp e.symm.continuous)
  obtain ⟨_, hy, b, rfl⟩ :=
    (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of H)).inter_open_nonempty
      _ hopen ⟨x, by simp [x, hFa]⟩
  refine ⟨b, ?_⟩
  simp only [homFiniteEquivOfCompletionEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [TauCeti.ProfiniteCompletion.continuousMonoidHomEquiv_apply]
  exact hy

/-- `Group.homFiniteEquivOfCompletionEquiv` preserves and reflects surjectivity onto `Q`. -/
@[simp]
theorem surjective_homFiniteEquivOfCompletionEquiv_iff
    (e : ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G) ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H))
    (f : G →* Q) :
    Function.Surjective (homFiniteEquivOfCompletionEquiv e f) ↔ Function.Surjective f := by
  refine ⟨fun h ↦ ?_, surjective_homFiniteEquivOfCompletionEquiv_of_surjective e f⟩
  have h' := surjective_homFiniteEquivOfCompletionEquiv_of_surjective e.symm
    (homFiniteEquivOfCompletionEquiv e f) h
  rwa [← homFiniteEquivOfCompletionEquiv_symm_apply, Equiv.symm_apply_apply] at h'

end HomFiniteEquiv

/-- **Equality of homomorphism counts into finite groups.** If `G` and `H` are profinitely
isomorphic, then for every finite group `Q` (in any universe), `G` and `H` have the same number
of group homomorphisms into `Q`. -/
theorem ProfinitelyIsomorphic.natCard_monoidHom_eq {G : Type u} {H : Type v} [Group G] [Group H]
    (h : ProfinitelyIsomorphic G H) (Q : Type w) [Group Q] [Finite Q] :
    Nat.card (G →* Q) = Nat.card (H →* Q) := by
  obtain ⟨e⟩ := profinitelyIsomorphic_iff.mp h
  exact Nat.card_congr (homFiniteEquivOfCompletionEquiv e)

end FiniteQuotientSpectrum

section FiniteRigidity

/-- **Finiteness is a profinite invariant among residually finite groups.** If `G` is finite, `H`
is residually finite, and `G` is profinitely isomorphic to `H`, then `H` is finite. -/
theorem ProfinitelyIsomorphic.finite_of_residuallyFinite {G : Type u} {H : Type v}
    [Group G] [Group H] [Finite G] [Group.ResiduallyFinite H] (h : ProfinitelyIsomorphic G H) :
    Finite H := by
  obtain ⟨e⟩ := profinitelyIsomorphic_iff.mp h
  have : Finite (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)) :=
    Finite.of_surjective _ (TauCeti.ProfiniteCompletion.etaFn_bijective_of_finite G).2
  have : Finite (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of H)) :=
    Finite.of_equiv _ e.toEquiv
  exact Finite.of_injective _
    ((ProfiniteGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite (GrpCat.of H)).mpr ‹_›)

/-- **Profinite rigidity of finite groups.** If `G` is finite, `H` is residually finite, and `G`
and `H` are profinitely isomorphic, then `G` and `H` are isomorphic as abstract groups. -/
theorem ProfinitelyIsomorphic.nonempty_mulEquiv_of_finite {G : Type u} {H : Type v}
    [Group G] [Group H] [Finite G] [Group.ResiduallyFinite H] (h : ProfinitelyIsomorphic G H) :
    Nonempty (G ≃* H) := by
  have : Finite H := h.finite_of_residuallyFinite
  obtain ⟨e⟩ := profinitelyIsomorphic_iff.mp h
  let eG := MulEquiv.ofBijective (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of G)).hom
    (TauCeti.ProfiniteCompletion.etaFn_bijective_of_finite G)
  let eH := MulEquiv.ofBijective (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of H)).hom
    (TauCeti.ProfiniteCompletion.etaFn_bijective_of_finite H)
  exact ⟨eG.trans (e.toMulEquiv.trans eH.symm)⟩

/-- For a finite group `G` and a residually finite group `H`, profinite isomorphism is equivalent
to abstract group isomorphism. -/
theorem profinitelyIsomorphic_iff_nonempty_mulEquiv_of_finite {G : Type u} {H : Type v}
    [Group G] [Group H] [Finite G] [Group.ResiduallyFinite H] :
    ProfinitelyIsomorphic G H ↔ Nonempty (G ≃* H) :=
  ⟨ProfinitelyIsomorphic.nonempty_mulEquiv_of_finite, fun ⟨e⟩ ↦ e.profinitelyIsomorphic⟩

/-- Every group in the profinite genus of a finite group is finite. -/
theorem InProfiniteGenus.finite_of_finite {G H : Type u} [Group G] [Group H] [Finite G]
    (h : InProfiniteGenus G H) : Finite H := by
  have := h.residuallyFinite
  exact h.profinitelyIsomorphic.finite_of_residuallyFinite

/-- The profinite genus of a finite group `G` consists precisely of the groups in the same
universe that are isomorphic to `G`. -/
theorem inProfiniteGenus_iff_nonempty_mulEquiv_of_finite {G H : Type u} [Group G] [Group H]
    [Finite G] : InProfiniteGenus G H ↔ Nonempty (G ≃* H) :=
  ⟨fun h ↦ @ProfinitelyIsomorphic.nonempty_mulEquiv_of_finite G H _ _ _ h.residuallyFinite
    h.profinitelyIsomorphic, fun ⟨e⟩ ↦ e.inProfiniteGenus⟩

end FiniteRigidity

end Group

end
