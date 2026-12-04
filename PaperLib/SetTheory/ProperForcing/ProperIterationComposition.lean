module

public import PaperLib.SetTheory.ProperForcing.BooleanPosetCompletion
public import PaperLib.SetTheory.ProperForcing.BooleanQuotientIteration
public import PaperLib.SetTheory.ProperForcing.GenericConditionProper
public import PaperLib.SetTheory.IteratedProperForcing.ProperStage
public import PaperLib.SetTheory.IteratedProperForcing.Semiproper
import PaperLib.SetTheory.IteratedProperForcing.TwoStep.ChainCondition

/-!
# Properness Transfer, `ω₁`-Preservation, and Two-Step Proper Composition

This module develops properness transfer, stationary and `ω₁`-preservation, and closure of proper
forcing under two-step poset, Boolean, and Easton-style product iterations under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Forcing.PreservesOmegaOne`: Boolean-valued `ω₁`-preservation predicate.
- `PaperLib.Forcing.CohenThenOmegaClosed`, `PaperLib.Forcing.OmegaClosedThenCohenName`:
  separating two-step forcing posets combining `ccc` and `ω`-closed stages.

## Main results

1. **Properness of `ccc`, countably closed, and Boolean-equivalent posets**:
   - `PaperLib.Forcing.IsProperPoset.of_hasCCC`, `PaperLib.Forcing.IsProperPoset.of_isOmegaClosed`
   - `PaperLib.Forcing.IsCompleteEmbedding.isProperPoset`,
     `PaperLib.Forcing.IsDenseEmbedding.isProperPoset_iff`,
     `PaperLib.Forcing.IsBooleanCompletion.isProperPoset_iff`,
     `PaperLib.Forcing.isProperPoset_of_injective_completeLatticeHom`,
     `PaperLib.Forcing.isProperPoset_nonzeroRegularOpen_iff`
2. **Stationary preservation on `ω₁` and `ω₁`-non-collapse (`PreservesOmegaOne`)**:
   - `PaperLib.Forcing.IsProperPoset.preservesStationaryOmegaOne`,
     `PaperLib.Forcing.IsProperPoset.preserves_stationary_ordIio`
   - `PaperLib.Forcing.IsProperPoset.exists_omegaOne_bound`,
     `PaperLib.Forcing.IsProperPoset.preservesOmegaOne`,
     `PaperLib.Forcing.HasCCC.preservesOmegaOne`,
     `PaperLib.Forcing.IsOmegaClosed.preservesOmegaOne`
   - `PaperLib.Forcing.not_preservesOmegaOne_collapseOmegaOne`,
     `PaperLib.Forcing.not_preservesStationaryOmegaOne_collapseOmegaOne`
3. **Closure of properness under two-step poset, Boolean, and Easton-style product iterations**:
   - `PaperLib.Forcing.FiberedForcing.hasProperFiber_of_hasOmegaChainBounds`
   - `PaperLib.Forcing.TwoStep.isProperPoset`,
     `PaperLib.Forcing.TwoStep.isProperPoset_of_hasOmegaChainBounds`,
     `PaperLib.Forcing.TwoStep.preservesOmegaOne`
   - `PaperLib.Forcing.BooleanTwoStep.isProperPoset`,
     `PaperLib.Forcing.BooleanTwoStep.isProperPoset_of_hasOmegaChainBounds`
   - `PaperLib.Forcing.exists_countable_predense_prod_of_hasCCC_isOmegaClosed`,
     `PaperLib.Forcing.IsProperPoset.prod_of_hasCCC_isOmegaClosed`,
     `PaperLib.Forcing.TwoStep.isProperPoset_const_of_hasCCC_isOmegaClosed`
   - `PaperLib.Forcing.not_hasCCC_addPoset_aleph_one_nat_bool`

## References

- J. E. Baumgartner, *Applications of the Proper Forcing Axiom*, Handbook of Set-Theoretic
  Topology, North-Holland, 1984. DOI: `10.1016/b978-0-444-86580-9.50024-0`.
- S. Shelah, *Proper and Improper Forcing*, 2nd ed., Springer, 1998, Ch. III.
  DOI: `10.1007/978-3-662-12831-2`.
- T. Jech, *Set Theory*, 3rd millennium ed., Springer, 2003, Ch. 31.
  DOI: `10.1007/3-540-44761-x`.
-/

public section

open scoped Cardinal

open Forcing

universe u v

namespace PaperLib.Forcing

/-! ### Part 1: Properness of `ccc`, countably closed, and Boolean-equivalent posets -/

section ProperTransfer

/-- Every forcing preorder with the countable chain condition is proper. -/
theorem IsProperPoset.of_hasCCC {P : Type u} [Preorder P] [hP : HasCCC P] :
    IsProperPoset P :=
  hP.isProper

/-- Every `ω`-closed forcing preorder is proper. -/
theorem IsProperPoset.of_isOmegaClosed {P : Type u} [Preorder P] [hP : IsOmegaClosed P] :
    IsProperPoset P :=
  hP.isProper

/-- Properness descends along every complete embedding `i : P → Q`. -/
theorem IsCompleteEmbedding.isProperPoset {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] {i : P → Q} (hi : IsCompleteEmbedding i)
    [IsProperPoset Q] : IsProperPoset P :=
  hi.isProper

/-- Properness is invariant under dense embeddings `i : P → Q`. -/
theorem IsDenseEmbedding.isProperPoset_iff {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] {i : P → Q} (hd : IsDenseEmbedding i) :
    IsProperPoset P ↔ IsProperPoset Q :=
  hd.isProper_iff

/-- A forcing preorder `P` is proper if and only if the nonzero forcing poset `{b : B // b ≠ ⊥}`
of any Boolean completion `e : P → B` is proper. -/
theorem IsBooleanCompletion.isProperPoset_iff {P : Type u} [Preorder P]
    {B : Type v} [CompleteBooleanAlgebra B] {e : P → B} (he : IsBooleanCompletion e) :
    IsProperPoset P ↔ IsProperPoset {b : B // b ≠ ⊥} :=
  IsDenseEmbedding.isProperPoset_iff he.isDenseEmbedding_toNonzero

/-- Properness of nonzero complete Boolean forcing posets descends along every injective
complete Boolean algebra homomorphism `i : CompleteLatticeHom B₁ B₂`. -/
theorem isProperPoset_of_injective_completeLatticeHom {B₁ : Type u} {B₂ : Type v}
    [CompleteBooleanAlgebra B₁] [CompleteBooleanAlgebra B₂]
    {i : CompleteLatticeHom B₁ B₂} (hi : Function.Injective i)
    [IsProperPoset {b : B₂ // b ≠ ⊥}] :
    IsProperPoset {a : B₁ // a ≠ ⊥} :=
  IsCompleteEmbedding.isProperPoset (i.isCompleteEmbedding_toNonzero hi)

/-- `NonzeroRegularOpen P` is proper if and only if `P` is proper. -/
theorem isProperPoset_nonzeroRegularOpen_iff {P : Type u} [Preorder P] :
    IsProperPoset (NonzeroRegularOpen P) ↔ IsProperPoset P :=
  isProper_nonzeroRegularOpen_iff

end ProperTransfer

/-! ### Part 2: Stationary preservation on `ω₁` and `ω₁`-non-collapse (`PreservesOmegaOne`) -/

section StationaryAndOmegaOne

/-- Every proper forcing preorder preserves stationary subsets of `ω₁`. -/
theorem IsProperPoset.preservesStationaryOmegaOne {P : Type u} [Preorder P] [IsProperPoset P] :
    PreservesStationaryOmegaOne P :=
  IsProper.preservesStationaryOmegaOne

/-- Every proper forcing preorder preserves stationary subsets `S ⊆ ω₁` against Boolean clubs on
`[ω₁]^{≤ ℵ₀}` via the initial-segment embedding `PaperLib.Set.CountableSubset.ordIio`. -/
theorem IsProperPoset.preserves_stationary_ordIio {P : Type u} [Preorder P] [IsProperPoset P]
    {S : Set (Set.Iio (Ordinal.omega 1 : Ordinal.{v}))} (hS : _root_.IsStationary S)
    (Φ : (Set.Iio (Ordinal.omega 1 : Ordinal.{v}) → RegularOpenAlgebra P) →
      RegularOpenAlgebra P)
    (hΦ : IsBooleanClub Φ) (p : P) :
    ∃ q ≤ p, ∃ α ∈ S,
      toRegularOpen q ≤
        Φ (bvCheckSet (RegularOpenAlgebra P)
          (PaperLib.Set.CountableSubset.ordIio α : Set _)) := by
  have hImg : _root_.Set.CountableSubset.IsStationary
      (PaperLib.Set.CountableSubset.ordIio '' S) :=
    PaperLib.Set.CountableSubset.isStationary_image_ordIio_iff.mpr hS
  obtain ⟨q, hqp, _, ⟨α, hαS, rfl⟩, hle⟩ :=
    IsProper.preserves_stationary_univ (Set.Iio (Ordinal.omega 1 : Ordinal.{v}))
      (PaperLib.Set.CountableSubset.ordIio '' S) hImg Φ hΦ p
  exact ⟨q, hqp, α, hαS, hle⟩

/-- **Boolean-valued `ω₁`-preservation**: a forcing preorder `P` preserves `ω₁` if no Boolean
function `u : ℕ → ω₁ → RO(P)` (pairwise disjoint in the second coordinate and total at each
`n : ℕ`) has nonzero truth value `⨅ α, ⨆ n, u n α` of surjectivity onto `ω₁`. -/
def PreservesOmegaOne (P : Type u) [Preorder P] : Prop :=
  ∀ u : ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → RegularOpenAlgebra P,
    (∀ (n : ℕ) ⦃α β : Set.Iio (Ordinal.omega 1 : Ordinal.{u})⦄,
      α ≠ β → u n α ⊓ u n β = ⊥) →
    (∀ n : ℕ, ⨆ α, u n α = ⊤) →
    ⨅ α, ⨆ n, u n α = ⊥

/-- Definitional equation for `PreservesOmegaOne`. -/
theorem preservesOmegaOne_def (P : Type u) [Preorder P] :
    PreservesOmegaOne P =
      (∀ u : ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → RegularOpenAlgebra P,
        (∀ (n : ℕ) ⦃α β : Set.Iio (Ordinal.omega 1 : Ordinal.{u})⦄,
          α ≠ β → u n α ⊓ u n β = ⊥) →
        (∀ n : ℕ, ⨆ α, u n α = ⊤) →
        ⨅ α, ⨆ n, u n α = ⊥) := by rfl

/-- Characterization of `PreservesOmegaOne`. -/
@[grind =]
theorem preservesOmegaOne_iff {P : Type u} [Preorder P] :
    PreservesOmegaOne P ↔
      ∀ u : ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → RegularOpenAlgebra P,
        (∀ (n : ℕ) ⦃α β : Set.Iio (Ordinal.omega 1 : Ordinal.{u})⦄,
          α ≠ β → u n α ⊓ u n β = ⊥) →
        (∀ n : ℕ, ⨆ α, u n α = ⊤) →
        ⨅ α, ⨆ n, u n α = ⊥ := by rfl

/-- **Countable-Ordinal Bounding for Proper Forcing**: in any proper forcing preorder `P`, every
persistent, single-valued, densely deciding relation `R : P → ℕ → ω₁ → Prop` is bounded strictly
below some countable ordinal `β < ω₁` beneath a strengthening `q ≤ p` of any `p : P`. -/
theorem IsProperPoset.exists_omegaOne_bound {P : Type u} [Preorder P] [IsProperPoset P]
    (R : P → ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{v}) → Prop)
    (hpersist : ∀ {p q : P} {n : ℕ} {α : Set.Iio (Ordinal.omega 1 : Ordinal.{v})},
      q ≤ p → R p n α → R q n α)
    (hsingle : ∀ ⦃p₁ p₂ : P⦄ ⦃n : ℕ⦄ ⦃α₁ α₂ : Set.Iio (Ordinal.omega 1 : Ordinal.{v})⦄,
      R p₁ n α₁ → R p₂ n α₂ → α₁ ≠ α₂ → ¬ Compat p₁ p₂)
    (hdense : ∀ (n : ℕ) (p : P), ∃ q ≤ p, ∃ α, R q n α)
    (p : P) :
    ∃ q ≤ p, ∃ β : Set.Iio (Ordinal.omega 1 : Ordinal.{v}),
      ∀ (n : ℕ) (r : P), r ≤ q →
        ∀ (α : Set.Iio (Ordinal.omega 1 : Ordinal.{v})), R r n α → α.1 < β.1 := by
  obtain ⟨q, hqp, A, hcov⟩ := IsProper.exists_countableSubset_covering
    (fun n r α ↦ R r n α) (fun _ _ _ _ hle hR ↦ hpersist hle hR) hdense p
  obtain ⟨_, ⟨β, rfl⟩, hA_le⟩ := PaperLib.Set.CountableSubset.isClub_range_ordIio.isCofinal A
  refine ⟨q, hqp, β, fun n r hrq α hRr ↦ ?_⟩
  obtain ⟨s, hsr, α', hα'A, hRs⟩ := hcov n r hrq
  have hα_eq : α = α' := by
    by_contra hne
    exact hsingle hRr hRs hne (compat_iff.mpr ⟨s, hsr, le_rfl⟩)
  subst hα_eq
  exact Subtype.coe_lt_coe.mpr (PaperLib.Set.CountableSubset.mem_ordIio_iff.mp (hA_le hα'A))

/-- Every proper forcing preorder preserves `ω₁`. -/
theorem IsProperPoset.preservesOmegaOne {P : Type u} [Preorder P] [IsProperPoset P] :
    PreservesOmegaOne P := by
  rw [preservesOmegaOne_iff]
  intro u hdisj htot
  by_contra hne
  obtain ⟨p, hp⟩ := exists_toRegularOpen_le hne
  let R : P → ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Prop :=
    fun r n α ↦ toRegularOpen r ≤ u n α
  have hpersist : ∀ {r₁ r₂ : P} {n : ℕ} {α : Set.Iio (Ordinal.omega 1 : Ordinal.{u})},
      r₂ ≤ r₁ → R r₁ n α → R r₂ n α :=
    fun hle hR ↦ (toRegularOpen.monotone hle).trans hR
  have hsingle : ∀ ⦃p₁ p₂ : P⦄ ⦃n : ℕ⦄ ⦃α₁ α₂ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})⦄,
      R p₁ n α₁ → R p₂ n α₂ → α₁ ≠ α₂ → ¬ Compat p₁ p₂ := by
    intro p₁ p₂ n α₁ α₂ h₁ h₂ hα hc
    have hinf_ne : toRegularOpen p₁ ⊓ toRegularOpen p₂ ≠ ⊥ :=
      toRegularOpen_inf_ne_bot_iff.mpr hc
    have hinf_bot : toRegularOpen p₁ ⊓ toRegularOpen p₂ = ⊥ :=
      le_bot_iff.mp ((inf_le_inf h₁ h₂).trans_eq (hdisj n hα))
    exact hinf_ne hinf_bot
  have hdense : ∀ (n : ℕ) (r : P), ∃ q ≤ r, ∃ α, R q n α := by
    intro n r
    have hne_sup : toRegularOpen r ⊓ ⨆ α, u n α ≠ ⊥ := by
      rw [htot n, inf_top_eq]
      exact toRegularOpen_ne_bot r
    rw [inf_iSup_eq] at hne_sup
    have hex : ∃ α, toRegularOpen r ⊓ u n α ≠ ⊥ := by
      by_contra! hall
      exact hne_sup (iSup_eq_bot.mpr hall)
    obtain ⟨α, hα⟩ := hex
    obtain ⟨s, hs⟩ := exists_toRegularOpen_le hα
    have hcomp : Compat s r := toRegularOpen_le_iff.mp (hs.trans inf_le_left) s le_rfl
    obtain ⟨q, hqs, hqr⟩ := compat_iff.mp hcomp
    exact ⟨q, hqr, α, (toRegularOpen.monotone hqs).trans (hs.trans inf_le_right)⟩
  obtain ⟨q, hqp, β, hbound⟩ := IsProperPoset.exists_omegaOne_bound R hpersist hsingle hdense p
  have hq_le : toRegularOpen q ≤ ⨆ n, u n β :=
    ((toRegularOpen.monotone hqp).trans hp).trans (iInf_le _ β)
  have hne_q : toRegularOpen q ⊓ ⨆ n, u n β ≠ ⊥ := by
    rw [inf_eq_left.mpr hq_le]
    exact toRegularOpen_ne_bot q
  rw [inf_iSup_eq] at hne_q
  have hex_n : ∃ n, toRegularOpen q ⊓ u n β ≠ ⊥ := by
    by_contra! hall
    exact hne_q (iSup_eq_bot.mpr hall)
  obtain ⟨n, hn⟩ := hex_n
  obtain ⟨s, hs⟩ := exists_toRegularOpen_le hn
  have hcomp : Compat s q := toRegularOpen_le_iff.mp (hs.trans inf_le_left) s le_rfl
  obtain ⟨r, hrs, hrq⟩ := compat_iff.mp hcomp
  have hRr : R r n β := (toRegularOpen.monotone hrs).trans (hs.trans inf_le_right)
  exact lt_irrefl β.1 (hbound n r hrq β hRr)

/-- Every `ccc` forcing preorder preserves `ω₁`. -/
theorem HasCCC.preservesOmegaOne {P : Type u} [Preorder P] [HasCCC P] :
    PreservesOmegaOne P := by
  have : IsProperPoset P := IsProperPoset.of_hasCCC
  exact IsProperPoset.preservesOmegaOne

/-- Every `ω`-closed forcing preorder preserves `ω₁`. -/
theorem IsOmegaClosed.preservesOmegaOne {P : Type u} [Preorder P] [IsOmegaClosed P] :
    PreservesOmegaOne P := by
  have : IsProperPoset P := IsProperPoset.of_isOmegaClosed
  exact IsProperPoset.preservesOmegaOne

private lemma mem_range_lift_of_lt_omega_one
    (β : Set.Iio (Ordinal.omega 1 : Ordinal.{u + 1})) :
    β.1 ∈ Set.range (Ordinal.lift.{u + 1, u}) :=
  Ordinal.mem_range_lift_of_le (by
    rw [Ordinal.lift_omega, Ordinal.lift_one]
    exact β.2.le)

private noncomputable def liftOmegaOneOrderIsoLocal :
    Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ≃o
      Set.Iio (Ordinal.omega 1 : Ordinal.{u + 1}) where
  toFun α := ⟨Ordinal.lift.{u + 1, u} α.1, by
    have hlt := Ordinal.lift_lt.{u + 1, u}.mpr α.2
    rwa [Ordinal.lift_omega, Ordinal.lift_one] at hlt⟩
  invFun β :=
    ⟨(mem_range_lift_of_lt_omega_one β).choose, by
      have hlt : Ordinal.lift.{u + 1, u} (mem_range_lift_of_lt_omega_one β).choose <
          Ordinal.lift.{u + 1, u} (Ordinal.omega 1 : Ordinal.{u}) := by
        rw [(mem_range_lift_of_lt_omega_one β).choose_spec, Ordinal.lift_omega, Ordinal.lift_one]
        exact β.2
      exact Ordinal.lift_lt.mp hlt⟩
  left_inv α := by
    apply Subtype.ext
    exact Ordinal.lift_inj.mp (mem_range_lift_of_lt_omega_one _).choose_spec
  right_inv β := by
    apply Subtype.ext
    exact (mem_range_lift_of_lt_omega_one β).choose_spec
  map_rel_iff' := Ordinal.lift_le

/-- The countable Lévy collapse `Col(ω, ω₁)` does **not** preserve `ω₁`. -/
theorem not_preservesOmegaOne_collapseOmegaOne :
    ¬ PreservesOmegaOne CollapseOmegaOne.{u} := by
  intro hpres
  have hlim : Order.IsSuccLimit (Ordinal.omega 1 : Ordinal.{u}) :=
    (Cardinal.ord_aleph 1) ▸ Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
  have : Nonempty (Set.Iio (Ordinal.omega 1 : Ordinal.{u})) := ⟨⟨0, hlim.bot_lt⟩⟩
  let e := liftOmegaOneOrderIsoLocal.{u}
  let s : ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → CollapseOmegaOne.{u} :=
    fun n x ↦ AddPoset.single Cardinal.one_lt_aleph0 n x
  let u : ℕ → Set.Iio (Ordinal.omega 1 : Ordinal.{u + 1}) →
      RegularOpenAlgebra CollapseOmegaOne.{u} :=
    fun n α ↦ toRegularOpen (s n (e.symm α))
  have hdisj : ∀ (n : ℕ) ⦃α β : Set.Iio (Ordinal.omega 1 : Ordinal.{u + 1})⦄,
      α ≠ β → u n α ⊓ u n β = ⊥ := by
    intro n α β hne
    by_contra hbot
    have hcomp : Compat (s n (e.symm α)) (s n (e.symm β)) :=
      toRegularOpen_inf_ne_bot_iff.mp hbot
    have hfn := fn_eq_of_compat hcomp n
      (AddPoset.mem_dom_single_self Cardinal.one_lt_aleph0 n (e.symm α))
      (AddPoset.mem_dom_single_self Cardinal.one_lt_aleph0 n (e.symm β))
    rw [AddPoset.fn_single_self, AddPoset.fn_single_self] at hfn
    exact hne (e.symm.injective hfn)
  have htot : ∀ n : ℕ, ⨆ α, u n α = ⊤ := fun n ↦ top_unique <| by
    rw [← biSup_toRegularOpen_eq_top_of_isDense
      (isDense_levyDomSet (X := Set.Iio (Ordinal.omega 1 : Ordinal.{u})) n)]
    refine iSup₂_le fun p hp ↦ ?_
    have hn : n ∈ p.toPFun.Dom := mem_levyDomSet_iff.mp hp
    let x := p.toPFun.fn n hn
    have hp_le : p ≤ s n x := (AddPoset.le_single_iff Cardinal.one_lt_aleph0).mpr
      (Part.get_mem hn)
    refine (toRegularOpen.monotone hp_le).trans ?_
    refine le_iSup_of_le (e x) ?_
    simp only [u, OrderIso.symm_apply_apply, le_rfl]
  have hsurj : (⨅ α, ⨆ n, u n α) = ⊤ := top_unique <| le_iInf fun α ↦ by
    rw [← biSup_toRegularOpen_eq_top_of_isDense (isDense_levyRangeSet (e.symm α))]
    refine iSup₂_le fun p hp ↦ ?_
    obtain ⟨n, hn, hfn⟩ := mem_levyRangeSet_iff.mp hp
    have hp_le : p ≤ s n (e.symm α) := (AddPoset.le_single_iff Cardinal.one_lt_aleph0).mpr
      (hfn ▸ Part.get_mem hn)
    exact (toRegularOpen.monotone hp_le).trans (le_iSup (fun m ↦ u m α) n)
  have hbot : (⊤ : RegularOpenAlgebra CollapseOmegaOne.{u}) = ⊥ :=
    hsurj.symm.trans (preservesOmegaOne_iff.mp hpres u hdisj htot)
  exact toRegularOpen_ne_bot (⊤ : CollapseOmegaOne.{u}) (le_bot_iff.mp (le_top.trans_eq hbot))

private noncomputable def levyCollapseToFinPartialFun {X : Type v} (p : LevyCollapse X) :
    Order.FinPartialFun ℕ X where
  toFun n :=
    @dite (Option X) (n ∈ p.toPFun.Dom) (Classical.propDecidable _)
      (fun h ↦ some (p.toPFun.fn n h)) (fun _ ↦ none)
  finite_dom := by
    have hfin : p.toPFun.Dom.Finite :=
      Cardinal.lt_aleph0_iff_set_finite.mp p.card_dom_lt
    refine hfin.subset fun n hn ↦ ?_
    by_contra hnot
    change ((@dite (Option X) (n ∈ p.toPFun.Dom) (Classical.propDecidable _)
      (fun h ↦ some (p.toPFun.fn n h)) (fun _ ↦ none)).isSome = true) at hn
    simp only [hnot, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true] at hn

private lemma levyCollapseToFinPartialFun_apply_eq_some_iff {X : Type v}
    (p : LevyCollapse X) (n : ℕ) (x : X) :
    (levyCollapseToFinPartialFun p).toFun n = some x ↔ x ∈ p.toPFun n := by
  dsimp only [levyCollapseToFinPartialFun]
  by_cases hn : n ∈ p.toPFun.Dom
  · simp only [hn, ↓reduceDIte, Option.some.injEq]
    exact ⟨fun h ↦ h ▸ Part.get_mem hn, fun hx ↦ Part.get_eq_of_mem hx hn⟩
  · simp only [hn, ↓reduceDIte, reduceCtorEq, false_iff]
    intro hx
    exact hn (Part.dom_iff_mem.mpr ⟨x, hx⟩)

private noncomputable def levyCollapseOrderIsoFinPartialFun (X : Type v) :
    LevyCollapse X ≃o Order.FinPartialFun ℕ X where
  toFun := levyCollapseToFinPartialFun
  invFun q :=
    { toPFun := (fun n ↦ ⟨(q.toFun n).isSome, fun h ↦ (q.toFun n).get h⟩ : ℕ →. X)
      card_dom_lt := Cardinal.lt_aleph0_iff_set_finite.mpr q.finite_dom }
  left_inv p := by
    apply AddPoset.ext
    funext n
    ext x
    change (∃ h : ((levyCollapseToFinPartialFun p).toFun n).isSome = true,
      ((levyCollapseToFinPartialFun p).toFun n).get h = x) ↔ x ∈ p.toPFun n
    rw [← levyCollapseToFinPartialFun_apply_eq_some_iff]
    cases (levyCollapseToFinPartialFun p).toFun n <;> simp
  right_inv q := by
    apply Order.FinPartialFun.ext
    funext n
    dsimp only [levyCollapseToFinPartialFun]
    cases hq : q.toFun n with
    | none =>
      have hnot : ¬ n ∈ ({k : ℕ | (q.toFun k).isSome = true} : Set ℕ) := by
        simp [hq]
      simp only [PFun.Dom, hnot, ↓reduceDIte]
    | some x =>
      have hmem : n ∈ ({k : ℕ | (q.toFun k).isSome = true} : Set ℕ) := by
        simp [hq]
      simp only [PFun.Dom, hmem, ↓reduceDIte, PFun.fn, hq, Option.get_some]
  map_rel_iff' {p q} := by
    change levyCollapseToFinPartialFun p ≤ levyCollapseToFinPartialFun q ↔ p ≤ q
    rw [Order.FinPartialFun.le_iff, AddPoset.le_iff_forall_mem]
    simp only [levyCollapseToFinPartialFun_apply_eq_some_iff]

private lemma preservesStationaryOmegaOne_of_orderIso {P Q : Type u} [Preorder P] [Preorder Q]
    (e : P ≃o Q) [hP : PreservesStationaryOmegaOne P] : PreservesStationaryOmegaOne Q where
  preserves_stationary S hS C hC q₀ := by
    let C' : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → Set P := fun α ↦ e ⁻¹' C α
    have hC' : IsForcingClubName C' := isForcingClubName_iff.mpr
      ⟨fun α _ _ hle hp ↦ hC.1 α (e.monotone hle) hp,
       fun α ↦ isDense_iff.mpr fun p ↦ by
         obtain ⟨q, hq, hqU⟩ := isDense_iff.mp (hC.2.1 α) (e p)
         obtain ⟨γ, hαγ, hqγ⟩ := Set.mem_iUnion₂.mp hqU
         exact ⟨e.symm q, e.symm_apply_le.mpr hq,
           Set.mem_iUnion₂.mpr ⟨γ, hαγ, by change e (e.symm q) ∈ C γ; simpa using hqγ⟩⟩,
       fun δ hδ p hdense ↦ isDenseBelow_iff.mpr fun r hrp ↦ by
         have hdenseQ : ∀ β < δ, IsDenseBelow (e p)
             (⋃ (γ : Set.Iio (Ordinal.omega 1 : Ordinal.{u})) (_ : β ≤ γ ∧ γ < δ), C γ) :=
           fun β hβδ u hue ↦ by
             obtain ⟨s, hsu, hsU⟩ := isDenseBelow_iff.mp (hdense β hβδ) (e.symm u)
               (e.symm_apply_le.mpr hue)
             obtain ⟨γ, hγ, hsγ⟩ := Set.mem_iUnion₂.mp hsU
             exact ⟨e s, e.le_symm_apply.mp hsu, Set.mem_iUnion₂.mpr ⟨γ, hγ, hsγ⟩⟩
         obtain ⟨u, hue, huC⟩ := isDenseBelow_iff.mp (hC.2.2 δ hδ (e p) hdenseQ)
           (e r) (e.monotone hrp)
         exact ⟨e.symm u, e.symm_apply_le.mpr hue,
           by change e (e.symm u) ∈ C δ; simpa using huC⟩⟩
    obtain ⟨p, hp, α, hαS, hpα⟩ := hP.preserves_stationary S hS C' hC' (e.symm q₀)
    exact ⟨e p, e.le_symm_apply.mp hp, α, hαS, hpα⟩

/-- The countable Lévy collapse `Col(ω, ω₁)` does **not** preserve stationary subsets of `ω₁`. -/
theorem not_preservesStationaryOmegaOne_collapseOmegaOne :
    ¬ PreservesStationaryOmegaOne CollapseOmegaOne.{u} := fun hpres ↦
  not_preservesStationaryOmegaOne_finPartialFun_nat_omega_one.{u}
    (@preservesStationaryOmegaOne_of_orderIso _ _ _ _
      (levyCollapseOrderIsoFinPartialFun (Set.Iio (Ordinal.omega 1 : Ordinal.{u}))) hpres)

end StationaryAndOmegaOne

/-! ### Part 3: Closure of properness under two-step, Boolean, and Easton-style iterations -/

section TwoStepProperComposition

/-- **Forced-`ω`-Closed Fiber Properness**: if a fibered forcing family `F : FiberedForcing P Q`
over `(P, ≤, ⊤)` satisfies `HasAntichainMixing` and `HasOmegaChainBounds`, then `F` has a proper
fiber (`F.HasProperFiber`). -/
theorem FiberedForcing.hasProperFiber_of_hasOmegaChainBounds
    {P : Type u} [Preorder P] [OrderTop P]
    {Q : P → Type v} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    {F : FiberedForcing P Q}
    (hmix : F.HasAntichainMixing) (hclosed : F.HasOmegaChainBounds) :
    F.HasProperFiber := by
  intro x₀
  have hstep : ∀ (E : DenseOpenSet (TwoStep F)) (y : Q ⊤),
      ∃ yNext : Q ⊤, yNext ≤ y ∧
        ∀ p₀ : P, ∃ r ≤ p₀, (⟨r, F.res le_top yNext⟩ : TwoStep F) ∈ E.1 := by
    intro E y
    let D : Set P :=
      {a : P | ∃ z : Q a, z ≤ F.res le_top y ∧ (⟨a, z⟩ : TwoStep F) ∈ E.1}
    have hD_dense : IsDense D := isDense_iff.mpr fun p₀ ↦ by
      obtain ⟨t, ht, htE⟩ := isDense_iff.mp E.2.1 ⟨p₀, F.res le_top y⟩
      obtain ⟨ht_fst, ht_snd⟩ := TwoStep.le_iff.mp ht
      rw [F.res_trans] at ht_snd
      exact ⟨t.fst, ht_fst, t.snd, ht_snd, htE⟩
    obtain ⟨A, hAD, hA_max⟩ := hD_dense.exists_maxAntichain_subset
    have hA_anti : IsAntichain Compat A := (isMaxAntichain_compat_iff.mp hA_max).1
    have hA_pre : IsPredense A := (isMaxAntichain_compat_iff.mp hA_max).2
    choose zWit hzWit_le hzWit_E using fun a : A ↦ hAD a.2
    obtain ⟨yNext, hyNext_le, hyNext_eq⟩ :=
      hmix ⊤ y A (fun _ _ ↦ le_top) hA_anti zWit hzWit_le
    refine ⟨yNext, hyNext_le, fun p₀ ↦ ?_⟩
    obtain ⟨a, haA, hcomp⟩ := isPredense_iff.mp hA_pre p₀
    obtain ⟨r, hrp₀, hra⟩ := compat_iff.mp hcomp
    have hle_a : (⟨r, F.res le_top yNext⟩ : TwoStep F) ≤ ⟨a, zWit ⟨a, haA⟩⟩ := by
      refine TwoStep.le_iff.mpr ⟨hra, ?_⟩
      rw [← F.res_trans hra le_top yNext]
      exact (F.res hra).monotone (hyNext_eq ⟨a, haA⟩).1
    exact ⟨r, hrp₀, E.2.2 hle_a (hzWit_E ⟨a, haA⟩)⟩
  choose nextY hnextY_le hnextY_dense using hstep
  let runSeq : ∀ n : ℕ, (Fin (n + 1) → DenseOpenSet (TwoStep F)) → Q ⊤ :=
    Nat.rec (fun hist ↦ nextY (hist 0) x₀) fun m prev hist ↦
      nextY (hist (Fin.last (m + 1))) (prev (fun j ↦ hist j.castSucc))
  let σ : F.FiberProperStrategy :=
    { move := fun n hist k ↦
        if k.1 = n then Set.CountableSubset.singleton (runSeq n hist) else ⊥ }
  refine ⟨σ, fun E ↦ ?_⟩
  let ySeq : ℕ → Q ⊤ := Nat.rec x₀ fun n yn ↦ nextY (E n) yn
  have hySeq_eq : ∀ n : ℕ, runSeq n (fun j : Fin (n + 1) ↦ E j.1) = ySeq (n + 1) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ihm =>
      change nextY (E (Fin.last (m + 1)).1) (runSeq m (fun j ↦ E j.castSucc.1)) = ySeq (m + 2)
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [ihm]
  have hySeq_step : ∀ n : ℕ, ySeq (n + 1) ≤ F.res (le_refl (⊤ : P)) (ySeq n) := fun n ↦ by
    rw [F.res_refl]
    exact hnextY_le (E n) (ySeq n)
  obtain ⟨yStar, hyStar_raw⟩ := hclosed (fun _ ↦ (⊤ : P)) (fun _ _ _ ↦ le_rfl) ⊤
    (fun _ ↦ le_rfl) ySeq hySeq_step
  have hyStar : ∀ n : ℕ, yStar ≤ ySeq n := fun n ↦ by
    simpa only [F.res_refl] using hyStar_raw n
  refine ⟨yStar, hyStar 0, fun k t ht ↦ ?_⟩
  obtain ⟨r, hrt, hrE⟩ := hnextY_dense (E k) (ySeq k) t.fst
  let t' : TwoStep F := ⟨r, F.res hrt t.snd⟩
  have ht't : t' ≤ t := TwoStep.le_iff.mpr ⟨hrt, le_rfl⟩
  have hmem : ySeq (k + 1) ∈ ⋃ (n : ℕ) (hnk : k ≤ n),
      (σ.move n (fun j : Fin (n + 1) ↦ E j.1) ⟨k, Nat.lt_succ_of_le hnk⟩ : Set (Q ⊤)) := by
    refine Set.mem_iUnion₂.mpr ⟨k, le_rfl, ?_⟩
    dsimp only [σ]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), hySeq_eq k]
    exact Set.CountableSubset.mem_singleton_iff.mpr rfl
  have ht'_le : t'.snd ≤ F.res le_top (ySeq (k + 1)) := by
    calc
      t'.snd = F.res hrt t.snd := rfl
      _ ≤ F.res hrt (F.res le_top yStar) := (F.res hrt).monotone ht
      _ = F.res le_top yStar := F.res_trans hrt le_top yStar
      _ ≤ F.res le_top (ySeq (k + 1)) := (F.res le_top).monotone (hyStar (k + 1))
  exact ⟨t', ht't, ySeq (k + 1), hmem, ht'_le, hrE⟩

/-- **Two-Step Properness Theorem**: if `P` is proper with top element and `F : FiberedForcing P Q`
satisfies `HasAntichainMixing` and `HasProperFiber`, then `TwoStep F` is proper. -/
theorem TwoStep.isProperPoset {P : Type u} [Preorder P] [OrderTop P] [IsProperPoset P]
    {Q : P → Type v} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    {F : FiberedForcing P Q}
    (hmix : F.HasAntichainMixing) (hfiber : F.HasProperFiber) :
    IsProperPoset (TwoStep F) :=
  TwoStep.isProper hmix hfiber

/-- **Two-Step Properness with Forced-`ω`-Closed Fiber**: if `P` is proper with top element and
`F : FiberedForcing P Q` satisfies `HasAntichainMixing` and `HasOmegaChainBounds`, then
`TwoStep F` is proper. -/
theorem TwoStep.isProperPoset_of_hasOmegaChainBounds
    {P : Type u} [Preorder P] [OrderTop P] [IsProperPoset P]
    {Q : P → Type v} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    {F : FiberedForcing P Q}
    (hmix : F.HasAntichainMixing) (hclosed : F.HasOmegaChainBounds) :
    IsProperPoset (TwoStep F) :=
  TwoStep.isProperPoset hmix (FiberedForcing.hasProperFiber_of_hasOmegaChainBounds hmix hclosed)

/-- Every proper two-step iteration `TwoStep F` preserves `ω₁`. -/
theorem TwoStep.preservesOmegaOne {P : Type u} [Preorder P] [OrderTop P] [IsProperPoset P]
    {Q : P → Type v} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    {F : FiberedForcing P Q}
    (hmix : F.HasAntichainMixing) (hfiber : F.HasProperFiber) :
    PreservesOmegaOne (TwoStep F) := by
  have : IsProperPoset (TwoStep F) := TwoStep.isProperPoset hmix hfiber
  exact IsProperPoset.preservesOmegaOne

/-- **Boolean Two-Step Properness Theorem**: if `{a : B // a ≠ ⊥}` is proper and
`F : FiberedForcing {a : B // a ≠ ⊥} Q` satisfies `HasAntichainMixing` and `HasProperFiber`, then
the nonzero Boolean two-step iteration `{u : BooleanTwoStep B F // u ≠ ⊥}` is proper. -/
theorem BooleanTwoStep.isProperPoset
    {B : Type u} [CompleteBooleanAlgebra B] [OrderTop {a : B // a ≠ ⊥}]
    [IsProperPoset {a : B // a ≠ ⊥}]
    {Q : {a : B // a ≠ ⊥} → Type v} [∀ a, Preorder (Q a)] [∀ a, OrderTop (Q a)]
    {F : FiberedForcing {a : B // a ≠ ⊥} Q}
    (hmix : F.HasAntichainMixing) (hfiber : F.HasProperFiber) :
    IsProperPoset {u : BooleanTwoStep B F // u ≠ ⊥} :=
  isProperPoset_nonzeroRegularOpen_iff.mpr (TwoStep.isProperPoset hmix hfiber)

/-- **Boolean Two-Step Properness with Forced-`ω`-Closed Fiber**: if `{a : B // a ≠ ⊥}` is proper
and `F : FiberedForcing {a : B // a ≠ ⊥} Q` satisfies `HasAntichainMixing` and
`HasOmegaChainBounds`, then `{u : BooleanTwoStep B F // u ≠ ⊥}` is proper. -/
theorem BooleanTwoStep.isProperPoset_of_hasOmegaChainBounds
    {B : Type u} [CompleteBooleanAlgebra B]
    [IsProperPoset {a : B // a ≠ ⊥}]
    {Q : {a : B // a ≠ ⊥} → Type v} [∀ a, Preorder (Q a)] [∀ a, OrderTop (Q a)]
    {F : FiberedForcing {a : B // a ≠ ⊥} Q}
    (hmix : F.HasAntichainMixing) (hclosed : F.HasOmegaChainBounds) :
    IsProperPoset {u : BooleanTwoStep B F // u ≠ ⊥} := by
  rcases subsingleton_or_nontrivial B with hsub | hnontriv
  · refine isProper_iff_forall_hasWinningProperStrategy.mpr fun u ↦ ?_
    have hbot : ∀ a : B, a = ⊥ := fun a ↦ Subsingleton.elim a ⊥
    have : IsEmpty {a : B // a ≠ ⊥} := ⟨fun a ↦ a.2 (hbot a.1)⟩
    have : IsEmpty (TwoStep F) := ⟨fun t ↦ IsEmpty.false t.fst⟩
    have hsubRO : Subsingleton (RegularOpenAlgebra (TwoStep F)) :=
      (isBooleanCompletion_toRegularOpen (TwoStep F)).subsingleton_of_isEmpty
    exact False.elim (u.2 (Subsingleton.elim u.1 ⊥))
  · let _ : OrderTop {a : B // a ≠ ⊥} :=
      { top := ⟨⊤, top_ne_bot⟩
        le_top := fun _ ↦ le_top }
    exact isProperPoset_nonzeroRegularOpen_iff.mpr
      (TwoStep.isProperPoset_of_hasOmegaChainBounds hmix hclosed)

private lemma not_countable_omegaOne_zero :
    ¬ Countable (Set.Iio (Ordinal.omega 1 : Ordinal.{0})) := by
  intro hcnt
  let univCS : Set.CountableSubset (Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :=
    ⟨Set.univ, Set.to_countable _⟩
  obtain ⟨_, ⟨α, rfl⟩, hle⟩ := PaperLib.Set.CountableSubset.isClub_range_ordIio.isCofinal univCS
  exact lt_irrefl α (PaperLib.Set.CountableSubset.mem_ordIio_iff.mp (hle (Set.mem_univ α)))

/-- **Easton-Style Countable Predense Reduction for `ccc × ω`-Closed Products**: if `P` satisfies
`HasCCC` and `R` is `ω`-closed, then for every `r₀ : R` and every dense open subset
`E : DenseOpenSet (P × R)`, there exist `r' ≤ r₀` and a countable predense subset `A ⊆ P` such
that `(a, r') ∈ E.1` for every `a ∈ A`. -/
theorem exists_countable_predense_prod_of_hasCCC_isOmegaClosed
    {P : Type u} [Preorder P] [HasCCC P]
    {R : Type v} [Preorder R] [IsOmegaClosed R]
    (r₀ : R) (E : DenseOpenSet (P × R)) :
    ∃ (r' : R) (_ : r' ≤ r₀) (A : Set P),
      A.Countable ∧ IsPredense A ∧ ∀ a ∈ A, (a, r') ∈ E.1 := by
  classical
  let Ω₁ : Type 1 := Set.Iio (Ordinal.omega 1 : Ordinal.{0})
  let step : ∀ α : Ω₁, (∀ β < α, R × Option P) → R × Option P := fun α rec ↦
    let rPre : R :=
      if h : ∃ r : R, r ≤ r₀ ∧ ∀ β (hβ : β < α), r ≤ (rec β hβ).1 then
        Classical.choose h
      else
        r₀
    if hq : ∃ q : P, ∀ β (hβ : β < α), ∀ p : P, (rec β hβ).2 = some p → ¬ Compat q p then
      let q := Classical.choose hq
      let hex := isDense_iff.mp E.2.1 (q, rPre)
      let t := Classical.choose hex
      (t.2, some t.1)
    else
      (rPre, none)
  let F : Ω₁ → R × Option P := WellFounded.fix wellFounded_lt step
  have hF_eq : ∀ α : Ω₁, F α = step α (fun β _ ↦ F β) :=
    fun α ↦ WellFounded.fix_eq wellFounded_lt step α
  have hInv : ∀ α : Ω₁,
      (F α).1 ≤ r₀ ∧
      (∀ β < α, (F α).1 ≤ (F β).1) ∧
      (∀ p : P, (F α).2 = some p →
        (p, (F α).1) ∈ E.1 ∧ ∀ β < α, ∀ p' : P, (F β).2 = some p' → ¬ Compat p p') := by
    intro α
    refine wellFounded_lt.induction (C := fun α : Ω₁ ↦
      (F α).1 ≤ r₀ ∧
      (∀ β < α, (F α).1 ≤ (F β).1) ∧
      (∀ p : P, (F α).2 = some p →
        (p, (F α).1) ∈ E.1 ∧ ∀ β < α, ∀ p' : P, (F β).2 = some p' → ¬ Compat p p')) α
      fun α ih ↦ ?_
    have hex_lb : ∃ r : R, r ≤ r₀ ∧ ∀ β (_ : β < α), r ≤ (F β).1 := by
      rcases (Set.Iio α : Set Ω₁).eq_empty_or_nonempty with hEmpty | hNe
      · refine ⟨r₀, le_rfl, fun β hβ ↦ ?_⟩
        exact False.elim (Set.eq_empty_iff_forall_notMem.mp hEmpty β hβ)
      · obtain ⟨e, he⟩ :=
          (PaperLib.Set.CountableSubset.countable_Iio_omegaOne α).exists_eq_range hNe
        have he_lt : ∀ n : ℕ, e n < α := fun n ↦ by
          have hm : e n ∈ {β : Ω₁ | β < α} := he ▸ Set.mem_range_self n
          exact hm
        let m : ℕ → Ω₁ := Nat.rec (e 0) fun n cur ↦ max cur (e (n + 1))
        have hm_mono : Monotone m := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
        have hm_lt : ∀ n : ℕ, m n < α := fun n ↦ by
          induction n with
          | zero => exact he_lt 0
          | succ n ihn => exact max_lt ihn (he_lt (n + 1))
        have he_le_m : ∀ n : ℕ, e n ≤ m n := fun n ↦ by
          cases n with
          | zero => exact le_rfl
          | succ n => exact le_max_right _ _
        have hF_anti : Antitone (fun n ↦ (F (m n)).1) := by
          intro i j hij
          dsimp only
          rcases eq_or_lt_of_le (hm_mono hij) with heq | hlt
          · rw [heq]
          · exact (ih (m j) (hm_lt j)).2.1 (m i) hlt
        obtain ⟨r, hr⟩ := IsOmegaClosed.exists_lowerBound_nat (fun n ↦ (F (m n)).1) hF_anti
        refine ⟨r, (hr 0).trans (ih (m 0) (hm_lt 0)).1, fun β hβ ↦ ?_⟩
        have hβ_mem : β ∈ Set.range e := he.symm ▸ hβ
        obtain ⟨n, rfl⟩ := hβ_mem
        rcases eq_or_lt_of_le (he_le_m n) with heq | hlt
        · rw [heq]; exact hr n
        · exact (hr n).trans ((ih (m n) (hm_lt n)).2.1 (e n) hlt)
    let rPre : R := Classical.choose hex_lb
    have hrPre_r₀ : rPre ≤ r₀ := (Classical.choose_spec hex_lb).1
    have hrPre_le : ∀ β < α, rPre ≤ (F β).1 := (Classical.choose_spec hex_lb).2
    by_cases hq : ∃ q : P, ∀ β (_ : β < α), ∀ p : P, (F β).2 = some p → ¬ Compat q p
    · let q := Classical.choose hq
      have hq_spec : ∀ β < α, ∀ p : P, (F β).2 = some p → ¬ Compat q p := Classical.choose_spec hq
      let hex := isDense_iff.mp E.2.1 (q, rPre)
      let t := Classical.choose hex
      have ht_le : t ≤ (q, rPre) := (Classical.choose_spec hex).1
      have ht_E : t ∈ E.1 := (Classical.choose_spec hex).2
      have hval : F α = (t.2, some t.1) := by
        rw [hF_eq α]
        dsimp only [step]
        simp only [hex_lb, ↓reduceDIte, hq]
        rfl
      rw [hval]
      refine ⟨ht_le.2.trans hrPre_r₀, fun β hβ ↦ ht_le.2.trans (hrPre_le β hβ),
        fun p hp ↦ ?_⟩
      obtain rfl : t.1 = p := Option.some.inj hp
      refine ⟨ht_E, fun β hβ p' hp' hc ↦ ?_⟩
      exact hq_spec β hβ p' hp' (hc.of_le_left ht_le.1)
    · have hval : F α = (rPre, none) := by
        rw [hF_eq α]
        dsimp only [step]
        simp only [hex_lb, ↓reduceDIte, hq]
        rfl
      rw [hval]
      exact ⟨hrPre_r₀, hrPre_le, fun _ hp ↦ by cases hp⟩
  have hex_none : ∃ α₀ : Ω₁, (F α₀).2 = none := by
    by_contra! hall
    choose g hg using fun α : Ω₁ ↦ Option.ne_none_iff_exists'.mp (hall α)
    have hpair : ∀ {α β : Ω₁}, α ≠ β → ¬ Compat (g α) (g β) := by
      intro α β hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact fun hc ↦ (hInv β).2.2 (g β) (hg β) |>.2 α hlt (g α) (hg α) hc.symm
      · exact (hInv α).2.2 (g α) (hg α) |>.2 β hgt (g β) (hg β)
    have hginj : Function.Injective g := by
      intro α β heq
      by_contra hne
      exact hpair hne (heq ▸ Compat.refl (g α))
    have hanti : IsAntichain Compat (Set.range g) := by
      rw [isAntichain_compat_iff]
      rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ hne
      exact hpair (fun h ↦ hne (congrArg g h))
    have hcnt_range : (Set.range g).Countable := HasCCC.countable_of_isAntichain hanti
    have hcnt_univ : (Set.univ : Set Ω₁).Countable :=
      Set.countable_of_injective_of_countable_image
        (fun _ _ _ _ h ↦ hginj h) (hcnt_range.mono (Set.image_subset_range g Set.univ))
    exact not_countable_omegaOne_zero (Set.countable_univ_iff.mp hcnt_univ)
  obtain ⟨α₀, hα₀⟩ := hex_none
  have hnot_q : ¬ ∃ q : P, ∀ β (_ : β < α₀), ∀ p : P, (F β).2 = some p → ¬ Compat q p := by
    intro hq
    rw [hF_eq α₀] at hα₀
    dsimp only [step] at hα₀
    simp only [hq, ↓reduceDIte] at hα₀
    cases hα₀
  push Not at hnot_q
  let A : Set P := {p : P | ∃ β < α₀, (F β).2 = some p}
  have hA_eq : A = Option.some ⁻¹' ((fun β : Ω₁ ↦ (F β).2) '' Set.Iio α₀) := by
    ext p
    simp only [A, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, Set.mem_Iio]
  have hA_cnt : A.Countable := by
    rw [hA_eq]
    exact ((PaperLib.Set.CountableSubset.countable_Iio_omegaOne α₀).image _).preimage
      (Option.some_injective P)
  have hA_pre : IsPredense A := isPredense_iff.mpr fun q ↦ by
    obtain ⟨β, hβ, p, hp, hcomp⟩ := hnot_q q
    exact ⟨p, ⟨β, hβ, hp⟩, hcomp⟩
  refine ⟨(F α₀).1, (hInv α₀).1, A, hA_cnt, hA_pre, fun a ⟨β, hβ, hFβ⟩ ↦ ?_⟩
  have hmem : (a, (F β).1) ∈ E.1 := ((hInv β).2.2 a hFβ).1
  have hle : (a, (F α₀).1) ≤ (a, (F β).1) := ⟨le_rfl, (hInv α₀).2.1 β hβ⟩
  exact E.2.2 hle hmem

/-- **Easton-Style Product Properness**: the forcing product `P × R` of a `ccc` forcing preorder
`P` and an `ω`-closed forcing preorder `R` is proper. -/
theorem IsProperPoset.prod_of_hasCCC_isOmegaClosed
    {P : Type u} [Preorder P] [HasCCC P]
    {R : Type v} [Preorder R] [IsOmegaClosed R] :
    IsProperPoset (P × R) := by
  classical
  refine isProper_iff_forall_hasWinningProperStrategy.mpr fun ⟨p₀, r₀⟩ ↦ ?_
  choose nextR hnextR_le nextA hnextA_cnt hnextA_pre hnextA_mem using
    fun (r : R) (E : DenseOpenSet (P × R)) ↦
      exists_countable_predense_prod_of_hasCCC_isOmegaClosed r E
  let runPair : ∀ n : ℕ, (Fin (n + 1) → DenseOpenSet (P × R)) → R × Set P :=
    Nat.rec
      (fun hist ↦ (nextR r₀ (hist 0), nextA r₀ (hist 0)))
      (fun m prev hist ↦
        let rPrev := (prev (fun j ↦ hist j.castSucc)).1
        (nextR rPrev (hist (Fin.last (m + 1))), nextA rPrev (hist (Fin.last (m + 1)))))
  have hrun_cnt : ∀ n hist, (runPair n hist).2.Countable := by
    intro n
    induction n with
    | zero => intro hist; exact hnextA_cnt r₀ (hist 0)
    | succ m _ => intro hist; exact hnextA_cnt _ _
  have hrun_mem : ∀ n hist (a : P),
      a ∈ (runPair n hist).2 → (a, (runPair n hist).1) ∈ (hist (Fin.last n)).1 := by
    intro n
    induction n with
    | zero => intro hist a ha; exact hnextA_mem r₀ (hist 0) a ha
    | succ m _ => intro hist a ha; exact hnextA_mem _ _ a ha
  let σ : ProperStrategy (P × R) :=
    { move := fun n hist k ↦
        if k.1 = n then (fun a ↦ (a, (runPair n hist).1)) '' (runPair n hist).2 else ∅
      countable_move := fun n hist k ↦ by
        split_ifs
        · exact (hrun_cnt n hist).image _
        · exact Set.countable_empty
      move_subset := by
        intro n hist k x hx
        split_ifs at hx with hk
        · obtain ⟨a, ha, rfl⟩ := hx
          have hk_eq : k = Fin.last n := Fin.ext hk
          rw [hk_eq]
          exact hrun_mem n hist a ha
        · cases hx }
  refine ⟨σ, fun E ↦ ?_⟩
  let rSeq : ℕ → R := Nat.rec r₀ fun n rn ↦ nextR rn (E n)
  have hrun_eq : ∀ n : ℕ,
      runPair n (fun j : Fin (n + 1) ↦ E j.1) = (rSeq (n + 1), nextA (rSeq n) (E n)) := by
    intro n
    induction n with
    | zero => rfl
    | succ m ihm =>
      change (nextR (runPair m (fun j : Fin (m + 1) ↦ E j.castSucc.1)).1
          (E (Fin.last (m + 1)).1),
        nextA (runPair m (fun j : Fin (m + 1) ↦ E j.castSucc.1)).1
          (E (Fin.last (m + 1)).1)) =
        (nextR (rSeq (m + 1)) (E (m + 1)), nextA (rSeq (m + 1)) (E (m + 1)))
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ihm]
  have hrSeq_anti : Antitone rSeq :=
    antitone_nat_of_succ_le fun n ↦ hnextR_le (rSeq n) (E n)
  obtain ⟨rStar, hrStar⟩ := IsOmegaClosed.exists_lowerBound_nat rSeq hrSeq_anti
  refine ⟨(p₀, rStar), ⟨le_rfl, hrStar 0⟩, fun k ⟨p, r⟩ ⟨_, hrrStar⟩ ↦ ?_⟩
  obtain ⟨a, haA, hcomp⟩ := isPredense_iff.mp (hnextA_pre (rSeq k) (E k)) p
  obtain ⟨w, hwp, hwa⟩ := compat_iff.mp hcomp
  have hmem : (a, rSeq (k + 1)) ∈ ⋃ (n : ℕ) (hnk : k ≤ n),
      σ.move n (fun j : Fin (n + 1) ↦ E j.1) ⟨k, Nat.lt_succ_of_le hnk⟩ := by
    refine Set.mem_iUnion₂.mpr ⟨k, le_rfl, ?_⟩
    dsimp only [σ]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), hrun_eq k]
    exact ⟨a, haA, rfl⟩
  refine ⟨(a, rSeq (k + 1)), hmem, compat_iff.mpr ⟨(w, r), ⟨hwp, le_rfl⟩, ?_⟩⟩
  exact ⟨hwa, hrrStar.trans (hrStar (k + 1))⟩

/-- **Constant Two-Step Properness (`ccc * ω`-Closed)**: the constant two-step iteration
`TwoStep (FiberedForcing.const P R)` of a `ccc` base `P` and an `ω`-closed fiber `R` is proper. -/
theorem TwoStep.isProperPoset_const_of_hasCCC_isOmegaClosed
    {P : Type u} [Preorder P] [HasCCC P]
    {R : Type v} [Preorder R] [OrderTop R] [IsOmegaClosed R] :
    IsProperPoset (TwoStep (FiberedForcing.const P R)) := by
  have : IsProperPoset (P × R) := IsProperPoset.prod_of_hasCCC_isOmegaClosed
  exact (IsDenseEmbedding.isProperPoset_iff
    (isDenseEmbedding_of_orderIso (TwoStep.constOrderIso P R))).mpr this

end TwoStepProperComposition

/-! ### Part 4: Separating two-step posets and non-vacuity / sharpness witnesses -/

section Witnesses

/-- `AddPoset (Cardinal.aleph 1) ℕ Bool` fails the countable chain condition, witnessed by the
uncountable antichain of total Boolean sequences lifted via `PFun.lift`. -/
theorem not_hasCCC_addPoset_aleph_one_nat_bool :
    ¬ HasCCC (AddPoset (Cardinal.aleph 1) ℕ Bool) := by
  intro hccc
  let condOf : (ℕ → Bool) → AddPoset (Cardinal.aleph 1) ℕ Bool := fun f ↦
    { toPFun := PFun.lift f
      card_dom_lt := by
        have hdom : (PFun.lift f).Dom = Set.univ := rfl
        rw [hdom, Cardinal.mk_univ, Cardinal.mk_nat]
        exact Cardinal.aleph0_lt_aleph_one }
  have hcompat_eq : ∀ {f₁ f₂ : ℕ → Bool}, Compat (condOf f₁) (condOf f₂) → f₁ = f₂ := by
    intro f₁ f₂ hc
    funext n
    have hfn := fn_eq_of_compat hc n (trivial : n ∈ (condOf f₁).toPFun.Dom)
      (trivial : n ∈ (condOf f₂).toPFun.Dom)
    exact hfn
  have hinj : Function.Injective condOf :=
    fun _ _ heq ↦ hcompat_eq (heq ▸ Compat.refl _)
  have hanti : IsAntichain Compat (Set.range condOf) := by
    rw [isAntichain_compat_iff]
    rintro _ ⟨f₁, rfl⟩ _ ⟨f₂, rfl⟩ hne hc
    exact hne (congrArg condOf (hcompat_eq hc))
  have hcnt_range : (Set.range condOf).Countable := hccc.countable_of_isAntichain hanti
  have hcnt_univ : (Set.univ : Set (ℕ → Bool)).Countable :=
    Set.countable_of_injective_of_countable_image
      (fun _ _ _ _ h ↦ hinj h) (hcnt_range.mono (Set.image_subset_range condOf Set.univ))
  have : Countable (ℕ → Bool) := Set.countable_univ_iff.mp hcnt_univ
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun k ↦ !(g k k))
  exact Bool.false_ne_true (by simpa using congrFun hn n)

/-- Two-step forcing poset `CohenPoset ℕ * Add(ℵ₁, ℕ, Bool)` combining a `ccc` base with a
constant `ω`-closed fiber. -/
abbrev CohenThenOmegaClosed : Type :=
  TwoStep (FiberedForcing.const (CohenPoset ℕ) (AddPoset (Cardinal.aleph 1) ℕ Bool))

/-- **Separation Witness (`ccc * ω`-Closed)**: `CohenThenOmegaClosed` is nontrivial, proper,
preserves stationary subsets of `ω₁`, preserves `ω₁`, fails `HasCCC`, and fails
`IsOmegaClosed`. -/
private theorem cohenThenOmegaClosed_proper_witness :
    Nontrivial CohenThenOmegaClosed ∧
      IsProperPoset CohenThenOmegaClosed ∧
      PreservesStationaryOmegaOne CohenThenOmegaClosed ∧
      PreservesOmegaOne CohenThenOmegaClosed ∧
      ¬ HasCCC CohenThenOmegaClosed ∧
      ¬ IsOmegaClosed CohenThenOmegaClosed := by
  have hnontriv : Nontrivial CohenThenOmegaClosed := by
    have : Nontrivial (CohenPoset ℕ) := nontrivial_cohenPoset_nat_witness.1
    infer_instance
  have hprop : IsProperPoset CohenThenOmegaClosed :=
    TwoStep.isProperPoset_const_of_hasCCC_isOmegaClosed
  have hstat : PreservesStationaryOmegaOne CohenThenOmegaClosed :=
    IsProperPoset.preservesStationaryOmegaOne
  have hω₁ : PreservesOmegaOne CohenThenOmegaClosed :=
    IsProperPoset.preservesOmegaOne
  have hnot_ccc : ¬ HasCCC CohenThenOmegaClosed := by
    intro hccc
    let emb : AddPoset (Cardinal.aleph 1) ℕ Bool → CohenThenOmegaClosed :=
      fun r ↦ ⟨⊤, r⟩
    have hemb_comp : ∀ {r₁ r₂}, Compat (emb r₁) (emb r₂) → Compat r₁ r₂ := by
      rintro r₁ r₂ ⟨w, hw₁, hw₂⟩
      exact compat_iff.mpr ⟨w.snd, hw₁.2, hw₂.2⟩
    have hemb_inj : Function.Injective emb := by
      intro r₁ r₂ h
      exact congrArg TwoStep.snd h
    have hcccR : HasCCC (AddPoset (Cardinal.aleph 1) ℕ Bool) := by
      refine ⟨fun A hA ↦ ?_⟩
      have hanti : IsAntichain Compat (emb '' A) := by
        rw [isAntichain_compat_iff]
        rintro _ ⟨r₁, hr₁, rfl⟩ _ ⟨r₂, hr₂, rfl⟩ hne hc
        exact isAntichain_compat_iff.mp hA hr₁ hr₂ (fun h ↦ hne (congrArg emb h))
          (hemb_comp hc)
      have hcnt : (emb '' A).Countable := hccc.countable_of_isAntichain hanti
      exact Set.countable_of_injective_of_countable_image
        (fun _ _ _ _ h ↦ hemb_inj h) hcnt
    exact not_hasCCC_addPoset_aleph_one_nat_bool hcccR
  have hnot_closed : ¬ IsOmegaClosed CohenThenOmegaClosed := by
    intro hclosed
    apply not_isOmegaClosed_cohenPoset_nat
    refine ⟨fun f hf ↦ ?_⟩
    let g : ℕ → CohenThenOmegaClosed := fun n ↦ TwoStep.inl _ (f n)
    have hg : Antitone g := fun m n hmn ↦ (TwoStep.inl_le_inl_iff _).mpr (hf hmn)
    obtain ⟨q, hq⟩ := hclosed.exists_lowerBound_nat g hg
    exact ⟨q.fst, fun n ↦ (TwoStep.le_iff.mp (hq n)).1⟩
  exact ⟨hnontriv, hprop, hstat, hω₁, hnot_ccc, hnot_closed⟩

/-- Non-constant two-step iteration poset `Add(ℵ₁, ℕ, Bool) * BinaryTreeConḋ` combining an
`ω`-closed base with maximal-antichain names in the countable Cohen poset `BinaryTreeCond`. -/
abbrev OmegaClosedThenCohenName : Type :=
  TwoStep (MaxAntichainName.fiberedForcing (AddPoset (Cardinal.aleph 1) ℕ Bool) BinaryTreeCond)

/-- **Non-Constant Two-Step Separation Witness (`ω`-Closed * `ccc` Name)**:
`OmegaClosedThenCohenName` is nontrivial, satisfies `HasAntichainMixing` and `HasProperFiber`,
is proper, preserves `ω₁`, fails `HasCCC`, and fails `IsOmegaClosed`. -/
private theorem omegaClosedThenCohenName_proper_witness :
    Nontrivial OmegaClosedThenCohenName ∧
      (MaxAntichainName.fiberedForcing
        (AddPoset (Cardinal.aleph 1) ℕ Bool) BinaryTreeCond).HasAntichainMixing ∧
      (MaxAntichainName.fiberedForcing
        (AddPoset (Cardinal.aleph 1) ℕ Bool) BinaryTreeCond).HasProperFiber ∧
      IsProperPoset OmegaClosedThenCohenName ∧
      PreservesOmegaOne OmegaClosedThenCohenName ∧
      ¬ HasCCC OmegaClosedThenCohenName ∧
      ¬ IsOmegaClosed OmegaClosedThenCohenName := by
  let F := MaxAntichainName.fiberedForcing (AddPoset (Cardinal.aleph 1) ℕ Bool) BinaryTreeCond
  have hnontriv : Nontrivial OmegaClosedThenCohenName := by
    have : Nontrivial (AddPoset (Cardinal.aleph 1) ℕ Bool) :=
      nontrivial_isOmegaClosed_addPoset_aleph_one.1
    infer_instance
  have hmix : F.HasAntichainMixing := MaxAntichainName.hasAntichainMixing _ _
  have hcnt_bt : Countable BinaryTreeCond :=
    Function.Injective.countable (f := BinaryTreeCond.val) fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ h
  have hfiber : F.HasProperFiber := MaxAntichainName.hasProperFiber _ _
  have hbase_prop : IsProperPoset (AddPoset (Cardinal.aleph 1) ℕ Bool) :=
    IsProperPoset.of_isOmegaClosed
  have hprop : IsProperPoset OmegaClosedThenCohenName :=
    TwoStep.isProperPoset hmix hfiber
  have hω₁ : PreservesOmegaOne OmegaClosedThenCohenName :=
    IsProperPoset.preservesOmegaOne
  have hnot_ccc : ¬ HasCCC OmegaClosedThenCohenName := fun hccc ↦
    not_hasCCC_addPoset_aleph_one_nat_bool (TwoStep.hasCCC_base_of_twoStep F)
  have hnot_closed : ¬ IsOmegaClosed OmegaClosedThenCohenName := by
    intro hclosed
    let f : ℕ → OmegaClosedThenCohenName := fun n ↦
      ⟨⊤, MaxAntichainName.const ⊤ ⟨List.replicate n false⟩⟩
    have hf_anti : Antitone f := fun m n hmn ↦
      TwoStep.le_iff.mpr ⟨le_rfl, by
        dsimp only [f]
        simp only [MaxAntichainName.res_const, MaxAntichainName.const_le_const_iff]
        exact binaryTreeCond_le_iff.mpr ⟨List.replicate (n - m) false, by
          rw [← List.replicate_add, Nat.add_sub_of_le hmn]⟩⟩
    obtain ⟨q, hq⟩ := hclosed.exists_lowerBound_nat f hf_anti
    obtain ⟨r, hr, uVal, huVal⟩ := MaxAntichainName.exists_const_eq_res q.snd
    let N := uVal.val.length + 1
    obtain ⟨hqN_fst, hqN_snd⟩ := TwoStep.le_iff.mp (hq N)
    have hconst_le : MaxAntichainName.const r uVal ≤
        MaxAntichainName.const r ⟨List.replicate N false⟩ := by
      calc
        MaxAntichainName.const r uVal = F.res hr q.snd := huVal.symm
        _ ≤ F.res hr (F.res hqN_fst (f N).snd) := (F.res hr).monotone hqN_snd
        _ = F.res (hr.trans hqN_fst) (MaxAntichainName.const ⊤ ⟨List.replicate N false⟩) :=
          F.res_trans hr hqN_fst _
        _ = MaxAntichainName.const r ⟨List.replicate N false⟩ :=
          MaxAntichainName.res_const _ _
    have hbt : uVal ≤ ⟨List.replicate N false⟩ :=
      MaxAntichainName.const_le_const_iff.mp hconst_le
    have hlen : N ≤ uVal.val.length := by
      simpa [N] using (binaryTreeCond_le_iff.mp hbt).length_le
    exact Nat.not_succ_le_self uVal.val.length hlen
  exact ⟨hnontriv, hmix, hfiber, hprop, hω₁, hnot_ccc, hnot_closed⟩

/-- **Negative Sharpness Witness (`Col(ω, ω₁)`)**: `CollapseOmegaOne` is nontrivial, non-proper,
fails `PreservesStationaryOmegaOne`, fails `PreservesOmegaOne`, and destroys every stationary
subset of `[ω₁]^{≤ ℵ₀}` via the explicit Boolean club `collapseTotalCoverClub`. -/
private theorem collapseOmegaOne_sharpness_witness :
    Nontrivial CollapseOmegaOne.{u} ∧
      ¬ IsProperPoset CollapseOmegaOne.{u} ∧
      ¬ PreservesStationaryOmegaOne CollapseOmegaOne.{u} ∧
      ¬ PreservesOmegaOne CollapseOmegaOne.{u} ∧
      ∀ (𝒮 : Set (Set.CountableSubset (Set.Iio (Ordinal.omega 1 : Ordinal.{u})))),
        Set.CountableSubset.IsStationary 𝒮 →
        ∀ p : CollapseOmegaOne.{u}, ¬ ∃ q ≤ p, ∃ a ∈ 𝒮,
          toRegularOpen q ≤ collapseTotalCoverClub
            (bvCheckSet (RegularOpenAlgebra CollapseOmegaOne.{u}) (a : Set _)) :=
  ⟨nontrivial_and_not_isProperPoset_collapseOmegaOne.1,
   nontrivial_and_not_isProperPoset_collapseOmegaOne.2,
   not_preservesStationaryOmegaOne_collapseOmegaOne,
   not_preservesOmegaOne_collapseOmegaOne,
   fun 𝒮 h𝒮 ↦ (collapseOmegaOne_destroys_stationary_countableSubset 𝒮 h𝒮).2.2⟩

end Witnesses

end PaperLib.Forcing
