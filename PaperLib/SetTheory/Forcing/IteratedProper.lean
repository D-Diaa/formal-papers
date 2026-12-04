module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsMaximum
public import PaperLib.SetTheory.Cardinal.NullAdditivity
public import PaperLib.SetTheory.IteratedProperForcing.ChainConditionIter.FiniteSupport
public import PaperLib.SetTheory.IteratedProperForcing.ProperForcingAxiom
public import PaperLib.Topology.SelectionPrinciples.ContinuumCardinals

import PaperLib.SetTheory.Forcing.ForcingRelation
import PaperLib.SetTheory.IteratedProperForcing.Semiproper
import PaperLib.SetTheory.IteratedProperForcing.ShelahIteration

/-!
# Iterated Forcing, Shelah Proper Forcing, Martin's Axiom, and PFA

This module develops ordinal-indexed iterated forcing, Shelah's proper forcing hierarchy and
preservation theorems, Martin's Axiom $\mathrm{MA}(\kappa)$ (including meager additivity on
second-countable spaces and Lebesgue-null additivity via the Amoeba poset), and consequences of
the Proper Forcing Axiom $\mathrm{PFA}$, all under standard Lean axioms:

1. **Two-step and transfinite iterated forcing**:
   - Two-step complete embedding (`Forcing.TwoStep.inl_isCompleteEmbedding`), two-step `ccc`
     (`Forcing.TwoStep.hasCCC_twoStep`), and two-step properness
     (`Forcing.TwoStep.isProper_twoStep`, `Forcing.TwoStep.isProper_base`,
     `Forcing.TwoStep.isProper_maxAntichainName`).
   - Ordinal-indexed finite-support iterations `Forcing.FiniteSupportIter` (`I.Poset γ`,
     `I.ForcesStepCCC β hβ`) and Solovay–Tennenbaum finite-support `ccc` theorems
     (`Forcing.FiniteSupportIter.hasCCC`, `Forcing.FiniteSupportIter.hasCCC_poset`).
   - Ordinal-indexed countable-support Shelah properness
     (`Forcing.CountableSupportIter.isProper_ordinal`) and initial-segment / stationary /
     $\omega_1$-preservation corollaries.
2. **Properness hierarchy and preservation**:
   - Every `ccc` preorder (`Forcing.HasCCC.isProper_preorder`) and $\sigma$-closed preorder
     (`Forcing.IsOmegaClosed.isProper_preorder`) is proper.
   - Ground countable bounding and covering of forced ordinal sequences
     (`Forcing.IsProper.exists_countable_ordinal_bound`,
     `Forcing.IsProper.exists_countable_ordinal_cover`,
     `Forcing.IsProper.exists_countable_ordinal_cover_boolean`) and stationary preservation for
     $\omega_1$ and $[X]^{\le \aleph_0}$.
3. **Martin's Axiom, the Amoeba poset, and PFA**:
   - $\mathrm{MA}(\aleph_0)$, $\mathrm{CH} \implies \mathrm{MA}$, and
     $\mathrm{MA}(\kappa) \implies \kappa < 2^{\aleph_0}$ via Cohen forcing
     (`Cardinal.MartinsAxiom.lt_two_power_aleph0`,
     `Cardinal.MartinsAxiom.exists_notMem_range_cohenPoset`).
   - Meager additivity under $\mathrm{MA}(\kappa)$ on any second-countable topological space
     (`Cardinal.MartinsAxiom.isMeagre_sUnion_of_secondCountable`,
     `Cardinal.MartinsAxiom.isMeagre_iUnion_of_secondCountable`).
   - The Amoeba poset `Forcing.AmoebaPoset ε` of open subsets $U \subseteq \mathbb{R}$ with
     Lebesgue measure $< \varepsilon$, its `ccc` property (`Forcing.AmoebaPoset.hasCCC`), density
     of null-covering conditions (`Forcing.isDense_amoebaCoverSet`), and Lebesgue-null additivity
     (`Cardinal.MartinsAxiom.volume_sUnion_eq_zero`, `Cardinal.MartinsAxiom.lt_addLebesgueNull`).
   - $\mathrm{PFA} \implies \mathrm{MA}(\aleph_1)$ and
     $\mathrm{PFA} \implies 2^{\aleph_0} \ge \aleph_2$.
4. **Non-degenerate classical positive and negative witnesses**.
-/

public section

open Filter MeasureTheory Order Set Topology
open scoped Cardinal ENNReal Ordinal

universe u v w

/-! ### 1. Ordinal-Indexed Finite-Support and Countable-Support Iterations -/

namespace Forcing

section OrdinalIterations

private lemma hasCCC_of_orderIso_univ {P : Type u} {R : Type v} [Preorder P] [Preorder R]
    (e : P ≃o R) (h : HasCCC R) : HasCCC P := by
  refine ⟨fun A hA ↦ ?_⟩
  have himg : IsAntichain Compat (e '' A) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne ⟨w, hwp, hwq⟩
    refine isAntichain_compat_iff.mp hA hp hq (fun hEq ↦ hne (congrArg e hEq)) ?_
    exact compat_iff.mpr ⟨e.symm w,
      e.map_rel_iff.mp (by simpa using hwp), e.map_rel_iff.mp (by simpa using hwq)⟩
  exact Set.countable_of_injective_of_countable_image e.injective.injOn
    (h.countable_of_isAntichain himg)

/-- An ordinal-indexed finite-support forcing iteration system of length `α : Ordinal.{u}`,
wrapping a `CountableSupportIter α.ToType Stage` with stagewise top elements. -/
structure FiniteSupportIter (α : Ordinal.{u}) : Type (u + 1) where
  /-- Stage forcing type family indexed by `α.ToType`. -/
  Stage : α.ToType → Type u
  /-- Greatest element `⊤` at each stage. -/
  stageTop : ∀ a : α.ToType, Top (Stage a)
  /-- Underlying iteration system over the well-ordered type `α.ToType`. -/
  toIter : @CountableSupportIter α.ToType _ Stage stageTop

namespace FiniteSupportIter

/-- Stagewise `Top` instance for `I.Stage a`. -/
instance instTopStage {α : Ordinal.{u}} (I : FiniteSupportIter α) (a : α.ToType) :
    Top (I.Stage a) := I.stageTop a

/-- Construct an ordinal-indexed `FiniteSupportIter α` from `CountableSupportIter α.ToType Q`. -/
noncomputable def ofCountableSupportIter {α : Ordinal.{u}} {Q : α.ToType → Type u}
    [∀ a, Top (Q a)] (I : CountableSupportIter α.ToType Q) : FiniteSupportIter α := ⟨Q, ‹_›, I⟩

/-- Constant-fiber ordinal-indexed finite-support iteration of length `α` with stage `R`. -/
noncomputable def const (α : Ordinal.{u}) (R : Type u) [Preorder R] [OrderTop R] :
    FiniteSupportIter α :=
  ofCountableSupportIter (CountableSupportIter.constIter α.ToType R)

/-- Initial-segment finite-support forcing poset `P_γ` (`γ : Ordinal.{u}`) of `I`. For `γ = α`,
this is the full finite-support iteration `FS(I)`. -/
structure Poset {α : Ordinal.{u}} (I : FiniteSupportIter α) (γ : Ordinal.{u}) : Type u where
  /-- Underlying finite-support condition in `FiniteSupportPoset I.toIter`. -/
  toPoset : FiniteSupportPoset I.toIter
  /-- Triviality (`⊤`) from ordinal stage `γ` onward. -/
  eq_top_of_ge : ∀ a : α.ToType, γ ≤ (Ordinal.ToType.mk.symm a).1 → toPoset.1 a = ⊤

@[ext]
theorem poset_ext_toPoset {α : Ordinal.{u}} {I : FiniteSupportIter α} {γ : Ordinal.{u}}
    {p q : I.Poset γ} (h : p.toPoset = q.toPoset) : p = q := by
  cases p; cases q; simp only [Poset.mk.injEq]; exact h

/-- Preorder on `I.Poset γ` inherited from `FiniteSupportPoset I.toIter`. -/
noncomputable instance instPreorderPoset {α : Ordinal.{u}} (I : FiniteSupportIter α)
    (γ : Ordinal.{u}) : Preorder (I.Poset γ) where
  le q p := q.toPoset ≤ p.toPoset
  le_refl _ := le_rfl
  le_trans _ _ _ h1 h2 := h1.trans h2

@[simp, grind =]
theorem poset_le_iff {α : Ordinal.{u}} {I : FiniteSupportIter α} {γ : Ordinal.{u}}
    {q p : I.Poset γ} : q ≤ p ↔ q.toPoset ≤ p.toPoset := Iff.rfl

/-- Greatest element `⊤` of `I.Poset γ`. -/
noncomputable instance instOrderTopPoset {α : Ordinal.{u}} (I : FiniteSupportIter α)
    (γ : Ordinal.{u}) : OrderTop (I.Poset γ) where
  top := ⟨⊤, fun _ _ ↦ rfl⟩
  le_top q := le_top (a := q.toPoset)

@[simp]
theorem poset_top_toPoset {α : Ordinal.{u}} (I : FiniteSupportIter α) (γ : Ordinal.{u}) :
    (⊤ : I.Poset γ).toPoset = ⊤ := rfl

/-- Evaluate a condition `p : I.Poset γ` at ordinal coordinate `β < α`. -/
@[expose] noncomputable def eval {α : Ordinal.{u}} {I : FiniteSupportIter α} {γ : Ordinal.{u}}
    (p : I.Poset γ) (β : Ordinal.{u}) (hβ : β < α) : I.Stage (Ordinal.ToType.mk ⟨β, hβ⟩) :=
  p.toPoset.1 (Ordinal.ToType.mk ⟨β, hβ⟩)

theorem poset_ext {α : Ordinal.{u}} {I : FiniteSupportIter α} {γ : Ordinal.{u}}
    {p q : I.Poset γ} (h : ∀ β (hβ : β < α), eval p β hβ = eval q β hβ) : p = q := by
  refine poset_ext_toPoset (Subtype.ext (CountableSupportPoset.ext fun a ↦ ?_))
  have ha := h (Ordinal.ToType.mk.symm a).1 (Ordinal.ToType.mk.symm a).2
  dsimp only [eval] at ha
  rwa [Subtype.coe_eta, Ordinal.ToType.mk.apply_symm_apply] at ha

@[simp]
theorem top_eval {α : Ordinal.{u}} {I : FiniteSupportIter α} {γ : Ordinal.{u}}
    (β : Ordinal.{u}) (hβ : β < α) : eval (⊤ : I.Poset γ) β hβ = ⊤ := rfl

/-- Canonical order isomorphism between `I.Poset α` and `FiniteSupportPoset I.toIter`. -/
@[expose] noncomputable def posetOrderIso {α : Ordinal.{u}} (I : FiniteSupportIter α) :
    I.Poset α ≃o FiniteSupportPoset I.toIter where
  toFun p := p.toPoset
  invFun p := ⟨p, fun a ha ↦ False.elim (not_lt_of_ge ha (Ordinal.ToType.mk.symm a).2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem posetOrderIso_apply {α : Ordinal.{u}} (I : FiniteSupportIter α) (p : I.Poset α) :
    I.posetOrderIso p = p.toPoset := rfl

/-- Stage `β < α` of `I : FiniteSupportIter α` forces `ccc` when `I.toIter` satisfies
`HasFiniteStageCCC` at `Ordinal.ToType.mk ⟨β, hβ⟩`. -/
@[expose] def ForcesStepCCC {α : Ordinal.{u}} (I : FiniteSupportIter α)
    (β : Ordinal.{u}) (hβ : β < α) : Prop :=
  I.toIter.HasFiniteStageCCC (Ordinal.ToType.mk ⟨β, hβ⟩)

theorem forcesStepCCC_def {α : Ordinal.{u}} (I : FiniteSupportIter α)
    (β : Ordinal.{u}) (hβ : β < α) :
    I.ForcesStepCCC β hβ = I.toIter.HasFiniteStageCCC (Ordinal.ToType.mk ⟨β, hβ⟩) := rfl

@[simp, grind =]
theorem forcesStepCCC_iff {α : Ordinal.{u}} {I : FiniteSupportIter α}
    {β : Ordinal.{u}} {hβ : β < α} :
    I.ForcesStepCCC β hβ ↔ I.toIter.HasFiniteStageCCC (Ordinal.ToType.mk ⟨β, hβ⟩) := Iff.rfl

/-- **Solovay–Tennenbaum Finite-Support `ccc` Theorem (Ordinal-Indexed)**: if every stage `β < α`
of `I : FiniteSupportIter α` forces `ccc`, then `I.Poset α` satisfies `HasCCC`. -/
theorem hasCCC {α : Ordinal.{u}} (I : FiniteSupportIter.{u} α)
    (hccc : ∀ β (hβ : β < α), I.ForcesStepCCC β hβ) : Forcing.HasCCC (I.Poset α) :=
  hasCCC_of_orderIso_univ I.posetOrderIso (I.toIter.hasCCC_finiteSupportPoset fun a ↦ by
    simpa [ForcesStepCCC] using hccc (Ordinal.ToType.mk.symm a).1 (Ordinal.ToType.mk.symm a).2)

/-- **Initial-Segment Solovay–Tennenbaum `ccc` Theorem**: if every stage `β < α` of `I` forces
`ccc`, then `I.Poset γ` satisfies `HasCCC` for every ordinal `γ : Ordinal.{u}`. -/
theorem hasCCC_poset {α : Ordinal.{u}} (I : FiniteSupportIter.{u} α)
    (hccc : ∀ β (hβ : β < α), I.ForcesStepCCC β hβ) (γ : Ordinal.{u}) :
    Forcing.HasCCC (I.Poset γ) := by
  have hfull : HasCCC (I.Poset α) := I.hasCCC hccc
  rcases lt_or_ge γ α with hγα | hαγ
  · let b : α.ToType := Ordinal.ToType.mk ⟨γ, hγα⟩
    have hb_iff : ∀ a : α.ToType, b ≤ a ↔ γ ≤ (Ordinal.ToType.mk.symm a).1 := fun a ↦ by
      have h1 := (Ordinal.ToType.mk.symm.le_iff_le (x := b) (y := a)).symm
      rw [Subtype.mk_le_mk] at h1; simpa [b] using h1
    let eLt : I.Poset γ ≃o I.toIter.FiniteInitialLt b :=
      { toFun := fun p ↦ ⟨p.toPoset, fun a hba ↦ p.eq_top_of_ge a ((hb_iff a).mp hba)⟩
        invFun := fun p ↦ ⟨p.1, fun a hγa ↦ p.2 a ((hb_iff a).mpr hγa)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    refine hasCCC_of_orderIso_univ eLt ⟨fun A hA ↦ ?_⟩
    have himg : IsAntichain Compat (Subtype.val '' A) := by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne ⟨r, hrp, hrq⟩
      refine isAntichain_compat_iff.mp hA hp hq (fun hEq ↦ hne (congrArg Subtype.val hEq)) ?_
      let rPos : FiniteSupportPoset I.toIter := ⟨r.1.trunc b, r.2.subset fun c hc ↦
        if hcb : c < b then by simpa [CountableSupportPoset.mem_supp_iff, hcb] using hc
        else False.elim (hc (r.1.trunc_apply_of_ge (le_of_not_gt hcb)))⟩
      let rLt : I.toIter.FiniteInitialLt b := ⟨rPos, fun c hbc ↦ r.1.trunc_apply_of_ge hbc⟩
      have hle_trunc : ∀ u : I.toIter.FiniteInitialLt b, r ≤ u.1 → rLt ≤ u := fun u hru c ↦ by
        by_cases hcb : c < b
        · have hseg : rPos.1.toCond.truncSeg c = r.1.toCond.truncSeg c :=
            Subtype.ext (r.1.toCond.trunc_trunc_of_le hcb.le)
          change I.toIter.StageLe c (rPos.1.toCond.truncSeg c) (r.1.trunc b c) (u.1.1 c)
          rw [hseg, r.1.trunc_apply_of_lt hcb]; exact hru c
        · rw [u.2 c (le_of_not_gt hcb)]; exact I.toIter.stageLe_top c _ _
      exact compat_iff.mpr ⟨rLt, hle_trunc p hrp, hle_trunc q hrq⟩
    exact Set.countable_of_injective_of_countable_image Subtype.val_injective.injOn
      ((hasCCC_of_orderIso_univ I.posetOrderIso.symm hfull).countable_of_isAntichain himg)
  · exact hasCCC_of_orderIso_univ
      { toFun := fun p ↦ ⟨p.toPoset, fun a ha ↦
          False.elim (not_lt_of_ge ha (Ordinal.ToType.mk.symm a).2)⟩
        invFun := fun p ↦ ⟨p.toPoset, fun a hγa ↦
          False.elim (not_lt_of_ge (hαγ.trans hγa) (Ordinal.ToType.mk.symm a).2)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl } hfull

end FiniteSupportIter

/-- For any two-step iteration `TwoStep F`, `TwoStep.inl F` is a complete embedding. -/
theorem TwoStep.inl_isCompleteEmbedding {P : Type u} [Preorder P]
    {Q : P → Type v} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] (F : FiberedForcing P Q) :
    IsCompleteEmbedding (TwoStep.inl F) :=
  TwoStep.isCompleteEmbedding_inl F

/-- If `P` is `ccc` and `F` satisfies antichain mixing and forced `ccc`, `TwoStep F` is `ccc`. -/
theorem TwoStep.hasCCC_twoStep {P : Type u} [Preorder P] [HasCCC P]
    {Q : P → Type u} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    (F : FiberedForcing P Q) (hmix : F.HasAntichainMixing)
    (hforced : F.HasForcedChainCondition (Cardinal.aleph 1)) : HasCCC (TwoStep F) :=
  TwoStep.hasCCC hmix hforced

/-- If `P` is proper and `F` satisfies antichain mixing and forced fiber properness, then
`TwoStep F` is proper. -/
theorem TwoStep.isProper_twoStep {P : Type u} [Preorder P] [OrderTop P] [IsProper P]
    {Q : P → Type v} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    (F : FiberedForcing P Q) (hmix : F.HasAntichainMixing) (hfiber : F.HasProperFiber) :
    IsProper (TwoStep F) :=
  TwoStep.isProper hmix hfiber

/-- **Shelah's Countable-Support Properness Theorem**: a countable-support iteration `I` over a
well-ordered index type with stagewise antichain mixing and proper stages is proper. -/
theorem CountableSupportIter.isProper {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {Q : α → Type v} [∀ a, Top (Q a)] (I : CountableSupportIter α Q)
    (hmix : I.HasStageAntichainMixing) (hprop : ∀ a : α, I.IsProperStage a) :
    IsProper (CountableSupportPoset I) :=
  I.isProper_poset hmix hprop

/-- **Shelah's Countable-Support Properness Theorem (Ordinal-Indexed)**: an ordinal-indexed
countable-support iteration `I` with stagewise antichain mixing and proper stages is proper. -/
theorem CountableSupportIter.isProper_ordinal {α : Ordinal.{u}}
    {Q : α.ToType → Type v} [∀ a, Top (Q a)] (I : CountableSupportIter α.ToType Q)
    (hmix : I.HasStageAntichainMixing)
    (hprop : ∀ β (hβ : β < α), I.IsProperStage (Ordinal.ToType.mk ⟨β, hβ⟩)) :
    IsProper (CountableSupportPoset I) :=
  I.isProper_poset hmix fun a ↦ by
    simpa using hprop (Ordinal.ToType.mk.symm a).1 (Ordinal.ToType.mk.symm a).2

/-- Open initial segments `I.InitialLt` of an ordinal-indexed proper CS iteration are proper. -/
theorem CountableSupportIter.isProper_initialLt_ordinal {α : Ordinal.{u}}
    {Q : α.ToType → Type v} [∀ a, Top (Q a)] (I : CountableSupportIter α.ToType Q)
    (hmix : I.HasStageAntichainMixing)
    (hprop : ∀ β (hβ : β < α), I.IsProperStage (Ordinal.ToType.mk ⟨β, hβ⟩))
    (β : Ordinal.{u}) (hβ : β < α) : IsProper (I.InitialLt (Ordinal.ToType.mk ⟨β, hβ⟩)) :=
  I.isProper_initialLt hmix (fun a ↦ by
    simpa using hprop (Ordinal.ToType.mk.symm a).1 (Ordinal.ToType.mk.symm a).2) _

/-- Closed initial segments `I.InitialLe` of an ordinal-indexed proper CS iteration are proper. -/
theorem CountableSupportIter.isProper_initialLe_ordinal {α : Ordinal.{u}}
    {Q : α.ToType → Type v} [∀ a, Top (Q a)] (I : CountableSupportIter α.ToType Q)
    (hmix : I.HasStageAntichainMixing)
    (hprop : ∀ β (hβ : β < α), I.IsProperStage (Ordinal.ToType.mk ⟨β, hβ⟩))
    (β : Ordinal.{u}) (hβ : β < α) : IsProper (I.InitialLe (Ordinal.ToType.mk ⟨β, hβ⟩)) :=
  I.isProper_initialLe hmix (fun a ↦ by
    simpa using hprop (Ordinal.ToType.mk.symm a).1 (Ordinal.ToType.mk.symm a).2) _

/-- Stationary preservation on `[X]^{≤ω}` for ordinal-indexed CS proper iterations. -/
theorem CountableSupportIter.preserves_stationary_ordinal {α : Ordinal.{u}}
    {Q : α.ToType → Type v} [∀ a, Top (Q a)] (I : CountableSupportIter α.ToType Q)
    (hmix : I.HasStageAntichainMixing)
    (hprop : ∀ β (hβ : β < α), I.IsProperStage (Ordinal.ToType.mk ⟨β, hβ⟩))
    (X : Type w) (𝒮 : Set (Set.CountableSubset X)) (h𝒮 : Set.CountableSubset.IsStationary 𝒮)
    (Φ : (X → RegularOpenAlgebra (CountableSupportPoset I)) →
      RegularOpenAlgebra (CountableSupportPoset I))
    (hΦ : IsBooleanClub Φ) (p : CountableSupportPoset I) :
    ∃ q ≤ p, ∃ a ∈ 𝒮,
      toRegularOpen q ≤
        Φ (bvCheckSet (RegularOpenAlgebra (CountableSupportPoset I)) (a : Set X)) :=
  have : IsProper (CountableSupportPoset I) := I.isProper_ordinal hmix hprop
  IsProper.preserves_stationary_univ X 𝒮 h𝒮 Φ hΦ p

/-- Non-collapse of `ℵ₁` for ordinal-indexed CS proper iterations. -/
theorem CountableSupportIter.exists_not_rel_of_uncountable_ordinal {α : Ordinal.{u}}
    {Q : α.ToType → Type v} [∀ a, Top (Q a)] (I : CountableSupportIter α.ToType Q)
    (hmix : I.HasStageAntichainMixing)
    (hprop : ∀ β (hβ : β < α), I.IsProperStage (Ordinal.ToType.mk ⟨β, hβ⟩))
    {X : Type w} [Uncountable X] (R : CountableSupportPoset I → ℕ → X → Prop)
    (hsingle : ∀ ⦃p₁ p₂ : CountableSupportPoset I⦄ ⦃n : ℕ⦄ ⦃x₁ x₂ : X⦄,
      R p₁ n x₁ → R p₂ n x₂ → x₁ ≠ x₂ → ¬ Compat p₁ p₂)
    (hdense : ∀ (n : ℕ) (p : CountableSupportPoset I), ∃ q ≤ p, ∃ x : X, R q n x)
    (p : CountableSupportPoset I) :
    ∃ q ≤ p, ∃ xStar : X, ∀ (r : CountableSupportPoset I), r ≤ q → ∀ (n : ℕ), ¬ R r n xStar :=
  have : IsProper (CountableSupportPoset I) := I.isProper_ordinal hmix hprop
  IsProper.exists_not_rel_of_uncountable R hsingle hdense p

/-- Base descent of properness for two-step iterations via `TwoStep.inl F`. -/
theorem TwoStep.isProper_base {P : Type u} [Preorder P] {Q : P → Type v}
    [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] (F : FiberedForcing P Q)
    [IsProper (TwoStep F)] : IsProper P :=
  (TwoStep.isCompleteEmbedding_inl F).isProper

/-- A proper two-step iteration preserves stationary subsets of `ω₁`. -/
theorem TwoStep.preservesStationaryOmegaOne {P : Type u} [Preorder P] [OrderTop P] [IsProper P]
    {Q : P → Type v} [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] (F : FiberedForcing P Q)
    (hmix : F.HasAntichainMixing) (hfiber : F.HasProperFiber) :
    PreservesStationaryOmegaOne (TwoStep F) :=
  have : IsProper (TwoStep F) := TwoStep.isProper hmix hfiber
  IsProper.preservesStationaryOmegaOne

/-- Two-step iteration of proper `P` with maximal-antichain names in countable `R` is proper. -/
theorem TwoStep.isProper_maxAntichainName {P : Type u} [Preorder P] [OrderTop P] [IsProper P]
    (R : Type v) [Preorder R] [OrderTop R] [Countable R] :
    IsProper (TwoStep (MaxAntichainName.fiberedForcing P R)) :=
  TwoStep.isProper (MaxAntichainName.hasAntichainMixing P R)
    (MaxAntichainName.hasProperFiber P R)

end OrdinalIterations

/-! ### 2. Properness Hierarchy, Preservation of $\omega_1$, and Stationary Preservation -/

section PropernessPreservation

/-- Every forcing preorder with the countable chain condition (`HasCCC`) is proper. -/
theorem HasCCC.isProper_preorder {P : Type u} [Preorder P] [HasCCC P] : IsProper P := inferInstance

/-- Every $\sigma$-closed (`IsOmegaClosed`) forcing preorder is proper. -/
theorem IsOmegaClosed.isProper_preorder {P : Type u} [Preorder P] [IsOmegaClosed P] : IsProper P :=
  inferInstance

/-- **Preservation of $\omega_1$ (Countable Ground Bounding)**: every forced sequence of ordinals
over a proper preorder `P` is bounded below some extension `q ≤ p` by a ground countable set. -/
theorem IsProper.exists_countable_ordinal_bound {P : Type u} [Preorder P] [IsProper P]
    (R : P → ℕ → Ordinal.{v} → Prop)
    (hsingle : ∀ ⦃p₁ p₂ : P⦄ ⦃n : ℕ⦄ ⦃ξ₁ ξ₂ : Ordinal.{v}⦄,
      R p₁ n ξ₁ → R p₂ n ξ₂ → ξ₁ ≠ ξ₂ → ¬ Compat p₁ p₂)
    (hdense : ∀ (n : ℕ) (p : P), ∃ q ≤ p, ∃ ξ : Ordinal.{v}, R q n ξ) (p : P) :
    ∃ q ≤ p, ∃ A : Set Ordinal.{v}, A.Countable ∧
      ∀ (n : ℕ) (r : P), r ≤ q → ∀ ξ : Ordinal.{v}, R r n ξ → ξ ∈ A := by
  let R' : ℕ → P → Ordinal.{v} → Prop := fun n p' ξ ↦ ∃ p₀ : P, p' ≤ p₀ ∧ R p₀ n ξ
  obtain ⟨q, hqp, A, hcov⟩ := IsProper.exists_countableSubset_covering R'
    (fun _ _ _ _ hle ⟨p₀, hp₁, hR⟩ ↦ ⟨p₀, hle.trans hp₁, hR⟩)
    (fun n p₁ ↦ let ⟨q₁, hq₁, ξ, hξ⟩ := hdense n p₁; ⟨q₁, hq₁, ξ, q₁, le_rfl, hξ⟩) p
  refine ⟨q, hqp, (A : Set Ordinal.{v}), A.countable_coe, fun n r hrq ξ' hRr ↦ ?_⟩
  obtain ⟨s, hsr, ξ, hξA, p₀, hsp₀, hRp₀⟩ := hcov n r hrq
  by_contra hnot
  exact hsingle hRr hRp₀ (fun heq ↦ hnot (heq ▸ hξA)) (compat_iff.mpr ⟨s, hsr, hsp₀⟩)

/-- **Preservation of $\omega_1$ (Countable Ground Covering)**: every downward-persistent densely
deciding sequence of ordinals over proper `P` is covered below some `q ≤ p` by a countable set. -/
theorem IsProper.exists_countable_ordinal_cover {P : Type u} [Preorder P] [IsProper P]
    (R : P → ℕ → Ordinal.{v} → Prop)
    (hpersist : ∀ ⦃p q : P⦄ ⦃n : ℕ⦄ ⦃ξ : Ordinal.{v}⦄, q ≤ p → R p n ξ → R q n ξ)
    (hdense : ∀ (n : ℕ) (p : P), ∃ q ≤ p, ∃ ξ : Ordinal.{v}, R q n ξ) (p : P) :
    ∃ q ≤ p, ∃ A : Set Ordinal.{v}, A.Countable ∧
      ∀ (n : ℕ) (r : P), r ≤ q → ∃ s ≤ r, ∃ ξ ∈ A, R s n ξ := by
  obtain ⟨q, hqp, A, hcov⟩ := IsProper.exists_countableSubset_covering
    (fun n r ξ ↦ R r n ξ) (fun _ _ _ _ hle hR ↦ hpersist hle hR) hdense p
  exact ⟨q, hqp, (A : Set Ordinal.{v}), A.countable_coe, hcov⟩

/-- **Boolean-Valued $\omega_1$-Preservation**: every countable family of partitions in
`RegularOpenAlgebra P` for proper `P` is covered below some `q ≤ p` by a countable subset `A`. -/
theorem IsProper.exists_countable_ordinal_cover_boolean {P : Type u} [Preorder P] [IsProper P]
    (u : ℕ → Ordinal.{v} → RegularOpenAlgebra P)
    (hcov : ∀ n : ℕ, (⨆ ξ : Ordinal.{v}, u n ξ) = ⊤) (p : P) :
    ∃ q ≤ p, ∃ A : Set Ordinal.{v}, A.Countable ∧
      ∀ n : ℕ, toRegularOpen q ≤ ⨆ ξ ∈ A, u n ξ := by
  let R : ℕ → P → Ordinal.{v} → Prop := fun n r ξ ↦ toRegularOpen r ≤ u n ξ
  have hdense : ∀ (n : ℕ) (r : P), ∃ q ≤ r, ∃ ξ : Ordinal.{v}, R n q ξ := fun n r ↦ by
    have hne : (⨆ ξ : Ordinal.{v}, toRegularOpen r ⊓ u n ξ) ≠ ⊥ := by
      rw [← inf_iSup_eq, hcov n, inf_top_eq]; exact toRegularOpen_ne_bot r
    obtain ⟨ξ, hξ⟩ : ∃ ξ, toRegularOpen r ⊓ u n ξ ≠ ⊥ := by
      by_contra! hall; exact hne (iSup_eq_bot.mpr hall)
    obtain ⟨s, hs⟩ := exists_toRegularOpen_le hξ
    obtain ⟨q, hqs, hqr⟩ := compat_iff.mp (toRegularOpen_le_iff.mp (hs.trans inf_le_left) s le_rfl)
    exact ⟨q, hqr, ξ, (toRegularOpen.monotone hqs).trans (hs.trans inf_le_right)⟩
  obtain ⟨q, hqp, A, hA⟩ := IsProper.exists_countableSubset_covering R
    (fun _ _ _ _ hle hR ↦ (toRegularOpen.monotone hle).trans hR) hdense p
  refine ⟨q, hqp, (A : Set Ordinal.{v}), A.countable_coe, fun n ↦ ?_⟩
  let b : RegularOpenAlgebra P := ⨆ ξ ∈ (A : Set Ordinal.{v}), u n ξ
  by_contra hnot
  have hne : toRegularOpen q ⊓ bᶜ ≠ ⊥ := fun hbot ↦ hnot <| by
    calc toRegularOpen q = toRegularOpen q ⊓ (b ⊔ bᶜ) := by simp
      _ = (toRegularOpen q ⊓ b) ⊔ (toRegularOpen q ⊓ bᶜ) := inf_sup_left _ _ _
      _ = toRegularOpen q ⊓ b := by rw [hbot, sup_bot_eq]
      _ ≤ b := inf_le_right
  obtain ⟨t, ht⟩ := exists_toRegularOpen_le hne
  obtain ⟨r, hrt, hrq⟩ := compat_iff.mp (toRegularOpen_le_iff.mp (ht.trans inf_le_left) t le_rfl)
  obtain ⟨s, hsr, ξ, hξA, hs_le⟩ := hA n r hrq
  have hs_b : toRegularOpen s ≤ b := hs_le.trans (le_biSup (u n) hξA)
  have hs_bc : toRegularOpen s ≤ bᶜ :=
    (toRegularOpen.monotone (hsr.trans hrt)).trans (ht.trans inf_le_right)
  exact toRegularOpen_ne_bot s (le_bot_iff.mp ((le_inf hs_b hs_bc).trans_eq inf_compl_eq_bot))

/-- Every proper preorder preserves stationary subsets of `ω₁`. -/
theorem IsProper.preserves_stationary_omegaOne {P : Type u} [Preorder P] [IsProper P] :
    PreservesStationaryOmegaOne P := IsProper.preservesStationaryOmegaOne

/-- Every proper preorder preserves stationary subsets of `[X]^{≤ω}` (`Set.CountableSubset X`). -/
theorem IsProper.preserves_stationary_countableSubset {P : Type u} [Preorder P] [IsProper P]
    (X : Type v) (𝒮 : Set (Set.CountableSubset X)) (h𝒮 : Set.CountableSubset.IsStationary 𝒮)
    (Φ : (X → RegularOpenAlgebra P) → RegularOpenAlgebra P) (hΦ : IsBooleanClub Φ) (p : P) :
    ∃ q ≤ p, ∃ a ∈ 𝒮, toRegularOpen q ≤ Φ (bvCheckSet (RegularOpenAlgebra P) (a : Set X)) :=
  IsProper.preserves_stationary_univ X 𝒮 h𝒮 Φ hΦ p

end PropernessPreservation

end Forcing

/-! ### 3. Martin's Axiom: Cohen Continuum Bound, Meager Additivity, and Amoeba Poset -/

namespace Cardinal

section MartinsAxiomCohenAndMeager

/-- Martin's Axiom holds unconditionally at `ℵ₀` (Rasiowa–Sikorski). -/
theorem martinsAxiom_aleph0_holds : MartinsAxiom.{u} (ℵ₀ : Cardinal.{u}) :=
  martinsAxiom_aleph0

/-- The Continuum Hypothesis implies full Martin's Axiom (`CH → MA`). -/
theorem ContinuumHypothesis.martinsAxiom_full (hCH : ContinuumHypothesis) :
    MartinsAxiomFull.{u} :=
  hCH.martinsAxiomFull

/-- Under Martin's Axiom `MA(κ)` (via the Cohen poset `CohenPoset ℕ`), `κ < 2^{ℵ₀}`. -/
theorem MartinsAxiom.lt_two_power_aleph0 {κ : Cardinal.{u}} (hMA : MartinsAxiom.{u} κ) :
    κ < (2 : Cardinal.{u}) ^ ℵ₀ := by
  rw [Cardinal.two_power_aleph0]
  exact hMA.lt_continuum

/-- Direct Cohen-poset proof that `MA(κ)` implies `κ < 𝔠`: for any family `ℱ` of functions
`ℕ → Bool` of cardinality `#ℱ ≤ κ`, a generic filter on `CohenPoset PUnit.{u + 1}` avoids `ℱ`. -/
theorem MartinsAxiom.exists_notMem_range_cohenPoset {κ : Cardinal.{u}} (hMA : MartinsAxiom.{u} κ)
    {ι : Type u} (hι : #ι ≤ κ) (f : ι → ℕ → Bool) :
    ∃ g : ℕ → Bool, ∀ i : ι, g ≠ f i := by
  let P := Forcing.CohenPoset PUnit.{u + 1}
  let j₀ : PUnit.{u + 1} := PUnit.unit
  rcases le_or_gt κ ℵ₀ with hκ0 | hκ0
  · have : Countable ι := Cardinal.mk_le_aleph0_iff.mp (hι.trans hκ0)
    obtain ⟨G, htot, havoid⟩ := Forcing.exists_generic_cohenReal (Set.range f)
      (Set.countable_range f)
    exact ⟨Forcing.cohenReal G htot j₀, fun i hEq ↦ (havoid (f i) ⟨i, rfl⟩).1 hEq⟩
  · let 𝒟 : Set (Set P) :=
      Set.range (fun n : ℕ ↦ Forcing.cohenTotalitySet j₀ n) ∪
      Set.range (fun i : ι ↦ Forcing.cohenAvoidSet j₀ (f i))
    have hdense : ∀ D ∈ 𝒟, Order.IsDenseSet D := fun D hD ↦ Order.isDenseSet_iff.mpr <| by
      rcases hD with ⟨n, rfl⟩ | ⟨i, rfl⟩
      · intro p
        obtain ⟨q, hqp, hq⟩ := Forcing.isDense_iff.mp (Forcing.isDense_cohenTotalitySet j₀ n) p
        exact ⟨q, hq, hqp⟩
      · intro p
        obtain ⟨q, hqp, hq⟩ := Forcing.isDense_iff.mp (Forcing.isDense_cohenAvoidSet j₀ (f i)) p
        exact ⟨q, hq, hqp⟩
    have hnat : #(Set.range (fun n : ℕ ↦ Forcing.cohenTotalitySet j₀ n)) ≤ κ := by
      calc #(Set.range fun n : ℕ ↦ Forcing.cohenTotalitySet j₀ n)
          = Cardinal.lift.{0, u} #(Set.range fun n : ℕ ↦ Forcing.cohenTotalitySet j₀ n) :=
            (Cardinal.lift_uzero _).symm
        _ ≤ Cardinal.lift.{u, 0} #ℕ := Cardinal.mk_range_le_lift
        _ = ℵ₀ := by rw [Cardinal.mk_nat, Cardinal.lift_aleph0]
        _ ≤ κ := hκ0.le
    have hmk : #𝒟 ≤ κ := (mk_union_le _ _).trans <|
      (add_le_add hnat (mk_range_le.trans hι)).trans_eq (add_eq_self hκ0.le)
    have instCCC : Order.HasCountableChainCondition P :=
      Order.HasCountableChainCondition.ofForcingHasCCC Forcing.instHasCCCAddPosetAleph0
    obtain ⟨G, hG⟩ :=
      @martinsAxiom_iff.mp hMA P inferInstance (⟨⊤⟩ : Nonempty P) instCCC 𝒟 hdense hmk
    have htot : ∀ (j : PUnit.{u + 1}) (n : ℕ),
        (Forcing.cohenTotalitySet j n ∩ (G : Set P)).Nonempty := fun j n ↦ by
      have hj : j = j₀ := Subsingleton.elim j j₀
      subst hj
      exact Order.PFilter.isGeneric_iff.mp hG _ (Or.inl ⟨n, rfl⟩)
    refine ⟨Forcing.cohenReal G htot j₀, fun i hEq ↦ ?_⟩
    obtain ⟨p, hp_avoid, hpG⟩ := Order.PFilter.isGeneric_iff.mp hG _ (Or.inr ⟨i, rfl⟩)
    obtain ⟨n, hn, hne⟩ := Forcing.mem_cohenAvoidSet_iff.mp hp_avoid
    exact hne ((Forcing.cohenReal_eq_fn G htot hpG hn).symm.trans (congrFun hEq n))

private structure MeagerApproxPoset (X : Type v) (J : Type u) : Type u where
  stem : Order.FinPartialFun (ℕ × ℕ) ℕ
  avoid : Finset (ℕ × J × ℕ)

private def meagerApproxLe {X : Type v} {J : Type u} (U : ℕ → Set X) (W : J → ℕ → Set X)
    (q p : MeagerApproxPoset X J) : Prop :=
  q.stem ≤ p.stem ∧ p.avoid ⊆ q.avoid ∧
    ∀ x ∈ p.avoid, ∀ m k : ℕ,
      p.stem.toFun (x.1, m) = none → q.stem.toFun (x.1, m) = some k → U k ⊆ W x.2.1 x.2.2

@[instance_reducible]
private def meagerApproxPreorder {X : Type v} {J : Type u} (U : ℕ → Set X)
    (W : J → ℕ → Set X) : Preorder (MeagerApproxPoset X J) where
  le := meagerApproxLe U W
  le_refl _ := ⟨le_rfl, Subset.rfl, fun _ _ _ _ h1 h2 ↦ by cases h1.symm.trans h2⟩
  le_trans _ q _ hrq hqp := ⟨hrq.1.trans hqp.1, hqp.2.1.trans hrq.2.1, fun x hx m k h1 h2 ↦ by
    cases hq : q.stem.toFun (x.1, m) with
    | none => exact hrq.2.2 x (hqp.2.1 hx) m k hq h2
    | some k' =>
      have hr' := Order.FinPartialFun.le_iff.mp hrq.1 (x.1, m) k' hq
      obtain rfl : k' = k := Option.some.inj (hr'.symm.trans h2)
      exact hqp.2.2 x hx m k' h1 hq⟩

private lemma countable_finPartialFun_nat : Countable (Order.FinPartialFun (ℕ × ℕ) ℕ) := by
  classical
  let φ : Finset ((ℕ × ℕ) × ℕ) → Order.FinPartialFun (ℕ × ℕ) ℕ := fun L ↦
    { toFun := fun i ↦ if h : ∃ b, (i, b) ∈ L then some (Classical.choose h) else none
      finite_dom := (L.image Prod.fst).finite_toSet.subset fun i hi ↦ by
        rw [Set.mem_ofPred_eq] at hi
        split_ifs at hi with h
        · obtain ⟨b, hb⟩ := h
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, b), hb, rfl⟩)
        · simp at hi }
  refine Function.Surjective.countable (f := φ) fun p ↦ ?_
  have := p.finite_domSet.fintype
  let L : Finset ((ℕ × ℕ) × ℕ) := p.domSet.toFinset.image fun i ↦ (i, (p.toFun i).getD 0)
  refine ⟨L, DFunLike.ext _ _ fun i ↦ ?_⟩
  simp only [φ, Order.FinPartialFun.mk_apply]
  cases hp : p.toFun i with
  | none =>
    have hno : ¬ ∃ b, (i, b) ∈ L := fun ⟨b, hb⟩ ↦ by
      obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp hb
      obtain rfl : j = i := congrArg Prod.fst hij
      have hdom := Order.FinPartialFun.mem_domSet_iff.mp (Set.mem_toFinset.mp hj)
      simp [hp] at hdom
    rw [dite_eq_right hno, ← Order.FinPartialFun.toFun_eq_coe, hp]
  | some b =>
    have hi_dom : i ∈ p.domSet.toFinset :=
      Set.mem_toFinset.mpr (Order.FinPartialFun.mem_domSet_iff.mpr (by simp [hp]))
    have hex : ∃ b', (i, b') ∈ L := ⟨b, Finset.mem_image.mpr ⟨i, hi_dom, by simp [hp]⟩⟩
    rw [dite_eq_left hex]
    obtain ⟨j, _, hij⟩ := Finset.mem_image.mp (Classical.choose_spec hex)
    obtain ⟨rfl, hb'⟩ := Prod.mk.inj hij
    have hb_eq : b = Classical.choose hex :=
      (congrArg Prod.snd (by simp [hp] : (j, b) = (j, (p.toFun j).getD 0))).trans hb'
    rw [← Order.FinPartialFun.toFun_eq_coe, hp, hb_eq]

private lemma meagerApprox_hasCCC {X : Type v} {J : Type u} (U : ℕ → Set X) (W : J → ℕ → Set X) :
    @Order.HasCountableChainCondition (MeagerApproxPoset X J) (meagerApproxPreorder U W).toLE := by
  classical
  let _ := meagerApproxPreorder U W
  have : Countable (Order.FinPartialFun (ℕ × ℕ) ℕ) := countable_finPartialFun_nat
  rw [Order.hasCountableChainCondition_iff]
  intro A hA
  refine Set.countable_of_injective_of_countable_image (f := MeagerApproxPoset.stem)
    (fun p hp q hq hstem ↦ by
      by_contra hne
      refine (Order.isForcingAntichain_iff_isAntichain_forcingCompat.mp hA) hp hq hne
        ⟨⟨p.stem, p.avoid ∪ q.avoid⟩,
          ⟨le_rfl, Finset.subset_union_left,
            fun _ _ _ _ h1 h2 ↦ by cases h1.symm.trans h2⟩,
          ⟨hstem.le, Finset.subset_union_right, fun x _ m k h1 h2 ↦ ?_⟩⟩
      change p.stem.toFun (x.1, m) = some k at h2; rw [hstem] at h2; cases h1.symm.trans h2)
    (Set.to_countable _)

private lemma lift_range_le {α : Type w} {β : Type v} (f : α → β) {κ : Cardinal.{u}}
    (hcard : Cardinal.lift.{u, w} #α ≤ Cardinal.lift.{w, u} κ) :
    Cardinal.lift.{u, v} #(Set.range f) ≤ Cardinal.lift.{v, u} κ := by
  have h1 : Cardinal.lift.{w, max u v} (Cardinal.lift.{u, v} #(Set.range f)) ≤
      Cardinal.lift.{v, max u w} (Cardinal.lift.{u, w} #α) := by
    simpa only [Cardinal.lift_lift] using
      Cardinal.lift_le.{u, max v w}.mpr (Cardinal.mk_range_le_lift (f := f))
  have h2 : Cardinal.lift.{v, max u w} (Cardinal.lift.{u, w} #α) ≤
      Cardinal.lift.{w, max u v} (Cardinal.lift.{v, u} κ) := by
    simpa only [Cardinal.lift_lift] using Cardinal.lift_le.{v, max u w}.mpr hcard
  exact Cardinal.lift_le.{w, max u v}.mp (h1.trans h2)

/-- **Meager Additivity under $\mathrm{MA}(\kappa)$**: in any second-countable topological space
`X`, if `Cardinal.MartinsAxiom.{u} κ` holds, then the union of any family `ℳ : Set (Set X)` of
meager sets with `Cardinal.lift.{u, v} #ℳ ≤ Cardinal.lift.{v, u} κ` is meager. -/
theorem MartinsAxiom.isMeagre_sUnion_of_secondCountable {X : Type v} [TopologicalSpace X]
    [SecondCountableTopology X] {κ : Cardinal.{u}} (hMA : MartinsAxiom.{u} κ)
    {ℳ : Set (Set X)} (hM : ∀ M ∈ ℳ, IsMeagre M)
    (hcard : Cardinal.lift.{u, v} #ℳ ≤ Cardinal.lift.{v, u} κ) : IsMeagre (⋃₀ ℳ) := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | hNeX
  · rw [Set.eq_empty_of_isEmpty (⋃₀ ℳ)]; exact IsMeagre.empty
  rcases le_or_gt κ ℵ₀ with hκ0 | hκ0
  · have hcnt : ℳ.Countable := by
      have hle : Cardinal.lift.{u, v} #ℳ ≤ Cardinal.lift.{v, u} (ℵ₀ : Cardinal.{u}) :=
        hcard.trans (Cardinal.lift_le.mpr hκ0)
      rw [Cardinal.lift_aleph0.{v, u}, ← Cardinal.lift_aleph0.{u, v}] at hle
      exact Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lift_le.{u, v}.mp hle)
    rw [Set.sUnion_eq_biUnion]; exact isMeagre_biUnion hcnt hM
  rcases ℳ.eq_empty_or_nonempty with rfl | hNeM
  · simp [IsMeagre.empty]
  have hex_surj : ∃ (J : Type u) (φ : J → ℳ), Function.Surjective φ ∧ #J ≤ κ := by
    let J := κ.out
    have hJ : #J = κ := Cardinal.mk_out κ
    have : Nonempty (ULift.{u, v} ℳ) := ⟨ULift.up ⟨hNeM.some, hNeM.some_mem⟩⟩
    obtain ⟨f⟩ := (Cardinal.le_def (ULift.{u, v} ℳ) (ULift.{v, u} J)).mp
      (by simpa [Cardinal.mk_uLift, hJ] using hcard)
    refine ⟨J, fun j ↦ (Function.invFun f (ULift.up j)).down, fun m ↦ ?_, hJ.le⟩
    obtain ⟨x, hx⟩ := Function.invFun_surjective f.injective (ULift.up m)
    exact ⟨x.down, congrArg ULift.down hx⟩
  obtain ⟨J, φ, hφ_surj, hJ_le⟩ := hex_surj
  obtain ⟨ℬ, hℬ_cnt, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis X
  let ℬ₀ : Set (Set X) := {B ∈ ℬ | B.Nonempty}
  have hℬ₀_cnt : ℬ₀.Countable := hℬ_cnt.mono (Set.sep_subset _ _)
  have hℬ₀_ne : ℬ₀.Nonempty := by
    obtain ⟨x⟩ := hNeX
    obtain ⟨B, hB, hxB, _⟩ := hℬ_basis.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨B, hB, ⟨x, hxB⟩⟩
  obtain ⟨U, hU_range⟩ := hℬ₀_cnt.exists_eq_range hℬ₀_ne
  have hU_mem : ∀ k, U k ∈ ℬ₀ := fun k ↦ hU_range ▸ Set.mem_range_self k
  have hU_open : ∀ k, IsOpen (U k) := fun k ↦ hℬ_basis.isOpen (hU_mem k).1
  have hU_ne : ∀ k, (U k).Nonempty := fun k ↦ (hU_mem k).2
  have hex_seq : ∀ j : J, ∃ C : ℕ → Set X,
      (∀ r, IsClosed (C r) ∧ IsNowhereDense (C r)) ∧ (φ j).1 ⊆ ⋃ r, C r := fun j ↦ by
    obtain ⟨S, hSnd, hScnt, hsub⟩ :=
      isMeagre_iff_countable_union_isNowhereDense.mp (hM (φ j).1 (φ j).2)
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ ↦ ∅, fun _ ↦ ⟨isClosed_empty, isNowhereDense_empty⟩, by simpa using hsub⟩
    · obtain ⟨g, rfl⟩ := hScnt.exists_eq_range hne
      refine ⟨fun r ↦ closure (g r), fun r ↦ ⟨isClosed_closure, (hSnd _ ⟨r, rfl⟩).closure⟩,
        fun x hx ↦ ?_⟩
      obtain ⟨_, ⟨r, rfl⟩, hxr⟩ := Set.mem_sUnion.mp (hsub hx)
      exact Set.mem_iUnion.mpr ⟨r, subset_closure hxr⟩
  choose C hC_clnd hC_cov using hex_seq
  let W : J → ℕ → Set X := fun j r ↦ (C j r)ᶜ
  have hW_open : ∀ j r, IsOpen (W j r) := fun j r ↦ (hC_clnd j r).1.isOpen_compl
  have hW_dense : ∀ j r, Dense (W j r) :=
    fun j r ↦ (isClosed_isNowhereDense_iff_compl.mp (hC_clnd j r)).2
  let P := MeagerApproxPoset X J
  let instP : Preorder P := meagerApproxPreorder U W
  have instCCC : Order.HasCountableChainCondition P := meagerApprox_hasCCC U W
  have instNe : Nonempty P := ⟨⟨Order.FinPartialFun.empty, ∅⟩⟩
  let Ddense : ℕ × ℕ → Set P := fun ⟨n, k⟩ ↦
    {p : P | ∃ m : ℕ, ∃ b : ℕ, p.stem.toFun (n, m) = some b ∧ U b ⊆ U k}
  let Davoid : J × ℕ → Set P := fun ⟨j, r⟩ ↦
    {p : P | ∃ n : ℕ, (n, j, r) ∈ p.avoid ∧
      ∀ m b : ℕ, p.stem.toFun (n, m) = some b → U b ⊆ W j r}
  let 𝒟 : Set (Set P) := Set.range Ddense ∪ Set.range Davoid
  have hdense : ∀ D ∈ 𝒟, @Order.IsDenseSet P instP.toLE D := fun D hD ↦ by
    rw [@Order.isDenseSet_iff P instP.toLE]
    rcases hD with ⟨⟨n, k⟩, rfl⟩ | ⟨⟨j, r⟩, rfl⟩
    · intro p
      have := p.stem.finite_domSet.fintype
      let F_n : Finset (J × ℕ) := (p.avoid.filter fun x ↦ x.1 = n).image Prod.snd
      let V : Set X := U k ∩ ⋂ x ∈ F_n, W x.1 x.2
      have hW_int_open : IsOpen (⋂ x ∈ F_n, W x.1 x.2) := by
        induction F_n using Finset.induction_on with
        | empty => simp [isOpen_univ]
        | @insert x s _ ih => rw [Finset.set_biInter_insert]; exact (hW_open x.1 x.2).inter ih
      have hW_int_dense : Dense (⋂ x ∈ F_n, W x.1 x.2) := by
        induction F_n using Finset.induction_on with
        | empty => simp [dense_univ]
        | @insert x s _ ih =>
          rw [Finset.set_biInter_insert]
          exact (hW_dense x.1 x.2).inter_of_isOpen_left ih (hW_open x.1 x.2)
      obtain ⟨z, hzUk, hzW⟩ := hW_int_dense.inter_open_nonempty (U k) (hU_open k) (hU_ne k)
      have hzV : z ∈ V := ⟨hzUk, hzW⟩
      obtain ⟨B, hB, hzB, hBV⟩ :=
        hℬ_basis.exists_subset_of_mem_open hzV ((hU_open k).inter hW_int_open)
      have hB0 : B ∈ ℬ₀ := ⟨hB, ⟨z, hzB⟩⟩
      rw [hU_range] at hB0
      obtain ⟨b, hb_eq⟩ := hB0
      have hb_sub : U b ⊆ V := hb_eq.trans_subset hBV
      let usedM : Finset ℕ := (p.stem.domSet.toFinset.filter fun i ↦ i.1 = n).image Prod.snd
      let m : ℕ := usedM.sup id + 1
      have hm_not : (n, m) ∉ p.stem.domSet := fun hm_dom ↦ by
        have hm_used : m ∈ usedM := Finset.mem_image.mpr
          ⟨(n, m), Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hm_dom, rfl⟩, rfl⟩
        have hle : m ≤ usedM.sup id := Finset.le_sup (f := id) hm_used
        omega
      have hp_none : p.stem.toFun (n, m) = none :=
        Option.not_isSome_iff_eq_none.mp (mt Order.FinPartialFun.mem_domSet_iff.mpr hm_not)
      let qStem : Order.FinPartialFun (ℕ × ℕ) ℕ :=
        { toFun := fun i ↦ if i = (n, m) then some b else p.stem.toFun i
          finite_dom := (insert (n, m) p.stem.domSet.toFinset).finite_toSet.subset
            fun i hi ↦ by
              by_cases hinm : i = (n, m)
              · exact Finset.mem_coe.mpr (hinm ▸ Finset.mem_insert_self _ _)
              · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Set.mem_toFinset.mpr
                  (Order.FinPartialFun.mem_domSet_iff.mpr (by simpa [hinm] using hi)))) }
      let q : P := ⟨qStem, p.avoid⟩
      refine ⟨q, ⟨m, b, by simp [q, qStem], hb_sub.trans Set.inter_subset_left⟩,
        Order.FinPartialFun.le_iff.mpr fun i c hic ↦ ?_, Subset.rfl,
        fun x hx m' c hp_none' hq_some ↦ ?_⟩
      · have hinm : i ≠ (n, m) := fun heq ↦ by rw [heq, hp_none] at hic; cases hic
        change (if i = (n, m) then some b else p.stem.toFun i) = some c
        rwa [ite_eq_right hinm]
      · by_cases hinm : (x.1, m') = (n, m)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hinm
          obtain rfl : c = b := Option.some.inj (by simpa [q, qStem] using hq_some.symm)
          exact hb_sub.trans (Set.inter_subset_right.trans (Set.biInter_subset_of_mem
            (Finset.mem_image.mpr ⟨(x.1, x.2), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩)))
        · change (if (x.1, m') = (n, m) then some b else p.stem.toFun (x.1, m')) = some c
            at hq_some
          rw [ite_eq_right hinm] at hq_some
          cases hp_none'.symm.trans hq_some
    · intro p
      have := p.stem.finite_domSet.fintype
      let usedN : Finset ℕ := p.stem.domSet.toFinset.image Prod.fst
      let n : ℕ := usedN.sup id + 1
      have hn_not : ∀ m : ℕ, (n, m) ∉ p.stem.domSet := fun m hm_dom ↦ by
        have hn_used : n ∈ usedN :=
          Finset.mem_image.mpr ⟨(n, m), Set.mem_toFinset.mpr hm_dom, rfl⟩
        have hle : n ≤ usedN.sup id := Finset.le_sup (f := id) hn_used
        omega
      refine ⟨⟨p.stem, insert (n, j, r) p.avoid⟩,
        ⟨n, Finset.mem_insert_self _ _, fun m b hsome ↦ False.elim (hn_not m
          (Order.FinPartialFun.mem_domSet_iff.mpr (Option.isSome_iff_exists.mpr ⟨b, hsome⟩)))⟩,
        ⟨le_rfl, Finset.subset_insert _ _, fun _ _ _ _ h1 h2 ↦ by cases h1.symm.trans h2⟩⟩
  have h1 : #(Set.range Ddense) ≤ κ := by
    calc #(Set.range Ddense)
        = Cardinal.lift.{0, u} #(Set.range Ddense) := (Cardinal.lift_uzero _).symm
      _ ≤ Cardinal.lift.{u, 0} #(ℕ × ℕ) := Cardinal.mk_range_le_lift
      _ = ℵ₀ := by
        rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_id,
          Cardinal.aleph0_mul_aleph0, Cardinal.lift_aleph0.{u, 0}]
      _ ≤ κ := hκ0.le
  have h2 : #(Set.range Davoid) ≤ κ := by
    calc #(Set.range Davoid)
        = Cardinal.lift.{u, u} #(Set.range Davoid) := (Cardinal.lift_id _).symm
      _ ≤ Cardinal.lift.{u, u} #(J × ℕ) := Cardinal.mk_range_le_lift
      _ = #J * ℵ₀ := by
        rw [Cardinal.lift_id, Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_uzero,
          Cardinal.lift_aleph0.{u, 0}]
      _ ≤ κ * ℵ₀ := mul_le_mul_left hJ_le (ℵ₀ : Cardinal.{u})
      _ = κ := Cardinal.mul_aleph0_eq hκ0.le
  have hmk : #𝒟 ≤ κ := (mk_union_le _ _).trans ((add_le_add h1 h2).trans_eq (add_eq_self hκ0.le))
  obtain ⟨G, hG⟩ := @martinsAxiom_iff.mp hMA P instP instNe instCCC 𝒟 hdense hmk
  let O : ℕ → Set X := fun n ↦
    ⋃ (p : P) (_ : p ∈ G) (m : ℕ) (b : ℕ) (_ : p.stem.toFun (n, m) = some b), U b
  have hO_open : ∀ n, IsOpen (O n) := fun n ↦
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
      isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦ hU_open b
  have hO_dense : ∀ n, Dense (O n) := fun n ↦ dense_iff_inter_open.mpr fun V hVo ⟨x, hxV⟩ ↦ by
    obtain ⟨B, hB, hxB, hBV⟩ := hℬ_basis.exists_subset_of_mem_open hxV hVo
    have hB0 : B ∈ ℬ₀ := ⟨hB, ⟨x, hxB⟩⟩
    rw [hU_range] at hB0
    obtain ⟨k, hk_eq⟩ := hB0
    obtain ⟨p, ⟨m, b, hsome, hbk⟩, hpG⟩ :=
      Order.PFilter.isGeneric_iff.mp hG _ (Or.inl ⟨(n, k), rfl⟩)
    obtain ⟨y, hyb⟩ := hU_ne b
    exact ⟨y, hBV (hk_eq ▸ hbk hyb),
      by simp only [O, Set.mem_iUnion]; exact ⟨p, hpG, m, b, hsome, hyb⟩⟩
  have hsub : ⋃₀ ℳ ⊆ ⋃ n : ℕ, (O n)ᶜ := by
    intro x hx
    obtain ⟨M, hMℳ, hxM⟩ := Set.mem_sUnion.mp hx
    obtain ⟨j, hj⟩ := hφ_surj ⟨M, hMℳ⟩
    have hxM' : x ∈ (φ j).1 := (congrArg Subtype.val hj) ▸ hxM
    obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp (hC_cov j hxM')
    obtain ⟨p₁, ⟨n, hnavoid, hp₁_sub⟩, hp₁G⟩ :=
      Order.PFilter.isGeneric_iff.mp hG _ (Or.inr ⟨(j, r), rfl⟩)
    refine Set.mem_iUnion.mpr ⟨n, fun hxO ↦ ?_⟩
    simp only [O, Set.mem_iUnion] at hxO
    obtain ⟨p₂, hp₂G, m, b, hp₂_some, hxb⟩ := hxO
    obtain ⟨w, -, hwp₁, hwp₂⟩ := G.directed p₁ hp₁G p₂ hp₂G
    have hw_some : w.stem.toFun (n, m) = some b :=
      Order.FinPartialFun.le_iff.mp hwp₂.1 (n, m) b hp₂_some
    have hbW : U b ⊆ W j r := by
      cases hp₁ : p₁.stem.toFun (n, m) with
      | none => exact hwp₁.2.2 (n, j, r) hnavoid m b hp₁ hw_some
      | some b₁ =>
        obtain rfl : b₁ = b := Option.some.inj
          ((Order.FinPartialFun.le_iff.mp hwp₁.1 (n, m) b₁ hp₁).symm.trans hw_some)
        exact hp₁_sub m b₁ hp₁
    exact hbW hxb hxr
  exact IsMeagre.mono hsub (isMeagre_iUnion fun n ↦
    (isClosed_compl_and_isNowhereDense_compl.mpr ⟨hO_open n, hO_dense n⟩).2.isMeagre)

/-- Indexed-family form of meager additivity under `MA(κ)` for second-countable spaces. -/
theorem MartinsAxiom.isMeagre_iUnion_of_secondCountable {X : Type v} [TopologicalSpace X]
    [SecondCountableTopology X] {κ : Cardinal.{u}} (hMA : MartinsAxiom.{u} κ)
    {ι : Type w} (M : ι → Set X) (hM : ∀ i, IsMeagre (M i))
    (hcard : Cardinal.lift.{u, w} #ι ≤ Cardinal.lift.{w, u} κ) : IsMeagre (⋃ i, M i) := by
  rw [← Set.sUnion_range]
  exact hMA.isMeagre_sUnion_of_secondCountable
    (by rintro _ ⟨i, rfl⟩; exact hM i) (lift_range_le M hcard)

end MartinsAxiomCohenAndMeager

end Cardinal

/-! ### 4. The Amoeba Poset, `ccc`, and Lebesgue-Null Additivity under `MA(κ)` -/

namespace Forcing

section AmoebaPoset

/-- The **Amoeba poset** $\mathbb{A}_\varepsilon$ (`Forcing.AmoebaPoset ε`): open subsets
$U \subseteq \mathbb{R}$ with Lebesgue measure `MeasureTheory.volume U < ε`, ordered by reverse
inclusion ($V \le U \iff U \subseteq V$). -/
structure AmoebaPoset (ε : ℝ≥0∞) : Type where
  /-- Underlying open subset of `ℝ`. -/
  carrier : Set ℝ
  /-- Openness of `carrier`. -/
  isOpen : IsOpen carrier
  /-- Lebesgue measure bound `volume carrier < ε`. -/
  volume_lt : MeasureTheory.volume carrier < ε

namespace AmoebaPoset

@[ext]
theorem ext {ε : ℝ≥0∞} {U V : AmoebaPoset ε} (h : U.carrier = V.carrier) : U = V := by
  cases U; cases V; simp only [mk.injEq]; exact h

/-- Reverse-inclusion partial order on `AmoebaPoset ε` (`V ≤ U ↔ U.carrier ⊆ V.carrier`). -/
instance instPartialOrder (ε : ℝ≥0∞) : PartialOrder (AmoebaPoset ε) where
  le V U := U.carrier ⊆ V.carrier
  le_refl _ := Subset.rfl
  le_trans _ _ _ hWV hVU := hVU.trans hWV
  le_antisymm _ _ hVU hUV := ext (Subset.antisymm hUV hVU)

theorem le_def {ε : ℝ≥0∞} {V U : AmoebaPoset ε} : (V ≤ U) = (U.carrier ⊆ V.carrier) := rfl

@[simp, grind =]
theorem le_iff {ε : ℝ≥0∞} {V U : AmoebaPoset ε} : V ≤ U ↔ U.carrier ⊆ V.carrier := Iff.rfl

/-- Empty open set condition `∅` in `AmoebaPoset ε` whenever `0 < ε`. -/
@[expose] def empty {ε : ℝ≥0∞} (hε : 0 < ε) : AmoebaPoset ε :=
  ⟨∅, isOpen_empty, by simpa using hε⟩

@[simp]
theorem empty_carrier {ε : ℝ≥0∞} (hε : 0 < ε) : (empty hε).carrier = ∅ := rfl

/-- Greatest element `⊤ = ∅` of `AmoebaPoset ε` when `[Fact (0 < ε)]`. -/
instance instOrderTopOfFactPos (ε : ℝ≥0∞) [hε : Fact (0 < ε)] : OrderTop (AmoebaPoset ε) where
  top := empty hε.out
  le_top _ := Set.empty_subset _

/-- Greatest element `⊤ = ∅` of `AmoebaPoset 1`. -/
instance instOrderTopOne : OrderTop (AmoebaPoset 1) where
  top := empty zero_lt_one
  le_top _ := Set.empty_subset _

@[simp]
theorem top_carrier {ε : ℝ≥0∞} [hε : Fact (0 < ε)] : (⊤ : AmoebaPoset ε).carrier = ∅ := rfl

/-- Nonemptiness of `AmoebaPoset ε` whenever `0 < ε`. -/
theorem nonempty_of_pos {ε : ℝ≥0∞} (hε : 0 < ε) : Nonempty (AmoebaPoset ε) := ⟨empty hε⟩

/-- Nontriviality of `AmoebaPoset ε` whenever `0 < ε`. -/
theorem nontrivial_of_pos {ε : ℝ≥0∞} (hε : 0 < ε) : Nontrivial (AmoebaPoset ε) := by
  obtain ⟨x, hx_pos, hx_lt⟩ := exists_between hε
  let r : ℝ := min x.toReal 1
  have hr_pos : 0 < r := lt_min (ENNReal.toReal_pos hx_pos.ne' hx_lt.ne_top) zero_lt_one
  have hr_lt : ENNReal.ofReal r < ε :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_lt
      (by rwa [ENNReal.ofReal_toReal hx_lt.ne_top])
  let V : AmoebaPoset ε := ⟨Set.Ioo (0 : ℝ) r, isOpen_Ioo, by rwa [Real.volume_Ioo, sub_zero]⟩
  refine ⟨V, empty hε, fun hEq ↦ ?_⟩
  have h0 : r / 2 ∈ V.carrier := ⟨half_pos hr_pos, half_lt_self hr_pos⟩
  rw [hEq, empty_carrier] at h0; exact h0

private def ratUnion (F : Finset (ℚ × ℚ)) : Set ℝ :=
  ⋃ p ∈ F, Set.Ioo (p.1 : ℝ) (p.2 : ℝ)

private lemma exists_ratUnion_approx {ε : ℝ≥0∞} (U : AmoebaPoset ε) :
    ∃ F : Finset (ℚ × ℚ), ratUnion F ⊆ U.carrier ∧
      MeasureTheory.volume U.carrier + MeasureTheory.volume (U.carrier \ ratUnion F) < ε := by
  have hU_lt_top : MeasureTheory.volume U.carrier < ⊤ := U.volume_lt.trans_le le_top
  rcases eq_or_ne (MeasureTheory.volume U.carrier) 0 with hU0 | hU_pos
  · exact ⟨∅, by simp [ratUnion], by simpa [ratUnion, hU0] using U.volume_lt⟩
  · have hrat_ball : ∀ x ∈ U.carrier,
        ∃ p : ℚ × ℚ, Set.Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ U.carrier ∧ x ∈ Set.Ioo (p.1 : ℝ) (p.2 : ℝ) :=
      fun x hxU ↦ by
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp U.isOpen x hxU
        obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (sub_lt_self x hδ_pos)
        obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ_pos)
        exact ⟨(a, b), fun y hy ↦ hball <| by
          rw [Real.ball_eq_Ioo]; exact ⟨ha1.trans hy.1, hy.2.trans hb2⟩, ⟨ha2, hb1⟩⟩
    let ι := {p : ℚ × ℚ // Set.Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ U.carrier}
    rcases isEmpty_or_nonempty ι with hEmpty | hNe
    · have hU_empty : U.carrier = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hxU ↦
        let ⟨p, hp_sub, _⟩ := hrat_ball x hxU; hEmpty.false ⟨p, hp_sub⟩
      exact False.elim (hU_pos (by rw [hU_empty, measure_empty]))
    · obtain ⟨e, he⟩ := exists_surjective_nat ι
      let F : ℕ → Finset (ℚ × ℚ) := fun n ↦ (Finset.range n).image (fun k ↦ (e k).1)
      let W : ℕ → Set ℝ := fun n ↦ ratUnion (F n)
      have hW_sub : ∀ n, W n ⊆ U.carrier := fun n x hx ↦ by
        obtain ⟨p, hpF, hxp⟩ := Set.mem_iUnion₂.mp hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hpF
        exact (e k).2 hxp
      have hW_mono : Monotone W := fun m n hmn ↦
        Set.biUnion_subset_biUnion_left (Finset.image_subset_image (Finset.range_mono hmn))
      have hW_union : (⋃ n : ℕ, W n) = U.carrier := by
        refine Subset.antisymm (Set.iUnion_subset hW_sub) fun x hxU ↦ ?_
        obtain ⟨p, hp_sub, hxp⟩ := hrat_ball x hxU
        obtain ⟨k, hk⟩ := he ⟨p, hp_sub⟩
        exact Set.mem_iUnion.mpr ⟨k + 1, Set.mem_iUnion₂.mpr ⟨p, Finset.mem_image.mpr
          ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), congrArg Subtype.val hk⟩, hxp⟩⟩
      have hsup : MeasureTheory.volume U.carrier = ⨆ n : ℕ, MeasureTheory.volume (W n) := by
        rw [← hW_union]; exact hW_mono.measure_iUnion
      let δ : ℝ≥0∞ := ε - MeasureTheory.volume U.carrier
      have hsub_lt : MeasureTheory.volume U.carrier - δ < MeasureTheory.volume U.carrier :=
        ENNReal.sub_lt_self hU_lt_top.ne hU_pos (tsub_pos_of_lt U.volume_lt).ne'
      rw [hsup] at hsub_lt
      obtain ⟨n, hn⟩ := lt_iSup_iff.mp hsub_lt
      rw [← hsup] at hn
      refine ⟨F n, hW_sub n, ?_⟩
      rcases eq_or_ne ε ⊤ with rfl | hε_top
      · exact ENNReal.add_lt_top.mpr ⟨hU_lt_top, (measure_mono Set.sdiff_subset).trans_lt hU_lt_top⟩
      · have hδ_top : δ ≠ ⊤ := ne_top_of_le_ne_top hε_top tsub_le_self
        have hU_lt_sum : MeasureTheory.volume U.carrier < δ + MeasureTheory.volume (W n) := by
          rcases le_total δ (MeasureTheory.volume U.carrier) with hδU | hUδ
          · have h1 := ENNReal.add_lt_add_right hδ_top hn
            rwa [tsub_add_cancel_of_le hδU, add_comm] at h1
          · exact hUδ.trans_lt (ENNReal.lt_add_right hδ_top
              (ne_of_gt ((zero_le : 0 ≤ MeasureTheory.volume U.carrier - δ).trans_lt hn)))
        have hdiff_top : MeasureTheory.volume (U.carrier \ W n) ≠ ⊤ :=
          ((measure_mono Set.sdiff_subset).trans_lt hU_lt_top).ne
        have hdiff_eq : MeasureTheory.volume (U.carrier \ W n) =
            MeasureTheory.volume U.carrier - MeasureTheory.volume (W n) :=
          measure_sdiff (hW_sub n)
            (isOpen_biUnion fun _ _ ↦ isOpen_Ioo).measurableSet.nullMeasurableSet
            ((measure_mono (hW_sub n)).trans_lt hU_lt_top).ne
        calc MeasureTheory.volume U.carrier + MeasureTheory.volume (U.carrier \ W n)
            < (δ + MeasureTheory.volume (W n)) + MeasureTheory.volume (U.carrier \ W n) :=
              ENNReal.add_lt_add_right hdiff_top hU_lt_sum
          _ = δ + (MeasureTheory.volume (W n) + MeasureTheory.volume (U.carrier \ W n)) :=
              add_assoc _ _ _
          _ = δ + MeasureTheory.volume U.carrier := by
              rw [hdiff_eq, add_tsub_cancel_of_le (measure_mono (hW_sub n))]
          _ = ε := tsub_add_cancel_of_le U.volume_lt.le

/-- The Amoeba poset `AmoebaPoset ε` satisfies `HasCCC` for every `ε : ℝ≥0∞`. -/
instance instHasCCC (ε : ℝ≥0∞) : HasCCC (AmoebaPoset ε) := by
  refine ⟨fun A hA ↦ ?_⟩
  choose approx happrox_sub happrox_vol using fun U : AmoebaPoset ε ↦ exists_ratUnion_approx U
  refine Set.countable_of_injective_of_countable_image (f := approx)
    (fun U hU V hV hEq ↦ ?_) (Set.to_countable _)
  by_contra hne
  wlog hUV : MeasureTheory.volume U.carrier ≤ MeasureTheory.volume V.carrier generalizing U V
  · exact this V hV U hU hEq.symm (Ne.symm hne) (le_of_not_ge hUV)
  refine isAntichain_compat_iff.mp hA hU hV hne ?_
  let Wset : Set ℝ := U.carrier ∪ V.carrier
  have hsub : Wset ⊆ U.carrier ∪ (V.carrier \ ratUnion (approx V)) := fun x hx ↦ by
    rcases hx with hxU | hxV
    · exact Or.inl hxU
    · by_cases hxA : x ∈ ratUnion (approx V)
      · exact Or.inl (happrox_sub U (hEq ▸ hxA))
      · exact Or.inr ⟨hxV, hxA⟩
  have hW_vol : MeasureTheory.volume Wset < ε := calc
    MeasureTheory.volume Wset
        ≤ MeasureTheory.volume (U.carrier ∪ (V.carrier \ ratUnion (approx V))) := measure_mono hsub
    _ ≤ MeasureTheory.volume U.carrier +
          MeasureTheory.volume (V.carrier \ ratUnion (approx V)) := measure_union_le _ _
    _ ≤ MeasureTheory.volume V.carrier +
          MeasureTheory.volume (V.carrier \ ratUnion (approx V)) := by gcongr
    _ < ε := happrox_vol V
  exact compat_iff.mpr
    ⟨⟨Wset, U.isOpen.union V.isOpen, hW_vol⟩, Set.subset_union_left, Set.subset_union_right⟩

/-- Explicit `HasCCC` theorem for `AmoebaPoset ε`. -/
theorem hasCCC (ε : ℝ≥0∞) : HasCCC (AmoebaPoset ε) := inferInstance

end AmoebaPoset

/-- The set of conditions `U : AmoebaPoset ε` covering a given set `N : Set ℝ` (`N ⊆ U.carrier`).
-/
@[expose] def amoebaCoverSet (ε : ℝ≥0∞) (N : Set ℝ) : Set (AmoebaPoset ε) :=
  {U : AmoebaPoset ε | N ⊆ U.carrier}

theorem amoebaCoverSet_def (ε : ℝ≥0∞) (N : Set ℝ) :
    amoebaCoverSet ε N = {U : AmoebaPoset ε | N ⊆ U.carrier} := rfl

@[simp, grind =]
theorem mem_amoebaCoverSet_iff {ε : ℝ≥0∞} {N : Set ℝ} {U : AmoebaPoset ε} :
    U ∈ amoebaCoverSet ε N ↔ N ⊆ U.carrier := Iff.rfl

/-- `amoebaCoverSet ε N` is downward closed in `AmoebaPoset ε`. -/
theorem isLowerSet_amoebaCoverSet (ε : ℝ≥0∞) (N : Set ℝ) : IsLowerSet (amoebaCoverSet ε N) :=
  fun _ _ hle hU ↦ hU.trans (AmoebaPoset.le_iff.mp hle)

/-- Covering any Lebesgue-null set `N ⊆ ℝ` (`MeasureTheory.volume N = 0`) is dense in
`AmoebaPoset ε` for every `ε : ℝ≥0∞`. -/
theorem isDense_amoebaCoverSet (ε : ℝ≥0∞) {N : Set ℝ} (hN : MeasureTheory.volume N = 0) :
    IsDense (amoebaCoverSet ε N) := by
  refine isDense_iff.mpr fun U ↦ ?_
  have hU_lt_top : MeasureTheory.volume U.carrier < ⊤ := U.volume_lt.trans_le le_top
  let δ : ℝ≥0∞ := ε - MeasureTheory.volume U.carrier
  obtain ⟨r, hr_pos, hr_lt⟩ := exists_between (tsub_pos_of_lt U.volume_lt)
  obtain ⟨V, hNV, hVo, hV_lt⟩ := N.exists_isOpen_lt_of_lt r (by rwa [hN])
  have hW_lt : MeasureTheory.volume (U.carrier ∪ V) < ε := by
    refine (measure_union_le _ _).trans_lt ?_
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ENNReal.add_lt_top.mpr ⟨hU_lt_top, hV_lt.trans_le le_top⟩
    · have h1 : MeasureTheory.volume U.carrier + MeasureTheory.volume V <
          MeasureTheory.volume U.carrier + δ :=
        ENNReal.add_lt_add_left hU_lt_top.ne (hV_lt.trans hr_lt)
      rwa [add_tsub_cancel_of_le U.volume_lt.le] at h1
  exact ⟨⟨U.carrier ∪ V, U.isOpen.union hVo, hW_lt⟩,
    Set.subset_union_left, hNV.trans Set.subset_union_right⟩

end AmoebaPoset

end Forcing

namespace Cardinal

section MartinsAxiomNullAdditivity

/-- **Lebesgue-Null Additivity under $\mathrm{MA}(\kappa)$**: if `Cardinal.MartinsAxiom.{u} κ`
holds and `𝒩 : Set (Set ℝ)` is any family of Lebesgue-null subsets of `ℝ` with
`Cardinal.lift.{u, 0} #𝒩 ≤ κ`, then `MeasureTheory.volume (⋃₀ 𝒩) = 0`. -/
theorem MartinsAxiom.volume_sUnion_eq_zero {κ : Cardinal.{u}} (hMA : MartinsAxiom.{u} κ)
    {𝒩 : Set (Set ℝ)} (hnull : ∀ N ∈ 𝒩, MeasureTheory.volume N = 0)
    (hcard : Cardinal.lift.{u, 0} #𝒩 ≤ κ) :
    MeasureTheory.volume (⋃₀ 𝒩) = 0 := by
  rcases le_or_gt κ ℵ₀ with hκ0 | hκ0
  · have hle : Cardinal.lift.{u, 0} #𝒩 ≤ Cardinal.lift.{u, 0} (ℵ₀ : Cardinal.{0}) := by
      rw [Cardinal.lift_aleph0.{u, 0}]; exact hcard.trans hκ0
    have hcnt : 𝒩.Countable := Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lift_le.mp hle)
    rw [Set.sUnion_eq_biUnion]
    exact (measure_biUnion_null_iff hcnt).mpr hnull
  · by_contra hne
    obtain ⟨ε, hε_pos, hε_lt⟩ := exists_between (pos_iff_ne_zero.mpr hne)
    let P := ULift.{u, 0} (Forcing.AmoebaPoset ε)
    let e : P ≃o Forcing.AmoebaPoset ε :=
      { toFun := ULift.down, invFun := ULift.up
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    have instCCC : Order.HasCountableChainCondition P :=
      Order.HasCountableChainCondition.ofForcingHasCCC
        (Forcing.hasCCC_of_orderIso_univ e (Forcing.AmoebaPoset.hasCCC ε))
    have instNe : Nonempty P := ⟨ULift.up (Forcing.AmoebaPoset.empty hε_pos)⟩
    let 𝒟 : Set (Set P) :=
      Set.range fun N : 𝒩 ↦ (ULift.down ⁻¹' Forcing.amoebaCoverSet ε N.1 : Set P)
    have hdense : ∀ D ∈ 𝒟, Order.IsDenseSet D := by
      rintro _ ⟨⟨N, hN⟩, rfl⟩
      rw [Order.isDenseSet_iff]
      intro p
      obtain ⟨q, hqp, hqN⟩ :=
        Forcing.isDense_iff.mp (Forcing.isDense_amoebaCoverSet ε (hnull N hN)) p.down
      exact ⟨ULift.up q, hqN, hqp⟩
    have hmk : #𝒟 ≤ κ := by
      simpa using (Cardinal.mk_range_le_lift
        (f := fun N : 𝒩 ↦ (ULift.down ⁻¹' Forcing.amoebaCoverSet ε N.1 : Set P))).trans hcard
    obtain ⟨G, hG⟩ := martinsAxiom_iff.mp hMA P inferInstance 𝒟 hdense hmk
    let U_all : Set ℝ := ⋃ (p : P) (_ : p ∈ G), p.down.carrier
    have hsub : ⋃₀ 𝒩 ⊆ U_all := fun x hx ↦ by
      obtain ⟨N, hN, hxN⟩ := Set.mem_sUnion.mp hx
      obtain ⟨p, hpD, hpG⟩ := Order.PFilter.isGeneric_iff.mp hG _ ⟨⟨N, hN⟩, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨p, hpG, hpD hxN⟩
    obtain ⟨G₀, hG₀_sub, hG₀_cnt, hG₀_eq⟩ :=
      TopologicalSpace.isOpen_biUnion_countable (G : Set P)
        (fun p ↦ p.down.carrier) (fun p _ ↦ p.down.isOpen)
    have hvol_le : MeasureTheory.volume U_all ≤ ε := by
      change MeasureTheory.volume (⋃ p ∈ (G : Set P), p.down.carrier) ≤ ε
      rw [← hG₀_eq]
      rcases G₀.eq_empty_or_nonempty with rfl | hNe
      · simp
      · obtain ⟨g, hg⟩ := hG₀_cnt.exists_eq_range hNe
        have hg_mem : ∀ k : ℕ, g k ∈ G := fun k ↦ hG₀_sub (hg ▸ Set.mem_range_self k)
        let step : ∀ (k : ℕ) (p : P), p ∈ G → {q : P // q ∈ G ∧ q ≤ p ∧ q ≤ g (k + 1)} :=
          fun k p hp ↦
            let h := G.directed p hp (g (k + 1)) (hg_mem (k + 1))
            ⟨Classical.choose h, (Classical.choose_spec h).1,
              (Classical.choose_spec h).2.1, (Classical.choose_spec h).2.2⟩
        let q : ℕ → {p : P // p ∈ G} := Nat.rec ⟨g 0, hg_mem 0⟩ fun k prev ↦
          ⟨(step k prev.1 prev.2).1, (step k prev.1 prev.2).2.1⟩
        have hq_mono : Monotone (fun k : ℕ ↦ (q k).1.down.carrier) :=
          monotone_nat_of_le_succ fun k ↦ (step k (q k).1 (q k).2).2.2.1
        have hsub_q : (⋃ p ∈ G₀, p.down.carrier) ⊆ ⋃ k : ℕ, (q k).1.down.carrier := by
          rintro x hx
          obtain ⟨p, hpG₀, hxp⟩ := Set.mem_iUnion₂.mp hx
          obtain ⟨k, rfl⟩ : p ∈ Set.range g := hg ▸ hpG₀
          refine Set.mem_iUnion.mpr ⟨k, ?_⟩
          cases k with
          | zero => exact hxp
          | succ m => exact (step m (q m).1 (q m).2).2.2.2 hxp
        refine (measure_mono hsub_q).trans ?_
        rw [hq_mono.measure_iUnion]
        exact iSup_le fun k ↦ (q k).1.down.volume_lt.le
    exact not_le_of_gt hε_lt ((measure_mono hsub).trans hvol_le)

/-- Indexed-family form of Lebesgue-null additivity under `MA(κ)`. -/
theorem MartinsAxiom.volume_iUnion_eq_zero {κ : Cardinal.{u}} (hMA : MartinsAxiom.{u} κ)
    {ι : Type w} (N : ι → Set ℝ) (hnull : ∀ i, MeasureTheory.volume (N i) = 0)
    (hcard : Cardinal.lift.{u, w} #ι ≤ Cardinal.lift.{w, u} κ) :
    MeasureTheory.volume (⋃ i, N i) = 0 := by
  rw [← Set.sUnion_range]
  refine hMA.volume_sUnion_eq_zero (by rintro _ ⟨i, rfl⟩; exact hnull i) ?_
  have h1 : Cardinal.lift.{w, u} (Cardinal.lift.{u, 0} #(Set.range N)) ≤
      Cardinal.lift.{0, max u w} (Cardinal.lift.{u, w} #ι) := by
    simpa only [Cardinal.lift_lift] using
      Cardinal.lift_le.{u, max 0 w}.mpr (Cardinal.mk_range_le_lift (f := N))
  have h2 : Cardinal.lift.{0, max u w} (Cardinal.lift.{u, w} #ι) ≤
      Cardinal.lift.{w, u} κ := by
    simpa only [Cardinal.lift_lift] using Cardinal.lift_le.{0, max u w}.mpr hcard
  exact Cardinal.lift_le.{w, u}.mp (h1.trans h2)

/-- Under `Cardinal.MartinsAxiom κ` (`κ : Cardinal.{0}`), `κ < Cardinal.addLebesgueNull`. -/
theorem MartinsAxiom.lt_addLebesgueNull {κ : Cardinal.{0}} (hMA : MartinsAxiom.{0} κ) :
    κ < addLebesgueNull :=
  lt_addLebesgueNull_iff.mpr fun 𝒩 hnull hcard ↦
    hMA.volume_sUnion_eq_zero hnull (by simpa using hcard)

end MartinsAxiomNullAdditivity

end Cardinal

/-! ### 5. Proper Forcing Axiom Consequences and Classical Witnesses -/

namespace Forcing

section PFAConsequences

/-- Under the Proper Forcing Axiom `PFA`, Martin's Axiom holds at `ℵ₁` (`PFA → MA(ℵ₁)`). -/
theorem ProperForcingAxiom.martinsAxiom_aleph1 (hpfa : ProperForcingAxiom.{u}) :
    Cardinal.MartinsAxiom.{u} (Cardinal.aleph 1) := hpfa.martinsAxiom_aleph_one

/-- Under the Proper Forcing Axiom `PFA`, $2^{\aleph_0} \ge \aleph_2$. -/
theorem ProperForcingAxiom.aleph_two_le_two_power_aleph0 (hpfa : ProperForcingAxiom.{u}) :
    (Cardinal.aleph 2 : Cardinal.{u}) ≤ (2 : Cardinal.{u}) ^ ℵ₀ := by
  rw [Cardinal.two_power_aleph0]; exact hpfa.aleph_two_le_continuum

/-- Under `PFA`, $\aleph_1 < \mathrm{cov}(\mathcal{M})$. -/
theorem ProperForcingAxiom.lt_covMeager_aleph_one (hpfa : ProperForcingAxiom.{0}) :
    Cardinal.aleph 1 < Cardinal.covMeager := hpfa.martinsAxiom_aleph_one.lt_covMeager

/-- Under `PFA`, $\aleph_1 < \mathrm{add}(\mathcal{N})$. -/
theorem ProperForcingAxiom.lt_addLebesgueNull_aleph_one (hpfa : ProperForcingAxiom.{0}) :
    Cardinal.aleph 1 < Cardinal.addLebesgueNull := hpfa.martinsAxiom_aleph_one.lt_addLebesgueNull

/-- Under `PFA`, every union of at most $\aleph_1$ meager subsets of a second-countable space is
meager. -/
theorem ProperForcingAxiom.isMeagre_sUnion_of_le_aleph_one (hpfa : ProperForcingAxiom.{u})
    {X : Type v} [TopologicalSpace X] [SecondCountableTopology X]
    {ℳ : Set (Set X)} (hM : ∀ M ∈ ℳ, IsMeagre M)
    (hcard : Cardinal.lift.{u, v} #ℳ ≤ Cardinal.lift.{v, u} (Cardinal.aleph 1 : Cardinal.{u})) :
    IsMeagre (⋃₀ ℳ) :=
  hpfa.martinsAxiom_aleph_one.isMeagre_sUnion_of_secondCountable hM hcard

/-- Under `PFA`, every union of at most $\aleph_1$ Lebesgue-null subsets of `ℝ` has measure `0`. -/
theorem ProperForcingAxiom.volume_sUnion_eq_zero_of_le_aleph_one (hpfa : ProperForcingAxiom.{u})
    {𝒩 : Set (Set ℝ)} (hnull : ∀ N ∈ 𝒩, MeasureTheory.volume N = 0)
    (hcard : Cardinal.lift.{u, 0} #𝒩 ≤ (Cardinal.aleph 1 : Cardinal.{u})) :
    MeasureTheory.volume (⋃₀ 𝒩) = 0 :=
  hpfa.martinsAxiom_aleph_one.volume_sUnion_eq_zero hnull hcard

end PFAConsequences

section ClassicalWitnesses

/-- Non-degenerate positive witness for ordinal-indexed finite-support iterations: the constant
$\omega$-iteration of `BinaryTreeCond` is nonempty, nontrivial, and satisfies `HasCCC`. -/
theorem nontrivial_hasCCC_finiteSupportIter_witness :
    let I := FiniteSupportIter.const (ω : Ordinal.{0}) BinaryTreeCond
    Nonempty (I.Poset ω) ∧ Nontrivial (I.Poset ω) ∧ HasCCC (I.Poset ω) := by
  intro I
  have : Countable BinaryTreeCond :=
    Countable.of_equiv (List Bool) ⟨BinaryTreeCond.mk, BinaryTreeCond.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hccc : HasCCC (I.Poset ω) := hasCCC_of_orderIso_univ I.posetOrderIso
    (CountableSupportIter.hasCCC_finiteSupportPoset_constIter_of_countable BinaryTreeCond)
  let a₀ : (ω : Ordinal.{0}).ToType := Ordinal.ToType.mk ⟨0, Ordinal.omega0_pos⟩
  let f : (ω : Ordinal.{0}).ToType → BinaryTreeCond := fun a ↦ if a = a₀ then ⟨[true]⟩ else ⊤
  have hsupp : ∀ a, f a ≠ ⊤ → a = a₀ := fun a ha ↦ by_contra fun ha0 ↦ ha (ite_eq_right ha0)
  let qCond : CountableSupportCond (fun _ : (ω : Ordinal.{0}).ToType ↦ BinaryTreeCond) :=
    ⟨f, (Set.finite_singleton a₀).countable.mono fun a ha ↦ hsupp a ha⟩
  let qPos : CountableSupportPoset I.toIter := ⟨qCond⟩
  have hfin : (qPos.supp : Set (ω : Ordinal.{0}).ToType).Finite :=
    (Set.finite_singleton a₀).subset fun a ha ↦ hsupp a ha
  let q : I.Poset ω := ⟨⟨qPos, hfin⟩, fun a ha ↦
    False.elim (not_lt_of_ge ha (Ordinal.ToType.mk.symm a).2)⟩
  refine ⟨⟨⊤⟩, ⟨q, ⊤, fun hEq ↦ ?_⟩, hccc⟩
  have h0 := congrArg (fun p : I.Poset ω ↦ (p.toPoset.1 a₀).val) hEq
  have hq_val : (q.toPoset.1 a₀).val = [true] := by
    change (if a₀ = a₀ then ({ val := [true] } : BinaryTreeCond) else ⊤).val = [true]
    simp
  have htop_val : ((⊤ : I.Poset ω).toPoset.1 a₀).val = [] := binaryTreeCond_top_val
  rw [hq_val, htop_val] at h0
  exact List.cons_ne_nil true [] h0

/-- Non-degenerate positive witness for the Amoeba poset: `AmoebaPoset 1` is nonempty, nontrivial,
and satisfies `HasCCC`. -/
theorem nontrivial_hasCCC_amoebaPoset_one_witness :
    Nonempty (AmoebaPoset 1) ∧ Nontrivial (AmoebaPoset 1) ∧ HasCCC (AmoebaPoset 1) :=
  ⟨AmoebaPoset.nonempty_of_pos (zero_lt_one : (0 : ℝ≥0∞) < 1),
   AmoebaPoset.nontrivial_of_pos (zero_lt_one : (0 : ℝ≥0∞) < 1),
   AmoebaPoset.hasCCC 1⟩

/-- Non-degenerate positive witness for the Cohen poset: `CohenPoset ℕ` is nonempty, nontrivial,
satisfies `HasCCC` (hence is proper), and is not $\omega$-closed. -/
theorem nontrivial_hasCCC_cohenPoset_witness :
    Nonempty (CohenPoset ℕ) ∧ Nontrivial (CohenPoset ℕ) ∧ HasCCC (CohenPoset ℕ) ∧
      IsProper (CohenPoset ℕ) ∧ ¬ IsOmegaClosed (CohenPoset ℕ) :=
  ⟨⟨⊤⟩, nontrivial_cohenPoset_nat_witness.1, nontrivial_cohenPoset_nat_witness.2.2.2.2,
    inferInstance, not_isOmegaClosed_cohenPoset_nat⟩

/-- Non-degenerate negative witnesses: `ProperForcingAxiomAt 𝔠` and
`ProperForcingAxiomAt ℵ₂` fail in ZFC, and `LevyCollapse (Set ℕ)` is nontrivial and not proper. -/
theorem not_properForcingAxiomAt_continuum_witness :
    ¬ ProperForcingAxiomAt (Cardinal.continuum : Cardinal.{u}) ∧
      ¬ ProperForcingAxiomAt (Cardinal.aleph 2 : Cardinal.{u}) ∧
      Nontrivial (LevyCollapse (Set ℕ)) ∧ ¬ IsProper (LevyCollapse (Set ℕ)) :=
  ⟨not_properForcingAxiomAt_continuum,
   not_properForcingAxiomAt_aleph_two,
   nontrivial_not_isProper_levyCollapse_set_nat.1,
   nontrivial_not_isProper_levyCollapse_set_nat.2⟩

end ClassicalWitnesses

end Forcing
