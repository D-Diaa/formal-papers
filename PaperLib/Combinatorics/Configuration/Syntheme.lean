module

public import PaperLib.Combinatorics.Configuration.LeviGraph

import Mathlib.Data.Finset.Powerset

/-!
# Sylvester's Duads, Synthemes, Totals, Cremona--Richmond Polarity, and Tutte's 8-Cage

This module develops Sylvester's combinatorial hierarchy of *duads*, *synthemes*, and *syntheme
totals* on an arbitrary type `α`, constructs the symmetric partial linear `{15_3}`
Cremona--Richmond configuration together with its canonical total-pair duality and polarity when
`Fintype.card α = 6`, and proves that its Levi incidence graph is Tutte's `(3, 8)`-cage
(connected, `3`-regular on `30` vertices and `45` edges, of girth `8`), under standard Lean
axioms.

## Mathematical references

- J. J. Sylvester, Philos. Mag. **24** (1844), 285--296; H. W. Richmond, Quart. J. Pure Appl.
  Math. **31** (1900), 125--160; W. T. Tutte, Proc. Cambridge Philos. Soc. **43** (1947),
  459--474; H. S. M. Coxeter, Bull. Amer. Math. Soc. **56** (1950), 413--455 and Proc. Roy. Soc.
  London Ser. A **247** (1958), 279--293.

## Main declarations

- `Configuration.Duad`, `Configuration.Syntheme`, `Configuration.SynthemeTotal`,
  `Configuration.Duad.mkOfNe`, `Configuration.Duad.mapEquiv`, `Configuration.Syntheme.mapEquiv`,
  `Configuration.duadSynthemeIso`, `Configuration.SynthemeTotal.mapEquiv`,
  `Configuration.card_duad`, `Configuration.fintypeCard_duad`.
- `Configuration.natCard_duad_of_card_eq_six`, `Configuration.natCard_syntheme_of_card_eq_six`,
  `Configuration.every_elem_mem_unique_duad_of_syntheme`,
  `Configuration.partialLinear_duad_syntheme_of_card_eq_six`,
  `Configuration.isSymmetricConfig_duad_syntheme_of_card_eq_six`,
  `Configuration.every_duad_mem_unique_syntheme_of_total`,
  `Configuration.natCard_synthemeTotal_of_card_eq_six`,
  `Configuration.existsUnique_mem_inter_of_ne`, `Configuration.duadSynthemeTotalEquiv`,
  `Configuration.synthemeTotalConfigIso`, `Configuration.cremonaRichmondPolarityFinSix`,
  `Configuration.isPolarity_cremonaRichmondPolarityFinSix`,
  `Configuration.exists_polarity_duad_syntheme`.
- `Configuration.isRegularOfDegree_leviGraph_duad_syntheme`,
  `Configuration.card_edgeFinset_leviGraph_duad_syntheme`,
  `Configuration.connected_leviGraph_duad_syntheme`,
  `Configuration.egirth_leviGraph_duad_syntheme`, `Configuration.girth_leviGraph_duad_syntheme`,
  `Configuration.not_partialLinear_duad_syntheme_finEight`,
  `Configuration.egirth_leviGraph_duad_syntheme_finEight`.
-/

public section

namespace Configuration

/-! ### 1. Duads, synthemes, and syntheme totals on an arbitrary type -/

/-- A *duad* (Sylvester 1844) on `α` is an unordered pair of distinct elements of `α`. -/
@[ext] structure Duad (α : Type*) where
  /-- The underlying `2`-element finite subset of `α`. -/
  elems : Finset α
  /-- Every duad has cardinality `2`. -/
  card_elems : elems.card = 2

section GeneralCarriers
variable {α β : Type*}

/-- Decidable equality on `Configuration.Duad α` induced by `DecidableEq α`. -/
instance instDecidableEqDuad [DecidableEq α] : DecidableEq (Duad α) :=
  fun d₁ d₂ ↦ decidable_of_iff (d₁.elems = d₂.elems) Duad.ext_iff.symm

/-- Element-duad incidence `x ∈ d` defined as membership in `d.elems`. -/
instance instMembershipDuad (α : Type*) : Membership α (Duad α) := ⟨fun d x ↦ x ∈ d.elems⟩

@[simp, grind =] lemma mem_duad_iff {d : Duad α} {x : α} : x ∈ d ↔ x ∈ d.elems := by rfl

/-- Decidable membership of elements of `α` in a duad `d : Duad α`. -/
instance instDecidableMemDuad [DecidableEq α] (x : α) (d : Duad α) : Decidable (x ∈ d) :=
  inferInstanceAs (Decidable (x ∈ d.elems))

/-- Computable `Fintype` structure on `Configuration.Duad α` via `2`-subsets of `Finset.univ`. -/
instance instFintypeDuad (α : Type*) [Fintype α] : Fintype (Duad α) :=
  Fintype.ofEquiv {s : Finset α // s ∈ (Finset.univ : Finset α).powersetCard 2}
    ⟨fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩,
      fun d ↦ ⟨d.elems, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, d.card_elems⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Configuration.Duad α` is finite whenever `α` is finite. -/
instance instFiniteDuad (α : Type*) [Finite α] : Finite (Duad α) := by
  cases nonempty_fintype α; infer_instance

/-- Construct the duad `{a, b}` from `h : a ≠ b` without requiring `DecidableEq α`. -/
def Duad.mkOfNe {a b : α} (h : a ≠ b) : Duad α :=
  ⟨Finset.cons a {b} (Finset.notMem_singleton.mpr h), by simp⟩

/-- Membership in `Duad.mkOfNe h` is disjunction of equality with `a` or `b`. -/
@[grind =] lemma Duad.mem_mkOfNe {a b x : α} (h : a ≠ b) :
    x ∈ Duad.mkOfNe h ↔ x = a ∨ x = b := by
  change x ∈ Finset.cons a {b} (Finset.notMem_singleton.mpr h) ↔ _; simp

@[simp, grind =] lemma Duad.mem_elems_mkOfNe {a b x : α} (h : a ≠ b) :
    x ∈ (Duad.mkOfNe h).elems ↔ x = a ∨ x = b := Duad.mem_mkOfNe h

/-- `Duad.mkOfNe` is symmetric in its two arguments. -/
lemma Duad.mkOfNe_comm {a b : α} (h : a ≠ b) : Duad.mkOfNe h = Duad.mkOfNe h.symm := by
  ext x; simp [or_comm]

/-- Every duad arises as `Duad.mkOfNe h` for two distinct elements of `α`. -/
lemma Duad.exists_mkOfNe (d : Duad α) : ∃ (a b : α) (h : a ≠ b), d = Duad.mkOfNe h := by
  classical obtain ⟨a, b, h, hab⟩ := Finset.card_eq_two.mp d.card_elems
  exact ⟨a, b, h, by ext x; simp [hab]⟩

/-- Functorial equivalence `Duad α ≃ Duad β` induced by `e : α ≃ β`. -/
def Duad.mapEquiv (e : α ≃ β) : Duad α ≃ Duad β :=
  ⟨fun d ↦ ⟨d.elems.map e.toEmbedding, by simp [d.card_elems]⟩,
    fun d ↦ ⟨d.elems.map e.symm.toEmbedding, by simp [d.card_elems]⟩,
    fun d ↦ by ext x; simp, fun d ↦ by ext x; simp⟩

@[simp, grind =] lemma Duad.elems_mapEquiv (e : α ≃ β) (d : Duad α) :
    (Duad.mapEquiv e d).elems = d.elems.map e.toEmbedding := by rfl

lemma Duad.mem_mapEquiv (e : α ≃ β) {d : Duad α} {y : β} :
    y ∈ Duad.mapEquiv e d ↔ e.symm y ∈ d := by
  rw [mem_duad_iff, mem_duad_iff, Duad.elems_mapEquiv, Finset.mem_map_equiv]

@[grind =] lemma Duad.apply_mem_mapEquiv (e : α ≃ β) {d : Duad α} {x : α} :
    e x ∈ Duad.mapEquiv e d ↔ x ∈ d := by simp

@[simp, grind =] lemma Duad.mapEquiv_symm (e : α ≃ β) :
    (Duad.mapEquiv e).symm = Duad.mapEquiv e.symm := by rfl

@[simp] lemma Duad.mapEquiv_mkOfNe (e : α ≃ β) {a b : α} (h : a ≠ b) :
    Duad.mapEquiv e (Duad.mkOfNe h) = Duad.mkOfNe (e.injective.ne h) := by
  ext y; rw [Duad.elems_mapEquiv, Finset.mem_map_equiv, Duad.mem_elems_mkOfNe,
    Duad.mem_elems_mkOfNe, e.symm_apply_eq, e.symm_apply_eq]

/-- Number of duads on `α` (`Fintype.card`) equals `(Fintype.card α).choose 2`. -/
theorem fintypeCard_duad (α : Type*) [Fintype α] :
    Fintype.card (Duad α) = (Fintype.card α).choose 2 := by
  let eqv : Duad α ≃ {s : Finset α // s ∈ (Finset.univ : Finset α).powersetCard 2} :=
    ⟨fun d ↦ ⟨d.elems, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, d.card_elems⟩⟩,
      fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr eqv, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Cardinal `Nat.card (Duad α)` on any `Fintype` `α` equals `(Fintype.card α).choose 2`. -/
theorem card_duad (α : Type*) [Fintype α] : Nat.card (Duad α) = (Fintype.card α).choose 2 := by
  rw [Nat.card_eq_fintype_card, fintypeCard_duad]

/-- A *syntheme* (Sylvester 1844) on `α` is an unordered triple of pairwise disjoint duads. -/
@[ext] structure Syntheme (α : Type*) where
  /-- The underlying `3`-element finite set of duads. -/
  duads : Finset (Duad α)
  /-- Every syntheme contains `3` duads. -/
  card_duads : duads.card = 3
  /-- Distinct duads in a syntheme are disjoint subsets of `α`. -/
  pairwise_disjoint :
    ∀ ⦃d₁⦄, d₁ ∈ duads → ∀ ⦃d₂⦄, d₂ ∈ duads → d₁ ≠ d₂ → Disjoint d₁.elems d₂.elems

/-- Decidable equality on `Configuration.Syntheme α` induced by `DecidableEq α`. -/
instance instDecidableEqSyntheme [DecidableEq α] : DecidableEq (Syntheme α) :=
  fun s₁ s₂ ↦ decidable_of_iff (s₁.duads = s₂.duads) Syntheme.ext_iff.symm

/-- Duad-syntheme incidence `d ∈ s` defined as membership in `s.duads`. -/
instance instMembershipSyntheme (α : Type*) : Membership (Duad α) (Syntheme α) :=
  ⟨fun s d ↦ d ∈ s.duads⟩

@[simp, grind =] lemma mem_syntheme_iff {s : Syntheme α} {d : Duad α} : d ∈ s ↔ d ∈ s.duads := by
  rfl

/-- Decidable incidence between duads and synthemes. -/
instance instDecidableMemSyntheme [DecidableEq α] (d : Duad α) (s : Syntheme α) :
    Decidable (d ∈ s) := inferInstanceAs (Decidable (d ∈ s.duads))

/-- Computable `Fintype` structure on `Configuration.Syntheme α` via filtered `3`-subsets. -/
instance instFintypeSyntheme (α : Type*) [Fintype α] [DecidableEq α] : Fintype (Syntheme α) :=
  Fintype.ofEquiv
    {u : Finset (Duad α) // u ∈ ((Finset.univ : Finset (Duad α)).powersetCard 3).filter
      (fun u ↦ ∀ d₁ ∈ u, ∀ d₂ ∈ u, d₁ ≠ d₂ → Disjoint d₁.elems d₂.elems)}
    ⟨fun u ↦ ⟨u.1, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp u.2).1).2,
        (Finset.mem_filter.mp u.2).2⟩,
      fun s ↦ ⟨s.duads, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.card_duads⟩, s.pairwise_disjoint⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Configuration.Syntheme α` is finite whenever `α` is finite. -/
instance instFiniteSyntheme (α : Type*) [Finite α] : Finite (Syntheme α) := by
  classical cases nonempty_fintype α; infer_instance

private def mapSynthemeAux (e : α ≃ β) (s : Syntheme α) : Syntheme β :=
  ⟨s.duads.map (Duad.mapEquiv e).toEmbedding, by simp [s.card_duads], fun _ hd₁ _ hd₂ hne ↦ by
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_map.mp hd₁; obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_map.mp hd₂
    simp only [Equiv.coe_toEmbedding, Duad.elems_mapEquiv, Finset.disjoint_left,
      Finset.mem_map_equiv]
    exact fun _ h₁ h₂ ↦
      Finset.disjoint_left.mp (s.pairwise_disjoint hc₁ hc₂ (by rintro rfl; exact hne rfl)) h₁ h₂⟩

/-- Functorial equivalence `Syntheme α ≃ Syntheme β` induced by `e : α ≃ β`. -/
def Syntheme.mapEquiv (e : α ≃ β) : Syntheme α ≃ Syntheme β :=
  ⟨mapSynthemeAux e, mapSynthemeAux e.symm, fun s ↦ by ext d; simp [mapSynthemeAux],
    fun s ↦ by ext d; simp [mapSynthemeAux]⟩

@[simp, grind =] lemma Syntheme.duads_mapEquiv (e : α ≃ β) (s : Syntheme α) :
    (Syntheme.mapEquiv e s).duads = s.duads.map (Duad.mapEquiv e).toEmbedding := by rfl

lemma Syntheme.mem_mapEquiv (e : α ≃ β) {s : Syntheme α} {d : Duad β} :
    d ∈ Syntheme.mapEquiv e s ↔ Duad.mapEquiv e.symm d ∈ s := by
  rw [mem_syntheme_iff, mem_syntheme_iff, Syntheme.duads_mapEquiv, ← Duad.mapEquiv_symm,
    Finset.mem_map_equiv]

@[grind =] lemma Syntheme.apply_mem_mapEquiv (e : α ≃ β) {s : Syntheme α} {d : Duad α} :
    Duad.mapEquiv e d ∈ Syntheme.mapEquiv e s ↔ d ∈ s := by
  rw [Syntheme.mem_mapEquiv, ← Duad.mapEquiv_symm, Equiv.symm_apply_apply]

@[simp, grind =] lemma Syntheme.mapEquiv_symm (e : α ≃ β) :
    (Syntheme.mapEquiv e).symm = Syntheme.mapEquiv e.symm := by rfl

/-- Incidence configuration isomorphism `(Duad α, Syntheme α) ≃ (Duad β, Syntheme β)`. -/
def duadSynthemeIso (e : α ≃ β) : Iso (Duad α) (Syntheme α) (Duad β) (Syntheme β) :=
  ⟨Duad.mapEquiv e, Syntheme.mapEquiv e, Syntheme.apply_mem_mapEquiv e⟩

@[simp, grind =] lemma duadSynthemeIso_pointEquiv (e : α ≃ β) :
    (duadSynthemeIso e).pointEquiv = Duad.mapEquiv e := by rfl

@[simp, grind =] lemma duadSynthemeIso_lineEquiv (e : α ≃ β) :
    (duadSynthemeIso e).lineEquiv = Syntheme.mapEquiv e := by rfl

@[simp, grind =] lemma duadSynthemeIso_symm (e : α ≃ β) :
    (duadSynthemeIso e).symm = duadSynthemeIso e.symm := by rfl

/-- A *syntheme total* (Sylvester 1844) on `α` is a `5`-element set of pairwise duad-disjoint
synthemes (for `|α| = 6`, a `1`-factorization of $K_6$). -/
@[ext] structure SynthemeTotal (α : Type*) where
  /-- The underlying `5`-element finite set of synthemes. -/
  synthemes : Finset (Syntheme α)
  /-- Every syntheme total contains `5` synthemes. -/
  card_synthemes : synthemes.card = 5
  /-- Distinct synthemes in a total share no common duads. -/
  pairwise_disjoint :
    ∀ ⦃s₁⦄, s₁ ∈ synthemes → ∀ ⦃s₂⦄, s₂ ∈ synthemes → s₁ ≠ s₂ → Disjoint s₁.duads s₂.duads

/-- Decidable equality on `Configuration.SynthemeTotal α` induced by `DecidableEq α`. -/
instance instDecidableEqSynthemeTotal [DecidableEq α] : DecidableEq (SynthemeTotal α) :=
  fun t₁ t₂ ↦ decidable_of_iff (t₁.synthemes = t₂.synthemes) SynthemeTotal.ext_iff.symm

/-- Syntheme-total incidence `s ∈ T` defined as membership in `T.synthemes`. -/
instance instMembershipSynthemeTotal (α : Type*) : Membership (Syntheme α) (SynthemeTotal α) :=
  ⟨fun T s ↦ s ∈ T.synthemes⟩

@[simp, grind =] lemma mem_synthemeTotal_iff {T : SynthemeTotal α} {s : Syntheme α} :
    s ∈ T ↔ s ∈ T.synthemes := by rfl

/-- Decidable membership of a syntheme in a syntheme total. -/
instance instDecidableMemSynthemeTotal [DecidableEq α] (s : Syntheme α) (T : SynthemeTotal α) :
    Decidable (s ∈ T) := inferInstanceAs (Decidable (s ∈ T.synthemes))

/-- Computable `Fintype` structure on `Configuration.SynthemeTotal α` via filtered `5`-subsets. -/
instance instFintypeSynthemeTotal (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype (SynthemeTotal α) :=
  Fintype.ofEquiv
    {u : Finset (Syntheme α) // u ∈ ((Finset.univ : Finset (Syntheme α)).powersetCard 5).filter
      (fun u ↦ ∀ s₁ ∈ u, ∀ s₂ ∈ u, s₁ ≠ s₂ → Disjoint s₁.duads s₂.duads)}
    ⟨fun u ↦ ⟨u.1, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp u.2).1).2,
        (Finset.mem_filter.mp u.2).2⟩,
      fun T ↦ ⟨T.synthemes, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.card_synthemes⟩,
          T.pairwise_disjoint⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- `Configuration.SynthemeTotal α` is finite whenever `α` is finite. -/
instance instFiniteSynthemeTotal (α : Type*) [Finite α] : Finite (SynthemeTotal α) := by
  classical cases nonempty_fintype α; infer_instance

private def mapSynthemeTotalAux (e : α ≃ β) (T : SynthemeTotal α) : SynthemeTotal β :=
  ⟨T.synthemes.map (Syntheme.mapEquiv e).toEmbedding, by simp [T.card_synthemes],
    fun _ hs₁ _ hs₂ hne ↦ by
      obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_map.mp hs₁
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_map.mp hs₂
      simp only [Equiv.coe_toEmbedding, Syntheme.duads_mapEquiv, Finset.disjoint_left,
        Finset.mem_map_equiv]
      exact fun _ h₁ h₂ ↦ Finset.disjoint_left.mp
        (T.pairwise_disjoint hc₁ hc₂ (by rintro rfl; exact hne rfl)) h₁ h₂⟩

/-- Functorial equivalence `SynthemeTotal α ≃ SynthemeTotal β` induced by `e : α ≃ β`. -/
def SynthemeTotal.mapEquiv (e : α ≃ β) : SynthemeTotal α ≃ SynthemeTotal β :=
  ⟨mapSynthemeTotalAux e, mapSynthemeTotalAux e.symm,
    fun T ↦ by ext s; simp [mapSynthemeTotalAux], fun T ↦ by ext s; simp [mapSynthemeTotalAux]⟩

@[simp, grind =] lemma SynthemeTotal.synthemes_mapEquiv (e : α ≃ β) (T : SynthemeTotal α) :
    (SynthemeTotal.mapEquiv e T).synthemes =
      T.synthemes.map (Syntheme.mapEquiv e).toEmbedding := by rfl

lemma SynthemeTotal.mem_mapEquiv (e : α ≃ β) {T : SynthemeTotal α} {s : Syntheme β} :
    s ∈ SynthemeTotal.mapEquiv e T ↔ Syntheme.mapEquiv e.symm s ∈ T := by
  rw [mem_synthemeTotal_iff, mem_synthemeTotal_iff, SynthemeTotal.synthemes_mapEquiv,
    ← Syntheme.mapEquiv_symm, Finset.mem_map_equiv]

@[grind =] lemma SynthemeTotal.apply_mem_mapEquiv (e : α ≃ β) {T : SynthemeTotal α}
    {s : Syntheme α} : Syntheme.mapEquiv e s ∈ SynthemeTotal.mapEquiv e T ↔ s ∈ T := by
  rw [SynthemeTotal.mem_mapEquiv, ← Syntheme.mapEquiv_symm, Equiv.symm_apply_apply]

@[simp, grind =] lemma SynthemeTotal.mapEquiv_symm (e : α ≃ β) :
    (SynthemeTotal.mapEquiv e).symm = SynthemeTotal.mapEquiv e.symm := by rfl

/-! ### 2. Cremona--Richmond `{15_3}` configuration, syntheme totals, and polarity -/

private lemma ne_of_disjoint_duad {a b : Duad α} (hab : Disjoint a.elems b.elems) : a ≠ b :=
  fun h ↦ by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [a.card_elems]; decide)
    exact Finset.disjoint_left.mp hab hx (h ▸ hx)

private def mkSynthemeOfDisjoint {d₁ d₂ d₃ : Duad α} (h₁₂ : Disjoint d₁.elems d₂.elems)
    (h₁₃ : Disjoint d₁.elems d₃.elems) (h₂₃ : Disjoint d₂.elems d₃.elems) : Syntheme α :=
  ⟨Finset.cons d₁ (Finset.cons d₂ {d₃} (Finset.notMem_singleton.mpr (ne_of_disjoint_duad h₂₃)))
    (by simp [ne_of_disjoint_duad h₁₂, ne_of_disjoint_duad h₁₃]), by simp, fun a ha b hb hab ↦ by
    simp only [Finset.mem_cons, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | assumption | exact ‹Disjoint _ _›.symm⟩

private lemma mem_mkSynthemeOfDisjoint {d₁ d₂ d₃ d : Duad α}
    (h₁₂ : Disjoint d₁.elems d₂.elems) (h₁₃ : Disjoint d₁.elems d₃.elems)
    (h₂₃ : Disjoint d₂.elems d₃.elems) :
    d ∈ mkSynthemeOfDisjoint h₁₂ h₁₃ h₂₃ ↔ d = d₁ ∨ d = d₂ ∨ d = d₃ := by
  rw [mem_syntheme_iff]; simp [mkSynthemeOfDisjoint]

private def mkSynthemeOfSix (a₁ b₁ a₂ b₂ a₃ b₃ : α)
    (hab₁ : a₁ ≠ b₁ := by decide) (hab₂ : a₂ ≠ b₂ := by decide) (hab₃ : a₃ ≠ b₃ := by decide)
    (h₁₂ : Disjoint (Duad.mkOfNe hab₁).elems (Duad.mkOfNe hab₂).elems := by decide)
    (h₁₃ : Disjoint (Duad.mkOfNe hab₁).elems (Duad.mkOfNe hab₃).elems := by decide)
    (h₂₃ : Disjoint (Duad.mkOfNe hab₂).elems (Duad.mkOfNe hab₃).elems := by decide) :
    Syntheme α := mkSynthemeOfDisjoint h₁₂ h₁₃ h₂₃

private lemma exists_partner_of_mem_duad {x : α} {d : Duad α} (hx : x ∈ d) :
    ∃ (a : α) (ha : x ≠ a), d = Duad.mkOfNe ha := by
  obtain ⟨u, v, huv, rfl⟩ := d.exists_mkOfNe
  rcases (Duad.mem_mkOfNe huv).mp hx with rfl | rfl
  · exact ⟨v, huv, rfl⟩
  · exact ⟨u, huv.symm, Duad.mkOfNe_comm huv⟩

end GeneralCarriers

section SixElements
variable {α : Type*} [Fintype α]

/-- When `Fintype.card α = 6`, there are `15` duads (`Fintype.card`). -/
theorem fintypeCard_duad_of_card_eq_six (hcard : Fintype.card α = 6) :
    Fintype.card (Duad α) = 15 := by rw [fintypeCard_duad, hcard]; decide

/-- When `Fintype.card α = 6`, there are `15` duads (`Nat.card`). -/
theorem natCard_duad_of_card_eq_six (hcard : Fintype.card α = 6) : Nat.card (Duad α) = 15 := by
  rw [card_duad, hcard]; decide

/-- When `Fintype.card α = 6`, the three disjoint duads of any syntheme `s` partition `α`: every
`x : α` belongs to a unique `d ∈ s`. -/
theorem every_elem_mem_unique_duad_of_syntheme (hcard : Fintype.card α = 6) (s : Syntheme α)
    (x : α) : ∃! d : Duad α, d ∈ s ∧ x ∈ d := by
  classical
  have hpd : (s.duads : Set (Duad α)).PairwiseDisjoint Duad.elems :=
    fun _ hd₁ _ hd₂ hne ↦ s.pairwise_disjoint hd₁ hd₂ hne
  have hbi : (s.duads.biUnion Duad.elems).card = Fintype.card α := by
    rw [Finset.card_biUnion hpd, hcard]
    simp_rw [Duad.card_elems, Finset.sum_const, smul_eq_mul, s.card_duads]
  obtain ⟨d, hd, hx⟩ :=
    Finset.mem_biUnion.mp ((Finset.eq_univ_of_card _ hbi).symm ▸ Finset.mem_univ x)
  exact ⟨d, ⟨hd, hx⟩, fun d' ⟨hd', hx'⟩ ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (s.pairwise_disjoint hd' hd hne) hx' hx⟩

private lemma existsUnique_syntheme_of_disjoint (hcard : Fintype.card α = 6) {d₁ d₂ : Duad α}
    (hdisj : Disjoint d₁.elems d₂.elems) : ∃! s : Syntheme α, d₁ ∈ s ∧ d₂ ∈ s := by
  classical
  have hcu : (d₁.elems ∪ d₂.elems).card = 4 := by
    rw [Finset.card_union_of_disjoint hdisj, d₁.card_elems, d₂.card_elems]
  let d₃ : Duad α := ⟨(d₁.elems ∪ d₂.elems)ᶜ, by rw [Finset.card_compl, hcard, hcu]⟩
  have h₁₃ : Disjoint d₁.elems d₃.elems := Disjoint.mono_right
    (Finset.compl_subset_compl.mpr Finset.subset_union_left) disjoint_compl_right
  have h₂₃ : Disjoint d₂.elems d₃.elems := Disjoint.mono_right
    (Finset.compl_subset_compl.mpr Finset.subset_union_right) disjoint_compl_right
  refine ⟨mkSynthemeOfDisjoint hdisj h₁₃ h₂₃,
    ⟨(mem_mkSynthemeOfDisjoint _ _ _).mpr (Or.inl rfl),
      (mem_mkSynthemeOfDisjoint _ _ _).mpr (Or.inr (Or.inl rfl))⟩, fun s ⟨hd₁, hd₂⟩ ↦ ?_⟩
  have hsub : (mkSynthemeOfDisjoint hdisj h₁₃ h₂₃).duads ⊆ s.duads := fun d hd ↦ by
    rcases (mem_mkSynthemeOfDisjoint hdisj h₁₃ h₂₃).mp hd with rfl | rfl | rfl
    · exact hd₁
    · exact hd₂
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [d₃.card_elems]; decide)
      obtain ⟨d', ⟨hd', hx'⟩, -⟩ := every_elem_mem_unique_duad_of_syntheme hcard s x
      have hne₁ : d' ≠ d₁ := fun h ↦
        (Finset.mem_compl.mp hx) (Finset.mem_union_left _ (h ▸ hx'))
      have hne₂ : d' ≠ d₂ := fun h ↦
        (Finset.mem_compl.mp hx) (Finset.mem_union_right _ (h ▸ hx'))
      have hsub' : d'.elems ⊆ d₃.elems := fun y hy ↦ Finset.mem_compl.mpr
        (mt Finset.mem_union.mp (not_or.mpr
          ⟨Finset.disjoint_left.mp (s.pairwise_disjoint hd' hd₁ hne₁) hy,
            Finset.disjoint_left.mp (s.pairwise_disjoint hd' hd₂ hne₂) hy⟩))
      exact Duad.ext (Finset.eq_of_subset_of_card_le hsub'
        (by rw [d₃.card_elems, d'.card_elems])) ▸ hd'
  exact (Syntheme.ext (Finset.eq_of_subset_of_card_le hsub
    (by rw [s.card_duads, (mkSynthemeOfDisjoint hdisj h₁₃ h₂₃).card_duads]))).symm

/-- When `Fintype.card α = 6`, `(Duad α, Syntheme α)` is partial linear. -/
theorem partialLinear_duad_syntheme_of_card_eq_six (hcard : Fintype.card α = 6) :
    PartialLinear (Duad α) (Syntheme α) where
  eq_or_eq {d₁ d₂ s₁ s₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    by_cases hd : d₁ = d₂
    · exact Or.inl hd
    · obtain ⟨s, -, hs⟩ :=
        existsUnique_syntheme_of_disjoint hcard (s₁.pairwise_disjoint h₁₁ h₂₁ hd)
      exact Or.inr ((hs s₁ ⟨h₁₁, h₂₁⟩).trans (hs s₂ ⟨h₁₂, h₂₂⟩).symm)

end SixElements

/-- Global `PartialLinear` instance for `(Duad (Fin 6), Syntheme (Fin 6))`. -/
instance instPartialLinearDuadSynthemeFinSix : PartialLinear (Duad (Fin 6)) (Syntheme (Fin 6)) :=
  partialLinear_duad_syntheme_of_card_eq_six (by simp)

private def finSixSyntheme : Fin 15 → Syntheme (Fin 6) :=
  ![mkSynthemeOfSix 5 0 1 4 2 3, mkSynthemeOfSix 5 1 2 0 3 4, mkSynthemeOfSix 5 2 3 1 4 0,
    mkSynthemeOfSix 5 3 4 2 0 1, mkSynthemeOfSix 5 4 0 3 1 2, mkSynthemeOfSix 5 0 1 2 3 4,
    mkSynthemeOfSix 5 1 2 3 4 0, mkSynthemeOfSix 5 2 3 4 0 1, mkSynthemeOfSix 5 3 4 0 1 2,
    mkSynthemeOfSix 5 4 0 1 2 3, mkSynthemeOfSix 5 0 1 3 2 4, mkSynthemeOfSix 5 1 2 4 3 0,
    mkSynthemeOfSix 5 2 3 0 4 1, mkSynthemeOfSix 5 3 4 1 0 2, mkSynthemeOfSix 5 4 0 2 1 3]

private lemma injective_finSixSyntheme : Function.Injective finSixSyntheme :=
  List.nodup_ofFn.mp (by decide)

private lemma surjective_finSixSyntheme : Function.Surjective finSixSyntheme := by
  have hex : ∀ (a b : Fin 6) (ha : (5 : Fin 6) ≠ a),
      let m : Fin 6 := if a = 0 then 1 else 0
      ∀ (hb : m ≠ b), Disjoint (Duad.mkOfNe ha).elems (Duad.mkOfNe hb).elems →
        ∃ k : Fin 15, Duad.mkOfNe ha ∈ finSixSyntheme k ∧ Duad.mkOfNe hb ∈ finSixSyntheme k := by
    decide
  intro s
  obtain ⟨d₁, ⟨hd₁s, h5⟩, -⟩ := every_elem_mem_unique_duad_of_syntheme (by simp) s 5
  obtain ⟨a, ha, rfl⟩ := exists_partner_of_mem_duad h5
  let m : Fin 6 := if a = 0 then 1 else 0
  have hm_not : m ∉ Duad.mkOfNe ha := by
    rw [Duad.mem_mkOfNe]; by_cases h0 : a = 0 <;> simp [m, h0, Ne.symm]
  obtain ⟨d₂, ⟨hd₂s, hm⟩, -⟩ := every_elem_mem_unique_duad_of_syntheme (by simp) s m
  obtain ⟨b, hb, rfl⟩ := exists_partner_of_mem_duad hm
  have hne : Duad.mkOfNe ha ≠ Duad.mkOfNe hb := fun h ↦
    hm_not (h ▸ (Duad.mem_mkOfNe hb).mpr (Or.inl rfl))
  obtain ⟨k, hk₁, hk₂⟩ := hex a b ha hb (s.pairwise_disjoint hd₁s hd₂s hne)
  exact ⟨k, PartialLinear.eq_of_ne_point hne hk₁ hk₂ hd₁s hd₂s⟩

private noncomputable def finSixSynthemeEquiv : Fin 15 ≃ Syntheme (Fin 6) :=
  Equiv.ofBijective finSixSyntheme ⟨injective_finSixSyntheme, surjective_finSixSyntheme⟩

/-- Global `IsSymmetricConfig` instance of degree `3` for `(Duad (Fin 6), Syntheme (Fin 6))`. -/
instance instIsSymmetricConfigDuadSynthemeFinSix :
    IsSymmetricConfig (Duad (Fin 6)) (Syntheme (Fin 6)) 3 where
  lineCount_eq d := by
    have hc3 : ∀ d' : Duad (Fin 6),
        ((Finset.univ : Finset (Fin 15)).filter (d' ∈ finSixSyntheme ·)).card = 3 := by decide
    change Nat.card {s : Syntheme (Fin 6) // d ∈ s} = 3
    have heq : {k : Fin 15 // k ∈ (Finset.univ : Finset (Fin 15)).filter (d ∈ finSixSyntheme ·)} ≃
        {s : Syntheme (Fin 6) // d ∈ s} :=
      ⟨fun k ↦ ⟨finSixSynthemeEquiv k.1, (Finset.mem_filter.mp k.2).2⟩,
        fun s ↦ ⟨finSixSynthemeEquiv.symm s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (show finSixSyntheme (finSixSynthemeEquiv.symm s.1) = s.1 from
            finSixSynthemeEquiv.apply_symm_apply s.1).symm ▸ s.2⟩⟩,
        fun k ↦ Subtype.ext (finSixSynthemeEquiv.symm_apply_apply k.1),
        fun s ↦ Subtype.ext (finSixSynthemeEquiv.apply_symm_apply s.1)⟩
    rw [← Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe, hc3 d]
  pointCount_eq s := by
    change Nat.card {d : Duad (Fin 6) // d ∈ s} = 3
    rw [Nat.card_congr ⟨fun d ↦ (⟨d.1, d.2⟩ : ↥s.duads), fun d ↦ ⟨d.1, d.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Nat.card_eq_fintype_card, Fintype.card_coe, s.card_duads]

section SixTotalsAndLevi
variable {α : Type*} [Fintype α]

/-- When `Fintype.card α = 6`, `(Duad α, Syntheme α)` is a `3`-symmetric configuration. -/
theorem isSymmetricConfig_duad_syntheme_of_card_eq_six (hcard : Fintype.card α = 6) :
    IsSymmetricConfig (Duad α) (Syntheme α) 3 :=
  ((duadSynthemeIso (Fintype.equivFinOfCardEq hcard)).isSymmetricConfig_iff).mpr inferInstance

/-- When `Fintype.card α = 6`, there are `15` synthemes (`Fintype.card`). -/
theorem fintypeCard_syntheme_of_card_eq_six [DecidableEq α] (hcard : Fintype.card α = 6) :
    Fintype.card (Syntheme α) = 15 := by
  rw [Fintype.card_congr (Syntheme.mapEquiv (Fintype.equivFinOfCardEq hcard)),
    ← Fintype.card_congr finSixSynthemeEquiv, Fintype.card_fin]

/-- When `Fintype.card α = 6`, there are `15` synthemes (`Nat.card`). -/
theorem natCard_syntheme_of_card_eq_six (hcard : Fintype.card α = 6) :
    Nat.card (Syntheme α) = 15 := by
  classical rw [Nat.card_eq_fintype_card, fintypeCard_syntheme_of_card_eq_six hcard]

/-- When `Fintype.card α = 6`, every syntheme total `T : SynthemeTotal α` partitions all `15`
duads of `α`: each duad belongs to a unique syntheme in `T`. -/
theorem every_duad_mem_unique_syntheme_of_total (hcard : Fintype.card α = 6)
    (T : SynthemeTotal α) (d : Duad α) : ∃! s : Syntheme α, s ∈ T ∧ d ∈ s := by
  classical
  have hpd : (T.synthemes : Set (Syntheme α)).PairwiseDisjoint Syntheme.duads :=
    fun _ hs₁ _ hs₂ hne ↦ T.pairwise_disjoint hs₁ hs₂ hne
  have hbi : (T.synthemes.biUnion Syntheme.duads).card = Fintype.card (Duad α) := by
    rw [Finset.card_biUnion hpd, fintypeCard_duad_of_card_eq_six hcard]
    simp_rw [Syntheme.card_duads, Finset.sum_const, smul_eq_mul, T.card_synthemes]
  obtain ⟨s, hs, hd⟩ :=
    Finset.mem_biUnion.mp ((Finset.eq_univ_of_card _ hbi).symm ▸ Finset.mem_univ d)
  exact ⟨s, ⟨hs, hd⟩, fun s' ⟨hs', hd'⟩ ↦ by
    by_contra hne; exact Finset.disjoint_left.mp (T.pairwise_disjoint hs' hs hne) hd' hd⟩

end SixTotalsAndLevi

private def finSixStarterTotal : SynthemeTotal (Fin 6) :=
  ⟨(Finset.univ : Finset (Fin 5)).map
      ⟨fun i ↦ finSixSyntheme ⟨i.1, Nat.lt_trans i.2 (by decide)⟩,
        fun _ _ hij ↦ Fin.ext (Fin.mk.inj (injective_finSixSyntheme hij))⟩,
    by simp, fun s₁ hs₁ s₂ hs₂ hne ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hs₁; obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hs₂
      have hij : i ≠ j := by rintro rfl; exact hne rfl
      revert i j hij; decide⟩

private def finSixTotal (i : Fin 6) : SynthemeTotal (Fin 6) :=
  SynthemeTotal.mapEquiv (Equiv.swap 5 i) finSixStarterTotal

private def finSixSpokeSyntheme (a : Fin 5) (r : Fin 3) : Syntheme (Fin 6) :=
  finSixSyntheme ⟨5 * r.1 + a.1, by omega⟩

private def lookupFinSixTotal (r₀ r₁ : Fin 3) : Fin 6 :=
  let u := (Finset.univ : Finset (Fin 6)).filter fun i ↦
    finSixSpokeSyntheme 0 r₀ ∈ finSixTotal i ∧ finSixSpokeSyntheme 1 r₁ ∈ finSixTotal i
  if h : u.Nonempty then u.min' h else 0

private lemma bijective_finSixTotal : Function.Bijective finSixTotal := by
  refine ⟨List.nodup_ofFn.mp (by decide), fun T ↦ ?_⟩
  have hsp_idx : ∀ (a : Fin 5) (k : Fin 15),
      Duad.mkOfNe (Fin.ne_of_gt (Nat.lt_of_lt_of_le a.2 (by decide)) :
        (5 : Fin 6) ≠ ⟨a.1, by omega⟩) ∈ finSixSyntheme k →
      ∃ r : Fin 3, finSixSyntheme k = finSixSpokeSyntheme a r := by decide
  have hsp : ∀ a : Fin 5, ∃ r : Fin 3, finSixSpokeSyntheme a r ∈ T := fun a ↦ by
    obtain ⟨s, ⟨hsT, hds⟩, -⟩ := every_duad_mem_unique_syntheme_of_total (by simp) T
      (Duad.mkOfNe (Fin.ne_of_gt (Nat.lt_of_lt_of_le a.2 (by decide)) :
        (5 : Fin 6) ≠ ⟨a.1, by omega⟩))
    obtain ⟨k, rfl⟩ := surjective_finSixSyntheme s
    obtain ⟨r, hr⟩ := hsp_idx a k hds; exact ⟨r, hr ▸ hsT⟩
  obtain ⟨r₀, hr₀⟩ := hsp 0; obtain ⟨r₁, hr₁⟩ := hsp 1; obtain ⟨r₂, hr₂⟩ := hsp 2
  obtain ⟨r₃, hr₃⟩ := hsp 3; obtain ⟨r₄, hr₄⟩ := hsp 4
  have hall : ∀ a₀ a₁ a₂ a₃ a₄ : Fin 3,
      let u : Finset (Syntheme (Fin 6)) :=
        {finSixSpokeSyntheme 0 a₀, finSixSpokeSyntheme 1 a₁, finSixSpokeSyntheme 2 a₂,
         finSixSpokeSyntheme 3 a₃, finSixSpokeSyntheme 4 a₄}
      (∀ x ∈ u, ∀ y ∈ u, x ≠ y → Disjoint x.duads y.duads) →
      u = (finSixTotal (lookupFinSixTotal a₀ a₁)).synthemes := by decide
  let u5 : Finset (Syntheme (Fin 6)) :=
    {finSixSpokeSyntheme 0 r₀, finSixSpokeSyntheme 1 r₁, finSixSpokeSyntheme 2 r₂,
     finSixSpokeSyntheme 3 r₃, finSixSpokeSyntheme 4 r₄}
  have hsub : u5 ⊆ T.synthemes := fun s hs ↦ by
    simp only [u5, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hu5_eq : u5 = (finSixTotal (lookupFinSixTotal r₀ r₁)).synthemes :=
    hall r₀ r₁ r₂ r₃ r₄ fun x hx y hy hxy ↦ T.pairwise_disjoint (hsub hx) (hsub hy) hxy
  exact ⟨lookupFinSixTotal r₀ r₁, SynthemeTotal.ext
    (Finset.eq_of_subset_of_card_le (hu5_eq ▸ hsub)
      (by rw [T.card_synthemes, (finSixTotal _).card_synthemes]))⟩

private noncomputable def finSixTotalEquiv : Fin 6 ≃ SynthemeTotal (Fin 6) :=
  Equiv.ofBijective finSixTotal bijective_finSixTotal

private def finSixPolaritySyntheme (d : Duad (Fin 6)) : Syntheme (Fin 6) :=
  let sSet := (Finset.univ : Finset (Fin 15)).filter fun k ↦
    ∀ i ∈ d.elems, finSixSyntheme k ∈ finSixTotal i
  if h : sSet.Nonempty then finSixSyntheme (sSet.min' h) else finSixSyntheme 0

private lemma finSixPolaritySyntheme_bijective : Function.Bijective finSixPolaritySyntheme :=
  (Fintype.bijective_iff_injective_and_card finSixPolaritySyntheme).mpr
    ⟨by decide, by rw [fintypeCard_duad_of_card_eq_six (by simp),
      fintypeCard_syntheme_of_card_eq_six (by simp)]⟩

private lemma finSixPolaritySyntheme_mem_total : ∀ (i j : Fin 6) (hij : i ≠ j),
    finSixPolaritySyntheme (Duad.mkOfNe hij) ∈ finSixTotal i ∧
    finSixPolaritySyntheme (Duad.mkOfNe hij) ∈ finSixTotal j := by decide

private lemma finSixPolaritySyntheme_symm_mem :
    ∀ d₁ d₂ : Duad (Fin 6), d₁ ∈ finSixPolaritySyntheme d₂ ↔ d₂ ∈ finSixPolaritySyntheme d₁ := by
  decide

private lemma card_inter_finSixTotal :
    ∀ i j : Fin 6, i ≠ j → ((finSixTotal i).synthemes ∩ (finSixTotal j).synthemes).card = 1 := by
  decide

private noncomputable def finSixPolarityEquiv : Duad (Fin 6) ≃ Syntheme (Fin 6) :=
  Equiv.ofBijective finSixPolaritySyntheme finSixPolaritySyntheme_bijective

/-- Explicit polarity on `(Duad (Fin 6), Syntheme (Fin 6))`, sending each duad `{i, j}` to the
unique common syntheme of the `i`-th and `j`-th syntheme totals. -/
noncomputable def cremonaRichmondPolarityFinSix :
    Iso (Duad (Fin 6)) (Syntheme (Fin 6)) (Dual (Syntheme (Fin 6))) (Dual (Duad (Fin 6))) where
  pointEquiv := finSixPolarityEquiv.trans Dual.toDual
  lineEquiv := finSixPolarityEquiv.symm.trans Dual.toDual
  mem_iff' {d s} := by
    change Dual.toDual (finSixPolarityEquiv d) ∈
      Dual.toDual (finSixPolarityEquiv.symm s) ↔ d ∈ s
    rw [Dual.mem_toDual]
    have hsym := finSixPolaritySyntheme_symm_mem (finSixPolarityEquiv.symm s) d
    change finSixPolarityEquiv.symm s ∈ finSixPolaritySyntheme d ↔ d ∈ s
    rw [hsym]; change d ∈ finSixPolarityEquiv (finSixPolarityEquiv.symm s) ↔ d ∈ s
    rw [finSixPolarityEquiv.apply_symm_apply]

/-- `Configuration.cremonaRichmondPolarityFinSix` is an involutive polarity. -/
theorem isPolarity_cremonaRichmondPolarityFinSix : IsPolarity cremonaRichmondPolarityFinSix :=
  fun d ↦ by
    change Dual.toDual (finSixPolarityEquiv.symm (Dual.ofDual (Dual.toDual
      (finSixPolarityEquiv d)))) = Dual.toDual d
    simp

section PolarityAndCage
variable {α : Type*} [Fintype α]

/-- When `Fintype.card α = 6`, there are `6` syntheme totals (`Fintype.card`). -/
theorem fintypeCard_synthemeTotal_of_card_eq_six [DecidableEq α] (hcard : Fintype.card α = 6) :
    Fintype.card (SynthemeTotal α) = 6 := by
  rw [Fintype.card_congr (SynthemeTotal.mapEquiv (Fintype.equivFinOfCardEq hcard)),
    ← Fintype.card_congr finSixTotalEquiv, Fintype.card_fin]

/-- When `Fintype.card α = 6`, there are `6` syntheme totals (`Nat.card`). -/
theorem natCard_synthemeTotal_of_card_eq_six (hcard : Fintype.card α = 6) :
    Nat.card (SynthemeTotal α) = 6 := by
  classical rw [Nat.card_eq_fintype_card, fintypeCard_synthemeTotal_of_card_eq_six hcard]

private noncomputable def totalEquivOfCardEqSix (hcard : Fintype.card α = 6) :
    SynthemeTotal α ≃ Fin 6 :=
  (SynthemeTotal.mapEquiv (Fintype.equivFinOfCardEq hcard)).trans finSixTotalEquiv.symm

/-- Canonical bijection `Duad (SynthemeTotal α) ≃ Syntheme α` when `Fintype.card α = 6`, sending
each unordered pair of distinct totals `{T₁, T₂}` to their unique common syntheme. -/
noncomputable def duadSynthemeTotalEquiv (hcard : Fintype.card α = 6) :
    Duad (SynthemeTotal α) ≃ Syntheme α :=
  (Duad.mapEquiv (totalEquivOfCardEqSix hcard)).trans
    (finSixPolarityEquiv.trans (Syntheme.mapEquiv (Fintype.equivFinOfCardEq hcard).symm))

/-- Evaluating `duadSynthemeTotalEquiv` on `Duad.mkOfNe hne` yields `s` iff `s ∈ T₁ ∧ s ∈ T₂`. -/
@[simp] lemma duadSynthemeTotalEquiv_mkOfNe_eq_iff (hcard : Fintype.card α = 6)
    {T₁ T₂ : SynthemeTotal α} (hne : T₁ ≠ T₂) {s : Syntheme α} :
    duadSynthemeTotalEquiv hcard (Duad.mkOfNe hne) = s ↔ s ∈ T₁ ∧ s ∈ T₂ := by
  let e := Fintype.equivFinOfCardEq hcard; let τ := totalEquivOfCardEqSix hcard
  have hij : τ T₁ ≠ τ T₂ := τ.injective.ne hne
  have hT₁ : finSixTotal (τ T₁) = SynthemeTotal.mapEquiv e T₁ :=
    finSixTotalEquiv.apply_symm_apply _
  have hT₂ : finSixTotal (τ T₂) = SynthemeTotal.mapEquiv e T₂ :=
    finSixTotalEquiv.apply_symm_apply _
  have hmap : duadSynthemeTotalEquiv hcard (Duad.mkOfNe hne) =
      Syntheme.mapEquiv e.symm (finSixPolaritySyntheme (Duad.mkOfNe hij)) := by
    change Syntheme.mapEquiv e.symm
      (finSixPolarityEquiv (Duad.mapEquiv τ (Duad.mkOfNe hne))) = _
    rw [Duad.mapEquiv_mkOfNe]; rfl
  obtain ⟨s₀, hs₀_eq⟩ := Finset.card_eq_one.mp (card_inter_finSixTotal (τ T₁) (τ T₂) hij)
  have hpol_s₀ : finSixPolaritySyntheme (Duad.mkOfNe hij) = s₀ := by
    have hp := finSixPolaritySyntheme_mem_total (τ T₁) (τ T₂) hij
    exact Finset.mem_singleton.mp (hs₀_eq ▸ Finset.mem_inter.mpr ⟨hp.1, hp.2⟩)
  rw [hmap, hpol_s₀]
  refine ⟨fun h ↦ ?_, fun ⟨hs₁, hs₂⟩ ↦ ?_⟩
  · have hm : s₀ ∈ (finSixTotal (τ T₁)).synthemes ∩ (finSixTotal (τ T₂)).synthemes :=
      hs₀_eq ▸ Finset.mem_singleton_self s₀
    rw [Finset.mem_inter, hT₁, hT₂] at hm; subst h
    exact ⟨(SynthemeTotal.mem_mapEquiv e).mp hm.1, (SynthemeTotal.mem_mapEquiv e).mp hm.2⟩
  · have hm : Syntheme.mapEquiv e s ∈
        (finSixTotal (τ T₁)).synthemes ∩ (finSixTotal (τ T₂)).synthemes := by
      rw [Finset.mem_inter, hT₁, hT₂]
      exact ⟨(SynthemeTotal.apply_mem_mapEquiv e).mpr hs₁,
        (SynthemeTotal.apply_mem_mapEquiv e).mpr hs₂⟩
    have hms : Syntheme.mapEquiv e s = s₀ := Finset.mem_singleton.mp (hs₀_eq ▸ hm)
    rw [← hms, ← Syntheme.mapEquiv_symm]
    exact (Syntheme.mapEquiv e).symm_apply_apply s

/-- When `Fintype.card α = 6`, any two distinct syntheme totals share a unique common syntheme. -/
theorem existsUnique_mem_inter_of_ne {T₁ T₂ : SynthemeTotal α} (hcard : Fintype.card α = 6)
    (hne : T₁ ≠ T₂) : ∃! s : Syntheme α, s ∈ T₁ ∧ s ∈ T₂ :=
  ⟨duadSynthemeTotalEquiv hcard (Duad.mkOfNe hne),
    (duadSynthemeTotalEquiv_mkOfNe_eq_iff hcard hne).mp rfl,
    fun _ hs ↦ ((duadSynthemeTotalEquiv_mkOfNe_eq_iff hcard hne).mpr hs).symm⟩

/-- Canonical incidence isomorphism between `(Duad (SynthemeTotal α), Syntheme (SynthemeTotal α))`
and `(Dual (Syntheme α), Dual (Duad α))` when `Fintype.card α = 6`. -/
noncomputable def synthemeTotalConfigIso (hcard : Fintype.card α = 6) :
    Iso (Duad (SynthemeTotal α)) (Syntheme (SynthemeTotal α))
      (Dual (Syntheme α)) (Dual (Duad α)) :=
  ((duadSynthemeIso (totalEquivOfCardEqSix hcard)).trans cremonaRichmondPolarityFinSix).trans
    (duadSynthemeIso (Fintype.equivFinOfCardEq hcard).symm).dual

@[simp] lemma synthemeTotalConfigIso_pointEquiv (hcard : Fintype.card α = 6) :
    (synthemeTotalConfigIso hcard).pointEquiv =
      (duadSynthemeTotalEquiv hcard).trans Dual.toDual := by ext D; rfl

/-- Every Cremona--Richmond configuration `(Duad α, Syntheme α)` with `Fintype.card α = 6` admits
an involutive polarity. -/
theorem exists_polarity_duad_syntheme (hcard : Fintype.card α = 6) :
    ∃ π : Iso (Duad α) (Syntheme α) (Dual (Syntheme α)) (Dual (Duad α)), IsPolarity π := by
  let e := duadSynthemeIso (Fintype.equivFinOfCardEq hcard)
  refine ⟨(e.trans cremonaRichmondPolarityFinSix).trans e.symm.dual, fun d ↦ ?_⟩
  have hpol := congrArg Dual.ofDual (isPolarity_cremonaRichmondPolarityFinSix (e.pointEquiv d))
  change e.symm.dual.lineEquiv (cremonaRichmondPolarityFinSix.lineEquiv
    (e.lineEquiv (Dual.ofDual (e.symm.dual.pointEquiv
      (cremonaRichmondPolarityFinSix.pointEquiv (e.pointEquiv d)))))) = Dual.toDual d
  rw [show e.lineEquiv (Dual.ofDual (e.symm.dual.pointEquiv
      (cremonaRichmondPolarityFinSix.pointEquiv (e.pointEquiv d)))) =
      Dual.ofDual (cremonaRichmondPolarityFinSix.pointEquiv (e.pointEquiv d)) from
    e.lineEquiv.apply_symm_apply _]
  exact Dual.ofDual.injective
    ((congrArg e.symm.pointEquiv hpol).trans (e.pointEquiv.symm_apply_apply d))

/-! ### 3. Tutte's 8-cage Levi graph and sharpness on `Fin 8` -/

/-- When `Fintype.card α = 6`, `leviGraph (Duad α) (Syntheme α)` is `3`-regular. -/
theorem isRegularOfDegree_leviGraph_duad_syntheme
    [(leviGraph (Duad α) (Syntheme α)).LocallyFinite] (hcard : Fintype.card α = 6) :
    (leviGraph (Duad α) (Syntheme α)).IsRegularOfDegree 3 :=
  isRegularOfDegree_leviGraph_iff.mpr (isSymmetricConfig_duad_syntheme_of_card_eq_six hcard)

/-- When `Fintype.card α = 6`, `leviGraph (Duad α) (Syntheme α)` has `45` edges. -/
theorem card_edgeFinset_leviGraph_duad_syntheme [DecidableEq α] (hcard : Fintype.card α = 6) :
    (leviGraph (Duad α) (Syntheme α)).edgeFinset.card = 45 := by
  have hreg := isRegularOfDegree_leviGraph_duad_syntheme hcard
  have hsum := (leviGraph (Duad α) (Syntheme α)).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Duad α ⊕ Syntheme α, (leviGraph (Duad α) (Syntheme α)).degree v = 90 := by
    simp_rw [hreg.degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      fintypeCard_duad_of_card_eq_six hcard, fintypeCard_syntheme_of_card_eq_six hcard,
      smul_eq_mul]
  omega

/-- When `Fintype.card α = 6`, `leviGraph (Duad α) (Syntheme α)` is connected. -/
theorem connected_leviGraph_duad_syntheme (hcard : Fintype.card α = 6) :
    (leviGraph (Duad α) (Syntheme α)).Connected := by
  classical
  have hdisj_reach : ∀ {c₁ c₂ : Duad α}, Disjoint c₁.elems c₂.elems →
      (leviGraph (Duad α) (Syntheme α)).Reachable (Sum.inl c₁) (Sum.inl c₂) := fun hdisj ↦ by
    obtain ⟨s, ⟨hc₁, hc₂⟩, -⟩ := existsUnique_syntheme_of_disjoint hcard hdisj
    exact (SimpleGraph.Adj.reachable (leviGraph_adj_inl_inr.mpr hc₁)).trans
      (SimpleGraph.Adj.reachable (leviGraph_adj_inr_inl.mpr hc₂))
  have hduad_reach : ∀ d₁ d₂ : Duad α,
      (leviGraph (Duad α) (Syntheme α)).Reachable (Sum.inl d₁) (Sum.inl d₂) := fun d₁ d₂ ↦ by
    by_cases hdisj : Disjoint d₁.elems d₂.elems
    · exact hdisj_reach hdisj
    · have hle : (d₁.elems ∪ d₂.elems).card ≤ 4 :=
        (Finset.card_union_le _ _).trans (by rw [d₁.card_elems, d₂.card_elems])
      have hge : 2 ≤ ((d₁.elems ∪ d₂.elems)ᶜ).card := by rw [Finset.card_compl, hcard]; omega
      obtain ⟨e, he_sub, he_card⟩ := Finset.exists_subset_card_eq hge
      let d₃ : Duad α := ⟨e, he_card⟩
      have hd₁₃ : Disjoint d₁.elems d₃.elems := Disjoint.mono_right
        (he_sub.trans (Finset.compl_subset_compl.mpr Finset.subset_union_left))
        disjoint_compl_right
      have hd₃₂ : Disjoint d₃.elems d₂.elems := (Disjoint.mono_right
        (he_sub.trans (Finset.compl_subset_compl.mpr Finset.subset_union_right))
        disjoint_compl_right).symm
      exact (hdisj_reach hd₁₃).trans (hdisj_reach hd₃₂)
  have hs_reach : ∀ s : Syntheme α, ∃ d : Duad α,
      (leviGraph (Duad α) (Syntheme α)).Reachable (Sum.inr s) (Sum.inl d) := fun s ↦ by
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by rw [s.card_duads]; decide)
    exact ⟨d, SimpleGraph.Adj.reachable (leviGraph_adj_inr_inl.mpr hd)⟩
  obtain ⟨d₀⟩ : Nonempty (Duad α) :=
    (Nat.card_pos_iff.mp (by rw [natCard_duad_of_card_eq_six hcard]; decide)).1
  have : Nonempty (Duad α ⊕ Syntheme α) := ⟨Sum.inl d₀⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  rcases u with d₁ | s₁ <;> rcases v with d₂ | s₂
  · exact hduad_reach d₁ d₂
  · obtain ⟨d₂, hr⟩ := hs_reach s₂; exact (hduad_reach d₁ d₂).trans hr.symm
  · obtain ⟨d₁, hr⟩ := hs_reach s₁; exact hr.trans (hduad_reach d₁ d₂)
  · obtain ⟨d₁, hr₁⟩ := hs_reach s₁; obtain ⟨d₂, hr₂⟩ := hs_reach s₂
    exact hr₁.trans ((hduad_reach d₁ d₂).trans hr₂.symm)

private lemma no_six_cycle_leviGraph_duad_syntheme (hcard : Fintype.card α = 6)
    (u : Duad α ⊕ Syntheme α) (w : (leviGraph (Duad α) (Syntheme α)).Walk u u)
    (hw : w.IsCycle) : w.length ≠ 6 := by
  have hpl := partialLinear_duad_syntheme_of_card_eq_six hcard
  have key : ∀ {d₁ d₂ d₃ : Duad α} {s₁ s₂ s₃ : Syntheme α},
      d₁ ≠ d₂ → d₂ ≠ d₃ → d₁ ≠ d₃ → s₁ ≠ s₂ →
      d₁ ∈ s₁ → d₂ ∈ s₁ → d₂ ∈ s₂ → d₃ ∈ s₂ → d₃ ∈ s₃ → d₁ ∈ s₃ → False := by
    intro d₁ d₂ d₃ s₁ s₂ s₃ hd₁₂ hd₂₃ hd₁₃ hs₁₂ h11 h21 h22 h32 h33 h13
    let s₀ := mkSynthemeOfDisjoint (s₁.pairwise_disjoint h11 h21 hd₁₂)
      (s₃.pairwise_disjoint h13 h33 hd₁₃) (s₂.pairwise_disjoint h22 h32 hd₂₃)
    have h₁ : s₁ = s₀ := @PartialLinear.eq_of_ne_point _ _ _ hpl _ _ _ _ hd₁₂ h11 h21
      ((mem_mkSynthemeOfDisjoint _ _ _).mpr (Or.inl rfl))
      ((mem_mkSynthemeOfDisjoint _ _ _).mpr (Or.inr (Or.inl rfl)))
    have h₂ : s₂ = s₀ := @PartialLinear.eq_of_ne_point _ _ _ hpl _ _ _ _ hd₂₃ h22 h32
      ((mem_mkSynthemeOfDisjoint _ _ _).mpr (Or.inr (Or.inl rfl)))
      ((mem_mkSynthemeOfDisjoint _ _ _).mpr (Or.inr (Or.inr rfl)))
    exact hs₁₂ (h₁.trans h₂.symm)
  intro hlen
  rcases w with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | ⟨hd, _ | ⟨he, _ | ⟨hf, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp at hlen
  rename_i v₁ v₂ v₃ v₄ v₅
  have hnd := hw.support_nodup
  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, hv₁₃, _, hv₁₅, _⟩, ⟨_, hv₂₄, _, hv₂u⟩, ⟨_, hv₃₅, _⟩, ⟨_, hv₄u⟩, _, _⟩ := hnd
  rcases u with d₁ | s₁
  · rcases v₁ with _ | s₁; · exact ha
    rcases v₂ with d₂ | _; swap; · exact hb
    rcases v₃ with _ | s₂; · exact hc
    rcases v₄ with d₃ | _; swap; · exact hd
    rcases v₅ with _ | s₃; · exact he
    exact key (fun h ↦ hv₂u (congrArg Sum.inl h.symm)) (fun h ↦ hv₂₄ (congrArg Sum.inl h))
      (fun h ↦ hv₄u (congrArg Sum.inl h.symm)) (fun h ↦ hv₁₃ (congrArg Sum.inr h))
      ha hb hc hd he hf
  · rcases v₁ with d₁ | _; swap; · exact ha
    rcases v₂ with _ | s₂; · exact hb
    rcases v₃ with d₂ | _; swap; · exact hc
    rcases v₄ with _ | s₃; · exact hd
    rcases v₅ with d₃ | _; swap; · exact he
    exact key (fun h ↦ hv₁₃ (congrArg Sum.inl h)) (fun h ↦ hv₃₅ (congrArg Sum.inl h))
      (fun h ↦ hv₁₅ (congrArg Sum.inl h)) (fun h ↦ hv₂₄ (congrArg Sum.inr h))
      hb hc hd he hf ha

end PolarityAndCage

private lemma egirth_leviGraph_duad_syntheme_finSix_le_eight :
    (leviGraph (Duad (Fin 6)) (Syntheme (Fin 6))).egirth ≤ 8 := by
  let d₁ := Duad.mkOfNe (by decide : (0 : Fin 6) ≠ 1)
  let d₂ := Duad.mkOfNe (by decide : (2 : Fin 6) ≠ 3)
  let d₃ := Duad.mkOfNe (by decide : (0 : Fin 6) ≠ 4)
  let d₄ := Duad.mkOfNe (by decide : (2 : Fin 6) ≠ 5)
  let s₁ : Syntheme (Fin 6) := mkSynthemeOfSix 0 1 2 3 4 5
  let s₂ : Syntheme (Fin 6) := mkSynthemeOfSix 2 3 0 4 1 5
  let s₃ : Syntheme (Fin 6) := mkSynthemeOfSix 0 4 2 5 1 3
  let s₄ : Syntheme (Fin 6) := mkSynthemeOfSix 2 5 0 1 3 4
  let c : (leviGraph (Duad (Fin 6)) (Syntheme (Fin 6))).Walk (Sum.inl d₁) (Sum.inl d₁) :=
    .cons (leviGraph_adj_inl_inr.mpr (by decide : d₁ ∈ s₁))
      (.cons (leviGraph_adj_inr_inl.mpr (by decide : d₂ ∈ s₁))
        (.cons (leviGraph_adj_inl_inr.mpr (by decide : d₂ ∈ s₂))
          (.cons (leviGraph_adj_inr_inl.mpr (by decide : d₃ ∈ s₂))
            (.cons (leviGraph_adj_inl_inr.mpr (by decide : d₃ ∈ s₃))
              (.cons (leviGraph_adj_inr_inl.mpr (by decide : d₄ ∈ s₃))
                (.cons (leviGraph_adj_inl_inr.mpr (by decide : d₄ ∈ s₄))
                  (.cons (leviGraph_adj_inr_inl.mpr (by decide : d₁ ∈ s₄)) .nil)))))))
  have hnd : c.tail.support.Nodup := by
    change ([Sum.inr s₁, Sum.inl d₂, Sum.inr s₂, Sum.inl d₃, Sum.inr s₃, Sum.inl d₄,
      Sum.inr s₄, Sum.inl d₁] : List (Duad (Fin 6) ⊕ Syntheme (Fin 6))).Nodup
    decide
  exact (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by rw [SimpleGraph.Walk.isPath_def]; exact hnd, by decide⟩).egirth_le_length

/-- **Tutte's 8-cage extended girth theorem.** When `Fintype.card α = 6`, the Levi incidence graph
of `(Duad α, Syntheme α)` has extended girth `8`. -/
theorem egirth_leviGraph_duad_syntheme {α : Type*} [Fintype α] (hcard : Fintype.card α = 6) :
    (leviGraph (Duad α) (Syntheme α)).egirth = 8 := by
  refine le_antisymm ?_ ?_
  · let gIso := (duadSynthemeIso (Fintype.equivFinOfCardEq hcard).symm).leviGraphIso
    have hfin := egirth_leviGraph_duad_syntheme_finSix_le_eight
    have hnot_acyc : ¬ (leviGraph (Duad (Fin 6)) (Syntheme (Fin 6))).IsAcyclic := by
      rw [← SimpleGraph.egirth_eq_top]; exact (lt_of_le_of_lt hfin (by decide)).ne
    obtain ⟨u, w, hw, hgw⟩ := SimpleGraph.exists_egirth_eq_length.mpr hnot_acyc
    calc (leviGraph (Duad α) (Syntheme α)).egirth
        ≤ (w.map gIso.toHom).length := (hw.map gIso.injective).egirth_le_length
      _ = w.length := by rw [w.length_map]
      _ = (leviGraph (Duad (Fin 6)) (Syntheme (Fin 6))).egirth := hgw.symm
      _ ≤ 8 := hfin
  · rw [SimpleGraph.le_egirth]; intro u w hw
    have h6 := six_le_egirth_leviGraph_iff_partialLinear.mpr
      (partialLinear_duad_syntheme_of_card_eq_six hcard)
    have hlen6 : 6 ≤ w.length := Nat.cast_le.mp (SimpleGraph.le_egirth.mp h6 u w hw)
    have hne6 := no_six_cycle_leviGraph_duad_syntheme hcard u w hw
    obtain ⟨m, hm⟩ := even_length_walk_leviGraph_self w
    change ((8 : ℕ) : ℕ∞) ≤ (w.length : ℕ∞); exact Nat.cast_le.mpr (by omega)

/-- **Tutte's 8-cage girth theorem.** When `Fintype.card α = 6`, `leviGraph (Duad α) (Syntheme α)`
has `ℕ`-valued girth `8`. -/
theorem girth_leviGraph_duad_syntheme {α : Type*} [Fintype α] (hcard : Fintype.card α = 6) :
    (leviGraph (Duad α) (Syntheme α)).girth = 8 := by
  rw [SimpleGraph.girth, egirth_leviGraph_duad_syntheme hcard]; rfl

/-- **Sharpness on `Fin 8`.** `(Duad (Fin 8), Syntheme (Fin 8))` is not partial linear because
`{{0, 1}, {2, 3}, {4, 5}}` and `{{0, 1}, {2, 3}, {6, 7}}` share two distinct duads. -/
theorem not_partialLinear_duad_syntheme_finEight :
    ¬ PartialLinear (Duad (Fin 8)) (Syntheme (Fin 8)) := fun hpl ↦ by
  let d₁ := Duad.mkOfNe (by decide : (0 : Fin 8) ≠ 1)
  let d₂ := Duad.mkOfNe (by decide : (2 : Fin 8) ≠ 3)
  let s₁ : Syntheme (Fin 8) := mkSynthemeOfSix 0 1 2 3 4 5
  let s₂ : Syntheme (Fin 8) := mkSynthemeOfSix 0 1 2 3 6 7
  exact (by decide : s₁ ≠ s₂) (@PartialLinear.eq_of_ne_point _ _ _ hpl _ _ _ _
    (by decide : d₁ ≠ d₂) (by decide) (by decide) (by decide) (by decide))

/-- On `Fin 8`, `leviGraph (Duad (Fin 8)) (Syntheme (Fin 8))` has extended and `ℕ`-girth `4`. -/
theorem egirth_leviGraph_duad_syntheme_finEight :
    (leviGraph (Duad (Fin 8)) (Syntheme (Fin 8))).egirth = 4 ∧
    (leviGraph (Duad (Fin 8)) (Syntheme (Fin 8))).girth = 4 := by
  have heg : (leviGraph (Duad (Fin 8)) (Syntheme (Fin 8))).egirth = 4 :=
    egirth_leviGraph_eq_four_iff_not_partialLinear.mpr not_partialLinear_duad_syntheme_finEight
  exact ⟨heg, by rw [SimpleGraph.girth, heg]; rfl⟩

end Configuration

end
