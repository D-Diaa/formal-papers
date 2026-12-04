module

public import PaperLib.Order.BooleanAlgebra.DeVriesAlgebra.Basic
public import PaperLib.Order.Heyting.Subdirect
public import PaperLib.Order.Lattice.FilterIdeal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

import PaperLib.Topology.Separation.Semiregular
import Mathlib.Order.Zorn
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# De Vries Ends, End Space Topology, and De Vries Duality

This module develops the representation and duality theory of **De Vries algebras** (compingent
Boolean algebras, de Vries 1962), establishing the correspondence between De Vries algebras `(B, ≪)`
and compact Hausdorff spaces `X` equipped with their regular-open well-inside relation
$U \ll V \iff \overline{U} \subseteq V$:

1. **Round filters, dependent-choice chains, and round adjunctions**:
   `PaperLib.Order.PFilter.IsRound` ($x \in F \implies \exists y \in F,\, y \ll x$), closure under
   `⊤` and nonempty chain suprema (`PaperLib.Order.PFilter.isRound_sSup_chain`), dependent-choice
   construction of proper round filters containing any nonzero element
   (`PaperLib.Order.DeVries.exists_seq_wellInside`,
   `PaperLib.Order.DeVries.exists_isRound_isProper_mem`), and single-pair round adjunction
   `PaperLib.Order.PFilter.roundAdjoin`.
2. **De Vries ends and prime/contact characterizations**:
   maximal proper round filters `PaperLib.Order.PFilter.IsDeVriesEnd`, Zorn extension
   `PaperLib.Order.PFilter.IsRound.exists_le_isDeVriesEnd`, existence of ends containing any nonzero
   element (`PaperLib.Order.DeVries.exists_isDeVriesEnd_mem`), prime, contact, and $(\maltese)$
   characterizations (`PaperLib.Order.PFilter.isDeVriesEnd_iff_wellInside_mem_or_compl_mem`,
   `PaperLib.Order.PFilter.isDeVriesEnd_iff_compl_mem_of_not_contact`,
   `PaperLib.Order.PFilter.forall_contact_iff_compl_notMem`,
   `PaperLib.Order.PFilter.isDeVriesEnd_iff_contact_of_forall_contact`), and the bundled spectrum
   type `PaperLib.Order.DeVries.DeVriesEnd`.
3. **End-space topology, compactness, Hausdorffness, boundary points, and connectedness**:
   the basis `PaperLib.Order.DeVries.DeVriesEnd.basicSet` generating a compact Hausdorff topology
   (`PaperLib.Order.DeVries.DeVriesEnd.instTopologicalSpace`,
   `PaperLib.Order.DeVries.DeVriesEnd.instT2Space`,
   `PaperLib.Order.DeVries.DeVriesEnd.instCompactSpace`), regular-openness
   (`PaperLib.Order.DeVries.DeVriesEnd.closure_basicSet_eq`,
   `PaperLib.Order.DeVries.DeVriesEnd.isRegularOpen_basicSet`), realization of contact via
   overlapping closures
   (`PaperLib.Order.DeVries.DeVriesEnd.contact_iff_nonempty_inter_closure_basicSet`), boundary ends
   (`PaperLib.Order.DeVries.DeVriesEnd.contact_compl_self_iff_exists_notMem`), and the connectedness
   characterization (`PaperLib.Order.DeVries.DeVriesEnd.connectedSpace_iff`).
4. **Algebraic and spatial De Vries duality**:
   the canonical dense and strongly $\ll$-dense De Vries embedding
   `PaperLib.Order.DeVries.DeVriesEnd.regularOpenEmbedding` into
   `TopologicalSpace.RegularOpen (PaperLib.Order.DeVries.DeVriesEnd wellInside)`, the
   complete-algebra De Vries isomorphism
   `PaperLib.Order.DeVries.DeVriesEnd.completeRegularOpenIso` when `[CompleteBooleanAlgebra B]`, and
   the spatial duality homeomorphism `PaperLib.TopologicalSpace.deVriesEndHomeomorph` for compact
   Hausdorff spaces.

## Main declarations

- `PaperLib.Order.PFilter.IsRound`, `PaperLib.Order.PFilter.isRound_def`,
  `PaperLib.Order.PFilter.isRound_iff`, `PaperLib.Order.PFilter.isRound_top`,
  `PaperLib.Order.PFilter.isRound_sSup_chain`
- `PaperLib.Order.DeVries.exists_seq_wellInside`,
  `PaperLib.Order.DeVries.exists_isRound_isProper_mem`
- `PaperLib.Order.PFilter.roundAdjoin`, `PaperLib.Order.PFilter.mem_roundAdjoin_iff`,
  `PaperLib.Order.PFilter.le_roundAdjoin`, `PaperLib.Order.PFilter.right_mem_roundAdjoin`,
  `PaperLib.Order.PFilter.isRound_roundAdjoin`,
  `PaperLib.Order.PFilter.isProper_roundAdjoin_of_compl_notMem`
- `PaperLib.Order.PFilter.IsDeVriesEnd`, `PaperLib.Order.PFilter.isDeVriesEnd_def`,
  `PaperLib.Order.PFilter.isDeVriesEnd_iff`,
  `PaperLib.Order.PFilter.IsRound.exists_le_isDeVriesEnd`,
  `PaperLib.Order.DeVries.exists_isDeVriesEnd_mem`,
  `PaperLib.Order.PFilter.isDeVriesEnd_iff_wellInside_mem_or_compl_mem`,
  `PaperLib.Order.PFilter.isDeVriesEnd_iff_compl_mem_of_not_contact`,
  `PaperLib.Order.PFilter.forall_contact_iff_compl_notMem`,
  `PaperLib.Order.PFilter.isDeVriesEnd_iff_contact_of_forall_contact`
- `PaperLib.Order.DeVries.DeVriesEnd`, `PaperLib.Order.DeVries.DeVriesEnd.basicSet`,
  `PaperLib.Order.DeVries.DeVriesEnd.instTopologicalSpace`,
  `PaperLib.Order.DeVries.DeVriesEnd.instT2Space`,
  `PaperLib.Order.DeVries.DeVriesEnd.instCompactSpace`,
  `PaperLib.Order.DeVries.DeVriesEnd.closure_basicSet_eq`,
  `PaperLib.Order.DeVries.DeVriesEnd.isRegularOpen_basicSet`,
  `PaperLib.Order.DeVries.DeVriesEnd.contact_iff_nonempty_inter_closure_basicSet`,
  `PaperLib.Order.DeVries.DeVriesEnd.contact_compl_self_iff_exists_notMem`,
  `PaperLib.Order.DeVries.DeVriesEnd.connectedSpace_iff`
- `PaperLib.Order.DeVries.DeVriesEnd.basicRegularOpen`,
  `PaperLib.Order.DeVries.DeVriesEnd.regularOpenEmbedding`,
  `PaperLib.Order.DeVries.DeVriesEnd.regularOpenEmbedding_isDense`,
  `PaperLib.Order.DeVries.DeVriesEnd.exists_wellInside_regularOpenEmbedding_between`,
  `PaperLib.Order.DeVries.DeVriesEnd.completeRegularOpenIso`,
  `PaperLib.TopologicalSpace.deVriesEndHomeomorph`
-/

public section

/-! ### Round filters and dependent-choice chains -/

namespace PaperLib.Order.PFilter

section RoundFilters

variable {B : Type*} [BooleanAlgebra B]

/-- An order filter `F` on a Boolean algebra `B` is **round** with respect to a relation
`wellInside` if every element `x ∈ F` dominates some element `y ∈ F` with `wellInside y x`. -/
@[expose] def IsRound (wellInside : B → B → Prop) (F : _root_.Order.PFilter B) : Prop :=
  ∀ x ∈ F, ∃ y ∈ F, wellInside y x

/-- Definitional equality for `PaperLib.Order.PFilter.IsRound`. -/
lemma isRound_def (wellInside : B → B → Prop) (F : _root_.Order.PFilter B) :
    IsRound wellInside F = (∀ x ∈ F, ∃ y ∈ F, wellInside y x) := rfl

/-- Characterization of `PaperLib.Order.PFilter.IsRound`. -/
@[grind =]
theorem isRound_iff {wellInside : B → B → Prop} {F : _root_.Order.PFilter B} :
    IsRound wellInside F ↔ ∀ x ∈ F, ∃ y ∈ F, wellInside y x := Iff.rfl

/-- The bottom filter `⊥ = {⊤}` is round whenever `⊤ ≪ ⊤`. -/
theorem isRound_bot {wellInside : B → B → Prop}
    [PaperLib.Order.DeVries.IsDeVriesRelation wellInside] :
    IsRound wellInside (⊥ : _root_.Order.PFilter B) := by
  intro x hx
  rw [_root_.Order.PFilter.mem_bot] at hx
  subst hx
  exact ⟨⊤, _root_.Order.PFilter.mem_bot.mpr rfl, PaperLib.Order.DeVries.top_wellInside_top⟩

/-- The top filter `⊤ = Set.univ` is round whenever `⊥` is well-inside every element. -/
theorem isRound_top {wellInside : B → B → Prop}
    [PaperLib.Order.DeVries.IsDeVriesRelation wellInside] :
    IsRound wellInside (⊤ : _root_.Order.PFilter B) :=
  fun x _ ↦ ⟨⊥, _root_.Order.PFilter.mem_top ⊥, PaperLib.Order.DeVries.bot_wellInside x⟩

/-- Membership in the supremum of a nonempty chain of order filters equals membership in at least
one filter of the chain. -/
theorem mem_sSup_of_isChain {P : Type*} [SemilatticeInf P] [OrderTop P]
    {C : Set (_root_.Order.PFilter P)} (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty) {x : P} :
    x ∈ sSup C ↔ ∃ F ∈ C, x ∈ F := by
  have hle : sSup C ≤ _root_.Order.PFilter.chainUnion hC hne :=
    sSup_le fun F hF y hy ↦ (_root_.Order.PFilter.mem_chainUnion hC hne).mpr ⟨F, hF, hy⟩
  have hge : _root_.Order.PFilter.chainUnion hC hne ≤ sSup C := fun y hy ↦ by
    obtain ⟨F, hF, hyF⟩ := (_root_.Order.PFilter.mem_chainUnion hC hne).mp hy
    exact le_sSup hF hyF
  rw [le_antisymm hle hge, _root_.Order.PFilter.mem_chainUnion]

/-- The supremum of any nonempty chain of round filters is round. -/
theorem isRound_sSup_chain {wellInside : B → B → Prop} {C : Set (_root_.Order.PFilter B)}
    (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty) (hround : ∀ F ∈ C, IsRound wellInside F) :
    IsRound wellInside (sSup C) := by
  intro x hx
  obtain ⟨F, hFC, hxF⟩ := (mem_sSup_of_isChain hC hne).mp hx
  obtain ⟨y, hyF, hyx⟩ := hround F hFC x hxF
  exact ⟨y, (mem_sSup_of_isChain hC hne).mpr ⟨F, hFC, hyF⟩, hyx⟩

end RoundFilters

end PaperLib.Order.PFilter

namespace PaperLib.Order.DeVries

section DependentChoice

variable {B : Type*} [BooleanAlgebra B] {wellInside : B → B → Prop} [IsDeVriesRelation wellInside]

private noncomputable def wellInsideChainAux {x : B} (hx : x ≠ ⊥) : ℕ → {y : B // y ≠ ⊥}
  | 0 => ⟨x, hx⟩
  | n + 1 =>
    let prev := wellInsideChainAux hx n
    ⟨(exists_ne_bot_wellInside (wellInside := wellInside) prev.2).choose,
      (exists_ne_bot_wellInside (wellInside := wellInside) prev.2).choose_spec.1⟩

/-- Dependent-choice descending `≪`-chain: every nonzero element `x ≠ ⊥` in a De Vries algebra
starts a sequence `f : ℕ → B` of nonzero elements with `f 0 = x` and `f (n + 1) ≪ f n` for all
`n : ℕ`. -/
theorem exists_seq_wellInside {x : B} (hx : x ≠ ⊥) :
    ∃ f : ℕ → B, f 0 = x ∧ (∀ n : ℕ, f n ≠ ⊥) ∧ ∀ n : ℕ, wellInside (f (n + 1)) (f n) := by
  refine ⟨fun n ↦ (wellInsideChainAux (wellInside := wellInside) hx n).1, rfl,
    fun n ↦ (wellInsideChainAux (wellInside := wellInside) hx n).2, fun n ↦ ?_⟩
  exact (exists_ne_bot_wellInside (wellInside := wellInside)
    (wellInsideChainAux (wellInside := wellInside) hx n).2).choose_spec.2

/-- Every nonzero element `x ≠ ⊥` in a De Vries algebra belongs to a proper round filter. -/
theorem exists_isRound_isProper_mem {x : B} (hx : x ≠ ⊥) :
    ∃ F : _root_.Order.PFilter B, PaperLib.Order.PFilter.IsRound wellInside F ∧
      F.IsProper ∧ x ∈ F := by
  obtain ⟨f, hf0, hfne, hfstep⟩ := exists_seq_wellInside (wellInside := wellInside) hx
  have hf_anti : Antitone f := antitone_nat_of_succ_le fun n ↦ le_of_wellInside (hfstep n)
  let F : _root_.Order.PFilter B := _root_.Order.IsPFilter.toPFilter <|
    _root_.Order.IsPFilter.of_def (F := {y : B | ∃ n : ℕ, wellInside (f n) y})
      ⟨x, 1, hf0 ▸ hfstep 0⟩
      (fun y₁ ⟨n₁, hn₁⟩ y₂ ⟨n₂, hn₂⟩ ↦
        ⟨y₁ ⊓ y₂, ⟨max n₁ n₂, wellInside_inf
          (wellInside_mono_left (hf_anti (le_max_left n₁ n₂)) hn₁)
          (wellInside_mono_left (hf_anti (le_max_right n₁ n₂)) hn₂)⟩,
          inf_le_left, inf_le_right⟩)
      (fun hyz ⟨n, hn⟩ ↦ ⟨n, wellInside_mono_right hn hyz⟩)
  refine ⟨F, ?_, ?_, ⟨1, hf0 ▸ hfstep 0⟩⟩
  · intro y ⟨n, hn⟩
    exact ⟨f (n + 1), ⟨n + 2, hfstep (n + 1)⟩,
      wellInside_mono_left (le_of_wellInside (hfstep n)) hn⟩
  · rw [_root_.Order.PFilter.isProper_iff_bot_notMem]
    rintro ⟨n, hbot⟩
    exact hfne n (le_bot_iff.mp (le_of_wellInside hbot))

end DependentChoice

end PaperLib.Order.DeVries

/-! ### Round filter adjunction -/

namespace PaperLib.Order.PFilter

section RoundAdjoin

variable {B : Type*} [BooleanAlgebra B]

/-- Given `a ≪ b` in a De Vries algebra, adjoining `b` to a filter `F` along `a ≪ b` produces the
filter `{z : B | ∃ p ∈ F, ∃ u, a ≪ u ∧ u ≪ b ∧ p ⊓ u ≤ z}`. -/
@[expose] def roundAdjoin (wellInside : B → B → Prop)
    [PaperLib.Order.DeVries.IsDeVriesRelation wellInside]
    (F : _root_.Order.PFilter B) {a b : B} (hab : wellInside a b) : _root_.Order.PFilter B :=
  _root_.Order.IsPFilter.toPFilter <|
    _root_.Order.IsPFilter.of_def
      (F := {z : B | ∃ p ∈ F, ∃ u, wellInside a u ∧ wellInside u b ∧ p ⊓ u ≤ z})
      (by
        obtain ⟨u, hau, hub⟩ := PaperLib.Order.DeVries.exists_wellInside_between hab
        exact ⟨b, ⊤, F.top_mem, u, hau, hub,
          inf_le_right.trans (PaperLib.Order.DeVries.le_of_wellInside hub)⟩)
      (fun z₁ ⟨p₁, hp₁, u₁, hau₁, hub₁, hz₁⟩ z₂ ⟨p₂, hp₂, u₂, hau₂, _, hz₂⟩ ↦
        ⟨z₁ ⊓ z₂, ⟨p₁ ⊓ p₂, F.inf_mem hp₁ hp₂, u₁ ⊓ u₂,
          PaperLib.Order.DeVries.wellInside_inf hau₁ hau₂,
          PaperLib.Order.DeVries.wellInside_mono_left inf_le_left hub₁,
          (by ac_rfl : (p₁ ⊓ p₂) ⊓ (u₁ ⊓ u₂) = (p₁ ⊓ u₁) ⊓ (p₂ ⊓ u₂)).trans_le
            (inf_le_inf hz₁ hz₂)⟩,
          inf_le_left, inf_le_right⟩)
      (fun hzw ⟨p, hp, u, hau, hub, hpuz⟩ ↦ ⟨p, hp, u, hau, hub, hpuz.trans hzw⟩)

variable {wellInside : B → B → Prop} [PaperLib.Order.DeVries.IsDeVriesRelation wellInside]

/-- Membership characterization for `PaperLib.Order.PFilter.roundAdjoin`. -/
@[grind =]
theorem mem_roundAdjoin_iff {F : _root_.Order.PFilter B} {a b : B} (hab : wellInside a b) (z : B) :
    z ∈ roundAdjoin wellInside F hab ↔
      ∃ p ∈ F, ∃ u, wellInside a u ∧ wellInside u b ∧ p ⊓ u ≤ z :=
  Iff.rfl

/-- `PaperLib.Order.PFilter.roundAdjoin wellInside F hab` extends `F`. -/
theorem le_roundAdjoin (F : _root_.Order.PFilter B) {a b : B} (hab : wellInside a b) :
    F ≤ roundAdjoin wellInside F hab := by
  intro p hp
  obtain ⟨u, hau, hub⟩ := PaperLib.Order.DeVries.exists_wellInside_between hab
  exact ⟨p, hp, u, hau, hub, inf_le_left⟩

/-- The upper endpoint `b` belongs to `PaperLib.Order.PFilter.roundAdjoin wellInside F hab`. -/
theorem right_mem_roundAdjoin (F : _root_.Order.PFilter B) {a b : B} (hab : wellInside a b) :
    b ∈ roundAdjoin wellInside F hab := by
  obtain ⟨u, hau, hub⟩ := PaperLib.Order.DeVries.exists_wellInside_between hab
  exact ⟨⊤, F.top_mem, u, hau, hub,
    inf_le_right.trans (PaperLib.Order.DeVries.le_of_wellInside hub)⟩

/-- If `F` is round, then `PaperLib.Order.PFilter.roundAdjoin wellInside F hab` is round. -/
theorem isRound_roundAdjoin {F : _root_.Order.PFilter B} (hF : IsRound wellInside F)
    {a b : B} (hab : wellInside a b) :
    IsRound wellInside (roundAdjoin wellInside F hab) := by
  intro z hz
  obtain ⟨p, hpF, u, hau, hub, hpuz⟩ := (mem_roundAdjoin_iff hab z).mp hz
  obtain ⟨q, hqF, hqp⟩ := hF p hpF
  obtain ⟨v, hav, hvu⟩ := PaperLib.Order.DeVries.exists_wellInside_between hau
  obtain ⟨w, haw, hwv⟩ := PaperLib.Order.DeVries.exists_wellInside_between hav
  refine ⟨q ⊓ v, ?_, ?_⟩
  · exact (mem_roundAdjoin_iff hab (q ⊓ v)).mpr
      ⟨q, hqF, w, haw,
        PaperLib.Order.DeVries.wellInside_trans hwv
          (PaperLib.Order.DeVries.wellInside_trans hvu hub),
        inf_le_inf_left q (PaperLib.Order.DeVries.le_of_wellInside hwv)⟩
  · exact PaperLib.Order.DeVries.wellInside_mono_right
      (PaperLib.Order.DeVries.wellInside_inf_left_right hqp hvu) hpuz

/-- If `aᶜ ∉ F`, then `PaperLib.Order.PFilter.roundAdjoin wellInside F hab` is a proper filter. -/
theorem isProper_roundAdjoin_of_compl_notMem {F : _root_.Order.PFilter B} {a b : B}
    (hab : wellInside a b) (hac : aᶜ ∉ F) :
    (roundAdjoin wellInside F hab).IsProper := by
  rw [_root_.Order.PFilter.isProper_iff_bot_notMem]
  rintro ⟨p, hpF, u, hau, _, hpu⟩
  have hpuc : p ≤ uᶜ := le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr hpu)
  have hucac : uᶜ ≤ aᶜ :=
    PaperLib.Order.DeVries.le_of_wellInside (PaperLib.Order.DeVries.wellInside_compl hau)
  exact hac (F.mem_of_le (hpuc.trans hucac) hpF)

end RoundAdjoin

end PaperLib.Order.PFilter

/-! ### De Vries ends and prime / contact characterizations -/

namespace PaperLib.Order.PFilter

section DeVriesEndPredicate

variable {B : Type*} [BooleanAlgebra B]

/-- An order filter `F` on a Boolean algebra `B` is a **De Vries end** with respect to
`wellInside` if `F` is round, proper, and maximal among all proper round filters on `B`. -/
@[expose] def IsDeVriesEnd (wellInside : B → B → Prop) (F : _root_.Order.PFilter B) : Prop :=
  IsRound wellInside F ∧ F.IsProper ∧
    ∀ G : _root_.Order.PFilter B, IsRound wellInside G → G.IsProper → F ≤ G → F = G

/-- Definitional equality for `PaperLib.Order.PFilter.IsDeVriesEnd`. -/
lemma isDeVriesEnd_def (wellInside : B → B → Prop) (F : _root_.Order.PFilter B) :
    IsDeVriesEnd wellInside F =
      (IsRound wellInside F ∧ F.IsProper ∧
        ∀ G : _root_.Order.PFilter B, IsRound wellInside G → G.IsProper → F ≤ G → F = G) := rfl

/-- Characterization of `PaperLib.Order.PFilter.IsDeVriesEnd`. -/
@[grind =]
theorem isDeVriesEnd_iff {wellInside : B → B → Prop} {F : _root_.Order.PFilter B} :
    IsDeVriesEnd wellInside F ↔
      IsRound wellInside F ∧ F.IsProper ∧
        ∀ G : _root_.Order.PFilter B, IsRound wellInside G → G.IsProper → F ≤ G → F = G := Iff.rfl

/-- Every De Vries end is round. -/
theorem IsDeVriesEnd.isRound {wellInside : B → B → Prop} {F : _root_.Order.PFilter B}
    (hF : IsDeVriesEnd wellInside F) : IsRound wellInside F :=
  hF.1

/-- Every De Vries end is a proper filter. -/
theorem IsDeVriesEnd.isProper {wellInside : B → B → Prop} {F : _root_.Order.PFilter B}
    (hF : IsDeVriesEnd wellInside F) : F.IsProper :=
  hF.2.1

/-- Maximality of De Vries ends among proper round filters. -/
theorem IsDeVriesEnd.eq_of_le {wellInside : B → B → Prop} {F G : _root_.Order.PFilter B}
    (hF : IsDeVriesEnd wellInside F) (hG : IsRound wellInside G) (hGprop : G.IsProper)
    (hle : F ≤ G) : F = G :=
  hF.2.2 G hG hGprop hle

/-- Zorn's Lemma extension: every proper round filter extends to a De Vries end. -/
theorem IsRound.exists_le_isDeVriesEnd {wellInside : B → B → Prop} {F : _root_.Order.PFilter B}
    (hF : IsRound wellInside F) (hprop : F.IsProper) :
    ∃ E : _root_.Order.PFilter B, F ≤ E ∧ IsDeVriesEnd wellInside E := by
  let S : Set (_root_.Order.PFilter B) := {G | IsRound wellInside G ∧ G.IsProper}
  have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ G₀ ∈ C, ∃ ub ∈ S, ∀ G ∈ C, G ≤ ub := by
    intro C hCS hC G₀ hG₀
    refine ⟨sSup C, ⟨isRound_sSup_chain hC ⟨G₀, hG₀⟩ fun G hG ↦ (hCS hG).1, ?_⟩,
      fun G hG ↦ le_sSup hG⟩
    rw [_root_.Order.PFilter.isProper_iff_bot_notMem]
    intro hbot
    obtain ⟨G, hGC, hbotG⟩ := (mem_sSup_of_isChain hC ⟨G₀, hG₀⟩).mp hbot
    exact (_root_.Order.PFilter.isProper_iff_bot_notMem.mp (hCS hGC).2) hbotG
  obtain ⟨E, hFE, ⟨hEround, hEprop⟩, hEmax⟩ := zorn_le_nonempty₀ S hchain F ⟨hF, hprop⟩
  exact ⟨E, hFE, hEround, hEprop, fun G hG hGprop hEG ↦ le_antisymm hEG (hEmax ⟨hG, hGprop⟩ hEG)⟩

end DeVriesEndPredicate

end PaperLib.Order.PFilter

namespace PaperLib.Order.DeVries

section EndExistence

variable {B : Type*} [BooleanAlgebra B] {wellInside : B → B → Prop} [IsDeVriesRelation wellInside]

/-- Every nonzero element `x ≠ ⊥` in a De Vries algebra belongs to at least one De Vries end. -/
theorem exists_isDeVriesEnd_mem {x : B} (hx : x ≠ ⊥) :
    ∃ E : _root_.Order.PFilter B, PaperLib.Order.PFilter.IsDeVriesEnd wellInside E ∧ x ∈ E := by
  obtain ⟨F, hFround, hFprop, hxF⟩ := exists_isRound_isProper_mem (wellInside := wellInside) hx
  obtain ⟨E, hFE, hEEnd⟩ := hFround.exists_le_isDeVriesEnd hFprop
  exact ⟨E, hEEnd, hFE hxF⟩

end EndExistence

end PaperLib.Order.DeVries

namespace PaperLib.Order.PFilter

section EndCharacterizations

variable {B : Type*} [BooleanAlgebra B] {wellInside : B → B → Prop}
  [PaperLib.Order.DeVries.IsDeVriesRelation wellInside]

/-- Prime characterization of De Vries ends: a proper round filter `F` is a De Vries end if and
only if `x ≪ y` implies `xᶜ ∈ F ∨ y ∈ F` for all `x, y : B`. -/
theorem isDeVriesEnd_iff_wellInside_mem_or_compl_mem {F : _root_.Order.PFilter B}
    (hF : IsRound wellInside F) (hprop : F.IsProper) :
    IsDeVriesEnd wellInside F ↔ ∀ x y : B, wellInside x y → xᶜ ∈ F ∨ y ∈ F := by
  refine ⟨fun hEnd x y hxy ↦ ?_, fun hprime ↦ ⟨hF, hprop, fun G hG hGprop hFG ↦ ?_⟩⟩
  · by_cases hxc : xᶜ ∈ F
    · exact Or.inl hxc
    · refine Or.inr ?_
      have hFeq : F = roundAdjoin wellInside F hxy :=
        hEnd.eq_of_le (isRound_roundAdjoin hF hxy)
          (isProper_roundAdjoin_of_compl_notMem hxy hxc) (le_roundAdjoin F hxy)
      rw [hFeq]
      exact right_mem_roundAdjoin F hxy
  · refine le_antisymm hFG fun y hyG ↦ ?_
    obtain ⟨x, hxG, hxy⟩ := hG y hyG
    rcases hprime x y hxy with hxcF | hyF
    · exact False.elim ((_root_.Order.PFilter.isProper_iff_bot_notMem.mp hGprop)
        ((inf_compl_eq_bot (a := x)) ▸ G.inf_mem hxG (hFG hxcF)))
    · exact hyF

/-- Contact-separation characterization of De Vries ends: a proper round filter `F` is a De Vries
end if and only if `¬ contactOfWellInside wellInside x y` implies `xᶜ ∈ F ∨ yᶜ ∈ F`. -/
theorem isDeVriesEnd_iff_compl_mem_of_not_contact {F : _root_.Order.PFilter B}
    (hF : IsRound wellInside F) (hprop : F.IsProper) :
    IsDeVriesEnd wellInside F ↔
      ∀ x y : B,
        ¬ PaperLib.Order.DeVries.contactOfWellInside wellInside x y → xᶜ ∈ F ∨ yᶜ ∈ F := by
  rw [isDeVriesEnd_iff_wellInside_mem_or_compl_mem hF hprop]
  constructor
  · intro h x y hnc
    rw [PaperLib.Order.DeVries.contactOfWellInside_iff, not_not] at hnc
    exact h x yᶜ hnc
  · intro h x y hxy
    have hnc : ¬ PaperLib.Order.DeVries.contactOfWellInside wellInside x yᶜ := by
      rw [PaperLib.Order.DeVries.contactOfWellInside_iff, compl_compl, not_not]
      exact hxy
    simpa only [compl_compl] using h x yᶜ hnc

/-- For any round filter `F`, an element `x` is in contact with every member of `F` if and only
if `xᶜ ∉ F`. -/
theorem forall_contact_iff_compl_notMem {F : _root_.Order.PFilter B}
    (hF : IsRound wellInside F) (x : B) :
    (∀ z ∈ F, PaperLib.Order.DeVries.contactOfWellInside wellInside z x) ↔ xᶜ ∉ F := by
  simp only [PaperLib.Order.DeVries.contactOfWellInside_iff]
  refine ⟨fun h hxc ↦ ?_, fun hxc z hz hzx ↦ ?_⟩
  · obtain ⟨z, hzF, hzx⟩ := hF xᶜ hxc
    exact h z hzF hzx
  · exact hxc (F.mem_of_le (PaperLib.Order.DeVries.le_of_wellInside hzx) hz)

/-- Maltese-cross $(\maltese)$ characterization of De Vries ends: a proper round filter `F` is a
De Vries end if and only if any two elements in contact with every member of `F` are in contact
with each other. -/
theorem isDeVriesEnd_iff_contact_of_forall_contact {F : _root_.Order.PFilter B}
    (hF : IsRound wellInside F) (hprop : F.IsProper) :
    IsDeVriesEnd wellInside F ↔
      ∀ x y : B,
        (∀ z ∈ F, PaperLib.Order.DeVries.contactOfWellInside wellInside z x) →
        (∀ z ∈ F, PaperLib.Order.DeVries.contactOfWellInside wellInside z y) →
        PaperLib.Order.DeVries.contactOfWellInside wellInside x y := by
  rw [isDeVriesEnd_iff_compl_mem_of_not_contact hF hprop]
  simp_rw [forall_contact_iff_compl_notMem hF]
  refine ⟨fun h x y hxc hyc ↦ ?_, fun h x y hnc ↦ ?_⟩
  · by_contra hnc
    exact (h x y hnc).elim hxc hyc
  · by_contra hor
    rw [not_or] at hor
    exact hnc (h x y hor.1 hor.2)

end EndCharacterizations

end PaperLib.Order.PFilter

/-! ### Bundled De Vries ends and end spectrum -/

namespace PaperLib.Order.DeVries

/-- The bundled type of **De Vries ends** of a Boolean algebra `B` equipped with `wellInside`. -/
@[ext]
structure DeVriesEnd {B : Type*} [BooleanAlgebra B] (wellInside : B → B → Prop) where
  /-- The underlying order filter on `B`. -/
  toPFilter : _root_.Order.PFilter B
  /-- Proof that `toPFilter` is a De Vries end with respect to `wellInside`. -/
  isDeVriesEnd : PaperLib.Order.PFilter.IsDeVriesEnd wellInside toPFilter

namespace DeVriesEnd

section Core

variable {B : Type*} [BooleanAlgebra B] {wellInside : B → B → Prop}

/-- `SetLike` instance viewing a `DeVriesEnd wellInside` as a subset of `B`. -/
instance instSetLike : SetLike (DeVriesEnd wellInside) B where
  coe E := E.toPFilter
  coe_injective
    | ⟨_, _⟩, ⟨_, _⟩, h => by
      congr
      exact SetLike.coe_injective h

variable (wellInside) in
/-- Equivalence between `DeVriesEnd wellInside` and the subtype
`{F : Order.PFilter B // PaperLib.Order.PFilter.IsDeVriesEnd wellInside F}`. -/
@[expose] def equivSubtype :
    DeVriesEnd wellInside ≃
      {F : _root_.Order.PFilter B // PaperLib.Order.PFilter.IsDeVriesEnd wellInside F} where
  toFun E := ⟨E.toPFilter, E.isDeVriesEnd⟩
  invFun F := ⟨F.1, F.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma equivSubtype_apply (E : DeVriesEnd wellInside) :
    equivSubtype wellInside E = ⟨E.toPFilter, E.isDeVriesEnd⟩ := rfl

@[simp, grind =] lemma equivSubtype_symm_apply
    (F : {F : _root_.Order.PFilter B // PaperLib.Order.PFilter.IsDeVriesEnd wellInside F}) :
    (equivSubtype wellInside).symm F = ⟨F.1, F.2⟩ := rfl

@[simp, grind =] lemma mem_mk {F : _root_.Order.PFilter B}
    {hF : PaperLib.Order.PFilter.IsDeVriesEnd wellInside F} {a : B} :
    a ∈ (⟨F, hF⟩ : DeVriesEnd wellInside) ↔ a ∈ F := Iff.rfl

@[simp, grind =] lemma mem_toPFilter {E : DeVriesEnd wellInside} {a : B} :
    a ∈ E.toPFilter ↔ a ∈ E := Iff.rfl

/-- Every De Vries end is round with respect to `wellInside`. -/
theorem isRound (E : DeVriesEnd wellInside) :
    PaperLib.Order.PFilter.IsRound wellInside E.toPFilter :=
  E.isDeVriesEnd.isRound

/-- Every De Vries end is a proper order filter. -/
theorem isProper (E : DeVriesEnd wellInside) : E.toPFilter.IsProper :=
  E.isDeVriesEnd.isProper

/-- Maximality of De Vries ends: if `E₁.toPFilter ≤ E₂.toPFilter`, then `E₁ = E₂`. -/
theorem eq_of_le {E₁ E₂ : DeVriesEnd wellInside} (hle : E₁.toPFilter ≤ E₂.toPFilter) :
    E₁ = E₂ :=
  DeVriesEnd.ext (E₁.isDeVriesEnd.eq_of_le E₂.isRound E₂.isProper hle)

/-- Upward closure of membership in a De Vries end. -/
lemma mem_of_le {E : DeVriesEnd wellInside} {a b : B} (hab : a ≤ b) (ha : a ∈ E) : b ∈ E :=
  E.toPFilter.mem_of_le hab ha

@[simp] lemma bot_notMem (E : DeVriesEnd wellInside) : (⊥ : B) ∉ E :=
  _root_.Order.PFilter.isProper_iff_bot_notMem.mp E.isProper

@[simp] lemma top_mem (E : DeVriesEnd wellInside) : (⊤ : B) ∈ E :=
  E.toPFilter.top_mem

lemma inf_mem {E : DeVriesEnd wellInside} {a b : B} (ha : a ∈ E) (hb : b ∈ E) : a ⊓ b ∈ E :=
  E.toPFilter.inf_mem ha hb

@[simp, grind =] lemma inf_mem_iff {E : DeVriesEnd wellInside} {a b : B} :
    a ⊓ b ∈ E ↔ a ∈ E ∧ b ∈ E :=
  E.toPFilter.inf_mem_iff

/-- Prime-like property of De Vries ends: if `x ≪ y`, then `xᶜ ∈ E ∨ y ∈ E`. -/
theorem wellInside_mem_or_compl_mem (E : DeVriesEnd wellInside) [IsDeVriesRelation wellInside]
    {x y : B} (hxy : wellInside x y) : xᶜ ∈ E ∨ y ∈ E :=
  (PaperLib.Order.PFilter.isDeVriesEnd_iff_wellInside_mem_or_compl_mem
    E.isRound E.isProper).mp E.isDeVriesEnd x y hxy

/-- `DeVriesEnd wellInside` is nonempty if and only if the De Vries algebra `B` is nontrivial. -/
theorem nonempty_iff_nontrivial [IsDeVriesRelation wellInside] :
    Nonempty (DeVriesEnd wellInside) ↔ Nontrivial B := by
  refine ⟨fun ⟨E⟩ ↦ ⟨⟨⊥, ⊤, fun h ↦ E.bot_notMem (h ▸ E.top_mem)⟩⟩, fun _ ↦ ?_⟩
  obtain ⟨F, hF, _⟩ := exists_isDeVriesEnd_mem (wellInside := wellInside) (top_ne_bot (α := B))
  exact ⟨⟨F, hF⟩⟩

end Core

end DeVriesEnd

end PaperLib.Order.DeVries

/-! ### Topology, compactness, Hausdorff separation, boundary points, and connectedness -/

namespace PaperLib.Order.DeVries

namespace DeVriesEnd

section TopologyBasics

variable {B : Type*} [BooleanAlgebra B] (wellInside : B → B → Prop)

/-- Basic open subset $\widehat{x} = \{E \in \mathrm{End}(B) \mid x \in E\}$ of the De Vries end
space. -/
@[expose] def basicSet (x : B) : Set (DeVriesEnd wellInside) := {E | x ∈ E}

/-- Definitional unfolding of `PaperLib.Order.DeVries.DeVriesEnd.basicSet`. -/
lemma basicSet_def (x : B) :
    basicSet wellInside x = {E : DeVriesEnd wellInside | x ∈ E} := rfl

variable {wellInside}

@[simp, grind =]
lemma mem_basicSet {x : B} {E : DeVriesEnd wellInside} :
    E ∈ basicSet wellInside x ↔ x ∈ E := Iff.rfl

/-- The basic set of `⊥` is empty. -/
@[simp, grind =]
theorem basicSet_bot : basicSet wellInside (⊥ : B) = ∅ := by
  ext E; simp

/-- The basic set of `⊤` is the whole end space. -/
@[simp, grind =]
theorem basicSet_top : basicSet wellInside (⊤ : B) = Set.univ := by
  ext E; simp

/-- Basic sets convert binary meets to intersections. -/
@[simp, grind =]
theorem basicSet_inf (x y : B) :
    basicSet wellInside (x ⊓ y) = basicSet wellInside x ∩ basicSet wellInside y := by
  ext E; simp

/-- Basic sets of an element and its complement are disjoint. -/
theorem basicSet_disjoint_compl (x : B) :
    Disjoint (basicSet wellInside x) (basicSet wellInside xᶜ) := by
  rw [Set.disjoint_left]
  intro E hx hxc
  exact E.bot_notMem ((inf_compl_eq_bot (a := x)) ▸ E.inf_mem hx hxc)

/-- Monotonicity of `DeVriesEnd.basicSet`. -/
lemma basicSet_mono {x y : B} (hxy : x ≤ y) :
    basicSet wellInside x ⊆ basicSet wellInside y :=
  fun _ hx ↦ mem_of_le hxy hx

/-- A basic set `basicSet wellInside x` is nonempty if and only if `x ≠ ⊥`. -/
theorem basicSet_nonempty_iff [IsDeVriesRelation wellInside] {x : B} :
    (basicSet wellInside x).Nonempty ↔ x ≠ ⊥ := by
  refine ⟨fun ⟨E, hxE⟩ hbot ↦ E.bot_notMem (hbot ▸ hxE), fun hx ↦ ?_⟩
  obtain ⟨F, hF, hxF⟩ := exists_isDeVriesEnd_mem (wellInside := wellInside) hx
  exact ⟨⟨F, hF⟩, hxF⟩

/-- Inclusion of basic sets characterizes the partial order on a De Vries algebra. -/
@[simp, grind =]
theorem basicSet_subset_iff [IsDeVriesRelation wellInside] {x y : B} :
    basicSet wellInside x ⊆ basicSet wellInside y ↔ x ≤ y := by
  refine ⟨fun hsub ↦ ?_, basicSet_mono⟩
  rw [← sdiff_eq_bot_iff]
  by_contra hne
  obtain ⟨E, hxyE⟩ := (basicSet_nonempty_iff (wellInside := wellInside)).mpr hne
  rw [mem_basicSet, sdiff_eq, inf_mem_iff] at hxyE
  exact E.bot_notMem ((inf_compl_eq_bot (a := y)) ▸ E.inf_mem (hsub hxyE.1) hxyE.2)

/-- The canonical topology on `DeVriesEnd wellInside`, generated by `Set.range (basicSet
wellInside)`. -/
instance instTopologicalSpace : _root_.TopologicalSpace (DeVriesEnd wellInside) :=
  _root_.TopologicalSpace.generateFrom (Set.range (basicSet wellInside))

/-- The family `Set.range (basicSet wellInside)` is a topological basis for
`DeVriesEnd wellInside`. -/
theorem isTopologicalBasis_range_basicSet :
    _root_.TopologicalSpace.IsTopologicalBasis (Set.range (basicSet wellInside)) where
  exists_subset_inter := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ E hE
    exact ⟨basicSet wellInside (a ⊓ b), ⟨a ⊓ b, rfl⟩, by simpa using hE, by simp⟩
  sUnion_eq :=
    Set.sUnion_eq_univ_iff.mpr fun _ ↦ ⟨Set.univ, ⟨⊤, basicSet_top⟩, trivial⟩
  eq_generateFrom := rfl

/-- Every basic set `basicSet wellInside x` is open in `DeVriesEnd wellInside`. -/
theorem isOpen_basicSet (x : B) : IsOpen (basicSet wellInside x) :=
  _root_.TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, rfl⟩

end TopologyBasics

section SeparationAndCompactness

variable {B : Type*} [BooleanAlgebra B] {wellInside : B → B → Prop} [IsDeVriesRelation wellInside]

/-- The De Vries end space `DeVriesEnd wellInside` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (DeVriesEnd wellInside) := by
  rw [t2Space_iff]
  intro E₁ E₂ hne
  have hnle : ¬ E₁.toPFilter ≤ E₂.toPFilter := fun hle ↦ hne (E₁.eq_of_le hle)
  rw [IsConcreteLE.le_iff] at hnle
  push Not at hnle
  obtain ⟨x, hx₁, hx₂⟩ := hnle
  obtain ⟨y, hy₁, hyx⟩ := E₁.isRound x hx₁
  obtain ⟨u, hu₁, huy⟩ := E₁.isRound y hy₁
  have hyc₂ : yᶜ ∈ E₂ := (E₂.wellInside_mem_or_compl_mem hyx).resolve_right hx₂
  obtain ⟨v, hv₂, hvy⟩ := E₂.isRound yᶜ hyc₂
  refine ⟨basicSet wellInside u, basicSet wellInside v,
    isOpen_basicSet u, isOpen_basicSet v, hu₁, hv₂, ?_⟩
  rw [Set.disjoint_iff_inter_eq_empty, ← basicSet_inf]
  have huv : u ⊓ v = ⊥ :=
    le_bot_iff.mp ((inf_le_inf (le_of_wellInside huy) (le_of_wellInside hvy)).trans
      (inf_compl_eq_bot (a := y)).le)
  rw [huv, basicSet_bot]

private lemma finite_subcover_basicSet {I : Type*} (a : I → B)
    (hcov : ∀ E : DeVriesEnd wellInside, ∃ i : I, a i ∈ E) :
    ∃ s : Finset I, ∀ E : DeVriesEnd wellInside, ∃ i ∈ s, a i ∈ E := by
  classical
  by_contra hno
  push Not at hno
  let S : Set (_root_.Order.PFilter B) :=
    {F | PaperLib.Order.PFilter.IsRound wellInside F ∧
      ∀ p ∈ F, ∀ s : Finset I, ∃ E : DeVriesEnd wellInside, p ∈ E ∧ ∀ i ∈ s, a i ∉ E}
  have hbot : (⊥ : _root_.Order.PFilter B) ∈ S := by
    refine ⟨PaperLib.Order.PFilter.isRound_bot, fun p hp s ↦ ?_⟩
    rw [_root_.Order.PFilter.mem_bot] at hp
    subst hp
    obtain ⟨E, hE⟩ := hno s
    exact ⟨E, E.top_mem, hE⟩
  have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ F₀ ∈ C, ∃ ub ∈ S, ∀ F ∈ C, F ≤ ub := by
    intro C hCS hC F₀ hF₀
    refine ⟨sSup C,
      ⟨PaperLib.Order.PFilter.isRound_sSup_chain hC ⟨F₀, hF₀⟩ fun F hF ↦ (hCS hF).1,
      fun p hp s ↦ ?_⟩, fun F hF ↦ le_sSup hF⟩
    obtain ⟨F, hFC, hpF⟩ := (PaperLib.Order.PFilter.mem_sSup_of_isChain hC ⟨F₀, hF₀⟩).mp hp
    exact (hCS hFC).2 p hpF s
  obtain ⟨M, -, ⟨hMround, hMavoid⟩, hMmax⟩ := zorn_le_nonempty₀ S hchain ⊥ hbot
  have hMprop : M.IsProper := by
    rw [_root_.Order.PFilter.isProper_iff_bot_notMem]
    intro hbotM
    obtain ⟨E, hbotE, _⟩ := hMavoid ⊥ hbotM ∅
    exact E.bot_notMem hbotE
  have hMEnd : PaperLib.Order.PFilter.IsDeVriesEnd wellInside M := by
    rw [PaperLib.Order.PFilter.isDeVriesEnd_iff_wellInside_mem_or_compl_mem hMround hMprop]
    intro x y hxy
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨hxcM, hyM⟩ := hnot
    obtain ⟨z, hxz, hzy⟩ := exists_wellInside_between hxy
    let G₁ := PaperLib.Order.PFilter.roundAdjoin wellInside M hzy
    have hG₁_not : G₁ ∉ S := fun hG₁S ↦
      hyM (hMmax hG₁S (PaperLib.Order.PFilter.le_roundAdjoin M hzy)
        (PaperLib.Order.PFilter.right_mem_roundAdjoin M hzy))
    have hG₁_ex : ∃ q₁ ∈ G₁, ∃ s₁ : Finset I,
        ∀ E : DeVriesEnd wellInside, q₁ ∈ E → ∃ i ∈ s₁, a i ∈ E := by
      by_contra hcon
      push Not at hcon
      exact hG₁_not ⟨PaperLib.Order.PFilter.isRound_roundAdjoin hMround hzy, hcon⟩
    obtain ⟨q₁, hq₁G₁, s₁, hq₁prop⟩ := hG₁_ex
    obtain ⟨p₁, hp₁M, u, hzu, _, hp₁uq₁⟩ :=
      (PaperLib.Order.PFilter.mem_roundAdjoin_iff hzy q₁).mp hq₁G₁
    let hzxc := wellInside_compl hxz
    let G₂ := PaperLib.Order.PFilter.roundAdjoin wellInside M hzxc
    have hG₂_not : G₂ ∉ S := fun hG₂S ↦
      hxcM (hMmax hG₂S (PaperLib.Order.PFilter.le_roundAdjoin M hzxc)
        (PaperLib.Order.PFilter.right_mem_roundAdjoin M hzxc))
    have hG₂_ex : ∃ q₂ ∈ G₂, ∃ s₂ : Finset I,
        ∀ E : DeVriesEnd wellInside, q₂ ∈ E → ∃ i ∈ s₂, a i ∈ E := by
      by_contra hcon
      push Not at hcon
      exact hG₂_not ⟨PaperLib.Order.PFilter.isRound_roundAdjoin hMround hzxc, hcon⟩
    obtain ⟨q₂, hq₂G₂, s₂, hq₂prop⟩ := hG₂_ex
    obtain ⟨p₂, hp₂M, v, hzcv, _, hp₂vq₂⟩ :=
      (PaperLib.Order.PFilter.mem_roundAdjoin_iff hzxc q₂).mp hq₂G₂
    obtain ⟨E, hp₁₂E, hsE⟩ := hMavoid (p₁ ⊓ p₂) (M.inf_mem hp₁M hp₂M) (s₁ ∪ s₂)
    have hp₁E : p₁ ∈ E := E.mem_of_le inf_le_left hp₁₂E
    have hp₂E : p₂ ∈ E := E.mem_of_le inf_le_right hp₁₂E
    have huE : u ∉ E := fun hu ↦ by
      obtain ⟨i, hi, hai⟩ := hq₁prop E (E.mem_of_le hp₁uq₁ (E.inf_mem hp₁E hu))
      exact hsE i (Finset.mem_union_left s₂ hi) hai
    have hvE : v ∉ E := fun hv ↦ by
      obtain ⟨i, hi, hai⟩ := hq₂prop E (E.mem_of_le hp₂vq₂ (E.inf_mem hp₂E hv))
      exact hsE i (Finset.mem_union_right s₁ hi) hai
    have hzcE : zᶜ ∈ E := (E.wellInside_mem_or_compl_mem hzu).resolve_right huE
    have hzccE : zᶜᶜ ∈ E := (E.wellInside_mem_or_compl_mem hzcv).resolve_right hvE
    rw [compl_compl] at hzccE
    exact E.bot_notMem ((inf_compl_eq_bot (a := z)) ▸ E.inf_mem hzccE hzcE)
  obtain ⟨i₀, hai₀⟩ := hcov ⟨M, hMEnd⟩
  obtain ⟨E, hai₀E, hnot⟩ := hMavoid (a i₀) hai₀ {i₀}
  exact hnot i₀ (Finset.mem_singleton_self i₀) hai₀E

/-- The De Vries end space `DeVriesEnd wellInside` is compact (`CompactSpace`). -/
instance instCompactSpace : CompactSpace (DeVriesEnd wellInside) := by
  classical
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hUcov ↦ ?_⟩
  have hbasis : ∀ E : DeVriesEnd wellInside, ∃ i : ι, ∃ a : B,
      E ∈ basicSet wellInside a ∧ basicSet wellInside a ⊆ U i := by
    intro E
    obtain ⟨i, hiE⟩ := Set.mem_iUnion.mp (hUcov trivial)
    obtain ⟨_, ⟨a, rfl⟩, haE, haU⟩ :=
      isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hiE (hUo i)
    exact ⟨i, a, haE, haU⟩
  choose idx a haE haU using hbasis
  obtain ⟨s, hs⟩ := finite_subcover_basicSet a fun E ↦ ⟨E, haE E⟩
  refine ⟨s.image idx, fun E _ ↦ ?_⟩
  obtain ⟨E₀, hE₀s, hEE₀⟩ := hs E
  exact Set.mem_iUnion₂.mpr ⟨idx E₀, Finset.mem_image_of_mem idx hE₀s, haU E₀ hEE₀⟩

end SeparationAndCompactness

section ClosureBoundaryAndConnectedness

variable {B : Type*} [BooleanAlgebra B] {wellInside : B → B → Prop} [IsDeVriesRelation wellInside]

/-- Closure formula in `DeVriesEnd wellInside`:
`closure (basicSet wellInside x) = (basicSet wellInside xᶜ)ᶜ`. -/
@[simp, grind =]
theorem closure_basicSet_eq (x : B) :
    closure (basicSet wellInside x) = (basicSet wellInside xᶜ)ᶜ := by
  refine Set.Subset.antisymm
    (closure_minimal (Set.subset_compl_iff_disjoint_right.mpr (basicSet_disjoint_compl x))
      (isOpen_basicSet xᶜ).isClosed_compl) ?_
  intro E hxcE
  rw [mem_closure_iff]
  intro O hO hEO
  obtain ⟨_, ⟨y, rfl⟩, hyE, hyO⟩ :=
    isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hEO hO
  have hyx : y ⊓ x ≠ ⊥ := by
    intro hbot
    have hyxc : y ≤ xᶜ := le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hbot)
    exact hxcE (E.mem_of_le hyxc hyE)
  obtain ⟨E', hE'⟩ := (basicSet_nonempty_iff (wellInside := wellInside)).mpr hyx
  rw [basicSet_inf, Set.mem_inter_iff] at hE'
  exact ⟨E', hyO hE'.1, hE'.2⟩

/-- Every basic set `basicSet wellInside x` is regular open in `DeVriesEnd wellInside`. -/
theorem isRegularOpen_basicSet (x : B) :
    _root_.TopologicalSpace.IsRegularOpen (basicSet wellInside x) := by
  rw [_root_.TopologicalSpace.isRegularOpen_iff, closure_basicSet_eq]
  refine Set.Subset.antisymm ?_
    (interior_maximal (Set.subset_compl_iff_disjoint_right.mpr (basicSet_disjoint_compl x))
      (isOpen_basicSet x))
  intro E hE
  obtain ⟨_, ⟨y, rfl⟩, hyE, hysub⟩ :=
    isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hE isOpen_interior
  have hyxc : y ⊓ xᶜ = ⊥ := by
    by_contra hne
    obtain ⟨E', hE'⟩ := (basicSet_nonempty_iff (wellInside := wellInside)).mpr hne
    rw [basicSet_inf, Set.mem_inter_iff] at hE'
    exact (interior_subset (hysub hE'.1)) hE'.2
  have hyx : y ≤ x := sdiff_eq_bot_iff.mp (by rw [sdiff_eq]; exact hyxc)
  exact E.mem_of_le hyx hyE

private lemma closure_basicSet_sup (x y : B) :
    closure (basicSet wellInside (x ⊔ y)) =
      closure (basicSet wellInside x) ∪ closure (basicSet wellInside y) := by
  simp only [closure_basicSet_eq, compl_sup, basicSet_inf, Set.compl_inter]

private lemma closure_basicSet_finsetSup {ι : Type*} (s : Finset ι) (a : ι → B) :
    closure (basicSet wellInside (s.sup a)) = ⋃ i ∈ s, closure (basicSet wellInside (a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t _ ih =>
    rw [Finset.sup_insert, closure_basicSet_sup, ih, Finset.set_biUnion_insert]

/-- Contact in a De Vries algebra is equivalent to nonempty intersection of closures of the
corresponding basic open sets in `DeVriesEnd wellInside`. -/
theorem contact_iff_nonempty_inter_closure_basicSet (x y : B) :
    contactOfWellInside wellInside x y ↔
      (closure (basicSet wellInside x) ∩ closure (basicSet wellInside y)).Nonempty := by
  rw [closure_basicSet_eq, closure_basicSet_eq]
  refine ⟨fun hxy ↦ ?_, fun ⟨E, hxE, hyE⟩ hnc ↦ ?_⟩
  · let S : Set (_root_.Order.PFilter B) :=
      {F | PaperLib.Order.PFilter.IsRound wellInside F ∧
        ∀ p ∈ F, contactOfWellInside wellInside (p ⊓ x) y}
    have hbot : (⊥ : _root_.Order.PFilter B) ∈ S := by
      refine ⟨PaperLib.Order.PFilter.isRound_bot, fun p hp ↦ ?_⟩
      rw [_root_.Order.PFilter.mem_bot] at hp
      subst hp
      simpa using hxy
    have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ F₀ ∈ C, ∃ ub ∈ S, ∀ F ∈ C, F ≤ ub := by
      intro C hCS hC F₀ hF₀
      refine ⟨sSup C,
        ⟨PaperLib.Order.PFilter.isRound_sSup_chain hC ⟨F₀, hF₀⟩ fun F hF ↦ (hCS hF).1,
        fun p hp ↦ ?_⟩, fun F hF ↦ le_sSup hF⟩
      obtain ⟨F, hFC, hpF⟩ := (PaperLib.Order.PFilter.mem_sSup_of_isChain hC ⟨F₀, hF₀⟩).mp hp
      exact (hCS hFC).2 p hpF
    obtain ⟨M, -, ⟨hMround, hMcont⟩, hMmax⟩ := zorn_le_nonempty₀ S hchain ⊥ hbot
    have hMprop : M.IsProper := by
      rw [_root_.Order.PFilter.isProper_iff_bot_notMem]
      intro hbotM
      have hbc := hMcont ⊥ hbotM
      rw [bot_inf_eq] at hbc
      exact PaperLib.BooleanContactAlgebra.not_contact_bot_left y hbc
    have hMEnd : PaperLib.Order.PFilter.IsDeVriesEnd wellInside M := by
      rw [PaperLib.Order.PFilter.isDeVriesEnd_iff_wellInside_mem_or_compl_mem hMround hMprop]
      intro a b hab
      by_contra hnot
      rw [not_or] at hnot
      obtain ⟨hacM, hbM⟩ := hnot
      obtain ⟨z, haz, hzb⟩ := exists_wellInside_between hab
      let G₁ := PaperLib.Order.PFilter.roundAdjoin wellInside M hzb
      have hG₁_not : G₁ ∉ S := fun hG₁S ↦
        hbM (hMmax hG₁S (PaperLib.Order.PFilter.le_roundAdjoin M hzb)
          (PaperLib.Order.PFilter.right_mem_roundAdjoin M hzb))
      have hG₁_ex : ∃ q₁ ∈ G₁, ¬ contactOfWellInside wellInside (q₁ ⊓ x) y := by
        by_contra hcon
        push Not at hcon
        exact hG₁_not ⟨PaperLib.Order.PFilter.isRound_roundAdjoin hMround hzb, hcon⟩
      obtain ⟨q₁, hq₁G₁, hq₁nc⟩ := hG₁_ex
      obtain ⟨p₁, hp₁M, u, hzu, _, hp₁uq₁⟩ :=
        (PaperLib.Order.PFilter.mem_roundAdjoin_iff hzb q₁).mp hq₁G₁
      have hp₁ux : ¬ contactOfWellInside wellInside ((p₁ ⊓ u) ⊓ x) y := fun hc ↦
        hq₁nc (PaperLib.BooleanContactAlgebra.contact_mono_left hc (inf_le_inf_right x hp₁uq₁))
      let hzac := wellInside_compl haz
      let G₂ := PaperLib.Order.PFilter.roundAdjoin wellInside M hzac
      have hG₂_not : G₂ ∉ S := fun hG₂S ↦
        hacM (hMmax hG₂S (PaperLib.Order.PFilter.le_roundAdjoin M hzac)
          (PaperLib.Order.PFilter.right_mem_roundAdjoin M hzac))
      have hG₂_ex : ∃ q₂ ∈ G₂, ¬ contactOfWellInside wellInside (q₂ ⊓ x) y := by
        by_contra hcon
        push Not at hcon
        exact hG₂_not ⟨PaperLib.Order.PFilter.isRound_roundAdjoin hMround hzac, hcon⟩
      obtain ⟨q₂, hq₂G₂, hq₂nc⟩ := hG₂_ex
      obtain ⟨p₂, hp₂M, v, hzcv, _, hp₂vq₂⟩ :=
        (PaperLib.Order.PFilter.mem_roundAdjoin_iff hzac q₂).mp hq₂G₂
      have hp₂vx : ¬ contactOfWellInside wellInside ((p₂ ⊓ v) ⊓ x) y := fun hc ↦
        hq₂nc (PaperLib.BooleanContactAlgebra.contact_mono_left hc (inf_le_inf_right x hp₂vq₂))
      have huv_top : u ⊔ v = ⊤ := by
        have hucv : uᶜ ≤ v :=
          (le_of_wellInside (wellInside_compl hzu)).trans (le_of_wellInside hzcv)
        rw [← top_le_iff, ← sup_compl_eq_top (x := u)]
        exact sup_le_sup_left hucv u
      have hp₁ : ((p₁ ⊓ p₂) ⊓ x) ⊓ u ≤ p₁ := (inf_le_left.trans inf_le_left).trans inf_le_left
      have hp₂ : ((p₁ ⊓ p₂) ⊓ x) ⊓ v ≤ p₂ := (inf_le_left.trans inf_le_left).trans inf_le_right
      have hle_sup : (p₁ ⊓ p₂) ⊓ x ≤ ((p₁ ⊓ u) ⊓ x) ⊔ ((p₂ ⊓ v) ⊓ x) := by
        calc (p₁ ⊓ p₂) ⊓ x
            = ((p₁ ⊓ p₂) ⊓ x) ⊓ (u ⊔ v) := by rw [huv_top, inf_top_eq]
          _ = (((p₁ ⊓ p₂) ⊓ x) ⊓ u) ⊔ (((p₁ ⊓ p₂) ⊓ x) ⊓ v) := inf_sup_left _ _ _
          _ ≤ ((p₁ ⊓ u) ⊓ x) ⊔ ((p₂ ⊓ v) ⊓ x) := by
              refine sup_le_sup ?_ ?_
              · exact le_inf (le_inf hp₁ inf_le_right) (inf_le_left.trans inf_le_right)
              · exact le_inf (le_inf hp₂ inf_le_right) (inf_le_left.trans inf_le_right)
      have hcont_sup :
          contactOfWellInside wellInside (((p₁ ⊓ u) ⊓ x) ⊔ ((p₂ ⊓ v) ⊓ x)) y :=
        PaperLib.BooleanContactAlgebra.contact_mono_left
          (hMcont (p₁ ⊓ p₂) (M.inf_mem hp₁M hp₂M)) hle_sup
      rcases (PaperLib.BooleanContactAlgebra.contact_sup_left_iff
        (C := contactOfWellInside wellInside)).mp hcont_sup with h1 | h2
      · exact hp₁ux h1
      · exact hp₂vx h2
    let E : DeVriesEnd wellInside := ⟨M, hMEnd⟩
    refine ⟨E, fun hxcE ↦ ?_, fun hycE ↦ ?_⟩
    · have hbotc := hMcont xᶜ hxcE
      rw [compl_inf_self] at hbotc
      exact PaperLib.BooleanContactAlgebra.not_contact_bot_left y hbotc
    · obtain ⟨w, hwM, hwyc⟩ := hMround yᶜ hycE
      have hwy : contactOfWellInside wellInside w y :=
        PaperLib.BooleanContactAlgebra.contact_mono_left (hMcont w hwM) inf_le_left
      exact hwy hwyc
  · exact (E.wellInside_mem_or_compl_mem hnc).elim hxE hyE

/-- Boundary-point characterization: `x` and `xᶜ` are in contact if and only if there exists
a De Vries end containing neither `x` nor `xᶜ`. -/
theorem contact_compl_self_iff_exists_notMem (x : B) :
    contactOfWellInside wellInside x xᶜ ↔
      ∃ E : DeVriesEnd wellInside, x ∉ E ∧ xᶜ ∉ E := by
  rw [contact_iff_nonempty_inter_closure_basicSet, closure_basicSet_eq, closure_basicSet_eq,
    compl_compl]
  exact ⟨fun ⟨E, hxc, hx⟩ ↦ ⟨E, hx, hxc⟩, fun ⟨E, hx, hxc⟩ ↦ ⟨E, hxc, hx⟩⟩

/-- Connectedness characterization: `DeVriesEnd wellInside` is connected if and only if `B` is
nontrivial and every nontrivial element `x ∉ {⊥, ⊤}` satisfies `contactOfWellInside wellInside x xᶜ`
(equivalently, `¬ wellInside x x`). -/
theorem connectedSpace_iff :
    ConnectedSpace (DeVriesEnd wellInside) ↔
      Nontrivial B ∧ ∀ x : B, x ≠ ⊥ → x ≠ ⊤ → contactOfWellInside wellInside x xᶜ := by
  rw [connectedSpace_iff_clopen, nonempty_iff_nontrivial]
  refine and_congr_right fun _ ↦ ⟨fun hclopen x hxbot hxtop ↦ ?_, fun hconn s hs ↦ ?_⟩
  · by_contra hnc
    have hcov : ∀ E : DeVriesEnd wellInside, x ∈ E ∨ xᶜ ∈ E := by
      intro E
      by_contra hnot
      rw [not_or] at hnot
      exact hnc ((contact_compl_self_iff_exists_notMem x).mpr ⟨E, hnot⟩)
    have hcompl : (basicSet wellInside x)ᶜ = basicSet wellInside xᶜ := by
      ext E
      simp only [Set.mem_compl_iff, mem_basicSet]
      exact ⟨fun hx ↦ (hcov E).resolve_left hx,
        fun hxc hx ↦ (Set.disjoint_left.mp (basicSet_disjoint_compl x)) hx hxc⟩
    have hcl : IsClopen (basicSet wellInside x) :=
      ⟨by rw [← isOpen_compl_iff, hcompl]; exact isOpen_basicSet xᶜ, isOpen_basicSet x⟩
    rcases hclopen (basicSet wellInside x) hcl with hbot | htop
    · obtain ⟨E, hE⟩ := (basicSet_nonempty_iff (wellInside := wellInside)).mpr hxbot
      rw [hbot] at hE
      exact hE
    · have hxc_ne : xᶜ ≠ ⊥ := fun hxc ↦ hxtop (compl_eq_bot.mp hxc)
      obtain ⟨E, hE⟩ := (basicSet_nonempty_iff (wellInside := wellInside)).mpr hxc_ne
      rw [← hcompl, htop] at hE
      exact hE trivial
  · by_cases hsne : s.Nonempty
    · refine Or.inr ?_
      by_contra hsuniv
      have hbasis : ∀ E : s, ∃ a : B,
          E.1 ∈ basicSet wellInside a ∧ basicSet wellInside a ⊆ s := by
        intro E
        obtain ⟨_, ⟨a, rfl⟩, haE, has⟩ :=
          isTopologicalBasis_range_basicSet.exists_subset_of_mem_open E.2 hs.isOpen
        exact ⟨a, haE, has⟩
      choose a haE has using hbasis
      obtain ⟨t, ht⟩ := hs.isClosed.isCompact.elim_finite_subcover
        (fun E : s ↦ basicSet wellInside (a E)) (fun E ↦ isOpen_basicSet (a E))
        (fun E hE ↦ Set.mem_iUnion.mpr ⟨⟨E, hE⟩, haE ⟨E, hE⟩⟩)
      let x : B := t.sup a
      have hs_sub : s ⊆ basicSet wellInside x :=
        ht.trans (Set.iUnion₂_subset fun E hEt ↦ basicSet_mono (Finset.le_sup hEt))
      have hcl_sub : closure (basicSet wellInside x) ⊆ s := by
        rw [closure_basicSet_finsetSup]
        exact Set.iUnion₂_subset fun E _ ↦ closure_minimal (has E) hs.isClosed
      have hs_eq : s = basicSet wellInside x :=
        Set.Subset.antisymm hs_sub (subset_closure.trans hcl_sub)
      have hxbot : x ≠ ⊥ := (basicSet_nonempty_iff (wellInside := wellInside)).mp
        (hsne.mono hs_sub)
      have hxtop : x ≠ ⊤ := fun hx ↦ hsuniv (by rw [hs_eq, hx, basicSet_top])
      obtain ⟨E, hxE, hxcE⟩ := (contact_compl_self_iff_exists_notMem x).mp (hconn x hxbot hxtop)
      have hEcl : E ∈ closure (basicSet wellInside x) := by
        rw [closure_basicSet_eq]
        exact hxcE
      exact hxE (hs_sub (hcl_sub hEcl))
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hsne)

end ClosureBoundaryAndConnectedness

end DeVriesEnd

end PaperLib.Order.DeVries

/-! ### Algebraic and spatial De Vries duality -/

namespace PaperLib.Order.DeVries

namespace DeVriesEnd

section AlgebraicDuality

variable {B : Type*} [BooleanAlgebra B] (wellInside : B → B → Prop)

/-- Bundled regular open set `basicRegularOpen wellInside x` in
`TopologicalSpace.RegularOpen (DeVriesEnd wellInside)`. -/
@[expose] def basicRegularOpen [IsDeVriesRelation wellInside] (x : B) :
    _root_.TopologicalSpace.RegularOpen (DeVriesEnd wellInside) :=
  ⟨basicSet wellInside x, isRegularOpen_basicSet (wellInside := wellInside) x⟩

/-- Definitional unfolding of `PaperLib.Order.DeVries.DeVriesEnd.basicRegularOpen`. -/
lemma basicRegularOpen_def [IsDeVriesRelation wellInside] (x : B) :
    basicRegularOpen wellInside x =
      ⟨basicSet wellInside x, isRegularOpen_basicSet (wellInside := wellInside) x⟩ := rfl

@[simp, norm_cast, grind =]
lemma coe_basicRegularOpen [IsDeVriesRelation wellInside] (x : B) :
    (basicRegularOpen wellInside x : Set (DeVriesEnd wellInside)) = basicSet wellInside x := rfl

@[simp, grind =]
lemma mem_basicRegularOpen {wellInside : B → B → Prop} [IsDeVriesRelation wellInside]
    {x : B} {E : DeVriesEnd wellInside} :
    E ∈ basicRegularOpen wellInside x ↔ x ∈ E := Iff.rfl

/-- Algebraic De Vries representation: canonical De Vries embedding
`(B, wellInside) ↪ (RegularOpen (DeVriesEnd wellInside), RegularOpen.wellInside)` sending
`x ↦ basicRegularOpen wellInside x`. -/
@[expose] def regularOpenEmbedding [IsDeVriesRelation wellInside] :
    DeVriesEmbedding wellInside
      (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := DeVriesEnd wellInside)) where
  toRelEmbedding :=
    OrderEmbedding.ofMapLEIff (basicRegularOpen wellInside) fun _ _ ↦ basicSet_subset_iff
  map_bot' := _root_.TopologicalSpace.RegularOpen.ext basicSet_bot
  map_top' := _root_.TopologicalSpace.RegularOpen.ext basicSet_top
  map_inf' x y := by
    change basicRegularOpen wellInside (x ⊓ y) =
      basicRegularOpen wellInside x ⊓ basicRegularOpen wellInside y
    exact _root_.TopologicalSpace.RegularOpen.ext (basicSet_inf x y)
  map_sup' x y := by
    change basicRegularOpen wellInside (x ⊔ y) =
      basicRegularOpen wellInside x ⊔ basicRegularOpen wellInside y
    have hcompl : ∀ z : B,
        basicRegularOpen wellInside zᶜ = (basicRegularOpen wellInside z)ᶜ := fun z ↦ by
      apply _root_.TopologicalSpace.RegularOpen.ext
      simp [closure_basicSet_eq]
    calc basicRegularOpen wellInside (x ⊔ y)
        = basicRegularOpen wellInside (xᶜ ⊓ yᶜ)ᶜ := by rw [← compl_sup, compl_compl]
      _ = (basicRegularOpen wellInside (xᶜ ⊓ yᶜ))ᶜ := hcompl (xᶜ ⊓ yᶜ)
      _ = (basicRegularOpen wellInside xᶜ ⊓ basicRegularOpen wellInside yᶜ)ᶜ := by
          congr 1
          exact _root_.TopologicalSpace.RegularOpen.ext (basicSet_inf xᶜ yᶜ)
      _ = ((basicRegularOpen wellInside x)ᶜ ⊓ (basicRegularOpen wellInside y)ᶜ)ᶜ := by
          rw [hcompl x, hcompl y]
      _ = basicRegularOpen wellInside x ⊔ basicRegularOpen wellInside y := by
          rw [← compl_sup, compl_compl]
  map_compl' x := by
    change basicRegularOpen wellInside xᶜ = (basicRegularOpen wellInside x)ᶜ
    apply _root_.TopologicalSpace.RegularOpen.ext
    simp [closure_basicSet_eq]
  map_wellInside_iff' {x y} := by
    change wellInside x y ↔
      closure (basicSet wellInside x) ⊆ basicSet wellInside y
    rw [closure_basicSet_eq]
    refine ⟨fun hxy E hxc ↦ (E.wellInside_mem_or_compl_mem hxy).resolve_left hxc, fun hsub ↦ ?_⟩
    by_contra hnxy
    have hcont : contactOfWellInside wellInside x yᶜ := by
      rw [contactOfWellInside_iff, compl_compl]
      exact hnxy
    obtain ⟨E, hxE, hyE⟩ := (contact_iff_nonempty_inter_closure_basicSet x yᶜ).mp hcont
    rw [closure_basicSet_eq] at hxE
    rw [closure_basicSet_eq, compl_compl] at hyE
    exact hyE (hsub hxE)

@[simp, grind =]
lemma regularOpenEmbedding_apply [IsDeVriesRelation wellInside] (x : B) :
    regularOpenEmbedding wellInside x = basicRegularOpen wellInside x := rfl

/-- The canonical De Vries embedding `PaperLib.Order.DeVries.DeVriesEnd.regularOpenEmbedding` is
dense in `TopologicalSpace.RegularOpen (DeVriesEnd wellInside)`. -/
theorem regularOpenEmbedding_isDense [IsDeVriesRelation wellInside] :
    (regularOpenEmbedding wellInside).IsDense := by
  intro U hU
  have hUne : (U : Set (DeVriesEnd wellInside)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ hU (_root_.TopologicalSpace.RegularOpen.ext h)
  obtain ⟨E, hEU⟩ := hUne
  obtain ⟨_, ⟨x, rfl⟩, hxE, hxU⟩ :=
    isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hEU U.isOpen
  exact ⟨x, (basicSet_nonempty_iff (wellInside := wellInside)).mp ⟨E, hxE⟩, hxU⟩

/-- Strong `≪`-density of `PaperLib.Order.DeVries.DeVriesEnd.regularOpenEmbedding`: whenever
`U ≪ V` in `RegularOpen (DeVriesEnd wellInside)`, there exists `z : B` with `U ≪ emb z` and
`emb z ≪ V`. -/
theorem exists_wellInside_regularOpenEmbedding_between [IsDeVriesRelation wellInside]
    (U V : _root_.TopologicalSpace.RegularOpen (DeVriesEnd wellInside))
    (hUV : PaperLib.TopologicalSpace.RegularOpen.wellInside U V) :
    ∃ z : B,
      PaperLib.TopologicalSpace.RegularOpen.wellInside U (regularOpenEmbedding wellInside z) ∧
      PaperLib.TopologicalSpace.RegularOpen.wellInside (regularOpenEmbedding wellInside z) V := by
  classical
  rw [PaperLib.TopologicalSpace.RegularOpen.wellInside_iff] at hUV
  have hpt : ∀ E : closure (U : Set (DeVriesEnd wellInside)), ∃ a : B,
      E.1 ∈ basicSet wellInside a ∧ closure (basicSet wellInside a) ⊆ V := by
    intro E
    obtain ⟨_, ⟨b, rfl⟩, hbE, hbV⟩ :=
      isTopologicalBasis_range_basicSet.exists_subset_of_mem_open (hUV E.2) V.isOpen
    obtain ⟨a, haE, hab⟩ := E.1.isRound b hbE
    refine ⟨a, haE, ?_⟩
    have hab' : PaperLib.TopologicalSpace.RegularOpen.wellInside
        (regularOpenEmbedding wellInside a) (regularOpenEmbedding wellInside b) :=
      ((regularOpenEmbedding wellInside).map_wellInside_iff a b).mpr hab
    exact hab'.trans hbV
  choose a haE haV using hpt
  obtain ⟨t, ht⟩ := isClosed_closure.isCompact.elim_finite_subcover
    (fun E : closure (U : Set (DeVriesEnd wellInside)) ↦ basicSet wellInside (a E))
    (fun E ↦ isOpen_basicSet (a E))
    (fun E hE ↦ Set.mem_iUnion.mpr ⟨⟨E, hE⟩, haE ⟨E, hE⟩⟩)
  refine ⟨t.sup a, ?_, ?_⟩
  · rw [PaperLib.TopologicalSpace.RegularOpen.wellInside_iff, regularOpenEmbedding_apply,
      coe_basicRegularOpen]
    exact ht.trans (Set.iUnion₂_subset fun E hEt ↦ basicSet_mono (Finset.le_sup hEt))
  · rw [PaperLib.TopologicalSpace.RegularOpen.wellInside_iff, regularOpenEmbedding_apply,
      coe_basicRegularOpen, closure_basicSet_finsetSup]
    exact Set.iUnion₂_subset fun E _ ↦ haV E

end AlgebraicDuality

section CompleteAlgebraicDuality

/-- Complete De Vries algebra representation: when `[CompleteBooleanAlgebra B]`,
`PaperLib.Order.DeVries.DeVriesEnd.basicRegularOpen` is a De Vries isomorphism
`(B, wellInside) ≃ (RegularOpen (DeVriesEnd wellInside), RegularOpen.wellInside)` with inverse
`U ↦ sSup {a : B | basicSet wellInside a ⊆ U}`. -/
@[expose] noncomputable def completeRegularOpenIso {B : Type*} [CompleteBooleanAlgebra B]
    (wellInside : B → B → Prop) [IsDeVriesRelation wellInside] :
    DeVriesIso wellInside
      (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := DeVriesEnd wellInside)) where
  toRelIso := RelIso.ofSurjective (regularOpenEmbedding wellInside).toRelEmbedding <| by
    intro U
    let S : Set B := {a : B | basicSet wellInside a ⊆ U}
    refine ⟨sSup S, _root_.TopologicalSpace.RegularOpen.ext ?_⟩
    change (basicRegularOpen wellInside (sSup S) : Set (DeVriesEnd wellInside)) = U
    rw [coe_basicRegularOpen]
    refine Set.Subset.antisymm ?_ fun E hEU ↦ ?_
    · refine (interior_maximal ?_ (isOpen_basicSet (sSup S))).trans
        U.interior_closure_coe.subset
      intro E hxE
      rw [mem_closure_iff]
      intro O hO hEO
      obtain ⟨_, ⟨b, rfl⟩, hbE, hbO⟩ :=
        isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hEO hO
      have hxb_ne : sSup S ⊓ b ≠ ⊥ := fun hbot ↦
        E.bot_notMem (hbot ▸ E.inf_mem hxE hbE)
      rw [sSup_inf_eq, iSup_subtype'] at hxb_ne
      have hex : ∃ a : S, a.1 ⊓ b ≠ ⊥ := by
        by_contra hno
        push Not at hno
        apply hxb_ne
        simp [hno]
      obtain ⟨⟨a, haS⟩, hab_ne⟩ := hex
      obtain ⟨E', hE'⟩ := (basicSet_nonempty_iff (wellInside := wellInside)).mpr hab_ne
      rw [basicSet_inf, Set.mem_inter_iff] at hE'
      exact ⟨E', hbO hE'.2, haS hE'.1⟩
    · obtain ⟨_, ⟨a, rfl⟩, haE, haU⟩ :=
        isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hEU U.isOpen
      exact basicSet_mono (le_sSup haU) haE
  map_wellInside_iff' := (regularOpenEmbedding wellInside).map_wellInside_iff'

@[simp, grind =]
lemma completeRegularOpenIso_apply {B : Type*} [CompleteBooleanAlgebra B]
    (wellInside : B → B → Prop) [IsDeVriesRelation wellInside] (x : B) :
    completeRegularOpenIso wellInside x = basicRegularOpen wellInside x := rfl

end CompleteAlgebraicDuality

end DeVriesEnd

end PaperLib.Order.DeVries

namespace PaperLib.TopologicalSpace

section SpatialDeVriesDuality

open _root_.TopologicalSpace Set
open scoped Topology

variable {X : Type*} [_root_.TopologicalSpace X]

variable (X) in
/-- Spatial De Vries duality: every compact Hausdorff space `X` is homeomorphic to the De Vries
end space of its complete De Vries algebra
`(RegularOpen X, PaperLib.TopologicalSpace.RegularOpen.wellInside)`. -/
@[expose] noncomputable def deVriesEndHomeomorph [CompactSpace X] [T2Space X] :
    X ≃ₜ PaperLib.Order.DeVries.DeVriesEnd
      (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := X)) :=
  let mkFilter : X → _root_.Order.PFilter (_root_.TopologicalSpace.RegularOpen X) := fun x ↦
    _root_.Order.IsPFilter.toPFilter <|
      _root_.Order.IsPFilter.of_def (F := {U : _root_.TopologicalSpace.RegularOpen X | x ∈ U})
        ⟨⊤, trivial⟩
        (fun U hU V hV ↦ ⟨U ⊓ V, ⟨hU, hV⟩, inf_le_left, inf_le_right⟩)
        (fun hUV hU ↦ hUV hU)
  let toEnd : X → PaperLib.Order.DeVries.DeVriesEnd
      (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := X)) := fun x ↦
    { toPFilter := mkFilter x
      isDeVriesEnd := by
        have hround : PaperLib.Order.PFilter.IsRound
            (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := X)) (mkFilter x) := by
          intro U hxU
          obtain ⟨C, hCnhds, hCclosed, hCU⟩ :=
            exists_mem_nhds_isClosed_subset (U.isOpen.mem_nhds hxU)
          refine ⟨_root_.TopologicalSpace.RegularOpen.ofSet (interior C), ?_, ?_⟩
          · change x ∈ interior (closure (interior C))
            exact isOpen_interior.subset_interior_closure (mem_interior_iff_mem_nhds.mpr hCnhds)
          · rw [PaperLib.TopologicalSpace.RegularOpen.wellInside_iff,
              _root_.TopologicalSpace.RegularOpen.coe_ofSet]
            exact ((closure_mono interior_subset).trans closure_closure.subset).trans
              ((closure_mono interior_subset).trans (hCclosed.closure_eq.subset.trans hCU))
        have hprop : (mkFilter x).IsProper :=
          _root_.Order.PFilter.isProper_of_notMem
            (x := (⊥ : _root_.TopologicalSpace.RegularOpen X)) id
        rw [PaperLib.Order.PFilter.isDeVriesEnd_iff_wellInside_mem_or_compl_mem hround hprop]
        intro U V hUV
        rw [PaperLib.TopologicalSpace.RegularOpen.wellInside_iff] at hUV
        by_cases hx : x ∈ closure (U : Set X)
        · exact Or.inr (hUV hx)
        · exact Or.inl hx }
  have hcont : Continuous toEnd := by
    refine continuous_generateFrom_iff.mpr ?_
    rintro _ ⟨U, rfl⟩
    exact U.isOpen
  have hinj : Function.Injective toEnd := by
    intro x y hxy
    by_contra hne
    obtain ⟨U, _, hUo, _, hxU, hyV, hdisj⟩ :=
      t2Space_iff_exists_disjoint_isRegularOpen.mp ‹_› hne
    have hxmem : (⟨U, hUo⟩ : _root_.TopologicalSpace.RegularOpen X) ∈ toEnd x := hxU
    rw [hxy] at hxmem
    exact Set.disjoint_right.mp hdisj hyV hxmem
  have hsurj : Function.Surjective toEnd := by
    intro E
    let ι := {U : _root_.TopologicalSpace.RegularOpen X // U ∈ E}
    have _ : Nonempty ι := ⟨⟨⊤, E.top_mem⟩⟩
    have hdir : Directed (· ≥ ·) (fun u : ι ↦ closure (u.1 : Set X)) := by
      rintro ⟨U₁, hU₁⟩ ⟨U₂, hU₂⟩
      exact ⟨⟨U₁ ⊓ U₂, E.inf_mem hU₁ hU₂⟩,
        closure_mono Set.inter_subset_left, closure_mono Set.inter_subset_right⟩
    have hne : ∀ u : ι, (closure (u.1 : Set X)).Nonempty := by
      rintro ⟨U, hU⟩
      refine Nonempty.closure (Set.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_)
      exact E.bot_notMem ((_root_.TopologicalSpace.RegularOpen.ext hemp : U = ⊥) ▸ hU)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun u : ι ↦ closure (u.1 : Set X)) hdir hne
      (fun _ ↦ isClosed_closure.isCompact) (fun _ ↦ isClosed_closure)
    refine ⟨x, (E.eq_of_le fun V hVE ↦ ?_).symm⟩
    obtain ⟨U, hUE, hUV⟩ := E.isRound V hVE
    exact hUV (Set.mem_iInter.mp hx ⟨U, hUE⟩)
  let e : X ≃ PaperLib.Order.DeVries.DeVriesEnd
      (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := X)) :=
    { toFun := toEnd
      invFun := Function.surjInv hsurj
      left_inv := Function.leftInverse_surjInv ⟨hinj, hsurj⟩
      right_inv := Function.rightInverse_surjInv hsurj }
  { toEquiv := e
    continuous_toFun := hcont
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e) hcont }

@[simp, grind =]
lemma mem_deVriesEndHomeomorph_apply [CompactSpace X] [T2Space X]
    (x : X) (U : _root_.TopologicalSpace.RegularOpen X) :
    U ∈ deVriesEndHomeomorph X x ↔ x ∈ U := Iff.rfl

end SpatialDeVriesDuality

end PaperLib.TopologicalSpace

/-! ### Positive and separation witnesses -/

namespace PaperLib.Order.DeVries

section Witnesses

/-- Positive witness: on the compact Hausdorff connected interval `I = [0, 1]`, the De Vries end
space of `RegularOpen I` is connected. -/
theorem DeVriesEnd.connectedSpace_unitInterval :
    ConnectedSpace
      (DeVriesEnd
        (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := Set.Icc (0 : ℝ) 1))) :=
  @Function.Surjective.connectedSpace (Set.Icc (0 : ℝ) 1) _ _ _ inferInstance
    (PaperLib.TopologicalSpace.deVriesEndHomeomorph (Set.Icc (0 : ℝ) 1))
    (PaperLib.TopologicalSpace.deVriesEndHomeomorph (Set.Icc (0 : ℝ) 1)).surjective
    (PaperLib.TopologicalSpace.deVriesEndHomeomorph (Set.Icc (0 : ℝ) 1)).continuous

/-- Non-ultrafilter boundary witness: in `RegularOpen [0, 1]`, the regular open subset
`[0, 1/2)` is nontrivial (`≠ ⊥`, `≠ ⊤`), is in contact with its complement `(1/2, 1]`, and
admits a De Vries end containing neither `[0, 1/2)` nor `(1/2, 1]`. -/
theorem DeVriesEnd.exists_boundary_end_unitInterval :
    ∃ (x : _root_.TopologicalSpace.RegularOpen (Set.Icc (0 : ℝ) 1)),
      x ≠ ⊥ ∧ x ≠ ⊤ ∧
      contactOfWellInside PaperLib.TopologicalSpace.RegularOpen.wellInside x xᶜ ∧
      ∃ E : DeVriesEnd
          (PaperLib.TopologicalSpace.RegularOpen.wellInside (X := Set.Icc (0 : ℝ) 1)),
        x ∉ E ∧ xᶜ ∉ E := by
  let I := Set.Icc (0 : ℝ) 1
  let Uset : Set I := {t : I | (t : ℝ) < 1 / 2}
  have hUo : IsOpen Uset :=
    continuous_subtype_val.isOpen_preimage _ isOpen_Iio
  have hUcl : closure Uset = {t : I | (t : ℝ) ≤ 1 / 2} := by
    ext t
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · have hclosed : IsClosed ({s : I | (s : ℝ) ≤ 1 / 2}) :=
        isClosed_Iic.preimage continuous_subtype_val
      exact closure_minimal
        (fun s (hs : s ∈ Uset) ↦ show (s : ℝ) ≤ 1 / 2 from le_of_lt hs) hclosed ht
    · rcases lt_or_eq_of_le (show (t : ℝ) ≤ 1 / 2 from ht) with hlt | heq
      · exact subset_closure hlt
      · rw [mem_closure_iff]
        intro O hO htO
        rw [Metric.isOpen_iff] at hO
        obtain ⟨ε, hε, hball⟩ := hO t htO
        let r : ℝ := max 0 (1 / 2 - ε / 2)
        have hrI : r ∈ I := ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
        have hrt_lt : (⟨r, hrI⟩ : I) ∈ Uset :=
          max_lt (show (0 : ℝ) < 1 / 2 by norm_num) (show 1 / 2 - ε / 2 < 1 / 2 by linarith)
        have hr_dist : dist (⟨r, hrI⟩ : I) t < ε := by
          rw [Subtype.dist_eq, Real.dist_eq, heq, abs_sub_lt_iff]
          change r - 1 / 2 < ε ∧ 1 / 2 - r < ε
          have h2 : 1 / 2 - ε / 2 ≤ r := le_max_right _ _
          have h3 : r < 1 / 2 := hrt_lt
          exact ⟨by linarith, by linarith⟩
        exact ⟨⟨r, hrI⟩, hball hr_dist, hrt_lt⟩
  have hUreg : _root_.TopologicalSpace.IsRegularOpen Uset := by
    rw [_root_.TopologicalSpace.isRegularOpen_iff, hUcl]
    refine Set.Subset.antisymm (fun t ht ↦ ?_)
      (interior_maximal
        (fun s (hs : s ∈ Uset) ↦ show (s : ℝ) ≤ 1 / 2 from le_of_lt hs) hUo)
    have ht_le : (t : ℝ) ≤ 1 / 2 := interior_subset ht
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at ht
    obtain ⟨ε, hε, hball⟩ := ht
    by_contra hnt
    have ht_eq : (t : ℝ) = 1 / 2 := le_antisymm ht_le (not_lt.mp hnt)
    let r : ℝ := min 1 (1 / 2 + ε / 2)
    have hrI : r ∈ I := ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
    have hr_dist : dist (⟨r, hrI⟩ : I) t < ε := by
      rw [Subtype.dist_eq, Real.dist_eq, ht_eq, abs_sub_lt_iff]
      change r - 1 / 2 < ε ∧ 1 / 2 - r < ε
      have h1 : (1 / 2 : ℝ) ≤ r := le_min (by norm_num) (by linarith)
      have h2 : r ≤ 1 / 2 + ε / 2 := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    have hrle : (⟨r, hrI⟩ : I) ∈ {s : I | (s : ℝ) ≤ 1 / 2} := hball hr_dist
    have hrgt : (1 / 2 : ℝ) < r := lt_min (by norm_num) (by linarith)
    exact absurd hrle (not_le.mpr hrgt)
  let x : _root_.TopologicalSpace.RegularOpen I := ⟨Uset, hUreg⟩
  have hxbot : x ≠ ⊥ := by
    intro h
    have h0 : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : I) ∈ (x : Set I) := by
      change (0 : ℝ) < 1 / 2
      norm_num
    rw [h] at h0
    exact h0
  have hxtop : x ≠ ⊤ := by
    intro h
    have h1 : (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : I) ∈ (x : Set I) := by rw [h]; trivial
    exact absurd h1 (by change ¬ ((1 : ℝ) < 1 / 2); norm_num)
  have hcont : contactOfWellInside PaperLib.TopologicalSpace.RegularOpen.wellInside x xᶜ :=
    (DeVriesEnd.connectedSpace_iff.mp DeVriesEnd.connectedSpace_unitInterval).2 x hxbot hxtop
  exact ⟨x, hxbot, hxtop, hcont, (DeVriesEnd.contact_compl_self_iff_exists_notMem x).mp hcont⟩

/-- Separation witness: on `Bool × Bool` equipped with overlap contact (`x ≪ y ↔ x ≤ y`), the
end space is disconnected (`¬ ConnectedSpace`), contrasting with
`PaperLib.Order.DeVries.DeVriesEnd.connectedSpace_unitInterval`. -/
theorem DeVriesEnd.not_connectedSpace_boolProd :
    let wellInside : (Bool × Bool) → (Bool × Bool) → Prop :=
      PaperLib.BooleanContactAlgebra.wellInsideOfContact
        (PaperLib.BooleanContactAlgebra.overlapContact (Bool × Bool))
    let _ : IsDeVriesRelation wellInside :=
      PaperLib.BooleanContactAlgebra.isDeVriesRelation_wellInsideOfContact
        (fun {x y} hxy ↦ ⟨x, by
          rw [PaperLib.BooleanContactAlgebra.wellInsideOfContact_iff,
            PaperLib.BooleanContactAlgebra.overlapContact_iff]
          simp, hxy⟩)
        (fun {x} hx ↦ ⟨x, hx, by
          rw [PaperLib.BooleanContactAlgebra.wellInsideOfContact_iff,
            PaperLib.BooleanContactAlgebra.overlapContact_iff]
          simp⟩)
    ¬ ConnectedSpace (DeVriesEnd wellInside) := by
  intro wellInside hdv hconn
  have hcont := (@DeVriesEnd.connectedSpace_iff (Bool × Bool) _ wellInside hdv).mp hconn |>.2
    (true, false) (by decide) (by decide)
  rw [contactOfWellInside_wellInsideOfContact,
    PaperLib.BooleanContactAlgebra.overlapContact_iff] at hcont
  simp at hcont

end Witnesses

end PaperLib.Order.DeVries
