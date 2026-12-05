module

public import PaperLib.Order.BooleanAlgebra.Probability
public import PaperLib.Order.BooleanAlgebra.SigmaComplete
public import PaperLib.Order.CompleteBooleanAlgebra.RegularOpenSikorski.GlivenkoLoomisSikorski
public import PaperLib.SetTheory.Forcing.ChainCondition

import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Atoms
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Bases
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.Basic

/-!
# Maharam Measure Algebras, Weak Distributivity, and the Gaifman–Hales Theorem

This module develops the structural theory of complete Boolean algebras carrying strictly positive
$\sigma$-additive finite measures, Peirce atomic–atomless splitting, Stone-space infinite joins,
weak $(\omega, \omega)$-distributivity and its separation from the Cohen algebra `RO(2^ℕ)`,
Tarski's cardinality identity `#B ^ ℵ₀ = #B`, and the Gaifman–Hales theorem on countably
completely generated complete Boolean algebras, proved entirely under standard Lean axioms.
-/

public section

open Filter Set Topology
open scoped Function

universe u

namespace Order.GanterMeasureArguesian

/-! ### 1. Countably Additive Finite Measures, CCC, and Completeness -/

section SigmaAddMeasureAndCCC

/-- A countably additive ($\sigma$-additive) nonnegative finite measure on a Boolean algebra `B`,
extending `BooleanAlgebra.AddMeasure B` with infinite-sum additivity across countable pairwise
disjoint families admitting a least upper bound. -/
structure SigmaAddMeasure (B : Type*) [BooleanAlgebra B]
    extends BooleanAlgebra.AddMeasure B where
  /-- Countable additivity on pairwise disjoint sequences having a least upper bound `s`. -/
  hasSum_of_pairwise_disjoint' :
    ∀ (f : ℕ → B), Pairwise (Disjoint on f) → ∀ s : B, IsLUB (Set.range f) s →
      HasSum (fun n ↦ toFun (f n)) (toFun s)

namespace SigmaAddMeasure

section BasicAPI

variable {B : Type*} [BooleanAlgebra B]

/-- `FunLike` coercion evaluating a `SigmaAddMeasure` on elements of `B`. -/
instance instFunLike : FunLike (SigmaAddMeasure B) B ℝ where
  coe μ := μ.toFun
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, h => by congr 1; exact DFunLike.coe_injective h

@[simp] theorem toFun_eq_coe (μ : SigmaAddMeasure B) : μ.toFun = μ := rfl

@[simp] theorem coe_toAddMeasure (μ : SigmaAddMeasure B) : (μ.toAddMeasure : B → ℝ) = μ := rfl

@[ext] theorem ext {μ ν : SigmaAddMeasure B} (h : ∀ a, μ a = ν a) : μ = ν := DFunLike.ext μ ν h

theorem map_bot (μ : SigmaAddMeasure B) : μ ⊥ = 0 := μ.toAddMeasure.map_bot

theorem nonneg (μ : SigmaAddMeasure B) (a : B) : 0 ≤ μ a := μ.toAddMeasure.nonneg a

theorem map_sup_disjoint (μ : SigmaAddMeasure B) {a b : B} (h : Disjoint a b) :
    μ (a ⊔ b) = μ a + μ b := μ.toAddMeasure.map_sup_disjoint h

theorem mono (μ : SigmaAddMeasure B) {a b : B} (hab : a ≤ b) : μ a ≤ μ b :=
  μ.toAddMeasure.mono hab

theorem map_sdiff_of_le (μ : SigmaAddMeasure B) {a b : B} (hab : a ≤ b) :
    μ (b \ a) = μ b - μ a := μ.toAddMeasure.map_sdiff_of_le hab

theorem map_compl (μ : SigmaAddMeasure B) (a : B) : μ aᶜ = μ ⊤ - μ a := by
  have h := μ.map_sdiff_of_le (le_top : a ≤ ⊤); rwa [top_sdiff] at h

theorem map_finset_sup_disjoint {ι : Type*} (μ : SigmaAddMeasure B) (s : Finset ι)
    (f : ι → B) (hd : (s : Set ι).PairwiseDisjoint f) : μ (s.sup f) = ∑ i ∈ s, μ (f i) :=
  μ.toAddMeasure.map_finset_sup_disjoint s f hd

theorem hasSum_of_pairwise_disjoint (μ : SigmaAddMeasure B) {f : ℕ → B}
    (hd : Pairwise (Disjoint on f)) {s : B} (hs : IsLUB (Set.range f) s) :
    HasSum (fun n ↦ μ (f n)) (μ s) := μ.hasSum_of_pairwise_disjoint' f hd s hs

theorem summable_of_pairwise_disjoint (μ : SigmaAddMeasure B) {f : ℕ → B}
    (hd : Pairwise (Disjoint on f)) {s : B} (hs : IsLUB (Set.range f) s) :
    Summable (fun n ↦ μ (f n)) := (μ.hasSum_of_pairwise_disjoint hd hs).summable

theorem tsum_of_pairwise_disjoint (μ : SigmaAddMeasure B) {f : ℕ → B}
    (hd : Pairwise (Disjoint on f)) {s : B} (hs : IsLUB (Set.range f) s) :
    ∑' n, μ (f n) = μ s := (μ.hasSum_of_pairwise_disjoint hd hs).tsum_eq

/-- Strict positivity predicate on a `SigmaAddMeasure`: only `⊥` receives measure `0`. -/
@[expose] def IsStrictlyPositive (μ : SigmaAddMeasure B) : Prop := ∀ ⦃a : B⦄, μ a = 0 → a = ⊥

theorem isStrictlyPositive_def (μ : SigmaAddMeasure B) :
    μ.IsStrictlyPositive = (∀ ⦃a : B⦄, μ a = 0 → a = ⊥) := rfl

@[simp] theorem isStrictlyPositive_iff (μ : SigmaAddMeasure B) :
    μ.IsStrictlyPositive ↔ ∀ ⦃a : B⦄, μ a = 0 → a = ⊥ := Iff.rfl

theorem IsStrictlyPositive.map_eq_zero_iff {μ : SigmaAddMeasure B} (hμ : μ.IsStrictlyPositive)
    {a : B} : μ a = 0 ↔ a = ⊥ := ⟨fun h ↦ hμ h, fun h ↦ h ▸ μ.map_bot⟩

theorem IsStrictlyPositive.map_pos_iff {μ : SigmaAddMeasure B} (hμ : μ.IsStrictlyPositive)
    {a : B} : 0 < μ a ↔ a ≠ ⊥ := by
  rw [lt_iff_le_and_ne, ne_comm]; simp only [μ.nonneg a, true_and]
  exact not_congr hμ.map_eq_zero_iff

theorem IsStrictlyPositive.strictMono {μ : SigmaAddMeasure B} (hμ : μ.IsStrictlyPositive) :
    StrictMono μ := fun a b hab ↦ by
  have hpos : 0 < μ (b \ a) := hμ.map_pos_iff.mpr (mt sdiff_eq_bot_iff.mp hab.not_ge)
  linarith [μ.map_sdiff_of_le hab.le]

end BasicAPI

section ContinuityAndSubadditivity

variable {B : Type*} [BooleanAlgebra B]

private lemma disjoint_seq_rec_sup {f : ℕ → B} (hf : Monotone f) :
    let d : ℕ → B := fun n ↦ match n with | 0 => f 0 | k + 1 => f (k + 1) \ f k
    ∀ n : ℕ, (Finset.range (n + 1)).sup d = f n := by
  intro d n; induction n with
  | zero => simp [d]
  | succ k ih => rw [Finset.range_add_one, Finset.sup_insert, sup_comm, ih]
                 exact sup_sdiff_cancel_right (hf (Nat.le_succ k))

private lemma disjoint_seq_pairwise {f : ℕ → B} (hf : Monotone f) :
    let d : ℕ → B := fun n ↦ match n with | 0 => f 0 | k + 1 => f (k + 1) \ f k
    Pairwise (Disjoint on d) := by
  intro d
  refine (pairwise_disjoint_on d).mpr fun {m n} hmn ↦ ?_
  cases n with
  | zero => exact (Nat.not_lt_zero m hmn).elim
  | succ k =>
    have hm_le : d m ≤ f k := by
      cases m with
      | zero => exact hf (Nat.lt_succ_iff.mp hmn)
      | succ j => exact sdiff_le.trans (hf (Nat.lt_succ_iff.mp hmn))
    exact disjoint_sdiff_self_right.mono_left hm_le

private lemma disjoint_seq_isLUB {f : ℕ → B} (hf : Monotone f) {s : B}
    (hs : IsLUB (Set.range f) s) :
    let d : ℕ → B := fun n ↦ match n with | 0 => f 0 | k + 1 => f (k + 1) \ f k
    IsLUB (Set.range d) s := by
  intro d; refine ⟨?_, fun b hb ↦ hs.2 ?_⟩
  · rintro _ ⟨n, rfl⟩
    have hn : d n ≤ f n := by cases n <;> [exact le_rfl; exact sdiff_le]
    exact hn.trans (hs.1 ⟨n, rfl⟩)
  · rintro _ ⟨n, rfl⟩; rw [← disjoint_seq_rec_sup hf n]; exact Finset.sup_le fun k _ ↦ hb ⟨k, rfl⟩

/-- Countable continuity from below for `SigmaAddMeasure`: if `f : ℕ → B` is monotone with least
upper bound `s`, then `μ (f n) → μ s` as `n → ∞`. -/
theorem tendsto_of_monotone (μ : SigmaAddMeasure B) {f : ℕ → B} (hf : Monotone f) {s : B}
    (hs : IsLUB (Set.range f) s) : Tendsto (fun n ↦ μ (f n)) atTop (𝓝 (μ s)) := by
  let d : ℕ → B := fun n ↦ match n with | 0 => f 0 | k + 1 => f (k + 1) \ f k
  have htend := (μ.hasSum_of_pairwise_disjoint (disjoint_seq_pairwise hf)
    (disjoint_seq_isLUB hf hs)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine htend.congr fun n ↦ ?_
  change ∑ k ∈ Finset.range (n + 1), μ (d k) = μ (f n)
  rw [← μ.map_finset_sup_disjoint (Finset.range (n + 1)) d
    (fun _ _ _ _ hij ↦ disjoint_seq_pairwise hf hij), disjoint_seq_rec_sup hf n]

/-- Countable continuity from above for `SigmaAddMeasure`: if `f : ℕ → B` is antitone with
greatest lower bound `s`, then `μ (f n) → μ s` as `n → ∞`. -/
theorem tendsto_of_antitone (μ : SigmaAddMeasure B) {f : ℕ → B} (hf : Antitone f) {s : B}
    (hs : IsGLB (Set.range f) s) : Tendsto (fun n ↦ μ (f n)) atTop (𝓝 (μ s)) := by
  have hlub : IsLUB (Set.range fun n ↦ (f n)ᶜ) sᶜ := by
    change IsLUB (Set.range (Compl.compl ∘ f)) sᶜ; rw [Set.range_comp]
    exact BooleanAlgebra.isLUB_compl_image_iff.mpr (by rwa [compl_compl])
  have hsub := (tendsto_const_nhds (x := μ ⊤)).sub
    (μ.tendsto_of_monotone (fun _ _ h ↦ compl_le_compl (hf h)) hlub)
  rw [μ.map_compl, sub_sub_cancel] at hsub
  exact hsub.congr fun n ↦ by rw [μ.map_compl]; ring

private lemma finset_range_sup_disjointify {f : ℕ → B} :
    ∀ n : ℕ, (Finset.range n).sup (fun k ↦ f k \ (Finset.range k).sup f) = (Finset.range n).sup f
  | 0 => by simp
  | k + 1 => by
    rw [Finset.range_add_one, Finset.sup_insert, Finset.sup_insert, sup_comm, sup_comm (f k),
      finset_range_sup_disjointify k]
    exact sup_sdiff_self_right ((Finset.range k).sup f) (f k)

private lemma disjointify_pairwise {f : ℕ → B} :
    Pairwise (Disjoint on fun n ↦ f n \ (Finset.range n).sup f) :=
  (pairwise_disjoint_on _).mpr fun {_ _} hmn ↦
    disjoint_sdiff_self_right.mono_left (sdiff_le.trans (Finset.le_sup (Finset.mem_range.mpr hmn)))

private lemma disjointify_isLUB {f : ℕ → B} {s : B} (hs : IsLUB (Set.range f) s) :
    IsLUB (Set.range fun n ↦ f n \ (Finset.range n).sup f) s := by
  refine ⟨?_, fun b hb ↦ hs.2 ?_⟩
  · rintro _ ⟨n, rfl⟩; exact sdiff_le.trans (hs.1 ⟨n, rfl⟩)
  · rintro _ ⟨n, rfl⟩
    have hn : f n ≤ (Finset.range (n + 1)).sup f :=
      Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self n))
    rw [← finset_range_sup_disjointify (f := f) (n + 1)] at hn
    exact hn.trans (Finset.sup_le fun k _ ↦ hb ⟨k, rfl⟩)

/-- Countable subadditivity for `SigmaAddMeasure` whenever `∑' n, μ (f n)` is summable. -/
theorem map_le_tsum (μ : SigmaAddMeasure B) {f : ℕ → B} {s : B}
    (hs : IsLUB (Set.range f) s) (hsumm : Summable (fun n ↦ μ (f n))) :
    μ s ≤ ∑' n, μ (f n) := by
  let g : ℕ → B := fun n ↦ f n \ (Finset.range n).sup f
  have hsum_g := μ.summable_of_pairwise_disjoint (disjointify_pairwise (f :=
    f)) (disjointify_isLUB hs)
  rw [← μ.tsum_of_pairwise_disjoint (disjointify_pairwise (f := f)) (disjointify_isLUB hs)]
  exact hsum_g.tsum_le_tsum (fun n ↦ μ.mono sdiff_le) hsumm

end ContinuityAndSubadditivity

end SigmaAddMeasure

/-- Strict positivity predicate for finitely additive measures `BooleanAlgebra.AddMeasure B`. -/
@[expose] def IsStrictlyPositiveAddMeasure {B : Type*} [BooleanAlgebra B]
    (μ : BooleanAlgebra.AddMeasure B) : Prop := ∀ ⦃a : B⦄, μ a = 0 → a = ⊥

@[simp] theorem isStrictlyPositiveAddMeasure_iff {B : Type*} [BooleanAlgebra B]
    (μ : BooleanAlgebra.AddMeasure B) :
    IsStrictlyPositiveAddMeasure μ ↔ ∀ ⦃a : B⦄, μ a = 0 → a = ⊥ := Iff.rfl

/-- **Countable chain condition from a strictly positive finitely additive measure**: any
Boolean algebra admitting a strictly positive `BooleanAlgebra.AddMeasure` satisfies the countable
chain condition. -/
theorem ccc_of_strictlyPositive_addMeasure {B : Type*} [BooleanAlgebra B]
    (μ : BooleanAlgebra.AddMeasure B) (hμ : IsStrictlyPositiveAddMeasure μ) :
    ∀ ⦃𝒜 : Set B⦄, (∀ a ∈ 𝒜, a ≠ ⊥) → 𝒜.Pairwise Disjoint → 𝒜.Countable := by
  intro 𝒜 hne hd
  let S : ℕ → Set B := fun n ↦ {a ∈ 𝒜 | 1 / ((n : ℝ) + 1) ≤ μ a}
  have hcov : 𝒜 ⊆ ⋃ n : ℕ, S n := fun a ha ↦ by
    obtain ⟨n, hn⟩ :=
      exists_nat_one_div_lt (lt_of_le_of_ne (μ.nonneg a) fun h ↦ hne a ha (hμ h.symm))
    exact Set.mem_iUnion.mpr ⟨n, ha, hn.le⟩
  have hfin : ∀ n : ℕ, (S n).Finite := fun n ↦ by
    classical
    obtain ⟨N, hN⟩ := exists_nat_gt (μ ⊤ * ((n : ℝ) + 1))
    by_contra hinf
    obtain ⟨F, hF, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    have hsum_ge : (F.card : ℝ) * (1 / ((n : ℝ) + 1)) ≤ μ (F.sup id) := by
      rw [μ.map_finset_sup_disjoint F id (fun x hx y hy hxy ↦ hd (hF hx).1 (hF hy).1 hxy)]
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum fun x hx ↦ (hF hx).2
    have hcard_le : (F.card : ℝ) ≤ μ ⊤ * ((n : ℝ) + 1) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp
        (by simpa [div_eq_mul_inv] using hsum_ge.trans (μ.mono le_top))
    have hlt : (N + 1 : ℝ) < (N + 1 : ℝ) :=
      calc (N + 1 : ℝ) = (F.card : ℝ) := by exact_mod_cast hFcard.symm
        _ ≤ μ ⊤ * ((n : ℝ) + 1) := hcard_le
        _ < N := hN
        _ < N + 1 := lt_add_one (N : ℝ)
    exact lt_irrefl _ hlt
  exact (Set.countable_iUnion fun n ↦ (hfin n).countable).mono hcov

private lemma exists_maximal_pairwise_disjoint_pred {B : Type*} [BooleanAlgebra B] (Q : B → Prop) :
    ∃ 𝒟 : Set B, ((∀ d ∈ 𝒟, Q d) ∧ 𝒟.Pairwise Disjoint) ∧
      ∀ ⦃ℰ : Set B⦄, ((∀ d ∈ ℰ, Q d) ∧ ℰ.Pairwise Disjoint) → 𝒟 ⊆ ℰ → ℰ ⊆ 𝒟 := by
  refine zorn_subset {𝒟 : Set B | (∀ d ∈ 𝒟, Q d) ∧ 𝒟.Pairwise Disjoint} fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun d ⟨D, hDc, hdD⟩ ↦ (hc hDc).1 d hdD, ?_⟩, fun _ ↦ Set.subset_sUnion_of_mem⟩
  rintro d₁ ⟨D₁, hD₁c, hd₁⟩ d₂ ⟨D₂, hD₂c, hd₂⟩ hne
  exact (hch.total hD₁c hD₂c).elim (fun h12 ↦ (hc hD₂c).2 (h12 hd₁) hd₂ hne)
    fun h21 ↦ (hc hD₁c).2 hd₁ (h21 hd₂) hne

/-- Every $\sigma$-complete Boolean algebra satisfying the countable chain condition admits least
upper bounds and greatest lower bounds for arbitrary subsets. -/
theorem isComplete_of_isSigmaComplete_of_ccc {B : Type*} [BooleanAlgebra B]
    [BooleanAlgebra.IsSigmaComplete B]
    (hccc : ∀ ⦃𝒜 : Set B⦄, (∀ a ∈ 𝒜, a ≠ ⊥) → 𝒜.Pairwise Disjoint → 𝒜.Countable) :
    (∀ S : Set B, ∃ u : B, IsLUB S u) ∧ (∀ S : Set B, ∃ l : B, IsGLB S l) := by
  have hlub : ∀ S : Set B, ∃ u : B, IsLUB S u := fun S ↦ by
    obtain ⟨𝒟, h𝒟_mem, h𝒟_max⟩ :=
      exists_maximal_pairwise_disjoint_pred (B := B) fun d ↦ d ≠ ⊥ ∧ ∃ s ∈ S, d ≤ s
    have : Countable 𝒟 := (hccc (fun d hd ↦ (h𝒟_mem.1 d hd).1) h𝒟_mem.2).to_subtype
    let u : B := BooleanAlgebra.cSup (fun x : 𝒟 ↦ x.1)
    refine ⟨u, fun s hs ↦ ?_, fun b hb ↦ BooleanAlgebra.cSup_le fun x ↦
      (h𝒟_mem.1 x.1 x.2).2.elim fun _ ⟨hsS, hxs⟩ ↦ hxs.trans (hb hsS)⟩
    by_contra hnotle
    have hdiff_ne : s \ u ≠ ⊥ := sdiff_eq_bot_iff.not.mpr hnotle
    have hdisj : ∀ d ∈ 𝒟, Disjoint (s \ u) d := fun d hd ↦
      disjoint_sdiff_self_left.mono_right (BooleanAlgebra.le_cSup (fun x : 𝒟 ↦ x.1) ⟨d, hd⟩)
    have hins : (∀ x ∈ insert (s \ u) 𝒟, x ≠ ⊥ ∧ ∃ t ∈ S, x ≤ t) ∧
        (insert (s \ u) 𝒟).Pairwise Disjoint :=
      ⟨fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ ⟨hdiff_ne, s, hs, sdiff_le⟩)
        (h𝒟_mem.1 x), h𝒟_mem.2.insert fun d hd _ ↦ ⟨hdisj d hd, (hdisj d hd).symm⟩⟩
    exact hdiff_ne
      ((hdisj _ (h𝒟_max hins (Set.subset_insert _ _) (Set.mem_insert _ _))).eq_bot_of_self)
  refine ⟨hlub, fun S ↦ ?_⟩
  obtain ⟨b, hb⟩ := hlub (Compl.compl '' S)
  exact ⟨bᶜ, BooleanAlgebra.isLUB_compl_image_iff.mp hb⟩

/-- Explicit `CompleteBooleanAlgebra` structure on a ccc $\sigma$-complete Boolean algebra,
extending the given `BooleanAlgebra B` definitionally. -/
@[instance_reducible]
noncomputable def completeBooleanAlgebraOfIsSigmaCompleteOfCCC {B : Type*} [BooleanAlgebra B]
    [BooleanAlgebra.IsSigmaComplete B]
    (hccc : ∀ ⦃𝒜 : Set B⦄, (∀ a ∈ 𝒜, a ≠ ⊥) → 𝒜.Pairwise Disjoint → 𝒜.Countable) :
    CompleteBooleanAlgebra B where
  __ := ‹BooleanAlgebra B›
  sSup S := Classical.choose ((isComplete_of_isSigmaComplete_of_ccc hccc).1 S)
  isLUB_sSup S := Classical.choose_spec ((isComplete_of_isSigmaComplete_of_ccc hccc).1 S)
  sInf S := Classical.choose ((isComplete_of_isSigmaComplete_of_ccc hccc).2 S)
  isGLB_sInf S := Classical.choose_spec ((isComplete_of_isSigmaComplete_of_ccc hccc).2 S)

/-- Every $\sigma$-complete Boolean algebra carrying a strictly positive $\sigma$-additive finite
measure satisfies the countable chain condition and carries a `CompleteBooleanAlgebra` extending
its given `BooleanAlgebra` structure. -/
theorem strictlyPositiveMeasure_implies_cccComplete {B : Type*} [BooleanAlgebra B]
    [BooleanAlgebra.IsSigmaComplete B] (μ : SigmaAddMeasure B) (hμ : μ.IsStrictlyPositive) :
    (∀ ⦃𝒜 : Set B⦄, (∀ a ∈ 𝒜, a ≠ ⊥) → 𝒜.Pairwise Disjoint → 𝒜.Countable) ∧
      ∃ C : CompleteBooleanAlgebra B, C.toBooleanAlgebra = ‹BooleanAlgebra B› :=
  have hccc := ccc_of_strictlyPositive_addMeasure μ.toAddMeasure hμ
  ⟨hccc, completeBooleanAlgebraOfIsSigmaCompleteOfCCC hccc, rfl⟩

end SigmaAddMeasureAndCCC

/-! ### 2. Peirce Atomic–Atomless Splitting -/

section PeirceSplitting

/-- The atomic part of a complete Boolean algebra `B`, defined as the supremum of all atoms of
`B`. -/
@[expose] def atomicPart (B : Type*) [CompleteBooleanAlgebra B] : B := sSup {a : B | IsAtom a}

theorem atomicPart_def (B : Type*) [CompleteBooleanAlgebra B] :
    atomicPart B = sSup {a : B | IsAtom a} := rfl

theorem isAtom_le_atomicPart {B : Type*} [CompleteBooleanAlgebra B] {a : B} (ha : IsAtom a) :
    a ≤ atomicPart B := le_sSup ha

private lemma exists_atom_le_of_le_atomicPart {B : Type*} [CompleteBooleanAlgebra B] {x : B}
    (hx0 : x ≠ ⊥) (hx : x ≤ atomicPart B) : ∃ a : B, IsAtom a ∧ a ≤ x := by
  have heq : x = ⨆ a ∈ {a : B | IsAtom a}, x ⊓ a := by
    calc x = x ⊓ sSup {a : B | IsAtom a} := (inf_eq_left.mpr hx).symm
      _ = ⨆ a ∈ {a : B | IsAtom a}, x ⊓ a := by rw [inf_sSup_eq, iSup_subtype']
  by_contra hno
  have hbot : ∀ a, IsAtom a → x ⊓ a = ⊥ := fun a ha ↦ by
    by_contra hne
    rcases ha.le_iff.mp inf_le_right with h | h
    · exact hne h
    · exact hno ⟨a, ha, h ▸ inf_le_left⟩
  exact hx0 (by rw [heq]; simp only [iSup_eq_bot]; exact hbot)

private lemma sSup_atomsBelow_eq {B : Type*} [CompleteBooleanAlgebra B]
    (x : Set.Iic (atomicPart B)) :
    sSup (Subtype.val '' {a : {a : B // IsAtom a} | a.1 ≤ x.1}) = x.1 := by
  refine le_antisymm (sSup_le fun _ ⟨a, ha, h⟩ ↦ h ▸ ha) ?_
  let s := sSup (Subtype.val '' {a : {a : B // IsAtom a} | a.1 ≤ x.1})
  change x.1 ≤ s; by_contra hnot
  obtain ⟨a, ha, hale⟩ :=
    exists_atom_le_of_le_atomicPart (sdiff_eq_bot_iff.not.mpr hnot) (sdiff_le.trans x.2)
  have has : a ≤ s := le_sSup ⟨⟨a, ha⟩, hale.trans sdiff_le, rfl⟩
  exact ha.ne_bot (le_bot_iff.mp ((le_inf has hale).trans inf_sdiff_self_right.le))

/-- Canonical order isomorphism identifying `Set.Iic (atomicPart B)` with the powerset of atoms
`Set {a : B // IsAtom a}`. -/
noncomputable def iicAtomicPartOrderIsoSetAtoms (B : Type*) [CompleteBooleanAlgebra B] :
    Set.Iic (atomicPart B) ≃o Set {a : B // IsAtom a} where
  toFun x := {a : {a : B // IsAtom a} | a.1 ≤ x.1}
  invFun S := ⟨sSup (Subtype.val '' S), sSup_le fun _ ⟨a, _, ha⟩ ↦ ha ▸ isAtom_le_atomicPart a.2⟩
  left_inv x := Subtype.ext (sSup_atomsBelow_eq x)
  right_inv S := by
    ext a; simp only [Set.mem_ofPred_eq]
    refine ⟨fun hle ↦ ?_, fun haS ↦ le_sSup ⟨a, haS, rfl⟩⟩
    have heq : a.1 = ⨆ b ∈ S, a.1 ⊓ b.1 := by
      calc a.1 = a.1 ⊓ sSup (Subtype.val '' S) := (inf_eq_left.mpr hle).symm
        _ = ⨆ b ∈ S, a.1 ⊓ b.1 := by rw [inf_sSup_eq, iSup_image]
    by_contra hnot
    have hbot : ∀ b ∈ S, a.1 ⊓ b.1 = ⊥ := fun b hb ↦ by
      have hne : a ≠ b := fun h ↦ hnot (h ▸ hb)
      exact (BooleanAlgebra.disjoint_coe_atom_iff_ne.mpr hne).eq_bot
    exact a.2.ne_bot (by rw [heq]; simp only [iSup_eq_bot]; exact hbot)
  map_rel_iff' {x y} := ⟨fun h ↦ by
    change x.1 ≤ y.1; rw [← sSup_atomsBelow_eq x, ← sSup_atomsBelow_eq y]
    exact sSup_le_sSup (Set.image_mono h), fun h _ ha ↦ ha.trans h⟩

theorem isAtomic_Iic_atomicPart (B : Type*) [CompleteBooleanAlgebra B] :
    IsAtomic (Set.Iic (atomicPart B)) := ⟨fun x ↦ by
  by_cases hx0 : x.1 = ⊥
  · exact Or.inl (Subtype.ext hx0)
  · obtain ⟨a, ha, hax⟩ := exists_atom_le_of_le_atomicPart hx0 x.2
    exact Or.inr ⟨⟨a, hax.trans x.2⟩,
      ⟨fun h ↦ ha.ne_bot (congrArg Subtype.val h), fun _ hy ↦ Subtype.ext (ha.2 _ hy)⟩, hax⟩⟩

theorem isAtomless_Iic_compl_atomicPart (B : Type*) [CompleteBooleanAlgebra B] :
    BooleanAlgebra.IsAtomless (Set.Iic (atomicPart B)ᶜ) := by
  rw [BooleanAlgebra.isAtomless_iff_isEmpty_atom]
  refine ⟨fun u ↦ ?_⟩
  have hu_atom : IsAtom (u.1 : B) := ⟨fun h ↦ u.2.ne_bot (Subtype.ext h), fun b hb ↦
    congrArg Subtype.val (u.2.2 ⟨b, (le_of_lt hb).trans u.1.2⟩ hb)⟩
  exact hu_atom.ne_bot (le_bot_iff.mp
    ((le_inf (isAtom_le_atomicPart hu_atom) u.1.2).trans inf_compl_eq_bot.le))

/-- Peirce order isomorphism `B ≃o Set {a : B // IsAtom a} × Set.Iic (atomicPart B)ᶜ`. -/
noncomputable def peirceOrderIso (B : Type*) [CompleteBooleanAlgebra B] :
    B ≃o Set {a : B // IsAtom a} × Set.Iic (atomicPart B)ᶜ :=
  (BooleanAlgebra.splitIicOrderIso (atomicPart B)).trans
    ((iicAtomicPartOrderIsoSetAtoms B).prodCongr (OrderIso.refl _))

/-- **Peirce atomic–atomless splitting theorem**: every complete Boolean algebra splits as an
order product of the powerset of its atoms and a complete atomless Boolean algebra. -/
theorem peirce_atomic_atomless_splitting (B : Type*) [CompleteBooleanAlgebra B] :
    Nonempty (B ≃o Set {a : B // IsAtom a} × Set.Iic (atomicPart B)ᶜ) ∧
      IsAtomic (Set.Iic (atomicPart B)) ∧
      BooleanAlgebra.IsAtomless (Set.Iic (atomicPart B)ᶜ) :=
  ⟨⟨peirceOrderIso B⟩, isAtomic_Iic_atomicPart B, isAtomless_Iic_compl_atomicPart B⟩

end PeirceSplitting

/-! ### 3. Stone Clopen Infinite Joins and Extremal Disconnectedness -/

section StoneInfiniteJoins

/-- **Stone clopen infinite joins and extremal disconnectedness**: in any complete Boolean algebra
`B`, Stone clopen representation sends arbitrary joins and meets to closures of unions and
interiors of intersections; the discrepancy between `basicSet (sSup S)` and
`⋃ a ∈ S, basicSet a` is closed with empty interior (nowhere dense, hence meagre); and
`StoneSpectrum B` is extremally disconnected. -/
theorem completeBoolean_infiniteJoin_stoneClopen {B : Type*} [CompleteBooleanAlgebra B] :
    (∀ S : Set B,
      StoneSpectrum.basicSet (sSup S) = closure (⋃ a ∈ S, StoneSpectrum.basicSet a)) ∧
    (∀ S : Set B,
      StoneSpectrum.basicSet (sInf S) = interior (⋂ a ∈ S, StoneSpectrum.basicSet a)) ∧
    (∀ S : Set B,
      IsClosed (StoneSpectrum.basicSet (sSup S) \ ⋃ a ∈ S, StoneSpectrum.basicSet a) ∧
      interior (StoneSpectrum.basicSet (sSup S) \ ⋃ a ∈ S, StoneSpectrum.basicSet a) = ∅ ∧
      IsNowhereDense (StoneSpectrum.basicSet (sSup S) \ ⋃ a ∈ S, StoneSpectrum.basicSet a) ∧
      IsMeagre (StoneSpectrum.basicSet (sSup S) \ ⋃ a ∈ S, StoneSpectrum.basicSet a)) ∧
    (∀ U : Set (StoneSpectrum B), IsOpen U → IsOpen (closure U)) := by
  have hsSup : ∀ S : Set B,
      StoneSpectrum.basicSet (sSup S) = closure (⋃ a ∈ S, StoneSpectrum.basicSet a) := fun S ↦ by
    refine Set.Subset.antisymm (fun p hp ↦ mem_closure_iff.mpr fun V hVo hpV ↦ ?_)
      ((StoneSpectrum.isClosed_basicSet (sSup S)).closure_subset_iff.mpr
        (Set.iUnion₂_subset fun a ha ↦ StoneSpectrum.basicSet_subset_iff.mpr (le_sSup ha)))
    obtain ⟨_, ⟨b, rfl⟩, hpb, hbV⟩ :=
      StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hpV hVo
    by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hba : ∀ a ∈ S, b ⊓ a = ⊥ := fun a ha ↦ StoneSpectrum.basicSet_injective <| by
      rw [StoneSpectrum.basicSet_inf, StoneSpectrum.basicSet_bot]
      exact Set.eq_empty_iff_forall_notMem.mpr fun q ⟨hqb, hqa⟩ ↦
        (Set.eq_empty_iff_forall_notMem.mp hdisj) q ⟨hbV hqb, Set.mem_biUnion ha hqa⟩
    have hbc : bᶜ ∈ p := StoneSpectrum.mem_of_le
      (sSup_le fun a ha ↦ le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (hba a ha)))
      (StoneSpectrum.mem_basicSet.mp hp)
    exact (StoneSpectrum.compl_mem_iff.mp hbc) (StoneSpectrum.mem_basicSet.mp hpb)
  have hsInf : ∀ S : Set B,
      StoneSpectrum.basicSet (sInf S) = interior (⋂ a ∈ S, StoneSpectrum.basicSet a) := fun S ↦ by
    have heq : sInf S = (sSup (Compl.compl '' S))ᶜ := (isGLB_sInf S).unique
      (BooleanAlgebra.isLUB_compl_image_iff.mp (isLUB_sSup (Compl.compl '' S)))
    rw [heq, StoneSpectrum.basicSet_compl, hsSup, ← interior_compl]
    congr 1; ext p; simp [StoneSpectrum.basicSet_compl]
  have hnowhere : ∀ S : Set B,
      IsClosed (StoneSpectrum.basicSet (sSup S) \ ⋃ a ∈ S, StoneSpectrum.basicSet a) ∧
      interior (StoneSpectrum.basicSet (sSup S) \ ⋃ a ∈ S, StoneSpectrum.basicSet a) = ∅ ∧
      IsNowhereDense (StoneSpectrum.basicSet (sSup S) \ ⋃ a ∈ S, StoneSpectrum.basicSet a) ∧
      IsMeagre (StoneSpectrum.basicSet (sSup S) \ ⋃ a ∈ S, StoneSpectrum.basicSet a) := fun S ↦ by
    let U : Set (StoneSpectrum B) := ⋃ a ∈ S, StoneSpectrum.basicSet a
    let D : Set (StoneSpectrum B) := StoneSpectrum.basicSet (sSup S) \ U
    have hDc : IsClosed D :=
      (StoneSpectrum.isClosed_basicSet (sSup S)).sdiff (isOpen_biUnion fun _ _ ↦
        StoneSpectrum.isOpen_basicSet _)
    have hint : interior D = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      obtain ⟨_, hq_int, hqU⟩ :=
        mem_closure_iff.mp (hsSup S ▸ (interior_subset hp).1) (interior D) isOpen_interior hp
      exact (interior_subset hq_int).2 hqU
    have hnd : IsNowhereDense D := by rw [IsNowhereDense, hDc.closure_eq, hint]
    exact ⟨hDc, hint, hnd, hnd.isMeagre⟩
  refine ⟨hsSup, hsInf, hnowhere, fun U hUo ↦ ?_⟩
  let S : Set B := {a : B | StoneSpectrum.basicSet a ⊆ U}
  have hUeq : U = ⋃ a ∈ S, StoneSpectrum.basicSet a :=
    Set.Subset.antisymm (fun p hp ↦
      let ⟨_, ⟨a, rfl⟩, hpa, haU⟩ :=
        StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hp hUo
      Set.mem_biUnion haU hpa) (Set.iUnion₂_subset fun _ ha ↦ ha)
  rw [hUeq, ← hsSup S]
  exact StoneSpectrum.isOpen_basicSet (sSup S)

end StoneInfiniteJoins

/-! ### 4. Weak $(\omega, \omega)$-Distributivity and Separation from `RO(2^ℕ)` -/

section WeakDistributivity

/-- A complete Boolean algebra `B` is **weakly $(\omega, \omega)$-distributive** if for every
double sequence `a : ℕ → ℕ → B`, `⨅ n, ⨆ k, a n k ≤ ⨆ f : ℕ → ℕ, ⨅ n, ⨆ k ≤ f n, a n k`. -/
@[expose] def IsWeaklyOmegaDistributive (B : Type*) [CompleteBooleanAlgebra B] : Prop :=
  ∀ a : ℕ → ℕ → B, (⨅ n : ℕ, ⨆ k : ℕ, a n k) ≤ ⨆ f : ℕ → ℕ, ⨅ n : ℕ, ⨆ k ≤ f n, a n k

theorem isWeaklyOmegaDistributive_def (B : Type*) [CompleteBooleanAlgebra B] :
    IsWeaklyOmegaDistributive B =
      (∀ a : ℕ → ℕ → B,
        (⨅ n : ℕ, ⨆ k : ℕ, a n k) ≤ ⨆ f : ℕ → ℕ, ⨅ n : ℕ, ⨆ k ≤ f n, a n k) := rfl

/-- Equivalence between general weak $(\omega, \omega)$-distributivity and the monotone-row
partition form. -/
theorem isWeaklyOmegaDistributive_iff_monotone_top (B : Type*) [CompleteBooleanAlgebra B] :
    IsWeaklyOmegaDistributive B ↔
      ∀ a : ℕ → ℕ → B, (∀ n, Monotone (a n)) → (∀ n, (⨆ k : ℕ, a n k) = ⊤) →
        (⨆ f : ℕ → ℕ, ⨅ n : ℕ, a n (f n)) = ⊤ := by
  refine ⟨fun hw a hmono htop ↦ ?_, fun hmon a ↦ ?_⟩
  · have hle := hw a
    rw [show (⨅ n : ℕ, ⨆ k : ℕ, a n k) = ⊤ by simp [htop]] at hle
    exact top_le_iff.mp (hle.trans (iSup_mono fun f ↦ iInf_mono fun n ↦
      iSup₂_le fun _ hk ↦ hmono n hk))
  · let c : B := ⨅ n : ℕ, ⨆ k : ℕ, a n k
    let b : ℕ → ℕ → B := fun n k ↦ cᶜ ⊔ ⨆ j ≤ k, a n j
    have hb_mono : ∀ n, Monotone (b n) := fun n k₁ k₂ hk ↦
      sup_le_sup_left (iSup_le fun j ↦ iSup_le fun (hj : j ≤ k₁) ↦
        (le_iSup (fun _ : j ≤ k₂ ↦ a n j) (hj.trans hk)).trans
          (le_iSup (fun i ↦ ⨆ _ : i ≤ k₂, a n i) j)) cᶜ
    have hb_top : ∀ n, (⨆ k : ℕ, b n k) = ⊤ := fun n ↦ top_le_iff.mp <| by
      have hsup : ⨆ k : ℕ, a n k ≤ ⨆ k : ℕ, b n k := iSup_le fun k ↦
        (le_sup_right.trans' ((le_iSup (fun _ : k ≤ k ↦ a n k) le_rfl).trans
          (le_iSup (fun i ↦ ⨆ _ : i ≤ k, a n i) k))).trans (le_iSup (b n) k)
      exact sup_compl_eq_top.symm.trans_le
        (sup_le ((iInf_le _ n).trans hsup) (le_sup_left.trans (le_iSup (b n) 0)))
    calc
      c = c ⊓ ⊤ := (inf_top_eq c).symm
      _ = c ⊓ ⨆ f : ℕ → ℕ, ⨅ n : ℕ, b n (f n) := by rw [hmon b hb_mono hb_top]
      _ = ⨆ f : ℕ → ℕ, c ⊓ ⨅ n : ℕ, b n (f n) := inf_iSup_eq _ _
      _ ≤ ⨆ f : ℕ → ℕ, ⨅ n : ℕ, ⨆ k ≤ f n, a n k := iSup_mono fun f ↦ le_iInf fun n ↦ by
        calc c ⊓ ⨅ m : ℕ, b m (f m) ≤ c ⊓ b n (f n) := inf_le_inf_left c (iInf_le _ n)
          _ = (c ⊓ cᶜ) ⊔ (c ⊓ ⨆ k ≤ f n, a n k) := inf_sup_left _ _ _
          _ ≤ ⨆ k ≤ f n, a n k := by rw [inf_compl_eq_bot, bot_sup_eq]; exact inf_le_right

/-- Every complete Boolean algebra carrying a strictly positive $\sigma$-additive finite measure is
weakly $(\omega, \omega)$-distributive. -/
theorem isWeaklyOmegaDistributive_of_strictlyPositive_sigmaAddMeasure
    {B : Type*} [CompleteBooleanAlgebra B] (μ : SigmaAddMeasure B) (hμ : μ.IsStrictlyPositive) :
    IsWeaklyOmegaDistributive B := by
  rw [isWeaklyOmegaDistributive_iff_monotone_top]
  intro a hmono htop
  let u : B := ⨆ f : ℕ → ℕ, ⨅ n : ℕ, a n (f n)
  by_contra hne
  have hε : 0 < μ uᶜ := hμ.map_pos_iff.mpr (mt compl_eq_bot.mp hne)
  have hstep : ∀ n : ℕ, ∃ k : ℕ, μ (a n k)ᶜ < (μ uᶜ / 4) * (1 / 2 : ℝ) ^ n := fun n ↦ by
    have hlub : IsLUB (Set.range (a n)) ⊤ := by simpa [htop n] using isLUB_iSup (f := a n)
    have ht_compl : Tendsto (fun k ↦ μ (a n k)ᶜ) atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := μ ⊤)).sub (μ.tendsto_of_monotone (hmono n) hlub)
      rw [sub_self] at hsub
      exact hsub.congr fun k ↦ (μ.map_compl (a n k)).symm
    exact (ht_compl.eventually (gt_mem_nhds (by positivity))).exists
  choose f hf using hstep
  let g : ℕ → B := fun n ↦ (a n (f n))ᶜ
  have hlub_g : IsLUB (Set.range g) (⨅ n : ℕ, a n (f n))ᶜ := by
    rw [compl_iInf]; exact isLUB_iSup
  have hgeom : HasSum (fun n : ℕ ↦ (μ uᶜ / 4) * (1 / 2 : ℝ) ^ n) (μ uᶜ / 2) := by
    convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_left (μ uᶜ / 4) using 1
    ring
  have hsumm_g : Summable (fun n ↦ μ (g n)) :=
    Summable.of_nonneg_of_le (fun n ↦ μ.nonneg (g n)) (fun n ↦ (hf n).le) hgeom.summable
  have htsum_le : ∑' n, μ (g n) ≤ μ uᶜ / 2 :=
    hgeom.tsum_eq ▸ hsumm_g.tsum_le_tsum (fun n ↦ (hf n).le) hgeom.summable
  have hle_v : μ uᶜ ≤ μ (⨅ n : ℕ, a n (f n))ᶜ :=
    μ.mono (compl_le_compl (le_iSup (fun h : ℕ → ℕ ↦ ⨅ n : ℕ, a n (h n)) f))
  linarith [μ.map_le_tsum hlub_g hsumm_g]

open Order.PriestleySikorski in
/-- `RegularOpenSet (ℕ → Bool)` satisfies the countable chain condition. -/
theorem cantorRegularOpen_ccc :
    ∀ ⦃𝒜 : Set (RegularOpenSet (ℕ → Bool))⦄,
      (∀ a ∈ 𝒜, a ≠ ⊥) → 𝒜.Pairwise Disjoint → 𝒜.Countable := by
  intro 𝒜 hne hd
  obtain ⟨b, hb_cnt, -, hb⟩ := TopologicalSpace.exists_countable_basis (ℕ → Bool)
  have hpick : ∀ a : 𝒜, ∃ U ∈ b, U.Nonempty ∧ U ⊆ (a.1 : Set (ℕ → Bool)) := fun a ↦ by
    have ha_ne : (a.1 : Set (ℕ → Bool)).Nonempty := by
      by_contra hno; rw [Set.not_nonempty_iff_eq_empty] at hno
      exact hne a.1 a.2 (SetLike.coe_injective (hno.trans regularOpenSet_coe_bot.symm))
    obtain ⟨ω, hω⟩ := ha_ne
    obtain ⟨U, hUb, hωU, hUa⟩ := hb.exists_subset_of_mem_open hω a.1.isOpen
    exact ⟨U, hUb, ⟨ω, hωU⟩, hUa⟩
  choose U hUb hUne hUa using hpick
  have hinj : Function.Injective (fun a : 𝒜 ↦ (⟨U a, hUb a⟩ : b)) := fun a₁ a₂ heq ↦ by
    by_contra hne_a
    have hinter : (a₁.1 : Set (ℕ → Bool)) ∩ (a₂.1 : Set (ℕ → Bool)) = ∅ := by
      rw [← regularOpenSet_coe_inf,
        (hd a₁.2 a₂.2 (Subtype.coe_ne_coe.mpr hne_a)).eq_bot, regularOpenSet_coe_bot]
    obtain ⟨ω, hω⟩ := hUne a₁
    have hω₂ : ω ∈ U a₂ := (Subtype.mk.inj heq) ▸ hω
    exact Set.notMem_empty ω (hinter ▸ ⟨hUa a₁ hω, hUa a₂ hω₂⟩)
  have : Countable b := hb_cnt.to_subtype
  have : Countable 𝒜 := hinj.countable; exact Set.to_countable 𝒜

private def cantorWitnessClopen (n k : ℕ) : TopologicalSpace.Clopens (ℕ → Bool) :=
  ⟨⋃ j ∈ Finset.range (k + 1), (fun ω : ℕ → Bool ↦ ω (Nat.pair n j)) ⁻¹' {true},
    ⟨isClosed_biUnion_finset fun j _ ↦
        (isClosed_discrete ({true} : Set Bool)).preimage (continuous_apply (Nat.pair n j)),
      isOpen_biUnion fun j _ ↦
        (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply (Nat.pair n j))⟩⟩

open Order.PriestleySikorski in
/-- `RegularOpenSet (ℕ → Bool)` fails weak $(\omega, \omega)$-distributivity. -/
theorem not_isWeaklyOmegaDistributive_cantorRegularOpen :
    ¬ IsWeaklyOmegaDistributive (RegularOpenSet (ℕ → Bool)) := by
  rw [isWeaklyOmegaDistributive_iff_monotone_top]; push Not
  let a : ℕ → ℕ → RegularOpenSet (ℕ → Bool) :=
    fun n k ↦ regularOpenSetOfClopen (cantorWitnessClopen n k)
  refine ⟨a, ?_, ?_, ?_⟩
  · intro n k₁ k₂ hk
    change ((a n k₁ : RegularOpenSet (ℕ → Bool)) : Set (ℕ → Bool)) ⊆ (a n k₂ : Set (ℕ → Bool))
    intro ω hω
    simp only [a, coe_regularOpenSetOfClopen, cantorWitnessClopen,
      TopologicalSpace.Clopens.coe_mk, Set.mem_iUnion, Finset.mem_range, Set.mem_preimage,
      Set.mem_singleton_iff, exists_prop] at hω ⊢
    obtain ⟨j, hj, hjω⟩ := hω
    exact ⟨j, lt_of_lt_of_le hj (Nat.add_le_add_right hk 1), hjω⟩
  · intro n; refine top_le_iff.mp ?_
    change (Set.univ : Set (ℕ → Bool)) ⊆ ((⨆ k : ℕ, a n k : RegularOpenSet (ℕ → Bool)) : Set (ℕ →
      Bool))
    rw [← sSup_range, regularOpenSet_coe_sSup]
    have hcl : closure (⋃ U ∈ Set.range (a n), (U : Set (ℕ → Bool))) = Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun ω ↦ mem_closure_iff.mpr fun W hWo hωW ↦ ?_
      obtain ⟨s, u, hu, hsu⟩ := (isOpen_pi_iff.mp hWo) ω hωW
      let k : ℕ := s.sup (fun i ↦ (Nat.unpair i).2) + 1
      let ω' : ℕ → Bool := fun i ↦ if i = Nat.pair n k then true else ω i
      refine ⟨ω', hsu (Set.mem_pi.mpr fun i hi ↦ ?_), Set.mem_biUnion ⟨k, rfl⟩ ?_⟩
      · have hne : i ≠ Nat.pair n k := fun heq ↦ by
          have h1 := Finset.le_sup (f := fun x ↦ (Nat.unpair x).2) hi
          rw [heq, Nat.unpair_pair] at h1; omega
        simpa [ω', hne] using (hu i hi).2
      · simp only [a, coe_regularOpenSetOfClopen, cantorWitnessClopen,
          TopologicalSpace.Clopens.coe_mk, Set.mem_iUnion, Finset.mem_range, Set.mem_preimage,
          Set.mem_singleton_iff, exists_prop]
        exact ⟨k, Nat.lt_succ_self k, by simp [ω']⟩
    rw [hcl, interior_univ]
  · intro htop
    have hbot : ∀ f : ℕ → ℕ, (⨅ n : ℕ, a n (f n)) = ⊥ := fun f ↦ SetLike.coe_injective <| by
      rw [regularOpenSet_coe_bot, ← sInf_range, regularOpenSet_coe_sInf]
      refine Set.eq_empty_iff_forall_notMem.mpr fun ω₀ hω₀ ↦ ?_
      obtain ⟨s, u, hu, hsu⟩ := (isOpen_pi_iff.mp isOpen_interior) ω₀ hω₀
      let n : ℕ := s.sup (fun i ↦ (Nat.unpair i).1) + 1
      let ω₁ : ℕ → Bool := fun i ↦ if i ∈ s then ω₀ i else false
      have hω₁_mem : ω₁ ∈ (↑s : Set ℕ).pi u := Set.mem_pi.mpr fun i hi ↦ by
        by_cases his : i ∈ s
        · simpa [ω₁, his] using (hu i hi).2
        · exact absurd (Finset.mem_coe.mp hi) his
      have hω₁_n := Set.mem_iInter₂.mp (interior_subset (hsu hω₁_mem)) (a n (f n)) ⟨n, rfl⟩
      simp only [a, coe_regularOpenSetOfClopen, cantorWitnessClopen,
        TopologicalSpace.Clopens.coe_mk, Set.mem_iUnion, Finset.mem_range, Set.mem_preimage,
        Set.mem_singleton_iff, exists_prop] at hω₁_n
      obtain ⟨j, -, hj⟩ := hω₁_n
      have hnot : Nat.pair n j ∉ s := fun hmem ↦ by
        have h1 := Finset.le_sup (f := fun x ↦ (Nat.unpair x).1) hmem
        rw [Nat.unpair_pair] at h1; omega
      change (if Nat.pair n j ∈ s then ω₀ (Nat.pair n j) else false) = true at hj
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hj
      exact Bool.false_ne_true hj
    have hsup_bot : (⨆ f : ℕ → ℕ, ⨅ n : ℕ, a n (f n)) = ⊥ := by simp only [hbot, iSup_const]
    rw [htop] at hsup_bot
    exact (bot_ne_top : (⊥ : RegularOpenSet (ℕ → Bool)) ≠ ⊤) hsup_bot.symm

open Order.PriestleySikorski in
/-- `RegularOpenSet (ℕ → Bool)` admits no strictly positive `SigmaAddMeasure`. -/
theorem isEmpty_strictlyPositive_sigmaAddMeasure_cantorRegularOpen :
    IsEmpty {μ : SigmaAddMeasure (RegularOpenSet (ℕ → Bool)) // μ.IsStrictlyPositive} :=
  ⟨fun ⟨μ, hμ⟩ ↦ not_isWeaklyOmegaDistributive_cantorRegularOpen
    (isWeaklyOmegaDistributive_of_strictlyPositive_sigmaAddMeasure μ hμ)⟩

end WeakDistributivity

/-! ### 5. Tarski's `#B ^ ℵ₀ = #B` and Complete Subalgebra Generation -/

section TarskiCardinality

/-- Every infinite complete Boolean algebra has cardinality at least `2 ^ ℵ₀`. -/
theorem two_pow_aleph0_le_card_of_infinite (B : Type u) [CompleteBooleanAlgebra B] [Infinite B] :
    (2 : Cardinal.{u}) ^ (Cardinal.aleph0 : Cardinal.{u}) ≤ Cardinal.mk B := by
  obtain ⟨d, hd_ne, hd_disj⟩ := BooleanAlgebra.exists_infinite_antichain_of_infinite B
  let φ : Set (ULift.{u} ℕ) → B := fun S ↦ ⨆ n ∈ S, d n.down
  have hinj : Function.Injective φ := by
    intro S₁ S₂ heq
    ext n
    have hiff : ∀ (A C : Set (ULift.{u} ℕ)), φ A = φ C → n ∈ A → n ∈ C := by
      intro A C hAC hnA
      by_contra hnC
      have hdn_le : d n.down ≤ φ A := le_iSup₂_of_le n hnA le_rfl
      have hφC_le : φ C ≤ (d n.down)ᶜ := by
        refine iSup₂_le fun m hmC ↦ ?_
        have hne : m.down ≠ n.down := fun h ↦ hnC (by
          cases m; cases n; dsimp at h; subst h; exact hmC)
        exact le_compl_iff_disjoint_left.mpr (hd_disj hne.symm)
      have hbot : d n.down = ⊥ :=
        le_bot_iff.mp ((le_inf (hdn_le.trans (hAC ▸ hφC_le)) le_rfl).trans compl_inf_eq_bot.le)
      exact hd_ne n.down hbot
    exact ⟨hiff S₁ S₂ heq, hiff S₂ S₁ heq.symm⟩
  have hle : Cardinal.mk (Set (ULift.{u} ℕ)) ≤ Cardinal.mk B := Cardinal.mk_le_of_injective hinj
  simpa only [Cardinal.mk_set, Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0] using hle

private def IsCardHomogeneous {C : Type*} [CompleteBooleanAlgebra C] (b : C) : Prop :=
  b ≠ ⊥ ∧ ∀ x : C, x ≠ ⊥ → x ≤ b → Cardinal.mk (Set.Iic x) = Cardinal.mk (Set.Iic b)

private lemma exists_isCardHomogeneous_le {C : Type u} [CompleteBooleanAlgebra C] {a : C}
    (ha : a ≠ ⊥) : ∃ b : C, b ≤ a ∧ IsCardHomogeneous b := by
  let S : Set Cardinal.{u} :=
    {κ : Cardinal.{u} | ∃ x : C, x ≠ ⊥ ∧ x ≤ a ∧ Cardinal.mk (Set.Iic x) = κ}
  have hS_ne : S.Nonempty := ⟨Cardinal.mk (Set.Iic a), a, ha, le_rfl, rfl⟩
  obtain ⟨b, hb0, hba, hcard⟩ := csInf_mem hS_ne
  refine ⟨b, hba, hb0, fun x hx0 hxb ↦ le_antisymm ?_ ?_⟩
  · refine Cardinal.mk_le_of_injective (f := fun u : Set.Iic x ↦ (⟨u.1, u.2.trans hxb⟩ : Set.Iic b))
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  · rw [hcard]
    exact csInf_le (OrderBot.bddBelow S) ⟨x, hx0, hxb.trans hba, rfl⟩

private def piIicOrderIsoOfSSupEqTop {C : Type*} [CompleteBooleanAlgebra C] {H : Set C}
    (hd : H.Pairwise Disjoint) (htop : sSup H = ⊤) : C ≃o ∀ h : H, Set.Iic h.1 where
  toFun x h := ⟨x ⊓ h.1, inf_le_right⟩
  invFun y := ⨆ h : H, (y h : C)
  left_inv x := by
    change (⨆ h : H, x ⊓ h.1) = x
    rw [← inf_iSup_eq, ← sSup_eq_iSup', htop, inf_top_eq]
  right_inv y := by
    ext h₀; change (⨆ h : H, (y h : C)) ⊓ h₀.1 = (y h₀ : C); rw [iSup_inf_eq]
    refine le_antisymm (iSup_le fun h ↦ ?_) (le_iSup_of_le h₀ (le_inf le_rfl (y h₀).2))
    by_cases heq : h = h₀
    · subst heq; exact inf_le_left
    · have hbot : (y h : C) ⊓ h₀.1 = ⊥ := le_bot_iff.mp
        ((inf_le_inf_right h₀.1 (y h).2).trans (hd h.2 h₀.2 (Subtype.coe_ne_coe.mpr heq)).le_bot)
      rw [hbot]; exact bot_le
  map_rel_iff' {x₁ x₂} := ⟨fun h ↦ by
    calc x₁ = ⨆ h : H, x₁ ⊓ h.1 := by rw [← inf_iSup_eq, ← sSup_eq_iSup', htop, inf_top_eq]
      _ ≤ ⨆ h : H, x₂ ⊓ h.1 := iSup_mono fun k ↦ h k
      _ = x₂ := by rw [← inf_iSup_eq, ← sSup_eq_iSup', htop, inf_top_eq],
    fun h h₀ ↦ inf_le_inf_right h₀.1 h⟩

private lemma card_nat_fun_eq_of_isCardHomogeneous {C : Type u} [CompleteBooleanAlgebra C]
    [BooleanAlgebra.IsAtomless C] {h : C} (hh : IsCardHomogeneous h) :
    Nonempty ((ℕ → Set.Iic h) ≃ Set.Iic h) := by
  have : Nontrivial (Set.Iic h) := ⟨⟨⊥, ⊤, fun hb ↦ hh.1 (congrArg Subtype.val hb).symm⟩⟩
  have : BooleanAlgebra.IsAtomless (Set.Iic h) := by
    rw [BooleanAlgebra.isAtomless_iff_isEmpty_atom]
    refine ⟨fun u ↦ BooleanAlgebra.IsAtomless.not_isAtom ⟨fun h0 ↦ u.2.ne_bot (Subtype.ext h0),
      fun b hb ↦ congrArg Subtype.val (u.2.2 ⟨b, (le_of_lt hb).trans u.1.2⟩ hb)⟩⟩
  have : Infinite (Set.Iic h) := BooleanAlgebra.IsAtomless.instInfinite
  obtain ⟨d', hd'_ne, hd'_disj⟩ := BooleanAlgebra.exists_infinite_antichain_of_infinite (Set.Iic h)
  let d : ℕ → C := fun n ↦ (d' n : C)
  have hd_disj : Pairwise (Disjoint on d) := fun m n hmn ↦ by
    rw [Function.onFun, disjoint_iff]; exact congrArg Subtype.val (hd'_disj hmn).eq_bot
  let e_n : ∀ n : ℕ, Set.Iic h ≃ Set.Iic (d n) := fun n ↦ Classical.choice
    (Cardinal.eq.mp (hh.2 (d n) (fun h0 ↦ hd'_ne n (Subtype.ext h0)) (d' n).2).symm)
  let Φ : (∀ n : ℕ, Set.Iic (d n)) → Set.Iic h :=
    fun u ↦ ⟨⨆ n : ℕ, (u n : C), iSup_le fun n ↦ (u n).2.trans (d' n).2⟩
  have hΦ_inj : Function.Injective Φ := fun u v huv ↦ by
    ext1 m; apply Subtype.ext
    have hcalc : ∀ w : ∀ n : ℕ, Set.Iic (d n), (Φ w : C) ⊓ d m = (w m : C) := fun w ↦ by
      change (⨆ n : ℕ, (w n : C)) ⊓ d m = (w m : C); rw [iSup_inf_eq]
      refine le_antisymm (iSup_le fun n ↦ ?_) (le_iSup_of_le m (le_inf le_rfl (w m).2))
      by_cases hnm : n = m
      · subst hnm; exact inf_le_left
      · have hbot : (w n : C) ⊓ d m = ⊥ :=
          le_bot_iff.mp ((inf_le_inf_right (d m) (w n).2).trans (hd_disj hnm).le_bot)
        rw [hbot]; exact bot_le
    simpa [hcalc u, hcalc v] using congrArg (fun z : Set.Iic h ↦ (z : C) ⊓ d m) huv
  have hle₁ : Cardinal.mk (ℕ → Set.Iic h) ≤ Cardinal.mk (Set.Iic h) :=
    (Cardinal.mk_congr (Equiv.piCongrRight e_n)).trans_le (Cardinal.mk_le_of_injective hΦ_inj)
  have hle₂ : Cardinal.mk (Set.Iic h) ≤ Cardinal.mk (ℕ → Set.Iic h) :=
    Cardinal.mk_le_of_injective (f := fun x _ ↦ x) fun _ _ h ↦ congrFun h 0
  exact Cardinal.eq.mp (le_antisymm hle₁ hle₂)

private lemma card_pow_aleph0_eq_of_isAtomless (C : Type u) [CompleteBooleanAlgebra C]
    [BooleanAlgebra.IsAtomless C] :
    Cardinal.mk C ^ (Cardinal.aleph0 : Cardinal.{u}) = Cardinal.mk C := by
  obtain ⟨H, hH_mem, hH_max⟩ := exists_maximal_pairwise_disjoint_pred (B := C) IsCardHomogeneous
  have htop : sSup H = ⊤ := by
    by_contra hne
    obtain ⟨b, hb_le, hb_hom⟩ := exists_isCardHomogeneous_le (mt compl_eq_bot.mp hne)
    have hdisj : ∀ h ∈ H, Disjoint b h := fun h hh ↦ disjoint_compl_left.mono hb_le (le_sSup hh)
    have hb_notMem : b ∉ H := fun hbH ↦ hb_hom.1 (disjoint_self.mp (hdisj b hbH))
    have hins : (∀ x ∈ insert b H, IsCardHomogeneous x) ∧ (insert b H).Pairwise Disjoint :=
      ⟨fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hb_hom) (hH_mem.1 x),
        hH_mem.2.insert fun h hh _ ↦ ⟨hdisj h hh, (hdisj h hh).symm⟩⟩
    exact hb_notMem (hH_max hins (Set.subset_insert _ _) (Set.mem_insert _ _))
  let iso := piIicOrderIsoOfSSupEqTop hH_mem.2 htop
  let e_h : ∀ h : H, (ℕ → Set.Iic h.1) ≃ Set.Iic h.1 := fun h ↦
    Classical.choice (card_nat_fun_eq_of_isCardHomogeneous (hH_mem.1 h.1 h.2))
  have hcard : Cardinal.mk (ℕ → C) = Cardinal.mk C := Cardinal.mk_congr
    ((Equiv.piCongrRight fun _ ↦ iso.toEquiv).trans
      ((Equiv.piComm _).trans ((Equiv.piCongrRight e_h).trans iso.toEquiv.symm)))
  have hpow : Cardinal.mk (ℕ → C) = Cardinal.mk C ^ (Cardinal.aleph0 : Cardinal.{u}) := by
    rw [Cardinal.mk_congr (Equiv.arrowCongr Equiv.ulift (Equiv.refl C)).symm, ← Cardinal.power_def]
    simp only [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
  rw [← hpow, hcard]

/-- **Tarski's cardinality identity for complete Boolean algebras**: every infinite complete
Boolean algebra `B` satisfies `#B ^ ℵ₀ = #B` and `2 ^ ℵ₀ ≤ #B`. -/
theorem tarski_card_pow_aleph0_eq (B : Type u) [CompleteBooleanAlgebra B] [Infinite B] :
    Cardinal.mk B ^ (Cardinal.aleph0 : Cardinal.{u}) = Cardinal.mk B ∧
      (2 : Cardinal.{u}) ^ (Cardinal.aleph0 : Cardinal.{u}) ≤ Cardinal.mk B := by
  refine ⟨?_, two_pow_aleph0_le_card_of_infinite B⟩
  let A := {a : B // IsAtom a}
  let Bna := Set.Iic (atomicPart B)ᶜ
  have hsplit := peirceOrderIso B
  have hcardB : Cardinal.mk B = Cardinal.mk (Set A) * Cardinal.mk Bna := by
    rw [Cardinal.mk_congr hsplit.toEquiv, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  by_cases hsub : Subsingleton Bna
  · have hBna1 : Cardinal.mk Bna = 1 := by
      have : Nonempty Bna := ⟨⊥⟩
      have hle := Cardinal.mk_le_of_injective
        (f := fun _ : Bna ↦ (ULift.up () : ULift.{u} Unit)) fun _ _ _ ↦ Subsingleton.elim _ _
      refine le_antisymm (by simpa using hle)
        (Cardinal.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero _)))
    have hinf_A : Infinite A := by
      have : Infinite (Set A × Bna) := (Equiv.infinite_iff hsplit.toEquiv).mp inferInstance
      have : Finite Bna := Finite.of_subsingleton
      by_contra hfin; rw [not_infinite_iff_finite] at hfin; exact not_finite (Set A × Bna)
    have hle_A : (Cardinal.aleph0 : Cardinal.{u}) ≤ Cardinal.mk A := Cardinal.aleph0_le_mk A
    rw [hcardB, hBna1, mul_one, Cardinal.mk_set, ← Cardinal.power_mul,
      Cardinal.mul_eq_left hle_A hle_A Cardinal.aleph0_ne_zero]
  · have : Nontrivial Bna := not_subsingleton_iff_nontrivial.mp hsub
    have : BooleanAlgebra.IsAtomless Bna := isAtomless_Iic_compl_atomicPart B
    have hBna_pow := card_pow_aleph0_eq_of_isAtomless Bna
    have : Infinite Bna := BooleanAlgebra.IsAtomless.instInfinite
    have hBna_ge := two_pow_aleph0_le_card_of_infinite Bna
    have hBna_inf : (Cardinal.aleph0 : Cardinal.{u}) ≤ Cardinal.mk Bna := Cardinal.aleph0_le_mk Bna
    rw [hcardB, Cardinal.mul_power, hBna_pow]
    by_cases hfinA : Finite A
    · have hSetA_le :
          Cardinal.mk (Set A) ≤ (2 : Cardinal.{u}) ^ (Cardinal.aleph0 : Cardinal.{u}) :=
        (Cardinal.lt_aleph0_of_finite (Set A)).le.trans (Cardinal.cantor _).le
      have hpowA_le : Cardinal.mk (Set A) ^ (Cardinal.aleph0 : Cardinal.{u}) ≤
          (2 : Cardinal.{u}) ^ (Cardinal.aleph0 : Cardinal.{u}) :=
        (Cardinal.power_le_power_right hSetA_le).trans_eq (by
          rw [← Cardinal.power_mul, Cardinal.mul_eq_left le_rfl le_rfl Cardinal.aleph0_ne_zero])
      refine le_antisymm ?_ (mul_le_mul_of_nonneg_right
        (Cardinal.self_le_power _ Cardinal.one_le_aleph0) _root_.zero_le)
      calc Cardinal.mk (Set A) ^ (Cardinal.aleph0 : Cardinal.{u}) * Cardinal.mk Bna
          ≤ Cardinal.mk Bna * Cardinal.mk Bna :=
        mul_le_mul_of_nonneg_right (hpowA_le.trans hBna_ge) _root_.zero_le
        _ = Cardinal.mk Bna := Cardinal.mul_eq_self hBna_inf
        _ ≤ Cardinal.mk (Set A) * Cardinal.mk Bna := le_mul_of_one_le_left _root_.zero_le
          (Cardinal.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr (Cardinal.mk_ne_zero _)))
    · rw [not_finite_iff_infinite] at hfinA
      have hle_A : (Cardinal.aleph0 : Cardinal.{u}) ≤ Cardinal.mk A := Cardinal.aleph0_le_mk A
      rw [Cardinal.mk_set, ← Cardinal.power_mul,
        Cardinal.mul_eq_left hle_A hle_A Cardinal.aleph0_ne_zero]

end TarskiCardinality

section CompleteSubalgebraGeneration

/-- Predicate expressing that `C : Set B` is a complete Boolean subalgebra of `B`: closed under
arbitrary suprema, arbitrary infima, and Boolean complements. -/
@[expose] def IsCompleteSubalgebra {B : Type*} [CompleteBooleanAlgebra B] (C : Set B) : Prop :=
  (∀ T : Set B, T ⊆ C → sSup T ∈ C) ∧
    (∀ T : Set B, T ⊆ C → sInf T ∈ C) ∧ (∀ x ∈ C, xᶜ ∈ C)

theorem isCompleteSubalgebra_iff {B : Type*} [CompleteBooleanAlgebra B] (C : Set B) :
    IsCompleteSubalgebra C ↔ (∀ T : Set B, T ⊆ C → sSup T ∈ C) ∧
      (∀ T : Set B, T ⊆ C → sInf T ∈ C) ∧ (∀ x ∈ C, xᶜ ∈ C) := Iff.rfl

theorem IsCompleteSubalgebra.bot_mem {B : Type*} [CompleteBooleanAlgebra B] {C : Set B}
    (hC : IsCompleteSubalgebra C) : (⊥ : B) ∈ C :=
  sSup_empty (α := B) ▸ hC.1 ∅ (Set.empty_subset C)

theorem IsCompleteSubalgebra.top_mem {B : Type*} [CompleteBooleanAlgebra B] {C : Set B}
    (hC : IsCompleteSubalgebra C) : (⊤ : B) ∈ C :=
  sInf_empty (α := B) ▸ hC.2.1 ∅ (Set.empty_subset C)

theorem IsCompleteSubalgebra.sup_mem {B : Type*} [CompleteBooleanAlgebra B] {C : Set B}
    (hC : IsCompleteSubalgebra C) {x y : B} (hx : x ∈ C) (hy : y ∈ C) : x ⊔ y ∈ C :=
  sSup_pair (a := x) (b := y) ▸ hC.1 {x, y} (Set.pair_subset hx hy)

theorem IsCompleteSubalgebra.inf_mem {B : Type*} [CompleteBooleanAlgebra B] {C : Set B}
    (hC : IsCompleteSubalgebra C) {x y : B} (hx : x ∈ C) (hy : y ∈ C) : x ⊓ y ∈ C :=
  sInf_pair (a := x) (b := y) ▸ hC.2.1 {x, y} (Set.pair_subset hx hy)

theorem IsCompleteSubalgebra.sdiff_mem {B : Type*} [CompleteBooleanAlgebra B] {C : Set B}
    (hC : IsCompleteSubalgebra C) {x y : B} (hx : x ∈ C) (hy : y ∈ C) : x \ y ∈ C :=
  (_root_.sdiff_eq (x := x) (y := y)).symm ▸ hC.inf_mem hx (hC.2.2 y hy)

theorem IsCompleteSubalgebra.himp_mem {B : Type*} [CompleteBooleanAlgebra B] {C : Set B}
    (hC : IsCompleteSubalgebra C) {x y : B} (hx : x ∈ C) (hy : y ∈ C) : x ⇨ y ∈ C :=
  (himp_eq (x := x) (y := y)).symm ▸ hC.sup_mem hy (hC.2.2 x hx)

/-- Induced `CompleteBooleanAlgebra` structure on any complete subalgebra `C : Set B`. -/
@[instance_reducible]
def IsCompleteSubalgebra.completeBooleanAlgebra {B : Type*} [CompleteBooleanAlgebra B]
    {C : Set B} (hC : IsCompleteSubalgebra C) : CompleteBooleanAlgebra C where
  sup x y := ⟨x.1 ⊔ y.1, hC.sup_mem x.2 y.2⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ := sup_le h₁ h₂
  inf x y := ⟨x.1 ⊓ y.1, hC.inf_mem x.2 y.2⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂
  le_sup_inf x y z := le_sup_inf (x := x.1) (y := y.1) (z := z.1)
  top := ⟨⊤, hC.top_mem⟩
  le_top _ := le_top
  bot := ⟨⊥, hC.bot_mem⟩
  bot_le _ := bot_le
  sSup T := ⟨sSup (Subtype.val '' T), hC.1 _ fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2⟩
  isLUB_sSup _ := ⟨fun _ hx ↦ le_sSup (Set.mem_image_of_mem Subtype.val hx),
    fun _ hb ↦ sSup_le fun _ ⟨_, hy, hy'⟩ ↦ hy' ▸ hb hy⟩
  sInf T := ⟨sInf (Subtype.val '' T), hC.2.1 _ fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2⟩
  isGLB_sInf _ := ⟨fun _ hx ↦ sInf_le (Set.mem_image_of_mem Subtype.val hx),
    fun _ hb ↦ le_sInf fun _ ⟨_, hy, hy'⟩ ↦ hy' ▸ hb hy⟩
  compl x := ⟨x.1ᶜ, hC.2.2 x.1 x.2⟩
  sdiff x y := ⟨x.1 \ y.1, hC.sdiff_mem x.2 y.2⟩
  himp x y := ⟨x.1 ⇨ y.1, hC.himp_mem x.2 y.2⟩
  inf_compl_le_bot _ := inf_compl_eq_bot.le
  top_le_sup_compl _ := sup_compl_eq_top.ge
  sdiff_eq x y := Subtype.ext (_root_.sdiff_eq (x := x.1) (y := y.1))
  himp_eq _ _ := Subtype.ext himp_eq

/-- Smallest complete Boolean subalgebra of `B` containing `S`. -/
@[expose] def completeSubalgebraClosure {B : Type*} [CompleteBooleanAlgebra B] (S : Set B) :
    Set B := ⋂₀ {C : Set B | S ⊆ C ∧ IsCompleteSubalgebra C}

theorem completeSubalgebraClosure_def {B : Type*} [CompleteBooleanAlgebra B] (S : Set B) :
    completeSubalgebraClosure S = ⋂₀ {C : Set B | S ⊆ C ∧ IsCompleteSubalgebra C} := rfl

theorem mem_completeSubalgebraClosure {B : Type*} [CompleteBooleanAlgebra B] {S : Set B} {x : B} :
    x ∈ completeSubalgebraClosure S ↔
      ∀ C : Set B, S ⊆ C → IsCompleteSubalgebra C → x ∈ C := by
  simp [completeSubalgebraClosure]

theorem subset_completeSubalgebraClosure {B : Type*} [CompleteBooleanAlgebra B] (S : Set B) :
    S ⊆ completeSubalgebraClosure S := fun _ hx _ ⟨hSC, _⟩ ↦ hSC hx

theorem isCompleteSubalgebra_completeSubalgebraClosure {B : Type*} [CompleteBooleanAlgebra B]
    (S : Set B) : IsCompleteSubalgebra (completeSubalgebraClosure S) :=
  ⟨fun T hT _ ⟨hSC, hC⟩ ↦ hC.1 T (hT.trans (Set.sInter_subset_of_mem ⟨hSC, hC⟩)),
    fun T hT _ ⟨hSC, hC⟩ ↦ hC.2.1 T (hT.trans (Set.sInter_subset_of_mem ⟨hSC, hC⟩)),
    fun x hx C ⟨hSC, hC⟩ ↦ hC.2.2 x (hx C ⟨hSC, hC⟩)⟩

theorem completeSubalgebraClosure_subset_of_isCompleteSubalgebra {B : Type*}
    [CompleteBooleanAlgebra B] {S C : Set B} (hC : IsCompleteSubalgebra C) (hSC : S ⊆ C) :
    completeSubalgebraClosure S ⊆ C := Set.sInter_subset_of_mem ⟨hSC, hC⟩

theorem completeSubalgebraClosure_mono {B : Type*} [CompleteBooleanAlgebra B] {S₁ S₂ : Set B}
    (h : S₁ ⊆ S₂) : completeSubalgebraClosure S₁ ⊆ completeSubalgebraClosure S₂ :=
  completeSubalgebraClosure_subset_of_isCompleteSubalgebra
    (isCompleteSubalgebra_completeSubalgebraClosure S₂)
    (h.trans (subset_completeSubalgebraClosure S₂))

theorem completeSubalgebraClosure_eq_top_of_preimage {B : Type*} [CompleteBooleanAlgebra B]
    (S : Set B) :
    let hC := isCompleteSubalgebra_completeSubalgebraClosure S
    @completeSubalgebraClosure (completeSubalgebraClosure S) hC.completeBooleanAlgebra
      (Subtype.val ⁻¹' S) = ⊤ := by
  intro hC
  let _ : CompleteBooleanAlgebra (completeSubalgebraClosure S) := hC.completeBooleanAlgebra
  refine Set.eq_univ_iff_forall.mpr fun x ↦ (mem_completeSubalgebraClosure).mpr fun T hST hT ↦ ?_
  let T' : Set B := Subtype.val '' T
  have hU_eq : ∀ U : Set B, U ⊆ T' →
      Subtype.val '' ({z : completeSubalgebraClosure S | z ∈ T ∧ (z : B) ∈ U}) = U := fun U hU ↦
    Set.Subset.antisymm (fun _ ⟨_, hz, hzu⟩ ↦ hzu ▸ hz.2) fun _ hu ↦
      let ⟨z, hzT, hzu⟩ := hU hu; ⟨z, ⟨hzT, hzu ▸ hu⟩, hzu⟩
  have hT' : IsCompleteSubalgebra T' :=
    ⟨fun U hU ↦ ⟨sSup {z | z ∈ T ∧ (z : B) ∈ U}, hT.1 _ fun _ hz ↦ hz.1, by
      change sSup (Subtype.val '' _) = sSup U; rw [hU_eq U hU]⟩,
    fun U hU ↦ ⟨sInf {z | z ∈ T ∧ (z : B) ∈ U}, hT.2.1 _ fun _ hz ↦ hz.1, by
      change sInf (Subtype.val '' _) = sInf U; rw [hU_eq U hU]⟩,
    fun _ ⟨z, hzT, hzy⟩ ↦ ⟨zᶜ, hT.2.2 z hzT, congrArg compl hzy⟩⟩
  obtain ⟨y, hyT, hyx⟩ := completeSubalgebraClosure_subset_of_isCompleteSubalgebra hT'
    (fun s hs ↦ ⟨⟨s, subset_completeSubalgebraClosure S hs⟩, hST hs, rfl⟩) x.2
  rwa [← Subtype.ext hyx]

/-- No infinite complete Boolean algebra is countably generated as a finitary Boolean subalgebra. -/
theorem not_booleanSubalgebra_closure_eq_top_of_countable (B : Type u) [CompleteBooleanAlgebra B]
    [Infinite B] {S : Set B} (hS : S.Countable) : BooleanSubalgebra.closure S ≠ ⊤ := by
  intro htop
  let f : BoundedLatticeHom (FreeBooleanAlgebra S) B := FreeBooleanAlgebra.lift Subtype.val
  have hle : BooleanSubalgebra.closure S ≤ f.rangeSubalgebra :=
    BooleanSubalgebra.closure_le.mpr fun s hs ↦
      ⟨FreeBooleanAlgebra.of ⟨s, hs⟩, trivial, FreeBooleanAlgebra.lift_of _ _⟩
  have hcnt_S : Countable S := hS.to_subtype
  have hle_free : Cardinal.mk (FreeBooleanAlgebra S) ≤ (Cardinal.aleph0 : Cardinal.{u}) :=
    Cardinal.mk_le_aleph0_iff.mpr inferInstance
  have hle_clo : Cardinal.mk (BooleanSubalgebra.closure S) ≤ Cardinal.mk (Set.range f) :=
    Cardinal.mk_le_of_injective (f := fun x : BooleanSubalgebra.closure S ↦
      (⟨x.1, let ⟨a, _, ha⟩ := hle x.2; ⟨a, ha⟩⟩ : Set.range f)) fun _ _ h ↦
      Subtype.ext (Subtype.mk.inj h)
  have hB_le : Cardinal.mk B ≤ (Cardinal.aleph0 : Cardinal.{u}) := by
    calc Cardinal.mk B = Cardinal.mk (⊤ : BooleanSubalgebra B) :=
        Cardinal.mk_congr ⟨fun x ↦ ⟨x, trivial⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
      _ = Cardinal.mk (BooleanSubalgebra.closure S) := by rw [htop]
      _ ≤ (Cardinal.aleph0 : Cardinal.{u}) := (hle_clo.trans Cardinal.mk_range_le).trans hle_free
  exact (hB_le.trans_lt ((Cardinal.cantor _).trans_le
    (two_pow_aleph0_le_card_of_infinite B))).false

private lemma le_finPartialFun_single_iff {J : Type u}
    {p : Order.FinPartialFun ℕ J} {m : ℕ} {j : J} :
    p ≤ Order.FinPartialFun.single m j ↔ p.toFun m = some j := by
  rw [Order.FinPartialFun.le_iff]
  refine ⟨fun h ↦ h m j (by rw [Order.FinPartialFun.toFun_eq_coe, Order.FinPartialFun.single_self]),
    fun h x b hxb ↦ ?_⟩
  by_cases hxm : x = m
  · subst hxm; rw [Order.FinPartialFun.toFun_eq_coe, Order.FinPartialFun.single_self] at hxb
    exact (Option.some.inj hxb) ▸ h
  · rw [Order.FinPartialFun.toFun_eq_coe, Order.FinPartialFun.single_of_ne j hxm] at hxb; cases hxb

private lemma compat_finPartialFun_single_iff {J : Type u}
    {p : Order.FinPartialFun ℕ J} {m : ℕ} {j : J} :
    Forcing.Compat p (Order.FinPartialFun.single m j) ↔ p.toFun m = none ∨ p.toFun m = some j := by
  rw [← Order.compatible_iff_forcingCompat, Order.compatible_finPartialFun_iff]
  refine ⟨fun h ↦ ?_, fun h i ⟨hip, his⟩ ↦ ?_⟩
  · cases hp : p.toFun m with
    | none => exact Or.inl rfl
    | some _ =>
      refine Or.inr ?_
      have hm₁ : m ∈ p.domSet := by rw [Order.FinPartialFun.mem_domSet_iff, hp]; rfl
      have hm₂ : m ∈ (Order.FinPartialFun.single m j).domSet := by
        rw [Order.FinPartialFun.mem_domSet_iff, Order.FinPartialFun.toFun_eq_coe,
          Order.FinPartialFun.single_self]; rfl
      rw [← hp, h m ⟨hm₁, hm₂⟩, Order.FinPartialFun.toFun_eq_coe, Order.FinPartialFun.single_self]
  · have him : i = m := by
      by_contra hne
      rw [Order.FinPartialFun.mem_domSet_iff, Order.FinPartialFun.toFun_eq_coe,
        Order.FinPartialFun.single_of_ne j hne] at his
      exact Bool.false_ne_true his
    subst him; change p.toFun i = (Order.FinPartialFun.single i j).toFun i
    have hs : (Order.FinPartialFun.single i j).toFun i = some j := by
      rw [Order.FinPartialFun.toFun_eq_coe, Order.FinPartialFun.single_self]
    rw [hs]; rcases h with hnone | hsome
    · rw [Order.FinPartialFun.mem_domSet_iff, hnone] at hip; exact (Bool.false_ne_true hip).elim
    · exact hsome

private noncomputable def solovayE {J : Type u} (m : ℕ) (j : J) :
    Forcing.RegularOpenAlgebra (Order.FinPartialFun ℕ J) :=
  Forcing.toRegularOpen (Order.FinPartialFun.single m j)

private noncomputable def solovayA {J : Type u} [LT J] (m n : ℕ) :
    Forcing.RegularOpenAlgebra (Order.FinPartialFun ℕ J) :=
  ⨆ (p : Order.FinPartialFun ℕ J)
    (_ : ∃ j₁ j₂ : J, p.toFun m = some j₁ ∧ p.toFun n = some j₂ ∧ j₁ < j₂),
    Forcing.toRegularOpen p

private noncomputable def solovayLt {J : Type u} [LT J] (j : J) (k : ℕ) :
    Forcing.RegularOpenAlgebra (Order.FinPartialFun ℕ J) :=
  sSup (Set.range fun i : {i : J // i < j} ↦ solovayE k i.1)

private lemma solovayE_disjoint {J : Type u} {m : ℕ} {i j : J} (hij : i ≠ j) :
    Disjoint (solovayE m i) (solovayE m j) := by
  rw [solovayE, solovayE, Forcing.disjoint_toRegularOpen_iff, compat_finPartialFun_single_iff,
    Order.FinPartialFun.toFun_eq_coe, Order.FinPartialFun.single_self]
  exact fun h ↦ h.elim (fun hc ↦ by cases hc) (fun hs ↦ hij (Option.some.inj hs))

private lemma solovayE_le_compl_lt_inf_le {J : Type u} [LinearOrder J] (m : ℕ) (j : J) :
    solovayE m j ≤ (solovayLt j m)ᶜ ⊓ ⨅ n : ℕ, (solovayA n m)ᶜ ⊔ solovayLt j n := by
  refine le_inf (le_compl_comm.mp (sSup_le ?_)) (le_iInf fun n ↦ ?_)
  · rintro _ ⟨i, rfl⟩; exact le_compl_iff_disjoint_left.mpr (solovayE_disjoint i.2.ne')
  · calc solovayE m j = solovayE m j ⊓ ((solovayA n m)ᶜ ⊔ solovayA n m) := by
          rw [compl_sup_eq_top, inf_top_eq]
      _ = (solovayE m j ⊓ (solovayA n m)ᶜ) ⊔ (solovayE m j ⊓ solovayA n m) := inf_sup_left _ _ _
      _ ≤ (solovayA n m)ᶜ ⊔ solovayLt j n := sup_le (inf_le_right.trans le_sup_left) ?_
    refine le_sup_right.trans' ?_; rw [solovayA, inf_iSup_eq _ _]
    refine iSup_le fun p ↦ ?_; rw [inf_iSup_eq _ _]
    refine iSup_le fun ⟨j₁, j₂, hp₁, hp₂, hj₁₂⟩ ↦ ?_
    by_cases hj₂ : j₂ = j
    · subst hj₂
      exact inf_le_right.trans
        ((Forcing.toRegularOpen.mono (le_finPartialFun_single_iff.mpr hp₁)).trans
          (le_sSup (s := Set.range fun i : {i : J // i < j₂} ↦ solovayE n i.1)
            ⟨⟨j₁, hj₁₂⟩, rfl⟩))
    · have hnc : ¬ Forcing.Compat (Order.FinPartialFun.single m j) p := by
        rw [Forcing.compat_comm, compat_finPartialFun_single_iff, hp₂]
        exact fun h ↦ h.elim (fun hc ↦ by cases hc) (fun hs ↦ hj₂ (Option.some.inj hs))
      rw [solovayE, Forcing.toRegularOpen_inf_eq_bot_iff.mpr hnc]; exact bot_le

private lemma compl_lt_inf_le_le_solovayE {J : Type u} [LinearOrder J] (m : ℕ) (j : J) :
    (solovayLt j m)ᶜ ⊓ (⨅ n : ℕ, (solovayA n m)ᶜ ⊔ solovayLt j n) ≤ solovayE m j := by
  classical
  by_contra hnot
  obtain ⟨p, hp_le⟩ := Forcing.exists_toRegularOpen_le (sdiff_eq_bot_iff.not.mpr hnot)
  have hp_ltc : Forcing.toRegularOpen p ≤ (solovayLt j m)ᶜ :=
    hp_le.trans (sdiff_le.trans inf_le_left)
  have hp_leEl : Forcing.toRegularOpen p ≤ ⨅ n : ℕ, (solovayA n m)ᶜ ⊔ solovayLt j n :=
    hp_le.trans (sdiff_le.trans inf_le_right)
  have hnc : ¬ Forcing.Compat p (Order.FinPartialFun.single m j) :=
    Forcing.toRegularOpen_inf_eq_bot_iff.mp
      (disjoint_iff.mp (disjoint_sdiff_self_left.mono_left hp_le))
  rw [compat_finPartialFun_single_iff] at hnc
  cases hpm : p.toFun m with
  | none => exact hnc (Or.inl hpm)
  | some j' =>
    have hj'ne : j' ≠ j := fun h ↦ hnc (Or.inr (h ▸ hpm))
    have hj_lt : j < j' := by
      rcases lt_trichotomy j j' with hlt | rfl | hgt
      · exact hlt
      · exact (hj'ne rfl).elim
      · have hp_e : Forcing.toRegularOpen p ≤ solovayE m j' :=
          Forcing.toRegularOpen.mono (le_finPartialFun_single_iff.mpr hpm)
        have hlt_e : solovayE m j' ≤ solovayLt j m := le_sSup ⟨⟨j', hgt⟩, rfl⟩
        exact (Forcing.toRegularOpen_ne_bot p (disjoint_self.mp
          ((le_compl_iff_disjoint_right.mp hp_ltc).mono_right (hp_e.trans hlt_e)))).elim
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset p.finite_domSet.toFinset
    have hn_dom : n ∉ p.domSet := fun h ↦ hn (p.finite_domSet.mem_toFinset.mpr h)
    let p' : Order.FinPartialFun ℕ J :=
      ⟨fun k ↦ if k = n then some j else p.toFun k,
        (p.finite_domSet.insert n).subset fun k hk ↦ by
          change (if k = n then some j else p.toFun k).isSome = true at hk
          by_cases hkn : k = n
          · exact Set.mem_insert_iff.mpr (Or.inl hkn)
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn] at hk
            exact Set.mem_insert_iff.mpr (Or.inr (Order.FinPartialFun.mem_domSet_iff.mpr hk))⟩
    have hp'p : p' ≤ p := Order.FinPartialFun.le_iff.mpr fun i b hib ↦ by
      have hin : i ≠ n := fun h ↦ hn_dom (by rw [← h, Order.FinPartialFun.mem_domSet_iff, hib]; rfl)
      change (if i = n then some j else p.toFun i) = some b
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hin]; exact hib
    have hp'n : p'.toFun n = some j := by simp [p']
    have hp'm : p'.toFun m = some j' := Order.FinPartialFun.le_iff.mp hp'p m j' hpm
    have hp'_a : Forcing.toRegularOpen p' ≤ solovayA n m := by
      rw [solovayA]
      exact (le_iSup (fun (_ : ∃ j₁ j₂ : J, p'.toFun n = some j₁ ∧ p'.toFun m = some j₂ ∧ j₁ < j₂) ↦
        Forcing.toRegularOpen p') ⟨j, j', hp'n, hp'm, hj_lt⟩).trans
        (le_iSup (fun q : Order.FinPartialFun ℕ J ↦
          ⨆ (_ : ∃ j₁ j₂ : J, q.toFun n = some j₁ ∧ q.toFun m = some j₂ ∧ j₁ < j₂),
            Forcing.toRegularOpen q) p')
    have hp'_lt : Forcing.toRegularOpen p' ≤ solovayLt j n := by
      calc Forcing.toRegularOpen p'
            ≤ solovayA n m ⊓ ((solovayA n m)ᶜ ⊔ solovayLt j n) :=
          le_inf hp'_a ((Forcing.toRegularOpen.mono hp'p).trans (hp_leEl.trans (iInf_le _ n)))
        _ = (solovayA n m ⊓ (solovayA n m)ᶜ) ⊔ (solovayA n m ⊓ solovayLt j n) := inf_sup_left _ _ _
        _ ≤ solovayLt j n := by rw [inf_compl_eq_bot, bot_sup_eq]; exact inf_le_right
    have hp'_disj : Forcing.toRegularOpen p' ≤ (solovayLt j n)ᶜ := le_compl_comm.mp
      (sSup_le fun _ ⟨i, hi⟩ ↦ le_compl_iff_disjoint_right.mpr <| by
        subst hi; dsimp only [solovayE]
        rw [Forcing.disjoint_toRegularOpen_iff, Forcing.compat_comm,
          compat_finPartialFun_single_iff, hp'n]
        exact fun h ↦ h.elim (fun hc ↦ by cases hc) (fun hs ↦ i.2.ne (Option.some.inj hs).symm))
    exact Forcing.toRegularOpen_ne_bot p'
      (le_bot_iff.mp ((le_inf hp'_lt hp'_disj).trans inf_compl_eq_bot.le))

private lemma solovay_finPartialFun_gaifmanHales (κ : Cardinal.{u}) :
    ∃ S : Set (Forcing.RegularOpenAlgebra
        (Order.FinPartialFun ℕ (max κ Cardinal.aleph0).ord.ToType)),
      S.Countable ∧ κ ≤ Cardinal.mk (completeSubalgebraClosure S) := by
  let J : Type u := (max κ Cardinal.aleph0).ord.ToType
  let S : Set (Forcing.RegularOpenAlgebra (Order.FinPartialFun ℕ J)) :=
    Set.range (Function.uncurry (solovayA (J := J)))
  let C : Set (Forcing.RegularOpenAlgebra (Order.FinPartialFun ℕ J)) := completeSubalgebraClosure S
  have hC : IsCompleteSubalgebra C := isCompleteSubalgebra_completeSubalgebraClosure S
  have he_mem : ∀ j : J, ∀ m : ℕ, solovayE m j ∈ C := fun j ↦
    WellFoundedLT.induction (motive := fun j ↦ ∀ m : ℕ, solovayE m j ∈ C) j fun j ih m ↦ by
      have hlt_mem : ∀ k : ℕ, solovayLt j k ∈ C := fun k ↦
        hC.1 _ (Set.range_subset_iff.mpr fun i ↦ ih i.1 i.2 k)
      have hle_mem : (⨅ n : ℕ, (solovayA n m)ᶜ ⊔ solovayLt j n) ∈ C := by
        change sInf (Set.range fun n : ℕ ↦ (solovayA n m)ᶜ ⊔ solovayLt j n) ∈ C
        exact hC.2.1 _ (Set.range_subset_iff.mpr fun n ↦ hC.sup_mem (hC.2.2 _
          (subset_completeSubalgebraClosure S ⟨(n, m), rfl⟩)) (hlt_mem n))
      rw [le_antisymm (solovayE_le_compl_lt_inf_le m j) (compl_lt_inf_le_le_solovayE m j)]
      exact hC.inf_mem (hC.2.2 _ (hlt_mem m)) hle_mem
  refine ⟨S, Set.countable_range _, ?_⟩
  have hinj : Function.Injective (fun j : J ↦ (⟨solovayE 0 j, he_mem j 0⟩ : C)) := fun _ _ heq ↦ by
    by_contra hne
    exact Forcing.toRegularOpen_ne_bot _
      (disjoint_self.mp ((solovayE_disjoint hne).mono_right (Subtype.mk.inj heq).le))
  have hle_J : κ ≤ Cardinal.mk J := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]; exact le_max_left κ Cardinal.aleph0
  exact hle_J.trans (Cardinal.mk_le_of_injective hinj)

/-- **Gaifman–Hales unboundedness theorem (Solovay construction)**: for every cardinal `κ`, there
exists a forcing preorder `P` whose regular open algebra `Forcing.RegularOpenAlgebra P` contains a
countably completely generated complete Boolean subalgebra of cardinality at least `κ`. -/
theorem gaifmanHales_exists_countablyCompleteGen_card_ge (κ : Cardinal.{u}) :
    ∃ (P : Type u) (_ : Preorder P) (S : Set (Forcing.RegularOpenAlgebra P)),
      S.Countable ∧ κ ≤ Cardinal.mk (completeSubalgebraClosure S) :=
  let ⟨S, hS⟩ := solovay_finPartialFun_gaifmanHales κ
  ⟨Order.FinPartialFun ℕ (max κ Cardinal.aleph0).ord.ToType, inferInstance, S, hS⟩

/-- **Gaifman–Hales theorem on nonexistence of countably generated infinite CBAs and free
$\sigma$-complete CBAs**: (1) no infinite complete Boolean algebra is countably generated as a
finitary `BooleanSubalgebra`, and (2) for every cardinal `κ`, there exists a complete Boolean
algebra generated as a complete Boolean algebra by a countable subset whose cardinality is at least
`κ`. -/
theorem gaifmanHales_noCountablyGenInfiniteCBA :
    (∀ (B : Type u) [CompleteBooleanAlgebra B] [Infinite B] (S : Set B),
      S.Countable → BooleanSubalgebra.closure S ≠ ⊤) ∧
    (∀ κ : Cardinal.{u}, ∃ (B : Type u) (_ : CompleteBooleanAlgebra B) (S : Set B),
      S.Countable ∧ completeSubalgebraClosure S = ⊤ ∧ κ ≤ Cardinal.mk B) := by
  refine ⟨fun B _ _ S hS ↦ not_booleanSubalgebra_closure_eq_top_of_countable B hS, fun κ ↦ ?_⟩
  rcases gaifmanHales_exists_countablyCompleteGen_card_ge κ with ⟨P, _, S₀, hS₀_cnt, hS₀_card⟩
  let C : Set (Forcing.RegularOpenAlgebra P) := completeSubalgebraClosure S₀
  have hC : IsCompleteSubalgebra C := isCompleteSubalgebra_completeSubalgebraClosure S₀
  exact ⟨C, hC.completeBooleanAlgebra, Subtype.val ⁻¹' S₀,
    hS₀_cnt.preimage (Subtype.val_injective (p := fun x ↦ x ∈ C)),
    completeSubalgebraClosure_eq_top_of_preimage S₀, hS₀_card⟩

end CompleteSubalgebraGeneration

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Strictly positive $\sigma$-additive Dirac measure on `Bool` (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def boolDiracSigmaAddMeasure : SigmaAddMeasure Bool where
  toAddMeasure := BooleanAlgebra.AddMeasure.ofDisjoint (fun b ↦ if b then 1 else 0)
    (fun b ↦ by cases b <;> norm_num) fun {a b} h ↦ by cases a <;> cases b <;> simp at h ⊢
  hasSum_of_pairwise_disjoint' f hd s hs := by
    classical
    by_cases hne : ∃ n, f n = true
    · obtain ⟨n, hn⟩ := hne
      have hother : ∀ m ≠ n, f m = false := fun m hm ↦ Bool.eq_false_of_not_eq_true fun hm' ↦ by
        have hbot := (hd hm).eq_bot; rw [hm', hn] at hbot; cases hbot
      have hstop : s = true := top_le_iff.mp (le_trans (by simp [← hn]) (hs.1 ⟨n, rfl⟩))
      have heq : (fun m ↦ if m = n then (1 : ℝ) else 0) = fun m ↦ if f m then 1 else 0 :=
        funext fun m ↦ if hm : m = n then by simp [hm, hn] else by simp [hm, hother m hm]
      rw [hstop]; exact heq ▸ hasSum_ite_eq n (1 : ℝ)
    · have hzero : ∀ n, f n = false := fun n ↦ Bool.eq_false_of_not_eq_true fun ht ↦ hne ⟨n, ht⟩
      have hsbot : s = false :=
        le_bot_iff.mp (hs.2 fun _ hy ↦ by rcases hy with ⟨m, rfl⟩; simp [hzero m])
      rw [hsbot]; change HasSum (fun m ↦ if f m then (1 : ℝ) else 0) 0
      exact (show (fun _ : ℕ ↦ (0 : ℝ)) = fun m ↦ if f m then 1 else 0 from
        funext fun m ↦ by simp [hzero m]) ▸ hasSum_zero (α := ℝ)

@[simp] theorem boolDiracSigmaAddMeasure_apply (b : Bool) :
    boolDiracSigmaAddMeasure b = if b then 1 else 0 := rfl

theorem boolDiracSigmaAddMeasure_isStrictlyPositive :
    boolDiracSigmaAddMeasure.IsStrictlyPositive := fun a ha ↦ by cases a <;> simp_all

/-- Finite non-vacuity witness on `Bool`: strictly positive $\sigma$-additive probability measure
and weak $(\omega, \omega)$-distributivity. -/
theorem bool_sigmaAddMeasure_witness :
    boolDiracSigmaAddMeasure.IsStrictlyPositive ∧
      boolDiracSigmaAddMeasure ⊤ = 1 ∧ IsWeaklyOmegaDistributive Bool :=
  ⟨boolDiracSigmaAddMeasure_isStrictlyPositive, by simp,
    isWeaklyOmegaDistributive_of_strictlyPositive_sigmaAddMeasure
      boolDiracSigmaAddMeasure boolDiracSigmaAddMeasure_isStrictlyPositive⟩

private lemma hasSum_geomHalf : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) 1 := by
  convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ) using 1 <;> [ext k; skip] <;> ring

private lemma summable_indicator_geomHalf (S : Set ℕ) :
    Summable (S.indicator fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) :=
  Summable.of_nonneg_of_le (Set.indicator_nonneg fun _ _ ↦ by positivity)
    (fun k ↦ by by_cases hk : k ∈ S <;> simp [hk]) hasSum_geomHalf.summable

/-- Strictly positive $\sigma$-additive probability measure on `Set ℕ` with geometric atom weights
`n ↦ (1 / 2) ^ (n + 1)`. -/
@[expose] noncomputable def setNatGeomSigmaAddMeasure : SigmaAddMeasure (Set ℕ) where
  toAddMeasure := BooleanAlgebra.AddMeasure.ofDisjoint
    (fun S ↦ ∑' k : ℕ, S.indicator (fun n ↦ (1 / 2 : ℝ) ^ (n + 1)) k)
    (fun S ↦ tsum_nonneg fun k ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) k)
    fun {A B} hd ↦ by
      rw [Set.indicator_union_of_disjoint hd]
      exact (summable_indicator_geomHalf A).tsum_add (summable_indicator_geomHalf B)
  hasSum_of_pairwise_disjoint' f hd s hs := by
    classical
    let w : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    have hseq : s = ⋃ n : ℕ, f n := hs.unique
      ⟨by rintro _ ⟨n, rfl⟩; exact Set.subset_iUnion f n,
        fun _ hb ↦ Set.iUnion_subset fun n ↦ hb ⟨n, rfl⟩⟩
    have hdisj_at : ∀ (k : ℕ) (u : Finset ℕ), ∑ n ∈ u, (f n).indicator w k ≤ w k := fun k u ↦ by
      by_cases hex : ∃ n ∈ u, k ∈ f n
      · obtain ⟨n₀, hn₀, hkn₀⟩ := hex
        rw [Finset.sum_eq_single n₀ (fun n _ hne ↦ Set.indicator_of_notMem
            (fun hkn ↦ Set.disjoint_left.mp (hd hne) hkn hkn₀) _)
          (fun h ↦ (h hn₀).elim), Set.indicator_of_mem hkn₀]
      · push Not at hex
        exact (Finset.sum_eq_zero fun n hn ↦ Set.indicator_of_notMem (hex n hn) _).trans_le
          (by positivity)
    let F : (k : ℕ) × ℕ → ℝ := fun p ↦ (f p.2).indicator w p.1
    have hF_summ : Summable F :=
      summable_of_sum_le (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
        (c := 1) fun u ↦ by
      let K := u.image Sigma.fst; let N := u.image Sigma.snd
      have hsub : u ⊆ K.sigma fun _ ↦ N := fun p hp ↦
        Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
      calc ∑ p ∈ u, F p ≤ ∑ p ∈ K.sigma (fun _ ↦ N), F p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
              Set.indicator_nonneg (fun _ _ ↦ by positivity) _
        _ = ∑ k ∈ K, ∑ n ∈ N, (f n).indicator w k := Finset.sum_sigma K (fun _ ↦ N) _
        _ ≤ ∑ k ∈ K, w k := Finset.sum_le_sum fun k _ ↦ hdisj_at k N
        _ ≤ 1 := sum_le_hasSum K (fun _ _ ↦ by positivity) hasSum_geomHalf
    have hcol : ∀ k : ℕ, HasSum (fun n ↦ (f n).indicator w k) (s.indicator w k) := fun k ↦ by
      by_cases hks : k ∈ s
      · obtain ⟨n₀, hkn₀⟩ := Set.mem_iUnion.mp (hseq ▸ hks)
        rw [Set.indicator_of_mem hks]
        have heq : (fun n ↦ if n = n₀ then w k else 0) = fun n ↦ (f n).indicator w k :=
          funext fun n ↦ by
            by_cases hne : n = n₀
            · subst hne; simp [hkn₀]
            · simp [hne, Set.indicator_of_notMem (fun hk ↦ Set.disjoint_left.mp (hd hne) hk hkn₀)]
        exact heq ▸ hasSum_ite_eq n₀ (w k)
      · rw [Set.indicator_of_notMem hks]
        have heq : (fun _ : ℕ ↦ (0 : ℝ)) = fun n ↦ (f n).indicator w k := funext fun n ↦
          (Set.indicator_of_notMem (fun hk ↦ hks (hseq ▸ Set.mem_iUnion.mpr ⟨n, hk⟩)) _).symm
        exact heq ▸ hasSum_zero (α := ℝ)
    let e : (n : ℕ) × ℕ ≃ (k : ℕ) × ℕ :=
      ⟨fun p ↦ ⟨p.2, p.1⟩, fun p ↦ ⟨p.2, p.1⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    change HasSum (fun n ↦ ∑' k : ℕ, (f n).indicator w k) (∑' k : ℕ, s.indicator w k)
    exact HasSum.sigma ((Equiv.hasSum_iff e).mpr
      (HasSum.sigma_of_hasSum (summable_indicator_geomHalf s).hasSum hcol hF_summ))
      fun n ↦ (summable_indicator_geomHalf (f n)).hasSum

@[simp] theorem setNatGeomSigmaAddMeasure_apply (S : Set ℕ) :
    setNatGeomSigmaAddMeasure S = ∑' k : ℕ, S.indicator (fun n ↦ (1 / 2 : ℝ) ^ (n + 1)) k := rfl

theorem setNatGeomSigmaAddMeasure_isStrictlyPositive :
    setNatGeomSigmaAddMeasure.IsStrictlyPositive := fun S hS ↦
  Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
    have hle := (summable_indicator_geomHalf S).le_tsum k
      (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) j)
    rw [setNatGeomSigmaAddMeasure_apply] at hS
    rw [Set.indicator_of_mem hk] at hle
    linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) by positivity]

/-- Infinite atomic CBA witness on `Set ℕ`: strictly positive $\sigma$-additive probability
measure, weak $(\omega, \omega)$-distributivity, and Tarski's `#(Set ℕ) ^ ℵ₀ = #(Set ℕ)`. -/
theorem setNat_witness :
    setNatGeomSigmaAddMeasure.IsStrictlyPositive ∧
      setNatGeomSigmaAddMeasure Set.univ = 1 ∧
      IsWeaklyOmegaDistributive (Set ℕ) ∧
      (Cardinal.mk (Set ℕ) ^ (Cardinal.aleph0 : Cardinal.{0}) = Cardinal.mk (Set ℕ) ∧
        (2 : Cardinal.{0}) ^ (Cardinal.aleph0 : Cardinal.{0}) ≤ Cardinal.mk (Set ℕ)) :=
  ⟨setNatGeomSigmaAddMeasure_isStrictlyPositive, by simpa using hasSum_geomHalf.tsum_eq,
    isWeaklyOmegaDistributive_of_strictlyPositive_sigmaAddMeasure
      setNatGeomSigmaAddMeasure setNatGeomSigmaAddMeasure_isStrictlyPositive,
    tarski_card_pow_aleph0_eq (Set ℕ)⟩

open Order.PriestleySikorski in
/-- `RegularOpenSet (ℕ → Bool)` is atomless. -/
theorem cantorRegularOpen_isAtomless :
    BooleanAlgebra.IsAtomless (RegularOpenSet (ℕ → Bool)) := by
  rw [BooleanAlgebra.isAtomless_iff]; intro U hU
  obtain ⟨ω, hω⟩ : (U : Set (ℕ → Bool)).Nonempty := by_contra fun hno ↦ hU.ne' <|
    SetLike.coe_injective ((Set.not_nonempty_iff_eq_empty.mp hno).trans regularOpenSet_coe_bot.symm)
  obtain ⟨s, u, hu, hsu⟩ := (isOpen_pi_iff.mp U.isOpen) ω hω
  obtain ⟨n, hns⟩ := Infinite.exists_notMem_finset s
  have hmem (v : Bool) : (fun i ↦ if i = n then v else ω i) ∈ (U : Set (ℕ → Bool)) := hsu <|
    Set.mem_pi.mpr fun i hi ↦ by
      have hne' : i ≠ n := fun h ↦ hns (h ▸ hi); simpa [hne'] using (hu i hi).2
  let C : TopologicalSpace.Clopens (ℕ → Bool) :=
    ⟨(fun x : ℕ → Bool ↦ x n) ⁻¹' {true},
      ⟨(isClosed_discrete ({true} : Set Bool)).preimage (continuous_apply n),
       (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply n)⟩⟩
  refine ⟨U ⊓ regularOpenSetOfClopen C, bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_,
    lt_of_le_of_ne inf_le_left fun heq ↦ ?_⟩
  · have hω₁ : (fun i ↦ if i = n then true else ω i) ∈
        ((U ⊓ regularOpenSetOfClopen C : RegularOpenSet (ℕ → Bool)) : Set (ℕ → Bool)) := by
      rw [regularOpenSet_coe_inf, coe_regularOpenSetOfClopen]
      exact ⟨hmem true, show (if n = n then true else ω n) = true by simp⟩
    rw [hbot, regularOpenSet_coe_bot] at hω₁; exact hω₁
  · have hω₀ := hmem false
    rw [← heq, regularOpenSet_coe_inf, coe_regularOpenSetOfClopen] at hω₀
    have hfalse : (if n = n then false else ω n) = true := hω₀.2; simp at hfalse

open Order.PriestleySikorski in
/-- Sharpness witness on `RegularOpenSet (ℕ → Bool)`: atomless and ccc, yet fails weak
$(\omega, \omega)$-distributivity and admits no strictly positive `SigmaAddMeasure`. -/
theorem cantorRegularOpen_sharpness_witness :
    BooleanAlgebra.IsAtomless (RegularOpenSet (ℕ → Bool)) ∧
      (∀ ⦃𝒜 : Set (RegularOpenSet (ℕ → Bool))⦄,
        (∀ a ∈ 𝒜, a ≠ ⊥) → 𝒜.Pairwise Disjoint → 𝒜.Countable) ∧
      ¬ IsWeaklyOmegaDistributive (RegularOpenSet (ℕ → Bool)) ∧
      IsEmpty {μ : SigmaAddMeasure (RegularOpenSet (ℕ → Bool)) // μ.IsStrictlyPositive} :=
  ⟨cantorRegularOpen_isAtomless, cantorRegularOpen_ccc,
    not_isWeaklyOmegaDistributive_cantorRegularOpen,
    isEmpty_strictlyPositive_sigmaAddMeasure_cantorRegularOpen⟩

/-- Strictly positive finitely additive measure on `BooleanAlgebra.FiniteCofiniteNat`. -/
@[expose] noncomputable def finiteCofiniteNatGeomAddMeasure :
    BooleanAlgebra.AddMeasure BooleanAlgebra.FiniteCofiniteNat :=
  BooleanAlgebra.AddMeasure.ofDisjoint (fun A ↦ setNatGeomSigmaAddMeasure (A : Set ℕ))
    (fun A ↦ setNatGeomSigmaAddMeasure.nonneg (A : Set ℕ)) fun {_ _} h ↦
      setNatGeomSigmaAddMeasure.map_sup_disjoint
        (Set.disjoint_iff_inter_eq_empty.mpr (congrArg SetLike.coe h.eq_bot))

/-- Sharpness witness on `BooleanAlgebra.FiniteCofiniteNat`: an infinite Boolean algebra admitting a
strictly positive finitely additive measure (hence ccc), yet failing
`BooleanAlgebra.IsSigmaComplete`. -/
theorem finiteCofiniteNat_sharpness_witness :
    Infinite BooleanAlgebra.FiniteCofiniteNat ∧
      IsStrictlyPositiveAddMeasure finiteCofiniteNatGeomAddMeasure ∧
      (∀ ⦃𝒜 : Set BooleanAlgebra.FiniteCofiniteNat⦄,
        (∀ a ∈ 𝒜, a ≠ ⊥) → 𝒜.Pairwise Disjoint → 𝒜.Countable) ∧
      ¬ BooleanAlgebra.IsSigmaComplete BooleanAlgebra.FiniteCofiniteNat :=
  have hsp : IsStrictlyPositiveAddMeasure finiteCofiniteNatGeomAddMeasure := fun _ hA ↦
    SetLike.coe_injective (setNatGeomSigmaAddMeasure_isStrictlyPositive hA)
  ⟨inferInstance, hsp, ccc_of_strictlyPositive_addMeasure finiteCofiniteNatGeomAddMeasure hsp,
    BooleanAlgebra.not_isSigmaComplete_finiteCofiniteNat⟩

end ConcreteWitnesses

end Order.GanterMeasureArguesian
