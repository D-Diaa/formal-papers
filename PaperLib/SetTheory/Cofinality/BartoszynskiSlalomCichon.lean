module

public import PaperLib.SetTheory.Cofinality.CichonHausdorffGap
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.AtTopBot.Defs

import PaperLib.MeasureTheory.Constructions.Basic
import PaperLib.SetTheory.Descriptive.BaireCantorEmbedding
import PaperLib.Topology.Instances.CantorSpace
import PaperLib.Topology.Instances.PuncturedCantor
import PaperLib.Topology.SelectionPrinciples.Bartoszynski
import PaperLib.Topology.SelectionPrinciples.ContinuumCardinals
import TauCeti.Topology.Baire.Perfect
import TauCeti.Topology.Instances.CantorSpace
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Encodable.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProductMeasure
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Bartoszyński's Slalom Characterization, Miller--Truss Theorem, and Cichoń's Diagram

Under standard Lean axioms, this module formalizes:
1. Slalom invariants `slalomAdd`, `slalomCof` and Galois--Tukey `h`-invariance.
2. Bartoszyński's theorem: `slalomAdd = add(𝒩)` and `slalomCof = cof(𝒩)`.
3. The Miller--Truss theorem: `add(ℳ) = min(𝔟, cov(ℳ))` and `cof(ℳ) = max(𝔡, non(ℳ))`.
4. Rothberger's dualities, Bartoszyński's Cichoń inequalities, and the complete 10-cardinal
   Cichoń diagram (`rothbergerFremlin_cichonCompleteTen_diagram`).
-/

public section

open Filter Set Cardinal MeasureTheory
open scoped Cardinal Topology ENNReal

namespace PaperLib.SetTheory.BartoszynskiWalksPcf

/-! ### Section 1: Slaloms and Galois--Tukey Invariance -/

/-- A sequence `S : ℕ → Finset ℕ` is an `h`-slalom if `(S n).card ≤ h n` for all `n`. -/
def IsSlalom (h : ℕ → ℕ) (S : ℕ → Finset ℕ) : Prop := ∀ n : ℕ, (S n).card ≤ h n
/-- Definitional unfolding of `IsSlalom`. -/
theorem isSlalom_def (h : ℕ → ℕ) (S : ℕ → Finset ℕ) :
    IsSlalom h S = (∀ n : ℕ, (S n).card ≤ h n) := by rfl
/-- Characterization of `IsSlalom`. -/
theorem isSlalom_iff {h : ℕ → ℕ} {S : ℕ → Finset ℕ} :
    IsSlalom h S ↔ ∀ n : ℕ, (S n).card ≤ h n := by rfl
/-- Upward monotonicity of `IsSlalom` in `h`. -/
theorem IsSlalom.mono {h₁ h₂ : ℕ → ℕ} {S : ℕ → Finset ℕ} (hS : IsSlalom h₁ S)
    (hle : ∀ n : ℕ, h₁ n ≤ h₂ n) : IsSlalom h₂ S := fun n ↦ (hS n).trans (hle n)
/-- The empty sequence is an `h`-slalom for every bound `h`. -/
@[simp] theorem isSlalom_empty (h : ℕ → ℕ) : IsSlalom h (fun _ ↦ ∅) :=
  fun n ↦ (Finset.card_empty (α := ℕ)).le.trans (Nat.zero_le (h n))
/-- `S : ℕ → Finset ℕ` captures `f : ℕ → ℕ` if `f n ∈ S n` eventually. -/
def SlalomCaptures (S : ℕ → Finset ℕ) (f : ℕ → ℕ) : Prop := ∀ᶠ n in atTop, f n ∈ S n
/-- Definitional unfolding of `SlalomCaptures`. -/
theorem slalomCaptures_def (S : ℕ → Finset ℕ) (f : ℕ → ℕ) :
    SlalomCaptures S f = (∀ᶠ n in atTop, f n ∈ S n) := by rfl
/-- Characterization of `SlalomCaptures`. -/
theorem slalomCaptures_iff {S : ℕ → Finset ℕ} {f : ℕ → ℕ} :
    SlalomCaptures S f ↔ ∀ᶠ n in atTop, f n ∈ S n := by rfl
/-- The singleton slalom `fun n ↦ {f n}` captures `f`. -/
@[simp] theorem slalomCaptures_singleton (f : ℕ → ℕ) : SlalomCaptures (fun n ↦ {f n}) f :=
  Eventually.of_forall fun n ↦ Finset.mem_singleton_self (f n)
/-- Minimum cardinality of a family `F ⊆ ℕ → ℕ` not captured by any `h`-slalom. -/
noncomputable def slalomAddOf (h : ℕ → ℕ) : Cardinal.{0} := sInf {#F | (F : Set (ℕ → ℕ))
  (_ : ¬ ∃ S : ℕ → Finset ℕ, IsSlalom h S ∧ ∀ f ∈ F, SlalomCaptures S f)}
/-- Definitional unfolding of `slalomAddOf`. -/
theorem slalomAddOf_def (h : ℕ → ℕ) : slalomAddOf h = sInf {#F | (F : Set (ℕ → ℕ))
    (_ : ¬ ∃ S : ℕ → Finset ℕ, IsSlalom h S ∧ ∀ f ∈ F, SlalomCaptures S f)} := by rfl
/-- Minimum cardinality of a family `𝒮` of `h`-slaloms capturing every `f : ℕ → ℕ`. -/
noncomputable def slalomCofOf (h : ℕ → ℕ) : Cardinal.{0} := sInf {#𝒮 | (𝒮 : Set (ℕ → Finset ℕ))
  (_ : (∀ S ∈ 𝒮, IsSlalom h S) ∧ ∀ f : ℕ → ℕ, ∃ S ∈ 𝒮, SlalomCaptures S f)}
/-- Definitional unfolding of `slalomCofOf`. -/
theorem slalomCofOf_def (h : ℕ → ℕ) : slalomCofOf h = sInf {#𝒮 | (𝒮 : Set (ℕ → Finset ℕ))
    (_ : (∀ S ∈ 𝒮, IsSlalom h S) ∧ ∀ f : ℕ → ℕ, ∃ S ∈ 𝒮, SlalomCaptures S f)} := by rfl
/-- Standard slalom additivity `slalomAdd = slalomAddOf (fun n ↦ n + 1)`. -/
noncomputable def slalomAdd : Cardinal.{0} := slalomAddOf (fun n ↦ n + 1)
/-- Definitional unfolding of `slalomAdd`. -/
theorem slalomAdd_def : slalomAdd = slalomAddOf (fun n ↦ n + 1) := by rfl
/-- Standard slalom cofinality `slalomCof = slalomCofOf (fun n ↦ n + 1)`. -/
noncomputable def slalomCof : Cardinal.{0} := slalomCofOf (fun n ↦ n + 1)
/-- Definitional unfolding of `slalomCof`. -/
theorem slalomCof_def : slalomCof = slalomCofOf (fun n ↦ n + 1) := by rfl
private lemma not_captured_univ (h : ℕ → ℕ) : ¬ ∃ S : ℕ → Finset ℕ,
    IsSlalom h S ∧ ∀ f ∈ (Set.univ : Set (ℕ → ℕ)), SlalomCaptures S f := by
  rintro ⟨S, _, hcap⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcap (fun n ↦ (S n).sup id + 1) (Set.mem_univ _))
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) (hN N le_rfl))
/-- Any family not captured by an `h`-slalom has size at least `slalomAddOf h`. -/
theorem slalomAddOf_le_of_not_captured {h : ℕ → ℕ} {F : Set (ℕ → ℕ)}
    (hF : ¬ ∃ S : ℕ → Finset ℕ, IsSlalom h S ∧ ∀ f ∈ F, SlalomCaptures S f) :
    slalomAddOf h ≤ #F := csInf_le (OrderBot.bddBelow _) ⟨F, hF, rfl⟩
/-- Attainment of `slalomAddOf h`. -/
theorem exists_not_captured_card_eq_slalomAddOf (h : ℕ → ℕ) : ∃ F : Set (ℕ → ℕ),
    (¬ ∃ S : ℕ → Finset ℕ, IsSlalom h S ∧ ∀ f ∈ F, SlalomCaptures S f) ∧ #F = slalomAddOf h :=
  let ⟨F, hF, hc⟩ := csInf_mem (s := {#F | (F : Set (ℕ → ℕ))
      (_ : ¬ ∃ S, IsSlalom h S ∧ ∀ f ∈ F, SlalomCaptures S f)})
    ⟨#(Set.univ : Set (ℕ → ℕ)), Set.univ, not_captured_univ h, rfl⟩; ⟨F, hF, hc⟩
/-- Threshold characterization of `slalomAddOf h`. -/
theorem lt_slalomAddOf_iff {h : ℕ → ℕ} {κ : Cardinal.{0}} : κ < slalomAddOf h ↔
    ∀ F : Set (ℕ → ℕ), #F ≤ κ →
      ∃ S : ℕ → Finset ℕ, IsSlalom h S ∧ ∀ f ∈ F, SlalomCaptures S f :=
  ⟨fun hlt _ hle ↦ by_contra fun hn ↦
      not_le_of_gt hlt ((slalomAddOf_le_of_not_captured hn).trans hle),
    fun hcap ↦ by_contra fun hle ↦ let ⟨F, hF, hc⟩ := exists_not_captured_card_eq_slalomAddOf h
      hF (hcap F (hc ▸ not_lt.mp hle))⟩
/-- Any family `F ⊆ ℕ → ℕ` with `#F < slalomAddOf h` is captured by some `h`-slalom. -/
theorem exists_slalom_capturing_of_card_lt {h : ℕ → ℕ} {F : Set (ℕ → ℕ)} (hF : #F < slalomAddOf h) :
    ∃ S : ℕ → Finset ℕ, IsSlalom h S ∧ ∀ f ∈ F, SlalomCaptures S f :=
  lt_slalomAddOf_iff.mp hF F le_rfl
/-- Any capturing family of `h`-slaloms has size at least `slalomCofOf h`. -/
theorem slalomCofOf_le_of_capturing {h : ℕ → ℕ} {𝒮 : Set (ℕ → Finset ℕ)}
    (hS : ∀ S ∈ 𝒮, IsSlalom h S) (hcap : ∀ f : ℕ → ℕ, ∃ S ∈ 𝒮, SlalomCaptures S f) :
    slalomCofOf h ≤ #𝒮 := csInf_le (OrderBot.bddBelow _) ⟨𝒮, ⟨hS, hcap⟩, rfl⟩
/-- Attainment of `slalomCofOf h` whenever `1 ≤ h n` eventually. -/
theorem exists_capturing_slalomFamily_card_eq {h : ℕ → ℕ} (hh : ∀ᶠ n in atTop, 1 ≤ h n) :
    ∃ 𝒮 : Set (ℕ → Finset ℕ), (∀ S ∈ 𝒮, IsSlalom h S) ∧
      (∀ f : ℕ → ℕ, ∃ S ∈ 𝒮, SlalomCaptures S f) ∧ #𝒮 = slalomCofOf h :=
  let ⟨N, hN⟩ := eventually_atTop.mp hh
  (csInf_mem (s := {#𝒮 | (𝒮 : Set (ℕ → Finset ℕ))
      (_ : (∀ S ∈ 𝒮, IsSlalom h S) ∧ ∀ f : ℕ → ℕ, ∃ S ∈ 𝒮, SlalomCaptures S f)})
    ⟨#{S | IsSlalom h S}, {S | IsSlalom h S}, ⟨fun _ hS ↦ hS, fun f ↦
      ⟨fun n ↦ if n < N then ∅ else {f n}, fun n ↦ by dsimp; split_ifs <;> simp_all,
        eventually_atTop.mpr ⟨N, fun n hn ↦ by simp [not_lt.mpr hn]⟩⟩⟩, rfl⟩).imp
    fun _ ⟨⟨hS, hcap⟩, hc⟩ ↦ ⟨hS, hcap, hc⟩
private def blockBounds (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0 | k + 1 => max (blockBounds h k + 1) (h (k + 1))
private lemma strictMono_blockBounds (h : ℕ → ℕ) : StrictMono (blockBounds h) :=
  strictMono_nat_of_lt_succ fun _ ↦ by dsimp [blockBounds]; omega
private noncomputable def intervalIdx (u : ℕ → ℕ) (hu : StrictMono u) (n : ℕ) : ℕ := by
  classical exact Nat.find (⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hu.id_le _)⟩ :
    ∃ r, n < u (r + 1))
private lemma intervalIdx_spec (u : ℕ → ℕ) (hu : StrictMono u) (hu0 : u 0 = 0) (n : ℕ) :
    u (intervalIdx u hu n) ≤ n ∧ n < u (intervalIdx u hu n + 1) := by
  classical have hex : ∃ r, n < u (r + 1) :=
    ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hu.id_le _)⟩
  refine ⟨?_, Nat.find_spec hex⟩; rcases eq_or_ne (intervalIdx u hu n) 0 with h0 | h0
  · rw [h0, hu0]; exact Nat.zero_le n
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero h0; have hr' : Nat.find hex = r + 1 := hr
    exact hr ▸ le_of_not_gt (Nat.find_min hex (hr'.symm ▸ Nat.lt_succ_self r))
private lemma intervalIdx_eq_of_mem {u : ℕ → ℕ} (hu : StrictMono u) (hu0 : u 0 = 0)
    {m n : ℕ} (h1 : u m ≤ n) (h2 : n < u (m + 1)) : intervalIdx u hu n = m := by
  have hs := intervalIdx_spec u hu hu0 n; rcases lt_trichotomy (intervalIdx u hu n) m with h | h | h
  exacts [absurd (lt_of_lt_of_le hs.2 (hu.monotone h)) (not_lt.mpr h1), h,
    absurd (lt_of_lt_of_le h2 (hu.monotone h)) (not_lt.mpr hs.1)]
private noncomputable def blockEncode (h : ℕ → ℕ) (f : ℕ → ℕ) (r : ℕ) : ℕ :=
  Encodable.encode (List.ofFn fun i : Fin (blockBounds h (r + 1) - blockBounds h r) ↦
    f (blockBounds h r + i.1))
private noncomputable def blockDecodeSlalom (h : ℕ → ℕ) (S : ℕ → Finset ℕ) (n : ℕ) : Finset ℕ := by
  classical exact let a := blockBounds h; let r := intervalIdx a (strictMono_blockBounds h) n
    if r = 0 then ∅ else (S r).image fun c ↦
      ((Encodable.decode (α := List ℕ) c).getD []).getD (n - a r) 0
private lemma isSlalom_blockDecodeSlalom {h : ℕ → ℕ} {S : ℕ → Finset ℕ} (hS : IsSlalom h S) :
    IsSlalom (fun n ↦ n + 1) (blockDecodeSlalom h S) := by
  classical intro n; dsimp only [blockDecodeSlalom]; split_ifs with hr0; · simp
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    exact Finset.card_image_le.trans ((hS _).trans ((hr ▸ le_max_right _ _ :
      h _ ≤ blockBounds h (intervalIdx (blockBounds h) (strictMono_blockBounds h) n)).trans
      ((intervalIdx_spec _ (strictMono_blockBounds h) rfl n).1.trans (Nat.le_succ n))))
private lemma captures_of_captures_blockEncode {h : ℕ → ℕ} {S : ℕ → Finset ℕ} {f : ℕ → ℕ}
    (hcap : SlalomCaptures S (blockEncode h f)) : SlalomCaptures (blockDecodeSlalom h S) f := by
  classical obtain ⟨R, hR⟩ := eventually_atTop.mp hcap
  let a := blockBounds h; refine eventually_atTop.mpr ⟨a (max R 1), fun n hn ↦ ?_⟩
  let r := intervalIdx a (strictMono_blockBounds h) n
  have ⟨h1, h2⟩ := intervalIdx_spec a (strictMono_blockBounds h) rfl n
  have hr : max R 1 ≤ r := Nat.le_of_not_lt fun hlt ↦
    not_lt_of_ge hn (h2.trans_le ((strictMono_blockBounds h).monotone hlt))
  dsimp only [blockDecodeSlalom]; rw [ite_eq_right_iff.mpr fun h0 ↦
    absurd h0 (Nat.pos_iff_ne_zero.mp ((le_max_right R 1).trans hr))]
  refine Finset.mem_image.mpr ⟨blockEncode h f r, hR r ((le_max_left R 1).trans hr), ?_⟩
  simp only [blockEncode, Encodable.encodek, Option.getD_some, List.getD, List.getElem?_ofFn]
  split_ifs with hlt <;> [exact congrArg f (by dsimp only [a, r] at h1 ⊢; omega);
    exact absurd (by dsimp only [a, r] at h1 h2 ⊢; omega) hlt]
/-- For any bound `h : ℕ → ℕ`, `slalomAddOf h ≤ slalomAdd`. -/
theorem slalomAddOf_le_slalomAdd (h : ℕ → ℕ) : slalomAddOf h ≤ slalomAdd :=
  let ⟨F, hF, hc⟩ := exists_not_captured_card_eq_slalomAddOf (fun n ↦ n + 1)
  (slalomAddOf_le_of_not_captured (h := h) (F := blockEncode h '' F) fun ⟨S, hS, hcap⟩ ↦
    hF ⟨blockDecodeSlalom h S, isSlalom_blockDecodeSlalom hS, fun f hf ↦
      captures_of_captures_blockEncode (hcap (blockEncode h f) ⟨f, hf, rfl⟩)⟩).trans
    (Cardinal.mk_image_le.trans hc.le)
/-- For any bound `h : ℕ → ℕ` eventually `≥ 1`, `slalomCof ≤ slalomCofOf h`. -/
theorem slalomCof_le_slalomCofOf {h : ℕ → ℕ} (hh : ∀ᶠ n in atTop, 1 ≤ h n) :
    slalomCof ≤ slalomCofOf h := let ⟨𝒮, h𝒮, hcap, hc⟩ := exists_capturing_slalomFamily_card_eq hh
  (slalomCofOf_le_of_capturing (𝒮 := blockDecodeSlalom h '' 𝒮)
    (fun _ ⟨S, hS, hE⟩ ↦ hE ▸ isSlalom_blockDecodeSlalom (h𝒮 S hS)) fun f ↦
      let ⟨S, hS, hSf⟩ := hcap (blockEncode h f)
      ⟨blockDecodeSlalom h S, ⟨S, hS, rfl⟩, captures_of_captures_blockEncode hSf⟩).trans
    (Cardinal.mk_image_le.trans hc.le)
/-- **Galois--Tukey `h`-invariance of slalom additivity**. -/
theorem slalomAddOf_eq_slalomAdd {h : ℕ → ℕ} (hh : ∀ n : ℕ, n + 1 ≤ h n) :
    slalomAddOf h = slalomAdd := let ⟨_, hF, hc⟩ := exists_not_captured_card_eq_slalomAddOf h
  le_antisymm (slalomAddOf_le_slalomAdd h)
    ((slalomAddOf_le_of_not_captured fun ⟨S, hS, hcap⟩ ↦ hF ⟨S, hS.mono hh, hcap⟩).trans hc.le)
/-- **Galois--Tukey `h`-invariance of slalom cofinality**. -/
theorem slalomCofOf_eq_slalomCof {h : ℕ → ℕ} (hh : ∀ n : ℕ, n + 1 ≤ h n) :
    slalomCofOf h = slalomCof :=
  let ⟨_, h𝒮, hcap, hc⟩ := exists_capturing_slalomFamily_card_eq (h := fun n ↦ n + 1)
    (Eventually.of_forall fun n ↦ Nat.le_add_left 1 n)
  le_antisymm ((slalomCofOf_le_of_capturing (fun S hS ↦ (h𝒮 S hS).mono hh) hcap).trans hc.le)
    (slalomCof_le_slalomCofOf (Eventually.of_forall fun n ↦ (Nat.le_add_left 1 n).trans (hh n)))
/-- Positive witness: `S n := Finset.range (n + 1)` captures every sequence eventually `≤ n`. -/
theorem isSlalom_range_succ_captures_le : IsSlalom (fun n ↦ n + 1) (fun n ↦ Finset.range (n + 1)) ∧
    ∀ f : ℕ → ℕ, (∀ᶠ n in atTop, f n ≤ n) → SlalomCaptures (fun n ↦ Finset.range (n + 1)) f :=
  ⟨fun _ ↦ by simp, fun _ hf ↦ hf.mono fun _ hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le hn)⟩
/-- Sharpness witness: no `k`-slalom captures all constant functions `fun _ ↦ m` (`m ≤ k`). -/
theorem not_captured_by_const_slalom (k : ℕ) : ¬ ∃ S : ℕ → Finset ℕ, IsSlalom (fun _ ↦ k) S ∧
    ∀ f ∈ {g : ℕ → ℕ | ∃ m ≤ k, g = fun _ ↦ m}, SlalomCaptures S f := by
  rintro ⟨S, hS, hcap⟩; obtain ⟨N, hN⟩ := (eventually_all.mpr fun m : Fin (k + 1) ↦
    hcap (fun _ ↦ m.1) ⟨m.1, Nat.lt_succ_iff.mp m.2, rfl⟩).exists
  exact Nat.not_le.mpr ((by simpa using Finset.card_le_card fun m hm ↦ hN ⟨m,
    Finset.mem_range.mp hm⟩ : k + 1 ≤ (S N).card)) (hS N)

/-! ### Section 2: Bartoszyński's Slalom Characterization of `add(𝒩)` and `cof(𝒩)` -/

private noncomputable def cantorBoolPMF : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞))
  (by rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])
private noncomputable def cantorMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ cantorBoolPMF.toMeasure
private lemma cantorMeasure_isProbability : IsProbabilityMeasure cantorMeasure := by
  rw [cantorMeasure]; infer_instance
private lemma cantorMeasure_outerRegular : cantorMeasure.OuterRegular :=
  have := cantorMeasure_isProbability
  (Measure.WeaklyRegular.of_pseudoMetrizableSpace_secondCountable_of_locallyFinite _).toOuterRegular
private lemma cantorMeasure_wordCylinder (w : List Bool) :
    cantorMeasure (PiNat.wordCylinder w) = (2⁻¹ : ℝ≥0∞) ^ w.length := by
  have := cantorMeasure_isProbability; rw [cantorMeasure, MeasureTheory.infinitePi_wordCylinder]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), cantorBoolPMF]
private lemma cantorMeasure_cyl (s : Finset ℕ) (g : ℕ → Bool) :
    cantorMeasure {x : ℕ → Bool | ∀ i ∈ s, x i = g i} = (2⁻¹ : ℝ≥0∞) ^ s.card := by
  rw [show {x : ℕ → Bool | ∀ i ∈ s, x i = g i} = Set.pi (s : Set ℕ) fun i ↦ {g i} by ext x; simp,
    cantorMeasure, Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton _]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), cantorBoolPMF]
private lemma cantorMeasure_singleton (α : ℕ → Bool) : cantorMeasure {α} = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt (a := (ε : ℝ≥0∞)) (by exact_mod_cast hε.ne')
  exact (zero_add (ε : ℝ≥0∞)).symm ▸ (measure_mono (t := PiNat.wordCylinder
    (List.ofFn fun i : Fin n ↦ α i)) fun x hx ↦ PiNat.mem_wordCylinder_iff.mpr fun _ _ ↦ by
      simp [Set.mem_singleton_iff.mp hx]).trans (by
    rw [cantorMeasure_wordCylinder, List.length_ofFn]; exact hn.le)
private noncomputable def binaryReal (x : ℕ → Bool) : ℝ :=
  Real.ofDigits (fun n ↦ if x n then (1 : Fin 2) else 0)
private lemma continuous_binaryReal : Continuous binaryReal := Real.continuous_ofDigits.comp
  (continuous_pi fun n ↦ (continuous_of_discreteTopology (f := fun b : Bool ↦
    if b then (1 : Fin 2) else 0)).comp (continuous_apply n))
private lemma binaryReal_mem_Icc (x : ℕ → Bool) : binaryReal x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
private lemma binaryReal_shift_decomp (x : ℕ → Bool) :
    binaryReal x = (if x 0 then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * binaryReal (PiNat.shift x) := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun n ↦ if x n then (1 : Fin 2) else 0) 1
  simp only [Finset.sum_range_one, Real.ofDigitsTerm, pow_one, Nat.cast_ofNat,
    binaryReal, PiNat.shift_apply] at h ⊢
  cases hx : x 0 <;> simp only [hx, Bool.false_eq_true, ↓reduceIte, Fin.val_zero, Fin.val_one,
    CharP.cast_eq_zero, zero_mul, Nat.cast_one, one_mul, zero_add, one_div] at h ⊢
  exacts [h, by rwa [pow_one] at h]
private lemma range_binaryReal_eq_Icc : range binaryReal = Icc (0 : ℝ) 1 := by
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact binaryReal_mem_Icc x) fun t ht ↦ ?_
  obtain ⟨d, _, rfl⟩ := Real.ofDigits_SurjOn (b := 2) (by decide) ht
  refine ⟨fun n ↦ decide (d n = 1), congrArg Real.ofDigits (funext fun n ↦ ?_)⟩
  rcases (by omega : d n = 0 ∨ d n = 1) with h | h <;> simp [h]
private noncomputable def wordPrefixSum (w : List Bool) : ℝ := ∑ i ∈ Finset.range w.length,
  (((if w.getD i false then (1 : Fin 2) else 0) : ℕ) : ℝ) * ((2 : ℝ) ^ (i + 1))⁻¹
private lemma binaryReal_mem_Icc_word (w : List Bool) {x : ℕ → Bool}
    (hx : x ∈ PiNat.wordCylinder w) :
    binaryReal x ∈ Icc (wordPrefixSum w) (wordPrefixSum w + (2⁻¹ : ℝ) ^ w.length) := by
  have hsum : ∑ i ∈ Finset.range w.length,
      Real.ofDigitsTerm (fun n ↦ if x n then (1 : Fin 2) else 0) i = wordPrefixSum w :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hil := Finset.mem_range.mp hi
      have hxi := PiNat.mem_wordCylinder_iff.mp hx i hil
      cases hwi : w[i] <;> simp [Real.ofDigitsTerm, List.getD, List.getElem?_eq_getElem hil, hxi,
        hwi]
  rw [binaryReal, Real.ofDigits_eq_sum_add_ofDigits _ w.length, hsum, inv_pow]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.ofDigits_nonneg _)),
    add_le_add_right (mul_le_of_le_one_right (by positivity) (Real.ofDigits_le_one _)) _⟩
private lemma cantorMeasure_shift_inter_head (b : Bool) {B : Set (ℕ → Bool)}
    (hB : MeasurableSet B) :
    cantorMeasure (PiNat.shift ⁻¹' B ∩ {x | x 0 = b}) = (2⁻¹ : ℝ≥0∞) * cantorMeasure B := by
  have := cantorMeasure_isProbability
  have hm : Measurable (PiNat.shift (α := Bool)) := PiNat.continuous_shift.measurable
  have hν : cantorMeasure = (2 : ℝ≥0∞) • ((cantorMeasure.restrict {x | x 0 = b}).map PiNat.shift) :=
    MeasureTheory.measure_ext_of_wordCylinder fun w ↦ by
      have hpre : PiNat.shift ⁻¹' PiNat.wordCylinder w ∩ {x : ℕ → Bool | x 0 = b} =
          PiNat.wordCylinder (b :: w) := ext fun x ↦ ⟨fun ⟨hx, hx0⟩ ↦
        PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ Nat.casesOn i (fun _ ↦ hx0)
          (fun j hj ↦ PiNat.mem_wordCylinder_iff.mp hx j (by simpa using hj)) hi,
        fun hx ↦ ⟨PiNat.mem_wordCylinder_iff.mpr fun j hj ↦ PiNat.mem_wordCylinder_iff.mp hx (j + 1)
          (by simpa using hj), PiNat.mem_wordCylinder_iff.mp hx 0 (by simp)⟩⟩
      rw [smul_apply, smul_eq_mul, Measure.map_apply hm (PiNat.measurableSet_wordCylinder w),
        Measure.restrict_apply (hm (PiNat.measurableSet_wordCylinder w)), hpre,
        cantorMeasure_wordCylinder, cantorMeasure_wordCylinder, List.length_cons, pow_succ',
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have he := congrArg (fun m : Measure (ℕ → Bool) ↦ (2⁻¹ : ℝ≥0∞) * m B) hν.symm
  rwa [smul_apply, smul_eq_mul, Measure.map_apply hm hB, Measure.restrict_apply (hm hB),
    ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at he
private lemma cantorMeasure_map_binaryReal_eq :
    cantorMeasure.map binaryReal = volume.restrict (Icc (0 : ℝ) 1) := by
  have := cantorMeasure_isProbability
  have : IsFiniteMeasure (cantorMeasure.map binaryReal) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply continuous_binaryReal.measurable measurableSet_Iic]
  let f (u : ℝ) := (cantorMeasure (binaryReal ⁻¹' Iic u)).toReal
  let g (u : ℝ) := ((volume.restrict (Icc (0 : ℝ) 1)) (Iic u)).toReal
  have hg (u : ℝ) : g u = max (min u 1) 0 := by
    dsimp only [g]; rw [Measure.restrict_apply' measurableSet_Icc,
      show Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 (min u 1) by ext; simp [le_min_iff, and_left_comm],
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal']
  have hf0 : ∀ u < 0, f u = 0 := fun u hu ↦ by
    dsimp only [f]; rw [show binaryReal ⁻¹' Iic u = ∅ from eq_empty_iff_forall_notMem.mpr fun x h ↦
      not_le_of_gt hu ((binaryReal_mem_Icc x).1.trans h)]; simp
  have hf1 : ∀ u, 1 ≤ u → f u = 1 := fun u hu ↦ by
    dsimp only [f]; rw [show binaryReal ⁻¹' Iic u = Set.univ from
      eq_univ_of_forall fun x ↦ (binaryReal_mem_Icc x).2.trans hu]; simp
  have hrec (u : ℝ) : f u = (1 / 2 : ℝ) * f (2 * u) + (1 / 2 : ℝ) * f (2 * u - 1) := by
    have hm (v : ℝ) : MeasurableSet (binaryReal ⁻¹' Iic v) :=
      continuous_binaryReal.measurable measurableSet_Iic
    have hsplit : binaryReal ⁻¹' Iic u =
        (PiNat.shift ⁻¹' (binaryReal ⁻¹' Iic (2 * u)) ∩ {x : ℕ → Bool | x 0 = false}) ∪
        (PiNat.shift ⁻¹' (binaryReal ⁻¹' Iic (2 * u - 1)) ∩ {x : ℕ → Bool | x 0 = true}) := by
      ext x; simp only [mem_union, mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq]
      rw [binaryReal_shift_decomp]; rcases x 0 with _ | _ <;>
        simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, zero_add, and_true,
          and_false, or_false, false_or] <;> exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hdisj : Disjoint (PiNat.shift ⁻¹' (binaryReal ⁻¹' Iic (2 * u)) ∩ {x | x 0 = false})
        (PiNat.shift ⁻¹' (binaryReal ⁻¹' Iic (2 * u - 1)) ∩ {x | x 0 = true}) :=
      Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Bool.false_ne_true (h1.symm.trans h2)
    have hval := congrArg ENNReal.toReal (by
      rw [hsplit, measure_union hdisj ((measurableSet_preimage PiNat.continuous_shift.measurable
          (hm _)).inter ((measurable_pi_apply 0) (measurableSet_singleton _))),
        cantorMeasure_shift_inter_head false (hm _), cantorMeasure_shift_inter_head true (hm _)] :
      cantorMeasure (binaryReal ⁻¹' Iic u) = (2⁻¹ : ℝ≥0∞) * cantorMeasure (binaryReal ⁻¹' Iic
        (2 * u)) + (2⁻¹ : ℝ≥0∞) * cantorMeasure (binaryReal ⁻¹' Iic (2 * u - 1)))
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hval; simpa [f] using hval
  have hdiff (n : ℕ) : ∀ u : ℝ, |f u - g u| ≤ (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero =>
      intro u
      have : f u ≤ 1 := by simpa [f] using (ENNReal.toReal_le_toReal (measure_ne_top _ _)
        ENNReal.one_ne_top).mpr ((measure_mono (subset_univ _)).trans_eq measure_univ)
      have : 0 ≤ g u ∧ g u ≤ 1 := hg u ▸ ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
      have : 0 ≤ f u := ENNReal.toReal_nonneg
      rw [pow_zero]; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    | succ n ih =>
      intro u; rw [hrec u, pow_succ']; rcases lt_or_ge u (1 / 2) with h | h
      · rw [hf0 (2 * u - 1) (by linarith), mul_zero, add_zero, show (1 / 2 : ℝ) * f (2 * u) - g u =
            (1 / 2 : ℝ) * (f (2 * u) - g (2 * u)) by
            simp only [hg, max_def, min_def]; split_ifs <;> linarith,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left (ih (2 * u)) (by norm_num)
      · rw [hf1 (2 * u) (by linarith), mul_one, show 1 / 2 + (1 / 2 : ℝ) * f (2 * u - 1) - g u =
            (1 / 2 : ℝ) * (f (2 * u - 1) - g (2 * u - 1)) by
            simp only [hg, max_def, min_def]; split_ifs <;> linarith,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact mul_le_mul_of_nonneg_left (ih (2 * u - 1)) (by norm_num)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) fun n ↦ hdiff n t)
      (abs_nonneg _))))
private lemma cantor_clopen_cover_of_null {N : Set (ℕ → Bool)} (hN : cantorMeasure N = 0) :
    ∃ C : ℕ → Finset (List Bool),
      (∀ n : ℕ, (∑ w ∈ C n, (2⁻¹ : ℝ≥0∞) ^ w.length) ≤ (2⁻¹ : ℝ≥0∞) ^ (2 * n)) ∧
      N ⊆ ⋂ m : ℕ, ⋃ n ≥ m, ⋃ w ∈ C n, PiNat.wordCylinder w := by
  classical
  have := cantorMeasure_outerRegular
  choose U hNU hUopen hUmeas using fun r : ℕ ↦ Set.exists_isOpen_lt_of_lt N
    ((2⁻¹ : ℝ≥0∞) ^ (r + 2)) (hN.symm ▸ ENNReal.pow_pos (by norm_num) _)
  let M (r : ℕ) := {w : List Bool | PiNat.wordCylinder w ⊆ U r ∧
    ∀ k < w.length, ¬ PiNat.wordCylinder (w.take k) ⊆ U r}
  have hU_cov (r : ℕ) : U r = ⋃ w : M r, PiNat.wordCylinder w.1 := ext fun x ↦ ⟨fun hx ↦ by
    have hL := PiNat.exists_prefix_wordCylinder_subset_of_isOpen (hUopen r) hx
    let w₀ := List.ofFn fun i : Fin (Nat.find hL) ↦ x i
    exact mem_iUnion.mpr ⟨⟨w₀, Nat.find_spec hL, fun k hk hsub ↦ Nat.find_min hL (by simpa [w₀]
      using hk) ((List.ext_getElem (by simp [w₀, (by simpa [w₀] using hk :
        k < Nat.find hL).le]) fun _ _ _ ↦ by simp [w₀] :
        w₀.take k = List.ofFn fun i : Fin k ↦ x i) ▸ hsub)⟩,
      PiNat.mem_wordCylinder_iff.mpr fun _ _ ↦ by simp [w₀]⟩,
    fun hx ↦ (mem_iUnion.mp hx).choose.2.1 (mem_iUnion.mp hx).choose_spec⟩
  have hM_sub {r} {a b : M r} (hp : a.1 <+: b.1) : a = b :=
    (eq_or_lt_of_le hp.length_le).elim (fun hl ↦ Subtype.ext (hp.eq_of_length hl)) fun hl ↦
      False.elim ((b.2.2 a.1.length hl) ((List.ext_getElem (by simp [hl.le]) fun _ _ h2 ↦ by
        rw [List.getElem_take]; exact (hp.getElem h2).symm : b.1.take a.1.length =
          a.1).symm ▸ a.2.1))
  have hM_tsum (r : ℕ) : (∑' w : M r, (2⁻¹ : ℝ≥0∞) ^ w.1.length) ≤ (2⁻¹ : ℝ≥0∞) ^ (r + 2) := by
    have hm : cantorMeasure (U r) = ∑' w : M r, cantorMeasure (PiNat.wordCylinder w.1) := by
      rw [hU_cov r]; exact measure_iUnion (fun _ _ hne ↦ by
        rw [Function.onFun, PiNat.disjoint_wordCylinder_iff]
        rintro (h | h); exacts [hne (hM_sub h), hne (hM_sub h).symm])
        fun _ ↦ PiNat.measurableSet_wordCylinder _
    simp_rw [cantorMeasure_wordCylinder] at hm; exact hm ▸ (hUmeas r).le
  obtain ⟨φ, hφ_inj⟩ := Countable.exists_injective_nat ((r : ℕ) × M r)
  let wOf (m : ℕ) : List Bool := if hm : m ∈ Set.range φ then hm.choose.2.1 else []
  let g (m : ℕ) : ℝ≥0∞ := if m ∈ Set.range φ then (2⁻¹ : ℝ≥0∞) ^ (wOf m).length else 0
  have hwOf (p : (r : ℕ) × M r) : wOf (φ p) = p.2.1 := by
    dsimp only [wOf]; split_ifs with h1 <;> [exact congrArg (fun q : (r : ℕ) × M r ↦ q.2.1)
      (hφ_inj h1.choose_spec); exact absurd ⟨p, rfl⟩ h1]
  have hg_tsum : ∑' m : ℕ, g m ≤ 2⁻¹ := by
    rw [← hφ_inj.tsum_eq fun m hm ↦ by_contra fun hn ↦ Function.mem_support.mp hm
      (by dsimp only [g]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hn)]
    simp_rw [show ∀ p, g (φ p) = (2⁻¹ : ℝ≥0∞) ^ p.2.1.length from fun p ↦ by
      dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨p, rfl⟩ h, hwOf p], tsum_sigma']
    exact (tsum_le_tsum hM_tsum).trans ((tsum_congr fun r ↦ show (2⁻¹ : ℝ≥0∞) ^ (r + 2) =
      (2⁻¹ : ℝ≥0∞) ^ 2 * (2⁻¹ : ℝ≥0∞) ^ r by ring).trans (by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, sq, mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one])).le
  choose tail htail using fun n : ℕ ↦ ((ENNReal.tendsto_atTop_zero.mp (ENNReal.tendsto_sum_nat_add
    g (ne_top_of_le_ne_top (by norm_num) hg_tsum))) ((2⁻¹ : ℝ≥0∞) ^ (2 * n))
    (ENNReal.pow_pos (by norm_num) (2 * n))).imp fun _ h ↦ h _ le_rfl
  let K : ℕ → ℕ := Nat.rec 0 fun n Kn ↦ max (Kn + 1) (tail (n + 1))
  have hK : StrictMono K :=
    strictMono_nat_of_lt_succ fun _ ↦ (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  refine ⟨fun n ↦ ((Finset.Ico (K n) (K (n + 1))).filter (· ∈ Set.range φ)).image wOf,
    fun n ↦ (Finset.sum_image_le_of_nonneg fun _ _ ↦ bot_le).trans ((Finset.sum_congr rfl
      fun m hm ↦ show (2⁻¹ : ℝ≥0∞) ^ (wOf m).length = g m by
        dsimp only [g]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hm).2 h]).trans_le
      ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_)),
    fun x hx ↦ mem_iInter.mpr fun m₀ ↦ ?_⟩
  · rcases n with _ | n; · exact (sum_le_tsum _).trans (hg_tsum.trans (by norm_num))
    exact ((Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (le_max_right _ _))).trans_eq
      (Finset.sum_Ico_eq_sum_range _ _ _)).trans ((sum_le_tsum (f := fun i ↦ g (tail (n + 1) + i))
        _).trans (by simpa [add_comm] using htail (n + 1)))
  · choose wr hwr_x using fun r : ℕ ↦ mem_iUnion.mp (hU_cov r ▸ hNU r hx)
    obtain ⟨_, ⟨r, rfl⟩, hr_ge⟩ := (Set.infinite_range_of_injective (fun _ _ h ↦ by
      have := hφ_inj h; injection this : Function.Injective fun r ↦ φ ⟨r, wr r⟩)).exists_gt (K m₀)
    have hsp := intervalIdx_spec K hK rfl (φ ⟨r, wr r⟩)
    exact mem_iUnion₂.mpr ⟨_, Nat.le_of_not_lt fun hlt ↦ not_lt_of_ge hr_ge.le
      (hsp.2.trans_le (hK.monotone hlt)), mem_iUnion₂.mpr ⟨(wr r).1, Finset.mem_image.mpr
        ⟨φ ⟨r, wr r⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hsp, ⟨⟨r, wr r⟩, rfl⟩⟩,
          hwOf _⟩, hwr_x r⟩⟩
private lemma measure_iUnion_ge_inv_two_pow_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A : ℕ → Set α) (hA : ∀ n : ℕ, μ (A n) ≤ (2⁻¹ : ℝ≥0∞) ^ n) :
    μ (⋂ m : ℕ, ⋃ n ≥ m, A n) = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  obtain ⟨m, hm⟩ := ENNReal.exists_inv_two_pow_lt (a := (ε : ℝ≥0∞)) (by exact_mod_cast hε.ne')
  have hu : (⋃ n ≥ m + 1, A n) = ⋃ k : ℕ, A (m + 1 + k) := by
    ext _; simp only [mem_iUnion, exists_prop, le_iff_exists_add]
    exact ⟨fun ⟨_, ⟨k, rfl⟩, ha⟩ ↦ ⟨k, ha⟩, fun ⟨k, hk⟩ ↦ ⟨_, ⟨k, rfl⟩, hk⟩⟩
  calc μ (⋂ m' : ℕ, ⋃ n ≥ m', A n) ≤ μ (⋃ n ≥ m + 1, A n) := measure_mono (iInter_subset _ (m + 1))
    _ ≤ ∑' k : ℕ, μ (A (m + 1 + k)) := hu ▸ measure_iUnion_le _
    _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + 1 + k) := tsum_le_tsum fun k ↦ hA _
    _ = (2⁻¹ : ℝ≥0∞) ^ m := by simp_rw [pow_add, ENNReal.tsum_mul_left,
        ENNReal.tsum_geometric_two]; rw [pow_one, mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    _ ≤ 0 + ε := by rw [zero_add]; exact hm.le
private lemma cantorMeasure_preimage_binaryReal_eq_zero {A : Set ℝ} (hA : volume A = 0) :
    cantorMeasure (binaryReal ⁻¹' A) = 0 := by
  obtain ⟨E, hAE, hEm, hE0⟩ := exists_measurable_superset_of_null hA
  have hE0' : (volume.restrict (Icc (0 : ℝ) 1)) E = 0 := by
    rw [Measure.restrict_apply' measurableSet_Icc]; exact measure_mono_null inter_subset_left hE0
  rw [← cantorMeasure_map_binaryReal_eq, Measure.map_apply continuous_binaryReal.measurable hEm]
    at hE0'
  exact measure_mono_null (preimage_mono hAE) hE0'
private lemma volume_image_binaryReal_eq_zero {B : Set (ℕ → Bool)} (hB : cantorMeasure B = 0) :
    volume (binaryReal '' B) = 0 := by
  obtain ⟨C, hC_sum, hBC⟩ := cantor_clopen_cover_of_null hB
  refine measure_mono_null (t := ⋂ m : ℕ, ⋃ n ≥ m, ⋃ w ∈ C n,
      Icc (wordPrefixSum w) (wordPrefixSum w + (2⁻¹ : ℝ) ^ w.length))
    (fun _ ⟨x, hxB, hy⟩ ↦ hy ▸ mem_iInter.mpr fun m ↦ by
      obtain ⟨n, hn, w, hwC, hxw⟩ := by simpa using mem_iInter.mp (hBC hxB) m
      exact mem_iUnion₂.mpr ⟨n, hn, mem_iUnion₂.mpr ⟨w, hwC, binaryReal_mem_Icc_word w hxw⟩⟩)
    (measure_iUnion_ge_inv_two_pow_le volume _ fun n ↦
      (measure_biUnion_finset_le (C n) _).trans ((Finset.sum_congr rfl fun w _ ↦ by
        rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]).trans_le
        ((hC_sum n).trans (by
          rw [two_mul, pow_add]
          exact mul_le_of_le_one_left bot_le (pow_le_one' (by norm_num) _)))))
private noncomputable def cantorAddNull : Cardinal.{0} := sInf {κ : Cardinal.{0} |
  ∃ 𝒜 : Set (Set (ℕ → Bool)), (∀ A ∈ 𝒜, cantorMeasure A = 0) ∧ cantorMeasure (⋃₀ 𝒜) ≠ 0 ∧ #𝒜 = κ}
private noncomputable def cantorNonNull : Cardinal.{0} := sInf {κ : Cardinal.{0} |
  ∃ S : Set (ℕ → Bool), cantorMeasure S ≠ 0 ∧ #S = κ}
private noncomputable def cantorCovNull : Cardinal.{0} := sInf {κ : Cardinal.{0} |
  ∃ 𝒜 : Set (Set (ℕ → Bool)), (∀ A ∈ 𝒜, cantorMeasure A = 0) ∧ ⋃₀ 𝒜 = Set.univ ∧ #𝒜 = κ}
private noncomputable def cantorCofNull : Cardinal.{0} := sInf {κ : Cardinal.{0} |
  ∃ 𝒜 : Set (Set (ℕ → Bool)), (∀ A ∈ 𝒜, cantorMeasure A = 0) ∧
    (∀ B : Set (ℕ → Bool), cantorMeasure B = 0 → ∃ C ∈ 𝒜, B ⊆ C) ∧ #𝒜 = κ}
private noncomputable def shiftCover (B : Set (ℕ → Bool)) : Set ℝ :=
  ⋃ z : ℤ, (fun x : ℝ ↦ x - (z : ℝ)) ⁻¹' (binaryReal '' B)
private lemma volume_shiftCover_eq_zero {B : Set (ℕ → Bool)} (hB : cantorMeasure B = 0) :
    volume (shiftCover B) = 0 := measure_iUnion_null fun z ↦ by
  rw [show (fun x : ℝ ↦ x - (z : ℝ)) ⁻¹' (binaryReal '' B) =
    (fun x : ℝ ↦ x + (-(z : ℝ))) ⁻¹' (binaryReal '' B) by ext x; simp [sub_eq_add_neg],
    measure_preimage_add_right]; exact volume_image_binaryReal_eq_zero hB
private noncomputable def realToCantorNull (A : Set ℝ) : Set (ℕ → Bool) :=
  ⋃ z : ℤ, binaryReal ⁻¹' ((fun y : ℝ ↦ y + (z : ℝ)) ⁻¹' A)
private lemma cantorMeasure_realToCantorNull_eq_zero {A : Set ℝ} (hA : volume A = 0) :
    cantorMeasure (realToCantorNull A) = 0 := measure_iUnion_null fun _ ↦
  cantorMeasure_preimage_binaryReal_eq_zero ((measure_preimage_add_right _ _ _).trans hA)
private lemma subset_shiftCover_of_realToCantorNull_subset {A : Set ℝ} {B : Set (ℕ → Bool)}
    (h : realToCantorNull A ⊆ B) : A ⊆ shiftCover B := fun x _ ↦
  let ⟨α, hα⟩ := range_binaryReal_eq_Icc.symm.subset ⟨sub_nonneg.mpr (Int.floor_le x),
    sub_le_iff_le_add.mpr (by linarith [Int.lt_floor_add_one x])⟩
  mem_iUnion.mpr ⟨⌊x⌋, mem_preimage.mpr ⟨α, h (mem_iUnion.mpr ⟨⌊x⌋,
    show binaryReal α + (⌊x⌋ : ℝ) ∈ A by rwa [hα, sub_add_cancel]⟩), hα⟩⟩
private lemma cantorNull_nonempty : {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set (ℕ → Bool)),
    (∀ A ∈ 𝒜, cantorMeasure A = 0) ∧ cantorMeasure (⋃₀ 𝒜) ≠ 0 ∧ #𝒜 = κ}.Nonempty :=
  have := cantorMeasure_isProbability
  ⟨#{B : Set (ℕ → Bool) | cantorMeasure B = 0}, {B | cantorMeasure B = 0}, fun _ h ↦ h, fun h0 ↦
    one_ne_zero (by rw [← measure_univ (μ := cantorMeasure), ← (eq_univ_iff_forall.mpr fun α ↦
      ⟨{α}, cantorMeasure_singleton α, rfl⟩ : ⋃₀ {B : Set (ℕ → Bool) | cantorMeasure B = 0} =
        Set.univ)]; exact h0), rfl⟩
private lemma cantorNonNull_nonempty :
    {κ : Cardinal.{0} | ∃ S : Set (ℕ → Bool), cantorMeasure S ≠ 0 ∧ #S = κ}.Nonempty :=
  have := cantorMeasure_isProbability; ⟨#(Set.univ : Set (ℕ → Bool)), Set.univ, by simp, rfl⟩
private lemma addNull_eq_cantor : Cichon.Lebesgue.addNull = cantorAddNull := by
  refine le_antisymm ?_ ?_
  · rw [cantorAddNull]; refine le_csInf cantorNull_nonempty ?_; rintro _ ⟨ℬ, hℬ, hneB, rfl⟩
    rw [Cichon.Lebesgue.addNull_def]
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨(fun B ↦ binaryReal '' B) '' ℬ,
      fun _ ⟨B, hB, hE⟩ ↦ hE ▸ Cichon.Lebesgue.mem_nullIdeal_iff.mpr
        (volume_image_binaryReal_eq_zero (hℬ B hB)), fun h0 ↦ hneB (measure_mono_null
        (t := binaryReal ⁻¹' ⋃₀ ((fun B ↦ binaryReal '' B) '' ℬ)) (fun α hα ↦
          let ⟨B, hB, hαB⟩ := mem_sUnion.mp hα; mem_sUnion.mpr ⟨binaryReal '' B, ⟨B, hB, rfl⟩,
            ⟨α, hαB, rfl⟩⟩) (cantorMeasure_preimage_binaryReal_eq_zero
          (Cichon.Lebesgue.mem_nullIdeal_iff.mp h0))), rfl⟩) Cardinal.mk_image_le
  · obtain ⟨𝒜, h𝒜, h𝒜_not, hc⟩ := csInf_mem (nonempty_iff_ne_empty.mpr fun he ↦
      (Cardinal.aleph_pos 1).not_ge ((by rw [Cichon.Lebesgue.addNull_def, he,
        Cardinal.sInf_empty] : Cichon.Lebesgue.addNull = 0) ▸
        Cichon.Lebesgue.aleph_one_le_addNull) :
      {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set ℝ), (∀ A ∈ 𝒜, A ∈ Cichon.Lebesgue.nullIdeal) ∧
        ⋃₀ 𝒜 ∉ Cichon.Lebesgue.nullIdeal ∧ #𝒜 = κ}.Nonempty)
    rw [← Cichon.Lebesgue.addNull_def] at hc
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨realToCantorNull '' 𝒜, fun _ ⟨A, hA, hE⟩ ↦ hE ▸
      cantorMeasure_realToCantorNull_eq_zero (Cichon.Lebesgue.mem_nullIdeal_iff.mp (h𝒜 A hA)),
      fun h0 ↦ h𝒜_not (Cichon.Lebesgue.mem_nullIdeal_iff.mpr (measure_mono_null
        (subset_shiftCover_of_realToCantorNull_subset (B := ⋃₀ (realToCantorNull '' 𝒜)) fun _ hα ↦
          let ⟨z, hz⟩ := mem_iUnion.mp hα; let ⟨A, hA, hxA⟩ := mem_sUnion.mp hz
          mem_sUnion.mpr ⟨realToCantorNull A, ⟨A, hA, rfl⟩, mem_iUnion.mpr ⟨z, hxA⟩⟩)
        (volume_shiftCover_eq_zero h0))), rfl⟩) (Cardinal.mk_image_le.trans hc.le)
private lemma cofNull_eq_cantor : Cichon.Lebesgue.cofNull = cantorCofNull := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℬ, hℬ, hcof, hc⟩ := csInf_mem (⟨#{B | cantorMeasure B = 0}, {B | cantorMeasure B = 0},
      fun _ h ↦ h, fun B hB ↦ ⟨B, hB, .rfl⟩, rfl⟩ : {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set (ℕ → Bool)),
      (∀ A ∈ 𝒜, cantorMeasure A = 0) ∧ (∀ B, cantorMeasure B = 0 →
        ∃ C ∈ 𝒜, B ⊆ C) ∧ #𝒜 = κ}.Nonempty)
    rw [← cantorCofNull] at hc; rw [Cichon.Lebesgue.cofNull_def]
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨shiftCover '' ℬ, fun _ ⟨B, hB, hE⟩ ↦ hE ▸
        Cichon.Lebesgue.mem_nullIdeal_iff.mpr (volume_shiftCover_eq_zero (hℬ B hB)), fun A hA ↦
        let ⟨B, hB, hsub⟩ := hcof (realToCantorNull A) (cantorMeasure_realToCantorNull_eq_zero
          (Cichon.Lebesgue.mem_nullIdeal_iff.mp hA))
        ⟨shiftCover B, ⟨B, hB, rfl⟩, subset_shiftCover_of_realToCantorNull_subset hsub⟩, rfl⟩)
      (Cardinal.mk_image_le.trans hc.le)
  · obtain ⟨𝒜, h𝒜, hcof, hc⟩ := csInf_mem (nonempty_iff_ne_empty.mpr fun he ↦
      (Cardinal.aleph_pos 1).not_ge ((by rw [Cichon.Lebesgue.cofNull_def, he,
        Cardinal.sInf_empty] : Cichon.Lebesgue.cofNull = 0) ▸
        Cichon.Lebesgue.aleph_one_le_addNull.trans
          (Cichon.Lebesgue.addNull_le_covNull.trans Cichon.Lebesgue.covNull_le_cofNull)) :
      {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set ℝ), (∀ A ∈ 𝒜, A ∈ Cichon.Lebesgue.nullIdeal) ∧
        (∀ A ∈ Cichon.Lebesgue.nullIdeal, ∃ B ∈ 𝒜, A ⊆ B) ∧ #𝒜 = κ}.Nonempty)
    rw [← Cichon.Lebesgue.cofNull_def] at hc
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨(fun A ↦ binaryReal ⁻¹' A) '' 𝒜,
      fun _ ⟨A, hA, hE⟩ ↦ hE ▸ cantorMeasure_preimage_binaryReal_eq_zero
        (Cichon.Lebesgue.mem_nullIdeal_iff.mp (h𝒜 A hA)), fun B hB ↦
        let ⟨A, hA, hsub⟩ := hcof (binaryReal '' B)
          (Cichon.Lebesgue.mem_nullIdeal_iff.mpr (volume_image_binaryReal_eq_zero hB))
        ⟨binaryReal ⁻¹' A, ⟨A, hA, rfl⟩, fun α hα ↦ hsub ⟨α, hα, rfl⟩⟩, rfl⟩)
      (Cardinal.mk_image_le.trans hc.le)
private lemma covNull_le_cantor : Cichon.Lebesgue.covNull ≤ cantorCovNull := by
  obtain ⟨ℬ, hℬ, hcov, hc⟩ := csInf_mem (⟨#(Set.range fun x : ℕ → Bool ↦ ({x} : Set _)),
      Set.range fun x : ℕ → Bool ↦ ({x} : Set _), fun _ ⟨_, h⟩ ↦ h ▸ cantorMeasure_singleton _,
      eq_univ_iff_forall.mpr fun x ↦ ⟨{x}, ⟨x, rfl⟩, rfl⟩, rfl⟩ : {κ : Cardinal.{0} |
      ∃ 𝒜 : Set (Set (ℕ → Bool)), (∀ A ∈ 𝒜, cantorMeasure A = 0) ∧ ⋃₀ 𝒜 = Set.univ ∧
        #𝒜 = κ}.Nonempty)
  rw [← cantorCovNull] at hc; rw [Cichon.Lebesgue.covNull_def]
  exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨shiftCover '' ℬ, fun _ ⟨B, hB, hE⟩ ↦ hE ▸
    Cichon.Lebesgue.mem_nullIdeal_iff.mpr (volume_shiftCover_eq_zero (hℬ B hB)),
    eq_univ_iff_forall.mpr fun x ↦
      let ⟨α, hα⟩ := range_binaryReal_eq_Icc.symm.subset ⟨sub_nonneg.mpr (Int.floor_le x),
        sub_le_iff_le_add.mpr (by linarith [Int.lt_floor_add_one x])⟩
      let ⟨B, hB, hαB⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ α)
      mem_sUnion.mpr ⟨shiftCover B, ⟨B, hB, rfl⟩, mem_iUnion.mpr ⟨⌊x⌋, mem_preimage.mpr ⟨α, hαB,
        hα⟩⟩⟩, rfl⟩) (Cardinal.mk_image_le.trans hc.le)
private lemma cantorNonNull_le_nonNull : cantorNonNull ≤ Cardinal.lebesgueNonNullNumber := by
  obtain ⟨T, hTne, hcard⟩ := (volume : Measure ℝ).exists_measure_ne_zero_card_eq_nonNullNumber
    fun h0 ↦ by have hI : volume (Icc (0 : ℝ) 1) = 0 := measure_mono_null (subset_univ _) h0
                rw [Real.volume_Icc] at hI; norm_num at hI
  obtain ⟨z, hz⟩ : ∃ z : ℤ, volume (T ∩ Icc (z : ℝ) ((z : ℝ) + 1)) ≠ 0 := by
    by_contra! hall; exact hTne (measure_mono_null (t := ⋃ z : ℤ, T ∩ Icc (z : ℝ) ((z : ℝ) + 1))
      (fun x hx ↦ mem_iUnion.mpr ⟨⌊x⌋, hx, Int.floor_le x, (Int.lt_floor_add_one x).le⟩)
      (measure_iUnion_null hall))
  let T₀ : Set ℝ := (fun y : ℝ ↦ y + (z : ℝ)) ⁻¹' T ∩ Icc (0 : ℝ) 1
  have hT₀_ne : volume T₀ ≠ 0 := fun h0 ↦ hz (measure_mono_null
    (fun x ⟨hxT, hzx, hx1⟩ ↦ ⟨by simpa using hxT, by linarith, by linarith⟩ :
      T ∩ Icc (z : ℝ) ((z : ℝ) + 1) ⊆ (fun x : ℝ ↦ x + (-(z : ℝ))) ⁻¹' T₀)
    ((measure_preimage_add_right _ _ _).trans h0))
  have hT₀_le : #T₀ ≤ #T := Cardinal.mk_le_of_injective
    (f := fun y : T₀ ↦ (⟨y.1 + (z : ℝ), y.2.1⟩ : T)) fun _ _ h ↦
      Subtype.ext (by have := congrArg Subtype.val h; dsimp only at this; linarith)
  choose sec hsec using fun y : T₀ ↦ range_binaryReal_eq_Icc ▸ y.2.2
  have hSne : cantorMeasure (Set.range sec) ≠ 0 := fun h0 ↦ hT₀_ne ((by
    ext y; exact ⟨fun ⟨_, ⟨a, rfl⟩, hy⟩ ↦ hy ▸ (hsec a).symm ▸ a.2,
      fun hy ↦ ⟨sec ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, hsec ⟨y, hy⟩⟩⟩ :
    binaryReal '' Set.range sec = T₀) ▸ volume_image_binaryReal_eq_zero h0)
  exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨Set.range sec, hSne, rfl⟩)
    (Cardinal.mk_range_le.trans (hT₀_le.trans hcard.le))
private lemma exists_clopenEnum (n : ℕ) : ∃ e : ℕ → Finset (List Bool),
    (∀ k, (∑ w ∈ e k, (2⁻¹ : ℝ≥0∞) ^ w.length) ≤ (2⁻¹ : ℝ≥0∞) ^ (2 * n)) ∧
    ∀ C : Finset (List Bool),
      (∑ w ∈ C, (2⁻¹ : ℝ≥0∞) ^ w.length) ≤ (2⁻¹ : ℝ≥0∞) ^ (2 * n) → ∃ k, e k = C := by
  let α := {C : Finset (List Bool) // (∑ w ∈ C, (2⁻¹ : ℝ≥0∞) ^ w.length) ≤ (2⁻¹ : ℝ≥0∞) ^ (2 * n)}
  let _ : Nonempty α := ⟨⟨∅, by simp⟩⟩; obtain ⟨f, hf⟩ := exists_surjective_nat α
  exact ⟨fun k ↦ (f k).1, fun k ↦ (f k).2, fun C hC ↦
    let ⟨k, hk⟩ := hf ⟨C, hC⟩; ⟨k, congrArg Subtype.val hk⟩⟩
private noncomputable def enumClopen (n : ℕ) : ℕ → Finset (List Bool) :=
  (exists_clopenEnum n).choose
private noncomputable def slalomToNull (S : ℕ → Finset ℕ) : Set (ℕ → Bool) :=
  ⋂ m : ℕ, ⋃ n ≥ m, ⋃ k ∈ S n, ⋃ w ∈ enumClopen n k, PiNat.wordCylinder w
private lemma cantorMeasure_slalomToNull_eq_zero {S : ℕ → Finset ℕ}
    (hS : IsSlalom (fun n ↦ n + 1) S) : cantorMeasure (slalomToNull S) = 0 :=
  measure_iUnion_ge_inv_two_pow_le cantorMeasure _ fun n ↦
    calc cantorMeasure (⋃ k ∈ S n, ⋃ w ∈ enumClopen n k, PiNat.wordCylinder w)
          ≤ ∑ k ∈ S n, ∑ w ∈ enumClopen n k, cantorMeasure (PiNat.wordCylinder w) :=
            (measure_biUnion_finset_le (S n) _).trans
              (Finset.sum_le_sum fun k _ ↦ measure_biUnion_finset_le (enumClopen n k) _)
      _ ≤ ∑ _ ∈ S n, (2⁻¹ : ℝ≥0∞) ^ (2 * n) := Finset.sum_le_sum fun k _ ↦ by
            simp_rw [cantorMeasure_wordCylinder]; exact (exists_clopenEnum n).choose_spec.1 k
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ (2 * n) := by
            simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hS n)) bot_le
      _ ≤ (2 : ℝ≥0∞) ^ n * (2⁻¹ : ℝ≥0∞) ^ (2 * n) := mul_le_mul_of_nonneg_right (by
            simpa [Nat.cast_pow, Nat.cast_ofNat] using
              (Nat.cast_le (α := ℝ≥0∞)).mpr (Nat.lt_two_pow_self (n := n))) bot_le
      _ = (2⁻¹ : ℝ≥0∞) ^ n := by rw [two_mul, pow_add, ← mul_assoc, ← mul_pow,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
private lemma slalom_code_of_null {B : Set (ℕ → Bool)} (hB : cantorMeasure B = 0) :
    ∃ f : ℕ → ℕ, B ⊆ ⋂ m : ℕ, ⋃ n ≥ m, ⋃ w ∈ enumClopen n (f n), PiNat.wordCylinder w := by
  obtain ⟨C, hC_sum, hBC⟩ := cantor_clopen_cover_of_null hB
  choose f hf using fun n ↦ (exists_clopenEnum n).choose_spec.2 (C n) (hC_sum n)
  exact ⟨f, fun x hx ↦ mem_iInter.mpr fun m ↦ by
    obtain ⟨n, hn, w, hw, hxw⟩ := by simpa using mem_iInter.mp (hBC hx) m
    exact mem_iUnion₂.mpr ⟨n, hn, mem_iUnion₂.mpr ⟨w, by rw [enumClopen, hf n]; exact hw, hxw⟩⟩⟩
private lemma slalomAdd_le_cantorAddNull : slalomAdd ≤ cantorAddNull := by
  refine le_csInf cantorNull_nonempty ?_; rintro _ ⟨ℬ, hℬ, hneB, rfl⟩
  choose code hcode using fun B : ℬ ↦ slalom_code_of_null (hℬ B.1 B.2)
  refine (slalomAddOf_le_of_not_captured (F := Set.range code) fun ⟨S, hS, hcap⟩ ↦ hneB
    (measure_mono_null (fun x hx ↦ mem_iInter.mpr fun m ↦ by
      obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hx
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hcap (code ⟨B, hB⟩) ⟨⟨B, hB⟩, rfl⟩)
      obtain ⟨n, hn, w, hw, hxw⟩ := by simpa using mem_iInter.mp (hcode ⟨B, hB⟩ hxB) (max m N)
      exact mem_iUnion₂.mpr ⟨n, hn.1, mem_iUnion₂.mpr ⟨code ⟨B, hB⟩ n, hN n hn.2,
        mem_iUnion₂.mpr ⟨w, hw, hxw⟩⟩⟩) (cantorMeasure_slalomToNull_eq_zero hS))).trans
    Cardinal.mk_range_le
private lemma cantorCofNull_le_slalomCof : cantorCofNull ≤ slalomCof := by
  obtain ⟨𝒮, h𝒮, hcap, hc⟩ := exists_capturing_slalomFamily_card_eq (h := fun n ↦ n + 1)
    (Eventually.of_forall fun n ↦ Nat.le_add_left 1 n)
  refine le_trans (csInf_le (OrderBot.bddBelow _) ⟨slalomToNull '' 𝒮,
    fun _ ⟨S, hS, hE⟩ ↦ hE ▸ cantorMeasure_slalomToNull_eq_zero (h𝒮 S hS), fun A hA ↦
      let ⟨f, hf⟩ := slalom_code_of_null hA; let ⟨S, hS, hSf⟩ := hcap f
      let ⟨N, hN⟩ := eventually_atTop.mp hSf
      ⟨slalomToNull S, ⟨S, hS, rfl⟩, fun x hx ↦ mem_iInter.mpr fun m ↦ by
        obtain ⟨n, hn, w, hw, hxw⟩ := by simpa using mem_iInter.mp (hf hx) (max m N)
        exact mem_iUnion₂.mpr ⟨n, hn.1, mem_iUnion₂.mpr ⟨f n, hN n hn.2,
          mem_iUnion₂.mpr ⟨w, hw, hxw⟩⟩⟩⟩, rfl⟩) (Cardinal.mk_image_le.trans hc.le)
private def indBlock (n k : ℕ) : Finset ℕ := Finset.Ico (k * (2 * n + 1)) ((k + 1) * (2 * n + 1))
private def indCyl (n k : ℕ) : Set (ℕ → Bool) := {x : ℕ → Bool | ∀ i ∈ indBlock n k, x i = true}
private lemma isClosed_indCyl (n k : ℕ) : IsClosed (indCyl n k) := (show indCyl n k =
    ⋂ i ∈ indBlock n k, (fun x : ℕ → Bool ↦ x i) ⁻¹' {true} by ext x; simp [indCyl]) ▸
  isClosed_biInter fun _ _ ↦ isClosed_singleton.preimage (continuous_apply _)
private lemma cantorMeasure_indCyl (n k : ℕ) :
    cantorMeasure (indCyl n k) = (2⁻¹ : ℝ≥0∞) ^ (2 * n + 1) := by
  rw [indCyl, cantorMeasure_cyl (indBlock n k) (fun _ ↦ true), indBlock, Nat.card_Ico,
    add_mul, one_mul, Nat.add_sub_cancel_left]
private lemma indBlock_disjoint {n k l : ℕ} (hne : k ≠ l) :
    Disjoint (indBlock n k) (indBlock n l) := by
  rw [Finset.disjoint_left]; intro i hi hk; simp only [indBlock, Finset.mem_Ico] at hi hk
  rcases Nat.lt_or_gt.mp hne with h | h <;> nlinarith
private lemma cantorMeasure_dependsOn_le {s : Finset ℕ} {P : (ℕ → Bool) → Prop}
    (S : Finset (s → Bool)) (hS : ∀ x, P x → ∃ φ ∈ S, ∀ i (hi : i ∈ s), x i = φ ⟨i, hi⟩) :
    cantorMeasure {x | P x} ≤ (S.card : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ s.card :=
  (measure_mono (t := ⋃ φ ∈ S, {x : ℕ → Bool | ∀ i ∈ s, x i = if h : i ∈ s then φ ⟨i, h⟩ else
    false}) fun x hx ↦ let ⟨φ, hφ, h⟩ := hS x hx
      mem_iUnion₂.mpr ⟨φ, hφ, fun i hi ↦ by simp [hi, h i hi]⟩).trans
    ((measure_biUnion_finset_le S _).trans
      ((Finset.sum_le_sum fun _ _ ↦ (cantorMeasure_cyl s _).le).trans (by simp)))
private noncomputable def wordList : ℕ → List Bool :=
  let : Nonempty (List Bool) := ⟨[]⟩; Classical.choose (exists_surjective_nat (List Bool))
private lemma wordList_surjective : Function.Surjective wordList :=
  let : Nonempty (List Bool) := ⟨[]⟩; Classical.choose_spec (exists_surjective_nat (List Bool))
private lemma badIndCyl_finite_and_card {K : Set (ℕ → Bool)} {n : ℕ}
    (hle : (2⁻¹ : ℝ≥0∞) ^ n ≤ cantorMeasure K) :
    {k : ℕ | cantorMeasure (K ∩ indCyl n k) = 0}.Finite ∧
      ∀ F : Finset ℕ, (∀ k ∈ F, cantorMeasure (K ∩ indCyl n k) = 0) →
        F.card ≤ 2 ^ (3 * n + 1) := by
  classical have := cantorMeasure_isProbability
  have hc_le (F : Finset ℕ) (hF : ∀ k ∈ F, cantorMeasure (K ∩ indCyl n k) = 0) :
      F.card ≤ 2 ^ (3 * n + 1) := by
    let B := F.biUnion (indBlock n); let P (x : ℕ → Bool) :=
      ∀ k ∈ F, ∃ i ∈ indBlock n k, x i = false
    have hKm : cantorMeasure K ≤ cantorMeasure {x | P x} := (measure_mono fun x hxK ↦
      by_cases (fun hP : P x ↦ Or.inr hP) fun hP ↦ Or.inl (by
        simp only [P, not_forall, not_exists, not_and, Bool.not_eq_false] at hP
        exact let ⟨k, hkF, hkx⟩ := hP; mem_iUnion₂.mpr ⟨k, hkF, hxK, hkx⟩)).trans
      ((measure_union_le (⋃ k ∈ F, K ∩ indCyl n k) {x | P x}).trans (by
        rw [le_antisymm ((measure_biUnion_finset_le F _).trans (Finset.sum_eq_zero hF).le) bot_le,
          zero_add]))
    let S := Finset.univ.filter fun φ : B → Bool ↦ P fun i ↦ if h : i ∈ B then φ ⟨i, h⟩ else false
    have hSc : S.card ≤ (2 ^ (2 * n + 1) - 1) ^ F.card := by
      let T (k : F) := ↥(Finset.univ.erase (fun _ : indBlock n k.1 ↦ true))
      let f : ↥S → (k : F) → T k := fun ⟨φ, hφ⟩ k ↦ ⟨fun i ↦
        φ ⟨i.1, Finset.mem_biUnion.mpr ⟨k.1, k.2, i.2⟩⟩, Finset.mem_erase.mpr ⟨fun heq ↦ by
          obtain ⟨i, hi, hif⟩ := (Finset.mem_filter.mp hφ).2 k.1 k.2
          have hiB : i ∈ B := Finset.mem_biUnion.mpr ⟨k.1, k.2, hi⟩
          simp only [hiB, ↓reduceDIte] at hif
          exact Bool.false_ne_true (hif.symm.trans (congrFun heq ⟨i, hi⟩)), Finset.mem_univ _⟩⟩
      simpa [Fintype.card_coe] using (Fintype.card_le_of_injective f fun _ _ hab ↦ Subtype.ext
        (funext fun j ↦ let ⟨k, hk, hj⟩ := Finset.mem_biUnion.mp j.2
          congrFun (congrArg Subtype.val (congrFun hab ⟨k, hk⟩)) ⟨j.1, hj⟩)).trans_eq (by
        have hkcard (k : F) : Fintype.card (T k) = 2 ^ (2 * n + 1) - 1 := by
          rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, indBlock, Nat.card_Ico,
            add_mul, one_mul, Nat.add_sub_cancel_left]
        simp [hkcard])
    have hme : cantorMeasure K ≤
        ((2 ^ (2 * n + 1) - 1 : ℕ) : ℝ≥0∞) ^ F.card * (2⁻¹ : ℝ≥0∞) ^ (F.card * (2 * n + 1)) :=
      hKm.trans ((cantorMeasure_dependsOn_le S fun x hx ↦ ⟨fun i ↦ x i.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k hk ↦ let ⟨i, hi, hxi⟩ := hx k hk
          ⟨i, hi, by simp [hxi]⟩⟩, fun _ _ ↦ rfl⟩).trans
        ((by rw [Finset.card_biUnion fun _ _ _ _ h ↦ indBlock_disjoint h]; simp [indBlock,
          add_mul] : B.card = F.card * (2 * n + 1)) ▸
          mul_le_mul_of_nonneg_right (by exact_mod_cast hSc) bot_le))
    let p : ℝ := (2⁻¹ : ℝ) ^ (2 * n + 1)
    have hm2 := (ENNReal.toReal_le_toReal (measure_ne_top _ K) (by finiteness)).mpr hme
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hm2
    rw [mul_comm F.card, pow_mul, ← mul_pow, show ((2 ^ (2 * n + 1) - 1 : ℕ) : ℝ) *
        (2⁻¹ : ℝ) ^ (2 * n + 1) = 1 - p by
      rw [Nat.cast_sub (Nat.one_le_pow _ 2 (by decide)), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, sub_mul, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]; simp [p]] at hm2
    have hpow : (F.card : ℝ) * ((2⁻¹ : ℝ) ^ n * p) ≤ 1 := by
      have hp0 : (0 : ℝ) ≤ p := by positivity
      have h1 : cantorMeasure.real K * (1 + (F.card : ℝ) * p) ≤ 1 :=
        (mul_le_mul hm2 (one_add_mul_le_pow (by linarith) _) (by positivity)
          (pow_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) _)).trans
          (by rw [← mul_pow]; exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr (pow_le_one₀
            (by norm_num) (by norm_num))) (by positivity)) (by nlinarith [sq_nonneg p]))
      have hcle : (2⁻¹ : ℝ) ^ n ≤ cantorMeasure.real K := by simpa [Measure.real] using
        (ENNReal.toReal_le_toReal (by finiteness) (measure_ne_top _ K)).mpr hle
      have hK0 : 0 ≤ cantorMeasure.real K := ENNReal.toReal_nonneg
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcle hp0)
        (Nat.cast_nonneg _)).trans (by linarith)
    rw [show (2⁻¹ : ℝ) ^ n * p = (2⁻¹ : ℝ) ^ (3 * n + 1) by
        dsimp only [p]; rw [← pow_add, show n + (2 * n + 1) = 3 * n + 1 by omega],
      inv_pow, mul_inv_le_iff₀ (by positivity), one_mul] at hpow; exact_mod_cast hpow
  refine ⟨by_contra fun hinf ↦ ?_, hc_le⟩
  obtain ⟨F, hFs, _⟩ := Set.Infinite.exists_subset_card_eq hinf (2 ^ (3 * n + 1) + 1)
  have h1 := hc_le F fun k hk ↦ hFs hk; omega
private noncomputable def compactSlalom (K : Set (ℕ → Bool)) (n : ℕ) : Finset ℕ := by
  classical exact (Finset.range (n + 1)).biUnion fun j ↦
    if h : (2⁻¹ : ℝ≥0∞) ^ n ≤ cantorMeasure (K ∩ PiNat.wordCylinder (wordList j))
    then (badIndCyl_finite_and_card h).1.toFinset else ∅
private lemma isSlalom_compactSlalom (K : Set (ℕ → Bool)) :
    IsSlalom (fun n ↦ (n + 1) * 2 ^ (3 * n + 1)) (compactSlalom K) := by
  classical intro n; dsimp only [compactSlalom]
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ ↦ 2 ^ (3 * n + 1))
    fun _ _ ↦ by
      split_ifs with h
      · exact (badIndCyl_finite_and_card h).2 _ fun _ hk ↦ by simpa using hk
      · simp).trans (by simp [Finset.sum_const, smul_eq_mul]))
private noncomputable def slalomNull (f : ℕ → ℕ) : Set (ℕ → Bool) :=
  ⋂ m : ℕ, ⋃ n ≥ m, indCyl n (f n)
private lemma cantorMeasure_slalomNull_eq_zero (f : ℕ → ℕ) : cantorMeasure (slalomNull f) = 0 :=
  measure_iUnion_ge_inv_two_pow_le cantorMeasure _ fun n ↦
    (cantorMeasure_indCyl n (f n)).symm ▸ pow_le_pow_right_of_le_one' (by norm_num) (by omega)
private lemma slalomNull_not_subset_of_not_captured {N : Set (ℕ → Bool)}
    (hN : cantorMeasure N = 0) : ∃ K : Set (ℕ → Bool),
      ∀ f : ℕ → ℕ, ¬ SlalomCaptures (compactSlalom K) f → ¬ slalomNull f ⊆ N := by
  classical
  have := cantorMeasure_outerRegular; have := cantorMeasure_isProbability
  obtain ⟨U, hNU, hUopen, hUmeas⟩ :=
    Set.exists_isOpen_lt_of_lt N (2⁻¹ : ℝ≥0∞) (by rw [hN]; norm_num)
  refine ⟨Uᶜ, fun f hnot hsub ↦ ?_⟩; let K := Uᶜ
  have hK_gt : (2⁻¹ : ℝ≥0∞) < cantorMeasure K := by
    rw [measure_compl hUopen.measurableSet (measure_ne_top _ _), measure_univ]
    exact lt_tsub_iff_right.mpr ((by rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num)
      (by norm_num)] : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1) ▸ ENNReal.add_lt_add_left (by norm_num) hUmeas)
  obtain ⟨j₀, hj₀⟩ := wordList_surjective []
  have hj₀_pos : 0 < cantorMeasure (K ∩ PiNat.wordCylinder (wordList j₀)) := by
    rw [hj₀, PiNat.wordCylinder_nil, inter_univ]; exact bot_le.trans_lt hK_gt
  let Good (p : ℕ × ℕ) := 0 < cantorMeasure (K ∩ PiNat.wordCylinder (wordList p.1))
  have hstep : ∀ p : {p : ℕ × ℕ // Good p}, ∃ q : {q : ℕ × ℕ // Good q}, p.1.2 < q.1.2 ∧
      wordList p.1.1 <+: wordList q.1.1 ∧ (wordList p.1.1).length < (wordList q.1.1).length ∧
      PiNat.wordCylinder (wordList q.1.1) ⊆ indCyl q.1.2 (f q.1.2) := by
    rintro ⟨⟨j, r⟩, hj⟩; obtain ⟨m₀, hm₀⟩ := ENNReal.exists_inv_two_pow_lt
      (a := cantorMeasure (K ∩ PiNat.wordCylinder (wordList j))) hj.ne'
    obtain ⟨m, hm_ge, hm_not⟩ := (by simpa only [SlalomCaptures, not_eventually] using hnot :
      ∃ᶠ m in atTop, f m ∉ compactSlalom K m).forall_exists_of_atTop (max (max j r) m₀ + 1)
    have hm_le : (2⁻¹ : ℝ≥0∞) ^ m ≤ cantorMeasure (K ∩ PiNat.wordCylinder (wordList j)) :=
      (pow_le_pow_right_of_le_one' (by norm_num) (by omega : m₀ ≤ m)).trans hm₀.le
    have hpos_int : 0 < cantorMeasure (K ∩ PiNat.wordCylinder (wordList j) ∩ indCyl m (f m)) := by
      by_contra! h0; apply hm_not; dsimp only [compactSlalom]; rw [Finset.mem_biUnion]
      refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
      split_ifs with hcond <;> [simpa using le_antisymm h0 bot_le; exact absurd hm_le hcond]
    let L := max ((wordList j).length + 1) ((f m + 1) * (2 * m + 1))
    let V : Finset (Fin L → Bool) := Finset.univ.filter fun v ↦
      PiNat.wordCylinder (List.ofFn v) ⊆ PiNat.wordCylinder (wordList j) ∩ indCyl m (f m)
    have hcov : K ∩ PiNat.wordCylinder (wordList j) ∩ indCyl m (f m) ⊆
        ⋃ v ∈ V, K ∩ PiNat.wordCylinder (List.ofFn v) := fun x ⟨⟨hxK, hxj⟩, hxm⟩ ↦
      mem_iUnion₂.mpr ⟨fun i : Fin L ↦ x i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun y hy ↦ by
        have hyL (i) (hi : i < L) : y i = x i :=
          (PiNat.mem_wordCylinder_iff.mp hy i (by simpa using hi)).trans (by simp)
        exact ⟨PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ (hyL i (lt_of_lt_of_le hi
            (by omega))).trans (PiNat.mem_wordCylinder_iff.mp hxj i hi),
          fun i hi ↦ (hyL i (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (le_max_right _ _))).trans
            (hxm i hi)⟩⟩, hxK, PiNat.mem_wordCylinder_iff.mpr fun _ _ ↦ by simp⟩
    obtain ⟨v, hvV, _⟩ : ∃ v ∈ V, 0 < cantorMeasure (K ∩ PiNat.wordCylinder (List.ofFn v)) := by
      by_contra! hall; exact hpos_int.ne' (measure_mono_null hcov (le_antisymm
        ((measure_biUnion_finset_le V _).trans ((Finset.sum_congr rfl fun v hv ↦
          le_antisymm (hall v hv) bot_le).trans Finset.sum_const_zero).le) bot_le))
    obtain ⟨j', hj'⟩ := wordList_surjective (List.ofFn v); have hvsub :=
      (Finset.mem_filter.mp hvV).2
    exact ⟨⟨(j', m), by dsimp only [Good]; rwa [hj']⟩, by dsimp only; omega,
      hj' ▸ PiNat.wordCylinder_subset_wordCylinder_iff.mp (hvsub.trans inter_subset_left),
      by dsimp only; rw [hj', List.length_ofFn]; omega, hj' ▸ hvsub.trans inter_subset_right⟩
  let seq : ℕ → {p : ℕ × ℕ // Good p} := Nat.rec ⟨(j₀, 0), hj₀_pos⟩ fun _ p ↦ (hstep p).choose
  have hseq (r : ℕ) := (hstep (seq r)).choose_spec
  choose γ hγK hγw using fun r ↦ MeasureTheory.nonempty_of_measure_ne_zero (seq r).2.ne'
  obtain ⟨β, hβ⟩ := PiNat.exists_tendsto_of_mem_wordCylinder (fun r ↦ (hseq r).2.1)
    (tendsto_atTop_mono (Nat.rec (Nat.zero_le _) fun r ih ↦ lt_of_le_of_lt ih (hseq r).2.2.1)
      tendsto_id) hγw
  refine absurd (hsub (mem_iInter.mpr fun m ↦ mem_iUnion₂.mpr ⟨(seq (m + 1)).1.2,
    (Nat.le_succ m).trans ((Nat.rec (Nat.zero_le _) fun r ih ↦
      lt_of_le_of_lt ih (hseq r).1 : ∀ r, r ≤ (seq r).1.2) (m + 1)),
    (isClosed_indCyl _ _).mem_of_tendsto hβ (eventually_atTop.mpr ⟨m + 1, fun s hs ↦
      (hseq m).2.2.2 ((by clear hγK hγw hβ; induction s, hs using Nat.le_induction with
        | base => exact List.prefix_rfl | succ s _ ih => exact ih.trans (hseq s).2.1 :
        wordList (seq (m + 1)).1.1 <+: wordList (seq s).1.1).wordCylinder_subset (hγw s))⟩)⟩))
    fun hN' ↦ (hUopen.isClosed_compl.mem_of_tendsto hβ (Eventually.of_forall hγK)) (hNU hN')
private lemma cantorAddNull_le_slalomAdd : cantorAddNull ≤ slalomAdd := by
  let hB : ℕ → ℕ := fun n ↦ (n + 1) * 2 ^ (3 * n + 1); rw [← slalomAddOf_eq_slalomAdd (h := hB)
    fun _ ↦ Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)]
  obtain ⟨F, hF, hc⟩ := exists_not_captured_card_eq_slalomAddOf hB
  refine le_trans (csInf_le (OrderBot.bddBelow _) ⟨slalomNull '' F,
    fun _ ⟨f, _, hE⟩ ↦ hE ▸ cantorMeasure_slalomNull_eq_zero f, fun h0 ↦
      let ⟨K, hKs⟩ := slalomNull_not_subset_of_not_captured h0
      hF ⟨compactSlalom K, isSlalom_compactSlalom K, fun f hf ↦ by_contra fun hnot ↦
        hKs f hnot (subset_sUnion_of_mem ⟨f, hf, rfl⟩)⟩, rfl⟩) (Cardinal.mk_image_le.trans hc.le)
private lemma slalomCof_le_cantorCofNull : slalomCof ≤ cantorCofNull := by
  let hB : ℕ → ℕ := fun n ↦ (n + 1) * 2 ^ (3 * n + 1); rw [← slalomCofOf_eq_slalomCof (h := hB)
    fun _ ↦ Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)]
  obtain ⟨ℬ, hℬ, hcof, hc⟩ := csInf_mem (⟨#{B | cantorMeasure B = 0}, {B | cantorMeasure B = 0},
    fun _ h ↦ h, fun B hB ↦ ⟨B, hB, .rfl⟩, rfl⟩ : {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set (ℕ → Bool)),
    (∀ A ∈ 𝒜, cantorMeasure A = 0) ∧ (∀ B, cantorMeasure B = 0 → ∃ C ∈ 𝒜, B ⊆ C) ∧ #𝒜 = κ}.Nonempty)
  choose K hKs using fun B : ℬ ↦ slalomNull_not_subset_of_not_captured (hℬ B.1 B.2)
  refine (slalomCofOf_le_of_capturing (𝒮 := Set.range fun B : ℬ ↦ compactSlalom (K B))
    (fun _ ⟨B, hE⟩ ↦ hE ▸ isSlalom_compactSlalom (K B)) fun f ↦
      let ⟨B, hB, hsub⟩ := hcof (slalomNull f) (cantorMeasure_slalomNull_eq_zero f)
      ⟨compactSlalom (K ⟨B, hB⟩), ⟨⟨B, hB⟩, rfl⟩,
        by_contra fun hnot ↦ hKs ⟨B, hB⟩ f hnot hsub⟩).trans (Cardinal.mk_range_le.trans hc.le)
/-- **Bartoszyński's characterization of `add(𝒩)`**: `slalomAdd = Cichon.Lebesgue.addNull`. -/
theorem slalomAdd_eq_addNull : slalomAdd = Cichon.Lebesgue.addNull :=
  addNull_eq_cantor ▸ le_antisymm slalomAdd_le_cantorAddNull cantorAddNull_le_slalomAdd
/-- **Bartoszyński's characterization of `cof(𝒩)`**: `slalomCof = Cichon.Lebesgue.cofNull`. -/
theorem slalomCof_eq_cofNull : slalomCof = Cichon.Lebesgue.cofNull :=
  cofNull_eq_cantor ▸ le_antisymm slalomCof_le_cantorCofNull cantorCofNull_le_slalomCof
/-- **Bartoszyński's Slalom Theorem**: `slalomAdd = add(𝒩)`, `slalomCof = cof(𝒩)`, and
`add(𝒩) ≤ cov(𝒩) ≤ cof(𝒩)`. -/
theorem bartoszynskiSlalom_captures_addNull_covNull :
    slalomAdd = Cichon.Lebesgue.addNull ∧ slalomCof = Cichon.Lebesgue.cofNull ∧
      Cichon.Lebesgue.addNull ≤ Cichon.Lebesgue.covNull ∧
      Cichon.Lebesgue.covNull ≤ Cichon.Lebesgue.cofNull :=
  ⟨slalomAdd_eq_addNull, slalomCof_eq_cofNull,
    Cichon.Lebesgue.addNull_le_covNull, Cichon.Lebesgue.covNull_le_cofNull⟩

/-! ### Section 3: The Miller--Truss Theorem -/

private lemma isMeagre_of_countable_bool {S : Set (ℕ → Bool)} (hS : S.Countable) : IsMeagre S :=
  let _ : PerfectSpace (ℕ → Bool) := perfectSpace_iff_forall_not_isolated.mpr fun x ↦
    nhdsWithin_neBot.mpr fun _ hU ↦ by
      obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
      obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp hVo x hxV; let m := I.sup id + 1
      refine ⟨Function.update x m (!x m), hVU (hsub fun i hi ↦ ?_), fun h ↦
        Bool.not_ne_self (x m) ((Function.update_self m (!x m) x).symm.trans (congrFun h m))⟩
      rw [Function.update_of_ne (ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) :
        i ≠ m)]; exact (ht i hi).2
  hS.isMeagre
private lemma isMeagre_compl_infinitelyManyTrue : IsMeagre Descriptive.infinitelyManyTrueᶜ := by
  refine isMeagre_of_countable_bool ((Set.countable_iUnion fun m ↦ Set.countable_coe_iff.mp
    (Function.Injective.countable (f := fun x : {x : ℕ → Bool | ∀ n ≥ m, x n = false} ↦
      fun i : Fin m ↦ x.1 i.1) fun a b h ↦ Subtype.ext (funext fun n ↦ if hn : n < m then
        congrFun h ⟨n, hn⟩ else (a.2 n (not_lt.mp hn)).trans (b.2 n (not_lt.mp hn)).symm))).mono
    fun x hx ↦ by
      simp only [mem_compl_iff, Descriptive.mem_infinitelyManyTrue_iff, not_forall, not_exists,
        not_and, Bool.not_eq_true] at hx; exact mem_iUnion.mpr hx)
private lemma isMeagre_baireToCantor_image {A : Set (ℕ → ℕ)} :
    IsMeagre (Descriptive.baireToCantor '' A) ↔ IsMeagre A := by
  let e := Descriptive.baireHomeomorphInfinitelyManyTrue
  have hd : Dense Descriptive.infinitelyManyTrue := dense_iff_inter_open.mpr fun _ hUo ⟨y, hy⟩ ↦ by
    obtain ⟨L, hL⟩ := PiNat.exists_prefix_wordCylinder_subset_of_isOpen hUo hy
    let w := List.ofFn fun i : Fin L ↦ y i
    exact ⟨PiNat.prependWord w fun _ ↦ true, hL (PiNat.prependWord_mem_wordCylinder _ _),
      Descriptive.mem_infinitelyManyTrue_iff.mpr fun m ↦
        ⟨w.length + m, Nat.le_add_left _ _, PiNat.prependWord_apply_length_add w _ m⟩⟩
  rw [show Descriptive.baireToCantor '' A = ((↑) : _ → ℕ → Bool) '' (e '' A) from ext fun y ↦
      ⟨fun ⟨a, ha, hy⟩ ↦ ⟨e a, ⟨a, ha, rfl⟩, hy ▸ rfl⟩,
        fun ⟨_, ⟨a, ha, hy'⟩, hy⟩ ↦ ⟨a, ha, hy ▸ hy' ▸ rfl⟩⟩,
    ← Topology.isMeagre_subtype_iff_image_val hd]
  exact ⟨fun h ↦ (show A = e.symm '' (e '' A) by simp [Set.image_image]) ▸
      e.symm.isEmbedding.isInducing.isMeagre_image h,
        fun h ↦ e.isEmbedding.isInducing.isMeagre_image h⟩
private lemma isMeagre_baireToCantor_preimage {B : Set (ℕ → Bool)} :
    IsMeagre (Descriptive.baireToCantor ⁻¹' B) ↔ IsMeagre B := by
  rw [← isMeagre_baireToCantor_image, Set.image_preimage_eq_inter_range,
    Descriptive.range_baireToCantor]
  exact ⟨fun h ↦ (h.union isMeagre_compl_infinitelyManyTrue).mono fun y hy ↦
    (Classical.em _).elim (fun hG ↦ Or.inl ⟨hy, hG⟩) Or.inr, fun h ↦ h.mono inter_subset_left⟩
private noncomputable def cantorNonMeager : Cardinal.{0} := sInf {κ : Cardinal.{0} |
  ∃ A : Set (ℕ → Bool), ¬ IsMeagre A ∧ #A = κ}
private lemma covMeager_eq_baire_covMeager :
    PaperLib.Cardinal.Baire.covMeager = Cardinal.covMeager := by
  rw [PaperLib.Cardinal.Baire.covMeager_def, Cardinal.covMeager_eq_sInf_baire]
  exact congrArg sInf (Set.ext fun _ ↦ ⟨fun ⟨𝒞, hc, hM, hu⟩ ↦ ⟨𝒞, ⟨hM, hu⟩, hc⟩,
    fun ⟨𝒞, ⟨hM, hu⟩, hc⟩ ↦ ⟨𝒞, hc, hM, hu⟩⟩)
private def meagerBlockSet (k : ℕ → ℕ) (x : ℕ → Bool) : Set (ℕ → Bool) :=
  {y : ℕ → Bool | ∀ᶠ m in atTop, ∃ i ∈ Finset.Ico (k m) (k (m + 1)), y i ≠ x i}
private lemma isMeagre_meagerBlockSet {k : ℕ → ℕ} (hk : StrictMono k) (x : ℕ → Bool) :
    IsMeagre (meagerBlockSet k x) := by
  let C (m : ℕ) :=
    ⋂ m' ≥ m, ⋃ i ∈ Finset.Ico (k m') (k (m' + 1)), (fun y : ℕ → Bool ↦ y i) ⁻¹' {!x i}
  rw [show meagerBlockSet k x = ⋃ m : ℕ, C m by
    ext y; simp only [meagerBlockSet, mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter,
      mem_preimage, mem_singleton_iff, C, Finset.mem_Ico, exists_prop]
    exact exists_congr fun _ ↦ forall₂_congr fun _ _ ↦ exists_congr fun i ↦
      and_congr_right fun _ ↦ by cases y i <;> cases x i <;> decide]
  refine isMeagre_iUnion fun m ↦ IsNowhereDense.isMeagre ((isClosed_iInter fun _ ↦
    isClosed_iInter fun _ ↦ isClosed_biUnion_finset fun i _ ↦
      isClosed_singleton.preimage (continuous_apply i)).isNowhereDense_iff.mpr
    (eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_))
  obtain ⟨L, hL⟩ := PiNat.exists_prefix_wordCylinder_subset_of_isOpen isOpen_interior hy
  let m' := max m L; let z (i : ℕ) : Bool := if i < L then y i else x i
  have hzC : z ∈ C m := interior_subset (hL (PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
    simp [z, show i < L by simpa using hi]))
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (mem_iInter.mp (mem_iInter.mp hzC m') (le_max_left m L))
  simp [z, not_lt.mpr ((le_max_right m L).trans ((hk.id_le m').trans (Finset.mem_Ico.mp hi).1))]
    at hzi
private lemma exists_meagerBlockSet_superset_of_isMeagre {M : Set (ℕ → Bool)} (hM : IsMeagre M) :
    ∃ (k : ℕ → ℕ) (x : ℕ → Bool), StrictMono k ∧ k 0 = 0 ∧ M ⊆ meagerBlockSet k x := by
  classical obtain ⟨S, hS_nw, hS_cnt, hMS⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hM
  obtain ⟨F, hF, hMF⟩ : ∃ F : ℕ → Set (ℕ → Bool), (∀ i, IsClosed (F i) ∧ IsNowhereDense (F i)) ∧
      M ⊆ ⋃ i : ℕ, F i := by
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨fun _ ↦ ∅, fun _ ↦ ⟨isClosed_empty, isNowhereDense_empty⟩, by simpa using hMS⟩
    · obtain ⟨e, he⟩ := hS_cnt.exists_eq_range hSne
      choose c hc using fun t : S ↦ (hS_nw t.1 t.2).subset_of_closed_isNowhereDense
      exact ⟨fun i ↦ c ⟨e i, he ▸ ⟨i, rfl⟩⟩, fun _ ↦ ⟨(hc _).2.2, (hc _).2.1⟩,
        hMS.trans fun _ hy ↦ let ⟨t, ht, hyt⟩ := mem_sUnion.mp hy
        let ⟨i, hi⟩ := (he ▸ ht : t ∈ Set.range e); mem_iUnion.mpr ⟨i, (hc ⟨e i, _⟩).1 (hi ▸ hyt)⟩⟩
  let G (m : ℕ) : Set (ℕ → Bool) := ⋂ i ∈ Finset.range (m + 1), (F i)ᶜ
  have hexStep (m n₀ : ℕ) (t : List Bool) (s : Fin n₀ → Bool) : ∃ ext : List Bool,
      1 ≤ ext.length ∧ PiNat.wordCylinder ((List.ofFn s) ++ (t ++ ext)) ⊆ G m := by
    let base := (List.ofFn s) ++ t
    obtain ⟨z, hzb, hzG⟩ := (dense_biInter_of_isOpen (fun i _ ↦ (hF i).1.isOpen_compl)
      (Finset.range (m + 1)).countable_toSet fun i _ ↦
        (isClosed_isNowhereDense_iff_compl.mp (hF i)).2).inter_open_nonempty
      (PiNat.wordCylinder base) (PiNat.isOpen_wordCylinder base) (PiNat.wordCylinder_nonempty base)
    obtain ⟨L, hL⟩ := PiNat.exists_prefix_wordCylinder_subset_of_isOpen
      (isOpen_biInter_finset fun i _ ↦ (hF i).1.isOpen_compl) hzG
    let L' := max (base.length + 1) L
    let ext := List.ofFn fun i : Fin (L' - base.length) ↦ z (base.length + i.1)
    refine ⟨ext, by simp only [ext, List.length_ofFn]; omega, ?_⟩
    rw [show (List.ofFn s) ++ (t ++ ext) = List.ofFn fun i : Fin L' ↦ z i by
      rw [← List.append_assoc]; refine List.ext_getElem (by
        have : base.length = n₀ + t.length := by simp [base]
        simp only [List.length_append, List.length_ofFn, ext]; omega) fun i _ _ ↦ by
        simp only [List.getElem_ofFn]; by_cases hib : i < base.length
        · rw [List.getElem_append_left hib]; exact (PiNat.mem_wordCylinder_iff.mp hzb i hib).symm
        · rw [List.getElem_append_right (not_lt.mp hib)]
          simp [ext, Nat.add_sub_cancel' (not_lt.mp hib)]]
    exact (List.IsPrefix.wordCylinder_subset (List.prefix_iff_getElem.mpr
      ⟨by simp [L'], fun _ _ ↦ by simp⟩)).trans hL
  let step (m n₀ : ℕ) (t : List Bool) (s : Fin n₀ → Bool) := t ++ (hexStep m n₀ t s).choose
  have hfold (m n₀ : ℕ) : ∀ (L_s : List (Fin n₀ → Bool)) (t₀ : List Bool),
      t₀ <+: L_s.foldl (step m n₀) t₀ ∧ (L_s ≠ [] → t₀.length < (L_s.foldl (step m n₀) t₀).length) ∧
      ∀ s ∈ L_s, PiNat.wordCylinder ((List.ofFn s) ++ L_s.foldl (step m n₀) t₀) ⊆ G m := by
    intro L_s; induction L_s with
    | nil => intro _; exact ⟨List.prefix_rfl, fun h ↦ absurd rfl h, fun _ h ↦ by cases h⟩
    | cons a _ ih =>
      intro t₀; simp only [List.foldl_cons]; have hsp := (hexStep m n₀ t₀ a).choose_spec
      obtain ⟨hpref, _, hcov⟩ := ih (step m n₀ t₀ a)
      exact ⟨(List.prefix_append t₀ _).trans hpref, fun _ ↦
        lt_of_lt_of_le (by simp only [step, List.length_append]; omega) hpref.length_le,
        fun s hs ↦ (List.mem_cons.mp hs).elim (fun h ↦ h ▸ (List.IsPrefix.wordCylinder_subset
          ((List.prefix_append_right_inj _).mpr hpref)).trans hsp.2) (hcov s)⟩
  let fullExt (m n₀ : ℕ) := (Finset.univ : Finset (Fin n₀ → Bool)).toList.foldl (step m n₀) []
  have hfull_len (m n₀ : ℕ) : 1 ≤ (fullExt m n₀).length :=
    (hfold m n₀ (Finset.univ : Finset (Fin n₀ → Bool)).toList []).2.1 fun h ↦ by
    have : (fun _ : Fin n₀ ↦ false) ∈ (Finset.univ : Finset (Fin n₀ → Bool)).toList :=
      Finset.mem_toList.mpr (Finset.mem_univ _); rw [h] at this; cases this
  let k : ℕ → ℕ := Nat.rec 0 fun m km ↦ km + (fullExt m km).length
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun m ↦ by
    change k m < k m + (fullExt m (k m)).length; have := hfull_len m (k m); omega
  let x (n : ℕ) := let m := intervalIdx k hk_strict n; (fullExt m (k m)).getD (n - k m) false
  refine ⟨k, x, hk_strict, rfl, fun y hyM ↦ by_contra fun hy_not ↦ ?_⟩
  simp only [meagerBlockSet, mem_ofPred_eq, not_eventually, not_exists, not_and, not_not] at hy_not
  obtain ⟨m₀, hym₀⟩ := mem_iUnion.mp (hMF hyM); obtain ⟨m, hm_ge, hm⟩ :=
    hy_not.forall_exists_of_atTop m₀
  have hcyl : y ∈ PiNat.wordCylinder ((List.ofFn fun i : Fin (k m) ↦ y i.1) ++ fullExt m (k m)) :=
    PiNat.mem_wordCylinder_iff.mpr fun i hi ↦ by
      rw [List.length_append, List.length_ofFn] at hi; by_cases hik : i < k m
      · rw [List.getElem_append_left (by simpa using hik)]; simp
      · have hikm := not_lt.mp hik; rw [List.getElem_append_right (by simpa using hikm)]
        simp only [List.length_ofFn]; simpa only [x, intervalIdx_eq_of_mem hk_strict rfl hikm hi,
          List.getD, List.getElem?_eq_getElem (Nat.sub_lt_left_of_lt_add hikm hi :
            i - k m < (fullExt m (k m)).length), Option.getD_some] using hm i (Finset.mem_Ico.mpr
            ⟨hikm, hi⟩)
  have hcov (n₀ : ℕ) (s : Fin n₀ → Bool) : PiNat.wordCylinder (List.ofFn s ++ fullExt m n₀) ⊆ G m :=
    (hfold m n₀ _ []).2.2 s (Finset.mem_toList.mpr (Finset.mem_univ _))
  exact (mem_iInter₂.mp ((biInter_subset_biInter_left (Finset.coe_subset.mpr (Finset.range_mono
    (Nat.succ_le_succ hm_ge)))) (hcov (k m) (fun i ↦ y i.1) hcyl))
    m₀ (Finset.mem_range.mpr (Nat.lt_succ_self m₀))) hym₀
private def strictMonoBound (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0 | m + 1 => max (strictMonoBound g m + 1) (g (strictMonoBound g m) + 1)
private lemma strictMono_strictMonoBound (g : ℕ → ℕ) : StrictMono (strictMonoBound g) :=
  strictMono_nat_of_lt_succ fun _ ↦ by dsimp [strictMonoBound]; omega
private lemma meagerBlockSet_subset_of_agree_on_blocks {u w : ℕ → ℕ} (hu : StrictMono u)
    (hw : StrictMono w) {x z : ℕ → Bool}
    (hagree : ∀ᶠ s in atTop, ∃ m, w s ≤ m ∧ m + 1 ≤ w (s + 1) ∧
      ∀ i ∈ Finset.Ico (u m) (u (m + 1)), z i = x i) :
    meagerBlockSet u x ⊆ meagerBlockSet (fun s ↦ u (w s)) z := fun _ hy ↦
  let ⟨M₀, hM₀⟩ := eventually_atTop.mp hy; let ⟨S₀, hS₀⟩ := eventually_atTop.mp hagree
  eventually_atTop.mpr ⟨max M₀ S₀, fun s hs ↦
    let ⟨m, h1, h2, hz⟩ := hS₀ s ((le_max_right M₀ S₀).trans hs)
    let ⟨i, hi, hyi⟩ := hM₀ m (((le_max_left M₀ S₀).trans hs).trans ((hw.id_le s).trans h1))
    ⟨i, Finset.mem_Ico.mpr ⟨(hu.monotone h1).trans (Finset.mem_Ico.mp hi).1,
      lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 (hu.monotone h2)⟩, fun h ↦ hyi (h.trans (hz i hi))⟩⟩
private lemma meagerBlockSet_subset_of_eventually_le {k : ℕ → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0)
    {g : ℕ → ℕ} (hle : ∀ᶠ n in atTop, k (intervalIdx k hk n + 2) ≤ g n) (x : ℕ → Bool) :
    meagerBlockSet k x ⊆ meagerBlockSet (strictMonoBound g) x := fun _ hy ↦
  let u := strictMonoBound g; have hu := strictMono_strictMonoBound g
  let ⟨R₀, hR₀⟩ := eventually_atTop.mp hy; let ⟨N₀, hN₀⟩ := eventually_atTop.mp hle
  eventually_atTop.mpr ⟨max N₀ (k R₀), fun m hm ↦ let hsp := intervalIdx_spec k hk hk0 (u m)
    let ⟨i, hi, hyi⟩ := hR₀ (intervalIdx k hk (u m) + 1) (hk.lt_iff_lt.mp (lt_of_le_of_lt
      ((le_max_right N₀ (k R₀)).trans (hm.trans (hu.id_le m))) hsp.2)).le
    ⟨i, Finset.mem_Ico.mpr ⟨hsp.2.le.trans (Finset.mem_Ico.mp hi).1, lt_of_lt_of_le
      (Finset.mem_Ico.mp hi).2 ((hN₀ (u m) ((le_max_left N₀ (k R₀)).trans
        (hm.trans (hu.id_le m)))).trans ((Nat.le_succ _).trans (le_max_right _ _)))⟩, hyi⟩⟩
private noncomputable def encodeInterval (u : ℕ → ℕ) (x : ℕ → Bool) (m : ℕ) : ℕ :=
  Encodable.encode (List.ofFn fun i : Fin (u (m + 1) - u m) ↦ x (u m + i.1))
private noncomputable def decodeInterval (u : ℕ → ℕ) (hu : StrictMono u) (e : ℕ → ℕ) (n : ℕ) :
    Bool := ((Encodable.decode (α := List Bool) (e (intervalIdx u hu n))).getD []).getD
      (n - u (intervalIdx u hu n)) false
private lemma decodeInterval_eq_of_eq {u : ℕ → ℕ} (hu : StrictMono u) (hu0 : u 0 = 0)
    {x : ℕ → Bool} {e : ℕ → ℕ} {m : ℕ} (heq : encodeInterval u x m = e m)
    {i : ℕ} (hi : i ∈ Finset.Ico (u m) (u (m + 1))) : decodeInterval u hu e i = x i := by
  obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi; have hidx := intervalIdx_eq_of_mem hu hu0 hi1 hi2
  simp only [decodeInterval, hidx, ← heq, encodeInterval, Encodable.encodek, Option.getD_some,
    List.getD, List.getElem?_eq_getElem (by simp; omega : i - u m <
      (List.ofFn fun j : Fin (u (m + 1) - u m) ↦ x (u m + j.1)).length),
    Option.getD_some, List.getElem_ofFn, Nat.add_sub_cancel' hi1]
/-- **Miller--Truss characterization of `add(ℳ)`**. -/
theorem addMeager_eq_min_bounding_covMeager :
    Cichon.Baire.addMeager = min Cardinal.boundingNumber PaperLib.Cardinal.Baire.covMeager := by
  rw [covMeager_eq_baire_covMeager]
  refine le_antisymm (le_min Cichon.Baire.addMeager_le_boundingNumber
    (covMeager_eq_baire_covMeager ▸ Cichon.Baire.addMeager_le_covMeager)) ?_
  let cantorAddMeager : Cardinal.{0} := sInf {κ : Cardinal.{0} |
    ∃ 𝒜 : Set (Set (ℕ → Bool)), (∀ A ∈ 𝒜, IsMeagre A) ∧ ¬ IsMeagre (⋃₀ 𝒜) ∧ #𝒜 = κ}
  have hadd : cantorAddMeager ≤ Cichon.Baire.addMeager := by
    classical rw [Cichon.Baire.addMeager_def]
    refine le_csInf (nonempty_iff_ne_empty.mpr fun he ↦ (Cardinal.aleph_pos 1).not_ge
      ((by rw [Cichon.Baire.addMeager_def, he, Cardinal.sInf_empty] :
        Cichon.Baire.addMeager = 0) ▸ Cichon.Baire.aleph_one_le_addMeager)) ?_
    rintro _ ⟨𝒜, h𝒜, h𝒜_not, rfl⟩
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨(fun A ↦ Descriptive.baireToCantor '' A) '' 𝒜,
      fun _ ⟨A, hA, hE⟩ ↦ hE ▸ isMeagre_baireToCantor_image.mpr
        (Cichon.Baire.mem_meagerIdeal_iff.mp (h𝒜 A hA)), fun hM ↦ h𝒜_not (by
        rw [← Set.image_sUnion, isMeagre_baireToCantor_image] at hM
        exact Cichon.Baire.mem_meagerIdeal_iff.mpr hM), rfl⟩) Cardinal.mk_image_le
  by_contra! hlt; obtain ⟨ℬ, hℬ, hne, hcard⟩ := csInf_mem
    (⟨#{A : Set (ℕ → Bool) | IsMeagre A}, {A | IsMeagre A}, fun _ h ↦ h, fun h ↦
      not_isMeagre_of_isOpen isOpen_univ univ_nonempty ((eq_univ_iff_forall.mpr fun x ↦
        ⟨{x}, isMeagre_of_countable_bool (Set.countable_singleton x), rfl⟩ :
        ⋃₀ {A : Set (ℕ → Bool) | IsMeagre A} = Set.univ) ▸ h), rfl⟩ :
      {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set (ℕ → Bool)), (∀ A ∈ 𝒜, IsMeagre A) ∧
        ¬ IsMeagre (⋃₀ 𝒜) ∧ #𝒜 = κ}.Nonempty)
  have hℬ_b := lt_of_le_of_lt (hcard.le.trans hadd) (lt_min_iff.mp hlt).1
  choose k_B x_B hk_B hk0_B hB_sub using fun B : ℬ ↦
    exists_meagerBlockSet_superset_of_isMeagre (hℬ B.1 B.2)
  obtain ⟨g, hg⟩ := Cardinal.exists_eventually_le_of_mk_lt_boundingNumber₀
    (fun B n ↦ (k_B B) (intervalIdx (k_B B) (hk_B B) n + 2)) hℬ_b
  let u := strictMonoBound g; have hu := strictMono_strictMonoBound g
  obtain ⟨e, he⟩ := Cardinal.exists_frequently_eq_of_card_lt_covMeager
    (F := Set.range fun B : ℬ ↦ encodeInterval u (x_B B)) (lt_of_le_of_lt Cardinal.mk_range_le
      (lt_of_le_of_lt (hcard.le.trans hadd) (lt_min_iff.mp hlt).2))
  have hnext (B : ℬ) (r : ℕ) := (he (encodeInterval u (x_B B)) ⟨B, rfl⟩).forall_exists_of_atTop r
  obtain ⟨h, hh⟩ := Cardinal.exists_eventually_le_of_mk_lt_boundingNumber₀
    (fun B r ↦ Nat.find (hnext B r) + 1) hℬ_b
  let w := strictMonoBound h; have hw := strictMono_strictMonoBound h
  refine hne ((isMeagre_meagerBlockSet (hu.comp hw) (decodeInterval u hu e)).mono fun _ hy ↦ ?_)
  obtain ⟨B, hB, hyB⟩ := mem_sUnion.mp hy; obtain ⟨R, hR⟩ := eventually_atTop.mp (hh ⟨B, hB⟩)
  exact ((hB_sub ⟨B, hB⟩).trans ((meagerBlockSet_subset_of_eventually_le (hk_B _) (hk0_B _) (hg _)
    (x_B _)).trans (meagerBlockSet_subset_of_agree_on_blocks hu hw (eventually_atTop.mpr
      ⟨R, fun s hs ↦ let hm := Nat.find_spec (hnext ⟨B, hB⟩ (w s))
        ⟨_, hm.1, (hR (w s) (hs.trans (hw.id_le s))).trans ((Nat.le_succ _).trans
          (le_max_right _ _)), fun _ hi ↦ decodeInterval_eq_of_eq hu rfl hm.2 hi⟩⟩)))) hyB
/-- **Miller--Truss characterization of `cof(ℳ)`**. -/
theorem cofMeager_eq_max_dominating_nonMeager :
    Cichon.Baire.cofMeager = max Cardinal.dominatingNumber Cichon.Baire.nonMeager := by
  let cantorCofMeager : Cardinal.{0} := sInf {κ : Cardinal.{0} |
    ∃ 𝒜 : Set (Set (ℕ → Bool)), (∀ A ∈ 𝒜, IsMeagre A) ∧
      (∀ B : Set (ℕ → Bool), IsMeagre B → ∃ C ∈ 𝒜, B ⊆ C) ∧ #𝒜 = κ}
  refine le_antisymm (le_trans (b := cantorCofMeager) ?_ ?_)
    (max_le Cichon.Baire.dominatingNumber_le_cofMeager Cichon.Baire.nonMeager_le_cofMeager)
  · obtain ⟨ℬ, hℬ, hcof, hc⟩ := csInf_mem (⟨#{B : Set (ℕ → Bool) | IsMeagre B}, {B | IsMeagre B},
      fun _ h ↦ h, fun B hB ↦ ⟨B, hB, .rfl⟩, rfl⟩ : {κ : Cardinal.{0} | ∃ 𝒜 : Set (Set (ℕ → Bool)),
        (∀ A ∈ 𝒜, IsMeagre A) ∧ (∀ B, IsMeagre B → ∃ C ∈ 𝒜, B ⊆ C) ∧ #𝒜 = κ}.Nonempty)
    rw [Cichon.Baire.cofMeager_def]
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨(fun B ↦ Descriptive.baireToCantor ⁻¹' B) '' ℬ,
      fun _ ⟨B, hB, hE⟩ ↦ hE ▸ Cichon.Baire.mem_meagerIdeal_iff.mpr
        (isMeagre_baireToCantor_preimage.mpr (hℬ B hB)), fun A hA ↦
        let ⟨B, hB, hsub⟩ := hcof (Descriptive.baireToCantor '' A)
          (isMeagre_baireToCantor_image.mpr (Cichon.Baire.mem_meagerIdeal_iff.mp hA))
        ⟨Descriptive.baireToCantor ⁻¹' B, ⟨B, hB, rfl⟩, fun a ha ↦ hsub ⟨a, ha, rfl⟩⟩, rfl⟩)
      (Cardinal.mk_image_le.trans hc.le)
  · obtain ⟨𝒟, h𝒟, h𝒟_card⟩ := Cardinal.exists_isDominatingSeq_card_eq_dominatingNumber
    obtain ⟨S, hS_not, hS_card⟩ := csInf_mem (⟨#(Set.univ : Set (ℕ → ℕ)), Set.univ, fun h ↦
      not_isMeagre_of_isOpen isOpen_univ univ_nonempty (Cichon.Baire.mem_meagerIdeal_iff.mp h),
      rfl⟩ : {κ : Cardinal.{0} | ∃ A ∉ Cichon.Baire.meagerIdeal, #A = κ}.Nonempty)
    let ℳ : Set (Set (ℕ → Bool)) := Set.range fun p : 𝒟 × 𝒟 × S ↦
      meagerBlockSet (fun s ↦ strictMonoBound p.1.1 (strictMonoBound p.2.1.1 s))
        (decodeInterval (strictMonoBound p.1.1) (strictMono_strictMonoBound p.1.1) p.2.2.1)
    refine le_trans (csInf_le (OrderBot.bddBelow _) ⟨ℳ, fun _ ⟨p, hE⟩ ↦ hE ▸ isMeagre_meagerBlockSet
      ((strictMono_strictMonoBound p.1.1).comp (strictMono_strictMonoBound p.2.1.1)) _,
      fun B hB ↦ ?_, rfl⟩) ?_
    · obtain ⟨k, x, hk, hk0, hBk⟩ := exists_meagerBlockSet_superset_of_isMeagre hB
      obtain ⟨d, hd, hdom_d⟩ := Topology.isDominatingSeq_iff.mp h𝒟 (k <| intervalIdx k hk · + 2)
      let u := strictMonoBound d; have hu := strictMono_strictMonoBound d
      obtain ⟨e, heS, he_freq⟩ : ∃ e ∈ S, ∃ᶠ m in atTop, e m = encodeInterval u x m := by
        by_contra! hall; refine hS_not (Cichon.Baire.mem_meagerIdeal_iff.mpr ?_)
        let C (M : ℕ) := ⋂ m ≥ M, ((fun e : ℕ → ℕ ↦ e m) ⁻¹' {encodeInterval u x m})ᶜ
        refine (isMeagre_iUnion fun M ↦ IsNowhereDense.isMeagre ((isClosed_iInter fun m ↦
          isClosed_iInter fun _ ↦ ((isOpen_discrete {encodeInterval u x m}).preimage
            (continuous_apply m)).isClosed_compl).isNowhereDense_iff.mpr
          (eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_))).mono fun e he ↦ mem_iUnion.mpr
            (by simpa [C, eventually_atTop, not_frequently] using hall e he)
        obtain ⟨U, hUC, hUo, heU⟩ := mem_interior.mp he
        obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp hUo e heU; let m := max M (I.sup id + 1)
        have h1 : Function.update e m (encodeInterval u x m) ∈ C M := hUC (hsub fun i hi ↦ by
          have hne : i ≠ m := ne_of_lt (lt_of_le_of_lt (Finset.le_sup (f := id) hi)
            (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))
          rw [Function.update_of_ne hne]; exact (ht i hi).2)
        have h2 := mem_iInter.mp (mem_iInter.mp h1 m) (le_max_left _ _); simp at h2
      have hnext (r : ℕ) := (he_freq.mono fun _ h ↦ h.symm).forall_exists_of_atTop r
      obtain ⟨d', hd', hdom_d'⟩ := Topology.isDominatingSeq_iff.mp h𝒟 fun r ↦ Nat.find (hnext r) + 1
      let w := strictMonoBound d'; have hw := strictMono_strictMonoBound d'
      obtain ⟨R, hR⟩ := eventually_atTop.mp hdom_d'
      exact ⟨_, ⟨⟨⟨d, hd⟩, ⟨d', hd'⟩, ⟨e, heS⟩⟩, rfl⟩,
        hBk.trans ((meagerBlockSet_subset_of_eventually_le hk hk0
          (hdom_d.mono fun _ h ↦ h.le) x).trans (meagerBlockSet_subset_of_agree_on_blocks hu hw
            (eventually_atTop.mpr ⟨R, fun s hs ↦ let hm := Nat.find_spec (hnext (w s))
              ⟨_, hm.1, ((hR (w s) (hs.trans (hw.id_le s))).le).trans ((Nat.le_succ _).trans
                (le_max_right _ _)), fun _ hi ↦ decodeInterval_eq_of_eq hu rfl hm.2 hi⟩⟩)))⟩
    · let m := max Cardinal.dominatingNumber Cichon.Baire.nonMeager
      have hm_inf : ℵ₀ ≤ m := le_max_of_le_left
        (Cardinal.aleph0_lt_boundingNumber.le.trans Cardinal.boundingNumber_le_dominatingNumber)
      calc #ℳ ≤ #𝒟 * (#𝒟 * #S) := Cardinal.mk_range_le.trans_eq (by simp [Cardinal.mk_prod])
        _ ≤ m * (m * m) := by
            rw [h𝒟_card, hS_card.trans Cichon.Baire.nonMeager_def.symm]
            exact mul_le_mul' (le_max_left _ _) (mul_le_mul' (le_max_left _ _) (le_max_right _ _))
        _ = m := by rw [Cardinal.mul_eq_max hm_inf hm_inf, max_self,
          Cardinal.mul_eq_max hm_inf hm_inf, max_self]
/-- **The Miller--Truss Theorem**: `add(ℳ) = min(𝔟, cov(ℳ))` and `cof(ℳ) = max(𝔡, non(ℳ))`. -/
theorem millerTrussTheorem_addMeager_eq_minBCovMeager :
    Cichon.Baire.addMeager = min Cardinal.boundingNumber PaperLib.Cardinal.Baire.covMeager ∧
      Cichon.Baire.cofMeager = max Cardinal.dominatingNumber Cichon.Baire.nonMeager :=
  ⟨addMeager_eq_min_bounding_covMeager, cofMeager_eq_max_dominating_nonMeager⟩

/-! ### Section 4: Rothberger Dualities, Bartoszyński Inequalities, and Cichoń's Diagram -/

private abbrev xorHomeo := TopologicalSpace.natBoolXorHomeomorph
private lemma cantorMeasure_preimage_xorHomeo (a : ℕ → Bool) (S : Set (ℕ → Bool)) :
    cantorMeasure (xorHomeo a ⁻¹' S) = cantorMeasure S := by
  have := cantorMeasure_isProbability
  refine MeasurePreserving.measure_preimage_emb ⟨(xorHomeo a).continuous.measurable,
    MeasureTheory.measure_ext_of_wordCylinder fun w ↦ by
      rw [Measure.map_apply (xorHomeo a).continuous.measurable (PiNat.measurableSet_wordCylinder w),
        show xorHomeo a ⁻¹' PiNat.wordCylinder w = PiNat.wordCylinder
          (List.ofFn fun i : Fin w.length ↦ xor (a i.1) w[i.1]) by
          ext x; simp only [mem_preimage, PiNat.mem_wordCylinder_iff, List.length_ofFn,
            List.getElem_ofFn, xorHomeo, TopologicalSpace.natBoolXorHomeomorph_apply]
          exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by
            cases a i <;> cases x i <;> cases w[i] <;> decide,
        cantorMeasure_wordCylinder, cantorMeasure_wordCylinder, List.length_ofFn]⟩
    (xorHomeo a).toMeasurableEquiv.measurableEmbedding S
private lemma isMeagre_preimage_xorHomeo (a : ℕ → Bool) {M : Set (ℕ → Bool)} (hM : IsMeagre M) :
    IsMeagre (xorHomeo a ⁻¹' M) :=
  (xorHomeo a).image_symm ▸ (xorHomeo a).symm.isEmbedding.isInducing.isMeagre_image hM
private noncomputable def qSeq (k : ℕ) : ℕ → Bool := PiNat.prependWord (wordList k) (fun _ ↦ false)
private noncomputable def rothbergerNull : Set (ℕ → Bool) :=
  ⋂ m : ℕ, ⋃ k : ℕ, PiNat.wordCylinder (List.ofFn fun i : Fin (m + k + 1) ↦ qSeq k i)
private lemma cantorMeasure_rothbergerNull : cantorMeasure rothbergerNull = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
  obtain ⟨m, hm⟩ := ENNReal.exists_inv_two_pow_lt (a := (ε : ℝ≥0∞)) (by exact_mod_cast hε.ne')
  exact (zero_add (ε : ℝ≥0∞)).symm ▸ (measure_mono (iInter_subset _ m)).trans
    (((measure_iUnion_le _).trans ((tsum_le_tsum fun _ ↦ by
      rw [cantorMeasure_wordCylinder, List.length_ofFn]).trans_eq (by
      rw [show (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + k + 1)) = (2⁻¹ : ℝ≥0∞) ^ (m + 1) *
          ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k by
            rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ ↦ by ring,
        ENNReal.tsum_geometric_two, pow_add, pow_one, mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]))).trans hm.le)
private lemma isMeagre_compl_rothbergerNull : IsMeagre rothbergerNullᶜ := by
  rw [rothbergerNull, compl_iInter]
  exact isMeagre_iUnion fun _ ↦ (isClosed_isNowhereDense_iff_compl.mpr
    ⟨by rw [compl_compl]; exact isOpen_iUnion fun _ ↦ PiNat.isOpen_wordCylinder _,
      by rw [compl_compl]; exact dense_iff_inter_open.mpr fun _ hUo ⟨y, hy⟩ ↦
        let ⟨L, hL⟩ := PiNat.exists_prefix_wordCylinder_subset_of_isOpen hUo hy
        let ⟨k, hk⟩ := wordList_surjective (List.ofFn fun i : Fin L ↦ y i)
        ⟨qSeq k, hL (hk ▸ PiNat.prependWord_mem_wordCylinder _ _), mem_iUnion.mpr
          ⟨k, PiNat.mem_wordCylinder_iff.mpr fun _ _ ↦ by rw [List.getElem_ofFn]⟩⟩⟩).2.isMeagre
private lemma cantorNonMeager_le_nonMeager : cantorNonMeager ≤ Cichon.Baire.nonMeager := by
  obtain ⟨A, hA, hc⟩ := csInf_mem (⟨#(Set.univ : Set (ℕ → ℕ)), Set.univ, fun h ↦
    not_isMeagre_of_isOpen isOpen_univ univ_nonempty (Cichon.Baire.mem_meagerIdeal_iff.mp h),
    rfl⟩ : {κ : Cardinal.{0} | ∃ A ∉ Cichon.Baire.meagerIdeal, #A = κ}.Nonempty)
  rw [← Cichon.Baire.nonMeager_def] at hc; rw [cantorNonMeager]
  exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨Descriptive.baireToCantor '' A, fun h ↦ hA
    (Cichon.Baire.mem_meagerIdeal_iff.mpr (isMeagre_baireToCantor_image.mp h)), rfl⟩)
    (Cardinal.mk_image_le.trans hc.le)
private lemma cantorNonMeager_nonempty :
    {κ : Cardinal.{0} | ∃ A : Set (ℕ → Bool), ¬ IsMeagre A ∧ #A = κ}.Nonempty :=
  ⟨#(Set.univ : Set (ℕ → Bool)), Set.univ, not_isMeagre_of_isOpen isOpen_univ univ_nonempty, rfl⟩
/-- **Rothberger's duality (`cov(𝒩) ≤ non(ℳ)`)**. -/
theorem covNull_le_nonMeager : Cichon.Lebesgue.covNull ≤ Cichon.Baire.nonMeager := by
  refine covNull_le_cantor.trans (cantorNonMeager_le_nonMeager.trans' ?_); by_contra! hlt
  obtain ⟨A, hAne, hAcard⟩ := csInf_mem cantorNonMeager_nonempty
  obtain ⟨y, hy⟩ : ∃ y, y ∉ ⋃₀ (Set.range fun x : A ↦ xorHomeo x.1 ⁻¹' rothbergerNull) := by
    by_contra! hall; exact not_le_of_gt ((Cardinal.mk_range_le.trans_eq hAcard).trans_lt hlt :
      #(Set.range fun x : A ↦ xorHomeo x.1 ⁻¹' rothbergerNull) < cantorCovNull)
      (csInf_le (OrderBot.bddBelow _) ⟨Set.range fun x : A ↦ xorHomeo x.1 ⁻¹' rothbergerNull,
        fun _ ⟨x, hE⟩ ↦ hE ▸ (cantorMeasure_preimage_xorHomeo x.1 _).trans
          cantorMeasure_rothbergerNull, eq_univ_iff_forall.mpr hall, rfl⟩ : cantorCovNull ≤ _)
  refine hAne ((isMeagre_preimage_xorHomeo y isMeagre_compl_rothbergerNull).mono fun x hx ↦ ?_)
  rw [mem_preimage, mem_compl_iff, show xorHomeo y x = xorHomeo x y from
    funext fun _ ↦ Bool.xor_comm _ _]
  exact fun hxN ↦ hy (mem_sUnion.mpr ⟨_, ⟨⟨x, hx⟩, rfl⟩, hxN⟩)
/-- **Rothberger's duality (`cov(ℳ) ≤ non(𝒩)`)**. -/
theorem covMeager_le_nonNull :
    PaperLib.Cardinal.Baire.covMeager ≤ Cardinal.lebesgueNonNullNumber := by
  rw [covMeager_eq_baire_covMeager]; refine cantorNonNull_le_nonNull.trans' ?_; by_contra! hlt
  obtain ⟨A, hAne, hAcard⟩ := csInf_mem cantorNonNull_nonempty
  obtain ⟨y, hy⟩ : ∃ y, y ∉ ⋃₀ (Set.range fun x : A ↦ xorHomeo x.1 ⁻¹' rothbergerNullᶜ) := by
    by_contra! hall; exact (Cardinal.lt_covMeager_iff_cantor.mp (hAcard ▸ hlt)) _
      Cardinal.mk_range_le (fun _ ⟨x, hE⟩ ↦ hE ▸ isMeagre_preimage_xorHomeo x.1
        isMeagre_compl_rothbergerNull) (eq_univ_iff_forall.mpr hall)
  exact hAne (measure_mono_null (fun x hx ↦ by_contra fun hxN ↦ hy (mem_sUnion.mpr ⟨_, ⟨⟨x, hx⟩,
    rfl⟩, by rwa [mem_preimage, mem_compl_iff, show xorHomeo x y = xorHomeo y x from
      funext fun _ ↦ Bool.xor_comm _ _]⟩))
    ((cantorMeasure_preimage_xorHomeo y rothbergerNull).trans cantorMeasure_rothbergerNull))
/-- **Slalom additivity bounds `𝔟`**: `slalomAdd ≤ Cardinal.boundingNumber`. -/
theorem slalomAdd_le_boundingNumber : slalomAdd ≤ Cardinal.boundingNumber :=
  let ⟨_, hB, hcard⟩ := Cardinal.exists_not_isEventuallyBoundedSeq_card_eq_boundingNumber
  hcard ▸ slalomAddOf_le_of_not_captured fun ⟨S, _, hcap⟩ ↦
    hB (Topology.isEventuallyBoundedSeq_iff.mpr ⟨fun n ↦ (S n).sup id, fun f hf ↦ (hcap f hf).mono
      fun _ hn ↦ Finset.le_sup (f := id) hn⟩)
/-- **`𝔡` bounds slalom cofinality**: `Cardinal.dominatingNumber ≤ slalomCof`. -/
theorem dominatingNumber_le_slalomCof : Cardinal.dominatingNumber ≤ slalomCof :=
  let ⟨𝒮, _, hcap, hcard⟩ := exists_capturing_slalomFamily_card_eq (h := fun n ↦ n + 1)
    (Eventually.of_forall fun n ↦ Nat.le_add_left 1 n)
  (Cardinal.dominatingNumber_le_of_isDominatingSeq
    (D := (fun S : ℕ → Finset ℕ ↦ fun n ↦ (S n).sup id) '' 𝒮)
    (Topology.isDominatingSeq_iff_le.mpr fun f ↦ let ⟨S, hS, hSf⟩ := hcap f
      ⟨fun n ↦ (S n).sup id, ⟨S, hS, rfl⟩, hSf.mono fun _ hn ↦ Finset.le_sup (f := id) hn⟩)).trans
    (Cardinal.mk_image_le.trans hcard.le)
private lemma strictMono_triSum : StrictMono (Nat.rec 0 fun n s ↦ s + (n + 1)) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_add_of_pos_right (Nat.succ_pos _)
private noncomputable def triEncode (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Encodable.encode (List.ofFn fun j : Fin (n + 1) ↦ f (Nat.rec 0 (fun m s ↦ s + (m + 1)) n + j.1))
private noncomputable def triDecode (S : ℕ → Finset ℕ) (r : ℕ) : ℕ :=
  let triSum : ℕ → ℕ := Nat.rec 0 fun n s ↦ s + (n + 1)
  let n := intervalIdx triSum strictMono_triSum r
  ((Encodable.decode (α := List ℕ) ((S n).toList.getD (r - triSum n) 0)).getD []).getD
    (r - triSum n) 0
private lemma exists_eq_triDecode_of_isSlalom {S : ℕ → Finset ℕ}
    (hS : IsSlalom (fun n ↦ n + 1) S) {f : ℕ → ℕ} (hcap : SlalomCaptures S (triEncode f)) :
    ∃ᶠ r in atTop, triDecode S r = f r := by
  rw [frequently_atTop]; intro R; obtain ⟨N, hN⟩ := eventually_atTop.mp hcap; let n := max R N
  let triSum : ℕ → ℕ := Nat.rec 0 fun m s ↦ s + (m + 1)
  obtain ⟨j, hj, hjt⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr (hN n (le_max_right R N)))
  have hj_lt : j < n + 1 := lt_of_lt_of_le (by simpa [Finset.length_toList] using hj) (hS n)
  refine ⟨triSum n + j, (le_max_left R N).trans ((strictMono_triSum.id_le n).trans
    (Nat.le_add_right _ _)), ?_⟩
  dsimp only [triDecode]; rw [intervalIdx_eq_of_mem strictMono_triSum rfl (Nat.le_add_right _ _)
      (by change triSum n + j < triSum n + (n + 1); omega), Nat.add_sub_cancel_left,
    show (S n).toList.getD j 0 = triEncode f n by rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some, hjt], triEncode, Encodable.encodek,
    Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj_lt),
    Option.getD_some, List.getElem_ofFn]
/-- **Slalom additivity bounds `cov(ℳ)`**: `slalomAdd ≤ PaperLib.Cardinal.Baire.covMeager`. -/
theorem slalomAdd_le_covMeager : slalomAdd ≤ PaperLib.Cardinal.Baire.covMeager := by
  rw [covMeager_eq_baire_covMeager]; by_contra! hlt
  obtain ⟨F, hF, hcard⟩ := Cardinal.exists_isEventuallyDifferentFamily_card_eq_covMeager
  obtain ⟨S, hS, hcap⟩ := exists_slalom_capturing_of_card_lt
    ((Cardinal.mk_image_le.trans_eq hcard).trans_lt hlt : #(triEncode '' F) < slalomAdd)
  obtain ⟨f, hf, hne⟩ := Topology.isEventuallyDifferentFamily_iff.mp hF (triDecode S)
  exact ((exists_eq_triDecode_of_isSlalom hS (hcap _ ⟨f, hf, rfl⟩)).and_eventually hne).exists.elim
    fun _ ⟨h1, h2⟩ ↦ h2 h1.symm
/-- **`non(ℳ)` bounds slalom cofinality**: `Cichon.Baire.nonMeager ≤ slalomCof`. -/
theorem nonMeager_le_slalomCof : Cichon.Baire.nonMeager ≤ slalomCof := by
  refine le_trans (b := cantorNonMeager) (by
    obtain ⟨A, hAne, hAcard⟩ := csInf_mem cantorNonMeager_nonempty
    rw [← cantorNonMeager] at hAcard; rw [Cichon.Baire.nonMeager_def]
    exact le_trans (csInf_le (OrderBot.bddBelow _) ⟨Descriptive.baireToCantor ⁻¹' A, fun h ↦ hAne
      (isMeagre_baireToCantor_preimage.mp (Cichon.Baire.mem_meagerIdeal_iff.mp h)), rfl⟩)
      ((Cardinal.mk_le_of_injective (f := fun x : ↥(Descriptive.baireToCantor ⁻¹' A) ↦
        (⟨Descriptive.baireToCantor x.1, x.2⟩ : A)) fun _ _ h ↦ Subtype.ext (by
          simpa [Descriptive.cantorToBaire_baireToCantor] using
            congrArg (fun z : A ↦ Descriptive.cantorToBaire z.1) h)).trans hAcard.le)) ?_
  obtain ⟨𝒟, h𝒟, h𝒟_card⟩ := Cardinal.exists_isDominatingSeq_card_eq_dominatingNumber
  obtain ⟨𝒮, h𝒮, hcap, h𝒮_card⟩ := exists_capturing_slalomFamily_card_eq (h := fun n ↦ n + 1)
    (Eventually.of_forall fun n ↦ Nat.le_add_left 1 n)
  let Y : Set (ℕ → Bool) := Set.range fun p : 𝒟 × 𝒮 ↦
    decodeInterval (strictMonoBound p.1.1) (strictMono_strictMonoBound p.1.1) (triDecode p.2.1)
  have hY_not : ¬ IsMeagre Y := fun hY ↦ by
    obtain ⟨k, x, hk, hk0, hsub⟩ := exists_meagerBlockSet_superset_of_isMeagre hY
    obtain ⟨d, hd, hdom⟩ := Topology.isDominatingSeq_iff.mp h𝒟 (k <| intervalIdx k hk · + 2)
    let u := strictMonoBound d; have hu := strictMono_strictMonoBound d
    obtain ⟨S, hS, hSf⟩ := hcap (triEncode (encodeInterval u x))
    obtain ⟨_, hr_eq, _, hi, hy_ne⟩ := ((exists_eq_triDecode_of_isSlalom (h𝒮 S hS)
      hSf).and_eventually (meagerBlockSet_subset_of_eventually_le hk hk0 (hdom.mono fun _ h ↦
      h.le) x (hsub ⟨(⟨d, hd⟩, ⟨S, hS⟩), rfl⟩))).exists
    exact hy_ne (decodeInterval_eq_of_eq hu rfl hr_eq.symm hi)
  have hinf : ℵ₀ ≤ slalomCof := Cardinal.aleph0_lt_boundingNumber.le.trans
    (Cardinal.boundingNumber_le_dominatingNumber.trans dominatingNumber_le_slalomCof)
  calc cantorNonMeager ≤ #Y := csInf_le (OrderBot.bddBelow _) ⟨Y, hY_not, rfl⟩
    _ ≤ #𝒟 * #𝒮 := Cardinal.mk_range_le.trans_eq (by simp [Cardinal.mk_prod])
    _ ≤ slalomCof * slalomCof := by
        rw [h𝒟_card, h𝒮_card]; exact mul_le_mul' dominatingNumber_le_slalomCof le_rfl
    _ = slalomCof := by rw [Cardinal.mul_eq_max hinf hinf, max_self]
/-- **Bartoszyński's vertical inequality (`add(𝒩) ≤ add(ℳ)`)**. -/
theorem addNull_le_addMeager : Cichon.Lebesgue.addNull ≤ Cichon.Baire.addMeager :=
  (slalomAdd_eq_addNull.symm.trans_le (le_min slalomAdd_le_boundingNumber
    slalomAdd_le_covMeager)).trans_eq addMeager_eq_min_bounding_covMeager.symm
/-- **Bartoszyński's vertical inequality (`cof(ℳ) ≤ cof(𝒩)`)**. -/
theorem cofMeager_le_cofNull : Cichon.Baire.cofMeager ≤ Cichon.Lebesgue.cofNull :=
  cofMeager_eq_max_dominating_nonMeager.trans_le ((max_le dominatingNumber_le_slalomCof
    nonMeager_le_slalomCof).trans_eq slalomCof_eq_cofNull)
/-- **Cichoń's complete 10-cardinal diagram** together with the Miller--Truss equalities
under standard Lean axioms. -/
theorem rothbergerFremlin_cichonCompleteTen_diagram :
    Cardinal.aleph 1 ≤ Cichon.Lebesgue.addNull ∧
      Cichon.Lebesgue.addNull ≤ Cichon.Lebesgue.covNull ∧
      Cichon.Lebesgue.addNull ≤ Cardinal.lebesgueNonNullNumber ∧
      Cichon.Lebesgue.addNull ≤ Cichon.Baire.addMeager ∧
      Cichon.Lebesgue.covNull ≤ Cichon.Baire.nonMeager ∧
      Cichon.Lebesgue.covNull ≤ Cichon.Lebesgue.cofNull ∧
      Cardinal.lebesgueNonNullNumber ≤ Cichon.Lebesgue.cofNull ∧
      Cichon.Baire.addMeager ≤ Cardinal.boundingNumber ∧
      Cichon.Baire.addMeager ≤ PaperLib.Cardinal.Baire.covMeager ∧
      Cichon.Baire.addMeager ≤ Cichon.Baire.nonMeager ∧
      Cardinal.boundingNumber ≤ Cardinal.dominatingNumber ∧
      Cardinal.boundingNumber ≤ Cichon.Baire.nonMeager ∧
      PaperLib.Cardinal.Baire.covMeager ≤ Cardinal.dominatingNumber ∧
      PaperLib.Cardinal.Baire.covMeager ≤ Cardinal.lebesgueNonNullNumber ∧
      PaperLib.Cardinal.Baire.covMeager ≤ Cichon.Baire.cofMeager ∧
      Cichon.Baire.nonMeager ≤ Cichon.Baire.cofMeager ∧
      Cardinal.dominatingNumber ≤ Cichon.Baire.cofMeager ∧
      Cichon.Baire.cofMeager ≤ Cichon.Lebesgue.cofNull ∧
      Cichon.Lebesgue.cofNull ≤ Cardinal.continuum ∧
      Cichon.Baire.addMeager = min Cardinal.boundingNumber PaperLib.Cardinal.Baire.covMeager ∧
      Cichon.Baire.cofMeager = max Cardinal.dominatingNumber Cichon.Baire.nonMeager :=
  ⟨Cichon.Lebesgue.aleph_one_le_addNull, Cichon.Lebesgue.addNull_le_covNull,
    Cichon.Lebesgue.addNull_le_lebesgueNonNullNumber, addNull_le_addMeager, covNull_le_nonMeager,
    Cichon.Lebesgue.covNull_le_cofNull, Cichon.Lebesgue.lebesgueNonNullNumber_le_cofNull,
    Cichon.Baire.addMeager_le_boundingNumber, Cichon.Baire.addMeager_le_covMeager,
    Cichon.Baire.addMeager_le_nonMeager, Cardinal.boundingNumber_le_dominatingNumber,
    Cichon.Baire.boundingNumber_le_nonMeager, Cichon.covMeager_baire_le_dominatingNumber,
    covMeager_le_nonNull, Cichon.Baire.covMeager_le_cofMeager,
    Cichon.Baire.nonMeager_le_cofMeager, Cichon.Baire.dominatingNumber_le_cofMeager,
    cofMeager_le_cofNull, Cichon.Lebesgue.cofNull_le_continuum,
    addMeager_eq_min_bounding_covMeager, cofMeager_eq_max_dominating_nonMeager⟩

end PaperLib.SetTheory.BartoszynskiWalksPcf

end
