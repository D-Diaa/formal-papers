/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sum

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paired Stop Sequences, Zero-Load Natural Blocks, and Removal Savings

Reusable combinatorial optimization infrastructure for Dial-a-Ride interior stop sequences,
onboard passenger load conservation, inter-route natural-block exchanges, and paired-stop removal
savings, proved unconditionally under standard Lean axioms:

1. **Paired pickup-and-delivery stops and cumulative onboard loads**: paired stop alphabet
   `PaperLib.DialARide.DARPStop` with disjoint-sum equivalence
   `PaperLib.DialARide.DARPStop.equivSum` and cardinality formula
   `PaperLib.DialARide.card_darpStop`, signed stop demands `PaperLib.DialARide.stopLoad`, valid
   paired stop sequences `PaperLib.DialARide.IsPairedStopSeq`, served request sets
   `PaperLib.DialARide.servedRequests`, prefix cumulative onboard loads
   `PaperLib.DialARide.cumLoad`, active onboard passenger sets
   `PaperLib.DialARide.activeRequests`, exact active-load identity
   `PaperLib.DialARide.IsPairedStopSeq.cumLoad_eq_sum_active`, nonnegativity, and zero-load cut
   splitting `PaperLib.DialARide.IsPairedStopSeq.split_of_cumLoad_eq_zero`.
2. **Zero-load natural sequence blocks and inter-route block exchange**: empty-vehicle natural
   blocks `PaperLib.DialARide.IsNaturalBlock`, contiguous subblock extraction
   `PaperLib.DialARide.extractBlock`, subblock splicing `PaperLib.DialARide.spliceBlock`,
   self-contained validity of extracted natural blocks
   `PaperLib.DialARide.IsPairedStopSeq.isPairedStopSeq_extractBlock`, and the inter-route
   natural-block exchange theorem `PaperLib.DialARide.IsPairedStopSeq.spliceBlock_exchange`
   preserving pairing, precedence, request disjointness, total served requests, and vehicle
   capacities.
3. **Route travel cost and exact paired-stop greedy removal saving**: consecutive-arc travel cost
   `PaperLib.DialARide.routeArcCost`, interior stop-pair deletion
   `PaperLib.DialARide.eraseStopPair`, closed-form adjacent and separated removal saving
   `PaperLib.DialARide.greedyRemovalSaving`, exact telescoping cost reduction
   `PaperLib.DialARide.routeArcCost_sub_eraseStopPair`, and triangle-inequality nonnegativity
   `PaperLib.DialARide.greedyRemovalSaving_nonneg`.

## Main definitions

- `PaperLib.DialARide.DARPStop`, `PaperLib.DialARide.DARPStop.request`,
  `PaperLib.DialARide.DARPStop.isPickup`, `PaperLib.DialARide.DARPStop.equivSum`,
  `PaperLib.DialARide.instFintypeDARPStop`, `PaperLib.DialARide.stopLoad`.
- `PaperLib.DialARide.IsPairedStopSeq`, `PaperLib.DialARide.servedRequests`,
  `PaperLib.DialARide.cumLoad`, `PaperLib.DialARide.activeRequests`.
- `PaperLib.DialARide.IsNaturalBlock`, `PaperLib.DialARide.extractBlock`,
  `PaperLib.DialARide.spliceBlock`.
- `PaperLib.DialARide.routeArcCost`, `PaperLib.DialARide.eraseStopPair`,
  `PaperLib.DialARide.greedyRemovalSaving`.

## Main results

- `PaperLib.DialARide.card_darpStop`, `PaperLib.DialARide.isPairedStopSeq_nil`,
  `PaperLib.DialARide.isPairedStopSeq_pair`, `PaperLib.DialARide.IsPairedStopSeq.append`,
  `PaperLib.DialARide.servedRequests_append`.
- `PaperLib.DialARide.cumLoad_succ_of_lt`, `PaperLib.DialARide.cumLoad_of_length_le`,
  `PaperLib.DialARide.activeRequests_length`,
  `PaperLib.DialARide.IsPairedStopSeq.cumLoad_eq_sum_active`,
  `PaperLib.DialARide.IsPairedStopSeq.cumLoad_length`,
  `PaperLib.DialARide.IsPairedStopSeq.cumLoad_nonneg`,
  `PaperLib.DialARide.IsPairedStopSeq.cumLoad_eq_zero_iff`,
  `PaperLib.DialARide.IsPairedStopSeq.split_of_cumLoad_eq_zero`,
  `PaperLib.DialARide.IsPairedStopSeq.cumLoad_eq_zero_iff_split`.
- `PaperLib.DialARide.spliceBlock_extractBlock_self`,
  `PaperLib.DialARide.IsPairedStopSeq.isPairedStopSeq_extractBlock`,
  `PaperLib.DialARide.IsPairedStopSeq.cumLoad_extractBlock_le`,
  `PaperLib.DialARide.IsPairedStopSeq.cumLoad_spliceBlock_le`,
  `PaperLib.DialARide.IsPairedStopSeq.spliceBlock_exchange`.
- `PaperLib.DialARide.routeArcCost_append_cons`, `PaperLib.DialARide.routeArcCost_sub_eraseIdx`,
  `PaperLib.DialARide.length_eraseStopPair`, `PaperLib.DialARide.greedyRemovalSaving_of_eq_succ`,
  `PaperLib.DialARide.greedyRemovalSaving_of_ne_succ`,
  `PaperLib.DialARide.routeArcCost_sub_eraseStopPair`,
  `PaperLib.DialARide.greedyRemovalSaving_nonneg`,
  `PaperLib.DialARide.routeArcCost_eraseStopPair_le`.

## References

- J. Desrosiers, Y. Dumas, and F. Soumis, *A Dynamic Programming Solution of the Large-Scale
  Single-Vehicle Dial-A-Ride Problem with Time Windows*, Amer. J. Math. Management Sci. **6**
  (1986), no. 3–4, 301–325, `doi:10.1080/01966324.1986.10737198`.
- D.-Z. Du and P. M. Pardalos (eds.), *Handbook of Combinatorial Optimization*, Springer, Boston,
  MA, 1999, `doi:10.1007/978-1-4757-3023-4`.
- G. Berbeglia, J.-F. Cordeau, I. Gribkovskaia, and G. Laporte, *Static pickup and delivery
  problems: a classification scheme and survey*, TOP **15** (2007), no. 1, 1–31,
  `doi:10.1007/s11750-007-0009-0`.
- I. Dumitrescu, S. Ropke, J.-F. Cordeau, and G. Laporte, *The traveling salesman problem with
  pickup and delivery: polyhedral results and a branch-and-cut algorithm*, Math. Program. **118**
  (2009), 269–309, `doi:10.1007/s10107-008-0234-9`.

## Tags

dial-a-ride, pickup and delivery, route operators, natural blocks, removal savings
-/

public section

namespace PaperLib.DialARide

/-! ### Paired pickup-and-delivery stops, paired stop sequences, and cumulative loads -/

/-- Paired pickup (`pickup r`) or delivery (`delivery r`) stop associated with request `r : R`. -/
inductive DARPStop (R : Type*) : Type _
  | /-- Pickup stop `r⁺` of request `r`. -/ pickup (r : R)
  | /-- Delivery stop `r⁻` of request `r`. -/ delivery (r : R)
  deriving DecidableEq, Repr

section StopAlphabet
variable {R : Type*}

/-- Underlying request `r : R` associated with a paired stop `s : DARPStop R`. -/
def DARPStop.request : DARPStop R → R
  | .pickup r => r | .delivery r => r

lemma DARPStop.request_def (s : DARPStop R) :
    s.request = match s with | .pickup r => r | .delivery r => r := by rfl

@[simp, grind =] lemma DARPStop.request_pickup (r : R) :
    (DARPStop.pickup r).request = r := by rfl

@[simp, grind =] lemma DARPStop.request_delivery (r : R) :
    (DARPStop.delivery r).request = r := by rfl

/-- Boolean indicator equal to `true` on pickup stops and `false` on delivery stops. -/
def DARPStop.isPickup : DARPStop R → Bool
  | .pickup _ => true | .delivery _ => false

lemma DARPStop.isPickup_def (s : DARPStop R) :
    s.isPickup = match s with | .pickup _ => true | .delivery _ => false := by rfl

@[simp, grind =] lemma DARPStop.isPickup_pickup (r : R) :
    (DARPStop.pickup r).isPickup = true := by rfl

@[simp, grind =] lemma DARPStop.isPickup_delivery (r : R) :
    (DARPStop.delivery r).isPickup = false := by rfl

/-- Canonical equivalence between the paired stop alphabet `DARPStop R` and `R ⊕ R`. -/
@[expose] def DARPStop.equivSum (R : Type*) : DARPStop R ≃ R ⊕ R where
  toFun | .pickup r => Sum.inl r | .delivery r => Sum.inr r
  invFun | Sum.inl r => .pickup r | Sum.inr r => .delivery r
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

@[simp, grind =] lemma DARPStop.equivSum_pickup (r : R) :
    DARPStop.equivSum R (.pickup r) = Sum.inl r := rfl

@[simp, grind =] lemma DARPStop.equivSum_delivery (r : R) :
    DARPStop.equivSum R (.delivery r) = Sum.inr r := rfl

@[simp, grind =] lemma DARPStop.equivSum_symm_inl (r : R) :
    (DARPStop.equivSum R).symm (Sum.inl r) = .pickup r := rfl

@[simp, grind =] lemma DARPStop.equivSum_symm_inr (r : R) :
    (DARPStop.equivSum R).symm (Sum.inr r) = .delivery r := rfl

/-- Finite paired-stop alphabet induced by a finite request type `R`. -/
instance instFintypeDARPStop [Fintype R] : Fintype (DARPStop R) :=
  Fintype.ofEquiv (R ⊕ R) (DARPStop.equivSum R).symm

/-- For any finite request type `R`, `DARPStop R` has cardinality `2 * Fintype.card R`. -/
@[simp] theorem card_darpStop [Fintype R] :
    Fintype.card (DARPStop R) = 2 * Fintype.card R := by
  rw [Fintype.card_congr (DARPStop.equivSum R), Fintype.card_sum, two_mul]

/-- Signed passenger demand change at a stop: `+dem r` at `pickup r` and `-dem r` at
`delivery r`. -/
def stopLoad (dem : R → ℝ) : DARPStop R → ℝ
  | .pickup r => dem r | .delivery r => -dem r

lemma stopLoad_def (dem : R → ℝ) (s : DARPStop R) :
    stopLoad dem s = match s with | .pickup r => dem r | .delivery r => -dem r := by rfl

@[simp, grind =] lemma stopLoad_pickup (dem : R → ℝ) (r : R) :
    stopLoad dem (.pickup r) = dem r := by rfl

@[simp, grind =] lemma stopLoad_delivery (dem : R → ℝ) (r : R) :
    stopLoad dem (.delivery r) = -dem r := by rfl

end StopAlphabet

section PairedStopSeq
variable {R : Type*}

/-- A stop list `seq : List (DARPStop R)` is a valid paired pickup-and-delivery stop sequence when
it contains no duplicate stops, every request appears as a pickup if and only if it appears as a
delivery, and every served request's pickup index strictly precedes its delivery index. -/
def IsPairedStopSeq (seq : List (DARPStop R)) : Prop :=
  seq.Nodup ∧
    (∀ r : R, DARPStop.pickup r ∈ seq ↔ DARPStop.delivery r ∈ seq) ∧
    (∀ r : R, DARPStop.pickup r ∈ seq →
      ∃ (i j : ℕ) (hi : i < seq.length) (hj : j < seq.length),
        i < j ∧ seq[i] = DARPStop.pickup r ∧ seq[j] = DARPStop.delivery r)

lemma isPairedStopSeq_def (seq : List (DARPStop R)) :
    IsPairedStopSeq seq ↔
      seq.Nodup ∧
        (∀ r : R, DARPStop.pickup r ∈ seq ↔ DARPStop.delivery r ∈ seq) ∧
        (∀ r : R, DARPStop.pickup r ∈ seq →
          ∃ (i j : ℕ) (hi : i < seq.length) (hj : j < seq.length),
            i < j ∧ seq[i] = DARPStop.pickup r ∧ seq[j] = DARPStop.delivery r) := Iff.rfl

/-- Every paired stop sequence has no duplicate entries. -/
lemma IsPairedStopSeq.nodup {seq : List (DARPStop R)} (h : IsPairedStopSeq seq) : seq.Nodup := h.1

/-- In a paired stop sequence, `pickup r` appears if and only if `delivery r` appears. -/
lemma IsPairedStopSeq.pickup_mem_iff_delivery_mem {seq : List (DARPStop R)}
    (h : IsPairedStopSeq seq) (r : R) :
    DARPStop.pickup r ∈ seq ↔ DARPStop.delivery r ∈ seq := h.2.1 r

/-- In a paired stop sequence, every served request `r` admits indices `i < j < seq.length` with
`seq[i] = pickup r` and `seq[j] = delivery r`. -/
lemma IsPairedStopSeq.exists_lt_indices {seq : List (DARPStop R)} (h : IsPairedStopSeq seq)
    {r : R} (hr : DARPStop.pickup r ∈ seq) :
    ∃ (i j : ℕ) (hi : i < seq.length) (hj : j < seq.length),
      i < j ∧ seq[i] = DARPStop.pickup r ∧ seq[j] = DARPStop.delivery r := h.2.2 r hr

/-- The empty stop sequence is a valid paired stop sequence. -/
@[simp] theorem isPairedStopSeq_nil : IsPairedStopSeq ([] : List (DARPStop R)) :=
  ⟨List.nodup_nil, fun r ↦ by simp, fun r hr ↦ by simp at hr⟩

/-- A single matched pair `[pickup r, delivery r]` is a valid paired stop sequence. -/
theorem isPairedStopSeq_pair (r : R) :
    IsPairedStopSeq [DARPStop.pickup r, DARPStop.delivery r] := by
  refine ⟨by simp, fun r' ↦ ?_, fun r' hr' ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, DARPStop.pickup.injEq,
      DARPStop.delivery.injEq, reduceCtorEq, false_or]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, DARPStop.pickup.injEq,
      reduceCtorEq] at hr'
    subst hr'; exact ⟨0, 1, by simp, by simp, by omega, rfl, rfl⟩

/-- Concatenating two valid paired stop sequences serving disjoint request sets yields a valid
paired stop sequence. -/
theorem IsPairedStopSeq.append {seq₁ seq₂ : List (DARPStop R)}
    (h₁ : IsPairedStopSeq seq₁) (h₂ : IsPairedStopSeq seq₂)
    (hdisj : ∀ r : R, DARPStop.pickup r ∈ seq₁ → DARPStop.pickup r ∉ seq₂) :
    IsPairedStopSeq (seq₁ ++ seq₂) := by
  have hlist_disj : List.Disjoint seq₁ seq₂ := by
    intro s hs₁ hs₂; cases s with
    | pickup r => exact hdisj r hs₁ hs₂
    | delivery r =>
        exact hdisj r ((h₁.pickup_mem_iff_delivery_mem r).2 hs₁)
          ((h₂.pickup_mem_iff_delivery_mem r).2 hs₂)
  refine ⟨List.nodup_append'.2 ⟨h₁.nodup, h₂.nodup, hlist_disj⟩, ?_, ?_⟩
  · intro r
    simp only [List.mem_append, h₁.pickup_mem_iff_delivery_mem r, h₂.pickup_mem_iff_delivery_mem r]
  · intro r hr
    rcases List.mem_append.1 hr with hr₁ | hr₂
    · rcases h₁.exists_lt_indices hr₁ with ⟨i, j, hi, hj, hij, hpi, hdj⟩
      have hi' : i < (seq₁ ++ seq₂).length := by rw [List.length_append]; omega
      have hj' : j < (seq₁ ++ seq₂).length := by rw [List.length_append]; omega
      exact ⟨i, j, hi', hj', hij,
        (List.getElem_append_left hi).trans hpi, (List.getElem_append_left hj).trans hdj⟩
    · rcases h₂.exists_lt_indices hr₂ with ⟨i, j, hi, hj, hij, hpi, hdj⟩
      have hi' : seq₁.length + i < (seq₁ ++ seq₂).length := by rw [List.length_append]; omega
      have hj' : seq₁.length + j < (seq₁ ++ seq₂).length := by rw [List.length_append]; omega
      refine ⟨seq₁.length + i, seq₁.length + j, hi', hj', by omega, ?_, ?_⟩
      · rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simpa [Nat.add_sub_cancel_left] using hpi
      · rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simpa [Nat.add_sub_cancel_left] using hdj

/-- In a paired stop sequence, if `delivery r` appears among the first `m` stops, then `pickup r`
also appears among the first `m` stops. -/
lemma IsPairedStopSeq.pickup_mem_take_of_delivery_mem_take {seq : List (DARPStop R)}
    (hvalid : IsPairedStopSeq seq) {m : ℕ} {r : R}
    (hdel : DARPStop.delivery r ∈ seq.take m) :
    DARPStop.pickup r ∈ seq.take m := by
  have hp_seq : DARPStop.pickup r ∈ seq :=
    (hvalid.pickup_mem_iff_delivery_mem r).2 (List.mem_of_mem_take hdel)
  rcases hvalid.exists_lt_indices hp_seq with ⟨i, j, hi, hj, hij, hpi, hdj⟩
  rcases List.getElem_of_mem hdel with ⟨k, hk, hgetk⟩
  rw [List.getElem_take] at hgetk
  have hk_seq : k < seq.length := by rw [List.length_take] at hk; omega
  have hkj : k = j :=
    (List.Nodup.getElem_inj_iff hvalid.nodup (hi := hk_seq) (hj := hj)).1 (hgetk.trans hdj.symm)
  have hi_take : i < (seq.take m).length := by omega
  have hmem : (seq.take m)[i] ∈ seq.take m := List.getElem_mem hi_take
  rwa [List.getElem_take, hpi] at hmem

end PairedStopSeq

section CumulativeLoads
variable {R : Type*}

/-- Finite set of requests served by `seq`, given by those `r : R` with `pickup r ∈ seq`. -/
noncomputable def servedRequests [Fintype R] (seq : List (DARPStop R)) : Finset R := by
  classical exact Finset.univ.filter fun r ↦ DARPStop.pickup r ∈ seq

lemma servedRequests_def [Fintype R] (seq : List (DARPStop R)) :
    servedRequests seq = by
      classical exact Finset.univ.filter fun r ↦ DARPStop.pickup r ∈ seq := by rfl

@[simp, grind =] lemma mem_servedRequests_iff [Fintype R] {seq : List (DARPStop R)} {r : R} :
    r ∈ servedRequests seq ↔ DARPStop.pickup r ∈ seq := by classical simp [servedRequests]

@[simp] lemma servedRequests_nil [Fintype R] : servedRequests ([] : List (DARPStop R)) = ∅ := by
  ext r; simp

/-- The served request set of a concatenated stop sequence is the union of the component served
request sets. -/
theorem servedRequests_append [Fintype R] [DecidableEq R] (seq₁ seq₂ : List (DARPStop R)) :
    servedRequests (seq₁ ++ seq₂) = servedRequests seq₁ ∪ servedRequests seq₂ := by
  ext r; simp

/-- Cumulative onboard passenger load after the first `m` stops of `seq`. -/
def cumLoad (dem : R → ℝ) (seq : List (DARPStop R)) (m : ℕ) : ℝ :=
  ((seq.take m).map (stopLoad dem)).sum

lemma cumLoad_def (dem : R → ℝ) (seq : List (DARPStop R)) (m : ℕ) :
    cumLoad dem seq m = ((seq.take m).map (stopLoad dem)).sum := by rfl

@[simp, grind =] lemma cumLoad_zero (dem : R → ℝ) (seq : List (DARPStop R)) :
    cumLoad dem seq 0 = 0 := by simp [cumLoad]

@[simp, grind =] lemma cumLoad_nil (dem : R → ℝ) (m : ℕ) :
    cumLoad dem ([] : List (DARPStop R)) m = 0 := by simp [cumLoad]

/-- Stepping past stop `m < seq.length` changes `cumLoad` by `stopLoad dem seq[m]`. -/
theorem cumLoad_succ_of_lt (dem : R → ℝ) (seq : List (DARPStop R)) {m : ℕ}
    (hm : m < seq.length) :
    cumLoad dem seq (m + 1) = cumLoad dem seq m + stopLoad dem seq[m] := by
  have htake : seq.take (m + 1) = seq.take m ++ [seq[m]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hm]; rfl
  rw [cumLoad_def, cumLoad_def, htake, List.map_append, List.sum_append]; simp

/-- Beyond `seq.length`, `cumLoad` stabilizes at `cumLoad dem seq seq.length`. -/
theorem cumLoad_of_length_le (dem : R → ℝ) (seq : List (DARPStop R)) {m : ℕ}
    (hm : seq.length ≤ m) :
    cumLoad dem seq m = cumLoad dem seq seq.length := by
  simp [cumLoad, List.take_of_length_le hm]

/-- For `m ≤ seq₁.length`, `cumLoad` on `seq₁ ++ seq₂` depends only on `seq₁`. -/
lemma cumLoad_append_of_le (dem : R → ℝ) (seq₁ seq₂ : List (DARPStop R)) {m : ℕ}
    (hm : m ≤ seq₁.length) :
    cumLoad dem (seq₁ ++ seq₂) m = cumLoad dem seq₁ m := by
  simp [cumLoad, List.take_append_of_le_length hm]

/-- For `seq₁.length ≤ m`, `cumLoad` on `seq₁ ++ seq₂` adds the total load of `seq₁` to the prefix
load of `seq₂`. -/
lemma cumLoad_append_of_ge (dem : R → ℝ) (seq₁ seq₂ : List (DARPStop R)) {m : ℕ}
    (hm : seq₁.length ≤ m) :
    cumLoad dem (seq₁ ++ seq₂) m =
      cumLoad dem seq₁ seq₁.length + cumLoad dem seq₂ (m - seq₁.length) := by
  rw [cumLoad_def, cumLoad_def, cumLoad_def, List.take_append, List.take_of_length_le hm,
    List.take_length, List.map_append, List.sum_append]

/-- Finite set of requests onboard after the first `m` stops of `seq`: requests picked up in
`seq.take m` and delivered in `seq.drop m`. -/
noncomputable def activeRequests [Fintype R] (seq : List (DARPStop R)) (m : ℕ) : Finset R := by
  classical
  exact Finset.univ.filter fun r ↦ DARPStop.pickup r ∈ seq.take m ∧ DARPStop.delivery r ∈ seq.drop m

lemma activeRequests_def [Fintype R] (seq : List (DARPStop R)) (m : ℕ) :
    activeRequests seq m = by
      classical
      exact Finset.univ.filter fun r ↦
        DARPStop.pickup r ∈ seq.take m ∧ DARPStop.delivery r ∈ seq.drop m := by rfl

@[simp, grind =] lemma mem_activeRequests_iff [Fintype R] {seq : List (DARPStop R)} {m : ℕ}
    {r : R} :
    r ∈ activeRequests seq m ↔
      DARPStop.pickup r ∈ seq.take m ∧ DARPStop.delivery r ∈ seq.drop m := by
  classical simp [activeRequests]

@[simp] lemma activeRequests_zero [Fintype R] (seq : List (DARPStop R)) :
    activeRequests seq 0 = ∅ := by ext r; simp

/-- At the end of `seq` (`m = seq.length`), no requests remain onboard. -/
@[simp] theorem activeRequests_length [Fintype R] (seq : List (DARPStop R)) :
    activeRequests seq seq.length = ∅ := by ext r; simp

private noncomputable def activeReqFinset (seq : List (DARPStop R)) (m : ℕ) : Finset R := by
  classical
  exact ((seq.take m).map DARPStop.request).toFinset.filter fun r ↦
    DARPStop.pickup r ∈ seq.take m ∧ DARPStop.delivery r ∈ seq.drop m

private lemma mem_activeReqFinset_iff {seq : List (DARPStop R)} {m : ℕ} {r : R} :
    r ∈ activeReqFinset seq m ↔
      DARPStop.pickup r ∈ seq.take m ∧ DARPStop.delivery r ∈ seq.drop m := by
  classical
  simp only [activeReqFinset, Finset.mem_filter, List.mem_toFinset, List.mem_map]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨.pickup r, h.1, rfl⟩, h⟩⟩

private lemma activeRequests_eq_activeReqFinset [Fintype R] (seq : List (DARPStop R)) (m : ℕ) :
    activeRequests seq m = activeReqFinset seq m := by
  ext r; rw [mem_activeRequests_iff, mem_activeReqFinset_iff]

private lemma not_mem_take_and_drop_succ_of_nodup {α : Type*} {seq : List α} (hnodup : seq.Nodup)
    {m : ℕ} (hm : m < seq.length) :
    seq[m] ∉ seq.take m ∧ seq[m] ∉ seq.drop (m + 1) := by
  have hdecomp : seq.take m ++ (seq[m] :: seq.drop (m + 1)) = seq := by
    rw [← List.drop_eq_getElem_cons hm, List.take_append_drop]
  rcases List.nodup_append'.1 (hdecomp.symm ▸ hnodup) with ⟨_, hcons, hdisj⟩
  exact ⟨fun hmem ↦ hdisj hmem List.mem_cons_self, (List.nodup_cons.1 hcons).1⟩

private lemma cumLoad_eq_sum_activeReqFinset {seq : List (DARPStop R)}
    (hvalid : IsPairedStopSeq seq) (dem : R → ℝ) {m : ℕ} (hm : m ≤ seq.length) :
    cumLoad dem seq m = ∑ r ∈ activeReqFinset seq m, dem r := by
  classical
  induction m with
  | zero =>
      have hemp : activeReqFinset seq 0 = ∅ := by ext r; simp [mem_activeReqFinset_iff]
      simp [hemp]
  | succ m ih =>
      have hm_lt : m < seq.length := Nat.lt_of_succ_le hm
      rw [cumLoad_succ_of_lt dem seq hm_lt, ih hm_lt.le]
      rcases not_mem_take_and_drop_succ_of_nodup hvalid.nodup hm_lt with ⟨hnot_take, hnot_drop⟩
      have htake_succ : seq.take (m + 1) = seq.take m ++ [seq[m]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hm_lt]; rfl
      have hdrop_eq : seq.drop m = seq[m] :: seq.drop (m + 1) := List.drop_eq_getElem_cons hm_lt
      cases hs : seq[m] with
      | pickup r₀ =>
          have hr₀_not_act : r₀ ∉ activeReqFinset seq m := by
            rw [mem_activeReqFinset_iff]; exact fun ⟨hp, _⟩ ↦ hnot_take (hs ▸ hp)
          rcases hvalid.exists_lt_indices (hs ▸ List.getElem_mem hm_lt) with
            ⟨i, j, hi, hj, hij, hpi, hdj⟩
          have him : i = m :=
            (List.Nodup.getElem_inj_iff hvalid.nodup (hi := hi) (hj := hm_lt)).1 (hpi.trans hs.symm)
          have hdel_drop : DARPStop.delivery r₀ ∈ seq.drop (m + 1) := by
            have hj_drop : j - (m + 1) < (seq.drop (m + 1)).length := by
              rw [List.length_drop]; omega
            have hmem := List.getElem_mem hj_drop
            rw [List.getElem_drop] at hmem
            have hidx : m + 1 + (j - (m + 1)) = j := by omega
            simpa [hidx, hdj] using hmem
          have hact_succ : activeReqFinset seq (m + 1) = insert r₀ (activeReqFinset seq m) := by
            ext r
            rw [mem_activeReqFinset_iff, Finset.mem_insert, mem_activeReqFinset_iff,
              htake_succ, hdrop_eq, hs]
            by_cases hrr : r = r₀
            · subst hrr; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨by simp, hdel_drop⟩⟩
            · simp [hrr]
          rw [hact_succ, Finset.sum_insert hr₀_not_act, stopLoad_pickup]; ring
      | delivery r₀ =>
          have hr₀_pick_seq : DARPStop.pickup r₀ ∈ seq :=
            (hvalid.pickup_mem_iff_delivery_mem r₀).2 (hs ▸ List.getElem_mem hm_lt)
          rcases hvalid.exists_lt_indices hr₀_pick_seq with ⟨i, j, hi, hj, hij, hpi, hdj⟩
          have hjm : j = m :=
            (List.Nodup.getElem_inj_iff hvalid.nodup (hi := hj) (hj := hm_lt)).1 (hdj.trans hs.symm)
          have hpick_take : DARPStop.pickup r₀ ∈ seq.take m := by
            have hi_take : i < (seq.take m).length := by rw [List.length_take]; omega
            have hmem := List.getElem_mem hi_take
            rwa [List.getElem_take, hpi] at hmem
          have hr₀_act : r₀ ∈ activeReqFinset seq m := by
            rw [mem_activeReqFinset_iff, hdrop_eq, hs]; exact ⟨hpick_take, List.mem_cons_self⟩
          have hact_succ : activeReqFinset seq (m + 1) = (activeReqFinset seq m).erase r₀ := by
            ext r
            rw [mem_activeReqFinset_iff, Finset.mem_erase, mem_activeReqFinset_iff,
              htake_succ, hdrop_eq, hs]
            by_cases hrr : r = r₀
            · subst hrr
              have hnot_del : DARPStop.delivery r ∉ seq.drop (m + 1) := hs ▸ hnot_drop
              simp [hnot_del]
            · simp [hrr]
          rw [hact_succ, stopLoad_delivery]
          linarith [Finset.add_sum_erase (activeReqFinset seq m) dem hr₀_act]

/-- **Active-Passenger Load Identity**: after the first `m ≤ seq.length` stops of a valid paired
stop sequence `seq`, the cumulative onboard load equals the sum of demands over `activeRequests`. -/
theorem IsPairedStopSeq.cumLoad_eq_sum_active [Fintype R] {seq : List (DARPStop R)}
    (hvalid : IsPairedStopSeq seq) (dem : R → ℝ) {m : ℕ} (hm : m ≤ seq.length) :
    cumLoad dem seq m = ∑ r ∈ activeRequests seq m, dem r := by
  rw [activeRequests_eq_activeReqFinset]; exact cumLoad_eq_sum_activeReqFinset hvalid dem hm

/-- At the end of a valid paired stop sequence, the cumulative onboard load returns to `0`. -/
theorem IsPairedStopSeq.cumLoad_length {seq : List (DARPStop R)}
    (hvalid : IsPairedStopSeq seq) (dem : R → ℝ) :
    cumLoad dem seq seq.length = 0 := by
  have hemp : activeReqFinset seq seq.length = ∅ := by ext r; simp [mem_activeReqFinset_iff]
  rw [cumLoad_eq_sum_activeReqFinset hvalid dem le_rfl, hemp, Finset.sum_empty]

/-- Under nonnegative demands, cumulative onboard load along a valid paired stop sequence is
nonnegative at every index `m`. -/
theorem IsPairedStopSeq.cumLoad_nonneg {seq : List (DARPStop R)}
    (hvalid : IsPairedStopSeq seq) {dem : R → ℝ} (hdem : ∀ r, 0 ≤ dem r) (m : ℕ) :
    0 ≤ cumLoad dem seq m := by
  by_cases hm : m ≤ seq.length
  · rw [cumLoad_eq_sum_activeReqFinset hvalid dem hm]; exact Finset.sum_nonneg fun r _ ↦ hdem r
  · rw [cumLoad_of_length_le dem seq (le_of_not_ge hm), hvalid.cumLoad_length dem]

/-- Under strictly positive passenger demands, `cumLoad dem seq m = 0` for `m ≤ seq.length` holds if
and only if `activeRequests seq m = ∅`. -/
theorem IsPairedStopSeq.cumLoad_eq_zero_iff [Fintype R] {seq : List (DARPStop R)}
    (hvalid : IsPairedStopSeq seq) {dem : R → ℝ} (hdem : ∀ r, 0 < dem r)
    {m : ℕ} (hm : m ≤ seq.length) :
    cumLoad dem seq m = 0 ↔ activeRequests seq m = ∅ := by
  rw [hvalid.cumLoad_eq_sum_active dem hm,
    Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ (hdem r).le), Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h r hr ↦ (hdem r).ne' (h r hr), fun h r hr ↦ False.elim (h r hr)⟩

private lemma split_of_cumLoad_eq_zero_aux {seq : List (DARPStop R)}
    (hvalid : IsPairedStopSeq seq) {dem : R → ℝ} (hdem : ∀ r, 0 < dem r)
    {m : ℕ} (hm : m ≤ seq.length) (hz : cumLoad dem seq m = 0) :
    IsPairedStopSeq (seq.take m) ∧
      IsPairedStopSeq (seq.drop m) ∧
      List.Disjoint (seq.take m) (seq.drop m) := by
  have hsum := (cumLoad_eq_sum_activeReqFinset hvalid dem hm).symm.trans hz
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ (hdem r).le)).1 hsum
  have hno_cross : ∀ r : R,
      ¬ (DARPStop.pickup r ∈ seq.take m ∧ DARPStop.delivery r ∈ seq.drop m) :=
    fun r hcross ↦ (hdem r).ne' (hzero r (mem_activeReqFinset_iff.2 hcross))
  have hnd_split : (seq.take m ++ seq.drop m).Nodup := by
    rw [List.take_append_drop]; exact hvalid.nodup
  rcases List.nodup_append'.1 hnd_split with ⟨hnd_take, hnd_drop, hlist_disj⟩
  have hpair_take : ∀ r : R,
      DARPStop.pickup r ∈ seq.take m ↔ DARPStop.delivery r ∈ seq.take m := by
    intro r
    refine ⟨fun hp_take ↦ ?_, hvalid.pickup_mem_take_of_delivery_mem_take⟩
    have hdel_seq := (hvalid.pickup_mem_iff_delivery_mem r).1 (List.mem_of_mem_take hp_take)
    rw [← List.take_append_drop m seq, List.mem_append] at hdel_seq
    exact hdel_seq.resolve_right fun hdel_drop ↦ hno_cross r ⟨hp_take, hdel_drop⟩
  have hpair_drop : ∀ r : R,
      DARPStop.pickup r ∈ seq.drop m ↔ DARPStop.delivery r ∈ seq.drop m := by
    intro r; refine ⟨fun hp_drop ↦ ?_, fun hdel_drop ↦ ?_⟩
    · have hdel_seq := (hvalid.pickup_mem_iff_delivery_mem r).1 (List.mem_of_mem_drop hp_drop)
      rw [← List.take_append_drop m seq, List.mem_append] at hdel_seq
      exact hdel_seq.resolve_left fun hdel_take ↦ hlist_disj ((hpair_take r).2 hdel_take) hp_drop
    · have hp_seq := (hvalid.pickup_mem_iff_delivery_mem r).2 (List.mem_of_mem_drop hdel_drop)
      rw [← List.take_append_drop m seq, List.mem_append] at hp_seq
      exact hp_seq.resolve_left fun hp_take ↦ hno_cross r ⟨hp_take, hdel_drop⟩
  have hvalid_take : IsPairedStopSeq (seq.take m) := by
    refine ⟨hnd_take, hpair_take, fun r hp_take ↦ ?_⟩
    rcases hvalid.exists_lt_indices (List.mem_of_mem_take hp_take) with
      ⟨i, j, hi, hj, hij, hpi, hdj⟩
    rcases List.getElem_of_mem ((hpair_take r).1 hp_take) with ⟨k, hk, hgetk⟩
    rw [List.getElem_take] at hgetk
    have hk_seq : k < seq.length := by rw [List.length_take] at hk; omega
    have hkj : k = j :=
      (List.Nodup.getElem_inj_iff hvalid.nodup (hi := hk_seq) (hj := hj)).1 (hgetk.trans hdj.symm)
    exact ⟨i, j, by omega, by omega, hij,
      (List.getElem_take (i := i)).trans hpi, (List.getElem_take (i := j)).trans hdj⟩
  have hvalid_drop : IsPairedStopSeq (seq.drop m) := by
    refine ⟨hnd_drop, hpair_drop, fun r hp_drop ↦ ?_⟩
    rcases hvalid.exists_lt_indices (List.mem_of_mem_drop hp_drop) with
      ⟨i, j, hi, hj, hij, hpi, hdj⟩
    rcases List.getElem_of_mem hp_drop with ⟨k, hk, hgetk⟩
    rw [List.getElem_drop] at hgetk
    have hmk_seq : m + k < seq.length := by rw [List.length_drop] at hk; omega
    have hki : m + k = i :=
      (List.Nodup.getElem_inj_iff hvalid.nodup (hi := hmk_seq) (hj := hi)).1 (hgetk.trans hpi.symm)
    have hi_drop : i - m < (seq.drop m).length := by rw [List.length_drop]; omega
    have hj_drop : j - m < (seq.drop m).length := by rw [List.length_drop]; omega
    refine ⟨i - m, j - m, hi_drop, hj_drop, by omega, ?_, ?_⟩
    · rw [List.getElem_drop]; have hidx : m + (i - m) = i := by omega
      simpa [hidx] using hpi
    · rw [List.getElem_drop]; have hidx : m + (j - m) = j := by omega
      simpa [hidx] using hdj
  exact ⟨hvalid_take, hvalid_drop, hlist_disj⟩

/-- **Zero-Load Cut Splitting**: under strictly positive demands, a cut `m ≤ seq.length` with
`cumLoad dem seq m = 0` splits `seq` into valid paired stop sequences `seq.take m` and `seq.drop m`
serving disjoint request sets. -/
theorem IsPairedStopSeq.split_of_cumLoad_eq_zero [Fintype R] {seq : List (DARPStop R)}
    (hvalid : IsPairedStopSeq seq) {dem : R → ℝ} (hdem : ∀ r, 0 < dem r)
    {m : ℕ} (hm : m ≤ seq.length) (hz : cumLoad dem seq m = 0) :
    IsPairedStopSeq (seq.take m) ∧
      IsPairedStopSeq (seq.drop m) ∧
      Disjoint (servedRequests (seq.take m)) (servedRequests (seq.drop m)) := by
  rcases split_of_cumLoad_eq_zero_aux hvalid hdem hm hz with ⟨htake, hdrop, hlist_disj⟩
  exact ⟨htake, hdrop, Finset.disjoint_left.2 fun r h₁ h₂ ↦
    hlist_disj (mem_servedRequests_iff.1 h₁) (mem_servedRequests_iff.1 h₂)⟩

/-- Full zero-load cut equivalence: under strictly positive demands, `cumLoad dem seq m = 0` for
`m ≤ seq.length` holds if and only if `seq.take m` and `seq.drop m` are valid paired stop sequences
serving disjoint request sets. -/
theorem IsPairedStopSeq.cumLoad_eq_zero_iff_split [Fintype R] {seq : List (DARPStop R)}
    (hvalid : IsPairedStopSeq seq) {dem : R → ℝ} (hdem : ∀ r, 0 < dem r)
    {m : ℕ} (hm : m ≤ seq.length) :
    cumLoad dem seq m = 0 ↔
      IsPairedStopSeq (seq.take m) ∧
        IsPairedStopSeq (seq.drop m) ∧
        Disjoint (servedRequests (seq.take m)) (servedRequests (seq.drop m)) := by
  refine ⟨hvalid.split_of_cumLoad_eq_zero hdem hm, fun ⟨htake, _, _⟩ ↦ ?_⟩
  simpa [cumLoad, List.length_take_of_le hm, List.take_take] using htake.cumLoad_length dem

end CumulativeLoads

/-! ### Zero-load natural sequence blocks and inter-route block exchange -/

section NaturalBlocks

/-- A contiguous subblock `[a, b)` of `seq` is a natural sequence block with respect to `dem` when
`a ≤ b ≤ seq.length` and the vehicle carries zero onboard load at both endpoints `a` and `b`. -/
def IsNaturalBlock {R : Type*} (dem : R → ℝ) (seq : List (DARPStop R)) (a b : ℕ) : Prop :=
  a ≤ b ∧ b ≤ seq.length ∧ cumLoad dem seq a = 0 ∧ cumLoad dem seq b = 0

lemma isNaturalBlock_def {R : Type*} (dem : R → ℝ) (seq : List (DARPStop R)) (a b : ℕ) :
    IsNaturalBlock dem seq a b ↔
      a ≤ b ∧ b ≤ seq.length ∧ cumLoad dem seq a = 0 ∧ cumLoad dem seq b = 0 := Iff.rfl

/-- Contiguous subblock `(seq.take b).drop a` covering positions `a` through `b - 1` of `seq`. -/
def extractBlock {α : Type*} (seq : List α) (a b : ℕ) : List α := (seq.take b).drop a

lemma extractBlock_def {α : Type*} (seq : List α) (a b : ℕ) :
    extractBlock seq a b = (seq.take b).drop a := by rfl

@[simp, grind =] lemma length_extractBlock {α : Type*} (seq : List α) (a b : ℕ) :
    (extractBlock seq a b).length = min b seq.length - a := by simp [extractBlock]

@[simp] lemma extractBlock_self {α : Type*} (seq : List α) (a : ℕ) :
    extractBlock seq a a = [] := by simp [extractBlock, List.drop_of_length_le]

@[simp] lemma extractBlock_zero_length {α : Type*} (seq : List α) :
    extractBlock seq 0 seq.length = seq := by simp [extractBlock]

/-- Replaces the contiguous subblock `[a, b)` of `seq` with `mid`. -/
def spliceBlock {α : Type*} (seq : List α) (a b : ℕ) (mid : List α) : List α :=
  seq.take a ++ mid ++ seq.drop b

lemma spliceBlock_def {α : Type*} (seq : List α) (a b : ℕ) (mid : List α) :
    spliceBlock seq a b mid = seq.take a ++ mid ++ seq.drop b := by rfl

/-- Splicing `extractBlock seq a b` back into `[a, b)` for `a ≤ b` recovers `seq` identically. -/
@[simp] theorem spliceBlock_extractBlock_self {α : Type*} (seq : List α) {a b : ℕ}
    (hab : a ≤ b) :
    spliceBlock seq a b (extractBlock seq a b) = seq := by
  have htake : seq.take a = (seq.take b).take a := by rw [List.take_take, Nat.min_eq_left hab]
  rw [spliceBlock_def, extractBlock_def, htake, List.take_append_drop, List.take_append_drop]

private lemma mem_take_of_mem_extractBlock {α : Type*} {seq : List α} {a b : ℕ} {x : α}
    (hx : x ∈ extractBlock seq a b) : x ∈ seq.take b := List.mem_of_mem_drop hx

private lemma mem_of_mem_extractBlock {α : Type*} {seq : List α} {a b : ℕ} {x : α}
    (hx : x ∈ extractBlock seq a b) : x ∈ seq :=
  List.mem_of_mem_take (mem_take_of_mem_extractBlock hx)

/-- Under strictly positive passenger demands, every natural sequence block of a valid paired stop
sequence is itself a valid paired stop sequence. -/
theorem IsPairedStopSeq.isPairedStopSeq_extractBlock {R : Type*}
    {seq : List (DARPStop R)} (hvalid : IsPairedStopSeq seq) {dem : R → ℝ}
    (hdem : ∀ r, 0 < dem r) {a b : ℕ} (hblk : IsNaturalBlock dem seq a b) :
    IsPairedStopSeq (extractBlock seq a b) := by
  rcases hblk with ⟨hab, hb, hza, hzb⟩
  rcases split_of_cumLoad_eq_zero_aux hvalid hdem hb hzb with ⟨htake_b, _, _⟩
  have ha_le_b : a ≤ (seq.take b).length := by rw [List.length_take_of_le hb]; exact hab
  have hza_take : cumLoad dem (seq.take b) a = 0 := by
    simpa [cumLoad, List.take_take, Nat.min_eq_left hab] using hza
  exact (split_of_cumLoad_eq_zero_aux htake_b hdem ha_le_b hza_take).2.1

private lemma decompose_of_isNaturalBlock {R : Type*} [Fintype R] {seq : List (DARPStop R)}
    (hvalid : IsPairedStopSeq seq) {dem : R → ℝ} (hdem : ∀ r, 0 < dem r)
    {a b : ℕ} (hblk : IsNaturalBlock dem seq a b) :
    IsPairedStopSeq (seq.take a) ∧
      IsPairedStopSeq (extractBlock seq a b) ∧
      IsPairedStopSeq (seq.drop b) ∧
      Disjoint (servedRequests (seq.take a)) (servedRequests (extractBlock seq a b)) ∧
      Disjoint (servedRequests (seq.take a)) (servedRequests (seq.drop b)) ∧
      Disjoint (servedRequests (extractBlock seq a b)) (servedRequests (seq.drop b)) := by
  rcases hblk with ⟨hab, hb, hza, hzb⟩
  rcases hvalid.split_of_cumLoad_eq_zero hdem hb hzb with ⟨htake_b, hdrop_b, hdisj_b⟩
  have ha_le_b : a ≤ (seq.take b).length := by rw [List.length_take_of_le hb]; exact hab
  have hza_take : cumLoad dem (seq.take b) a = 0 := by
    simpa [cumLoad, List.take_take, Nat.min_eq_left hab] using hza
  rcases htake_b.split_of_cumLoad_eq_zero hdem ha_le_b hza_take with ⟨htake_ab, hdrop_ab, hdisj_ab⟩
  have htake_eq : (seq.take b).take a = seq.take a := by rw [List.take_take, Nat.min_eq_left hab]
  rw [htake_eq] at htake_ab hdisj_ab
  have hsub_take : servedRequests (seq.take a) ≤ servedRequests (seq.take b) := by
    intro r hr; rw [mem_servedRequests_iff] at hr ⊢
    rw [← htake_eq] at hr; exact List.mem_of_mem_take hr
  have hsub_ext : servedRequests (extractBlock seq a b) ≤ servedRequests (seq.take b) := by
    intro r hr; rw [mem_servedRequests_iff] at hr ⊢; exact mem_take_of_mem_extractBlock hr
  exact ⟨htake_ab, hdrop_ab, hdrop_b, hdisj_ab,
    Disjoint.mono_left hsub_take hdisj_b, Disjoint.mono_left hsub_ext hdisj_b⟩

/-- The internal cumulative loads of any natural sequence block `extractBlock seq a b` are bounded
above by any uniform capacity bound `C` respected by `seq`. -/
theorem IsPairedStopSeq.cumLoad_extractBlock_le {R : Type*} {seq : List (DARPStop R)}
    {dem : R → ℝ} {a b : ℕ} (hblk : IsNaturalBlock dem seq a b) {C : ℝ}
    (hcap : ∀ m, cumLoad dem seq m ≤ C) (m : ℕ) :
    cumLoad dem (extractBlock seq a b) m ≤ C := by
  rcases hblk with ⟨hab, hb, hza, hzb⟩
  have h0 : 0 ≤ C := by simpa [cumLoad_zero] using hcap 0
  have hlen_ext : (extractBlock seq a b).length = b - a := by simp [Nat.min_eq_left hb]
  have hlen_a : (seq.take a).length = a := List.length_take_of_le (hab.trans hb)
  have hza_part : cumLoad dem (seq.take a) a = 0 := by simpa [cumLoad, List.take_take] using hza
  have hsplit : seq.take b = seq.take a ++ extractBlock seq a b := by
    have htake : seq.take a = (seq.take b).take a := by rw [List.take_take, Nat.min_eq_left hab]
    rw [htake, extractBlock_def, List.take_append_drop]
  by_cases hm : m ≤ b - a
  · have hstep := cumLoad_append_of_ge dem (seq.take a) (extractBlock seq a b)
      (m := a + m) (by omega)
    rw [← hsplit, hlen_a, hza_part, zero_add, Nat.add_sub_cancel_left] at hstep
    have htake_b : cumLoad dem (seq.take b) (a + m) = cumLoad dem seq (a + m) := by
      have ham : a + m ≤ b := by omega
      simp [cumLoad, List.take_take, Nat.min_eq_left ham]
    rw [← hstep, htake_b]; exact hcap (a + m)
  · have hge : (extractBlock seq a b).length ≤ m := by omega
    rw [cumLoad_of_length_le dem _ hge]
    have hzb_part : cumLoad dem (seq.take b) b = 0 := by simpa [cumLoad, List.take_take] using hzb
    have hstep := cumLoad_append_of_ge dem (seq.take a) (extractBlock seq a b)
      (m := b) (by omega)
    rw [← hsplit, hzb_part, hlen_a, hza_part, zero_add, ← hlen_ext] at hstep
    linarith

/-- Splicing any zero-net-load sequence `mid` (`cumLoad dem mid mid.length = 0`) into a natural
block `(a, b)` of `seq` preserves vehicle capacity `C` whenever both `seq` and `mid` respect `C`. -/
theorem IsPairedStopSeq.cumLoad_spliceBlock_le {R : Type*} {seq mid : List (DARPStop R)}
    {dem : R → ℝ} {a b : ℕ} (hblk : IsNaturalBlock dem seq a b)
    (hmid_zero : cumLoad dem mid mid.length = 0) {C : ℝ}
    (hcap_seq : ∀ m, cumLoad dem seq m ≤ C) (hcap_mid : ∀ m, cumLoad dem mid m ≤ C)
    (m : ℕ) :
    cumLoad dem (spliceBlock seq a b mid) m ≤ C := by
  rcases hblk with ⟨hab, hb, hza, hzb⟩
  have hlen_a : (seq.take a).length = a := List.length_take_of_le (hab.trans hb)
  have hlen_b : (seq.take b).length = b := List.length_take_of_le hb
  have hza_part : cumLoad dem (seq.take a) a = 0 := by simpa [cumLoad, List.take_take] using hza
  have hzb_part : cumLoad dem (seq.take b) b = 0 := by simpa [cumLoad, List.take_take] using hzb
  rw [spliceBlock_def]
  by_cases hma : m ≤ a + mid.length
  · have hle_left : m ≤ (seq.take a ++ mid).length := by rw [List.length_append, hlen_a]; exact hma
    rw [cumLoad_append_of_le dem (seq.take a ++ mid) (seq.drop b) hle_left]
    by_cases hm_a : m ≤ a
    · rw [cumLoad_append_of_le dem (seq.take a) mid (by omega)]
      have htake_a : cumLoad dem (seq.take a) m = cumLoad dem seq m := by
        simp [cumLoad, List.take_take, Nat.min_eq_left hm_a]
      rw [htake_a]; exact hcap_seq m
    · rw [cumLoad_append_of_ge dem (seq.take a) mid (by omega), hlen_a, hza_part, zero_add]
      exact hcap_mid (m - a)
  · have hge_left : (seq.take a ++ mid).length ≤ m := by rw [List.length_append, hlen_a]; omega
    rw [cumLoad_append_of_ge dem (seq.take a ++ mid) (seq.drop b) hge_left]
    have hzero_am : cumLoad dem (seq.take a ++ mid) (seq.take a ++ mid).length = 0 := by
      rw [cumLoad_append_of_ge dem (seq.take a) mid (by simp), List.length_append,
        Nat.add_sub_cancel_left, hlen_a, hza_part, hmid_zero, add_zero]
    rw [hzero_am, zero_add, List.length_append, hlen_a]
    set k := m - (a + mid.length)
    have hdrop_eq : cumLoad dem (seq.drop b) k = cumLoad dem seq (b + k) := by
      have hcat := cumLoad_append_of_ge dem (seq.take b) (seq.drop b) (m := b + k) (by omega)
      rw [List.take_append_drop, hlen_b, hzb_part, zero_add, Nat.add_sub_cancel_left] at hcat
      exact hcat.symm
    rw [hdrop_eq]; exact hcap_seq (b + k)

/-- **Natural-Block Exchange Theorem**: under strictly positive passenger demands, exchanging
natural sequence blocks `(a₁, b₁)` and `(a₂, b₂)` between two request-disjoint valid paired stop
sequences `seq₁` and `seq₂` produces two request-disjoint valid paired stop sequences whose served
request union equals `servedRequests seq₁ ∪ servedRequests seq₂`, preserving individual capacities
`C₁, C₂` whenever the incoming block respects the host capacity (and unconditionally under a shared
capacity `C`). -/
theorem IsPairedStopSeq.spliceBlock_exchange {R : Type*} [Fintype R] [DecidableEq R]
    {seq₁ seq₂ : List (DARPStop R)}
    (hvalid₁ : IsPairedStopSeq seq₁) (hvalid₂ : IsPairedStopSeq seq₂)
    (hdisj : Disjoint (servedRequests seq₁) (servedRequests seq₂))
    {dem : R → ℝ} (hdem : ∀ r, 0 < dem r)
    {a₁ b₁ a₂ b₂ : ℕ}
    (hblk₁ : IsNaturalBlock dem seq₁ a₁ b₁) (hblk₂ : IsNaturalBlock dem seq₂ a₂ b₂) :
    let seq₁' := spliceBlock seq₁ a₁ b₁ (extractBlock seq₂ a₂ b₂)
    let seq₂' := spliceBlock seq₂ a₂ b₂ (extractBlock seq₁ a₁ b₁)
    IsPairedStopSeq seq₁' ∧
      IsPairedStopSeq seq₂' ∧
      Disjoint (servedRequests seq₁') (servedRequests seq₂') ∧
      servedRequests seq₁' ∪ servedRequests seq₂' =
        servedRequests seq₁ ∪ servedRequests seq₂ ∧
      (∀ C₁ : ℝ, (∀ m, cumLoad dem seq₁ m ≤ C₁) →
        (∀ m, cumLoad dem (extractBlock seq₂ a₂ b₂) m ≤ C₁) →
        ∀ m, cumLoad dem seq₁' m ≤ C₁) ∧
      (∀ C : ℝ, (∀ m, cumLoad dem seq₁ m ≤ C) → (∀ m, cumLoad dem seq₂ m ≤ C) →
        (∀ m, cumLoad dem seq₁' m ≤ C) ∧ (∀ m, cumLoad dem seq₂' m ≤ C)) := by
  dsimp only
  rcases decompose_of_isNaturalBlock hvalid₁ hdem hblk₁ with
    ⟨hv_a₁, hv_e₁, hv_d₁, hd_a₁_e₁, hd_a₁_d₁, hd_e₁_d₁⟩
  rcases decompose_of_isNaturalBlock hvalid₂ hdem hblk₂ with
    ⟨hv_a₂, hv_e₂, hv_d₂, hd_a₂_e₂, hd_a₂_d₂, hd_e₂_d₂⟩
  have hno_12 : ∀ r : R, DARPStop.pickup r ∈ seq₁ → DARPStop.pickup r ∉ seq₂ := fun r h₁ h₂ ↦
    Finset.disjoint_left.1 hdisj (mem_servedRequests_iff.2 h₁) (mem_servedRequests_iff.2 h₂)
  have hv₁' : IsPairedStopSeq (spliceBlock seq₁ a₁ b₁ (extractBlock seq₂ a₂ b₂)) := by
    rw [spliceBlock_def]
    refine (hv_a₁.append hv_e₂ ?_).append hv_d₁ ?_
    · exact fun r hr₁ hr₂ ↦ hno_12 r (List.mem_of_mem_take hr₁) (mem_of_mem_extractBlock hr₂)
    · intro r hr₁₂ hr_d₁
      rcases List.mem_append.1 hr₁₂ with hr_a₁ | hr_e₂
      · exact Finset.disjoint_left.1 hd_a₁_d₁ (mem_servedRequests_iff.2 hr_a₁)
          (mem_servedRequests_iff.2 hr_d₁)
      · exact hno_12 r (List.mem_of_mem_drop hr_d₁) (mem_of_mem_extractBlock hr_e₂)
  have hv₂' : IsPairedStopSeq (spliceBlock seq₂ a₂ b₂ (extractBlock seq₁ a₁ b₁)) := by
    rw [spliceBlock_def]
    refine (hv_a₂.append hv_e₁ ?_).append hv_d₂ ?_
    · exact fun r hr₂ hr₁ ↦ hno_12 r (mem_of_mem_extractBlock hr₁) (List.mem_of_mem_take hr₂)
    · intro r hr₂₁ hr_d₂
      rcases List.mem_append.1 hr₂₁ with hr_a₂ | hr_e₁
      · exact Finset.disjoint_left.1 hd_a₂_d₂ (mem_servedRequests_iff.2 hr_a₂)
          (mem_servedRequests_iff.2 hr_d₂)
      · exact hno_12 r (mem_of_mem_extractBlock hr_e₁) (List.mem_of_mem_drop hr_d₂)
  have hdisj' : Disjoint
      (servedRequests (spliceBlock seq₁ a₁ b₁ (extractBlock seq₂ a₂ b₂)))
      (servedRequests (spliceBlock seq₂ a₂ b₂ (extractBlock seq₁ a₁ b₁))) := by
    rw [Finset.disjoint_left]
    intro r hr₁' hr₂'
    rw [mem_servedRequests_iff, spliceBlock_def, List.mem_append, List.mem_append] at hr₁' hr₂'
    rcases hr₁' with (hr_a₁ | hr_e₂) | hr_d₁ <;> rcases hr₂' with (hr_a₂ | hr_e₁) | hr_d₂
    · exact hno_12 r (List.mem_of_mem_take hr_a₁) (List.mem_of_mem_take hr_a₂)
    · exact Finset.disjoint_left.1 hd_a₁_e₁ (mem_servedRequests_iff.2 hr_a₁)
        (mem_servedRequests_iff.2 hr_e₁)
    · exact hno_12 r (List.mem_of_mem_take hr_a₁) (List.mem_of_mem_drop hr_d₂)
    · exact Finset.disjoint_left.1 hd_a₂_e₂ (mem_servedRequests_iff.2 hr_a₂)
        (mem_servedRequests_iff.2 hr_e₂)
    · exact hno_12 r (mem_of_mem_extractBlock hr_e₁) (mem_of_mem_extractBlock hr_e₂)
    · exact Finset.disjoint_left.1 hd_e₂_d₂ (mem_servedRequests_iff.2 hr_e₂)
        (mem_servedRequests_iff.2 hr_d₂)
    · exact hno_12 r (List.mem_of_mem_drop hr_d₁) (List.mem_of_mem_take hr_a₂)
    · exact Finset.disjoint_left.1 hd_e₁_d₁ (mem_servedRequests_iff.2 hr_e₁)
        (mem_servedRequests_iff.2 hr_d₁)
    · exact hno_12 r (List.mem_of_mem_drop hr_d₁) (List.mem_of_mem_drop hr_d₂)
  have hunion :
      servedRequests (spliceBlock seq₁ a₁ b₁ (extractBlock seq₂ a₂ b₂)) ∪
        servedRequests (spliceBlock seq₂ a₂ b₂ (extractBlock seq₁ a₁ b₁)) =
      servedRequests seq₁ ∪ servedRequests seq₂ := by
    have hseq₁_eq := spliceBlock_extractBlock_self seq₁ hblk₁.1
    have hseq₂_eq := spliceBlock_extractBlock_self seq₂ hblk₂.1
    ext r; simp only [Finset.mem_union, mem_servedRequests_iff]
    conv_rhs => rw [← hseq₁_eq, ← hseq₂_eq]
    simp only [spliceBlock_def, List.mem_append]; tauto
  have hcap₁ : ∀ C₁ : ℝ, (∀ m, cumLoad dem seq₁ m ≤ C₁) →
      (∀ m, cumLoad dem (extractBlock seq₂ a₂ b₂) m ≤ C₁) →
      ∀ m, cumLoad dem (spliceBlock seq₁ a₁ b₁ (extractBlock seq₂ a₂ b₂)) m ≤ C₁ :=
    fun _ hseq₁ hext₂ ↦
      IsPairedStopSeq.cumLoad_spliceBlock_le hblk₁ (hv_e₂.cumLoad_length dem) hseq₁ hext₂
  have hcap_common : ∀ C : ℝ, (∀ m, cumLoad dem seq₁ m ≤ C) →
      (∀ m, cumLoad dem seq₂ m ≤ C) →
      (∀ m, cumLoad dem (spliceBlock seq₁ a₁ b₁ (extractBlock seq₂ a₂ b₂)) m ≤ C) ∧
      (∀ m, cumLoad dem (spliceBlock seq₂ a₂ b₂ (extractBlock seq₁ a₁ b₁)) m ≤ C) :=
    fun C hc₁ hc₂ ↦
      ⟨IsPairedStopSeq.cumLoad_spliceBlock_le hblk₁ (hv_e₂.cumLoad_length dem) hc₁
        (IsPairedStopSeq.cumLoad_extractBlock_le hblk₂ hc₂),
       IsPairedStopSeq.cumLoad_spliceBlock_le hblk₂ (hv_e₁.cumLoad_length dem) hc₂
        (IsPairedStopSeq.cumLoad_extractBlock_le hblk₁ hc₁)⟩
  exact ⟨hv₁', hv₂', hdisj', hunion, hcap₁, hcap_common⟩

end NaturalBlocks

/-! ### Route travel cost and exact paired-stop greedy removal saving -/

section RouteRemovalSaving
variable {V : Type*}

/-- Total consecutive-arc travel cost along a vertex route `List V`, equal to `0` on lists of
length at most `1`. -/
def routeArcCost (t : V → V → ℝ) : List V → ℝ
  | [] => 0 | [_] => 0 | u :: v :: rest => t u v + routeArcCost t (v :: rest)

lemma routeArcCost_def (t : V → V → ℝ) (route : List V) :
    routeArcCost t route = match route with
      | [] => 0 | [_] => 0 | u :: v :: rest => t u v + routeArcCost t (v :: rest) := by
  cases route with | nil => rfl | cons u tail => cases tail <;> rfl

@[simp, grind =] lemma routeArcCost_nil (t : V → V → ℝ) : routeArcCost t [] = 0 := by rfl

@[simp, grind =] lemma routeArcCost_singleton (t : V → V → ℝ) (v : V) :
    routeArcCost t [v] = 0 := by rfl

@[simp, grind =] lemma routeArcCost_cons_cons (t : V → V → ℝ) (u v : V) (rest : List V) :
    routeArcCost t (u :: v :: rest) = t u v + routeArcCost t (v :: rest) := by rfl

/-- Splitting a route at a shared pivot vertex `v` decomposes `routeArcCost` additively into
`routeArcCost t (xs ++ [v]) + routeArcCost t (v :: ys)`. -/
theorem routeArcCost_append_cons (t : V → V → ℝ) (xs : List V) (v : V) (ys : List V) :
    routeArcCost t (xs ++ v :: ys) =
      routeArcCost t (xs ++ [v]) + routeArcCost t (v :: ys) := by
  induction xs with
  | nil => simp
  | cons u tail ih =>
      cases tail with
      | nil => simp
      | cons w rest =>
          simp only [List.cons_append, routeArcCost_cons_cons] at ih ⊢
          rw [ih]; ring

/-- Deleting a single interior stop at index `k` (`1 ≤ k` and `k + 1 < L.length`) reduces
`routeArcCost` by `t L[k - 1] L[k] + t L[k] L[k + 1] - t L[k - 1] L[k + 1]`. -/
theorem routeArcCost_sub_eraseIdx (t : V → V → ℝ) (L : List V)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < L.length) :
    routeArcCost t L - routeArcCost t (L.eraseIdx k) =
      t L[k - 1] L[k] + t L[k] L[k + 1] - t L[k - 1] L[k + 1] := by
  have hk_prev : k - 1 < L.length := by omega
  have hk_lt : k < L.length := by omega
  have htake_k : L.take k = L.take (k - 1) ++ [L[k - 1]] := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, List.take_add_one, List.getElem?_eq_getElem hk_prev]
    rfl
  have hdrop_k : L.drop k = L[k] :: L[k + 1] :: L.drop (k + 2) := by
    rw [List.drop_eq_getElem_cons hk_lt, List.drop_eq_getElem_cons hk2]
  have hL_eq : L = L.take (k - 1) ++ L[k - 1] :: L[k] :: L[k + 1] :: L.drop (k + 2) := by
    conv_lhs => rw [← List.take_append_drop k L]
    rw [htake_k, hdrop_k, List.append_assoc]; rfl
  have herase_eq : L.eraseIdx k = L.take (k - 1) ++ L[k - 1] :: L[k + 1] :: L.drop (k + 2) := by
    rw [List.eraseIdx_eq_take_drop_succ, htake_k, List.drop_eq_getElem_cons hk2,
      List.append_assoc]; rfl
  have hcostL : routeArcCost t L =
      routeArcCost t (L.take (k - 1) ++ [L[k - 1]]) +
        (t L[k - 1] L[k] + (t L[k] L[k + 1] + routeArcCost t (L[k + 1] :: L.drop (k + 2)))) := by
    conv_lhs => rw [hL_eq]
    rw [routeArcCost_append_cons]; simp only [routeArcCost_cons_cons]
  have hcostE : routeArcCost t (L.eraseIdx k) =
      routeArcCost t (L.take (k - 1) ++ [L[k - 1]]) +
        (t L[k - 1] L[k + 1] + routeArcCost t (L[k + 1] :: L.drop (k + 2))) := by
    conv_lhs => rw [herase_eq]
    rw [routeArcCost_append_cons]; simp only [routeArcCost_cons_cons]
  rw [hcostL, hcostE]; ring

/-- Deletes the paired stops at indices `p` and `d` (`p < d`) by erasing `d` first and then `p`. -/
def eraseStopPair (route : List V) (p d : ℕ) : List V := (route.eraseIdx d).eraseIdx p

lemma eraseStopPair_def (route : List V) (p d : ℕ) :
    eraseStopPair route p d = (route.eraseIdx d).eraseIdx p := by rfl

/-- Deleting two distinct in-bounds indices `p < d < route.length` reduces route length by `2`. -/
theorem length_eraseStopPair {route : List V} {p d : ℕ} (hpd : p < d) (hd : d < route.length) :
    (eraseStopPair route p d).length = route.length - 2 := by
  rw [eraseStopPair_def]
  have hlen_d : (route.eraseIdx d).length = route.length - 1 := List.length_eraseIdx_of_lt hd
  have hp_lt : p < (route.eraseIdx d).length := by omega
  rw [List.length_eraseIdx_of_lt hp_lt, hlen_d]; omega

/-- Closed-form travel cost saving from deleting interior paired stops at indices `p < d`
(`1 ≤ p` and `d + 1 < route.length`), distinguishing adjacent (`d = p + 1`) and separated
(`p + 1 < d`) stop pairs, and returning `0` outside interior bounds. -/
def greedyRemovalSaving (t : V → V → ℝ) (route : List V) (p d : ℕ) : ℝ :=
  if h : 1 ≤ p ∧ p < d ∧ d + 1 < route.length then
    if d = p + 1 then
      (t route[p - 1] route[p] + t route[p] route[d] + t route[d] route[d + 1]) -
        t route[p - 1] route[d + 1]
    else
      (t route[p - 1] route[p] + t route[p] route[p + 1] - t route[p - 1] route[p + 1]) +
        (t route[d - 1] route[d] + t route[d] route[d + 1] - t route[d - 1] route[d + 1])
  else 0

lemma greedyRemovalSaving_def (t : V → V → ℝ) (route : List V) (p d : ℕ) :
    greedyRemovalSaving t route p d =
      if h : 1 ≤ p ∧ p < d ∧ d + 1 < route.length then
        if d = p + 1 then
          (t route[p - 1] route[p] + t route[p] route[d] + t route[d] route[d + 1]) -
            t route[p - 1] route[d + 1]
        else
          (t route[p - 1] route[p] + t route[p] route[p + 1] - t route[p - 1] route[p + 1]) +
            (t route[d - 1] route[d] + t route[d] route[d + 1] - t route[d - 1] route[d + 1])
      else 0 := by rfl

/-- Closed-form characterization of `greedyRemovalSaving` for adjacent stops (`d = p + 1`). -/
theorem greedyRemovalSaving_of_eq_succ (t : V → V → ℝ) (route : List V) {p d : ℕ}
    (hp : 1 ≤ p) (hd_eq : d = p + 1) (hd : d + 1 < route.length) :
    greedyRemovalSaving t route p d =
      (t route[p - 1] route[p] + t route[p] route[d] + t route[d] route[d + 1]) -
        t route[p - 1] route[d + 1] := by
  have hbounds : 1 ≤ p ∧ p < d ∧ d + 1 < route.length := ⟨hp, by omega, hd⟩
  rw [greedyRemovalSaving_def]; split_ifs; rfl

/-- Closed-form characterization of `greedyRemovalSaving` for separated stops (`d ≠ p + 1`). -/
theorem greedyRemovalSaving_of_ne_succ (t : V → V → ℝ) (route : List V) {p d : ℕ}
    (hp : 1 ≤ p) (hpd : p < d) (hne : d ≠ p + 1) (hd : d + 1 < route.length) :
    greedyRemovalSaving t route p d =
      (t route[p - 1] route[p] + t route[p] route[p + 1] - t route[p - 1] route[p + 1]) +
        (t route[d - 1] route[d] + t route[d] route[d + 1] - t route[d - 1] route[d + 1]) := by
  have hbounds : 1 ≤ p ∧ p < d ∧ d + 1 < route.length := ⟨hp, hpd, hd⟩
  rw [greedyRemovalSaving_def]; split_ifs; rfl

/-- **Exact Telescoping Theorem**: for any interior stop pair `1 ≤ p < d` with
`d + 1 < route.length`, deleting `p` and `d` reduces `routeArcCost` by `greedyRemovalSaving`
identically. -/
theorem routeArcCost_sub_eraseStopPair (t : V → V → ℝ) (route : List V)
    {p d : ℕ} (hp : 1 ≤ p) (hpd : p < d) (hd : d + 1 < route.length) :
    routeArcCost t route - routeArcCost t (eraseStopPair route p d) =
      greedyRemovalSaving t route p d := by
  have hd_lt : d < route.length := by omega
  have hlen_d : (route.eraseIdx d).length = route.length - 1 := List.length_eraseIdx_of_lt hd_lt
  have hp1_lt_d : p + 1 < (route.eraseIdx d).length := by omega
  have hstep_d := routeArcCost_sub_eraseIdx t route (by omega : 1 ≤ d) hd
  have hstep_p := routeArcCost_sub_eraseIdx t (route.eraseIdx d) hp hp1_lt_d
  have hsplit : routeArcCost t route - routeArcCost t (eraseStopPair route p d) =
      (routeArcCost t route - routeArcCost t (route.eraseIdx d)) +
        (routeArcCost t (route.eraseIdx d) - routeArcCost t ((route.eraseIdx d).eraseIdx p)) := by
    rw [eraseStopPair_def]; ring
  rw [hsplit, hstep_d, hstep_p]
  have hget_pm1 : (route.eraseIdx d)[p - 1] = route[p - 1] :=
    List.getElem_eraseIdx_of_lt (by omega) (by omega)
  have hget_p : (route.eraseIdx d)[p] = route[p] :=
    List.getElem_eraseIdx_of_lt (by omega) hpd
  rw [hget_pm1, hget_p]
  by_cases hsucc : d = p + 1
  · rw [greedyRemovalSaving_of_eq_succ t route hp hsucc hd]
    have hget_pp1 : (route.eraseIdx d)[p + 1] = route[d + 1] := by
      rw [List.getElem_eraseIdx_of_ge (by omega) (by omega)]; congr 1; omega
    have hdm1 : route[d - 1] = route[p] := by congr 1; omega
    rw [hget_pp1, hdm1]; ring
  · rw [greedyRemovalSaving_of_ne_succ t route hp hpd hsucc hd]
    have hget_pp1 : (route.eraseIdx d)[p + 1] = route[p + 1] :=
      List.getElem_eraseIdx_of_lt (by omega) (by omega)
    rw [hget_pp1]; ring

/-- **Triangle-Inequality Nonnegativity**: whenever `t` satisfies the triangle inequality
`t x z ≤ t x y + t y z`, `greedyRemovalSaving t route p d` is nonnegative for all `route, p, d`. -/
theorem greedyRemovalSaving_nonneg {t : V → V → ℝ}
    (htri : ∀ x y z, t x z ≤ t x y + t y z) (route : List V) (p d : ℕ) :
    0 ≤ greedyRemovalSaving t route p d := by
  rw [greedyRemovalSaving_def]
  split_ifs with hbounds hsucc
  · linarith [htri route[p - 1] route[p] route[d + 1], htri route[p] route[d] route[d + 1]]
  · linarith [htri route[p - 1] route[p] route[p + 1], htri route[d - 1] route[d] route[d + 1]]
  · exact le_rfl

/-- Under the triangle inequality, deleting any interior stop pair `1 ≤ p < d` with
`d + 1 < route.length` never increases `routeArcCost`. -/
theorem routeArcCost_eraseStopPair_le {t : V → V → ℝ}
    (htri : ∀ x y z, t x z ≤ t x y + t y z) (route : List V)
    {p d : ℕ} (hp : 1 ≤ p) (hpd : p < d) (hd : d + 1 < route.length) :
    routeArcCost t (eraseStopPair route p d) ≤ routeArcCost t route := by
  linarith [routeArcCost_sub_eraseStopPair t route hp hpd hd,
    greedyRemovalSaving_nonneg htri route p d]

end RouteRemovalSaving

/-! ### Concrete non-degenerate `Fin 3`-request and `Fin 6`-vertex witnesses -/

section Witnesses

private def fin3Dem : Fin 3 → ℝ | 0 => 2 | 1 => 1 | 2 => 3

private def fin3Seq1 : List (DARPStop (Fin 3)) := [.pickup 0, .delivery 0, .pickup 1, .delivery 1]

private def fin3Seq2 : List (DARPStop (Fin 3)) := [.pickup 2, .delivery 2]

example :
    let seq₁' := spliceBlock fin3Seq1 0 2 (extractBlock fin3Seq2 0 2)
    let seq₂' := spliceBlock fin3Seq2 0 2 (extractBlock fin3Seq1 0 2)
    IsPairedStopSeq fin3Seq1 ∧
      IsPairedStopSeq fin3Seq2 ∧
      cumLoad fin3Dem fin3Seq1 1 = 2 ∧
      activeRequests fin3Seq1 1 = {0} ∧
      IsNaturalBlock fin3Dem fin3Seq1 0 2 ∧
      IsNaturalBlock fin3Dem fin3Seq2 0 2 ∧
      IsPairedStopSeq seq₁' ∧
      IsPairedStopSeq seq₂' ∧
      Disjoint (servedRequests seq₁') (servedRequests seq₂') ∧
      servedRequests seq₁' ∪ servedRequests seq₂' =
        servedRequests fin3Seq1 ∪ servedRequests fin3Seq2 ∧
      (∀ m, cumLoad fin3Dem seq₁' m ≤ 3) ∧
      (∀ m, cumLoad fin3Dem seq₂' m ≤ 3) := by
  dsimp only
  have hv₁ : IsPairedStopSeq fin3Seq1 :=
    (isPairedStopSeq_pair (0 : Fin 3)).append (isPairedStopSeq_pair (1 : Fin 3)) (by decide)
  have hv₂ : IsPairedStopSeq fin3Seq2 := isPairedStopSeq_pair (2 : Fin 3)
  have hdem_pos : ∀ r : Fin 3, 0 < fin3Dem r := by
    intro ⟨r, hr⟩
    rcases r with _ | _ | _ | r <;>
      [norm_num [fin3Dem]; norm_num [fin3Dem]; norm_num [fin3Dem]; omega]
  have hdisj : Disjoint (servedRequests fin3Seq1) (servedRequests fin3Seq2) := by
    rw [Finset.disjoint_left]; intro ⟨r, hr⟩ h₁ h₂
    rcases r with _ | _ | _ | r <;>
      [simp [fin3Seq2] at h₂; simp [fin3Seq2] at h₂; simp [fin3Seq1] at h₁; omega]
  have hload1 : cumLoad fin3Dem fin3Seq1 1 = 2 := by simp [cumLoad, fin3Seq1, fin3Dem]
  have hact1 : activeRequests fin3Seq1 1 = {0} := by
    ext ⟨r, hr⟩; rcases r with _ | _ | _ | r <;>
      [simp [fin3Seq1]; simp [fin3Seq1]; simp [fin3Seq1]; omega]
  have hblk₁ : IsNaturalBlock fin3Dem fin3Seq1 0 2 :=
    ⟨by omega, by decide, cumLoad_zero _ _, by simp [cumLoad, fin3Seq1, fin3Dem]⟩
  have hblk₂ : IsNaturalBlock fin3Dem fin3Seq2 0 2 :=
    ⟨by omega, by decide, cumLoad_zero _ _, by simp [cumLoad, fin3Seq2, fin3Dem]⟩
  have hcap₁ : ∀ m, cumLoad fin3Dem fin3Seq1 m ≤ 3 := by
    intro m; rcases m with _ | _ | _ | _ | m
    · simp
    · simp only [cumLoad, fin3Seq1, List.take_succ_cons, List.take_zero, List.map_cons,
        List.map_nil, stopLoad_pickup, List.sum_cons, List.sum_nil, fin3Dem]; norm_num
    · simp [cumLoad, fin3Seq1, fin3Dem]
    · simp only [cumLoad, fin3Seq1, List.take_succ_cons, List.take_zero, List.map_cons,
        List.map_nil, stopLoad_pickup, stopLoad_delivery, List.sum_cons, List.sum_nil,
        fin3Dem]; norm_num
    · rw [cumLoad_of_length_le fin3Dem fin3Seq1 (by simp [fin3Seq1]), hv₁.cumLoad_length]; norm_num
  have hcap₂ : ∀ m, cumLoad fin3Dem fin3Seq2 m ≤ 3 := by
    intro m; rcases m with _ | _ | m
    · simp
    · simp only [cumLoad, fin3Seq2, List.take_succ_cons, List.take_zero, List.map_cons,
        List.map_nil, stopLoad_pickup, List.sum_cons, List.sum_nil, fin3Dem]; norm_num
    · rw [cumLoad_of_length_le fin3Dem fin3Seq2 (by simp [fin3Seq2]), hv₂.cumLoad_length]; norm_num
  rcases hv₁.spliceBlock_exchange hv₂ hdisj hdem_pos hblk₁ hblk₂ with
    ⟨hv₁', hv₂', hdisj', hunion, _, hcap_common⟩
  rcases hcap_common 3 hcap₁ hcap₂ with ⟨hc₁', hc₂'⟩
  exact ⟨hv₁, hv₂, hload1, hact1, hblk₁, hblk₂, hv₁', hv₂', hdisj', hunion, hc₁', hc₂'⟩

private def fin6Travel (u v : Fin 6) : ℝ := |(u.val : ℝ) - (v.val : ℝ)|

private def fin6Route : List (Fin 6) := [0, 5, 1, 2, 4, 3]

example :
    (∀ x y z : Fin 6, fin6Travel x z ≤ fin6Travel x y + fin6Travel y z) ∧
      greedyRemovalSaving fin6Travel fin6Route 1 2 = 8 ∧
      0 < greedyRemovalSaving fin6Travel fin6Route 1 2 ∧
      routeArcCost fin6Travel fin6Route -
        routeArcCost fin6Travel (eraseStopPair fin6Route 1 2) = 8 ∧
      greedyRemovalSaving fin6Travel fin6Route 1 4 = 10 ∧
      0 < greedyRemovalSaving fin6Travel fin6Route 1 4 ∧
      routeArcCost fin6Travel fin6Route -
        routeArcCost fin6Travel (eraseStopPair fin6Route 1 4) = 10 := by
  have htri : ∀ x y z : Fin 6, fin6Travel x z ≤ fin6Travel x y + fin6Travel y z :=
    fun x y z ↦ abs_sub_le (x.val : ℝ) (y.val : ℝ) (z.val : ℝ)
  have hsav12 : greedyRemovalSaving fin6Travel fin6Route 1 2 = 8 := by
    rw [greedyRemovalSaving_of_eq_succ fin6Travel fin6Route (by omega) rfl (by decide)]
    simp only [fin6Route, fin6Travel, List.getElem_cons_succ, List.getElem_cons_zero]; norm_num
  have hsav14 : greedyRemovalSaving fin6Travel fin6Route 1 4 = 10 := by
    rw [greedyRemovalSaving_of_ne_succ fin6Travel fin6Route (by omega) (by omega)
      (by omega) (by decide)]
    simp only [fin6Route, fin6Travel, List.getElem_cons_succ, List.getElem_cons_zero]; norm_num
  have htel12 : routeArcCost fin6Travel fin6Route -
      routeArcCost fin6Travel (eraseStopPair fin6Route 1 2) = 8 := by
    rw [routeArcCost_sub_eraseStopPair fin6Travel fin6Route (by omega) (by omega) (by decide),
      hsav12]
  have htel14 : routeArcCost fin6Travel fin6Route -
      routeArcCost fin6Travel (eraseStopPair fin6Route 1 4) = 10 := by
    rw [routeArcCost_sub_eraseStopPair fin6Travel fin6Route (by omega) (by omega) (by decide),
      hsav14]
  exact ⟨htri, hsav12, by linarith, htel12, hsav14, by linarith, htel14⟩

end Witnesses

end PaperLib.DialARide
