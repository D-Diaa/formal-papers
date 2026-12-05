module

public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.ModelTheory.ContinuousLogic.Randomization.Basic
public import Mathlib.Logic.Equiv.List

import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Rational Interval Events and Parameterized Rational Simple Random Variables

Reusable computable-analysis infrastructure on `(UnitIco, unitIcoMeasure)` supporting computable
presentations of Borel randomizations: rational interval events (`List (ℚ × ℚ)`, exact Boolean
operations, rational measure, and density in `MeasureAlgebra unitIcoMeasure`), rational simple
random variables (`evalRatSimple`, `evalRatSimpleRV`, `ratSimpleLevelSet`, density, and
parameterized lifting `evalRatSimpleOn` / `evalRatSimpleOnRV`), and `tupleLevelSets` partitions.

## Main declarations

- `PaperLib.FirstOrder.Language.Randomization.computable_list_foldr`,
  `PaperLib.FirstOrder.Language.Randomization.computable_list_flatMap`,
  `PaperLib.FirstOrder.Language.Randomization.computable_list_filter`.
- `PaperLib.FirstOrder.Language.Randomization.evalRatIntervalUnion`,
  `PaperLib.FirstOrder.Language.Randomization.evalRatEvent`,
  `PaperLib.FirstOrder.Language.Randomization.ratEventBot`,
  `PaperLib.FirstOrder.Language.Randomization.ratEventTop`,
  `PaperLib.FirstOrder.Language.Randomization.ratEventUnion`,
  `PaperLib.FirstOrder.Language.Randomization.ratEventInter`,
  `PaperLib.FirstOrder.Language.Randomization.ratListDiffOne`,
  `PaperLib.FirstOrder.Language.Randomization.ratEventCompl`,
  `PaperLib.FirstOrder.Language.Randomization.ratEventSymmDiff`,
  `PaperLib.FirstOrder.Language.Randomization.ratIntervalUnionMeasure`,
  `PaperLib.FirstOrder.Language.Randomization.evalRatEvent_measure_toReal`,
  `PaperLib.FirstOrder.Language.Randomization.exists_evalRatIntervalUnion_dist_lt`,
  `PaperLib.FirstOrder.Language.Randomization.denseRange_evalRatEvent`.
- `PaperLib.FirstOrder.Language.Randomization.evalRatSimple`,
  `PaperLib.FirstOrder.Language.Randomization.evalRatSimpleRV`,
  `PaperLib.FirstOrder.Language.Randomization.ratSimpleConst`,
  `PaperLib.FirstOrder.Language.Randomization.ratSimpleTwoPiece`,
  `PaperLib.FirstOrder.Language.Randomization.ratSimpleLevelSet`,
  `PaperLib.FirstOrder.Language.Randomization.exists_evalRatSimpleRV_dist_lt`,
  `PaperLib.FirstOrder.Language.Randomization.denseRange_evalRatSimpleRV_nat`,
  `PaperLib.FirstOrder.Language.Randomization.evalRatSimpleOn`,
  `PaperLib.FirstOrder.Language.Randomization.evalRatSimpleOnRV`,
  `PaperLib.FirstOrder.Language.Randomization.denseRange_evalRatSimpleOnRV`.
- `PaperLib.FirstOrder.Language.Randomization.tupleLevelSets`,
  `PaperLib.FirstOrder.Language.Randomization.mem_tupleLevelSets_length`,
  `PaperLib.FirstOrder.Language.Randomization.exists_mem_tupleLevelSets_iff`,
  `PaperLib.FirstOrder.Language.Randomization.evalRatIntervalUnion_filter_tupleLevelSets`,
  `PaperLib.FirstOrder.Language.Randomization.computable_tupleLevelSets`.
- Separation witnesses:
  `PaperLib.FirstOrder.Language.Randomization.evalRatEvent_bot_ne_top`,
  `PaperLib.FirstOrder.Language.Randomization.dist_evalRatSimpleOnRV_twoPiece_const`.

## References

- I. Ben Yaacov and H. J. Keisler, *Randomizations of models as metric structures*,
  Confluentes Math. 1 (2009), no. 2, 197–223, DOI `10.1142/S1793744209000080`.
- N. Cuervo Ovalle and I. Goldbring, *Computable presentations of randomizations*,
  J. Symbolic Logic (2026), DOI `10.1017/jsl.2026.10233`.
- K. Weihrauch, *Computability on computable metric spaces*,
  Theoret. Comput. Sci. 113 (1993), no. 2, 191–210, DOI `10.1016/0304-3975(93)90001-A`.
-/

public section

open _root_.Set _root_.Filter _root_.MeasureTheory _root_.Computability
open scoped ENNReal NNReal symmDiff Topology

namespace PaperLib.FirstOrder.Language.Randomization

open _root_.FirstOrder _root_.FirstOrder.Language
open PaperLib.FirstOrder.Language PaperLib.MeasureTheory

/-! ### 1. General Computability Helpers -/

section ComputabilityHelpers

/-- `List.foldr` preserves `Computable`. -/
theorem computable_list_foldr {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {e : α → σ} {op : α → β × σ → σ}
    (hf : Computable f) (he : Computable e) (hop : Computable₂ op) :
    Computable fun a ↦ (f a).foldr (fun b s ↦ op a (b, s)) (e a) := by
  let step : α × (σ × List β) → σ × List β := fun p ↦
    (p.2.2.head?.elim p.2.1 (fun b ↦ op p.1 (b, p.2.1)), p.2.2.tail)
  have h1 : Computable fun p : α × (σ × List β) ↦
      p.2.2.head?.elim p.2.1 (fun b ↦ op p.1 (b, p.2.1)) :=
    (Computable.option_casesOn
      (Primrec.list_head?.to_comp.comp (Computable.snd.comp Computable.snd))
      (Computable.fst.comp Computable.snd) (hop.comp (Computable.fst.comp Computable.fst)
        (Computable.snd.pair (Computable.fst.comp (Computable.snd.comp Computable.fst)))).to₂
    ).of_eq fun p ↦ by cases p.2.2 <;> rfl
  have hrec := Computable.nat_rec (Computable.list_length.comp hf)
    (he.pair (Computable.list_reverse.comp hf))
    ((h1.pair (Primrec.list_tail.to_comp.comp (Computable.snd.comp Computable.snd))).comp
      (Computable.fst.pair (Computable.snd.comp Computable.snd))).to₂
  refine (Computable.fst.comp hrec).of_eq fun a ↦ ?_
  suffices ∀ R : List β, ∀ s : σ,
      (Nat.rec (motive := fun _ ↦ σ × List β) (s, R) (fun _ p ↦ step (a, p)) R.length).1 =
        R.foldl (fun acc b ↦ op a (b, acc)) s by
    simpa [List.foldl_reverse] using this (f a).reverse (e a)
  intro R; induction R with
  | nil => simp
  | cons b tl ih =>
    intro s; have hcomm : ∀ n (p : σ × List β),
        Nat.rec (motive := fun _ ↦ σ × List β) p (fun _ q ↦ step (a, q)) (n + 1) =
        Nat.rec (step (a, p)) (fun _ q ↦ step (a, q)) n := fun n p ↦ by
      induction n with | zero => rfl | succ n ihn => exact congrArg (fun q ↦ step (a, q)) ihn
    rw [List.length_cons, hcomm, show step (a, s, b :: tl) = (op a (b, s), tl) from rfl, ih]; rfl

/-- `List.flatMap` preserves `Computable`. -/
theorem computable_list_flatMap {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → List σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).flatMap (g a) :=
  (Primrec.list_flatten.to_comp.comp (Computable.list_map hf hg)).of_eq fun _ ↦
    (List.flatMap_def ..).symm

/-- `List.filter` preserves `Computable`. -/
theorem computable_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a ↦ (f a).filter (p a) := by
  refine (computable_list_flatMap hf (Computable.to₂ <| Computable.cond hp
    (Computable.list_cons.comp Computable.snd (Computable.const []))
    (Computable.const []))).of_eq fun a ↦ ?_
  change (f a).flatMap (fun b ↦ cond (p a b) [b] []) = (f a).filter (p a)
  generalize f a = l; induction l with
  | nil => rfl
  | cons b tl ih => simp only [List.flatMap_cons, List.filter_cons, ih]; cases p a b <;> rfl

private lemma computable_rat_ltB : Computable₂ (fun a b : ℚ ↦ decide (a < b)) :=
  Computable₂.mk <| computablePred_rat_lt.decide.of_eq fun _ ↦ rfl

private lemma computable_rat_min : Computable₂ (min : ℚ → ℚ → ℚ) :=
  Computable₂.mk <| (Computable.cond computablePred_rat_le.decide
    Computable.fst Computable.snd).of_eq fun _ ↦ by simp [Bool.cond_eq_ite, min_def]

private lemma computable_rat_max : Computable₂ (max : ℚ → ℚ → ℚ) :=
  Computable₂.mk <| (Computable.cond computablePred_rat_le.decide
    Computable.snd Computable.fst).of_eq fun _ ↦ by simp [Bool.cond_eq_ite, max_def]

end ComputabilityHelpers

/-! ### 2. Rational Half-Open Interval Unions and Computable Measure Algebra -/

section RatIntervalEvents

/-- Evaluation of `l : List (ℚ × ℚ)` as `⋃ p ∈ l, [p.1, p.2) ∩ [0, 1)` inside `UnitIco`. -/
def evalRatIntervalUnion (l : List (ℚ × ℚ)) : Set UnitIco :=
  ⋃ p ∈ l, Subtype.val ⁻¹' Set.Ico (p.1 : ℝ) (p.2 : ℝ)

/-- Definitional unfolding of `evalRatIntervalUnion`. -/
theorem evalRatIntervalUnion_def (l : List (ℚ × ℚ)) :
    evalRatIntervalUnion l = ⋃ p ∈ l, Subtype.val ⁻¹' Set.Ico (p.1 : ℝ) (p.2 : ℝ) := by rfl

@[grind =] theorem mem_evalRatIntervalUnion_iff {l : List (ℚ × ℚ)} {x : UnitIco} :
    x ∈ evalRatIntervalUnion l ↔ ∃ p ∈ l, (p.1 : ℝ) ≤ x.1 ∧ x.1 < (p.2 : ℝ) := by
  simp only [evalRatIntervalUnion, mem_iUnion, mem_preimage, mem_Ico, exists_prop]

@[simp, grind =] theorem evalRatIntervalUnion_nil : evalRatIntervalUnion [] = ∅ := by
  simp [evalRatIntervalUnion]

@[simp, grind =] theorem evalRatIntervalUnion_cons (p : ℚ × ℚ) (l : List (ℚ × ℚ)) :
    evalRatIntervalUnion (p :: l) =
      Subtype.val ⁻¹' Set.Ico (p.1 : ℝ) (p.2 : ℝ) ∪ evalRatIntervalUnion l := by
  ext x; simp [mem_evalRatIntervalUnion_iff]

@[simp, grind =] theorem evalRatIntervalUnion_append (l₁ l₂ : List (ℚ × ℚ)) :
    evalRatIntervalUnion (l₁ ++ l₂) = evalRatIntervalUnion l₁ ∪ evalRatIntervalUnion l₂ := by
  ext x; simp [mem_evalRatIntervalUnion_iff, or_and_right, exists_or]

/-- Every finite union of rational half-open intervals on `UnitIco` is measurable. -/
theorem measurableSet_evalRatIntervalUnion (l : List (ℚ × ℚ)) :
    MeasurableSet (evalRatIntervalUnion l) := by
  induction l with
  | nil => rw [evalRatIntervalUnion_nil]; exact MeasurableSet.empty
  | cons _ _ ih =>
    rw [evalRatIntervalUnion_cons]; exact (measurable_subtype_coe measurableSet_Ico).union ih

/-- The measure-algebra event in `MeasureAlgebra unitIcoMeasure` represented by `l`. -/
noncomputable def evalRatEvent (l : List (ℚ × ℚ)) : MeasureAlgebra unitIcoMeasure :=
  MeasureAlgebra.mk unitIcoMeasure (evalRatIntervalUnion l) (measurableSet_evalRatIntervalUnion l)

/-- Definitional unfolding of `evalRatEvent`. -/
theorem evalRatEvent_def (l : List (ℚ × ℚ)) :
    evalRatEvent l = MeasureAlgebra.mk unitIcoMeasure (evalRatIntervalUnion l)
      (measurableSet_evalRatIntervalUnion l) := by rfl

private lemma mk_eq_of_set_eq {A B : Set UnitIco} {hA : MeasurableSet A} {hB : MeasurableSet B}
    (h : A = B) :
    MeasureAlgebra.mk unitIcoMeasure A hA = MeasureAlgebra.mk unitIcoMeasure B hB := by
  subst h; rfl

/-- Syntactic bottom element `[]` representing `∅`. -/
def ratEventBot : List (ℚ × ℚ) := []

/-- Definitional unfolding of `ratEventBot`. -/
theorem ratEventBot_def : ratEventBot = [] := by rfl

/-- Syntactic top element `[(0, 1)]` representing `[0, 1)`. -/
def ratEventTop : List (ℚ × ℚ) := [(0, 1)]

/-- Definitional unfolding of `ratEventTop`. -/
theorem ratEventTop_def : ratEventTop = [(0, 1)] := by rfl

/-- Syntactic union of rational interval lists. -/
def ratEventUnion (l₁ l₂ : List (ℚ × ℚ)) : List (ℚ × ℚ) := l₁ ++ l₂

/-- Definitional unfolding of `ratEventUnion`. -/
theorem ratEventUnion_def (l₁ l₂ : List (ℚ × ℚ)) : ratEventUnion l₁ l₂ = l₁ ++ l₂ := by rfl

/-- Syntactic intersection of two rational interval lists. -/
def ratEventInter (l₁ l₂ : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  l₁.flatMap fun p ↦ l₂.map fun q ↦ (max p.1 q.1, min p.2 q.2)

/-- Definitional unfolding of `ratEventInter`. -/
theorem ratEventInter_def (l₁ l₂ : List (ℚ × ℚ)) :
    ratEventInter l₁ l₂ = l₁.flatMap fun p ↦ l₂.map fun q ↦ (max p.1 q.1, min p.2 q.2) := by rfl

/-- Subtract a single half-open interval `[q.1, q.2)` from a list of half-open intervals. -/
def ratListDiffOne (l : List (ℚ × ℚ)) (q : ℚ × ℚ) : List (ℚ × ℚ) :=
  if q.1 < q.2 then l.flatMap fun p ↦ [(p.1, min p.2 q.1), (max p.1 q.2, p.2)] else l

/-- Definitional unfolding of `ratListDiffOne`. -/
theorem ratListDiffOne_def (l : List (ℚ × ℚ)) (q : ℚ × ℚ) : ratListDiffOne l q =
    if q.1 < q.2 then l.flatMap fun p ↦ [(p.1, min p.2 q.1), (max p.1 q.2, p.2)] else l := by rfl

/-- Syntactic complement of a rational interval list inside `[0, 1)`. -/
def ratEventCompl (l : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  l.foldr (fun q acc ↦ ratListDiffOne acc q) ratEventTop

/-- Definitional unfolding of `ratEventCompl`. -/
theorem ratEventCompl_def (l : List (ℚ × ℚ)) :
    ratEventCompl l = l.foldr (fun q acc ↦ ratListDiffOne acc q) ratEventTop := by rfl

/-- Syntactic symmetric difference of two rational interval lists inside `[0, 1)`. -/
def ratEventSymmDiff (l₁ l₂ : List (ℚ × ℚ)) : List (ℚ × ℚ) :=
  ratEventUnion (ratEventInter l₁ (ratEventCompl l₂)) (ratEventInter (ratEventCompl l₁) l₂)

/-- Definitional unfolding of `ratEventSymmDiff`. -/
theorem ratEventSymmDiff_def (l₁ l₂ : List (ℚ × ℚ)) : ratEventSymmDiff l₁ l₂ =
    ratEventUnion (ratEventInter l₁ (ratEventCompl l₂)) (ratEventInter (ratEventCompl l₁) l₂) := by
  rfl

/-- Exact computable rational measure of a finite union of rational intervals on `UnitIco`. -/
def ratIntervalUnionMeasure (l : List (ℚ × ℚ)) : ℚ :=
  1 - ((ratEventCompl l).map fun p ↦ max (0 : ℚ) (p.2 - p.1)).sum

/-- Definitional unfolding of `ratIntervalUnionMeasure`. -/
theorem ratIntervalUnionMeasure_def (l : List (ℚ × ℚ)) : ratIntervalUnionMeasure l =
    1 - ((ratEventCompl l).map fun p ↦ max (0 : ℚ) (p.2 - p.1)).sum := by rfl

/-- Exact set-difference property of `ratListDiffOne`. -/
theorem evalRatIntervalUnion_ratListDiffOne (l : List (ℚ × ℚ)) (q : ℚ × ℚ) :
    evalRatIntervalUnion (ratListDiffOne l q) =
      evalRatIntervalUnion l \ (Subtype.val ⁻¹' Set.Ico (q.1 : ℝ) q.2) := by
  by_cases hq : q.1 < q.2
  · ext x; simp only [ratListDiffOne, hq, ↓reduceIte, mem_evalRatIntervalUnion_iff,
      List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Set.mem_sdiff, mem_preimage,
      mem_Ico]
    refine ⟨fun ⟨_, ⟨p, hp, hcase⟩, h1, h2⟩ ↦ ?_, fun ⟨⟨p, hp, h1, h2⟩, hnot⟩ ↦ ?_⟩
    · rcases hcase with rfl | rfl
      · rw [Rat.cast_min, lt_min_iff] at h2
        exact ⟨⟨p, hp, h1, h2.1⟩, fun hq' ↦ not_lt.mpr hq'.1 h2.2⟩
      · rw [Rat.cast_max, max_le_iff] at h1
        exact ⟨⟨p, hp, h1.1, h2⟩, fun hq' ↦ not_le.mpr hq'.2 h1.2⟩
    · by_cases hx : x.1 < (q.1 : ℝ)
      · exact ⟨_, ⟨p, hp, Or.inl rfl⟩, h1, by rw [Rat.cast_min]; exact lt_min h2 hx⟩
      · exact ⟨_, ⟨p, hp, Or.inr rfl⟩, by
          rw [Rat.cast_max]; exact max_le h1 (not_lt.mp fun hlt ↦ hnot ⟨not_lt.mp hx, hlt⟩), h2⟩
  · ext x; simp only [ratListDiffOne, hq, ↓reduceIte, Set.mem_sdiff, mem_preimage, mem_Ico]
    have hle : (q.2 : ℝ) ≤ (q.1 : ℝ) := Rat.cast_le.mpr (not_lt.mp hq)
    exact ⟨fun hx ↦ ⟨hx, fun h ↦ by linarith⟩, And.left⟩

private lemma ratListDiffOne_invariants {l : List (ℚ × ℚ)} {q : ℚ × ℚ}
    (hbnd : ∀ p ∈ l, 0 ≤ p.1 ∧ p.2 ≤ 1)
    (hdisj : l.Pairwise fun p₁ p₂ ↦
      Disjoint (Set.Ico (p₁.1 : ℝ) p₁.2) (Set.Ico (p₂.1 : ℝ) p₂.2)) :
    (∀ p ∈ ratListDiffOne l q, 0 ≤ p.1 ∧ p.2 ≤ 1) ∧
    ((ratListDiffOne l q).Pairwise fun p₁ p₂ ↦
      Disjoint (Set.Ico (p₁.1 : ℝ) p₁.2) (Set.Ico (p₂.1 : ℝ) p₂.2)) := by
  by_cases hq : q.1 < q.2
  · simp only [ratListDiffOne, hq, ↓reduceIte]
    have hsub1 : ∀ p : ℚ × ℚ, Set.Ico (p.1 : ℝ) ((min p.2 q.1 : ℚ) : ℝ) ⊆ Set.Ico (p.1 : ℝ) p.2 :=
      fun _ _ hx ↦ ⟨hx.1, hx.2.trans_le (Rat.cast_le.mpr (min_le_left _ _))⟩
    have hsub2 : ∀ p : ℚ × ℚ, Set.Ico ((max p.1 q.2 : ℚ) : ℝ) p.2 ⊆ Set.Ico (p.1 : ℝ) p.2 :=
      fun _ _ hx ↦ ⟨(Rat.cast_le.mpr (le_max_left _ _)).trans hx.1, hx.2⟩
    have hsub_all : ∀ {r : ℚ × ℚ} {tl : List (ℚ × ℚ)},
        r ∈ tl.flatMap (fun p ↦ [(p.1, min p.2 q.1), (max p.1 q.2, p.2)]) →
        ∃ p ∈ tl, Set.Ico (r.1 : ℝ) r.2 ⊆ Set.Ico (p.1 : ℝ) p.2 := fun {r tl} hr ↦ by
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨p, hp, rfl | rfl⟩; exacts [⟨p, hp, hsub1 p⟩, ⟨p, hp, hsub2 p⟩]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with ⟨p, hp, rfl | rfl⟩
      exacts [⟨(hbnd p hp).1, (min_le_left _ _).trans (hbnd p hp).2⟩,
        ⟨(hbnd p hp).1.trans (le_max_left _ _), (hbnd p hp).2⟩]
    · induction l with
      | nil => simp
      | cons p tl ih =>
        rcases List.pairwise_cons.mp hdisj with ⟨hp, htl⟩
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.pairwise_cons]
        refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_,
          ih (fun p' hp' ↦ hbnd p' (List.mem_cons_of_mem _ hp')) htl⟩
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
              have h1 : x < (q.1 : ℝ) := hx1.2.trans_le (Rat.cast_le.mpr (min_le_right _ _))
              have h2 : (q.2 : ℝ) ≤ x := (Rat.cast_le.mpr (le_max_right _ _)).trans hx2.1
              linarith [Rat.cast_lt (K := ℝ).mpr hq]
          · obtain ⟨p', hp', hsub'⟩ := hsub_all hr; exact (hp p' hp').mono (hsub1 p) hsub'
        · obtain ⟨p', hp', hsub'⟩ := hsub_all hr; exact (hp p' hp').mono (hsub2 p) hsub'
  · simp only [ratListDiffOne, hq, ↓reduceIte]; exact ⟨hbnd, hdisj⟩

private lemma ratEventCompl_props (l : List (ℚ × ℚ)) :
    evalRatIntervalUnion (ratEventCompl l) = (evalRatIntervalUnion l)ᶜ ∧
    (∀ p ∈ ratEventCompl l, 0 ≤ p.1 ∧ p.2 ≤ 1) ∧
    ((ratEventCompl l).Pairwise fun p₁ p₂ ↦
      Disjoint (Set.Ico (p₁.1 : ℝ) p₁.2) (Set.Ico (p₂.1 : ℝ) p₂.2)) := by
  induction l with
  | nil =>
    refine ⟨by ext x; simp [ratEventCompl, ratEventTop], by simp [ratEventCompl, ratEventTop],
      by simp [ratEventCompl, ratEventTop]⟩
  | cons q tl ih =>
    rcases ih with ⟨heq, hbnd, hdisj⟩; have hinv := ratListDiffOne_invariants (q := q) hbnd hdisj
    refine ⟨?_, hinv.1, hinv.2⟩
    change evalRatIntervalUnion (ratListDiffOne (ratEventCompl tl) q) = _
    rw [evalRatIntervalUnion_ratListDiffOne, heq, evalRatIntervalUnion_cons]; ext x; simp [and_comm]

private lemma measureReal_evalRatIntervalUnion_disjoint {cs : List (ℚ × ℚ)}
    (hbnd : ∀ p ∈ cs, 0 ≤ p.1 ∧ p.2 ≤ 1)
    (hdisj : cs.Pairwise fun p₁ p₂ ↦
      Disjoint (Set.Ico (p₁.1 : ℝ) p₁.2) (Set.Ico (p₂.1 : ℝ) p₂.2)) :
    unitIcoMeasure.real (evalRatIntervalUnion cs) =
      ((cs.map fun p ↦ max (0 : ℚ) (p.2 - p.1)).sum : ℚ) := by
  induction cs with
  | nil => simp
  | cons c tl ih =>
    rcases List.pairwise_cons.mp hdisj with ⟨hc_disj, htl_disj⟩
    have hdu : Disjoint (Subtype.val ⁻¹' Set.Ico (c.1 : ℝ) c.2 : Set UnitIco)
        (evalRatIntervalUnion tl) := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases mem_evalRatIntervalUnion_iff.mp hx2 with ⟨d, hd, hdx⟩
      exact Set.disjoint_left.mp (hc_disj d hd) hx1 hdx
    rw [evalRatIntervalUnion_cons, measureReal_union hdu (measurableSet_evalRatIntervalUnion tl),
      ih (fun p hp ↦ hbnd p (List.mem_cons_of_mem _ hp)) htl_disj]
    have hcb := hbnd c (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]; congr 1
    by_cases hle : c.1 ≤ c.2
    · rw [unitIcoMeasure_real_preimage_Ico (Rat.cast_nonneg.mpr hcb.1) (Rat.cast_le.mpr hle)
        (by exact_mod_cast hcb.2), max_eq_right (sub_nonneg.mpr hle), Rat.cast_sub]
    · rw [Set.Ico_eq_empty_of_le (Rat.cast_le.mpr (le_of_not_ge hle)), preimage_empty,
        measureReal_empty, max_eq_left (sub_nonpos.mpr (le_of_not_ge hle)), Rat.cast_zero]

/-- Exact real-measure identity: `(evalRatEvent l).measure.toReal = ratIntervalUnionMeasure l`. -/
theorem evalRatEvent_measure_toReal (l : List (ℚ × ℚ)) :
    (evalRatEvent l).measure.toReal = (ratIntervalUnionMeasure l : ℝ) := by
  have hadd : unitIcoMeasure.real (evalRatIntervalUnion l) +
      unitIcoMeasure.real (evalRatIntervalUnion l)ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right (measurableSet_evalRatIntervalUnion l).compl,
      union_compl_self, measureReal_def, measure_univ, ENNReal.toReal_one]
  obtain ⟨hcompl, hbnd, hdisj⟩ := ratEventCompl_props l
  rw [evalRatEvent_def, MeasureAlgebra.measure_mk, ← measureReal_def,
    ratIntervalUnionMeasure_def, Rat.cast_sub, Rat.cast_one,
    ← measureReal_evalRatIntervalUnion_disjoint hbnd hdisj, hcompl]
  linarith

@[simp, grind =] theorem evalRatEvent_bot : evalRatEvent ratEventBot = ⊥ :=
  (mk_eq_of_set_eq evalRatIntervalUnion_nil).trans (MeasureAlgebra.mk_empty unitIcoMeasure)

@[simp, grind =] theorem evalRatEvent_top : evalRatEvent ratEventTop = ⊤ :=
  (mk_eq_of_set_eq (by ext x; simp [ratEventTop])).trans (MeasureAlgebra.mk_univ unitIcoMeasure)

@[simp, grind =] theorem evalRatEvent_union (l₁ l₂ : List (ℚ × ℚ)) :
    evalRatEvent (ratEventUnion l₁ l₂) = evalRatEvent l₁ ⊔ evalRatEvent l₂ :=
  (mk_eq_of_set_eq (evalRatIntervalUnion_append l₁ l₂)).trans
    (MeasureAlgebra.mk_union unitIcoMeasure _ _)

@[simp, grind =] theorem evalRatIntervalUnion_inter (l₁ l₂ : List (ℚ × ℚ)) :
    evalRatIntervalUnion (ratEventInter l₁ l₂) =
      evalRatIntervalUnion l₁ ∩ evalRatIntervalUnion l₂ := by
  ext x; simp only [mem_evalRatIntervalUnion_iff, mem_inter_iff, ratEventInter, List.mem_flatMap,
    List.mem_map]
  refine ⟨fun ⟨_, ⟨p, hp, q, hq, rfl⟩, h1, h2⟩ ↦ ?_, fun ⟨⟨p, hp, hp1, hp2⟩, ⟨q, hq, hq1, hq2⟩⟩ ↦
    ⟨_, ⟨p, hp, q, hq, rfl⟩, by rw [Rat.cast_max]; exact max_le hp1 hq1,
      by rw [Rat.cast_min]; exact lt_min hp2 hq2⟩⟩
  rw [Rat.cast_max, max_le_iff] at h1; rw [Rat.cast_min, lt_min_iff] at h2
  exact ⟨⟨p, hp, h1.1, h2.1⟩, ⟨q, hq, h1.2, h2.2⟩⟩

@[simp, grind =] theorem evalRatEvent_inter (l₁ l₂ : List (ℚ × ℚ)) :
    evalRatEvent (ratEventInter l₁ l₂) = evalRatEvent l₁ ⊓ evalRatEvent l₂ :=
  (mk_eq_of_set_eq (evalRatIntervalUnion_inter l₁ l₂)).trans
    (MeasureAlgebra.mk_inter unitIcoMeasure _ _)

@[simp, grind =] theorem evalRatIntervalUnion_compl (l : List (ℚ × ℚ)) :
    evalRatIntervalUnion (ratEventCompl l) = (evalRatIntervalUnion l)ᶜ := (ratEventCompl_props l).1

@[simp, grind =] theorem evalRatEvent_compl (l : List (ℚ × ℚ)) :
    evalRatEvent (ratEventCompl l) = (evalRatEvent l)ᶜ :=
  (mk_eq_of_set_eq (evalRatIntervalUnion_compl l)).trans (MeasureAlgebra.mk_compl unitIcoMeasure _)

@[simp, grind =] theorem evalRatEvent_symmDiff (l₁ l₂ : List (ℚ × ℚ)) :
    evalRatEvent (ratEventSymmDiff l₁ l₂) = evalRatEvent l₁ ∆ evalRatEvent l₂ := by
  rw [ratEventSymmDiff, evalRatEvent_union, evalRatEvent_inter, evalRatEvent_inter,
    evalRatEvent_compl, evalRatEvent_compl, symmDiff_def, _root_.sdiff_eq, _root_.sdiff_eq,
    inf_comm (evalRatEvent l₁)ᶜ]

private lemma computable_ratListDiffOne : Computable₂ ratListDiffOne := by
  have hflat : Computable fun r : List (ℚ × ℚ) × (ℚ × ℚ) ↦
      r.1.flatMap fun p ↦ [(p.1, min p.2 r.2.1), (max p.1 r.2.2, p.2)] :=
    computable_list_flatMap Computable.fst <| Computable.to₂ <|
      Computable.list_cons.comp ((Computable.fst.comp Computable.snd).pair
        (computable_rat_min.comp (Computable.snd.comp Computable.snd)
          (Computable.fst.comp (Computable.snd.comp Computable.fst))))
        (Computable.list_cons.comp ((computable_rat_max.comp (Computable.fst.comp Computable.snd)
            (Computable.snd.comp (Computable.snd.comp Computable.fst))).pair
            (Computable.snd.comp Computable.snd)) (Computable.const []))
  exact Computable₂.mk <| (Computable.cond (computable_rat_ltB.comp
    (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
    hflat Computable.fst).of_eq fun ⟨l, q⟩ ↦ by by_cases h : q.1 < q.2 <;> simp [ratListDiffOne, h]

/-- `ratEventUnion` is computable. -/
theorem computable_ratEventUnion : Computable₂ ratEventUnion := Computable.list_append

/-- `ratEventInter` is computable. -/
theorem computable_ratEventInter : Computable₂ ratEventInter :=
  Computable₂.mk <| computable_list_flatMap Computable.fst <| Computable.to₂ <|
    Computable.list_map (Computable.snd.comp Computable.fst) <| Computable.to₂ <|
      (computable_rat_max.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (Computable.fst.comp Computable.snd)).pair
      (computable_rat_min.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
        (Computable.snd.comp Computable.snd))

/-- `ratEventCompl` is computable. -/
theorem computable_ratEventCompl : Computable ratEventCompl :=
  (computable_list_foldr Computable.id (Computable.const ratEventTop)
    (computable_ratListDiffOne.comp (Computable.snd.comp Computable.snd)
      (Computable.fst.comp Computable.snd)).to₂).of_eq fun _ ↦ rfl

/-- `ratEventSymmDiff` is computable. -/
theorem computable_ratEventSymmDiff : Computable₂ ratEventSymmDiff :=
  Computable₂.mk <| computable_ratEventUnion.comp
    (computable_ratEventInter.comp Computable.fst (computable_ratEventCompl.comp Computable.snd))
    (computable_ratEventInter.comp (computable_ratEventCompl.comp Computable.fst) Computable.snd)

/-- `ratIntervalUnionMeasure` is computable on `List (ℚ × ℚ)`. -/
theorem computable_ratIntervalUnionMeasure : Computable ratIntervalUnionMeasure := by
  have hmap := Computable.list_map computable_ratEventCompl (Computable.to₂ <|
    computable_rat_max.comp (Computable.const (0 : ℚ))
      (computable_rat_sub.comp (Computable.snd.comp Computable.snd)
        (Computable.fst.comp Computable.snd)))
  have hsum := computable_list_foldr hmap (Computable.const (0 : ℚ)) (Computable.to₂ <|
    computable_rat_add.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd))
  exact (computable_rat_sub.comp (Computable.const (1 : ℚ)) hsum).of_eq fun l ↦ by
    change 1 - List.foldr (· + ·) 0 _ = _; rw [← List.sum_eq_foldr]; rfl

private lemma exists_truncation_sdiff_lt (s : ℕ → Set UnitIco) (hs : ∀ n, MeasurableSet (s n))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, unitIcoMeasure ((⋃ n, s n) \ ⋃ n < N, s n) < ENNReal.ofReal δ := by
  have hmono : Monotone fun N : ℕ ↦ ⋃ n < N, s n := fun _ _ hmn _ hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨k, hk, hxk⟩; exact mem_iUnion₂.mpr ⟨k, hk.trans_le hmn, hxk⟩
  have hunion : (⋃ N : ℕ, ⋃ n < N, s n) = ⋃ n, s n := by
    ext x; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨_, k, _, hxk⟩ ↦ ⟨k, hxk⟩, fun ⟨k, hxk⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hxk⟩⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    ((ENNReal.continuousAt_toReal (measure_ne_top unitIcoMeasure (⋃ n, s n))).tendsto.comp
      (hunion ▸ tendsto_measure_iUnion_atTop hmono)) δ hδ
  have hsub : (⋃ n < N, s n) ⊆ ⋃ n, s n := fun _ hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨k, _, hxk⟩; exact mem_iUnion.mpr ⟨k, hxk⟩
  refine ⟨N, ?_⟩
  rw [measure_sdiff hsub (MeasurableSet.biUnion (to_countable _) fun k _ ↦ hs k).nullMeasurableSet
      (measure_ne_top _ _), ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top _ _)),
    ENNReal.ofReal_lt_ofReal_iff hδ,
    ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _)]
  have hdist : |(unitIcoMeasure (⋃ n, s n)).toReal -
      (unitIcoMeasure (⋃ n < N, s n)).toReal| < δ := by
    simpa [Real.dist_eq, abs_sub_comm] using hN N le_rfl
  rwa [abs_of_nonneg (sub_nonneg.mpr
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)))] at hdist

/-- Any measurable set `A ⊆ UnitIco` can be approximated within any `ε > 0` in symmetric-difference
measure by a finite union of rational half-open intervals. -/
theorem exists_evalRatIntervalUnion_dist_lt {A : Set UnitIco} (hA : MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List (ℚ × ℚ), unitIcoMeasure.real (A ∆ evalRatIntervalUnion l) < ε := by
  classical
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  obtain ⟨U, hAU, hUo, _, hU_lt⟩ := (measurableSet_Ico.subtype_image hA).exists_isOpen_sdiff_lt
    (by rw [← unitIcoMeasure_apply]; exact measure_ne_top _ _) hε2
  let B : Set (ℚ × ℚ) := {p | p.1 < p.2 ∧ Set.Ioo (p.1 : ℝ) p.2 ⊆ U}
  let seq : ℕ → Set UnitIco := fun n ↦ let p := Denumerable.ofNat (ℚ × ℚ) n
    if p ∈ B then Subtype.val ⁻¹' Set.Ioo (p.1 : ℝ) p.2 else ∅
  have hU_pre : Subtype.val ⁻¹' U = ⋃ n : ℕ, seq n := by
    ext x; simp only [mem_preimage, mem_iUnion, seq]; refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
    · obtain ⟨a, b, ⟨hax, hxb⟩, habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hUo.mem_nhds hx)
      obtain ⟨q₁, hq₁a, hq₁x⟩ := exists_rat_btwn hax; obtain ⟨q₂, hxq₂, hq₂b⟩ := exists_rat_btwn hxb
      have hpB : (q₁, q₂) ∈ B := ⟨Rat.cast_lt.mp (hq₁x.trans hxq₂),
        fun z hz ↦ habU ⟨hq₁a.trans hz.1, hz.2.trans hq₂b⟩⟩
      exact ⟨@Encodable.encode (ℚ × ℚ) Denumerable.toEncodable (q₁, q₂), by
        rw [@Denumerable.ofNat_encode (ℚ × ℚ) _ (q₁, q₂), ite_eq_left hpB]; exact ⟨hq₁x, hxq₂⟩⟩
    · by_cases hB : Denumerable.ofNat (ℚ × ℚ) n ∈ B
      · rw [ite_eq_left hB] at hn; exact hB.2 hn
      · rw [ite_eq_right hB] at hn; exact hn.elim
  obtain ⟨N, hN⟩ := exists_truncation_sdiff_lt seq (fun n ↦ by
    dsimp only [seq]; split_ifs
    exacts [measurable_subtype_coe measurableSet_Ioo, MeasurableSet.empty]) (half_pos hε)
  rw [← hU_pre] at hN
  let l := ((List.range N).map (Denumerable.ofNat (ℚ × ℚ))).filter (fun p ↦ decide (p ∈ B))
  have hAE_eq : (⋃ n < N, seq n) =ᵐ[unitIcoMeasure] evalRatIntervalUnion l := by
    refine measure_symmDiff_eq_zero_iff.mp (measure_mono_null (t := ⋃ p : {p // p ∈ l},
        Subtype.val ⁻¹' ({(p.1.1 : ℝ)} : Set ℝ)) (fun x hx ↦ ?_) (measure_iUnion_null fun _ ↦ by
        rw [unitIcoMeasure_preimage_val]
        exact measure_mono_null inter_subset_left Real.volume_singleton))
    have hmem_seq : x ∈ (⋃ n < N, seq n) ↔ ∃ p ∈ l, (p.1 : ℝ) < x.1 ∧ x.1 < (p.2 : ℝ) := by
      simp only [mem_iUnion, exists_prop, seq, l, List.mem_filter, List.mem_map, List.mem_range,
        decide_eq_true_eq]
      refine ⟨fun ⟨n, hn, hxn⟩ ↦ ?_, fun ⟨p, ⟨⟨n, hn, hnp⟩, hB⟩, hxp⟩ ↦
        ⟨n, hn, by rw [hnp, ite_eq_left hB]; exact hxp⟩⟩
      by_cases hB : Denumerable.ofNat (ℚ × ℚ) n ∈ B
      · rw [ite_eq_left hB] at hxn; exact ⟨_, ⟨⟨n, hn, rfl⟩, hB⟩, hxn⟩
      · rw [ite_eq_right hB] at hxn; exact hxn.elim
    rw [mem_symmDiff, hmem_seq, mem_evalRatIntervalUnion_iff] at hx
    rcases hx with ⟨⟨p, hp, h1, h2⟩, hnot⟩ | ⟨⟨p, hp, h1, h2⟩, hnot⟩
    · exact absurd ⟨p, hp, h1.le, h2⟩ hnot
    · rcases eq_or_lt_of_le h1 with heq | hlt
      exacts [mem_iUnion.mpr ⟨⟨p, hp⟩, heq.symm⟩, absurd ⟨p, hp, hlt, h2⟩ hnot]
  have hU_sdiff_A : unitIcoMeasure ((Subtype.val ⁻¹' U) \ A) < ENNReal.ofReal (ε / 2) := by
    rw [unitIcoMeasure_apply, show Subtype.val '' ((Subtype.val ⁻¹' U) \ A) =
        (U ∩ Set.Ico 0 1) \ (Subtype.val '' A) by
      ext y; exact ⟨fun ⟨x, ⟨hxU, hxA⟩, hxy⟩ ↦ ⟨⟨hxy ▸ hxU, hxy ▸ x.2⟩,
          fun ⟨z, hzA, hzx⟩ ↦ hxA ((Subtype.ext (hzx.trans hxy.symm)) ▸ hzA)⟩,
        fun ⟨⟨hyU, hyI⟩, hyA⟩ ↦ ⟨⟨y, hyI⟩, ⟨hyU, fun h ↦ hyA ⟨_, h, rfl⟩⟩, rfl⟩⟩]
    exact (measure_mono (sdiff_subset_sdiff_left inter_subset_left)).trans_lt hU_lt
  have hsymm_lt : unitIcoMeasure (A ∆ evalRatIntervalUnion l) < ENNReal.ofReal ε :=
    calc unitIcoMeasure (A ∆ evalRatIntervalUnion l)
        = unitIcoMeasure (A ∆ (⋃ n < N, seq n)) := measure_congr <| by
          filter_upwards [hAE_eq] with x hx
          rw [mem_symmDiff, mem_symmDiff, hx]
      _ ≤ unitIcoMeasure (A ∆ (Subtype.val ⁻¹' U)) +
            unitIcoMeasure ((Subtype.val ⁻¹' U) ∆ (⋃ n < N, seq n)) :=
          (measure_mono (symmDiff_triangle _ _ _)).trans (measure_union_le _ _)
      _ = unitIcoMeasure ((Subtype.val ⁻¹' U) \ A) +
            unitIcoMeasure ((Subtype.val ⁻¹' U) \ (⋃ n < N, seq n)) := by
          have hsubU : (⋃ n < N, seq n) ⊆ Subtype.val ⁻¹' U := by
            rw [hU_pre]; exact fun _ hx ↦ by
              rcases mem_iUnion₂.mp hx with ⟨n, _, hn⟩; exact mem_iUnion.mpr ⟨n, hn⟩
          rw [symmDiff_def,
            sdiff_eq_empty.mpr (show A ⊆ Subtype.val ⁻¹' U from fun x hx ↦ hAU ⟨x, hx, rfl⟩),
            empty_union, symmDiff_def, sdiff_eq_empty.mpr hsubU, union_empty]
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := ENNReal.add_lt_add hU_sdiff_A hN
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
  refine ⟨l, ?_⟩; rw [measureReal_def]
  exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hsymm_lt).trans_eq
    (ENNReal.toReal_ofReal hε.le)

/-- Rational-interval events `n ↦ evalRatEvent (ofNat n)` are dense in
`MeasureAlgebra unitIcoMeasure`. -/
theorem denseRange_evalRatEvent :
    DenseRange (fun n : ℕ ↦ evalRatEvent (Denumerable.ofNat (List (ℚ × ℚ)) n)) := by
  rw [Metric.denseRange_iff]; intro a ε hε
  induction a using MeasureAlgebra.ind with | _ A hA =>
  obtain ⟨l, hl⟩ := exists_evalRatIntervalUnion_dist_lt hA hε
  refine ⟨@Encodable.encode (List (ℚ × ℚ)) Denumerable.toEncodable l, ?_⟩
  rw [@Denumerable.ofNat_encode (List (ℚ × ℚ)) _ l, evalRatEvent_def, MeasureAlgebra.dist_mk_mk]
  exact hl

end RatIntervalEvents

/-! ### 3. Rational Simple Random Variables on `UnitIco` -/

section RatSimpleRV

/-- Evaluation of a rational simple function code on `UnitIco`. -/
noncomputable def evalRatSimple {α : Type*} [Inhabited α] (l : List ((ℚ × ℚ) × α))
    (x : UnitIco) : α :=
  match l with
  | [] => default
  | (p, v) :: rest => if (p.1 : ℝ) ≤ x.1 ∧ x.1 < (p.2 : ℝ) then v else evalRatSimple rest x

@[simp, grind =] theorem evalRatSimple_nil {α : Type*} [Inhabited α] (x : UnitIco) :
    evalRatSimple ([] : List ((ℚ × ℚ) × α)) x = default := by rfl

@[simp, grind =] theorem evalRatSimple_cons {α : Type*} [Inhabited α] (p : ℚ × ℚ) (v : α)
    (rest : List ((ℚ × ℚ) × α)) (x : UnitIco) :
    evalRatSimple ((p, v) :: rest) x =
      if (p.1 : ℝ) ≤ x.1 ∧ x.1 < (p.2 : ℝ) then v else evalRatSimple rest x := by rfl

/-- Every rational simple function `evalRatSimple l : UnitIco → α` is measurable. -/
theorem measurable_evalRatSimple {α : Type*} [Inhabited α] [MeasurableSpace α]
    (l : List ((ℚ × ℚ) × α)) : Measurable (evalRatSimple l) := by
  induction l with
  | nil => exact measurable_const
  | cons _ _ ih =>
    exact Measurable.ite (measurable_subtype_coe measurableSet_Ico) measurable_const ih

/-- The `RandomVar α unitIcoMeasure` class represented by a rational simple function code `l`. -/
noncomputable def evalRatSimpleRV {α : Type*} [Inhabited α] [MeasurableSpace α]
    (l : List ((ℚ × ℚ) × α)) : RandomVar α unitIcoMeasure :=
  RandomVar.mk unitIcoMeasure (evalRatSimple l) (measurable_evalRatSimple l)

/-- Definitional unfolding of `evalRatSimpleRV`. -/
theorem evalRatSimpleRV_def {α : Type*} [Inhabited α] [MeasurableSpace α]
    (l : List ((ℚ × ℚ) × α)) : evalRatSimpleRV l =
      RandomVar.mk unitIcoMeasure (evalRatSimple l) (measurable_evalRatSimple l) := by rfl

/-- Code for the constant random variable taking value `a` everywhere on `[0, 1)`. -/
def ratSimpleConst {α : Type*} (a : α) : List ((ℚ × ℚ) × α) := [((0, 1), a)]

/-- Definitional unfolding of `ratSimpleConst`. -/
theorem ratSimpleConst_def {α : Type*} (a : α) : ratSimpleConst a = [((0, 1), a)] := by rfl

@[simp, grind =] theorem evalRatSimple_const {α : Type*} [Inhabited α] (a : α) (x : UnitIco) :
    evalRatSimple (ratSimpleConst a) x = a := by simp [ratSimpleConst, x.2.1, x.2.2]

@[simp, grind =] theorem evalRatSimpleRV_const {α : Type*} [Inhabited α] [MeasurableSpace α]
    (a : α) : evalRatSimpleRV (ratSimpleConst a) = RandomVar.const unitIcoMeasure a := by
  rw [evalRatSimpleRV_def, RandomVar.const_def, RandomVar.mk_eq_mk_iff]
  exact Filter.EventuallyEq.of_eq (funext (evalRatSimple_const a))

/-- Code for the two-piece simple function taking value `a` on `[0, 1/2)` and `b` on `[1/2, 1)`. -/
def ratSimpleTwoPiece {α : Type*} (a b : α) : List ((ℚ × ℚ) × α) :=
  [((0, 1 / 2), a), ((1 / 2, 1), b)]

/-- Definitional unfolding of `ratSimpleTwoPiece`. -/
theorem ratSimpleTwoPiece_def {α : Type*} (a b : α) :
    ratSimpleTwoPiece a b = [((0, 1 / 2), a), ((1 / 2, 1), b)] := by rfl

@[simp, grind =] theorem evalRatSimple_twoPiece {α : Type*} [Inhabited α] (a b : α) (x : UnitIco) :
    evalRatSimple (ratSimpleTwoPiece a b) x = if x.1 < (1 / 2 : ℝ) then a else b := by
  have hhalf : ((1 / 2 : ℚ) : ℝ) = (1 / 2 : ℝ) := by norm_num
  simp only [ratSimpleTwoPiece, evalRatSimple_cons, evalRatSimple_nil, Rat.cast_zero, Rat.cast_one,
    hhalf, x.2.1, true_and, x.2.2, and_true]
  by_cases h : x.1 < (1 / 2 : ℝ)
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (not_lt.mp h)]

/-- `ratSimpleConst` is computable. -/
theorem computable_ratSimpleConst {α : Type*} [Primcodable α] :
    Computable (ratSimpleConst (α := α)) :=
  Computable.list_cons.comp
    ((Computable.const ((0 : ℚ), (1 : ℚ))).pair Computable.id) (Computable.const [])

/-- `ratSimpleTwoPiece` is computable. -/
theorem computable_ratSimpleTwoPiece {α : Type*} [Primcodable α] :
    Computable₂ (ratSimpleTwoPiece (α := α)) :=
  Computable₂.mk <| Computable.list_cons.comp
    ((Computable.const ((0 : ℚ), (1 / 2 : ℚ))).pair Computable.fst)
    (Computable.list_cons.comp
      ((Computable.const ((1 / 2 : ℚ), (1 : ℚ))).pair Computable.snd) (Computable.const []))

/-- Exact syntactic preimage `evalRatSimple l ⁻¹' {a}` as a rational interval list. -/
def ratSimpleLevelSet {α : Type*} [Inhabited α] [DecidableEq α]
    (l : List ((ℚ × ℚ) × α)) (a : α) : List (ℚ × ℚ) :=
  match l with
  | [] => if default = a then ratEventTop else ratEventBot
  | (p, v) :: rest =>
    if v = a then p :: ratListDiffOne (ratSimpleLevelSet rest a) p
    else ratListDiffOne (ratSimpleLevelSet rest a) p

/-- Evaluation of `ratSimpleLevelSet l a` equals `{x | evalRatSimple l x = a}`. -/
theorem evalRatIntervalUnion_ratSimpleLevelSet {α : Type*} [Inhabited α] [DecidableEq α]
    (l : List ((ℚ × ℚ) × α)) (a : α) :
    evalRatIntervalUnion (ratSimpleLevelSet l a) = {x : UnitIco | evalRatSimple l x = a} := by
  induction l with
  | nil =>
    ext x; simp only [ratSimpleLevelSet, evalRatSimple_nil, mem_ofPred_eq]; split_ifs with h
    · simp [ratEventTop, h]
    · simp [ratEventBot, h]
  | cons hd rest ih =>
    rcases hd with ⟨p, v⟩; ext x; simp only [ratSimpleLevelSet, evalRatSimple_cons, mem_ofPred_eq]
    by_cases hv : v = a
    · simp only [hv, ↓reduceIte, evalRatIntervalUnion_cons, evalRatIntervalUnion_ratListDiffOne, ih,
        mem_union, Set.mem_sdiff, mem_preimage, mem_Ico, mem_ofPred_eq]
      by_cases hx : (p.1 : ℝ) ≤ x.1 ∧ x.1 < (p.2 : ℝ) <;> simp [hx]
    · simp only [hv, ↓reduceIte, evalRatIntervalUnion_ratListDiffOne, ih, Set.mem_sdiff,
        mem_preimage, mem_Ico, mem_ofPred_eq]
      by_cases hx : (p.1 : ℝ) ≤ x.1 ∧ x.1 < (p.2 : ℝ) <;> simp [hx, hv]

/-- `evalRatEvent (ratSimpleLevelSet l a)` equals the measure-algebra class of
`{x | evalRatSimple l x = a}`. -/
theorem evalRatEvent_ratSimpleLevelSet {α : Type*} [Inhabited α] [DecidableEq α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (l : List ((ℚ × ℚ) × α)) (a : α) :
    evalRatEvent (ratSimpleLevelSet l a) =
      MeasureAlgebra.mk unitIcoMeasure {x : UnitIco | evalRatSimple l x = a}
        (measurable_evalRatSimple l (MeasurableSet.of_discrete (s := {a}))) :=
  mk_eq_of_set_eq (evalRatIntervalUnion_ratSimpleLevelSet l a)

/-- `ratSimpleLevelSet` is computable. -/
theorem computable_ratSimpleLevelSet {α : Type*} [Inhabited α] [Primcodable α] [DecidableEq α] :
    Computable₂ (ratSimpleLevelSet (α := α)) := by
  have heq : Computable₂ fun x y : α ↦ decide (x = y) := Computable₂.mk Primrec.eq.decide.to_comp
  have hbase : Computable fun p : List ((ℚ × ℚ) × α) × α ↦
      if default = p.2 then ratEventTop else ratEventBot :=
    (Computable.cond (heq.comp (Computable.const (default : α)) Computable.snd)
      (Computable.const ratEventTop) (Computable.const ratEventBot)).of_eq fun p ↦ by
      by_cases h : (default : α) = p.2 <;> simp [h]
  let Q := (List ((ℚ × ℚ) × α) × α) × (((ℚ × ℚ) × α) × List (ℚ × ℚ))
  have hp : Computable fun q : Q ↦ q.2.1.1 :=
    Computable.fst.comp (Computable.fst.comp Computable.snd)
  have hdiff := computable_ratListDiffOne.comp (Computable.snd.comp Computable.snd) hp
  have hstep : Computable fun q : Q ↦
      if q.2.1.2 = q.1.2 then q.2.1.1 :: ratListDiffOne q.2.2 q.2.1.1
      else ratListDiffOne q.2.2 q.2.1.1 :=
    (Computable.cond (heq.comp (Computable.snd.comp (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.fst))
      (Computable.list_cons.comp hp hdiff) hdiff).of_eq fun q ↦ by
      by_cases h : q.2.1.2 = q.1.2 <;> simp [h]
  refine Computable₂.mk <| (computable_list_foldr Computable.fst hbase hstep.to₂).of_eq
    fun ⟨l, a⟩ ↦ ?_
  induction l with
  | nil => rfl
  | cons hd _ ih => rcases hd with ⟨p, v⟩; simp [ratSimpleLevelSet, ih]

private lemma evalRatSimple_of_mem {α : Type*} [Inhabited α] {t : UnitIco}
    {m : List ((ℚ × ℚ) × α)} {y : α}
    (hall : ∀ e ∈ m, ((e.1.1 : ℝ) ≤ t.1 ∧ t.1 < (e.1.2 : ℝ)) → e.2 = y)
    (hex : ∃ e ∈ m, (e.1.1 : ℝ) ≤ t.1 ∧ t.1 < (e.1.2 : ℝ)) : evalRatSimple m t = y := by
  induction m with
  | nil => obtain ⟨_, he, _⟩ := hex; cases he
  | cons e rest ih =>
    rw [evalRatSimple_cons]; obtain ⟨e', he', ht'⟩ := hex
    by_cases h : (e.1.1 : ℝ) ≤ t.1 ∧ t.1 < (e.1.2 : ℝ)
    · rw [ite_eq_left h]; exact hall e (List.mem_cons_self ..) h
    · rw [ite_eq_right h]; rcases List.mem_cons.mp he' with rfl | he'
      exacts [absurd ht' h,
        ih (fun e'' he'' ↦ hall e'' (List.mem_cons_of_mem _ he'')) ⟨e', he', ht'⟩]

/-- Any `x : RandomVar α unitIcoMeasure` into a countable discrete space can be approximated within
any `ε > 0` in disagreement distance by a rational simple random variable `evalRatSimpleRV l`. -/
theorem exists_evalRatSimpleRV_dist_lt {α : Type*} [Inhabited α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α]
    (x : RandomVar α unitIcoMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : List ((ℚ × ℚ) × α), dist x (evalRatSimpleRV l) < ε := by
  classical
  induction x using RandomVar.ind with | _ f hf =>
  obtain ⟨g, hg⟩ := exists_surjective_nat α
  let fiber : ℕ → Set UnitIco := fun k ↦ f ⁻¹' {g k}
  have hfiber_meas : ∀ k, MeasurableSet (fiber k) := fun k ↦ hf MeasurableSet.of_discrete
  have huniv : (⋃ k : ℕ, fiber k) = Set.univ := by
    ext t; simp only [mem_iUnion, mem_univ, iff_true, fiber, mem_preimage, mem_singleton_iff]
    obtain ⟨k, hk⟩ := hg (f t); exact ⟨k, hk.symm⟩
  obtain ⟨N, hN⟩ := exists_truncation_sdiff_lt fiber hfiber_meas (half_pos hε)
  rw [huniv, ← Set.compl_eq_univ_sdiff] at hN
  choose approx happrox using fun k : ℕ ↦
    exists_evalRatIntervalUnion_dist_lt (hfiber_meas k) (show 0 < ε / (2 * (N + 1 : ℝ)) by
      positivity)
  let l : List ((ℚ × ℚ) × α) := (List.range N).flatMap fun k ↦ (approx k).map (·, g k)
  have hsub : {t : UnitIco | f t ≠ evalRatSimple l t} ⊆
      (⋃ k < N, fiber k)ᶜ ∪ ⋃ k < N, fiber k ∆ evalRatIntervalUnion (approx k) := by
    intro t ht; by_cases hcov : t ∈ ⋃ k < N, fiber k
    · right; by_contra hno; simp only [mem_iUnion, exists_prop, not_exists, not_and] at hno
      have hiff : ∀ k < N, t ∈ evalRatIntervalUnion (approx k) ↔ t ∈ fiber k := fun k hk ↦ by
        have := hno k hk
        rw [mem_symmDiff, not_or, not_and_or, not_and_or, not_not, not_not] at this; tauto
      obtain ⟨k₀, hk₀N, hk₀⟩ := mem_iUnion₂.mp hcov
      refine ht (evalRatSimple_of_mem (fun e he hte ↦ ?_) ?_).symm
      · simp only [l, List.mem_flatMap, List.mem_range, List.mem_map] at he
        rcases he with ⟨k, hkN, p, hp, rfl⟩
        exact ((hiff k hkN).mp (mem_evalRatIntervalUnion_iff.mpr ⟨p, hp, hte⟩)).symm
      · obtain ⟨p, hp, hpt⟩ := mem_evalRatIntervalUnion_iff.mp ((hiff k₀ hk₀N).mpr hk₀)
        exact ⟨(p, g k₀), by
          simp only [l, List.mem_flatMap, List.mem_range, List.mem_map]
          exact ⟨k₀, hk₀N, p, hp, rfl⟩, hpt⟩
    · exact Or.inl hcov
  refine ⟨l, ?_⟩; rw [evalRatSimpleRV_def, RandomVar.dist_mk_mk, measureReal_def]
  have hsum_err : unitIcoMeasure (⋃ k < N, fiber k ∆ evalRatIntervalUnion (approx k)) ≤
      ENNReal.ofReal (ε / 2) := by
    have hle1 : unitIcoMeasure (⋃ k < N, fiber k ∆ evalRatIntervalUnion (approx k)) ≤
        ∑ k ∈ Finset.range N, unitIcoMeasure (fiber k ∆ evalRatIntervalUnion (approx k)) := by
      rw [show (⋃ k < N, fiber k ∆ evalRatIntervalUnion (approx k)) =
          ⋃ k ∈ Finset.range N, fiber k ∆ evalRatIntervalUnion (approx k) by ext t; simp]
      exact measure_biUnion_finset_le _ _
    have hle2 : ∑ k ∈ Finset.range N, unitIcoMeasure (fiber k ∆ evalRatIntervalUnion (approx k)) ≤
        ∑ _k ∈ Finset.range N, ENNReal.ofReal (ε / (2 * (N + 1 : ℝ))) :=
      Finset.sum_le_sum fun k _ ↦ by
        rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        exact ENNReal.ofReal_le_ofReal (happrox k).le
    calc unitIcoMeasure (⋃ k < N, fiber k ∆ evalRatIntervalUnion (approx k))
        ≤ (N : ℝ≥0∞) * ENNReal.ofReal (ε / (2 * (N + 1 : ℝ))) := by simpa using hle1.trans hle2
      _ = ENNReal.ofReal ((N : ℝ) * (ε / (2 * (N + 1 : ℝ)))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
      _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal <| by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          nlinarith
  have htot : unitIcoMeasure {t : UnitIco | f t ≠ evalRatSimple l t} < ENNReal.ofReal ε :=
    calc unitIcoMeasure {t : UnitIco | f t ≠ evalRatSimple l t}
        ≤ unitIcoMeasure ((⋃ k < N, fiber k)ᶜ) +
            unitIcoMeasure (⋃ k < N, fiber k ∆ evalRatIntervalUnion (approx k)) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hN hsum_err
      _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
  exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top htot).trans_eq
    (ENNReal.toReal_ofReal hε.le)

/-- Rational simple `ℕ`-valued random variables are dense in `RandomVar ℕ unitIcoMeasure`. -/
theorem denseRange_evalRatSimpleRV_nat :
    DenseRange (fun n : ℕ ↦
      evalRatSimpleRV (α := ℕ) (Denumerable.ofNat (List ((ℚ × ℚ) × ℕ)) n)) := by
  rw [Metric.denseRange_iff]; intro x ε hε
  obtain ⟨l, hl⟩ := exists_evalRatSimpleRV_dist_lt x hε
  refine ⟨@Encodable.encode (List ((ℚ × ℚ) × ℕ)) Denumerable.toEncodable l, ?_⟩
  rw [@Denumerable.ofNat_encode (List ((ℚ × ℚ) × ℕ)) _ l]; exact hl

end RatSimpleRV

/-! ### 4. Parameterized Simple Random Variables along `e : ℕ → M` -/

section ParameterizedRatSimpleRV

/-- Pointwise evaluation of a `ℕ`-valued rational simple code pushed forward along `e : ℕ → M`. -/
noncomputable def evalRatSimpleOn {M : Type*} (e : ℕ → M) (l : List ((ℚ × ℚ) × ℕ))
    (x : UnitIco) : M := e (evalRatSimple l x)

/-- Definitional unfolding of `evalRatSimpleOn`. -/
theorem evalRatSimpleOn_def {M : Type*} (e : ℕ → M) (l : List ((ℚ × ℚ) × ℕ)) (x : UnitIco) :
    evalRatSimpleOn e l x = e (evalRatSimple l x) := by rfl

/-- Any parameterized rational simple function `evalRatSimpleOn e l` is measurable when `M` has
the discrete measurable space. -/
theorem measurable_evalRatSimpleOn {M : Type*} [MeasurableSpace M]
    (e : ℕ → M) (l : List ((ℚ × ℚ) × ℕ)) : Measurable (evalRatSimpleOn e l) :=
  (Measurable.of_discrete (f := e)).comp (measurable_evalRatSimple l)

/-- The `RandomVar M unitIcoMeasure` represented by `evalRatSimpleOn e l`. -/
noncomputable def evalRatSimpleOnRV {M : Type*} [MeasurableSpace M]
    (e : ℕ → M) (l : List ((ℚ × ℚ) × ℕ)) : RandomVar M unitIcoMeasure :=
  RandomVar.mk unitIcoMeasure (evalRatSimpleOn e l) (measurable_evalRatSimpleOn e l)

/-- Definitional unfolding of `evalRatSimpleOnRV`. -/
theorem evalRatSimpleOnRV_def {M : Type*} [MeasurableSpace M]
    (e : ℕ → M) (l : List ((ℚ × ℚ) × ℕ)) : evalRatSimpleOnRV e l =
      RandomVar.mk unitIcoMeasure (evalRatSimpleOn e l) (measurable_evalRatSimpleOn e l) := by rfl

@[simp, grind =] theorem evalRatSimpleOn_ratSimpleConst {M : Type*} (e : ℕ → M) (n : ℕ)
    (x : UnitIco) : evalRatSimpleOn e (ratSimpleConst n) x = e n := by
  rw [evalRatSimpleOn_def, evalRatSimple_const]

@[simp, grind =] theorem evalRatSimpleOnRV_ratSimpleConst {M : Type*} [MeasurableSpace M]
    (e : ℕ → M) (n : ℕ) :
    evalRatSimpleOnRV e (ratSimpleConst n) = RandomVar.const unitIcoMeasure (e n) := by
  rw [evalRatSimpleOnRV_def, RandomVar.const_def, RandomVar.mk_eq_mk_iff]
  exact Filter.EventuallyEq.of_eq (funext (evalRatSimpleOn_ratSimpleConst e n))

/-- Parameterized rational simple random variables `n ↦ evalRatSimpleOnRV e (ofNat n)` are dense
in `RandomVar M unitIcoMeasure` whenever `e : ℕ → M` is surjective. -/
theorem denseRange_evalRatSimpleOnRV {M : Type*} [MeasurableSpace M] [DiscreteMeasurableSpace M]
    {e : ℕ → M} (he : Function.Surjective e) :
    DenseRange (fun n : ℕ ↦
      evalRatSimpleOnRV e (Denumerable.ofNat (List ((ℚ × ℚ) × ℕ)) n)) := by
  classical
  rw [Metric.denseRange_iff]; intro y ε hε
  induction y using RandomVar.ind with | _ f hf =>
  let g : UnitIco → ℕ := fun x ↦ Nat.find (he (f x))
  have hfg : ∀ x : UnitIco, e (g x) = f x := fun x ↦ Nat.find_spec (he (f x))
  have hg_meas : Measurable g := by
    intro S _
    have hpre_sing : ∀ n : ℕ, MeasurableSet (g ⁻¹' {n}) := fun n ↦ by
      have hEq : g ⁻¹' {n} = f ⁻¹' {e n} ∩ ⋂ k < n, (f ⁻¹' {e k})ᶜ := by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff]
        refine ⟨fun hn ↦ ⟨hn ▸ (hfg x).symm, fun k hkn hek ↦
          Nat.find_min (he (f x)) (lt_of_lt_of_eq hkn hn.symm) hek.symm⟩,
          fun ⟨hen, hmin⟩ ↦ le_antisymm (Nat.find_min' (he (f x)) hen.symm)
            (le_of_not_gt fun hlt ↦ hmin _ hlt (hfg x).symm)⟩
      rw [hEq]
      exact (hf MeasurableSet.of_discrete).inter (MeasurableSet.iInter fun k ↦
        MeasurableSet.iInter fun _ ↦ (hf MeasurableSet.of_discrete).compl)
    rw [show g ⁻¹' S = ⋃ n ∈ S, g ⁻¹' {n} by ext x; simp]
    exact MeasurableSet.biUnion (to_countable S) fun n _ ↦ hpre_sing n
  obtain ⟨l, hl⟩ := exists_evalRatSimpleRV_dist_lt (RandomVar.mk unitIcoMeasure g hg_meas) hε
  refine ⟨@Encodable.encode (List ((ℚ × ℚ) × ℕ)) Denumerable.toEncodable l, ?_⟩
  rw [@Denumerable.ofNat_encode (List ((ℚ × ℚ) × ℕ)) _ l, evalRatSimpleOnRV_def,
    RandomVar.dist_mk_mk]
  have hsub : {t : UnitIco | f t ≠ evalRatSimpleOn e l t} ⊆
      {t : UnitIco | g t ≠ evalRatSimple l t} := fun t ht hgt ↦
    ht (by rw [← hfg t, evalRatSimpleOn_def, hgt])
  have hle : dist (RandomVar.mk unitIcoMeasure f hf) (evalRatSimpleOnRV e l) ≤
      dist (RandomVar.mk unitIcoMeasure g hg_meas) (evalRatSimpleRV l) := by
    rw [evalRatSimpleOnRV_def, evalRatSimpleRV_def, RandomVar.dist_mk_mk, RandomVar.dist_mk_mk]
    exact measureReal_mono hsub
  exact lt_of_le_of_lt (by simpa [evalRatSimpleOnRV_def] using hle) hl

end ParameterizedRatSimpleRV

/-! ### 5. Tuple Level-Set Partitions -/

section TupleLevelSets

/-- Exact list of `(eventCode, valueTuple)` pairs partitioning `UnitIco` for a tuple of rational
simple functions `ls`. -/
def tupleLevelSets {M : Type*} [Inhabited M] [DecidableEq M] :
    List (List ((ℚ × ℚ) × M)) → List (List (ℚ × ℚ) × List M)
  | [] => [(ratEventTop, [])]
  | l :: rest =>
    (default :: l.map Prod.snd).flatMap fun a ↦
      (tupleLevelSets rest).map fun p ↦ (ratEventInter (ratSimpleLevelSet l a) p.1, a :: p.2)

@[simp, grind =] theorem tupleLevelSets_nil {M : Type*} [Inhabited M] [DecidableEq M] :
    tupleLevelSets ([] : List (List ((ℚ × ℚ) × M))) = [(ratEventTop, [])] := by rfl

@[simp, grind =] theorem tupleLevelSets_cons {M : Type*} [Inhabited M] [DecidableEq M]
    (l : List ((ℚ × ℚ) × M)) (rest : List (List ((ℚ × ℚ) × M))) :
    tupleLevelSets (l :: rest) =
      (default :: l.map Prod.snd).flatMap fun a ↦
        (tupleLevelSets rest).map fun p ↦
          (ratEventInter (ratSimpleLevelSet l a) p.1, a :: p.2) := by
  rfl

/-- Every value tuple occurring in `tupleLevelSets ls` has the same length as `ls`. -/
theorem mem_tupleLevelSets_length {M : Type*} [Inhabited M] [DecidableEq M]
    {ls : List (List ((ℚ × ℚ) × M))} {ev : List (ℚ × ℚ)} {vs : List M}
    (h : (ev, vs) ∈ tupleLevelSets ls) : vs.length = ls.length := by
  induction ls generalizing ev vs with
  | nil => simp only [tupleLevelSets_nil, List.mem_singleton, Prod.mk.injEq] at h; simp [h.2]
  | cons l rest ih =>
    simp only [tupleLevelSets_cons, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨a, _, ⟨ev', vs'⟩, hp, rfl, rfl⟩; simp [ih hp]

private lemma evalRatSimple_mem_values {M : Type*} [Inhabited M]
    (l : List ((ℚ × ℚ) × M)) (x : UnitIco) : evalRatSimple l x ∈ default :: l.map Prod.snd := by
  induction l with
  | nil => simp
  | cons hd _ ih =>
    rcases hd with ⟨p, v⟩; rw [evalRatSimple_cons]; split_ifs
    · simp
    · rcases List.mem_cons.mp ih with h | h
      exacts [by simp [h], List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)]

/-- A point `x : UnitIco` falls in some `(ev, vs)` cell of `tupleLevelSets ls` if and only if
`vs` is the value tuple `(evalRatSimple l x)_{l ∈ ls}`. -/
theorem exists_mem_tupleLevelSets_iff {M : Type*} [Inhabited M] [DecidableEq M]
    (ls : List (List ((ℚ × ℚ) × M))) (x : UnitIco) (vs : List M) :
    (∃ ev, (ev, vs) ∈ tupleLevelSets ls ∧ x ∈ evalRatIntervalUnion ev) ↔
      vs = ls.map (fun l ↦ evalRatSimple l x) := by
  induction ls generalizing vs with
  | nil =>
    simp only [tupleLevelSets_nil, List.mem_singleton, Prod.mk.injEq, List.map_nil]
    exact ⟨fun ⟨_, ⟨_, h⟩, _⟩ ↦ h, fun h ↦ ⟨ratEventTop, ⟨rfl, h⟩, by simp [ratEventTop]⟩⟩
  | cons l rest ih =>
    simp only [tupleLevelSets_cons, List.mem_flatMap, List.mem_map, Prod.mk.injEq, List.map_cons]
    refine ⟨fun ⟨ev, ⟨a, _, ⟨ev', vs'⟩, hp, hpair⟩, hx⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hpair with ⟨rfl, rfl⟩
      rw [evalRatIntervalUnion_inter, mem_inter_iff, evalRatIntervalUnion_ratSimpleLevelSet] at hx
      exact congrArg₂ List.cons hx.1.symm ((ih vs').mp ⟨ev', hp, hx.2⟩)
    · subst h; obtain ⟨ev', hp, hx'⟩ := (ih (rest.map fun r ↦ evalRatSimple r x)).mpr rfl
      refine ⟨ratEventInter (ratSimpleLevelSet l (evalRatSimple l x)) ev',
        ⟨evalRatSimple l x, evalRatSimple_mem_values l x, (ev', _), hp, rfl, rfl⟩, ?_⟩
      rw [evalRatIntervalUnion_inter, mem_inter_iff, evalRatIntervalUnion_ratSimpleLevelSet]
      exact ⟨rfl, hx'⟩

/-- Filtering `tupleLevelSets ls` by a Boolean predicate `P : List M → Bool` and flattening the
interval components recovers `{x : UnitIco | P (ls.map (evalRatSimple · x)) = true}`. -/
theorem evalRatIntervalUnion_filter_tupleLevelSets {M : Type*} [Inhabited M] [DecidableEq M]
    (P : List M → Bool) (ls : List (List ((ℚ × ℚ) × M))) :
    evalRatIntervalUnion (((tupleLevelSets ls).filter fun p ↦ P p.2).flatMap Prod.fst) =
      {x : UnitIco | P (ls.map fun l ↦ evalRatSimple l x) = true} := by
  ext x; simp only [mem_evalRatIntervalUnion_iff, List.mem_flatMap, List.mem_filter, mem_ofPred_eq]
  refine ⟨fun ⟨q, ⟨⟨ev, vs⟩, ⟨hmem, hpred⟩, hq⟩, hxq⟩ ↦ ?_, fun hpred ↦ ?_⟩
  · have hvs := (exists_mem_tupleLevelSets_iff ls x vs).mp
      ⟨ev, hmem, mem_evalRatIntervalUnion_iff.mpr ⟨q, hq, hxq⟩⟩
    rwa [← hvs]
  · obtain ⟨ev, hmem, hx⟩ := (exists_mem_tupleLevelSets_iff ls x _).mpr rfl
    obtain ⟨q, hq, hxq⟩ := mem_evalRatIntervalUnion_iff.mp hx
    exact ⟨q, ⟨(ev, _), ⟨hmem, hpred⟩, hq⟩, hxq⟩

/-- `tupleLevelSets` is computable. -/
theorem computable_tupleLevelSets {M : Type*} [Inhabited M] [DecidableEq M] [Primcodable M] :
    Computable (tupleLevelSets (M := M)) := by
  let U := List (List ((ℚ × ℚ) × M)) × (List ((ℚ × ℚ) × M) × List (List (ℚ × ℚ) × List M))
  have hvals : Computable fun u : U ↦ (default : M) :: u.2.1.map Prod.snd :=
    Computable.list_cons.comp (Computable.const (default : M))
      (Computable.list_map (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd).to₂)
  have hstep : Computable fun u : U ↦
      ((default : M) :: u.2.1.map Prod.snd).flatMap fun a ↦
        u.2.2.map fun p ↦ (ratEventInter (ratSimpleLevelSet u.2.1 a) p.1, a :: p.2) :=
    computable_list_flatMap hvals <| Computable.to₂ <|
      Computable.list_map (Computable.snd.comp (Computable.snd.comp Computable.fst)) <|
        Computable.to₂ <|
          (computable_ratEventInter.comp (computable_ratSimpleLevelSet.comp
              (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
              (Computable.snd.comp Computable.fst)) (Computable.fst.comp Computable.snd)).pair
          (Computable.list_cons.comp (Computable.snd.comp Computable.fst)
            (Computable.snd.comp Computable.snd))
  refine (computable_list_foldr Computable.id (Computable.const [(ratEventTop, ([] : List M))])
    hstep.to₂).of_eq fun ls ↦ ?_
  change ls.foldr (fun l acc ↦ (default :: l.map Prod.snd).flatMap fun a ↦
      acc.map fun p ↦ (ratEventInter (ratSimpleLevelSet l a) p.1, a :: p.2))
    [(ratEventTop, [])] = tupleLevelSets ls
  induction ls with
  | nil => rfl
  | cons l rest ih => simp only [List.foldr_cons, tupleLevelSets_cons, ih]

end TupleLevelSets

/-! ### 6. Separation and Non-Vacuity Witnesses -/

section SeparationWitnesses

/-- Separation witness: `ratEventBot` and `ratEventTop` evaluate to distinct events. -/
theorem evalRatEvent_bot_ne_top : evalRatEvent ratEventBot ≠ evalRatEvent ratEventTop := by
  rw [evalRatEvent_bot, evalRatEvent_top]; exact bot_ne_top

/-- Quantitative separation witness: the two-piece simple function on `[0, 1/2)` and `[1/2, 1)`
lies at exact distance `1 / 2` from the constant zero function in `RandomVar ℕ unitIcoMeasure`. -/
theorem dist_evalRatSimpleOnRV_twoPiece_const :
    dist (evalRatSimpleOnRV id (ratSimpleTwoPiece 0 1))
      (evalRatSimpleOnRV id (ratSimpleConst 0)) = (1 / 2 : ℝ) := by
  rw [evalRatSimpleOnRV_ratSimpleConst, evalRatSimpleOnRV_def, RandomVar.const_def,
    RandomVar.dist_mk_mk]
  have hset : {t : UnitIco | evalRatSimpleOn id (ratSimpleTwoPiece 0 1) t ≠ id (0 : ℕ)} =
      Subtype.val ⁻¹' Set.Ico (1 / 2 : ℝ) 1 := by
    ext x
    simp only [mem_ofPred_eq, evalRatSimpleOn_def, evalRatSimple_twoPiece, id_eq, mem_preimage,
      mem_Ico]
    by_cases hx : x.1 < (1 / 2 : ℝ)
    · simp only [hx, ↓reduceIte, ne_eq, not_true_eq_false, not_le.mpr hx, false_and]
    · simp only [hx, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_lt.mp hx, x.2.2,
        and_self]
  rw [hset, unitIcoMeasure_real_preimage_Ico (by norm_num) (by norm_num) le_rfl]; norm_num

end SeparationWitnesses

end PaperLib.FirstOrder.Language.Randomization
