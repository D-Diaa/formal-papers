module

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.MeasureTheory.Function.Floor
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Branching Random Walks on the Ulam–Harris Tree: Configurations, Counting, and Intensity

Develops foundational objects for real-valued branching random walks on `List ℕ`:
`WithBot` measurability/addition (`PaperLib.WithBot.instMeasurableSpace`,
`PaperLib.WithBot.instMeasurableAdd₂`), configuration shifts and cumulative positions
(`PaperLib.ProbabilityTheory.brwShift`, `PaperLib.ProbabilityTheory.brwPos`,
`PaperLib.ProbabilityTheory.brwPosSeq`), offspring/generation counting measures and maximal
displacement (`PaperLib.ProbabilityTheory.brwOffspringMeasure`,
`PaperLib.ProbabilityTheory.brwCountMeasure`, `PaperLib.ProbabilityTheory.brwCountMeasure_add`,
`PaperLib.ProbabilityTheory.brwMax`), product BRW measure and Galton–Watson population-size bridge
(`PaperLib.ProbabilityTheory.brwMeasure`, `PaperLib.ProbabilityTheory.brwOffspringCountLaw`,
`PaperLib.ProbabilityTheory.brwMeasure_map_brwCountMeasure_univ`), and intensity/log-Laplace
transforms (`PaperLib.ProbabilityTheory.brwIntensity`, `PaperLib.ProbabilityTheory.brwLaplace`,
`PaperLib.ProbabilityTheory.brwLogLaplace`).

## Main declarations

- `PaperLib.WithBot.instMeasurableSpace`, `PaperLib.WithBot.instMeasurableSingletonClass`,
  `PaperLib.WithBot.instMeasurableAdd₂`.
- `PaperLib.ProbabilityTheory.brwShift`, `PaperLib.ProbabilityTheory.brwPos`,
  `PaperLib.ProbabilityTheory.brwPosSeq`, `PaperLib.ProbabilityTheory.brwOffspringMeasure`,
  `PaperLib.ProbabilityTheory.brwCountMeasure`, `PaperLib.ProbabilityTheory.brwMax`,
  `PaperLib.ProbabilityTheory.brwCountMeasure_add`.
- `PaperLib.ProbabilityTheory.brwMeasure`, `PaperLib.ProbabilityTheory.brwOffspringCountLaw`,
  `PaperLib.ProbabilityTheory.measurePreserving_brwShift`,
  `PaperLib.ProbabilityTheory.iIndepFun_eval_brwMeasure`,
  `PaperLib.ProbabilityTheory.brwMeasure_map_root_shift`,
  `PaperLib.ProbabilityTheory.brwMeasure_map_brwCountMeasure_univ`.
- `PaperLib.ProbabilityTheory.brwIntensity`, `PaperLib.ProbabilityTheory.brwLaplace`,
  `PaperLib.ProbabilityTheory.brwLogLaplace`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

/-! ### 0. Canonical measurable and additive structure on `WithBot` -/

namespace PaperLib.WithBot

/-- Canonical equivalence `WithBot α ≃ Option α`. -/
def toOptionEquiv (α : Type*) : WithBot α ≃ Option α where
  toFun := WithBot.recBotCoe (none : Option α) Option.some
  invFun := fun x ↦ x.elim (⊥ : WithBot α) ((↑) : α → WithBot α)
  left_inv x := by cases x using WithBot.recBotCoe <;> rfl
  right_inv x := by cases x <;> rfl

/-- Canonical measurable structure on `WithBot α` transported from `Option α`. -/
scoped instance instMeasurableSpace {α : Type*} [MeasurableSpace α] :
    MeasurableSpace (WithBot α) :=
  MeasurableSpace.comap (toOptionEquiv α) inferInstance

/-- Canonical measurable equivalence `WithBot α ≃ᵐ Option α`. -/
def measurableEquivOption (α : Type*) [MeasurableSpace α] : WithBot α ≃ᵐ Option α where
  toEquiv := toOptionEquiv α
  measurable_toFun := comap_measurable _
  measurable_invFun := fun _ ⟨t, ht, h⟩ ↦ h ▸ by
    convert ht using 1; ext x; cases x <;> simp [toOptionEquiv]

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Coercion `α → WithBot α` is a measurable embedding. -/
theorem measurableEmbedding_coe : MeasurableEmbedding ((↑) : α → WithBot α) :=
  (measurableEquivOption α).symm.measurableEmbedding.comp Option.measurableEmbedding_some

/-- Coercion `α → WithBot α` is measurable. -/
@[scoped fun_prop] theorem measurable_coe : Measurable ((↑) : α → WithBot α) :=
  measurableEmbedding_coe.measurable

/-- The bottom singleton `{⊥}` is measurable in `WithBot α`. -/
theorem measurableSet_bot : MeasurableSet ({⊥} : Set (WithBot α)) := by
  have hpre : ({⊥} : Set (WithBot α)) = (measurableEquivOption α) ⁻¹' {none} := by
    ext x; cases x using WithBot.recBotCoe <;> simp [measurableEquivOption, toOptionEquiv]
  rw [hpre]; exact (measurableEquivOption α).measurable Option.measurableSet_none

/-- Eliminating `WithBot α` via `WithBot.recBotCoe` is measurable whenever the finite branch is. -/
@[scoped fun_prop] theorem measurable_recBotCoe {y : β} {f : α → β} (hf : Measurable f) :
    Measurable (WithBot.recBotCoe (C := fun _ ↦ β) y f) := by
  have hcomp : WithBot.recBotCoe (C := fun _ ↦ β) y f =
      (fun x : Option α ↦ x.elim y f) ∘ measurableEquivOption α := by
    ext x; cases x using WithBot.recBotCoe <;> rfl
  rw [hcomp]; exact (Option.measurable_elim y hf).comp (measurableEquivOption α).measurable

/-- Measurability of a function out of `WithBot α` reduces to its restriction on `α`. -/
@[scoped simp] theorem measurable_iff {f : WithBot α → β} :
    Measurable f ↔ Measurable (fun x : α ↦ f (x : WithBot α)) :=
  ⟨fun hf ↦ hf.comp measurable_coe, fun hf ↦ by
    have heq : f = WithBot.recBotCoe (C := fun _ ↦ β) (f ⊥) (fun x : α ↦ f (x : WithBot α)) := by
      ext x; cases x using WithBot.recBotCoe <;> rfl
    rw [heq]; exact measurable_recBotCoe hf⟩

/-- Singletons in `WithBot α` are measurable whenever singletons in `α` are. -/
scoped instance instMeasurableSingletonClass [MeasurableSingletonClass α] :
    MeasurableSingletonClass (WithBot α) where
  measurableSet_singleton x := by
    cases x using WithBot.recBotCoe with
    | bot => exact measurableSet_bot
    | coe a =>
      convert measurableEmbedding_coe.measurableSet_image.mpr (measurableSet_singleton a) using 1
      ext y; simp

private lemma measurable_of_measurable_coe_prod {γ : Type*} [MeasurableSpace γ]
    {f : WithBot α × β → γ} (h₁ : Measurable fun p : α × β ↦ f (p.1, p.2))
    (h₂ : Measurable fun x ↦ f (⊥, x)) : Measurable f := by
  intro s hs
  have hpre : f ⁻¹' s = ({⊥} ×ˢ ((fun x ↦ f (⊥, x)) ⁻¹' s)) ∪
      Prod.map ((↑) : α → WithBot α) id '' ((fun p : α × β ↦ f (p.1, p.2)) ⁻¹' s) := by
    ext ⟨x, y⟩; cases x using WithBot.recBotCoe <;> simp
  rw [hpre]; exact (measurableSet_bot.prod (h₂ hs)).union
    ((measurableEmbedding_coe.prodMap MeasurableEmbedding.id).measurableSet_image.mpr (h₁ hs))

/-- Addition on `WithBot α` is jointly measurable whenever addition on `α` is. -/
scoped instance instMeasurableAdd₂ [Add α] [MeasurableAdd₂ α] : MeasurableAdd₂ (WithBot α) := by
  refine ⟨measurable_of_measurable_coe_prod (measurable_swap_iff.1 <|
    measurable_of_measurable_coe_prod ?_ (by simp [measurable_const])) (by simp [measurable_const])⟩
  simpa [Function.comp_def, ← WithBot.coe_add] using
    (measurable_coe.comp measurable_add).comp measurable_swap

end PaperLib.WithBot

open scoped PaperLib.WithBot

namespace PaperLib.ProbabilityTheory

/-! ### 1. Configuration shifts, cumulative positions, and ancestral path vectors -/

section ShiftsAndPositions

/-- Subtree shift $(\theta_v \omega)(u) = \omega(v \mathbin{++} u)$ on BRW configurations. -/
def brwShift (v : List ℕ) (ω : List ℕ → ℕ → WithBot ℝ) : List ℕ → ℕ → WithBot ℝ :=
  fun u ↦ ω (v ++ u)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwShift`. -/
theorem brwShift_def (v : List ℕ) (ω : List ℕ → ℕ → WithBot ℝ) :
    brwShift v ω = fun u ↦ ω (v ++ u) := by rfl

@[simp, grind =] theorem brwShift_apply (v : List ℕ) (ω : List ℕ → ℕ → WithBot ℝ) (u : List ℕ) :
    brwShift v ω u = ω (v ++ u) := by rfl

@[simp, grind =] theorem brwShift_nil (ω : List ℕ → ℕ → WithBot ℝ) : brwShift [] ω = ω := by rfl

@[simp, grind =] theorem brwShift_append (v w : List ℕ) (ω : List ℕ → ℕ → WithBot ℝ) :
    brwShift (v ++ w) ω = brwShift w (brwShift v ω) := by ext u i; simp [List.append_assoc]

@[fun_prop] theorem measurable_brwShift (v : List ℕ) : Measurable (brwShift v) :=
  measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (v ++ u)

/-- Cumulative particle position $V(u) \in \mathrm{WithBot}\;\mathbb{R}$ with $V([]) = 0$ and
$-\infty + x = -\infty$. -/
def brwPos (ω : List ℕ → ℕ → WithBot ℝ) : List ℕ → WithBot ℝ
  | [] => 0
  | i :: u => ω [] i + brwPos (brwShift [i] ω) u

@[simp, grind =] theorem brwPos_nil (ω : List ℕ → ℕ → WithBot ℝ) : brwPos ω [] = 0 := by rfl

@[simp, grind =] theorem brwPos_cons (ω : List ℕ → ℕ → WithBot ℝ) (i : ℕ) (u : List ℕ) :
    brwPos ω (i :: u) = ω [] i + brwPos (brwShift [i] ω) u := by rfl

@[grind =] theorem brwPos_singleton (ω : List ℕ → ℕ → WithBot ℝ) (i : ℕ) :
    brwPos ω [i] = ω [] i := by simp

@[simp, grind =] theorem brwPos_append (ω : List ℕ → ℕ → WithBot ℝ) (v u : List ℕ) :
    brwPos ω (v ++ u) = brwPos ω v + brwPos (brwShift v ω) u := by
  induction v generalizing ω with
  | nil => simp
  | cons i w ih =>
    simp only [List.cons_append, brwPos_cons, add_assoc]
    rw [ih (brwShift [i] ω), ← brwShift_append, List.singleton_append]

@[grind =] theorem brwPos_concat (ω : List ℕ → ℕ → WithBot ℝ) (u : List ℕ) (i : ℕ) :
    brwPos ω (u ++ [i]) = brwPos ω u + ω u i := by
  rw [brwPos_append, brwPos_singleton, brwShift_apply, List.append_nil]

@[fun_prop] theorem measurable_brwPos (u : List ℕ) : Measurable (fun ω ↦ brwPos ω u) := by
  induction u with
  | nil => simp [measurable_const]
  | cons i v ih =>
    have heq : (fun ω ↦ brwPos ω (i :: v)) =
        (fun ω ↦ ω [] i) + (fun ω ↦ brwPos (brwShift [i] ω) v) := by rfl
    rw [heq]; exact ((measurable_pi_apply i).comp (measurable_pi_apply [])).add
      (ih.comp (measurable_brwShift [i]))

/-- Ancestral position vector $(V(u_1), \dots, V(u_n)) \in \mathrm{Option}\;(\mathrm{Fin}\;n \to
\mathbb{R})$, returning `none` iff the particle is dead ($V(u) = \perp$). -/
def brwPosSeq (ω : List ℕ → ℕ → WithBot ℝ) : ∀ {n : ℕ}, (Fin n → ℕ) → Option (Fin n → ℝ)
  | 0, _ => some Fin.elim0
  | _ + 1, u => WithBot.recBotCoe (C := fun _ ↦ Option (Fin _ → ℝ)) none
      (fun x₀ ↦ (brwPosSeq (brwShift [u 0] ω) (Fin.tail u)).map
        (fun y ↦ Fin.cons x₀ (fun j ↦ x₀ + y j))) (ω [] (u 0))

@[simp, grind =] theorem brwPosSeq_zero (ω : List ℕ → ℕ → WithBot ℝ) (u : Fin 0 → ℕ) :
    brwPosSeq ω u = some Fin.elim0 := by rfl

theorem brwPosSeq_succ (ω : List ℕ → ℕ → WithBot ℝ) {n : ℕ} (u : Fin (n + 1) → ℕ) :
    brwPosSeq ω u = WithBot.recBotCoe (C := fun _ ↦ Option (Fin (n + 1) → ℝ)) none
      (fun x₀ ↦ (brwPosSeq (brwShift [u 0] ω) (Fin.tail u)).map
        (fun y ↦ Fin.cons x₀ (fun j ↦ x₀ + y j))) (ω [] (u 0)) := by rfl

/-- Characterization of `brwPosSeq ω u = some x` via prefix positions along `List.ofFn u`. -/
theorem brwPosSeq_eq_some_iff {ω : List ℕ → ℕ → WithBot ℝ} {n : ℕ} {u : Fin n → ℕ}
    {x : Fin n → ℝ} : brwPosSeq ω u = some x ↔
      ∀ k : Fin n, brwPos ω ((List.ofFn u).take (k.val + 1)) = (x k : WithBot ℝ) := by
  induction n generalizing ω with
  | zero =>
    simp only [brwPosSeq_zero, Option.some.injEq]
    exact ⟨fun _ k ↦ k.elim0, fun _ ↦ funext fun i ↦ i.elim0⟩
  | succ n ih =>
    rw [brwPosSeq_succ]; constructor
    · intro h k; cases h0 : ω [] (u 0) using WithBot.recBotCoe with
      | bot => rw [h0, WithBot.recBotCoe_bot] at h; cases h
      | coe x₀ =>
        rw [h0, WithBot.recBotCoe_coe, Option.map_eq_some_iff] at h
        rcases h with ⟨y, hy, rfl⟩
        induction k using Fin.cases with
        | zero => simp [List.ofFn_succ, h0]
        | succ j =>
          rw [List.ofFn_succ, Fin.val_succ, List.take_succ_cons, brwPos_cons, h0,
            show (fun i : Fin n ↦ u i.succ) = Fin.tail u from rfl, (ih.mp hy) j,
            ← WithBot.coe_add]; rfl
    · intro h; have h0 : ω [] (u 0) = (x 0 : WithBot ℝ) := by simpa [List.ofFn_succ] using h 0
      have htail : ∀ j : Fin n,
          brwPos (brwShift [u 0] ω) ((List.ofFn (Fin.tail u)).take (j.val + 1)) =
            ((x j.succ - x 0 : ℝ) : WithBot ℝ) := fun j ↦ by
        have hkj := h j.succ
        rw [List.ofFn_succ, Fin.val_succ, List.take_succ_cons, brwPos_cons, h0,
          show (fun i : Fin n ↦ u i.succ) = Fin.tail u from rfl] at hkj
        cases hpos : brwPos (brwShift [u 0] ω)
            ((List.ofFn (Fin.tail u)).take (j.val + 1)) using WithBot.recBotCoe with
        | bot => simp [hpos] at hkj
        | coe r =>
          rw [hpos, ← WithBot.coe_add, WithBot.coe_inj] at hkj; rw [WithBot.coe_inj]; linarith
      rw [h0, WithBot.recBotCoe_coe, Option.map_eq_some_iff]
      refine ⟨fun j ↦ x j.succ - x 0, ih.mpr htail, ?_⟩
      ext k; induction k using Fin.cases <;> simp

/-- `brwPosSeq ω u = none` if and only if `brwPos ω (List.ofFn u) = ⊥`. -/
theorem brwPosSeq_eq_none_iff {ω : List ℕ → ℕ → WithBot ℝ} {n : ℕ} {u : Fin n → ℕ} :
    brwPosSeq ω u = none ↔ brwPos ω (List.ofFn u) = ⊥ := by
  induction n generalizing ω with
  | zero => simp [List.ofFn_zero]
  | succ n ih =>
    rw [brwPosSeq_succ, List.ofFn_succ, brwPos_cons, WithBot.add_eq_bot,
      show (fun i : Fin n ↦ u i.succ) = Fin.tail u from rfl]
    cases ω [] (u 0) using WithBot.recBotCoe with
    | bot => simp | coe _ => simpa using ih (ω := brwShift [u 0] ω) (u := Fin.tail u)

/-- On an alive word `u : Fin (n + 1) → ℕ`, the last coordinate of `brwPosSeq ω u` equals
`brwPos ω (List.ofFn u)`. -/
theorem brwPosSeq_last_eq_brwPos {ω : List ℕ → ℕ → WithBot ℝ} {n : ℕ} {u : Fin (n + 1) → ℕ}
    {x : Fin (n + 1) → ℝ} (h : brwPosSeq ω u = some x) :
    brwPos ω (List.ofFn u) = (x (Fin.last n) : WithBot ℝ) := by
  simpa [List.take_of_length_le] using (brwPosSeq_eq_some_iff.mp h) (Fin.last n)

@[fun_prop] theorem measurable_brwPosSeq {n : ℕ} (u : Fin n → ℕ) :
    Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦ brwPosSeq ω u) := by
  induction n with
  | zero => simp [brwPosSeq_zero, measurable_const]
  | succ n ih =>
    have hZ : Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦ ω [] (u 0)) :=
      (measurable_pi_apply (u 0)).comp (measurable_pi_apply [])
    have hY : Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦
        brwPosSeq (brwShift [u 0] ω) (Fin.tail u)) :=
      (ih (Fin.tail u)).comp (measurable_brwShift [u 0])
    let g₁ : (List ℕ → ℕ → WithBot ℝ) → ℝ := fun ω ↦ WithBot.unbotD 0 (ω [] (u 0))
    let g₂ : (List ℕ → ℕ → WithBot ℝ) → Fin n → ℝ := fun ω ↦
      (brwPosSeq (brwShift [u 0] ω) (Fin.tail u)).elim (fun _ : Fin n ↦ (0 : ℝ)) id
    have hcons : Measurable (fun q : ℝ × (Fin n → ℝ) ↦
        (Fin.cons (α := fun _ ↦ ℝ) q.1 (fun j ↦ q.1 + q.2 j))) :=
      measurable_pi_iff.mpr fun k ↦ by
        induction k using Fin.cases with
        | zero => simpa using measurable_fst
        | succ j =>
          have hadd : (fun q : ℝ × (Fin n → ℝ) ↦
              Fin.cons (α := fun _ ↦ ℝ) q.1 (fun j ↦ q.1 + q.2 j) j.succ) =
              Prod.fst + (fun q : ℝ × (Fin n → ℝ) ↦ q.2 j) := by rfl
          rw [hadd]; exact measurable_fst.add ((measurable_pi_apply j).comp measurable_snd)
    have hcomb : Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦
        if ω [] (u 0) = ⊥ then none
        else if brwPosSeq (brwShift [u 0] ω) (Fin.tail u) = none then none
        else some (Fin.cons (α := fun _ ↦ ℝ) (g₁ ω) (fun j ↦ g₁ ω + g₂ ω j))) :=
      Measurable.ite (hZ WithBot.measurableSet_bot) measurable_const
        (Measurable.ite (hY Option.measurableSet_none) measurable_const
          (Option.measurable_some.comp (hcons.comp
            (((WithBot.measurable_recBotCoe measurable_id).comp hZ).prodMk
              ((Option.measurable_elim (fun _ : Fin n ↦ (0 : ℝ)) measurable_id).comp hY)))))
    convert hcomb using 1; ext ω; rw [brwPosSeq_succ]
    cases h0 : ω [] (u 0) using WithBot.recBotCoe with
    | bot => simp
    | coe _ => cases h1 : brwPosSeq (brwShift [u 0] ω) (Fin.tail u) <;> simp [h0, h1, g₁, g₂]

end ShiftsAndPositions

/-! ### 2. Offspring counting measures, generation measures, and maximal displacement -/

section CountingAndMax

private lemma sfinite_sum_recBotCoe_dirac {ι : Type*} [Countable ι] (x : ι → WithBot ℝ) :
    SFinite (Measure.sum fun i : ι ↦
      WithBot.recBotCoe (C := fun _ ↦ Measure ℝ) 0 Measure.dirac (x i)) := by
  have : ∀ i : ι, SFinite (WithBot.recBotCoe (C := fun _ ↦ Measure ℝ) 0 Measure.dirac (x i)) :=
    fun i ↦ by cases x i using WithBot.recBotCoe <;>
      simp only [WithBot.recBotCoe_bot, WithBot.recBotCoe_coe] <;> infer_instance
  infer_instance

private lemma sum_recBotCoe_univ_lt_top_iff {ι : Type*} (x : ι → WithBot ℝ) :
    (∑' i : ι, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 (1 : ℝ → ℝ≥0∞) (x i)) < ⊤ ↔
      {i : ι | x i ≠ ⊥}.Finite := by
  rw [lt_top_iff_ne_top]; constructor
  · intro h
    refine (ENNReal.finite_const_le_of_tsum_ne_top h one_ne_zero).subset fun i hi ↦ ?_
    cases hbot : x i using WithBot.recBotCoe with
    | bot => exact (hi hbot).elim
    | coe _ => simp [hbot]
  · intro h
    rw [tsum_eq_sum (s := h.toFinset) fun i hi ↦ by
      have hbot : x i = ⊥ := by_contra fun hne ↦ hi (h.mem_toFinset.mpr hne); simp [hbot]]
    exact (ENNReal.sum_lt_top.mpr fun _ _ ↦ by cases x _ using WithBot.recBotCoe <;> simp).ne

private lemma card_toFinset_sum_recBotCoe {ι : Type*} (x : ι → WithBot ℝ)
    (hx : (∑' i : ι, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 (1 : ℝ → ℝ≥0∞) (x i)) < ⊤) :
    (∑' i : ι, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 (1 : ℝ → ℝ≥0∞) (x i)) =
      (((sum_recBotCoe_univ_lt_top_iff x).mp hx).toFinset.card : ℝ≥0∞) := by
  have hS := (sum_recBotCoe_univ_lt_top_iff x).mp hx
  conv_lhs => rw [tsum_eq_sum (s := hS.toFinset) fun i hi ↦ by
    have hbot : x i = ⊥ := by_contra fun hne ↦ hi (hS.mem_toFinset.mpr hne); simp [hbot]]
  rw [Finset.sum_congr rfl fun i hi ↦ by
    cases hi' : x i using WithBot.recBotCoe with
    | bot => exact ((hS.mem_toFinset.mp hi) hi').elim
    | coe _ => rfl]
  simp

private lemma floor_toReal_sum_recBotCoe_eq {ι : Type*} (x : ι → WithBot ℝ)
    (hx : (∑' i : ι, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 (1 : ℝ → ℝ≥0∞) (x i)) < ⊤) :
    ((⌊(∑' i : ι, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 (1 : ℝ → ℝ≥0∞) (x i)).toReal⌋₊ :
        ℕ) : ℝ≥0∞) =
      ∑' i : ι, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 (1 : ℝ → ℝ≥0∞) (x i) := by
  rw [card_toFinset_sum_recBotCoe x hx, ENNReal.toReal_natCast, Nat.floor_natCast]

private lemma measure_sum_fin_one (f : List ℕ → Measure ℝ) :
    (Measure.sum fun u : Fin 1 → ℕ ↦ f (List.ofFn u)) = Measure.sum fun i : ℕ ↦ f [i] := by
  let e : (Fin 1 → ℕ) ≃ ℕ :=
    ⟨fun u ↦ u 0, fun i _ ↦ i, fun _ ↦ funext fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
  ext A hA; rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA, ← e.tsum_eq]
  refine tsum_congr fun u ↦ ?_
  have hlist : List.ofFn u = [u 0] := List.ext_getElem (by simp) fun i hi _ ↦ by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; rfl
  rw [hlist]; rfl

/-- Offspring point measure $\sum_{k \ge 0} \mathbf{1}_{\{z_k \ne \perp\}} \delta_{z_k}$
on $\mathbb{R}$. -/
def brwOffspringMeasure (z : ℕ → WithBot ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ WithBot.recBotCoe (C := fun _ ↦ Measure ℝ) 0 Measure.dirac (z k)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwOffspringMeasure`. -/
theorem brwOffspringMeasure_def (z : ℕ → WithBot ℝ) : brwOffspringMeasure z =
    Measure.sum fun k : ℕ ↦ WithBot.recBotCoe (C := fun _ ↦ Measure ℝ) 0 Measure.dirac (z k) :=
  by rfl

instance instSFiniteBrwOffspringMeasure (z : ℕ → WithBot ℝ) :
    SFinite (brwOffspringMeasure z) := sfinite_sum_recBotCoe_dirac z

/-- Lebesgue integration against `PaperLib.ProbabilityTheory.brwOffspringMeasure`. -/
theorem lintegral_brwOffspringMeasure (z : ℕ → WithBot ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(brwOffspringMeasure z) =
      ∑' k : ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 f (z k) := by
  rw [brwOffspringMeasure_def, lintegral_sum_measure]
  exact tsum_congr fun k ↦ by cases z k using WithBot.recBotCoe <;> simp

/-- Evaluation of `PaperLib.ProbabilityTheory.brwOffspringMeasure` on measurable sets. -/
theorem brwOffspringMeasure_apply (z : ℕ → WithBot ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    brwOffspringMeasure z A =
      ∑' k : ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 (A.indicator 1) (z k) := by
  rw [← lintegral_indicator_one hA, lintegral_brwOffspringMeasure]

/-- Total mass of `brwOffspringMeasure z` is finite iff only finitely many indices are alive. -/
theorem brwOffspringMeasure_univ_lt_top_iff (z : ℕ → WithBot ℝ) :
    brwOffspringMeasure z Set.univ < ⊤ ↔ {k : ℕ | z k ≠ ⊥}.Finite := by
  rw [brwOffspringMeasure_apply z MeasurableSet.univ, indicator_univ]
  exact sum_recBotCoe_univ_lt_top_iff z

@[fun_prop] theorem measurable_brwOffspringMeasure : Measurable brwOffspringMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  rw [funext fun z ↦ brwOffspringMeasure_apply z hA]
  exact Measurable.tsum fun k ↦
    (WithBot.measurable_recBotCoe (measurable_one.indicator hA)).comp (measurable_pi_apply k)

/-- Generation-$n$ counting measure $Z_n(\omega) = \sum_{|u|=n} \delta_{V(u)}$ on $\mathbb{R}$. -/
def brwCountMeasure (ω : List ℕ → ℕ → WithBot ℝ) (n : ℕ) : Measure ℝ :=
  Measure.sum fun u : Fin n → ℕ ↦
    WithBot.recBotCoe (C := fun _ ↦ Measure ℝ) 0 Measure.dirac (brwPos ω (List.ofFn u))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwCountMeasure`. -/
theorem brwCountMeasure_def (ω : List ℕ → ℕ → WithBot ℝ) (n : ℕ) : brwCountMeasure ω n =
    Measure.sum fun u : Fin n → ℕ ↦
      WithBot.recBotCoe (C := fun _ ↦ Measure ℝ) 0 Measure.dirac (brwPos ω (List.ofFn u)) := by rfl

instance instSFiniteBrwCountMeasure (ω : List ℕ → ℕ → WithBot ℝ) (n : ℕ) :
    SFinite (brwCountMeasure ω n) :=
  sfinite_sum_recBotCoe_dirac (fun u : Fin n → ℕ ↦ brwPos ω (List.ofFn u))

@[simp, grind =] theorem brwCountMeasure_zero (ω : List ℕ → ℕ → WithBot ℝ) :
    brwCountMeasure ω 0 = Measure.dirac 0 := by
  refine Measure.ext fun A hA ↦ ?_
  rw [brwCountMeasure_def, Measure.sum_apply _ hA, tsum_eq_single (Fin.elim0 : Fin 0 → ℕ)]
  · simp [List.ofFn_zero, ← WithBot.coe_zero, Measure.dirac_apply' _ hA]
  · intro u hu; exact (hu (Subsingleton.elim u Fin.elim0)).elim

@[simp, grind =] theorem brwCountMeasure_one (ω : List ℕ → ℕ → WithBot ℝ) :
    brwCountMeasure ω 1 = brwOffspringMeasure (ω []) := by
  rw [brwCountMeasure_def, brwOffspringMeasure_def]
  simpa only [brwPos_singleton] using measure_sum_fin_one
    fun l ↦ WithBot.recBotCoe (C := fun _ ↦ Measure ℝ) 0 Measure.dirac (brwPos ω l)

/-- Lebesgue integration against `PaperLib.ProbabilityTheory.brwCountMeasure`. -/
theorem lintegral_brwCountMeasure (ω : List ℕ → ℕ → WithBot ℝ) (n : ℕ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(brwCountMeasure ω n) =
      ∑' u : Fin n → ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 f (brwPos ω (List.ofFn u)) := by
  rw [brwCountMeasure_def, lintegral_sum_measure]
  exact tsum_congr fun u ↦ by cases brwPos ω (List.ofFn u) using WithBot.recBotCoe <;> simp

/-- Bochner integration against `PaperLib.ProbabilityTheory.brwCountMeasure`. -/
theorem integral_brwCountMeasure {ω : List ℕ → ℕ → WithBot ℝ} {n : ℕ} {f : ℝ → ℝ}
    (hf : Integrable f (brwCountMeasure ω n)) :
    ∫ x, f x ∂(brwCountMeasure ω n) =
      ∑' u : Fin n → ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ) 0 f (brwPos ω (List.ofFn u)) := by
  rw [brwCountMeasure_def] at hf ⊢; rw [integral_sum_measure hf]
  exact tsum_congr fun u ↦ by cases brwPos ω (List.ofFn u) using WithBot.recBotCoe <;> simp

/-- Evaluation of `PaperLib.ProbabilityTheory.brwCountMeasure` on measurable sets. -/
theorem brwCountMeasure_apply (ω : List ℕ → ℕ → WithBot ℝ) (n : ℕ) {A : Set ℝ}
    (hA : MeasurableSet A) :
    brwCountMeasure ω n A = ∑' u : Fin n → ℕ,
      WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 (A.indicator 1) (brwPos ω (List.ofFn u)) := by
  rw [← lintegral_indicator_one hA, lintegral_brwCountMeasure]

@[fun_prop] theorem measurable_brwCountMeasure (n : ℕ) :
    Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦ brwCountMeasure ω n) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  rw [funext fun ω ↦ brwCountMeasure_apply ω n hA]
  exact Measurable.tsum fun u ↦
    (WithBot.measurable_recBotCoe (measurable_one.indicator hA)).comp
      (measurable_brwPos (List.ofFn u))

/-- Branching decomposition of `PaperLib.ProbabilityTheory.brwCountMeasure` at generation
$m + n$. -/
theorem brwCountMeasure_add (ω : List ℕ → ℕ → WithBot ℝ) (m n : ℕ) :
    brwCountMeasure ω (m + n) =
      Measure.sum fun u : Fin m → ℕ ↦ WithBot.recBotCoe (C := fun _ ↦ Measure ℝ) 0
        (fun x ↦ (brwCountMeasure (brwShift (List.ofFn u) ω) n).map (x + ·))
        (brwPos ω (List.ofFn u)) := by
  let e : (Fin m → ℕ) × (Fin n → ℕ) ≃ (Fin (m + n) → ℕ) :=
    { toFun := fun p ↦ Fin.append p.1 p.2
      invFun := fun w ↦ (fun i ↦ w (Fin.castAdd n i), fun j ↦ w (Fin.natAdd m j))
      left_inv := fun p ↦ Prod.ext (funext fun i ↦ by simp [Fin.append_left])
        (funext fun j ↦ by simp [Fin.append_right])
      right_inv := fun w ↦ funext fun k ↦ by
        refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp }
  have hofFn : ∀ p : (Fin m → ℕ) × (Fin n → ℕ),
      List.ofFn (e p) = List.ofFn p.1 ++ List.ofFn p.2 := fun p ↦
    List.ext_getElem (by simp) fun i _ _ ↦ by
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, e]
      split_ifs with him <;> simp [Fin.append, Fin.addCases, him]
  refine Measure.ext fun A hA ↦ ?_
  rw [brwCountMeasure_apply ω (m + n) hA, Measure.sum_apply _ hA, ← e.tsum_eq, tsum_prod']
  refine tsum_congr fun u ↦ ?_
  cases hpos : brwPos ω (List.ofFn u) using WithBot.recBotCoe with
  | bot => simp [hofFn, brwPos_append, hpos]
  | coe x =>
    rw [WithBot.recBotCoe_coe, Measure.map_apply (measurable_const_add x) hA,
      brwCountMeasure_apply _ n ((measurable_const_add x) hA)]
    refine tsum_congr fun v ↦ ?_; rw [hofFn (u, v), brwPos_append, hpos]
    cases brwPos (brwShift (List.ofFn u) ω) (List.ofFn v) using WithBot.recBotCoe with
    | bot => simp
    | coe y =>
      rw [← WithBot.coe_add, WithBot.recBotCoe_coe, WithBot.recBotCoe_coe]
      by_cases hxy : x + y ∈ A <;> simp [hxy]

/-- One-step top-down branching decomposition of `PaperLib.ProbabilityTheory.brwCountMeasure`. -/
theorem brwCountMeasure_succ (ω : List ℕ → ℕ → WithBot ℝ) (n : ℕ) :
    brwCountMeasure ω (n + 1) = Measure.sum fun i : ℕ ↦ WithBot.recBotCoe (C := fun _ ↦ Measure ℝ) 0
      (fun x ↦ (brwCountMeasure (brwShift [i] ω) n).map (x + ·)) (ω [] i) := by
  rw [Nat.add_comm, brwCountMeasure_add ω 1 n]
  simpa only [brwPos_singleton] using measure_sum_fin_one fun l ↦
    WithBot.recBotCoe (C := fun _ ↦ Measure ℝ) 0
      (fun x ↦ (brwCountMeasure (brwShift l ω) n).map (x + ·)) (brwPos ω l)

/-- One-step Lebesgue integration against `PaperLib.ProbabilityTheory.brwCountMeasure` at
$n + 1$. -/
theorem lintegral_brwCountMeasure_succ (ω : List ℕ → ℕ → WithBot ℝ) (n : ℕ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(brwCountMeasure ω (n + 1)) =
      ∑' i : ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun x ↦ ∫⁻ y, f (x + y) ∂(brwCountMeasure (brwShift [i] ω) n)) (ω [] i) := by
  rw [brwCountMeasure_succ, lintegral_sum_measure]
  exact tsum_congr fun i ↦ by
    cases ω [] i using WithBot.recBotCoe <;> simp [lintegral_map hf (measurable_const_add _)]

/-- Link between pathwise summation over `brwPosSeq` and endpoint integration against
`brwCountMeasure` at generation $n + 1$. -/
theorem lintegral_brwPosSeq_last_eq_brwCountMeasure (ω : List ℕ → ℕ → WithBot ℝ) (n : ℕ)
    (h : ℝ → ℝ≥0∞) :
    ∑' u : Fin (n + 1) → ℕ, (brwPosSeq ω u).elim 0 (fun y ↦ h (y (Fin.last n))) =
      ∫⁻ x, h x ∂(brwCountMeasure ω (n + 1)) := by
  rw [lintegral_brwCountMeasure]; refine tsum_congr fun u ↦ ?_
  cases hseq : brwPosSeq ω u with
  | none => rw [brwPosSeq_eq_none_iff.mp hseq]; rfl
  | some y => rw [brwPosSeq_last_eq_brwPos hseq]; rfl

/-- Total mass of `brwCountMeasure ω n` is finite iff only finitely many particles are alive at
generation $n$. -/
theorem brwCountMeasure_univ_lt_top_iff (ω : List ℕ → ℕ → WithBot ℝ) (n : ℕ) :
    brwCountMeasure ω n Set.univ < ⊤ ↔ {u : Fin n → ℕ | brwPos ω (List.ofFn u) ≠ ⊥}.Finite := by
  rw [brwCountMeasure_apply ω n MeasurableSet.univ, indicator_univ]
  exact sum_recBotCoe_univ_lt_top_iff (fun u : Fin n → ℕ ↦ brwPos ω (List.ofFn u))

/-- Maximal displacement $M_n(\omega) = \sup_{|u|=n} V(u) \in [-\infty, +\infty]$ (`EReal`) at
generation $n$. -/
def brwMax (ω : List ℕ → ℕ → WithBot ℝ) (n : ℕ) : EReal :=
  ⨆ u : Fin n → ℕ, WithBot.recBotCoe (C := fun _ ↦ EReal) ⊥ ((↑) : ℝ → EReal)
    (brwPos ω (List.ofFn u))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwMax`. -/
theorem brwMax_def (ω : List ℕ → ℕ → WithBot ℝ) (n : ℕ) :
    brwMax ω n = ⨆ u : Fin n → ℕ,
      WithBot.recBotCoe (C := fun _ ↦ EReal) ⊥ ((↑) : ℝ → EReal) (brwPos ω (List.ofFn u)) := by rfl

@[simp, grind =] theorem brwMax_zero (ω : List ℕ → ℕ → WithBot ℝ) : brwMax ω 0 = 0 := by
  rw [brwMax_def, iSup_unique (α := EReal) (ι := Fin 0 → ℕ)]
  simp only [List.ofFn_zero, brwPos_nil, ← WithBot.coe_zero, WithBot.recBotCoe_coe, EReal.coe_zero]

/-- $M_n(\omega) = -\infty$ iff no particle is alive at generation $n$. -/
theorem brwMax_eq_bot_iff (ω : List ℕ → ℕ → WithBot ℝ) (n : ℕ) :
    brwMax ω n = ⊥ ↔ brwCountMeasure ω n Set.univ = 0 := by
  rw [brwMax_def, iSup_eq_bot, brwCountMeasure_apply ω n MeasurableSet.univ, tsum_eq_zero_iff]
  exact forall_congr' fun u ↦ by cases brwPos ω (List.ofFn u) using WithBot.recBotCoe <;> simp

/-- If at least one generation-$n$ particle lies in $[a, \infty)$, then $a \le M_n(\omega)$. -/
theorem le_brwMax_of_measure_Ici_ne_zero {ω : List ℕ → ℕ → WithBot ℝ} {n : ℕ} {a : ℝ}
    (h : brwCountMeasure ω n (Set.Ici a) ≠ 0) : (a : EReal) ≤ brwMax ω n := by
  rw [brwCountMeasure_apply ω n measurableSet_Ici, ne_eq, tsum_eq_zero_iff] at h
  push Not at h; obtain ⟨u, hu⟩ := h
  cases hpos : brwPos ω (List.ofFn u) using WithBot.recBotCoe with
  | bot => simp [hpos] at hu
  | coe x =>
    have hax : a ≤ x := by by_contra hlt; simp [hpos, hlt] at hu
    exact (EReal.coe_le_coe_iff.mpr hax).trans (le_iSup_of_le u (by simp [hpos]))

/-- Strict inequality $a < M_n(\omega)$ implies positive counting mass on $(a, \infty)$. -/
theorem measure_Ioi_ne_zero_of_lt_brwMax {ω : List ℕ → ℕ → WithBot ℝ} {n : ℕ} {a : ℝ}
    (h : (a : EReal) < brwMax ω n) : brwCountMeasure ω n (Set.Ioi a) ≠ 0 := by
  rw [brwMax_def, lt_iSup_iff] at h; obtain ⟨u, hu⟩ := h
  cases hpos : brwPos ω (List.ofFn u) using WithBot.recBotCoe with
  | bot => simp [hpos] at hu
  | coe x =>
    simp only [hpos, WithBot.recBotCoe_coe, EReal.coe_lt_coe_iff] at hu
    rw [brwCountMeasure_apply ω n measurableSet_Ioi, ne_eq, tsum_eq_zero_iff]
    push Not; exact ⟨u, by simp [hpos, hu]⟩

@[fun_prop] theorem measurable_brwMax (n : ℕ) :
    Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦ brwMax ω n) :=
  Measurable.iSup fun u ↦ (WithBot.measurable_recBotCoe continuous_coe_real_ereal.measurable).comp
    (measurable_brwPos (List.ofFn u))

end CountingAndMax

/-! ### 3. Product BRW measure, disintegration, and Galton–Watson population-size bridge -/

section ProductAndGWBridge

/-- Homogeneous product BRW measure $\bigotimes_{u \in \mathrm{List}\;\mathbb{N}} \mu$. -/
def brwMeasure (μ : Measure (ℕ → WithBot ℝ)) : Measure (List ℕ → ℕ → WithBot ℝ) :=
  Measure.infinitePi (fun _ : List ℕ ↦ μ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwMeasure`. -/
theorem brwMeasure_def (μ : Measure (ℕ → WithBot ℝ)) :
    brwMeasure μ = Measure.infinitePi (fun _ : List ℕ ↦ μ) := by rfl

instance instIsProbabilityMeasureBrwMeasure (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (brwMeasure μ) := by
  rw [brwMeasure_def]; infer_instance

/-- Coordinate evaluation $\omega \mapsto \omega(u)$ preserves
`PaperLib.ProbabilityTheory.brwMeasure`. -/
theorem measurePreserving_eval_brwMeasure (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ]
    (u : List ℕ) : MeasurePreserving (fun ω : List ℕ → ℕ → WithBot ℝ ↦ ω u) (brwMeasure μ) μ :=
  measurePreserving_eval_infinitePi (fun _ : List ℕ ↦ μ) u

/-- Coordinate evaluations under `PaperLib.ProbabilityTheory.brwMeasure` are mutually
independent. -/
theorem iIndepFun_eval_brwMeasure (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ] :
    iIndepFun (fun u (ω : List ℕ → ℕ → WithBot ℝ) ↦ ω u) (brwMeasure μ) :=
  iIndepFun_infinitePi (P := fun _ : List ℕ ↦ μ) (X := fun _ z ↦ z) (fun _ ↦ measurable_id)

/-- Subtree shift invariance of `PaperLib.ProbabilityTheory.brwMeasure`. -/
theorem measurePreserving_brwShift (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ]
    (v : List ℕ) : MeasurePreserving (brwShift v) (brwMeasure μ) (brwMeasure μ) where
  measurable := measurable_brwShift v
  map_eq := by
    rw [show brwShift v = fun ω u ↦ ω (v ++ u) from rfl, brwMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ ↦ μ)
      (f := fun u ↦ v ++ u) (fun _ _ h ↦ List.append_cancel_left h)

@[simp, grind =] theorem brwMeasure_map_brwShift (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] (v : List ℕ) : (brwMeasure μ).map (brwShift v) = brwMeasure μ :=
  (measurePreserving_brwShift μ v).map_eq

private def brwRootCons (p : (ℕ → WithBot ℝ) × (ℕ → List ℕ → ℕ → WithBot ℝ)) :
    List ℕ → ℕ → WithBot ℝ
  | [] => p.1
  | i :: u => p.2 i u

private lemma measurable_brwRootCons : Measurable brwRootCons :=
  measurable_pi_iff.mpr fun
    | [] => measurable_fst
    | i :: w => (measurable_pi_apply w).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma map_brwRootCons_prod_infinitePi (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] :
    (μ.prod (Measure.infinitePi (fun _ : ℕ ↦ brwMeasure μ))).map brwRootCons = brwMeasure μ := by
  rw [brwMeasure_def]; refine Measure.eq_infinitePi _ fun s t ht ↦ ?_; classical
  let sC : Finset (List ℕ) := s.erase []
  let I : Finset ℕ := sC.image (fun w ↦ w.headD 0)
  let J : ℕ → Finset (List ℕ) := fun i ↦ (sC.filter (fun w ↦ w.head? = some i)).image List.tail
  let S₀ : Set (ℕ → WithBot ℝ) := if [] ∈ s then t [] else univ
  have hJ : ∀ {i u}, u ∈ J i ↔ i :: u ∈ sC := fun {i u} ↦ by
    simp only [J, Finset.mem_image, Finset.mem_filter]
    refine ⟨?_, fun h ↦ ⟨i :: u, ⟨h, rfl⟩, rfl⟩⟩; rintro ⟨w, ⟨hw, hh⟩, rfl⟩
    cases w with | nil => simp at hh | cons j v =>
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; exact hw
  have hpre : brwRootCons ⁻¹' pi (s : Set (List ℕ)) t =
      S₀ ×ˢ pi (I : Set ℕ) (fun i ↦ pi (J i : Set (List ℕ)) fun u ↦ t (i :: u)) := by
    ext ⟨k, g⟩; simp only [mem_preimage, Set.mem_pi, mem_prod, S₀]
    refine ⟨fun h ↦ ⟨by split_ifs with h0; exacts [h [] h0, trivial],
      fun i _ u hu ↦ h (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu))⟩, fun ⟨hk, hg⟩ w hw ↦ ?_⟩
    cases w with
    | nil => rw [Finset.mem_coe] at hw; simpa [hw, brwRootCons] using hk
    | cons i u =>
      have hw' : i :: u ∈ sC := Finset.mem_erase.mpr ⟨List.cons_ne_nil i u, hw⟩
      exact hg i (Finset.mem_image.mpr ⟨i :: u, hw', rfl⟩) u (hJ.mpr hw')
  rw [Measure.map_apply measurable_brwRootCons (MeasurableSet.pi s.countable_toSet fun u _ ↦ ht u),
    hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ ↦
      MeasurableSet.pi (J i).countable_toSet fun u _ ↦ ht (i :: u),
    Finset.prod_congr rfl fun i _ ↦
      Measure.infinitePi_pi (fun _ : List ℕ ↦ μ) fun u _ ↦ ht (i :: u)]
  have hU : sC = I.biUnion fun i ↦ (J i).image (fun u ↦ i :: u) := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_image, hJ]
    refine ⟨fun hw ↦ ?_, fun ⟨_, _, _, hu, hw⟩ ↦ hw ▸ hu⟩
    cases w with
    | nil => exact ((Finset.mem_erase.mp hw).1 rfl).elim
    | cons i u => exact ⟨i, Finset.mem_image.mpr ⟨i :: u, hw, rfl⟩, u, hw, rfl⟩
  have hD : PairwiseDisjoint (I : Set ℕ) fun i ↦ (J i).image (fun u ↦ i :: u) :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun w hwi hwj ↦ hij <| by
      rcases Finset.mem_image.mp hwi with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hwj with ⟨v, _, heq⟩; exact (List.cons.inj heq).1.symm
  rw [show (∏ i ∈ I, ∏ u ∈ J i, μ (t (i :: u))) = ∏ w ∈ sC, μ (t w) by
    rw [hU, Finset.prod_biUnion hD]
    exact Finset.prod_congr rfl fun i _ ↦
      (Finset.prod_image (f := fun w ↦ μ (t w)) fun _ _ _ _ h ↦ (List.cons.inj h).2).symm]
  by_cases h0 : [] ∈ s
  · simpa [S₀, h0, sC] using Finset.mul_prod_erase s (fun w ↦ μ (t w)) h0
  · simp [S₀, h0, sC]

/-- Root–subtree disintegration of `PaperLib.ProbabilityTheory.brwMeasure`. -/
theorem brwMeasure_map_root_shift (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ] :
    (brwMeasure μ).map (fun ω ↦ (ω [], fun i : ℕ ↦ brwShift [i] ω)) =
      μ.prod (Measure.infinitePi (fun _ : ℕ ↦ brwMeasure μ)) := by
  have hm : Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦ (ω [], fun i : ℕ ↦ brwShift [i] ω)) :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_brwShift [i])
  nth_rw 1 [← map_brwRootCons_prod_infinitePi μ]
  rw [Measure.map_map hm measurable_brwRootCons,
    show (fun ω : List ℕ → ℕ → WithBot ℝ ↦ (ω [], fun i : ℕ ↦ brwShift [i] ω)) ∘ brwRootCons = id
      from funext fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ funext fun _ ↦ rfl), Measure.map_id]

/-- For each child index $i$, $(\omega([]), \theta_{[i]}\omega)$ has law
$\mu \otimes \mathrm{brwMeasure}(\mu)$. -/
theorem brwMeasure_map_root_shift_single (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ]
    (i : ℕ) :
    (brwMeasure μ).map (fun ω ↦ (ω [], brwShift [i] ω)) = μ.prod (brwMeasure μ) := by
  have hm₁ : Measurable (Prod.map (id : (ℕ → WithBot ℝ) → _)
      (fun g : ℕ → List ℕ → ℕ → WithBot ℝ ↦ g i)) :=
    measurable_id.prodMap (measurable_pi_apply i)
  have hm₂ : Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦ (ω [], fun j : ℕ ↦ brwShift [j] ω)) :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_brwShift [j])
  rw [show (fun ω : List ℕ → ℕ → WithBot ℝ ↦ (ω [], brwShift [i] ω)) =
      Prod.map id (fun g : ℕ → List ℕ → ℕ → WithBot ℝ ↦ g i) ∘
        fun ω ↦ (ω [], fun j : ℕ ↦ brwShift [j] ω) from rfl,
    ← Measure.map_map hm₁ hm₂, brwMeasure_map_root_shift μ,
    ← Measure.map_prod_map μ _ measurable_id (measurable_pi_apply i), Measure.map_id,
    Measure.infinitePi_map_eval]

/-- Offspring count law on $\mathbb{N}$ induced by `brwOffspringMeasure z Set.univ` under $\mu$. -/
def brwOffspringCountLaw (μ : Measure (ℕ → WithBot ℝ)) : Measure ℕ :=
  μ.map (fun z ↦ ⌊(brwOffspringMeasure z Set.univ).toReal⌋₊)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwOffspringCountLaw`. -/
theorem brwOffspringCountLaw_def (μ : Measure (ℕ → WithBot ℝ)) :
    brwOffspringCountLaw μ = μ.map (fun z ↦ ⌊(brwOffspringMeasure z Set.univ).toReal⌋₊) := by rfl

private lemma measurable_brwOffspringCount :
    Measurable (fun z : ℕ → WithBot ℝ ↦ ⌊(brwOffspringMeasure z Set.univ).toReal⌋₊) :=
  (ENNReal.measurable_toReal.comp
    ((Measure.measurable_coe MeasurableSet.univ).comp measurable_brwOffspringMeasure)).nat_floor

private lemma measurable_brwCountUnivFloor (n : ℕ) :
    Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦ ⌊(brwCountMeasure ω n Set.univ).toReal⌋₊) :=
  (ENNReal.measurable_toReal.comp
    ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_brwCountMeasure n))).nat_floor

instance instIsProbabilityMeasureBrwOffspringCountLaw (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (brwOffspringCountLaw μ) := by
  rw [brwOffspringCountLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_brwOffspringCount.aemeasurable).mpr
    inferInstance

/-- Pushing `brwMeasure μ` forward by vertexwise offspring counts produces
`gwTreeMeasure (brwOffspringCountLaw μ)`. -/
theorem brwMeasure_map_gwTreeMeasure (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ] :
    (brwMeasure μ).map (fun ω u ↦ ⌊(brwOffspringMeasure (ω u) Set.univ).toReal⌋₊) =
      gwTreeMeasure (brwOffspringCountLaw μ) := by
  rw [brwMeasure_def, gwTreeMeasure_def, brwOffspringCountLaw_def]
  exact Measure.infinitePi_map_pi (fun _ : List ℕ ↦ μ)
    (f := fun _ z ↦ ⌊(brwOffspringMeasure z Set.univ).toReal⌋₊)
    (fun _ ↦ measurable_brwOffspringCount)

private lemma brwCountMeasure_univ_lt_top_ae (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ]
    (hfin : ∀ᵐ z ∂μ, brwOffspringMeasure z Set.univ < ⊤) (n : ℕ) :
    ∀ᵐ ω ∂(brwMeasure μ), brwCountMeasure ω n Set.univ < ⊤ := by
  induction n with
  | zero => simp [brwCountMeasure_zero]
  | succ n ih =>
    have hroot := (measurePreserving_eval_brwMeasure μ []).quasiMeasurePreserving.ae hfin
    have hshift := ae_all_iff.mpr fun i ↦
      (measurePreserving_brwShift μ [i]).quasiMeasurePreserving.ae ih
    filter_upwards [hroot, hshift] with ω hω₀ hωs
    rw [brwCountMeasure_succ, Measure.sum_apply _ MeasurableSet.univ]
    have hS : {i : ℕ | ω [] i ≠ ⊥}.Finite := (brwOffspringMeasure_univ_lt_top_iff (ω [])).mp hω₀
    rw [tsum_eq_sum (s := hS.toFinset) fun i hi ↦ by
      have hbot : ω [] i = ⊥ := by_contra fun hne ↦ hi (hS.mem_toFinset.mpr hne); simp [hbot]]
    exact ENNReal.sum_lt_top.mpr fun i _ ↦ by
      cases ω [] i using WithBot.recBotCoe with
      | bot => simp
      | coe x => simpa [Measure.map_apply (measurable_const_add x) MeasurableSet.univ] using hωs i

private lemma floor_toReal_brwOffspringMeasure_eq (z : ℕ → WithBot ℝ)
    (hz : brwOffspringMeasure z Set.univ < ⊤) :
    ((⌊(brwOffspringMeasure z Set.univ).toReal⌋₊ : ℕ) : ℝ≥0∞) = brwOffspringMeasure z Set.univ := by
  rw [brwOffspringMeasure_apply z MeasurableSet.univ, indicator_univ] at hz ⊢
  exact floor_toReal_sum_recBotCoe_eq z hz

private lemma floor_toReal_brwCountMeasure_eq (ω : List ℕ → ℕ → WithBot ℝ) (n : ℕ)
    (hω : brwCountMeasure ω n Set.univ < ⊤) :
    ((⌊(brwCountMeasure ω n Set.univ).toReal⌋₊ : ℕ) : ℝ≥0∞) = brwCountMeasure ω n Set.univ := by
  rw [brwCountMeasure_apply ω n MeasurableSet.univ, indicator_univ] at hω ⊢
  exact floor_toReal_sum_recBotCoe_eq (fun u : Fin n → ℕ ↦ brwPos ω (List.ofFn u)) hω

private lemma map_sum_indicator_infinitePi_eq_convolutionPower (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (z : ℕ → WithBot ℝ) (hz : brwOffspringMeasure z Set.univ < ⊤) :
    (Measure.infinitePi (fun _ : ℕ ↦ ν)).map (fun f : ℕ → ℕ ↦
      ⌊(∑' i : ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun _ ↦ (f i : ℝ≥0∞)) (z i)).toReal⌋₊) =
      ν.convolutionPower ⌊(brwOffspringMeasure z Set.univ).toReal⌋₊ := by
  have hS : {i : ℕ | z i ≠ ⊥}.Finite := (brwOffspringMeasure_univ_lt_top_iff z).mp hz
  have h_univ : brwOffspringMeasure z Set.univ = (hS.toFinset.card : ℝ≥0∞) := by
    rw [brwOffspringMeasure_apply z MeasurableSet.univ, indicator_univ]
    exact card_toFinset_sum_recBotCoe z
      (by simpa [brwOffspringMeasure_apply z MeasurableSet.univ] using hz)
  have hcard : hS.toFinset.card = ⌊(brwOffspringMeasure z Set.univ).toReal⌋₊ := by
    rw [h_univ, ENNReal.toReal_natCast, Nat.floor_natCast]
  have hfun : (fun f : ℕ → ℕ ↦
      ⌊(∑' i : ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun _ ↦ (f i : ℝ≥0∞)) (z i)).toReal⌋₊) = fun f : ℕ → ℕ ↦ ∑ i ∈ hS.toFinset, f i := by
    ext f; rw [tsum_eq_sum (s := hS.toFinset) fun i hi ↦ by
      have hbot : z i = ⊥ := by_contra fun hne ↦ hi (hS.mem_toFinset.mpr hne); simp [hbot]]
    have hsum : (∑ i ∈ hS.toFinset,
        WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 (fun _ ↦ (f i : ℝ≥0∞)) (z i)) =
        ((∑ i ∈ hS.toFinset, f i : ℕ) : ℝ≥0∞) := by
      push_cast; exact Finset.sum_congr rfl fun i hi ↦ by
        cases hi' : z i using WithBot.recBotCoe with
        | bot => exact ((hS.mem_toFinset.mp hi) hi').elim
        | coe _ => rfl
    rw [hsum, ENNReal.toReal_natCast, Nat.floor_natCast]
  rw [hfun, ← hcard]
  have hindep := iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ (k : ℕ) ↦ k)
    (fun _ ↦ measurable_id)
  have hlaw := hindep.hasLaw_finset_sum_convolutionPower
    (fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).hasLaw) hS.toFinset
  simpa only [Finset.sum_fn, id_eq] using hlaw.map_eq

/-- **Galton–Watson population-size bridge**: when each particle produces finitely many children
$\mu$-a.s., the generation-$n$ population size under `brwMeasure μ` has law
`gwDescendantMeasure (brwOffspringCountLaw μ) n`. -/
theorem brwMeasure_map_brwCountMeasure_univ (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ]
    (hfin : ∀ᵐ z ∂μ, brwOffspringMeasure z Set.univ < ⊤) (n : ℕ) :
    (brwMeasure μ).map (fun ω ↦ ⌊(brwCountMeasure ω n Set.univ).toReal⌋₊) =
      gwDescendantMeasure (brwOffspringCountLaw μ) n := by
  induction n with
  | zero => simp [brwCountMeasure_zero, Measure.map_const, gwDescendantMeasure_zero]
  | succ n ih =>
    let ν := (brwMeasure μ).map (fun ω ↦ ⌊(brwCountMeasure ω n Set.univ).toReal⌋₊)
    have : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff (measurable_brwCountUnivFloor n).aemeasurable).mpr
        inferInstance
    let pairMap : (List ℕ → ℕ → WithBot ℝ) → (ℕ → WithBot ℝ) × (ℕ → ℕ) :=
      fun ω ↦ (ω [], fun i ↦ ⌊(brwCountMeasure (brwShift [i] ω) n Set.univ).toReal⌋₊)
    have hpair_meas : Measurable pairMap := (measurable_pi_apply []).prodMk
      (measurable_pi_iff.mpr fun i ↦
        (measurable_brwCountUnivFloor n).comp (measurable_brwShift [i]))
    have hpair_law : (brwMeasure μ).map pairMap = μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν) := by
      have hm1 : Measurable (fun ω : List ℕ → ℕ → WithBot ℝ ↦ (ω [], fun i : ℕ ↦ brwShift [i] ω)) :=
        (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_brwShift [i])
      have hm2 : Measurable (fun g : ℕ → List ℕ → ℕ → WithBot ℝ ↦
          fun i : ℕ ↦ ⌊(brwCountMeasure (g i) n Set.univ).toReal⌋₊) :=
        measurable_pi_iff.mpr fun i ↦ (measurable_brwCountUnivFloor n).comp (measurable_pi_apply i)
      rw [show pairMap = (Prod.map id fun g i ↦ ⌊(brwCountMeasure (g i) n Set.univ).toReal⌋₊) ∘
            fun ω ↦ (ω [], fun i ↦ brwShift [i] ω) from rfl,
        ← Measure.map_map (measurable_id.prodMap hm2) hm1, brwMeasure_map_root_shift μ,
        ← Measure.map_prod_map μ _ measurable_id hm2, Measure.map_id,
        Measure.infinitePi_map_pi (fun _ : ℕ ↦ brwMeasure μ)
          (f := fun _ ω ↦ ⌊(brwCountMeasure ω n Set.univ).toReal⌋₊)
          (fun _ ↦ measurable_brwCountUnivFloor n)]
    let agg : (ℕ → WithBot ℝ) × (ℕ → ℕ) → ℕ := fun p ↦
      ⌊(∑' i : ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun _ ↦ (p.2 i : ℝ≥0∞)) (p.1 i)).toReal⌋₊
    have hagg_meas : Measurable agg := by
      refine (ENNReal.measurable_toReal.comp (Measurable.tsum fun i ↦ ?_)).nat_floor
      have hset : MeasurableSet {p : (ℕ → WithBot ℝ) × (ℕ → ℕ) | p.1 i = ⊥} := by
        change MeasurableSet ((fun p : (ℕ → WithBot ℝ) × (ℕ → ℕ) ↦ p.1 i) ⁻¹' {⊥})
        exact ((measurable_pi_apply i).comp measurable_fst) WithBot.measurableSet_bot
      have hterm : Measurable (fun p : (ℕ → WithBot ℝ) × (ℕ → ℕ) ↦
          if p.1 i = ⊥ then (0 : ℝ≥0∞) else (p.2 i : ℝ≥0∞)) :=
        Measurable.ite hset measurable_const
          ((measurable_of_countable _).comp ((measurable_pi_apply i).comp measurable_snd))
      convert hterm using 1; ext p; cases p.1 i using WithBot.recBotCoe <;> simp
    have h_ae_eq : (fun ω ↦ ⌊(brwCountMeasure ω (n + 1) Set.univ).toReal⌋₊) =ᵐ[brwMeasure μ]
        agg ∘ pairMap := by
      have hshift_ae := ae_all_iff.mpr fun i ↦
        (measurePreserving_brwShift μ [i]).quasiMeasurePreserving.ae
          (brwCountMeasure_univ_lt_top_ae μ hfin n)
      filter_upwards [hshift_ae] with ω hω
      dsimp only [Function.comp_apply, agg, pairMap]; congr 2
      rw [brwCountMeasure_succ, Measure.sum_apply _ MeasurableSet.univ]
      refine tsum_congr fun i ↦ ?_
      cases ω [] i using WithBot.recBotCoe with
      | bot => simp
      | coe x =>
        simp only [WithBot.recBotCoe_coe, Measure.map_apply (measurable_const_add x)
          MeasurableSet.univ, preimage_univ]
        exact (floor_toReal_brwCountMeasure_eq _ n (hω i)).symm
    have h_bind_eq : (μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν)).map agg =
        compoundRandomSumMeasure (brwOffspringCountLaw μ) ν := by
      rw [Measure.prod_eq_of_sfinite, Measure.map_bind Measurable.map_prodMk_left.aemeasurable
          hagg_meas.aemeasurable]
      simp_rw [Measure.map_map hagg_meas measurable_prodMk_left]
      have hae_map : (fun z : ℕ → WithBot ℝ ↦
          (Measure.infinitePi fun _ : ℕ ↦ ν).map (agg ∘ Prod.mk z)) =ᵐ[μ]
          fun z ↦ ν.convolutionPower ⌊(brwOffspringMeasure z Set.univ).toReal⌋₊ :=
        hfin.mono fun z hz ↦ map_sum_indicator_infinitePi_eq_convolutionPower ν z hz
      rw [Measure.bind_congr_right hae_map, compoundRandomSumMeasure_def, brwOffspringCountLaw_def,
        Measure.bind_map measurable_brwOffspringCount.aemeasurable
          (measurable_of_countable _).aemeasurable]
    rw [Measure.map_congr h_ae_eq, ← Measure.map_map hagg_meas hpair_meas, hpair_law, h_bind_eq,
      show ν = gwDescendantMeasure (brwOffspringCountLaw μ) n from ih,
      ← gwDescendantMeasure_succ_eq_compoundRandomSumMeasure_left]

/-- Exact non-extinction probability at generation $n$ via the Galton–Watson generating function. -/
theorem brwMeasure_real_brwMax_ne_bot (μ : Measure (ℕ → WithBot ℝ)) [IsProbabilityMeasure μ]
    (hfin : ∀ᵐ z ∂μ, brwOffspringMeasure z Set.univ < ⊤) (n : ℕ) :
    (brwMeasure μ).real {ω | brwMax ω n ≠ ⊥} =
      1 - (TauCeti.Probability.pgf id (brwOffspringCountLaw μ))^[n] 0 := by
  have hae : ({ω : List ℕ → ℕ → WithBot ℝ | brwMax ω n ≠ ⊥} : Set _) =ᵐ[brwMeasure μ]
      (fun ω ↦ ⌊(brwCountMeasure ω n Set.univ).toReal⌋₊) ⁻¹' Ici 1 := by
    filter_upwards [brwCountMeasure_univ_lt_top_ae μ hfin n] with ω hω
    simp only [mem_preimage, mem_Ici, ne_eq, brwMax_eq_bot_iff]
    refine ⟨fun hne ↦ ?_, fun h1 h0 ↦ ?_⟩
    · by_contra hlt; have hfl : ⌊(brwCountMeasure ω n Set.univ).toReal⌋₊ = 0 := by omega
      have hfl' := floor_toReal_brwCountMeasure_eq ω n hω
      rw [hfl] at hfl'; exact hne (by simpa using hfl'.symm)
    · rw [h0, ENNReal.toReal_zero, Nat.floor_zero] at h1; exact Nat.not_succ_le_zero 0 h1
  rw [measureReal_congr hae, Measure.real_def,
    ← Measure.map_apply (measurable_brwCountUnivFloor n) measurableSet_Ici,
    brwMeasure_map_brwCountMeasure_univ μ hfin n, ← Measure.real_def,
    one_sub_iterate_pgf_zero_eq_gwDescendantMeasure_real_Ici_one]

end ProductAndGWBridge

/-! ### 4. Intensity measure, Laplace transform, and log-Laplace transform -/

section IntensityAndLaplace

/-- Offspring intensity measure $\Lambda_\mu(A) = \int \mathrm{brwOffspringMeasure}\;z\;A\,
\mathrm{d}\mu(z)$ on $\mathbb{R}$. -/
def brwIntensity (μ : Measure (ℕ → WithBot ℝ)) : Measure ℝ := μ.bind brwOffspringMeasure

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwIntensity`. -/
theorem brwIntensity_def (μ : Measure (ℕ → WithBot ℝ)) :
    brwIntensity μ = μ.bind brwOffspringMeasure := by rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.brwIntensity` on measurable sets. -/
theorem brwIntensity_apply (μ : Measure (ℕ → WithBot ℝ)) {A : Set ℝ} (hA : MeasurableSet A) :
    brwIntensity μ A = ∫⁻ z, brwOffspringMeasure z A ∂μ :=
  Measure.bind_apply hA measurable_brwOffspringMeasure.aemeasurable

/-- Lebesgue integration against `PaperLib.ProbabilityTheory.brwIntensity`. -/
theorem lintegral_brwIntensity (μ : Measure (ℕ → WithBot ℝ)) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(brwIntensity μ) = ∫⁻ z, ∫⁻ x, f x ∂(brwOffspringMeasure z) ∂μ :=
  Measure.lintegral_bind measurable_brwOffspringMeasure.aemeasurable hf.aemeasurable

/-- `PaperLib.ProbabilityTheory.brwIntensity` $\mu$ is s-finite whenever $\mu$ is s-finite. -/
instance instSFiniteBrwIntensity (μ : Measure (ℕ → WithBot ℝ)) [SFinite μ] :
    SFinite (brwIntensity μ) := by
  have hm_dirac : ∀ k : ℕ, Measurable (fun z : ℕ → WithBot ℝ ↦
      WithBot.recBotCoe (C := fun _ ↦ Measure ℝ) 0 Measure.dirac (z k)) := fun k ↦
    Measure.measurable_of_measurable_coe _ fun B hB ↦ by
      have hm_ind : Measurable (fun z : ℕ → WithBot ℝ ↦
          WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 (B.indicator 1) (z k)) :=
        (WithBot.measurable_recBotCoe (measurable_one.indicator hB)).comp (measurable_pi_apply k)
      convert hm_ind using 1; ext z
      cases z k using WithBot.recBotCoe <;> simp [Measure.dirac_apply' _ hB]
  let seq : ℕ × ℕ → Measure ℝ := fun p ↦ (sfiniteSeq μ p.1).bind fun z ↦
    WithBot.recBotCoe (C := fun _ ↦ Measure ℝ) 0 Measure.dirac (z p.2)
  have heq : brwIntensity μ = Measure.sum seq := by
    refine Measure.ext fun A hA ↦ ?_
    rw [brwIntensity_apply μ hA, Measure.sum_apply _ hA]
    conv_lhs => rw [← sum_sfiniteSeq μ, lintegral_sum_measure]
    rw [tsum_prod']; refine tsum_congr fun m ↦ ?_
    have hm_sum : ∀ k : ℕ, Measurable (fun z : ℕ → WithBot ℝ ↦
        WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0 (A.indicator 1) (z k)) := fun k ↦
      (WithBot.measurable_recBotCoe (measurable_one.indicator hA)).comp (measurable_pi_apply k)
    simp_rw [brwOffspringMeasure_apply _ hA, lintegral_tsum (fun k ↦ (hm_sum k).aemeasurable)]
    refine tsum_congr fun k ↦ ?_; rw [Measure.bind_apply hA (hm_dirac k).aemeasurable]
    exact lintegral_congr fun z ↦ by
      cases z k using WithBot.recBotCoe <;> simp [Measure.dirac_apply' _ hA]
  have hfin : ∀ p : ℕ × ℕ, IsFiniteMeasure (seq p) := fun p ↦ ⟨by
    rw [Measure.bind_apply MeasurableSet.univ (hm_dirac p.2).aemeasurable]
    calc ∫⁻ z, WithBot.recBotCoe (C := fun _ ↦ Measure ℝ) 0 Measure.dirac (z p.2) Set.univ
          ∂(sfiniteSeq μ p.1)
        ≤ ∫⁻ _, 1 ∂(sfiniteSeq μ p.1) :=
          lintegral_mono fun z ↦ by cases z p.2 using WithBot.recBotCoe <;> simp
      _ = sfiniteSeq μ p.1 Set.univ := by simp
      _ < ⊤ := measure_lt_top _ _⟩
  rw [heq]; exact sfinite_sum_of_countable seq

/-- When `brwIntensity μ Set.univ < ⊤`, the offspring count law has finite mean equal to
`(brwIntensity μ Set.univ).toReal`. -/
theorem offspringMean_brwOffspringCountLaw_eq (μ : Measure (ℕ → WithBot ℝ))
    [IsProbabilityMeasure μ] (htop : brwIntensity μ Set.univ ≠ ⊤) :
    HasFiniteOffspringMean (brwOffspringCountLaw μ) ∧
      offspringMean (brwOffspringCountLaw μ) = (brwIntensity μ Set.univ).toReal := by
  have hae_fin : ∀ᵐ z ∂μ, brwOffspringMeasure z Set.univ < ⊤ :=
    ae_lt_top ((Measure.measurable_coe MeasurableSet.univ).comp measurable_brwOffspringMeasure)
      (by rwa [← brwIntensity_apply μ MeasurableSet.univ])
  have hint_eq : ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂(brwOffspringCountLaw μ) = brwIntensity μ Set.univ := by
    rw [brwOffspringCountLaw_def, lintegral_map (measurable_of_countable _)
        measurable_brwOffspringCount, brwIntensity_apply μ MeasurableSet.univ]
    exact lintegral_congr_ae (hae_fin.mono fun z hz ↦ floor_toReal_brwOffspringMeasure_eq z hz)
  have hint_nat : Integrable (fun k : ℕ ↦ (k : ℝ)) (brwOffspringCountLaw μ) :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      (ae_of_all _ fun k ↦ Nat.cast_nonneg k)).mp
      (by simpa [ENNReal.ofReal_natCast, hint_eq] using htop)
  refine ⟨⟨inferInstance, hint_nat⟩, ?_⟩
  have hofReal : ENNReal.ofReal (∫ k : ℕ, (k : ℝ) ∂(brwOffspringCountLaw μ)) =
      brwIntensity μ Set.univ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_nat (ae_of_all _ fun k ↦ Nat.cast_nonneg k)]
    simpa only [ENNReal.ofReal_natCast] using hint_eq
  rw [offspringMean_def, ← ENNReal.toReal_ofReal (integral_nonneg fun k ↦ Nat.cast_nonneg k),
    hofReal]

/-- Laplace transform $\Lambda_\mu^{\mathrm{Lap}}(\theta) = \int_{\mathbb{R}} e^{\theta x}\,
\mathrm{d}\Lambda_\mu(x) \in [0, \infty]$. -/
def brwLaplace (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(brwIntensity μ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwLaplace`. -/
theorem brwLaplace_def (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) :
    brwLaplace μ θ = ∫⁻ x, ENNReal.ofReal (Real.exp (θ * x)) ∂(brwIntensity μ) := by rfl

/-- Expectation form of `PaperLib.ProbabilityTheory.brwLaplace` directly against $\mu$. -/
theorem brwLaplace_eq_lintegral (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) :
    brwLaplace μ θ = ∫⁻ z, ∑' k : ℕ, WithBot.recBotCoe (C := fun _ ↦ ℝ≥0∞) 0
        (fun x ↦ ENNReal.ofReal (Real.exp (θ * x))) (z k) ∂μ := by
  rw [brwLaplace_def, lintegral_brwIntensity μ ((measurable_const_mul θ).exp.ennreal_ofReal)]
  exact lintegral_congr fun z ↦ lintegral_brwOffspringMeasure z _

@[simp, grind =] theorem brwLaplace_zero (μ : Measure (ℕ → WithBot ℝ)) :
    brwLaplace μ 0 = brwIntensity μ Set.univ := by simp [brwLaplace_def]

/-- `PaperLib.ProbabilityTheory.brwLaplace` $\mu\;\theta > 0$ iff $\Lambda_\mu \ne 0$. -/
theorem brwLaplace_pos_iff (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) :
    0 < brwLaplace μ θ ↔ brwIntensity μ ≠ 0 := by
  rw [brwLaplace_def, pos_iff_ne_zero, ne_eq,
    lintegral_eq_zero_iff ((measurable_const_mul θ).exp.ennreal_ofReal)]
  refine not_congr ⟨fun hae ↦ ?_, fun hzero ↦ ?_⟩
  · rw [← Measure.measure_univ_eq_zero, ← measure_mono_null (fun x _ ↦ ?_) (ae_iff.mp hae)]
    simp [Real.exp_pos]
  · rw [hzero]; simp [Filter.EventuallyEq]

/-- Log-Laplace transform $\psi(\theta) = \log \Lambda_\mu^{\mathrm{Lap}}(\theta) \in [-\infty,
+\infty]$ (`EReal`). -/
def brwLogLaplace (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) : EReal :=
  ENNReal.log (brwLaplace μ θ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.brwLogLaplace`. -/
theorem brwLogLaplace_def (μ : Measure (ℕ → WithBot ℝ)) (θ : ℝ) :
    brwLogLaplace μ θ = ENNReal.log (brwLaplace μ θ) := by rfl

@[simp, grind =] theorem brwLogLaplace_zero (μ : Measure (ℕ → WithBot ℝ)) :
    brwLogLaplace μ 0 = ENNReal.log (brwIntensity μ Set.univ) := by
  rw [brwLogLaplace_def, brwLaplace_zero]

/-- Real coercion form of `PaperLib.ProbabilityTheory.brwLogLaplace` when
$0 < \Lambda_\mu^{\mathrm{Lap}}(\theta) < \infty$. -/
theorem brwLogLaplace_eq_coe {μ : Measure (ℕ → WithBot ℝ)} {θ : ℝ}
    (h0 : brwLaplace μ θ ≠ 0) (htop : brwLaplace μ θ ≠ ⊤) :
    brwLogLaplace μ θ = (Real.log (brwLaplace μ θ).toReal : EReal) := by
  rw [brwLogLaplace_def, ENNReal.log_pos_real h0 htop]

end IntensityAndLaplace

end PaperLib.ProbabilityTheory
