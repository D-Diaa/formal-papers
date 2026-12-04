module

public import PaperLib.ModelTheory.ContinuousLogic.MetricStabilityGrothend.ContinuousMetricTypes
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Grothendieck's Double-Limit Stability and Definable Types in Continuous Logic

Develops local stability and definable type theory for continuous first-order logic directly on the
canonical bounded complete continuous-logic carriers from `ModelTheory.AECContinuousRobinson` and
`ContinuousMetricTypes`:
1. Local stability (`IsContinuousEpsilonStable`, `IsContinuousStableFormula`), double-limit
   commutation (`HasDoubleLimitCommutation`), Grothendieck's double-limit equivalence
   (`grothendieckDoubleLimit_continuousStable_iff`), and the weak-compactness bridge in `C(Z, ℝ)`
   (`doubleLimitCommutation_of_isCompact_toWeakSpace_continuousMap`).
2. Reflexive weak-compact definability of `φ`-types via Eberlein–Šmulian and Mazur's lemma
   (`reflexiveWeakCompact_doubleLimit_definableType`), instantiated on the canonical rescaled
   closed unit ball `AECContinuousRobinson.HilbertUnitBall` (`innerProdFormula`,
   `hilbertBallTheory`, `stableContinuousFormula_definableType_hilbert`,
   `hilbertBall_nonvacuous_real`), together with an unstable counterexample witness on `(ℕ, <)`
   (`DiscreteNat`, `orderSig`, `orderFormula`, `unstableFormula_discreteNat_order_witness`).
All results are proved under standard Lean axioms.
-/

open Filter Topology
open ModelTheory.AECContinuousRobinson

namespace ModelTheory.GrothendieckKeislerVaught

universe u v w m

public section

/-! ### 1. Local Stability and Grothendieck's Double-Limit Theorem -/

/-- A partitioned formula `φ(x, y)` in `k + l` variables is `ε`-stable in `T` if no complete
bounded metric model of `T` contains sequences separating `φ(a_i, b_j)` by at least `ε` across
`i < j` versus `j < i`. -/
def IsContinuousEpsilonStable {L : ContinuousSignature.{u, v}} {k l : ℕ}
    (T : ContinuousTheory L) (φ : ContinuousFormula L (k + l)) (ε : ℝ) : Prop :=
  ¬ ∃ (M : Type (max u v m)) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
      (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M)
      (a : ℕ → Fin k → M) (b : ℕ → Fin l → M) (r s : ℝ),
      ModelsTheory (L := L) M T ∧ r + ε ≤ s ∧
      (((∀ i j, i < j → evalFormula (M := M) φ (Fin.append (a i) (b j)) ≤ r) ∧
        (∀ i j, j < i → s ≤ evalFormula (M := M) φ (Fin.append (a i) (b j)))) ∨
       ((∀ i j, i < j → s ≤ evalFormula (M := M) φ (Fin.append (a i) (b j))) ∧
        (∀ i j, j < i → evalFormula (M := M) φ (Fin.append (a i) (b j)) ≤ r)))

theorem isContinuousEpsilonStable_def {L : ContinuousSignature.{u, v}} {k l : ℕ}
    (T : ContinuousTheory L) (φ : ContinuousFormula L (k + l)) (ε : ℝ) :
    IsContinuousEpsilonStable.{u, v, m} T φ ε =
      (¬ ∃ (M : Type (max u v m)) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
          (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M)
          (a : ℕ → Fin k → M) (b : ℕ → Fin l → M) (r s : ℝ),
          ModelsTheory (L := L) M T ∧ r + ε ≤ s ∧
          (((∀ i j, i < j → evalFormula (M := M) φ (Fin.append (a i) (b j)) ≤ r) ∧
            (∀ i j, j < i → s ≤ evalFormula (M := M) φ (Fin.append (a i) (b j)))) ∨
           ((∀ i j, i < j → s ≤ evalFormula (M := M) φ (Fin.append (a i) (b j))) ∧
            (∀ i j, j < i → evalFormula (M := M) φ (Fin.append (a i) (b j)) ≤ r)))) := by rfl

theorem isContinuousEpsilonStable_iff {L : ContinuousSignature.{u, v}} {k l : ℕ}
    (T : ContinuousTheory L) (φ : ContinuousFormula L (k + l)) (ε : ℝ) :
    IsContinuousEpsilonStable.{u, v, m} T φ ε ↔
      (¬ ∃ (M : Type (max u v m)) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : Nonempty M)
          (_ : IsBoundedMetricOne M) (_ : BoundedMetricStructure L M)
          (a : ℕ → Fin k → M) (b : ℕ → Fin l → M) (r s : ℝ),
          ModelsTheory (L := L) M T ∧ r + ε ≤ s ∧
          (((∀ i j, i < j → evalFormula (M := M) φ (Fin.append (a i) (b j)) ≤ r) ∧
            (∀ i j, j < i → s ≤ evalFormula (M := M) φ (Fin.append (a i) (b j)))) ∨
           ((∀ i j, i < j → s ≤ evalFormula (M := M) φ (Fin.append (a i) (b j))) ∧
            (∀ i j, j < i → evalFormula (M := M) φ (Fin.append (a i) (b j)) ≤ r)))) := Iff.rfl

/-- A partitioned formula `φ` is stable in `T` if it is `ε`-stable for all `ε > 0`. -/
def IsContinuousStableFormula {L : ContinuousSignature.{u, v}} {k l : ℕ}
    (T : ContinuousTheory L) (φ : ContinuousFormula L (k + l)) : Prop :=
  ∀ ε > (0 : ℝ), IsContinuousEpsilonStable.{u, v, m} T φ ε

theorem isContinuousStableFormula_def {L : ContinuousSignature.{u, v}} {k l : ℕ}
    (T : ContinuousTheory L) (φ : ContinuousFormula L (k + l)) :
    IsContinuousStableFormula.{u, v, m} T φ =
      ∀ ε > (0 : ℝ), IsContinuousEpsilonStable.{u, v, m} T φ ε := by rfl

theorem isContinuousStableFormula_iff {L : ContinuousSignature.{u, v}} {k l : ℕ}
    (T : ContinuousTheory L) (φ : ContinuousFormula L (k + l)) :
    IsContinuousStableFormula.{u, v, m} T φ ↔
      ∀ ε > (0 : ℝ), IsContinuousEpsilonStable.{u, v, m} T φ ε := Iff.rfl

/-- Grothendieck's double-limit commutation property for a partitioned formula `φ` in `T`. -/
def HasDoubleLimitCommutation {L : ContinuousSignature.{u, v}} {k l : ℕ}
    (T : ContinuousTheory L) (φ : ContinuousFormula L (k + l)) : Prop :=
  ∀ (M : Type (max u v m)) [MetricSpace M] [CompleteSpace M] [Nonempty M]
    [IsBoundedMetricOne M] [BoundedMetricStructure L M],
    ModelsTheory (L := L) M T →
    ∀ (a : ℕ → Fin k → M) (b : ℕ → Fin l → M) (rowLim colLim : ℕ → ℝ) (L₁ L₂ : ℝ),
      (∀ i, Tendsto (fun j ↦ evalFormula (M := M) φ (Fin.append (a i) (b j)))
        atTop (𝓝 (rowLim i))) → Tendsto rowLim atTop (𝓝 L₁) →
      (∀ j, Tendsto (fun i ↦ evalFormula (M := M) φ (Fin.append (a i) (b j)))
        atTop (𝓝 (colLim j))) → Tendsto colLim atTop (𝓝 L₂) → L₁ = L₂

theorem hasDoubleLimitCommutation_def {L : ContinuousSignature.{u, v}} {k l : ℕ}
    (T : ContinuousTheory L) (φ : ContinuousFormula L (k + l)) :
    HasDoubleLimitCommutation.{u, v, m} T φ =
      ∀ (M : Type (max u v m)) [MetricSpace M] [CompleteSpace M] [Nonempty M]
        [IsBoundedMetricOne M] [BoundedMetricStructure L M],
        ModelsTheory (L := L) M T →
        ∀ (a : ℕ → Fin k → M) (b : ℕ → Fin l → M) (rowLim colLim : ℕ → ℝ) (L₁ L₂ : ℝ),
          (∀ i, Tendsto (fun j ↦ evalFormula (M := M) φ (Fin.append (a i) (b j)))
            atTop (𝓝 (rowLim i))) → Tendsto rowLim atTop (𝓝 L₁) →
          (∀ j, Tendsto (fun i ↦ evalFormula (M := M) φ (Fin.append (a i) (b j)))
            atTop (𝓝 (colLim j))) → Tendsto colLim atTop (𝓝 L₂) → L₁ = L₂ := by rfl

theorem hasDoubleLimitCommutation_iff {L : ContinuousSignature.{u, v}} {k l : ℕ}
    (T : ContinuousTheory L) (φ : ContinuousFormula L (k + l)) :
    HasDoubleLimitCommutation.{u, v, m} T φ ↔
      ∀ (M : Type (max u v m)) [MetricSpace M] [CompleteSpace M] [Nonempty M]
        [IsBoundedMetricOne M] [BoundedMetricStructure L M],
        ModelsTheory (L := L) M T →
        ∀ (a : ℕ → Fin k → M) (b : ℕ → Fin l → M) (rowLim colLim : ℕ → ℝ) (L₁ L₂ : ℝ),
          (∀ i, Tendsto (fun j ↦ evalFormula (M := M) φ (Fin.append (a i) (b j)))
            atTop (𝓝 (rowLim i))) → Tendsto rowLim atTop (𝓝 L₁) →
          (∀ j, Tendsto (fun i ↦ evalFormula (M := M) φ (Fin.append (a i) (b j)))
            atTop (𝓝 (colLim j))) → Tendsto colLim atTop (𝓝 L₂) → L₁ = L₂ := Iff.rfl

private noncomputable def unitSubseq (g : ℕ → Set.Icc (0 : ℝ) 1) :
    {p : (ℕ → ℕ) × Set.Icc (0 : ℝ) 1 // StrictMono p.1 ∧ Tendsto (g ∘ p.1) atTop (𝓝 p.2)} :=
  let _ : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let h := isCompact_univ.tendsto_subseq (x := g) (fun _ ↦ Set.mem_univ _)
  let h2 := Classical.choose_spec h
  ⟨(Classical.choose h2.2, Classical.choose h), (Classical.choose_spec h2.2).1,
    (Classical.choose_spec h2.2).2⟩

private noncomputable def diagStep (f : ℕ → ℕ → Set.Icc (0 : ℝ) 1) :
    ℕ → (ℕ → ℕ) × Set.Icc (0 : ℝ) 1
  | 0 => (unitSubseq (f 0)).1
  | k + 1 =>
    let prev := diagStep f k
    let nxt := (unitSubseq (fun j ↦ f (k + 1) (prev.1 j))).1
    (prev.1 ∘ nxt.1, nxt.2)

private lemma exists_diag_subseq_Icc (f : ℕ → ℕ → Set.Icc (0 : ℝ) 1) :
    ∃ (σ : ℕ → ℕ) (lim : ℕ → ℝ), StrictMono σ ∧
      ∀ i, Tendsto (fun j ↦ (f i (σ j) : ℝ)) atTop (𝓝 (lim i)) := by
  have hmono : ∀ k, StrictMono (diagStep f k).1 := fun k ↦ by
    induction k with
    | zero => exact (unitSubseq (f 0)).2.1
    | succ k ih => exact ih.comp (unitSubseq (fun j ↦ f (k + 1) ((diagStep f k).1 j))).2.1
  have hlim : ∀ k, Tendsto (fun j ↦ (f k ((diagStep f k).1 j) : ℝ)) atTop
      (𝓝 ((diagStep f k).2 : ℝ)) := fun k ↦ by
    rcases k with _ | n
    · exact continuous_subtype_val.continuousAt.tendsto.comp (unitSubseq (f 0)).2.2
    · exact continuous_subtype_val.continuousAt.tendsto.comp
        (unitSubseq (fun j ↦ f (n + 1) ((diagStep f n).1 j))).2.2
  have hfac : ∀ k d, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (diagStep f (k + d)).1 = (diagStep f k).1 ∘ ρ := by
    intro k d; induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨ρ, hρ, hEq⟩ := ih
      let nxt := unitSubseq (fun j ↦ f (k + d + 1) ((diagStep f (k + d)).1 j))
      exact ⟨ρ ∘ nxt.1.1, hρ.comp nxt.2.1, congrArg (· ∘ nxt.1.1) hEq⟩
  refine ⟨fun k ↦ (diagStep f k).1 k, fun i ↦ ((diagStep f i).2 : ℝ),
    strictMono_nat_of_lt_succ fun k ↦ hmono k (lt_of_lt_of_le (Nat.lt_succ_self k)
      ((unitSubseq (fun j ↦ f (k + 1) ((diagStep f k).1 j))).2.1.id_le (k + 1))), fun i ↦ ?_⟩
  rw [← tendsto_add_atTop_iff_nat i]
  have hex : ∀ d : ℕ, ∃ idx : ℕ,
      (diagStep f (i + d)).1 (i + d) = (diagStep f i).1 idx ∧ d + i ≤ idx := fun d ↦ by
    obtain ⟨ρ, hρ, hEq⟩ := hfac i d
    exact ⟨ρ (i + d), congrFun hEq (i + d), by rw [Nat.add_comm]; exact hρ.id_le (i + d)⟩
  choose idx hidx hge using hex
  simpa only [Function.comp_def, ← hidx, Nat.add_comm] using
    (hlim i).comp (tendsto_atTop_mono hge ((tendsto_add_atTop_iff_nat i).mpr tendsto_id))

private def interleavePair (p q : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, p 0 + 1)
  | k + 1 => let m := q (interleavePair p q k).2 + 1; (m, p m + 1)

private lemma exists_interleaved_subseq {p q : ℕ → ℕ} (hp : StrictMono p) (hq : StrictMono q) :
    ∃ μ ν : ℕ → ℕ, StrictMono μ ∧ StrictMono ν ∧
      (∀ i j, i < j → p (μ i) < q (ν j)) ∧ (∀ i j, j < i → q (ν j) < p (μ i)) := by
  let μ := fun k ↦ (interleavePair p q k).1; let ν := fun k ↦ (interleavePair p q k).2
  have h1 : ∀ k, p (μ k) < q (ν k) := fun k ↦ by
    cases k <;> exact lt_of_lt_of_le (Nat.lt_succ_self _) (hq.id_le _)
  have h2 : ∀ k, q (ν k) < p (μ (k + 1)) := fun k ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (hp.id_le _)
  have hμ : StrictMono μ := strictMono_nat_of_lt_succ fun k ↦
    lt_trans (lt_of_le_of_lt (hp.id_le (μ k)) (h1 k)) (Nat.lt_succ_self _)
  have hν : StrictMono ν := strictMono_nat_of_lt_succ fun k ↦
    lt_trans (lt_of_le_of_lt (hq.id_le (ν k)) (h2 k)) (Nat.lt_succ_self _)
  exact ⟨μ, ν, hμ, hν, fun i j hij ↦ lt_trans (h1 i) (hq (hν hij)),
    fun i j hji ↦ lt_of_lt_of_le (h2 j) ((hp.comp hμ).monotone (Nat.succ_le_of_lt hji))⟩

private lemma eventually_all_list {α β : Type*} {l : Filter β} {P : α → β → Prop} :
    ∀ (xs : List α), (∀ x ∈ xs, ∀ᶠ b in l, P x b) → ∀ᶠ b in l, ∀ x ∈ xs, P x b
  | [], _ => Filter.Eventually.of_forall fun _ _ h ↦ by simp at h
  | x :: xs, h => ((h x (by simp)).and (eventually_all_list xs fun y hy ↦ h y (by simp [hy]))).mono
      fun _ ⟨hx, hxs⟩ y hy ↦ (List.mem_cons.mp hy).elim (fun e ↦ e ▸ hx) (hxs y)

private noncomputable def buildOrderList {P : List (ℕ × ℕ) → Prop}
    (h0 : P []) (hstep : ∀ l, P l → ∃ mn, P (l ++ [mn])) : (k : ℕ) →
      {l : List (ℕ × ℕ) // l.length = k ∧ P l}
  | 0 => ⟨[], rfl, h0⟩
  | k + 1 => let prev := buildOrderList h0 hstep k
      ⟨prev.1 ++ [Classical.choose (hstep prev.1 prev.2.2)], by simp [prev.2.1],
        Classical.choose_spec (hstep prev.1 prev.2.2)⟩

private lemma exists_order_subseq_of_lt {g : ℕ → ℕ → ℝ} {rowLim colLim : ℕ → ℝ} {L₁ L₂ : ℝ}
    (hrow : ∀ i, Tendsto (fun j ↦ g i j) atTop (𝓝 (rowLim i))) (hL₁ : Tendsto rowLim atTop (𝓝 L₁))
    (hcol : ∀ j, Tendsto (fun i ↦ g i j) atTop (𝓝 (colLim j))) (hL₂ : Tendsto colLim atTop (𝓝 L₂))
    (hlt : L₁ < L₂) :
    ∃ (μ ν : ℕ → ℕ), (∀ i j, i < j → g (μ i) (ν j) ≤ L₁ + (L₂ - L₁) / 3) ∧
      (∀ i j, j < i → L₂ - (L₂ - L₁) / 3 ≤ g (μ i) (ν j)) := by
  let ε := (L₂ - L₁) / 3; have hε : 0 < ε := by dsimp [ε]; linarith
  let Good (l : List (ℕ × ℕ)) : Prop :=
    (∀ p ∈ l, rowLim p.1 < L₁ + ε / 2 ∧ L₂ - ε / 2 < colLim p.2) ∧
    ∀ i j (hi : i < l.length) (hj : j < l.length),
      (i < j → g l[i].1 l[j].2 ≤ L₁ + ε) ∧ (j < i → L₂ - ε ≤ g l[i].1 l[j].2)
  have hstep : ∀ l, Good l → ∃ mn, Good (l ++ [mn]) := fun l ⟨hlim, hord⟩ ↦ by
    obtain ⟨m, hm1, hm2⟩ := ((hL₁.eventually (Iio_mem_nhds (by linarith : L₁ < L₁ + ε / 2))).and
      (eventually_all_list l fun p hp ↦ ((hcol p.2).eventually
        (Ioi_mem_nhds (by linarith [(hlim p hp).2] : L₂ - ε < colLim p.2))).mono
        fun _ h ↦ h.le)).exists
    obtain ⟨n, hn1, hn2⟩ := ((hL₂.eventually (Ioi_mem_nhds (by linarith : L₂ - ε / 2 < L₂))).and
      (eventually_all_list l fun p hp ↦ ((hrow p.1).eventually
        (Iio_mem_nhds (by linarith [(hlim p hp).1] : rowLim p.1 < L₁ + ε))).mono
        fun _ h ↦ h.le)).exists
    refine ⟨(m, n), fun p hp ↦ (List.mem_append.mp hp).elim (hlim p) fun hp2 ↦ by
      simp only [List.mem_singleton] at hp2; subst hp2; exact ⟨hm1, hn1⟩, fun i j hi hj ↦ ?_⟩
    simp only [List.length_append, List.length_singleton] at hi hj
    by_cases hi' : i < l.length <;> by_cases hj' : j < l.length
    · rw [List.getElem_append_left hi', List.getElem_append_left hj']; exact hord i j hi' hj'
    · have : j = l.length := by omega
      subst this; rw [List.getElem_append_left hi', List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_singleton]
      exact ⟨fun _ ↦ hn2 _ (List.getElem_mem hi'), fun hji ↦ absurd hji (by omega)⟩
    · have : i = l.length := by omega
      subst this; rw [List.getElem_append_right le_rfl, List.getElem_append_left hj']
      simp only [Nat.sub_self, List.getElem_singleton]
      exact ⟨fun hij ↦ absurd hij (by omega), fun _ ↦ hm2 _ (List.getElem_mem hj')⟩
    · exact ⟨fun hij ↦ absurd hij (by omega), fun hji ↦ absurd hji (by omega)⟩
  let seq := buildOrderList (⟨fun _ h ↦ by simp at h, fun _ _ hi _ ↦ by simp at hi⟩ : Good []) hstep
  have hpref : ∀ {k l}, k ≤ l → (seq k).1 <+: (seq l).1 := fun hkl ↦ by
    induction hkl with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (List.prefix_append _ _)
  let elem (k : ℕ) := (seq (k + 1)).1[k]'(by rw [(seq (k + 1)).2.1]; exact Nat.lt_succ_self k)
  refine ⟨fun k ↦ (elem k).1, fun k ↦ (elem k).2, fun i j hij ↦ ?_, fun i j hji ↦ ?_⟩
  · have h1 : elem i = (seq (j + 1)).1[i]'(by rw [(seq (j + 1)).2.1]; omega) :=
      (hpref (by omega : i + 1 ≤ j + 1)).getElem _
    dsimp only; rw [h1]
    exact ((seq (j + 1)).2.2.2 i j (by rw [(seq (j + 1)).2.1]; omega)
      (by rw [(seq (j + 1)).2.1]; omega)).1 hij
  · have h2 : elem j = (seq (i + 1)).1[j]'(by rw [(seq (i + 1)).2.1]; omega) :=
      (hpref (by omega : j + 1 ≤ i + 1)).getElem _
    dsimp only; rw [h2]
    exact ((seq (i + 1)).2.2.2 i j (by rw [(seq (i + 1)).2.1]; omega)
      (by rw [(seq (i + 1)).2.1]; omega)).2 hji

/-- Grothendieck's double-limit theorem for continuous logic: a partitioned formula `φ(x, y)` is
stable in `T` iff iterated limits of `φ(a_i, b_j)` commute in every complete bounded model of
`T`. -/
theorem grothendieckDoubleLimit_continuousStable_iff {L : ContinuousSignature.{u, v}} {k l : ℕ}
    {T : ContinuousTheory L} (φ : ContinuousFormula L (k + l)) :
    IsContinuousStableFormula.{u, v, m} T φ ↔
      HasDoubleLimitCommutation.{u, v, m} T φ := by
  have _ : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  constructor
  · intro hstab M _ _ _ _ _ hmod a b rowLim colLim L₁ L₂ hrow hL₁ hcol hL₂
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨μ, ν, h1, h2⟩ := exists_order_subseq_of_lt hrow hL₁ hcol hL₂ hlt
      exact hstab ((L₂ - L₁) / 3) (by linarith) ⟨M, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, fun i ↦ a (μ i), fun j ↦ b (ν j),
        L₁ + (L₂ - L₁) / 3, L₂ - (L₂ - L₁) / 3, hmod, by linarith, Or.inl ⟨h1, h2⟩⟩
    · obtain ⟨μ, ν, h1, h2⟩ := exists_order_subseq_of_lt (fun i ↦ (hrow i).neg) hL₁.neg
        (fun j ↦ (hcol j).neg) hL₂.neg (by linarith)
      exact hstab ((L₁ - L₂) / 3) (by linarith) ⟨M, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, fun i ↦ a (μ i), fun j ↦ b (ν j),
        L₂ + (L₁ - L₂) / 3, L₁ - (L₁ - L₂) / 3, hmod, by linarith,
        Or.inr ⟨fun i j hij ↦ by linarith [h1 i j hij], fun i j hji ↦ by linarith [h2 i j hji]⟩⟩
  · intro hcomm ε hε ⟨M, hM, hcs, hne, hbd, hstr, a, b, r, s, hmod, hrs, hbranch⟩
    let _ := hM; let _ := hcs; let _ := hne; let _ := hbd; let _ := hstr
    obtain ⟨σ₁, rowL, hσ₁, hrowL⟩ := exists_diag_subseq_Icc
      (fun i j ↦ ⟨evalFormula (M := M) φ (Fin.append (a i) (b j)), evalFormula_mem_Icc φ _⟩)
    obtain ⟨τ₁, colL, hτ₁, hcolL⟩ := exists_diag_subseq_Icc
      (fun j i ↦ ⟨evalFormula (M := M) φ (Fin.append (a i) (b (σ₁ j))), evalFormula_mem_Icc φ _⟩)
    have hmem : ∀ (f : ℕ → ℝ) (_ : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) {x : ℝ},
        Tendsto f atTop (𝓝 x) → x ∈ Set.Icc (0 : ℝ) 1 := fun f hf _ hlim ↦
      ⟨ge_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ (hf n).1),
       le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ (hf n).2)⟩
    obtain ⟨L₁, _, τ₂, hτ₂, hL₁⟩ := isCompact_univ.tendsto_subseq
      (x := fun n ↦ (⟨rowL (τ₁ n), hmem _ (fun j ↦ evalFormula_mem_Icc φ _) (hrowL (τ₁ n))⟩ :
        Set.Icc (0 : ℝ) 1)) (fun _ ↦ Set.mem_univ _)
    obtain ⟨L₂, _, σ₂, hσ₂, hL₂⟩ := isCompact_univ.tendsto_subseq
      (x := fun n ↦ (⟨colL n, hmem _ (fun i ↦ evalFormula_mem_Icc φ _) (hcolL n)⟩ :
        Set.Icc (0 : ℝ) 1)) (fun _ ↦ Set.mem_univ _)
    obtain ⟨μ, ν, hμ, hν, hlt_ij, hlt_ji⟩ := exists_interleaved_subseq (hτ₁.comp hτ₂) (hσ₁.comp hσ₂)
    let p := fun i ↦ τ₁ (τ₂ (μ i)); let q := fun j ↦ σ₁ (σ₂ (ν j))
    have hrow_sub : ∀ i, Tendsto (fun j ↦ evalFormula (M := M) φ (Fin.append (a (p i)) (b (q j))))
        atTop (𝓝 (rowL (p i))) := fun i ↦ (hrowL (p i)).comp (hσ₂.comp hν).tendsto_atTop
    have hcol_sub : ∀ j, Tendsto (fun i ↦ evalFormula (M := M) φ (Fin.append (a (p i)) (b (q j))))
        atTop (𝓝 (colL (σ₂ (ν j)))) :=
      fun j ↦ (hcolL (σ₂ (ν j))).comp (hτ₂.comp hμ).tendsto_atTop
    have hL₁_sub : Tendsto (fun i ↦ rowL (p i)) atTop (𝓝 (L₁ : ℝ)) :=
      (continuous_subtype_val.continuousAt.tendsto.comp hL₁).comp hμ.tendsto_atTop
    have hL₂_sub : Tendsto (fun j ↦ colL (σ₂ (ν j))) atTop (𝓝 (L₂ : ℝ)) :=
      (continuous_subtype_val.continuousAt.tendsto.comp hL₂).comp hν.tendsto_atTop
    have heq := hcomm M hmod (fun i ↦ a (p i)) (fun j ↦ b (q j)) _ _ _ _
      hrow_sub hL₁_sub hcol_sub hL₂_sub
    rcases hbranch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := le_of_tendsto hL₁_sub (Filter.Eventually.of_forall fun i ↦ le_of_tendsto (hrow_sub i)
        (Filter.eventually_atTop.mpr ⟨i + 1, fun j hj ↦ h1 (p i) (q j) (hlt_ij i j hj)⟩))
      have := ge_of_tendsto hL₂_sub (Filter.Eventually.of_forall fun j ↦ ge_of_tendsto (hcol_sub j)
        (Filter.eventually_atTop.mpr ⟨j + 1, fun i hi ↦ h2 (p i) (q j) (hlt_ji i j hi)⟩)); linarith
    · have := ge_of_tendsto hL₁_sub (Filter.Eventually.of_forall fun i ↦ ge_of_tendsto (hrow_sub i)
        (Filter.eventually_atTop.mpr ⟨i + 1, fun j hj ↦ h1 (p i) (q j) (hlt_ij i j hj)⟩))
      have := le_of_tendsto hL₂_sub (Filter.Eventually.of_forall fun j ↦ le_of_tendsto (hcol_sub j)
        (Filter.eventually_atTop.mpr ⟨j + 1, fun i hi ↦ h2 (p i) (q j) (hlt_ji i j hi)⟩)); linarith

/-- Weak compactness in `C(Z, ℝ)` (for compact `Z`) implies norm boundedness,
weak sequential compactness via Eberlein–Šmulian, and double-limit commutation for evaluation. -/
theorem doubleLimitCommutation_of_isCompact_toWeakSpace_continuousMap
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    {K : Set C(Z, ℝ)} (hK : IsCompact (toWeakSpace ℝ C(Z, ℝ) '' K)) :
    Bornology.IsBounded K ∧ IsSeqCompact (toWeakSpace ℝ C(Z, ℝ) '' K) ∧
    ∀ (f : ℕ → C(Z, ℝ)) (_ : ∀ i, f i ∈ K) (z : ℕ → Z) (rowLim colLim : ℕ → ℝ) (L₁ L₂ : ℝ),
      (∀ i, Tendsto (fun j ↦ f i (z j)) atTop (𝓝 (rowLim i))) → Tendsto rowLim atTop (𝓝 L₁) →
      (∀ j, Tendsto (fun i ↦ f i (z j)) atTop (𝓝 (colLim j))) → Tendsto colLim atTop (𝓝 L₂) →
      L₁ = L₂ := by
  have hseq := TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp hK
  refine ⟨hK.isBounded_toWeakSpace_preimage.subset fun x hx ↦ ⟨x, hx, rfl⟩, hseq,
    fun f hf z rowLim colLim L₁ L₂ hrow hL₁ hcol hL₂ ↦ ?_⟩
  obtain ⟨_, ⟨g, _, rfl⟩, σ, hσ, hlim⟩ := hseq fun i ↦ ⟨f i, hf i, rfl⟩
  have hpt : ∀ x : Z, Tendsto (fun i ↦ f (σ i) x) atTop (𝓝 (g x)) := fun x ↦
    (WeakBilin.eval_continuous (topDualPairing ℝ C(Z, ℝ)).flip
      (ContinuousMap.evalCLM ℝ x)).continuousAt.tendsto.comp hlim
  obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_clusterPt (f := Filter.map z atTop)
    (Filter.le_principal_iff.mpr (by simp))
  have hmap_eq : ∀ (h : C(Z, ℝ)) (L : ℝ), Tendsto (fun j ↦ h (z j)) atTop (𝓝 L) → h z₀ = L :=
    fun h L hL ↦ by
      let _ : (𝓝 (h z₀) ⊓ Filter.map (fun j ↦ h (z j)) atTop).NeBot :=
        hz₀.map h.continuous.continuousAt tendsto_map
      exact tendsto_nhds_unique (f := id) (l := 𝓝 (h z₀) ⊓ Filter.map (fun j ↦ h (z j)) atTop)
        (tendsto_id.mono_left inf_le_left) (inf_le_right.trans hL)
  have hgz : ∀ j, g (z j) = colLim j := fun j ↦
    tendsto_nhds_unique (hpt (z j)) ((hcol j).comp hσ.tendsto_atTop)
  have hgz₀ : g z₀ = L₂ := hmap_eq g L₂ (by simpa only [hgz] using hL₂)
  have hfz₀ : ∀ i, f i z₀ = rowLim i := fun i ↦ hmap_eq (f i) (rowLim i) (hrow i)
  exact tendsto_nhds_unique (hL₁.comp hσ.tendsto_atTop)
    (by simpa only [Function.comp_def, hfz₀, hgz₀] using hpt z₀)

/-! ### 2. Reflexive Weak-Compact Definability, Hilbert Ball Stability, and Unstable Witness -/

/-- For a reflexive real Banach space `E` and closed convex bounded sets `K ⊆ E` and
`L ⊆ StrongDual ℝ E`: `K` is weakly compact and weakly sequentially compact, evaluation satisfies
double-limit commutation on `K × L`, and every `φ`-type in the weak closure of `A ⊆ K` is
uniformly approximated on `L` by finite convex combinations from `A`. -/
theorem reflexiveWeakCompact_doubleLimit_definableType
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {K : Set E} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_bdd : Bornology.IsBounded K)
    {L : Set (StrongDual ℝ E)} (hL_closed : IsClosed L) (hL_conv : Convex ℝ L)
    (hL_bdd : Bornology.IsBounded L) :
    IsCompact (toWeakSpace ℝ E '' K) ∧ IsSeqCompact (toWeakSpace ℝ E '' K) ∧
    (∀ (x : ℕ → E) (_ : ∀ i, x i ∈ K) (ℓ : ℕ → StrongDual ℝ E) (_ : ∀ j, ℓ j ∈ L)
        (rowLim colLim : ℕ → ℝ) (L₁ L₂ : ℝ),
      (∀ i, Tendsto (fun j ↦ ℓ j (x i)) atTop (𝓝 (rowLim i))) → Tendsto rowLim atTop (𝓝 L₁) →
      (∀ j, Tendsto (fun i ↦ ℓ j (x i)) atTop (𝓝 (colLim j))) → Tendsto colLim atTop (𝓝 L₂) →
      L₁ = L₂) ∧
    (∀ (A : Set E), A ⊆ K → ∀ x₀ : E,
      toWeakSpace ℝ E x₀ ∈ closure (toWeakSpace ℝ E '' A) →
      ∃ (u : ℕ → E) (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
        (∀ i, u i ∈ A) ∧ (∀ n i, i ∈ s n → 0 ≤ w n i) ∧ (∀ n, ∑ i ∈ s n, w n i = 1) ∧
        ∀ ε > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ ℓ ∈ L,
          |(∑ i ∈ s n, w n i * ℓ (u (n + i))) - ℓ x₀| < ε) := by
  have hK_cpt := TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
    hRefl hK_closed hK_conv hK_bdd
  have hK_seq := TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp hK_cpt
  have hL_seq := TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp
    (TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      (TauCeti.surjective_inclusionInDoubleDual_strongDual hRefl) hL_closed hL_conv hL_bdd)
  refine ⟨hK_cpt, hK_seq, fun x hx ℓ hℓ rowLim colLim L₁ L₂ hrow hL₁ hcol hL₂ ↦ ?_,
    fun A hAK x₀ hx₀ ↦ ?_⟩
  · obtain ⟨_, ⟨x₀, _, rfl⟩, σ, hσ, hx_lim⟩ := hK_seq fun i ↦ ⟨x i, hx i, rfl⟩
    obtain ⟨_, ⟨ℓ₀, _, rfl⟩, τ, hτ, hℓ_lim⟩ := hL_seq fun j ↦ ⟨ℓ j, hℓ j, rfl⟩
    have hx_ev : ∀ φ : StrongDual ℝ E, Tendsto (fun i ↦ φ (x (σ i))) atTop (𝓝 (φ x₀)) := fun φ ↦
      (WeakBilin.eval_continuous (topDualPairing ℝ E).flip φ).continuousAt.tendsto.comp hx_lim
    have hℓ_ev : ∀ v : E, Tendsto (fun j ↦ ℓ (τ j) v) atTop (𝓝 (ℓ₀ v)) := fun v ↦
      (WeakBilin.eval_continuous (topDualPairing ℝ (StrongDual ℝ E)).flip
        (NormedSpace.inclusionInDoubleDual ℝ E v)).continuousAt.tendsto.comp hℓ_lim
    have hrow_eq : ∀ i, rowLim (σ i) = ℓ₀ (x (σ i)) := fun i ↦
      tendsto_nhds_unique ((hrow (σ i)).comp hτ.tendsto_atTop) (hℓ_ev (x (σ i)))
    have hcol_eq : ∀ j, colLim (τ j) = ℓ (τ j) x₀ := fun j ↦
      tendsto_nhds_unique ((hcol (τ j)).comp hσ.tendsto_atTop) (hx_ev (ℓ (τ j)))
    exact (tendsto_nhds_unique (hL₁.comp hσ.tendsto_atTop)
      (by simpa only [Function.comp_def, hrow_eq] using hx_ev ℓ₀)).trans
      (tendsto_nhds_unique (hL₂.comp hτ.tendsto_atTop)
        (by simpa only [Function.comp_def, hcol_eq] using hℓ_ev x₀)).symm
  · obtain ⟨u, huA, hu_lim⟩ :=
      (TauCeti.mem_closure_toWeakSpace_iff_exists_seq_tendsto_of_subset_isCompact hAK hK_cpt).mp hx₀
    obtain ⟨s, w, hw_nn, hw_sum, hnorm⟩ := TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hu_lim
    obtain ⟨R, hR⟩ := hL_bdd.subset_closedBall (0 : StrongDual ℝ E)
    let R' := max R 1; have hR'_pos : 0 < R' := lt_of_lt_of_le one_pos (le_max_right R 1)
    refine ⟨u, s, w, huA, hw_nn, hw_sum, fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm) (ε / R') (div_pos hε hR'_pos)
    refine ⟨N, fun n hn ℓ hℓ ↦ ?_⟩
    have hℓ_norm : ‖ℓ‖ ≤ R' :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hℓ : ‖ℓ‖ ≤
        R).trans (le_max_left R 1)
    have hlin : (∑ i ∈ s n, w n i * ℓ (u (n + i))) - ℓ x₀ =
        ℓ ((∑ i ∈ s n, w n i • u (n + i)) - x₀) := by
      rw [map_sub, map_sum]; simp [map_smul, smul_eq_mul]
    rw [hlin, ← Real.norm_eq_abs]
    calc ‖ℓ ((∑ i ∈ s n, w n i • u (n + i)) - x₀)‖
        ≤ ‖ℓ‖ * ‖(∑ i ∈ s n, w n i • u (n + i)) - x₀‖ := ℓ.le_opNorm _
      _ ≤ R' * dist (∑ i ∈ s n, w n i • u (n + i)) x₀ := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right hℓ_norm (norm_nonneg _)
      _ < R' * (ε / R') := mul_lt_mul_of_pos_left (hN n hn) hR'_pos
      _ = ε := mul_div_cancel₀ ε hR'_pos.ne'

/-- The binary inner-product formula `φ(x, y) = (⟪x, y⟫ + 1) / 2` in `hilbertUnitBallSignature`. -/
@[expose] def innerProdFormula : ContinuousFormula hilbertUnitBallSignature (1 + 1) :=
  .pred HilbertUnitBallPred.innerProd ![.var ⟨0, by omega⟩, .var ⟨1, by omega⟩]

section HilbertSection

private lemma fin_append_singleton_zero {α : Type*} (x y : α) :
    Fin.append ![x] ![y] (0 : Fin (1 + 1)) = x :=
  Fin.append_left ![x] ![y] (0 : Fin 1)

private lemma fin_append_singleton_one {α : Type*} (x y : α) :
    Fin.append ![x] ![y] (1 : Fin (1 + 1)) = y :=
  Fin.append_right ![x] ![y] (0 : Fin 1)

@[simp] theorem eval_innerProdFormula {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x y : HilbertUnitBall H) :
    evalFormula (M := HilbertUnitBall H) innerProdFormula (Fin.append ![x] ![y]) =
      (inner ℝ (x.val : H) (y.val : H) + 1) / 2 := by
  have h1 := evalFormula_pred (L := hilbertUnitBallSignature) (M := HilbertUnitBall H)
    (P := HilbertUnitBallPred.innerProd) ![.var ⟨0, by omega⟩, .var ⟨1, by omega⟩]
    (Fin.append ![x] ![y])
  rw [innerProdFormula, h1, hilbertUnitBall_predMap_innerProd]
  simp [fin_append_singleton_zero, fin_append_singleton_one]

/-- The complete continuous theory of the canonical rescaled unit ball `HilbertUnitBall H`. -/
noncomputable abbrev hilbertBallTheory (H : Type w) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : ContinuousTheory hilbertUnitBallSignature :=
  completeTheory (L := hilbertUnitBallSignature) (HilbertUnitBall H)

private lemma inner_unitBall_mem_Icc {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : HilbertUnitBall H) :
    (inner ℝ (x.val : H) (y.val : H) + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hcs := abs_le.mp ((abs_real_inner_le_norm (x.val : H) (y.val : H)).trans
    ((mul_le_mul_of_nonneg_right x.norm_le_one (norm_nonneg _)).trans
      (by simpa using y.norm_le_one)))
  exact ⟨by linarith [hcs.1], by linarith [hcs.2]⟩

private lemma hilbert_no_order_property_fin {H : Type w} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {r s : ℝ} (hrs : r < s) :
    ∀ (k : ℕ) (R : ℝ) (a b : Fin (3 ^ k) → H),
      (∀ i, ‖a i‖ ^ 2 ≤ R) → (∀ j, ‖b j‖ ≤ 1) →
      (∀ i j, i < j → inner ℝ (a i) (b j) ≤ r) → (∀ i j, j < i → s ≤ inner ℝ (a i) (b j)) →
      0 ≤ R - (k : ℝ) * (s - r) ^ 2 / 4
  | 0, _, a, _, ha, _, _, _ => by
    simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero]
    exact (sq_nonneg ‖a ⟨0, by simp⟩‖).trans (ha ⟨0, by simp⟩)
  | k + 1, R, a, b, ha, hb, h1, h2 => by
    have hm : ∀ i : Fin (3 ^ k), 3 * i.1 + 2 < 3 ^ (k + 1) := fun i ↦ by
      have : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      omega
    let i0 (i : Fin (3 ^ k)) : Fin (3 ^ (k + 1)) := ⟨3 * i.1, by have := hm i; omega⟩
    let i1 (i : Fin (3 ^ k)) : Fin (3 ^ (k + 1)) := ⟨3 * i.1 + 1, by have := hm i; omega⟩
    let i2 (i : Fin (3 ^ k)) : Fin (3 ^ (k + 1)) := ⟨3 * i.1 + 2, hm i⟩
    let a' : Fin (3 ^ k) → H := fun i ↦ (1 / 2 : ℝ) • (a (i0 i) + a (i2 i))
    have ha' : ∀ i, ‖a' i‖ ^ 2 ≤ R - (s - r) ^ 2 / 4 := fun i ↦ by
      let x := a (i0 i); let y := a (i2 i); let z := b (i1 i)
      have hxz : inner ℝ x z ≤ r := h1 _ _ (Fin.mk_lt_mk.mpr (by omega))
      have hyz : s ≤ inner ℝ y z := h2 _ _ (Fin.mk_lt_mk.mpr (by omega))
      have hdiff : s - r ≤ ‖y - x‖ := (by rw [inner_sub_left]; linarith : s - r ≤
        inner ℝ (y - x) z).trans ((real_inner_le_norm (y - x) z).trans
          (mul_le_of_le_one_right (norm_nonneg _) (hb _)))
      have hsq : (s - r) ^ 2 ≤ ‖y - x‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (y - x)]) hdiff
      have hpar : ‖x + y‖ ^ 2 + ‖y - x‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_sub_sq_real, real_inner_comm y x]; ring
      have hnorm : ‖a' i‖ ^ 2 = ‖x + y‖ ^ 2 / 4 := by
        change ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 = _
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
      linarith [ha (i0 i), ha (i2 i), hsq, hpar, hnorm]
    have hih := hilbert_no_order_property_fin hrs k (R - (s - r) ^ 2 / 4) a' (fun i ↦ b (i1 i))
      ha' (fun _ ↦ hb _)
      (fun i j hij ↦ by
        change inner ℝ ((1 / 2 : ℝ) • (a (i0 i) + a (i2 i))) (b (i1 j)) ≤ r
        rw [inner_smul_left, inner_add_left]; simp only [RCLike.conj_to_real]
        linarith [h1 (i0 i) (i1 j) (Fin.mk_lt_mk.mpr (by omega)),
          h1 (i2 i) (i1 j) (Fin.mk_lt_mk.mpr (by omega))])
      (fun i j hji ↦ by
        change s ≤ inner ℝ ((1 / 2 : ℝ) • (a (i0 i) + a (i2 i))) (b (i1 j))
        rw [inner_smul_left, inner_add_left]; simp only [RCLike.conj_to_real]
        linarith [h2 (i0 i) (i1 j) (Fin.mk_lt_mk.mpr (by omega)),
          h2 (i2 i) (i1 j) (Fin.mk_lt_mk.mpr (by omega))])
    push_cast; linarith

private lemma surjective_inclusionInDoubleDual_hilbert (H : Type w) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := fun Φ ↦ by
  let e : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  refine ⟨e.symm (Φ.comp e.toContinuousLinearMap), ?_⟩
  ext ℓ; let y := e.symm ℓ; change ℓ (e.symm (Φ.comp e.toContinuousLinearMap)) = Φ ℓ
  rw [← e.apply_symm_apply ℓ]
  change inner ℝ y (e.symm (Φ.comp e.toContinuousLinearMap)) = Φ (e y)
  rw [real_inner_comm]; change e (e.symm (Φ.comp e.toContinuousLinearMap)) y = Φ (e y)
  rw [e.apply_symm_apply]; rfl

private lemma hilbert_innerProd_order_sentence_pos {H : Type w} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {r s ε : ℝ} (hε : 0 < ε) (hrs : r + ε ≤ s) :
    ∃ N : ℕ, ∀ (M : Type w) [MetricSpace M] [CompleteSpace M] [Nonempty M]
      [IsBoundedMetricOne M] [BoundedMetricStructure hilbertUnitBallSignature M],
      ModelsTheory (L := hilbertUnitBallSignature) M (hilbertBallTheory H) →
      ¬ ∃ (a b : Fin N → M),
        (∀ i j, i < j → evalFormula (M := M) innerProdFormula (Fin.append ![a i] ![b j]) ≤ r) ∧
        (∀ i j, j < i → s ≤ evalFormula (M := M) innerProdFormula (Fin.append ![a i] ![b j])) := by
  let r' := 2 * (r + ε / 4) - 1; let s' := 2 * (s - ε / 4) - 1
  have hrs' : r' < s' := by dsimp [r', s']; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / (s' - r') ^ 2); let N := 3 ^ k
  refine ⟨N, fun M _ _ _ _ _ hmod ⟨a, b, ha, hb⟩ ↦ ?_⟩
  have h1k : 1 ≤ k := Nat.succ_le_of_lt
    (Nat.cast_pos.mp ((by positivity : (0 : ℝ) < 4 / (s' - r') ^ 2).trans hk))
  have hN2 : 2 ≤ N := (by norm_num : 2 ≤ 3 ^ 1).trans (Nat.pow_le_pow_right (by norm_num) h1k)
  have h01' : (⟨0, by omega⟩ : Fin N) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
  have h01 : 0 ≤ r ∧ s ≤ 1 :=
    ⟨(evalFormula_nonneg (M := M) innerProdFormula _).trans (ha _ _ h01'),
     (hb _ _ h01').trans (evalFormula_le_one (M := M) innerProdFormula _)⟩
  let rU : Set.Icc (0 : ℝ) 1 := ⟨r, h01.1, by linarith⟩
  let sU : Set.Icc (0 : ℝ) 1 := ⟨s, by linarith, h01.2⟩
  let pf (i j : Fin N) : ContinuousFormula hilbertUnitBallSignature (N + N) :=
    .pred HilbertUnitBallPred.innerProd ![.var (Fin.castAdd N i), .var (Fin.natAdd N j)]
  let forms : List (ContinuousFormula hilbertUnitBallSignature (N + N)) :=
    (List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦
      if i < j then .tsub (pf i j) (.const rU)
      else if j < i then .tsub (.const sU) (pf i j)
      else .const ⟨0, le_rfl, zero_le_one⟩
  let body := maxListForm forms; let σ : ContinuousSentence hilbertUnitBallSignature := infN body
  have hσM : evalSentence M σ = 0 := by
    refine le_antisymm ((eval_infN_le body (Fin.append a b)).trans
      (eval_maxListForm_le (Fin.append a b) forms le_rfl fun θ hθ ↦ ?_))
      (evalSentence_mem_Icc M σ).1
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hθ; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    have hpf : evalFormula (M := M) (pf i j) (Fin.append a b) =
        evalFormula (M := M) innerProdFormula (Fin.append ![a i] ![b j]) := by
      have h1 := evalFormula_pred (L := hilbertUnitBallSignature) (M := M)
        (P := HilbertUnitBallPred.innerProd)
        ![.var (Fin.castAdd N i), .var (Fin.natAdd N j)] (Fin.append a b)
      have h2 := evalFormula_pred (L := hilbertUnitBallSignature) (M := M)
        (P := HilbertUnitBallPred.innerProd)
        ![.var ⟨0, by omega⟩, .var ⟨1, by omega⟩] (Fin.append ![a i] ![b j])
      dsimp only [pf, innerProdFormula]
      rw [h1, h2]
      congr 1; funext t; fin_cases t
      · simp [fin_append_singleton_zero]
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, evalTerm_var,
          Fin.append_right, fin_append_singleton_one]
    split_ifs with h1 h2 <;> simp only [evalFormula_tsub, evalFormula_const, hpf]
    · exact max_le (sub_nonpos.mpr (ha i j h1)) le_rfl
    · exact max_le (sub_nonpos.mpr (hb i j h2)) le_rfl
    · exact le_rfl
  have hσH : evalSentence (HilbertUnitBall H) σ < ε / 4 := by
    rw [← modelsTheory_completeTheory_eval_eq (HilbertUnitBall H) M hmod σ, hσM]; linarith
  obtain ⟨ab, hab⟩ := exists_lt_of_eval_infN_lt (M := HilbertUnitBall H) body hσH
  let aH : Fin N → H := fun i ↦ ((ab (Fin.castAdd N i)).val : H)
  let bH : Fin N → H := fun j ↦ ((ab (Fin.natAdd N j)).val : H)
  have hpfH : ∀ i j, evalFormula (M := HilbertUnitBall H) (pf i j) ab =
      (inner ℝ (aH i) (bH j) + 1) / 2 := fun i j ↦ by
    have h1 := evalFormula_pred (L := hilbertUnitBallSignature) (M := HilbertUnitBall H)
      (P := HilbertUnitBallPred.innerProd)
      ![.var (Fin.castAdd N i), .var (Fin.natAdd N j)] ab
    dsimp only [pf]; rw [h1, hilbertUnitBall_predMap_innerProd]
    simp [aH, bH]
  have hmemF : ∀ i j : Fin N,
      (if i < j then ContinuousFormula.tsub (pf i j) (.const rU)
       else if j < i then .tsub (.const sU) (pf i j)
       else .const ⟨0, le_rfl, zero_le_one⟩) ∈ forms := fun i j ↦
    List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
  have hle_fin := hilbert_no_order_property_fin hrs' k 1 aH bH
    (fun i ↦ by nlinarith [(ab (Fin.castAdd N i)).norm_le_one, norm_nonneg (aH i)])
    (fun j ↦ (ab (Fin.natAdd N j)).norm_le_one)
    (fun i j hij ↦ by
      have hle := (le_eval_maxListForm (M := HilbertUnitBall H) ab forms (hmemF i j)).trans_lt hab
      rw [ite_eq_left_iff.mpr fun h ↦ (h hij).elim, evalFormula_tsub, evalFormula_const,
        hpfH] at hle
      dsimp [r']; linarith [le_max_left ((inner ℝ (aH i) (bH j) + 1) / 2 - r) (0 : ℝ)])
    (fun i j hji ↦ by
      have hle := (le_eval_maxListForm (M := HilbertUnitBall H) ab forms (hmemF i j)).trans_lt hab
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hji.le),
        ite_eq_left_iff.mpr fun h ↦ (h hji).elim, evalFormula_tsub, evalFormula_const,
        hpfH] at hle
      dsimp [s']; linarith [le_max_left (s - (inner ℝ (aH i) (bH j) + 1) / 2) (0 : ℝ)])
  have := (div_lt_iff₀ (sq_pos_of_pos (sub_pos.mpr hrs'))).mp hk; linarith

/-- Hilbert ball stability and definability of `φ`-types: for any real Hilbert space `H`,
the theory of the canonical rescaled unit ball `HilbertUnitBall H` is complete, the inner-product
formula is stable and satisfies double-limit commutation across all models, and every `φ`-type over
`A ⊆ HilbertUnitBall H` is realized in the unit ball and uniformly approximated by finite convex
combinations from `A`. -/
theorem stableContinuousFormula_definableType_hilbert (H : Type w) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    IsCompleteContinuousTheory.{0, 0, w} (hilbertBallTheory H) ∧
    IsContinuousStableFormula.{0, 0, w} (hilbertBallTheory H) innerProdFormula ∧
    HasDoubleLimitCommutation.{0, 0, w} (hilbertBallTheory H) innerProdFormula ∧
    ∀ (A : Set (HilbertUnitBall H)) (p : HilbertUnitBall H → Set.Icc (0 : ℝ) 1),
      p ∈ closure ((fun x : HilbertUnitBall H ↦ fun y : HilbertUnitBall H ↦
        (⟨evalFormula (M := HilbertUnitBall H) innerProdFormula (Fin.append ![x] ![y]),
          evalFormula_mem_Icc _ _⟩ : Set.Icc (0 : ℝ) 1)) '' A) →
      (∃ x₀ : HilbertUnitBall H, ∀ y : HilbertUnitBall H,
        (p y : ℝ) = evalFormula (M := HilbertUnitBall H) innerProdFormula
          (Fin.append ![x₀] ![y])) ∧
      (∃ (u : ℕ → HilbertUnitBall H) (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
        (∀ i, u i ∈ A) ∧ (∀ n i, i ∈ s n → 0 ≤ w n i) ∧ (∀ n, ∑ i ∈ s n, w n i = 1) ∧
        ∀ ε > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ y : HilbertUnitBall H,
          |(∑ i ∈ s n, w n i * evalFormula (M := HilbertUnitBall H) innerProdFormula
            (Fin.append ![u (n + i)] ![y])) - (p y : ℝ)| < ε) := by
  have hstab : IsContinuousStableFormula.{0, 0, w} (hilbertBallTheory H) innerProdFormula := by
    intro ε hε ⟨M, hM, hcs, hne, hbd, hstr, a, b, r, s, hmod, hrs, hbranch⟩
    let _ := hM; let _ := hcs; let _ := hne; let _ := hbd; let _ := hstr
    obtain ⟨N, hN⟩ := hilbert_innerProd_order_sentence_pos (H := H) hε hrs
    have hfin1 : ∀ (x : Fin 1 → M), ![x 0] = x := fun x ↦ funext fun i ↦ by
      rw [Fin.eq_zero i]; rfl
    rcases hbranch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hN M hmod ⟨fun i ↦ a i.1 0, fun j ↦ b j.1 0,
        fun i j hij ↦ by simpa [hfin1] using h1 i.1 j.1 hij,
        fun i j hji ↦ by simpa [hfin1] using h2 i.1 j.1 hji⟩
    · exact hN M hmod ⟨fun i ↦ a (Fin.rev i).1 0, fun j ↦ b (Fin.rev j).1 0,
        fun i j hij ↦ by
          simpa [hfin1] using h2 (Fin.rev i).1 (Fin.rev j).1 (Fin.rev_lt_rev.mpr hij),
        fun i j hji ↦ by
          simpa [hfin1] using h1 (Fin.rev i).1 (Fin.rev j).1 (Fin.rev_lt_rev.mpr hji)⟩
  refine ⟨isCompleteContinuousTheory_completeTheory (HilbertUnitBall H), hstab,
    (grothendieckDoubleLimit_continuousStable_iff innerProdFormula).mp hstab, fun A p hp ↦ ?_⟩
  have hmain := reflexiveWeakCompact_doubleLimit_definableType
    (surjective_inclusionInDoubleDual_hilbert H)
    Metric.isClosed_closedBall (convex_closedBall (0 : H) 1) Metric.isBounded_closedBall
    Metric.isClosed_closedBall (convex_closedBall (0 : StrongDual ℝ H) 1)
    Metric.isBounded_closedBall
  let A₀ : Set H := (fun x : HilbertUnitBall H ↦ (x.val : H)) '' A
  have hAK : A₀ ⊆ Metric.closedBall (0 : H) 1 := by
    rintro _ ⟨x, _, rfl⟩; exact x.val.2
  let Φ : WeakSpace ℝ H → (HilbertUnitBall H → Set.Icc (0 : ℝ) 1) := fun z y ↦
    Set.projIcc 0 1 zero_le_one ((inner ℝ ((toWeakSpace ℝ H).symm z) (y.val : H) + 1) / 2)
  have hΦ_cont : Continuous Φ := continuous_pi fun y ↦ continuous_projIcc.comp
    ((show (fun z : WeakSpace ℝ H ↦ (inner ℝ ((toWeakSpace ℝ H).symm z) (y.val : H) + 1) / 2) =
      fun z ↦ (((topDualPairing ℝ H).flip z (InnerProductSpace.toDual ℝ H (y.val : H))) + 1) / 2
      from funext fun z ↦ by rw [real_inner_comm]; rfl) ▸ (((WeakBilin.eval_continuous
      (topDualPairing ℝ H).flip (InnerProductSpace.toDual ℝ H (y.val : H))).add
      continuous_const).div_const 2))
  have hcl_sub : closure (toWeakSpace ℝ H '' A₀) ⊆ toWeakSpace ℝ H '' Metric.closedBall (0 : H) 1 :=
    closure_minimal (Set.image_mono hAK) hmain.1.isClosed
  obtain ⟨_, hz_cl, hzp⟩ := closure_minimal (by
    rintro _ ⟨x, hxA, rfl⟩
    refine ⟨toWeakSpace ℝ H (x.val : H), subset_closure ⟨(x.val : H), ⟨x, hxA, rfl⟩, rfl⟩,
      funext fun y ↦ Subtype.ext ?_⟩
    dsimp only; rw [eval_innerProdFormula]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (inner_unitBall_mem_Icc x y)))
    ((hmain.1.of_isClosed_subset isClosed_closure hcl_sub).image hΦ_cont).isClosed hp
  obtain ⟨x₀_vec, hx₀K, rfl⟩ := hcl_sub hz_cl
  let x₀ : HilbertUnitBall H := ⟨⟨x₀_vec, hx₀K⟩⟩
  have hpx₀ : ∀ y : HilbertUnitBall H,
      (p y : ℝ) = evalFormula (M := HilbertUnitBall H) innerProdFormula
        (Fin.append ![x₀] ![y]) := fun y ↦ by
    rw [← hzp, eval_innerProdFormula]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (inner_unitBall_mem_Icc x₀ y))
  obtain ⟨u₀, s, w, hu₀A, hw_nn, hw_sum, hdef⟩ := hmain.2.2.2 A₀ hAK x₀_vec hz_cl
  choose u huA hu_eq using fun i ↦ hu₀A i
  refine ⟨⟨x₀, hpx₀⟩, u, s, w, huA, hw_nn, hw_sum, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hdef (2 * ε) (by linarith)
  refine ⟨N, fun n hn y ↦ ?_⟩
  let ℓy : StrongDual ℝ H := InnerProductSpace.toDual ℝ H (y.val : H)
  have hstep := hN n hn ℓy (by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖InnerProductSpace.toDual ℝ H (y.val : H)‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]; exact y.norm_le_one)
  have hrew : (∑ i ∈ s n, w n i * evalFormula (M := HilbertUnitBall H) innerProdFormula
        (Fin.append ![u (n + i)] ![y])) - (p y : ℝ) =
      ((∑ i ∈ s n, w n i * ℓy (u₀ (n + i))) - ℓy x₀_vec) / 2 := by
    rw [hpx₀ y]
    have h1 : ∀ i, evalFormula (M := HilbertUnitBall H) innerProdFormula
        (Fin.append ![u (n + i)] ![y]) = (ℓy (u₀ (n + i)) + 1) / 2 := fun i ↦ by
      have hu' : ((u (n + i)).val : H) = u₀ (n + i) := hu_eq (n + i)
      rw [eval_innerProdFormula, hu', real_inner_comm]; rfl
    have h2 : evalFormula (M := HilbertUnitBall H) innerProdFormula
        (Fin.append ![x₀] ![y]) = (ℓy x₀_vec + 1) / 2 := by
      rw [eval_innerProdFormula, real_inner_comm]; rfl
    simp_rw [h1, h2]
    have hsum : ∑ i ∈ s n, w n i * ((ℓy (u₀ (n + i)) + 1) / 2) =
        ((∑ i ∈ s n, w n i * ℓy (u₀ (n + i))) + ∑ i ∈ s n, w n i) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hw_sum n]; ring
  rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith

end HilbertSection

/-- A single binary predicate symbol (arity `2`) for the discrete order signature. -/
inductive OrderPredSymbol : ℕ → Type where
  | lt : OrderPredSymbol 2

/-- The natural numbers equipped with the complete discrete `0-1` metric of diameter `1`. -/
@[ext] structure DiscreteNat where
  /-- Underlying natural number. -/
  val : ℕ
  deriving DecidableEq

noncomputable instance instMetricSpaceDiscreteNat : MetricSpace DiscreteNat where
  dist x y := if x = y then 0 else 1
  dist_self _ := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all
  eq_of_dist_eq_zero {x y} h := by by_contra hne; simp [hne] at h
  edist_dist _ _ := rfl

instance instNonemptyDiscreteNat : Nonempty DiscreteNat := ⟨⟨0⟩⟩

instance instIsBoundedMetricOneDiscreteNat : IsBoundedMetricOne DiscreteNat where
  dist_le_one x y := by change (if x = y then (0 : ℝ) else 1) ≤ 1; split_ifs <;> norm_num

instance instCompleteSpaceDiscreteNat : CompleteSpace DiscreteNat := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 one_pos
  refine ⟨u N, Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨N, fun n hn ↦ ?_⟩⟩
  have hlt := hN n hn N le_rfl
  have heq : u n = u N := by
    by_contra hne
    have : dist (u n) (u N) = 1 := by change (if u n = u N then (0 : ℝ) else 1) = 1; simp [hne]
    linarith
  rw [heq, dist_self]; exact hε

/-- Continuous signature with no functions and a single binary order predicate of modulus `1`. -/
@[expose] def orderSig : ContinuousSignature.{0, 0} where
  Functions _ := PEmpty
  Predicates := OrderPredSymbol
  funModulus := fun {_} f ↦ PEmpty.elim f
  predModulus := fun {_} _ ↦ ContModulus.constOne

/-- Canonical `BoundedMetricStructure` on `(ℕ, <)` interpreting `lt(m, n) = if m < n then 0 else 1`.
-/
noncomputable instance instBoundedMetricStructureOrderNat :
    BoundedMetricStructure orderSig DiscreteNat where
  funMap := fun {_} f _ ↦ PEmpty.elim f
  funMap_respects := fun {_} f ↦ PEmpty.elim f
  predMap
    | .lt, u => if (u 0).val < (u 1).val then 0 else 1
  predMap_mem_Icc
    | .lt, u => by dsimp only; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  predMap_respects
    | .lt => fun ε hε u v huv ↦ by
      have heq : u = v := funext fun i ↦ by
        by_contra hne
        have hd : dist (u i) (v i) = 1 := by
          change (if u i = v i then (0 : ℝ) else 1) = 1; simp [hne]
        have hlt : dist (u i) (v i) < 1 := by simpa [orderSig] using huv i
        linarith
      subst heq; simp [hε.le]

/-- The binary order formula `lt(x, y)` in `orderSig`. -/
@[expose] def orderFormula : ContinuousFormula orderSig (1 + 1) :=
  .pred OrderPredSymbol.lt ![.var ⟨0, by omega⟩, .var ⟨1, by omega⟩]

@[simp] theorem eval_orderFormula (m n : DiscreteNat) :
    evalFormula (M := DiscreteNat) orderFormula (Fin.append ![m] ![n]) =
      if m.val < n.val then 0 else 1 := by
  have h1 := evalFormula_pred (L := orderSig) (M := DiscreteNat)
    (P := OrderPredSymbol.lt) ![.var ⟨0, by omega⟩, .var ⟨1, by omega⟩] (Fin.append ![m] ![n])
  rw [orderFormula, h1]
  change (if (evalTerm (L := orderSig) (M := DiscreteNat) (.var ⟨0, by omega⟩)
        (Fin.append ![m] ![n])).val <
      (evalTerm (L := orderSig) (M := DiscreteNat) (.var ⟨1, by omega⟩)
        (Fin.append ![m] ![n])).val
      then (0 : ℝ) else 1) = _
  simp [fin_append_singleton_zero, fin_append_singleton_one]

/-- The complete continuous theory of `(ℕ, <)`. -/
noncomputable abbrev orderNatTheory : ContinuousTheory orderSig :=
  completeTheory (L := orderSig) DiscreteNat

/-- Non-vacuous unstable counterexample witness: the order predicate on `(ℕ, <)` is neither
`1`-stable, nor stable, nor satisfies Grothendieck's double-limit commutation property. -/
theorem unstableFormula_discreteNat_order_witness :
    ¬ IsContinuousEpsilonStable.{0, 0, 0} orderNatTheory orderFormula 1 ∧
    ¬ IsContinuousStableFormula.{0, 0, 0} orderNatTheory orderFormula ∧
    ¬ HasDoubleLimitCommutation.{0, 0, 0} orderNatTheory orderFormula := by
  have hnot1 : ¬ IsContinuousEpsilonStable.{0, 0, 0} orderNatTheory orderFormula 1 := fun h ↦
    h ⟨DiscreteNat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      fun i ↦ ![⟨i⟩], fun j ↦ ![⟨j⟩], 0, 1, modelsTheory_completeTheory DiscreteNat, by norm_num,
      Or.inl ⟨fun i j hij ↦ by rw [eval_orderFormula]; simp [hij],
        fun i j hji ↦ by rw [eval_orderFormula]; simp [not_lt.mpr hji.le]⟩⟩
  have hnotStab : ¬ IsContinuousStableFormula.{0, 0, 0} orderNatTheory orderFormula :=
    fun hs ↦ hnot1 (hs 1 one_pos)
  exact ⟨hnot1, hnotStab, fun hc ↦ hnotStab
    ((grothendieckDoubleLimit_continuousStable_iff orderFormula).mpr hc)⟩

/-- Non-vacuity witness on `ℝ` confirming that `stableContinuousFormula_definableType_hilbert`
applies to a nontrivial real Hilbert space with nonconstant inner-product evaluations. -/
theorem hilbertBall_nonvacuous_real :
    IsCompleteContinuousTheory.{0, 0, 0} (hilbertBallTheory ℝ) ∧
    IsContinuousStableFormula.{0, 0, 0} (hilbertBallTheory ℝ) innerProdFormula ∧
    HasDoubleLimitCommutation.{0, 0, 0} (hilbertBallTheory ℝ) innerProdFormula ∧
    ∃ x y : HilbertUnitBall ℝ,
      evalFormula (M := HilbertUnitBall ℝ) innerProdFormula (Fin.append ![x] ![y]) ≠
      evalFormula (M := HilbertUnitBall ℝ) innerProdFormula (Fin.append ![x] ![x]) := by
  have h := stableContinuousFormula_definableType_hilbert ℝ
  refine ⟨h.1, h.2.1, h.2.2.1,
    ⟨⟨1, by simp [Metric.mem_closedBall]⟩⟩, ⟨⟨-1, by simp [Metric.mem_closedBall]⟩⟩, fun heq ↦ ?_⟩
  rw [eval_innerProdFormula, eval_innerProdFormula] at heq; norm_num at heq

end

end ModelTheory.GrothendieckKeislerVaught
