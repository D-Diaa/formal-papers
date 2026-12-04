module

public import PaperLib.Analysis.SequenceSpace.WellOrderedSeries.Basic
public import PaperLib.Analysis.SequenceSpace.WellOrderedSeries.OrderedSeries

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Well-Ordered Series: Direct Comparison, Unconditional Summability, and $\omega$-Bridge

Monotonicity, bounded-limit convergence, and the direct comparison test for well-ordered series
over arbitrary ordinals; canonical unification with Mathlib `Summable`/`tsum`, countable support,
and Banach-space convergence of absolutely convergent well-ordered series for all ordinals
$\beta : \mathrm{Ordinal}$; and the universe-polymorphic $\beta = \omega$ bridge to sequential
series (`PaperLib.HasSeqSum`, `PaperLib.IsSeqSummable`, `PaperLib.seqTsum`,
`PaperLib.IsSeqAbsSummable`) with canonical `Set.indicator`, `PaperLib.puncturedSeq`, and
`Nat.nth` splitting identities.

## Main definitions

* `PaperLib.WellOrderedSeries.initialSegmentSumSet`: the set of proper initial-segment sums
  $\{\sum_{i \in \gamma} u_i : \gamma < \alpha\}$ of a real hypersequence.
* `PaperLib.Ordinal.omegaIioOrderIso`: canonical universe-polymorphic order isomorphism
  `Set.Iio ω ≃o ℕ`.
* `PaperLib.omegaHyperseq`: lift of a sequence $a : \mathbb{N} \to X$ to a hypersequence
  $\omega \to X$.

## Main results

* Direct comparison: `PaperLib.IsPartialSumHypersequence.mono_of_nonneg`,
  `PaperLib.IsPartialSumHypersequence.nonneg_of_nonneg`, `PaperLib.WellOrderedSeries.sum_nonneg`,
  `PaperLib.WellOrderedSeries.sum_mono_restrict`, `PaperLib.WellOrderedSeries.sum_norm_nonneg`,
  `PaperLib.WellOrderedSeries.sum_norm_mono_restrict`,
  `PaperLib.WellOrderedSeries.converges_and_sum_eq_sSup_of_isSuccLimit_bddAbove`,
  `PaperLib.WellOrderedSeries.converges_and_sum_le_of_isSuccLimit_bddAbove`,
  `PaperLib.WellOrderedSeries.Converges.of_nonneg_le`,
  `PaperLib.WellOrderedSeries.sum_le_of_nonneg_le`,
  `PaperLib.WellOrderedSeries.AbsConverges.of_norm_le`,
  `PaperLib.WellOrderedSeries.sum_norm_le_of_norm_le`.
* Unconditional summability & Banach convergence:
  `PaperLib.WellOrderedSeries.Converges.finset_sum_le_sum`,
  `PaperLib.WellOrderedSeries.Converges.summable_of_nonneg`,
  `PaperLib.WellOrderedSeries.Converges.tsum_le_sum_of_nonneg`,
  `PaperLib.WellOrderedSeries.converges_of_summable_of_nonneg`,
  `PaperLib.WellOrderedSeries.sum_le_tsum_of_nonneg`,
  `PaperLib.WellOrderedSeries.converges_iff_summable_of_nonneg`,
  `PaperLib.WellOrderedSeries.sum_eq_tsum_of_nonneg`,
  `PaperLib.WellOrderedSeries.absConverges_iff_summable_norm`,
  `PaperLib.WellOrderedSeries.sum_norm_eq_tsum_norm`,
  `PaperLib.WellOrderedSeries.Converges.countable_support_of_nonneg`,
  `PaperLib.WellOrderedSeries.AbsConverges.countable_support`,
  `PaperLib.WellOrderedSeries.AbsConverges.summable`,
  `PaperLib.WellOrderedSeries.converges_of_summable`,
  `PaperLib.WellOrderedSeries.sum_eq_tsum_of_summable`,
  `PaperLib.WellOrderedSeries.AbsConverges.converges`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_eq_tsum`,
  `PaperLib.WellOrderedSeries.AbsConverges.norm_sum_le`.
* $\omega$-bridge & splitting:
  `PaperLib.WellOrderedSeries.converges_restrictHyperseq_omegaHyperseq`,
  `PaperLib.WellOrderedSeries.sum_restrictHyperseq_omegaHyperseq`,
  `PaperLib.largestPartialSum_omegaHyperseq_dom_eq_omega0_or_succ`,
  `PaperLib.WellOrderedSeries.hasOrdinalLimit_omegaHyperseq_iff_hasSeqSum`,
  `PaperLib.WellOrderedSeries.converges_omegaHyperseq_iff`,
  `PaperLib.WellOrderedSeries.diverges_omegaHyperseq_iff`,
  `PaperLib.WellOrderedSeries.sum_omegaHyperseq_eq_seqTsum`,
  `PaperLib.WellOrderedSeries.absConverges_omegaHyperseq_iff`,
  `PaperLib.WellOrderedSeries.Converges.omegaHyperseq_of_indicator_compl`,
  `PaperLib.WellOrderedSeries.sum_omegaHyperseq_eq_add_indicator_compl`,
  `PaperLib.WellOrderedSeries.absConverges_omegaHyperseq_iff_indicator_and_compl`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_omegaHyperseq_eq_add_indicator_compl`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_omegaHyperseq_eq_puncturedSeq_add`,
  `PaperLib.WellOrderedSeries.AbsConverges.sum_omegaHyperseq_indicator_eq_natNth`.

## References

* B. J. Pettis, *On integration in vector spaces*, Trans. Amer. Math. Soc. **44** (1938), no. 2,
  277–304, DOI: `10.1090/s0002-9947-1938-1501970-8`.
* C. Bessaga and A. Pełczyński, *On bases and unconditional convergence of series in Banach
  spaces*, Studia Math. **17** (1958), 151–164, DOI: `10.4064/sm-17-2-151-164`.
* J. Elton, *Extremely weakly unconditionally convergent series*, Israel J. Math. **40** (1981),
  no. 3–4, 255–258, DOI: `10.1007/bf02761366`.
* V. Kadets and M. Kadets, *Rearrangements of Series in Banach Spaces*, American Mathematical
  Society (1991), DOI: `10.1090/mmono/086`.
* M. I. Kadets and V. M. Kadets, *Series in Banach Spaces*, Birkhäuser (1996),
  DOI: `10.1007/978-3-0348-9196-7`.
* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer (1998),
  DOI: `10.1007/978-1-4612-0603-3`.
-/

public section

namespace PaperLib

open _root_.Set _root_.Order

/-! ### Monotonicity, bounded limits, and direct comparison test -/

section DirectComparison

universe u v w

/-- Partial sums of a non-negative real hypersequence are monotone on their domain. -/
theorem IsPartialSumHypersequence.mono_of_nonneg {β : _root_.Ordinal.{u}} {u : Iio β → ℝ}
    (hu : ∀ i : Iio β, 0 ≤ u i) {s : Hypersequence.{u, 0} ℝ}
    (hs : IsPartialSumHypersequence u s) {γ₁ γ₂ : _root_.Ordinal.{u}}
    (h₁₂ : γ₁ ≤ γ₂) (h₂ : γ₂ < s.dom) :
    s.toFun ⟨γ₁, h₁₂.trans_lt h₂⟩ ≤ s.toFun ⟨γ₂, h₂⟩ := by
  induction γ₂ using SuccOrder.limitRecOn generalizing γ₁ with
  | isMin γ₂ hmin =>
    obtain rfl : γ₂ = 0 := hmin.eq_bot
    obtain rfl : γ₁ = 0 := nonpos_iff_eq_zero.mp h₁₂
    exact le_rfl
  | succ δ _ ih =>
    have hδβ : δ < β := hs.lt_of_succ_lt_dom h₂
    have hδdom : δ < s.dom := (lt_succ δ).trans h₂
    rcases h₁₂.lt_or_eq with hlt | rfl
    · calc s.toFun ⟨γ₁, h₁₂.trans_lt h₂⟩
          ≤ s.toFun ⟨δ, hδdom⟩ := ih (lt_succ_iff.mp hlt) hδdom
        _ ≤ s.toFun ⟨δ, hδdom⟩ + u ⟨δ, hδβ⟩ :=
          le_add_of_nonneg_right (hu ⟨δ, hδβ⟩)
        _ = s.toFun ⟨succ δ, h₂⟩ := (hs.toFun_succ h₂ hδβ).symm
    · exact le_rfl
  | isSuccLimit lam hlim ih =>
    rcases h₁₂.lt_or_eq with hlt | rfl
    · by_contra hnot
      have hpos : 0 < s.toFun ⟨γ₁, h₁₂.trans_lt h₂⟩ - s.toFun ⟨lam, h₂⟩ :=
        sub_pos.mpr (not_le.mp hnot)
      obtain ⟨α₀, hα₀, hε⟩ := hs.tendsto_limit h₂ hlim hpos
      let α := max γ₁ α₀
      have hα : α < lam := max_lt hlt hα₀
      have hle_α :
          s.toFun ⟨γ₁, h₁₂.trans_lt h₂⟩ ≤ s.toFun ⟨α, hα.trans h₂⟩ :=
        ih α hα (le_max_left γ₁ α₀) (hα.trans h₂)
      have hdist := hε α hα (le_max_right γ₁ α₀)
      rw [Real.norm_eq_abs, abs_lt] at hdist
      linarith
    · exact le_rfl

/-- Partial sums of a non-negative real hypersequence are non-negative on their domain. -/
theorem IsPartialSumHypersequence.nonneg_of_nonneg {β : _root_.Ordinal.{u}} {u : Iio β → ℝ}
    (hu : ∀ i : Iio β, 0 ≤ u i) {s : Hypersequence.{u, 0} ℝ}
    (hs : IsPartialSumHypersequence u s) (γ : _root_.Ordinal.{u}) (hγ : γ < s.dom) :
    0 ≤ s.toFun ⟨γ, hγ⟩ := by
  have h0 : s.toFun ⟨0, hs.pos_dom⟩ ≤ s.toFun ⟨γ, hγ⟩ :=
    hs.mono_of_nonneg hu zero_le hγ
  rwa [hs.toFun_zero hs.pos_dom] at h0

namespace WellOrderedSeries

/-- The sum of any well-ordered series with non-negative real terms is non-negative. -/
theorem sum_nonneg {β : _root_.Ordinal.{u}} {u : Iio β → ℝ}
    (hu : ∀ i : Iio β, 0 ≤ u i) : 0 ≤ sum u := by
  by_cases h : β < (largestPartialSum u).dom
  · rw [sum_eq_of_lt_dom h]
    exact (isPartialSumHypersequence_largestPartialSum u).nonneg_of_nonneg hu β h
  · rw [sum_eq_zero_of_not_lt_dom h]

/-- Restriction monotonicity for convergent non-negative real well-ordered series. -/
theorem sum_mono_restrict {β : _root_.Ordinal.{u}} {u : Iio β → ℝ} (hu : ∀ i : Iio β, 0 ≤ u i)
    (hc : Converges u) {γ : _root_.Ordinal.{u}} (hγ : γ ≤ β) :
    sum (restrictHyperseq u hγ) ≤ sum u := by
  rw [hc.sum_restrictHyperseq_eq hγ, hc.sum_eq]
  exact (isPartialSumHypersequence_largestPartialSum u).mono_of_nonneg hu hγ hc.lt_dom

/-- The sum of norms $\sum_{\alpha \in \beta} \|a_\alpha\|$ is non-negative. -/
theorem sum_norm_nonneg {X : Type v} [NormedAddCommGroup X] {β : _root_.Ordinal.{u}}
    (a : Iio β → X) : 0 ≤ sum (fun α : Iio β ↦ ‖a α‖) :=
  sum_nonneg (fun α ↦ norm_nonneg (a α))

/-- Restriction monotonicity for norm sums of absolutely convergent well-ordered series. -/
theorem sum_norm_mono_restrict {X : Type v} [NormedAddCommGroup X] {β : _root_.Ordinal.{u}}
    {a : Iio β → X} (ha : AbsConverges a) {γ : _root_.Ordinal.{u}} (hγ : γ ≤ β) :
    sum (fun α : Iio γ ↦ ‖restrictHyperseq a hγ α‖) ≤
      sum (fun α : Iio β ↦ ‖a α‖) :=
  sum_mono_restrict (fun α ↦ norm_nonneg (a α)) ha hγ

/-- The set of proper initial-segment sums $\{\sum_{i \in \gamma} u_i : \gamma < \alpha\}$. -/
noncomputable def initialSegmentSumSet {α : _root_.Ordinal.{u}} (u : Iio α → ℝ) : Set ℝ :=
  (fun γ : Iio α ↦ sum (restrictHyperseq u γ.2.le)) '' univ

lemma initialSegmentSumSet_def {α : _root_.Ordinal.{u}} (u : Iio α → ℝ) :
    initialSegmentSumSet u = (fun γ : Iio α ↦ sum (restrictHyperseq u γ.2.le)) '' univ := by
  rfl

@[grind =]
lemma mem_initialSegmentSumSet_iff {α : _root_.Ordinal.{u}} {u : Iio α → ℝ} {x : ℝ} :
    x ∈ initialSegmentSumSet u ↔
      ∃ (γ : _root_.Ordinal.{u}) (hγ : γ < α), sum (restrictHyperseq u hγ.le) = x := by
  simp only [initialSegmentSumSet_def, mem_image, mem_univ, true_and, Subtype.exists, mem_Iio]

/-- When $\alpha > 0$, `initialSegmentSumSet u` is nonempty. -/
theorem initialSegmentSumSet_nonempty {α : _root_.Ordinal.{u}} (u : Iio α → ℝ) (hpos : 0 < α) :
    (initialSegmentSumSet u).Nonempty :=
  ⟨sum (restrictHyperseq u hpos.le), mem_initialSegmentSumSet_iff.mpr ⟨0, hpos, rfl⟩⟩

/-- Uniform upper bounds on proper initial-segment sums bound `initialSegmentSumSet u` above. -/
theorem bddAbove_initialSegmentSumSet {α : _root_.Ordinal.{u}} {u : Iio α → ℝ} {B : ℝ}
    (hB : ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < α), sum (restrictHyperseq u hγ.le) ≤ B) :
    BddAbove (initialSegmentSumSet u) := by
  refine ⟨B, fun _ hx ↦ ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := mem_initialSegmentSumSet_iff.mp hx
  exact hB γ hγ

/-- At a limit ordinal $\alpha$, a non-negative real hypersequence whose proper initial segments
converge with bounded sums converges with `sum u = sSup (initialSegmentSumSet u)`. -/
theorem converges_and_sum_eq_sSup_of_isSuccLimit_bddAbove {α : _root_.Ordinal.{u}} {u : Iio α → ℝ}
    (hlim : IsSuccLimit α) (hu : ∀ i : Iio α, 0 ≤ u i)
    (hconv : ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < α), Converges (restrictHyperseq u hγ.le))
    (hbdd : BddAbove (initialSegmentSumSet u)) :
    Converges u ∧ sum u = sSup (initialSegmentSumSet u) := by
  have hne : (initialSegmentSumSet u).Nonempty := initialSegmentSumSet_nonempty u hlim.bot_lt
  let L : ℝ := sSup (initialSegmentSumSet u)
  have htend : ∀ ε : ℝ, 0 < ε → ∃ γ₀ < α, ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < α),
      γ₀ ≤ γ → ‖L - sum (restrictHyperseq u hγ.le)‖ < ε := by
    intro ε hε
    obtain ⟨_, hx₀, hγ₀_lt⟩ := (lt_csSup_iff hbdd hne).mp (sub_lt_self L hε)
    obtain ⟨γ₀, hγ₀, rfl⟩ := mem_initialSegmentSumSet_iff.mp hx₀
    refine ⟨γ₀, hγ₀, fun γ hγ hγ₀γ ↦ ?_⟩
    have hmono : sum (restrictHyperseq u hγ₀.le) ≤ sum (restrictHyperseq u hγ.le) := by
      rw [← restrictHyperseq_restrictHyperseq u hγ₀γ hγ.le]
      exact sum_mono_restrict (fun i ↦ hu ⟨i.1, i.2.trans_le hγ.le⟩) (hconv γ hγ) hγ₀γ
    have hle_L : sum (restrictHyperseq u hγ.le) ≤ L :=
      le_csSup hbdd (mem_initialSegmentSumSet_iff.mpr ⟨γ, hγ, rfl⟩)
    rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  exact ⟨Converges.of_isSuccLimit_tendsto hlim hconv htend,
    sum_eq_of_isSuccLimit_tendsto hlim hconv htend⟩

/-- At a limit ordinal $\alpha$, a non-negative real hypersequence whose proper initial segments
converge with sums $\le B$ converges with `sum u ≤ B`. -/
theorem converges_and_sum_le_of_isSuccLimit_bddAbove {α : _root_.Ordinal.{u}} {u : Iio α → ℝ}
    (hlim : IsSuccLimit α) (hu : ∀ i : Iio α, 0 ≤ u i)
    (hconv : ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < α), Converges (restrictHyperseq u hγ.le))
    {B : ℝ} (hB : ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < α), sum (restrictHyperseq u hγ.le) ≤ B) :
    Converges u ∧ sum u ≤ B := by
  have hne : (initialSegmentSumSet u).Nonempty := initialSegmentSumSet_nonempty u hlim.bot_lt
  have hbdd : BddAbove (initialSegmentSumSet u) := bddAbove_initialSegmentSumSet hB
  obtain ⟨hcu, hsum⟩ := converges_and_sum_eq_sSup_of_isSuccLimit_bddAbove hlim hu hconv hbdd
  refine ⟨hcu, hsum.trans_le (csSup_le hne fun _ hx ↦ ?_)⟩
  obtain ⟨γ, hγ, rfl⟩ := mem_initialSegmentSumSet_iff.mp hx
  exact hB γ hγ

private lemma converges_and_sum_le_of_nonneg_le {α : _root_.Ordinal.{u}} {u v : Iio α → ℝ}
    (hu : ∀ i : Iio α, 0 ≤ u i) (huv : ∀ i : Iio α, u i ≤ v i)
    (hv : Converges v) : Converges u ∧ sum u ≤ sum v := by
  induction α using SuccOrder.limitRecOn with
  | isMin α hmin =>
    obtain rfl : α = 0 := hmin.eq_bot
    exact ⟨converges_zero u, by simp⟩
  | succ δ _ ih =>
    have hv' : Converges (restrictHyperseq v (le_succ δ)) := hv.restrictHyperseq (le_succ δ)
    obtain ⟨hcu', hle'⟩ := ih
      (fun i ↦ hu ⟨i.1, i.2.trans_le (le_succ δ)⟩)
      (fun i ↦ huv ⟨i.1, i.2.trans_le (le_succ δ)⟩) hv'
    refine ⟨(converges_succ_iff u).mpr hcu', ?_⟩
    rw [sum_succ u hcu', sum_succ v hv']
    exact add_le_add hle' (huv ⟨δ, lt_succ δ⟩)
  | isSuccLimit α hlim ih =>
    have hv_nonneg : ∀ i : Iio α, 0 ≤ v i := fun i ↦ (hu i).trans (huv i)
    have hstep : ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < α),
        Converges (restrictHyperseq u hγ.le) ∧
          sum (restrictHyperseq u hγ.le) ≤ sum (restrictHyperseq v hγ.le) :=
      fun γ hγ ↦ ih γ hγ (fun i ↦ hu ⟨i.1, i.2.trans_le hγ.le⟩)
        (fun i ↦ huv ⟨i.1, i.2.trans_le hγ.le⟩) (hv.restrictHyperseq hγ.le)
    exact converges_and_sum_le_of_isSuccLimit_bddAbove hlim hu (fun γ hγ ↦ (hstep γ hγ).1)
      fun γ hγ ↦ (hstep γ hγ).2.trans (sum_mono_restrict hv_nonneg hv hγ.le)

/-- Order comparison test: $0 \le u_i \le v_i$ and `Converges v` imply `Converges u`. -/
theorem Converges.of_nonneg_le {α : _root_.Ordinal.{u}} {u v : Iio α → ℝ}
    (hu : ∀ i : Iio α, 0 ≤ u i) (huv : ∀ i : Iio α, u i ≤ v i) (hv : Converges v) :
    Converges u :=
  (converges_and_sum_le_of_nonneg_le hu huv hv).1

/-- Order comparison inequality: $0 \le u_i \le v_i$ and `Converges v` imply `sum u ≤ sum v`. -/
theorem sum_le_of_nonneg_le {α : _root_.Ordinal.{u}} {u v : Iio α → ℝ}
    (hu : ∀ i : Iio α, 0 ≤ u i) (huv : ∀ i : Iio α, u i ≤ v i) (hv : Converges v) :
    sum u ≤ sum v :=
  (converges_and_sum_le_of_nonneg_le hu huv hv).2

/-- Direct comparison test across normed groups: `‖a i‖ ≤ ‖b i‖` and `AbsConverges b`
imply `AbsConverges a`. -/
theorem AbsConverges.of_norm_le {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {α : _root_.Ordinal.{u}}
    {a : Iio α → X} {b : Iio α → Y}
    (hab : ∀ i : Iio α, ‖a i‖ ≤ ‖b i‖) (hb : AbsConverges b) : AbsConverges a :=
  Converges.of_nonneg_le (fun i ↦ norm_nonneg (a i)) hab hb

/-- Direct comparison norm-sum inequality across normed groups $X$ and $Y$. -/
theorem sum_norm_le_of_norm_le {X : Type v} {Y : Type w}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {α : _root_.Ordinal.{u}}
    {a : Iio α → X} {b : Iio α → Y}
    (hab : ∀ i : Iio α, ‖a i‖ ≤ ‖b i‖) (hb : AbsConverges b) :
    sum (fun i : Iio α ↦ ‖a i‖) ≤ sum (fun i : Iio α ↦ ‖b i‖) :=
  sum_le_of_nonneg_le (fun i ↦ norm_nonneg (a i)) hab hb

end WellOrderedSeries
end DirectComparison

/-! ### Equivalence with unconditional `Summable`/`tsum` and Banach absolute convergence -/

section UnconditionalSummability

universe u v

namespace WellOrderedSeries

private lemma Converges.finset_sum_le_sum_restrictHyperseq {β : _root_.Ordinal.{u}} {u : Iio β → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hc : Converges u) :
    ∀ (n : ℕ) (s : Finset (Iio β)), s.card = n →
      ∀ {γ : _root_.Ordinal.{u}} (hγ : γ ≤ β), (∀ α ∈ s, α.1 < γ) →
        (∑ α ∈ s, u α) ≤ sum (PaperLib.restrictHyperseq u hγ)
  | 0, s, hcard, γ, hγ, _ => by
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    exact sum_nonneg fun i ↦ hu ⟨i.1, i.2.trans_le hγ⟩
  | n + 1, s, hcard, γ, hγ, hsγ => by
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m : Iio β := s.max' hs_ne
    have hm_mem : m ∈ s := Finset.max'_mem s hs_ne
    have hsucc_le_γ : succ m.1 ≤ γ := succ_le_iff.mpr (hsγ m hm_mem)
    have hsucc_le_β : succ m.1 ≤ β := hsucc_le_γ.trans hγ
    have herase_card : (s.erase m).card = n := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]; rfl
    have herase_lt : ∀ α ∈ s.erase m, α.1 < m.1 := fun α hα ↦
      Subtype.coe_lt_coe.mpr (lt_of_le_of_ne
        (Finset.le_max' s α (Finset.mem_of_mem_erase hα)) (Finset.ne_of_mem_erase hα))
    have ih := hc.finset_sum_le_sum_restrictHyperseq hu n (s.erase m) herase_card m.2.le herase_lt
    have hsum_erase : (∑ α ∈ s, u α) = (∑ α ∈ s.erase m, u α) + u m :=
      (Finset.sum_erase_add s u hm_mem).symm
    have hsucc_eq : sum (PaperLib.restrictHyperseq u hsucc_le_β) =
        sum (PaperLib.restrictHyperseq u m.2.le) + u m :=
      sum_succ (PaperLib.restrictHyperseq u hsucc_le_β) (hc.restrictHyperseq m.2.le)
    have hmono : sum (PaperLib.restrictHyperseq u hsucc_le_β) ≤
        sum (PaperLib.restrictHyperseq u hγ) := by
      rw [← restrictHyperseq_restrictHyperseq u hsucc_le_γ hγ]
      exact sum_mono_restrict (fun i ↦ hu ⟨i.1, i.2.trans_le hγ⟩) (hc.restrictHyperseq hγ)
        hsucc_le_γ
    linarith

/-- Every finite subsum of a convergent non-negative real well-ordered series is $\le$ `sum u`. -/
theorem Converges.finset_sum_le_sum {β : _root_.Ordinal.{u}} {u : Iio β → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hc : Converges u) (s : Finset (Iio β)) :
    (∑ i ∈ s, u i) ≤ sum u := by
  simpa only [restrictHyperseq_self] using
    hc.finset_sum_le_sum_restrictHyperseq hu s.card s rfl le_rfl (fun α _ ↦ α.2)

/-- Every convergent non-negative real well-ordered series over any ordinal is `Summable`. -/
theorem Converges.summable_of_nonneg {β : _root_.Ordinal.{u}} {u : Iio β → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hc : Converges u) : Summable u :=
  summable_of_sum_le hu (hc.finset_sum_le_sum hu)

/-- For a convergent non-negative real well-ordered series, `∑' i, u i ≤ sum u`. -/
theorem Converges.tsum_le_sum_of_nonneg {β : _root_.Ordinal.{u}} {u : Iio β → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hc : Converges u) : (∑' i, u i) ≤ sum u :=
  Real.tsum_le_of_sum_le hu (hc.finset_sum_le_sum hu)

private lemma restrictHyperseq_summable {X : Type v} [NormedAddCommGroup X] [CompleteSpace X]
    {β γ : _root_.Ordinal.{u}} {a : Iio β → X} (ha : Summable a) (hγ : γ ≤ β) :
    Summable (restrictHyperseq a hγ) :=
  ha.comp_injective fun i j h ↦ by
    cases i; cases j; simpa [restrictHyperseq_apply] using congrArg Subtype.val h

private lemma tsum_Iio_succ {X : Type v} [NormedAddCommGroup X] [CompleteSpace X]
    {δ : _root_.Ordinal.{u}} (a : Iio (succ δ) → X) (ha : Summable a) :
    (∑' i : Iio (succ δ), a i) =
      (∑' i : Iio δ, restrictHyperseq a (le_succ δ) i) + a ⟨δ, lt_succ δ⟩ := by
  let e : Iio δ ⊕ Unit ≃ Iio (succ δ) :=
    { toFun := Sum.elim (fun y ↦ ⟨y.1, y.2.trans (lt_succ δ)⟩)
        (fun _ ↦ ⟨δ, lt_succ δ⟩)
      invFun := fun x ↦ if h : x.1 < δ then Sum.inl ⟨x.1, h⟩ else Sum.inr ()
      left_inv := fun x ↦ by
        rcases x with y | ⟨⟩
        · simp [mem_Iio.mp y.2]
        · simp
      right_inv := fun x ↦ by
        ext; dsimp; split_ifs with h
        · rfl
        · simpa using (le_antisymm (lt_succ_iff.mp x.2) (not_lt.mp h)).symm }
  have he : Summable (a ∘ e) := e.summable_iff.mpr ha
  have h1 : Summable ((a ∘ e) ∘ Sum.inl) := he.comp_injective Sum.inl_injective
  have h2 : Summable ((a ∘ e) ∘ Sum.inr) := (hasSum_fintype _).summable
  have hunit : (∑' i : Unit, (a ∘ e) (Sum.inr i)) = a ⟨δ, lt_succ δ⟩ := by
    rw [tsum_fintype, Fintype.sum_unique]; rfl
  rw [← e.tsum_eq a]
  change (∑' x, (a ∘ e) x) = _
  rw [h1.tsum_sum h2, hunit]
  simp [e, restrictHyperseq_apply]

private lemma converges_and_sum_le_tsum_of_summable_of_nonneg
    {β : _root_.Ordinal.{u}} {u : Iio β → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hs : Summable u) : Converges u ∧ sum u ≤ ∑' i, u i := by
  induction β using SuccOrder.limitRecOn with
  | isMin β hmin =>
    obtain rfl : β = 0 := hmin.eq_bot
    exact ⟨converges_zero u, by simp⟩
  | succ δ _ ih =>
    obtain ⟨hconv_res, hle_res⟩ := ih (fun i ↦ hu ⟨i.1, i.2.trans_le (le_succ δ)⟩)
      (restrictHyperseq_summable hs (le_succ δ))
    refine ⟨(converges_succ_iff u).mpr hconv_res, ?_⟩
    rw [sum_succ u hconv_res, tsum_Iio_succ u hs]
    exact add_le_add hle_res le_rfl
  | isSuccLimit β hlim ih =>
    have hstep : ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < β),
        Converges (restrictHyperseq u hγ.le) ∧
          sum (restrictHyperseq u hγ.le) ≤ ∑' i, u i := by
      intro γ hγ
      have hs_res := restrictHyperseq_summable hs hγ.le
      obtain ⟨hconv_res, hle_res⟩ :=
        ih γ hγ (fun i ↦ hu ⟨i.1, i.2.trans_le hγ.le⟩) hs_res
      have htsum_le :
          (∑' i : Iio γ, restrictHyperseq u hγ.le i) ≤ ∑' i : Iio β, u i :=
        hs_res.tsum_le_tsum_of_inj (fun i : Iio γ ↦ ⟨i.1, i.2.trans hγ⟩)
          (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Iio β → _root_.Ordinal.{u}) h))
          (fun c _ ↦ hu c) (fun i ↦ by rw [restrictHyperseq_apply]) hs
      exact ⟨hconv_res, hle_res.trans htsum_le⟩
    exact converges_and_sum_le_of_isSuccLimit_bddAbove hlim hu
      (fun γ hγ ↦ (hstep γ hγ).1) (fun γ hγ ↦ (hstep γ hγ).2)

/-- Every summable non-negative real hypersequence over any ordinal converges as a series. -/
theorem converges_of_summable_of_nonneg {β : _root_.Ordinal.{u}} {u : Iio β → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hs : Summable u) : Converges u :=
  (converges_and_sum_le_tsum_of_summable_of_nonneg hu hs).1

/-- For a summable non-negative real hypersequence over any ordinal, `sum u ≤ ∑' i, u i`. -/
theorem sum_le_tsum_of_nonneg {β : _root_.Ordinal.{u}} {u : Iio β → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hs : Summable u) : sum u ≤ ∑' i, u i :=
  (converges_and_sum_le_tsum_of_summable_of_nonneg hu hs).2

/-- A non-negative real well-ordered series over any ordinal converges iff it is `Summable`. -/
theorem converges_iff_summable_of_nonneg {β : _root_.Ordinal.{u}} {u : Iio β → ℝ}
    (hu : ∀ i, 0 ≤ u i) : Converges u ↔ Summable u :=
  ⟨Converges.summable_of_nonneg hu, converges_of_summable_of_nonneg hu⟩

/-- For a convergent non-negative real well-ordered series over any ordinal,
`sum u = ∑' i, u i`. -/
theorem sum_eq_tsum_of_nonneg {β : _root_.Ordinal.{u}} {u : Iio β → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hc : Converges u) : sum u = ∑' i, u i :=
  le_antisymm (sum_le_tsum_of_nonneg hu (hc.summable_of_nonneg hu)) (hc.tsum_le_sum_of_nonneg hu)

/-- A well-ordered series over any ordinal absolutely converges iff `‖a ·‖` is `Summable`. -/
theorem absConverges_iff_summable_norm {X : Type v} [NormedAddCommGroup X] {β : _root_.Ordinal.{u}}
    (a : Iio β → X) : AbsConverges a ↔ Summable fun i ↦ ‖a i‖ := by
  rw [absConverges_iff]
  exact converges_iff_summable_of_nonneg fun i ↦ norm_nonneg (a i)

/-- For an absolutely convergent well-ordered series over any ordinal,
`sum (‖a ·‖) = ∑' i, ‖a i‖`. -/
theorem sum_norm_eq_tsum_norm {X : Type v} [NormedAddCommGroup X] {β : _root_.Ordinal.{u}}
    {a : Iio β → X} (ha : AbsConverges a) : sum (fun i ↦ ‖a i‖) = ∑' i, ‖a i‖ :=
  sum_eq_tsum_of_nonneg (fun i ↦ norm_nonneg (a i)) ha

/-- Every convergent non-negative real well-ordered series has countable support. -/
theorem Converges.countable_support_of_nonneg {β : _root_.Ordinal.{u}} {u : Iio β → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hc : Converges u) : {i : Iio β | u i ≠ 0}.Countable :=
  (hc.summable_of_nonneg hu).countable_support

/-- Every absolutely convergent well-ordered series over any ordinal has countable support. -/
theorem AbsConverges.countable_support {X : Type v} [NormedAddCommGroup X] {β : _root_.Ordinal.{u}}
    {a : Iio β → X} (ha : AbsConverges a) : {i : Iio β | a i ≠ 0}.Countable := by
  simpa only [ne_eq, norm_eq_zero] using ha.countable_support_of_nonneg fun i ↦ norm_nonneg (a i)

/-- In a complete normed group, every absolutely convergent well-ordered series is `Summable`. -/
theorem AbsConverges.summable {X : Type v} [NormedAddCommGroup X] [CompleteSpace X]
    {β : _root_.Ordinal.{u}} {a : Iio β → X} (ha : AbsConverges a) : Summable a :=
  Summable.of_norm ((absConverges_iff_summable_norm a).mp ha)

private lemma converges_and_sum_eq_tsum_of_summable {X : Type v} [NormedAddCommGroup X]
    [CompleteSpace X] {β : _root_.Ordinal.{u}} {a : Iio β → X} (ha : Summable a) :
    Converges a ∧ sum a = ∑' i, a i := by
  induction β using SuccOrder.limitRecOn with
  | isMin β hmin =>
    obtain rfl : β = 0 := hmin.eq_bot
    exact ⟨converges_zero a, by simp⟩
  | succ δ _ ih =>
    obtain ⟨hconv_res, hsum_res⟩ := ih (restrictHyperseq_summable ha (le_succ δ))
    refine ⟨(converges_succ_iff a).mpr hconv_res, ?_⟩
    rw [sum_succ a hconv_res, hsum_res, tsum_Iio_succ a ha]
  | isSuccLimit β hlim ih =>
    have hconv : ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < β),
        Converges (restrictHyperseq a hγ.le) :=
      fun γ hγ ↦ (ih γ hγ (restrictHyperseq_summable ha hγ.le)).1
    have hsum : ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < β),
        sum (restrictHyperseq a hγ.le) =
          ∑' i : Iio γ, restrictHyperseq a hγ.le i :=
      fun γ hγ ↦ (ih γ hγ (restrictHyperseq_summable ha hγ.le)).2
    have htend : ∀ ε : ℝ, 0 < ε → ∃ γ₀ < β,
        ∀ (γ : _root_.Ordinal.{u}) (hγ : γ < β), γ₀ ≤ γ →
          ‖(∑' i : Iio β, a i) - sum (restrictHyperseq a hγ.le)‖ < ε := by
      intro ε hε
      obtain ⟨F, hF⟩ := ha.tsum_vanishing (Metric.ball_mem_nhds (0 : X) hε)
      classical
      let γ₀ : _root_.Ordinal.{u} := if hFne : F.Nonempty then succ (F.sup' hFne Subtype.val) else 0
      have hγ₀_lt : γ₀ < β := by
        by_cases hFne : F.Nonempty
        · simp only [γ₀, hFne, ↓reduceDIte]
          exact hlim.succ_lt ((Finset.sup'_lt_iff hFne).mpr fun x _ ↦ x.2)
        · simp only [γ₀, hFne, ↓reduceDIte]; exact hlim.bot_lt
      refine ⟨γ₀, hγ₀_lt, fun γ hγ hγ₀γ ↦ ?_⟩
      let S : Set (Iio β) := {x : Iio β | x.1 < γ}
      let eS : Iio γ ≃ S :=
        { toFun := fun i ↦ ⟨⟨i.1, i.2.trans hγ⟩, i.2⟩
          invFun := fun x ↦ ⟨x.1.1, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hsub_eq : sum (restrictHyperseq a hγ.le) = ∑' x : S, a x := by
        rw [hsum γ hγ, ← eS.tsum_eq (fun x : S ↦ a x.1)]
        exact tsum_congr fun i ↦ (restrictHyperseq_apply a hγ.le i).symm
      have hdiff : (∑' i : Iio β, a i) - sum (restrictHyperseq a hγ.le) =
          ∑' x : ↑Sᶜ, a x := by
        rw [hsub_eq, ← ha.tsum_subtype_add_tsum_subtype_compl S, add_sub_cancel_left]
      have hdisj : Disjoint Sᶜ (F : Set (Iio β)) := by
        rw [disjoint_left]; intro x hxS hxF
        have hFne : F.Nonempty := ⟨x, hxF⟩
        have hx_lt_γ₀ : x.1 < γ₀ := by
          simpa only [γ₀, hFne, ↓reduceDIte] using
            lt_succ_of_le (Finset.le_sup' Subtype.val hxF)
        exact hxS (hx_lt_γ₀.trans_le hγ₀γ)
      rw [hdiff]
      simpa only [Metric.mem_ball, dist_zero_right] using hF Sᶜ hdisj
    exact ⟨Converges.of_isSuccLimit_tendsto hlim hconv htend,
      sum_eq_of_isSuccLimit_tendsto hlim hconv htend⟩

/-- In a complete normed group, every `Summable` hypersequence over any ordinal converges. -/
theorem converges_of_summable {X : Type v} [NormedAddCommGroup X] [CompleteSpace X]
    {β : _root_.Ordinal.{u}} {a : Iio β → X} (ha : Summable a) : Converges a :=
  (converges_and_sum_eq_tsum_of_summable ha).1

/-- In a complete normed group, the well-ordered sum of a `Summable` hypersequence equals
`∑' i, a i`. -/
theorem sum_eq_tsum_of_summable {X : Type v} [NormedAddCommGroup X] [CompleteSpace X]
    {β : _root_.Ordinal.{u}} {a : Iio β → X} (ha : Summable a) : sum a = ∑' i, a i :=
  (converges_and_sum_eq_tsum_of_summable ha).2

/-- In a complete normed group, every absolutely convergent well-ordered series converges. -/
theorem AbsConverges.converges {X : Type v} [NormedAddCommGroup X] [CompleteSpace X]
    {β : _root_.Ordinal.{u}} {a : Iio β → X} (ha : AbsConverges a) : Converges a :=
  converges_of_summable ha.summable

/-- In a complete normed group, an absolutely convergent well-ordered series has
`sum a = ∑' i, a i`. -/
theorem AbsConverges.sum_eq_tsum {X : Type v} [NormedAddCommGroup X] [CompleteSpace X]
    {β : _root_.Ordinal.{u}} {a : Iio β → X} (ha : AbsConverges a) : sum a = ∑' i, a i :=
  sum_eq_tsum_of_summable ha.summable

/-- Infinite triangle inequality for an absolutely convergent well-ordered series in a complete
normed group. -/
theorem AbsConverges.norm_sum_le {X : Type v} [NormedAddCommGroup X] [CompleteSpace X]
    {β : _root_.Ordinal.{u}} {a : Iio β → X} (ha : AbsConverges a) :
    ‖sum a‖ ≤ sum (fun i ↦ ‖a i‖) := by
  rw [ha.sum_eq_tsum, sum_norm_eq_tsum_norm ha]
  exact norm_tsum_le_tsum_norm ((absConverges_iff_summable_norm a).mp ha)

end WellOrderedSeries
end UnconditionalSummability

/-! ### Universe-polymorphic `β = ω` bridge and indicator splitting -/

section OmegaBridge

namespace Ordinal

open _root_.Ordinal

/-- Canonical universe-polymorphic order isomorphism `Iio ω ≃o ℕ`. -/
noncomputable def omegaIioOrderIso.{u} : Iio (omega0 : _root_.Ordinal.{u}) ≃o ℕ where
  toFun α := (lt_omega0.mp α.2).choose
  invFun n := ⟨n, natCast_lt_omega0 n⟩
  left_inv α := by ext; exact (lt_omega0.mp α.2).choose_spec.symm
  right_inv n := Nat.cast_inj.mp (lt_omega0.mp (natCast_lt_omega0.{u} n)).choose_spec.symm
  map_rel_iff' {α β} := by
    dsimp
    have hα := (lt_omega0.mp α.2).choose_spec
    have hβ := (lt_omega0.mp β.2).choose_spec
    rw [← Nat.cast_le (α := _root_.Ordinal.{u}), ← hα, ← hβ]
    exact Subtype.coe_le_coe

@[simp, grind =]
lemma omegaIioOrderIso_symm_apply.{u} (n : ℕ) :
    (omegaIioOrderIso.{u}).symm n = ⟨n, natCast_lt_omega0 n⟩ := by rfl

@[simp, grind =]
lemma omegaIioOrderIso_natCast.{u} (n : ℕ) :
    omegaIioOrderIso.{u} ⟨n, natCast_lt_omega0 n⟩ = n :=
  omegaIioOrderIso.apply_symm_apply n

@[simp, grind =]
lemma natCast_omegaIioOrderIso.{u} (α : Iio (omega0 : _root_.Ordinal.{u})) :
    (omegaIioOrderIso.{u} α : _root_.Ordinal.{u}) = α.1 :=
  (lt_omega0.mp α.2).choose_spec.symm

end Ordinal

/-- Lift $a : \mathbb{N} \to X$ to a hypersequence $\omega \to X$ via `Ordinal.omegaIioOrderIso`. -/
noncomputable def omegaHyperseq.{u, v} {X : Type v} (a : ℕ → X) :
    Iio (_root_.Ordinal.omega0 : _root_.Ordinal.{u}) → X :=
  fun α ↦ a (Ordinal.omegaIioOrderIso α)

lemma omegaHyperseq_def.{u, v} {X : Type v} (a : ℕ → X) :
    omegaHyperseq.{u, v} a = fun α ↦ a (Ordinal.omegaIioOrderIso α) := by rfl

@[simp, grind =]
lemma omegaHyperseq_apply.{u, v} {X : Type v} (a : ℕ → X)
    (α : Iio (_root_.Ordinal.omega0 : _root_.Ordinal.{u})) :
    omegaHyperseq.{u, v} a α = a (Ordinal.omegaIioOrderIso α) := by rfl

@[grind =]
lemma omegaHyperseq_symm.{u, v} {X : Type v} (a : ℕ → X) (n : ℕ) :
    omegaHyperseq.{u, v} a (Ordinal.omegaIioOrderIso.symm n) = a n := by simp

@[grind =]
lemma omegaHyperseq_natCast.{u, v} {X : Type v} (a : ℕ → X) (n : ℕ) :
    omegaHyperseq.{u, v} a ⟨n, _root_.Ordinal.natCast_lt_omega0 n⟩ = a n :=
  omegaHyperseq_symm a n

lemma norm_omegaHyperseq.{u, v} {X : Type v} [SeminormedAddCommGroup X] (a : ℕ → X) :
    (fun α : Iio (_root_.Ordinal.omega0 : _root_.Ordinal.{u}) ↦ ‖omegaHyperseq.{u, v} a α‖) =
      omegaHyperseq.{u, 0} (fun n : ℕ ↦ ‖a n‖) := by rfl

section OmegaSeriesBridge

universe u v

variable {X : Type v} [NormedAddCommGroup X]

private lemma WellOrderedSeries.converges_and_sum_restrictHyperseq_omegaHyperseq_aux
    (a : ℕ → X) :
    ∀ (n : ℕ) (γ : _root_.Ordinal.{u}), γ = n → ∀ (hle : γ ≤ _root_.Ordinal.omega0),
      WellOrderedSeries.Converges (restrictHyperseq (omegaHyperseq.{u, v} a) hle) ∧
      WellOrderedSeries.sum (restrictHyperseq (omegaHyperseq.{u, v} a) hle) =
        seqPartialSum a n
  | 0, γ, hγ, hle => by
    rw [Nat.cast_zero] at hγ; subst hγ
    exact ⟨WellOrderedSeries.converges_zero _,
      (WellOrderedSeries.sum_zero _).trans (seqPartialSum_zero a).symm⟩
  | n + 1, γ, hγ, hle => by
    rw [Nat.cast_add, Nat.cast_one, ← succ_eq_add_one] at hγ; subst hγ
    obtain ⟨hc_n, hsum_n⟩ :=
      WellOrderedSeries.converges_and_sum_restrictHyperseq_omegaHyperseq_aux
        a n (n : _root_.Ordinal.{u}) rfl (_root_.Ordinal.natCast_lt_omega0 n).le
    refine ⟨(WellOrderedSeries.converges_succ_iff _).mpr hc_n, ?_⟩
    rw [WellOrderedSeries.sum_succ _ hc_n, restrictHyperseq_restrictHyperseq, hsum_n,
      seqPartialSum_succ, restrictHyperseq_apply, omegaHyperseq_natCast]

/-- Every finite restriction of `omegaHyperseq a` to $n < \omega$ converges. -/
theorem WellOrderedSeries.converges_restrictHyperseq_omegaHyperseq (a : ℕ → X) (n : ℕ) :
    WellOrderedSeries.Converges
      (restrictHyperseq (omegaHyperseq.{u, v} a) (_root_.Ordinal.natCast_lt_omega0.{u} n).le) :=
  (WellOrderedSeries.converges_and_sum_restrictHyperseq_omegaHyperseq_aux.{u, v}
    a n n rfl (_root_.Ordinal.natCast_lt_omega0 n).le).1

/-- The restricted sum of `omegaHyperseq a` over $n < \omega$ equals `seqPartialSum a n`. -/
@[simp, grind =]
theorem WellOrderedSeries.sum_restrictHyperseq_omegaHyperseq (a : ℕ → X) (n : ℕ) :
    WellOrderedSeries.sum
      (restrictHyperseq (omegaHyperseq.{u, v} a) (_root_.Ordinal.natCast_lt_omega0.{u} n).le) =
      seqPartialSum a n :=
  (WellOrderedSeries.converges_and_sum_restrictHyperseq_omegaHyperseq_aux.{u, v}
    a n n rfl (_root_.Ordinal.natCast_lt_omega0 n).le).2

/-- Every finite $n < \omega$ lies in the domain of `largestPartialSum (omegaHyperseq a)`. -/
theorem largestPartialSum_omegaHyperseq_natCast_lt (a : ℕ → X) (n : ℕ) :
    (n : _root_.Ordinal.{u}) < (largestPartialSum (omegaHyperseq.{u, v} a)).dom :=
  (WellOrderedSeries.converges_restrictHyperseq_iff
    (omegaHyperseq.{u, v} a) (_root_.Ordinal.natCast_lt_omega0 n).le).mp
      (WellOrderedSeries.converges_restrictHyperseq_omegaHyperseq a n)

/-- At $n < \omega$, `largestPartialSum (omegaHyperseq a)` evaluates to `seqPartialSum a n`. -/
@[simp, grind =]
theorem largestPartialSum_omegaHyperseq_toFun_natCast (a : ℕ → X) (n : ℕ) :
    (largestPartialSum (omegaHyperseq.{u, v} a)).toFun
      ⟨n, largestPartialSum_omegaHyperseq_natCast_lt.{u, v} a n⟩ = seqPartialSum a n := by
  rw [← WellOrderedSeries.sum_restrictHyperseq_eq (omegaHyperseq.{u, v} a)
    (_root_.Ordinal.natCast_lt_omega0 n).le (largestPartialSum_omegaHyperseq_natCast_lt a n),
    WellOrderedSeries.sum_restrictHyperseq_omegaHyperseq]

/-- The domain of `largestPartialSum (omegaHyperseq a)` is at least $\omega$. -/
theorem omega0_le_largestPartialSum_omegaHyperseq_dom (a : ℕ → X) :
    (_root_.Ordinal.omega0 : _root_.Ordinal.{u}) ≤
      (largestPartialSum (omegaHyperseq.{u, v} a)).dom := by
  by_contra hnot
  obtain ⟨n, hn⟩ := _root_.Ordinal.lt_omega0.mp (not_le.mp hnot)
  have hn_lt := largestPartialSum_omegaHyperseq_natCast_lt.{u, v} a n
  rw [← hn] at hn_lt
  exact (lt_irrefl _ hn_lt).elim

/-- `dom (largestPartialSum (omegaHyperseq a))` is either $\omega$ or $\omega + 1$. -/
theorem largestPartialSum_omegaHyperseq_dom_eq_omega0_or_succ (a : ℕ → X) :
    (largestPartialSum (omegaHyperseq.{u, v} a)).dom = _root_.Ordinal.omega0 ∨
      (largestPartialSum (omegaHyperseq.{u, v} a)).dom = succ _root_.Ordinal.omega0 := by
  rcases largestPartialSum_dom_eq_succ_or_isSuccLimit (omegaHyperseq.{u, v} a) with
    hsucc | ⟨_, hle⟩
  · exact Or.inr hsucc
  · exact Or.inl (le_antisymm hle (omega0_le_largestPartialSum_omegaHyperseq_dom a))

/-- `dom (largestPartialSum (omegaHyperseq a)) = ω` iff `omegaHyperseq a` diverges. -/
theorem largestPartialSum_omegaHyperseq_dom_eq_omega0_iff_diverges {a : ℕ → X} :
    (largestPartialSum (omegaHyperseq.{u, v} a)).dom = _root_.Ordinal.omega0 ↔
      WellOrderedSeries.Diverges (omegaHyperseq.{u, v} a) :=
  ⟨fun hdom ↦ ⟨hdom.symm ▸ _root_.Ordinal.isSuccLimit_omega0, hdom.le⟩,
    fun ⟨_, hle⟩ ↦ le_antisymm hle (omega0_le_largestPartialSum_omegaHyperseq_dom a)⟩

/-- `dom (largestPartialSum (omegaHyperseq a)) = ω + 1` iff `omegaHyperseq a` converges. -/
theorem largestPartialSum_omegaHyperseq_dom_eq_succ_iff_converges {a : ℕ → X} :
    (largestPartialSum (omegaHyperseq.{u, v} a)).dom = succ _root_.Ordinal.omega0 ↔
      WellOrderedSeries.Converges (omegaHyperseq.{u, v} a) :=
  (WellOrderedSeries.converges_iff (omegaHyperseq.{u, v} a)).symm

private lemma WellOrderedSeries.converges_restrictHyperseq_omegaHyperseq_of_lt (a : ℕ → X)
    (α : _root_.Ordinal.{u}) (hα : α < _root_.Ordinal.omega0) :
    WellOrderedSeries.Converges (restrictHyperseq (omegaHyperseq.{u, v} a) hα.le) := by
  obtain ⟨n, rfl⟩ := _root_.Ordinal.lt_omega0.mp hα
  exact WellOrderedSeries.converges_restrictHyperseq_omegaHyperseq a n

namespace WellOrderedSeries

/-- Initial-segment sums of `omegaHyperseq a` have ordinal limit $L$ at $\omega$ iff
`HasSeqSum a L`. -/
theorem hasOrdinalLimit_omegaHyperseq_iff_hasSeqSum (a : ℕ → X) (L : X) :
    HasOrdinalLimit
      (fun α : Iio (_root_.Ordinal.omega0 : _root_.Ordinal.{u}) ↦
        sum (restrictHyperseq (omegaHyperseq.{u, v} a) α.2.le))
      _root_.Ordinal.omega0 le_rfl L ↔ HasSeqSum a L := by
  rw [hasOrdinalLimit_iff, hasSeqSum_iff, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨α₀, hα₀, hεα⟩ := h ε hε
    obtain ⟨n₀, rfl⟩ := _root_.Ordinal.lt_omega0.mp hα₀
    refine ⟨n₀, fun n hn ↦ ?_⟩
    have hdist := hεα n (_root_.Ordinal.natCast_lt_omega0 n) (Nat.cast_le.mpr hn)
    rw [dist_comm, dist_eq_norm]
    rwa [sum_restrictHyperseq_omegaHyperseq] at hdist
  · intro h ε hε
    obtain ⟨n₀, hn₀⟩ := h ε hε
    refine ⟨n₀, _root_.Ordinal.natCast_lt_omega0 n₀, fun α hα hα₀ ↦ ?_⟩
    obtain ⟨n, rfl⟩ := _root_.Ordinal.lt_omega0.mp hα
    have hdist := hn₀ n (Nat.cast_le.mp hα₀)
    rw [sum_restrictHyperseq_omegaHyperseq, ← dist_eq_norm, dist_comm]
    exact hdist

/-- `omegaHyperseq a` converges over $\omega$ iff `IsSeqSummable a`. -/
theorem converges_omegaHyperseq_iff {a : ℕ → X} :
    Converges (omegaHyperseq.{u, v} a) ↔ IsSeqSummable a := by
  rw [converges_of_isSuccLimit_iff _root_.Ordinal.isSuccLimit_omega0
    (converges_restrictHyperseq_omegaHyperseq_of_lt a), isSeqSummable_def]
  exact exists_congr fun L ↦ by
    simpa only [hasOrdinalLimit_iff] using hasOrdinalLimit_omegaHyperseq_iff_hasSeqSum a L

/-- `omegaHyperseq a` diverges over $\omega$ iff `¬ IsSeqSummable a`. -/
theorem diverges_omegaHyperseq_iff {a : ℕ → X} :
    Diverges (omegaHyperseq.{u, v} a) ↔ ¬ IsSeqSummable a := by
  rw [diverges_iff_not_converges, converges_omegaHyperseq_iff]

/-- If `HasSeqSum a s`, then `omegaHyperseq a` converges over $\omega$. -/
theorem HasSeqSum.converges_omegaHyperseq {a : ℕ → X} {s : X} (h : HasSeqSum a s) :
    Converges (omegaHyperseq.{u, v} a) :=
  converges_omegaHyperseq_iff.mpr h.isSeqSummable

/-- If `HasSeqSum a s`, then `sum (omegaHyperseq a) = s`. -/
theorem HasSeqSum.sum_omegaHyperseq_eq {a : ℕ → X} {s : X} (h : HasSeqSum a s) :
    sum (omegaHyperseq.{u, v} a) = s :=
  sum_eq_of_isSuccLimit_tendsto _root_.Ordinal.isSuccLimit_omega0
    (converges_restrictHyperseq_omegaHyperseq_of_lt a)
    ((hasOrdinalLimit_iff _ _ _ _).mp ((hasOrdinalLimit_omegaHyperseq_iff_hasSeqSum a s).mpr h))

/-- If `IsSeqSummable a`, then `sum (omegaHyperseq a) = seqTsum a`. -/
theorem sum_omegaHyperseq_eq_seqTsum {a : ℕ → X} (ha : IsSeqSummable a) :
    sum (omegaHyperseq.{u, v} a) = seqTsum a :=
  HasSeqSum.sum_omegaHyperseq_eq ha.hasSeqSum_seqTsum

/-- If `Summable a`, then `omegaHyperseq a` converges over $\omega$. -/
theorem Summable.converges_omegaHyperseq {a : ℕ → X} (ha : _root_.Summable a) :
    Converges (omegaHyperseq.{u, v} a) :=
  HasSeqSum.converges_omegaHyperseq (HasSum.hasSeqSum ha.hasSum)

/-- If `Summable a`, then `sum (omegaHyperseq a) = ∑' i, a i`. -/
theorem Summable.sum_omegaHyperseq_eq_tsum {a : ℕ → X} (ha : _root_.Summable a) :
    sum (omegaHyperseq.{u, v} a) = ∑' i, a i :=
  HasSeqSum.sum_omegaHyperseq_eq (HasSum.hasSeqSum ha.hasSum)

/-- `omegaHyperseq a` absolutely converges over $\omega$ iff `IsSeqAbsSummable a`. -/
theorem absConverges_omegaHyperseq_iff {a : ℕ → X} :
    AbsConverges (omegaHyperseq.{u, v} a) ↔ IsSeqAbsSummable a := by
  rw [absConverges_iff, norm_omegaHyperseq, converges_omegaHyperseq_iff, isSeqAbsSummable_iff]

/-- `omegaHyperseq a` absolutely converges over $\omega$ iff `Summable (fun i ↦ ‖a i‖)`. -/
theorem absConverges_omegaHyperseq_iff_summable_norm {a : ℕ → X} :
    AbsConverges (omegaHyperseq.{u, v} a) ↔ _root_.Summable (fun i ↦ ‖a i‖) := by
  rw [absConverges_omegaHyperseq_iff, isSeqAbsSummable_iff_summable_norm]

/-- If `IsSeqAbsSummable a`, then `sum (‖omegaHyperseq a ·‖) = seqTsum (‖a ·‖)`. -/
theorem sum_norm_omegaHyperseq_eq_seqTsum {a : ℕ → X} (ha : IsSeqAbsSummable a) :
    sum (fun α ↦ ‖omegaHyperseq.{u, v} a α‖) = seqTsum (fun i ↦ ‖a i‖) := by
  rw [norm_omegaHyperseq]
  exact sum_omegaHyperseq_eq_seqTsum ((isSeqAbsSummable_iff a).mp ha)

/-- If `Summable (‖a ·‖)`, then `sum (‖omegaHyperseq a ·‖) = ∑' i, ‖a i‖`. -/
theorem sum_norm_omegaHyperseq_eq_tsum {a : ℕ → X}
    (ha : _root_.Summable (fun i ↦ ‖a i‖)) :
    sum (fun α ↦ ‖omegaHyperseq.{u, v} a α‖) = ∑' i, ‖a i‖ := by
  rw [norm_omegaHyperseq]
  exact Summable.sum_omegaHyperseq_eq_tsum ha

end WellOrderedSeries
end OmegaSeriesBridge

section IndicatorSplitting

universe u v

variable {X : Type v} [NormedAddCommGroup X]

namespace WellOrderedSeries

/-- Finite partial-sum decomposition along $S \subseteq \mathbb{N}$ and $S^c$ for
`omegaHyperseq`. -/
theorem sum_restrictHyperseq_omegaHyperseq_eq_add_indicator_compl
    (a : ℕ → X) (S : Set ℕ) (n : ℕ) :
    sum (restrictHyperseq (omegaHyperseq.{u, v} a) (_root_.Ordinal.natCast_lt_omega0 n).le) =
      sum (restrictHyperseq (omegaHyperseq.{u, v} (S.indicator a))
        (_root_.Ordinal.natCast_lt_omega0 n).le) +
      sum (restrictHyperseq (omegaHyperseq.{u, v} (Sᶜ.indicator a))
        (_root_.Ordinal.natCast_lt_omega0 n).le) := by
  simp only [sum_restrictHyperseq_omegaHyperseq, seqPartialSum_indicator_add_compl]

/-- Convergence of both `S.indicator a` and `Sᶜ.indicator a` over $\omega$ implies convergence of
`omegaHyperseq a`. -/
theorem Converges.omegaHyperseq_of_indicator_compl {a : ℕ → X} {S : Set ℕ}
    (hS : Converges (omegaHyperseq.{u, v} (S.indicator a)))
    (hSc : Converges (omegaHyperseq.{u, v} (Sᶜ.indicator a))) :
    Converges (omegaHyperseq.{u, v} a) := by
  rw [converges_omegaHyperseq_iff] at hS hSc ⊢
  exact IsSeqSummable.of_indicator_compl hS hSc

/-- Additive splitting of `sum (omegaHyperseq a)` along $S$ and $S^c$ when both parts converge. -/
theorem sum_omegaHyperseq_eq_add_indicator_compl {a : ℕ → X} {S : Set ℕ}
    (hS : Converges (omegaHyperseq.{u, v} (S.indicator a)))
    (hSc : Converges (omegaHyperseq.{u, v} (Sᶜ.indicator a))) :
    sum (omegaHyperseq.{u, v} a) =
      sum (omegaHyperseq.{u, v} (S.indicator a)) +
        sum (omegaHyperseq.{u, v} (Sᶜ.indicator a)) := by
  have ha := Converges.omegaHyperseq_of_indicator_compl hS hSc
  rw [converges_omegaHyperseq_iff] at hS hSc ha
  rw [sum_omegaHyperseq_eq_seqTsum ha, sum_omegaHyperseq_eq_seqTsum hS,
    sum_omegaHyperseq_eq_seqTsum hSc]
  exact seqTsum_eq_add_indicator_compl hS hSc

/-- Absolute convergence of `omegaHyperseq a` implies that of `omegaHyperseq (S.indicator a)`. -/
theorem AbsConverges.omegaHyperseq_indicator {a : ℕ → X}
    (ha : AbsConverges (omegaHyperseq.{u, v} a)) (S : Set ℕ) :
    AbsConverges (omegaHyperseq.{u, v} (S.indicator a)) := by
  rw [absConverges_omegaHyperseq_iff] at ha ⊢; exact ha.indicator S

/-- Absolute convergence of `omegaHyperseq a` implies that of `omegaHyperseq (Sᶜ.indicator a)`. -/
theorem AbsConverges.omegaHyperseq_indicator_compl {a : ℕ → X}
    (ha : AbsConverges (omegaHyperseq.{u, v} a)) (S : Set ℕ) :
    AbsConverges (omegaHyperseq.{u, v} (Sᶜ.indicator a)) :=
  ha.omegaHyperseq_indicator Sᶜ

/-- Absolute convergence of both $S$- and $S^c$-indicator parts implies that of
`omegaHyperseq a`. -/
theorem AbsConverges.omegaHyperseq_of_indicator_compl {a : ℕ → X} {S : Set ℕ}
    (hS : AbsConverges (omegaHyperseq.{u, v} (S.indicator a)))
    (hSc : AbsConverges (omegaHyperseq.{u, v} (Sᶜ.indicator a))) :
    AbsConverges (omegaHyperseq.{u, v} a) := by
  rw [absConverges_omegaHyperseq_iff] at hS hSc ⊢
  exact (isSeqAbsSummable_iff_indicator_and_compl S a).mpr ⟨hS, hSc⟩

/-- `omegaHyperseq a` absolutely converges iff both its $S$- and $S^c$-indicator parts do. -/
theorem absConverges_omegaHyperseq_iff_indicator_and_compl (S : Set ℕ) (a : ℕ → X) :
    AbsConverges (omegaHyperseq.{u, v} a) ↔
      AbsConverges (omegaHyperseq.{u, v} (S.indicator a)) ∧
        AbsConverges (omegaHyperseq.{u, v} (Sᶜ.indicator a)) :=
  ⟨fun ha ↦ ⟨ha.omegaHyperseq_indicator S, ha.omegaHyperseq_indicator_compl S⟩,
    fun ⟨hS, hSc⟩ ↦ AbsConverges.omegaHyperseq_of_indicator_compl hS hSc⟩

/-- The singleton indicator series `omegaHyperseq ({k₀}.indicator a)` sums to `a k₀`. -/
@[grind =]
theorem sum_omegaHyperseq_indicator_singleton (a : ℕ → X) (k₀ : ℕ) :
    sum (omegaHyperseq.{u, v} (({k₀} : Set ℕ).indicator a)) = a k₀ :=
  HasSeqSum.sum_omegaHyperseq_eq (hasSeqSum_indicator_singleton a k₀)

/-- The single-term series `omegaHyperseq (Pi.single k₀ x)` sums to `x`. -/
@[simp, grind =]
theorem sum_omegaHyperseq_pi_single (k₀ : ℕ) (x : X) :
    sum (omegaHyperseq.{u, v} (Pi.single k₀ x)) = x := by
  simpa only [Set.indicator_singleton] using
    sum_omegaHyperseq_indicator_singleton.{u, v} (fun _ : ℕ ↦ x) k₀

/-- Deleting a single index $k_0$ preserves absolute convergence of `omegaHyperseq a`. -/
theorem AbsConverges.omegaHyperseq_puncturedSeq_iff {a : ℕ → X} {k₀ : ℕ} :
    AbsConverges (omegaHyperseq.{u, v} (puncturedSeq a k₀)) ↔
      AbsConverges (omegaHyperseq.{u, v} a) := by
  rw [absConverges_omegaHyperseq_iff, absConverges_omegaHyperseq_iff,
    isSeqAbsSummable_puncturedSeq_iff]

/-- Compressing an absolutely convergent `omegaHyperseq a` along `Nat.nth (· ∈ S)` preserves
absolute convergence. -/
theorem AbsConverges.omegaHyperseq_natNth {a : ℕ → X} {S : Set ℕ}
    (ha : AbsConverges (omegaHyperseq.{u, v} a)) (hS : S.Infinite) :
    AbsConverges (omegaHyperseq.{u, v} (fun n ↦ a (Nat.nth (· ∈ S) n))) := by
  rw [absConverges_omegaHyperseq_iff] at ha ⊢; exact ha.comp_natNth hS

section Complete

variable [CompleteSpace X]

/-- In a complete normed group, an absolutely convergent `omegaHyperseq a` splits across $S$ and
$S^c$. -/
theorem AbsConverges.sum_omegaHyperseq_eq_add_indicator_compl {a : ℕ → X}
    (ha : AbsConverges (omegaHyperseq.{u, v} a)) (S : Set ℕ) :
    sum (omegaHyperseq.{u, v} a) =
      sum (omegaHyperseq.{u, v} (S.indicator a)) +
        sum (omegaHyperseq.{u, v} (Sᶜ.indicator a)) :=
  WellOrderedSeries.sum_omegaHyperseq_eq_add_indicator_compl
    (ha.omegaHyperseq_indicator S).converges
    (ha.omegaHyperseq_indicator_compl S).converges

/-- Subtracting the $S^c$-part from an absolutely convergent `omegaHyperseq a` gives the
$S$-part. -/
theorem AbsConverges.sum_omegaHyperseq_eq_sub_indicator_compl {a : ℕ → X}
    (ha : AbsConverges (omegaHyperseq.{u, v} a)) (S : Set ℕ) :
    sum (omegaHyperseq.{u, v} (S.indicator a)) =
      sum (omegaHyperseq.{u, v} a) -
        sum (omegaHyperseq.{u, v} (Sᶜ.indicator a)) :=
  eq_sub_of_add_eq (ha.sum_omegaHyperseq_eq_add_indicator_compl S).symm

/-- For absolutely convergent `omegaHyperseq a`, the `{k₀}ᶜ`-indicator sum equals the
`puncturedSeq` sum. -/
theorem AbsConverges.sum_omegaHyperseq_indicator_compl_singleton {a : ℕ → X}
    (ha : AbsConverges (omegaHyperseq.{u, v} a)) (k₀ : ℕ) :
    sum (omegaHyperseq.{u, v} (({k₀} : Set ℕ)ᶜ.indicator a)) =
      sum (omegaHyperseq.{u, v} (puncturedSeq a k₀)) := by
  have ha_seq : IsSeqAbsSummable a := absConverges_omegaHyperseq_iff.mp ha
  have hp_seq : IsSeqAbsSummable (puncturedSeq a k₀) :=
    (isSeqAbsSummable_puncturedSeq_iff a k₀).mpr ha_seq
  rw [sum_omegaHyperseq_eq_seqTsum (ha_seq.indicator {k₀}ᶜ).isSeqSummable,
    sum_omegaHyperseq_eq_seqTsum hp_seq.isSeqSummable]
  exact seqTsum_indicator_compl_singleton a k₀

/-- Single-element deletion identity:
`sum (omegaHyperseq a) = sum (omegaHyperseq (puncturedSeq a k₀)) + a k₀`. -/
theorem AbsConverges.sum_omegaHyperseq_eq_puncturedSeq_add {a : ℕ → X}
    (ha : AbsConverges (omegaHyperseq.{u, v} a)) (k₀ : ℕ) :
    sum (omegaHyperseq.{u, v} a) =
      sum (omegaHyperseq.{u, v} (puncturedSeq a k₀)) + a k₀ := by
  rw [ha.sum_omegaHyperseq_eq_add_indicator_compl {k₀},
    sum_omegaHyperseq_indicator_singleton,
    ha.sum_omegaHyperseq_indicator_compl_singleton k₀, add_comm]

/-- For infinite $S \subseteq \mathbb{N}$ and absolutely convergent `omegaHyperseq a`, the
$S$-indicator sum equals the `Nat.nth (· ∈ S)` compressed sum. -/
theorem AbsConverges.sum_omegaHyperseq_indicator_eq_natNth {a : ℕ → X} {S : Set ℕ}
    (ha : AbsConverges (omegaHyperseq.{u, v} a)) (hS : S.Infinite) :
    sum (omegaHyperseq.{u, v} (S.indicator a)) =
      sum (omegaHyperseq.{u, v} (fun n ↦ a (Nat.nth (· ∈ S) n))) := by
  have ha_seq : IsSeqAbsSummable a := absConverges_omegaHyperseq_iff.mp ha
  rw [sum_omegaHyperseq_eq_seqTsum (ha_seq.indicator S).isSeqSummable,
    sum_omegaHyperseq_eq_seqTsum (ha_seq.comp_natNth hS).isSeqSummable]
  exact seqTsum_indicator_eq_seqTsum_natNth hS ha_seq

end Complete

end WellOrderedSeries
end IndicatorSplitting

end OmegaBridge

end PaperLib
