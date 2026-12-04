module

public import PaperLib.Probability.LargeDeviations.BanachCramerWeak

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Data.EReal.Operations

/-!
# Convex Upper Bounds, Exponential Tightness, and the Full Banach Cramér LDP

Compactness of closed convex hulls in Banach spaces (`isCompact_closure_convexHull`, Mazur's
theorem), compact convex inner approximations of open convex, closed convex, and finite-dimensional
convex sets (`exists_isCompact_convex_subset_of_convex`), non-asymptotic logarithmic sample-law
upper bounds on convex sets (`inv_mul_log_banachSampleLaw_isCompact_convex_le` and
`inv_mul_log_banachSampleLaw_convex_le`), exponential tightness of empirical sample laws under
all-scale exponential moment integrability (`isExponentiallyTight_banachSampleLaw`), and the
resulting full Banach Cramér large deviation principle (`hasLDP_banachSampleLaw`,
`limsup_banachSampleLaw_isClosed_le`) and rate-function goodness
(`isGoodRateFunction_banachCramerRate_of_forall_integrable_exp`) under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.isCompact_closure_convexHull`.
- `ProbabilityTheory.exists_isCompact_convex_subset_of_convex`.
- `ProbabilityTheory.inv_mul_log_banachSampleLaw_isCompact_convex_le`,
  `ProbabilityTheory.inv_mul_log_banachSampleLaw_convex_le`.
- `ProbabilityTheory.isExponentiallyTight_banachSampleLaw`,
  `ProbabilityTheory.hasLDP_banachSampleLaw`,
  `ProbabilityTheory.limsup_banachSampleLaw_isClosed_le`,
  `ProbabilityTheory.isGoodRateFunction_banachCramerRate_of_forall_integrable_exp`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Mazur's theorem and compact convex inner approximations -/

section ConvexCompactness

private def simplexSet (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private lemma isCompact_simplexSet (ι : Type*) [Fintype ι] : IsCompact (simplexSet ι) := by
  have hsum_cont : Continuous (fun w : ι → ℝ ↦ ∑ i, w i) := by
    suffices ∀ s : Finset ι, Continuous (fun w : ι → ℝ ↦ ∑ i ∈ s, w i) from this Finset.univ
    intro s
    induction s using Finset.cons_induction with
    | empty => exact continuous_const
    | cons a t ha ih =>
        simpa only [Finset.sum_cons, Function.comp_def] using
          continuous_add.comp ((continuous_apply a).prodMk ih)
  have hclosed : IsClosed (simplexSet ι) := by
    have heq : simplexSet ι =
        (⋂ i : ι, {w : ι → ℝ | (0 : ℝ) ≤ w i}) ∩ {w : ι → ℝ | ∑ i, w i = (1 : ℝ)} := by
      ext w; simp [simplexSet]
    rw [heq]
    exact IsClosed.inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq hsum_cont continuous_const)
  refine (isCompact_univ_pi
    fun _ : ι ↦ isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).of_isClosed_subset hclosed ?_
  exact fun w hw i _ ↦
    ⟨hw.1 i, hw.2 ▸ Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)⟩

/-- **Mazur's compactness theorem** (Rudin, *Functional Analysis*, Theorem 3.20): in a real
Banach space `E`, the closure of the convex hull of any compact set `K ⊆ E` is compact. -/
theorem isCompact_closure_convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {K : Set E} (hK : IsCompact K) :
    IsCompact (closure (convexHull ℝ K)) :=
  isCompact_iff_totallyBounded_isComplete.mpr
    ⟨hK.totallyBounded.convexHull.closure, isClosed_closure.isComplete⟩

private lemma isCompact_convexHull_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K₀ : Set E} (hK₀ : IsCompact K₀) :
    IsCompact (convexHull ℝ K₀) := by
  rcases K₀.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  let d : ℕ := Module.finrank ℝ E
  let dom : Set ((Fin (d + 1) → ℝ) × (Fin (d + 1) → E)) :=
    simplexSet (Fin (d + 1)) ×ˢ Set.univ.pi (fun _ ↦ K₀)
  have hdom : IsCompact dom :=
    (isCompact_simplexSet (Fin (d + 1))).prod (isCompact_univ_pi fun _ ↦ hK₀)
  let comb : (Fin (d + 1) → ℝ) × (Fin (d + 1) → E) → E :=
    fun p ↦ ∑ i : Fin (d + 1), p.1 i • p.2 i
  have hcomb_cont : Continuous comb := by fun_prop
  have himg : comb '' dom = convexHull ℝ K₀ := by
    ext x
    constructor
    · rintro ⟨⟨w, y⟩, ⟨⟨hw0, hw1⟩, hy⟩, rfl⟩
      exact (convex_convexHull ℝ K₀).sum_mem (fun i _ ↦ hw0 i) hw1
        fun i _ ↦ subset_convexHull ℝ K₀ (hy i trivial)
    · intro hx
      obtain ⟨ι, hfin, z, w, hzK, hind, hw_pos, hw1, hsum⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ Fintype.card (Fin (d + 1)) :=
        (le_trans hind.card_le_finrank_succ
          (Nat.add_le_add_right (Submodule.finrank_le _) 1)).trans_eq
            (Fintype.card_fin (d + 1)).symm
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
      classical
      let w' : Fin (d + 1) → ℝ := fun j ↦
        if hj : ∃ i : ι, e i = j then w hj.choose else 0
      let y' : Fin (d + 1) → E := fun j ↦
        if hj : ∃ i : ι, e i = j then z hj.choose else x₀
      have hw'_val : ∀ i : ι, w' (e i) = w i := fun i ↦ by
        have hex : ∃ i' : ι, e i' = e i := ⟨i, rfl⟩
        have heq : w' (e i) = w hex.choose := by dsimp [w']; split_ifs; rfl
        exact heq.trans (congrArg w (e.injective hex.choose_spec))
      have hy'_val : ∀ i : ι, y' (e i) = z i := fun i ↦ by
        have hex : ∃ i' : ι, e i' = e i := ⟨i, rfl⟩
        have heq : y' (e i) = z hex.choose := by dsimp [y']; split_ifs; rfl
        exact heq.trans (congrArg z (e.injective hex.choose_spec))
      have hw'_nonneg : ∀ j : Fin (d + 1), 0 ≤ w' j := fun j ↦ by
        dsimp [w']; split_ifs with hj
        · exact (hw_pos hj.choose).le
        · exact le_rfl
      have hw'_sum : ∑ j : Fin (d + 1), w' j = 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
          Finset.sum_image (fun a _ b _ hab ↦ e.injective hab)]
        · simpa [hw'_val] using hw1
        · intro j _ hj_not
          have hex : ¬ ∃ i : ι, e i = j := by
            rintro ⟨i, rfl⟩; exact hj_not (Finset.mem_image_of_mem e (Finset.mem_univ i))
          dsimp [w']; split_ifs; rfl
      have hy'_mem : y' ∈ Set.univ.pi (fun _ ↦ K₀) := fun j _ ↦ by
        dsimp [y']; split_ifs with hj
        · exact hzK (mem_range_self _)
        · exact hx₀
      refine ⟨⟨w', y'⟩, ⟨⟨hw'_nonneg, hw'_sum⟩, hy'_mem⟩, ?_⟩
      dsimp [comb]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
        Finset.sum_image (fun a _ b _ hab ↦ e.injective hab)]
      · simpa [hw'_val, hy'_val] using hsum
      · intro j _ hj_not
        have hex : ¬ ∃ i : ι, e i = j := by
          rintro ⟨i, rfl⟩; exact hj_not (Finset.mem_image_of_mem e (Finset.mem_univ i))
        have hw0 : w' j = 0 := by dsimp [w']; split_ifs; rfl
        simp [hw0]
  rw [← himg]
  exact hdom.image hcomb_cont

private lemma exists_isCompact_convex_subset_of_isOpen_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {K₀ C : Set E}
    (hK₀ : IsCompact K₀) (hC_open : IsOpen C) (hC_conv : Convex ℝ C) (hK₀C : K₀ ⊆ C) :
    ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧ K₀ ⊆ K ∧ K ⊆ C := by
  rcases K₀.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨∅, isCompact_empty, convex_empty, empty_subset _, empty_subset _⟩
  let C₀ : Set E := closure (convexHull ℝ K₀)
  have hC₀_cpt : IsCompact C₀ := isCompact_closure_convexHull hK₀
  have hC₀_conv : Convex ℝ C₀ := (convex_convexHull ℝ K₀).closure
  have hK₀_C₀ : K₀ ⊆ C₀ := (subset_convexHull ℝ K₀).trans subset_closure
  have hball_ex : ∀ w : K₀, ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall (w : E) δ ⊆ C := fun w ↦
    Metric.nhds_basis_closedBall.mem_iff.mp (hC_open.mem_nhds (hK₀C w.2))
  choose δ hδ_pos hδ_sub using hball_ex
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀
  obtain ⟨s, _, hcover⟩ := isCompact_univ.elim_nhds_subcover
    (fun w : K₀ ↦ Subtype.val ⁻¹' Metric.ball (w : E) (δ w))
    (fun w _ ↦ (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds
      (Metric.mem_ball_self (hδ_pos w)))
  let B : s → Set E := fun w ↦ Metric.closedBall ((w : K₀) : E) (δ w) ∩ C₀
  have hB_cpt : ∀ w : s, IsCompact (B w) := fun w ↦
    hC₀_cpt.inter_left Metric.isClosed_closedBall
  have hB_conv : ∀ w : s, Convex ℝ (B w) := fun w ↦
    (convex_closedBall ((w : K₀) : E) (δ w)).inter hC₀_conv
  have hB_mem_self : ∀ w : s, ((w : K₀) : E) ∈ B w := fun w ↦
    ⟨Metric.mem_closedBall_self (hδ_pos w).le, hK₀_C₀ (w : K₀).2⟩
  let dom : Set ((s → ℝ) × (∀ w : s, E)) :=
    simplexSet s ×ˢ Set.univ.pi (fun w : s ↦ B w)
  have hdom : IsCompact dom :=
    (isCompact_simplexSet s).prod (isCompact_univ_pi hB_cpt)
  let comb : (s → ℝ) × (∀ w : s, E) → E := fun p ↦ ∑ w : s, p.1 w • p.2 w
  have hcomb_cont : Continuous comb := by fun_prop
  refine ⟨comb '' dom, hdom.image hcomb_cont, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨t₁, y₁⟩, ⟨⟨ht₁_nn, ht₁_sum⟩, hy₁⟩, rfl⟩
      _ ⟨⟨t₂, y₂⟩, ⟨⟨ht₂_nn, ht₂_sum⟩, hy₂⟩, rfl⟩ a b ha hb hab
    let t : s → ℝ := fun w ↦ a * t₁ w + b * t₂ w
    have ht_nn : ∀ w : s, 0 ≤ t w := fun w ↦ by
      dsimp [t]; positivity [ht₁_nn w, ht₂_nn w]
    have ht_sum : ∑ w : s, t w = 1 := by
      simp only [t, Finset.sum_add_distrib, ← Finset.mul_sum, ht₁_sum, ht₂_sum]
      linarith
    let y : ∀ w : s, E := fun w ↦
      if ht0 : t w = 0 then y₁ w
      else ((a * t₁ w) / t w) • y₁ w + ((b * t₂ w) / t w) • y₂ w
    have hy_mem : y ∈ Set.univ.pi (fun w : s ↦ B w) := fun w _ ↦ by
      dsimp [y]; split_ifs with ht0
      · exact hy₁ w trivial
      · have htw_pos : 0 < t w := lt_of_le_of_ne (ht_nn w) (Ne.symm ht0)
        refine hB_conv w (hy₁ w trivial) (hy₂ w trivial)
          (div_nonneg (mul_nonneg ha (ht₁_nn w)) htw_pos.le)
          (div_nonneg (mul_nonneg hb (ht₂_nn w)) htw_pos.le) ?_
        rw [← add_div, div_self htw_pos.ne']
    refine ⟨⟨t, y⟩, ⟨⟨ht_nn, ht_sum⟩, hy_mem⟩, ?_⟩
    have hterm : ∀ w : s, t w • y w = (a * t₁ w) • y₁ w + (b * t₂ w) • y₂ w := fun w ↦ by
      dsimp [y]; split_ifs with ht0
      · have hsum0 : a * t₁ w + b * t₂ w = 0 := ht0
        have ha1 : a * t₁ w = 0 :=
          le_antisymm (by linarith [mul_nonneg hb (ht₂_nn w)]) (mul_nonneg ha (ht₁_nn w))
        have hb1 : b * t₂ w = 0 :=
          le_antisymm (by linarith [mul_nonneg ha (ht₁_nn w)]) (mul_nonneg hb (ht₂_nn w))
        simp [ht0, ha1, hb1]
      · rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ ht0, mul_div_cancel₀ _ ht0]
    dsimp [comb]
    simp_rw [hterm, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  · intro x hxK₀
    obtain ⟨w₀, hw₀s, hxw₀⟩ := mem_iUnion₂.mp (hcover (mem_univ (⟨x, hxK₀⟩ : K₀)))
    let w₀' : s := ⟨w₀, hw₀s⟩
    have hxB : x ∈ B w₀' :=
      ⟨Metric.ball_subset_closedBall hxw₀, hK₀_C₀ hxK₀⟩
    classical
    let t : s → ℝ := fun w ↦ if w = w₀' then 1 else 0
    let y : ∀ w : s, E := fun w ↦ if w = w₀' then x else ((w : K₀) : E)
    refine ⟨⟨t, y⟩, ⟨⟨fun w ↦ by dsimp [t]; split_ifs <;> norm_num, ?_⟩, fun w _ ↦ ?_⟩, ?_⟩
    · simp [t]
    · dsimp [y]; split_ifs with h
      · rw [h]; exact hxB
      · exact hB_mem_self w
    · dsimp [comb]
      rw [Finset.sum_eq_single w₀']
      · simp [t, y]
      · intro w _ hw
        simp [t, hw]
      · intro hw_not
        exact absurd (Finset.mem_univ w₀') hw_not
  · rintro _ ⟨⟨t, y⟩, ⟨⟨ht_nn, ht_sum⟩, hy⟩, rfl⟩
    exact hC_conv.sum_mem (fun w _ ↦ ht_nn w) ht_sum
      fun w _ ↦ hδ_sub w (hy w trivial).1

/-- **Compact convex inner approximation of convex sets in Banach spaces** (Dembo–Zeitouni
Section 6.1 / Zamparo Lemma B.3): if `K₀ ⊆ C` is compact, `C` is convex in a real Banach space
`E`, and `C` is open, closed, or `E` is finite-dimensional, then there exists a compact convex
set `K` with `K₀ ⊆ K` and `K ⊆ C`. -/
theorem exists_isCompact_convex_subset_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K₀ C : Set E} (hK₀ : IsCompact K₀)
    (hC_conv : Convex ℝ C) (hK₀C : K₀ ⊆ C)
    (hC_case : IsOpen C ∨ IsClosed C ∨ FiniteDimensional ℝ E) :
    ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧ K₀ ⊆ K ∧ K ⊆ C := by
  rcases hC_case with hC_open | hC_closed | hfd
  · exact exists_isCompact_convex_subset_of_isOpen_convex hK₀ hC_open hC_conv hK₀C
  · refine ⟨closure (convexHull ℝ K₀), isCompact_closure_convexHull hK₀,
      (convex_convexHull ℝ K₀).closure, (subset_convexHull ℝ K₀).trans subset_closure, ?_⟩
    exact hC_closed.closure_subset_iff.mpr (convexHull_min hK₀C hC_conv)
  · exact ⟨convexHull ℝ K₀, isCompact_convexHull_of_finiteDimensional hK₀,
      convex_convexHull ℝ K₀, subset_convexHull ℝ K₀, convexHull_min hK₀C hC_conv⟩

end ConvexCompactness

/-! ### Non-asymptotic logarithmic upper bounds on convex sets -/

section ConvexUpperBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

private lemma pow_le_banachSampleLaw_of_convex (μ : Measure E) [IsProbabilityMeasure μ]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_meas : MeasurableSet C) (n : ℕ) :
    ∀ {k : ℕ}, 1 ≤ k → (banachSampleLaw μ n C) ^ k ≤ banachSampleLaw μ (k * n) C
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      have hk : 1 ≤ k + 1 := by omega
      calc (banachSampleLaw μ n C) ^ (k + 2)
        _ = (banachSampleLaw μ n C) ^ (k + 1) * banachSampleLaw μ n C := by ring
        _ ≤ banachSampleLaw μ ((k + 1) * n) C * banachSampleLaw μ n C :=
            mul_le_mul_of_nonneg_right (pow_le_banachSampleLaw_of_convex μ hC_conv hC_meas n hk)
              bot_le
        _ ≤ banachSampleLaw μ ((k + 1) * n + n) C :=
            banachSampleLaw_add_ge_mul μ hC_conv hC_meas ((k + 1) * n) n
        _ = banachSampleLaw μ ((k + 2) * n) C := by
            congr 1; ring_nf

private lemma inv_mul_log_banachSampleLaw_le_limsup_of_convex (μ : Measure E)
    [IsProbabilityMeasure μ] {C : Set E} (hC_conv : Convex ℝ C) (hC_meas : MeasurableSet C)
    {n : ℕ} (hn : 0 < n) :
    ((n : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n C) ≤
      limsup (fun m : ℕ ↦ ((m : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ m C)) atTop := by
  let a : ℕ → EReal := fun m ↦ ((m : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ m C)
  have hcoe (m : ℕ) : ((m : ℝ)⁻¹ : EReal) = (((m : ℝ)⁻¹ : ℝ) : EReal) := by
    push_cast; rfl
  have hsubseq : ∀ k : ℕ, 1 ≤ k → a n ≤ a (k * n) := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmono := ENNReal.log_monotone (pow_le_banachSampleLaw_of_convex μ hC_conv hC_meas n hk)
    rw [ENNReal.log_pow] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg (k * n))))
    have hcoeff_real : ((k * n : ℕ) : ℝ)⁻¹ * (k : ℝ) = (n : ℝ)⁻¹ := by
      push_cast; field_simp [hk_pos.ne', hn_pos.ne']
    have hcoeff : (((k * n : ℕ) : ℝ)⁻¹ : EReal) * ((k : ℝ) : EReal) = ((n : ℝ)⁻¹ : EReal) := by
      rw [hcoe (k * n), hcoe n, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
      exact hcoeff_real
    calc a n = (((k * n : ℕ) : ℝ)⁻¹ : EReal) * ((k : ℝ) : EReal) *
              ENNReal.log (banachSampleLaw μ n C) := by rw [hcoeff]
      _ = (((k * n : ℕ) : ℝ)⁻¹ : EReal) *
            (((k : ℝ) : EReal) * ENNReal.log (banachSampleLaw μ n C)) := mul_assoc _ _ _
      _ ≤ a (k * n) := hmul
  have htend_mul : Tendsto (fun k : ℕ ↦ k * n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ le_trans hk (Nat.le_mul_of_pos_right k hn)⟩
  have h1 : a n ≤ limsup (fun k : ℕ ↦ a (k * n)) atTop :=
    (tendsto_const_nhds (x := a n)).limsup_eq.symm.trans_le
      (limsup_le_limsup ((eventually_ge_atTop 1).mono fun k hk ↦ hsubseq k hk))
  refine h1.trans (EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_)
  have hev_c : ∀ᶠ k : ℕ in atTop, a (k * n) < (c : EReal) :=
    htend_mul.eventually (eventually_lt_of_limsup_lt hc)
  exact (limsup_le_limsup (hev_c.mono fun _ h ↦ h.le)).trans_eq tendsto_const_nhds.limsup_eq

/-- **Non-asymptotic Cramér upper bound on compact convex sets**: for any probability measure `μ`
on a real separable Banach space `E`, any compact convex set `K ⊆ E`, and every `n > 0`,
`n⁻¹ * log (banachSampleLaw μ n K) ≤ -sInf (banachCramerRate μ '' K)`. -/
theorem inv_mul_log_banachSampleLaw_isCompact_convex_le [CompleteSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {K : Set E} (hK_cpt : IsCompact K)
    (hK_conv : Convex ℝ K) {n : ℕ} (hn : 0 < n) :
    ((n : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n K) ≤
      -(↑(sInf (banachCramerRate μ '' K)) : EReal) :=
  (inv_mul_log_banachSampleLaw_le_limsup_of_convex μ hK_conv hK_cpt.isClosed.measurableSet hn).trans
    (limsup_banachSampleLaw_isCompact_le μ hK_cpt)

/-- **Non-asymptotic Cramér upper bound on convex sets** (Zamparo Lemma B.3): for any
probability measure `μ` on a real separable Banach space `E`, any measurable convex set `C ⊆ E`
that is open, closed, or in a finite-dimensional space, and every `n > 0`,
`n⁻¹ * log (banachSampleLaw μ n C) ≤ -sInf (banachCramerRate μ '' C)`. -/
theorem inv_mul_log_banachSampleLaw_convex_le [CompleteSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {C : Set E} (hC_meas : MeasurableSet C)
    (hC_conv : Convex ℝ C) (hC_case : IsOpen C ∨ IsClosed C ∨ FiniteDimensional ℝ E)
    {n : ℕ} (hn : 0 < n) :
    ((n : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n C) ≤
      -(↑(sInf (banachCramerRate μ '' C)) : EReal) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcoe : ((n : ℝ)⁻¹ : EReal) = (((n : ℝ)⁻¹ : ℝ) : EReal) := by push_cast; rfl
  by_cases h0 : banachSampleLaw μ n C = 0
  · rw [h0, ENNReal.log_zero, hcoe,
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hn_pos))]
    exact bot_le
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz_rhs ↦ ?_
  by_contra hnot
  push Not at hnot
  have hz := hnot
  have htop : banachSampleLaw μ n C ≠ ∞ := measure_ne_top _ C
  set p : ℝ := (banachSampleLaw μ n C).toReal
  have hp_pos : 0 < p := ENNReal.toReal_pos h0 htop
  have hlog_eq : ENNReal.log (banachSampleLaw μ n C) = (Real.log p : EReal) :=
    ENNReal.log_pos_real h0 htop
  rw [hlog_eq, hcoe, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hz
  have hexp_lt : ENNReal.ofReal (Real.exp ((n : ℝ) * z)) < banachSampleLaw μ n C := by
    have hlt_p : Real.exp ((n : ℝ) * z) < p := by
      rw [← Real.log_lt_log_iff (exp_pos _) hp_pos, Real.log_exp]
      exact (lt_inv_mul_iff₀ hn_pos).mp hz
    calc ENNReal.ofReal (Real.exp ((n : ℝ) * z))
      _ < ENNReal.ofReal p := (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hlt_p
      _ = banachSampleLaw μ n C := ENNReal.ofReal_toReal htop
  have hinner := (Measure.InnerRegularCompactLTTop.innerRegular (μ := banachSampleLaw μ n))
    ⟨hC_meas, htop⟩
  obtain ⟨K₀, hK₀C, hK₀_cpt, hK₀_gt⟩ := hinner _ hexp_lt
  obtain ⟨K, hK_cpt, hK_conv, hK₀K, hKC⟩ :=
    exists_isCompact_convex_subset_of_convex hK₀_cpt hC_conv hK₀C hC_case
  have hK_gt : ENNReal.ofReal (Real.exp ((n : ℝ) * z)) < banachSampleLaw μ n K :=
    lt_of_lt_of_le hK₀_gt (measure_mono hK₀K)
  have hz_le_K : (z : EReal) ≤ ((n : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n K) := by
    have hlog_K := ENNReal.log_monotone hK_gt.le
    rw [ENNReal.log_ofReal_of_pos (exp_pos _), Real.log_exp] at hlog_K
    have hmul := mul_le_mul_of_nonneg_left hlog_K (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le))
    rw [← EReal.coe_mul] at hmul
    refine le_trans (le_of_eq ?_) hmul
    rw [EReal.coe_eq_coe_iff]
    field_simp [hn_pos.ne']
  have hsInf_le : -(↑(sInf (banachCramerRate μ '' K)) : EReal) ≤
      -(↑(sInf (banachCramerRate μ '' C)) : EReal) :=
    EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (sInf_le_sInf (image_mono hKC)))
  have hz_le_rhs : (z : EReal) ≤ -(↑(sInf (banachCramerRate μ '' C)) : EReal) :=
    hz_le_K.trans ((inv_mul_log_banachSampleLaw_isCompact_convex_le μ hK_cpt hK_conv hn).trans
      hsInf_le)
  exact not_lt_of_ge hz_le_rhs hz_rhs

end ConvexUpperBound

/-! ### Exponential tightness and full Banach Cramér LDP -/

section ExponentialTightness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

private lemma lintegral_pi_prod_eq_pow {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∀ n : ℕ, ∫⁻ z : Fin n → α, ∏ i : Fin n, f (z i) ∂(Measure.pi fun _ : Fin n ↦ μ) =
      (∫⁻ u, f u ∂μ) ^ n
  | 0 => by
      have hbody : (fun z : Fin 0 → α ↦ ∏ i : Fin 0, f (z i)) = fun _ ↦ 1 := by
        ext z; simp
      rw [hbody, lintegral_const, Measure.pi_univ]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero]
  | n + 1 => by
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ,
        Fin.insertNthEquiv_apply, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
      rw [lintegral_prod_mul (f := f) (g := fun y : Fin n → α ↦ ∏ x : Fin n, f (y x))
        hf.aemeasurable
        (Finset.aemeasurable_fun_prod _ fun i _ ↦ (hf.comp (measurable_pi_apply i)).aemeasurable),
        lintegral_pi_prod_eq_pow μ hf n, pow_succ']

omit [NormedSpace ℝ E] [BorelSpace E] in
private lemma markov_pi_exp_sum_le (μ : Measure E) [IsProbabilityMeasure μ]
    {g : E → ℝ} (hg_meas : Measurable g) {σ C a : ℝ} (hσ : 0 < σ)
    (hint : Integrable (fun u : E ↦ Real.exp (σ * g u)) μ)
    (hint_le : ∫ u : E, Real.exp (σ * g u) ∂μ ≤ C) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ) {z : Fin n → E | a < ∑ i : Fin n, g (z i)} ≤
      ENNReal.ofReal (C ^ n / Real.exp (σ * a)) := by
  let S : Set (Fin n → E) := {z : Fin n → E | a < ∑ i : Fin n, g (z i)}
  let F : (Fin n → E) → ℝ≥0∞ := fun z ↦ ∏ i : Fin n, ENNReal.ofReal (Real.exp (σ * g (z i)))
  have hF_meas : Measurable F :=
    Finset.measurable_fun_prod _ fun i _ ↦
      ENNReal.measurable_ofReal.comp ((Real.measurable_exp.comp (measurable_const.mul hg_meas)).comp
        (measurable_pi_apply i))
  have hpt : ∀ z ∈ S, ENNReal.ofReal (Real.exp (σ * a)) ≤ F z := fun z hz ↦ by
    have hlt : σ * a < σ * ∑ i : Fin n, g (z i) := mul_lt_mul_of_pos_left hz hσ
    calc ENNReal.ofReal (Real.exp (σ * a))
      _ ≤ ENNReal.ofReal (Real.exp (σ * ∑ i : Fin n, g (z i))) :=
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hlt.le)
      _ = F z := by
          dsimp [F]
          rw [Finset.mul_sum, Real.exp_sum,
            ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (exp_pos _).le]
  have hmarkov : ENNReal.ofReal (Real.exp (σ * a)) * (Measure.pi fun _ : Fin n ↦ μ) S ≤
      ∫⁻ z, F z ∂(Measure.pi fun _ : Fin n ↦ μ) := by
    calc ENNReal.ofReal (Real.exp (σ * a)) * (Measure.pi fun _ : Fin n ↦ μ) S
      _ = ∫⁻ _ in S, ENNReal.ofReal (Real.exp (σ * a)) ∂(Measure.pi fun _ : Fin n ↦ μ) := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ z in S, F z ∂(Measure.pi fun _ : Fin n ↦ μ) := setLIntegral_mono'
          (measurableSet_lt measurable_const
            (Finset.measurable_fun_sum _ fun i _ ↦ hg_meas.comp (measurable_pi_apply i))) hpt
      _ ≤ ∫⁻ z, F z ∂(Measure.pi fun _ : Fin n ↦ μ) := setLIntegral_le_lintegral S F
  have hprod : ∫⁻ z, F z ∂(Measure.pi fun _ : Fin n ↦ μ) ≤ ENNReal.ofReal (C ^ n) := by
    dsimp [F]
    rw [lintegral_pi_prod_eq_pow μ
      (f := fun u : E ↦ ENNReal.ofReal (Real.exp (σ * g u))) (by fun_prop) n,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (exp_pos _).le),
      ← ENNReal.ofReal_pow (integral_nonneg fun _ ↦ (exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (integral_nonneg fun _ ↦ (exp_pos _).le)
      hint_le n)
  have hbound : ENNReal.ofReal (Real.exp (σ * a)) * (Measure.pi fun _ : Fin n ↦ μ) S ≤
      ENNReal.ofReal (C ^ n) := hmarkov.trans hprod
  have hne0 : ENNReal.ofReal (Real.exp (σ * a)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  rw [ENNReal.ofReal_div_of_pos (exp_pos _)]
  refine (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
  rwa [mul_comm]

private lemma exists_trunc_radius_and_core (μ : Measure E) [IsProbabilityMeasure μ]
    [CompleteSpace E]
    (hexp : ∀ σ : ℝ, 0 < σ → Integrable (fun x : E ↦ Real.exp (σ * ‖x‖)) μ)
    (δ M : ℝ) (hδ : 0 < δ) (hM : 0 < M) :
    ∃ (R : ℝ) (C : Set E), 1 ≤ R ∧ IsCompact C ∧ Convex ℝ C ∧ (0 : E) ∈ C ∧
      (∀ y ∈ C, ‖y‖ ≤ R) ∧
      ∀ n : ℕ, 0 < n →
        banachSampleLaw μ n (Metric.cthickening δ C)ᶜ ≤
          ENNReal.ofReal (2 * Real.exp (-M * (n : ℝ))) := by
  let σ : ℝ := (M + Real.log 2 + 1) / (δ / 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hσ_pos : 0 < σ := div_pos (by linarith) (half_pos hδ)
  have hσ_eq : σ * (δ / 2) = M + Real.log 2 + 1 := div_mul_cancel₀ _ (half_pos hδ).ne'
  let f : ℕ → E → ℝ := fun m x ↦ Real.exp (σ * (if (m : ℝ) < ‖x‖ then ‖x‖ else 0))
  have hf_meas : ∀ m : ℕ, AEStronglyMeasurable (f m) μ := fun m ↦ by
    have hm : Measurable (f m) :=
      Real.measurable_exp.comp (measurable_const.mul
        (measurable_norm.ite (measurableSet_lt measurable_const measurable_norm) measurable_const))
    exact hm.aestronglyMeasurable
  have hf_dom : ∀ m : ℕ, ∀ᵐ x ∂μ, ‖f m x‖ ≤ Real.exp (σ * ‖x‖) := fun m ↦
    ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
      refine mul_le_mul_of_nonneg_left ?_ hσ_pos.le
      split_ifs
      · exact le_rfl
      · exact norm_nonneg x
  have hf_lim : ∀ᵐ x ∂μ, Tendsto (fun m : ℕ ↦ f m x) atTop (𝓝 1) :=
    ae_of_all _ fun x ↦ by
      obtain ⟨m₀, hm₀⟩ := exists_nat_ge ‖x‖
      have hev : ∀ᶠ m : ℕ in atTop, f m x = 1 := by
        filter_upwards [eventually_ge_atTop m₀] with m hm
        have hle : ‖x‖ ≤ (m : ℝ) := hm₀.trans (Nat.cast_le.mpr hm)
        simp [f, not_lt.mpr hle]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htend_int : Tendsto (fun m : ℕ ↦ ∫ x, f m x ∂μ) atTop (𝓝 1) := by
    have h := tendsto_integral_of_dominated_convergence (fun x : E ↦ Real.exp (σ * ‖x‖))
      hf_meas (hexp σ hσ_pos) hf_dom hf_lim
    simpa using h
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp ((tendsto_order.mp htend_int).2 2 one_lt_two)
  let mR : ℕ := max 1 m₁
  let R : ℝ := (mR : ℝ)
  have hR_ge1 : 1 ≤ R := by
    dsimp [R, mR]
    exact_mod_cast le_max_left 1 m₁
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  let tail : E → ℝ := fun x ↦ if R < ‖x‖ then ‖x‖ else 0
  have htail_meas : Measurable tail :=
    measurable_norm.ite (measurableSet_lt measurable_const measurable_norm) measurable_const
  have htail_int : Integrable (fun x : E ↦ Real.exp (σ * tail x)) μ :=
    (hexp σ hσ_pos).mono'
      (Real.measurable_exp.comp (measurable_const.mul htail_meas)).aestronglyMeasurable
      (hf_dom mR)
  have htail_le2 : ∫ x : E, Real.exp (σ * tail x) ∂μ ≤ 2 :=
    (hm₁ mR (le_max_right 1 m₁)).le
  let η : ℝ := δ / (4 * R)
  have hη_pos : 0 < η := div_pos hδ (by positivity)
  let t : ℝ := (M + 1) / η
  have ht_pos : 0 < t := div_pos (by linarith) hη_pos
  have ht_eq : t * η = M + 1 := div_mul_cancel₀ _ hη_pos.ne'
  let p : ℝ := Real.exp (-t)
  have hp_pos : 0 < p := exp_pos _
  let B₀ : Set E := Metric.closedBall (0 : E) R
  have hB₀_meas : MeasurableSet B₀ := Metric.isClosed_closedBall.measurableSet
  have hB₀_ne_top : μ B₀ ≠ ∞ := measure_ne_top μ B₀
  obtain ⟨K₀, hK₀_sub, hK₀_cpt, hK₀_diff⟩ :
      ∃ K₀ ⊆ B₀, IsCompact K₀ ∧ μ (B₀ \ K₀) ≤ ENNReal.ofReal p := by
    by_cases hle : μ B₀ ≤ ENNReal.ofReal p
    · exact ⟨∅, empty_subset _, isCompact_empty, by simpa using hle⟩
    · push Not at hle
      have hinner := (Measure.InnerRegularCompactLTTop.innerRegular (μ := μ)) ⟨hB₀_meas, hB₀_ne_top⟩
      have hsub_lt : μ B₀ - ENNReal.ofReal p < μ B₀ :=
        ENNReal.sub_lt_self hB₀_ne_top (pos_of_gt hle).ne' (ENNReal.ofReal_pos.mpr hp_pos).ne'
      obtain ⟨K₀, hK₀_sub, hK₀_cpt, hK₀_gt⟩ := hinner _ hsub_lt
      refine ⟨K₀, hK₀_sub, hK₀_cpt, ?_⟩
      rw [measure_sdiff hK₀_sub hK₀_cpt.isClosed.nullMeasurableSet (measure_ne_top μ K₀)]
      refine tsub_le_iff_right.mpr ?_
      have hadd := add_le_add_left hK₀_gt.le (ENNReal.ofReal p)
      rw [tsub_add_cancel_of_le hle.le, add_comm (μ K₀) (ENNReal.ofReal p)] at hadd
      exact hadd
  let C : Set E := closure (convexHull ℝ (insert (0 : E) K₀))
  have hC_cpt : IsCompact C := isCompact_closure_convexHull (hK₀_cpt.insert 0)
  have hC_conv : Convex ℝ C := (convex_convexHull ℝ _).closure
  have h0_C : (0 : E) ∈ C := subset_closure (subset_convexHull ℝ _ (mem_insert 0 K₀))
  have hK₀_C : K₀ ⊆ C := fun x hx ↦
    subset_closure (subset_convexHull ℝ _ (mem_insert_of_mem 0 hx))
  have hC_sub_B₀ : C ⊆ B₀ := by
    refine Metric.isClosed_closedBall.closure_subset_iff.mpr
      (convexHull_min (insert_subset ?_ hK₀_sub) (convex_closedBall 0 R))
    exact Metric.mem_closedBall_self hR_pos.le
  have hC_norm : ∀ y ∈ C, ‖y‖ ≤ R := fun y hy ↦ by
    simpa [B₀, Metric.mem_closedBall, dist_zero_right] using hC_sub_B₀ hy
  let trunc : E → E := fun u ↦ if ‖u‖ ≤ R then u else 0
  have htrunc_meas : Measurable trunc :=
    measurable_id.ite (measurableSet_le measurable_norm measurable_const) measurable_const
  have htrunc_norm : ∀ u : E, ‖trunc u‖ ≤ R := fun u ↦ by
    dsimp [trunc]; split_ifs with h
    · exact h
    · simpa using hR_pos.le
  have hsub_tail : ∀ u : E, ‖u - trunc u‖ = tail u := fun u ↦ by
    dsimp [trunc, tail]; split_ifs with h1 h2 h2
    · linarith
    · simp
    · simp
    · linarith
  have hnotC_sub : {u : E | trunc u ∉ C} ⊆ B₀ \ K₀ := fun u hu ↦ by
    simp only [mem_ofPred_eq] at hu
    by_cases hle : ‖u‖ ≤ R
    · have hu_eq : trunc u = u := ite_eq_left_iff.mpr fun h ↦ absurd hle h
      rw [hu_eq] at hu
      exact ⟨by simpa [B₀, Metric.mem_closedBall, dist_zero_right] using hle,
        fun huK ↦ hu (hK₀_C huK)⟩
    · have hu_eq : trunc u = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hle
      rw [hu_eq] at hu
      exact absurd h0_C hu
  classical
  let ind : E → ℝ := fun u ↦ if trunc u ∈ C then 0 else 1
  have hind_meas : Measurable ind :=
    measurable_const.ite (htrunc_meas hC_cpt.isClosed.measurableSet) measurable_const
  have hind_lin : Integrable ind μ :=
    Integrable.of_bound hind_meas.aestronglyMeasurable 1
      (ae_of_all _ fun u ↦ by dsimp [ind]; split_ifs <;> norm_num)
  have hind_int : Integrable (fun u : E ↦ Real.exp (t * ind u)) μ := by
    refine (integrable_const (Real.exp t)).mono'
      (Real.measurable_exp.comp (measurable_const.mul hind_meas)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_exp]
    dsimp [ind]; split_ifs <;> linarith
  have hind_le_exp1 : ∫ u : E, Real.exp (t * ind u) ∂μ ≤ Real.exp 1 := by
    have hpt : ∀ u : E, Real.exp (t * ind u) ≤ 1 + Real.exp t * ind u := fun u ↦ by
      dsimp [ind]; split_ifs
      · simp
      · simp
    have h1 : ∫ u : E, Real.exp (t * ind u) ∂μ ≤ ∫ u : E, (1 + Real.exp t * ind u) ∂μ :=
      integral_mono hind_int ((integrable_const 1).add (hind_lin.const_mul (Real.exp t))) hpt
    have h2 : ∫ u : E, (1 + Real.exp t * ind u) ∂μ =
        1 + Real.exp t * μ.real {u : E | trunc u ∉ C} := by
      rw [integral_add (integrable_const 1) (hind_lin.const_mul _),
        integral_const, integral_const_mul]
      simp only [probReal_univ, smul_eq_mul, one_mul, add_right_inj]
      congr 1
      have hmeas_set : MeasurableSet {u : E | trunc u ∈ C} :=
        htrunc_meas hC_cpt.isClosed.measurableSet
      have hind_eq : ind = {u : E | trunc u ∈ C}ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
        ext u; simp [ind, Set.indicator]
      rw [hind_eq, integral_indicator hmeas_set.compl, setIntegral_const,
        Measure.real, smul_eq_mul, mul_one]
      rfl
    have hμ_le : μ.real {u : E | trunc u ∉ C} ≤ p := by
      have hle1 : μ {u : E | trunc u ∉ C} ≤ ENNReal.ofReal p :=
        (measure_mono hnotC_sub).trans hK₀_diff
      calc μ.real {u : E | trunc u ∉ C}
        _ = (μ {u : E | trunc u ∉ C}).toReal := rfl
        _ ≤ (ENNReal.ofReal p).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle1
        _ = p := ENNReal.toReal_ofReal hp_pos.le
    calc ∫ u : E, Real.exp (t * ind u) ∂μ
      _ ≤ 1 + Real.exp t * μ.real {u : E | trunc u ∉ C} := h1.trans_eq h2
      _ ≤ 1 + Real.exp t * p := add_le_add_right (mul_le_mul_of_nonneg_left hμ_le (exp_pos t).le) 1
      _ = 2 := by
          dsimp [p]
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          norm_num
      _ ≤ Real.exp 1 := by
          linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨R, C, hR_ge1, hC_cpt, hC_conv, h0_C, hC_norm, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let A : Set (Fin n → E) := {z | (n : ℝ) * (δ / 2) < ∑ i : Fin n, tail (z i)}
  let B : Set (Fin n → E) := {z | η * (n : ℝ) < ∑ i : Fin n, ind (z i)}
  have hA_bound : (Measure.pi fun _ : Fin n ↦ μ) A ≤ ENNReal.ofReal (Real.exp (-M * (n : ℝ))) := by
    refine (markov_pi_exp_sum_le μ htail_meas hσ_pos htail_int htail_le2 n).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h2pow : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
      calc (2 : ℝ) ^ n = (Real.exp (Real.log 2)) ^ n := by rw [Real.exp_log two_pos]
        _ = Real.exp ((n : ℝ) * Real.log 2) := by rw [← Real.exp_nat_mul]
    have hexp_arg : σ * ((n : ℝ) * (δ / 2)) = (n : ℝ) * (M + Real.log 2 + 1) := by
      calc σ * ((n : ℝ) * (δ / 2)) = (n : ℝ) * (σ * (δ / 2)) := by ring
        _ = (n : ℝ) * (M + Real.log 2 + 1) := by rw [hσ_eq]
    rw [h2pow, hexp_arg, ← Real.exp_sub, Real.exp_le_exp]
    nlinarith
  have hB_bound : (Measure.pi fun _ : Fin n ↦ μ) B ≤ ENNReal.ofReal (Real.exp (-M * (n : ℝ))) := by
    refine (markov_pi_exp_sum_le μ hind_meas ht_pos hind_int hind_le_exp1 n).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
    have harg : t * (η * (n : ℝ)) = (M + 1) * (n : ℝ) := by
      calc t * (η * (n : ℝ)) = (t * η) * (n : ℝ) := by ring
        _ = (M + 1) * (n : ℝ) := by rw [ht_eq]
    rw [harg]
    nlinarith
  have hpre_sub : banachSampleMean n ⁻¹' (Metric.cthickening δ C)ᶜ ⊆ A ∪ B := by
    intro z hz
    by_contra hnot
    rw [mem_union, not_or] at hnot
    rcases hnot with ⟨hnA, hnB⟩
    simp only [A, B, mem_ofPred_eq, not_lt] at hnA hnB
    apply hz
    let S_in : Finset (Fin n) := Finset.univ.filter (fun i ↦ trunc (z i) ∈ C)
    let S_out : Finset (Fin n) := Finset.univ.filter (fun i ↦ trunc (z i) ∉ C)
    let y : E := ∑ i ∈ S_in, (n : ℝ)⁻¹ • trunc (z i)
    have hcard_sum : S_in.card + S_out.card = n := by
      have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i ↦ trunc (z i) ∈ C) (f := fun _ ↦ (1 : ℕ))
      simpa [S_in, S_out] using hpart
    have hy_mem : y ∈ C := by
      let c_in : ℝ := (S_in.card : ℝ) * (n : ℝ)⁻¹
      let c_out : ℝ := (S_out.card : ℝ) * (n : ℝ)⁻¹
      have hc_sum : c_in + c_out = 1 := by
        dsimp [c_in, c_out]
        rw [← add_mul]
        have hcast : (S_in.card : ℝ) + (S_out.card : ℝ) = (n : ℝ) := by exact_mod_cast hcard_sum
        rw [hcast, mul_inv_cancel₀ hn_pos.ne']
      rcases eq_or_ne S_in.card 0 with h0 | hpos_card
      · have hS0 : S_in = ∅ := Finset.card_eq_zero.mp h0
        simpa [y, hS0] using h0_C
      · have hc_in_pos : 0 < c_in := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos_card))
          (inv_pos.mpr hn_pos)
        let y_avg : E := ∑ i ∈ S_in, (S_in.card : ℝ)⁻¹ • trunc (z i)
        have hy_avg : y_avg ∈ C := by
          refine hC_conv.sum_mem (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
            fun i hi ↦ (Finset.mem_filter.mp hi).2
          simp [mul_inv_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hpos_card)]
        have hy_eq : y = c_in • y_avg + c_out • (0 : E) := by
          dsimp [y, y_avg, c_in]
          rw [smul_zero, add_zero, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul]
          congr 1
          field_simp [Nat.cast_ne_zero (R := ℝ).mpr hpos_card, hn_pos.ne']
        rw [hy_eq]
        exact hC_conv hy_avg h0_C hc_in_pos.le (by dsimp [c_out]; positivity) hc_sum
    have hdist1 : ‖banachSampleMean n z - banachSampleMean n (fun i ↦ trunc (z i))‖ ≤ δ / 2 := by
      rw [banachSampleMean_def, banachSampleMean_def, ← smul_sub, ← Finset.sum_sub_distrib,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (z i - trunc (z i))‖
        _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖z i - trunc (z i)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n, tail (z i) := by simp_rw [hsub_tail]
        _ ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (δ / 2)) :=
            mul_le_mul_of_nonneg_left hnA (inv_nonneg.mpr hn_pos.le)
        _ = δ / 2 := inv_mul_cancel_left₀ hn_pos.ne' _
    have hSout_le : (S_out.card : ℝ) ≤ η * (n : ℝ) := by
      have hsum_ind : ∑ i : Fin n, ind (z i) = (S_out.card : ℝ) := by
        simp [ind, S_out, Finset.sum_ite]
      linarith
    have hdist2 : ‖banachSampleMean n (fun i ↦ trunc (z i)) - y‖ ≤ δ / 2 := by
      have hdiff : banachSampleMean n (fun i ↦ trunc (z i)) - y =
          ∑ i ∈ S_out, (n : ℝ)⁻¹ • trunc (z i) := by
        rw [banachSampleMean_def, Finset.smul_sum]
        have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun i ↦ trunc (z i) ∈ C) (f := fun i ↦ (n : ℝ)⁻¹ • trunc (z i))
        dsimp [y, S_in, S_out]
        exact (eq_sub_of_add_eq' hpart).symm
      rw [hdiff]
      calc ‖∑ i ∈ S_out, (n : ℝ)⁻¹ • trunc (z i)‖
        _ ≤ ∑ i ∈ S_out, ‖(n : ℝ)⁻¹ • trunc (z i)‖ := norm_sum_le _ _
        _ ≤ ∑ _ ∈ S_out, (n : ℝ)⁻¹ * R := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
            exact mul_le_mul_of_nonneg_left (htrunc_norm (z i)) (inv_nonneg.mpr hn_pos.le)
        _ = (S_out.card : ℝ) * ((n : ℝ)⁻¹ * R) := by simp
        _ ≤ (η * (n : ℝ)) * ((n : ℝ)⁻¹ * R) :=
            mul_le_mul_of_nonneg_right hSout_le (by positivity)
        _ = η * R := by field_simp [hn_pos.ne']
        _ = δ / 4 := by dsimp [η]; field_simp [hR_pos.ne']
        _ ≤ δ / 2 := by linarith
    refine Metric.mem_cthickening_of_dist_le (banachSampleMean n z) y δ C hy_mem ?_
    rw [dist_eq_norm]
    calc ‖banachSampleMean n z - y‖
      _ ≤ ‖banachSampleMean n z - banachSampleMean n (fun i ↦ trunc (z i))‖ +
            ‖banachSampleMean n (fun i ↦ trunc (z i)) - y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add hdist1 hdist2
      _ = δ := add_halves δ
  rw [banachSampleLaw_def, Measure.map_apply (measurable_banachSampleMean n)
    Metric.isClosed_cthickening.measurableSet.compl]
  calc (Measure.pi fun _ : Fin n ↦ μ) (banachSampleMean n ⁻¹' (Metric.cthickening δ C)ᶜ)
    _ ≤ (Measure.pi fun _ : Fin n ↦ μ) (A ∪ B) := measure_mono hpre_sub
    _ ≤ (Measure.pi fun _ : Fin n ↦ μ) A + (Measure.pi fun _ : Fin n ↦ μ) B :=
        measure_union_le A B
    _ ≤ ENNReal.ofReal (Real.exp (-M * (n : ℝ))) + ENNReal.ofReal (Real.exp (-M * (n : ℝ))) :=
        add_le_add hA_bound hB_bound
    _ = ENNReal.ofReal (2 * Real.exp (-M * (n : ℝ))) := by
        rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]

omit [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private lemma isCompact_iInter_cthickening [CompleteSpace E] {δ : ℕ → ℝ} {C : ℕ → Set E}
    (hδ_tendsto : Tendsto δ atTop (𝓝 0)) (hC_cpt : ∀ k, IsCompact (C k)) :
    IsCompact (⋂ k : ℕ, Metric.cthickening (δ k) (C k)) := by
  let K : Set E := ⋂ k : ℕ, Metric.cthickening (δ k) (C k)
  have hK_closed : IsClosed K := isClosed_iInter fun k ↦ Metric.isClosed_cthickening
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, hK_closed.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := eventually_atTop.mp ((tendsto_order.mp hδ_tendsto).2 (ε / 2) (half_pos hε))
  have hδk : δ k < ε / 2 := hk k le_rfl
  obtain ⟨t, ht_fin, ht⟩ :=
    (Metric.totallyBounded_iff.mp (hC_cpt k).totallyBounded) (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, fun x hxK ↦ ?_⟩
  have hxk : x ∈ Metric.cthickening (δ k) (C k) := mem_iInter.mp hxK k
  have hinf_lt : Metric.infEDist x (C k) < ENNReal.ofReal (ε / 2) :=
    hxk.out.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mpr hδk)
  obtain ⟨y, hyC, hxy_edist⟩ := Metric.infEDist_lt_iff.mp hinf_lt
  have hxy : dist x y < ε / 2 := by
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (half_pos hε)] at hxy_edist
  obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.mp (ht hyC)
  rw [Metric.mem_ball] at hyz
  exact mem_iUnion₂.mpr ⟨z, hzt, Metric.mem_ball.mpr (by linarith [dist_triangle x y z])⟩

/-- **Exponential tightness of empirical sample laws in Banach spaces** (Dembo–Zeitouni
Exercise 6.2.21): if `μ` is a probability measure on a real separable Banach space `E` such that
`exp (σ * ‖x‖)` is `μ`-integrable for every `σ > 0`, then `banachSampleLaw μ` is exponentially
tight at speed `n⁻¹`. -/
theorem isExponentiallyTight_banachSampleLaw [CompleteSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hexp : ∀ σ : ℝ, 0 < σ → Integrable (fun x : E ↦ Real.exp (σ * ‖x‖)) μ) :
    IsExponentiallyTight atTop (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹) (banachSampleLaw μ) := by
  rw [isExponentiallyTight_def]
  intro M
  let δ : ℕ → ℝ := fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1)
  let Mk : ℕ → ℝ := fun k ↦ (M : ℝ) + (k : ℝ) + 2
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hMk_pos : ∀ k : ℕ, 0 < Mk k := fun k ↦ by dsimp [Mk]; positivity
  have hex_k : ∀ k : ℕ, ∃ C : Set E, IsCompact C ∧
      ∀ n : ℕ, 0 < n →
        banachSampleLaw μ n (Metric.cthickening (δ k) C)ᶜ ≤
          ENNReal.ofReal (2 * Real.exp (-Mk k * (n : ℝ))) := fun k ↦ by
    obtain ⟨_, C, _, hC_cpt, _, _, _, hbound⟩ :=
      exists_trunc_radius_and_core μ hexp (δ k) (Mk k) (hδ_pos k) (hMk_pos k)
    exact ⟨C, hC_cpt, hbound⟩
  choose C hC_cpt hC_bound using hex_k
  let K : Set E := ⋂ k : ℕ, Metric.cthickening (δ k) (C k)
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hδ_eq : δ = fun k : ℕ ↦ ((2 : ℝ)⁻¹ ^ k) * (2 : ℝ)⁻¹ :=
      funext fun k ↦ pow_succ _ k
    rw [hδ_eq]
    simpa using hpow.mul_const _
  refine ⟨K, isCompact_iInter_cthickening hδ_tendsto hC_cpt, ?_⟩
  let r_geo : ℝ := Real.exp (-1)
  have hr_nonneg : 0 ≤ r_geo := (exp_pos _).le
  have hr_lt_one : r_geo < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let C₀ : ℝ := 2 * (1 - r_geo)⁻¹
  have hC₀_pos : 0 < C₀ := mul_pos two_pos (inv_pos.mpr (sub_pos.mpr hr_lt_one))
  have htail_bound : ∀ n : ℕ, 0 < n →
      banachSampleLaw μ n Kᶜ ≤ ENNReal.ofReal (C₀ * Real.exp (-((M : ℝ) + 2) * (n : ℝ))) :=
    fun n hn ↦ by
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hcompl : Kᶜ = ⋃ k : ℕ, (Metric.cthickening (δ k) (C k))ᶜ := compl_iInter _
      have hterm_le : ∀ k : ℕ,
          ENNReal.ofReal (2 * Real.exp (-Mk k * (n : ℝ))) ≤
            ENNReal.ofReal (2 * Real.exp (-((M : ℝ) + 2) * (n : ℝ)) * r_geo ^ k) := fun k ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le_two
        have hrpow : r_geo ^ k = Real.exp (-(k : ℝ)) := by
          dsimp [r_geo]; rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hrpow, ← Real.exp_add, Real.exp_le_exp]
        dsimp [Mk]
        nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
      have htsum_eq :
          (∑' k : ℕ, ENNReal.ofReal (2 * Real.exp (-((M : ℝ) + 2) * (n : ℝ)) * r_geo ^ k)) =
            ENNReal.ofReal (C₀ * Real.exp (-((M : ℝ) + 2) * (n : ℝ))) := by
        have hnn : ∀ k : ℕ, 0 ≤ 2 * Real.exp (-((M : ℝ) + 2) * (n : ℝ)) * r_geo ^ k := fun k ↦ by
          positivity
        have hsum : Summable (fun k : ℕ ↦ 2 * Real.exp (-((M : ℝ) + 2) * (n : ℝ)) * r_geo ^ k) :=
          (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, tsum_mul_left,
          tsum_geometric_of_lt_one hr_nonneg hr_lt_one]
        dsimp [C₀]; ring_nf
      calc banachSampleLaw μ n Kᶜ
        _ = banachSampleLaw μ n (⋃ k : ℕ, (Metric.cthickening (δ k) (C k))ᶜ) := by rw [hcompl]
        _ ≤ ∑' k : ℕ, banachSampleLaw μ n (Metric.cthickening (δ k) (C k))ᶜ :=
            measure_iUnion_le _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * Real.exp (-Mk k * (n : ℝ))) :=
            tsum_le_tsum fun k ↦ hC_bound k n hn
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * Real.exp (-((M : ℝ) + 2) * (n : ℝ)) * r_geo ^ k) :=
            tsum_le_tsum hterm_le
        _ = ENNReal.ofReal (C₀ * Real.exp (-((M : ℝ) + 2) * (n : ℝ))) := htsum_eq
  have hlimsup_le :
      limsup (fun n : ℕ ↦
        ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) * ENNReal.log (banachSampleLaw μ n Kᶜ)) atTop ≤
      ((-((M : ℝ) + 2) : ℝ) : EReal) := by
    have htend_rhs : Tendsto (fun n : ℕ ↦
        (((n : ℝ)⁻¹ * Real.log C₀ - ((M : ℝ) + 2) : ℝ) : EReal)) atTop
        (𝓝 ((-((M : ℝ) + 2) : ℝ) : EReal)) := by
      refine EReal.tendsto_coe.mpr ?_
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := by
        rw [← tendsto_add_atTop_iff_nat 1]
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using (hinv.mul_const (Real.log C₀)).sub (tendsto_const_nhds (x := (M : ℝ) + 2))
    refine (limsup_le_limsup ?_).trans_eq htend_rhs.limsup_eq
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog := ENNReal.log_monotone (htail_bound n hn)
    rw [ENNReal.log_ofReal_of_pos (mul_pos hC₀_pos (exp_pos _)),
      Real.log_mul hC₀_pos.ne' (exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog
      (EReal.coe_nonneg.mpr (NNReal.coe_nonneg ((n : ℝ≥0))⁻¹))
    rw [← EReal.coe_mul] at hmul
    refine hmul.trans_eq ?_
    rw [EReal.coe_eq_coe_iff]
    push_cast
    field_simp [hn_pos.ne']
    ring
  refine hlimsup_le.trans_lt ?_
  rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
  linarith

/-- **Full Banach Cramér large deviation principle** (Dembo–Zeitouni Theorem 6.1.3): if `μ` is a
probability measure on a real separable Banach space `E` such that `exp (σ * ‖x‖)` is
`μ`-integrable for every `σ > 0`, then `banachSampleLaw μ` satisfies the full large deviation
principle at speed `n⁻¹` with rate function `banachCramerRate μ`. -/
theorem hasLDP_banachSampleLaw [CompleteSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hexp : ∀ σ : ℝ, 0 < σ → Integrable (fun x : E ↦ Real.exp (σ * ‖x‖)) μ) :
    HasLDP atTop (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹) (banachSampleLaw μ)
      (banachCramerRate μ) :=
  (hasWeakLDP_banachSampleLaw μ).hasLDP_of_isExponentiallyTight
    (by
      rw [← NNReal.tendsto_coe, ← tendsto_add_atTop_iff_nat 1]
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    (isExponentiallyTight_banachSampleLaw μ hexp)

/-- Closed-set asymptotic logarithmic upper bound for `banachSampleLaw μ` with rate
`banachCramerRate μ` when `exp (σ * ‖x‖)` is `μ`-integrable for every `σ > 0`. -/
theorem limsup_banachSampleLaw_isClosed_le [CompleteSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hexp : ∀ σ : ℝ, 0 < σ → Integrable (fun x : E ↦ Real.exp (σ * ‖x‖)) μ)
    {F : Set E} (hF : IsClosed F) :
    limsup (fun n : ℕ ↦ ((n : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n F)) atTop ≤
      -(↑(sInf (banachCramerRate μ '' F)) : EReal) := by
  rw [sInf_image]
  exact (hasLDP_banachSampleLaw μ hexp).upper_bound F hF

/-- **Goodness of the Banach Cramér rate function** (Dembo–Zeitouni Theorem 6.1.3): when `μ` is
a probability measure on a real separable Banach space `E` with `exp (σ * ‖x‖)` `μ`-integrable
for every `σ > 0`, `banachCramerRate μ` is a good rate function (lower semicontinuous with
compact sublevel sets). -/
theorem isGoodRateFunction_banachCramerRate_of_forall_integrable_exp [CompleteSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hexp : ∀ σ : ℝ, 0 < σ → Integrable (fun x : E ↦ Real.exp (σ * ‖x‖)) μ) :
    IsGoodRateFunction (banachCramerRate μ) :=
  (hasWeakLDP_banachSampleLaw μ).isGoodRateFunction_of_isExponentiallyTight
    (isExponentiallyTight_banachSampleLaw μ hexp)

end ExponentialTightness

end ProbabilityTheory
