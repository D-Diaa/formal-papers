module

public import PaperLib.Probability.Distributions.CompetingExponentials.Basic
public import PaperLib.Probability.Percolation.DirectedFirstPassage.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Moment Recursions for Directed First-Passage Percolation

This module establishes finiteness, integrability, conditional clock-race expectations, and
all-orders moment recursions for directed first-passage percolation (FPP) on locally finite
gossip networks with independent exponential edge passage times:

1. **Finiteness and integrability of all FPP moments**:
   every extended moment `∫⁻ w, (efppTime G S w) ^ k ∂(fppMeasure G)` is finite whenever `S` is
   reachable from `G.source` (`PaperLib.ProbabilityTheory.lintegral_pow_efppTime_ne_top`), hence
   `efppTime G S < ⊤` almost surely (`PaperLib.ProbabilityTheory.ae_efppTime_lt_top`),
   `(fppTime G S) ^ k` is Bochner integrable (`PaperLib.ProbabilityTheory.integrable_pow_fppTime`),
   and `ENNReal.ofReal` intertwines the Bochner and Lebesgue moments
   (`PaperLib.ProbabilityTheory.ofReal_integral_pow_fppTime`).
2. **Boundary clock race and Lebesgue moment recursion**:
   packaging the incoming boundary edge clocks `PaperLib.ProbabilityTheory.boundaryClock` as a
   finite family of independent exponential random variables, we compute the winning-edge
   probabilities (`PaperLib.ProbabilityTheory.measureReal_boundaryClock_argmin_eq`) and establish
   the `ℝ≥0∞` moment recursion (`PaperLib.ProbabilityTheory.lintegral_pow_efppTime_eq`) by
   competing-exponential disintegration and boundary-weight splicing.
3. **Conditional expectations and real-valued moment recursions**:
   we evaluate the conditional moments `∫ w, (fppTime G S w) ^ k ∂((fppMeasure G)[|...])` given
   the winning boundary edge (`PaperLib.ProbabilityTheory.cond_integral_pow_fppTime_eq_of_source`,
   `PaperLib.ProbabilityTheory.cond_integral_pow_fppTime_eq_of_ne_source`, and their `k = 1`
   specializations `PaperLib.ProbabilityTheory.cond_integral_fppTime_eq_of_source`,
   `PaperLib.ProbabilityTheory.cond_integral_fppTime_eq_of_ne_source`) and deduce the
   real-valued FPP moment recursions (`PaperLib.ProbabilityTheory.integral_pow_fppTime_eq`,
   `PaperLib.ProbabilityTheory.integral_fppTime_eq`,
   `PaperLib.ProbabilityTheory.integral_pow_fppTime_eq_sum_neighbors`,
   `PaperLib.ProbabilityTheory.integral_fppTime_eq_sum_neighbors`).

## Main definitions

* `PaperLib.ProbabilityTheory.boundaryClock`:
  incoming boundary clock family associated to `G.inBoundary S`.

## Main results

* `PaperLib.ProbabilityTheory.lintegral_pow_efppTime_ne_top`,
  `PaperLib.ProbabilityTheory.ae_efppTime_lt_top`,
  `PaperLib.ProbabilityTheory.integrable_pow_fppTime`,
  `PaperLib.ProbabilityTheory.ofReal_integral_pow_fppTime`:
  finiteness and integrability of all FPP moments under reachability.
* `PaperLib.ProbabilityTheory.boundaryClock_def`,
  `PaperLib.ProbabilityTheory.boundaryClock_apply`,
  `PaperLib.ProbabilityTheory.measurable_boundaryClock`,
  `PaperLib.ProbabilityTheory.hasLaw_boundaryClock`,
  `PaperLib.ProbabilityTheory.iIndepFun_boundaryClock`,
  `PaperLib.ProbabilityTheory.measureReal_boundaryClock_argmin_eq`:
  incoming boundary clock properties and winning-edge probabilities.
* `PaperLib.ProbabilityTheory.lintegral_pow_efppTime_eq`:
  `ℝ≥0∞` FPP moment recursion via competing-exponential disintegration.
* `PaperLib.ProbabilityTheory.cond_integral_pow_fppTime_eq_of_source`,
  `PaperLib.ProbabilityTheory.cond_integral_pow_fppTime_eq_of_ne_source`,
  `PaperLib.ProbabilityTheory.cond_integral_fppTime_eq_of_source`,
  `PaperLib.ProbabilityTheory.cond_integral_fppTime_eq_of_ne_source`:
  conditional FPP moments given the winning boundary edge.
* `PaperLib.ProbabilityTheory.integral_pow_fppTime_eq`,
  `PaperLib.ProbabilityTheory.integral_fppTime_eq`,
  `PaperLib.ProbabilityTheory.integral_pow_fppTime_eq_sum_neighbors`,
  `PaperLib.ProbabilityTheory.integral_fppTime_eq_sum_neighbors`:
  real-valued FPP moment recursions.

## Implementation notes

## References

* A. Auffinger, M. Damron, and J. Hanson, *50 Years of First-Passage Percolation*, American
  Mathematical Society, 2017, DOI: 10.1090/ulect/068.
* J. T. Cox and R. T. Durrett, *Some limit theorems for percolation processes with necessary and
  sufficient conditions*, Ann. Probab. **9** (1981), no. 4, 583–603,
  DOI: 10.1214/aop/1176994364.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  DOI: 10.1007/978-3-030-61871-1.
* R. D. Yates and S. K. Kaul, *The Age of Information: Real-Time Status Updating by Multiple
  Sources*, IEEE Trans. Inform. Theory (2018), DOI: 10.1109/tit.2018.2871079.
* R. D. Yates, *The age of gossip in networks*, IEEE International Symposium on Information Theory
  (ISIT), 2021, DOI: 10.1109/isit45174.2021.9517796.

## Tags

first-passage percolation, gossip network, competing exponentials, moment recursion
-/

public section

noncomputable section

open Filter Finset MeasureTheory _root_.ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Nat

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finiteness and Integrability of All FPP Moments -/

section MomentFiniteness

private lemma lintegral_ofReal_pow_expMeasure_ne_top {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ∫⁻ x : ℝ, (ENNReal.ofReal x) ^ k ∂(expMeasure r) ≠ ⊤ := by
  have hint : Integrable (fun x : ℝ ↦ x ^ k) (expMeasure r) :=
    TauCeti.Probability.integrable_pow_expMeasure hr k
  have hfin : ∫⁻ x : ℝ, ‖x ^ k‖ₑ ∂(expMeasure r) < ⊤ := hint.hasFiniteIntegral
  have hae : (fun x : ℝ ↦ (ENNReal.ofReal x) ^ k) =ᵐ[expMeasure r] fun x : ℝ ↦ ‖x ^ k‖ₑ := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
    rw [← ENNReal.ofReal_pow hx.le, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg hx.le k)]
  rw [lintegral_congr_ae hae]
  exact hfin.ne

private lemma ennreal_add_pow_le (a b : ℝ≥0∞) (k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * a ^ k + 2 ^ k * b ^ k := by
  calc
    (a + b) ^ k ≤ (2 * max a b) ^ k := by
      gcongr
      rw [two_mul]
      exact add_le_add (le_max_left a b) (le_max_right a b)
    _ = 2 ^ k * (max a b) ^ k := mul_pow 2 (max a b) k
    _ ≤ 2 ^ k * (a ^ k + b ^ k) := by
      gcongr
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]
        exact le_add_self
      · rw [max_eq_left hba]
        exact le_self_add
    _ = 2 ^ k * a ^ k + 2 ^ k * b ^ k := mul_add _ _ _

private lemma lintegral_pow_walkPassageTime_ne_top {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] :
    ∀ {u v : V} (p : ArrowWalk G.digraph.AdjHom u v) (k : ℕ),
      ∫⁻ w, (walkPassageTime G p w) ^ k ∂(fppMeasure G) ≠ ⊤ := by
  intro u v p
  induction p with
  | nil =>
    intro k
    have hle : (fun w : FPPSample G ↦ (walkPassageTime G (ArrowWalk.nil u) w) ^ k) ≤
        fun _ ↦ (1 : ℝ≥0∞) := by
      intro w
      dsimp only
      rw [walkPassageTime_nil]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp [hk.ne']
    have hlt : ∫⁻ w, (walkPassageTime G (ArrowWalk.nil u) w) ^ k ∂(fppMeasure G) < ⊤ :=
      (lintegral_mono hle).trans_lt (by simp)
    exact hlt.ne
  | @cons x y q h ih =>
    intro k
    let _ : Quiver V := ⟨G.digraph.AdjHom⟩
    let e : G.Edge := ⟨x, y, h.down⟩
    have hle : (fun w : FPPSample G ↦ (walkPassageTime G (Quiver.Path.cons q h) w) ^ k) ≤
        fun w ↦ 2 ^ k * (walkPassageTime G q w) ^ k + 2 ^ k * (ENNReal.ofReal (w e)) ^ k := by
      intro w
      dsimp only
      change (walkPassageTime G (q.cons h) w) ^ k ≤ _
      rw [walkPassageTime_cons]
      exact ennreal_add_pow_le _ _ k
    have hmeas1 : Measurable (fun w : FPPSample G ↦ 2 ^ k * (walkPassageTime G q w) ^ k) :=
      ((measurable_walkPassageTime G q).pow_const k).const_mul _
    have hint1 : ∫⁻ w, 2 ^ k * (walkPassageTime G q w) ^ k ∂(fppMeasure G) ≠ ⊤ := by
      rw [lintegral_const_mul _ ((measurable_walkPassageTime G q).pow_const k)]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ih k)
    have hint2 : ∫⁻ w, 2 ^ k * (ENNReal.ofReal (w e)) ^ k ∂(fppMeasure G) ≠ ⊤ := by
      rw [lintegral_const_mul _ ((measurable_pi_apply e).ennreal_ofReal.pow_const k)]
      have hlaw := hasLaw_eval_fppMeasure G e
      have hmap : ∫⁻ w, (ENNReal.ofReal (w e)) ^ k ∂(fppMeasure G) =
          ∫⁻ z : ℝ, (ENNReal.ofReal z) ^ k ∂(expMeasure (G.edgeRate e)) := by
        rw [← hlaw.map_eq]
        exact (lintegral_map ((measurable_id.ennreal_ofReal).pow_const k)
          (measurable_pi_apply e)).symm
      rw [hmap]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp))
        (lintegral_ofReal_pow_expMeasure_ne_top (G.edgeRate_pos e) k)
    have hsum : ∫⁻ w,
        (2 ^ k * (walkPassageTime G q w) ^ k + 2 ^ k * (ENNReal.ofReal (w e)) ^ k)
        ∂(fppMeasure G) ≠ ⊤ := by
      rw [lintegral_add_left hmeas1]
      exact ENNReal.add_ne_top.mpr ⟨hint1, hint2⟩
    exact ((lintegral_mono hle).trans_lt hsum.lt_top).ne

/-- Every `k`-th moment of the extended first-passage time `efppTime G S` is finite (`≠ ⊤`)
whenever at least one vertex of `S` is reachable from `G.source`. -/
theorem lintegral_pow_efppTime_ne_top {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    {S : Finset V} (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) (k : ℕ) :
    ∫⁻ w, (efppTime G S w) ^ k ∂(fppMeasure G) ≠ ⊤ := by
  rcases hreach with ⟨v, hvS, hrv⟩
  obtain ⟨p⟩ := (Digraph.nonempty_arrowWalk_iff_reflTransGen).mpr hrv
  have hle : (fun w : FPPSample G ↦ (efppTime G S w) ^ k) ≤
      fun w ↦ (walkPassageTime G p w) ^ k := fun w ↦
    pow_le_pow_left' (efppTime_le_walkPassageTime G hvS p w) k
  exact ((lintegral_mono hle).trans_lt (lintegral_pow_walkPassageTime_ne_top G p k).lt_top).ne

/-- When `S` is reachable from `G.source`, `efppTime G S` is almost surely finite under
`fppMeasure G`. -/
theorem ae_efppTime_lt_top {V : Type*} (G : GossipNetwork V)
    {S : Finset V} (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) :
    ∀ᵐ w ∂(fppMeasure G), efppTime G S w < ⊤ :=
  ae_of_all _ (efppTime_lt_top_of_reachable G hreach)

/-- Every `k`-th power `(fppTime G S w) ^ k` of the real-valued first-passage time is Bochner
integrable under `fppMeasure G` whenever `S` is reachable from `G.source`. -/
theorem integrable_pow_fppTime {V : Type*} [Countable V] (G : GossipNetwork V) [IsGossipNetwork G]
    {S : Finset V} (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) (k : ℕ) :
    Integrable (fun w ↦ (fppTime G S w) ^ k) (fppMeasure G) := by
  refine ⟨((measurable_fppTime G S).pow_const k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h_eq : (fun w : FPPSample G ↦ ‖(fppTime G S w) ^ k‖ₑ) =
      fun w ↦ (efppTime G S w) ^ k := by
    funext w
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg (fppTime_nonneg G S w) k),
      ENNReal.ofReal_pow (fppTime_nonneg G S w),
      ofReal_fppTime_eq_efppTime_of_reachable G hreach w]
  rw [h_eq]
  exact (lintegral_pow_efppTime_ne_top G hreach k).lt_top

/-- Under reachability of `S` from `G.source`, `ENNReal.ofReal` sends the Bochner `k`-th moment
of `fppTime G S` to the Lebesgue `k`-th moment of `efppTime G S`. -/
theorem ofReal_integral_pow_fppTime {V : Type*} [Countable V] (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V}
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) (k : ℕ) :
    ENNReal.ofReal (∫ w, (fppTime G S w) ^ k ∂(fppMeasure G)) =
      ∫⁻ w, (efppTime G S w) ^ k ∂(fppMeasure G) := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_pow_fppTime G hreach k)
    (ae_of_all _ fun w ↦ pow_nonneg (fppTime_nonneg G S w) k)]
  refine lintegral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [ENNReal.ofReal_pow (fppTime_nonneg G S w),
    ofReal_fppTime_eq_efppTime_of_reachable G hreach w]

end MomentFiniteness

/-! ### 2. Boundary Clock Race and Lebesgue Moment Recursion -/

section BoundaryClockAndLebesgueRecursion

/-- The exponential clock associated to an incoming boundary edge `e ∈ G.inBoundary S`. -/
def boundaryClock {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (e : G.inBoundary S) (w : FPPSample G) : ℝ :=
  w e.1

/-- Function-level unfolding of `PaperLib.ProbabilityTheory.boundaryClock`. -/
theorem boundaryClock_def {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (e : G.inBoundary S) :
    boundaryClock G S e = fun w : FPPSample G ↦ w e.1 := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.boundaryClock`. -/
@[grind =]
theorem boundaryClock_apply {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (e : G.inBoundary S) (w : FPPSample G) :
    boundaryClock G S e w = w e.1 := by rfl

/-- Each boundary clock `boundaryClock G S e` is measurable on `FPPSample G`. -/
@[fun_prop]
theorem measurable_boundaryClock {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (e : G.inBoundary S) : Measurable (boundaryClock G S e) :=
  measurable_pi_apply e.1

/-- Under `fppMeasure G`, `boundaryClock G S e` has law `expMeasure (G.edgeRate e.1)`. -/
theorem hasLaw_boundaryClock {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) (e : G.inBoundary S) :
    HasLaw (boundaryClock G S e) (expMeasure (G.edgeRate e.1)) (fppMeasure G) :=
  hasLaw_eval_fppMeasure G e.1

/-- Under `fppMeasure G`, the incoming boundary clocks `boundaryClock G S` are mutually
independent. -/
theorem iIndepFun_boundaryClock {V : Type*} (G : GossipNetwork V) [IsGossipNetwork G]
    (S : Finset V) :
    iIndepFun (boundaryClock G S) (fppMeasure G) := by
  rw [funext (boundaryClock_def G S)]
  exact (iIndepFun_eval_fppMeasure G).precomp
    (g := (Subtype.val : G.inBoundary S → G.Edge)) Subtype.val_injective

private lemma measure_boundaryClock_argmin_eq {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V} (hB : (G.inBoundary S).Nonempty)
    (e₀ : G.inBoundary S) :
    let _ : Nonempty (G.inBoundary S) := hB.coe_sort
    (fppMeasure G) {w | expArgmin (boundaryClock G S) w = e₀} =
      ENNReal.ofReal (G.edgeRate e₀.1) / ENNReal.ofReal (G.totalBoundaryRate S) := by
  let _ : Nonempty (G.inBoundary S) := hB.coe_sort
  dsimp only
  rw [measure_expArgmin_eq (fun e : G.inBoundary S ↦ G.edgeRate_pos e.1)
    (iIndepFun_boundaryClock G S) (hasLaw_boundaryClock G S) e₀,
    Finset.sum_coe_sort (G.inBoundary S) G.edgeRate, G.totalBoundaryRate_def]

/-- Under `fppMeasure G`, the real probability that incoming boundary edge `e₀` wins the
boundary clock race is `G.edgeRate e₀.1 / G.totalBoundaryRate S`. -/
theorem measureReal_boundaryClock_argmin_eq {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V} (hB : (G.inBoundary S).Nonempty)
    (e₀ : G.inBoundary S) :
    let _ : Nonempty (G.inBoundary S) := hB.coe_sort
    (fppMeasure G).real {w | expArgmin (boundaryClock G S) w = e₀} =
      G.edgeRate e₀.1 / G.totalBoundaryRate S := by
  let _ : Nonempty (G.inBoundary S) := hB.coe_sort
  dsimp only
  rw [measureReal_expArgmin_eq (fun e : G.inBoundary S ↦ G.edgeRate_pos e.1)
    (iIndepFun_boundaryClock G S) (hasLaw_boundaryClock G S) e₀,
    Finset.sum_coe_sort (G.inBoundary S) G.edgeRate, G.totalBoundaryRate_def]

private def spliceBoundaryWeights {V : Type*} [DecidableEq V] (G : GossipNetwork V)
    [IsGossipNetwork G] (S : Finset V) (z : G.inBoundary S → ℝ)
    (y : {e : G.Edge // e ∉ G.inBoundary S} → ℝ) : FPPSample G :=
  fun e ↦ if h : e ∈ G.inBoundary S then z ⟨e, h⟩ else y ⟨e, h⟩

private lemma measurable_spliceBoundaryWeights {V : Type*} [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] (S : Finset V) :
    Measurable (fun p : (G.inBoundary S → ℝ) × ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) ↦
      spliceBoundaryWeights G S p.1 p.2) := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  dsimp only [spliceBoundaryWeights]
  by_cases h : e ∈ G.inBoundary S
  · have h_eq : (fun p : (G.inBoundary S → ℝ) × ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) ↦
        if h' : e ∈ G.inBoundary S then p.1 ⟨e, h'⟩ else p.2 ⟨e, h'⟩) =
        fun p ↦ p.1 ⟨e, h⟩ := by
      funext p
      exact dite_eq_left h
    rw [h_eq]
    exact (measurable_pi_apply (⟨e, h⟩ : G.inBoundary S)).comp measurable_fst
  · have h_eq : (fun p : (G.inBoundary S → ℝ) × ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) ↦
        if h' : e ∈ G.inBoundary S then p.1 ⟨e, h'⟩ else p.2 ⟨e, h'⟩) =
        fun p ↦ p.2 ⟨e, h⟩ := by
      funext p
      exact dite_eq_right h
    rw [h_eq]
    exact (measurable_pi_apply (⟨e, h⟩ : {e : G.Edge // e ∉ G.inBoundary S})).comp measurable_snd

private lemma map_spliceBoundaryWeights_eq_map_update {V : Type*} [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] (S : Finset V) (e₀ : G.inBoundary S) :
    let r : G.inBoundary S → ℝ := fun e ↦ G.edgeRate e.1
    let Z : FPPSample G → ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) := fun w e ↦ w e.1
    ((competingExpResidualLaw r e₀).prod ((fppMeasure G).map Z)).map
        (fun p ↦ spliceBoundaryWeights G S p.1 p.2) =
      (fppMeasure G).map (fun w ↦ Function.update w e₀.1 (0 : ℝ)) := by
  intro r Z
  have hr : ∀ e : G.inBoundary S, 0 < r e := fun e ↦ G.edgeRate_pos e.1
  have hprob_fpp : ∀ e : G.Edge, IsProbabilityMeasure (expMeasure (G.edgeRate e)) := fun e ↦
    isProbabilityMeasure_expMeasure (G.edgeRate_pos e)
  let _ : IsProbabilityMeasure (competingExpResidualLaw r e₀) :=
    isProbabilityMeasure_competingExpResidualLaw hr e₀
  have hZ : Measurable Z := measurable_pi_iff.mpr fun e ↦ measurable_pi_apply e.1
  let _ : IsProbabilityMeasure ((fppMeasure G).map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  let ν : G.Edge → Measure ℝ :=
    fun e ↦ if e = e₀.1 then Measure.dirac 0 else expMeasure (G.edgeRate e)
  have hprob_ν : ∀ e : G.Edge, IsProbabilityMeasure (ν e) := by
    intro e
    dsimp only [ν]
    split_ifs
    · infer_instance
    · exact hprob_fpp e
  have h_upd : (fppMeasure G).map (fun w ↦ Function.update w e₀.1 (0 : ℝ)) =
      Measure.infinitePi ν := by
    let g : G.Edge → ℝ → ℝ := fun e ↦ if e = e₀.1 then (fun _ ↦ 0) else id
    have hg : ∀ e : G.Edge, Measurable (g e) := by
      intro e
      dsimp only [g]
      split_ifs
      · exact measurable_const
      · exact measurable_id
    have hfun : (fun w : FPPSample G ↦ Function.update w e₀.1 (0 : ℝ)) =
        fun w e ↦ g e (w e) := by
      funext w e
      dsimp only [g]
      by_cases he : e = e₀.1
      · subst he
        simp
      · rw [Function.update_of_ne he, ite_eq_right he, id_eq]
    rw [hfun, fppMeasure_def, Measure.infinitePi_map_pi _ hg]
    congr 1
    funext e
    dsimp only [g, ν]
    by_cases he : e = e₀.1
    · rw [ite_eq_left he, ite_eq_left he, Measure.map_const, measure_univ, one_smul]
    · rw [ite_eq_right he, ite_eq_right he, Measure.map_id]
  rw [h_upd]
  refine Measure.eq_infinitePi ν fun s t ht ↦ ?_
  have hpre : (fun p : (G.inBoundary S → ℝ) × ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) ↦
        spliceBoundaryWeights G S p.1 p.2) ⁻¹' (Set.pi s t) =
      (Set.pi (s.subtype (· ∈ G.inBoundary S)) (fun j : G.inBoundary S ↦ t j.1)) ×ˢ
        (Set.pi (s.subtype (· ∉ G.inBoundary S))
          (fun j : {e : G.Edge // e ∉ G.inBoundary S} ↦ t j.1)) := by
    ext ⟨z, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
      Finset.mem_subtype, spliceBoundaryWeights]
    constructor
    · intro h
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have h1 := h j.1 hj
        rwa [dite_eq_left j.2] at h1
      · have h1 := h j.1 hj
        rwa [dite_eq_right j.2] at h1
    · rintro ⟨hz, hy⟩ e he
      by_cases hmem : e ∈ G.inBoundary S
      · rw [dite_eq_left hmem]
        exact hz ⟨e, hmem⟩ he
      · rw [dite_eq_right hmem]
        exact hy ⟨e, hmem⟩ he
  have hm_pi : MeasurableSet ((s : Set G.Edge).pi t) :=
    MeasurableSet.pi s.countable_toSet fun e _ ↦ ht e
  rw [Measure.map_apply (measurable_spliceBoundaryWeights G S) hm_pi, hpre, Measure.prod_prod]
  let μ₁ : G.inBoundary S → Measure ℝ :=
    fun j ↦ if j = e₀ then Measure.dirac 0 else expMeasure (r j)
  have hprob_μ₁ : ∀ j : G.inBoundary S, IsProbabilityMeasure (μ₁ j) := by
    intro j
    dsimp only [μ₁]
    split_ifs
    · infer_instance
    · exact hprob_fpp j.1
  have hres_eq : competingExpResidualLaw r e₀ = Measure.infinitePi μ₁ := by
    rw [competingExpResidualLaw_def, Measure.infinitePi_eq_pi]
    dsimp only
    congr 1
    funext j
    congr 1
  have hext_eq : (fppMeasure G).map Z =
      Measure.infinitePi
        (fun j : {e : G.Edge // e ∉ G.inBoundary S} ↦ expMeasure (G.edgeRate j.1)) := by
    rw [fppMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective
  rw [hres_eq, hext_eq, Measure.infinitePi_pi _ (fun j _ ↦ ht j.1),
    Measure.infinitePi_pi _ (fun j _ ↦ ht j.1)]
  have h1_eq : (∏ j ∈ s.subtype (· ∈ G.inBoundary S), μ₁ j (t j.1)) =
      ∏ e ∈ s.filter (· ∈ G.inBoundary S), ν e (t e) := by
    refine Finset.prod_bij (fun (j : G.inBoundary S) _ ↦ j.1)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hj, j.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩,
        Finset.mem_subtype.mpr (Finset.mem_filter.mp he).1, rfl⟩)
      (fun j _ ↦ ?_)
    dsimp only [μ₁, ν]
    by_cases hj : j = e₀
    · have hj' : j.1 = e₀.1 := congrArg Subtype.val hj
      rw [ite_eq_left hj, ite_eq_left hj']
    · have hj' : j.1 ≠ e₀.1 := fun h ↦ hj (Subtype.ext h)
      rw [ite_eq_right hj, ite_eq_right hj']
  have h2_eq : (∏ j ∈ s.subtype (· ∉ G.inBoundary S),
        expMeasure (G.edgeRate j.1) (t j.1)) =
      ∏ e ∈ s.filter (· ∉ G.inBoundary S), ν e (t e) := by
    refine Finset.prod_bij (fun (j : {e : G.Edge // e ∉ G.inBoundary S}) _ ↦ j.1)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hj, j.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩,
        Finset.mem_subtype.mpr (Finset.mem_filter.mp he).1, rfl⟩)
      (fun j _ ↦ ?_)
    have hj' : j.1 ≠ e₀.1 := fun h ↦ j.2 (h ▸ e₀.2)
    dsimp only [ν]
    rw [ite_eq_right hj']
  rw [h1_eq, h2_eq, Finset.prod_filter_mul_prod_filter_not]

private lemma lintegral_ofReal_pow_expMeasure_eq {r : ℝ} (hr : 0 < r) (m : ℕ) :
    ∫⁻ x : ℝ, (ENNReal.ofReal x) ^ m ∂(expMeasure r) =
      (Nat.factorial m : ℝ≥0∞) / (ENNReal.ofReal r) ^ m := by
  have hae : (fun x : ℝ ↦ (ENNReal.ofReal x) ^ m) =ᵐ[expMeasure r]
      fun x : ℝ ↦ ENNReal.ofReal (x ^ m) :=
    (TauCeti.Probability.ae_pos_expMeasure r).mono fun x hx ↦ (ENNReal.ofReal_pow hx.le m).symm
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal (TauCeti.Probability.integrable_pow_expMeasure hr m)
      ((TauCeti.Probability.ae_pos_expMeasure r).mono fun x hx ↦ pow_nonneg hx.le m),
    TauCeti.Probability.integral_pow_expMeasure hr m,
    ENNReal.ofReal_div_of_pos (pow_pos hr m), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hr.le]

private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫⁻ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma lintegral_set_pow_efppTime_of_source {V : Type*} (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V} (h0 : G.source ∉ S) (hB : (G.inBoundary S).Nonempty)
    (e₀ : G.inBoundary S) (he₀ : e₀.1.src = G.source) (m : ℕ) :
    let _ : Nonempty (G.inBoundary S) := hB.coe_sort
    ∫⁻ w in {w | expArgmin (boundaryClock G S) w = e₀}, (efppTime G S w) ^ m ∂(fppMeasure G) =
      (ENNReal.ofReal (G.edgeRate e₀.1) / ENNReal.ofReal (G.totalBoundaryRate S)) *
        ((Nat.factorial m : ℝ≥0∞) / (ENNReal.ofReal (G.totalBoundaryRate S)) ^ m) := by
  let _ : Nonempty (G.inBoundary S) := hB.coe_sort
  let _ : MeasurableSpace (G.inBoundary S) := ⊤
  dsimp only
  let W := boundaryClock G S
  let r : G.inBoundary S → ℝ := fun e ↦ G.edgeRate e.1
  have hr : ∀ e : G.inBoundary S, 0 < r e := fun e ↦ G.edgeRate_pos e.1
  have hE_meas : MeasurableSet {w | expArgmin W w = e₀} :=
    (measurableSet_singleton e₀).preimage (measurable_expArgmin (measurable_boundaryClock G S))
  have hcongr : Set.EqOn (fun w : FPPSample G ↦ (efppTime G S w) ^ m)
      (fun w ↦ (ENNReal.ofReal (expMin W w)) ^ m) {w | expArgmin W w = e₀} := by
    intro w hw
    change expArgmin W w = e₀ at hw
    dsimp only
    congr 1
    rw [efppTime_eq_iInf_inBoundary G h0 w]
    refine le_antisymm ?_ ?_
    · refine (iInf₂_le e₀.1 e₀.2).trans_eq ?_
      rw [he₀, efppOutsideTime_source, add_zero]
      congr 1
      rw [expMin_eq_apply_expArgmin W w, hw]
      rfl
    · refine le_iInf₂ fun e he ↦ ?_
      refine le_trans ?_ le_self_add
      exact ENNReal.ofReal_le_ofReal (expMin_le W w ⟨e, he⟩)
  rw [setLIntegral_congr_fun hE_meas hcongr]
  have hdis := lintegral_competingExp hr (iIndepFun_boundaryClock G S) (hasLaw_boundaryClock G S)
    e₀ (f := fun (x : ℝ) (_ : G.inBoundary S → ℝ) ↦ (ENNReal.ofReal x) ^ m)
    ((measurable_fst.ennreal_ofReal).pow_const m)
  have hprob_res : IsProbabilityMeasure (competingExpResidualLaw r e₀) :=
    isProbabilityMeasure_competingExpResidualLaw hr e₀
  simp_rw [lintegral_const, measure_univ, mul_one] at hdis
  rw [hdis, Finset.sum_coe_sort (G.inBoundary S) G.edgeRate, ← G.totalBoundaryRate_def]
  congr 1
  exact lintegral_ofReal_pow_expMeasure_eq (G.totalBoundaryRate_pos_of_nonempty_inBoundary hB) m

private lemma biInf_finset_eq_min_erase {α : Type*} [DecidableEq α] (s : Finset α) {a : α}
    (ha : a ∈ s) (f : α → ℝ≥0∞) :
    (⨅ x ∈ s, f x) = min (f a) (⨅ x ∈ s.erase a, f x) := by
  refine le_antisymm (le_min (iInf₂_le a ha) (le_iInf₂ fun x hx ↦
    iInf₂_le x (Finset.mem_of_mem_erase hx))) (le_iInf₂ fun x hx ↦ ?_)
  rcases eq_or_ne x a with rfl | hxa
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (iInf₂_le x (Finset.mem_erase.mpr ⟨hxa, hx⟩))

private lemma lintegral_set_pow_efppTime_of_ne_source {V : Type*} [Countable V] [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V}
    (h0 : G.source ∉ S) (hB : (G.inBoundary S).Nonempty)
    (e₀ : G.inBoundary S) (hu₀ : e₀.1.src ≠ G.source) (m : ℕ) :
    let _ : Nonempty (G.inBoundary S) := hB.coe_sort
    ∫⁻ w in {w | expArgmin (boundaryClock G S) w = e₀}, (efppTime G S w) ^ m ∂(fppMeasure G) =
      (ENNReal.ofReal (G.edgeRate e₀.1) / ENNReal.ofReal (G.totalBoundaryRate S)) *
        ∑ j ∈ Finset.range (m + 1),
          ((Nat.choose m j : ℝ≥0∞) *
            ((Nat.factorial j : ℝ≥0∞) / (ENNReal.ofReal (G.totalBoundaryRate S)) ^ j)) *
            ∫⁻ w, (efppTime G (insert e₀.1.src S) w) ^ (m - j) ∂(fppMeasure G) := by
  let _ : Nonempty (G.inBoundary S) := hB.coe_sort
  let _ : MeasurableSpace (G.inBoundary S) := ⊤
  dsimp only
  let W := boundaryClock G S
  let r : G.inBoundary S → ℝ := fun e ↦ G.edgeRate e.1
  have hr : ∀ e : G.inBoundary S, 0 < r e := fun e ↦ G.edgeRate_pos e.1
  let Z : FPPSample G → ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) := fun w e ↦ w e.1
  have hZ : Measurable Z := measurable_pi_iff.mpr fun e ↦ measurable_pi_apply e.1
  have hindepZ : IndepFun (fun w (e : G.inBoundary S) ↦ W e w) Z (fppMeasure G) :=
    (iIndepFun_eval_fppMeasure G).indepFun_set {e : G.Edge | e ∈ G.inBoundary S}
      {e : G.Edge | e ∉ G.inBoundary S}
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1)
      (fun e ↦ measurable_pi_apply e)
  have hae_pos : ∀ᵐ w ∂(fppMeasure G), ∀ e : G.inBoundary S, 0 < W e w :=
    ae_all_iff.mpr fun e ↦
      TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_boundaryClock G S e)
  have hE_meas : MeasurableSet {w | expArgmin W w = e₀} :=
    (measurableSet_singleton e₀).preimage (measurable_expArgmin (measurable_boundaryClock G S))
  have hae_eq : ∀ᵐ w ∂(fppMeasure G), w ∈ {w | expArgmin W w = e₀} →
      (efppTime G S w) ^ m =
        (ENNReal.ofReal (expMin W w) +
          efppTime G (insert e₀.1.src S)
            (spliceBoundaryWeights G S (fun j ↦ W j w - expMin W w) (Z w))) ^ m := by
    filter_upwards [hae_pos] with w hpos hw
    change expArgmin W w = e₀ at hw
    congr 1
    let x := expMin W w
    let z : G.inBoundary S → ℝ := fun j ↦ W j w - x
    let w' := spliceBoundaryWeights G S z (Z w)
    have hx_nonneg : 0 ≤ x := ((lt_expMin_iff W w 0).mpr hpos).le
    have hz_nonneg : ∀ j : G.inBoundary S, 0 ≤ z j := fun j ↦ sub_nonneg.mpr (expMin_le W w j)
    have hze₀ : z e₀ = 0 := by
      dsimp only [z, x]
      rw [expMin_eq_apply_expArgmin W w, hw, sub_self]
    have hout_eq : ∀ u : V, efppOutsideTime G S u w = efppOutsideTime G S u w' := by
      intro u
      refine efppOutsideTime_eq_of_eq_on_compl G S u fun e he ↦ ?_
      dsimp only [w', spliceBoundaryWeights, Z]
      symm
      exact dite_eq_right he
    rw [efppTime_eq_iInf_inBoundary G h0 w, efppTime_insert_eq_min G h0 w' e₀.2 hu₀]
    have hterm : ∀ e : G.Edge, (he : e ∈ G.inBoundary S) →
        ENNReal.ofReal (w e) + efppOutsideTime G S e.src w =
          ENNReal.ofReal x + (ENNReal.ofReal (w' e) + efppOutsideTime G S e.src w') := by
      intro e he
      have hw_add : w e = x + z ⟨e, he⟩ := by
        dsimp only [z, W]
        rw [boundaryClock_apply, add_sub_cancel]
      have hw'_eq : w' e = z ⟨e, he⟩ := dite_eq_left he
      rw [hw_add, ENNReal.ofReal_add hx_nonneg (hz_nonneg ⟨e, he⟩), hw'_eq, hout_eq e.src,
        add_assoc]
    have hinf_eq : (⨅ e ∈ G.inBoundary S,
          (ENNReal.ofReal (w e) + efppOutsideTime G S e.src w)) =
        ⨅ e ∈ G.inBoundary S,
          (ENNReal.ofReal x + (ENNReal.ofReal (w' e) + efppOutsideTime G S e.src w')) :=
      iInf_congr fun e ↦ iInf_congr fun he ↦ hterm e he
    rw [hinf_eq]
    have hbi : (⨅ e ∈ G.inBoundary S,
          (ENNReal.ofReal x + (ENNReal.ofReal (w' e) + efppOutsideTime G S e.src w'))) =
        ENNReal.ofReal x + ⨅ e ∈ G.inBoundary S,
          (ENNReal.ofReal (w' e) + efppOutsideTime G S e.src w') := by
      have h1 : (⨅ e ∈ G.inBoundary S,
            (ENNReal.ofReal x + (ENNReal.ofReal (w' e) + efppOutsideTime G S e.src w'))) =
          ⨅ e : G.inBoundary S,
            (ENNReal.ofReal x + (ENNReal.ofReal (w' e.1) + efppOutsideTime G S e.1.src w')) :=
        iInf_subtype'
      have h2 : (⨅ e ∈ G.inBoundary S,
            (ENNReal.ofReal (w' e) + efppOutsideTime G S e.src w')) =
          ⨅ e : G.inBoundary S,
            (ENNReal.ofReal (w' e.1) + efppOutsideTime G S e.1.src w') :=
        iInf_subtype'
      rw [h1, h2, ENNReal.add_iInf]
    rw [hbi]
    congr 1
    rw [biInf_finset_eq_min_erase (G.inBoundary S) e₀.2]
    have hw'e₀ : w' e₀.1 = 0 := by
      dsimp only [w', spliceBoundaryWeights]
      rw [dite_eq_left e₀.2, hze₀]
    rw [hw'e₀, ENNReal.ofReal_zero, zero_add]
  rw [lintegral_congr_ae ((ae_restrict_iff' hE_meas).mpr hae_eq)]
  let f : ℝ → (G.inBoundary S → ℝ) → ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) → ℝ≥0∞ :=
    fun x z y ↦
      (ENNReal.ofReal x + efppTime G (insert e₀.1.src S) (spliceBoundaryWeights G S z y)) ^ m
  have hf_meas : Measurable (fun p : (ℝ × (G.inBoundary S → ℝ)) ×
      ({e : G.Edge // e ∉ G.inBoundary S} → ℝ) ↦ f p.1.1 p.1.2 p.2) := by
    refine Measurable.pow_const ?_ m
    refine (measurable_fst.comp measurable_fst).ennreal_ofReal.add ?_
    refine (measurable_efppTime G (insert e₀.1.src S)).comp ?_
    exact (measurable_spliceBoundaryWeights G S).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hdis := lintegral_competingExp_prod hr (iIndepFun_boundaryClock G S)
    (hasLaw_boundaryClock G S) e₀ hZ hindepZ hf_meas
  change ∫⁻ w in {w | expArgmin W w = e₀},
      f (expMin W w) (fun j ↦ W j w - expMin W w) (Z w) ∂(fppMeasure G) = _
  rw [hdis, Finset.sum_coe_sort (G.inBoundary S) G.edgeRate, ← G.totalBoundaryRate_def]
  congr 1
  have hR_pos : 0 < G.totalBoundaryRate S := G.totalBoundaryRate_pos_of_nonempty_inBoundary hB
  have h_inner : ∀ x : ℝ,
      (∫⁻ z, ∫⁻ y, f x z y ∂((fppMeasure G).map Z) ∂(competingExpResidualLaw r e₀)) =
        ∑ j ∈ Finset.range (m + 1),
          ((Nat.choose m j : ℝ≥0∞) * (ENNReal.ofReal x) ^ j) *
            ∫⁻ w, (efppTime G (insert e₀.1.src S) w) ^ (m - j) ∂(fppMeasure G) := by
    intro x
    let μ_res := competingExpResidualLaw r e₀
    let μ_ext := (fppMeasure G).map Z
    let _ : IsProbabilityMeasure μ_res :=
      isProbabilityMeasure_competingExpResidualLaw hr e₀
    let _ : IsProbabilityMeasure μ_ext :=
      (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
    let F : FPPSample G → ℝ≥0∞ :=
      fun w ↦ (ENNReal.ofReal x + efppTime G (insert e₀.1.src S) w) ^ m
    have hF_meas : Measurable F :=
      (measurable_const.add (measurable_efppTime G (insert e₀.1.src S))).pow_const m
    have hprod_eq : (∫⁻ z, ∫⁻ y, f x z y ∂μ_ext ∂μ_res) =
        ∫⁻ p, F (spliceBoundaryWeights G S p.1 p.2) ∂(μ_res.prod μ_ext) :=
      (lintegral_prod (fun p ↦ F (spliceBoundaryWeights G S p.1 p.2))
        (hF_meas.comp (measurable_spliceBoundaryWeights G S)).aemeasurable).symm
    have hupd_meas : Measurable (fun w : FPPSample G ↦ Function.update w e₀.1 (0 : ℝ)) := by
      refine measurable_pi_iff.mpr fun e ↦ ?_
      by_cases he : e = e₀.1
      · subst he
        simp [measurable_const]
      · simp [he, measurable_pi_apply]
    have hF_fpp : (∫⁻ p, F (spliceBoundaryWeights G S p.1 p.2) ∂(μ_res.prod μ_ext)) =
        ∫⁻ w, F w ∂(fppMeasure G) := by
      rw [← lintegral_map hF_meas (measurable_spliceBoundaryWeights G S),
        map_spliceBoundaryWeights_eq_map_update G S e₀,
        lintegral_map hF_meas hupd_meas]
      refine lintegral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only [F]
      rw [efppTime_insert_update_eq G h0 e₀.2 hu₀ w 0]
    rw [hprod_eq, hF_fpp]
    have hexpand : ∀ w : FPPSample G, F w = ∑ j ∈ Finset.range (m + 1),
        ((Nat.choose m j : ℝ≥0∞) * (ENNReal.ofReal x) ^ j) *
          (efppTime G (insert e₀.1.src S) w) ^ (m - j) := by
      intro w
      dsimp only [F]
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hexpand]
    rw [lintegral_finset_sum_meas (fppMeasure G) (Finset.range (m + 1))
      (fun j w ↦ ((Nat.choose m j : ℝ≥0∞) * (ENNReal.ofReal x) ^ j) *
        (efppTime G (insert e₀.1.src S) w) ^ (m - j))
      fun j _ ↦ ((measurable_efppTime G (insert e₀.1.src S)).pow_const (m - j)).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact lintegral_const_mul _ ((measurable_efppTime G (insert e₀.1.src S)).pow_const (m - j))
  simp_rw [h_inner]
  rw [lintegral_finset_sum_meas (expMeasure (G.totalBoundaryRate S)) (Finset.range (m + 1))
    (fun j x ↦ ((Nat.choose m j : ℝ≥0∞) * (ENNReal.ofReal x) ^ j) *
      ∫⁻ w, (efppTime G (insert e₀.1.src S) w) ^ (m - j) ∂(fppMeasure G))
    fun j _ ↦ ((measurable_id.ennreal_ofReal.pow_const j).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow_j : Measurable (fun x : ℝ ↦ (ENNReal.ofReal x) ^ j) :=
    measurable_id.ennreal_ofReal.pow_const j
  have hmeas_j : Measurable (fun x : ℝ ↦ (Nat.choose m j : ℝ≥0∞) * (ENNReal.ofReal x) ^ j) :=
    hpow_j.const_mul _
  rw [lintegral_mul_const _ hmeas_j, lintegral_const_mul (Nat.choose m j : ℝ≥0∞) hpow_j,
    lintegral_ofReal_pow_expMeasure_eq hR_pos j]

/-- **Extended (`ℝ≥0∞`) FPP moment recursion.** For a locally finite gossip network `G` on a
countable vertex type with `G.source ∉ S` and nonempty incoming boundary `G.inBoundary S`,
`(G.totalBoundaryRate S) * E[T(S)^{k+1}] = (k + 1) * E[T(S)^k] +
∑ e ∈ G.interiorInBoundary S, G.edgeRate e * E[T(S ∪ {e.src})^{k+1}]` in `ℝ≥0∞`. -/
theorem lintegral_pow_efppTime_eq {V : Type*} [Countable V] [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V}
    (h0 : G.source ∉ S) (hB : (G.inBoundary S).Nonempty) (k : ℕ) :
    ENNReal.ofReal (G.totalBoundaryRate S) *
        ∫⁻ w, (efppTime G S w) ^ (k + 1) ∂(fppMeasure G) =
      (k + 1 : ℝ≥0∞) * ∫⁻ w, (efppTime G S w) ^ k ∂(fppMeasure G) +
        ∑ e ∈ G.interiorInBoundary S,
          ENNReal.ofReal (G.edgeRate e) *
            ∫⁻ w, (efppTime G (insert e.src S) w) ^ (k + 1) ∂(fppMeasure G) := by
  let _ : Nonempty (G.inBoundary S) := hB.coe_sort
  let _ : MeasurableSpace (G.inBoundary S) := ⊤
  let W := boundaryClock G S
  let R := G.totalBoundaryRate S
  let D := ENNReal.ofReal R
  have hR_pos : 0 < R := G.totalBoundaryRate_pos_of_nonempty_inBoundary hB
  have hD0 : D ≠ 0 := (ENNReal.ofReal_pos.mpr hR_pos).ne'
  have hDT : D ≠ ⊤ := ENNReal.ofReal_ne_top
  have hW_meas : ∀ e : G.inBoundary S, Measurable (W e) := measurable_boundaryClock G S
  have hpart : ∀ (m : ℕ), ∫⁻ w, (efppTime G S w) ^ m ∂(fppMeasure G) =
      ∑ e₀ : G.inBoundary S,
        ∫⁻ w in {w | expArgmin W w = e₀}, (efppTime G S w) ^ m ∂(fppMeasure G) := by
    intro m
    have hdisj : Pairwise (Function.onFun Disjoint
        fun e₀ : G.inBoundary S ↦ {w | expArgmin W w = e₀}) := by
      intro e₁ e₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro w h1 h2
      exact hne (h1.symm.trans h2)
    have hmeas : ∀ e₀ : G.inBoundary S, MeasurableSet {w | expArgmin W w = e₀} := fun e₀ ↦
      (measurableSet_singleton e₀).preimage (measurable_expArgmin hW_meas)
    have hunion : (⋃ e₀ : G.inBoundary S, {w | expArgmin W w = e₀}) = Set.univ := by
      ext w
      simp
    rw [← setLIntegral_univ, ← hunion, lintegral_iUnion hmeas hdisj, tsum_fintype]
  have hterm : ∀ e₀ : G.inBoundary S,
      D * ∫⁻ w in {w | expArgmin W w = e₀}, (efppTime G S w) ^ (k + 1) ∂(fppMeasure G) =
        (k + 1 : ℝ≥0∞) *
            ∫⁻ w in {w | expArgmin W w = e₀}, (efppTime G S w) ^ k ∂(fppMeasure G) +
          if e₀.1.src = G.source then 0
          else ENNReal.ofReal (G.edgeRate e₀.1) *
            ∫⁻ w, (efppTime G (insert e₀.1.src S) w) ^ (k + 1) ∂(fppMeasure G) := by
    intro e₀
    by_cases he₀ : e₀.1.src = G.source
    · rw [ite_eq_left he₀, add_zero,
        lintegral_set_pow_efppTime_of_source G h0 hB e₀ he₀ (k + 1),
        lintegral_set_pow_efppTime_of_source G h0 hB e₀ he₀ k]
      change D * ((ENNReal.ofReal (G.edgeRate e₀.1) / D) *
          ((Nat.factorial (k + 1) : ℝ≥0∞) / D ^ (k + 1))) =
        (k + 1 : ℝ≥0∞) * ((ENNReal.ofReal (G.edgeRate e₀.1) / D) *
          ((Nat.factorial k : ℝ≥0∞) / D ^ k))
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
      simp only [div_eq_mul_inv, ENNReal.mul_inv (.inl hD0) (.inl hDT)]
      calc
        D * (ENNReal.ofReal (G.edgeRate e₀.1) * D⁻¹ *
            ((k + 1 : ℝ≥0∞) * (Nat.factorial k : ℝ≥0∞) * (D⁻¹ * (D ^ k)⁻¹))) =
            (D * D⁻¹) * (k + 1 : ℝ≥0∞) *
              (ENNReal.ofReal (G.edgeRate e₀.1) * D⁻¹ *
                ((Nat.factorial k : ℝ≥0∞) * (D ^ k)⁻¹)) := by
          ring
        _ = (k + 1 : ℝ≥0∞) *
              (ENNReal.ofReal (G.edgeRate e₀.1) * D⁻¹ *
                ((Nat.factorial k : ℝ≥0∞) * (D ^ k)⁻¹)) := by
          rw [ENNReal.mul_inv_cancel hD0 hDT, one_mul]
    · rw [ite_eq_right he₀,
        lintegral_set_pow_efppTime_of_ne_source G h0 hB e₀ he₀ (k + 1),
        lintegral_set_pow_efppTime_of_ne_source G h0 hB e₀ he₀ k]
      change D * ((ENNReal.ofReal (G.edgeRate e₀.1) / D) *
          ∑ j ∈ Finset.range (k + 2),
            ((Nat.choose (k + 1) j : ℝ≥0∞) * ((Nat.factorial j : ℝ≥0∞) / D ^ j)) *
              ∫⁻ w, (efppTime G (insert e₀.1.src S) w) ^ (k + 1 - j) ∂(fppMeasure G)) =
        (k + 1 : ℝ≥0∞) * ((ENNReal.ofReal (G.edgeRate e₀.1) / D) *
          ∑ j ∈ Finset.range (k + 1),
            ((Nat.choose k j : ℝ≥0∞) * ((Nat.factorial j : ℝ≥0∞) / D ^ j)) *
              ∫⁻ w, (efppTime G (insert e₀.1.src S) w) ^ (k - j) ∂(fppMeasure G)) +
          ENNReal.ofReal (G.edgeRate e₀.1) *
            ∫⁻ w, (efppTime G (insert e₀.1.src S) w) ^ (k + 1) ∂(fppMeasure G)
      have hcancel : D * (ENNReal.ofReal (G.edgeRate e₀.1) / D) =
          ENNReal.ofReal (G.edgeRate e₀.1) := by
        rw [div_eq_mul_inv, mul_comm (ENNReal.ofReal (G.edgeRate e₀.1)) D⁻¹, ← mul_assoc,
          ENNReal.mul_inv_cancel hD0 hDT, one_mul]
      rw [← mul_assoc, hcancel]
      have hsplit : (∑ j ∈ Finset.range (k + 2),
            ((Nat.choose (k + 1) j : ℝ≥0∞) * ((Nat.factorial j : ℝ≥0∞) / D ^ j)) *
              ∫⁻ w, (efppTime G (insert e₀.1.src S) w) ^ (k + 1 - j) ∂(fppMeasure G)) =
          ∫⁻ w, (efppTime G (insert e₀.1.src S) w) ^ (k + 1) ∂(fppMeasure G) +
            ∑ j ∈ Finset.Icc 1 (k + 1),
              ((Nat.choose (k + 1) j : ℝ≥0∞) * ((Nat.factorial j : ℝ≥0∞) / D ^ j)) *
                ∫⁻ w, (efppTime G (insert e₀.1.src S) w) ^ (k + 1 - j) ∂(fppMeasure G) := by
        have hrange : Finset.range (k + 2) = insert 0 (Finset.Icc 1 (k + 1)) := by
          ext j
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hrange, Finset.sum_insert (by simp)]
        simp
      have hshift := sum_choose_mul_factorial_div_pow_ennreal D hD0 hDT k
        (fun m ↦ ∫⁻ w, (efppTime G (insert e₀.1.src S) w) ^ m ∂(fppMeasure G))
      rw [hsplit, hshift, mul_add, add_comm]
      congr 1
      simp only [div_eq_mul_inv]
      ring
  change D * ∫⁻ w, (efppTime G S w) ^ (k + 1) ∂(fppMeasure G) = _
  rw [hpart (k + 1), hpart k, Finset.mul_sum]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hcoe : (∑ e₀ : G.inBoundary S,
        if e₀.1.src = G.source then (0 : ℝ≥0∞)
        else ENNReal.ofReal (G.edgeRate e₀.1) *
          ∫⁻ w, (efppTime G (insert e₀.1.src S) w) ^ (k + 1) ∂(fppMeasure G)) =
      ∑ e ∈ G.inBoundary S,
        if e.src = G.source then (0 : ℝ≥0∞)
        else ENNReal.ofReal (G.edgeRate e) *
          ∫⁻ w, (efppTime G (insert e.src S) w) ^ (k + 1) ∂(fppMeasure G) :=
    Finset.sum_coe_sort (G.inBoundary S) (fun e : G.Edge ↦
      if e.src = G.source then (0 : ℝ≥0∞)
      else ENNReal.ofReal (G.edgeRate e) *
        ∫⁻ w, (efppTime G (insert e.src S) w) ^ (k + 1) ∂(fppMeasure G))
  rw [hcoe]
  have hint_eq :
      G.interiorInBoundary S = (G.inBoundary S).filter (fun e ↦ e.src ≠ G.source) := by
    ext e
    simp only [G.mem_interiorInBoundary_iff, Finset.mem_filter, G.mem_inBoundary_iff, and_assoc]
  rw [hint_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e.src = G.source
  · rw [ite_eq_left he, ite_eq_right (not_not.mpr he)]
  · rw [ite_eq_right he, ite_eq_left he]

end BoundaryClockAndLebesgueRecursion

/-! ### 3. Conditional Expectations and Real-Valued Moment Recursions -/

section ConditionalAndRealMomentRecursion

private lemma integrable_pow_fppTime_cond {V : Type*} [Countable V] (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V}
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v)
    (e₀ : G.inBoundary S) (k : ℕ) :
    let _ : Nonempty (G.inBoundary S) := ⟨e₀⟩
    Integrable (fun w ↦ (fppTime G S w) ^ k)
      ((fppMeasure G)[|{w | expArgmin (boundaryClock G S) w = e₀}]) := by
  let _ : Nonempty (G.inBoundary S) := ⟨e₀⟩
  dsimp only
  have hB : (G.inBoundary S).Nonempty := ⟨e₀.1, e₀.2⟩
  have hE_pos : (fppMeasure G) {w | expArgmin (boundaryClock G S) w = e₀} ≠ 0 := by
    rw [measure_boundaryClock_argmin_eq G hB e₀]
    exact ENNReal.div_ne_zero.mpr
      ⟨(ENNReal.ofReal_pos.mpr (G.edgeRate_pos e₀.1)).ne', ENNReal.ofReal_ne_top⟩
  rw [_root_.ProbabilityTheory.cond]
  exact (integrable_pow_fppTime G hreach k).integrableOn.smul_measure
    (ENNReal.inv_ne_top.mpr hE_pos)

private lemma ofReal_cond_integral_pow_fppTime_eq {V : Type*} [Countable V] (G : GossipNetwork V)
    [IsGossipNetwork G] {S : Finset V}
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v)
    (e₀ : G.inBoundary S) (k : ℕ) :
    let _ : Nonempty (G.inBoundary S) := ⟨e₀⟩
    ENNReal.ofReal (∫ w, (fppTime G S w) ^ k
        ∂((fppMeasure G)[|{w | expArgmin (boundaryClock G S) w = e₀}])) =
      ((fppMeasure G) {w | expArgmin (boundaryClock G S) w = e₀})⁻¹ *
        ∫⁻ w in {w | expArgmin (boundaryClock G S) w = e₀},
          (efppTime G S w) ^ k ∂(fppMeasure G) := by
  let _ : Nonempty (G.inBoundary S) := ⟨e₀⟩
  dsimp only
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_pow_fppTime_cond G hreach e₀ k)
    (ae_of_all _ fun w ↦ pow_nonneg (fppTime_nonneg G S w) k),
    _root_.ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
  congr 1
  refine lintegral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [ENNReal.ofReal_pow (fppTime_nonneg G S w),
    ofReal_fppTime_eq_efppTime_of_reachable G hreach w]

/-- Conditional on `{w | expArgmin (boundaryClock G S) w = e₀}` where `e₀` emanates from
`G.source` (`e₀.1.src = G.source`), the conditional `k`-th moment of `fppTime G S` equals
`k ! / (G.totalBoundaryRate S) ^ k`. -/
theorem cond_integral_pow_fppTime_eq_of_source {V : Type*} [Countable V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V}
    (e₀ : G.inBoundary S) (he₀ : e₀.1.src = G.source) (k : ℕ) :
    let _ : Nonempty (G.inBoundary S) := ⟨e₀⟩
    ∫ w, (fppTime G S w) ^ k
        ∂((fppMeasure G)[|{w | expArgmin (boundaryClock G S) w = e₀}]) =
      (Nat.factorial k : ℝ) / (G.totalBoundaryRate S) ^ k := by
  let _ : Nonempty (G.inBoundary S) := ⟨e₀⟩
  dsimp only
  have he₀_mem := (G.mem_inBoundary_iff e₀.1).mp e₀.2
  have h0 : G.source ∉ S := he₀ ▸ he₀_mem.1
  have hadj : G.digraph.Adj G.source e₀.1.dst := he₀ ▸ e₀.1.adj
  have hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v :=
    ⟨e₀.1.dst, he₀_mem.2, Relation.ReflTransGen.single hadj⟩
  have hB : (G.inBoundary S).Nonempty := ⟨e₀.1, e₀.2⟩
  have hR_pos : 0 < G.totalBoundaryRate S := G.totalBoundaryRate_pos_of_nonempty_inBoundary hB
  let E : Set (FPPSample G) := {w | expArgmin (boundaryClock G S) w = e₀}
  have hE_pos : (fppMeasure G) E ≠ 0 := by
    rw [measure_boundaryClock_argmin_eq G hB e₀]
    exact ENNReal.div_ne_zero.mpr
      ⟨(ENNReal.ofReal_pos.mpr (G.edgeRate_pos e₀.1)).ne', ENNReal.ofReal_ne_top⟩
  have hE_top : (fppMeasure G) E ≠ ⊤ := measure_ne_top _ E
  have h_enn : ENNReal.ofReal (∫ w, (fppTime G S w) ^ k ∂((fppMeasure G)[|E])) =
      ENNReal.ofReal ((Nat.factorial k : ℝ) / (G.totalBoundaryRate S) ^ k) := by
    rw [ofReal_cond_integral_pow_fppTime_eq G hreach e₀ k,
      lintegral_set_pow_efppTime_of_source G h0 hB e₀ he₀ k,
      ← measure_boundaryClock_argmin_eq G hB e₀, ← mul_assoc,
      ENNReal.inv_mul_cancel hE_pos hE_top, one_mul,
      ENNReal.ofReal_div_of_pos (pow_pos hR_pos k), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow hR_pos.le]
  have h_lhs_nonneg : 0 ≤ ∫ w, (fppTime G S w) ^ k ∂((fppMeasure G)[|E]) :=
    integral_nonneg fun w ↦ pow_nonneg (fppTime_nonneg G S w) k
  have h_rhs_nonneg : 0 ≤ (Nat.factorial k : ℝ) / (G.totalBoundaryRate S) ^ k := by positivity
  exact (ENNReal.ofReal_eq_ofReal_iff h_lhs_nonneg h_rhs_nonneg).mp h_enn

/-- Conditional on `{w | expArgmin (boundaryClock G S) w = e₀}` where `e₀` emanates from a
non-source vertex (`e₀.1.src ≠ G.source`), the conditional `k`-th moment of `fppTime G S` expands
binomiallly in terms of the unconditional moments of `fppTime G (insert e₀.1.src S)`. -/
theorem cond_integral_pow_fppTime_eq_of_ne_source {V : Type*} [Countable V] [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V}
    (h0 : G.source ∉ S)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v)
    (e₀ : G.inBoundary S) (hu₀ : e₀.1.src ≠ G.source) (k : ℕ) :
    let _ : Nonempty (G.inBoundary S) := ⟨e₀⟩
    ∫ w, (fppTime G S w) ^ k
        ∂((fppMeasure G)[|{w | expArgmin (boundaryClock G S) w = e₀}]) =
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℝ) * ((Nat.factorial j : ℝ) / (G.totalBoundaryRate S) ^ j)) *
          ∫ w, (fppTime G (insert e₀.1.src S) w) ^ (k - j) ∂(fppMeasure G) := by
  let _ : Nonempty (G.inBoundary S) := ⟨e₀⟩
  dsimp only
  have hB : (G.inBoundary S).Nonempty := ⟨e₀.1, e₀.2⟩
  have hR_pos : 0 < G.totalBoundaryRate S := G.totalBoundaryRate_pos_of_nonempty_inBoundary hB
  have hreach_ins : ∃ v ∈ insert e₀.1.src S, Relation.ReflTransGen G.digraph.Adj G.source v := by
    rcases hreach with ⟨v, hvS, hrv⟩
    exact ⟨v, Finset.mem_insert_of_mem hvS, hrv⟩
  let E : Set (FPPSample G) := {w | expArgmin (boundaryClock G S) w = e₀}
  have hE_pos : (fppMeasure G) E ≠ 0 := by
    rw [measure_boundaryClock_argmin_eq G hB e₀]
    exact ENNReal.div_ne_zero.mpr
      ⟨(ENNReal.ofReal_pos.mpr (G.edgeRate_pos e₀.1)).ne', ENNReal.ofReal_ne_top⟩
  have hE_top : (fppMeasure G) E ≠ ⊤ := measure_ne_top _ E
  have hterm_nonneg : ∀ j ∈ Finset.range (k + 1),
      0 ≤ ((Nat.choose k j : ℝ) * ((Nat.factorial j : ℝ) / (G.totalBoundaryRate S) ^ j)) *
        ∫ w, (fppTime G (insert e₀.1.src S) w) ^ (k - j) ∂(fppMeasure G) := by
    intro j _
    refine mul_nonneg (by positivity) ?_
    exact integral_nonneg fun w ↦ pow_nonneg (fppTime_nonneg G (insert e₀.1.src S) w) (k - j)
  have h_enn : ENNReal.ofReal (∫ w, (fppTime G S w) ^ k ∂((fppMeasure G)[|E])) =
      ENNReal.ofReal (∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℝ) * ((Nat.factorial j : ℝ) / (G.totalBoundaryRate S) ^ j)) *
          ∫ w, (fppTime G (insert e₀.1.src S) w) ^ (k - j) ∂(fppMeasure G)) := by
    rw [ofReal_cond_integral_pow_fppTime_eq G hreach e₀ k,
      lintegral_set_pow_efppTime_of_ne_source G h0 hB e₀ hu₀ k,
      ← measure_boundaryClock_argmin_eq G hB e₀, ← mul_assoc,
      ENNReal.inv_mul_cancel hE_pos hE_top, one_mul,
      ENNReal.ofReal_sum_of_nonneg hterm_nonneg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1_nonneg : 0 ≤ (Nat.choose k j : ℝ) *
        ((Nat.factorial j : ℝ) / (G.totalBoundaryRate S) ^ j) := by positivity
    rw [ENNReal.ofReal_mul h1_nonneg,
      ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_div_of_pos (pow_pos hR_pos j),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_pow hR_pos.le,
      ofReal_integral_pow_fppTime G hreach_ins (k - j)]
  have h_lhs_nonneg : 0 ≤ ∫ w, (fppTime G S w) ^ k ∂((fppMeasure G)[|E]) :=
    integral_nonneg fun w ↦ pow_nonneg (fppTime_nonneg G S w) k
  exact (ENNReal.ofReal_eq_ofReal_iff h_lhs_nonneg
    (Finset.sum_nonneg hterm_nonneg)).mp h_enn

/-- Conditional on `{w | expArgmin (boundaryClock G S) w = e₀}` where `e₀` emanates from
`G.source` (`e₀.1.src = G.source`), the conditional expected passage time to `S` is
`(G.totalBoundaryRate S)⁻¹`. -/
theorem cond_integral_fppTime_eq_of_source {V : Type*} [Countable V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V}
    (e₀ : G.inBoundary S) (he₀ : e₀.1.src = G.source) :
    let _ : Nonempty (G.inBoundary S) := ⟨e₀⟩
    ∫ w, fppTime G S w
        ∂((fppMeasure G)[|{w | expArgmin (boundaryClock G S) w = e₀}]) =
      (G.totalBoundaryRate S)⁻¹ := by
  simpa [one_div] using cond_integral_pow_fppTime_eq_of_source G e₀ he₀ 1

/-- Conditional on `{w | expArgmin (boundaryClock G S) w = e₀}` where `e₀` emanates from a
non-source vertex (`e₀.1.src ≠ G.source`), the conditional expected passage time to `S` is
`(G.totalBoundaryRate S)⁻¹ + ∫ w, fppTime G (insert e₀.1.src S) w ∂(fppMeasure G)`. -/
theorem cond_integral_fppTime_eq_of_ne_source {V : Type*} [Countable V] [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V}
    (h0 : G.source ∉ S)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v)
    (e₀ : G.inBoundary S) (hu₀ : e₀.1.src ≠ G.source) :
    let _ : Nonempty (G.inBoundary S) := ⟨e₀⟩
    ∫ w, fppTime G S w
        ∂((fppMeasure G)[|{w | expArgmin (boundaryClock G S) w = e₀}]) =
      (G.totalBoundaryRate S)⁻¹ +
        ∫ w, fppTime G (insert e₀.1.src S) w ∂(fppMeasure G) := by
  let _ : Nonempty (G.inBoundary S) := ⟨e₀⟩
  dsimp only
  have h1 := cond_integral_pow_fppTime_eq_of_ne_source G h0 hreach e₀ hu₀ 1
  simp only [pow_one] at h1
  rw [h1, Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]

/-- **Main real-valued FPP moment recursion.** For a locally finite gossip network `G` on a
countable vertex type with `G.source ∉ S` and `S` reachable from `G.source`,
`E[T(S)^{k+1}] = ((k + 1) * E[T(S)^k] + ∑ e ∈ G.interiorInBoundary S,
G.edgeRate e * E[T(S ∪ {e.src})^{k+1}]) / G.totalBoundaryRate S`. -/
theorem integral_pow_fppTime_eq {V : Type*} [Countable V] [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V}
    (h0 : G.source ∉ S)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) (k : ℕ) :
    ∫ w, (fppTime G S w) ^ (k + 1) ∂(fppMeasure G) =
      ((k + 1 : ℝ) * ∫ w, (fppTime G S w) ^ k ∂(fppMeasure G) +
          ∑ e ∈ G.interiorInBoundary S,
            G.edgeRate e * ∫ w, (fppTime G (insert e.src S) w) ^ (k + 1) ∂(fppMeasure G)) /
        G.totalBoundaryRate S := by
  have hB : (G.inBoundary S).Nonempty := G.nonempty_inBoundary_of_reachable h0 hreach
  have hR_pos : 0 < G.totalBoundaryRate S := G.totalBoundaryRate_pos_of_nonempty_inBoundary hB
  have hreach_ins : ∀ e ∈ G.interiorInBoundary S,
      ∃ v ∈ insert e.src S, Relation.ReflTransGen G.digraph.Adj G.source v := by
    intro e _
    rcases hreach with ⟨v, hvS, hrv⟩
    exact ⟨v, Finset.mem_insert_of_mem hvS, hrv⟩
  have hterm_nonneg : ∀ e ∈ G.interiorInBoundary S,
      0 ≤ G.edgeRate e * ∫ w, (fppTime G (insert e.src S) w) ^ (k + 1) ∂(fppMeasure G) := by
    intro e _
    refine mul_nonneg (G.edgeRate_nonneg e) ?_
    exact integral_nonneg fun w ↦ pow_nonneg (fppTime_nonneg G (insert e.src S) w) (k + 1)
  have h_lhs_nonneg : 0 ≤ ∫ w, (fppTime G S w) ^ (k + 1) ∂(fppMeasure G) :=
    integral_nonneg fun w ↦ pow_nonneg (fppTime_nonneg G S w) (k + 1)
  have hk_nonneg : 0 ≤ ∫ w, (fppTime G S w) ^ k ∂(fppMeasure G) :=
    integral_nonneg fun w ↦ pow_nonneg (fppTime_nonneg G S w) k
  have h_enn : ENNReal.ofReal (G.totalBoundaryRate S *
        ∫ w, (fppTime G S w) ^ (k + 1) ∂(fppMeasure G)) =
      ENNReal.ofReal ((k + 1 : ℝ) * ∫ w, (fppTime G S w) ^ k ∂(fppMeasure G) +
        ∑ e ∈ G.interiorInBoundary S,
          G.edgeRate e * ∫ w, (fppTime G (insert e.src S) w) ^ (k + 1) ∂(fppMeasure G)) := by
    rw [ENNReal.ofReal_mul hR_pos.le, ofReal_integral_pow_fppTime G hreach (k + 1),
      lintegral_pow_efppTime_eq G h0 hB k,
      ENNReal.ofReal_add (mul_nonneg (by positivity) hk_nonneg)
        (Finset.sum_nonneg hterm_nonneg),
      ENNReal.ofReal_mul (by positivity), ofReal_integral_pow_fppTime G hreach k,
      ENNReal.ofReal_sum_of_nonneg hterm_nonneg]
    congr 1
    · norm_cast
    · refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [ENNReal.ofReal_mul (G.edgeRate_nonneg e),
        ofReal_integral_pow_fppTime G (hreach_ins e he) (k + 1)]
  have h_mul : (∫ w, (fppTime G S w) ^ (k + 1) ∂(fppMeasure G)) * G.totalBoundaryRate S =
      (k + 1 : ℝ) * ∫ w, (fppTime G S w) ^ k ∂(fppMeasure G) +
        ∑ e ∈ G.interiorInBoundary S,
          G.edgeRate e * ∫ w, (fppTime G (insert e.src S) w) ^ (k + 1) ∂(fppMeasure G) := by
    rw [mul_comm]
    exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hR_pos.le h_lhs_nonneg)
      (add_nonneg (mul_nonneg (by positivity) hk_nonneg)
        (Finset.sum_nonneg hterm_nonneg))).mp h_enn
  exact (eq_div_iff hR_pos.ne').mpr h_mul

/-- **First-moment FPP recursion.** Under `G.source ∉ S` and reachability of `S` from
`G.source`, `E[T(S)] = (1 + ∑ e ∈ G.interiorInBoundary S, G.edgeRate e * E[T(S ∪ {e.src})]) /
G.totalBoundaryRate S`. -/
theorem integral_fppTime_eq {V : Type*} [Countable V] [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V}
    (h0 : G.source ∉ S)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) :
    ∫ w, fppTime G S w ∂(fppMeasure G) =
      (1 + ∑ e ∈ G.interiorInBoundary S,
          G.edgeRate e * ∫ w, fppTime G (insert e.src S) w ∂(fppMeasure G)) /
        G.totalBoundaryRate S := by
  have h := integral_pow_fppTime_eq G h0 hreach 0
  simp only [pow_one, CharP.cast_eq_zero, zero_add, pow_zero, integral_const,
    probReal_univ, smul_eq_mul, mul_one] at h
  exact h

/-- **Vertex-indexed FPP moment recursion.** Re-indexes `integral_pow_fppTime_eq` over the
non-source in-neighborhood `G.nonSourceInNeighbors S` with vertex-to-set rates
`G.vertexToSetRate u S`. -/
theorem integral_pow_fppTime_eq_sum_neighbors {V : Type*} [Countable V] [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V}
    (h0 : G.source ∉ S)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) (k : ℕ) :
    ∫ w, (fppTime G S w) ^ (k + 1) ∂(fppMeasure G) =
      ((k + 1 : ℝ) * ∫ w, (fppTime G S w) ^ k ∂(fppMeasure G) +
          ∑ u ∈ G.nonSourceInNeighbors S,
            G.vertexToSetRate u S * ∫ w, (fppTime G (insert u S) w) ^ (k + 1) ∂(fppMeasure G)) /
        G.totalBoundaryRate S := by
  rw [integral_pow_fppTime_eq G h0 hreach k]
  congr 2
  simpa only [smul_eq_mul] using G.sum_interiorInBoundary_mul_insert S
    (fun T ↦ ∫ w, (fppTime G T w) ^ (k + 1) ∂(fppMeasure G))

/-- **Vertex-indexed first-moment FPP recursion.** Re-indexes `integral_fppTime_eq` over the
non-source in-neighborhood `G.nonSourceInNeighbors S` with vertex-to-set rates
`G.vertexToSetRate u S`. -/
theorem integral_fppTime_eq_sum_neighbors {V : Type*} [Countable V] [DecidableEq V]
    (G : GossipNetwork V) [IsGossipNetwork G] {S : Finset V}
    (h0 : G.source ∉ S)
    (hreach : ∃ v ∈ S, Relation.ReflTransGen G.digraph.Adj G.source v) :
    ∫ w, fppTime G S w ∂(fppMeasure G) =
      (1 + ∑ u ∈ G.nonSourceInNeighbors S,
          G.vertexToSetRate u S * ∫ w, fppTime G (insert u S) w ∂(fppMeasure G)) /
        G.totalBoundaryRate S := by
  rw [integral_fppTime_eq G h0 hreach]
  congr 2
  simpa only [smul_eq_mul] using G.sum_interiorInBoundary_mul_insert S
    (fun T ↦ ∫ w, fppTime G T w ∂(fppMeasure G))

-- Concrete non-degenerate witness on `twoNodeNetwork`: the first two moments of the passage
-- time to `{1}` are `1` and `2`.
example :
    ∫ w, fppTime twoNodeNetwork ({1} : Finset (Fin 2)) w ∂(fppMeasure twoNodeNetwork) = 1 ∧
      ∫ w, (fppTime twoNodeNetwork ({1} : Finset (Fin 2)) w) ^ 2
        ∂(fppMeasure twoNodeNetwork) = 2 := by
  have h0 : twoNodeNetwork.source ∉ ({1} : Finset (Fin 2)) := by decide
  have hreach : ∃ v ∈ ({1} : Finset (Fin 2)),
      Relation.ReflTransGen twoNodeNetwork.digraph.Adj twoNodeNetwork.source v :=
    ⟨1, Finset.mem_singleton_self 1, Relation.ReflTransGen.single ⟨rfl, rfl⟩⟩
  have h1 : ∫ w, fppTime twoNodeNetwork ({1} : Finset (Fin 2)) w ∂(fppMeasure twoNodeNetwork) =
      1 := by
    rw [integral_fppTime_eq twoNodeNetwork h0 hreach,
      twoNodeNetwork_interiorInBoundary_singleton_one,
      twoNodeNetwork_totalBoundaryRate_singleton_one, Finset.sum_empty, add_zero, div_one]
  refine ⟨h1, ?_⟩
  have h2 := integral_pow_fppTime_eq twoNodeNetwork h0 hreach 1
  rw [twoNodeNetwork_interiorInBoundary_singleton_one,
    twoNodeNetwork_totalBoundaryRate_singleton_one, Finset.sum_empty, add_zero, div_one] at h2
  simp only [pow_one] at h2
  rw [h2, h1]
  norm_num

end ConditionalAndRealMomentRecursion

end PaperLib.ProbabilityTheory
