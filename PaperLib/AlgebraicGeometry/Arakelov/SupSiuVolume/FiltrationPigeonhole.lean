module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Order.OrderClosed

/-!
# Exact-Sequence Pigeonhole, Filtration Telescoping, and Siu Subtraction

This module develops Xinyi Yuan's exact-sequence fiber-difference pigeonhole inequality
(Yuan 2008, *Invent. Math.* 173, Lemma 2.3 and §2.2–2.3, building on S. Zhang 1995, *J. Amer.
Math. Soc.* 8, 187–221), $m$-step divisor-restriction filtration telescoping, the degree-$(d + 1)$
factorial-ratio Siu subtraction asymptotic lemma, and the diagonal nef-perturbation continuity
reduction, together with concrete integer polynomial evaluation filtration witnesses and sharpness
counterexamples.

## Main declarations

* `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.fiberFinset`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.card_fiberFinset_le_of_leftExact`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.card_le_mul_of_leftExact`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.log_card_ge_sub_of_leftExact`:
  Yuan's exact-sequence fiber-difference pigeonhole inequality and logarithmic small-section bound.
* `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.divSafeRadius`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.gauge_fiber_diff_le_one`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.card_le_mul_of_gauge_leftExact`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.card_le_mul_of_seminormed_leftExact`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.card_le_mul_of_covered_quotient`:
  quantitative gauge, seminormed, and covered-quotient local-section-lift bounds.
* `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.stepIncl`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.dyadicStepRadius`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.distortedStepRadius`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.card_filtration_le_mul_prod`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.log_card_filtration_ge_sub_sum`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.card_subgroup_filtration_dyadic_le`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.euler_char_filtration_telescope_ge`:
  $m$-step subgroup filtration product, logarithmic, and Euler-characteristic telescoping.
* `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.volScale`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.volScale_mul_pow_d`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.eventually_volScale_ge_of_tendsto`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.ereal_siu_liminf_ge`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.real_siu_liminf_ge`:
  degree-$(d + 1)$ factorial-ratio Siu subtraction asymptotic lower bounds in `ℝ` and `EReal`.
* `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.siuIntersectionDiff`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.perturbation_sub_cancel`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.tendsto_siuIntersectionDiff_nhdsWithin_zero`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.nef_perturbation_siu_of_ample_diag`:
  diagonal cancellation, polynomial continuity, and nef-perturbation reduction.
* `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.polyEvalHom`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.polyVanishSubgroup`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.polyBox_step_zero_pigeonhole`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.polyBox_two_step_filtration_witness`,
  `AlgebraicGeometry.Arakelov.FiltrationPigeonhole.exists_nonExact_card_gt_mul`:
  integer polynomial evaluation filtration witnesses and sharpness counterexamples.
-/

@[expose] public section

open Filter Topology
open scoped Nat

namespace AlgebraicGeometry.Arakelov.FiltrationPigeonhole

private theorem log_sub_le_log_of_le_mul {a b c : ℕ} (ha : 0 < a) (hc : 0 < c) (hle : a ≤ b * c) :
    Real.log (a : ℝ) - Real.log (c : ℝ) ≤ Real.log (b : ℝ) := by
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | hpos
    · rw [zero_mul] at hle
      omega
    · exact hpos
  have hle_r : (a : ℝ) ≤ (b : ℝ) * (c : ℝ) := by exact_mod_cast hle
  have ha_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hb)
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hc)
  have hlog : Real.log (a : ℝ) ≤ Real.log ((b : ℝ) * (c : ℝ)) := Real.log_le_log ha_r hle_r
  rw [Real.log_mul hb_ne hc_ne] at hlog
  linarith

private theorem continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | insert a t hat ih =>
    have ha : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have ht : Continuous (fun x ↦ ∑ i ∈ t, f i x) :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x := by
      ext x
      exact Finset.sum_insert hat
    rw [hsum]
    exact ha.add ht

/-! ### 1. Exact-Sequence Fiber-Difference Pigeonhole Inequality -/

/-- The fiber of a finite set `S_E` over `q : Q` along a map `π : E → Q`. -/
def fiberFinset {E Q : Type*} [DecidableEq Q] (π : E → Q) (S_E : Finset E) (q : Q) : Finset E :=
  S_E.filter (fun y ↦ π y = q)

/-- Definitional unfolding of `fiberFinset`. -/
theorem fiberFinset_def {E Q : Type*} [DecidableEq Q] (π : E → Q) (S_E : Finset E) (q : Q) :
    fiberFinset π S_E q = S_E.filter (fun y ↦ π y = q) :=
  rfl

/-- Membership characterization for `fiberFinset`. -/
@[simp]
theorem mem_fiberFinset {E Q : Type*} [DecidableEq Q] (π : E → Q) (S_E : Finset E) (q : Q)
    (y : E) : y ∈ fiberFinset π S_E q ↔ y ∈ S_E ∧ π y = q :=
  Finset.mem_filter

/-- Division-safe gauge radius `(2 * Λ_div)⁻¹`, ensuring differences of gauge at most
`divSafeRadius Λ_div` lift to kernel elements of gauge at most `1`. -/
noncomputable def divSafeRadius (Λ_div : ℝ) : ℝ :=
  (2 * Λ_div)⁻¹

/-- Definitional unfolding of `divSafeRadius`. -/
@[simp]
theorem divSafeRadius_def (Λ_div : ℝ) : divSafeRadius Λ_div = (2 * Λ_div)⁻¹ :=
  rfl

/-- Positivity of `divSafeRadius Λ_div` when `0 < Λ_div`. -/
theorem divSafeRadius_pos {Λ_div : ℝ} (hΛ : 0 < Λ_div) : 0 < divSafeRadius Λ_div := by
  rw [divSafeRadius_def]
  positivity

/-- Each fiber of `π` in `S_E` has cardinality at most `S_K.card` when `0 → K →[ι] E →[π] Q` is
left-exact and pairwise fiber differences lift into `S_K`. -/
theorem card_fiberFinset_le_of_leftExact {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q] [DecidableEq Q]
    (ι : K →+ E) (_hι : Function.Injective ι) (π : E →+ Q)
    (hexact : ∀ y : E, π y = 0 → y ∈ ι.range) (S_E : Finset E) (S_K : Finset K)
    (hdiff : ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E, ∀ x : K, ι x = y₁ - y₂ → x ∈ S_K) (q : Q) :
    (fiberFinset π S_E q).card ≤ S_K.card := by
  classical
  rcases (fiberFinset π S_E q).eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
  · rw [hemp]
    exact Nat.zero_le _
  · rw [mem_fiberFinset] at hy₀
    have hker : ∀ y : E, π y = q → ∃ x : K, ι x = y - y₀ := by
      intro y hyq
      apply hexact (y - y₀)
      rw [map_sub, hyq, hy₀.2, sub_self]
    let liftFn : E → K := fun y ↦ if h : π y = q then Classical.choose (hker y h) else 0
    have hspec : ∀ y ∈ fiberFinset π S_E q, ι (liftFn y) = y - y₀ := by
      intro y hy
      rw [mem_fiberFinset] at hy
      simp only [liftFn, hy.2, ↓reduceDIte]
      exact Classical.choose_spec (hker y hy.2)
    have hmaps : Set.MapsTo liftFn (fiberFinset π S_E q : Set E) (S_K : Set K) := by
      intro y hy
      have hy_m : y ∈ fiberFinset π S_E q := hy
      have hs := hspec y hy_m
      rw [mem_fiberFinset] at hy_m
      exact hdiff y hy_m.1 y₀ hy₀.1 (liftFn y) hs
    have hinj : Set.InjOn liftFn (fiberFinset π S_E q : Set E) := by
      intro y₁ hy₁ y₂ hy₂ heq
      have hsub : y₁ - y₀ = y₂ - y₀ := by rw [← hspec y₁ hy₁, ← hspec y₂ hy₂, heq]
      exact sub_left_inj.mp hsub
    exact Finset.card_le_card_of_injOn liftFn hmaps hinj

/-- **Yuan's Exact-Sequence Fiber-Difference Pigeonhole Inequality** (Yuan 2008, Lemma 2.3). -/
theorem card_le_mul_of_leftExact {K E Q : Type*} [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ι : K →+ E) (hι : Function.Injective ι) (π : E →+ Q)
    (hexact : ∀ y : E, π y = 0 → y ∈ ι.range)
    (S_E : Finset E) (S_K : Finset K) (S_Q : Finset Q)
    (hπ : π '' (S_E : Set E) ⊆ (S_Q : Set Q))
    (hdiff : ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E, ∀ x : K, ι x = y₁ - y₂ → x ∈ S_K) :
    S_E.card ≤ S_K.card * S_Q.card := by
  classical
  apply Finset.card_le_mul_card_image_of_maps_to (f := π)
  · intro y hy
    exact Finset.mem_coe.mp (hπ (Set.mem_image_of_mem π hy))
  · intro q _hq
    exact card_fiberFinset_le_of_leftExact ι hι π hexact S_E S_K hdiff q

/-- Pointwise `MapsTo` formulation of `card_le_mul_of_leftExact`. -/
theorem card_le_mul_of_leftExact_mapsTo {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ι : K →+ E) (hι : Function.Injective ι) (π : E →+ Q)
    (hexact : ∀ y : E, π y = 0 → y ∈ ι.range)
    (S_E : Finset E) (S_K : Finset K) (S_Q : Finset Q) (hπ : ∀ y ∈ S_E, π y ∈ S_Q)
    (hdiff : ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E, ∀ x : K, ι x = y₁ - y₂ → x ∈ S_K) :
    S_E.card ≤ S_K.card * S_Q.card := by
  apply card_le_mul_of_leftExact ι hι π hexact S_E S_K S_Q _ hdiff
  rintro _ ⟨y, hy, rfl⟩
  exact hπ y hy

/-- Nonemptiness propagation: `0 < S_E.card` implies `0 < S_K.card`. -/
theorem card_pos_of_leftExact {K E Q : Type*} [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ι : K →+ E) (hι : Function.Injective ι) (π : E →+ Q)
    (hexact : ∀ y : E, π y = 0 → y ∈ ι.range)
    (S_E : Finset E) (S_K : Finset K) (S_Q : Finset Q)
    (hπ : π '' (S_E : Set E) ⊆ (S_Q : Set Q))
    (hdiff : ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E, ∀ x : K, ι x = y₁ - y₂ → x ∈ S_K) (hSE : 0 < S_E.card) :
    0 < S_K.card := by
  have hle := card_le_mul_of_leftExact ι hι π hexact S_E S_K S_Q hπ hdiff
  rcases Nat.eq_zero_or_pos S_K.card with hzero | hpos
  · rw [hzero, zero_mul] at hle
    omega
  · exact hpos

/-- **Logarithmic Small-Section Exact-Sequence Inequality**. -/
theorem log_card_ge_sub_of_leftExact {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ι : K →+ E) (hι : Function.Injective ι) (π : E →+ Q)
    (hexact : ∀ y : E, π y = 0 → y ∈ ι.range)
    (S_E : Finset E) (S_K : Finset K) (S_Q : Finset Q)
    (hπ : π '' (S_E : Set E) ⊆ (S_Q : Set Q))
    (hdiff : ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E, ∀ x : K, ι x = y₁ - y₂ → x ∈ S_K)
    (hSE : 0 < S_E.card) (hSQ : 0 < S_Q.card) :
    Real.log (S_E.card : ℝ) - Real.log (S_Q.card : ℝ) ≤ Real.log (S_K.card : ℝ) :=
  log_sub_le_log_of_le_mul hSE hSQ (card_le_mul_of_leftExact ι hι π hexact S_E S_K S_Q hπ hdiff)

/-! ### 2. Gauge, Seminormed, and Covered-Quotient Specializations -/

/-- General radius gauge bound `nK x ≤ 2 * Λ_div * R` for lifted differences. -/
theorem gauge_fiber_diff_le {K E : Type*} [AddCommGroup K] [AddCommGroup E]
    (ι : K →+ E) (nK : K → ℝ) (nE : E → ℝ) (hnE_sub : ∀ y₁ y₂ : E, nE (y₁ - y₂) ≤ nE y₁ + nE y₂)
    {Λ_div R : ℝ} (hΛ : 0 ≤ Λ_div) (hdiv : ∀ x : K, nK x ≤ Λ_div * nE (ι x))
    {y₁ y₂ : E} (hy₁ : nE y₁ ≤ R) (hy₂ : nE y₂ ≤ R) {x : K} (hx : ι x = y₁ - y₂) :
    nK x ≤ 2 * Λ_div * R := by
  have h1 : nK x ≤ Λ_div * nE (y₁ - y₂) := by simpa [hx] using hdiv x
  have h2 : nE (y₁ - y₂) ≤ 2 * R := by linarith [hnE_sub y₁ y₂]
  linarith [mul_le_mul_of_nonneg_left h2 hΛ]

/-- At `R = divSafeRadius Λ_div = (2 * Λ_div)⁻¹` (`0 < Λ_div`), any kernel lift `x` of `y₁ - y₂`
satisfies `nK x ≤ 1`. -/
theorem gauge_fiber_diff_le_one {K E : Type*} [AddCommGroup K] [AddCommGroup E]
    (ι : K →+ E) (nK : K → ℝ) (nE : E → ℝ) (hnE_sub : ∀ y₁ y₂ : E, nE (y₁ - y₂) ≤ nE y₁ + nE y₂)
    {Λ_div : ℝ} (hΛ : 0 < Λ_div) (hdiv : ∀ x : K, nK x ≤ Λ_div * nE (ι x))
    {y₁ y₂ : E} (hy₁ : nE y₁ ≤ divSafeRadius Λ_div) (hy₂ : nE y₂ ≤ divSafeRadius Λ_div)
    {x : K} (hx : ι x = y₁ - y₂) : nK x ≤ 1 := by
  have hbound := gauge_fiber_diff_le ι nK nE hnE_sub hΛ.le hdiv hy₁ hy₂ hx
  have hne : 2 * Λ_div ≠ 0 := by positivity
  have hcancel : 2 * Λ_div * divSafeRadius Λ_div = 1 := mul_inv_cancel₀ hne
  linarith

/-- **Quantitative Gauge Exact-Sequence Small-Section Bound**. -/
theorem card_le_mul_of_gauge_leftExact {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ι : K →+ E) (hι : Function.Injective ι) (π : E →+ Q)
    (hexact : ∀ y : E, π y = 0 → y ∈ ι.range) (nK : K → ℝ) (nE : E → ℝ) (nQ : Q → ℝ)
    (hnE_sub : ∀ y₁ y₂ : E, nE (y₁ - y₂) ≤ nE y₁ + nE y₂) {Λ_div B : ℝ} (hΛ : 0 < Λ_div)
    (hB : 0 ≤ B) (hdiv : ∀ x : K, nK x ≤ Λ_div * nE (ι x)) (hres : ∀ y : E, nQ (π y) ≤ B * nE y)
    (S_E : Finset E) (S_K : Finset K) (S_Q : Finset Q)
    (hSE_norm : ∀ y ∈ S_E, nE y ≤ divSafeRadius Λ_div)
    (hSQ_mem : ∀ y ∈ S_E, nQ (π y) ≤ B * divSafeRadius Λ_div → π y ∈ S_Q)
    (hSK_mem : ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E, ∀ x : K, ι x = y₁ - y₂ → nK x ≤ 1 → x ∈ S_K) :
    S_E.card ≤ S_K.card * S_Q.card := by
  apply card_le_mul_of_leftExact_mapsTo ι hι π hexact S_E S_K S_Q
  · intro y hy
    exact hSQ_mem y hy ((hres y).trans (mul_le_mul_of_nonneg_left (hSE_norm y hy) hB))
  · intro y₁ hy₁ y₂ hy₂ x hx
    exact hSK_mem y₁ hy₁ y₂ hy₂ x hx
      (gauge_fiber_diff_le_one ι nK nE hnE_sub hΛ hdiv (hSE_norm y₁ hy₁) (hSE_norm y₂ hy₂) hx)

/-- Logarithmic form of `card_le_mul_of_gauge_leftExact`. -/
theorem log_card_ge_sub_of_gauge_leftExact {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ι : K →+ E) (hι : Function.Injective ι) (π : E →+ Q)
    (hexact : ∀ y : E, π y = 0 → y ∈ ι.range) (nK : K → ℝ) (nE : E → ℝ) (nQ : Q → ℝ)
    (hnE_sub : ∀ y₁ y₂ : E, nE (y₁ - y₂) ≤ nE y₁ + nE y₂) {Λ_div B : ℝ} (hΛ : 0 < Λ_div)
    (hB : 0 ≤ B) (hdiv : ∀ x : K, nK x ≤ Λ_div * nE (ι x)) (hres : ∀ y : E, nQ (π y) ≤ B * nE y)
    (S_E : Finset E) (S_K : Finset K) (S_Q : Finset Q)
    (hSE_norm : ∀ y ∈ S_E, nE y ≤ divSafeRadius Λ_div)
    (hSQ_mem : ∀ y ∈ S_E, nQ (π y) ≤ B * divSafeRadius Λ_div → π y ∈ S_Q)
    (hSK_mem : ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E, ∀ x : K, ι x = y₁ - y₂ → nK x ≤ 1 → x ∈ S_K)
    (hSE : 0 < S_E.card) (hSQ : 0 < S_Q.card) :
    Real.log (S_E.card : ℝ) - Real.log (S_Q.card : ℝ) ≤ Real.log (S_K.card : ℝ) :=
  log_sub_le_log_of_le_mul hSE hSQ
    (card_le_mul_of_gauge_leftExact ι hι π hexact nK nE nQ hnE_sub hΛ hB hdiv hres
      S_E S_K S_Q hSE_norm hSQ_mem hSK_mem)

/-- Specialization of `card_le_mul_of_gauge_leftExact` to `SeminormedAddCommGroup`s. -/
theorem card_le_mul_of_seminormed_leftExact {K E Q : Type*}
    [SeminormedAddCommGroup K] [SeminormedAddCommGroup E] [SeminormedAddCommGroup Q]
    (ι : K →+ E) (hι : Function.Injective ι) (π : E →+ Q)
    (hexact : ∀ y : E, π y = 0 → y ∈ ι.range) {Λ_div B : ℝ} (hΛ : 0 < Λ_div) (hB : 0 ≤ B)
    (hdiv : ∀ x : K, ‖x‖ ≤ Λ_div * ‖ι x‖) (hres : ∀ y : E, ‖π y‖ ≤ B * ‖y‖)
    (S_E : Finset E) (S_K : Finset K) (S_Q : Finset Q)
    (hSE_norm : ∀ y ∈ S_E, ‖y‖ ≤ divSafeRadius Λ_div)
    (hSQ_mem : ∀ y ∈ S_E, ‖π y‖ ≤ B * divSafeRadius Λ_div → π y ∈ S_Q)
    (hSK_mem : ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E, ∀ x : K, ι x = y₁ - y₂ → ‖x‖ ≤ 1 → x ∈ S_K) :
    S_E.card ≤ S_K.card * S_Q.card :=
  card_le_mul_of_gauge_leftExact ι hι π hexact norm norm norm norm_sub_le hΛ hB hdiv hres
    S_E S_K S_Q hSE_norm hSQ_mem hSK_mem

/-- Norm bound `nK x ≤ 2 * Λ_div * (R + C_lift * δ)` for local-section-corrected fiber
differences. -/
theorem covered_quotient_lift_norm_le {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ι : K →+ E) (π : E →+ Q) (nK : K → ℝ) (nE : E → ℝ) (nQ : Q → ℝ)
    (hnE_sub : ∀ y₁ y₂ : E, nE (y₁ - y₂) ≤ nE y₁ + nE y₂) (σ : Q → E)
    {Λ_div R δ C_lift : ℝ} (hΛ : 0 ≤ Λ_div) (hC : 0 ≤ C_lift)
    (hdiv : ∀ x : K, nK x ≤ Λ_div * nE (ι x))
    (hσ_bound : ∀ z : Q, nQ z ≤ δ → nE (σ z) ≤ C_lift * nQ z)
    {y₁ y₂ : E} {qj : Q} (hy₁ : nE y₁ ≤ R) (hy₂ : nE y₂ ≤ R)
    (hq₁ : nQ (π y₁ - qj) ≤ δ) (hq₂ : nQ (π y₂ - qj) ≤ δ)
    {x : K} (hx : ι x = (y₁ - y₂) - (σ (π y₁ - qj) - σ (π y₂ - qj))) :
    nK x ≤ 2 * Λ_div * (R + C_lift * δ) := by
  have hs₁ := (hσ_bound (π y₁ - qj) hq₁).trans (mul_le_mul_of_nonneg_left hq₁ hC)
  have hs₂ := (hσ_bound (π y₂ - qj) hq₂).trans (mul_le_mul_of_nonneg_left hq₂ hC)
  have htot : nE (ι x) ≤ 2 * (R + C_lift * δ) := by
    rw [hx]
    linarith [hnE_sub (y₁ - y₂) (σ (π y₁ - qj) - σ (π y₂ - qj)), hnE_sub y₁ y₂,
      hnE_sub (σ (π y₁ - qj)) (σ (π y₂ - qj))]
  linarith [hdiv x, mul_le_mul_of_nonneg_left htot hΛ]

/-- **Covered-Quotient Pigeonhole Inequality** with bounded local section lift `σ`. -/
theorem card_le_mul_of_covered_quotient {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ι : K →+ E) (_hι : Function.Injective ι) (π : E →+ Q)
    (hexact : ∀ y : E, π y = 0 → y ∈ ι.range) (nE : E → ℝ) (nQ : Q → ℝ)
    (hnE_sub : ∀ y₁ y₂ : E, nE (y₁ - y₂) ≤ nE y₁ + nE y₂) (S_E : Finset E) (S_K : Finset K)
    (N_cov : ℕ) (q : Fin N_cov → Q) (σ : Q → E) {δ C_lift : ℝ} (hC : 0 ≤ C_lift)
    (hcov : ∀ y ∈ S_E, ∃ j : Fin N_cov, nQ (π y - q j) ≤ δ)
    (hσ_sec : ∀ z : Q, nQ z ≤ δ → π (σ z) = z)
    (hσ_bound : ∀ z : Q, nQ z ≤ δ → nE (σ z) ≤ C_lift * nQ z)
    (hsep : ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E, nE (y₁ - y₂) ≤ 2 * C_lift * δ → y₁ = y₂)
    (hdiff : ∀ (j : Fin N_cov), ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E,
      nQ (π y₁ - q j) ≤ δ → nQ (π y₂ - q j) ≤ δ →
      ∀ x : K, ι x = (y₁ - y₂) - (σ (π y₁ - q j) - σ (π y₂ - q j)) → x ∈ S_K) :
    S_E.card ≤ S_K.card * N_cov := by
  classical
  rcases S_E.eq_empty_or_nonempty with hemp | ⟨y_base, hy_base⟩
  · rw [hemp]
    exact Nat.zero_le _
  · obtain ⟨j_def, _⟩ := hcov y_base hy_base
    let idxFn : E → Fin N_cov := fun y ↦
      if hy : y ∈ S_E then Classical.choose (hcov y hy) else j_def
    have hidx : ∀ y ∈ S_E, nQ (π y - q (idxFn y)) ≤ δ := by
      intro y hy
      simp only [idxFn, hy, ↓reduceDIte]
      exact Classical.choose_spec (hcov y hy)
    rw [← Finset.card_fin N_cov]
    apply Finset.card_le_mul_card_image_of_maps_to (f := idxFn) (fun y _ ↦ Finset.mem_univ _)
    intro j _hj
    let bin : Finset E := S_E.filter (fun y ↦ idxFn y = j)
    change bin.card ≤ S_K.card
    rcases bin.eq_empty_or_nonempty with hbin_emp | ⟨y₀, hy₀⟩
    · rw [hbin_emp]
      exact Nat.zero_le _
    · rw [Finset.mem_filter] at hy₀
      have hy₀_q : nQ (π y₀ - q j) ≤ δ := hy₀.2 ▸ hidx y₀ hy₀.1
      have hker : ∀ y ∈ bin, ∃ x : K, ι x = (y - y₀) - (σ (π y - q j) - σ (π y₀ - q j)) := by
        intro y hy
        rw [Finset.mem_filter] at hy
        have hy_q : nQ (π y - q j) ≤ δ := hy.2 ▸ hidx y hy.1
        apply hexact
        rw [map_sub, map_sub, map_sub, hσ_sec (π y - q j) hy_q, hσ_sec (π y₀ - q j) hy₀_q]
        abel
      let liftBin : E → K := fun y ↦ if hy : y ∈ bin then Classical.choose (hker y hy) else 0
      have hspec : ∀ y ∈ bin, ι (liftBin y) = (y - y₀) - (σ (π y - q j) - σ (π y₀ - q j)) := by
        intro y hy
        simp only [liftBin, hy, ↓reduceDIte]
        exact Classical.choose_spec (hker y hy)
      have hmaps : Set.MapsTo liftBin (bin : Set E) (S_K : Set K) := by
        intro y hy
        have hy_b : y ∈ bin := hy
        have hs := hspec y hy_b
        rw [Finset.mem_filter] at hy_b
        exact hdiff j y hy_b.1 y₀ hy₀.1 (hy_b.2 ▸ hidx y hy_b.1) hy₀_q (liftBin y) hs
      have hinj : Set.InjOn liftBin (bin : Set E) := by
        intro y₁ hy₁ y₂ hy₂ heq
        have hy₁_b : y₁ ∈ bin := hy₁
        have hy₂_b : y₂ ∈ bin := hy₂
        have heq_ι : (y₁ - y₀) - (σ (π y₁ - q j) - σ (π y₀ - q j)) =
            (y₂ - y₀) - (σ (π y₂ - q j) - σ (π y₀ - q j)) := by
          rw [← hspec y₁ hy₁_b, ← hspec y₂ hy₂_b, heq]
        have hdiff_eq : y₁ - y₂ = σ (π y₁ - q j) - σ (π y₂ - q j) := by
          calc
            y₁ - y₂ = ((y₁ - y₀) - (σ (π y₁ - q j) - σ (π y₀ - q j))) -
                ((y₂ - y₀) - (σ (π y₂ - q j) - σ (π y₀ - q j))) +
                (σ (π y₁ - q j) - σ (π y₂ - q j)) := by abel
            _ = σ (π y₁ - q j) - σ (π y₂ - q j) := by rw [heq_ι, sub_self, zero_add]
        rw [Finset.mem_filter] at hy₁_b hy₂_b
        have hy₁_q : nQ (π y₁ - q j) ≤ δ := hy₁_b.2 ▸ hidx y₁ hy₁_b.1
        have hy₂_q : nQ (π y₂ - q j) ≤ δ := hy₂_b.2 ▸ hidx y₂ hy₂_b.1
        have hs₁ := (hσ_bound (π y₁ - q j) hy₁_q).trans (mul_le_mul_of_nonneg_left hy₁_q hC)
        have hs₂ := (hσ_bound (π y₂ - q j) hy₂_q).trans (mul_le_mul_of_nonneg_left hy₂_q hC)
        apply hsep y₁ hy₁_b.1 y₂ hy₂_b.1
        rw [hdiff_eq]
        linarith [hnE_sub (σ (π y₁ - q j)) (σ (π y₂ - q j))]
      exact Finset.card_le_card_of_injOn liftBin hmaps hinj

/-- Discrete `η`-separation corollary of `card_le_mul_of_covered_quotient` when
`2 * C_lift * δ < η`. -/
theorem card_le_mul_of_covered_quotient_sep {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ι : K →+ E) (hι : Function.Injective ι) (π : E →+ Q)
    (hexact : ∀ y : E, π y = 0 → y ∈ ι.range) (nE : E → ℝ) (nQ : Q → ℝ)
    (hnE_sub : ∀ y₁ y₂ : E, nE (y₁ - y₂) ≤ nE y₁ + nE y₂) (S_E : Finset E) (S_K : Finset K)
    (N_cov : ℕ) (q : Fin N_cov → Q) (σ : Q → E) {δ C_lift η : ℝ} (hC : 0 ≤ C_lift)
    (hδη : 2 * C_lift * δ < η) (hcov : ∀ y ∈ S_E, ∃ j : Fin N_cov, nQ (π y - q j) ≤ δ)
    (hσ_sec : ∀ z : Q, nQ z ≤ δ → π (σ z) = z)
    (hσ_bound : ∀ z : Q, nQ z ≤ δ → nE (σ z) ≤ C_lift * nQ z)
    (hsep : ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E, y₁ ≠ y₂ → η ≤ nE (y₁ - y₂))
    (hdiff : ∀ (j : Fin N_cov), ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E,
      nQ (π y₁ - q j) ≤ δ → nQ (π y₂ - q j) ≤ δ →
      ∀ x : K, ι x = (y₁ - y₂) - (σ (π y₁ - q j) - σ (π y₂ - q j)) → x ∈ S_K) :
    S_E.card ≤ S_K.card * N_cov := by
  apply card_le_mul_of_covered_quotient ι hι π hexact nE nQ hnE_sub S_E S_K N_cov q σ
    hC hcov hσ_sec hσ_bound _ hdiff
  intro y₁ hy₁ y₂ hy₂ hle
  by_contra hne
  linarith [hsep y₁ hy₁ y₂ hy₂ hne]

/-- Logarithmic form of `card_le_mul_of_covered_quotient`. -/
theorem log_card_ge_sub_of_covered_quotient {K E Q : Type*}
    [AddCommGroup K] [AddCommGroup E] [AddCommGroup Q]
    (ι : K →+ E) (hι : Function.Injective ι) (π : E →+ Q)
    (hexact : ∀ y : E, π y = 0 → y ∈ ι.range) (nE : E → ℝ) (nQ : Q → ℝ)
    (hnE_sub : ∀ y₁ y₂ : E, nE (y₁ - y₂) ≤ nE y₁ + nE y₂) (S_E : Finset E) (S_K : Finset K)
    (N_cov : ℕ) (q : Fin N_cov → Q) (σ : Q → E) {δ C_lift : ℝ} (hC : 0 ≤ C_lift)
    (hcov : ∀ y ∈ S_E, ∃ j : Fin N_cov, nQ (π y - q j) ≤ δ)
    (hσ_sec : ∀ z : Q, nQ z ≤ δ → π (σ z) = z)
    (hσ_bound : ∀ z : Q, nQ z ≤ δ → nE (σ z) ≤ C_lift * nQ z)
    (hsep : ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E, nE (y₁ - y₂) ≤ 2 * C_lift * δ → y₁ = y₂)
    (hdiff : ∀ (j : Fin N_cov), ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E,
      nQ (π y₁ - q j) ≤ δ → nQ (π y₂ - q j) ≤ δ →
      ∀ x : K, ι x = (y₁ - y₂) - (σ (π y₁ - q j) - σ (π y₂ - q j)) → x ∈ S_K)
    (hSE : 0 < S_E.card) (hN : 0 < N_cov) :
    Real.log (S_E.card : ℝ) - Real.log (N_cov : ℝ) ≤ Real.log (S_K.card : ℝ) :=
  log_sub_le_log_of_le_mul hSE hN
    (card_le_mul_of_covered_quotient ι hι π hexact nE nQ hnE_sub S_E S_K N_cov q σ
      hC hcov hσ_sec hσ_bound hsep hdiff)

/-! ### 3. Multi-Step Filtration Telescoping -/

/-- Canonical subgroup inclusion homomorphism `E (j + 1) →+ E j` when `E (j + 1) ≤ E j`. -/
def stepIncl {M : Type*} [AddCommGroup M] (E : ℕ → AddSubgroup M) (j : ℕ)
    (hle : E (j + 1) ≤ E j) : E (j + 1) →+ E j :=
  AddSubgroup.inclusion hle

/-- Definitional unfolding of `stepIncl`. -/
theorem stepIncl_def {M : Type*} [AddCommGroup M] (E : ℕ → AddSubgroup M) (j : ℕ)
    (hle : E (j + 1) ≤ E j) : stepIncl E j hle = AddSubgroup.inclusion hle :=
  rfl

/-- Coercion to `M` commutes with `stepIncl`. -/
@[simp]
theorem coe_stepIncl_apply {M : Type*} [AddCommGroup M] (E : ℕ → AddSubgroup M) (j : ℕ)
    (hle : E (j + 1) ≤ E j) (x : E (j + 1)) : ((stepIncl E j hle x : E j) : M) = (x : M) :=
  rfl

/-- `stepIncl` is always injective. -/
theorem stepIncl_injective {M : Type*} [AddCommGroup M] (E : ℕ → AddSubgroup M) (j : ℕ)
    (hle : E (j + 1) ≤ E j) : Function.Injective (stepIncl E j hle) :=
  AddSubgroup.inclusion_injective hle

/-- Kernel elements of `π : E j →+ Q` satisfying `π y = 0 → (y : M) ∈ E (j + 1)` lie in the range
of `stepIncl E j hle`. -/
theorem mem_range_stepIncl_of_map_eq_zero {M Q : Type*} [AddCommGroup M] [AddCommGroup Q]
    (E : ℕ → AddSubgroup M) (j : ℕ) (hle : E (j + 1) ≤ E j) (π : E j →+ Q)
    (hker : ∀ y : E j, π y = 0 → (y : M) ∈ E (j + 1)) {y : E j} (hy : π y = 0) :
    y ∈ (stepIncl E j hle).range :=
  ⟨⟨(y : M), hker y hy⟩, Subtype.ext rfl⟩

/-- Dyadic step radius `2 ^ j * r₀` at filtration level `j`. -/
def dyadicStepRadius (r₀ : ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * r₀

/-- Definitional unfolding of `dyadicStepRadius`. -/
@[simp]
theorem dyadicStepRadius_def (r₀ : ℝ) (j : ℕ) : dyadicStepRadius r₀ j = (2 : ℝ) ^ j * r₀ :=
  rfl

/-- Initial value `dyadicStepRadius r₀ 0 = r₀`. -/
theorem dyadicStepRadius_zero (r₀ : ℝ) : dyadicStepRadius r₀ 0 = r₀ := by
  simp [dyadicStepRadius_def]

/-- Doubling recurrence `dyadicStepRadius r₀ (j + 1) = 2 * dyadicStepRadius r₀ j`. -/
theorem dyadicStepRadius_succ (r₀ : ℝ) (j : ℕ) :
    dyadicStepRadius r₀ (j + 1) = 2 * dyadicStepRadius r₀ j := by
  rw [dyadicStepRadius_def, dyadicStepRadius_def, pow_succ']
  ring

/-- Endpoint normalization `dyadicStepRadius (R_m / 2 ^ m) m = R_m`. -/
theorem dyadicStepRadius_top_div (R_m : ℝ) (m : ℕ) :
    dyadicStepRadius (R_m / (2 : ℝ) ^ m) m = R_m := by
  rw [dyadicStepRadius_def]
  exact mul_div_cancel₀ R_m (by positivity)

/-- Distorted step radius `(2 * Λ) ^ j * r₀` at filtration level `j`. -/
def distortedStepRadius (Λ r₀ : ℝ) (j : ℕ) : ℝ :=
  (2 * Λ) ^ j * r₀

/-- Definitional unfolding of `distortedStepRadius`. -/
@[simp]
theorem distortedStepRadius_def (Λ r₀ : ℝ) (j : ℕ) :
    distortedStepRadius Λ r₀ j = (2 * Λ) ^ j * r₀ :=
  rfl

/-- Initial value `distortedStepRadius Λ r₀ 0 = r₀`. -/
theorem distortedStepRadius_zero (Λ r₀ : ℝ) : distortedStepRadius Λ r₀ 0 = r₀ := by
  simp [distortedStepRadius_def]

/-- Step recurrence `distortedStepRadius Λ r₀ (j + 1) = (2 * Λ) * distortedStepRadius Λ r₀ j`. -/
theorem distortedStepRadius_succ (Λ r₀ : ℝ) (j : ℕ) :
    distortedStepRadius Λ r₀ (j + 1) = (2 * Λ) * distortedStepRadius Λ r₀ j := by
  rw [distortedStepRadius_def, distortedStepRadius_def, pow_succ']
  ring

/-- Endpoint normalization `distortedStepRadius Λ (R_m / (2 * Λ) ^ m) m = R_m` when `Λ ≠ 0`. -/
theorem distortedStepRadius_top_div {Λ : ℝ} (hΛ : Λ ≠ 0) (R_m : ℝ) (m : ℕ) :
    distortedStepRadius Λ (R_m / (2 * Λ) ^ m) m = R_m := by
  rw [distortedStepRadius_def]
  exact mul_div_cancel₀ R_m (pow_ne_zero m (mul_ne_zero two_ne_zero hΛ))

/-- **Multiplicative $m$-Step Filtration Telescoping**. -/
theorem card_filtration_le_mul_prod {G Q : ℕ → Type*}
    [∀ j, AddCommGroup (G j)] [∀ j, AddCommGroup (Q j)]
    (ι : ∀ j, G (j + 1) →+ G j) (hι : ∀ j, Function.Injective (ι j)) (π : ∀ j, G j →+ Q j)
    {m : ℕ} (hexact : ∀ j < m, ∀ y : G j, π j y = 0 → y ∈ (ι j).range)
    (S : ∀ j, Finset (G j)) (SQ : ∀ j, Finset (Q j))
    (hπ : ∀ j < m, π j '' (S j : Set (G j)) ⊆ (SQ j : Set (Q j)))
    (hdiff : ∀ j < m, ∀ y₁ ∈ S j, ∀ y₂ ∈ S j, ∀ x : G (j + 1), ι j x = y₁ - y₂ → x ∈ S (j + 1)) :
    (S 0).card ≤ (S m).card * ∏ j ∈ Finset.range m, (SQ j).card := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hprev := ih (fun j hj ↦ hexact j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hπ j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hdiff j (Nat.lt_succ_of_lt hj))
    have hstep := card_le_mul_of_leftExact (ι k) (hι k) (π k) (hexact k (Nat.lt_succ_self k))
      (S k) (S (k + 1)) (SQ k) (hπ k (Nat.lt_succ_self k)) (hdiff k (Nat.lt_succ_self k))
    calc
      (S 0).card ≤ (S k).card * ∏ j ∈ Finset.range k, (SQ j).card := hprev
      _ ≤ ((S (k + 1)).card * (SQ k).card) * ∏ j ∈ Finset.range k, (SQ j).card :=
        Nat.mul_le_mul_right _ hstep
      _ = (S (k + 1)).card * ((∏ j ∈ Finset.range k, (SQ j).card) * (SQ k).card) := by ring
      _ = (S (k + 1)).card * ∏ j ∈ Finset.range (k + 1), (SQ j).card := by
        rw [Finset.prod_range_succ]

/-- Positivity propagation across an $m$-step exact filtration. -/
theorem card_pos_filtration_of_pos {G Q : ℕ → Type*}
    [∀ j, AddCommGroup (G j)] [∀ j, AddCommGroup (Q j)]
    (ι : ∀ j, G (j + 1) →+ G j) (hι : ∀ j, Function.Injective (ι j)) (π : ∀ j, G j →+ Q j)
    {m : ℕ} (hexact : ∀ j < m, ∀ y : G j, π j y = 0 → y ∈ (ι j).range)
    (S : ∀ j, Finset (G j)) (SQ : ∀ j, Finset (Q j))
    (hπ : ∀ j < m, π j '' (S j : Set (G j)) ⊆ (SQ j : Set (Q j)))
    (hdiff : ∀ j < m, ∀ y₁ ∈ S j, ∀ y₂ ∈ S j, ∀ x : G (j + 1), ι j x = y₁ - y₂ → x ∈ S (j + 1))
    (hS0 : 0 < (S 0).card) : 0 < (S m).card := by
  have hle := card_filtration_le_mul_prod ι hι π hexact S SQ hπ hdiff
  rcases Nat.eq_zero_or_pos (S m).card with hzero | hpos
  · rw [hzero, zero_mul] at hle
    omega
  · exact hpos

/-- **Logarithmic $m$-Step Small-Section Filtration Telescoping**. -/
theorem log_card_filtration_ge_sub_sum {G Q : ℕ → Type*}
    [∀ j, AddCommGroup (G j)] [∀ j, AddCommGroup (Q j)]
    (ι : ∀ j, G (j + 1) →+ G j) (hι : ∀ j, Function.Injective (ι j)) (π : ∀ j, G j →+ Q j)
    {m : ℕ} (hexact : ∀ j < m, ∀ y : G j, π j y = 0 → y ∈ (ι j).range)
    (S : ∀ j, Finset (G j)) (SQ : ∀ j, Finset (Q j))
    (hπ : ∀ j < m, π j '' (S j : Set (G j)) ⊆ (SQ j : Set (Q j)))
    (hdiff : ∀ j < m, ∀ y₁ ∈ S j, ∀ y₂ ∈ S j, ∀ x : G (j + 1), ι j x = y₁ - y₂ → x ∈ S (j + 1))
    (hS0 : 0 < (S 0).card) (hSQ : ∀ j < m, 0 < (SQ j).card) :
    Real.log ((S 0).card : ℝ) - ∑ j ∈ Finset.range m, Real.log ((SQ j).card : ℝ) ≤
      Real.log ((S m).card : ℝ) := by
  have hprod_pos : 0 < ∏ j ∈ Finset.range m, (SQ j).card :=
    Finset.prod_pos (fun j hj ↦ hSQ j (Finset.mem_range.mp hj))
  have hlog := log_sub_le_log_of_le_mul hS0 hprod_pos
    (card_filtration_le_mul_prod ι hι π hexact S SQ hπ hdiff)
  have hSQ_ne : ∀ j ∈ Finset.range m, ((SQ j).card : ℝ) ≠ 0 := fun j hj ↦
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hSQ j (Finset.mem_range.mp hj)))
  rw [Nat.cast_prod, Real.log_prod hSQ_ne] at hlog
  exact hlog

/-- **Subgroup Filtration Dyadic Small-Section Bound**. -/
theorem card_subgroup_filtration_dyadic_le {M : Type*} [AddCommGroup M]
    (E : ℕ → AddSubgroup M) (hE : Antitone E) {Q : ℕ → Type*} [∀ j, AddCommGroup (Q j)]
    (π : ∀ j, E j →+ Q j) {m : ℕ} (hker : ∀ j < m, ∀ y : E j, π j y = 0 → (y : M) ∈ E (j + 1))
    (nM : M → ℝ) (hnM_sub : ∀ x y : M, nM (x - y) ≤ nM x + nM y) (r₀ : ℝ)
    (S : ∀ j, Finset (E j)) (SQ : ∀ j, Finset (Q j))
    (hS_norm : ∀ j < m, ∀ y ∈ S j, nM (y : M) ≤ dyadicStepRadius r₀ j)
    (hπ : ∀ j < m, π j '' (S j : Set (E j)) ⊆ (SQ j : Set (Q j)))
    (hS_step : ∀ j < m, ∀ y₁ ∈ S j, ∀ y₂ ∈ S j, ∀ x : E (j + 1),
      (x : M) = (y₁ : M) - (y₂ : M) → nM (x : M) ≤ dyadicStepRadius r₀ (j + 1) → x ∈ S (j + 1)) :
    (S 0).card ≤ (S m).card * ∏ j ∈ Finset.range m, (SQ j).card := by
  let ι : ∀ j, E (j + 1) →+ E j := fun j ↦ stepIncl E j (hE (Nat.le_succ j))
  have hι : ∀ j, Function.Injective (ι j) := fun j ↦ stepIncl_injective E j (hE (Nat.le_succ j))
  have hexact : ∀ j < m, ∀ y : E j, π j y = 0 → y ∈ (ι j).range :=
    fun j hj y hy ↦ mem_range_stepIncl_of_map_eq_zero E j (hE (Nat.le_succ j)) (π j) (hker j hj) hy
  apply card_filtration_le_mul_prod ι hι π hexact S SQ hπ
  intro j hj y₁ hy₁ y₂ hy₂ x hx
  have hx_coe : (x : M) = (y₁ : M) - (y₂ : M) := by simpa [ι] using congrArg Subtype.val hx
  apply hS_step j hj y₁ hy₁ y₂ hy₂ x hx_coe
  rw [hx_coe, dyadicStepRadius_succ]
  linarith [hnM_sub (y₁ : M) (y₂ : M), hS_norm j hj y₁ hy₁, hS_norm j hj y₂ hy₂]

/-- Logarithmic form of `card_subgroup_filtration_dyadic_le`. -/
theorem log_card_subgroup_filtration_dyadic_ge {M : Type*} [AddCommGroup M]
    (E : ℕ → AddSubgroup M) (hE : Antitone E) {Q : ℕ → Type*} [∀ j, AddCommGroup (Q j)]
    (π : ∀ j, E j →+ Q j) {m : ℕ} (hker : ∀ j < m, ∀ y : E j, π j y = 0 → (y : M) ∈ E (j + 1))
    (nM : M → ℝ) (hnM_sub : ∀ x y : M, nM (x - y) ≤ nM x + nM y) (r₀ : ℝ)
    (S : ∀ j, Finset (E j)) (SQ : ∀ j, Finset (Q j))
    (hS_norm : ∀ j < m, ∀ y ∈ S j, nM (y : M) ≤ dyadicStepRadius r₀ j)
    (hπ : ∀ j < m, π j '' (S j : Set (E j)) ⊆ (SQ j : Set (Q j)))
    (hS_step : ∀ j < m, ∀ y₁ ∈ S j, ∀ y₂ ∈ S j, ∀ x : E (j + 1),
      (x : M) = (y₁ : M) - (y₂ : M) → nM (x : M) ≤ dyadicStepRadius r₀ (j + 1) → x ∈ S (j + 1))
    (hS0 : 0 < (S 0).card) (hSQ : ∀ j < m, 0 < (SQ j).card) :
    Real.log ((S 0).card : ℝ) - ∑ j ∈ Finset.range m, Real.log ((SQ j).card : ℝ) ≤
      Real.log ((S m).card : ℝ) := by
  have hprod_pos : 0 < ∏ j ∈ Finset.range m, (SQ j).card :=
    Finset.prod_pos (fun j hj ↦ hSQ j (Finset.mem_range.mp hj))
  have hlog := log_sub_le_log_of_le_mul hS0 hprod_pos
    (card_subgroup_filtration_dyadic_le E hE π hker nM hnM_sub r₀ S SQ hS_norm hπ hS_step)
  have hSQ_ne : ∀ j ∈ Finset.range m, ((SQ j).card : ℝ) ≠ 0 := fun j hj ↦
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hSQ j (Finset.mem_range.mp hj)))
  rw [Nat.cast_prod, Real.log_prod hSQ_ne] at hlog
  exact hlog

/-- **Additive Covolume / Euler-Characteristic Filtration Telescoping**. -/
theorem euler_char_filtration_telescope_ge (χ q : ℕ → ℝ) (m : ℕ)
    (hstep : ∀ j < m, χ j - q j ≤ χ (j + 1)) : χ 0 - ∑ j ∈ Finset.range m, q j ≤ χ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [ih (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)), hstep k (Nat.lt_succ_self k)]

/-- Exact additive filtration telescoping when `χ (j + 1) = χ j - q j` for all `j < m`. -/
theorem euler_char_filtration_telescope_eq (χ q : ℕ → ℝ) (m : ℕ)
    (hstep : ∀ j < m, χ (j + 1) = χ j - q j) : χ m = χ 0 - ∑ j ∈ Finset.range m, q j := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [hstep k (Nat.lt_succ_self k), ih (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)),
      Finset.sum_range_succ]
    ring

/-- Error-perturbed additive filtration telescoping when `χ j - q j - δ j ≤ χ (j + 1)`. -/
theorem euler_char_filtration_telescope_sub_err_ge (χ q δ : ℕ → ℝ) (m : ℕ)
    (hstep : ∀ j < m, χ j - q j - δ j ≤ χ (j + 1)) :
    χ 0 - ∑ j ∈ Finset.range m, q j - ∑ j ∈ Finset.range m, δ j ≤ χ m := by
  have hcomb : χ 0 - ∑ j ∈ Finset.range m, (q j + δ j) ≤ χ m :=
    euler_char_filtration_telescope_ge χ (fun j ↦ q j + δ j) m (fun j hj ↦ by linarith [hstep j hj])
  rw [Finset.sum_add_distrib] at hcomb
  linarith

/-! ### 4. Asymptotic Degree-(d + 1) Siu Subtraction Lemmas -/

/-- Normalized degree-`(d + 1)` arithmetic volume scaling factor `((d + 1)! : ℝ) / m ^ (d + 1)`. -/
noncomputable def volScale (d m : ℕ) : ℝ :=
  ((d + 1).factorial : ℝ) / (m : ℝ) ^ (d + 1)

/-- Definitional unfolding of `volScale`. -/
@[simp]
theorem volScale_def (d m : ℕ) : volScale d m = ((d + 1).factorial : ℝ) / (m : ℝ) ^ (d + 1) :=
  rfl

/-- Strict positivity of `volScale d m` for `0 < m`. -/
theorem volScale_pos (d : ℕ) {m : ℕ} (hm : 0 < m) : 0 < volScale d m := by
  rw [volScale_def]
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfac : (0 : ℝ) < ((d + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (d + 1))
  positivity

/-- Nonnegativity of `volScale d m` for all `m : ℕ`. -/
theorem volScale_nonneg (d m : ℕ) : 0 ≤ volScale d m := by
  rw [volScale_def]
  positivity

/-- **Factorial-Ratio Bridge Identity**: for `0 < m`,
`((d + 1)! / m ^ (d + 1)) * (m * X) = (d + 1) * ((d! / m ^ d) * X)`. -/
theorem volScale_mul_pow_d (d : ℕ) {m : ℕ} (hm : 0 < m) (X : ℝ) :
    volScale d m * ((m : ℝ) * X) = (d + 1 : ℝ) * (((d.factorial : ℝ) / (m : ℝ) ^ d) * X) := by
  rw [volScale_def, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  have hpow_ne : (m : ℝ) ^ d ≠ 0 := pow_ne_zero d hm_ne
  field_simp

/-- Pointwise rescaled lower bound at positive tensor power `m > 0`. -/
theorem siu_rescaled_step_lower_bound (d : ℕ) {m : ℕ} (hm : 0 < m)
    {a Q_top err h_diff : ℕ → ℝ} {q : ℕ → ℕ → ℝ}
    (hq_le : ∀ j ∈ Finset.range m, q m j ≤ Q_top m)
    (hstep : a m - ∑ j ∈ Finset.range m, q m j - err m ≤ h_diff m) :
    volScale d m * a m - (d + 1 : ℝ) * (((d.factorial : ℝ) / (m : ℝ) ^ d) * Q_top m) -
        ((d + 1).factorial : ℝ) * (err m / (m : ℝ) ^ (d + 1)) ≤
      volScale d m * h_diff m := by
  have hsum_le : ∑ j ∈ Finset.range m, q m j ≤ (m : ℝ) * Q_top m := by
    calc
      ∑ j ∈ Finset.range m, q m j ≤ ∑ _j ∈ Finset.range m, Q_top m := Finset.sum_le_sum hq_le
      _ = (m : ℝ) * Q_top m := by simp
  have hmul : volScale d m * (a m - (m : ℝ) * Q_top m - err m) ≤ volScale d m * h_diff m :=
    mul_le_mul_of_nonneg_left (by linarith) (volScale_nonneg d m)
  have herr_eq : volScale d m * err m = ((d + 1).factorial : ℝ) * (err m / (m : ℝ) ^ (d + 1)) := by
    rw [volScale_def]
    ring
  linarith [volScale_mul_pow_d d hm (Q_top m)]

/-- **Factorial-Ratio Siu Asymptotic Lemma (Eventual Lower Bound Form)**. -/
theorem eventually_volScale_ge_of_eventually_ge (d : ℕ)
    {a Q_top err h_diff : ℕ → ℝ} {q : ℕ → ℕ → ℝ} {I_L I_LM : ℝ}
    (ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, I_L - δ ≤ volScale d m * a m)
    (hQ : Tendsto (fun m : ℕ ↦ ((d.factorial : ℝ) / (m : ℝ) ^ d) * Q_top m) atTop (𝓝 I_LM))
    (herr : Tendsto (fun m : ℕ ↦ err m / (m : ℝ) ^ (d + 1)) atTop (𝓝 0))
    (hq_le : ∀ᶠ m in atTop, ∀ j ∈ Finset.range m, q m j ≤ Q_top m)
    (hstep : ∀ᶠ m in atTop, a m - ∑ j ∈ Finset.range m, q m j - err m ≤ h_diff m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, I_L - (d + 1 : ℝ) * I_LM - ε ≤ volScale d m * h_diff m := by
  have hε3 : 0 < ε / 3 := by positivity
  have hQ_mul := hQ.const_mul (d + 1 : ℝ)
  have herr_mul : Tendsto (fun m : ℕ ↦ ((d + 1).factorial : ℝ) * (err m / (m : ℝ) ^ (d + 1)))
      atTop (𝓝 0) := by simpa using herr.const_mul ((d + 1).factorial : ℝ)
  have hlt_Q : (d + 1 : ℝ) * I_LM < (d + 1 : ℝ) * I_LM + ε / 3 := by linarith
  filter_upwards [eventually_gt_atTop 0, ha (ε / 3) hε3, hQ_mul.eventually (Iio_mem_nhds hlt_Q),
    herr_mul.eventually (Iio_mem_nhds hε3), hq_le, hstep] with m hm ha_m hQ_m herr_m hq_m hs_m
  have hQ_m' :
      (d + 1 : ℝ) * (((d.factorial : ℝ) / (m : ℝ) ^ d) * Q_top m) <
        (d + 1 : ℝ) * I_LM + ε / 3 := hQ_m
  have herr_m' : ((d + 1).factorial : ℝ) * (err m / (m : ℝ) ^ (d + 1)) < ε / 3 := herr_m
  linarith [siu_rescaled_step_lower_bound d hm hq_m hs_m]

/-- **Factorial-Ratio Siu Asymptotic Lemma (`Tendsto` Form)**. -/
theorem eventually_volScale_ge_of_tendsto (d : ℕ)
    {a Q_top err h_diff : ℕ → ℝ} {q : ℕ → ℕ → ℝ} {I_L I_LM : ℝ}
    (ha : Tendsto (fun m : ℕ ↦ volScale d m * a m) atTop (𝓝 I_L))
    (hQ : Tendsto (fun m : ℕ ↦ ((d.factorial : ℝ) / (m : ℝ) ^ d) * Q_top m) atTop (𝓝 I_LM))
    (herr : Tendsto (fun m : ℕ ↦ err m / (m : ℝ) ^ (d + 1)) atTop (𝓝 0))
    (hq_le : ∀ᶠ m in atTop, ∀ j ∈ Finset.range m, q m j ≤ Q_top m)
    (hstep : ∀ᶠ m in atTop, a m - ∑ j ∈ Finset.range m, q m j - err m ≤ h_diff m)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, I_L - (d + 1 : ℝ) * I_LM - ε ≤ volScale d m * h_diff m := by
  apply eventually_volScale_ge_of_eventually_ge d _ hQ herr hq_le hstep hε
  intro δ hδ
  filter_upwards [ha.eventually (Ioi_mem_nhds (sub_lt_self I_L hδ))] with m hm
  exact le_of_lt hm

/-- **`EReal` `liminf` Siu Subtraction Lower Bound** (no upper-boundedness assumption). -/
theorem ereal_siu_liminf_ge (d : ℕ)
    {a Q_top err h_diff : ℕ → ℝ} {q : ℕ → ℕ → ℝ} {I_L I_LM : ℝ}
    (ha : (I_L : EReal) ≤ Filter.liminf (fun m : ℕ ↦ ((volScale d m * a m : ℝ) : EReal)) atTop)
    (hQ : Tendsto (fun m : ℕ ↦ ((d.factorial : ℝ) / (m : ℝ) ^ d) * Q_top m) atTop (𝓝 I_LM))
    (herr : Tendsto (fun m : ℕ ↦ err m / (m : ℝ) ^ (d + 1)) atTop (𝓝 0))
    (hq_le : ∀ᶠ m in atTop, ∀ j ∈ Finset.range m, q m j ≤ Q_top m)
    (hstep : ∀ᶠ m in atTop, a m - ∑ j ∈ Finset.range m, q m j - err m ≤ h_diff m) :
    ((I_L - (d + 1 : ℝ) * I_LM : ℝ) : EReal) ≤
      Filter.liminf (fun m : ℕ ↦ ((volScale d m * h_diff m : ℝ) : EReal)) atTop := by
  have ha_ev : ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, I_L - δ ≤ volScale d m * a m := by
    intro δ hδ
    have hlt_e : ((I_L - δ : ℝ) : EReal) <
        Filter.liminf (fun m : ℕ ↦ ((volScale d m * a m : ℝ) : EReal)) atTop :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (sub_lt_self I_L hδ)) ha
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt_e] with m hm
    exact le_of_lt (EReal.coe_lt_coe_iff.mp hm)
  have hev_eps : ∀ ε : ℝ, 0 < ε → (((I_L - (d + 1 : ℝ) * I_LM - ε : ℝ)) : EReal) ≤
      Filter.liminf (fun m : ℕ ↦ ((volScale d m * h_diff m : ℝ) : EReal)) atTop := by
    intro ε hε
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_volScale_ge_of_eventually_ge d ha_ev hQ herr hq_le hstep hε]
      with m hm
    exact EReal.coe_le_coe_iff.mpr hm
  generalize hL : Filter.liminf (fun m : ℕ ↦ ((volScale d m * h_diff m : ℝ) : EReal)) atTop = L
  rw [hL] at hev_eps
  cases L using EReal.rec with
  | bot => exact False.elim (not_le_of_gt (EReal.bot_lt_coe _) (hev_eps 1 one_pos))
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra hnot
    have hlt : r < I_L - (d + 1 : ℝ) * I_LM := lt_of_not_ge hnot
    have hε : 0 < (I_L - (d + 1 : ℝ) * I_LM - r) / 2 := by linarith
    have hle := EReal.coe_le_coe_iff.mp (hev_eps ((I_L - (d + 1 : ℝ) * I_LM - r) / 2) hε)
    linarith

/-- **`EReal` `limsup` Siu Subtraction Lower Bound**. -/
theorem ereal_siu_limsup_ge (d : ℕ)
    {a Q_top err h_diff : ℕ → ℝ} {q : ℕ → ℕ → ℝ} {I_L I_LM : ℝ}
    (ha : (I_L : EReal) ≤ Filter.liminf (fun m : ℕ ↦ ((volScale d m * a m : ℝ) : EReal)) atTop)
    (hQ : Tendsto (fun m : ℕ ↦ ((d.factorial : ℝ) / (m : ℝ) ^ d) * Q_top m) atTop (𝓝 I_LM))
    (herr : Tendsto (fun m : ℕ ↦ err m / (m : ℝ) ^ (d + 1)) atTop (𝓝 0))
    (hq_le : ∀ᶠ m in atTop, ∀ j ∈ Finset.range m, q m j ≤ Q_top m)
    (hstep : ∀ᶠ m in atTop, a m - ∑ j ∈ Finset.range m, q m j - err m ≤ h_diff m) :
    ((I_L - (d + 1 : ℝ) * I_LM : ℝ) : EReal) ≤
      Filter.limsup (fun m : ℕ ↦ ((volScale d m * h_diff m : ℝ) : EReal)) atTop :=
  (ereal_siu_liminf_ge d ha hQ herr hq_le hstep).trans Filter.liminf_le_limsup

/-- **`ℝ`-Valued `liminf` Siu Subtraction Lower Bound** under `IsBoundedUnder` guards. -/
theorem real_siu_liminf_ge (d : ℕ)
    {a Q_top err h_diff : ℕ → ℝ} {q : ℕ → ℕ → ℝ} {I_L I_LM : ℝ}
    (ha_bdd : atTop.IsBoundedUnder (· ≥ ·) (fun m : ℕ ↦ volScale d m * a m))
    (hh_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun m : ℕ ↦ volScale d m * h_diff m))
    (ha : I_L ≤ Filter.liminf (fun m : ℕ ↦ volScale d m * a m) atTop)
    (hQ : Tendsto (fun m : ℕ ↦ ((d.factorial : ℝ) / (m : ℝ) ^ d) * Q_top m) atTop (𝓝 I_LM))
    (herr : Tendsto (fun m : ℕ ↦ err m / (m : ℝ) ^ (d + 1)) atTop (𝓝 0))
    (hq_le : ∀ᶠ m in atTop, ∀ j ∈ Finset.range m, q m j ≤ Q_top m)
    (hstep : ∀ᶠ m in atTop, a m - ∑ j ∈ Finset.range m, q m j - err m ≤ h_diff m) :
    I_L - (d + 1 : ℝ) * I_LM ≤ Filter.liminf (fun m : ℕ ↦ volScale d m * h_diff m) atTop := by
  have ha_ev : ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, I_L - δ ≤ volScale d m * a m := by
    intro δ hδ
    have hlt := lt_of_lt_of_le (sub_lt_self I_L hδ) ha
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt ha_bdd] with m hm
    exact le_of_lt hm
  by_contra hnot
  set L : ℝ := Filter.liminf (fun m : ℕ ↦ volScale d m * h_diff m) atTop
  have hlt : L < I_L - (d + 1 : ℝ) * I_LM := lt_of_not_ge hnot
  have hε : 0 < (I_L - (d + 1 : ℝ) * I_LM - L) / 2 := by linarith
  have hev := eventually_volScale_ge_of_eventually_ge d ha_ev hQ herr hq_le hstep hε
  have hle : I_L - (d + 1 : ℝ) * I_LM - (I_L - (d + 1 : ℝ) * I_LM - L) / 2 ≤ L :=
    Filter.le_liminf_of_le hh_bdd.isCobounded_flip hev
  linarith

/-- **`ℝ`-Valued `limsup` Siu Subtraction Lower Bound** under `IsBoundedUnder` guards. -/
theorem real_siu_limsup_ge (d : ℕ)
    {a Q_top err h_diff : ℕ → ℝ} {q : ℕ → ℕ → ℝ} {I_L I_LM : ℝ}
    (ha_bdd : atTop.IsBoundedUnder (· ≥ ·) (fun m : ℕ ↦ volScale d m * a m))
    (hh_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun m : ℕ ↦ volScale d m * h_diff m))
    (ha : I_L ≤ Filter.liminf (fun m : ℕ ↦ volScale d m * a m) atTop)
    (hQ : Tendsto (fun m : ℕ ↦ ((d.factorial : ℝ) / (m : ℝ) ^ d) * Q_top m) atTop (𝓝 I_LM))
    (herr : Tendsto (fun m : ℕ ↦ err m / (m : ℝ) ^ (d + 1)) atTop (𝓝 0))
    (hq_le : ∀ᶠ m in atTop, ∀ j ∈ Finset.range m, q m j ≤ Q_top m)
    (hstep : ∀ᶠ m in atTop, a m - ∑ j ∈ Finset.range m, q m j - err m ≤ h_diff m) :
    I_L - (d + 1 : ℝ) * I_LM ≤ Filter.limsup (fun m : ℕ ↦ volScale d m * h_diff m) atTop := by
  have ha_ev : ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, I_L - δ ≤ volScale d m * a m := by
    intro δ hδ
    have hlt := lt_of_lt_of_le (sub_lt_self I_L hδ) ha
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt ha_bdd] with m hm
    exact le_of_lt hm
  have hh_ge : atTop.IsBoundedUnder (· ≥ ·) (fun m : ℕ ↦ volScale d m * h_diff m) :=
    ⟨I_L - (d + 1 : ℝ) * I_LM - 1,
      eventually_volScale_ge_of_eventually_ge d ha_ev hQ herr hq_le hstep one_pos⟩
  exact (real_siu_liminf_ge d ha_bdd hh_bdd ha hQ herr hq_le hstep).trans
    (Filter.liminf_le_limsup hh_bdd hh_ge)

/-! ### 5. Nef-Perturbation Continuity Reduction -/

/-- Siu intersection difference `deg (L ^ (d + 1)) - (d + 1) * deg (L ^ d * M)`. -/
def siuIntersectionDiff {R : Type*} [CommRing R] [Algebra ℝ R]
    (deg : R →ₗ[ℝ] ℝ) (d : ℕ) (L M : R) : ℝ :=
  deg (L ^ (d + 1)) - (d + 1 : ℝ) * deg (L ^ d * M)

/-- Definitional unfolding of `siuIntersectionDiff`. -/
@[simp]
theorem siuIntersectionDiff_def {R : Type*} [CommRing R] [Algebra ℝ R]
    (deg : R →ₗ[ℝ] ℝ) (d : ℕ) (L M : R) :
    siuIntersectionDiff deg d L M = deg (L ^ (d + 1)) - (d + 1 : ℝ) * deg (L ^ d * M) :=
  rfl

/-- **Diagonal Perturbation Cancellation**: `(L + ε • A) - (M + ε • A) = L - M`. -/
theorem perturbation_sub_cancel {G : Type*} [AddCommGroup G] [Module ℝ G]
    (L M A : G) (ε : ℝ) : (L + ε • A) - (M + ε • A) = L - M := by
  abel

/-- Two-parameter perturbation identity `(L + t • A) - (M + s • A) = (L - M) + (t - s) • A`. -/
theorem perturbation_twoParam_sub {G : Type*} [AddCommGroup G] [Module ℝ G]
    (L M A : G) (t s : ℝ) : (L + t • A) - (M + s • A) = (L - M) + (t - s) • A := by
  rw [sub_smul]
  abel

/-- Polynomial continuity of `t ↦ deg ((L + t • A) ^ k)` on any commutative `ℝ`-algebra. -/
theorem continuous_deg_add_smul_pow {R : Type*} [CommRing R] [Algebra ℝ R]
    (deg : R →ₗ[ℝ] ℝ) (L A : R) (k : ℕ) :
    Continuous (fun t : ℝ ↦ deg ((L + t • A) ^ k)) := by
  have hexp : (fun t : ℝ ↦ deg ((L + t • A) ^ k)) = fun t : ℝ ↦
      ∑ i ∈ Finset.range (k + 1),
        t ^ (k - i) * deg (L ^ i * A ^ (k - i) * (k.choose i : R)) := by
    ext t
    rw [add_pow, map_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [smul_pow, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
  rw [hexp]
  exact continuous_finset_sum_real _ _ (fun i _ ↦ (continuous_pow (k - i)).mul continuous_const)

/-- Polynomial continuity of `(t, s) ↦ deg ((L + t • A) ^ d * (M + s • A))` on `ℝ × ℝ`. -/
theorem continuous_deg_add_smul_pow_mul {R : Type*} [CommRing R] [Algebra ℝ R]
    (deg : R →ₗ[ℝ] ℝ) (L M A : R) (d : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ deg ((L + p.1 • A) ^ d * (M + p.2 • A))) := by
  have hexp : (fun p : ℝ × ℝ ↦ deg ((L + p.1 • A) ^ d * (M + p.2 • A))) = fun p : ℝ × ℝ ↦
      (∑ i ∈ Finset.range (d + 1),
        p.1 ^ (d - i) * deg (L ^ i * A ^ (d - i) * (d.choose i : R) * M)) +
      p.2 * (∑ i ∈ Finset.range (d + 1),
        p.1 ^ (d - i) * deg (L ^ i * A ^ (d - i) * (d.choose i : R) * A)) := by
    ext p
    rw [mul_add, Algebra.mul_smul_comm, map_add, map_smul, smul_eq_mul, add_pow, Finset.sum_mul,
      Finset.sum_mul, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [smul_pow, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
        map_smul, smul_eq_mul]
    · congr 1
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      rw [smul_pow, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
        map_smul, smul_eq_mul]
  rw [hexp]
  refine Continuous.add ?_ (continuous_snd.mul ?_)
  · exact continuous_finset_sum_real _ _
      (fun i _ ↦ (continuous_fst.pow (d - i)).mul continuous_const)
  · exact continuous_finset_sum_real _ _
      (fun i _ ↦ (continuous_fst.pow (d - i)).mul continuous_const)

/-- Continuity of `(t, s) ↦ siuIntersectionDiff deg d (L + t • A) (M + s • A)`. -/
theorem continuous_siuIntersectionDiff_twoParam {R : Type*} [CommRing R] [Algebra ℝ R]
    (deg : R →ₗ[ℝ] ℝ) (d : ℕ) (L M A : R) :
    Continuous (fun p : ℝ × ℝ ↦ siuIntersectionDiff deg d (L + p.1 • A) (M + p.2 • A)) :=
  ((continuous_deg_add_smul_pow deg L A (d + 1)).comp continuous_fst).sub
    (continuous_const.mul (continuous_deg_add_smul_pow_mul deg L M A d))

/-- Continuity of `ε ↦ siuIntersectionDiff deg d (L + ε • A) (M + ε • A)`. -/
theorem continuous_siuIntersectionDiff_perturbation {R : Type*} [CommRing R] [Algebra ℝ R]
    (deg : R →ₗ[ℝ] ℝ) (d : ℕ) (L M A : R) :
    Continuous (fun ε : ℝ ↦ siuIntersectionDiff deg d (L + ε • A) (M + ε • A)) :=
  (continuous_siuIntersectionDiff_twoParam deg d L M A).comp (continuous_id.prodMk continuous_id)

/-- Right-hand limit `siuIntersectionDiff deg d (L + ε • A) (M + ε • A) → siuIntersectionDiff` as
`ε → 0⁺`. -/
theorem tendsto_siuIntersectionDiff_nhdsWithin_zero {R : Type*} [CommRing R] [Algebra ℝ R]
    (deg : R →ₗ[ℝ] ℝ) (d : ℕ) (L M A : R) :
    Tendsto (fun ε : ℝ ↦ siuIntersectionDiff deg d (L + ε • A) (M + ε • A))
      (𝓝[>] (0 : ℝ)) (𝓝 (siuIntersectionDiff deg d L M)) := by
  have hcont := (continuous_siuIntersectionDiff_perturbation deg d L M A).continuousAt (x := 0)
  have h0 : siuIntersectionDiff deg d (L + (0 : ℝ) • A) (M + (0 : ℝ) • A) =
      siuIntersectionDiff deg d L M := by simp
  rw [ContinuousAt, h0] at hcont
  exact hcont.mono_left nhdsWithin_le_nhds

/-- **Diagonal Nef-Perturbation Siu Reduction (`ℝ`-Valued, Zero Continuity on `V`)**. -/
theorem nef_perturbation_siu_of_ample_diag {R : Type*} [CommRing R] [Algebra ℝ R]
    (deg : R →ₗ[ℝ] ℝ) (V : R → ℝ) (d : ℕ) (L M A : R)
    (hample : ∀ ε : ℝ, 0 < ε →
      siuIntersectionDiff deg d (L + ε • A) (M + ε • A) ≤ V ((L + ε • A) - (M + ε • A))) :
    siuIntersectionDiff deg d L M ≤ V (L - M) := by
  have _hne : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  apply le_of_tendsto (tendsto_siuIntersectionDiff_nhdsWithin_zero deg d L M A)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simpa [perturbation_sub_cancel] using hample ε hε

/-- **Diagonal Nef-Perturbation Siu Reduction (`EReal`-Valued, Zero Continuity on `V`)**. -/
theorem ereal_nef_perturbation_siu_of_ample_diag {R : Type*} [CommRing R] [Algebra ℝ R]
    (deg : R →ₗ[ℝ] ℝ) (V : R → EReal) (d : ℕ) (L M A : R)
    (hample : ∀ ε : ℝ, 0 < ε →
      (siuIntersectionDiff deg d (L + ε • A) (M + ε • A) : EReal) ≤
        V ((L + ε • A) - (M + ε • A))) :
    (siuIntersectionDiff deg d L M : EReal) ≤ V (L - M) := by
  have hconst : ∀ ε : ℝ, 0 < ε →
      (siuIntersectionDiff deg d (L + ε • A) (M + ε • A) : EReal) ≤ V (L - M) := by
    intro ε hε
    simpa [perturbation_sub_cancel] using hample ε hε
  generalize hv : V (L - M) = v
  rw [hv] at hconst
  cases v using EReal.rec with
  | bot => exact False.elim (not_le_of_gt (EReal.bot_lt_coe _) (hconst 1 one_pos))
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    have _hne : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    apply le_of_tendsto (tendsto_siuIntersectionDiff_nhdsWithin_zero deg d L M A)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact EReal.coe_le_coe_iff.mp (hconst ε hε)

/-- **Two-Parameter Nef-Perturbation Continuity Reduction**. -/
theorem nef_perturbation_of_twoParam_tendsto {G : Type*} [AddCommGroup G] [Module ℝ G]
    (V F : G → ℝ) (G_int : G × G → ℝ) (L M A : G) {l : Filter (ℝ × ℝ)} [NeBot l]
    (hineq : ∀ᶠ p : ℝ × ℝ in l,
      F (L + p.1 • A) - G_int (L + p.1 • A, M + p.2 • A) ≤ V ((L + p.1 • A) - (M + p.2 • A)))
    (hV : Tendsto (fun p : ℝ × ℝ ↦ V ((L - M) + (p.1 - p.2) • A)) l (𝓝 (V (L - M))))
    (hF : Tendsto (fun p : ℝ × ℝ ↦ F (L + p.1 • A)) l (𝓝 (F L)))
    (hG : Tendsto (fun p : ℝ × ℝ ↦ G_int (L + p.1 • A, M + p.2 • A)) l (𝓝 (G_int (L, M)))) :
    F L - G_int (L, M) ≤ V (L - M) := by
  apply le_of_tendsto_of_tendsto (hF.sub hG) hV
  filter_upwards [hineq] with p hp
  rwa [perturbation_twoParam_sub] at hp

/-! ### 6. Concrete Integer Polynomial Filtration Witnesses & Sharpness -/

/-- Evaluation homomorphism `c ↦ ∑ k : Fin (n + 1), c k * x ^ k` on `ℤ[X]_{≤ n} ≃ ℤ^{n + 1}`. -/
def polyEvalHom (n : ℕ) (x : ℤ) : (Fin (n + 1) → ℤ) →+ ℤ where
  toFun c := ∑ k : Fin (n + 1), c k * x ^ (k : ℕ)
  map_zero' := by simp
  map_add' c₁ c₂ := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Evaluation formula for `polyEvalHom`. -/
@[simp]
theorem polyEvalHom_apply (n : ℕ) (x : ℤ) (c : Fin (n + 1) → ℤ) :
    polyEvalHom n x c = ∑ k : Fin (n + 1), c k * x ^ (k : ℕ) :=
  rfl

/-- Subgroup of degree-`≤ n` integer polynomials vanishing at `0, 1, ..., j - 1`. -/
def polyVanishSubgroup (n j : ℕ) : AddSubgroup (Fin (n + 1) → ℤ) where
  carrier := {c | ∀ i < j, polyEvalHom n (i : ℤ) c = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb i hi := by rw [map_add, ha i hi, hb i hi, add_zero]
  neg_mem' {a} ha i hi := by rw [map_neg, ha i hi, neg_zero]

/-- Definitional carrier characterization of `polyVanishSubgroup`. -/
theorem polyVanishSubgroup_def (n j : ℕ) :
    (polyVanishSubgroup n j : Set (Fin (n + 1) → ℤ)) =
      {c | ∀ i < j, polyEvalHom n (i : ℤ) c = 0} :=
  rfl

/-- Membership characterization for `polyVanishSubgroup`. -/
@[simp]
theorem mem_polyVanishSubgroup (n j : ℕ) (c : Fin (n + 1) → ℤ) :
    c ∈ polyVanishSubgroup n j ↔ ∀ i < j, polyEvalHom n (i : ℤ) c = 0 :=
  Iff.rfl

/-- Evaluation homomorphism at `(j : ℤ)` restricted to `polyVanishSubgroup n j`. -/
def polyStepEvalHom (n j : ℕ) : polyVanishSubgroup n j →+ ℤ :=
  (polyEvalHom n (j : ℤ)).comp (polyVanishSubgroup n j).subtype

/-- Evaluation formula for `polyStepEvalHom`. -/
@[simp]
theorem polyStepEvalHom_apply (n j : ℕ) (y : polyVanishSubgroup n j) :
    polyStepEvalHom n j y = polyEvalHom n (j : ℤ) (y : Fin (n + 1) → ℤ) :=
  rfl

/-- Finite box `[-B, B]^{n + 1} ∩ ℤ^{n + 1}` of degree-`≤ n` integer polynomials of height `≤ B`. -/
def polyBox (n B : ℕ) : Finset (Fin (n + 1) → ℤ) :=
  Fintype.piFinset (fun _ : Fin (n + 1) ↦ Finset.Icc (-(B : ℤ)) (B : ℤ))

/-- Definitional unfolding of `polyBox`. -/
theorem polyBox_def (n B : ℕ) :
    polyBox n B = Fintype.piFinset (fun _ : Fin (n + 1) ↦ Finset.Icc (-(B : ℤ)) (B : ℤ)) :=
  rfl

/-- Membership characterization for `polyBox`. -/
@[simp]
theorem mem_polyBox (n B : ℕ) (c : Fin (n + 1) → ℤ) :
    c ∈ polyBox n B ↔ ∀ k : Fin (n + 1), -(B : ℤ) ≤ c k ∧ c k ≤ (B : ℤ) := by
  simp [polyBox_def, Fintype.mem_piFinset, Finset.mem_Icc]

/-- The vanishing filtration `j ↦ polyVanishSubgroup n j` is antitone. -/
theorem antitone_polyVanishSubgroup (n : ℕ) : Antitone (polyVanishSubgroup n) := by
  intro j₁ j₂ hj c hc
  rw [mem_polyVanishSubgroup] at hc ⊢
  exact fun i hi ↦ hc i (lt_of_lt_of_le hi hj)

/-- Step exactness `ker (polyStepEvalHom n j) = polyVanishSubgroup n (j + 1)` inside step `j`. -/
theorem polyStepEvalHom_exact (n j : ℕ) (y : polyVanishSubgroup n j) :
    polyStepEvalHom n j y = 0 ↔ (y : Fin (n + 1) → ℤ) ∈ polyVanishSubgroup n (j + 1) := by
  constructor
  · intro hy0
    rw [mem_polyVanishSubgroup]
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact y.2 i hlt
    · exact hy0
  · intro hy_succ
    exact hy_succ j (Nat.lt_succ_self j)

/-- For linear integer polynomials (`n = 1`), vanishing at `0` and `1` forces `c = 0`. -/
theorem polyVanishSubgroup_one_two_eq_bot : polyVanishSubgroup 1 2 = ⊥ := by
  ext c
  rw [mem_polyVanishSubgroup, AddSubgroup.mem_bot]
  constructor
  · intro hc
    have h0 : polyEvalHom 1 0 c = 0 := hc 0 (by omega)
    have h1 : polyEvalHom 1 1 c = 0 := hc 1 (by omega)
    rw [polyEvalHom_apply, Fin.sum_univ_two] at h0 h1
    simp at h0 h1
    ext k
    fin_cases k
    · simpa using h0
    · change c 1 = 0
      omega
  · rintro rfl _i _hi
    simp

/-- Exact cardinality `(polyBox n B).card = (2 * B + 1) ^ (n + 1)`. -/
theorem card_polyBox (n B : ℕ) : (polyBox n B).card = (2 * B + 1) ^ (n + 1) := by
  rw [polyBox_def, Fintype.card_piFinset_const, Int.card_Icc]
  have h : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [h]

/-- **Concrete Box-Count Pigeonhole Witness at Step `0`** on `polyBox n B`. -/
theorem polyBox_step_zero_pigeonhole (n B : ℕ) :
    ∃ S_K : Finset (polyVanishSubgroup n 1),
      0 < (polyBox n B).card ∧
      0 < (Finset.Icc (-(B : ℤ)) (B : ℤ)).card ∧
      0 < S_K.card ∧
      (polyBox n B).card = (2 * B + 1) ^ (n + 1) ∧
      (polyBox n B).card ≤ S_K.card * (Finset.Icc (-(B : ℤ)) (B : ℤ)).card := by
  classical
  let K := polyVanishSubgroup n 1
  let ι : K →+ (Fin (n + 1) → ℤ) := K.subtype
  let π : (Fin (n + 1) → ℤ) →+ ℤ := polyEvalHom n 0
  let S_E := polyBox n B
  let S_Q := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let S_K : Finset K := (polyBox n (2 * B)).subtype (fun c ↦ c ∈ polyVanishSubgroup n 1)
  refine ⟨S_K, ?_⟩
  have hexact : ∀ y : Fin (n + 1) → ℤ, π y = 0 → y ∈ ι.range := by
    intro y hy
    refine ⟨⟨y, ?_⟩, rfl⟩
    rw [mem_polyVanishSubgroup]
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact hy
  have hπ : π '' (S_E : Set (Fin (n + 1) → ℤ)) ⊆ (S_Q : Set ℤ) := by
    rintro _ ⟨c, hc, rfl⟩
    have hc_m : c ∈ polyBox n B := hc
    rw [mem_polyBox] at hc_m
    have hval : π c = c 0 := by
      change ∑ k : Fin (n + 1), c k * (0 : ℤ) ^ (k : ℕ) = c 0
      rw [Fin.sum_univ_succ]
      simp
    rw [Finset.mem_coe, Finset.mem_Icc, hval]
    exact hc_m 0
  have hdiff : ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E, ∀ x : K, ι x = y₁ - y₂ → x ∈ S_K := by
    intro y₁ hy₁ y₂ hy₂ x hx
    change x ∈ Finset.subtype _ (polyBox n (2 * B))
    rw [Finset.mem_subtype, mem_polyBox]
    rw [mem_polyBox] at hy₁ hy₂
    intro k
    have hxk : (x : Fin (n + 1) → ℤ) k = y₁ k - y₂ k := congrFun hx k
    have h1 := hy₁ k
    have h2 := hy₂ k
    rw [hxk]
    push_cast
    omega
  have hSE_card : S_E.card = (2 * B + 1) ^ (n + 1) := card_polyBox n B
  have hSE_pos : 0 < S_E.card := by
    rw [hSE_card]
    positivity
  have hSQ_pos : 0 < S_Q.card := by
    rw [Int.card_Icc]
    omega
  have hSK_pos := card_pos_of_leftExact ι Subtype.val_injective π hexact S_E S_K S_Q hπ hdiff
    hSE_pos
  have hle := card_le_mul_of_leftExact ι Subtype.val_injective π hexact S_E S_K S_Q hπ hdiff
  exact ⟨hSE_pos, hSQ_pos, hSK_pos, hSE_card, hle⟩

/-- **Concrete Two-Step Filtration Telescoping Witness** on linear polynomials (`n = 1`,
`m = 2`). -/
theorem polyBox_two_step_filtration_witness (B : ℕ) :
    ∃ (S : ∀ j, Finset (polyVanishSubgroup 1 j)) (SQ : ℕ → Finset ℤ),
      0 < (S 0).card ∧ 0 < (SQ 0).card ∧ 0 < (SQ 1).card ∧ 0 < (S 2).card ∧
      (S 0).card ≤ (S 2).card * ∏ j ∈ Finset.range 2, (SQ j).card ∧
      Real.log ((S 0).card : ℝ) - ∑ j ∈ Finset.range 2, Real.log ((SQ j).card : ℝ) ≤
        Real.log ((S 2).card : ℝ) := by
  classical
  let S : ∀ j, Finset (polyVanishSubgroup 1 j) := fun j ↦
    (polyBox 1 (2 ^ j * B)).subtype (fun c ↦ c ∈ polyVanishSubgroup 1 j)
  let SQ : ℕ → Finset ℤ := fun j ↦ Finset.Icc (-(2 * (2 ^ j * B) : ℤ)) (2 * (2 ^ j * B) : ℤ)
  refine ⟨S, SQ, ?_⟩
  let ι : ∀ j, polyVanishSubgroup 1 (j + 1) →+ polyVanishSubgroup 1 j :=
    fun j ↦ stepIncl (polyVanishSubgroup 1) j (antitone_polyVanishSubgroup 1 (Nat.le_succ j))
  have hι : ∀ j, Function.Injective (ι j) := fun j ↦
    stepIncl_injective (polyVanishSubgroup 1) j (antitone_polyVanishSubgroup 1 (Nat.le_succ j))
  have hexact :
      ∀ j < 2, ∀ y : polyVanishSubgroup 1 j, polyStepEvalHom 1 j y = 0 → y ∈ (ι j).range :=
    fun j _ y hy ↦ mem_range_stepIncl_of_map_eq_zero (polyVanishSubgroup 1) j
      (antitone_polyVanishSubgroup 1 (Nat.le_succ j)) (polyStepEvalHom 1 j)
      (fun z hz ↦ (polyStepEvalHom_exact 1 j z).mp hz) hy
  have hπ : ∀ j < 2, polyStepEvalHom 1 j '' (S j : Set (polyVanishSubgroup 1 j)) ⊆ (SQ j : Set ℤ) :=
    by
      rintro j hj _ ⟨y, hy, rfl⟩
      have hy_m : y ∈ Finset.subtype _ (polyBox 1 (2 ^ j * B)) := hy
      rw [Finset.mem_subtype, mem_polyBox] at hy_m
      have h0 := hy_m 0
      have h1 := hy_m 1
      rw [Finset.mem_coe, Finset.mem_Icc, polyStepEvalHom_apply, polyEvalHom_apply,
        Fin.sum_univ_two]
      rcases j with _ | _ | j
      · simp at h0 h1 ⊢
        omega
      · simp at h0 h1 ⊢
        omega
      · omega
  have hdiff : ∀ j < 2, ∀ y₁ ∈ S j, ∀ y₂ ∈ S j, ∀ x : polyVanishSubgroup 1 (j + 1),
      ι j x = y₁ - y₂ → x ∈ S (j + 1) := by
    intro j _hj y₁ hy₁ y₂ hy₂ x hx
    change y₁ ∈ Finset.subtype _ (polyBox 1 (2 ^ j * B)) at hy₁
    change y₂ ∈ Finset.subtype _ (polyBox 1 (2 ^ j * B)) at hy₂
    change x ∈ Finset.subtype _ (polyBox 1 (2 ^ (j + 1) * B))
    rw [Finset.mem_subtype, mem_polyBox] at hy₁ hy₂ ⊢
    intro k
    have hxk : (x : Fin 2 → ℤ) k = (y₁ : Fin 2 → ℤ) k - (y₂ : Fin 2 → ℤ) k :=
      congrFun (congrArg Subtype.val hx) k
    have hk1 := hy₁ k
    have hk2 := hy₂ k
    rw [hxk, pow_succ']
    push_cast at hk1 hk2 ⊢
    constructor
    · linarith
    · linarith
  have hS0 : 0 < (S 0).card := by
    refine Finset.card_pos.mpr ⟨⟨0, (polyVanishSubgroup 1 0).zero_mem⟩, ?_⟩
    change _ ∈ Finset.subtype _ (polyBox 1 (2 ^ 0 * B))
    rw [Finset.mem_subtype, mem_polyBox]
    intro _k
    simp
  have hSQ_pos : ∀ j < 2, 0 < (SQ j).card := by
    intro j _hj
    dsimp only [SQ]
    rw [Int.card_Icc]
    have hpow_nonneg : (0 : ℤ) ≤ 2 * ((2 : ℤ) ^ j * (B : ℤ)) := by positivity
    omega
  have hS2 := card_pos_filtration_of_pos ι hι (polyStepEvalHom 1) hexact S SQ hπ hdiff hS0
  have hmul := card_filtration_le_mul_prod ι hι (polyStepEvalHom 1) hexact S SQ hπ hdiff
  have hlog := log_card_filtration_ge_sub_sum ι hι (polyStepEvalHom 1) hexact S SQ hπ hdiff hS0
    hSQ_pos
  exact ⟨hS0, hSQ_pos 0 (by omega), hSQ_pos 1 (by omega), hS2, hmul, hlog⟩

/-- **Concrete Non-Vacuity Witness for Covered-Quotient Pigeonhole**. -/
theorem covered_quotient_concrete_witness :
    ∃ (S_E : Finset (ℤ × ℤ)) (S_K : Finset ℤ) (N_cov : ℕ),
      0 < S_E.card ∧ 0 < S_K.card ∧ 0 < N_cov ∧ S_E.card ≤ S_K.card * N_cov := by
  let ι : ℤ →+ ℤ × ℤ :=
    { toFun := fun x ↦ (x, 0)
      map_zero' := rfl
      map_add' := fun x y ↦ Prod.ext rfl (zero_add 0).symm }
  let π : ℤ × ℤ →+ ℤ :=
    { toFun := fun p ↦ p.2
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let σ : ℤ → ℤ × ℤ := fun z ↦ (0, z)
  let nE : ℤ × ℤ → ℝ := fun p ↦ |(p.1 : ℝ)| + |(p.2 : ℝ)|
  let nQ : ℤ → ℝ := fun z ↦ |(z : ℝ)|
  let S_E : Finset (ℤ × ℤ) := (Finset.Icc (-1 : ℤ) 1) ×ˢ (Finset.Icc (-1 : ℤ) 1)
  let S_K : Finset ℤ := Finset.Icc (-2 : ℤ) 2
  let q : Fin 3 → ℤ := ![(-1 : ℤ), 0, 1]
  refine ⟨S_E, S_K, 3, Finset.card_pos.mpr ⟨(0, 0), by simp [S_E]⟩,
    Finset.card_pos.mpr ⟨0, by simp [S_K]⟩, by omega, ?_⟩
  have hexact : ∀ y : ℤ × ℤ, π y = 0 → y ∈ ι.range := fun y hy ↦
    ⟨y.1, Prod.ext rfl hy.symm⟩
  have hnE_sub : ∀ y₁ y₂ : ℤ × ℤ, nE (y₁ - y₂) ≤ nE y₁ + nE y₂ := by
    intro y₁ y₂
    simp only [nE, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
    linarith [abs_sub (y₁.1 : ℝ) (y₂.1 : ℝ), abs_sub (y₁.2 : ℝ) (y₂.2 : ℝ)]
  have hcov : ∀ y ∈ S_E, ∃ j : Fin 3, nQ (π y - q j) ≤ (1 / 3 : ℝ) := by
    intro y hy
    simp only [S_E, Finset.mem_product, Finset.mem_Icc] at hy
    have hcases : y.2 = -1 ∨ y.2 = 0 ∨ y.2 = 1 := by omega
    rcases hcases with h1 | h0 | hp1
    · exact ⟨0, by simp [π, q, nQ, h1]⟩
    · exact ⟨1, by simp [π, q, nQ, h0]⟩
    · exact ⟨2, by simp [π, q, nQ, hp1]⟩
  have hsep : ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E, y₁ ≠ y₂ → (1 : ℝ) ≤ nE (y₁ - y₂) := by
    intro y₁ _ y₂ _ hne
    simp only [nE, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
    by_cases h1 : y₁.1 = y₂.1
    · have h2 : y₁.2 ≠ y₂.2 := fun h2 ↦ hne (Prod.ext h1 h2)
      have hp : (1 : ℝ) ≤ |(y₁.2 : ℝ) - (y₂.2 : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h2)
      linarith [abs_nonneg ((y₁.1 : ℝ) - (y₂.1 : ℝ))]
    · have hp : (1 : ℝ) ≤ |(y₁.1 : ℝ) - (y₂.1 : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h1)
      linarith [abs_nonneg ((y₁.2 : ℝ) - (y₂.2 : ℝ))]
  have hdiff : ∀ (j : Fin 3), ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E,
      nQ (π y₁ - q j) ≤ (1 / 3 : ℝ) → nQ (π y₂ - q j) ≤ (1 / 3 : ℝ) →
      ∀ x : ℤ, ι x = (y₁ - y₂) - (σ (π y₁ - q j) - σ (π y₂ - q j)) → x ∈ S_K := by
    intro _j y₁ hy₁ y₂ hy₂ _ _ x hx
    simp only [S_E, Finset.mem_product, Finset.mem_Icc] at hy₁ hy₂
    have hx1 : x = y₁.1 - y₂.1 := by simpa [ι, σ] using congrArg Prod.fst hx
    simp only [S_K, Finset.mem_Icc, hx1]
    have ha := hy₁.1
    have hb := hy₂.1
    omega
  exact card_le_mul_of_covered_quotient_sep ι (fun _ _ h ↦ congrArg Prod.fst h) π hexact
    nE nQ hnE_sub S_E S_K 3 q σ zero_le_one (by norm_num) hcov (fun _ _ ↦ rfl)
    (fun z _ ↦ by simp [σ, nE, nQ]) hsep hdiff

/-- **Concrete Non-Vacuity Witness for Factorial-Ratio Siu Asymptotics** (`d = 1`). -/
theorem siu_asymptotic_concrete_witness :
    let h_diff : ℕ → ℝ := fun m ↦ 2 * (m : ℝ) ^ 2 - (m : ℝ)
    ((4 : ℝ) : EReal) ≤
      Filter.liminf (fun m : ℕ ↦ ((volScale 1 m * h_diff m : ℝ) : EReal)) atTop := by
  intro h_diff
  let a : ℕ → ℝ := fun m ↦ 3 * (m : ℝ) ^ 2
  let Q_top : ℕ → ℝ := fun m ↦ (m : ℝ)
  let err : ℕ → ℝ := fun m ↦ (m : ℝ)
  let q : ℕ → ℕ → ℝ := fun m _j ↦ (m : ℝ)
  have ha_ereal : ((6 : ℝ) : EReal) ≤
      Filter.liminf (fun m : ℕ ↦ ((volScale 1 m * a m : ℝ) : EReal)) atTop := by
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
    rw [EReal.coe_le_coe_iff]
    dsimp only [volScale, a]
    norm_num [Nat.factorial]
    have heq : 2 / (m : ℝ) ^ 2 * (3 * (m : ℝ) ^ 2) = 6 := by
      field_simp
      ring
    linarith
  have hQ : Tendsto (fun m : ℕ ↦ ((Nat.factorial 1 : ℝ) / (m : ℝ) ^ 1) * Q_top m) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
    dsimp only [Q_top]
    norm_num [Nat.factorial]
    exact (inv_mul_cancel₀ hm_ne).symm
  have herr : Tendsto (fun m : ℕ ↦ err m / (m : ℝ) ^ (1 + 1)) atTop (𝓝 0) := by
    refine tendsto_one_div_atTop_nhds_zero_nat.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
    dsimp only [err]
    rw [sq]
    field_simp
  have hq_le : ∀ᶠ m in atTop, ∀ j ∈ Finset.range m, q m j ≤ Q_top m :=
    Eventually.of_forall (fun _ _ _ ↦ le_rfl)
  have hstep : ∀ᶠ m in atTop, a m - ∑ j ∈ Finset.range m, q m j - err m ≤ h_diff m := by
    refine Eventually.of_forall (fun m ↦ ?_)
    dsimp only [a, q, err, h_diff]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith [sq (m : ℝ)]
  have hbound := ereal_siu_liminf_ge 1 ha_ereal hQ herr hq_le hstep
  norm_num at hbound
  exact hbound

/-- **Concrete Non-Vacuity Witness for Diagonal Nef-Perturbation** on `ℝ × ℝ`. -/
theorem nef_perturbation_concrete_witness :
    let deg : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
    let V : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2
    siuIntersectionDiff deg 1 (1, 0) (1, 0) ≤ V ((1, 0) - (1, 0)) := by
  intro deg V
  apply nef_perturbation_siu_of_ample_diag deg V 1 (1, 0) (1, 0) (1, 1)
  intro ε _hε
  simp only [siuIntersectionDiff_def, deg, V]
  dsimp
  nlinarith [sq_nonneg ((1 + ε) - (1 + ε))]

/-- **Sharpness of Left-Exactness (`ker π ⊆ range ι`)**: on `ℤ` with `ι x = 2 * x` and `π = 0`,
`S_E = {0, 1}`, `S_K = {0}`, `S_Q = {0}` satisfy all other hypotheses yet
`S_K.card * S_Q.card < S_E.card`. -/
theorem exists_nonExact_card_gt_mul :
    ∃ (ι : ℤ →+ ℤ) (π : ℤ →+ ℤ) (S_E S_K S_Q : Finset ℤ),
      Function.Injective ι ∧ (∃ y : ℤ, π y = 0 ∧ y ∉ ι.range) ∧
      π '' (S_E : Set ℤ) ⊆ (S_Q : Set ℤ) ∧
      (∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E, ∀ x : ℤ, ι x = y₁ - y₂ → x ∈ S_K) ∧
      S_K.card * S_Q.card < S_E.card := by
  let ι : ℤ →+ ℤ :=
    { toFun := fun x ↦ 2 * x
      map_zero' := by simp
      map_add' := fun x y ↦ by ring }
  refine ⟨ι, 0, {0, 1}, {0}, {0}, ?_, ?_, ?_, ?_, by simp⟩
  · intro x₁ x₂ h
    change 2 * x₁ = 2 * x₂ at h
    omega
  · refine ⟨1, rfl, ?_⟩
    rintro ⟨x, hx⟩
    change 2 * x = 1 at hx
    omega
  · rintro _ ⟨_y, _hy, rfl⟩
    simp
  · intro y₁ hy₁ y₂ hy₂ x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁ hy₂ ⊢
    change 2 * x = y₁ - y₂ at hx
    rcases hy₁ with rfl | rfl
    · rcases hy₂ with rfl | rfl
      · omega
      · omega
    · rcases hy₂ with rfl | rfl
      · omega
      · omega

/-- **Sharpness of Separation in Covered-Quotient Pigeonhole**: `0 → PUnit → ℤ →[id] ℤ` with
`S_E = {-1, 0, 1}` at radius `δ = 1` satisfies every hypothesis except separation above `2`, and
`S_K.card * 1 < S_E.card`. -/
theorem exists_unseparated_covered_quotient_card_gt_mul :
    ∃ (ι : PUnit →+ ℤ) (π : ℤ →+ ℤ) (S_E : Finset ℤ) (S_K : Finset PUnit) (q : Fin 1 → ℤ),
      Function.Injective ι ∧ (∀ y : ℤ, π y = 0 → y ∈ ι.range) ∧
      (∀ y ∈ S_E, ∃ j : Fin 1, |(π y - q j : ℝ)| ≤ 1) ∧
      (∀ (j : Fin 1), ∀ y₁ ∈ S_E, ∀ y₂ ∈ S_E, ∀ x : PUnit,
        ι x = (y₁ - y₂) - ((π y₁ - q j) - (π y₂ - q j)) → x ∈ S_K) ∧
      S_K.card * 1 < S_E.card := by
  refine ⟨0, AddMonoidHom.id ℤ, {-1, 0, 1}, {PUnit.unit}, fun _ ↦ 0,
    fun x₁ x₂ _ ↦ Subsingleton.elim x₁ x₂, fun y hy ↦ ⟨PUnit.unit, hy.symm⟩, ?_,
    fun _ _ _ _ _ _ _ ↦ Finset.mem_singleton_self _, ?_⟩
  · intro y hy
    refine ⟨0, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · have hcard : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
    simp [hcard]

end AlgebraicGeometry.Arakelov.FiltrationPigeonhole
