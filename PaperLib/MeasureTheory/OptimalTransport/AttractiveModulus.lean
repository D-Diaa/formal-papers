/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Attractive Reverse Transport Inequalities, Tree-Flow Rerouting, and Compact Connectedness

On a metric Borel space `(X, d)`, reversing `T_{h ∘ d}(μ, ν) ≤ h(W_∞(μ, ν))` uniformly over all
target probability measures `ν` supported in `μ.support` requires ruling out both zero-cost jumps
across gaps in `μ.support` and vanishing-mass excursions to infinity. This module formalizes the
Jylhä–Rajala characterization of attractive reverse transport inequalities:
1. **Support ball-mass infimum and explicit attractive modulus**: `MeasureTheory.supportBallInf`
   and `MeasureTheory.attractiveModulus`, with positivity on compact supports and monotonicity.
2. **Tree-flow rerouting bound for `W_∞`**: rerouting long-range mass along a spanning tree of a
   maximal `2 * r`-separated net in compact connected `μ.support` yields
   `TauCeti.wassersteinEDist ∞ μ ν ≤ ENNReal.ofReal (9 * r)`.
3. **Jylhä–Rajala theorem**: quantitative sufficiency via `attractiveModulus`, and full equivalence
   with `IsCompact μ.support ∧ IsConnected μ.support` on complete separable metric spaces when
   `h 0 = 0`.
4. **Sharpness and concrete witnesses on `ℝ`**: necessity of `h 0 = 0` on `(1 / 2) • (δ_0 + δ_2)`
   with `h ≡ 1`, and explicit instantiation for uniform measure on `Icc (0 : ℝ) 1`.

## Main declarations

- `MeasureTheory.supportBallInf`, `MeasureTheory.supportBallInf_pos`,
  `MeasureTheory.attractiveModulus`, `MeasureTheory.attractiveModulus_mono`,
  `MeasureTheory.attractiveModulus_pos`.
- `MeasureTheory.wassersteinEDist_top_le_nine_mul_of_measure_dist_ge_le`.
- `MeasureTheory.wassersteinEDist_top_lt_top_of_isCompact_support`,
  `MeasureTheory.attractiveModulus_le_transportCost_of_le_wassersteinEDist_top`,
  `MeasureTheory.attractiveModulus_le_transportCost_of_isCompact_isConnected`.
- `MeasureTheory.exists_attractive_reverse_modulus_iff_isCompact_and_isConnected`,
  `MeasureTheory.exists_attractive_reverse_modulus_toReal_iff_isCompact_and_isConnected`.
- `MeasureTheory.exists_attractive_reverse_modulus_twoPoint_const_one`,
  `MeasureTheory.min_le_supportBallInf_volume_restrict_unitIcc`,
  `MeasureTheory.attractiveModulus_volume_restrict_unitIcc_le_transportCost`.
-/

public section

noncomputable section

open Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Support Inclusion, Support Ball-Mass Infimum, and Explicit Attractive Modulus -/

section SupportInclusion

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

private lemma measure_pos_of_mem_support {μ : Measure X} {x : X} (hx : x ∈ μ.support) {U : Set X}
    (hU : IsOpen U) (hxU : x ∈ U) : 0 < μ U :=
  (Measure.mem_support_iff_forall x).mp hx U (hU.mem_nhds hxU)

private lemma support_subset_support_iff [SecondCountableTopology X] {μ ν : Measure X} :
    ν.support ⊆ μ.support ↔ ν μ.supportᶜ = 0 :=
  ⟨fun h ↦ measure_mono_null (compl_subset_compl.mpr h) Measure.measure_compl_support,
    fun h ↦ Measure.support_subset_of_isClosed Measure.isClosed_support (mem_ae_iff.mpr h)⟩

end SupportInclusion

section SupportBallInf

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The support ball-mass infimum `m_μ(t) = ⨅ x : μ.support, μ.real (Metric.ball x.1 t)`.

Intended for finite (in particular probability) measures `μ`; on infinite measures with
infinite-measure balls, `μ.real` degenerates to `0` via `ENNReal.toReal ⊤ = 0`. -/
def supportBallInf (μ : Measure X) (t : ℝ) : ℝ :=
  ⨅ x : μ.support, μ.real (Metric.ball x.1 t)

theorem supportBallInf_def (μ : Measure X) (t : ℝ) :
    supportBallInf μ t = ⨅ x : μ.support, μ.real (Metric.ball x.1 t) := by rfl

/-- The support ball-mass infimum is always nonnegative. -/
theorem supportBallInf_nonneg (μ : Measure X) (t : ℝ) : 0 ≤ supportBallInf μ t := by
  rw [supportBallInf_def]
  rcases isEmpty_or_nonempty μ.support with _ | _
  · simp
  · exact le_ciInf fun _ ↦ measureReal_nonneg

/-- At every `x ∈ μ.support`, `supportBallInf μ t ≤ μ.real (Metric.ball x t)`. -/
theorem supportBallInf_le_of_mem_support {μ : Measure X} {x : X} (hx : x ∈ μ.support) (t : ℝ) :
    supportBallInf μ t ≤ μ.real (Metric.ball x t) := by
  rw [supportBallInf_def]
  exact ciInf_le ⟨0, forall_mem_range.mpr fun _ ↦ measureReal_nonneg⟩ (⟨x, hx⟩ : μ.support)

/-- For a probability measure `μ`, `supportBallInf μ t ≤ 1`. -/
theorem supportBallInf_le_one (μ : Measure X) [IsProbabilityMeasure μ] (t : ℝ) :
    supportBallInf μ t ≤ 1 := by
  rcases isEmpty_or_nonempty μ.support with _ | ⟨⟨x, hx⟩⟩
  · simp [supportBallInf_def]
  · exact (supportBallInf_le_of_mem_support hx t).trans
      ((measureReal_mono (subset_univ _)).trans_eq (by simp))

/-- For a finite measure `μ`, `supportBallInf μ` is monotone in the radius. -/
theorem supportBallInf_mono (μ : Measure X) [IsFiniteMeasure μ] {s t : ℝ} (hst : s ≤ t) :
    supportBallInf μ s ≤ supportBallInf μ t := by
  rw [supportBallInf_def, supportBallInf_def]
  rcases isEmpty_or_nonempty μ.support with _ | _
  · simp
  · exact ciInf_mono ⟨0, forall_mem_range.mpr fun _ ↦ measureReal_nonneg⟩ fun _ ↦
      measureReal_mono (Metric.ball_subset_ball hst)

/-- For nonpositive radius `t ≤ 0`, every open `t`-ball is empty so `supportBallInf μ t = 0`. -/
theorem supportBallInf_eq_zero_of_nonpos (μ : Measure X) {t : ℝ} (ht : t ≤ 0) :
    supportBallInf μ t = 0 := by
  rw [supportBallInf_def]
  simp_rw [Metric.ball_eq_empty.mpr ht, measureReal_empty]
  rcases isEmpty_or_nonempty μ.support with _ | _ <;> simp

@[simp, grind =]
theorem supportBallInf_zero (μ : Measure X) : supportBallInf μ 0 = 0 :=
  supportBallInf_eq_zero_of_nonpos μ le_rfl

/-- The explicit attractive reverse transport modulus
`ω_{μ, h}(t) = (1 / 2) * supportBallInf μ (t / 17) * h (t / 17)`.

The divisor `17` is the Jylhä–Rajala scale constant; any divisor `c > 9` suffices for the
`9 * r` tree-flow rerouting bound in `wassersteinEDist_top_le_nine_mul_of_measure_dist_ge_le`. -/
def attractiveModulus (μ : Measure X) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * supportBallInf μ (t / 17) * h (t / 17)

theorem attractiveModulus_def (μ : Measure X) (h : ℝ → ℝ) (t : ℝ) :
    attractiveModulus μ h t = (1 / 2) * supportBallInf μ (t / 17) * h (t / 17) := by rfl

/-- For `t ≤ 0`, the explicit attractive reverse modulus vanishes. -/
theorem attractiveModulus_eq_zero_of_nonpos (μ : Measure X) (h : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    attractiveModulus μ h t = 0 := by
  rw [attractiveModulus_def, supportBallInf_eq_zero_of_nonpos μ (by linarith : t / 17 ≤ 0)]; ring

@[simp, grind =]
theorem attractiveModulus_zero (μ : Measure X) (h : ℝ → ℝ) : attractiveModulus μ h 0 = 0 :=
  attractiveModulus_eq_zero_of_nonpos μ h le_rfl

/-- When `0 ≤ h (t / 17)`, `attractiveModulus μ h t` is nonnegative. -/
theorem attractiveModulus_nonneg (μ : Measure X) {h : ℝ → ℝ} {t : ℝ} (hh : 0 ≤ h (t / 17)) :
    0 ≤ attractiveModulus μ h t := by
  rw [attractiveModulus_def]; have hm := supportBallInf_nonneg μ (t / 17); positivity

/-- For a finite measure `μ` and a profile `h` with `0 ≤ h 0` and `MonotoneOn h (Ici 0)`,
`attractiveModulus μ h` is non-decreasing on `Ici 0`. -/
theorem attractiveModulus_mono (μ : Measure X) [IsFiniteMeasure μ] {h : ℝ → ℝ} (hh0 : 0 ≤ h 0)
    (hh : MonotoneOn h (Ici 0)) : MonotoneOn (attractiveModulus μ h) (Ici 0) := by
  intro s hs t ht hst
  have hs17 : (s / 17 : ℝ) ∈ Ici 0 := by change 0 ≤ s / 17; linarith [show 0 ≤ s from hs]
  have ht17 : (t / 17 : ℝ) ∈ Ici 0 := by change 0 ≤ t / 17; linarith [show 0 ≤ t from ht]
  have hdiv : s / 17 ≤ t / 17 := by linarith
  rw [attractiveModulus_def, attractiveModulus_def]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (supportBallInf_mono μ hdiv) (by positivity))
    (hh hs17 ht17 hdiv) (hh0.trans (hh (le_rfl : (0 : ℝ) ∈ Ici 0) hs17 hs17)) ?_
  have hm := supportBallInf_nonneg μ (t / 17); positivity

/-- If `μ` is a probability measure with compact support on a second-countable pseudometric space,
then `supportBallInf μ t > 0` for every radius `t > 0`. -/
theorem supportBallInf_pos [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hK : IsCompact μ.support) {t : ℝ} (ht : 0 < t) : 0 < supportBallInf μ t := by
  classical
  obtain ⟨y₀, hy₀⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨F, hFcov⟩ := hK.elim_finite_subcover (fun x : μ.support ↦ Metric.ball x.1 (t / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos ht)⟩)
  obtain ⟨x₀, hx₀F, -⟩ := mem_iUnion₂.mp (hFcov hy₀)
  have hFne : F.Nonempty := ⟨x₀, hx₀F⟩
  have hc_pos : 0 < F.inf' hFne fun x ↦ μ.real (Metric.ball x.1 (t / 2)) :=
    (Finset.lt_inf'_iff hFne).mpr fun x _ ↦ ENNReal.toReal_pos
      (measure_pos_of_mem_support x.2 Metric.isOpen_ball (Metric.mem_ball_self (half_pos ht))).ne'
      (measure_ne_top μ _)
  have : Nonempty μ.support := ⟨⟨y₀, hy₀⟩⟩
  rw [supportBallInf_def]
  refine hc_pos.trans_le (le_ciInf fun y ↦ ?_)
  obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp (hFcov y.2)
  refine (Finset.inf'_le _ hxF).trans (measureReal_mono fun z hz ↦ ?_)
  rw [Metric.mem_ball] at hyx hz ⊢; linarith [dist_triangle z x.1 y.1, dist_comm y.1 x.1]

/-- For a probability measure `μ` with compact support on a second-countable pseudometric space,
`attractiveModulus μ h t > 0` whenever `t > 0` and `0 < h (t / 17)`. -/
theorem attractiveModulus_pos [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    (hK : IsCompact μ.support) {h : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (hh : 0 < h (t / 17)) :
    0 < attractiveModulus μ h t := by
  rw [attractiveModulus_def]
  have hm := supportBallInf_pos hK (by linarith : 0 < t / 17); positivity

end SupportBallInf

/-! ### 2. Tree-Flow Rerouting Bound for `W_∞` -/

section TreeRerouting

private lemma exists_maximal_two_mul_separated {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hK : IsCompact S) (hne : S.Nonempty) {r : ℝ} (hr : 0 < r) :
    ∃ (M : ℕ) (_ : 0 < M) (z : Fin M → X),
      (∀ i, z i ∈ S) ∧ (∀ i j, i ≠ j → 2 * r ≤ dist (z i) (z j)) ∧
      S ⊆ ⋃ i, Metric.ball (z i) (2 * r) := by
  classical
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x : X ↦ Metric.ball x r)
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  have hlen : ∀ L : List X, (∀ x ∈ L, x ∈ S) →
      L.Pairwise (fun x y ↦ 2 * r ≤ dist x y) → L.length ≤ F.card := fun L hLS hLsep ↦ by
    choose φ hφ using fun i : Fin L.length ↦ show ∃ c : F, dist (L.get i) c.1 < r by
      obtain ⟨c, hcF, hxc⟩ := mem_iUnion₂.mp (hF (hLS _ (L.get_mem i)))
      exact ⟨⟨c, hcF⟩, Metric.mem_ball.mp hxc⟩
    have hinj : Function.Injective φ := fun i j h ↦ by
      by_contra hne
      have hge : 2 * r ≤ dist (L.get i) (L.get j) := (lt_or_gt_of_ne hne).elim
        (List.pairwise_iff_get.mp hLsep i j)
        fun hgt ↦ dist_comm (L.get j) (L.get i) ▸ List.pairwise_iff_get.mp hLsep j i hgt
      linarith [h ▸ hφ i, hφ j, dist_triangle (L.get i) (φ j).1 (L.get j),
        dist_comm (L.get j) (φ j).1]
    simpa using Fintype.card_le_of_injective φ hinj
  have hext : ∀ k : ℕ, ∀ L : List X, L ≠ [] → (∀ x ∈ L, x ∈ S) →
      L.Pairwise (fun x y ↦ 2 * r ≤ dist x y) → F.card - L.length ≤ k →
      ∃ L' : List X, L' ≠ [] ∧ (∀ x ∈ L', x ∈ S) ∧
        L'.Pairwise (fun x y ↦ 2 * r ≤ dist x y) ∧ ∀ y ∈ S, ∃ x ∈ L', dist y x < 2 * r := by
    intro k
    induction k with
    | zero =>
      intro L hLne hLS hLsep hk
      refine ⟨L, hLne, hLS, hLsep, fun y hy ↦ ?_⟩
      by_contra! hfar
      have hcard := hlen (y :: L) (fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hy) (hLS x))
        (List.pairwise_cons.mpr ⟨hfar, hLsep⟩)
      simp only [List.length_cons] at hcard; omega
    | succ k ih =>
      intro L hLne hLS hLsep hk
      by_cases hmax : ∀ y ∈ S, ∃ x ∈ L, dist y x < 2 * r
      · exact ⟨L, hLne, hLS, hLsep, hmax⟩
      · push Not at hmax
        obtain ⟨y, hyS, hfar⟩ := hmax
        have hLS' : ∀ x ∈ y :: L, x ∈ S := fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hyS) (hLS x)
        have hsep' := List.pairwise_cons.mpr ⟨hfar, hLsep⟩
        have hcard := hlen (y :: L) hLS' hsep'
        simp only [List.length_cons] at hcard
        exact ih (y :: L) (List.cons_ne_nil y L) hLS' hsep' (by simp only [List.length_cons]; omega)
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨L, hLne, hLS, hLsep, hLcov⟩ := hext F.card [x₀] (List.cons_ne_nil _ _)
    (by simp [hx₀]) (List.pairwise_singleton _ _) (by omega)
  refine ⟨L.length, List.length_pos_iff.mpr hLne, L.get, fun i ↦ hLS _ (L.get_mem i),
    fun i j hij ↦ (lt_or_gt_of_ne hij).elim (List.pairwise_iff_get.mp hLsep i j)
      (fun hgt ↦ dist_comm (L.get j) (L.get i) ▸ List.pairwise_iff_get.mp hLsep j i hgt),
    fun y hyS ↦ ?_⟩
  obtain ⟨x, hxL, hyx⟩ := hLcov y hyS
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hxL
  exact mem_iUnion.mpr ⟨i, Metric.mem_ball.mpr hyx⟩

private lemma exists_disjoint_measurable_cells {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {S : Set X} {M : ℕ} {z : Fin M → X} {r : ℝ}
    (hr : 0 < r) (hsep : ∀ i j, i ≠ j → 2 * r ≤ dist (z i) (z j))
    (hcov : S ⊆ ⋃ i, Metric.ball (z i) (2 * r)) :
    ∃ V : Fin M → Set X,
      (∀ i, MeasurableSet (V i)) ∧ (Pairwise fun i j ↦ Disjoint (V i) (V j)) ∧
      (∀ i, Metric.ball (z i) r ⊆ V i) ∧ (∀ i, V i ⊆ Metric.ball (z i) (2 * r)) ∧
      S ⊆ ⋃ i, V i := by
  classical
  let W : Fin M → Set X := fun i ↦
    Metric.ball (z i) (2 * r) \ ⋃ k ∈ Finset.univ.erase i, Metric.ball (z k) r
  let V : Fin M → Set X := fun i ↦ W i \ ⋃ j ∈ Finset.univ.filter (· < i), W j
  have hW_meas : ∀ i, MeasurableSet (W i) := fun i ↦ Metric.isOpen_ball.measurableSet.diff
    (Finset.measurableSet_biUnion _ fun _ _ ↦ Metric.isOpen_ball.measurableSet)
  have hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j) := fun i j hij ↦
    Set.disjoint_left.mpr fun _ hxi hxj ↦ (lt_or_gt_of_ne hij).elim
      (fun hlt ↦ hxj.2 (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hxi.1⟩))
      (fun hgt ↦ hxi.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hxj.1⟩))
  have hball_W : ∀ i, Metric.ball (z i) r ⊆ W i := fun i x hx ↦ by
    rw [Metric.mem_ball] at hx
    refine ⟨Metric.mem_ball.mpr (by linarith), fun hm ↦ ?_⟩
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hm
    linarith [Metric.mem_ball.mp hxk, hsep i k (Finset.mem_erase.mp hk).1.symm,
      dist_triangle (z i) x (z k), dist_comm x (z i)]
  have hball_V : ∀ i, Metric.ball (z i) r ⊆ V i := fun i x hx ↦ ⟨hball_W i hx, fun hm ↦
    let ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hm
    hxj.2 (mem_iUnion₂.mpr
      ⟨i, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hj).2.ne', Finset.mem_univ _⟩, hx⟩)⟩
  refine ⟨V, fun i ↦ (hW_meas i).diff (Finset.measurableSet_biUnion _ fun j _ ↦ hW_meas j),
    hdisj, hball_V, fun _ ↦ sdiff_subset.trans sdiff_subset, fun x hxS ↦ ?_⟩
  have hxW : ∃ i, x ∈ W i := by
    by_cases hnear : ∃ k, x ∈ Metric.ball (z k) r
    · exact let ⟨k, hxk⟩ := hnear; ⟨k, hball_W k hxk⟩
    · push Not at hnear
      exact let ⟨i, hxi⟩ := mem_iUnion.mp (hcov hxS)
        ⟨i, hxi, fun hm ↦ let ⟨k, _, hxk⟩ := mem_iUnion₂.mp hm; hnear k hxk⟩
  obtain ⟨i₀, hi₀⟩ := hxW
  let A : Finset (Fin M) := Finset.univ.filter fun i ↦ x ∈ W i
  have hAne : A.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  refine mem_iUnion.mpr ⟨A.min' hAne, (Finset.mem_filter.mp (Finset.min'_mem A hAne)).2,
    fun hm ↦ let ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hm
      not_lt_of_ge (Finset.min'_le A j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩))
        (Finset.mem_filter.mp hj).2⟩

private lemma peel_leaf_ge {M : ℕ} {adj : Fin M → Fin M → Prop} {T : Finset (Fin M)}
    {p v : Fin M} (hpT : p ∈ T) (hvT : v ∉ T) (hvpadj : adj v p)
    (ihT : ∀ (a b : Fin M → ℝ), (∀ i ∈ T, 0 ≤ a i) → (∀ i ∈ T, 0 ≤ b i) →
      ∑ i ∈ T, a i = ∑ i ∈ T, b i →
      ∃ f : Fin M → Fin M → ℝ,
        (∀ i j, 0 ≤ f i j) ∧ (∀ i j, 0 < f i j → i ∈ T ∧ j ∈ T ∧ adj i j) ∧
        (∀ i ∈ T, a i + ∑ k ∈ T, f k i = b i + ∑ j ∈ T, f i j) ∧
        (∀ i ∈ T, b i + ∑ j ∈ T, f i j ≤ ∑ x ∈ T, b x))
    {a b : Fin M → ℝ} (haT : ∀ i ∈ insert v T, 0 ≤ a i) (hbT : ∀ i ∈ insert v T, 0 ≤ b i)
    (hab : a v + ∑ i ∈ T, a i = b v + ∑ i ∈ T, b i) (hbv : b v ≤ a v) :
    ∃ f : Fin M → Fin M → ℝ,
      (∀ i j, 0 ≤ f i j) ∧
      (∀ i j, 0 < f i j → i ∈ insert v T ∧ j ∈ insert v T ∧ adj i j) ∧
      (∀ i ∈ insert v T, a i + ∑ k ∈ insert v T, f k i = b i + ∑ j ∈ insert v T, f i j) ∧
      (∀ i ∈ insert v T, b i + ∑ j ∈ insert v T, f i j ≤ ∑ x ∈ insert v T, b x) := by
  classical
  have hpv : p ≠ v := fun h ↦ hvT (h ▸ hpT)
  let δ := a v - b v
  have hδ : 0 ≤ δ := sub_nonneg.mpr hbv
  let a' := Function.update a p (a p + δ)
  have ha'T : ∀ i ∈ T, 0 ≤ a' i := fun i hi ↦ by
    dsimp only [a']; by_cases hip : i = p
    · rw [hip, Function.update_self]; exact add_nonneg (haT p (Finset.mem_insert_of_mem hpT)) hδ
    · simpa [hip] using haT i (Finset.mem_insert_of_mem hi)
  have hsum_a' : ∑ i ∈ T, a' i = δ + ∑ i ∈ T, a i := by
    rw [← Finset.add_sum_erase _ _ hpT, ← Finset.add_sum_erase _ a hpT]
    have her : ∑ i ∈ T.erase p, a' i = ∑ i ∈ T.erase p, a i :=
      Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
    simp only [a', Function.update_self, her]; ring
  obtain ⟨f', hf'0, hf'adj, hf'flow, hf'cap⟩ := ihT a' b
    ha'T (fun i hi ↦ hbT i (Finset.mem_insert_of_mem hi)) (by linarith)
  have hf'v_l : ∀ j, f' v j = 0 := fun j ↦ by
    by_contra hne; exact hvT (hf'adj v j ((hf'0 v j).lt_of_ne' hne)).1
  have hf'v_r : ∀ x, f' x v = 0 := fun x ↦ by
    by_contra hne; exact hvT (hf'adj x v ((hf'0 x v).lt_of_ne' hne)).2.1
  let f : Fin M → Fin M → ℝ := fun i j ↦ f' i j + if i = v ∧ j = p then δ else 0
  have hin_u : ∀ u, ∑ x ∈ insert v T, f x u =
      (if u = p then δ else 0) + ∑ x ∈ T, f' x u := fun u ↦ by
    rw [Finset.sum_insert hvT]
    have hT_eq : ∑ x ∈ T, f x u = ∑ x ∈ T, f' x u := Finset.sum_congr rfl fun x hx ↦ by
      have hxv : x ≠ v := fun h ↦ hvT (h ▸ hx); simp [f, hxv]
    simp [f, hf'v_l, hT_eq]
  have hout_u : ∀ u, ∑ j ∈ insert v T, f u j =
      (if u = v then δ else 0) + ∑ j ∈ T, f' u j := fun u ↦ by
    rw [Finset.sum_insert hvT]
    have huv : f u v = 0 := by simp [f, hf'v_r, hpv.symm]
    rw [huv, zero_add]
    by_cases h : u = v <;> [rw [h]; skip] <;> simp [f, hf'v_l, hpT, h]
  refine ⟨f, fun i j ↦ add_nonneg (hf'0 i j) (by split_ifs <;> positivity), ?_, ?_, ?_⟩
  · intro i j hpos; dsimp only [f] at hpos
    by_cases hij : i = v ∧ j = p
    · exact ⟨hij.1 ▸ Finset.mem_insert_self v T,
        hij.2 ▸ Finset.mem_insert_of_mem hpT, hij.1 ▸ hij.2 ▸ hvpadj⟩
    · simp only [hij, ↓reduceIte, add_zero] at hpos
      exact let ⟨hiT, hjT, hadj⟩ := hf'adj i j hpos
        ⟨Finset.mem_insert_of_mem hiT, Finset.mem_insert_of_mem hjT, hadj⟩
  · intro u hu; rw [hin_u u, hout_u u]
    rcases Finset.mem_insert.mp hu with rfl | huT
    · simp [hpv.symm, hf'v_l, hf'v_r, δ]
    · have huv : u ≠ v := fun h ↦ hvT (h ▸ huT)
      have hau : a u + (if u = p then δ else 0) = a' u := by by_cases hup : u = p <;> simp [a', hup]
      simp only [huv, ↓reduceIte, zero_add]; linarith [hf'flow u huT]
  · intro u hu; rw [hout_u u, Finset.sum_insert hvT]
    rcases Finset.mem_insert.mp hu with rfl | huT
    · have hsum_a : 0 ≤ ∑ x ∈ T, a x :=
        Finset.sum_nonneg fun x hx ↦ haT x (Finset.mem_insert_of_mem hx)
      simp only [↓reduceIte, hf'v_l, Finset.sum_const_zero, add_zero, δ]; linarith
    · have huv : u ≠ v := fun h ↦ hvT (h ▸ huT)
      simp only [huv, ↓reduceIte, zero_add]
      linarith [hf'cap u huT, hbT v (Finset.mem_insert_self v T)]

private lemma exists_tree_flow {M : ℕ} (hM : 0 < M) {adj : Fin M → Fin M → Prop}
    (hsym : ∀ i j, adj i j → adj j i)
    (hconn : ∀ T : Finset (Fin M), T.Nonempty → T ≠ Finset.univ → ∃ p ∈ T, ∃ v ∉ T, adj v p)
    {a b : Fin M → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hsum : ∑ i, a i = ∑ i, b i) :
    ∃ f : Fin M → Fin M → ℝ,
      (∀ i j, 0 ≤ f i j) ∧ (∀ i j, 0 < f i j → adj i j) ∧
      (∀ i, a i + ∑ k, f k i = b i + ∑ j, f i j) ∧ (∀ i, b i + ∑ j, f i j ≤ ∑ k, b k) := by
  classical
  have hstep : ∀ k < M, ∃ T : Finset (Fin M), T.card = k + 1 ∧
      ∀ (a b : Fin M → ℝ), (∀ i ∈ T, 0 ≤ a i) → (∀ i ∈ T, 0 ≤ b i) →
        ∑ i ∈ T, a i = ∑ i ∈ T, b i →
        ∃ f : Fin M → Fin M → ℝ,
          (∀ i j, 0 ≤ f i j) ∧ (∀ i j, 0 < f i j → i ∈ T ∧ j ∈ T ∧ adj i j) ∧
          (∀ i ∈ T, a i + ∑ k ∈ T, f k i = b i + ∑ j ∈ T, f i j) ∧
          (∀ i ∈ T, b i + ∑ j ∈ T, f i j ≤ ∑ x ∈ T, b x) := by
    intro k hk; induction k with
    | zero =>
      refine ⟨{⟨0, hM⟩}, Finset.card_singleton _, fun a b _ _ hab ↦ ⟨fun _ _ ↦ 0,
        fun _ _ ↦ le_rfl, fun _ _ h ↦ False.elim (lt_irrefl 0 h), ?_, by simp⟩⟩
      simpa only [Finset.sum_singleton, Finset.mem_singleton, forall_eq, add_zero] using hab
    | succ k ih =>
      obtain ⟨T, hTcard, ihT⟩ := ih (Nat.lt_of_succ_lt hk)
      obtain ⟨p, hpT, v, hvT, hvpadj⟩ := hconn T (Finset.card_pos.mp (by omega)) fun hEq ↦ by
        rw [hEq, Finset.card_univ, Fintype.card_fin] at hTcard; omega
      refine ⟨insert v T, by rw [Finset.card_insert_of_notMem hvT, hTcard],
        fun a b haT hbT hab ↦ ?_⟩
      have hab' : a v + ∑ i ∈ T, a i = b v + ∑ i ∈ T, b i := by
        simpa only [Finset.sum_insert hvT] using hab
      rcases le_total (b v) (a v) with hbv | hav
      · exact peel_leaf_ge hpT hvT hvpadj ihT haT hbT hab' hbv
      · obtain ⟨g, hg0, hgadj, hgflow, hgcap⟩ :=
          peel_leaf_ge hpT hvT hvpadj ihT hbT haT hab'.symm hav
        exact ⟨fun i j ↦ g j i, fun i j ↦ hg0 j i,
          fun i j h ↦ let ⟨hj, hi, hadj⟩ := hgadj j i h; ⟨hi, hj, hsym j i hadj⟩,
          fun u hu ↦ (hgflow u hu).symm,
          fun u hu ↦ (hgflow u hu).trans_le ((hgcap u hu).trans_eq hab)⟩
  obtain ⟨T, hTcard, hTf⟩ := hstep (M - 1) (Nat.sub_lt hM zero_lt_one)
  have hTuniv : T = Finset.univ :=
    Finset.eq_univ_of_card T (by rw [hTcard, Fintype.card_fin]; omega)
  subst hTuniv
  obtain ⟨f, hf0, hfadj, hfflow, hfcap⟩ := hTf a b (fun i _ ↦ ha i) (fun i _ ↦ hb i) hsum
  exact ⟨f, hf0, fun i j h ↦ (hfadj i j h).2.2, fun i ↦ hfflow i (Finset.mem_univ i),
    fun i ↦ hfcap i (Finset.mem_univ i)⟩

private lemma fst_finset_sum {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset ι) (f : ι → Measure (X × Y)) : (∑ i ∈ s, f i).fst = ∑ i ∈ s, (f i).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Measure.fst_add, ih, Finset.sum_insert ha]

private lemma snd_finset_sum {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (s : Finset ι) (f : ι → Measure (X × Y)) : (∑ i ∈ s, f i).snd = ∑ i ∈ s, (f i).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Measure.snd_add, ih, Finset.sum_insert ha]

private lemma finset_sum_measure_apply {X ι : Type*} [MeasurableSpace X] (s : Finset ι)
    (f : ι → Measure X) (A : Set X) : (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma finset_sum_restrict_eq_self {X : Type*} [MeasurableSpace X] {M : ℕ}
    (μ : Measure X) {V : Fin M → Set X} (hV_meas : ∀ i, MeasurableSet (V i))
    (hV_disj : Pairwise fun i j ↦ Disjoint (V i) (V j)) (hnull : μ (⋃ i, V i)ᶜ = 0) :
    ∑ i : Fin M, μ.restrict (V i) = μ := by
  ext A hA; rw [finset_sum_measure_apply]
  have h0 : μ (A \ ⋃ i, V i) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hnull
  have hAU : μ A = μ (A ∩ ⋃ i, V i) :=
    (measure_inter_add_sdiff A (MeasurableSet.iUnion hV_meas)).symm.trans (by simp [h0])
  rw [hAU, inter_iUnion, measure_iUnion (fun i j hij ↦
    (hV_disj hij).mono inter_subset_right inter_subset_right) (fun i ↦ hA.inter (hV_meas i)),
    tsum_fintype]
  simp_rw [Measure.restrict_apply hA]

private lemma sum_weighted_smul_eq {X : Type*} [MeasurableSpace X] {M : ℕ}
    {p q : Fin M → ℝ} (hp : ∀ i, 0 ≤ p i) {w : Fin M → Fin M → ℝ} (hw : ∀ i j, 0 ≤ w i j)
    (hrow : ∀ i, ∑ j, w i j = p i) (hcol : ∀ j, ∑ i, w i j = q j) {α : Fin M → Measure X}
    (hα : ∀ i, α i univ = ENNReal.ofReal (p i)) (i : Fin M) :
    ∑ j, (ENNReal.ofReal (w i j / (p i * q j)) * ENNReal.ofReal (q j)) • α i = α i := by
  have hterm : ∀ j, ENNReal.ofReal (w i j / (p i * q j)) * ENNReal.ofReal (q j) =
      ENNReal.ofReal (w i j / p i) := fun j ↦ by
    rcases (hw i j).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hp_pos : 0 < p i := hrow i ▸
        hpos.trans_le (Finset.single_le_sum (fun k _ ↦ hw i k) (Finset.mem_univ j))
      have hq_pos : 0 < q j := hcol j ▸
        hpos.trans_le (Finset.single_le_sum (fun k _ ↦ hw k j) (Finset.mem_univ i))
      rw [← ENNReal.ofReal_mul (div_nonneg hpos.le (mul_pos hp_pos hq_pos).le)]
      congr 1; field_simp [hq_pos.ne']
  simp_rw [hterm, ← Finset.sum_smul]
  rcases (hp i).eq_or_lt with h0 | hpos
  · have hα0 : α i = 0 := by rw [← Measure.measure_univ_eq_zero, hα i, ← h0, ENNReal.ofReal_zero]
    simp [hα0]
  · rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (hw i j) hpos.le,
      ← Finset.sum_div, hrow i, div_self hpos.ne', ENNReal.ofReal_one, one_smul]

private lemma exists_pooled_rerouted_plan {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {M : ℕ} {μ ν : Measure X} {π_g π_b : Measure (X × X)}
    [IsFiniteMeasure π_g] [IsFiniteMeasure π_b] (hfst : π_g.fst + π_b.fst = μ)
    (hsnd : π_g.snd + π_b.snd = ν) {z : Fin M → X} {r : ℝ} (hr : 0 < r) {V : Fin M → Set X}
    (hV_meas : ∀ i, MeasurableSet (V i)) (hV_disj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (hV_ball : ∀ i, V i ⊆ Metric.ball (z i) (2 * r)) (hμU : μ (⋃ i, V i)ᶜ = 0)
    (hνU : ν (⋃ i, V i)ᶜ = 0) (hπg_G : π_g {p | r ≤ dist p.1 p.2} = 0)
    {M_i : Fin M → ℝ} (hMi_def : ∀ i, M_i i = (π_g.restrict (V i ×ˢ univ)).real univ)
    (hM_pos : ∀ i, 0 < M_i i) {f : Fin M → Fin M → ℝ} (hf_nn : ∀ i j, 0 ≤ f i j)
    (hf_adj : ∀ i j, 0 < f i j → i ≠ j ∧ dist (z i) (z j) < 4 * r)
    (hflow : ∀ i, π_b.fst.real (V i) + ∑ k, f k i = π_b.snd.real (V i) + ∑ j, f i j)
    (hO_le_M : ∀ i, ∑ j, f i j ≤ M_i i) :
    ∃ π_tilde : Measure (X × X),
      TauCeti.IsCoupling π_tilde μ ν ∧ π_tilde {p | 9 * r ≤ dist p.1 p.2} = 0 := by
  classical
  let a : Fin M → ℝ := fun i ↦ π_b.fst.real (V i)
  let b : Fin M → ℝ := fun j ↦ π_b.snd.real (V j)
  let O : Fin M → ℝ := fun i ↦ ∑ j, f i j
  have hO_nn : ∀ i, 0 ≤ O i := fun i ↦ Finset.sum_nonneg fun j _ ↦ hf_nn i j
  let π_gi : Fin M → Measure (X × X) := fun i ↦ π_g.restrict (V i ×ˢ univ)
  have hfst_gi : ∀ i, (π_gi i).fst = π_g.fst.restrict (V i) := fun i ↦ by
    ext A hA
    rw [Measure.fst_apply hA, Measure.restrict_apply hA,
      Measure.restrict_apply (measurable_fst hA), Measure.fst_apply (hA.inter (hV_meas i))]
    congr 1; ext p; simp
  let α : Fin M → Measure X := fun i ↦
    π_b.fst.restrict (V i) + ENNReal.ofReal (O i / M_i i) • (π_gi i).fst
  let β : Fin M → Measure X := fun j ↦
    π_b.snd.restrict (V j) + ENNReal.ofReal (O j / M_i j) • (π_gi j).snd
  have hp_univ : ∀ (c : Fin M → ℝ) (ρ : Fin M → Measure X) (i : Fin M),
      ρ i univ = ENNReal.ofReal (M_i i) → 0 ≤ c i →
      ENNReal.ofReal (c i) + ENNReal.ofReal (O i / M_i i) * ρ i univ = ENNReal.ofReal (c i + O i) :=
    fun c ρ i hρ hc ↦ by
      rw [hρ, ← ENNReal.ofReal_mul (div_nonneg (hO_nn i) (hM_pos i).le),
        div_mul_cancel₀ _ (hM_pos i).ne', ← ENNReal.ofReal_add hc (hO_nn i)]
  have hα_univ : ∀ i, α i univ = ENNReal.ofReal (a i + O i) := fun i ↦ by
    simpa [α, a] using hp_univ a (fun k ↦ (π_gi k).fst) i
      (by simp [π_gi, hMi_def i, Measure.fst_univ, ofReal_measureReal]) measureReal_nonneg
  have hβ_univ : ∀ j, β j univ = ENNReal.ofReal (b j + O j) := fun j ↦ by
    simpa [β, b] using hp_univ b (fun k ↦ (π_gi k).snd) j
      (by simp [π_gi, hMi_def j, Measure.snd_univ, ofReal_measureReal]) measureReal_nonneg
  have : ∀ i, IsFiniteMeasure (α i) := fun i ↦ ⟨(hα_univ i).trans_lt ENNReal.ofReal_lt_top⟩
  have : ∀ j, IsFiniteMeasure (β j) := fun j ↦ ⟨(hβ_univ j).trans_lt ENNReal.ofReal_lt_top⟩
  let w : Fin M → Fin M → ℝ := fun i j ↦ f i j + if i = j then a i else 0
  have hw_nn : ∀ i j, 0 ≤ w i j := fun i j ↦
    add_nonneg (hf_nn i j) (by split_ifs <;> [exact measureReal_nonneg; exact le_rfl])
  have hw_row : ∀ i, ∑ j, w i j = a i + O i := fun i ↦ by
    simp [w, O, Finset.sum_add_distrib, add_comm]
  have hw_col : ∀ j, ∑ i, w i j = b j + O j := fun j ↦ by
    have h1 : ∑ i, w i j = a j + ∑ i, f i j := by simp [w, Finset.sum_add_distrib, add_comm]
    linarith [hflow j]
  let γ : Fin M → Fin M → Measure (X × X) := fun i j ↦
    ENNReal.ofReal (w i j / ((a i + O i) * (b j + O j))) • (α i).prod (β j)
  let π_tilde : Measure (X × X) :=
    (∑ i, ENNReal.ofReal (1 - O i / M_i i) • π_gi i) + ∑ i, ∑ j, γ i j
  have hγ_sum_fst : ∀ i, ∑ j, (γ i j).fst = α i := fun i ↦ by
    have h1 : ∀ j, (γ i j).fst =
        (ENNReal.ofReal (w i j / ((a i + O i) * (b j + O j))) * ENNReal.ofReal (b j + O j)) • α i :=
      fun j ↦ by
        rw [Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod,
          smul_smul, hβ_univ j]
    simp_rw [h1]
    exact sum_weighted_smul_eq (fun k ↦ add_nonneg measureReal_nonneg (hO_nn k))
      hw_nn hw_row hw_col hα_univ i
  have hγ_sum_snd : ∀ j, ∑ i, (γ i j).snd = β j := fun j ↦ by
    have h1 : ∀ i, (γ i j).snd =
        (ENNReal.ofReal (w i j / ((b j + O j) * (a i + O i))) * ENNReal.ofReal (a i + O i)) • β j :=
      fun i ↦ by
        rw [mul_comm (b j + O j), Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable,
          Measure.map_snd_prod, smul_smul, hα_univ i]
    simp_rw [h1]
    exact sum_weighted_smul_eq (fun k ↦ add_nonneg measureReal_nonneg (hO_nn k))
      (fun j' i' ↦ hw_nn i' j') hw_col hw_row hβ_univ j
  have hrecomb : ∀ (i : Fin M) (μ₁ μ₂ : Measure X),
      ENNReal.ofReal (1 - O i / M_i i) • μ₁ + (μ₂ + ENNReal.ofReal (O i / M_i i) • μ₁) = μ₁ + μ₂ :=
    fun i μ₁ μ₂ ↦ by
      have h1 : ENNReal.ofReal (1 - O i / M_i i) + ENNReal.ofReal (O i / M_i i) = 1 := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr ((div_le_one (hM_pos i)).mpr (hO_le_M i)))
          (div_nonneg (hO_nn i) (hM_pos i).le), sub_add_cancel, ENNReal.ofReal_one]
      calc ENNReal.ofReal (1 - O i / M_i i) • μ₁ + (μ₂ + ENNReal.ofReal (O i / M_i i) • μ₁)
          = (ENNReal.ofReal (1 - O i / M_i i) + ENNReal.ofReal (O i / M_i i)) • μ₁ + μ₂ := by
            rw [add_smul]; ac_rfl
        _ = μ₁ + μ₂ := by rw [h1, one_smul]
  have hπg_sum : ∑ i, π_gi i = π_g := by
    refine finset_sum_restrict_eq_self π_g (fun i ↦ (hV_meas i).prod MeasurableSet.univ)
      (fun i j hij ↦ Set.disjoint_left.mpr fun p hp1 hp2 ↦
        Set.disjoint_left.mp (hV_disj hij) hp1.1 hp2.1) ?_
    refine measure_mono_null (t := (⋃ i, V i)ᶜ ×ˢ (univ : Set X))
      (fun p hp ↦ ⟨fun hm ↦ hp (let ⟨i, hi⟩ := mem_iUnion.mp hm; mem_iUnion.mpr ⟨i, hi, trivial⟩),
        trivial⟩) ?_
    rw [prod_univ, ← Measure.fst_apply (MeasurableSet.iUnion hV_meas).compl]
    exact nonpos_iff_eq_zero.mp (((Measure.le_add_right le_rfl : π_g.fst ≤ _) _).trans_eq
      (hfst.symm ▸ hμU))
  refine ⟨π_tilde, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [π_tilde]
    rw [Measure.fst_add, fst_finset_sum, fst_finset_sum]
    simp_rw [fst_finset_sum, hγ_sum_fst, Measure.fst,
      Measure.map_smul _ measurable_fst.aemeasurable]
    change ∑ i, ENNReal.ofReal (1 - O i / M_i i) • (π_gi i).fst + ∑ i, α i = μ
    rw [← Finset.sum_add_distrib]
    dsimp only [α]
    simp_rw [fun i ↦ (hrecomb i (π_gi i).fst (π_b.fst.restrict (V i))).trans
      (by rw [hfst_gi i, ← Measure.restrict_add, hfst])]
    exact finset_sum_restrict_eq_self μ hV_meas hV_disj hμU
  · dsimp only [π_tilde]
    rw [Measure.snd_add, snd_finset_sum, snd_finset_sum]
    simp_rw [snd_finset_sum]
    rw [Finset.sum_comm]
    simp_rw [hγ_sum_snd, Measure.snd, Measure.map_smul _ measurable_snd.aemeasurable]
    change ∑ i, ENNReal.ofReal (1 - O i / M_i i) • (π_gi i).snd + ∑ j, β j = ν
    rw [← Finset.sum_add_distrib]; dsimp only [β]
    simp_rw [fun j ↦ hrecomb j (π_gi j).snd (π_b.snd.restrict (V j)), Finset.sum_add_distrib,
      ← snd_finset_sum, hπg_sum]
    have hπb_U : π_b.snd (⋃ i, V i)ᶜ = 0 :=
      nonpos_iff_eq_zero.mp (((Measure.le_add_left le_rfl : π_b.snd ≤ _) _).trans_eq
        (hsnd.symm ▸ hνU))
    rw [finset_sum_restrict_eq_self π_b.snd hV_meas hV_disj hπb_U, hsnd]
  · let E9 : Set (X × X) := {p | 9 * r ≤ dist p.1 p.2}
    have hgi_E9 : ∀ i, (ENNReal.ofReal (1 - O i / M_i i) • π_gi i) E9 = 0 := fun i ↦ by
      rw [smul_apply, smul_eq_mul]
      have hsub : E9 ⊆ {p : X × X | r ≤ dist p.1 p.2} := fun p hp ↦ by
        have hp9 : 9 * r ≤ dist p.1 p.2 := hp; change r ≤ dist p.1 p.2; linarith
      have h0 : π_gi i E9 = 0 := nonpos_iff_eq_zero.mp
        ((Measure.restrict_le_self _).trans ((measure_mono hsub).trans_eq hπg_G))
      simp [h0]
    have hγ_E9 : ∀ i j, γ i j E9 = 0 := fun i j ↦ by
      rcases (hw_nn i j).eq_or_lt with h0 | hpos
      · simp [γ, ← h0]
      · have hzij : dist (z i) (z j) < 4 * r :=
          if hij : i = j then hij ▸ by simpa using by positivity
          else (hf_adj i j (by simpa [w, hij] using hpos)).2
        have hα_ball : α i (Metric.ball (z i) (2 * r))ᶜ = 0 := by
          have hsub : (Metric.ball (z i) (2 * r))ᶜ ∩ V i = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hx.1 (hV_ball i hx.2)
          simp [α, hfst_gi i, Measure.restrict_apply' (hV_meas i), hsub]
        have hβ_ball : β j (Metric.ball (z j) (3 * r))ᶜ = 0 := by
          have hsub1 : (Metric.ball (z j) (3 * r))ᶜ ∩ V j = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun _ hx ↦
              hx.1 (Metric.ball_subset_ball (by linarith) (hV_ball j hx.2))
          have hσ_null : (π_gi j).snd (Metric.ball (z j) (3 * r))ᶜ = 0 := by
            rw [Measure.snd_apply Metric.isOpen_ball.isClosed_compl.measurableSet,
              Measure.restrict_apply' ((hV_meas j).prod MeasurableSet.univ)]
            refine measure_mono_null (fun p hp ↦ ?_) hπg_G
            have hp2 := Metric.mem_ball.mp (hV_ball j hp.2.1)
            have hp3 : 3 * r ≤ dist p.2 (z j) := not_lt.mp (Metric.mem_ball.not.mp hp.1)
            change r ≤ dist p.1 p.2; linarith [dist_triangle p.2 p.1 (z j), dist_comm p.1 p.2]
          simp [β, Measure.restrict_apply' (hV_meas j), hsub1, hσ_null]
        have hE9_sub : E9 ⊆ (Metric.ball (z i) (2 * r))ᶜ ×ˢ univ ∪
            univ ×ˢ (Metric.ball (z j) (3 * r))ᶜ := fun p hp ↦
          if hp1 : p.1 ∈ Metric.ball (z i) (2 * r) then Or.inr ⟨trivial, fun hp2 ↦ by
            rw [Metric.mem_ball] at hp1 hp2; have hp9 : 9 * r ≤ dist p.1 p.2 := hp
            linarith [dist_triangle p.1 (z i) p.2, dist_triangle (z i) (z j) p.2,
              dist_comm (z j) p.2]⟩
          else Or.inl ⟨hp1, trivial⟩
        have hprod0 : ((α i).prod (β j)) E9 = 0 :=
          measure_mono_null hE9_sub (nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans
            (by simp [Measure.prod_prod, hα_ball, hβ_ball])))
        simp [γ, hprod0]
    change π_tilde E9 = 0; dsimp only [π_tilde]
    rw [FunLike.coe_add, Pi.add_apply, finset_sum_measure_apply, finset_sum_measure_apply]
    simp_rw [finset_sum_measure_apply, hgi_E9, hγ_E9]; simp

/-- **Tree-flow rerouting bound for `W_∞`.** On a second-countable metric Borel space, let `μ` be a
probability measure with `ν.support ⊆ μ.support` and assume `μ.support` is compact and connected.
If `r > 0` and a coupling `π` of `μ` and `ν` gives mass at most `(1 / 2) * supportBallInf μ r` to
`{z | r ≤ dist z.1 z.2}`, then `TauCeti.wassersteinEDist ∞ μ ν ≤ ENNReal.ofReal (9 * r)`. -/
theorem wassersteinEDist_top_le_nine_mul_of_measure_dist_ge_le
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ]
    (hsupp : ν.support ⊆ μ.support) (hK : IsCompact μ.support) (hconn : IsConnected μ.support)
    {r : ℝ} (hr : 0 < r) {π : Measure (X × X)} (hπ : TauCeti.IsCoupling π μ ν)
    (hbad : π.real {z : X × X | r ≤ dist z.1 z.2} ≤ (1 / 2) * supportBallInf μ r) :
    TauCeti.wassersteinEDist ∞ μ ν ≤ ENNReal.ofReal (9 * r) := by
  classical
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨M, hM, z, hzS, hsep, hcov⟩ := exists_maximal_two_mul_separated hK hconn.nonempty hr
  obtain ⟨V, hV_meas, hV_disj, hball_V, hV_ball, hSV⟩ :=
    exists_disjoint_measurable_cells hr hsep hcov
  have hμU : μ (⋃ i, V i)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hSV) Measure.measure_compl_support
  have hνU : ν (⋃ i, V i)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hSV) (support_subset_support_iff.mp hsupp)
  let G : Set (X × X) := {p | dist p.1 p.2 < r}
  have hG_meas : MeasurableSet G :=
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  have hGc : Gᶜ = {p : X × X | r ≤ dist p.1 p.2} := by ext p; simp [G]
  let π_g := π.restrict G
  let π_b := π.restrict Gᶜ
  have hπ_split : π_g + π_b = π := Measure.restrict_add_restrict_compl hG_meas
  have hfst : π_g.fst + π_b.fst = μ := by rw [← Measure.fst_add, hπ_split, hπ.fst_eq]
  have hsnd : π_g.snd + π_b.snd = ν := by rw [← Measure.snd_add, hπ_split, hπ.snd_eq]
  let ε : ℝ := π_b.real univ
  have hε_le : ε ≤ (1 / 2) * supportBallInf μ r := by simpa [ε, π_b, hGc] using hbad
  have hm_pos : 0 < supportBallInf μ r := supportBallInf_pos hK hr
  have hcell_sum : ∀ ρ : Measure X, [IsFiniteMeasure ρ] → ρ (⋃ i, V i)ᶜ = 0 →
      ∑ i, ρ.real (V i) = ρ.real univ := fun ρ _ hρ0 ↦ by
    rw [← measureReal_iUnion_fintype hV_disj hV_meas]
    have hc := measureReal_add_measureReal_compl (μ := ρ) (MeasurableSet.iUnion hV_meas)
    have h0 : ρ.real (⋃ i, V i)ᶜ = 0 := (measureReal_eq_zero_iff).mpr hρ0; linarith
  have ha_sum : ∑ i, π_b.fst.real (V i) = ε :=
    (hcell_sum π_b.fst (nonpos_iff_eq_zero.mp
      (((Measure.le_add_left le_rfl : π_b.fst ≤ _) _).trans_eq (hfst.symm ▸ hμU)))).trans
      (by simp [ε, Measure.real, Measure.fst_univ])
  have hb_sum : ∑ j, π_b.snd.real (V j) = ε :=
    (hcell_sum π_b.snd (nonpos_iff_eq_zero.mp
      (((Measure.le_add_left le_rfl : π_b.snd ≤ _) _).trans_eq (hsnd.symm ▸ hνU)))).trans
      (by simp [ε, Measure.real, Measure.snd_univ])
  have hadj_conn : ∀ T : Finset (Fin M), T.Nonempty → T ≠ Finset.univ →
      ∃ p ∈ T, ∃ v ∉ T, v ≠ p ∧ dist (z v) (z p) < 4 * r := by
    intro T ⟨p₀, hp₀⟩ hTuniv
    have hTc : Tᶜ.Nonempty := by
      by_contra h; apply hTuniv; ext i; simp only [Finset.mem_univ, iff_true]
      by_contra hi; exact h ⟨i, Finset.mem_compl.mpr hi⟩
    obtain ⟨v₀, hv₀⟩ := hTc
    obtain ⟨x, -, hxU₁, hxU₂⟩ := hconn.isPreconnected (⋃ i ∈ T, Metric.ball (z i) (2 * r))
      (⋃ j ∈ Tᶜ, Metric.ball (z j) (2 * r)) (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
      (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
      (fun x hxS ↦ let ⟨i, hxi⟩ := mem_iUnion.mp (hcov hxS)
        if hi : i ∈ T then Or.inl (mem_iUnion₂.mpr ⟨i, hi, hxi⟩)
        else Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_compl.mpr hi, hxi⟩))
      ⟨z p₀, hzS p₀, mem_iUnion₂.mpr ⟨p₀, hp₀, Metric.mem_ball_self (by positivity)⟩⟩
      ⟨z v₀, hzS v₀, mem_iUnion₂.mpr ⟨v₀, hv₀, Metric.mem_ball_self (by positivity)⟩⟩
    obtain ⟨p, hpT, hxp⟩ := mem_iUnion₂.mp hxU₁
    obtain ⟨v, hvTc, hxv⟩ := mem_iUnion₂.mp hxU₂
    have hvT : v ∉ T := Finset.mem_compl.mp hvTc
    rw [Metric.mem_ball] at hxp hxv
    exact ⟨p, hpT, v, hvT, fun h ↦ hvT (h ▸ hpT),
      by linarith [dist_triangle (z v) x (z p), dist_comm x (z v)]⟩
  obtain ⟨f, hf_nn, hf_adj, hflow, hcap⟩ := exists_tree_flow hM
    (fun _ _ h ↦ ⟨h.1.symm, by simpa [dist_comm] using h.2⟩) hadj_conn
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg) (ha_sum.trans hb_sum.symm)
  let M_i : Fin M → ℝ := fun i ↦ (π_g.restrict (V i ×ˢ univ)).real univ
  have hM_ge : ∀ i, (1 / 2) * supportBallInf μ r ≤ M_i i := fun i ↦ by
    have hM_eq : M_i i = π_g.fst.real (V i) := by
      simp [M_i, Measure.real, Measure.fst_apply (hV_meas i), prod_univ]
    have hsplit : μ.real (V i) = π_g.fst.real (V i) + π_b.fst.real (V i) := by
      simp [← hfst, Measure.real, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have hbi_le : π_b.fst.real (V i) ≤ ε :=
      (measureReal_mono (subset_univ _)).trans_eq (by simp [ε, Measure.real, Measure.fst_univ])
    linarith [(supportBallInf_le_of_mem_support (hzS i) r).trans (measureReal_mono (hball_V i))]
  have hπg_G : π_g {p | r ≤ dist p.1 p.2} = 0 := by
    rw [← hGc, Measure.restrict_apply' hG_meas, compl_inter_self, measure_empty]
  obtain ⟨π_tilde, hcoup, hE9_null⟩ := exists_pooled_rerouted_plan hfst hsnd hr hV_meas hV_disj
    hV_ball hμU hνU hπg_G (fun _ ↦ rfl)
    (fun i ↦ (by positivity : 0 < (1 / 2) * supportBallInf μ r).trans_le (hM_ge i)) hf_nn hf_adj
    hflow fun i ↦ by
      linarith [(hcap i).trans_eq hb_sum, (measureReal_nonneg : 0 ≤ π_b.snd.real (V i)), hM_ge i]
  refine (TauCeti.wassersteinEDist_le hcoup ∞).trans ?_
  rw [eLpNorm_exponent_top measurable_edist.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  filter_upwards [ae_iff.mpr (by simpa [not_lt] using hE9_null :
    π_tilde {p : X × X | ¬ dist p.1 p.2 < 9 * r} = 0)] with p hp
  simpa only [eNorm_eq_self, edist_dist] using ENNReal.ofReal_le_ofReal hp.le

end TreeRerouting

/-! ### 3. Jylhä–Rajala Theorem: Sufficiency and Full Equivalence under `h 0 = 0` -/

section Sufficiency

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- If `μ` and `ν` are probability measures with `IsCompact μ.support` and `ν.support ⊆ μ.support`,
then `TauCeti.wassersteinEDist ∞ μ ν < ⊤`. -/
theorem wassersteinEDist_top_lt_top_of_isCompact_support {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hK : IsCompact μ.support)
    (hsupp : ν.support ⊆ μ.support) : TauCeti.wassersteinEDist ∞ μ ν < ⊤ := by
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hK.isBounded
  have hcoup : TauCeti.IsCoupling (μ.prod ν) μ ν := TauCeti.isCoupling_prod μ ν
  have hbound : ∀ᵐ z ∂μ.prod ν, edist z.1 z.2 ≤ ENNReal.ofReal D := by
    filter_upwards [hcoup.measurePreserving_fst.quasiMeasurePreserving.ae
        (ae_iff.mpr Measure.measure_compl_support),
      hcoup.measurePreserving_snd.quasiMeasurePreserving.ae
        (ae_iff.mpr (support_subset_support_iff.mp hsupp))] with z hz1 hz2
    simpa only [edist_dist] using ENNReal.ofReal_le_ofReal (hD hz1 hz2)
  have hle : TauCeti.wassersteinEDist ∞ μ ν ≤ ENNReal.ofReal D := by
    refine (TauCeti.wassersteinEDist_le hcoup ∞).trans ?_
    rw [eLpNorm_exponent_top measurable_edist.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (by simpa only [eNorm_eq_self] using hbound)
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- **Quantitative attractive reverse transport inequality (threshold form).** If `μ.support` is
compact and connected, `ν.support ⊆ μ.support`, `0 ≤ h 0`, and `h` is non-decreasing on `Ici 0`,
then every threshold `t ≥ 0` with `ENNReal.ofReal t ≤ TauCeti.wassersteinEDist ∞ μ ν` satisfies
`ENNReal.ofReal (attractiveModulus μ h t) ≤ TauCeti.transportCost (h ∘ dist) μ ν`. -/
theorem attractiveModulus_le_transportCost_of_le_wassersteinEDist_top
    {μ ν : Measure X} [IsProbabilityMeasure μ]
    (hK : IsCompact μ.support) (hconn : IsConnected μ.support) (hsupp : ν.support ⊆ μ.support)
    {h : ℝ → ℝ} (hh0 : 0 ≤ h 0) (hh_mono : MonotoneOn h (Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (htW : ENNReal.ofReal t ≤ TauCeti.wassersteinEDist ∞ μ ν) :
    ENNReal.ofReal (attractiveModulus μ h t) ≤
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (h (dist z.1 z.2))) μ ν := by
  rcases ht.eq_or_lt with rfl | ht_pos; · simp
  refine TauCeti.le_transportCost fun π hπ ↦ ?_
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let r := t / 17
  have hr : 0 < r := by positivity
  let B : Set (X × X) := {z | r ≤ dist z.1 z.2}
  have hB : MeasurableSet B :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).measurableSet
  have hπB_gt : (1 / 2) * supportBallInf μ r < π.real B := by
    by_contra! hle
    have hW := wassersteinEDist_top_le_nine_mul_of_measure_dist_ge_le hsupp hK hconn hr hπ hle
    have ht9 : t ≤ 9 * r := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (htW.trans hW)
    dsimp only [r] at ht9; linarith
  have hhr_nn : 0 ≤ h r := hh0.trans (hh_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hr.le hr.le)
  have hind : B.indicator (fun _ : X × X ↦ ENNReal.ofReal (h r)) ≤
      fun z : X × X ↦ ENNReal.ofReal (h (dist z.1 z.2)) := fun z ↦ by
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]; exact ENNReal.ofReal_le_ofReal (hh_mono hr.le dist_nonneg hz)
    · simp [hz]
  calc ENNReal.ofReal (attractiveModulus μ h t)
      = ENNReal.ofReal (h r) * ENNReal.ofReal ((1 / 2) * supportBallInf μ r) := by
        rw [attractiveModulus_def, mul_comm, ENNReal.ofReal_mul hhr_nn]
    _ ≤ ENNReal.ofReal (h r) * π B := by
        gcongr; rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hπB_gt.le
    _ = ∫⁻ z, B.indicator (fun _ ↦ ENNReal.ofReal (h r)) z ∂π :=
        (lintegral_indicator_const hB _).symm
    _ ≤ ∫⁻ z, ENNReal.ofReal (h (dist z.1 z.2)) ∂π := lintegral_mono hind

/-- **Quantitative attractive reverse transport inequality (`toReal` form).** Under compact
connectedness of `μ.support` and `ν.support ⊆ μ.support`, `attractiveModulus μ h` evaluated at
`(TauCeti.wassersteinEDist ∞ μ ν).toReal` bounds the `h ∘ dist` transport cost from below. -/
theorem attractiveModulus_le_transportCost_of_isCompact_isConnected
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hK : IsCompact μ.support) (hconn : IsConnected μ.support) (hsupp : ν.support ⊆ μ.support)
    {h : ℝ → ℝ} (hh0 : 0 ≤ h 0) (hh_mono : MonotoneOn h (Ici 0)) :
    ENNReal.ofReal (attractiveModulus μ h (TauCeti.wassersteinEDist ∞ μ ν).toReal) ≤
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (h (dist z.1 z.2))) μ ν := by
  have hfin := wassersteinEDist_top_lt_top_of_isCompact_support hK hsupp
  exact attractiveModulus_le_transportCost_of_le_wassersteinEDist_top hK hconn hsupp hh0 hh_mono
    ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hfin.ne).le

end Sufficiency

section MassShiftLowerBound

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma le_wassersteinEDist_top_of_measure_lt {μ ν : Measure X} (E F : Set X)
    (hE : MeasurableSet E) (hF : MeasurableSet F) {r : ℝ} (hsep : ∀ x ∈ E, ∀ y ∉ F, r ≤ dist x y)
    (hmass : ν F < μ E) : ENNReal.ofReal r ≤ TauCeti.wassersteinEDist ∞ μ ν := by
  refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
  by_contra! hlt
  have hess := eLpNormEssSup_le_eLpNorm_top.trans_lt hlt
  have hae := ae_le_eLpNormEssSup (f := fun z : X × X ↦ edist z.1 z.2) (μ := π)
  simp only [eNorm_eq_self] at hae
  have hnull : π (E ×ˢ Fᶜ) = 0 := measure_mono_null
    (t := {z : X × X | ¬ edist z.1 z.2 ≤ eLpNormEssSup (fun w : X × X ↦ edist w.1 w.2) π})
    (fun ⟨x, y⟩ ⟨hxE, hyF⟩ hle ↦ not_lt_of_ge
      ((ENNReal.ofReal_le_ofReal (hsep x hxE y hyF)).trans_eq (edist_dist x y).symm)
      (hle.trans_lt hess)) hae
  have hcov : E ×ˢ (univ : Set X) ⊆ E ×ˢ Fᶜ ∪ univ ×ˢ F := by
    rintro ⟨x, y⟩ ⟨hxE, -⟩
    by_cases hy : y ∈ F <;> [exact Or.inr ⟨trivial, hy⟩; exact Or.inl ⟨hxE, hy⟩]
  have hle : μ E ≤ ν F := calc
    μ E = π (E ×ˢ univ) := (hπ.measure_prod_univ hE).symm
    _ ≤ π (E ×ˢ Fᶜ) + π (univ ×ˢ F) := (measure_mono hcov).trans (measure_union_le _ _)
    _ = ν F := by rw [hnull, zero_add, hπ.measure_univ_prod hF]
  exact not_lt_of_ge hle hmass

private lemma false_of_perturbation_bound {μ ν : Measure X} {h ω : ℝ → ℝ}
    (hω_mono : MonotoneOn ω (Ici 0)) {r c : ℝ} (hr : 0 < r) (hc0 : 0 ≤ c) (hc_lt : c < ω r)
    (hW_lt : TauCeti.wassersteinEDist ∞ μ ν < ⊤)
    (hW_ge : ENNReal.ofReal r ≤ TauCeti.wassersteinEDist ∞ μ ν)
    (hmod : ENNReal.ofReal (ω (TauCeti.wassersteinEDist ∞ μ ν).toReal) ≤
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (h (dist z.1 z.2))) μ ν)
    (hcost : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (h (dist z.1 z.2))) μ ν ≤
      ENNReal.ofReal c) : False := by
  have hr_le : r ≤ (TauCeti.wassersteinEDist ∞ μ ν).toReal := by
    simpa only [ENNReal.toReal_ofReal hr.le] using ENNReal.toReal_mono hW_lt.ne hW_ge
  have hω_le : ENNReal.ofReal (ω r) ≤ ENNReal.ofReal c :=
    (ENNReal.ofReal_le_ofReal (hω_mono hr.le ENNReal.toReal_nonneg hr_le)).trans
      (hmod.trans hcost)
  linarith [(ENNReal.ofReal_le_ofReal_iff hc0).mp hω_le]

end MassShiftLowerBound

section PerturbationHelpers

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private lemma local_relocation_perturbation {μ : Measure X} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (hh0 : h 0 = 0) (hh_mono : MonotoneOn h (Ici 0)) {A : Set X}
    (hA : MeasurableSet A) {q : X} (hq : q ∈ μ.support) {D : ℝ} (hD0 : 0 ≤ D)
    (hAD : ∀ x ∈ A, dist x q ≤ D) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    let τ := ENNReal.ofReal θ • μ.restrict A
    let σ := μ.restrict Aᶜ + ENNReal.ofReal (1 - θ) • μ.restrict A
    let ν := σ + τ univ • Measure.dirac q
    IsProbabilityMeasure ν ∧ ν.support ⊆ μ.support ∧
      TauCeti.wassersteinEDist ∞ μ ν ≤ ENNReal.ofReal D ∧
      TauCeti.transportCost (fun z ↦ ENNReal.ofReal (h (dist z.1 z.2))) μ ν ≤
        ENNReal.ofReal (θ * μ.real A * h D) := by
  intro τ σ ν
  have hστ : σ + τ = μ := by
    have h1 : ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hθ1) hθ0, sub_add_cancel, ENNReal.ofReal_one]
    calc σ + τ = μ.restrict Aᶜ + (ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ) • μ.restrict A := by
          dsimp only [σ, τ]; rw [add_smul]; ac_rfl
      _ = μ := by rw [h1, one_smul, add_comm, Measure.restrict_add_restrict_compl hA]
  have hν_prob : IsProbabilityMeasure ν := ⟨by calc
    ν univ = (σ + τ) univ := by simp [ν]
    _ = 1 := by rw [hστ, measure_univ]⟩
  have hν_supp : ν.support ⊆ μ.support := by
    rw [support_subset_support_iff]
    have hσ0 : σ μ.supportᶜ = 0 := nonpos_iff_eq_zero.mp
      (((Measure.le_add_right le_rfl : σ ≤ σ + τ) _).trans_eq
        (hστ.symm ▸ Measure.measure_compl_support))
    have hq0 : Measure.dirac q μ.supportᶜ = 0 := by
      rw [Measure.dirac_apply' q Measure.isOpen_compl_support.measurableSet]; simp [hq]
    simp [ν, hσ0, hq0]
  have hτ_ae : ∀ᵐ x ∂τ, x ∈ A := by
    rw [ae_iff]; change (ENNReal.ofReal θ • μ.restrict A) Aᶜ = 0
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply' hA, compl_inter_self, measure_empty,
      mul_zero]
  have hW : TauCeti.wassersteinEDist ∞ μ ν ≤ ENNReal.ofReal D := by
    rw [← hστ]
    refine (TauCeti.wassersteinEDist_add_smul_dirac_le measurable_edist ∞ σ τ q).trans ?_
    rw [eLpNorm_exponent_top measurable_edist_left.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (hτ_ae.mono fun x hx ↦ by
      simpa only [eNorm_eq_self, edist_dist] using ENNReal.ofReal_le_ofReal (hAD x hx))
  refine ⟨hν_prob, hν_supp, hW, ?_⟩
  have hdiag : Measurable fun x : X ↦ (x, x) := measurable_id.prodMk measurable_id
  have hpair : Measurable fun x : X ↦ (x, q) := measurable_id.prodMk measurable_const
  have hcoup : TauCeti.IsCoupling (σ.map (fun x ↦ (x, x)) + τ.map (fun x ↦ (x, q))) μ ν := by
    rw [← hστ]; dsimp only [ν]; refine ⟨?_, ?_⟩
    · rw [Measure.fst_add, Measure.fst, Measure.fst, Measure.map_map measurable_fst hdiag,
        Measure.map_map measurable_fst hpair]; simp [Function.comp_def]
    · rw [Measure.snd_add, Measure.snd, Measure.snd, Measure.map_map measurable_snd hdiag,
        Measure.map_map measurable_snd hpair]; simp [Function.comp_def, Measure.map_const]
  have hmh : Measurable fun z : X × X ↦ ENNReal.ofReal (h (dist z.1 z.2)) := by
    have hm_max : Monotone fun t : ℝ ↦ h (max t 0) := fun x y hxy ↦
      hh_mono (le_max_right x 0) (le_max_right y 0) (max_le_max_right 0 hxy)
    have heq : (fun z : X × X ↦ ENNReal.ofReal (h (dist z.1 z.2))) =
        ENNReal.ofReal ∘ (fun t : ℝ ↦ h (max t 0)) ∘ fun z : X × X ↦ dist z.1 z.2 := by
      funext z; simp
    exact heq ▸ ENNReal.measurable_ofReal.comp (hm_max.measurable.comp continuous_dist.measurable)
  refine (TauCeti.transportCost_le_lintegral hcoup _).trans ?_
  rw [lintegral_add_measure, lintegral_map hmh hdiag, lintegral_map hmh hpair,
    show ∫⁻ x, ENNReal.ofReal (h (dist x x)) ∂σ = 0 by simp [hh0], zero_add]
  have hhD0 : 0 ≤ h D := hh0 ▸ hh_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hD0 hD0
  refine (lintegral_mono_ae (hτ_ae.mono fun x hx ↦
    ENNReal.ofReal_le_ofReal (hh_mono dist_nonneg hD0 (hAD x hx)))).trans ?_
  rw [lintegral_const, show τ univ = ENNReal.ofReal (θ * μ.real A) by
    dsimp only [τ]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ← ofReal_measureReal, ENNReal.ofReal_mul hθ0], ← ENNReal.ofReal_mul hhD0]
  exact le_of_eq (by ring_nf)

private lemma false_of_isolated_subset {μ : Measure X} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (hh0 : h 0 = 0) (hh_mono : MonotoneOn h (Ici 0)) {ω : ℝ → ℝ}
    (hω_mono : MonotoneOn ω (Ici 0)) (hω_pos : ∀ t > 0, 0 < ω t)
    (hmod : ∀ ν : Measure X, IsProbabilityMeasure ν → ν.support ⊆ μ.support →
      TauCeti.wassersteinEDist ∞ μ ν < ⊤ →
      ENNReal.ofReal (ω (TauCeti.wassersteinEDist ∞ μ ν).toReal) ≤
        TauCeti.transportCost (fun z ↦ ENNReal.ofReal (h (dist z.1 z.2))) μ ν)
    {A F : Set X} (hA : MeasurableSet A) (hF : MeasurableSet F) (hAF : A ⊆ F)
    (hA_pos : 0 < μ A) (hFA_null : μ (F ∩ Aᶜ) = 0) {q : X} (hqS : q ∈ μ.support) (hqF : q ∉ F)
    {r D : ℝ} (hr : 0 < r) (hsep : ∀ x ∈ A, ∀ y ∉ F, r ≤ dist x y)
    (hD0 : 0 ≤ D) (hAD : ∀ x ∈ A, dist x q ≤ D) : False := by
  have hA_rpos : 0 < μ.real A := ENNReal.toReal_pos hA_pos.ne' (measure_ne_top μ A)
  have hhD0 : 0 ≤ h D := hh0 ▸ hh_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hD0 hD0
  have hωr : 0 < ω r := hω_pos r hr
  let θ := min (1 / 2 : ℝ) ((ω r / 2) / (μ.real A * (h D + 1)))
  have hθ_pos : 0 < θ := lt_min (by positivity) (by positivity)
  obtain ⟨hν_prob, hν_supp, hW_top, hcost⟩ := local_relocation_perturbation hh0 hh_mono hA hqS
    hD0 hAD hθ_pos.le ((min_le_left _ _).trans (by norm_num))
  have hW_ge : ENNReal.ofReal r ≤ TauCeti.wassersteinEDist ∞ μ
      (μ.restrict Aᶜ + ENNReal.ofReal (1 - θ) • μ.restrict A +
        (ENNReal.ofReal θ • μ.restrict A) univ • Measure.dirac q) := by
    refine le_wassersteinEDist_top_of_measure_lt A F hA hF hsep ?_
    have hdir0 : Measure.dirac q F = 0 := by rw [Measure.dirac_apply' q hF]; simp [hqF]
    simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, Measure.restrict_apply hF,
      hFA_null, inter_eq_right.mpr hAF, hdir0, mul_zero, zero_add, add_zero]
    have hlt1 : ENNReal.ofReal (1 - θ) < 1 :=
      ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
    calc ENNReal.ofReal (1 - θ) * μ A = μ A * ENNReal.ofReal (1 - θ) := mul_comm _ _
      _ < μ A * 1 := ENNReal.mul_lt_mul_right hA_pos.ne' (measure_ne_top μ A) hlt1
      _ = μ A := mul_one _
  have hc_lt : θ * μ.real A * h D < ω r := by
    have h1 : θ * μ.real A * h D ≤ ω r / 2 := calc
      θ * μ.real A * h D ≤ θ * (μ.real A * (h D + 1)) := by
        have : 0 ≤ θ * μ.real A := by positivity
        nlinarith
      _ ≤ ((ω r / 2) / (μ.real A * (h D + 1))) * (μ.real A * (h D + 1)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ω r / 2 := div_mul_cancel₀ _ (by positivity)
    linarith
  exact false_of_perturbation_bound hω_mono hr (by positivity) hc_lt
    (hW_top.trans_lt ENNReal.ofReal_lt_top) hW_ge
    (hmod _ hν_prob hν_supp (hW_top.trans_lt ENNReal.ofReal_lt_top)) hcost

private lemma isConnected_support_of_isCompact_of_modulus {μ : Measure X} [IsProbabilityMeasure μ]
    (hK : IsCompact μ.support) {h : ℝ → ℝ} (hh0 : h 0 = 0) (hh_mono : MonotoneOn h (Ici 0))
    {ω : ℝ → ℝ} (hω_mono : MonotoneOn ω (Ici 0)) (hω_pos : ∀ t > 0, 0 < ω t)
    (hmod : ∀ ν : Measure X, IsProbabilityMeasure ν → ν.support ⊆ μ.support →
      TauCeti.wassersteinEDist ∞ μ ν < ⊤ →
      ENNReal.ofReal (ω (TauCeti.wassersteinEDist ∞ μ ν).toReal) ≤
        TauCeti.transportCost (fun z ↦ ENNReal.ofReal (h (dist z.1 z.2))) μ ν) :
    IsConnected μ.support := by
  classical
  set S := μ.support
  by_contra hnotC
  have hnotPre : ¬ IsPreconnected S :=
    fun hp ↦ hnotC ⟨Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ), hp⟩
  rw [IsPreconnected] at hnotPre; push Not at hnotPre
  obtain ⟨u, v, hu, hv, hSuv, hSu, hSv, hSuv_empty⟩ := hnotPre
  let K₁ := S \ v; let K₂ := S \ u
  have hK₁_eq : K₁ = S ∩ u := Set.ext fun x ↦ ⟨fun hx ↦ ⟨hx.1, (hSuv hx.1).resolve_right hx.2⟩,
    fun hx ↦ ⟨hx.1, fun hxv ↦ notMem_empty x (hSuv_empty ▸ ⟨hx.1, hx.2, hxv⟩)⟩⟩
  have hK₂_eq : K₂ = S ∩ v := Set.ext fun x ↦ ⟨fun hx ↦ ⟨hx.1, (hSuv hx.1).resolve_left hx.2⟩,
    fun hx ↦ ⟨hx.1, fun hxu ↦ notMem_empty x (hSuv_empty ▸ ⟨hx.1, hxu, hx.2⟩)⟩⟩
  have hK₁ : IsCompact K₁ := hK.of_isClosed_subset (Measure.isClosed_support.sdiff hv) sdiff_subset
  have hK₂ : IsCompact K₂ := hK.of_isClosed_subset (Measure.isClosed_support.sdiff hu) sdiff_subset
  have hdisj : Disjoint K₁ K₂ := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ (hSuv hx₁.1).elim hx₂.2 hx₁.2
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ := (hK₁.prod hK₂).exists_isMinOn
    ((hK₁_eq.symm ▸ hSu).prod (hK₂_eq.symm ▸ hSv)) continuous_dist.continuousOn
  let r₀ := dist x₀ y₀
  have hr₀ : 0 < r₀ := dist_pos.mpr fun hEq ↦ hdisj.ne_of_mem hx₀ hy₀ hEq
  have hsep : ∀ x ∈ K₁, ∀ y ∈ K₂, r₀ ≤ dist x y := fun x hx y hy ↦
    isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩
  obtain ⟨q, hqK₂⟩ := (hK₂_eq.symm ▸ hSv : K₂.Nonempty)
  have hμK₁_pos : 0 < μ K₁ := by
    obtain ⟨x₁, hx₁S, hx₁u⟩ := hSu
    have hdiff0 : μ (u \ K₁) = 0 := measure_mono_null (t := Sᶜ)
      (fun z hz hzS ↦ hz.2 (hK₁_eq.symm ▸ ⟨hzS, hz.1⟩)) Measure.measure_compl_support
    have hle : μ u ≤ μ K₁ + μ (u \ K₁) := (measure_mono fun z hz ↦
      if hzK : z ∈ K₁ then Or.inl hzK else Or.inr ⟨hz, hzK⟩).trans (measure_union_le _ _)
    rw [hdiff0, add_zero] at hle
    exact (measure_pos_of_mem_support hx₁S hu hx₁u).trans_le hle
  obtain ⟨R, hR⟩ := hK₁.isBounded.subset_closedBall q
  let U := ⋃ x ∈ K₁, Metric.ball x r₀
  exact false_of_isolated_subset (F := U) hh0 hh_mono hω_mono hω_pos hmod hK₁.isClosed.measurableSet
    (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).measurableSet
    (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self hr₀⟩) hμK₁_pos
    (measure_mono_null (t := Sᶜ) (fun z hz hzS ↦ by
      have hzK₂ : z ∈ K₂ := (hSuv hzS).elim (fun hzu ↦ absurd (hK₁_eq.symm ▸ ⟨hzS, hzu⟩) hz.2)
        (fun hzv ↦ hK₂_eq.symm ▸ ⟨hzS, hzv⟩)
      obtain ⟨x, hxK₁, hzx⟩ := mem_iUnion₂.mp hz.1
      rw [Metric.mem_ball, dist_comm] at hzx; exact not_lt_of_ge (hsep x hxK₁ z hzK₂) hzx)
      Measure.measure_compl_support)
    hqK₂.1
    (fun hm ↦ let ⟨x, hxK₁, hqx⟩ := mem_iUnion₂.mp hm
      not_lt_of_ge (hsep x hxK₁ q hqK₂) (dist_comm q x ▸ Metric.mem_ball.mp hqx))
    hr₀
    (fun x hx y hyU ↦ by
      have hynot : y ∉ Metric.ball x r₀ := fun hm ↦ hyU (mem_iUnion₂.mpr ⟨x, hx, hm⟩)
      rw [Metric.mem_ball, not_lt, dist_comm] at hynot; exact hynot)
    (le_max_right R 0) (fun x hx ↦ (Metric.mem_closedBall.mp (hR hx)).trans (le_max_left R 0))

end PerturbationHelpers

section NecessityAndEquivalence

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

private lemma isCompact_support_of_modulus {μ : Measure X} [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (hh0 : h 0 = 0) (hh_mono : MonotoneOn h (Ici 0)) {ω : ℝ → ℝ}
    (hω_mono : MonotoneOn ω (Ici 0)) (hω_pos : ∀ t > 0, 0 < ω t)
    (hmod : ∀ ν : Measure X, IsProbabilityMeasure ν → ν.support ⊆ μ.support →
      TauCeti.wassersteinEDist ∞ μ ν < ⊤ →
      ENNReal.ofReal (ω (TauCeti.wassersteinEDist ∞ μ ν).toReal) ≤
        TauCeti.transportCost (fun z ↦ ENNReal.ofReal (h (dist z.1 z.2))) μ ν) :
    IsCompact μ.support := by
  classical
  set S := μ.support
  by_contra hnotK
  have hnotTB : ¬ TotallyBounded S := fun hTB ↦
    hnotK (isCompact_iff_totallyBounded_isComplete.mpr ⟨hTB, Measure.isClosed_support.isComplete⟩)
  rw [Metric.totallyBounded_iff] at hnotTB; push Not at hnotTB
  obtain ⟨ε₀, hε₀, huncov⟩ := hnotTB
  let ε := ε₀ / 4
  have hε : 0 < ε := by positivity
  have hex_outside : ∀ t : Finset X, ∃ z ∈ S, ∀ y ∈ t, 4 * ε ≤ dist z y := fun t ↦ by
    obtain ⟨z, hzS, hznot⟩ := not_subset.mp (huncov t t.finite_toSet)
    refine ⟨z, hzS, fun y hy ↦ ?_⟩
    have hynot : z ∉ Metric.ball y ε₀ := fun hm ↦ hznot (mem_iUnion₂.mpr ⟨y, hy, hm⟩)
    rw [Metric.mem_ball, not_lt] at hynot; dsimp only [ε]; linarith
  let pts : ℕ → Finset X := Nat.rec ∅ fun _ s ↦ insert (hex_outside s).choose s
  let xseq : ℕ → X := fun n ↦ (hex_outside (pts n)).choose
  have hmem_pts : ∀ m n, m < n → xseq m ∈ pts n := by
    intro m n hmn; induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
      · exact Finset.mem_insert_of_mem (ih hlt)
      · exact Finset.mem_insert_self _ _
  have hxS : ∀ n, xseq n ∈ S := fun n ↦ (hex_outside (pts n)).choose_spec.1
  have hx_sep : ∀ m n, m ≠ n → 4 * ε ≤ dist (xseq m) (xseq n) := fun m n hmn ↦
    (lt_or_gt_of_ne hmn).elim
      (fun hlt ↦ dist_comm (xseq n) (xseq m) ▸
        (hex_outside (pts n)).choose_spec.2 _ (hmem_pts m n hlt))
      (fun hgt ↦ (hex_outside (pts m)).choose_spec.2 _ (hmem_pts n m hgt))
  by_cases hann : ∃ n : ℕ, S ∩ (Metric.ball (xseq n) (2 * ε) \ Metric.ball (xseq n) ε) = ∅
  · obtain ⟨n, hn_empty⟩ := hann
    exact false_of_isolated_subset hh0 hh_mono hω_mono hω_pos hmod
      Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet
      (Metric.ball_subset_ball (by linarith))
      (measure_pos_of_mem_support (hxS n) Metric.isOpen_ball (Metric.mem_ball_self hε))
      (measure_mono_null (t := Sᶜ) (fun z hz hzS ↦
        eq_empty_iff_forall_notMem.mp hn_empty z ⟨hzS, hz.1, hz.2⟩) Measure.measure_compl_support)
      (hxS (n + 1)) (by rw [Metric.mem_ball]; linarith [hx_sep (n + 1) n (Nat.succ_ne_self n)]) hε
      (fun x hx y hy ↦ by
        rw [Metric.mem_ball] at hx hy; push Not at hy
        linarith [dist_triangle y x (xseq n), dist_comm x y])
      (by positivity : 0 ≤ ε + dist (xseq n) (xseq (n + 1)))
      (fun x hx ↦ by
        rw [Metric.mem_ball] at hx
        linarith [dist_triangle x (xseq n) (xseq (n + 1)), dist_comm x (xseq n)])
  · push Not at hann
    have hω2 : 0 < ω (ε / 2) := hω_pos (ε / 2) (half_pos hε)
    have h3ε : (3 * ε : ℝ) ∈ Ici 0 := by change 0 ≤ 3 * ε; positivity
    have hh30 : 0 ≤ h (3 * ε) := hh0 ▸ hh_mono (le_rfl : (0 : ℝ) ∈ Ici 0) h3ε h3ε
    let δ₀ := (ω (ε / 2) / 2) / (h (3 * ε) + 1)
    have hδ₀ : 0 < δ₀ := by positivity
    obtain ⟨K, hK_gt⟩ := exists_nat_gt (1 / δ₀)
    have hex_small : ∃ n ∈ Finset.range K, μ.real (Metric.ball (xseq n) ε) < δ₀ := by
      by_contra! hge
      have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint
          (fun n ↦ Metric.ball (xseq n) ε) := fun m _ n _ hmn ↦
        Set.disjoint_left.mpr fun z hzm hzn ↦ by
          rw [Metric.mem_ball] at hzm hzn
          linarith [hx_sep m n hmn, dist_triangle (xseq m) z (xseq n), dist_comm z (xseq m)]
      have hsum_le : ∑ n ∈ Finset.range K, μ.real (Metric.ball (xseq n) ε) ≤ 1 := by
        have h1 : ∑ n ∈ Finset.range K, μ.real (Metric.ball (xseq n) ε) =
            μ.real (⋃ n ∈ Finset.range K, Metric.ball (xseq n) ε) := by
          symm; simp_rw [measureReal_def]
          rw [measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet,
            ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
        exact h1.trans_le ((measureReal_mono (subset_univ _)).trans_eq (by simp))
      linarith [(Finset.sum_le_sum hge : ∑ _ ∈ Finset.range K, δ₀ ≤ _),
        show (K : ℝ) * δ₀ = ∑ _ ∈ Finset.range K, δ₀ by simp, (div_lt_iff₀ hδ₀).mp hK_gt]
    obtain ⟨n, -, hn_lt⟩ := hex_small
    obtain ⟨y, hyS, hy2, hy1⟩ := hann n
    let A := Metric.ball (xseq n) ε
    have hAD : ∀ x ∈ A, dist x y ≤ 3 * ε := fun x hx ↦ by
      rw [Metric.mem_ball] at hx hy2; linarith [dist_triangle x (xseq n) y, dist_comm y (xseq n)]
    obtain ⟨hν_prob, hν_supp, hW_top, hcost⟩ := local_relocation_perturbation hh0 hh_mono
      Metric.isOpen_ball.measurableSet hyS h3ε hAD zero_le_one le_rfl
    have hW_ge : ENNReal.ofReal (ε / 2) ≤ TauCeti.wassersteinEDist ∞ μ
        (μ.restrict Aᶜ + ENNReal.ofReal (1 - 1) • μ.restrict A +
          (ENNReal.ofReal 1 • μ.restrict A) univ • Measure.dirac y) := by
      refine le_wassersteinEDist_top_of_measure_lt (Metric.ball (xseq n) (ε / 2)) A
        Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet ?_ ?_
      · intro z₁ hz₁ z₂ hz₂; rw [Metric.mem_ball] at hz₁
        linarith [not_lt.mp (Metric.mem_ball.not.mp hz₂), dist_triangle z₂ z₁ (xseq n),
          dist_comm z₁ z₂]
      · have hdir0 : Measure.dirac y A = 0 := by
          rw [Measure.dirac_apply' y Metric.isOpen_ball.measurableSet]; simp [hy1]
        have hAc0 : (μ.restrict Aᶜ) A = 0 := by
          rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_compl_self,
            measure_empty]
        simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, sub_self,
          ENNReal.ofReal_zero, zero_mul, add_zero, hAc0, hdir0, mul_zero]
        exact measure_pos_of_mem_support (hxS n) Metric.isOpen_ball
          (Metric.mem_ball_self (half_pos hε))
    have hc_lt : 1 * μ.real A * h (3 * ε) < ω (ε / 2) := by
      have h1 : 1 * μ.real A * h (3 * ε) ≤ ω (ε / 2) / 2 := calc
        1 * μ.real A * h (3 * ε) ≤ μ.real A * (h (3 * ε) + 1) := by
          have : 0 ≤ μ.real A := measureReal_nonneg
          nlinarith
        _ ≤ δ₀ * (h (3 * ε) + 1) := mul_le_mul_of_nonneg_right hn_lt.le (by positivity)
        _ = ω (ε / 2) / 2 := div_mul_cancel₀ _ (by positivity)
      linarith
    exact false_of_perturbation_bound hω_mono (half_pos hε) (by positivity) hc_lt
      (hW_top.trans_lt ENNReal.ofReal_lt_top) hW_ge
      (hmod _ hν_prob hν_supp (hW_top.trans_lt ENNReal.ofReal_lt_top)) hcost

/-- **Jylhä–Rajala theorem (threshold form).** On a complete second-countable metric Borel space,
for a probability measure `μ` and a non-decreasing profile `h : ℝ → ℝ` with `h 0 = 0` and
`0 < h t` for all `t > 0`, a positive non-decreasing attractive reverse modulus exists over all
probability measures `ν` supported in `μ.support` if and only if `μ.support` is compact and
connected. -/
theorem exists_attractive_reverse_modulus_iff_isCompact_and_isConnected
    (μ : Measure X) [IsProbabilityMeasure μ] {h : ℝ → ℝ} (hh0 : h 0 = 0)
    (hh_mono : MonotoneOn h (Ici 0)) (hh_pos : ∀ t > 0, 0 < h t) :
    (∃ ω : ℝ → ℝ, MonotoneOn ω (Ici 0) ∧ (∀ t > 0, 0 < ω t) ∧
      ∀ ν : Measure X, IsProbabilityMeasure ν → ν.support ⊆ μ.support →
        ∀ t ≥ 0, ENNReal.ofReal t ≤ TauCeti.wassersteinEDist ∞ μ ν →
          ENNReal.ofReal (ω t) ≤
            TauCeti.transportCost (fun z ↦ ENNReal.ofReal (h (dist z.1 z.2))) μ ν) ↔
      IsCompact μ.support ∧ IsConnected μ.support := by
  constructor
  · rintro ⟨ω, hω_mono, hω_pos, hmod⟩
    have hmod' := fun (ν : Measure X) (hν : IsProbabilityMeasure ν) (hs : ν.support ⊆ μ.support)
      (hfin : TauCeti.wassersteinEDist ∞ μ ν < ⊤) ↦
        hmod ν hν hs _ ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hfin.ne).le
    have hK := isCompact_support_of_modulus hh0 hh_mono hω_mono hω_pos hmod'
    exact ⟨hK, isConnected_support_of_isCompact_of_modulus hK hh0 hh_mono hω_mono hω_pos hmod'⟩
  · rintro ⟨hK, hconn⟩
    exact ⟨attractiveModulus μ h, attractiveModulus_mono μ hh0.symm.le hh_mono,
      fun t ht ↦ attractiveModulus_pos hK ht (hh_pos (t / 17) (by positivity)),
      fun ν _ hs t ht htW ↦ attractiveModulus_le_transportCost_of_le_wassersteinEDist_top hK
        hconn hs hh0.symm.le hh_mono ht htW⟩

/-- **Jylhä–Rajala theorem (`toReal` form).** Under `h 0 = 0`, a positive non-decreasing modulus
`ω` certifying `TauCeti.wassersteinEDist ∞ μ ν < ⊤` and
`ENNReal.ofReal (ω (TauCeti.wassersteinEDist ∞ μ ν).toReal) ≤ TauCeti.transportCost (h ∘ dist) μ ν`
for all probability measures `ν` with `ν.support ⊆ μ.support` exists if and only if `μ.support` is
compact and connected. -/
theorem exists_attractive_reverse_modulus_toReal_iff_isCompact_and_isConnected
    (μ : Measure X) [IsProbabilityMeasure μ] {h : ℝ → ℝ} (hh0 : h 0 = 0)
    (hh_mono : MonotoneOn h (Ici 0)) (hh_pos : ∀ t > 0, 0 < h t) :
    (∃ ω : ℝ → ℝ, MonotoneOn ω (Ici 0) ∧ (∀ t > 0, 0 < ω t) ∧
      ∀ ν : Measure X, IsProbabilityMeasure ν → ν.support ⊆ μ.support →
        TauCeti.wassersteinEDist ∞ μ ν < ⊤ ∧
          ENNReal.ofReal (ω (TauCeti.wassersteinEDist ∞ μ ν).toReal) ≤
            TauCeti.transportCost (fun z ↦ ENNReal.ofReal (h (dist z.1 z.2))) μ ν) ↔
      IsCompact μ.support ∧ IsConnected μ.support := by
  constructor
  · rintro ⟨ω, hω_mono, hω_pos, hmod⟩
    have hK := isCompact_support_of_modulus hh0 hh_mono hω_mono hω_pos
      fun ν hν hs _ ↦ (hmod ν hν hs).2
    exact ⟨hK, isConnected_support_of_isCompact_of_modulus hK hh0 hh_mono hω_mono hω_pos
      fun ν hν hs _ ↦ (hmod ν hν hs).2⟩
  · rintro ⟨hK, hconn⟩
    exact ⟨attractiveModulus μ h, attractiveModulus_mono μ hh0.symm.le hh_mono,
      fun t ht ↦ attractiveModulus_pos hK ht (hh_pos (t / 17) (by positivity)),
      fun ν hν hs ↦ ⟨wassersteinEDist_top_lt_top_of_isCompact_support hK hs,
        attractiveModulus_le_transportCost_of_isCompact_isConnected hK hconn hs
          hh0.symm.le hh_mono⟩⟩

end NecessityAndEquivalence

/-! ### 4. Sharpness of `h 0 = 0` and Concrete Compact Connected Witness on `ℝ` -/

section Witnesses

/-- **Sharpness of `h 0 = 0` in the Jylhä–Rajala necessity direction.** For the disconnected
two-point probability measure `μ = (1 / 2) • δ_0 + (1 / 2) • δ_2` on `ℝ` and the constant profile
`h ≡ 1` (violating only `h 0 = 0`), `¬ IsConnected μ.support` holds while
`ω t = min (max t 0) 1` is a valid positive monotone attractive reverse modulus. -/
theorem exists_attractive_reverse_modulus_twoPoint_const_one :
    let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2
    let h : ℝ → ℝ := fun _ ↦ 1
    IsProbabilityMeasure μ ∧ ¬ IsConnected μ.support ∧
      MonotoneOn h (Ici 0) ∧ (∀ t > 0, 0 < h t) ∧
      ∃ ω : ℝ → ℝ, MonotoneOn ω (Ici 0) ∧ (∀ t > 0, 0 < ω t) ∧
        ∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν.support ⊆ μ.support →
          TauCeti.wassersteinEDist ∞ μ ν < ⊤ ∧
            ENNReal.ofReal (ω (TauCeti.wassersteinEDist ∞ μ ν).toReal) ≤
              TauCeti.transportCost (fun z ↦ ENNReal.ofReal (h (dist z.1 z.2))) μ ν := by
  intro μ h
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, Pi.add_apply, smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hmem_pt : ∀ a : ℝ, a = 0 ∨ a = 2 → a ∈ μ.support := fun a ha ↦
    (Measure.mem_support_iff_forall a).mpr fun U hU ↦
      have hm : a ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
      (by simp : (0 : ℝ≥0∞) < 1 / 2).trans_le (((by
        rcases ha with rfl | rfl <;> simp [μ, Measure.dirac_apply_of_mem hm]) :
          (1 / 2 : ℝ≥0∞) ≤ μ (interior U)).trans (measure_mono interior_subset))
  have hsupp_sub : μ.support ⊆ ({0, 2} : Set ℝ) :=
    Measure.support_subset_of_isClosed ((Set.finite_singleton 2).insert 0).isClosed
      (mem_ae_iff.mpr (by
        have hm := ((Set.finite_singleton (2 : ℝ)).insert 0).isClosed.isOpen_compl.measurableSet
        simp [μ, Measure.dirac_apply' _ hm]))
  have hnot_conn : ¬ IsConnected μ.support := fun hconn ↦ by
    obtain ⟨x, -, hx1, hx2⟩ := hconn.isPreconnected (Iio (1 : ℝ)) (Ioi (1 : ℝ))
      isOpen_Iio isOpen_Ioi
      (fun y hy ↦ (hsupp_sub hy).elim (fun h0 ↦ Or.inl (by norm_num [h0]))
        (fun h2 ↦ Or.inr (by norm_num [Set.mem_singleton_iff.mp h2])))
      ⟨0, hmem_pt 0 (Or.inl rfl), by norm_num⟩ ⟨2, hmem_pt 2 (Or.inr rfl), by norm_num⟩
    linarith [mem_Iio.mp hx1, mem_Ioi.mp hx2]
  have hK : IsCompact μ.support :=
    ((Set.finite_singleton (2 : ℝ)).insert 0).isCompact.of_isClosed_subset
      Measure.isClosed_support hsupp_sub
  refine ⟨hprob, hnot_conn, monotoneOn_const, fun _ _ ↦ zero_lt_one,
    fun t ↦ min (max t 0) 1, fun _ _ _ _ hst ↦ min_le_min_right 1 (max_le_max_right 0 hst),
    fun t ht ↦ lt_min (lt_max_of_lt_left ht) zero_lt_one, fun ν hν hν_supp ↦
      ⟨wassersteinEDist_top_lt_top_of_isCompact_support hK hν_supp, ?_⟩⟩
  rw [show TauCeti.transportCost (fun z : ℝ × ℝ ↦ ENNReal.ofReal (h (dist z.1 z.2))) μ ν = 1 by
    simpa [h] using TauCeti.transportCost_const ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩ 1]
  simp

private lemma support_volume_restrict_Icc {a b : ℝ} (hab : a < b) :
    ((volume : Measure ℝ).restrict (Icc a b)).support = Icc a b := by
  refine Subset.antisymm (Measure.support_restrict_subset.trans
    (inter_subset_left.trans isClosed_Icc.closure_eq.subset)) ?_
  calc Icc a b = closure (Ioo a b) := (closure_Ioo hab.ne).symm
    _ ⊆ ((volume : Measure ℝ).restrict (Icc a b)).support :=
      closure_minimal (by
        calc Ioo a b = interior (Icc a b) ∩ (volume : Measure ℝ).support := by
              rw [interior_Icc, Measure.support_eq_univ, inter_univ]
          _ ⊆ ((volume : Measure ℝ).restrict (Icc a b)).support := Measure.interior_inter_support)
        Measure.isClosed_support

private lemma isProbabilityMeasure_volume_restrict_unitIcc :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- On `Icc (0 : ℝ) 1`, the support ball-mass infimum of restricted Lebesgue measure satisfies
`min t 1 ≤ supportBallInf ((volume : Measure ℝ).restrict (Icc 0 1)) t` for all `t ≥ 0`. -/
theorem min_le_supportBallInf_volume_restrict_unitIcc {t : ℝ} (ht : 0 ≤ t) :
    min t 1 ≤ supportBallInf ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)) t := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_volume_restrict_unitIcc
  have hsupp : μ.support = Icc 0 1 := support_volume_restrict_Icc zero_lt_one
  have : Nonempty μ.support := ⟨⟨0, by rw [hsupp]; exact left_mem_Icc.mpr zero_le_one⟩⟩
  rw [supportBallInf_def]
  refine le_ciInf fun x ↦ ?_
  obtain ⟨hx0, hx1⟩ := hsupp.subset x.2
  let L := max (x.1 - t) 0; let R := min (x.1 + t) 1
  have hsub : Ioo L R ⊆ Metric.ball x.1 t ∩ Icc 0 1 := fun y ⟨hyL, hyR⟩ ↦
    ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_left (x.1 - t) 0], by linarith [min_le_left (x.1 + t) 1]⟩),
      ((le_max_right _ _).trans_lt hyL).le, (hyR.trans_le (min_le_right _ _)).le⟩
  have hlen : min t 1 ≤ R - L := by
    dsimp only [L, R]
    rcases le_total (x.1 - t) 0 with h1 | h1 <;> rcases le_total (x.1 + t) 1 with h2 | h2
    · rw [max_eq_right h1, min_eq_left h2]; exact (min_le_left t 1).trans (by linarith)
    · rw [max_eq_right h1, min_eq_right h2]; exact (min_le_right t 1).trans (by norm_num)
    · rw [max_eq_left h1, min_eq_left h2]; exact (min_le_left t 1).trans (by linarith)
    · rw [max_eq_left h1, min_eq_right h2]; exact (min_le_left t 1).trans (by linarith)
  have hRL0 : 0 ≤ R - L := (le_min ht zero_le_one).trans hlen
  refine hlen.trans ?_
  calc R - L = (volume : Measure ℝ).real (Ioo L R) := by
        simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hRL0]
    _ ≤ (volume : Measure ℝ).real (Metric.ball x.1 t ∩ Icc 0 1) :=
        measureReal_mono hsub (((measure_mono inter_subset_right).trans_lt
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne)
    _ = μ.real (Metric.ball x.1 t) :=
        (measureReal_restrict_apply Metric.isOpen_ball.measurableSet).symm

/-- **Concrete compact connected instantiation on `Icc (0 : ℝ) 1`.** Lebesgue measure restricted to
`Icc 0 1` is a probability measure with compact connected support `Icc 0 1`, and every probability
measure `ν` supported in `Icc 0 1` satisfies both `TauCeti.wassersteinEDist ∞ μ ν < ⊤` and the
explicit attractive reverse transport bound with lower bound
`(1 / 2) * min (W_∞.toReal / 17) 1 * h (W_∞.toReal / 17)`. -/
theorem attractiveModulus_volume_restrict_unitIcc_le_transportCost
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsupp : ν.support ⊆ Icc (0 : ℝ) 1)
    {h : ℝ → ℝ} (hh0 : 0 ≤ h 0) (hh_mono : MonotoneOn h (Ici 0)) :
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
    IsProbabilityMeasure μ ∧ μ.support = Icc 0 1 ∧
      IsCompact μ.support ∧ IsConnected μ.support ∧
      TauCeti.wassersteinEDist ∞ μ ν < ⊤ ∧
      ENNReal.ofReal
          ((1 / 2) * min ((TauCeti.wassersteinEDist ∞ μ ν).toReal / 17) 1 *
            h ((TauCeti.wassersteinEDist ∞ μ ν).toReal / 17)) ≤
        ENNReal.ofReal (attractiveModulus μ h (TauCeti.wassersteinEDist ∞ μ ν).toReal) ∧
      ENNReal.ofReal (attractiveModulus μ h (TauCeti.wassersteinEDist ∞ μ ν).toReal) ≤
        TauCeti.transportCost (fun z ↦ ENNReal.ofReal (h (dist z.1 z.2))) μ ν := by
  intro μ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_volume_restrict_unitIcc
  have hμ_supp : μ.support = Icc 0 1 := support_volume_restrict_Icc zero_lt_one
  have hK : IsCompact μ.support := hμ_supp ▸ isCompact_Icc
  have hconn : IsConnected μ.support := hμ_supp ▸ isConnected_Icc zero_le_one
  have hν_sub : ν.support ⊆ μ.support := hμ_supp.symm ▸ hsupp
  set W := (TauCeti.wassersteinEDist ∞ μ ν).toReal
  have hW17 : (W / 17 : ℝ) ∈ Ici 0 := by change 0 ≤ W / 17; positivity
  have hhW : 0 ≤ h (W / 17) := hh0.trans (hh_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hW17 hW17)
  have hmin_le : (1 / 2) * min (W / 17) 1 * h (W / 17) ≤ attractiveModulus μ h W := by
    rw [attractiveModulus_def]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (min_le_supportBallInf_volume_restrict_unitIcc hW17) (by positivity)) hhW
  exact ⟨inferInstance, hμ_supp, hK, hconn,
    wassersteinEDist_top_lt_top_of_isCompact_support hK hν_sub,
    ENNReal.ofReal_le_ofReal hmin_le,
    attractiveModulus_le_transportCost_of_isCompact_isConnected hK hconn hν_sub hh0 hh_mono⟩

end Witnesses

end MeasureTheory
