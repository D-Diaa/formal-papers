module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma

/-!
# Lions's Reverse Hölder Atomic Decomposition and Weighted Brezis–Lieb Lemma

This module establishes the measure-theoretic engine of Lions's (1985) concentration-compactness
principle on compact metric spaces together with the weighted scalar Brezis–Lieb missing-term
lemma:

1. **Borel-set reverse Hölder from continuous test functions**
   (`TauCeti.reverseHolder_measurableSet_of_continuousMap`): finite Borel measures `μ, ν` on a
   compact metric space `X` satisfying `(∫ |φ|^q ∂ν)^(1/q) ≤ C * (∫ |φ|^p ∂μ)^(1/p)` on `C(X, ℝ)`
   (`0 < p`, `0 < q`, `0 ≤ C`) satisfy `(ν A).toReal^(1/q) ≤ C * (μ A).toReal^(1/p)` on all
   Borel measurable sets `A`.
2. **Lions's reverse Hölder atomic decomposition**
   (`TauCeti.lions_reverseHolder_diffusePart_eq_zero`,
   `TauCeti.lions_reverseHolder_eq_sum_dirac`,
   `TauCeti.lions_reverseHolder_atomic_decomp`,
   `TauCeti.lions_reverseHolder_atomic_decomp_of_continuousMap`):
   when `0 < p < q`, compactness and finite ball disjointification force `ν.diffusePart = 0`, so
   `ν = Measure.sum (fun j : ℕ ↦ ENNReal.ofReal (a j) • Measure.dirac (z j))` with nonnegative
   summable weights `a j` satisfying `(a j)^(p/q) ≤ C^p * (μ {z j}).toReal`,
   `∑' j, a j = (ν univ).toReal`, and `∫ x, f x ∂ν = ∑' j, a j * f (z j)` for all `f : C(X, ℝ)`.
3. **Local sharp-constant refinement**
   (`TauCeti.singleton_reverseHolder_of_local_ball`,
   `TauCeti.singleton_reverseHolder_of_local_continuousMap`):
   local reverse Hölder with constant `S + ε` on small balls around `x` yields the sharp
   point-mass bound `(ν {x}).toReal^(1/q) ≤ S * (μ {x}).toReal^(1/p)`.
4. **Scalar and weighted Brezis–Lieb missing-term lemma**
   (`TauCeti.abs_add_rpow_sub_le_weighted`,
   `TauCeti.tendsto_integral_abs_rpow_sub_brezisLieb`,
   `TauCeti.tendsto_integral_mul_abs_rpow_sub_brezisLieb`):
   for `1 ≤ q < ∞`, an `L^q`-bounded sequence `f_k → f` `μ`-a.e., and any bounded measurable
   weight `w : Ω → ℝ`, `∫ w * |f_k|^q ∂μ - ∫ w * |f_k - f|^q ∂μ → ∫ w * |f|^q ∂μ`.
5. **Non-vacuity and sharpness witnesses**
   (`TauCeti.reverseHolder_eq_exponent_not_atomic_witness`,
   `TauCeti.reverseHolder_atomic_dirac_witness`):
   sharpness of `p < q` via Lebesgue measure on `[0, 1]` and an active Dirac witness.

## Main declarations

* `TauCeti.reverseHolder_measurableSet_of_continuousMap`,
  `TauCeti.lions_reverseHolder_diffusePart_eq_zero`,
  `TauCeti.lions_reverseHolder_eq_sum_dirac`,
  `TauCeti.lions_reverseHolder_atomic_decomp`,
  `TauCeti.lions_reverseHolder_atomic_decomp_of_continuousMap`.
* `TauCeti.singleton_reverseHolder_of_local_ball`,
  `TauCeti.singleton_reverseHolder_of_local_continuousMap`.
* `TauCeti.abs_add_rpow_sub_le_weighted`,
  `TauCeti.tendsto_integral_abs_rpow_sub_brezisLieb`,
  `TauCeti.tendsto_integral_mul_abs_rpow_sub_brezisLieb`.
* `TauCeti.reverseHolder_eq_exponent_not_atomic_witness`,
  `TauCeti.reverseHolder_atomic_dirac_witness`.

## Source correspondence

* Lions (1985), *The concentration-compactness principle in the calculus of variations. The limit
  case*, Part 1, Lemma I.1; Brezis–Lieb (1983), *A relation between pointwise convergence of
  functions and convergence of functionals*, Theorem 1.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ### 1. Shared regularity, Urysohn, and shrinking-ball helpers -/

section Helpers

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

private lemma reverseHolder_pow_form {a b p q C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 < q) (hC : 0 ≤ C)
    (h : a ^ (1 / q) ≤ C * b ^ (1 / p)) : a ≤ C ^ q * b ^ (q / p) := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hq.le
  rw [← Real.rpow_mul ha, one_div_mul_cancel hq.ne', Real.rpow_one,
    Real.mul_rpow hC (Real.rpow_nonneg hb _), ← Real.rpow_mul hb, one_div_mul_eq_div] at h1
  exact h1

private lemma reverseHolder_p_over_q_form {a b p q C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hC : 0 ≤ C)
    (h : a ^ (1 / q) ≤ C * b ^ (1 / p)) : a ^ (p / q) ≤ C ^ p * b := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hp.le
  rw [← Real.rpow_mul ha, one_div_mul_eq_div,
    Real.mul_rpow hC (Real.rpow_nonneg hb _), ← Real.rpow_mul hb,
    one_div_mul_cancel hp.ne', Real.rpow_one] at h1
  exact h1

private lemma urysohn_sandwich_reverseHolder [CompactSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p q C : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C) {F U : Set X}
    (hFc : IsClosed F) (hUo : IsOpen U) (hFU : F ⊆ U)
    (hRH : ∀ φ : C(X, ℝ), (∀ x, x ∉ U → φ x = 0) →
      (∫ x, |φ x| ^ q ∂ν) ^ (1 / q) ≤ C * (∫ x, |φ x| ^ p ∂μ) ^ (1 / p)) :
    (ν F).toReal ^ (1 / q) ≤ C * (μ U).toReal ^ (1 / p) := by
  have hdisj : Disjoint Uᶜ F := disjoint_left.2 fun x hxU hxF ↦ hxU (hFU hxF)
  obtain ⟨φ, hφ0, hφ1, hφ_mem⟩ :=
    exists_continuous_zero_one_of_isClosed hUo.isClosed_compl hFc hdisj
  have hφq_int : Integrable (fun x ↦ |φ x| ^ q) ν :=
    (φ.continuous.abs.rpow_const fun _ ↦ Or.inr hq.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hφp_int : Integrable (fun x ↦ |φ x| ^ p) μ :=
    (φ.continuous.abs.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hνF_le : (ν F).toReal ≤ ∫ x, |φ x| ^ q ∂ν := by
    have hind : Integrable (F.indicator fun _ : X ↦ (1 : ℝ)) ν :=
      (integrable_const (1 : ℝ)).indicator hFc.measurableSet
    calc (ν F).toReal = ∫ x, F.indicator (fun _ : X ↦ (1 : ℝ)) x ∂ν := by
            rw [integral_indicator_const _ hFc.measurableSet, smul_eq_mul, mul_one, measureReal_def]
      _ ≤ ∫ x, |φ x| ^ q ∂ν := integral_mono hind hφq_int fun x ↦ by
            by_cases hx : x ∈ F
            · simp [hx, hφ1 hx]
            · simp [hx, Real.rpow_nonneg (abs_nonneg _)]
  have hμU_ge : ∫ x, |φ x| ^ p ∂μ ≤ (μ U).toReal := by
    have hind : Integrable (U.indicator fun _ : X ↦ (1 : ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hUo.measurableSet
    calc ∫ x, |φ x| ^ p ∂μ ≤ ∫ x, U.indicator (fun _ : X ↦ (1 : ℝ)) x ∂μ :=
            integral_mono hφp_int hind fun x ↦ by
              by_cases hx : x ∈ U
              · simp only [Set.indicator_of_mem hx, abs_of_nonneg (hφ_mem x).1]
                exact Real.rpow_le_one (hφ_mem x).1 (hφ_mem x).2 hp.le
              · have hx' : x ∈ Uᶜ := hx
                simp [hx, hφ0 hx', Real.zero_rpow hp.ne']
      _ = (μ U).toReal := by
            rw [integral_indicator_const _ hUo.measurableSet, smul_eq_mul, mul_one, measureReal_def]
  have hInt_nonneg_μ : 0 ≤ ∫ x, |φ x| ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  calc (ν F).toReal ^ (1 / q)
      ≤ (∫ x, |φ x| ^ q ∂ν) ^ (1 / q) :=
          Real.rpow_le_rpow ENNReal.toReal_nonneg hνF_le (by positivity)
    _ ≤ C * (∫ x, |φ x| ^ p ∂μ) ^ (1 / p) := hRH φ fun x hx ↦ hφ0 hx
    _ ≤ C * (μ U).toReal ^ (1 / p) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hInt_nonneg_μ hμU_ge (by positivity)) hC

private lemma tendsto_measure_ball_toReal (μ : Measure X) [IsFiniteMeasure μ] (x : X) :
    Tendsto (fun n : ℕ ↦ (μ (Metric.ball x (1 / ((n : ℝ) + 1)))).toReal)
      atTop (𝓝 (μ {x}).toReal) := by
  have hInter : (⋂ n : ℕ, Metric.ball x (1 / ((n : ℝ) + 1))) = {x} := by
    ext y
    simp only [mem_iInter, Metric.mem_ball, mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun h n ↦ by rw [h, dist_self]; positivity⟩
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
    exact not_lt_of_ge hn.le (hy n)
  have hanti : Antitone (fun n : ℕ ↦ Metric.ball x (1 / ((n : ℝ) + 1))) := fun m n hmn ↦
    Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have ht := tendsto_measure_iInter_atTop
    (fun n ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
  rw [hInter] at ht
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp ht

end Helpers

/-! ### 2. Borel-set reverse Hölder and Lions's atomic decomposition -/

section ReverseHolderAtomic

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- If two finite Borel measures `μ, ν` on a compact metric space `X` satisfy the reverse Hölder
inequality `(∫ x, |φ x| ^ q ∂ν) ^ (1 / q) ≤ C * (∫ x, |φ x| ^ p ∂μ) ^ (1 / p)` for every
continuous function `φ : C(X, ℝ)` (`0 < p`, `0 < q`, `0 ≤ C`), then the same inequality holds for
every Borel measurable set `A`. -/
theorem reverseHolder_measurableSet_of_continuousMap {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p q C : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hC : 0 ≤ C)
    (hRH : ∀ φ : C(X, ℝ),
      (∫ x, |φ x| ^ q ∂ν) ^ (1 / q) ≤ C * (∫ x, |φ x| ^ p ∂μ) ^ (1 / p))
    {A : Set X} (hA : MeasurableSet A) :
    (ν A).toReal ^ (1 / q) ≤ C * (μ A).toReal ^ (1 / p) := by
  have : μ.WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure μ
  have : ν.WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure ν
  have hstep : ∀ δ : ℝ, 0 < δ →
      max ((ν A).toReal - δ) 0 ^ (1 / q) ≤ C * ((μ A).toReal + δ) ^ (1 / p) := by
    intro δ hδ
    have hδ_ne : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
    obtain ⟨F, hFA, hFc, hνF⟩ := hA.exists_isClosed_lt_add (measure_ne_top ν A) hδ_ne
    obtain ⟨U, hAU, hUo, hμU⟩ := A.exists_isOpen_lt_add (measure_ne_top μ A) hδ_ne
    have hν_sub_le : max ((ν A).toReal - δ) 0 ≤ (ν F).toReal := by
      refine max_le ?_ ENNReal.toReal_nonneg
      have h1 := (ENNReal.toReal_lt_toReal (measure_ne_top ν A)
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν F, ENNReal.ofReal_ne_top⟩)).mpr hνF
      rw [ENNReal.toReal_add (measure_ne_top ν F) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hδ.le] at h1
      linarith
    have hμ_le_add : (μ U).toReal ≤ (μ A).toReal + δ := by
      have h1 := (ENNReal.toReal_lt_toReal (measure_ne_top μ U)
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, ENNReal.ofReal_ne_top⟩)).mpr hμU
      rw [ENNReal.toReal_add (measure_ne_top μ A) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hδ.le] at h1
      exact h1.le
    calc max ((ν A).toReal - δ) 0 ^ (1 / q)
        ≤ (ν F).toReal ^ (1 / q) := Real.rpow_le_rpow (le_max_right _ _) hν_sub_le (by positivity)
      _ ≤ C * (μ U).toReal ^ (1 / p) :=
            urysohn_sandwich_reverseHolder hp hq hC hFc hUo (hFA.trans hAU) fun φ _ ↦ hRH φ
      _ ≤ C * ((μ A).toReal + δ) ^ (1 / p) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow ENNReal.toReal_nonneg hμ_le_add (by positivity)) hC
  have hLHS : Tendsto (fun δ : ℝ ↦ max ((ν A).toReal - δ) 0 ^ (1 / q))
      (𝓝[>] 0) (𝓝 ((ν A).toReal ^ (1 / q))) := by
    have hcont : Continuous (fun δ : ℝ ↦ max ((ν A).toReal - δ) 0 ^ (1 / q)) :=
      ((continuous_const.sub continuous_id).max continuous_const).rpow_const fun _ ↦
        Or.inr (by positivity)
    have h0 : max ((ν A).toReal - (0 : ℝ)) 0 ^ (1 / q) = (ν A).toReal ^ (1 / q) := by simp
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hRHS : Tendsto (fun δ : ℝ ↦ C * ((μ A).toReal + δ) ^ (1 / p))
      (𝓝[>] 0) (𝓝 (C * (μ A).toReal ^ (1 / p))) := by
    have hcont : Continuous (fun δ : ℝ ↦ C * ((μ A).toReal + δ) ^ (1 / p)) :=
      continuous_const.mul ((continuous_const.add continuous_id).rpow_const fun _ ↦
        Or.inr (by positivity))
    have h0 : C * ((μ A).toReal + (0 : ℝ)) ^ (1 / p) = C * (μ A).toReal ^ (1 / p) := by simp
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hLHS hRHS (eventually_nhdsWithin_of_forall hstep)

/-- **Lions's reverse Hölder vanishing of the diffuse part**:
if two finite Borel measures `μ, ν` on a compact metric space `X` satisfy
`(ν A).toReal ^ (1 / q) ≤ C * (μ A).toReal ^ (1 / p)` for every Borel measurable set `A` with
`0 < p < q` and `0 ≤ C`, then the diffuse part `ν.diffusePart` is the zero measure. -/
theorem lions_reverseHolder_diffusePart_eq_zero {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p q C : ℝ}
    (hp : 0 < p) (hpq : p < q) (hC : 0 ≤ C)
    (hRH : ∀ A : Set X, MeasurableSet A →
      (ν A).toReal ^ (1 / q) ≤ C * (μ A).toReal ^ (1 / p)) :
    ν.diffusePart = 0 := by
  have hq : 0 < q := hp.trans hpq
  have hexp_pos : 0 < q / p - 1 := by linarith [(one_lt_div hp).mpr hpq]
  set B : Set X := μ.positiveSingletons
  have hB_meas : MeasurableSet B := Measure.measurableSet_positiveSingletons μ
  set μc : Measure X := μ.diffusePart
  set νc : Measure X := ν.restrict Bᶜ
  have hνc_zero : νc univ = 0 := by
    have h_univ_le : ∀ ε : ℝ, 0 < ε →
        (νc univ).toReal ≤ C ^ q * ε ^ (q / p - 1) * (μc univ).toReal := by
      intro ε hε
      have hball : ∀ x : X, ∃ r : ℝ, 0 < r ∧ (μc (Metric.ball x r)).toReal < ε := by
        intro x
        have ht := tendsto_measure_ball_toReal μc x
        rw [Measure.diffusePart_apply_singleton μ x, ENNReal.toReal_zero] at ht
        obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp ht ε hε
        refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
        have hdist := hn n le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hdist
      choose r hr_pos hr_lt using hball
      obtain ⟨t, ht_cover⟩ := isCompact_univ.elim_finite_subcover
        (fun x : X ↦ Metric.ball x (r x)) (fun _ ↦ Metric.isOpen_ball)
        (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hr_pos x)⟩)
      classical
      let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
      let U : Fin t.card → Set X := fun i ↦ Metric.ball (e i : X) (r (e i : X))
      let E : Fin t.card → Set X := disjointed U
      have hE_meas : ∀ i, MeasurableSet (E i) := fun _ ↦
        disjointedRec (fun _ _ h ↦ h.diff Metric.isOpen_ball.measurableSet)
          Metric.isOpen_ball.measurableSet
      have hE_disj : Pairwise (Function.onFun Disjoint E) := disjoint_disjointed U
      have hE_union : (⋃ i, E i) = univ := by
        rw [iUnion_disjointed]
        ext y
        simp only [mem_iUnion, mem_univ, iff_true]
        obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht_cover (mem_univ y))
        exact ⟨e.symm ⟨x, hxt⟩, by simpa [U] using hyx⟩
      have hνc_sum : (νc univ).toReal = ∑ i : Fin t.card, (νc (E i)).toReal := by
        rw [← hE_union, measure_iUnion hE_disj hE_meas,
          tsum_fintype, ENNReal.toReal_sum fun i _ ↦ measure_ne_top νc _]
      have hμc_sum : (μc univ).toReal = ∑ i : Fin t.card, (μc (E i)).toReal := by
        rw [← hE_union, measure_iUnion hE_disj hE_meas,
          tsum_fintype, ENNReal.toReal_sum fun i _ ↦ measure_ne_top μc _]
      have hterm : ∀ i : Fin t.card,
          (νc (E i)).toReal ≤ C ^ q * ε ^ (q / p - 1) * (μc (E i)).toReal := by
        intro i
        have hbound := reverseHolder_pow_form ENNReal.toReal_nonneg ENNReal.toReal_nonneg hq hC
          (hRH (E i ∩ Bᶜ) ((hE_meas i).inter hB_meas.compl))
        rw [← Measure.restrict_apply (hE_meas i), ← Measure.diffusePart_apply μ (E i) (hE_meas i)]
          at hbound
        have hμc_lt : (μc (E i)).toReal ≤ ε :=
          ((ENNReal.toReal_le_toReal (measure_ne_top μc _) (measure_ne_top μc _)).mpr
            (measure_mono (disjointed_le U i))).trans (hr_lt (e i : X)).le
        have hsplit : (μc (E i)).toReal ^ (q / p) =
            (μc (E i)).toReal ^ (q / p - 1) * (μc (E i)).toReal := by
          by_cases h0 : (μc (E i)).toReal = 0
          · rw [h0, Real.zero_rpow (by positivity : q / p ≠ 0), mul_zero]
          · have hpos : 0 < (μc (E i)).toReal :=
              lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
            rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
        calc (νc (E i)).toReal ≤ C ^ q * (μc (E i)).toReal ^ (q / p) := hbound
          _ = C ^ q * ((μc (E i)).toReal ^ (q / p - 1) * (μc (E i)).toReal) := by rw [hsplit]
          _ ≤ C ^ q * (ε ^ (q / p - 1) * (μc (E i)).toReal) := by gcongr
          _ = C ^ q * ε ^ (q / p - 1) * (μc (E i)).toReal := by ring
      calc (νc univ).toReal = ∑ i : Fin t.card, (νc (E i)).toReal := hνc_sum
        _ ≤ ∑ i : Fin t.card, (C ^ q * ε ^ (q / p - 1) * (μc (E i)).toReal) :=
              Finset.sum_le_sum fun i _ ↦ hterm i
        _ = C ^ q * ε ^ (q / p - 1) * (μc univ).toReal := by rw [← Finset.mul_sum, ← hμc_sum]
    have h_toReal_zero : (νc univ).toReal = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      have hRHS : Tendsto (fun ε : ℝ ↦ C ^ q * ε ^ (q / p - 1) * (μc univ).toReal)
          (𝓝[>] 0) (𝓝 0) := by
        have hcont : Continuous (fun ε : ℝ ↦ C ^ q * ε ^ (q / p - 1) * (μc univ).toReal) :=
          (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hexp_pos.le)).mul
            continuous_const
        have h0 : C ^ q * (0 : ℝ) ^ (q / p - 1) * (μc univ).toReal = 0 := by
          rw [Real.zero_rpow hexp_pos.ne', mul_zero, zero_mul]
        have ht : Tendsto (fun ε : ℝ ↦ C ^ q * ε ^ (q / p - 1) * (μc univ).toReal)
            (𝓝[>] 0) (𝓝 (C ^ q * (0 : ℝ) ^ (q / p - 1) * (μc univ).toReal)) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rwa [h0] at ht
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hRHS
        (eventually_nhdsWithin_of_forall h_univ_le)
    exact (ENNReal.toReal_eq_zero_iff (νc univ)).mp h_toReal_zero |>.resolve_right
      (measure_ne_top νc _)
  have hcompl_zero : ν Bᶜ = 0 := by rwa [Measure.restrict_apply_univ] at hνc_zero
  have hdiff_univ : ν.diffusePart univ = 0 := by
    rw [Measure.diffusePart_apply ν univ MeasurableSet.univ, univ_inter]
    have hsplit : (ν.positiveSingletons)ᶜ =
        ((ν.positiveSingletons)ᶜ ∩ B) ∪ ((ν.positiveSingletons)ᶜ ∩ Bᶜ) := by
      ext x; by_cases hx : x ∈ B <;> simp
    have h1 : ν ((ν.positiveSingletons)ᶜ ∩ B) = 0 := by
      have hcnt : ((ν.positiveSingletons)ᶜ ∩ B).Countable :=
        (Measure.countable_positiveSingletons μ).mono inter_subset_right
      have hU : (⋃ x ∈ (ν.positiveSingletons)ᶜ ∩ B, ({x} : Set X)) =
          (ν.positiveSingletons)ᶜ ∩ B := by ext y; simp
      rw [← hU]
      exact (measure_biUnion_null_iff hcnt).mpr fun x hx ↦ by
        simpa [Measure.mem_positiveSingletons_iff] using hx.1
    rw [hsplit]
    exact measure_union_null h1 (measure_mono_null inter_subset_right hcompl_zero)
  exact Measure.measure_univ_eq_zero.mp hdiff_univ

/-- Under the hypotheses of Lions's reverse Hölder lemma (`0 < p < q`), the finite Borel measure
`ν` equals its atomic part, i.e. the sum of point masses over its countable set
`ν.positiveSingletons`. -/
theorem lions_reverseHolder_eq_sum_dirac {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p q C : ℝ}
    (hp : 0 < p) (hpq : p < q) (hC : 0 ≤ C)
    (hRH : ∀ A : Set X, MeasurableSet A →
      (ν A).toReal ^ (1 / q) ≤ C * (μ A).toReal ^ (1 / p)) :
    ν = Measure.sum fun x : ν.positiveSingletons ↦ ν {(x : X)} • Measure.dirac (x : X) := by
  have hadd := Measure.atomicPart_add_diffusePart ν
  rw [lions_reverseHolder_diffusePart_eq_zero hp hpq hC hRH, add_zero] at hadd
  calc ν = ν.atomicPart := hadd.symm
    _ = Measure.sum fun x : ν.positiveSingletons ↦ ν {(x : X)} • Measure.dirac (x : X) :=
          Measure.atomicPart_eq_sum_dirac ν

/-- **Lions's reverse Hölder atomic decomposition (Borel-set form)**:
if finite Borel measures `μ, ν` on a compact metric space `X` satisfy
`(ν A).toReal ^ (1 / q) ≤ C * (μ A).toReal ^ (1 / p)` for every Borel measurable set `A` with
`0 < p < q` and `0 ≤ C`, and `X` is nonempty, then there exist sequences `z : ℕ → X` and
`a : ℕ → ℝ` such that:
* `∀ j, 0 ≤ a j` and `Summable a`,
* distinct positive-weight indices have distinct atoms (`i ≠ j → 0 < a i → 0 < a j → z i ≠ z j`),
* `ν = Measure.sum (fun j : ℕ ↦ ENNReal.ofReal (a j) • Measure.dirac (z j))`,
* `∑' j, a j = (ν univ).toReal`,
* `∀ f : C(X, ℝ), ∫ x, f x ∂ν = ∑' j, a j * f (z j)`,
* `∀ j, a j ^ (p / q) ≤ C ^ p * (μ {z j}).toReal` and
  `a j ^ (1 / q) ≤ C * (μ {z j}).toReal ^ (1 / p)`. -/
theorem lions_reverseHolder_atomic_decomp [Nonempty X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p q C : ℝ}
    (hp : 0 < p) (hpq : p < q) (hC : 0 ≤ C)
    (hRH : ∀ A : Set X, MeasurableSet A →
      (ν A).toReal ^ (1 / q) ≤ C * (μ A).toReal ^ (1 / p)) :
    ∃ (z : ℕ → X) (a : ℕ → ℝ),
      (∀ j, 0 ≤ a j) ∧
      Summable a ∧
      (∀ i j, i ≠ j → 0 < a i → 0 < a j → z i ≠ z j) ∧
      ν = Measure.sum (fun j : ℕ ↦ ENNReal.ofReal (a j) • Measure.dirac (z j)) ∧
      (∑' j, a j) = (ν univ).toReal ∧
      (∀ f : C(X, ℝ), ∫ x, f x ∂ν = ∑' j, a j * f (z j)) ∧
      (∀ j, a j ^ (p / q) ≤ C ^ p * (μ {z j}).toReal) ∧
      (∀ j, a j ^ (1 / q) ≤ C * (μ {z j}).toReal ^ (1 / p)) := by
  have hq : 0 < q := hp.trans hpq
  have hν_eq := lions_reverseHolder_eq_sum_dirac hp hpq hC hRH
  have : Countable ν.positiveSingletons := (Measure.countable_positiveSingletons ν).to_subtype
  obtain ⟨e, he_inj⟩ := exists_injective_nat ν.positiveSingletons
  classical
  let x₀ : X := Classical.arbitrary X
  let g : ℕ → Option ν.positiveSingletons := fun n ↦
    if h : ∃ y : ν.positiveSingletons, e y = n then some h.choose else none
  let z : ℕ → X := fun n ↦ match g n with | some y => (y : X) | none => x₀
  let a : ℕ → ℝ := fun n ↦ match g n with | some y => (ν {(y : X)}).toReal | none => 0
  have ha_nonneg : ∀ j, 0 ≤ a j := fun j ↦ by dsimp [a]; cases g j <;> simp [ENNReal.toReal_nonneg]
  have hν_sum : ν = Measure.sum (fun j : ℕ ↦ ENNReal.ofReal (a j) • Measure.dirac (z j)) := by
    rw [hν_eq]
    ext s hs
    rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
    let f₁ : ν.positiveSingletons → ℝ≥0∞ := fun y ↦ (ν {(y : X)} • Measure.dirac (y : X)) s
    let f₂ : ℕ → ℝ≥0∞ := fun n ↦ (ENNReal.ofReal (a n) • Measure.dirac (z n)) s
    change (∑' y : ν.positiveSingletons, f₁ y) = ∑' n : ℕ, f₂ n
    have hcomp : ∀ y : ν.positiveSingletons, f₂ (e y) = f₁ y := by
      intro y
      have hge : g (e y) = some y := by
        dsimp [g]
        split_ifs with h
        · exact congrArg some (he_inj h.choose_spec)
        · exact absurd ⟨y, rfl⟩ h
      dsimp [f₁, f₂, a, z]
      rw [hge, ENNReal.ofReal_toReal (measure_ne_top ν _)]
    have hzero : ∀ n : ℕ, n ∉ Set.range e → f₂ n = 0 := by
      intro n hn
      have hgn : g n = none := by
        dsimp [g]
        rw [dite_eq_right]
        exact fun h ↦ absurd h (by rwa [← Set.mem_range])
      dsimp [f₂, a]; rw [hgn]; simp
    refine le_antisymm ?_ ?_
    · calc ∑' y, f₁ y = ∑' y, f₂ (e y) := by congr 1; ext y; exact (hcomp y).symm
        _ ≤ ∑' n, f₂ n := tsum_comp_le_tsum_of_injective he_inj f₂
    · rw [tsum_eq_iSup_sum]
      refine iSup_le fun F ↦ ?_
      let F' : Finset ν.positiveSingletons := F.preimage e (fun x _ y _ hxy ↦ he_inj hxy)
      calc ∑ n ∈ F, f₂ n
          = ∑ n ∈ F.filter (fun n ↦ n ∈ Set.range e), f₂ n := by
              symm
              refine Finset.sum_subset (Finset.filter_subset _ _) fun n hnF hn ↦ ?_
              rw [Finset.mem_filter] at hn
              exact hzero n fun h ↦ hn ⟨hnF, h⟩
        _ = ∑ y ∈ F', f₂ (e y) := by
              symm
              refine Finset.sum_nbij e ?_ (fun _ _ _ _ h ↦ he_inj h) ?_ fun _ _ ↦ rfl
              · intro y hy
                rw [Finset.mem_filter]
                exact ⟨Finset.mem_preimage.mp hy, ⟨y, rfl⟩⟩
              · intro n hn
                rw [Finset.mem_coe, Finset.mem_filter] at hn
                obtain ⟨y, rfl⟩ := hn.2
                exact ⟨y, Finset.mem_coe.mpr (Finset.mem_preimage.mpr hn.1), rfl⟩
        _ = ∑ y ∈ F', f₁ y := Finset.sum_congr rfl fun y _ ↦ hcomp y
        _ ≤ ∑' y, f₁ y := sum_le_tsum F'
  have ha_ofReal : ∀ j, ENNReal.ofReal (a j) ≠ ∞ := fun _ ↦ ENNReal.ofReal_ne_top
  have htsum_ennreal : (∑' j : ℕ, ENNReal.ofReal (a j)) = ν univ := by
    simpa [Measure.sum_apply _ MeasurableSet.univ] using
      (congr_arg (fun m : Measure X ↦ m univ) hν_sum).symm
  have ha_summable : Summable a := by
    have hne : (∑' j : ℕ, ENNReal.ofReal (a j)) ≠ ∞ := by
      rw [htsum_ennreal]; exact measure_ne_top ν univ
    exact (ENNReal.summable_toReal hne).congr fun j ↦ ENNReal.toReal_ofReal (ha_nonneg j)
  have htotal : (∑' j, a j) = (ν univ).toReal := by
    have h1 := ENNReal.ofReal_tsum_of_nonneg ha_nonneg ha_summable
    rw [htsum_ennreal] at h1
    have h2 := congr_arg ENNReal.toReal h1
    rwa [ENNReal.toReal_ofReal (tsum_nonneg ha_nonneg)] at h2
  have hdistinct : ∀ i j, i ≠ j → 0 < a i → 0 < a j → z i ≠ z j := by
    intro i j hij hai haj
    dsimp [a, z] at hai haj ⊢
    cases hgi : g i with
    | none => simp [hgi] at hai
    | some yi =>
      cases hgj : g j with
      | none => simp [hgj] at haj
      | some yj =>
        intro heq
        have hei : e yi = i := by
          dsimp [g] at hgi; split_ifs at hgi with h; cases hgi; exact h.choose_spec
        have hej : e yj = j := by
          dsimp [g] at hgj; split_ifs at hgj with h; cases hgj; exact h.choose_spec
        exact hij (by rw [← hei, ← hej, Subtype.ext heq])
  have hint : ∀ f : C(X, ℝ), ∫ x, f x ∂ν = ∑' j, a j * f (z j) := by
    intro f
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    have hsumm : Summable (fun j : ℕ ↦ (ENNReal.ofReal (a j)).toReal * ‖f (z j)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
        (ha_summable.mul_right (max M 0))
      rw [ENNReal.toReal_ofReal (ha_nonneg j)]
      exact mul_le_mul_of_nonneg_left ((hM (z j) (mem_univ _)).trans (le_max_left _ _))
        (ha_nonneg j)
    rw [hν_sum, integral_sum_dirac_eq_tsum ha_ofReal hsumm]
    congr 1; ext j
    rw [ENNReal.toReal_ofReal (ha_nonneg j), smul_eq_mul]
  have hbound_inv : ∀ j, a j ^ (1 / q) ≤ C * (μ {z j}).toReal ^ (1 / p) := by
    intro j
    dsimp [a, z]
    cases g j with
    | none =>
      simp only
      rw [Real.zero_rpow (by positivity : (1 : ℝ) / q ≠ 0)]
      exact mul_nonneg hC (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    | some y => exact hRH {(y : X)} (measurableSet_singleton (y : X))
  have hbound_pq : ∀ j, a j ^ (p / q) ≤ C ^ p * (μ {z j}).toReal := fun j ↦
    reverseHolder_p_over_q_form (ha_nonneg j) ENNReal.toReal_nonneg hp hC (hbound_inv j)
  exact ⟨z, a, ha_nonneg, ha_summable, hdistinct, hν_sum, htotal, hint, hbound_pq, hbound_inv⟩

/-- **Lions's reverse Hölder atomic decomposition (continuous test-function form)**:
combines `reverseHolder_measurableSet_of_continuousMap` and `lions_reverseHolder_atomic_decomp`
into a single theorem assuming the reverse Hölder inequality only on `C(X, ℝ)`. -/
theorem lions_reverseHolder_atomic_decomp_of_continuousMap [Nonempty X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p q C : ℝ}
    (hp : 0 < p) (hpq : p < q) (hC : 0 ≤ C)
    (hRH : ∀ φ : C(X, ℝ),
      (∫ x, |φ x| ^ q ∂ν) ^ (1 / q) ≤ C * (∫ x, |φ x| ^ p ∂μ) ^ (1 / p)) :
    ∃ (z : ℕ → X) (a : ℕ → ℝ),
      (∀ j, 0 ≤ a j) ∧
      Summable a ∧
      (∀ i j, i ≠ j → 0 < a i → 0 < a j → z i ≠ z j) ∧
      ν = Measure.sum (fun j : ℕ ↦ ENNReal.ofReal (a j) • Measure.dirac (z j)) ∧
      (∑' j, a j) = (ν univ).toReal ∧
      (∀ f : C(X, ℝ), ∫ x, f x ∂ν = ∑' j, a j * f (z j)) ∧
      (∀ j, a j ^ (p / q) ≤ C ^ p * (μ {z j}).toReal) ∧
      (∀ j, a j ^ (1 / q) ≤ C * (μ {z j}).toReal ^ (1 / p)) :=
  lions_reverseHolder_atomic_decomp hp hpq hC fun _ hA ↦
    reverseHolder_measurableSet_of_continuousMap hp (hp.trans hpq) hC hRH hA

end ReverseHolderAtomic

/-! ### 3. Local sharp-constant refinement at singletons -/

section LocalSharpConstant

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Local sharp-constant refinement (ball form)**:
if around a point `x : X` and for every `ε > 0` there exists `r > 0` such that every radius
`0 < ρ ≤ r` satisfies
`(ν (Metric.ball x ρ)).toReal ^ (1 / q) ≤ (S + ε) * (μ (Metric.ball x ρ)).toReal ^ (1 / p)`,
then the singleton `{x}` satisfies the sharp bound
`(ν {x}).toReal ^ (1 / q) ≤ S * (μ {x}).toReal ^ (1 / p)`. -/
theorem singleton_reverseHolder_of_local_ball {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p q S : ℝ}
    (hp : 0 < p) (hq : 0 < q) (x : X)
    (hloc : ∀ ε > 0, ∃ r > 0, ∀ ρ, 0 < ρ → ρ ≤ r →
      (ν (Metric.ball x ρ)).toReal ^ (1 / q) ≤ (S + ε) * (μ (Metric.ball x ρ)).toReal ^ (1 / p)) :
    (ν {x}).toReal ^ (1 / q) ≤ S * (μ {x}).toReal ^ (1 / p) := by
  have ht_ν := tendsto_measure_ball_toReal ν x
  have ht_μ := tendsto_measure_ball_toReal μ x
  have hstep : ∀ ε : ℝ, 0 < ε →
      (ν {x}).toReal ^ (1 / q) ≤ (S + ε) * (μ {x}).toReal ^ (1 / p) := by
    intro ε hε
    obtain ⟨r, hr_pos, hr⟩ := hloc ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr_pos
    have hev : ∀ᶠ n : ℕ in atTop,
        (ν (Metric.ball x (1 / ((n : ℝ) + 1)))).toReal ^ (1 / q) ≤
          (S + ε) * (μ (Metric.ball x (1 / ((n : ℝ) + 1)))).toReal ^ (1 / p) :=
      eventually_atTop.mpr ⟨N, fun n hn ↦ hr _ (by positivity)
        ((one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hN.le)⟩
    have hcont_q : Continuous (fun t : ℝ ↦ t ^ (1 / q)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (by positivity : (0 : ℝ) ≤ 1 / q)
    have hcont_p : Continuous (fun t : ℝ ↦ (S + ε) * t ^ (1 / p)) :=
      continuous_const.mul (continuous_id.rpow_const fun _ ↦
        Or.inr (by positivity : (0 : ℝ) ≤ 1 / p))
    exact le_of_tendsto_of_tendsto (hcont_q.continuousAt.tendsto.comp ht_ν)
      (hcont_p.continuousAt.tendsto.comp ht_μ) hev
  have hRHS_ε : Tendsto (fun ε : ℝ ↦ (S + ε) * (μ {x}).toReal ^ (1 / p))
      (𝓝[>] 0) (𝓝 (S * (μ {x}).toReal ^ (1 / p))) := by
    have hcont : Continuous (fun ε : ℝ ↦ (S + ε) * (μ {x}).toReal ^ (1 / p)) :=
      (continuous_const.add continuous_id).mul continuous_const
    have h0 : (S + (0 : ℝ)) * (μ {x}).toReal ^ (1 / p) = S * (μ {x}).toReal ^ (1 / p) := by simp
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hRHS_ε (eventually_nhdsWithin_of_forall hstep)

/-- **Local sharp-constant refinement (continuous test-function form)**:
if for every `ε > 0` there exists `r > 0` such that the reverse Hölder inequality with constant
`S + ε` holds for all continuous functions `φ : C(X, ℝ)` vanishing outside `Metric.ball x r`,
then `(ν {x}).toReal ^ (1 / q) ≤ S * (μ {x}).toReal ^ (1 / p)`. -/
theorem singleton_reverseHolder_of_local_continuousMap [CompactSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {p q S : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hS : 0 ≤ S) (x : X)
    (hloc : ∀ ε > 0, ∃ r > 0, ∀ φ : C(X, ℝ), (∀ y, y ∉ Metric.ball x r → φ y = 0) →
      (∫ y, |φ y| ^ q ∂ν) ^ (1 / q) ≤ (S + ε) * (∫ y, |φ y| ^ p ∂μ) ^ (1 / p)) :
    (ν {x}).toReal ^ (1 / q) ≤ S * (μ {x}).toReal ^ (1 / p) := by
  refine singleton_reverseHolder_of_local_ball hp hq x fun ε hε ↦ ?_
  obtain ⟨r, hr_pos, hφ_bound⟩ := hloc ε hε
  refine ⟨r, hr_pos, fun ρ hρ_pos hρ_le ↦ ?_⟩
  have hstep : ∀ ρ' : ℝ, ρ' < ρ →
      (ν (Metric.closedBall x ρ')).toReal ^ (1 / q) ≤
        (S + ε) * (μ (Metric.ball x ρ)).toReal ^ (1 / p) := fun ρ' hρ'_lt ↦
    urysohn_sandwich_reverseHolder hp hq (by linarith) Metric.isClosed_closedBall
      Metric.isOpen_ball (Metric.closedBall_subset_ball hρ'_lt) fun φ hφ ↦
      hφ_bound φ fun y hy ↦ hφ y fun hy' ↦ hy (Metric.ball_subset_ball hρ_le hy')
  have hUnion : (⋃ n : ℕ, Metric.closedBall x (ρ * (1 - 1 / ((n : ℝ) + 2)))) =
      Metric.ball x ρ := by
    ext y; simp only [mem_iUnion, Metric.mem_closedBall, Metric.mem_ball]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun hy ↦ ?_⟩
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hy) hρ_pos)
      have h1 : 1 / ((n : ℝ) + 2) < (ρ - dist y x) / ρ :=
        (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hn
      rw [lt_div_iff₀ hρ_pos, mul_comm] at h1
      exact ⟨n, by linarith⟩
  have hmono : Monotone (fun n : ℕ ↦ Metric.closedBall x (ρ * (1 - 1 / ((n : ℝ) + 2)))) :=
    fun m n hmn ↦ Metric.closedBall_subset_closedBall <| by
      have : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      nlinarith
  have ht := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hUnion] at ht
  have hcont_q : Continuous (fun t : ℝ ↦ t ^ (1 / q)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by positivity : (0 : ℝ) ≤ 1 / q)
  have ht_real := hcont_q.continuousAt.tendsto.comp
    ((ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp ht)
  refine le_of_tendsto_of_tendsto ht_real tendsto_const_nhds (Eventually.of_forall fun n ↦ ?_)
  have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  exact hstep _ (by nlinarith)

end LocalSharpConstant

/-! ### 4. Scalar and weighted Brezis–Lieb missing-term lemma -/

section BrezisLieb

private lemma abs_rpow_sub_rpow_le_mul_max_rpow_sub_one {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hq : 1 ≤ q) : |x ^ q - y ^ q| ≤ q * |x - y| * max x y ^ (q - 1) := by
  have hsub : 0 ≤ q - 1 := sub_nonneg.mpr hq
  have hq0 : 0 ≤ q := by linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t : ℝ ↦ t ^ q)
    (f' := fun t : ℝ ↦ q * t ^ (q - 1)) (s := Icc (min x y) (max x y))
    (C := q * max x y ^ (q - 1))
    (fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hq)).hasDerivWithinAt)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := le_trans (le_min hx hy) ht.1
      rw [Real.norm_of_nonneg (mul_nonneg hq0 (Real.rpow_nonneg ht0 _))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 ht.2 hsub) hq0)
    (convex_Icc _ _) ⟨min_le_left x y, le_max_left x y⟩ ⟨min_le_right x y, le_max_right x y⟩
  simp only [Real.norm_eq_abs] at h
  rw [abs_sub_comm y x, abs_sub_comm (y ^ q) (x ^ q)] at h
  linarith

/-- **Pointwise Brezis–Lieb power-remainder inequality**:
for `1 ≤ q` and `0 < ε`, there exists a constant `C > 0` (depending only on `q` and `ε`) such
that `|(|a + b| ^ q) - |a| ^ q - |b| ^ q| ≤ ε * |a| ^ q + C * |b| ^ q` for all `a, b : ℝ`. -/
theorem abs_add_rpow_sub_le_weighted {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε) :
    ∃ C > 0, ∀ a b : ℝ,
      |(|a + b| ^ q) - |a| ^ q - |b| ^ q| ≤ ε * |a| ^ q + C * |b| ^ q := by
  rcases hq.eq_or_lt with rfl | hq_gt
  · refine ⟨2, by positivity, fun a b ↦ ?_⟩
    simp only [Real.rpow_one]
    have htri : abs (|a + b| - |a|) ≤ |b| :=
      (abs_abs_sub_abs_le_abs_sub (a + b) a).trans_eq (by simp)
    have htri2 : abs (|a + b| - |a| - |b|) ≤ abs (|a + b| - |a|) + |b| := by
      simpa [abs_abs] using abs_sub (|a + b| - |a|) |b|
    linarith [mul_nonneg hε.le (abs_nonneg a)]
  · have hq1 : 0 < q - 1 := sub_pos.mpr hq_gt
    have hq0 : 0 < q := by linarith
    let K : ℝ := q * (2 : ℝ) ^ (q - 1)
    let C : ℝ := 1 + K + ((q - 1) / ε) ^ (q - 1) * ((2 : ℝ) ^ (q - 1)) ^ q
    refine ⟨C, by positivity, fun a b ↦ ?_⟩
    have hstep1 : |(|a + b| ^ q) - |a| ^ q| ≤ K * (|a| ^ (q - 1) * |b| + |b| ^ q) := by
      have hmvt := abs_rpow_sub_rpow_le_mul_max_rpow_sub_one (abs_nonneg (a + b))
        (abs_nonneg a) hq
      have hdiff : abs (|a + b| - |a|) ≤ |b| :=
        (abs_abs_sub_abs_le_abs_sub (a + b) a).trans_eq (by simp)
      have hmax_pow : max |a + b| |a| ^ (q - 1) ≤
          (2 : ℝ) ^ (q - 1) * (|a| ^ (q - 1) + |b| ^ (q - 1)) := by
        calc max |a + b| |a| ^ (q - 1)
            ≤ (|a| + |b|) ^ (q - 1) :=
              Real.rpow_le_rpow (le_max_of_le_right (abs_nonneg a))
                (max_le (abs_add_le a b) (le_add_of_nonneg_right (abs_nonneg b))) hq1.le
          _ ≤ (2 * max |a| |b|) ^ (q - 1) := Real.rpow_le_rpow (by positivity)
                (by linarith [le_max_left |a| |b|, le_max_right |a| |b|]) hq1.le
          _ = (2 : ℝ) ^ (q - 1) * max |a| |b| ^ (q - 1) :=
              Real.mul_rpow (by positivity) (le_max_of_le_left (abs_nonneg a))
          _ ≤ (2 : ℝ) ^ (q - 1) * (|a| ^ (q - 1) + |b| ^ (q - 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_total |a| |b| with hab | hba
              · rw [max_eq_right hab]; linarith [Real.rpow_nonneg (abs_nonneg a) (q - 1)]
              · rw [max_eq_left hba]; linarith [Real.rpow_nonneg (abs_nonneg b) (q - 1)]
      have hbq : |b| ^ (q - 1) * |b| = |b| ^ q := by
        by_cases hb0 : |b| = 0
        · rw [hb0, Real.zero_rpow hq1.ne', zero_mul, Real.zero_rpow hq0.ne']
        · rw [← Real.rpow_add_one (lt_of_le_of_ne (abs_nonneg b) (Ne.symm hb0)).ne',
            sub_add_cancel]
      calc |(|a + b| ^ q) - |a| ^ q|
          ≤ q * abs (|a + b| - |a|) * max |a + b| |a| ^ (q - 1) := hmvt
        _ ≤ q * |b| * ((2 : ℝ) ^ (q - 1) * (|a| ^ (q - 1) + |b| ^ (q - 1))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdiff hq0.le) hmax_pow
                (Real.rpow_nonneg (le_max_of_le_right (abs_nonneg a)) _) (by positivity)
        _ = K * (|a| ^ (q - 1) * |b| + |b| ^ (q - 1) * |b|) := by dsimp [K]; ring
        _ = K * (|a| ^ (q - 1) * |b| + |b| ^ q) := by rw [hbq]
    have hyoung : K * (|a| ^ (q - 1) * |b|) ≤
        ε * |a| ^ q + (((q - 1) / ε) ^ (q - 1) * ((2 : ℝ) ^ (q - 1)) ^ q) * |b| ^ q := by
      have hconj : q.HolderConjugate (q / (q - 1)) := by
        rw [Real.holderConjugate_iff]
        exact ⟨hq_gt, by field_simp [hq1.ne', hq0.ne']; ring⟩
      set A := (ε * (q / (q - 1))) ^ ((q - 1) / q) * |a| ^ (q - 1)
      set B := (ε * (q / (q - 1))) ^ (-((q - 1) / q)) * (K * |b|)
      have hεq : 0 < ε * (q / (q - 1)) := by positivity
      have hy := Real.young_inequality_of_nonneg (by positivity : 0 ≤ A) (by positivity : 0 ≤ B)
        hconj.symm
      have hAB : A * B = K * (|a| ^ (q - 1) * |b|) := by
        dsimp [A, B]
        have hmul : (ε * (q / (q - 1))) ^ ((q - 1) / q) *
            (ε * (q / (q - 1))) ^ (-((q - 1) / q)) = 1 := by
          rw [← Real.rpow_add hεq, add_neg_cancel, Real.rpow_zero]
        calc (ε * (q / (q - 1))) ^ ((q - 1) / q) * |a| ^ (q - 1) *
              ((ε * (q / (q - 1))) ^ (-((q - 1) / q)) * (K * |b|))
            = ((ε * (q / (q - 1))) ^ ((q - 1) / q) * (ε * (q / (q - 1))) ^ (-((q - 1) / q))) *
              (K * (|a| ^ (q - 1) * |b|)) := by ring
          _ = K * (|a| ^ (q - 1) * |b|) := by rw [hmul, one_mul]
      have hAp : A ^ (q / (q - 1)) / (q / (q - 1)) = ε * |a| ^ q := by
        dsimp [A]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hεq.le,
          ← Real.rpow_mul (abs_nonneg a), show (q - 1) / q * (q / (q - 1)) = 1 by
            field_simp [hq0.ne', hq1.ne'],
          show (q - 1) * (q / (q - 1)) = q by field_simp [hq1.ne'], Real.rpow_one]
        field_simp [hq0.ne', hq1.ne']
      have hBp : B ^ q / q = (((q - 1) / ε) ^ (q - 1) * ((2 : ℝ) ^ (q - 1)) ^ q) * |b| ^ q := by
        dsimp [B, K]
        have h2 : 0 ≤ q * (2 : ℝ) ^ (q - 1) := by positivity
        rw [Real.mul_rpow (by positivity) (mul_nonneg h2 (abs_nonneg b)),
          Real.mul_rpow h2 (abs_nonneg b), Real.mul_rpow hq0.le (by positivity),
          ← Real.rpow_mul hεq.le, show -((q - 1) / q) * q = -(q - 1) by field_simp [hq0.ne'],
          Real.rpow_neg hεq.le, ← Real.inv_rpow hεq.le,
          show (ε * (q / (q - 1)))⁻¹ = ((q - 1) / ε) * q⁻¹ by field_simp [hε.ne', hq0.ne', hq1.ne'],
          Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hq0.le]
        have hq_pow : q ^ q = q ^ (q - 1) * q := by
          rw [← Real.rpow_add_one hq0.ne', sub_add_cancel]
        have hq_pos : q ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
        calc ((q - 1) / ε) ^ (q - 1) * (q ^ (q - 1))⁻¹ *
              (q ^ q * ((2 : ℝ) ^ (q - 1)) ^ q * |b| ^ q) / q
            = ((q - 1) / ε) ^ (q - 1) * ((q ^ (q - 1))⁻¹ * (q ^ (q - 1) * q) / q) *
                (((2 : ℝ) ^ (q - 1)) ^ q * |b| ^ q) := by rw [hq_pow]; ring
          _ = (((q - 1) / ε) ^ (q - 1) * ((2 : ℝ) ^ (q - 1)) ^ q) * |b| ^ q := by
                rw [inv_mul_cancel_left₀ hq_pos, div_self hq0.ne', mul_one, mul_assoc]
      linarith [hy]
    have htri : |(|a + b| ^ q) - |a| ^ q - |b| ^ q| ≤ |(|a + b| ^ q) - |a| ^ q| + |b| ^ q := by
      have h1 := abs_sub (|a + b| ^ q - |a| ^ q) (|b| ^ q)
      rwa [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg b) q)] at h1
    dsimp [C]
    linarith

private lemma integrable_abs_rpow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {q : ℝ} (hq : 0 < q) (hf : MemLp f (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ |f x| ^ q) μ := by
  refine ⟨(continuous_abs.rpow_const fun _ ↦ Or.inr hq.le).comp_aestronglyMeasurable
    hf.aestronglyMeasurable, ?_⟩
  have hlint := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hf.eLpNorm_lt_top
  rw [ENNReal.toReal_ofReal hq.le] at hlint
  rw [HasFiniteIntegral]
  refine lt_of_eq_of_lt (lintegral_congr fun x ↦ ?_) hlint
  rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
    Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]

/-- **Scalar Brezis–Lieb missing-term lemma**:
for `1 ≤ q < ∞`, if `f_seq k ∈ L^q(μ)` has uniformly bounded `∫ |f_seq k|^q ∂μ ≤ M`,
`f_seq k → f` `μ`-a.e., and `f ∈ L^q(μ)`, then
`∫ x, |(|f_seq k x| ^ q) - |f_seq k x - f x| ^ q - |f x| ^ q| ∂μ → 0`. -/
theorem tendsto_integral_abs_rpow_sub_brezisLieb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q M : ℝ} (hq : 1 ≤ q) {f_seq : ℕ → Ω → ℝ} {f : Ω → ℝ}
    (hf_mem : ∀ k, MemLp (f_seq k) (ENNReal.ofReal q) μ)
    (hbound : ∀ k, ∫ x, |f_seq k x| ^ q ∂μ ≤ M)
    (hf : MemLp f (ENNReal.ofReal q) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f_seq k x) atTop (𝓝 (f x))) :
    Tendsto (fun k ↦ ∫ x, |(|f_seq k x| ^ q) - |f_seq k x - f x| ^ q - |f x| ^ q| ∂μ)
      atTop (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have hf_int : Integrable (fun x ↦ |f x| ^ q) μ := integrable_abs_rpow_of_memLp hq0 hf
  have hfk_int : ∀ k, Integrable (fun x ↦ |f_seq k x| ^ q) μ := fun k ↦
    integrable_abs_rpow_of_memLp hq0 (hf_mem k)
  have hdiff_int : ∀ k, Integrable (fun x ↦ |f_seq k x - f x| ^ q) μ := fun k ↦
    integrable_abs_rpow_of_memLp hq0 ((hf_mem k).sub hf)
  have hM_nonneg : 0 ≤ M := (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q).trans
    (hbound 0)
  have hdiff_bound : ∀ k, ∫ x, |f_seq k x - f x| ^ q ∂μ ≤
      (2 : ℝ) ^ (q - 1) * (M + ∫ x, |f x| ^ q ∂μ) := by
    intro k
    have hpt : ∀ x, |f_seq k x - f x| ^ q ≤
        (2 : ℝ) ^ (q - 1) * (|f_seq k x| ^ q + |f x| ^ q) := by
      intro x
      have hconv : ((|f_seq k x| + |f x|) / 2) ^ q ≤ (|f_seq k x| ^ q + |f x| ^ q) / 2 := by
        have hc := (convexOn_rpow hq).2 (mem_Ici.mpr (abs_nonneg (f_seq k x)))
          (mem_Ici.mpr (abs_nonneg (f x))) (by positivity : (0 : ℝ) ≤ 1 / 2)
          (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        rwa [show (1 / 2 : ℝ) • |f_seq k x| + (1 / 2 : ℝ) • |f x| = (|f_seq k x| + |f x|) / 2 by
              simp only [smul_eq_mul]; ring,
            show (1 / 2 : ℝ) • |f_seq k x| ^ q + (1 / 2 : ℝ) • |f x| ^ q =
              (|f_seq k x| ^ q + |f x| ^ q) / 2 by simp only [smul_eq_mul]; ring] at hc
      have h3 : (|f_seq k x| + |f x|) ^ q ≤
          (2 : ℝ) ^ (q - 1) * (|f_seq k x| ^ q + |f x| ^ q) := by
        have h2q : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ (q - 1) := by
          rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), sub_add_cancel]
        rw [Real.div_rpow (by positivity) (by positivity) q, h2q] at hconv
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (q - 1) := by positivity
        have hmul := mul_le_mul_of_nonneg_left hconv
          (by positivity : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (q - 1))
        field_simp [h2pos.ne'] at hmul
        linarith
      exact (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hq0.le).trans h3
    calc ∫ x, |f_seq k x - f x| ^ q ∂μ
        ≤ ∫ x, (2 : ℝ) ^ (q - 1) * (|f_seq k x| ^ q + |f x| ^ q) ∂μ :=
            integral_mono (hdiff_int k) (((hfk_int k).add hf_int).const_mul _) hpt
      _ = (2 : ℝ) ^ (q - 1) * (∫ x, |f_seq k x| ^ q ∂μ + ∫ x, |f x| ^ q ∂μ) := by
            rw [integral_const_mul, integral_add (hfk_int k) hf_int]
      _ ≤ (2 : ℝ) ^ (q - 1) * (M + ∫ x, |f x| ^ q ∂μ) := by gcongr; exact hbound k
  set L : ℝ := (2 : ℝ) ^ (q - 1) * (M + ∫ x, |f x| ^ q ∂μ)
  have hL_nonneg : 0 ≤ L := by
    have : 0 ≤ ∫ x, |f x| ^ q ∂μ := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
    positivity
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := δ / (2 * (L + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC_pos, hrem⟩ := abs_add_rpow_sub_le_weighted hq hε
  let W : ℕ → Ω → ℝ := fun k x ↦
    max (|(|f_seq k x| ^ q) - |f_seq k x - f x| ^ q - |f x| ^ q| - ε * |f_seq k x - f x| ^ q) 0
  have hW_meas : ∀ k, AEStronglyMeasurable (W k) μ := fun k ↦
    ((((((hfk_int k).aestronglyMeasurable.sub (hdiff_int k).aestronglyMeasurable).sub
      hf_int.aestronglyMeasurable).norm).sub
      ((hdiff_int k).aestronglyMeasurable.const_mul ε)).sup aestronglyMeasurable_const)
  have hW_bound : ∀ k, ∀ᵐ x ∂μ, ‖W k x‖ ≤ C * |f x| ^ q := fun k ↦
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (mul_nonneg hC_pos.le (Real.rpow_nonneg (abs_nonneg _) q))
      have h1 := hrem (f_seq k x - f x) (f x)
      rw [sub_add_cancel] at h1
      linarith
  have hW_ae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ W k x) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    have hcont_q : Continuous (fun t : ℝ ↦ |t| ^ q) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hq0.le
    have h1 : Tendsto (fun k ↦ |f_seq k x| ^ q) atTop (𝓝 (|f x| ^ q)) :=
      hcont_q.continuousAt.tendsto.comp hx
    have h2 : Tendsto (fun k ↦ |f_seq k x - f x| ^ q) atTop (𝓝 0) := by
      have h0 : |(0 : ℝ)| ^ q = 0 := by simp [Real.zero_rpow hq0.ne']
      rw [← h0]
      exact hcont_q.continuousAt.tendsto.comp (by simpa using hx.sub_const (f x))
    have h3 : Tendsto
        (fun k ↦ |(|f_seq k x| ^ q) - |f_seq k x - f x| ^ q - |f x| ^ q| -
          ε * |f_seq k x - f x| ^ q) atTop (𝓝 0) := by
      simpa using (((h1.sub h2).sub_const (|f x| ^ q)).abs).sub (h2.const_mul ε)
    have h4 : Tendsto (fun k ↦ W k x) atTop (𝓝 (max (0 : ℝ) 0)) := h3.max tendsto_const_nhds
    simpa using h4
  have hW_tendsto : Tendsto (fun k ↦ ∫ x, W k x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ C * |f x| ^ q)
      hW_meas (hf_int.const_mul C) hW_bound hW_ae
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hW_tendsto (δ / 2) (by positivity)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hR_int : Integrable
      (fun x ↦ |(|f_seq k x| ^ q) - |f_seq k x - f x| ^ q - |f x| ^ q|) μ :=
    (((hfk_int k).sub (hdiff_int k)).sub hf_int).abs
  have hW_int : Integrable (W k) μ := (hf_int.const_mul C).mono' (hW_meas k) (hW_bound k)
  have hR_le : ∫ x, |(|f_seq k x| ^ q) - |f_seq k x - f x| ^ q - |f x| ^ q| ∂μ ≤
      ∫ x, W k x ∂μ + ε * ∫ x, |f_seq k x - f x| ^ q ∂μ := by
    rw [← integral_const_mul, ← integral_add hW_int ((hdiff_int k).const_mul ε)]
    refine integral_mono hR_int (hW_int.add ((hdiff_int k).const_mul ε)) fun x ↦ ?_
    have h1 := le_max_left
      (|(|f_seq k x| ^ q) - |f_seq k x - f x| ^ q - |f x| ^ q| - ε * |f_seq k x - f x| ^ q) 0
    dsimp [W]
    linarith
  have hW_small : ∫ x, W k x ∂μ < δ / 2 := by
    have hd := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ le_max_right _ _)] at hd
  have hεL : ε * ∫ x, |f_seq k x - f x| ^ q ∂μ < δ / 2 := by
    have h1 : ε * ∫ x, |f_seq k x - f x| ^ q ∂μ ≤ ε * L :=
      mul_le_mul_of_nonneg_left (hdiff_bound k) hε.le
    have hpos : 0 < L + 1 := by linarith
    have : L / (L + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
    have h2 : ε * L < δ / 2 := by
      calc δ / (2 * (L + 1)) * L = (δ / 2) * (L / (L + 1)) := by field_simp [hpos.ne']
        _ < (δ / 2) * 1 := by gcongr
        _ = δ / 2 := mul_one _
    exact h1.trans_lt h2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
  linarith

/-- **Weighted scalar Brezis–Lieb missing-term lemma**:
under the hypotheses of `tendsto_integral_abs_rpow_sub_brezisLieb`, for any bounded measurable
weight `w : Ω → ℝ` (`|w x| ≤ B` for all `x`, with `0 ≤ B`),
`∫ x, w x * |f_seq k x| ^ q ∂μ - ∫ x, w x * |f_seq k x - f x| ^ q ∂μ → ∫ x, w x * |f x| ^ q ∂μ`. -/
theorem tendsto_integral_mul_abs_rpow_sub_brezisLieb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q M B : ℝ} (hq : 1 ≤ q) (hB : 0 ≤ B) {f_seq : ℕ → Ω → ℝ} {f w : Ω → ℝ}
    (hf_mem : ∀ k, MemLp (f_seq k) (ENNReal.ofReal q) μ)
    (hbound : ∀ k, ∫ x, |f_seq k x| ^ q ∂μ ≤ M)
    (hf : MemLp f (ENNReal.ofReal q) μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ f_seq k x) atTop (𝓝 (f x)))
    (hw_meas : AEStronglyMeasurable w μ) (hw_bound : ∀ x, |w x| ≤ B) :
    Tendsto (fun k ↦ ∫ x, w x * |f_seq k x| ^ q ∂μ - ∫ x, w x * |f_seq k x - f x| ^ q ∂μ)
      atTop (𝓝 (∫ x, w x * |f x| ^ q ∂μ)) := by
  have hq0 : 0 < q := by linarith
  have hw_mul_int : ∀ {g : Ω → ℝ}, Integrable (fun x ↦ |g x| ^ q) μ →
      Integrable (fun x ↦ w x * |g x| ^ q) μ := fun {g} hg ↦
    (hg.const_mul B).mono' (hw_meas.mul hg.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
      exact mul_le_mul_of_nonneg_right (hw_bound x) (Real.rpow_nonneg (abs_nonneg _) q))
  have hf_int : Integrable (fun x ↦ |f x| ^ q) μ := integrable_abs_rpow_of_memLp hq0 hf
  have hfk_int : ∀ k, Integrable (fun x ↦ |f_seq k x| ^ q) μ := fun k ↦
    integrable_abs_rpow_of_memLp hq0 (hf_mem k)
  have hdiff_int : ∀ k, Integrable (fun x ↦ |f_seq k x - f x| ^ q) μ := fun k ↦
    integrable_abs_rpow_of_memLp hq0 ((hf_mem k).sub hf)
  have hB_BL : Tendsto
      (fun k ↦ B * ∫ x, |(|f_seq k x| ^ q) - |f_seq k x - f x| ^ q - |f x| ^ q| ∂μ)
      atTop (𝓝 0) := by
    simpa using (tendsto_integral_abs_rpow_sub_brezisLieb hq hf_mem hbound hf hae).const_mul B
  rw [Metric.tendsto_atTop] at hB_BL ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := hB_BL δ hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  have hsub1 : Integrable (fun x ↦ w x * |f_seq k x| ^ q - w x * |f_seq k x - f x| ^ q) μ :=
    (hw_mul_int (hfk_int k)).sub (hw_mul_int (hdiff_int k))
  have hsub : (∫ x, w x * |f_seq k x| ^ q ∂μ - ∫ x, w x * |f_seq k x - f x| ^ q ∂μ) -
      ∫ x, w x * |f x| ^ q ∂μ =
      ∫ x, w x * (|f_seq k x| ^ q - |f_seq k x - f x| ^ q - |f x| ^ q) ∂μ := by
    rw [← integral_sub (hw_mul_int (hfk_int k)) (hw_mul_int (hdiff_int k)),
      ← integral_sub hsub1 (hw_mul_int hf_int)]
    congr 1; ext x; ring
  have hR_int := (((hfk_int k).sub (hdiff_int k)).sub hf_int).abs
  have hprod_int : Integrable
      (fun x ↦ w x * (|f_seq k x| ^ q - |f_seq k x - f x| ^ q - |f x| ^ q)) μ :=
    (hsub1.sub (hw_mul_int hf_int)).congr (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.sub_apply]; ring)
  rw [Real.dist_eq, hsub]
  have hnorm : |∫ x, w x * (|f_seq k x| ^ q - |f_seq k x - f x| ^ q - |f x| ^ q) ∂μ| ≤
      B * ∫ x, |(|f_seq k x| ^ q) - |f_seq k x - f x| ^ q - |f x| ^ q| ∂μ := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono hprod_int.norm (hR_int.const_mul B) fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hw_bound x) (abs_nonneg _))
  have hsmall := hN k hk
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hB (integral_nonneg fun _ ↦ abs_nonneg _))] at hsmall
  exact hnorm.trans_lt hsmall

end BrezisLieb

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Sharpness at the endpoint `p = q`**:
on the compact metric space `Set.Icc (0 : ℝ) 1`, Lebesgue measure `μ = volume.comap Subtype.val`
satisfies `(μ A).toReal ^ (1 / p) ≤ 1 * (μ A).toReal ^ (1 / p)` for all Borel sets `A`, yet has
`μ.diffusePart ≠ 0`. Thus the strict inequality `p < q` is sharp. -/
theorem reverseHolder_eq_exponent_not_atomic_witness (p : ℝ) :
    ∃ (μ : Measure (Icc (0 : ℝ) 1)), IsFiniteMeasure μ ∧
      (∀ A : Set (Icc (0 : ℝ) 1), MeasurableSet A →
        (μ A).toReal ^ (1 / p) ≤ 1 * (μ A).toReal ^ (1 / p)) ∧
      μ.diffusePart ≠ 0 := by
  let μ : Measure (Icc (0 : ℝ) 1) := volume.comap Subtype.val
  have hmap : ∀ s : Set (Icc (0 : ℝ) 1), MeasurableSet s →
      MeasurableSet ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) '' s) := fun _ hs ↦
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs
  have hμ_univ : μ univ = 1 := by
    rw [Measure.comap_apply _ Subtype.val_injective hmap _ MeasurableSet.univ,
      Subtype.coe_image_univ, Real.volume_Icc]
    norm_num
  refine ⟨μ, ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩, fun _ _ ↦ by simp, fun hzero ↦ ?_⟩
  have hpos_empty : μ.positiveSingletons = ∅ := by
    ext x
    simp only [Measure.mem_positiveSingletons_iff, mem_empty_iff_false, iff_false, not_not]
    rw [Measure.comap_apply _ Subtype.val_injective hmap _ (measurableSet_singleton x),
      image_singleton, Real.volume_singleton]
  have h1 : μ univ = 0 := by
    simpa [Measure.diffusePart_apply μ univ MeasurableSet.univ, hpos_empty] using
      congr_arg (fun m : Measure (Icc (0 : ℝ) 1) ↦ m univ) hzero
  exact one_ne_zero (hμ_univ ▸ h1)

/-- **Active non-vacuity witness for `0 < p < q`**:
on `Set.Icc (0 : ℝ) 1`, the Dirac measure `δ_0` satisfies the continuous reverse Hölder inequality
with `C = 1`, and its diffuse part vanishes. -/
theorem reverseHolder_atomic_dirac_witness {p q : ℝ} (hp : 0 < p) (hpq : p < q) :
    let x₀ : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    let ν : Measure (Icc (0 : ℝ) 1) := Measure.dirac x₀
    (∀ φ : C(Icc (0 : ℝ) 1, ℝ),
      (∫ x, |φ x| ^ q ∂ν) ^ (1 / q) ≤ 1 * (∫ x, |φ x| ^ p ∂ν) ^ (1 / p)) ∧
    ν.diffusePart = 0 ∧ (ν univ).toReal = 1 := by
  intro x₀ ν
  have hq : 0 < q := hp.trans hpq
  have hRH : ∀ φ : C(Icc (0 : ℝ) 1, ℝ),
      (∫ x, |φ x| ^ q ∂ν) ^ (1 / q) ≤ 1 * (∫ x, |φ x| ^ p ∂ν) ^ (1 / p) := fun φ ↦ by
    simp only [ν, integral_dirac, one_mul]
    rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hq.ne', Real.rpow_one,
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
  exact ⟨hRH, lions_reverseHolder_diffusePart_eq_zero hp hpq zero_le_one
    (fun _ hA ↦ reverseHolder_measurableSet_of_continuousMap hp hq zero_le_one hRH hA), by simp [ν]⟩

end Witnesses

end TauCeti

end
