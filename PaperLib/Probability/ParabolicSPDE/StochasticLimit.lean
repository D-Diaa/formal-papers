module

public import PaperLib.Probability.ParabolicSPDE.StochasticConvol


/-!
# Stochastic Convolution `L^p` Difference and Single-Field Bounds

Assembles the BDG + time-discretization + Calderón–Zygmund stochastic square-function estimates
from `StochasticConvol` into:
1. `add_two_rpow_le`, `add_three_rpow_le`, `spatialElemField_dyadic_refine`,
   `cylElemQuadVar_ofReal_eq_lintegral`.
2. `lintegral_enorm_elemStochConv_sub_rpow_le` and `lintegral_enorm_elemStochConv_rpow_le`:
   full `L^p(Ω × (0, T] × ℝ^d)` difference and single-field bounds for `elemStochConv`.

## Main declarations

* `ProbabilityTheory.add_two_rpow_le`, `ProbabilityTheory.add_three_rpow_le`
* `ProbabilityTheory.spatialElemField_dyadic_refine`
* `ProbabilityTheory.cylElemQuadVar_ofReal_eq_lintegral`
* `ProbabilityTheory.lintegral_enorm_elemStochConv_sub_rpow_le`
* `ProbabilityTheory.lintegral_enorm_elemStochConv_rpow_le`
-/

@[expose] public section

open MeasureTheory Filter Finset Topology TauCeti
open scoped NNReal ENNReal Real Convolution Laplacian

namespace ProbabilityTheory

/-! ### Section 1: Elementary `L^p` difference and single-field BDG bounds for `elemStochConv` -/

section StochConvDiffBound

variable {d : ℕ} {Ω : Type*}

/-- Two-term `ENNReal` power triangle bound: `(a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q)` for `q ≥ 0`. -/
theorem add_two_rpow_le {a b : ℝ≥0∞} {q : ℝ} (hq : 0 ≤ q) :
    (a + b) ^ q ≤ ENNReal.ofReal ((2 : ℝ) ^ q) * (a ^ q + b ^ q) := by
  set m := max a b
  have h1 : a + b ≤ ENNReal.ofReal 2 * m := by
    rw [show ENNReal.ofReal (2 : ℝ) = (1 : ℝ≥0∞) + 1 by norm_num, add_mul, one_mul]
    exact add_le_add (le_max_left a b) (le_max_right a b)
  have h2 : m ^ q ≤ a ^ q + b ^ q := by
    rcases le_total a b with hab | hba
    · simp only [m, max_eq_right hab]; exact le_add_self
    · simp only [m, max_eq_left hba]; exact le_self_add
  calc (a + b) ^ q
      ≤ (ENNReal.ofReal 2 * m) ^ q := ENNReal.rpow_le_rpow h1 hq
    _ = ENNReal.ofReal ((2 : ℝ) ^ q) * m ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.ofReal_rpow_of_nonneg zero_le_two hq]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ q) * (a ^ q + b ^ q) := mul_le_mul_right h2 _

/-- Three-term `ENNReal` power triangle bound:
`(a + b + c) ^ q ≤ 3 ^ q * (a ^ q + b ^ q + c ^ q)` for `q ≥ 0`. -/
theorem add_three_rpow_le {a b c : ℝ≥0∞} {q : ℝ} (hq : 0 ≤ q) :
    (a + b + c) ^ q ≤ ENNReal.ofReal ((3 : ℝ) ^ q) * (a ^ q + b ^ q + c ^ q) := by
  set m := max a (max b c)
  have h1 : a + b + c ≤ ENNReal.ofReal 3 * m := by
    rw [show ENNReal.ofReal (3 : ℝ) = (1 : ℝ≥0∞) + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
    exact add_le_add (add_le_add (le_max_left a _) ((le_max_left b c).trans (le_max_right a _)))
      ((le_max_right b c).trans (le_max_right a _))
  have h2 : m ^ q ≤ a ^ q + b ^ q + c ^ q := by
    rcases le_total a (max b c) with h | h
    · rw [show m = max b c from max_eq_right h]
      rcases le_total b c with hbc | hcb
      · rw [max_eq_right hbc]; exact le_add_self
      · rw [max_eq_left hcb]; exact le_add_self.trans le_self_add
    · rw [show m = a from max_eq_left h]; exact le_self_add.trans le_self_add
  calc (a + b + c) ^ q
      ≤ (ENNReal.ofReal 3 * m) ^ q := ENNReal.rpow_le_rpow h1 hq
    _ = ENNReal.ofReal ((3 : ℝ) ^ q) * m ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ENNReal.ofReal_rpow_of_nonneg (by norm_num) hq]
    _ ≤ ENNReal.ofReal ((3 : ℝ) ^ q) * (a ^ q + b ^ q + c ^ q) := mul_le_mul_right h2 _

/-- Dyadic refinement invariance of `spatialElemField`: refining the grid from `m` to `m + r`
with coefficients `a (i / 2 ^ r)` leaves `spatialElemField` pointwise unchanged. -/
theorem spatialElemField_dyadic_refine (T : ℝ≥0) (m r K : ℕ) (h : ℝ) (S : Finset (Fin d → ℤ))
    (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ) :
    spatialElemField (dyadicTimeGrid T (m + r)) (2 ^ (m + r)) K h S
        (fun i ω k α => a (i / 2 ^ r) ω k α) =
      spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a := by
  ext s ω k x
  rw [spatialElemField_eq_cylElemIntegrand, spatialElemField_eq_cylElemIntegrand]
  have href := cylElemIntegrand_dyadic_refine T m r K K le_rfl
    (fun i ω k => ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) x) s ω k
  rw [href]
  by_cases hk : k < K
  · simp only [cylElemIntegrand_def, ite_eq_left hk]
  · simp only [cylElemIntegrand_def, ite_eq_right hk]

/-- Extended-nonnegative integral representation of `cylElemQuadVar`. -/
theorem cylElemQuadVar_ofReal_eq_lintegral {u : ℕ → ℝ≥0} {n K : ℕ}
    (hu : MonotoneOn u (Set.Iic n)) (c : ℕ → Ω → ℕ → ℝ) (t : ℝ≥0) (ω : Ω) :
    ENNReal.ofReal (cylElemQuadVar u n K c t ω) =
      ∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ,
        ‖cylElemIntegrand u n K c s ω k‖ₑ ^ (2 : ℝ) ∂nnvolume := by
  have hq := cylElemQuadVar_eq_setIntegral_nnvolume (K := K) hu c t ω
  have hsum_int : IntegrableOn (fun s => ∑ k ∈ range K, (cylElemIntegrand u n K c s ω k) ^ 2)
      (Set.Ioc (0 : ℝ≥0) t) nnvolume := by
    refine integrable_finsetSum (range K) fun k _ => ?_
    have hsq (s : ℝ≥0) : (cylElemIntegrand u n K c s ω k) ^ 2 =
        ∑ i ∈ range n, (Set.Ioc (u i) (u (i + 1))).indicator
          (fun _ => (c i ω k) ^ 2) s := by
      have hk : k < K := Finset.mem_range.mp ‹_›
      exact cylElemIntegrand_sq_eq hu c s ω hk
    simp_rw [hsq]
    refine integrable_finsetSum (range n) fun i _ => ?_
    refine (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).indicator
      measurableSet_Ioc
  rw [hq, ofReal_integral_eq_lintegral_ofReal hsum_int
      (.of_forall fun s => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine lintegral_congr fun s => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _,
    tsum_eq_sum (s := range K) fun k hk => by
      have hge : K ≤ k := not_lt.mp (by simpa [Finset.mem_range] using hk)
      rw [cylElemIntegrand_def, ite_eq_right (not_lt.mpr hge), eNorm_zero,
        ENNReal.zero_rpow_of_pos two_pos]]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sq_abs, Real.eNorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two]

/-- Joint measurability of `(t, s, x) ↦ ∫ y in spatialBox h α, N_{max (t - s) 0 + ε₀}(x - y)`. -/
private lemma measurable_box_stochasticHalfKernel_sub {h ε₀ : ℝ} (α : Fin d → ℤ) :
    Measurable (fun q : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      ∫ y in spatialBox h α,
        stochasticHalfKernel d (max ((q.1 : ℝ) - (q.2.1 : ℝ)) 0 + ε₀) (q.2.2 - y) ∂volume) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hm : Measurable (fun z : (ℝ≥0 × ℝ≥0 × E) × E =>
      stochasticHalfKernel d (max ((z.1.1 : ℝ) - (z.1.2.1 : ℝ)) 0 + ε₀) (z.1.2.2 - z.2)) :=
    (measurable_stochasticHalfKernel_uncurry d).comp
      ((((NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst)).sub
          (NNReal.continuous_coe.measurable.comp
            (measurable_fst.comp (measurable_snd.comp measurable_fst)))).max
          measurable_const |>.add measurable_const).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- Joint measurability of the continuous-time convolution
`((t, x), (ω, s)) ↦ ∫ y, N_{max (t - s) 0 + ε₀}(x - y) * H s ω k y` for an elementary field. -/
private lemma measurable_stochasticHalfKernel_conv_spatialElemField [MeasurableSpace Ω]
    (T : ℝ≥0) (m K : ℕ) {h ε₀ : ℝ} (hε₀ : 0 < ε₀) (S : Finset (Fin d → ℤ))
    (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ)
    (ha_sm : ∀ j k α, StronglyMeasurable (fun ω => a j ω k α)) (k : ℕ) :
    Measurable (fun q : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × (Ω × ℝ≥0) =>
      ∫ y : EuclideanSpace ℝ (Fin d),
        stochasticHalfKernel d (max ((q.1.1 : ℝ) - (q.2.2 : ℝ)) 0 + ε₀) (q.1.2 - y) *
          spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a q.2.2 q.2.1 k y) := by
  let E := EuclideanSpace ℝ (Fin d)
  let u := dyadicTimeGrid T m
  by_cases hk : k < K
  · have heq : (fun q : (ℝ≥0 × E) × (Ω × ℝ≥0) =>
        ∫ y : E, stochasticHalfKernel d (max ((q.1.1 : ℝ) - (q.2.2 : ℝ)) 0 + ε₀) (q.1.2 - y) *
          spatialElemField u (2 ^ m) K h S a q.2.2 q.2.1 k y) =
      fun q => ∑ j ∈ range (2 ^ m), {r : (ℝ≥0 × E) × (Ω × ℝ≥0) |
        r.2.2 ∈ Set.Ioc (u j) (u (j + 1))}.indicator (fun r => ∑ α ∈ S,
          a j r.2.1 k α * ∫ y in spatialBox h α,
            stochasticHalfKernel d (max ((r.1.1 : ℝ) - (r.2.2 : ℝ)) 0 + ε₀) (r.1.2 - y)
              ∂volume) q := by
      ext q
      have hv : 0 < max ((q.1.1 : ℝ) - (q.2.2 : ℝ)) 0 + ε₀ := by
        linarith [le_max_right ((q.1.1 : ℝ) - (q.2.2 : ℝ)) 0]
      have hsp (y : E) : stochasticHalfKernel d (max ((q.1.1 : ℝ) - (q.2.2 : ℝ)) 0 + ε₀)
          (q.1.2 - y) * spatialElemField u (2 ^ m) K h S a q.2.2 q.2.1 k y =
          ∑ j ∈ range (2 ^ m), (Set.Ioc (u j) (u (j + 1))).indicator (fun _ =>
            stochasticHalfKernel d (max ((q.1.1 : ℝ) - (q.2.2 : ℝ)) 0 + ε₀) (q.1.2 - y) *
              (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a j q.2.1 k α) y)) q.2.2 := by
        rw [spatialElemField_eq_cylElemIntegrand, cylElemIntegrand_def, ite_eq_left hk,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : q.2.2 ∈ Set.Ioc (u j) (u (j + 1))
        · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj]
        · simp [hj]
      simp_rw [hsp]
      have hint_j (j : ℕ) : Integrable (fun y : E =>
          (Set.Ioc (u j) (u (j + 1))).indicator (fun _ =>
            stochasticHalfKernel d (max ((q.1.1 : ℝ) - (q.2.2 : ℝ)) 0 + ε₀) (q.1.2 - y) *
              (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a j q.2.1 k α) y)) q.2.2) volume := by
        by_cases hj : q.2.2 ∈ Set.Ioc (u j) (u (j + 1))
        · simp_rw [Set.indicator_of_mem hj, Finset.mul_sum]
          refine integrable_finsetSum S fun α _ => ?_
          have hrew : (fun y : E =>
              stochasticHalfKernel d (max ((q.1.1 : ℝ) - (q.2.2 : ℝ)) 0 + ε₀) (q.1.2 - y) *
                (spatialBox h α).indicator (fun _ => a j q.2.1 k α) y) =
              (spatialBox h α).indicator (fun y => a j q.2.1 k α *
                stochasticHalfKernel d (max ((q.1.1 : ℝ) - (q.2.2 : ℝ)) 0 + ε₀) (q.1.2 - y)) := by
            ext y; by_cases hy : y ∈ spatialBox h α <;> simp [hy, mul_comm]
          rw [hrew]
          exact (((integrable_stochasticHalfKernel (d := d) hv).comp_sub_left q.1.2).const_mul _
            ).indicator (measurableSet_spatialBox h α)
        · simp [hj]
      rw [integral_finsetSum _ fun j _ => hint_j j]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : q.2.2 ∈ Set.Ioc (u j) (u (j + 1))
      · simp_rw [Set.indicator_of_mem hj]
        rw [Set.indicator_of_mem (show q ∈ {r : (ℝ≥0 × E) × (Ω × ℝ≥0) |
              r.2.2 ∈ Set.Ioc (u j) (u (j + 1))} from hj),
          integral_stochasticHalfKernel_mul_boxSum hv S (fun α => a j q.2.1 k α) q.1.2]
      · simp_rw [Set.indicator_of_notMem hj]
        rw [Set.indicator_of_notMem (show q ∉ {r : (ℝ≥0 × E) × (Ω × ℝ≥0) |
              r.2.2 ∈ Set.Ioc (u j) (u (j + 1))} from hj), integral_zero]
    rw [heq]
    refine Finset.measurable_sum (range (2 ^ m)) fun j _ => ?_
    refine (Finset.measurable_sum S fun α _ => ?_).indicator
      (measurableSet_Ioc.preimage (measurable_snd.comp measurable_snd))
    exact ((ha_sm j k α).measurable.comp (measurable_fst.comp measurable_snd)).mul
      ((measurable_box_stochasticHalfKernel_sub (h := h) (ε₀ := ε₀) α).comp
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))))
  · have h0 : (fun q : (ℝ≥0 × E) × (Ω × ℝ≥0) =>
        ∫ y : E, stochasticHalfKernel d (max ((q.1.1 : ℝ) - (q.2.2 : ℝ)) 0 + ε₀) (q.1.2 - y) *
          spatialElemField u (2 ^ m) K h S a q.2.2 q.2.1 k y) = 0 := by
      ext q
      have hsp0 (y : E) : spatialElemField u (2 ^ m) K h S a q.2.2 q.2.1 k y = 0 :=
        spatialElemField_of_ge u (2 ^ m) K h S a q.2.2 q.2.1 (not_lt.mp hk) y
      simp [hsp0]
    rw [h0]; exact measurable_const

/-- Joint measurability of the time-discretized integrand
`((t, x), (ω, s)) ↦ cylElemIntegrand ... (c_disc t x) s ω k`. -/
private lemma measurable_cylElemIntegrand_disc [MeasurableSpace Ω]
    (T : ℝ≥0) (m K : ℕ) {h ε₀ : ℝ} (hε₀ : 0 < ε₀) (S : Finset (Fin d → ℤ))
    (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ)
    (ha_sm : ∀ j k α, StronglyMeasurable (fun ω => a j ω k α)) (k : ℕ) :
    Measurable (fun q : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × (Ω × ℝ≥0) =>
      cylElemIntegrand (dyadicTimeGrid T m) (2 ^ m) K
        (fun i ω k => ∫ y : EuclideanSpace ℝ (Fin d),
          stochasticHalfKernel d (max ((q.1.1 : ℝ) - (dyadicTimeGrid T m i : ℝ)) 0 + ε₀)
            (q.1.2 - y) * (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y))
        q.2.2 q.2.1 k) := by
  let E := EuclideanSpace ℝ (Fin d)
  let u := dyadicTimeGrid T m
  by_cases hk : k < K
  · have heq : (fun q : (ℝ≥0 × E) × (Ω × ℝ≥0) =>
        cylElemIntegrand u (2 ^ m) K
          (fun i ω k => ∫ y : E,
            stochasticHalfKernel d (max ((q.1.1 : ℝ) - (u i : ℝ)) 0 + ε₀) (q.1.2 - y) *
              (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y))
          q.2.2 q.2.1 k) =
      fun q => ∑ j ∈ range (2 ^ m), {r : (ℝ≥0 × E) × (Ω × ℝ≥0) |
        r.2.2 ∈ Set.Ioc (u j) (u (j + 1))}.indicator (fun r => ∑ α ∈ S,
          a j r.2.1 k α * ∫ y in spatialBox h α,
            stochasticHalfKernel d (max ((r.1.1 : ℝ) - (u j : ℝ)) 0 + ε₀) (r.1.2 - y)
              ∂volume) q := by
      ext q
      rw [cylElemIntegrand_def, ite_eq_left hk]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hv : 0 < max ((q.1.1 : ℝ) - (u j : ℝ)) 0 + ε₀ := by
        linarith [le_max_right ((q.1.1 : ℝ) - (u j : ℝ)) 0]
      by_cases hj : q.2.2 ∈ Set.Ioc (u j) (u (j + 1))
      · rw [Set.indicator_of_mem hj,
          Set.indicator_of_mem (show q ∈ {r : (ℝ≥0 × E) × (Ω × ℝ≥0) |
            r.2.2 ∈ Set.Ioc (u j) (u (j + 1))} from hj),
          integral_stochasticHalfKernel_mul_boxSum hv S (fun α => a j q.2.1 k α) q.1.2]
      · rw [Set.indicator_of_notMem hj,
          Set.indicator_of_notMem (show q ∉ {r : (ℝ≥0 × E) × (Ω × ℝ≥0) |
            r.2.2 ∈ Set.Ioc (u j) (u (j + 1))} from hj)]
    rw [heq]
    refine Finset.measurable_sum (range (2 ^ m)) fun j _ => ?_
    refine (Finset.measurable_sum S fun α _ => ?_).indicator
      (measurableSet_Ioc.preimage (measurable_snd.comp measurable_snd))
    exact ((ha_sm j k α).measurable.comp (measurable_fst.comp measurable_snd)).mul
      ((measurable_box_stochasticHalfKernel_sub (h := h) (ε₀ := ε₀) α).comp
        ((measurable_fst.comp measurable_fst).prodMk
          (measurable_const.prodMk (measurable_snd.comp measurable_fst))))
  · have h0 : (fun q : (ℝ≥0 × E) × (Ω × ℝ≥0) =>
        cylElemIntegrand u (2 ^ m) K
          (fun i ω k => ∫ y : E,
            stochasticHalfKernel d (max ((q.1.1 : ℝ) - (u i : ℝ)) 0 + ε₀) (q.1.2 - y) *
              (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y))
          q.2.2 q.2.1 k) = 0 := by
      ext q; rw [cylElemIntegrand_def, ite_eq_right hk]; rfl
    rw [h0]; exact measurable_const

/-- Helper converting `∫⁻ t in Ioc 0 T, ∫⁻ x, ∫⁻ ω, F t x ω` to `∫⁻ ω, ∫⁻ t in Ioc 0 T, ∫⁻ x, F`. -/
private lemma lintegral_txω_eq_ωtx [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ≥0} {F : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ≥0∞}
    (hF : Measurable (fun q : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × Ω => F q.1.1 q.1.2 q.2)) :
    ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d), ∫⁻ ω, F t x ω ∂P
        ∂volume ∂nnvolume =
      ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d), F t x ω
        ∂volume ∂nnvolume ∂P := by
  let E := EuclideanSpace ℝ (Fin d)
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  have h1 : (∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ∫⁻ ω, F t x ω ∂P ∂volume ∂nnvolume) =
      ∫⁻ z : ℝ≥0 × E, ∫⁻ ω, F z.1 z.2 ω ∂P ∂(μT.prod volume) :=
    (lintegral_prod _ (hF.lintegral_prod_right').aemeasurable).symm
  rw [h1, lintegral_lintegral_swap hF.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have hω : Measurable (fun z : ℝ≥0 × E => F z.1 z.2 ω) :=
    hF.comp (measurable_id.prodMk measurable_const)
  exact lintegral_prod _ hω.aemeasurable

/-- **Main `L^p(Ω × (0, T] × ℝ^d)` difference bound** between two elementary stochastic
convolutions `elemStochConv` at smoothing scales `ε₁, ε₂ > 0`. -/
theorem lintegral_enorm_elemStochConv_sub_rpow_le
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hT : 0 < T)
    (hβ : IsCylindricalPreBrownian ℱ β P) (hβ_cont : ∀ k ω, Continuous (fun t => β k t ω))
    {p C_sq ε₁ ε₂ L₁ L₂ h₁ h₂ : ℝ} (hp : 2 ≤ p) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hSq : ∀ {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ k, AEStronglyMeasurable (H k) volume) →
      ∫⁻ z, eStochasticSquareOp d (T : ℝ) H z ^ p ∂volume ≤
        ENNReal.ofReal (C_sq * ((T : ℝ) ^ (p / 2) + 1)) * ∫⁻ z, seqL2ENorm H z ^ p ∂volume)
    {m₁ K₁ m₂ K₂ : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)}
    {a₁ a₂ : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ}
    (ha₁_sm : ∀ j k α, StronglyMeasurable[ℱ (dyadicTimeGrid T m₁ j)] (fun ω => a₁ j ω k α))
    (ha₂_sm : ∀ j k α, StronglyMeasurable[ℱ (dyadicTimeGrid T m₂ j)] (fun ω => a₂ j ω k α))
    (ha₁_bdd : ∃ M : ℝ, ∀ j ω k α, |a₁ j ω k α| ≤ M)
    (ha₂_bdd : ∃ M : ℝ, ∀ j ω k α, |a₂ j ω k α| ≤ M)
    (hmesh₁ : (T : ℝ) / (2 : ℝ) ^ m₁ ≤ ε₁) (hmesh₂ : (T : ℝ) / (2 : ℝ) ^ m₂ ≤ ε₂)
    (hLip₁ : ∀ a b : ℝ, ε₁ ≤ a → ε₁ ≤ b → |b - a| ≤ ε₁ →
      ∫ z : EuclideanSpace ℝ (Fin d),
        |stochasticHalfKernel d b z - stochasticHalfKernel d a z| ≤ L₁ * |b - a|)
    (hLip₂ : ∀ a b : ℝ, ε₂ ≤ a → ε₂ ≤ b → |b - a| ≤ ε₂ →
      ∫ z : EuclideanSpace ℝ (Fin d),
        |stochasticHalfKernel d b z - stochasticHalfKernel d a z| ≤ L₂ * |b - a|) :
    let H₁ := spatialElemField (dyadicTimeGrid T m₁) (2 ^ m₁) K₁ h₁ S₁ a₁
    let H₂ := spatialElemField (dyadicTimeGrid T m₂) (2 ^ m₂) K₂ h₂ S₂ a₂
    ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ‖elemStochConv d β T m₁ K₁ h₁ S₁ a₁ ε₁ t ω x -
        elemStochConv d β T m₂ K₂ h₂ S₂ a₂ ε₂ t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal (bdgConst p * (3 : ℝ) ^ (3 * p / 2)) *
        (ENNReal.ofReal ((L₁ * ((T : ℝ) / (2 : ℝ) ^ m₁)) ^ p * (T : ℝ) ^ (p / 2)) *
            ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
              (∑' k : ℕ, ‖H₁ s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P +
          ENNReal.ofReal (C_sq * ((T : ℝ) ^ (p / 2) + 1)) *
            ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
              (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ H₁ s ω k) y - (heatKernel ε₂ ⋆ H₂ s ω k) y‖ₑ ^
                (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P +
          ENNReal.ofReal ((L₂ * ((T : ℝ) / (2 : ℝ) ^ m₂)) ^ p * (T : ℝ) ^ (p / 2)) *
            ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
              (∑' k : ℕ, ‖H₂ s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P) := by
  intro H₁ H₂
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let E := EuclideanSpace ℝ (Fin d)
  let u₁ := dyadicTimeGrid T m₁
  let u₂ := dyadicTimeGrid T m₂
  let m := max m₁ m₂
  let K := max K₁ K₂
  let r₁ := m - m₁
  let r₂ := m - m₂
  have hm₁ : m₁ + r₁ = m := Nat.add_sub_of_le (le_max_left m₁ m₂)
  have hm₂ : m₂ + r₂ = m := Nat.add_sub_of_le (le_max_right m₁ m₂)
  have hK₁ : K₁ ≤ K := le_max_left K₁ K₂
  have hK₂ : K₂ ≤ K := le_max_right K₁ K₂
  have hp0 : 0 < p := by linarith
  have hp2_pos : 0 < p / 2 := by linarith
  obtain ⟨M₁, hM₁⟩ := ha₁_bdd
  obtain ⟨M₂, hM₂⟩ := ha₂_bdd
  have hβ_sm : ∀ k t, StronglyMeasurable (fun ω => β k t ω) := fun k t =>
    (hβ.stronglyAdapted k t).mono (ℱ.le t)
  have ha₁_sm_mΩ : ∀ j k α, StronglyMeasurable (fun ω => a₁ j ω k α) := fun j k α =>
    (ha₁_sm j k α).mono (ℱ.le _)
  have ha₂_sm_mΩ : ∀ j k α, StronglyMeasurable (fun ω => a₂ j ω k α) := fun j k α =>
    (ha₂_sm j k α).mono (ℱ.le _)
  let c₁ (t : ℝ≥0) (x : E) (i : ℕ) (ω : Ω) (k : ℕ) : ℝ :=
    ∫ y : E, stochasticHalfKernel d (max ((t : ℝ) - (u₁ i : ℝ)) 0 + ε₁) (x - y) *
      (∑ α ∈ S₁, (spatialBox h₁ α).indicator (fun _ => a₁ i ω k α) y)
  let c₂ (t : ℝ≥0) (x : E) (i : ℕ) (ω : Ω) (k : ℕ) : ℝ :=
    ∫ y : E, stochasticHalfKernel d (max ((t : ℝ) - (u₂ i : ℝ)) 0 + ε₂) (x - y) *
      (∑ α ∈ S₂, (spatialBox h₂ α).indicator (fun _ => a₂ i ω k α) y)
  let c₁' (t : ℝ≥0) (x : E) (i : ℕ) (ω : Ω) (k : ℕ) : ℝ :=
    if k < K₁ then c₁ t x (i / 2 ^ r₁) ω k else 0
  let c₂' (t : ℝ≥0) (x : E) (i : ℕ) (ω : Ω) (k : ℕ) : ℝ :=
    if k < K₂ then c₂ t x (i / 2 ^ r₂) ω k else 0
  let E₁ (t : ℝ≥0) (x : E) (ω : Ω) (s : ℝ≥0) (k : ℕ) : ℝ :=
    cylElemIntegrand u₁ (2 ^ m₁) K₁ (c₁ t x) s ω k -
      ∫ y : E, stochasticHalfKernel d (max ((t : ℝ) - (s : ℝ)) 0 + ε₁) (x - y) * H₁ s ω k y
  let M_d (t : ℝ≥0) (x : E) (ω : Ω) (s : ℝ≥0) (k : ℕ) : ℝ :=
    (∫ y : E, stochasticHalfKernel d (max ((t : ℝ) - (s : ℝ)) 0 + ε₁) (x - y) * H₁ s ω k y) -
      ∫ y : E, stochasticHalfKernel d (max ((t : ℝ) - (s : ℝ)) 0 + ε₂) (x - y) * H₂ s ω k y
  let E₂ (t : ℝ≥0) (x : E) (ω : Ω) (s : ℝ≥0) (k : ℕ) : ℝ :=
    (∫ y : E, stochasticHalfKernel d (max ((t : ℝ) - (s : ℝ)) 0 + ε₂) (x - y) * H₂ s ω k y) -
      cylElemIntegrand u₂ (2 ^ m₂) K₂ (c₂ t x) s ω k
  have hG_meas (G : ℝ≥0 → E → Ω → ℝ≥0 → ℕ → ℝ)
      (hGm : ∀ k, Measurable (fun q : (ℝ≥0 × E) × (Ω × ℝ≥0) => G q.1.1 q.1.2 q.2.1 q.2.2 k)) :
      Measurable (fun q : (ℝ≥0 × E) × Ω =>
        (∫⁻ s in Set.Ioc (0 : ℝ≥0) q.1.1, ∑' k : ℕ, ‖G q.1.1 q.1.2 q.2 s k‖ₑ ^ (2 : ℝ)
          ∂nnvolume) ^ (p / 2)) := by
    have hsum : Measurable (fun q : ((ℝ≥0 × E) × Ω) × ℝ≥0 =>
        {r : ((ℝ≥0 × E) × Ω) × ℝ≥0 | r.2 ∈ Set.Ioc (0 : ℝ≥0) r.1.1.1}.indicator
          (fun r => ∑' k : ℕ, ‖G r.1.1.1 r.1.1.2 r.1.2 r.2 k‖ₑ ^ (2 : ℝ)) q) := by
      refine (Measurable.tsum fun (k : ℕ) => ((hGm k).comp
        (measurable_fst.comp measurable_fst |>.prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).eNorm.pow_const
            (2 : ℝ)).indicator ?_
      exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd
          (measurable_fst.comp (measurable_fst.comp measurable_fst)))
    have hlin := hsum.lintegral_prod_right' (ν := nnvolume)
    have heq : (fun q : (ℝ≥0 × E) × Ω =>
          ∫⁻ s in Set.Ioc (0 : ℝ≥0) q.1.1, ∑' k : ℕ, ‖G q.1.1 q.1.2 q.2 s k‖ₑ ^ (2 : ℝ)
            ∂nnvolume) =
        fun q => ∫⁻ s : ℝ≥0, {r : ((ℝ≥0 × E) × Ω) × ℝ≥0 |
          r.2 ∈ Set.Ioc (0 : ℝ≥0) r.1.1.1}.indicator
            (fun r => ∑' k : ℕ, ‖G r.1.1.1 r.1.1.2 r.1.2 r.2 k‖ₑ ^ (2 : ℝ)) (q, s) ∂nnvolume := by
      ext q; rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ Set.Ioc (0 : ℝ≥0) q.1.1
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (q, s) ∈ _ from hs)]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (q, s) ∉ _ from hs)]
    exact (heq.symm ▸ hlin).pow_const (p / 2)
  have hE₁_m : Measurable (fun q : (ℝ≥0 × E) × Ω =>
      (∫⁻ s in Set.Ioc (0 : ℝ≥0) q.1.1, ∑' k : ℕ, ‖E₁ q.1.1 q.1.2 q.2 s k‖ₑ ^ (2 : ℝ)
        ∂nnvolume) ^ (p / 2)) :=
    hG_meas E₁ fun k =>
      (measurable_cylElemIntegrand_disc T m₁ K₁ (h := h₁) hε₁ S₁ a₁ ha₁_sm_mΩ k).sub
        (measurable_stochasticHalfKernel_conv_spatialElemField T m₁ K₁ (h := h₁) hε₁ S₁ a₁
          ha₁_sm_mΩ k)
  have hM_m : Measurable (fun q : (ℝ≥0 × E) × Ω =>
      (∫⁻ s in Set.Ioc (0 : ℝ≥0) q.1.1, ∑' k : ℕ, ‖M_d q.1.1 q.1.2 q.2 s k‖ₑ ^ (2 : ℝ)
        ∂nnvolume) ^ (p / 2)) :=
    hG_meas M_d fun k =>
      (measurable_stochasticHalfKernel_conv_spatialElemField T m₁ K₁ (h := h₁) hε₁ S₁ a₁
        ha₁_sm_mΩ k).sub
        (measurable_stochasticHalfKernel_conv_spatialElemField T m₂ K₂ (h := h₂) hε₂ S₂ a₂
          ha₂_sm_mΩ k)
  have hE₂_m : Measurable (fun q : (ℝ≥0 × E) × Ω =>
      (∫⁻ s in Set.Ioc (0 : ℝ≥0) q.1.1, ∑' k : ℕ, ‖E₂ q.1.1 q.1.2 q.2 s k‖ₑ ^ (2 : ℝ)
        ∂nnvolume) ^ (p / 2)) :=
    hG_meas E₂ fun k =>
      (measurable_stochasticHalfKernel_conv_spatialElemField T m₂ K₂ (h := h₂) hε₂ S₂ a₂
        ha₂_sm_mΩ k).sub
        (measurable_cylElemIntegrand_disc T m₂ K₂ (h := h₂) hε₂ S₂ a₂ ha₂_sm_mΩ k)
  have hdiff_m : Measurable (fun q : (ℝ≥0 × E) × Ω =>
      ‖elemStochConv d β T m₁ K₁ h₁ S₁ a₁ ε₁ q.1.1 q.2 q.1.2 -
        elemStochConv d β T m₂ K₂ h₂ S₂ a₂ ε₂ q.1.1 q.2 q.1.2‖ₑ ^ p) :=
    (((stronglyMeasurable_elemStochConv hε₁ hβ_sm hβ_cont ha₁_sm_mΩ).sub
        (stronglyMeasurable_elemStochConv hε₂ hβ_sm hβ_cont ha₂_sm_mΩ)).measurable.comp
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).eNorm.pow_const p
  have hpt_bdg (t : ℝ≥0) (x : E) :
      ∫⁻ ω, ‖elemStochConv d β T m₁ K₁ h₁ S₁ a₁ ε₁ t ω x -
          elemStochConv d β T m₂ K₂ h₂ S₂ a₂ ε₂ t ω x‖ₑ ^ p ∂P ≤
        ENNReal.ofReal (bdgConst p * (3 : ℝ) ^ (3 * p / 2)) *
          ((∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
              (p / 2) ∂P) +
           (∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
              (p / 2) ∂P) +
           (∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
              (p / 2) ∂P)) := by
    have hsub_eq (ω : Ω) :
        elemStochConv d β T m₁ K₁ h₁ S₁ a₁ ε₁ t ω x -
          elemStochConv d β T m₂ K₂ h₂ S₂ a₂ ε₂ t ω x =
        cylElemIntegral β (dyadicTimeGrid T m) (2 ^ m) K
          (fun i ω k => c₁' t x i ω k - c₂' t x i ω k) t ω := by
      rw [elemStochConv_def, elemStochConv_def,
        cylElemIntegral_dyadic_refine β T m₁ r₁ K₁ K hK₁ (c₁ t x) t ω,
        cylElemIntegral_dyadic_refine β T m₂ r₂ K₂ K hK₂ (c₂ t x) t ω,
        hm₁, hm₂, ← cylElemIntegral_sub]
    have hc_sm (j : ℕ) (_ : j < 2 ^ m) (k : ℕ) (_ : k < K) :
        StronglyMeasurable[ℱ (dyadicTimeGrid T m j)] (fun ω => c₁' t x j ω k - c₂' t x j ω k) := by
      have h1 : StronglyMeasurable[ℱ (dyadicTimeGrid T m j)] (fun ω => c₁' t x j ω k) := by
        by_cases hk : k < K₁
        · have heq : (fun ω => c₁' t x j ω k) = fun ω => ∑ α ∈ S₁, a₁ (j / 2 ^ r₁) ω k α *
              ∫ y in spatialBox h₁ α, stochasticHalfKernel d
                (max ((t : ℝ) - (u₁ (j / 2 ^ r₁) : ℝ)) 0 + ε₁) (x - y) ∂volume := by
            ext ω; simp only [c₁', ite_eq_left hk, c₁]
            exact integral_stochasticHalfKernel_mul_boxSum
              (by linarith [le_max_right ((t : ℝ) - (u₁ (j / 2 ^ r₁) : ℝ)) 0]) S₁ _ x
          rw [heq]
          refine Finset.stronglyMeasurable_fun_sum S₁ fun α _ => ?_
          exact ((ha₁_sm (j / 2 ^ r₁) k α).mono
            (ℱ.mono (by rw [← hm₁]; exact dyadicTimeGrid_div_le T m₁ r₁ j))).mul_const _
        · have h0 : (fun ω => c₁' t x j ω k) = 0 := funext fun ω => by simp [c₁', hk]
          rw [h0]; exact stronglyMeasurable_const
      have h2 : StronglyMeasurable[ℱ (dyadicTimeGrid T m j)] (fun ω => c₂' t x j ω k) := by
        by_cases hk : k < K₂
        · have heq : (fun ω => c₂' t x j ω k) = fun ω => ∑ α ∈ S₂, a₂ (j / 2 ^ r₂) ω k α *
              ∫ y in spatialBox h₂ α, stochasticHalfKernel d
                (max ((t : ℝ) - (u₂ (j / 2 ^ r₂) : ℝ)) 0 + ε₂) (x - y) ∂volume := by
            ext ω; simp only [c₂', ite_eq_left hk, c₂]
            exact integral_stochasticHalfKernel_mul_boxSum
              (by linarith [le_max_right ((t : ℝ) - (u₂ (j / 2 ^ r₂) : ℝ)) 0]) S₂ _ x
          rw [heq]
          refine Finset.stronglyMeasurable_fun_sum S₂ fun α _ => ?_
          exact ((ha₂_sm (j / 2 ^ r₂) k α).mono
            (ℱ.mono (by rw [← hm₂]; exact dyadicTimeGrid_div_le T m₂ r₂ j))).mul_const _
        · have h0 : (fun ω => c₂' t x j ω k) = 0 := funext fun ω => by simp [c₂', hk]
          rw [h0]; exact stronglyMeasurable_const
      exact h1.sub h2
    have hc_bdd (j : ℕ) (_ : j < 2 ^ m) (k : ℕ) (_ : k < K) :
        ∃ M : ℝ, ∀ ω, |c₁' t x j ω k - c₂' t x j ω k| ≤ M := by
      refine ⟨(∑ α ∈ S₁, M₁ * |∫ y in spatialBox h₁ α, stochasticHalfKernel d
          (max ((t : ℝ) - (u₁ (j / 2 ^ r₁) : ℝ)) 0 + ε₁) (x - y) ∂volume|) +
        (∑ α ∈ S₂, M₂ * |∫ y in spatialBox h₂ α, stochasticHalfKernel d
          (max ((t : ℝ) - (u₂ (j / 2 ^ r₂) : ℝ)) 0 + ε₂) (x - y) ∂volume|), fun ω => ?_⟩
      have hb1 : |c₁' t x j ω k| ≤ ∑ α ∈ S₁, M₁ * |∫ y in spatialBox h₁ α,
          stochasticHalfKernel d (max ((t : ℝ) - (u₁ (j / 2 ^ r₁) : ℝ)) 0 + ε₁) (x - y)
            ∂volume| := by
        by_cases hk : k < K₁
        · simp only [c₁', ite_eq_left hk, c₁]
          rw [integral_stochasticHalfKernel_mul_boxSum
            (by linarith [le_max_right ((t : ℝ) - (u₁ (j / 2 ^ r₁) : ℝ)) 0]) S₁ _ x]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM₁ _ _ _ _) (abs_nonneg _)
        · simp only [c₁', ite_eq_right hk, abs_zero]
          exact Finset.sum_nonneg fun α _ =>
            mul_nonneg ((abs_nonneg _).trans (hM₁ 0 ω 0 α)) (abs_nonneg _)
      have hb2 : |c₂' t x j ω k| ≤ ∑ α ∈ S₂, M₂ * |∫ y in spatialBox h₂ α,
          stochasticHalfKernel d (max ((t : ℝ) - (u₂ (j / 2 ^ r₂) : ℝ)) 0 + ε₂) (x - y)
            ∂volume| := by
        by_cases hk : k < K₂
        · simp only [c₂', ite_eq_left hk, c₂]
          rw [integral_stochasticHalfKernel_mul_boxSum
            (by linarith [le_max_right ((t : ℝ) - (u₂ (j / 2 ^ r₂) : ℝ)) 0]) S₂ _ x]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hM₂ _ _ _ _) (abs_nonneg _)
        · simp only [c₂', ite_eq_right hk, abs_zero]
          exact Finset.sum_nonneg fun α _ =>
            mul_nonneg ((abs_nonneg _).trans (hM₂ 0 ω 0 α)) (abs_nonneg _)
      exact (abs_sub _ _).trans (add_le_add hb1 hb2)
    have hbdg := lintegral_enorm_cylElemIntegral_rpow_le hβ hβ_cont
      ((dyadicTimeGrid_monotone T m).monotoneOn _) hc_sm hc_bdd hp0 t
    simp_rw [hsub_eq]
    refine hbdg.trans ?_
    have hq_le (ω : Ω) :
        (ENNReal.ofReal (cylElemQuadVar (dyadicTimeGrid T m) (2 ^ m) K
          (fun i ω k => c₁' t x i ω k - c₂' t x i ω k) t ω)) ^ (p / 2) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (3 * p / 2)) *
          ((∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
              (p / 2) +
           (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
              (p / 2) +
           (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
              (p / 2)) := by
      rw [cylElemQuadVar_ofReal_eq_lintegral ((dyadicTimeGrid_monotone T m).monotoneOn _)]
      have hsplit (s : ℝ≥0) (k : ℕ) :
          ‖cylElemIntegrand (dyadicTimeGrid T m) (2 ^ m) K
            (fun i ω k => c₁' t x i ω k - c₂' t x i ω k) s ω k‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (2 : ℝ)) *
            (‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) + ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) +
              ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ)) := by
        have hlin : cylElemIntegrand (dyadicTimeGrid T m) (2 ^ m) K
              (fun i ω k => c₁' t x i ω k - c₂' t x i ω k) s ω k =
            E₁ t x ω s k + M_d t x ω s k + E₂ t x ω s k := by
          have hsub : cylElemIntegrand (dyadicTimeGrid T m) (2 ^ m) K
                (fun i ω k => c₁' t x i ω k - c₂' t x i ω k) s ω k =
              cylElemIntegrand (dyadicTimeGrid T m) (2 ^ m) K (c₁' t x) s ω k -
                cylElemIntegrand (dyadicTimeGrid T m) (2 ^ m) K (c₂' t x) s ω k := by
            by_cases hk : k < K
            · simp only [cylElemIntegrand_def, ite_eq_left hk, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hs : s ∈ Set.Ioc (dyadicTimeGrid T m i) (dyadicTimeGrid T m (i + 1)) <;>
                simp [hs]
            · simp [cylElemIntegrand_def, hk]
          rw [hsub, ← hm₁, ← cylElemIntegrand_dyadic_refine T m₁ r₁ K₁ K hK₁ (c₁ t x) s ω k,
            show m₁ + r₁ = m from hm₁, ← hm₂,
            ← cylElemIntegrand_dyadic_refine T m₂ r₂ K₂ K hK₂ (c₂ t x) s ω k]
          dsimp only [E₁, M_d, E₂]; ring
        rw [hlin]
        have htri : ‖E₁ t x ω s k + M_d t x ω s k + E₂ t x ω s k‖ₑ ≤
            ‖E₁ t x ω s k‖ₑ + ‖M_d t x ω s k‖ₑ + ‖E₂ t x ω s k‖ₑ :=
          (eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _)
        exact (ENNReal.rpow_le_rpow htri zero_le_two).trans (add_three_rpow_le zero_le_two)
      have htsum_le (s : ℝ≥0) :
          (∑' k : ℕ, ‖cylElemIntegrand (dyadicTimeGrid T m) (2 ^ m) K
            (fun i ω k => c₁' t x i ω k - c₂' t x i ω k) s ω k‖ₑ ^ (2 : ℝ)) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (2 : ℝ)) *
            ((∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ)) + (∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ)) +
              (∑' k : ℕ, ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ))) := by
        calc ∑' k : ℕ, _
            ≤ ∑' k : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (2 : ℝ)) *
                (‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) + ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) +
                  ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ)) := tsum_le_tsum (hsplit s)
          _ = ENNReal.ofReal ((3 : ℝ) ^ (2 : ℝ)) *
                ∑' k : ℕ, (‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) + ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) +
                  ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ)) := ENNReal.tsum_mul_left
          _ = _ := by rw [tsum_add, tsum_add]
      have hpair_s (G : ℝ≥0 → E → Ω → ℝ≥0 → ℕ → ℝ)
          (hGm : ∀ k, Measurable (fun q : (ℝ≥0 × E) × (Ω × ℝ≥0) => G q.1.1 q.1.2 q.2.1 q.2.2 k)) :
          Measurable (fun s : ℝ≥0 => ∑' k : ℕ, ‖G t x ω s k‖ₑ ^ (2 : ℝ)) :=
        Measurable.tsum fun (k : ℕ) => ((hGm k).comp ((measurable_const (a := (t, x))).prodMk
          ((measurable_const (a := ω)).prodMk measurable_id))).eNorm.pow_const (2 : ℝ)
      have hmE₁ := hpair_s E₁ fun k =>
        (measurable_cylElemIntegrand_disc T m₁ K₁ (h := h₁) hε₁ S₁ a₁ ha₁_sm_mΩ k).sub
          (measurable_stochasticHalfKernel_conv_spatialElemField T m₁ K₁ (h := h₁) hε₁ S₁ a₁
            ha₁_sm_mΩ k)
      have hmM := hpair_s M_d fun k =>
        (measurable_stochasticHalfKernel_conv_spatialElemField T m₁ K₁ (h := h₁) hε₁ S₁ a₁
          ha₁_sm_mΩ k).sub
          (measurable_stochasticHalfKernel_conv_spatialElemField T m₂ K₂ (h := h₂) hε₂ S₂ a₂
            ha₂_sm_mΩ k)
      have hmE₂ := hpair_s E₂ fun k =>
        (measurable_stochasticHalfKernel_conv_spatialElemField T m₂ K₂ (h := h₂) hε₂ S₂ a₂
          ha₂_sm_mΩ k).sub
          (measurable_cylElemIntegrand_disc T m₂ K₂ (h := h₂) hε₂ S₂ a₂ ha₂_sm_mΩ k)
      have hmE₁M : Measurable (fun s : ℝ≥0 =>
          (∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ)) + (∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ))) :=
        hmE₁.add hmM
      have hint_le : ∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ,
            ‖cylElemIntegrand (dyadicTimeGrid T m) (2 ^ m) K
              (fun i ω k => c₁' t x i ω k - c₂' t x i ω k) s ω k‖ₑ ^ (2 : ℝ) ∂nnvolume ≤
          ENNReal.ofReal ((3 : ℝ) ^ (2 : ℝ)) *
            ((∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) +
             (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) +
             (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume)) := by
        calc ∫⁻ s in Set.Ioc (0 : ℝ≥0) t, _ ∂nnvolume
            ≤ ∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ENNReal.ofReal ((3 : ℝ) ^ (2 : ℝ)) *
                ((∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ)) + (∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ)) +
                  (∑' k : ℕ, ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ))) ∂nnvolume :=
              lintegral_mono htsum_le
          _ = _ := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_add_left hmE₁M, lintegral_add_left hmE₁]
      calc (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, _ ∂nnvolume) ^ (p / 2)
          ≤ (ENNReal.ofReal ((3 : ℝ) ^ (2 : ℝ)) *
              ((∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) +
               (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) +
               (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume))) ^
                (p / 2) := ENNReal.rpow_le_rpow hint_le hp2_pos.le
        _ = ENNReal.ofReal ((3 : ℝ) ^ p) *
              ((∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) +
               (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) +
               (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume)) ^
                (p / 2) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp2_pos.le,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hp2_pos.le,
              ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (p / 2) = p by ring]
        _ ≤ ENNReal.ofReal ((3 : ℝ) ^ p) * (ENNReal.ofReal ((3 : ℝ) ^ (p / 2)) *
              ((∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                  (p / 2) +
               (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                  (p / 2) +
               (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                  (p / 2))) := mul_le_mul_right (add_three_rpow_le hp2_pos.le) _
        _ = _ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), show p + p / 2 = 3 * p / 2 by ring]
    have hm1 : Measurable (fun ω : Ω =>
        (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^ (p / 2)) :=
      hE₁_m.comp ((measurable_const (a := (t, x))).prodMk measurable_id)
    have hm2 : Measurable (fun ω : Ω =>
        (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^ (p / 2)) :=
      hM_m.comp ((measurable_const (a := (t, x))).prodMk measurable_id)
    have hm12 : Measurable (fun ω : Ω =>
        (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^ (p / 2) +
        (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^ (p / 2)) :=
      hm1.add hm2
    calc ENNReal.ofReal (bdgConst p) *
            ∫⁻ ω, ENNReal.ofReal (cylElemQuadVar (dyadicTimeGrid T m) (2 ^ m) K
              (fun i ω k => c₁' t x i ω k - c₂' t x i ω k) t ω) ^ (p / 2) ∂P
        ≤ ENNReal.ofReal (bdgConst p) *
            ∫⁻ ω, ENNReal.ofReal ((3 : ℝ) ^ (3 * p / 2)) *
              ((∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                  (p / 2) +
               (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                  (p / 2) +
               (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                  (p / 2)) ∂P := mul_le_mul_right (lintegral_mono hq_le) _
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul (bdgConst_nonneg p),
            lintegral_add_left hm12, lintegral_add_left hm1]
  have hmax_eq (t s : ℝ≥0) (hs : s ∈ Set.Ioc (0 : ℝ≥0) t) :
      max ((t : ℝ) - (s : ℝ)) 0 = (t : ℝ) - (s : ℝ) :=
    max_eq_left (sub_nonneg.mpr (show (s : ℝ) ≤ t from hs.2))
  have hE₁_bd : ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
      (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^ (p / 2)
        ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal ((L₁ * ((T : ℝ) / (2 : ℝ) ^ m₁)) ^ p * (T : ℝ) ^ (p / 2)) *
        ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
          (∑' k : ℕ, ‖H₁ s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P := by
    have hcongr : ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
        (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^ (p / 2)
          ∂volume ∂nnvolume ∂P =
        ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
          (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖cylElemIntegrand u₁ (2 ^ m₁) K₁ (c₁ t x) s ω k -
            ∫ y : E, stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₁) (x - y) * H₁ s ω k y‖ₑ ^
              (2 : ℝ) ∂nnvolume) ^ (p / 2) ∂volume ∂nnvolume ∂P := by
      refine lintegral_congr fun ω => lintegral_congr fun t => lintegral_congr fun x => ?_
      congr 1
      exact setLIntegral_congr_fun measurableSet_Ioc fun s hs => by
        dsimp only [E₁]; rw [hmax_eq t s hs]
    rw [hcongr]
    exact lintegral_timeDiscError_rpow_le hT hp hε₁ hL₁ hmesh₁ hLip₁
  have hE₂_bd : ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
      (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^ (p / 2)
        ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal ((L₂ * ((T : ℝ) / (2 : ℝ) ^ m₂)) ^ p * (T : ℝ) ^ (p / 2)) *
        ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
          (∑' k : ℕ, ‖H₂ s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P := by
    have hcongr : ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
        (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^ (p / 2)
          ∂volume ∂nnvolume ∂P =
        ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
          (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖cylElemIntegrand u₂ (2 ^ m₂) K₂ (c₂ t x) s ω k -
            ∫ y : E, stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₂) (x - y) * H₂ s ω k y‖ₑ ^
              (2 : ℝ) ∂nnvolume) ^ (p / 2) ∂volume ∂nnvolume ∂P := by
      refine lintegral_congr fun ω => lintegral_congr fun t => lintegral_congr fun x => ?_
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      refine tsum_congr fun k => ?_
      dsimp only [E₂]; rw [hmax_eq t s hs, eNorm_sub_rev]
    rw [hcongr]
    exact lintegral_timeDiscError_rpow_le hT hp hε₂ hL₂ hmesh₂ hLip₂
  have hM_bd : ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
      (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^ (p / 2)
        ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal (C_sq * ((T : ℝ) ^ (p / 2) + 1)) *
        ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
          (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ H₁ s ω k) y - (heatKernel ε₂ ⋆ H₂ s ω k) y‖ₑ ^
            (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P := by
    have hcongr : ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
        (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^ (p / 2)
          ∂volume ∂nnvolume ∂P =
        ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
          (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖∫ y : E,
            (stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₁) (x - y) * H₁ s ω k y -
              stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₂) (x - y) * H₂ s ω k y)‖ₑ ^
              (2 : ℝ) ∂nnvolume) ^ (p / 2) ∂volume ∂nnvolume ∂P := by
      refine lintegral_congr fun ω => lintegral_congr fun t => lintegral_congr fun x => ?_
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => tsum_congr fun k => ?_
      dsimp only [M_d]; rw [hmax_eq t s hs]
      have hint (m₀ K₀ : ℕ) (h₀ ε₀ : ℝ) (hε₀ : 0 < ε₀) (S₀ : Finset (Fin d → ℤ))
          (a₀ : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ) :
          Integrable (fun y : E => stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) (x - y) *
            spatialElemField (dyadicTimeGrid T m₀) (2 ^ m₀) K₀ h₀ S₀ a₀ s ω k y) volume := by
        have hv : 0 < (t : ℝ) - (s : ℝ) + ε₀ := by linarith [show (s : ℝ) ≤ t from hs.2]
        by_cases hk : k < K₀
        · have heq : (fun y : E => stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) (x - y) *
              spatialElemField (dyadicTimeGrid T m₀) (2 ^ m₀) K₀ h₀ S₀ a₀ s ω k y) =
            fun y => ∑ j ∈ range (2 ^ m₀), (Set.Ioc (dyadicTimeGrid T m₀ j)
              (dyadicTimeGrid T m₀ (j + 1))).indicator (fun _ => ∑ α ∈ S₀,
                (spatialBox h₀ α).indicator (fun y => a₀ j ω k α *
                  stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) (x - y)) y) s := by
            ext y; rw [spatialElemField_eq_cylElemIntegrand, cylElemIntegrand_def, ite_eq_left hk,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : s ∈ Set.Ioc (dyadicTimeGrid T m₀ j) (dyadicTimeGrid T m₀ (j + 1))
            · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj, Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => ?_
              by_cases hy : y ∈ spatialBox h₀ α <;> simp [hy, mul_comm]
            · simp [hj]
          rw [heq]
          refine integrable_finsetSum _ fun j _ => ?_
          by_cases hj : s ∈ Set.Ioc (dyadicTimeGrid T m₀ j) (dyadicTimeGrid T m₀ (j + 1))
          · simp_rw [Set.indicator_of_mem hj]
            exact integrable_finsetSum S₀ fun α _ =>
              (((integrable_stochasticHalfKernel (d := d) hv).comp_sub_left x).const_mul _
                ).indicator (measurableSet_spatialBox h₀ α)
          · simp_rw [Set.indicator_of_notMem hj]; exact integrable_zero _ _ _
        · have h0 : (fun y : E => stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) (x - y) *
              spatialElemField (dyadicTimeGrid T m₀) (2 ^ m₀) K₀ h₀ S₀ a₀ s ω k y) = 0 := by
            ext y; simp [spatialElemField_of_ge _ _ _ _ _ _ _ _ (not_lt.mp hk) y]
          rw [h0]; exact integrable_zero _ _ _
      rw [← integral_sub (hint m₁ K₁ h₁ ε₁ hε₁ S₁ a₁) (hint m₂ K₂ h₂ ε₂ hε₂ S₂ a₂)]
    rw [hcongr]
    exact lintegral_mainStochSquare_rpow_le hp hε₁ hε₂ hh₁ hh₂ hSq
  have hE₁_P : Measurable (fun z : ℝ≥0 × E => ∫⁻ ω,
      (∫⁻ s in Set.Ioc (0 : ℝ≥0) z.1, ∑' k : ℕ, ‖E₁ z.1 z.2 ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
        (p / 2) ∂P) := hE₁_m.lintegral_prod_right'
  have hM_P : Measurable (fun z : ℝ≥0 × E => ∫⁻ ω,
      (∫⁻ s in Set.Ioc (0 : ℝ≥0) z.1, ∑' k : ℕ, ‖M_d z.1 z.2 ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
        (p / 2) ∂P) := hM_m.lintegral_prod_right'
  have hE₂_P : Measurable (fun z : ℝ≥0 × E => ∫⁻ ω,
      (∫⁻ s in Set.Ioc (0 : ℝ≥0) z.1, ∑' k : ℕ, ‖E₂ z.1 z.2 ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
        (p / 2) ∂P) := hE₂_m.lintegral_prod_right'
  rw [← lintegral_txω_eq_ωtx hdiff_m]
  calc ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ∫⁻ ω,
          ‖elemStochConv d β T m₁ K₁ h₁ S₁ a₁ ε₁ t ω x -
            elemStochConv d β T m₂ K₂ h₂ S₂ a₂ ε₂ t ω x‖ₑ ^ p ∂P ∂volume ∂nnvolume
      ≤ ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
          ENNReal.ofReal (bdgConst p * (3 : ℝ) ^ (3 * p / 2)) *
            ((∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                (p / 2) ∂P) +
             (∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                (p / 2) ∂P) +
             (∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                (p / 2) ∂P)) ∂volume ∂nnvolume :=
        lintegral_mono fun t => lintegral_mono fun x => hpt_bdg t x
    _ = ENNReal.ofReal (bdgConst p * (3 : ℝ) ^ (3 * p / 2)) *
          ((∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ∫⁻ ω,
              (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                (p / 2) ∂P ∂volume ∂nnvolume) +
           (∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ∫⁻ ω,
              (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                (p / 2) ∂P ∂volume ∂nnvolume) +
           (∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E, ∫⁻ ω,
              (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                (p / 2) ∂P ∂volume ∂nnvolume)) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
        have hsum_tx : (∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
              (∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                  (p / 2) ∂P) +
              (∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                  (p / 2) ∂P) +
              (∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                  (p / 2) ∂P) ∂volume ∂nnvolume) =
            ∫⁻ z : ℝ≥0 × E,
              ((∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ≥0) z.1, ∑' k : ℕ, ‖E₁ z.1 z.2 ω s k‖ₑ ^ (2 : ℝ)
                  ∂nnvolume) ^ (p / 2) ∂P) +
               (∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ≥0) z.1, ∑' k : ℕ, ‖M_d z.1 z.2 ω s k‖ₑ ^ (2 : ℝ)
                  ∂nnvolume) ^ (p / 2) ∂P) +
               (∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ≥0) z.1, ∑' k : ℕ, ‖E₂ z.1 z.2 ω s k‖ₑ ^ (2 : ℝ)
                  ∂nnvolume) ^ (p / 2) ∂P)) ∂(μT.prod volume) :=
          (lintegral_prod _ ((hE₁_P.add hM_P).add hE₂_P).aemeasurable).symm
        have hE₁M_P : Measurable (fun z : ℝ≥0 × E =>
            (∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ≥0) z.1, ∑' k : ℕ, ‖E₁ z.1 z.2 ω s k‖ₑ ^ (2 : ℝ)
                ∂nnvolume) ^ (p / 2) ∂P) +
            (∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ≥0) z.1, ∑' k : ℕ, ‖M_d z.1 z.2 ω s k‖ₑ ^ (2 : ℝ)
                ∂nnvolume) ^ (p / 2) ∂P)) := hE₁_P.add hM_P
        rw [hsum_tx, lintegral_add_left hE₁M_P, lintegral_add_left hE₁_P,
          lintegral_prod _ hE₁_P.aemeasurable, lintegral_prod _ hM_P.aemeasurable,
          lintegral_prod _ hE₂_P.aemeasurable]
    _ = ENNReal.ofReal (bdgConst p * (3 : ℝ) ^ (3 * p / 2)) *
          ((∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
              (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₁ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                (p / 2) ∂volume ∂nnvolume ∂P) +
           (∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
              (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖M_d t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                (p / 2) ∂volume ∂nnvolume ∂P) +
           (∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
              (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E₂ t x ω s k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^
                (p / 2) ∂volume ∂nnvolume ∂P)) := by
        rw [lintegral_txω_eq_ωtx hE₁_m, lintegral_txω_eq_ωtx hM_m, lintegral_txω_eq_ωtx hE₂_m]
    _ ≤ _ := mul_le_mul_right (add_le_add (add_le_add hE₁_bd hM_bd) hE₂_bd) _

/-- **Single-field `L^p(Ω × (0, T] × ℝ^d)` BDG bound** for `elemStochConv`, obtained by
specializing `lintegral_enorm_elemStochConv_sub_rpow_le` to the zero second field and using
`lintegral_heatKernel_conv_ell2_rpow_le`. -/
theorem lintegral_enorm_elemStochConv_rpow_le
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hT : 0 < T)
    (hβ : IsCylindricalPreBrownian ℱ β P) (hβ_cont : ∀ k ω, Continuous (fun t => β k t ω))
    {p C_sq ε₀ L h₀ : ℝ} (hp : 2 ≤ p) (hCsq : 0 ≤ C_sq) (hε₀ : 0 < ε₀) (hL : 0 < L) (hh₀ : 0 < h₀)
    (hSq : ∀ {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ k, AEStronglyMeasurable (H k) volume) →
      ∫⁻ z, eStochasticSquareOp d (T : ℝ) H z ^ p ∂volume ≤
        ENNReal.ofReal (C_sq * ((T : ℝ) ^ (p / 2) + 1)) * ∫⁻ z, seqL2ENorm H z ^ p ∂volume)
    {m₀ K₀ : ℕ} {S₀ : Finset (Fin d → ℤ)} {a₀ : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ}
    (ha₀_sm : ∀ j k α, StronglyMeasurable[ℱ (dyadicTimeGrid T m₀ j)] (fun ω => a₀ j ω k α))
    (ha₀_bdd : ∃ M : ℝ, ∀ j ω k α, |a₀ j ω k α| ≤ M)
    (hmesh : (T : ℝ) / (2 : ℝ) ^ m₀ ≤ ε₀)
    (hLip : ∀ a b : ℝ, ε₀ ≤ a → ε₀ ≤ b → |b - a| ≤ ε₀ →
      ∫ z : EuclideanSpace ℝ (Fin d),
        |stochasticHalfKernel d b z - stochasticHalfKernel d a z| ≤ L * |b - a|) :
    let H := spatialElemField (dyadicTimeGrid T m₀) (2 ^ m₀) K₀ h₀ S₀ a₀
    ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      ‖elemStochConv d β T m₀ K₀ h₀ S₀ a₀ ε₀ t ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal (bdgConst p * (3 : ℝ) ^ (3 * p / 2) *
        ((L * ((T : ℝ) / (2 : ℝ) ^ m₀)) ^ p * (T : ℝ) ^ (p / 2) +
          C_sq * ((T : ℝ) ^ (p / 2) + 1))) *
        ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
          (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P := by
  intro H
  let E := EuclideanSpace ℝ (Fin d)
  have hp2_pos : 0 < p / 2 := by linarith
  have hsub := lintegral_enorm_elemStochConv_sub_rpow_le hT hβ hβ_cont hp hε₀ hε₀ hL hL hh₀ hh₀
    hSq (m₁ := m₀) (K₁ := K₀) (m₂ := m₀) (K₂ := 0) (S₁ := S₀) (S₂ := ∅) (a₁ := a₀)
    (a₂ := fun _ _ _ _ => 0) ha₀_sm (fun _ _ _ => stronglyMeasurable_const) ha₀_bdd
    ⟨0, fun _ _ _ _ => by simp⟩ hmesh hmesh hLip hLip
  have hzero_conv (t : ℝ≥0) (ω : Ω) (x : E) :
      elemStochConv d β T m₀ 0 h₀ ∅ (fun _ _ _ _ => 0) ε₀ t ω x = 0 := by
    simp [elemStochConv_def, cylElemIntegral_def]
  have hzero_H (s : ℝ≥0) (ω : Ω) (k : ℕ) (y : E) :
      spatialElemField (dyadicTimeGrid T m₀) (2 ^ m₀) 0 h₀ ∅ (fun _ _ _ _ => 0) s ω k y = 0 :=
    spatialElemField_of_ge _ _ _ _ _ _ _ _ (Nat.zero_le k) y
  have hzero_conv_H (s : ℝ≥0) (ω : Ω) (k : ℕ) (y : E) :
      (heatKernel ε₀ ⋆ spatialElemField (dyadicTimeGrid T m₀) (2 ^ m₀) 0 h₀ ∅
        (fun _ _ _ _ => 0) s ω k) y = 0 := by
    have : spatialElemField (dyadicTimeGrid T m₀) (2 ^ m₀) 0 h₀ ∅ (fun _ _ _ _ => 0) s ω k = 0 :=
      funext (hzero_H s ω k)
    simp [this, convolution_def]
  simp_rw [hzero_conv, sub_zero, hzero_conv_H, sub_zero, hzero_H, eNorm_zero,
    ENNReal.zero_rpow_of_pos two_pos, tsum_zero, ENNReal.zero_rpow_of_pos hp2_pos,
    lintegral_zero, mul_zero, add_zero] at hsub
  have hcontr : ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
      (∑' k : ℕ, ‖(heatKernel ε₀ ⋆ H s ω k) y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P ≤
      ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
        (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P := by
    refine lintegral_mono fun ω => lintegral_mono fun s =>
      lintegral_heatKernel_conv_ell2_rpow_le hε₀ hp fun k => ?_
    by_cases hk : k < K₀
    · have heq : H s ω k = fun y => ∑ j ∈ range (2 ^ m₀),
          (Set.Ioc (dyadicTimeGrid T m₀ j) (dyadicTimeGrid T m₀ (j + 1))).indicator
            (fun _ => ∑ α ∈ S₀, (spatialBox h₀ α).indicator (fun _ => a₀ j ω k α) y) s := by
        ext y; exact (spatialElemField_eq_cylElemIntegrand _ _ _ _ _ _ _ _ _ _).trans
          (by rw [cylElemIntegrand_def, ite_eq_left hk])
      rw [heq]
      refine (Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_).aestronglyMeasurable
      by_cases hj : s ∈ Set.Ioc (dyadicTimeGrid T m₀ j) (dyadicTimeGrid T m₀ (j + 1))
      · simp_rw [Set.indicator_of_mem hj]
        exact Finset.stronglyMeasurable_fun_sum S₀ fun α _ =>
          stronglyMeasurable_const.indicator (measurableSet_spatialBox h₀ α)
      · simp_rw [Set.indicator_of_notMem hj]; exact stronglyMeasurable_const
    · have : H s ω k = 0 := funext fun y =>
        spatialElemField_of_ge _ _ _ _ _ _ _ _ (not_lt.mp hk) y
      rw [this]; exact aestronglyMeasurable_const
  refine hsub.trans ?_
  calc ENNReal.ofReal (bdgConst p * (3 : ℝ) ^ (3 * p / 2)) *
          (ENNReal.ofReal ((L * ((T : ℝ) / (2 : ℝ) ^ m₀)) ^ p * (T : ℝ) ^ (p / 2)) *
              ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
                (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P +
            ENNReal.ofReal (C_sq * ((T : ℝ) ^ (p / 2) + 1)) *
              ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
                (∑' k : ℕ, ‖(heatKernel ε₀ ⋆ H s ω k) y‖ₑ ^ (2 : ℝ)) ^ (p / 2)
                  ∂volume ∂nnvolume ∂P)
      ≤ ENNReal.ofReal (bdgConst p * (3 : ℝ) ^ (3 * p / 2)) *
          (ENNReal.ofReal ((L * ((T : ℝ) / (2 : ℝ) ^ m₀)) ^ p * (T : ℝ) ^ (p / 2)) *
              ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
                (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P +
            ENNReal.ofReal (C_sq * ((T : ℝ) ^ (p / 2) + 1)) *
              ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
                (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P) :=
        mul_le_mul_right (add_le_add_right (mul_le_mul_right hcontr _) _) _
    _ = _ := by
        rw [← add_mul, ← mul_assoc,
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hCsq (by positivity)),
          ← ENNReal.ofReal_mul (mul_nonneg (bdgConst_nonneg p) (by positivity))]

end StochConvDiffBound

end ProbabilityTheory
