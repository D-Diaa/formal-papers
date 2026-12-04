module

public import PaperLib.MeasureTheory.OptimalTransport.GeneralizedWasserstein
public import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
public import PaperLib.Probability.FunctionalLimit.ConvergenceModes

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.MeasureTheory.OptimalTransport.Chain

/-!
# Topology, Completeness, Support Enlargement, and Flow Stability of Generalized Wasserstein

Develops the topological, metric, support-enlargement, and pushforward-stability theory of the
Piccoli–Rossi generalized $p$-Wasserstein distance `genWassersteinEDist` and `genWassersteinDist`:

1. **Equivalence of $W_p^{a,b}$ and $W_1^{a,b}$ convergence and Cauchy conditions (`1 ≤ p < ∞`)**:
   along any filter, convergence to a finite measure and the product-filter Cauchy condition under
   `genWassersteinEDist` (and `genWassersteinDist`) are independent of `p ∈ [1, ∞)`.
2. **Sharp optimal sub-coupling distance and support-enlargement bounds**: every optimal
   sub-coupling `π` attaining `genWassersteinEDist a b p μ ν` is supported on pairs at distance at
   most the sharp threshold `R` (reducing to the exact unconditional threshold `2 * a / b` at
   `p = 1`), yielding quantitative `Metric.cthickening` tail-transfer and support-enlargement
   corollaries.
3. **Metrization of narrow and tight vague convergence (`1 ≤ p < ∞`)**: on separable Borel
   pseudometric spaces, convergence in `genWassersteinEDist` / `genWassersteinDist` along any
   filter is equivalent to narrow convergence in `FiniteMeasure X`; on locally compact Polish
   metric spaces, sequential convergence is equivalent to `TendstoVaguely` together with
   `IsTightMeasureSet`.
4. **Completeness (`1 ≤ p < ∞`)**: on every complete separable metric space, every Cauchy sequence
   of finite Borel measures for `genWassersteinEDist` / `genWassersteinDist` converges to a finite
   Borel measure (via countable chain gluing on the truncated metric `min edist (2a/b)`).
5. **Lipschitz pushforward, displacement, and ODE flow stability**: general spatial Lipschitz,
   displacement, and two-map perturbation bounds for `genWassersteinEDist` (preserving the exact
   transport weight `b`), specialized to `ODE.globalSolution` and `ODE.nonautonomousFlow` together
   with a sharpness witness on `ℝ`.

## Main declarations

- **Exponent equivalence**: `MeasureTheory.tendsto_genWassersteinDist_zero_iff_edist`,
  `MeasureTheory.tendsto_genWassersteinEDist_iff_one`,
  `MeasureTheory.tendsto_genWassersteinDist_iff_one`,
  `MeasureTheory.tendsto_genWassersteinEDist_prod_iff_one`,
  `MeasureTheory.tendsto_genWassersteinDist_prod_iff_one`.
- **Optimal sub-coupling distance & support enlargement**:
  `MeasureTheory.ae_edist_le_of_eq_genWassersteinEDist`,
  `MeasureTheory.ae_edist_le_two_mul_div_of_eq_genWassersteinEDist_one`,
  `MeasureTheory.ae_edist_le_rpow_of_eq_genWassersteinEDist`,
  `MeasureTheory.snd_compl_cthickening_le_fst_compl`,
  `MeasureTheory.measure_compl_cthickening_le_of_eq_genWassersteinEDist`,
  `MeasureTheory.measure_compl_cthickening_le_genWassersteinEDist_one`,
  `MeasureTheory.exists_le_compl_cthickening_eq_zero_of_eq_genWassersteinEDist_one`.
- **Topological metrization**: `MeasureTheory.genWassersteinEDist_le_add_etvDist_right`,
  `MeasureTheory.genWassersteinEDist_smul_right_le`,
  `MeasureTheory.tendsto_genWassersteinEDist_iff_tendsto_finiteMeasure`,
  `MeasureTheory.tendsto_genWassersteinDist_iff_tendsto_finiteMeasure`,
  `MeasureTheory.tendsto_finiteMeasure_iff_tendstoVaguely_and_isTightMeasureSet`,
  `MeasureTheory.tendsto_genWassersteinEDist_iff_tendstoVaguely_and_isTightMeasureSet`,
  `MeasureTheory.tendsto_genWassersteinDist_iff_tendstoVaguely_and_isTightMeasureSet`.
- **Completeness**: `MeasureTheory.exists_isFiniteMeasure_tendsto_genWassersteinEDist_of_cauchy`,
  `MeasureTheory.exists_isFiniteMeasure_tendsto_genWassersteinDist_of_cauchy`.
- **Pushforward & ODE flow stability**: `MeasureTheory.genWassersteinEDist_map_le_mul`,
  `MeasureTheory.genWassersteinEDist_self_map_le`,
  `MeasureTheory.genWassersteinEDist_self_map_top_le`,
  `MeasureTheory.genWassersteinEDist_map_perturbation_le`,
  `MeasureTheory.genWassersteinEDist_map_globalSolution_le`,
  `MeasureTheory.genWassersteinEDist_self_map_globalSolution_le`,
  `MeasureTheory.genWassersteinEDist_dirac_zero_map_globalSolution_const_one`,
  `MeasureTheory.genWassersteinEDist_map_globalSolution_perturbation_le`,
  `MeasureTheory.genWassersteinEDist_map_globalSolution_perturbation_le_exp_mul`,
  `MeasureTheory.genWassersteinEDist_map_nonautonomousFlow_le`,
  `MeasureTheory.genWassersteinEDist_self_map_nonautonomousFlow_le`,
  `MeasureTheory.genWassersteinEDist_map_nonautonomousFlow_perturbation_le`,
  `MeasureTheory.genWassersteinEDist_map_nonautonomousFlow_perturbation_le_exp_mul`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric ProbabilityTheory Set
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal Topology

namespace MeasureTheory

private lemma tendsto_div_const_zero {ι : Type*} {l : Filter ι} {f : ι → ℝ≥0∞}
    (c : ℝ≥0∞) (hc : c ≠ 0) (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun i ↦ f i / c) l (𝓝 0) := by
  simpa [Function.comp_def, ENNReal.zero_div] using
    ((ENNReal.continuous_div_const c hc).continuousAt.tendsto).comp hf

private lemma tendsto_const_mul_zero {ι : Type*} {l : Filter ι} {f : ι → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : c ≠ ∞) (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun i ↦ c * f i) l (𝓝 0) := by
  simpa [Function.comp_def] using (ENNReal.continuous_const_mul hc).continuousAt.tendsto.comp hf

/-! ### 1. Equivalence of `W_p^{a,b}` and `W_1^{a,b}` convergence and Cauchy conditions -/

section ExponentEquiv

variable {X ι : Type*} [MeasurableSpace X] [EDist X]

private lemma tendsto_add_const_mul_rpow_zero {l : Filter ι} {f : ι → ℝ≥0∞}
    {C : ℝ≥0∞} (hC : C ≠ ∞) {θ : ℝ} (hθ : 0 < θ) (hf : Tendsto f l (𝓝 0)) :
    Tendsto (fun i ↦ f i + C * f i ^ θ) l (𝓝 0) := by
  have hc : Continuous fun t : ℝ≥0∞ ↦ C * t ^ θ :=
    (ENNReal.continuous_const_mul hC).comp (ENNReal.continuous_rpow_const (y := θ))
  simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hθ] using
    hf.add (hc.continuousAt.tendsto.comp hf)

/-- **Bridge between real and extended convergence to `0`**: for finite weights `a, b : ℝ≥0` and
finite measures, `genWassersteinDist a b p (μs i) (νs i) → 0` iff
`genWassersteinEDist a b p (μs i) (νs i) → 0`. -/
theorem tendsto_genWassersteinDist_zero_iff_edist {a b : ℝ≥0} {p : ℝ≥0∞} {l : Filter ι}
    {μs νs : ι → Measure X} [∀ i, IsFiniteMeasure (μs i)] [∀ i, IsFiniteMeasure (νs i)] :
    Tendsto (fun i ↦ genWassersteinDist a b p (μs i) (νs i)) l (𝓝 0) ↔
      Tendsto (fun i ↦ genWassersteinEDist a b p (μs i) (νs i)) l (𝓝 0) :=
  ⟨fun h ↦ by
      simpa [Function.comp_def, ofReal_genWassersteinDist] using
        (ENNReal.continuous_ofReal.tendsto 0).comp h,
   fun h ↦ by
      simpa [Function.comp_def, genWassersteinDist_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h⟩

/-- **Equivalence of `W_p^{a,b}` and `W_1^{a,b}` convergence (`1 ≤ p < ∞`)**: along any filter,
convergence to a fixed finite measure `μ` in `genWassersteinEDist a b p` is equivalent to
convergence in `genWassersteinEDist a b 1`. -/
theorem tendsto_genWassersteinEDist_iff_one (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {a b p : ℝ≥0∞} (ha_top : a ≠ ∞) (hb0 : 0 < b) (hb_top : b ≠ ∞) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {l : Filter ι} {μs : ι → Measure X} {μ : Measure X}
    [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ] :
    Tendsto (fun i ↦ genWassersteinEDist a b p (μs i) μ) l (𝓝 0) ↔
      Tendsto (fun i ↦ genWassersteinEDist a b 1 (μs i) μ) l (𝓝 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have h1θ : 0 ≤ 1 - p.toReal⁻¹ :=
    sub_nonneg.2 (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp))
  refine ⟨fun h ↦ ?_, fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_add_const_mul_rpow_zero
      (ENNReal.rpow_ne_top_of_nonneg h1θ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ha_top))
      (inv_pos.2 hp_pos) h)
    (fun _ ↦ zero_le) fun i ↦
      genWassersteinEDist_le_add_rpow_one hd ha_top hb0 hb_top hp hp_top (μs i) μ⟩
  have hC : max 1 (μ univ ^ (1 - p.toReal⁻¹)) ≠ ∞ := (max_lt_iff.2 ⟨ENNReal.one_lt_top,
    (ENNReal.rpow_ne_top_of_nonneg h1θ (measure_ne_top μ univ)).lt_top⟩).ne
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_const_mul_zero hC h)
    (fun _ ↦ zero_le) fun i ↦
    (genWassersteinEDist_one_le hd a hb_top hp hp_top (μs i) μ).trans
      (mul_le_mul_left (max_le_max le_rfl (ENNReal.rpow_le_rpow (min_le_right _ _) h1θ)) _)

/-- Real-valued version of `MeasureTheory.tendsto_genWassersteinEDist_iff_one`. -/
theorem tendsto_genWassersteinDist_iff_one (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {a b : ℝ≥0} (hb0 : 0 < b) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {l : Filter ι}
    {μs : ι → Measure X} {μ : Measure X} [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ] :
    Tendsto (fun i ↦ genWassersteinDist a b p (μs i) μ) l (𝓝 0) ↔
      Tendsto (fun i ↦ genWassersteinDist a b 1 (μs i) μ) l (𝓝 0) := by
  rw [tendsto_genWassersteinDist_zero_iff_edist, tendsto_genWassersteinDist_zero_iff_edist]
  exact tendsto_genWassersteinEDist_iff_one hd ENNReal.coe_ne_top (by exact_mod_cast hb0)
    ENNReal.coe_ne_top hp hp_top

/-- **Equivalence of `W_p^{a,b}` and `W_1^{a,b}` Cauchy conditions (`1 ≤ p < ∞`)**: along any
product filter `l ×ˢ l`, being Cauchy in `genWassersteinEDist a b p` is equivalent to being Cauchy
in `genWassersteinEDist a b 1`. -/
theorem tendsto_genWassersteinEDist_prod_iff_one (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {a b p : ℝ≥0∞} (ha0 : 0 < a) (ha_top : a ≠ ∞) (hb0 : 0 < b) (hb_top : b ≠ ∞)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {l : Filter ι} {μs : ι → Measure X}
    [∀ i, IsFiniteMeasure (μs i)] :
    Tendsto (fun q : ι × ι ↦ genWassersteinEDist a b p (μs q.1) (μs q.2)) (l ×ˢ l) (𝓝 0) ↔
      Tendsto (fun q : ι × ι ↦ genWassersteinEDist a b 1 (μs q.1) (μs q.2)) (l ×ˢ l) (𝓝 0) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have h1θ : 0 ≤ 1 - p.toReal⁻¹ :=
    sub_nonneg.2 (inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp))
  refine ⟨fun h ↦ ?_, fun h ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_add_const_mul_rpow_zero
      (ENNReal.rpow_ne_top_of_nonneg h1θ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ha_top))
      (inv_pos.2 hp_pos) h)
    (fun _ ↦ zero_le) fun q ↦
      genWassersteinEDist_le_add_rpow_one hd ha_top hb0 hb_top hp hp_top (μs q.1) (μs q.2)⟩
  rcases l.eq_or_neBot with rfl | _
  · simp
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.eventually_prod_iff.1 (h.eventually (Iio_mem_nhds ha0))
  have hu : {i | s i ∧ t i} ∈ l := inter_mem hs ht
  obtain ⟨i₀, hi₀⟩ := Filter.nonempty_of_mem hu
  have hmass_bd : ∀ i, s i ∧ t i → μs i univ ≤ μs i₀ univ + 1 := fun i hi ↦ by
    have hlt : a * (μs i univ - μs i₀ univ) < a * 1 :=
      ((mul_le_mul_right (le_max_left _ _) a).trans
        (mul_max_sub_le_genWassersteinEDist a b p (μs i) (μs i₀))).trans_lt
        ((hst hi.1 hi₀.2).trans_eq (mul_one a).symm)
    exact le_tsub_add.trans ((add_le_add
      ((ENNReal.mul_lt_mul_iff_right ha0.ne' ha_top).1 hlt).le le_rfl).trans_eq (add_comm _ _))
  have hM_top : μs i₀ univ + 1 ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.one_ne_top⟩
  have hC : max 1 ((μs i₀ univ + 1) ^ (1 - p.toReal⁻¹)) ≠ ∞ :=
    (max_lt_iff.2 ⟨ENNReal.one_lt_top, (ENNReal.rpow_ne_top_of_nonneg h1θ hM_top).lt_top⟩).ne
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_mul_zero hC h)
    (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Filter.prod_mem_prod hu hu] with q hq
  exact (genWassersteinEDist_one_le hd a hb_top hp hp_top (μs q.1) (μs q.2)).trans
    (mul_le_mul_left (max_le_max le_rfl
      (ENNReal.rpow_le_rpow ((min_le_left _ _).trans (hmass_bd q.1 hq.1)) h1θ)) _)

/-- Real-valued version of `MeasureTheory.tendsto_genWassersteinEDist_prod_iff_one`. -/
theorem tendsto_genWassersteinDist_prod_iff_one (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {a b : ℝ≥0} (ha0 : 0 < a) (hb0 : 0 < b) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {l : Filter ι} {μs : ι → Measure X} [∀ i, IsFiniteMeasure (μs i)] :
    Tendsto (fun q : ι × ι ↦ genWassersteinDist a b p (μs q.1) (μs q.2)) (l ×ˢ l) (𝓝 0) ↔
      Tendsto (fun q : ι × ι ↦ genWassersteinDist a b 1 (μs q.1) (μs q.2)) (l ×ˢ l) (𝓝 0) := by
  rw [tendsto_genWassersteinDist_zero_iff_edist, tendsto_genWassersteinDist_zero_iff_edist]
  exact tendsto_genWassersteinEDist_prod_iff_one hd (by exact_mod_cast ha0) ENNReal.coe_ne_top
    (by exact_mod_cast hb0) ENNReal.coe_ne_top hp hp_top

end ExponentEquiv

/-! ### 2. Sharp optimal sub-coupling distance and compact-support enlargement bounds -/

section OptimalSupport

private lemma mul_measure_lt_setLIntegral_of_lt {α : Type*} [MeasurableSpace α]
    {π : Measure α} [IsFiniteMeasure π] {f : α → ℝ≥0∞} (hf : Measurable f)
    {c : ℝ≥0∞} (hc_top : c ≠ ∞) {s : Set α} (hs : MeasurableSet s)
    (hs_pos : 0 < π s) (hgt : ∀ x ∈ s, c < f x) :
    c * π s < ∫⁻ x in s, f x ∂π := by
  let F : ℕ → Set α := fun n ↦ s ∩ {x | c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ f x}
  have hU : s = ⋃ n : ℕ, F n := Subset.antisymm (fun x hx ↦ by
    have h0 : Tendsto (fun n : ℕ ↦ c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 c) := by
      simpa using tendsto_const_nhds.add
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
    obtain ⟨n, hn⟩ := (h0.eventually (Iio_mem_nhds (hgt x hx))).exists
    exact mem_iUnion.2 ⟨n, hx, hn.le⟩) (iUnion_subset fun _ ↦ inter_subset_left)
  have hex : ∃ n : ℕ, 0 < π (F n) := by
    by_contra hall; push Not at hall
    exact hs_pos.ne' (nonpos_iff_eq_zero.1 <| hU ▸ (measure_iUnion_le F).trans
      (by simp [fun n ↦ nonpos_iff_eq_zero.1 (hall n)]))
  obtain ⟨n, hn_pos⟩ := hex
  set δ : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hsplit : s = F n ∪ (s \ F n) := (union_sdiff_cancel inter_subset_left).symm
  have hdisj : Disjoint (F n) (s \ F n) := disjoint_sdiff_self_right
  have hdiff_m : MeasurableSet (s \ F n) := hs.diff (hs.inter (hf measurableSet_Ici))
  calc c * π s
      < c * π s + δ * π (F n) := ENNReal.lt_add_right
        (ENNReal.mul_ne_top hc_top (measure_ne_top π s))
        (ENNReal.mul_pos (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top (n + 1))).ne' hn_pos.ne').ne'
    _ = (c + δ) * π (F n) + c * π (s \ F n) := by
        rw [hsplit, measure_union hdisj hdiff_m, ← hsplit]; ring
    _ ≤ (∫⁻ x in F n, f x ∂π) + ∫⁻ x in s \ F n, f x ∂π := add_le_add
        ((by simp : (c + δ) * π (F n) = ∫⁻ _ in F n, c + δ ∂π).trans_le
          (setLIntegral_mono hf fun _ hx ↦ hx.2))
        ((by simp : c * π (s \ F n) = ∫⁻ _ in s \ F n, c ∂π).trans_le
          (setLIntegral_mono hf fun x hx ↦ (hgt x hx.1).le))
    _ = ∫⁻ x in s, f x ∂π := by rw [← lintegral_union hdiff_m hdisj, ← hsplit]

private lemma real_rpow_sub_le_mul_sub {q x y : ℝ} (hq : 1 ≤ q) (hy : 0 ≤ y) (hyx : y ≤ x) :
    x ^ q - y ^ q ≤ q * x ^ (q - 1) * (x - y) := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · simp
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
    (fun t ↦ q * t ^ (q - 1)) hlt
    (fun t _ ↦ (Real.continuousAt_rpow_const t q (Or.inr hq0.le)).continuousWithinAt)
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hy ht.1).ne'))
  have hle : q * c ^ (q - 1) ≤ q * x ^ (q - 1) := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (lt_of_le_of_lt hy hc.1).le hc.2.le (sub_nonneg.2 hq)) hq0.le
  rw [eq_div_iff (sub_pos.2 hlt).ne'] at hslope
  nlinarith [sub_pos.2 hlt]

/-- **Sharp optimal sub-coupling distance bound (`1 ≤ p < ∞`)**: for finite weights `a < ∞`,
`0 < b < ∞`, exponent `1 ≤ p < ∞`, and any optimal sub-coupling `π` attaining
`genWassersteinEDist a b p μ ν`, whenever `R` satisfies
`2 * a * p * (eLpNorm edist p π) ^ (p.toReal - 1) ≤ b * R ^ p.toReal`, we have
`∀ᵐ z ∂π, edist z.1 z.2 ≤ R`. -/
theorem ae_edist_le_of_eq_genWassersteinEDist {X : Type*} [MeasurableSpace X] [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {a b p R : ℝ≥0∞}
    (ha_top : a ≠ ∞) (hb0 : 0 < b) (hb_top : b ≠ ∞) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {π : Measure (X × X)}
    (hπ : IsSubCoupling π μ ν)
    (hopt : a * ((μ univ - π univ) + (ν univ - π univ)) +
      b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π = genWassersteinEDist a b p μ ν)
    (hR : 2 * a * p * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π ^ (p.toReal - 1) ≤
      b * R ^ p.toReal) :
    ∀ᵐ z ∂π, edist z.1 z.2 ≤ R := by
  rcases eq_or_ne R ∞ with rfl | hR_top
  · exact .of_forall fun _ ↦ le_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
  have : IsFiniteMeasure π :=
    ⟨(Measure.fst_univ.symm.trans_le (hπ.fst_le univ)).trans_lt (measure_lt_top μ univ)⟩
  set A : ℝ≥0∞ := eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π
  rcases eq_or_ne A 0 with hA0 | hA0
  · exact ((eLpNorm_eq_zero_iff hp0).1 hA0).mono fun z hz ↦ by simp [hz]
  have hW_top := genWassersteinEDist_ne_top ha_top b p μ ν
  have hA_top : A ≠ ∞ := fun htop ↦ hW_top (by
    rw [← hopt, show b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π = ∞ from
      htop ▸ ENNReal.mul_top hb0.ne', add_top])
  rw [ae_iff]
  set D : Set (X × X) := {z : X × X | ¬edist z.1 z.2 ≤ R}
  have hD_meas : MeasurableSet D := (hd measurableSet_Iic).compl
  by_contra hD0
  set π' : Measure (X × X) := π.restrict Dᶜ
  have hπ'_le : π' ≤ π := Measure.restrict_le_self
  have hπ'_sub : IsSubCoupling π' μ ν :=
    ⟨(Measure.fst_mono hπ'_le).trans hπ.fst_le, (Measure.snd_mono hπ'_le).trans hπ.snd_le⟩
  set B : ℝ≥0∞ := eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π'
  have hBA : B ≤ A := eLpNorm_mono_measure _ hπ'_le
  have hB_top : B ≠ ∞ := ne_top_of_le_ne_top hA_top hBA
  have hrpow_eq (ρ : Measure (X × X)) :
      eLpNorm (fun z : X × X ↦ edist z.1 z.2) p ρ ^ p.toReal =
        ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂ρ := by
    simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hd.aestronglyMeasurable,
      eNorm_eq_self, one_div]
    exact ENNReal.rpow_inv_rpow hp_pos.ne' _
  set V : ℝ≥0∞ := ∫⁻ z in D, edist z.1 z.2 ^ p.toReal ∂π
  have hAV : B ^ p.toReal + V = A ^ p.toReal := by
    rw [hrpow_eq π', hrpow_eq π, add_comm]; exact lintegral_add_compl _ hD_meas
  have hV_top : V ≠ ∞ := ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hA_top)
    (le_add_self.trans hAV.le)
  have hRp_lt_V : R ^ p.toReal * π D < V :=
    mul_measure_lt_setLIntegral_of_lt (hd.pow_const p.toReal)
      (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hR_top) hD_meas (pos_iff_ne_zero.2 hD0)
      fun _ hz ↦ ENNReal.rpow_lt_rpow (not_le.1 hz) hp_pos
  have hV_le : V ≤ p * A ^ (p.toReal - 1) * (A - B) := by
    have hadd := congrArg ENNReal.toReal hAV
    rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hB_top) hV_top,
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hadd
    rw [← ENNReal.ofReal_toReal hV_top, show V.toReal = A.toReal ^ p.toReal - B.toReal ^ p.toReal
      by linarith]
    refine (ENNReal.ofReal_le_ofReal (real_rpow_sub_le_mul_sub hp1 ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hA_top hBA))).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hp_pos.le (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
      ENNReal.ofReal_mul hp_pos.le, ENNReal.ofReal_toReal hp_top,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 hp1),
      ENNReal.ofReal_toReal hA_top, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hA_top, ENNReal.ofReal_toReal hB_top]
  set K : ℝ≥0∞ := p * A ^ (p.toReal - 1)
  have hK0 : K ≠ 0 :=
    (ENNReal.mul_pos hp0 (ENNReal.rpow_pos (pos_iff_ne_zero.2 hA0) hA_top).ne').ne'
  have hK_top : K ≠ ∞ :=
    ENNReal.mul_ne_top hp_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hp1) hA_top)
  have h2a_lt : 2 * a * π D < b * (A - B) := (ENNReal.mul_lt_mul_iff_right hK0 hK_top).1 <|
    calc K * (2 * a * π D) = (2 * a * p * A ^ (p.toReal - 1)) * π D := by dsimp only [K]; ring
      _ ≤ b * (R ^ p.toReal * π D) := (mul_le_mul_left hR _).trans_eq (by ring)
      _ < b * V := (ENNReal.mul_lt_mul_iff_right hb0.ne' hb_top).2 hRp_lt_V
      _ ≤ K * (b * (A - B)) := (mul_le_mul_right hV_le b).trans_eq (by ring)
  have hsub_split : ∀ {m : ℝ≥0∞}, m ≠ ∞ → π univ ≤ m → m - π' univ = (m - π univ) + π D :=
    fun hm hle ↦ ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top hm ((hπ'_le univ).trans hle))
      ((tsub_add_cancel_of_le hle).symm.trans (by
        rw [← measure_add_measure_compl hD_meas (μ := π), ← Measure.restrict_apply_univ (s := Dᶜ)]
        ac_rfl))
  have hu_eq : (μ univ - π' univ) + (ν univ - π' univ) =
      (μ univ - π univ) + (ν univ - π univ) + 2 * π D := by
    rw [hsub_split (measure_ne_top μ univ) (Measure.fst_univ.symm.trans_le (hπ.fst_le univ)),
      hsub_split (measure_ne_top ν univ) (Measure.snd_univ.symm.trans_le (hπ.snd_le univ)), two_mul]
    ac_rfl
  have hrem_top : a * ((μ univ - π univ) + (ν univ - π univ)) + b * B ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ne_top_of_le_ne_top hW_top (hopt ▸ le_self_add), ENNReal.mul_ne_top hb_top hB_top⟩
  have hcost_lt : a * ((μ univ - π' univ) + (ν univ - π' univ)) + b * B <
      a * ((μ univ - π univ) + (ν univ - π univ)) + b * A :=
    calc a * ((μ univ - π' univ) + (ν univ - π' univ)) + b * B
        = (a * ((μ univ - π univ) + (ν univ - π univ)) + b * B) + 2 * a * π D := by
          rw [hu_eq, mul_add]; ring
      _ < (a * ((μ univ - π univ) + (ν univ - π univ)) + b * B) + b * (A - B) :=
          ENNReal.add_lt_add_left hrem_top h2a_lt
      _ = a * ((μ univ - π univ) + (ν univ - π univ)) + b * A := by
          rw [add_assoc, ← mul_add, add_comm B, tsub_add_cancel_of_le hBA]
  exact (hcost_lt.trans_eq hopt).not_ge (genWassersteinEDist_le_of_isSubCoupling hπ'_sub)

/-- **Exact `p = 1` optimal sub-coupling distance threshold**: every optimal sub-coupling `π`
attaining `genWassersteinEDist a b 1 μ ν` (`a < ∞`, `0 < b < ∞`) satisfies
`∀ᵐ z ∂π, edist z.1 z.2 ≤ 2 * a / b`. -/
theorem ae_edist_le_two_mul_div_of_eq_genWassersteinEDist_one {X : Type*}
    [MeasurableSpace X] [EDist X] (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    {a b : ℝ≥0∞} (ha_top : a ≠ ∞) (hb0 : 0 < b) (hb_top : b ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {π : Measure (X × X)}
    (hπ : IsSubCoupling π μ ν)
    (hopt : a * ((μ univ - π univ) + (ν univ - π univ)) +
      b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 π = genWassersteinEDist a b 1 μ ν) :
    ∀ᵐ z ∂π, edist z.1 z.2 ≤ 2 * a / b :=
  ae_edist_le_of_eq_genWassersteinEDist hd ha_top hb0 hb_top le_rfl ENNReal.one_ne_top hπ hopt
    (by simp [ENNReal.mul_div_cancel hb0.ne' hb_top])

/-- **Explicit universal optimal sub-coupling distance threshold (`1 ≤ p < ∞`)**: every optimal
sub-coupling `π` attaining `genWassersteinEDist a b p μ ν` (`a < ∞`, `0 < b < ∞`, `1 ≤ p < ∞`)
satisfies `∀ᵐ z ∂π, edist z.1 z.2 ≤ R` with
`R = (2 * p * a / b) ^ p.toReal⁻¹ * (a * (μ univ + ν univ) / b) ^ (1 - p.toReal⁻¹)`,
which simplifies to `2 * a / b` at `p = 1`. -/
theorem ae_edist_le_rpow_of_eq_genWassersteinEDist {X : Type*} [MeasurableSpace X] [EDist X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {a b p : ℝ≥0∞}
    (ha_top : a ≠ ∞) (hb0 : 0 < b) (hb_top : b ≠ ∞) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {π : Measure (X × X)}
    (hπ : IsSubCoupling π μ ν)
    (hopt : a * ((μ univ - π univ) + (ν univ - π univ)) +
      b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π = genWassersteinEDist a b p μ ν) :
    ∀ᵐ z ∂π, edist z.1 z.2 ≤
      (2 * p * a / b) ^ p.toReal⁻¹ * (a * (μ univ + ν univ) / b) ^ (1 - p.toReal⁻¹) := by
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp1
  have hA_le : eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π ≤ a * (μ univ + ν univ) / b := by
    refine (ENNReal.le_div_iff_mul_le (Or.inl hb0.ne') (Or.inl hb_top)).2 ?_
    rw [mul_comm]
    exact (hopt ▸ le_add_self).trans (by
      simpa using genWassersteinEDist_le_of_isSubCoupling (a := a) (b := b) (p := p)
        (isSubCoupling_zero μ ν))
  refine ae_edist_le_of_eq_genWassersteinEDist hd ha_top hb0 hb_top hp hp_top hπ hopt ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hp_pos.ne', ENNReal.rpow_one,
    show (1 - p.toReal⁻¹) * p.toReal = p.toReal - 1 by
      rw [sub_mul, one_mul, inv_mul_cancel₀ hp_pos.ne'],
    ← mul_assoc, ENNReal.mul_div_cancel hb0.ne' hb_top, show 2 * a * p = 2 * p * a by ring]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow hA_le (sub_nonneg.2 hp1)) _

/-- **Transport tail enlargement**: if a plan `π` moves mass by `edist ≤ ENNReal.ofReal r` almost
everywhere, then the second marginal outside `Metric.cthickening r K` is bounded by the first
marginal outside `K`. -/
theorem snd_compl_cthickening_le_fst_compl {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {π : Measure (X × X)} {r : ℝ}
    (hπr : ∀ᵐ z ∂π, edist z.1 z.2 ≤ ENNReal.ofReal r) {K : Set X} (hK : MeasurableSet K) :
    π.snd (Metric.cthickening r K)ᶜ ≤ π.fst Kᶜ := by
  rw [Measure.snd_apply Metric.isClosed_cthickening.measurableSet.compl, Measure.fst_apply hK.compl]
  exact measure_mono_ae (hπr.mono fun z hz h2 h1 ↦ h2 <|
    Metric.mem_cthickening_of_edist_le z.2 z.1 r K h1 (edist_comm z.2 z.1 ▸ hz))

/-- **Quantitative tail transfer for sub-couplings**: if `π` is a sub-coupling of `(μ, ν)` with
`∀ᵐ z ∂π, edist z.1 z.2 ≤ ENNReal.ofReal r`, then
`ν (Metric.cthickening r K)ᶜ ≤ (ν univ - π univ) + μ Kᶜ`. -/
theorem measure_compl_cthickening_le_of_eq_genWassersteinEDist {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure ν] {π : Measure (X × X)} (hπ : IsSubCoupling π μ ν) {r : ℝ}
    (hπr : ∀ᵐ z ∂π, edist z.1 z.2 ≤ ENNReal.ofReal r) {K : Set X} (hK : MeasurableSet K) :
    ν (Metric.cthickening r K)ᶜ ≤ (ν univ - π univ) + μ Kᶜ := by
  have : IsFiniteMeasure π.snd := isFiniteMeasure_of_le ν hπ.snd_le
  set C := (Metric.cthickening r K)ᶜ
  have hsub : ν C - π.snd C ≤ ν univ - π univ := by
    rw [← Measure.sub_apply Metric.isClosed_cthickening.measurableSet.compl hπ.snd_le,
      ← Measure.snd_univ, ← Measure.sub_apply .univ hπ.snd_le]
    exact measure_mono (subset_univ C)
  rw [← tsub_add_cancel_of_le (hπ.snd_le C)]
  exact add_le_add hsub ((snd_compl_cthickening_le_fst_compl hπr hK).trans (hπ.fst_le Kᶜ))

/-- **Unconditional `p = 1` tail transfer via `genWassersteinEDist`**: on a Polish pseudometric
space (`0 < a < ∞`, `0 < b < ∞`), for any measurable set `K`,
`ν (Metric.cthickening (2 * a / b).toReal K)ᶜ ≤ genWassersteinEDist a b 1 μ ν / a + μ Kᶜ`. -/
theorem measure_compl_cthickening_le_genWassersteinEDist_one {X : Type*}
    [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {a b : ℝ≥0∞} (ha0 : 0 < a) (ha_top : a ≠ ∞) (hb0 : 0 < b) (hb_top : b ≠ ∞)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K : Set X} (hK : MeasurableSet K) :
    ν (Metric.cthickening (2 * a / b).toReal K)ᶜ ≤
      genWassersteinEDist a b 1 μ ν / a + μ Kᶜ := by
  obtain ⟨π, hπ, hopt⟩ := exists_isSubCoupling_eq_genWassersteinEDist a hb_top one_ne_zero
    ENNReal.one_ne_top μ ν
  have hae : ∀ᵐ z ∂π, edist z.1 z.2 ≤ ENNReal.ofReal (2 * a / b).toReal := by
    rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ha_top)
      hb0.ne')]
    exact ae_edist_le_two_mul_div_of_eq_genWassersteinEDist_one measurable_edist ha_top hb0 hb_top
      hπ hopt
  refine (measure_compl_cthickening_le_of_eq_genWassersteinEDist hπ hae hK).trans ?_
  gcongr
  refine (ENNReal.le_div_iff_mul_le (Or.inl ha0.ne') (Or.inl ha_top)).2 ?_
  rw [mul_comm]
  exact (mul_le_mul_right le_add_self a).trans (hopt ▸ le_self_add)

/-- **Compact-support enlargement for optimal `p = 1` sub-measures**: on a Polish pseudometric space
(`a < ∞`, `0 < b < ∞`), if `μ Kᶜ = 0` for a measurable set `K`, there exist optimal dominated
sub-measures `μ' ≤ μ`, `ν' ≤ ν` attaining `genWassersteinEDist a b 1 μ ν` such that `μ' Kᶜ = 0`
and `ν' (Metric.cthickening (2 * a / b).toReal K)ᶜ = 0`. -/
theorem exists_le_compl_cthickening_eq_zero_of_eq_genWassersteinEDist_one {X : Type*}
    [PseudoMetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {a b : ℝ≥0∞} (ha_top : a ≠ ∞) (hb0 : 0 < b) (hb_top : b ≠ ∞)
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {K : Set X} (hK : MeasurableSet K)
    (hμK : μ Kᶜ = 0) :
    ∃ μ' ν' : Measure X, μ' ≤ μ ∧ ν' ≤ ν ∧ μ' univ = ν' univ ∧
      μ' Kᶜ = 0 ∧ ν' (Metric.cthickening (2 * a / b).toReal K)ᶜ = 0 ∧
      a * ((μ univ - μ' univ) + (ν univ - ν' univ)) + b * TauCeti.wassersteinEDist 1 μ' ν' =
        genWassersteinEDist a b 1 μ ν := by
  obtain ⟨π, hπ, hopt⟩ := exists_isSubCoupling_eq_genWassersteinEDist a hb_top one_ne_zero
    ENNReal.one_ne_top μ ν
  have hae : ∀ᵐ z ∂π, edist z.1 z.2 ≤ ENNReal.ofReal (2 * a / b).toReal := by
    rw [ENNReal.ofReal_toReal (ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ha_top)
      hb0.ne')]
    exact ae_edist_le_two_mul_div_of_eq_genWassersteinEDist_one measurable_edist ha_top hb0 hb_top
      hπ hopt
  have hfst0 : π.fst Kᶜ = 0 := nonpos_iff_eq_zero.1 ((hπ.fst_le Kᶜ).trans_eq hμK)
  have hsnd0 : π.snd (Metric.cthickening (2 * a / b).toReal K)ᶜ = 0 :=
    nonpos_iff_eq_zero.1 ((snd_compl_cthickening_le_fst_compl hae hK).trans_eq hfst0)
  have : IsFiniteMeasure π.fst := isFiniteMeasure_of_le μ hπ.fst_le
  have : IsFiniteMeasure π.snd := isFiniteMeasure_of_le ν hπ.snd_le
  refine ⟨π.fst, π.snd, hπ.fst_le, hπ.snd_le, Measure.fst_univ.trans Measure.snd_univ.symm,
    hfst0, hsnd0, le_antisymm ?_ ?_⟩
  · rw [Measure.fst_univ, Measure.snd_univ, ← hopt]
    exact add_le_add le_rfl (mul_le_mul_right (TauCeti.wassersteinEDist_le ⟨rfl, rfl⟩ 1) b)
  · refine (genWassersteinEDist_le (μ' := π.fst) (ν' := π.snd)
      (Measure.fst_univ.trans Measure.snd_univ.symm)).trans_eq ?_
    rw [etvDist_of_ge hπ.fst_le, etvDist_of_ge hπ.snd_le]

end OptimalSupport

/-! ### 3. Metrization of narrow (`FiniteMeasure`) and tight vague convergence -/

section Metrization

/-- **Total-variation perturbation bound on the right**: for arbitrary `a, b, p` and measures
`μ, ν₁, ν₂`,
`genWassersteinEDist a b p μ ν₂ ≤ genWassersteinEDist a b p μ ν₁ + a * etvDist ν₁ ν₂`. -/
theorem genWassersteinEDist_le_add_etvDist_right {X : Type*} [MeasurableSpace X] [EDist X]
    (a b p : ℝ≥0∞) (μ ν₁ ν₂ : Measure X) :
    genWassersteinEDist a b p μ ν₂ ≤ genWassersteinEDist a b p μ ν₁ + a * etvDist ν₁ ν₂ := by
  rw [genWassersteinEDist_def a b p μ ν₁]; simp only [ENNReal.iInf_add]
  refine le_iInf fun μ' ↦ le_iInf fun ν' ↦ le_iInf fun hmass ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ ?_
  have htri : etvDist ν₂ ν' ≤ etvDist ν₁ ν' + etvDist ν₁ ν₂ := by
    rw [add_comm, etvDist_comm ν₁ ν₂]; exact etvDist_triangle ν₂ ν₁ ν'
  refine (genWassersteinEDist_le hmass).trans ?_
  calc a * (etvDist μ μ' + etvDist ν₂ ν') + b * TauCeti.wassersteinEDist p μ' ν'
      ≤ a * (etvDist μ μ' + (etvDist ν₁ ν' + etvDist ν₁ ν₂)) +
          b * TauCeti.wassersteinEDist p μ' ν' := by gcongr
    _ = (a * (etvDist μ μ' + etvDist ν₁ ν') + b * TauCeti.wassersteinEDist p μ' ν') +
          a * etvDist ν₁ ν₂ := by ring

/-- **Mass-rescaling perturbation bound**: for any `a, b, p`, measure `μ`, probability measure `P`,
and finite masses `m₁, m₂`,
`W_p^{a,b}(μ, m₂ • P) ≤ W_p^{a,b}(μ, m₁ • P) + a * max (m₁ - m₂) (m₂ - m₁)`. -/
theorem genWassersteinEDist_smul_right_le {X : Type*} [MeasurableSpace X] [EDist X]
    (a b p : ℝ≥0∞) (μ P : Measure X) [IsProbabilityMeasure P] {m₁ m₂ : ℝ≥0∞}
    (hm₁ : m₁ ≠ ∞) (hm₂ : m₂ ≠ ∞) :
    genWassersteinEDist a b p μ (m₂ • P) ≤
      genWassersteinEDist a b p μ (m₁ • P) + a * max (m₁ - m₂) (m₂ - m₁) := by
  have : IsFiniteMeasure (m₁ • P) := ⟨by simp [hm₁.lt_top]⟩
  have : IsFiniteMeasure (m₂ • P) := ⟨by simp [hm₂.lt_top]⟩
  have hetv : etvDist (m₁ • P) (m₂ • P) ≤ max (m₁ - m₂) (m₂ - m₁) := by
    rcases le_total m₁ m₂ with hle | hle
    · rw [etvDist_comm, etvDist_of_ge (Measure.le_iff.2 fun s _ ↦ by
        simpa only [smul_apply, smul_eq_mul] using mul_le_mul_left hle (P s))]; simp
    · rw [etvDist_of_ge (Measure.le_iff.2 fun s _ ↦ by
        simpa only [smul_apply, smul_eq_mul] using mul_le_mul_left hle (P s))]; simp
  exact (genWassersteinEDist_le_add_etvDist_right a b p μ (m₁ • P) (m₂ • P)).trans
    (add_le_add le_rfl (mul_le_mul_right hetv a))

private lemma ennreal_mass_eq_smul_normalize {X : Type*} [MeasurableSpace X] [Nonempty X]
    (μ : FiniteMeasure X) :
    (μ : Measure X) = (μ.mass : ℝ≥0∞) • (μ.normalize : Measure X) := by
  simpa [ENNReal.smul_def] using
    congrArg (fun ν : FiniteMeasure X ↦ (ν : Measure X)) μ.self_eq_mass_smul_normalize

private lemma tendsto_mass_of_tendsto_genWassersteinEDist {X ι : Type*} [MeasurableSpace X]
    [EDist X] {a b p : ℝ≥0∞} (ha0 : 0 < a) (ha_top : a ≠ ∞) {l : Filter ι}
    {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (h : Tendsto (fun i ↦ genWassersteinEDist a b p (μs i : Measure X) (μ : Measure X)) l (𝓝 0)) :
    Tendsto (fun i ↦ (μs i).mass) l (𝓝 μ.mass) := by
  have hdiff : Tendsto (fun i ↦ ‖(μs i : Measure X).real univ - (μ : Measure X).real univ‖ₑ)
      l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_div_const_zero a ha0.ne' h) (fun _ ↦ zero_le) fun i ↦ by
        rw [ENNReal.le_div_iff_mul_le (Or.inl ha0.ne') (Or.inl ha_top), mul_comm]
        exact mul_enorm_measureReal_sub_le_genWassersteinEDist a b p _ _
  refine NNReal.tendsto_coe.1 (Metric.tendsto_nhds.2 fun ε hε ↦ ?_)
  filter_upwards [hdiff.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hε))] with i hi
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hε] at hi
  simpa [Real.dist_eq, Measure.real, ← FiniteMeasure.ennreal_mass] using hi

private lemma tendsto_mul_max_sub_of_tendsto {ι : Type*} {l : Filter ι}
    {a m : ℝ≥0∞} (ha_top : a ≠ ∞) (hm_top : m ≠ ∞) {ms : ι → ℝ≥0∞}
    (hms : Tendsto ms l (𝓝 m)) :
    Tendsto (fun i ↦ a * max (ms i - m) (m - ms i)) l (𝓝 0) := by
  have h1 : Tendsto (fun i ↦ ms i - m) l (𝓝 0) := by
    simpa [tsub_self] using ENNReal.Tendsto.sub hms tendsto_const_nhds (Or.inr hm_top)
  have h2 : Tendsto (fun i ↦ m - ms i) l (𝓝 0) := by
    simpa [tsub_self] using ENNReal.Tendsto.sub tendsto_const_nhds hms (Or.inl hm_top)
  exact tendsto_const_mul_zero ha_top (by simpa only [max_self] using h1.max h2)

/-- **Metrization of narrow convergence (`FiniteMeasure X`) along any filter (`1 ≤ p < ∞`)**:
on a separable Borel pseudometric space, for `0 < a < ∞`, `0 < b < ∞`, and `1 ≤ p < ∞`,
`genWassersteinEDist a b p (μs i) μ → 0` iff `μs → μ` in `FiniteMeasure X`. -/
theorem tendsto_genWassersteinEDist_iff_tendsto_finiteMeasure {X ι : Type*}
    [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {a b p : ℝ≥0∞} (ha0 : 0 < a) (ha_top : a ≠ ∞) (hb0 : 0 < b) (hb_top : b ≠ ∞)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {l : Filter ι} {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X} :
    Tendsto (fun i ↦ genWassersteinEDist a b p (μs i : Measure X) (μ : Measure X)) l (𝓝 0) ↔
      Tendsto μs l (𝓝 μ) := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  rw [tendsto_genWassersteinEDist_iff_one measurable_edist ha_top hb0 hb_top hp hp_top]
  by_cases hμ0 : μ = 0
  · subst hμ0
    have heq (i : ι) : genWassersteinEDist a b 1 (μs i : Measure X)
        ((0 : FiniteMeasure X) : Measure X) = a * ((μs i).mass : ℝ≥0∞) := by
      change genWassersteinEDist a b 1 (μs i : Measure X) (0 : Measure X) =
        a * ((μs i).mass : ℝ≥0∞)
      refine le_antisymm ?_ ?_
      · simpa [FiniteMeasure.ennreal_mass] using
          genWassersteinEDist_le_mul_add_univ_of_measurable_edist measurable_edist a b 1
            (μs i : Measure X) (0 : Measure X)
      · simpa [FiniteMeasure.ennreal_mass] using
          mul_max_sub_le_genWassersteinEDist a b 1 (μs i : Measure X) (0 : Measure X)
    simp only [heq]
    refine ⟨fun h ↦ FiniteMeasure.tendsto_zero_of_tendsto_zero_mass <| ENNReal.tendsto_coe.1 <|
      (tendsto_div_const_zero a ha0.ne' h).congr fun i ↦ by
        rw [mul_comm, ENNReal.mul_div_cancel_right ha0.ne' ha_top],
      fun h ↦ tendsto_const_mul_zero ha_top
        (ENNReal.continuous_coe.continuousAt.tendsto.comp h.mass)⟩
  · have : Nonempty X := by
      by_contra h
      exact hμ0 (Subtype.ext (@Measure.eq_zero_of_isEmpty _ _ (not_nonempty_iff.1 h) _))
    have hμm_pos : (0 : ℝ≥0) < μ.mass := pos_iff_ne_zero.2 (μ.mass_ne_zero_iff.2 hμ0)
    have hab0 : 0 < a / b := ENNReal.div_pos ha0.ne' hb_top
    have hab_top : a / b ≠ ∞ := ENNReal.div_ne_top ha_top hb0.ne'
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hm := tendsto_mass_of_tendsto_genWassersteinEDist ha0 ha_top h
      refine (FiniteMeasure.tendsto_normalize_iff_tendsto hμ0).1 ⟨?_, hm⟩
      rw [tendsto_probabilityMeasure_iff_tendsto_unbalancedTransportCost_edist hab0 hab_top]
      have hmax := tendsto_mul_max_sub_of_tendsto ha_top ENNReal.coe_ne_top
        (ms := fun i ↦ ((μs i).mass : ℝ≥0∞)) (ENNReal.continuous_coe.continuousAt.tendsto.comp hm)
      have hprod : Tendsto (fun i ↦ ((μs i).mass : ℝ≥0∞) *
          genWassersteinEDist a b 1 ((μs i).normalize : Measure X) (μ.normalize : Measure X))
          l (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by rw [← add_zero (0 : ℝ≥0∞)]; exact h.add hmax) (fun _ ↦ zero_le) fun i ↦ by
            have h1 := genWassersteinEDist_smul_right_le a b 1 (μs i : Measure X)
              (μ.normalize : Measure X) (m₁ := (μ.mass : ℝ≥0∞)) (m₂ := ((μs i).mass : ℝ≥0∞))
              ENNReal.coe_ne_top ENNReal.coe_ne_top
            rw [← ennreal_mass_eq_smul_normalize μ, max_comm] at h1
            rwa [← genWassersteinEDist_one_smul a hb_top ENNReal.coe_ne_top,
              ← ennreal_mass_eq_smul_normalize (μs i)]
      set c : ℝ≥0∞ := ((μ.mass / 2 : ℝ≥0) : ℝ≥0∞)
      have hc0 : c ≠ 0 := ENNReal.coe_ne_zero.2 (half_pos hμm_pos).ne'
      have hW1_norm : Tendsto (fun i ↦
          genWassersteinEDist a b 1 ((μs i).normalize : Measure X) (μ.normalize : Measure X))
          l (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_div_const_zero c hc0 hprod) (.of_forall fun _ ↦ zero_le) ?_
        filter_upwards [hm.eventually (le_mem_nhds (half_lt_self hμm_pos))] with i hi
        rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl ENNReal.coe_ne_top), mul_comm]
        exact mul_le_mul_left (ENNReal.coe_le_coe.2 hi) _
      exact (tendsto_div_const_zero b hb0.ne' hW1_norm).congr fun i ↦ by
        rw [genWassersteinEDist_one_eq_mul_unbalancedTransportCost measurable_edist a hb0 hb_top,
          mul_comm, ENNReal.mul_div_cancel_right hb0.ne' hb_top]
    · have hm : Tendsto (fun i ↦ (μs i).mass) l (𝓝 μ.mass) := h.mass
      have hu :=
        (tendsto_probabilityMeasure_iff_tendsto_unbalancedTransportCost_edist hab0 hab_top).1
          (FiniteMeasure.tendsto_normalize_of_tendsto h hμ0)
      have hW1_norm : Tendsto (fun i ↦
          genWassersteinEDist a b 1 ((μs i).normalize : Measure X) (μ.normalize : Measure X))
          l (𝓝 0) := (tendsto_const_mul_zero hb_top hu).congr fun i ↦
        (genWassersteinEDist_one_eq_mul_unbalancedTransportCost measurable_edist a hb0 hb_top
          _ _).symm
      have hprod : Tendsto (fun i ↦ ((μs i).mass : ℝ≥0∞) *
          genWassersteinEDist a b 1 ((μs i).normalize : Measure X) (μ.normalize : Measure X))
          l (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using ENNReal.Tendsto.mul
          (ENNReal.continuous_coe.continuousAt.tendsto.comp hm)
          (Or.inr ENNReal.zero_ne_top) hW1_norm (Or.inr ENNReal.coe_ne_top)
      have hmax := tendsto_mul_max_sub_of_tendsto ha_top ENNReal.coe_ne_top
        (ms := fun i ↦ ((μs i).mass : ℝ≥0∞)) (ENNReal.continuous_coe.continuousAt.tendsto.comp hm)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by rw [← add_zero (0 : ℝ≥0∞)]; exact hprod.add hmax) (fun _ ↦ zero_le) fun i ↦ ?_
      have h1 := genWassersteinEDist_smul_right_le a b 1 (μs i : Measure X)
        (μ.normalize : Measure X) (m₁ := ((μs i).mass : ℝ≥0∞)) (m₂ := (μ.mass : ℝ≥0∞))
        ENNReal.coe_ne_top ENNReal.coe_ne_top
      rw [← ennreal_mass_eq_smul_normalize μ] at h1
      exact h1.trans_eq (by
        rw [ennreal_mass_eq_smul_normalize (μs i),
          genWassersteinEDist_one_smul a hb_top ENNReal.coe_ne_top])

/-- Real-valued version of `MeasureTheory.tendsto_genWassersteinEDist_iff_tendsto_finiteMeasure`. -/
theorem tendsto_genWassersteinDist_iff_tendsto_finiteMeasure {X ι : Type*}
    [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {a b : ℝ≥0} (ha0 : 0 < a) (hb0 : 0 < b) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {l : Filter ι} {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X} :
    Tendsto (fun i ↦ genWassersteinDist a b p (μs i : Measure X) (μ : Measure X)) l (𝓝 0) ↔
      Tendsto μs l (𝓝 μ) := by
  rw [tendsto_genWassersteinDist_zero_iff_edist]
  exact tendsto_genWassersteinEDist_iff_tendsto_finiteMeasure (by exact_mod_cast ha0)
    ENNReal.coe_ne_top (by exact_mod_cast hb0) ENNReal.coe_ne_top hp hp_top

/-- **Narrow convergence equals tight vague convergence on locally compact Polish spaces**:
a sequence of finite Borel measures converges in `FiniteMeasure X` iff it converges vaguely
(`TendstoVaguely`) and is uniformly tight (`IsTightMeasureSet`). -/
theorem tendsto_finiteMeasure_iff_tendstoVaguely_and_isTightMeasureSet {X : Type*}
    [MetricSpace X] [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → FiniteMeasure X} {μ : FiniteMeasure X} :
    Tendsto μs atTop (𝓝 μ) ↔
      TendstoVaguely (fun n ↦ (μs n : Measure X)) atTop (μ : Measure X) ∧
        IsTightMeasureSet (range fun n ↦ (μs n : Measure X)) := by
  refine ⟨fun h ↦ ⟨tendstoVaguely_iff.2 ⟨inferInstance, .of_forall fun _ ↦ inferInstance,
      fun f ↦
        (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h) f.toBoundedContinuousFunction⟩,
    ?_⟩, fun ⟨hvague, htight⟩ ↦ ?_⟩
  · by_cases hμ0 : μ = 0
    · subst hμ0
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
      have hmass : Tendsto (fun n ↦ (μs n : Measure X) univ) atTop (𝓝 0) := by
        simpa [Function.comp_def, FiniteMeasure.ennreal_mass] using
          ENNReal.continuous_coe.continuousAt.tendsto.comp h.mass
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hmass.eventually (Iio_mem_nhds hε))
      obtain ⟨K, hK, hKε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
        (TauCeti.isTightMeasureSet_of_finite ((finite_Iio N).image (fun n ↦ (μs n : Measure X)))
          (by rintro _ ⟨n, _, rfl⟩; infer_instance)) ε hε
      refine ⟨K, hK, ?_⟩; rintro _ ⟨n, rfl⟩
      by_cases hn : n < N
      · exact hKε _ ⟨n, hn, rfl⟩
      · exact (measure_mono (subset_univ Kᶜ)).trans (hN n (not_lt.1 hn)).le
    · have : Nonempty X := by
        by_contra hne
        exact hμ0 (Subtype.ext (@Measure.eq_zero_of_isEmpty _ _ (not_nonempty_iff.1 hne) _))
      have hntight := TauCeti.isTightMeasureSet_range_of_tendsto
        (FiniteMeasure.tendsto_normalize_of_tendsto h hμ0)
      obtain ⟨R₀, hR₀⟩ := (NNReal.tendsto_coe.2 h.mass).bddAbove_range
      set R : ℝ≥0 := max R₀.toNNReal 1
      have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hR (n : ℕ) : ((μs n).mass : ℝ≥0∞) ≤ R := ENNReal.coe_le_coe.2 <|
        ((Real.le_toNNReal_iff_coe_le (le_trans (NNReal.coe_nonneg _)
          (hR₀ ⟨0, rfl⟩))).2 (hR₀ ⟨n, rfl⟩)).trans (le_max_left _ _)
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
      obtain ⟨K, hK, hKε⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hntight
        (ε / (R : ℝ≥0∞)) (ENNReal.div_pos hε.ne' ENNReal.coe_ne_top)
      refine ⟨K, hK, ?_⟩; rintro _ ⟨n, rfl⟩; dsimp only
      rw [ennreal_mass_eq_smul_normalize (μs n), smul_apply, smul_eq_mul]
      exact (mul_le_mul' (hR n) (hKε _ ⟨n, rfl⟩)).trans_eq
        (ENNReal.mul_div_cancel (ENNReal.coe_ne_zero.2 hR0.ne') ENNReal.coe_ne_top)
  · rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro g
    rw [Metric.tendsto_nhds]; intro ε hε
    set M : ℝ := ‖g‖ + 1
    have hM_pos : 0 < M := by positivity
    set δ : ℝ := ε / (4 * M)
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨K, hK, hKδ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      ((isTightMeasureSet_singleton (μ := (μ : Measure X))).union htight)
      (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ_pos)
    obtain ⟨χ, hχK, hχc, -, hχ01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
    let f : C_c(X, ℝ) := ⟨⟨fun x ↦ χ x * g x, χ.continuous.mul g.continuous⟩,
      HasCompactSupport.mul_right (f := fun x ↦ χ x) hχc⟩
    have htail_err : ∀ (ρ : Measure X) [IsFiniteMeasure ρ], ρ Kᶜ ≤ ENNReal.ofReal δ →
        |∫ x, g x ∂ρ - ∫ x, f x ∂ρ| ≤ ε / 4 := fun ρ _ hρK ↦ by
      have hg_int : Integrable (fun x ↦ g x) ρ := g.integrable ρ
      have hf_int : Integrable (fun x ↦ f x) ρ := f.toBoundedContinuousFunction.integrable ρ
      rw [← integral_sub hg_int hf_int]
      have hbound : ∀ x, ‖g x - f x‖ ≤ Kᶜ.indicator (fun _ ↦ M) x := fun x ↦ by
        by_cases hx : x ∈ K
        · simp [f, hχK hx, hx]
        · rw [indicator_of_mem hx, Real.norm_eq_abs,
            show g x - f x = (1 - χ x) * g x by simp [f]; ring,
            abs_mul, abs_of_nonneg (sub_nonneg.2 (hχ01 x).2)]
          have hg_le : |g x| ≤ ‖g‖ := by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x
          nlinarith [(hχ01 x).1, hg_le, abs_nonneg (g x), norm_nonneg g]
      calc |∫ x, (g x - f x) ∂ρ|
          ≤ ∫ x, ‖g x - f x‖ ∂ρ :=
            (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
        _ ≤ ∫ x, Kᶜ.indicator (fun _ ↦ M) x ∂ρ := integral_mono (hg_int.sub hf_int).norm
            ((integrable_const M).indicator hK.isClosed.measurableSet.compl) hbound
        _ = M * ρ.real Kᶜ := by
            rw [integral_indicator_const _ hK.isClosed.measurableSet.compl, smul_eq_mul, mul_comm]
        _ ≤ M * δ := by
            gcongr; rw [Measure.real, ← ENNReal.toReal_ofReal hδ_pos.le]
            exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hρK
        _ = ε / 4 := by dsimp only [δ]; field_simp
    have hμ_err := htail_err (μ : Measure X) (hKδ _ (mem_insert _ _))
    filter_upwards [(Metric.tendsto_nhds.1 ((tendstoVaguely_iff.1 hvague).2.2 f))
      (ε / 2) (half_pos hε)] with n hn
    have hn_err := htail_err (μs n : Measure X) (hKδ _ (mem_insert_of_mem _ ⟨n, rfl⟩))
    rw [Real.dist_eq] at hn ⊢
    set a₁ := ∫ x, g x ∂(μs n : Measure X); set b₁ := ∫ x, f x ∂(μs n : Measure X)
    set a₂ := ∫ x, g x ∂(μ : Measure X); set b₂ := ∫ x, f x ∂(μ : Measure X)
    have htri : |a₁ - a₂| ≤ |a₁ - b₁| + (|b₁ - b₂| + |a₂ - b₂|) :=
      (by ring_nf : a₁ - a₂ = (a₁ - b₁) + ((b₁ - b₂) + (b₂ - a₂))) ▸
        (abs_add_le _ _).trans (add_le_add le_rfl
          ((abs_add_le _ _).trans_eq (by rw [abs_sub_comm b₂ a₂])))
    linarith

/-- **Metrization of tight vague convergence (`genWassersteinEDist`, `1 ≤ p < ∞`)**: on a locally
compact Polish metric space, for `0 < a < ∞`, `0 < b < ∞`, and `1 ≤ p < ∞`,
`genWassersteinEDist a b p (μs n) μ → 0` iff `μs` converges vaguely to `μ` and is tight. -/
theorem tendsto_genWassersteinEDist_iff_tendstoVaguely_and_isTightMeasureSet {X : Type*}
    [MetricSpace X] [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {a b p : ℝ≥0∞} (ha0 : 0 < a) (ha_top : a ≠ ∞) (hb0 : 0 < b) (hb_top : b ≠ ∞)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {μs : ℕ → Measure X} {μ : Measure X}
    [∀ n, IsFiniteMeasure (μs n)] [IsFiniteMeasure μ] :
    Tendsto (fun n ↦ genWassersteinEDist a b p (μs n) μ) atTop (𝓝 0) ↔
      TendstoVaguely μs atTop μ ∧ IsTightMeasureSet (range μs) :=
  (tendsto_genWassersteinEDist_iff_tendsto_finiteMeasure ha0 ha_top hb0 hb_top hp hp_top
    (μs := fun n ↦ ⟨μs n, inferInstance⟩) (μ := ⟨μ, inferInstance⟩)).trans
    tendsto_finiteMeasure_iff_tendstoVaguely_and_isTightMeasureSet

/-- **Metrization of tight vague convergence (`genWassersteinDist`, `1 ≤ p < ∞`)**. -/
theorem tendsto_genWassersteinDist_iff_tendstoVaguely_and_isTightMeasureSet {X : Type*}
    [MetricSpace X] [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {a b : ℝ≥0} (ha0 : 0 < a) (hb0 : 0 < b) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {μs : ℕ → Measure X} {μ : Measure X} [∀ n, IsFiniteMeasure (μs n)] [IsFiniteMeasure μ] :
    Tendsto (fun n ↦ genWassersteinDist a b p (μs n) μ) atTop (𝓝 0) ↔
      TendstoVaguely μs atTop μ ∧ IsTightMeasureSet (range μs) := by
  rw [tendsto_genWassersteinDist_zero_iff_edist]
  exact tendsto_genWassersteinEDist_iff_tendstoVaguely_and_isTightMeasureSet
    (by exact_mod_cast ha0) ENNReal.coe_ne_top (by exact_mod_cast hb0) ENNReal.coe_ne_top hp hp_top

end Metrization

/-! ### 4. Completeness of `(FiniteMeasure X, W_p^{a,b})` on complete separable metric spaces -/

section Completeness

private lemma exists_nat_of_tendsto_prod_zero {f : ℕ × ℕ → ℝ≥0∞}
    (hf : Tendsto f (atTop ×ˢ atTop) (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, f (m, n) < ε := by
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.eventually_prod_iff.1 (hf.eventually (Iio_mem_nhds hε))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hs
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 ht
  exact ⟨max N₁ N₂, fun m hm n hn ↦
    hst (hN₁ m ((le_max_left _ _).trans hm)) (hN₂ n ((le_max_right _ _).trans hn))⟩

private lemma min_edist_triangle {X : Type*} [PseudoEMetricSpace X] (x y z : X) (c : ℝ≥0∞) :
    min (edist x z) c ≤ min (edist x y) c + min (edist y z) c := by
  rcases le_total c (edist x y) with h1 | h1
  · exact (min_le_right _ _).trans (le_self_add.trans' (by rw [min_eq_right h1]))
  rcases le_total c (edist y z) with h2 | h2
  · exact (min_le_right _ _).trans (le_add_self.trans' (by rw [min_eq_right h2]))
  rw [min_eq_left h1, min_eq_left h2]
  exact (min_le_left _ _).trans (edist_triangle x y z)

private lemma min_edist_add_le_sum {X : Type*} [PseudoEMetricSpace X] (ω : ℕ → X) (c : ℝ≥0∞)
    (n d : ℕ) :
    min (edist (ω n) (ω (n + d))) c ≤
      ∑ k ∈ Finset.range d, min (edist (ω (n + k)) (ω (n + k + 1))) c := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc]
    exact (min_edist_triangle (ω n) (ω (n + d)) (ω (n + d + 1)) c).trans (add_le_add ih le_rfl)

private lemma cauchySeq_of_tsum_min_edist_ne_top {X : Type*} [MetricSpace X] {c : ℝ≥0∞}
    (hc0 : 0 < c) {ω : ℕ → X}
    (hsum : ∑' k : ℕ, min (edist (ω k) (ω (k + 1))) c ≠ ∞) :
    CauchySeq ω := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  set δ : ℝ≥0∞ := min (ENNReal.ofReal (ε / 2)) c
  have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, min (edist (ω (N + k)) (ω (N + k + 1))) c)
      atTop (𝓝 0) := by simpa only [add_comm] using ENNReal.tendsto_sum_nat_add _ hsum
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (htail.eventually (Iio_mem_nhds (lt_min (ENNReal.ofReal_pos.2 (half_pos hε)) hc0)))
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  have hstep (m : ℕ) (hm : N ≤ m) : edist (ω N) (ω m) < ENNReal.ofReal (ε / 2) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hlt : min (edist (ω N) (ω (N + d))) c < δ :=
      ((min_edist_add_le_sum ω c N d).trans (sum_le_tsum (Finset.range d))).trans_lt (hN N le_rfl)
    have heq : min (edist (ω N) (ω (N + d))) c = edist (ω N) (ω (N + d)) := min_eq_left (by
      by_contra h
      exact (hlt.trans_le (min_le_right _ _)).not_ge (le_min (not_le.1 h).le le_rfl))
    exact heq ▸ hlt.trans_le (min_le_left _ _)
  have hlt : edist (ω i) (ω j) < ENNReal.ofReal ε :=
    ((by rw [edist_comm (ω N) (ω i)]; exact edist_triangle _ _ _ :
        edist (ω i) (ω j) ≤ edist (ω N) (ω i) + edist (ω N) (ω j)).trans_lt
      (ENNReal.add_lt_add (hstep i hi) (hstep j hj))).trans_eq
      (by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves])
  rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hlt

private lemma exists_isProbabilityMeasure_tendsto_transportCost_min {X : Type*}
    [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {c : ℝ≥0∞} (hc0 : 0 < c)
    {P : ℕ → Measure X} [∀ n, IsProbabilityMeasure (P n)]
    (hstep : ∀ n, TauCeti.transportCost (fun z : X × X ↦ min (edist z.1 z.2) c)
      (P n) (P (n + 1)) < (2 : ℝ≥0∞)⁻¹ ^ n) :
    ∃ P_lim : Measure X, IsProbabilityMeasure P_lim ∧
      Tendsto (fun n ↦ TauCeti.transportCost (fun z : X × X ↦ min (edist z.1 z.2) c) (P n) P_lim)
        atTop (𝓝 0) := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : Nonempty X := Measure.nonempty_of_neZero (P 0)
  choose π hπ hπlt using fun n ↦ TauCeti.transportCost_lt_iff.1 (hstep n)
  have : ∀ n, IsProbabilityMeasure (π n) := fun n ↦ (hπ n).isProbabilityMeasure
  set Q : Measure (ℕ → X) := TauCeti.Measure.chainMeasure (X := fun _ ↦ X) π
  have hev (n : ℕ) : Measurable fun ω : ℕ → X ↦ ω n := measurable_pi_apply n
  have hmc : Measurable fun z : X × X ↦ min (edist z.1 z.2) c :=
    measurable_edist.min measurable_const
  have hjump (n : ℕ) : ∫⁻ ω, min (edist (ω n) (ω (n + 1))) c ∂Q ≤ (2 : ℝ≥0∞)⁻¹ ^ n :=
    (by rw [← TauCeti.Measure.map_adjacent_chainMeasure_of_isCoupling hπ n,
        lintegral_map hmc ((hev n).prodMk (hev (n + 1)))] :
      ∫⁻ ω, min (edist (ω n) (ω (n + 1))) c ∂Q = ∫⁻ z, min (edist z.1 z.2) c ∂(π n)) ▸ (hπlt n).le
  have hb : ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n ≠ ∞ := by
    simp [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
  have htot : ∫⁻ ω, ∑' n : ℕ, min (edist (ω n) (ω (n + 1))) c ∂Q ≠ ∞ := by
    have heq := lintegral_tsum (μ := Q) (f := fun n (ω : ℕ → X) ↦ min (edist (ω n) (ω (n + 1))) c)
      fun n ↦ (hmc.comp ((hev n).prodMk (hev (n + 1)))).aemeasurable
    exact heq ▸ ne_top_of_le_ne_top hb (tsum_le_tsum hjump)
  have hcauchy : ∀ᵐ ω ∂Q, CauchySeq ω :=
    (ae_lt_top (Measurable.tsum fun n ↦
      hmc.comp ((hev n).prodMk (hev (n + 1)))) htot).mono
      fun _ hω ↦ cauchySeq_of_tsum_min_edist_ne_top hc0 hω.ne
  obtain ⟨Z, hZ, hZlim, hcoupling⟩ :=
    TauCeti.Measure.exists_measurable_isCoupling_map_chainMeasure hπ hcauchy
  refine ⟨Q.map Z, (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 inferInstance, ?_⟩
  have htail (n : ℕ) :
      TauCeti.transportCost (fun z : X × X ↦ min (edist z.1 z.2) c) (P n) (Q.map Z) ≤
        ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + k) :=
    calc TauCeti.transportCost (fun z : X × X ↦ min (edist z.1 z.2) c) (P n) (Q.map Z)
        ≤ ∫⁻ ω, min (edist (ω n) (Z ω)) c ∂Q :=
          (TauCeti.transportCost_le_lintegral (hcoupling n) _).trans_eq
            (lintegral_map hmc ((hev n).prodMk hZ))
      _ ≤ ∫⁻ ω, ∑' k : ℕ, min (edist (ω (n + k)) (ω (n + k + 1))) c ∂Q := by
          refine lintegral_mono_ae (hZlim.mono fun ω hω ↦ ?_)
          have hshift : Tendsto (fun d : ℕ ↦ ω (n + d)) atTop (𝓝 (Z ω)) :=
            (hω.comp (tendsto_add_atTop_nat n)).congr fun d ↦ congrArg ω (Nat.add_comm d n)
          have hlim : Tendsto (fun d : ℕ ↦ min (edist (ω n) (ω (n + d))) c) atTop
              (𝓝 (min (edist (ω n) (Z ω)) c)) :=
            ((continuous_edist.comp (continuous_const.prodMk continuous_id)).min
              continuous_const).continuousAt.tendsto.comp hshift
          exact le_of_tendsto hlim (.of_forall fun d ↦
            (min_edist_add_le_sum ω c n d).trans (sum_le_tsum (Finset.range d)))
      _ = ∑' k : ℕ, ∫⁻ ω, min (edist (ω (n + k)) (ω (n + k + 1))) c ∂Q :=
          lintegral_tsum fun k ↦ (hmc.comp ((hev (n + k)).prodMk (hev (n + k + 1)))).aemeasurable
      _ ≤ ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + k) := tsum_le_tsum fun k ↦ hjump (n + k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) htail
  simpa only [add_comm] using ENNReal.tendsto_sum_nat_add _ hb

/-- **Completeness of `(FiniteMeasure X, W_p^{a,b})` (`1 ≤ p < ∞`)**: on a complete separable
metric space, every Cauchy sequence of finite Borel measures with respect to
`genWassersteinEDist a b p` (`0 < a < ∞`, `0 < b < ∞`, `1 ≤ p < ∞`) converges to a finite Borel
measure. -/
theorem exists_isFiniteMeasure_tendsto_genWassersteinEDist_of_cauchy {X : Type*}
    [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {a b p : ℝ≥0∞}
    (ha0 : 0 < a) (ha_top : a ≠ ∞) (hb0 : 0 < b) (hb_top : b ≠ ∞)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {μs : ℕ → Measure X} [∀ n, IsFiniteMeasure (μs n)]
    (hcauchy : Tendsto (fun q : ℕ × ℕ ↦ genWassersteinEDist a b p (μs q.1) (μs q.2))
      (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧
      Tendsto (fun n ↦ genWassersteinEDist a b p (μs n) μ) atTop (𝓝 0) := by
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have hc1 := (tendsto_genWassersteinEDist_prod_iff_one measurable_edist ha0 ha_top hb0 hb_top
    hp hp_top).1 hcauchy
  suffices h1 : ∃ μ : Measure X, IsFiniteMeasure μ ∧
      Tendsto (fun n ↦ genWassersteinEDist a b 1 (μs n) μ) atTop (𝓝 0) by
    obtain ⟨μ, hμ, hlim⟩ := h1
    exact ⟨μ, hμ,
      (tendsto_genWassersteinEDist_iff_one measurable_edist ha_top hb0 hb_top hp hp_top).2 hlim⟩
  have hmass_cauchy : CauchySeq fun n ↦ (μs n).real univ := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_of_tendsto_prod_zero hc1
      (ENNReal.mul_pos ha0.ne' (ENNReal.ofReal_pos.2 hε).ne')
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hen := (ENNReal.mul_lt_mul_iff_right ha0.ne' ha_top).1 <|
      (mul_enorm_measureReal_sub_le_genWassersteinEDist a b 1 (μs m) (μs n)).trans_lt
        (hN m hm n hn)
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff hε] at hen
    rwa [Real.dist_eq]
  obtain ⟨m, hm_lim⟩ := cauchySeq_tendsto_of_complete hmass_cauchy
  have hm_enn : Tendsto (fun n ↦ μs n univ) atTop (𝓝 (ENNReal.ofReal m)) := by
    simpa [Function.comp_def, ofReal_measureReal] using
      (ENNReal.continuous_ofReal.tendsto m).comp hm_lim
  rcases eq_or_lt_of_le (ge_of_tendsto hm_lim (.of_forall fun _ ↦ measureReal_nonneg))
    with rfl | hm_pos
  · refine ⟨0, inferInstance, ?_⟩
    simp only [genWassersteinEDist_zero_right]
    exact tendsto_const_mul_zero ha_top (by simpa using hm_enn)
  · obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hm_lim.eventually (le_mem_nhds (half_lt_self hm_pos)))
    let μs' : ℕ → Measure X := fun n ↦ μs (n + N₀)
    have hm_pos' (n : ℕ) : (0 : ℝ≥0∞) < μs' n univ := by
      rw [← ofReal_measureReal (μ := μs' n)]
      exact ENNReal.ofReal_pos.2
        (lt_of_lt_of_le (half_pos hm_pos) (hN₀ (n + N₀) (Nat.le_add_left _ _)))
    let P : ℕ → Measure X := fun n ↦ (μs' n univ)⁻¹ • μs' n
    have : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ ⟨by
      rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (hm_pos' n).ne' (measure_ne_top _ _)]⟩
    have hμs'_eq (n : ℕ) : μs' n = (μs' n univ) • P n := by
      rw [smul_smul, ENNReal.mul_inv_cancel (hm_pos' n).ne' (measure_ne_top _ _), one_smul]
    have hc1' := hc1.comp ((tendsto_add_atTop_nat N₀).prodMap (tendsto_add_atTop_nat N₀))
    have hm_diff : Tendsto (fun q : ℕ × ℕ ↦ a * max (μs' q.2 univ - μs' q.1 univ)
        (μs' q.1 univ - μs' q.2 univ)) (atTop ×ˢ atTop) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc1' (fun _ ↦ zero_le) fun q ↦ by
        rw [max_comm]; exact mul_max_sub_le_genWassersteinEDist a b 1 (μs' q.1) (μs' q.2)
    set c₀ : ℝ≥0∞ := ENNReal.ofReal (m / 2)
    have hc₀0 : c₀ ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hm_pos)).ne'
    have hprod : Tendsto (fun q : ℕ × ℕ ↦
        μs' q.1 univ * genWassersteinEDist a b 1 (P q.1) (P q.2)) (atTop ×ˢ atTop) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by rw [← add_zero (0 : ℝ≥0∞)]; exact hc1'.add hm_diff) (fun _ ↦ zero_le) fun q ↦ by
          have h1 := genWassersteinEDist_smul_right_le a b 1 (μs' q.1) (P q.2)
            (m₁ := μs' q.2 univ) (m₂ := μs' q.1 univ) (measure_ne_top _ _) (measure_ne_top _ _)
          rw [← hμs'_eq q.2] at h1
          rwa [← genWassersteinEDist_one_smul a hb_top (measure_ne_top _ _), ← hμs'_eq q.1]
    have hP_cauchy : Tendsto (fun q : ℕ × ℕ ↦ genWassersteinEDist a b 1 (P q.1) (P q.2))
        (atTop ×ˢ atTop) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_div_const_zero c₀ hc₀0 hprod) (fun _ ↦ zero_le) fun q ↦ by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hc₀0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          refine mul_le_mul_left ?_ _
          rw [← ofReal_measureReal (μ := μs' q.1)]
          exact ENNReal.ofReal_le_ofReal (hN₀ (q.1 + N₀) (Nat.le_add_left _ _))
    set c : ℝ≥0∞ := 2 * (a / b)
    have hc0 : 0 < c := ENNReal.mul_pos two_ne_zero (ENNReal.div_pos ha0.ne' hb_top).ne'
    have hT_cauchy : Tendsto (fun q : ℕ × ℕ ↦
        TauCeti.transportCost (fun z : X × X ↦ min (edist z.1 z.2) c) (P q.1) (P q.2))
        (atTop ×ˢ atTop) (𝓝 0) :=
      (tendsto_div_const_zero b hb0.ne' hP_cauchy).congr fun q ↦ by
        rw [genWassersteinEDist_one_eq_mul_unbalancedTransportCost measurable_edist a hb0 hb_top,
          unbalancedTransportCost_eq_transportCost_min measurable_edist (a / b)
            (by simp : P q.1 univ = P q.2 univ),
          mul_comm, ENNReal.mul_div_cancel_right hb0.ne' hb_top]
    have htwo_pos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 ENNReal.ofNat_ne_top
    choose N hN using fun k : ℕ ↦
      exists_nat_of_tendsto_prod_zero hT_cauchy (ENNReal.pow_pos htwo_pos k)
    let φ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
    have hφ_ge (k : ℕ) : N k ≤ φ k := by
      cases k with | zero => exact le_rfl | succ k => exact le_max_right _ _
    obtain ⟨P_lim, hP_lim, hP_lim_sub⟩ := exists_isProbabilityMeasure_tendsto_transportCost_min hc0
      (P := fun k ↦ P (φ k)) fun k ↦
        hN k (φ k) (hφ_ge k) (φ (k + 1)) ((hφ_ge k).trans (hφ_mono (Nat.lt_succ_self k)).le)
    have : IsProbabilityMeasure P_lim := hP_lim
    have hW1_sub : Tendsto (fun k ↦ genWassersteinEDist a b 1 (P (φ k)) P_lim) atTop (𝓝 0) :=
      (tendsto_const_mul_zero hb_top hP_lim_sub).congr fun k ↦ by
        rw [genWassersteinEDist_one_eq_mul_unbalancedTransportCost measurable_edist a hb0 hb_top,
          unbalancedTransportCost_eq_transportCost_min measurable_edist (a / b)
            (by simp : P (φ k) univ = P_lim univ)]
    have hW1_P : Tendsto (fun n ↦ genWassersteinEDist a b 1 (P n) P_lim) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]; intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_of_tendsto_prod_zero hP_cauchy (ENNReal.half_pos hε.ne')
      obtain ⟨K, hK⟩ := eventually_atTop.1
        (hW1_sub.eventually (Iio_mem_nhds (ENNReal.half_pos hε.ne')))
      refine eventually_atTop.2 ⟨M, fun n hn ↦ ?_⟩
      set k := max K M
      exact ((genWassersteinEDist_triangle measurable_edist a hb_top le_rfl
        (P n) (P (φ k)) P_lim).trans (add_le_add
          (hM n hn (φ k) ((le_max_right K M).trans (hφ_mono.id_le k))).le
          (hK k (le_max_left K M)).le)).trans_eq (ENNReal.add_halves ε)
    set μ : Measure X := ENNReal.ofReal m • P_lim
    have : IsFiniteMeasure μ := ⟨by
      rw [smul_apply, measure_univ, smul_eq_mul, mul_one]; exact ENNReal.ofReal_lt_top⟩
    refine ⟨μ, inferInstance, ?_⟩
    rw [← tendsto_add_atTop_iff_nat N₀]
    have hm_enn' : Tendsto (fun n ↦ μs' n univ) atTop (𝓝 (ENNReal.ofReal m)) :=
      hm_enn.comp (tendsto_add_atTop_nat N₀)
    have hprod' : Tendsto (fun n ↦ μs' n univ * genWassersteinEDist a b 1 (P n) P_lim)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.mul hm_enn' (Or.inr ENNReal.zero_ne_top) hW1_P
        (Or.inr ENNReal.ofReal_ne_top)
    have hmax' := tendsto_mul_max_sub_of_tendsto ha_top ENNReal.ofReal_ne_top hm_enn'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by rw [← add_zero (0 : ℝ≥0∞)]; exact hprod'.add hmax') (fun _ ↦ zero_le) fun n ↦ ?_
    refine (genWassersteinEDist_smul_right_le a b 1 (μs' n) P_lim
      (measure_ne_top (μs' n) univ) ENNReal.ofReal_ne_top).trans_eq ?_
    congr 1
    nth_rw 1 [hμs'_eq n]
    exact genWassersteinEDist_one_smul a hb_top (measure_ne_top (μs' n) univ) (P n) P_lim

/-- **Completeness of `(FiniteMeasure X, genWassersteinDist a b p)` (`1 ≤ p < ∞`)**: on a complete
separable metric space, every Cauchy sequence of finite Borel measures for `genWassersteinDist`
converges to a finite Borel measure. -/
theorem exists_isFiniteMeasure_tendsto_genWassersteinDist_of_cauchy {X : Type*}
    [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] {a b : ℝ≥0} (ha0 : 0 < a) (hb0 : 0 < b)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {μs : ℕ → Measure X} [∀ n, IsFiniteMeasure (μs n)]
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      genWassersteinDist a b p (μs m) (μs n) < ε) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧
      Tendsto (fun n ↦ genWassersteinDist a b p (μs n) μ) atTop (𝓝 0) := by
  have hc_edist : Tendsto (fun q : ℕ × ℕ ↦ genWassersteinEDist a b p (μs q.1) (μs q.2))
      (atTop ×ˢ atTop) (𝓝 0) := ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ by
    rcases eq_or_ne ε ∞ with rfl | hε_top
    · exact .of_forall fun _ ↦ le_top
    obtain ⟨N, hN⟩ := hcauchy ε.toReal (ENNReal.toReal_pos hε.ne' hε_top)
    refine Filter.eventually_prod_iff.2 ⟨fun m ↦ N ≤ m, eventually_ge_atTop N,
      fun n ↦ N ≤ n, eventually_ge_atTop N, fun {m} hm {n} hn ↦ ?_⟩
    rw [← ofReal_genWassersteinDist]
    exact (ENNReal.ofReal_le_ofReal (hN m hm n hn).le).trans_eq (ENNReal.ofReal_toReal hε_top)
  obtain ⟨μ, hμ, hlim⟩ := exists_isFiniteMeasure_tendsto_genWassersteinEDist_of_cauchy
    (by exact_mod_cast ha0) ENNReal.coe_ne_top (by exact_mod_cast hb0) ENNReal.coe_ne_top
    hp hp_top hc_edist
  exact ⟨μ, hμ, tendsto_genWassersteinDist_zero_iff_edist.2 hlim⟩

end Completeness

/-! ### 5. Lipschitz pushforward, displacement, and ODE flow stability -/

section PushforwardAndFlow

private lemma isSubCoupling_map_prodMap {X : Type*} [MeasurableSpace X] {f g : X → X}
    (hf : Measurable f) (hg : Measurable g) {π : Measure (X × X)} {μ ν : Measure X}
    (hπ : IsSubCoupling π μ ν) :
    IsSubCoupling (π.map (Prod.map f g)) (μ.map f) (ν.map g) :=
  ⟨by rw [Measure.fst, Measure.map_map measurable_fst (hf.prodMap hg),
        show Prod.fst ∘ Prod.map f g = f ∘ Prod.fst from rfl,
        ← Measure.map_map hf measurable_fst]; exact Measure.map_mono hπ.fst_le hf,
   by rw [Measure.snd, Measure.map_map measurable_snd (hf.prodMap hg),
        show Prod.snd ∘ Prod.map f g = g ∘ Prod.snd from rfl,
        ← Measure.map_map hg measurable_snd]; exact Measure.map_mono hπ.snd_le hg⟩

/-- **Spatial Lipschitz pushforward bound**: pushing forward finite measures along a measurable
`K`-Lipschitz map scales `genWassersteinEDist a b p` by at most `max 1 K`. -/
theorem genWassersteinEDist_map_le_mul {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) {f : X → X} {K : ℝ≥0}
    (hf_meas : Measurable f) (hf_lip : LipschitzWith K f)
    (a : ℝ≥0∞) {b : ℝ≥0∞} (hb_top : b ≠ ∞) (p : ℝ≥0∞)
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinEDist a b p (μ.map f) (ν.map f) ≤
      max 1 (K : ℝ≥0∞) * genWassersteinEDist a b p μ ν := by
  have : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  have : IsFiniteMeasure (ν.map f) := Measure.isFiniteMeasure_map ν f
  set M : ℝ≥0∞ := max 1 (K : ℝ≥0∞)
  have hM0 : M ≠ 0 := (zero_lt_one.trans_le (le_max_left 1 _)).ne'
  have hM_top : M ≠ ∞ := (max_lt_iff.2 ⟨ENNReal.one_lt_top, ENNReal.coe_lt_top⟩).ne
  rw [genWassersteinEDist_eq_iInf_isSubCoupling a hb_top p μ ν, ENNReal.mul_iInf_of_ne hM0 hM_top]
  refine le_iInf fun π ↦ ?_
  by_cases hπ : IsSubCoupling π μ ν
  · rw [iInf_pos hπ]
    have hff : Measurable (Prod.map f f) := hf_meas.prodMap hf_meas
    have heLp : eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (π.map (Prod.map f f)) ≤
        (K : ℝ≥0∞) * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π := by
      rw [eLpNorm_map_measure hd.aestronglyMeasurable hff.aemeasurable]
      refine (eLpNorm_mono_eNorm (hd.comp hff).aestronglyMeasurable fun ⟨x, y⟩ ↦ ?_).trans_eq
        (eLpNorm_const_mul_ennreal hd.aestronglyMeasurable)
      simpa only [Function.comp_def, Prod.map_apply, eNorm_eq_self] using hf_lip x y
    refine (genWassersteinEDist_le_of_isSubCoupling
      (isSubCoupling_map_prodMap hf_meas hf_meas hπ)).trans ?_
    rw [Measure.map_apply hf_meas .univ, Measure.map_apply hf_meas .univ,
      Measure.map_apply hff .univ, preimage_univ, preimage_univ, mul_add M]
    refine add_le_add ?_ (((mul_le_mul_right heLp b).trans_eq (by ring)).trans
      (mul_le_mul_left (le_max_right 1 (K : ℝ≥0∞)) _))
    simpa only [one_mul] using mul_le_mul_left (le_max_left 1 (K : ℝ≥0∞))
      (a * ((μ univ - π univ) + (ν univ - π univ)))
  · rw [iInf_neg hπ, ENNReal.mul_top hM0]; exact le_top

section PushforwardMetric

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- **Displacement pushforward bound (`0 < p < ∞`)**: if `dist (f x) x ≤ B` everywhere, then
`genWassersteinEDist a b p μ (μ.map f) ≤ b * (ENNReal.ofReal B * (μ univ) ^ p.toReal⁻¹)`. -/
theorem genWassersteinEDist_self_map_le {f : X → X} {B : ℝ}
    (hf : Measurable f) (hfB : ∀ x, dist (f x) x ≤ B) (a b : ℝ≥0∞) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (μ : Measure X) [IsFiniteMeasure μ] :
    genWassersteinEDist a b p μ (μ.map f) ≤
      b * (ENNReal.ofReal B * (μ univ) ^ p.toReal⁻¹) := by
  have hmass : μ univ = (μ.map f) univ := by rw [Measure.map_apply hf .univ, preimage_univ]
  refine (genWassersteinEDist_le_mul_wassersteinEDist a b p hmass).trans (mul_le_mul_right ?_ b)
  refine (TauCeti.wassersteinEDist_map_le measurable_edist hf.aemeasurable p (μ := μ)).trans ?_
  have hmeas : Measurable fun x ↦ edist x (f x) := measurable_edist.comp (measurable_id.prodMk hf)
  refine (eLpNorm_mono_eNorm (g := fun _ : X ↦ ENNReal.ofReal B) hmeas.aestronglyMeasurable
    fun x ↦ by
      rw [eNorm_eq_self, eNorm_eq_self, edist_comm, edist_dist]
      exact ENNReal.ofReal_le_ofReal (hfB x)).trans_eq ?_
  rw [eLpNorm_const' (ENNReal.ofReal B) hp0 hp_top, eNorm_eq_self, one_div]

/-- **Displacement pushforward bound (`p = ∞`)**: if `dist (f x) x ≤ B` everywhere, then
`genWassersteinEDist a b ∞ μ (μ.map f) ≤ b * ENNReal.ofReal B`. -/
theorem genWassersteinEDist_self_map_top_le {f : X → X} {B : ℝ}
    (hf : Measurable f) (hfB : ∀ x, dist (f x) x ≤ B) (a b : ℝ≥0∞)
    (μ : Measure X) [IsFiniteMeasure μ] :
    genWassersteinEDist a b ∞ μ (μ.map f) ≤ b * ENNReal.ofReal B := by
  have hmass : μ univ = (μ.map f) univ := by rw [Measure.map_apply hf .univ, preimage_univ]
  refine (genWassersteinEDist_le_mul_wassersteinEDist a b ∞ hmass).trans (mul_le_mul_right ?_ b)
  refine (TauCeti.wassersteinEDist_map_le measurable_edist hf.aemeasurable ∞ (μ := μ)).trans ?_
  have hmeas : Measurable fun x ↦ edist x (f x) := measurable_edist.comp (measurable_id.prodMk hf)
  refine (eLpNorm_mono_eNorm (g := fun _ : X ↦ ENNReal.ofReal B) hmeas.aestronglyMeasurable
    fun x ↦ by
      rw [eNorm_eq_self, eNorm_eq_self, edist_comm, edist_dist]
      exact ENNReal.ofReal_le_ofReal (hfB x)).trans ?_
  by_cases hμ : μ = 0
  · simp [hμ]
  · rw [eLpNorm_const (ENNReal.ofReal B) ENNReal.top_ne_zero hμ]; simp

/-- **Two-map perturbation pushforward bound (`1 ≤ p < ∞`)**: if
`dist (f x) (g y) ≤ K * dist x y + B` with `0 ≤ B`, then
`W_p^{a,b}(f # μ, g # ν) ≤ max 1 K * W_p^{a,b}(μ, ν) + b * (ofReal B * min(μ,ν)^{1/p})`. -/
theorem genWassersteinEDist_map_perturbation_le {f g : X → X} {K : ℝ≥0} {B : ℝ}
    (hf : Measurable f) (hg : Measurable g) (hB : 0 ≤ B)
    (hfg : ∀ x y, dist (f x) (g y) ≤ K * dist x y + B) (a : ℝ≥0∞) {b : ℝ≥0∞} (hb_top : b ≠ ∞)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    genWassersteinEDist a b p (μ.map f) (ν.map g) ≤
      max 1 (K : ℝ≥0∞) * genWassersteinEDist a b p μ ν +
        b * (ENNReal.ofReal B * min (μ univ) (ν univ) ^ p.toReal⁻¹) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have : IsFiniteMeasure (μ.map f) := Measure.isFiniteMeasure_map μ f
  have : IsFiniteMeasure (ν.map g) := Measure.isFiniteMeasure_map ν g
  set M : ℝ≥0∞ := max 1 (K : ℝ≥0∞)
  have hM0 : M ≠ 0 := (zero_lt_one.trans_le (le_max_left 1 _)).ne'
  have hM_top : M ≠ ∞ := (max_lt_iff.2 ⟨ENNReal.one_lt_top, ENNReal.coe_lt_top⟩).ne
  rw [genWassersteinEDist_eq_iInf_isSubCoupling a hb_top p μ ν,
    ENNReal.mul_iInf_of_ne hM0 hM_top]; simp only [ENNReal.iInf_add]
  refine le_iInf fun π ↦ ?_
  by_cases hπ : IsSubCoupling π μ ν
  · rw [iInf_pos hπ]
    have hfgm : Measurable (Prod.map f g) := hf.prodMap hg
    have hπ_min : π univ ≤ min (μ univ) (ν univ) :=
      le_min (Measure.fst_univ.symm.trans_le (hπ.fst_le univ))
        (Measure.snd_univ.symm.trans_le (hπ.snd_le univ))
    have hpt (z : X × X) : edist (f z.1) (g z.2) ≤
        (K : ℝ≥0∞) * edist z.1 z.2 + ENNReal.ofReal B := by
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg,
        ← ENNReal.ofReal_add (mul_nonneg K.coe_nonneg dist_nonneg) hB]
      exact ENNReal.ofReal_le_ofReal (hfg z.1 z.2)
    have heLp : eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (π.map (Prod.map f g)) ≤
        (K : ℝ≥0∞) * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π +
          ENNReal.ofReal B * min (μ univ) (ν univ) ^ p.toReal⁻¹ := by
      rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable hfgm.aemeasurable]
      refine ((eLpNorm_mono_eNorm (g := (fun z : X × X ↦ (K : ℝ≥0∞) * edist z.1 z.2) +
        fun _ : X × X ↦ ENNReal.ofReal B) (measurable_edist.comp hfgm).aestronglyMeasurable
          fun ⟨x, y⟩ ↦ by simpa only [Function.comp_def, Prod.map_apply, Pi.add_apply,
            eNorm_eq_self] using hpt (x, y)).trans (eLpNorm_add_le hp)).trans ?_
      rw [eLpNorm_const_mul_ennreal measurable_edist.aestronglyMeasurable,
        eLpNorm_const' (ENNReal.ofReal B) hp0 hp_top, eNorm_eq_self, one_div]
      exact add_le_add le_rfl (mul_le_mul_right
        (ENNReal.rpow_le_rpow hπ_min (inv_nonneg.2 ENNReal.toReal_nonneg)) _)
    refine (genWassersteinEDist_le_of_isSubCoupling (isSubCoupling_map_prodMap hf hg hπ)).trans ?_
    rw [Measure.map_apply hf .univ, Measure.map_apply hg .univ, Measure.map_apply hfgm .univ]
    simp only [preimage_univ, mul_add M]
    calc a * ((μ univ - π univ) + (ν univ - π univ)) +
          b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p (π.map (Prod.map f g))
        ≤ (a * ((μ univ - π univ) + (ν univ - π univ)) +
            (K : ℝ≥0∞) * (b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π)) +
            b * (ENNReal.ofReal B * min (μ univ) (ν univ) ^ p.toReal⁻¹) :=
          (add_le_add le_rfl (mul_le_mul_right heLp b)).trans_eq (by rw [mul_add b]; ring)
      _ ≤ (M * (a * ((μ univ - π univ) + (ν univ - π univ))) +
            M * (b * eLpNorm (fun z : X × X ↦ edist z.1 z.2) p π)) +
            b * (ENNReal.ofReal B * min (μ univ) (ν univ) ^ p.toReal⁻¹) := by
          refine add_le_add (add_le_add ?_ (mul_le_mul_left (le_max_right 1 _) _)) le_rfl
          simpa only [one_mul] using mul_le_mul_left (le_max_left 1 (K : ℝ≥0∞))
            (a * ((μ univ - π univ) + (ν univ - π univ)))
  · rw [iInf_neg hπ, ENNReal.mul_top hM0, top_add]; exact le_top

end PushforwardMetric

section ODEFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

private lemma max_one_coe_eq_ofReal_exp {K : ℝ≥0} {x : ℝ} (hx : 0 ≤ x)
    (hK : (K : ℝ) = Real.exp x) :
    max (1 : ℝ≥0∞) (K : ℝ≥0∞) = ENNReal.ofReal (Real.exp x) := by
  rw [← hK, ENNReal.ofReal_coe_nnreal]
  exact max_eq_right (ENNReal.one_le_coe_iff.2 (NNReal.coe_le_coe.1 (hK ▸ Real.one_le_exp hx)))

private lemma exp_gronwall_relax_gw {L : ℝ≥0} {D τ : ℝ} (hD : 0 ≤ D) (hτ : 0 ≤ τ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (b W m : ℝ≥0∞) :
    ENNReal.ofReal (Real.exp (L * τ)) * W + b * (ENNReal.ofReal (gronwallBound 0 L D τ) * m) ≤
      ENNReal.ofReal (Real.exp (((p.toReal + 1) / p.toReal) * L * τ)) * W +
        b * (m * ENNReal.ofReal (Real.exp (L * τ / p.toReal) * gronwallBound 0 L D τ)) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have hG0 : 0 ≤ gronwallBound 0 L D τ := by
    simpa only [gronwallBound_x0] using gronwallBound_mono le_rfl hD L.coe_nonneg hτ
  refine add_le_add ?_ ?_
  · gcongr
    have h1 : 1 ≤ (p.toReal + 1) / p.toReal := by rw [le_div_iff₀ hp_pos]; linarith
    nlinarith [L.coe_nonneg]
  · rw [mul_comm (ENNReal.ofReal (gronwallBound 0 L D τ)) m]; gcongr
    nlinarith [Real.one_le_exp (div_nonneg (mul_nonneg L.coe_nonneg hτ) hp_pos.le)]

/-- **Spatial Lipschitz pushforward stability of `W_p^{a,b}` under `ODE.globalSolution`**. -/
theorem genWassersteinEDist_map_globalSolution_le (v : E → E) {L : ℝ≥0} (hv : LipschitzWith L v)
    (a : ℝ≥0∞) {b : ℝ≥0∞} (hb_top : b ≠ ∞) (p : ℝ≥0∞) (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : ℝ) :
    genWassersteinEDist a b p (μ.map fun x ↦ ODE.globalSolution v hv x t)
      (ν.map fun x ↦ ODE.globalSolution v hv x t) ≤
      ENNReal.ofReal (Real.exp (L * |t|)) * genWassersteinEDist a b p μ ν := by
  have h := genWassersteinEDist_map_le_mul measurable_edist
    (ODE.lipschitzWith_globalSolution v hv t).continuous.measurable
    (ODE.lipschitzWith_globalSolution v hv t) a hb_top p μ ν
  rwa [max_one_coe_eq_ofReal_exp (K := ⟨Real.exp (L * |t|), (Real.exp_pos _).le⟩)
    (mul_nonneg L.coe_nonneg (abs_nonneg t)) rfl] at h

/-- **Displacement bound for `W_p^{a,b}` (`0 < p < ∞`) under `ODE.globalSolution`**, preserving
the exact transport weight `b`. -/
theorem genWassersteinEDist_self_map_globalSolution_le (v : E → E) {L : ℝ≥0}
    (hv : LipschitzWith L v) {M : ℝ} (hM : ∀ x, ‖v x‖ ≤ M) (a b : ℝ≥0∞) {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (μ : Measure E) [IsFiniteMeasure μ] (t : ℝ) :
    genWassersteinEDist a b p μ (μ.map fun x ↦ ODE.globalSolution v hv x t) ≤
      b * (ENNReal.ofReal (|t| * M) * (μ univ) ^ p.toReal⁻¹) :=
  genWassersteinEDist_self_map_le (ODE.lipschitzWith_globalSolution v hv t).continuous.measurable
    (fun x ↦ ODE.dist_globalSolution_self_le v hv hM x t) a b hp0 hp_top μ

/-- **Sharpness witness on `ℝ`** for `MeasureTheory.genWassersteinEDist_self_map_globalSolution_le`:
pushing `Measure.dirac 0` along the unit constant field (`M = 1`) yields
`min (2 * a) (b * ENNReal.ofReal |t|)`, witnessing sharpness of the transport weight `b`. -/
theorem genWassersteinEDist_dirac_zero_map_globalSolution_const_one (a : ℝ≥0∞) {b : ℝ≥0∞}
    (hb_top : b ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) (t : ℝ) :
    genWassersteinEDist a b p (Measure.dirac (0 : ℝ))
      ((Measure.dirac (0 : ℝ)).map fun x ↦
        ODE.globalSolution (fun _ : ℝ ↦ (1 : ℝ)) (LipschitzWith.const 1) x t) =
      min (2 * a) (b * ENNReal.ofReal |t|) := by
  have hmeas : Measurable fun x : ℝ ↦
      ODE.globalSolution (fun _ : ℝ ↦ (1 : ℝ)) (LipschitzWith.const 1) x t :=
    (ODE.lipschitzWith_globalSolution _ (LipschitzWith.const 1) t).continuous.measurable
  rw [Measure.map_dirac' hmeas, ODE.globalSolution_const_one, zero_add,
    genWassersteinEDist_dirac_dirac a hb_top hp hp_top, edist_dist, Real.dist_eq, zero_sub, abs_neg]

/-- **Sharp Grönwall perturbation bound for `W_p^{a,b}` (`1 ≤ p < ∞`) under
`ODE.globalSolution`**. -/
theorem genWassersteinEDist_map_globalSolution_perturbation_le (v w : E → E) {L L' : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith L' w) {D : ℝ} (hD : ∀ x, ‖v x - w x‖ ≤ D)
    (a : ℝ≥0∞) {b : ℝ≥0∞} (hb_top : b ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : ℝ) :
    genWassersteinEDist a b p (μ.map fun x ↦ ODE.globalSolution v hv x t)
      (ν.map fun x ↦ ODE.globalSolution w hw x t) ≤
      ENNReal.ofReal (Real.exp (L * |t|)) * genWassersteinEDist a b p μ ν +
        b * (ENNReal.ofReal (gronwallBound 0 L D |t|) * min (μ univ) (ν univ) ^ p.toReal⁻¹) := by
  have hG0 : 0 ≤ gronwallBound 0 L D |t| := by
    simpa only [gronwallBound_x0] using
      gronwallBound_mono le_rfl ((norm_nonneg _).trans (hD 0)) L.coe_nonneg (abs_nonneg t)
  have h := genWassersteinEDist_map_perturbation_le
    (K := ⟨Real.exp (L * |t|), (Real.exp_pos _).le⟩)
    (ODE.lipschitzWith_globalSolution v hv t).continuous.measurable
    (ODE.lipschitzWith_globalSolution w hw t).continuous.measurable
    hG0 (fun x y ↦ ODE.dist_globalSolution_perturbation_le v w hv hw hD x y t)
    a hb_top hp hp_top μ ν
  rwa [max_one_coe_eq_ofReal_exp (K := ⟨Real.exp (L * |t|), (Real.exp_pos _).le⟩)
    (mul_nonneg L.coe_nonneg (abs_nonneg t)) rfl] at h

/-- Relaxed exponential-prefactor form of
`MeasureTheory.genWassersteinEDist_map_globalSolution_perturbation_le` for `0 ≤ t`. -/
theorem genWassersteinEDist_map_globalSolution_perturbation_le_exp_mul (v w : E → E) {L L' : ℝ≥0}
    (hv : LipschitzWith L v) (hw : LipschitzWith L' w) {D : ℝ} (hD : ∀ x, ‖v x - w x‖ ≤ D)
    (a : ℝ≥0∞) {b : ℝ≥0∞} (hb_top : b ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    genWassersteinEDist a b p (μ.map fun x ↦ ODE.globalSolution v hv x t)
      (ν.map fun x ↦ ODE.globalSolution w hw x t) ≤
      ENNReal.ofReal (Real.exp (((p.toReal + 1) / p.toReal) * L * t)) *
        genWassersteinEDist a b p μ ν +
      b * (min (μ univ) (ν univ) ^ p.toReal⁻¹ *
        ENNReal.ofReal (Real.exp (L * t / p.toReal) * gronwallBound 0 L D t)) := by
  have hsharp := genWassersteinEDist_map_globalSolution_perturbation_le v w hv hw hD a hb_top hp
    hp_top μ ν t
  rw [abs_of_nonneg ht] at hsharp
  exact hsharp.trans (exp_gronwall_relax_gw ((norm_nonneg _).trans (hD 0)) ht hp hp_top b _ _)

section Nonautonomous

variable (v : ℝ → E → E) {L : ℝ≥0} (hv_cont : Continuous (uncurry v))
  (hv_lip : ∀ t, LipschitzWith L (v t)) (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M)

/-- **Spatial Lipschitz pushforward stability of `W_p^{a,b}` under `ODE.nonautonomousFlow`**. -/
theorem genWassersteinEDist_map_nonautonomousFlow_le (a : ℝ≥0∞) {b : ℝ≥0∞} (hb_top : b ≠ ∞)
    (p : ℝ≥0∞) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s t : ℝ) :
    genWassersteinEDist a b p (μ.map (ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s t))
      (ν.map (ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s t)) ≤
      ENNReal.ofReal (Real.exp (L * |t - s|)) * genWassersteinEDist a b p μ ν := by
  have h := genWassersteinEDist_map_le_mul measurable_edist
    (ODE.lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound s t).continuous.measurable
    (ODE.lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound s t) a hb_top p μ ν
  rwa [max_one_coe_eq_ofReal_exp (K := ⟨Real.exp (L * |t - s|), (Real.exp_pos _).le⟩)
    (mul_nonneg L.coe_nonneg (abs_nonneg _)) rfl] at h

/-- **Displacement bound for `W_p^{a,b}` (`0 < p < ∞`) under `ODE.nonautonomousFlow`**. -/
theorem genWassersteinEDist_self_map_nonautonomousFlow_le {M : ℝ} (hM : ∀ t x, ‖v t x‖ ≤ M)
    (a b : ℝ≥0∞) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (μ : Measure E) [IsFiniteMeasure μ]
    (s t : ℝ) :
    genWassersteinEDist a b p μ (μ.map (ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s t)) ≤
      b * (ENNReal.ofReal (|t - s| * M) * (μ univ) ^ p.toReal⁻¹) :=
  genWassersteinEDist_self_map_le
    (ODE.lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound s t).continuous.measurable
    (ODE.dist_nonautonomousFlow_self_le v hv_cont hv_lip hv_bound hM s t) a b hp0 hp_top μ

end Nonautonomous

/-- **Sharp Grönwall perturbation bound for `W_p^{a,b}` (`1 ≤ p < ∞`) under
`ODE.nonautonomousFlow`**. -/
theorem genWassersteinEDist_map_nonautonomousFlow_perturbation_le (v w : ℝ → E → E) {L L' : ℝ≥0}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M)
    (hw_cont : Continuous (uncurry w)) (hw_lip : ∀ t, LipschitzWith L' (w t))
    (hw_bound : ∃ M, ∀ t, ‖w t 0‖ ≤ M) {D : ℝ} (hD : ∀ u z, ‖v u z - w u z‖ ≤ D)
    (a : ℝ≥0∞) {b : ℝ≥0∞} (hb_top : b ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s t : ℝ) :
    genWassersteinEDist a b p (μ.map (ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s t))
      (ν.map (ODE.nonautonomousFlow w hw_cont hw_lip hw_bound s t)) ≤
      ENNReal.ofReal (Real.exp (L * |t - s|)) * genWassersteinEDist a b p μ ν +
        b * (ENNReal.ofReal (gronwallBound 0 L D |t - s|) *
          min (μ univ) (ν univ) ^ p.toReal⁻¹) := by
  have hG0 : 0 ≤ gronwallBound 0 L D |t - s| := by
    simpa only [gronwallBound_x0] using
      gronwallBound_mono le_rfl ((norm_nonneg _).trans (hD s 0)) L.coe_nonneg (abs_nonneg _)
  have h := genWassersteinEDist_map_perturbation_le
    (K := ⟨Real.exp (L * |t - s|), (Real.exp_pos _).le⟩)
    (ODE.lipschitzWith_nonautonomousFlow v hv_cont hv_lip hv_bound s t).continuous.measurable
    (ODE.lipschitzWith_nonautonomousFlow w hw_cont hw_lip hw_bound s t).continuous.measurable
    hG0
    (ODE.dist_nonautonomousFlow_perturbation_le v w hv_cont hv_lip hv_bound
      hw_cont hw_lip hw_bound hD s t)
    a hb_top hp hp_top μ ν
  rwa [max_one_coe_eq_ofReal_exp (K := ⟨Real.exp (L * |t - s|), (Real.exp_pos _).le⟩)
    (mul_nonneg L.coe_nonneg (abs_nonneg _)) rfl] at h

/-- Relaxed exponential-prefactor form of
`MeasureTheory.genWassersteinEDist_map_nonautonomousFlow_perturbation_le` for `s ≤ t`. -/
theorem genWassersteinEDist_map_nonautonomousFlow_perturbation_le_exp_mul
    (v w : ℝ → E → E) {L L' : ℝ≥0}
    (hv_cont : Continuous (uncurry v)) (hv_lip : ∀ t, LipschitzWith L (v t))
    (hv_bound : ∃ M, ∀ t, ‖v t 0‖ ≤ M)
    (hw_cont : Continuous (uncurry w)) (hw_lip : ∀ t, LipschitzWith L' (w t))
    (hw_bound : ∃ M, ∀ t, ‖w t 0‖ ≤ M) {D : ℝ} (hD : ∀ u z, ‖v u z - w u z‖ ≤ D)
    (a : ℝ≥0∞) {b : ℝ≥0∞} (hb_top : b ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s t : ℝ} (hst : s ≤ t) :
    genWassersteinEDist a b p (μ.map (ODE.nonautonomousFlow v hv_cont hv_lip hv_bound s t))
      (ν.map (ODE.nonautonomousFlow w hw_cont hw_lip hw_bound s t)) ≤
      ENNReal.ofReal (Real.exp (((p.toReal + 1) / p.toReal) * L * (t - s))) *
        genWassersteinEDist a b p μ ν +
      b * (min (μ univ) (ν univ) ^ p.toReal⁻¹ *
        ENNReal.ofReal (Real.exp (L * (t - s) / p.toReal) * gronwallBound 0 L D (t - s))) := by
  have hsub : 0 ≤ t - s := sub_nonneg.2 hst
  have hsharp := genWassersteinEDist_map_nonautonomousFlow_perturbation_le v w hv_cont hv_lip
    hv_bound hw_cont hw_lip hw_bound hD a hb_top hp hp_top μ ν s t
  rw [abs_of_nonneg hsub] at hsharp
  exact hsharp.trans (exp_gronwall_relax_gw ((norm_nonneg _).trans (hD s 0)) hsub hp hp_top b _ _)

end ODEFlows

end PushforwardAndFlow

end MeasureTheory

end
