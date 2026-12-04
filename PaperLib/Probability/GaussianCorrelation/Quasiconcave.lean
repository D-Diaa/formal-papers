module

public import PaperLib.Probability.GaussianCorrelation.Royen

/-!
# Functional Gaussian Correlation Inequalities for Quasiconcave and Quasiconvex Functions

This module lifts Royen's Gaussian correlation inequality from convex origin-symmetric sets to
measurable, even, quasiconcave and quasiconvex functions $E \to [0, \infty]$ via the layer-cake
representation and Tonelli's theorem (cf. Betz--Polzer, Proposition 5.1):

1. **Mixed quasiconcave--quasiconvex correlation**: if $\mu$ is a centered Gaussian measure on a
   finite-dimensional real inner product space $E$, $f_1, \dots, f_k \colon E \to [0, \infty]$ are
   measurable, even, and quasiconcave, and $g \colon E \to [0, \infty]$ is measurable, even, and
   quasiconvex, then
   $$
     \int_E \left(\prod_{i \in s} f_i(x)\right) g(x)\,\mathrm{d}\mu(x)
       \le \left(\int_E \prod_{i \in s} f_i(x)\,\mathrm{d}\mu(x)\right)
           \left(\int_E g(x)\,\mathrm{d}\mu(x)\right).
   $$
2. **Quasiconcave product and partition correlation**: if $f_i \colon E \to [0, \infty]$ are
   measurable, even, and quasiconcave, then for every finite index set $t$ and family of finite
   index sets $(J_j)_{j \in t}$,
   $$
     \prod_{j \in t} \int_E \prod_{i \in J_j} f_i(x)\,\mathrm{d}\mu(x)
       \le \int_E \prod_{j \in t} \prod_{i \in J_j} f_i(x)\,\mathrm{d}\mu(x).
   $$
   In particular, $\left(\int_E f\,\mathrm{d}\mu\right)\left(\int_E g\,\mathrm{d}\mu\right) \le
   \int_E f g\,\mathrm{d}\mu$ for any two measurable, even, quasiconcave functions
   $f, g \colon E \to [0, \infty]$.

All functional inequalities are proved directly in `[0, ∞]` (`ℝ≥0∞`) via Tonelli's theorem with
no integrability or finiteness side-conditions.

## Main declarations

- `ProbabilityTheory.IsGaussian.measure_inter_compl_le_mul_of_convex_symmetric`: complementary-set
  Gaussian correlation inequality $\mu(K \cap L^c) \le \mu(K)\,\mu(L^c)$.
- `ProbabilityTheory.IsGaussian.lintegral_prod_mul_le_of_quasiconcave_quasiconvex` and
  `ProbabilityTheory.IsGaussian.lintegral_mul_le_of_quasiconcave_quasiconvex`: mixed
  quasiconcave--quasiconvex functional GCI for centered `IsGaussian` measures.
- `ProbabilityTheory.HasGaussianLaw.lintegral_prod_mul_le_of_quasiconcave_quasiconvex`:
  random-vector form of the mixed quasiconcave--quasiconvex GCI.
- `ProbabilityTheory.IsGaussian.prod_lintegral_prod_le_of_quasiconcave`,
  `ProbabilityTheory.IsGaussian.prod_lintegral_le_lintegral_prod_of_quasiconcave`, and
  `ProbabilityTheory.IsGaussian.mul_lintegral_le_lintegral_mul_of_quasiconcave`: quasiconcave
  partition, finite-product, and binary functional GCI for centered `IsGaussian` measures.
- `ProbabilityTheory.HasGaussianLaw.prod_lintegral_prod_le_of_quasiconcave` and
  `ProbabilityTheory.HasGaussianLaw.mul_lintegral_le_lintegral_mul_of_quasiconcave`:
  random-vector forms.
- `ProbabilityTheory.quasiconcave_gci_witness` and
  `ProbabilityTheory.quasiconcave_gci_not_even_witness`: positive and sharpness witnesses showing
  that evenness is essential.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Complementary-Set Gaussian Correlation -/

section ComplementarySet

/-- **Complementary-set Gaussian correlation inequality**: for a centered `IsGaussian` measure `μ`
and measurable, convex, origin-symmetric sets `K, L : Set E`,
`μ (K ∩ Lᶜ) ≤ μ K * μ Lᶜ`. -/
theorem IsGaussian.measure_inter_compl_le_mul_of_convex_symmetric {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {K L : Set E} (hK_meas : MeasurableSet K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hL_meas : MeasurableSet L) (hL_conv : Convex ℝ L) (hL_sym : ∀ x ∈ L, -x ∈ L) :
    μ (K ∩ Lᶜ) ≤ μ K * μ Lᶜ := by
  have hroyen := IsGaussian.measure_mul_le_measure_inter_of_convex_symmetric μ hμ
    hK_meas hK_conv hK_sym hL_meas hL_conv hL_sym
  have hpart : μ (K ∩ L) + μ (K ∩ Lᶜ) = μ K := by
    simpa [Set.sdiff_eq] using measure_inter_add_sdiff K hL_meas
  have hprob : μ L + μ Lᶜ = 1 := by
    rw [measure_add_measure_compl hL_meas, measure_univ]
  have hsum : μ K * μ L + μ (K ∩ Lᶜ) ≤ μ K * μ L + μ K * μ Lᶜ := by
    calc
      μ K * μ L + μ (K ∩ Lᶜ)
          ≤ μ (K ∩ L) + μ (K ∩ Lᶜ) := add_le_add_left hroyen _
      _ = μ K := hpart
      _ = μ K * (μ L + μ Lᶜ) := by rw [hprob, mul_one]
      _ = μ K * μ L + μ K * μ Lᶜ := mul_add _ _ _
  exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top (measure_ne_top μ K)
    (measure_ne_top μ L))).mp hsum

end ComplementarySet

/-! ### Layer-Cake and Product Tonelli Identities -/

section LayerCake

private abbrev posLeb : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

private lemma lintegral_indicator_ofReal_lt (a : ℝ≥0∞) :
    ∫⁻ t, {r : ℝ | ENNReal.ofReal r < a}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t ∂posLeb = a := by
  rw [lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
  simp only [setLIntegral_const, one_mul, posLeb, Measure.restrict_apply
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
  by_cases ha : a = ⊤
  · subst ha
    have hset : {r : ℝ | ENNReal.ofReal r < ⊤} ∩ Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext r
      simp [ENNReal.ofReal_lt_top]
    rw [hset, Real.volume_Ioi]
  · have hset : {r : ℝ | ENNReal.ofReal r < a} ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) a.toReal := by
      ext r
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      constructor
      · rintro ⟨hlt, hr⟩
        refine ⟨hr, ?_⟩
        have ha0 : a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
        rw [← ENNReal.ofReal_toReal ha] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos ha0 ha)).mp hlt
      · rintro ⟨hr0, hrt⟩
        refine ⟨?_, hr0⟩
        rw [← ENNReal.ofReal_toReal ha]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hr0 hrt)).mpr hrt
    rw [hset, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]

private lemma lintegral_indicator_ofReal_le (a : ℝ≥0∞) :
    ∫⁻ t, {r : ℝ | ENNReal.ofReal r ≤ a}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t ∂posLeb = a := by
  rw [lintegral_indicator (measurableSet_le ENNReal.measurable_ofReal measurable_const)]
  simp only [setLIntegral_const, one_mul, posLeb, Measure.restrict_apply
    (measurableSet_le ENNReal.measurable_ofReal measurable_const)]
  by_cases ha : a = ⊤
  · subst ha
    have hset : {r : ℝ | ENNReal.ofReal r ≤ ⊤} ∩ Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext r
      simp
    rw [hset, Real.volume_Ioi]
  · have hset : {r : ℝ | ENNReal.ofReal r ≤ a} ∩ Ioi (0 : ℝ) = Ioc (0 : ℝ) a.toReal := by
      ext r
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨hle, hr⟩
        refine ⟨hr, ?_⟩
        rw [← ENNReal.ofReal_toReal ha] at hle
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
      · rintro ⟨hr0, hrt⟩
        refine ⟨?_, hr0⟩
        rw [← ENNReal.ofReal_toReal ha]
        exact ENNReal.ofReal_le_ofReal hrt
    rw [hset, Real.volume_Ioc, sub_zero, ENNReal.ofReal_toReal ha]

private lemma lintegral_fin_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : Fin n) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin n) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) =
      ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove E 0).symm.measurableEmbedding]
    have hfun : ∀ p : E 0 × ((j : Fin n) → E (Fin.succAbove 0 j)),
        (∏ i : Fin (n + 1), f i (((MeasurableEquiv.piFinSuccAbove E 0).symm p) i)) =
          f 0 p.1 * ∏ j : Fin n, f (Fin.succAbove 0 j) (p.2 j) := by
      rintro ⟨a, g⟩
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hfun]
    have htail_meas : Measurable (fun g : (j : Fin n) → E (Fin.succAbove 0 j) ↦
        ∏ j, f (Fin.succAbove 0 j) (g j)) :=
      Finset.measurable_prod _ fun j _ ↦ (hf (Fin.succAbove 0 j)).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (hf 0).aemeasurable htail_meas.aemeasurable,
      ih (fun j ↦ hf (Fin.succAbove 0 j)), Fin.prod_univ_succ]
    simp only [Fin.succAbove_zero]
    rfl

private lemma lintegral_fintype_prod_eq_prod {ι : Type*} [Fintype ι] {E : ι → Type*}
    {mE : ∀ i, MeasurableSpace (E i)} {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : ι) → E i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : ι) → E i, ∏ i, f i (x i) ∂(Measure.pi μ) =
      ∏ i, ∫⁻ x, f i x ∂(μ i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft μ e
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft E e).measurableEmbedding]
  have hfun : ∀ x : (k : Fin (Fintype.card ι)) → E (e k),
      (∏ i : ι, f i ((MeasurableEquiv.piCongrLeft E e x) i)) =
        ∏ k : Fin (Fintype.card ι), f (e k) (x k) := fun x ↦ by
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [MeasurableEquiv.piCongrLeft]
  simp_rw [hfun]
  rw [lintegral_fin_prod_eq_prod (fun k ↦ hf (e k))]
  exact e.prod_comp (fun i ↦ ∫⁻ x, f i x ∂(μ i))

private lemma finset_prod_eq_lintegral_pi_indicator {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    ∏ i ∈ s, a i =
      ∫⁻ t : s → ℝ,
        ({u : s → ℝ | ∀ i : s, ENNReal.ofReal (u i) ≤ a i}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) t) ∂(Measure.pi fun _ : s ↦ posLeb) := by
  have hprod : ∀ t : s → ℝ,
      ({u : s → ℝ | ∀ i : s, ENNReal.ofReal (u i) ≤ a i}.indicator (fun _ ↦ (1 : ℝ≥0∞)) t) =
        ∏ i : s, {r : ℝ | ENNReal.ofReal r ≤ a i}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t i) := by
    intro t
    by_cases h : ∀ i : s, ENNReal.ofReal (t i) ≤ a i
    · rw [Set.indicator_of_mem h]
      symm
      exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (h i) _
    · rw [Set.indicator_of_notMem h]
      push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem (not_le.mpr hi₀) _)
  simp_rw [hprod]
  rw [lintegral_fintype_prod_eq_prod fun i : s ↦
    measurable_const.indicator (measurableSet_le ENNReal.measurable_ofReal measurable_const)]
  simp_rw [lintegral_indicator_ofReal_le]
  exact (Finset.prod_coe_sort s a).symm

private lemma measurableSet_superlevel_pi {E ι : Type*} [MeasurableSpace E] (s : Finset ι)
    {f : ι → E → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    MeasurableSet {p : E × (s → ℝ) | ∀ i : s, ENNReal.ofReal (p.2 i) ≤ f i p.1} := by
  have heq : {p : E × (s → ℝ) | ∀ i : s, ENNReal.ofReal (p.2 i) ≤ f i p.1} =
      ⋂ i : s, {p : E × (s → ℝ) | ENNReal.ofReal (p.2 i) ≤ f i p.1} := by
    ext p
    simp
  rw [heq]
  exact MeasurableSet.iInter fun i : s ↦
    measurableSet_le (ENNReal.measurable_ofReal.comp ((measurable_pi_apply i).comp measurable_snd))
      ((hf i i.2).comp measurable_fst)

private lemma measurable_measure_superlevel_pi {E ι : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (s : Finset ι) {f : ι → E → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun t : s → ℝ ↦ μ (⋂ i : s, {x | ENNReal.ofReal (t i) ≤ f i x})) := by
  have heq : (fun t : s → ℝ ↦ μ (⋂ i : s, {x | ENNReal.ofReal (t i) ≤ f i x})) =
      fun t ↦ ∫⁻ x, {q : E × (s → ℝ) | ∀ i : s, ENNReal.ofReal (q.2 i) ≤ f i q.1}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (x, t) ∂μ := by
    funext t
    have hslice : (fun x : E ↦
        {q : E × (s → ℝ) | ∀ i : s, ENNReal.ofReal (q.2 i) ≤ f i q.1}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (x, t)) =
        (⋂ i : s, {x : E | ENNReal.ofReal (t i) ≤ f i x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext x
      classical
      simp only [Set.indicator_apply, mem_ofPred_eq, mem_iInter]
    rw [hslice, lintegral_indicator (MeasurableSet.iInter fun i : s ↦
      measurableSet_le measurable_const (hf i i.2)), setLIntegral_const, one_mul]
  rw [heq]
  exact (measurable_const.indicator (measurableSet_superlevel_pi s hf)).lintegral_prod_left'

private lemma measurable_measure_ofReal_lt {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] {g : E → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun r : ℝ ↦ μ {x | ENNReal.ofReal r < g x}) := by
  have heq : (fun r : ℝ ↦ μ {x | ENNReal.ofReal r < g x}) =
      fun r ↦ ∫⁻ x, {q : E × ℝ | ENNReal.ofReal q.2 < g q.1}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (x, r) ∂μ := by
    funext r
    have hslice : (fun x : E ↦
        {q : E × ℝ | ENNReal.ofReal q.2 < g q.1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, r)) =
        {x : E | ENNReal.ofReal r < g x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext x
      simp only [Set.indicator_apply, mem_ofPred_eq]
    rw [hslice, lintegral_indicator (measurableSet_lt measurable_const hg),
      setLIntegral_const, one_mul]
  rw [heq]
  exact (measurable_const.indicator (measurableSet_lt
    (ENNReal.measurable_ofReal.comp measurable_snd) (hg.comp measurable_fst))).lintegral_prod_left'

private lemma lintegral_finset_prod_eq_pi {E ι : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (s : Finset ι) {f : ι → E → ℝ≥0∞}
    (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∏ i ∈ s, f i x ∂μ =
      ∫⁻ t : s → ℝ, μ (⋂ i : s, {x | ENNReal.ofReal (t i) ≤ f i x})
        ∂(Measure.pi fun _ : s ↦ posLeb) := by
  have hmeas_ind : Measurable (fun p : E × (s → ℝ) ↦
      ({q : E × (s → ℝ) | ∀ i : s, ENNReal.ofReal (q.2 i) ≤ f i q.1}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) p)) :=
    measurable_const.indicator (measurableSet_superlevel_pi s hf)
  have h1 : ∀ x : E, ∏ i ∈ s, f i x =
      ∫⁻ t : s → ℝ,
        ({q : E × (s → ℝ) | ∀ i : s, ENNReal.ofReal (q.2 i) ≤ f i q.1}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (x, t)) ∂(Measure.pi fun _ : s ↦ posLeb) := by
    intro x
    rw [finset_prod_eq_lintegral_pi_indicator s (fun i ↦ f i x)]
    rfl
  rw [lintegral_congr h1, lintegral_lintegral_swap hmeas_ind.aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  have hslice : (fun x : E ↦
      ({q : E × (s → ℝ) | ∀ i : s, ENNReal.ofReal (q.2 i) ≤ f i q.1}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (x, t))) =
      (⋂ i : s, {x : E | ENNReal.ofReal (t i) ≤ f i x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext x
    classical
    simp only [Set.indicator_apply, mem_ofPred_eq, mem_iInter]
  rw [hslice, lintegral_indicator (MeasurableSet.iInter fun i : s ↦
    measurableSet_le measurable_const (hf i i.2)), setLIntegral_const, one_mul]

private lemma lintegral_eq_posLeb_meas_ofReal_lt {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂μ = ∫⁻ u : ℝ, μ {x | ENNReal.ofReal u < g x} ∂posLeb := by
  have hset : MeasurableSet {p : E × ℝ | ENNReal.ofReal p.2 < g p.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hg.comp measurable_fst)
  have hmeas_ind : Measurable (fun p : E × ℝ ↦
      {q : E × ℝ | ENNReal.ofReal q.2 < g q.1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) p) :=
    measurable_const.indicator hset
  have h1 : ∀ x : E, g x =
      ∫⁻ u : ℝ, {q : E × ℝ | ENNReal.ofReal q.2 < g q.1}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (x, u) ∂posLeb := fun x ↦
    (lintegral_indicator_ofReal_lt (g x)).symm
  rw [lintegral_congr h1, lintegral_lintegral_swap hmeas_ind.aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  have hslice : (fun x : E ↦
      {q : E × ℝ | ENNReal.ofReal q.2 < g q.1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, u)) =
      {x : E | ENNReal.ofReal u < g x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    funext x
    simp only [Set.indicator_apply, mem_ofPred_eq]
  rw [hslice, lintegral_indicator (measurableSet_lt measurable_const hg),
    setLIntegral_const, one_mul]

end LayerCake

/-! ### Functional Gaussian Correlation Inequalities -/

section FunctionalGCI

/-- **Mixed quasiconcave--quasiconvex functional Gaussian correlation inequality**: for a centered
`IsGaussian` measure `μ` on a finite-dimensional real inner product space `E`, any finite family
`f : ι → E → ℝ≥0∞` of measurable, even, quasiconcave functions on `s : Finset ι`, and any
measurable, even, quasiconvex function `g : E → ℝ≥0∞`,
`∫⁻ x, (∏ i ∈ s, f i x) * g x ∂μ ≤ (∫⁻ x, ∏ i ∈ s, f i x ∂μ) * (∫⁻ x, g x ∂μ)`. -/
theorem IsGaussian.lintegral_prod_mul_le_of_quasiconcave_quasiconvex {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    (s : Finset ι) {f : ι → E → ℝ≥0∞}
    (hf_meas : ∀ i ∈ s, Measurable (f i)) (hf_even : ∀ i ∈ s, ∀ x, f i (-x) = f i x)
    (hf_qc : ∀ i ∈ s, QuasiconcaveOn ℝ Set.univ (f i))
    {g : E → ℝ≥0∞} (hg_meas : Measurable g) (hg_even : ∀ x, g (-x) = g x)
    (hg_qx : QuasiconvexOn ℝ Set.univ g) :
    ∫⁻ x, (∏ i ∈ s, f i x) * g x ∂μ ≤
      (∫⁻ x, ∏ i ∈ s, f i x ∂μ) * (∫⁻ x, g x ∂μ) := by
  let π := Measure.pi fun _ : s ↦ posLeb
  have hjoint_set : MeasurableSet
      {p : E × ((s → ℝ) × ℝ) |
        (∀ i : s, ENNReal.ofReal (p.2.1 i) ≤ f i p.1) ∧ ENNReal.ofReal p.2.2 < g p.1} := by
    have h1 : MeasurableSet {p : E × ((s → ℝ) × ℝ) |
        ∀ i : s, ENNReal.ofReal (p.2.1 i) ≤ f i p.1} := by
      have heq : {p : E × ((s → ℝ) × ℝ) | ∀ i : s, ENNReal.ofReal (p.2.1 i) ≤ f i p.1} =
          ⋂ i : s, {p : E × ((s → ℝ) × ℝ) | ENNReal.ofReal (p.2.1 i) ≤ f i p.1} := by
        ext p; simp
      rw [heq]
      exact MeasurableSet.iInter fun i : s ↦ measurableSet_le
        (ENNReal.measurable_ofReal.comp
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
        ((hf_meas i i.2).comp measurable_fst)
    have h2 : MeasurableSet {p : E × ((s → ℝ) × ℝ) | ENNReal.ofReal p.2.2 < g p.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd))
        (hg_meas.comp measurable_fst)
    exact h1.inter h2
  have hjoint_meas : Measurable (fun p : E × ((s → ℝ) × ℝ) ↦
      {q : E × ((s → ℝ) × ℝ) |
        (∀ i : s, ENNReal.ofReal (q.2.1 i) ≤ f i q.1) ∧ ENNReal.ofReal q.2.2 < g q.1}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) p) :=
    measurable_const.indicator hjoint_set
  have hlhs : ∫⁻ x, (∏ i ∈ s, f i x) * g x ∂μ =
      ∫⁻ p : (s → ℝ) × ℝ,
        μ ((⋂ i : s, {x | ENNReal.ofReal (p.1 i) ≤ f i x}) ∩
            {x | ENNReal.ofReal p.2 < g x}) ∂(π.prod posLeb) := by
    have hpt : ∀ x : E, (∏ i ∈ s, f i x) * g x =
        ∫⁻ p : (s → ℝ) × ℝ,
          {q : E × ((s → ℝ) × ℝ) |
            (∀ i : s, ENNReal.ofReal (q.2.1 i) ≤ f i q.1) ∧ ENNReal.ofReal q.2.2 < g q.1}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (x, p) ∂(π.prod posLeb) := by
      intro x
      rw [finset_prod_eq_lintegral_pi_indicator s (fun i ↦ f i x),
        ← lintegral_indicator_ofReal_lt (g x)]
      have hm1 : Measurable (fun t : s → ℝ ↦
          {u : s → ℝ | ∀ i : s, ENNReal.ofReal (u i) ≤ f i x}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) t) :=
        measurable_const.indicator (by
          have heq : {u : s → ℝ | ∀ i : s, ENNReal.ofReal (u i) ≤ f i x} =
              ⋂ i : s, {u : s → ℝ | ENNReal.ofReal (u i) ≤ f i x} := by ext u; simp
          rw [heq]
          exact MeasurableSet.iInter fun i : s ↦
            measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_pi_apply i))
              measurable_const)
      have hm2 : Measurable (fun r : ℝ ↦
          {v : ℝ | ENNReal.ofReal v < g x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) r) :=
        measurable_const.indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)
      rw [← lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable]
      refine lintegral_congr fun ⟨t, r⟩ ↦ ?_
      simp only [Set.indicator_apply, mem_ofPred_eq]
      by_cases h1 : ∀ i : s, ENNReal.ofReal (t i) ≤ f i x <;>
        by_cases h2 : ENNReal.ofReal r < g x <;> simp [h1, h2]
    simp_rw [hpt]
    rw [lintegral_lintegral_swap hjoint_meas.aemeasurable]
    refine lintegral_congr fun ⟨t, r⟩ ↦ ?_
    have hslice : (fun x : E ↦
        {q : E × ((s → ℝ) × ℝ) |
          (∀ i : s, ENNReal.ofReal (q.2.1 i) ≤ f i q.1) ∧ ENNReal.ofReal q.2.2 < g q.1}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (x, (t, r))) =
        ((⋂ i : s, {x : E | ENNReal.ofReal (t i) ≤ f i x}) ∩
          {x : E | ENNReal.ofReal r < g x}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext x
      classical
      simp only [Set.indicator_apply, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [hslice, lintegral_indicator ((MeasurableSet.iInter fun i : s ↦
      measurableSet_le measurable_const (hf_meas i i.2)).inter
      (measurableSet_lt measurable_const hg_meas)), setLIntegral_const, one_mul]
  have hrhs : (∫⁻ x, ∏ i ∈ s, f i x ∂μ) * (∫⁻ x, g x ∂μ) =
      ∫⁻ p : (s → ℝ) × ℝ,
        μ (⋂ i : s, {x | ENNReal.ofReal (p.1 i) ≤ f i x}) *
          μ {x | ENNReal.ofReal p.2 < g x} ∂(π.prod posLeb) := by
    rw [lintegral_finset_prod_eq_pi μ s hf_meas, lintegral_eq_posLeb_meas_ofReal_lt μ hg_meas]
    exact (lintegral_prod_mul (measurable_measure_superlevel_pi μ s hf_meas).aemeasurable
      (measurable_measure_ofReal_lt μ hg_meas).aemeasurable).symm
  rw [hlhs, hrhs]
  refine lintegral_mono fun ⟨t, r⟩ ↦ ?_
  set A : Set E := ⋂ i : s, {x | ENNReal.ofReal (t i) ≤ f i x}
  set B : Set E := {x | g x ≤ ENNReal.ofReal r}
  have hA_meas : MeasurableSet A :=
    MeasurableSet.iInter fun i : s ↦ measurableSet_le measurable_const (hf_meas i i.2)
  have hA_conv : Convex ℝ A :=
    convex_iInter fun i ↦ by simpa using hf_qc i i.2 (ENNReal.ofReal (t i))
  have hA_sym : ∀ x ∈ A, -x ∈ A := fun x hx ↦ by
    simp only [A, mem_iInter, mem_ofPred_eq] at hx ⊢
    intro i
    rw [hf_even i i.2 x]
    exact hx i
  have hB_meas : MeasurableSet B := measurableSet_le hg_meas measurable_const
  have hB_conv : Convex ℝ B := by simpa [B] using hg_qx (ENNReal.ofReal r)
  have hB_sym : ∀ x ∈ B, -x ∈ B := fun x hx ↦ by
    simpa [B, hg_even x] using hx
  have hBc : {x | ENNReal.ofReal r < g x} = Bᶜ := by
    ext x
    simp [B, not_le]
  rw [hBc]
  exact IsGaussian.measure_inter_compl_le_mul_of_convex_symmetric μ hμ
    hA_meas hA_conv hA_sym hB_meas hB_conv hB_sym

/-- Binary special case of
`ProbabilityTheory.IsGaussian.lintegral_prod_mul_le_of_quasiconcave_quasiconvex`:
`∫⁻ x, f x * g x ∂μ ≤ (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ)`. -/
theorem IsGaussian.lintegral_mul_le_of_quasiconcave_quasiconvex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {f g : E → ℝ≥0∞} (hf_meas : Measurable f) (hf_even : ∀ x, f (-x) = f x)
    (hf_qc : QuasiconcaveOn ℝ Set.univ f) (hg_meas : Measurable g) (hg_even : ∀ x, g (-x) = g x)
    (hg_qx : QuasiconvexOn ℝ Set.univ g) :
    ∫⁻ x, f x * g x ∂μ ≤ (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ) := by
  simpa using IsGaussian.lintegral_prod_mul_le_of_quasiconcave_quasiconvex μ hμ
    ({()} : Finset Unit) (f := fun _ ↦ f) (fun _ _ ↦ hf_meas) (fun _ _ ↦ hf_even)
    (fun _ _ ↦ hf_qc) hg_meas hg_even hg_qx

/-- Random-vector form of the mixed quasiconcave--quasiconvex functional Gaussian correlation
inequality. -/
theorem HasGaussianLaw.lintegral_prod_mul_le_of_quasiconcave_quasiconvex {Ω E ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {X : Ω → E}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0) (s : Finset ι) {f : ι → E → ℝ≥0∞}
    (hf_meas : ∀ i ∈ s, Measurable (f i)) (hf_even : ∀ i ∈ s, ∀ x, f i (-x) = f i x)
    (hf_qc : ∀ i ∈ s, QuasiconcaveOn ℝ Set.univ (f i))
    {g : E → ℝ≥0∞} (hg_meas : Measurable g) (hg_even : ∀ x, g (-x) = g x)
    (hg_qx : QuasiconvexOn ℝ Set.univ g) :
    ∫⁻ ω, (∏ i ∈ s, f i (X ω)) * g (X ω) ∂P ≤
      (∫⁻ ω, ∏ i ∈ s, f i (X ω) ∂P) * (∫⁻ ω, g (X ω) ∂P) := by
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hmap_mean : ∫ x, x ∂(P.map X) = 0 := by
    rw [integral_map hX.aemeasurable (by fun_prop)]
    simpa using hmean
  have hprod_meas : Measurable (fun x : E ↦ ∏ i ∈ s, f i x) :=
    Finset.measurable_prod s hf_meas
  have hmul_meas : Measurable (fun x : E ↦ (∏ i ∈ s, f i x) * g x) :=
    hprod_meas.mul hg_meas
  calc
    ∫⁻ ω, (∏ i ∈ s, f i (X ω)) * g (X ω) ∂P
        = ∫⁻ x, (∏ i ∈ s, f i x) * g x ∂(P.map X) :=
          (lintegral_map' hmul_meas.aemeasurable hX.aemeasurable).symm
    _ ≤ (∫⁻ x, ∏ i ∈ s, f i x ∂(P.map X)) * (∫⁻ x, g x ∂(P.map X)) :=
          IsGaussian.lintegral_prod_mul_le_of_quasiconcave_quasiconvex (P.map X) hmap_mean s
            hf_meas hf_even hf_qc hg_meas hg_even hg_qx
    _ = (∫⁻ ω, ∏ i ∈ s, f i (X ω) ∂P) * (∫⁻ ω, g (X ω) ∂P) := by
          rw [lintegral_map' hprod_meas.aemeasurable hX.aemeasurable,
            lintegral_map' hg_meas.aemeasurable hX.aemeasurable]

/-- **Quasiconcave partition functional Gaussian correlation inequality**: for a centered
`IsGaussian` measure `μ` on a finite-dimensional real inner product space `E`, any finite index
set `t : Finset κ`, any family of finite sets `J : κ → Finset ι`, and measurable, even,
quasiconcave functions `f i : E → ℝ≥0∞`,
`∏ j ∈ t, (∫⁻ x, ∏ i ∈ J j, f i x ∂μ) ≤ ∫⁻ x, ∏ j ∈ t, ∏ i ∈ J j, f i x ∂μ`. -/
theorem IsGaussian.prod_lintegral_prod_le_of_quasiconcave {E ι κ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    (t : Finset κ) (J : κ → Finset ι) {f : ι → E → ℝ≥0∞}
    (hf_meas : ∀ j ∈ t, ∀ i ∈ J j, Measurable (f i))
    (hf_even : ∀ j ∈ t, ∀ i ∈ J j, ∀ x, f i (-x) = f i x)
    (hf_qc : ∀ j ∈ t, ∀ i ∈ J j, QuasiconcaveOn ℝ Set.univ (f i)) :
    ∏ j ∈ t, (∫⁻ x, ∏ i ∈ J j, f i x ∂μ) ≤
      ∫⁻ x, ∏ j ∈ t, ∏ i ∈ J j, f i x ∂μ := by
  let πJ : (j : t) → Measure (J j → ℝ) := fun j ↦ Measure.pi fun _ : J j ↦ posLeb
  let πProd : Measure ((j : t) → J j → ℝ) := Measure.pi πJ
  have hlhs : ∏ j ∈ t, (∫⁻ x, ∏ i ∈ J j, f i x ∂μ) =
      ∫⁻ u : (j : t) → J j → ℝ,
        ∏ j : t, μ (⋂ i : J j, {x | ENNReal.ofReal (u j i) ≤ f i x}) ∂πProd := by
    rw [lintegral_fintype_prod_eq_prod (fun j : t ↦
      measurable_measure_superlevel_pi μ (J j) (hf_meas j j.2)), ← Finset.prod_coe_sort t]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact lintegral_finset_prod_eq_pi μ (J j) (hf_meas j j.2)
  have hjoint_set : MeasurableSet
      {p : E × ((j : t) → J j → ℝ) | ∀ (j : t) (i : J j), ENNReal.ofReal (p.2 j i) ≤ f i p.1} := by
    have heq : {p : E × ((j : t) → J j → ℝ) |
        ∀ (j : t) (i : J j), ENNReal.ofReal (p.2 j i) ≤ f i p.1} =
        ⋂ j : t, ⋂ i : J j,
          {p : E × ((j : t) → J j → ℝ) | ENNReal.ofReal (p.2 j i) ≤ f i p.1} := by
      ext p; simp
    rw [heq]
    exact MeasurableSet.iInter fun j : t ↦ MeasurableSet.iInter fun i : J j ↦
      measurableSet_le
        (ENNReal.measurable_ofReal.comp
          ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)))
        ((hf_meas j j.2 i i.2).comp measurable_fst)
  have hjoint_meas : Measurable (fun p : E × ((j : t) → J j → ℝ) ↦
      {q : E × ((j : t) → J j → ℝ) |
        ∀ (j : t) (i : J j), ENNReal.ofReal (q.2 j i) ≤ f i q.1}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) p) :=
    measurable_const.indicator hjoint_set
  have hrhs : ∫⁻ x, ∏ j ∈ t, ∏ i ∈ J j, f i x ∂μ =
      ∫⁻ u : (j : t) → J j → ℝ,
        μ (⋂ j : t, ⋂ i : J j, {x | ENNReal.ofReal (u j i) ≤ f i x}) ∂πProd := by
    have hpt : ∀ x : E, (∏ j ∈ t, ∏ i ∈ J j, f i x) =
        ∫⁻ u : (j : t) → J j → ℝ,
          {q : E × ((j : t) → J j → ℝ) |
            ∀ (j : t) (i : J j), ENNReal.ofReal (q.2 j i) ≤ f i q.1}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (x, u) ∂πProd := by
      intro x
      have hprod : ∀ u : (j : t) → J j → ℝ,
          {q : E × ((j : t) → J j → ℝ) |
            ∀ (j : t) (i : J j), ENNReal.ofReal (q.2 j i) ≤ f i q.1}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (x, u) =
          ∏ j : t, {v : J j → ℝ | ∀ i : J j, ENNReal.ofReal (v i) ≤ f i x}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) (u j) := by
        intro u
        by_cases h : ∀ (j : t) (i : J j), ENNReal.ofReal (u j i) ≤ f i x
        · rw [Set.indicator_of_mem h]
          symm
          exact Finset.prod_eq_one fun j _ ↦ Set.indicator_of_mem (h j) _
        · rw [Set.indicator_of_notMem h]
          push Not at h
          obtain ⟨j₀, i₀, hlt⟩ := h
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ j₀)
            (Set.indicator_of_notMem (by
              simp only [mem_ofPred_eq]
              exact fun hj ↦ not_lt_of_ge (hj i₀) hlt) _)
      simp_rw [hprod]
      rw [lintegral_fintype_prod_eq_prod fun j : t ↦ measurable_const.indicator (by
        have heq : {v : J j → ℝ | ∀ i : J j, ENNReal.ofReal (v i) ≤ f i x} =
            ⋂ i : J j, {v : J j → ℝ | ENNReal.ofReal (v i) ≤ f i x} := by ext v; simp
        rw [heq]
        exact MeasurableSet.iInter fun i : J j ↦
          measurableSet_le (ENNReal.measurable_ofReal.comp (measurable_pi_apply i))
            measurable_const)]
      rw [← Finset.prod_coe_sort t]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact finset_prod_eq_lintegral_pi_indicator (J j) (fun i ↦ f i x)
    simp_rw [hpt]
    rw [lintegral_lintegral_swap hjoint_meas.aemeasurable]
    refine lintegral_congr fun u ↦ ?_
    have hslice : (fun x : E ↦
        {q : E × ((j : t) → J j → ℝ) |
          ∀ (j : t) (i : J j), ENNReal.ofReal (q.2 j i) ≤ f i q.1}.indicator
          (fun _ ↦ (1 : ℝ≥0∞)) (x, u)) =
        (⋂ j : t, ⋂ i : J j, {x : E | ENNReal.ofReal (u j i) ≤ f i x}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext x
      classical
      simp only [Set.indicator_apply, mem_ofPred_eq, mem_iInter]
    rw [hslice, lintegral_indicator (MeasurableSet.iInter fun j : t ↦
      MeasurableSet.iInter fun i : J j ↦ measurableSet_le measurable_const (hf_meas j j.2 i i.2)),
      setLIntegral_const, one_mul]
  rw [hlhs, hrhs]
  refine lintegral_mono fun u ↦ ?_
  let K : t → Set E := fun j ↦ ⋂ i : J j, {x | ENNReal.ofReal (u j i) ≤ f i x}
  have hK_meas : ∀ j ∈ (Finset.univ : Finset t), MeasurableSet (K j) := fun j _ ↦
    MeasurableSet.iInter fun i : J j ↦ measurableSet_le measurable_const (hf_meas j j.2 i i.2)
  have hK_conv : ∀ j ∈ (Finset.univ : Finset t), Convex ℝ (K j) := fun j _ ↦
    convex_iInter fun i ↦ by simpa using hf_qc j j.2 i i.2 (ENNReal.ofReal (u j i))
  have hK_sym : ∀ j ∈ (Finset.univ : Finset t), ∀ x ∈ K j, -x ∈ K j := fun j _ x hx ↦ by
    simp only [K, mem_iInter, mem_ofPred_eq] at hx ⊢
    intro i
    rw [hf_even j j.2 i i.2 x]
    exact hx i
  have hroyen := IsGaussian.measure_finset_prod_le_iInter_of_convex_symmetric μ hμ
    (Finset.univ : Finset t) hK_meas hK_conv hK_sym
  simpa [K] using hroyen

/-- **Finite-product quasiconcave functional Gaussian correlation inequality**:
`∏ i ∈ s, (∫⁻ x, f i x ∂μ) ≤ ∫⁻ x, ∏ i ∈ s, f i x ∂μ` for measurable, even, quasiconcave
`f i : E → ℝ≥0∞`. -/
theorem IsGaussian.prod_lintegral_le_lintegral_prod_of_quasiconcave {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    (s : Finset ι) {f : ι → E → ℝ≥0∞}
    (hf_meas : ∀ i ∈ s, Measurable (f i)) (hf_even : ∀ i ∈ s, ∀ x, f i (-x) = f i x)
    (hf_qc : ∀ i ∈ s, QuasiconcaveOn ℝ Set.univ (f i)) :
    ∏ i ∈ s, (∫⁻ x, f i x ∂μ) ≤ ∫⁻ x, ∏ i ∈ s, f i x ∂μ := by
  simpa using IsGaussian.prod_lintegral_prod_le_of_quasiconcave μ hμ s (fun i ↦ ({i} : Finset ι))
    (fun j hj i hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hf_meas j hj)
    (fun j hj i hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hf_even j hj)
    (fun j hj i hi ↦ by rw [Finset.mem_singleton.mp hi]; exact hf_qc j hj)

/-- **Binary quasiconcave functional Gaussian correlation inequality**:
`(∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, f x * g x ∂μ` for measurable, even, quasiconcave
`f, g : E → ℝ≥0∞`. -/
theorem IsGaussian.mul_lintegral_le_lintegral_mul_of_quasiconcave {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] (hμ : ∫ x, x ∂μ = 0)
    {f g : E → ℝ≥0∞} (hf_meas : Measurable f) (hf_even : ∀ x, f (-x) = f x)
    (hf_qc : QuasiconcaveOn ℝ Set.univ f) (hg_meas : Measurable g) (hg_even : ∀ x, g (-x) = g x)
    (hg_qc : QuasiconcaveOn ℝ Set.univ g) :
    (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, f x * g x ∂μ := by
  have h := IsGaussian.prod_lintegral_le_lintegral_prod_of_quasiconcave μ hμ
    (Finset.univ : Finset (Fin 2)) (f := fun i ↦ if i = 0 then f else g)
    (fun i _ ↦ by split_ifs <;> assumption)
    (fun i _ ↦ by split_ifs <;> assumption)
    (fun i _ ↦ by split_ifs <;> assumption)
  simpa [Fin.prod_univ_two] using h

/-- Random-vector form of the quasiconcave partition functional Gaussian correlation inequality. -/
theorem HasGaussianLaw.prod_lintegral_prod_le_of_quasiconcave {Ω E ι κ : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {X : Ω → E}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0) (t : Finset κ) (J : κ → Finset ι)
    {f : ι → E → ℝ≥0∞}
    (hf_meas : ∀ j ∈ t, ∀ i ∈ J j, Measurable (f i))
    (hf_even : ∀ j ∈ t, ∀ i ∈ J j, ∀ x, f i (-x) = f i x)
    (hf_qc : ∀ j ∈ t, ∀ i ∈ J j, QuasiconcaveOn ℝ Set.univ (f i)) :
    ∏ j ∈ t, (∫⁻ ω, ∏ i ∈ J j, f i (X ω) ∂P) ≤
      ∫⁻ ω, ∏ j ∈ t, ∏ i ∈ J j, f i (X ω) ∂P := by
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hmap_mean : ∫ x, x ∂(P.map X) = 0 := by
    rw [integral_map hX.aemeasurable (by fun_prop)]
    simpa using hmean
  have hprod_meas : ∀ j ∈ t, Measurable (fun x : E ↦ ∏ i ∈ J j, f i x) := fun j hj ↦
    Finset.measurable_prod (J j) (hf_meas j hj)
  have htot_meas : Measurable (fun x : E ↦ ∏ j ∈ t, ∏ i ∈ J j, f i x) :=
    Finset.measurable_prod t hprod_meas
  calc
    ∏ j ∈ t, (∫⁻ ω, ∏ i ∈ J j, f i (X ω) ∂P)
        = ∏ j ∈ t, (∫⁻ x, ∏ i ∈ J j, f i x ∂(P.map X)) :=
          Finset.prod_congr rfl fun j hj ↦
            (lintegral_map' (hprod_meas j hj).aemeasurable hX.aemeasurable).symm
    _ ≤ ∫⁻ x, ∏ j ∈ t, ∏ i ∈ J j, f i x ∂(P.map X) :=
          IsGaussian.prod_lintegral_prod_le_of_quasiconcave (P.map X) hmap_mean t J
            hf_meas hf_even hf_qc
    _ = ∫⁻ ω, ∏ j ∈ t, ∏ i ∈ J j, f i (X ω) ∂P :=
          lintegral_map' htot_meas.aemeasurable hX.aemeasurable

/-- Random-vector binary quasiconcave functional Gaussian correlation inequality. -/
theorem HasGaussianLaw.mul_lintegral_le_lintegral_mul_of_quasiconcave {Ω E : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {X : Ω → E}
    (hX : HasGaussianLaw X P) (hmean : ∫ ω, X ω ∂P = 0) {f g : E → ℝ≥0∞}
    (hf_meas : Measurable f) (hf_even : ∀ x, f (-x) = f x)
    (hf_qc : QuasiconcaveOn ℝ Set.univ f) (hg_meas : Measurable g) (hg_even : ∀ x, g (-x) = g x)
    (hg_qc : QuasiconcaveOn ℝ Set.univ g) :
    (∫⁻ ω, f (X ω) ∂P) * (∫⁻ ω, g (X ω) ∂P) ≤ ∫⁻ ω, f (X ω) * g (X ω) ∂P := by
  have : IsGaussian (P.map X) := hX.isGaussian_map
  have hmap_mean : ∫ x, x ∂(P.map X) = 0 := by
    rw [integral_map hX.aemeasurable (by fun_prop)]
    simpa using hmean
  have hmul_meas : Measurable (fun x : E ↦ f x * g x) := hf_meas.mul hg_meas
  calc
    (∫⁻ ω, f (X ω) ∂P) * (∫⁻ ω, g (X ω) ∂P)
        = (∫⁻ x, f x ∂(P.map X)) * (∫⁻ x, g x ∂(P.map X)) := by
          rw [lintegral_map' hf_meas.aemeasurable hX.aemeasurable,
            lintegral_map' hg_meas.aemeasurable hX.aemeasurable]
    _ ≤ ∫⁻ x, f x * g x ∂(P.map X) :=
          IsGaussian.mul_lintegral_le_lintegral_mul_of_quasiconcave (P.map X) hmap_mean
            hf_meas hf_even hf_qc hg_meas hg_even hg_qc
    _ = ∫⁻ ω, f (X ω) * g (X ω) ∂P :=
          lintegral_map' hmul_meas.aemeasurable hX.aemeasurable

end FunctionalGCI

/-! ### Positive and Sharpness Witnesses -/

section Witnesses

/-- `[Nontrivial]` positive witness for the functional Gaussian correlation inequalities on `ℝ`
with `gaussianReal 0 1`, `f x = ENNReal.ofReal (Real.exp (-x ^ 2))` (even quasiconcave), and
`g x = ENNReal.ofReal (x ^ 2)` (even quasiconvex). -/
theorem quasiconcave_gci_witness :
    let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-(x ^ 2)))
    let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (x ^ 2)
    (∫⁻ x, f x * g x ∂gaussianReal 0 1) ≤
        (∫⁻ x, f x ∂gaussianReal 0 1) * (∫⁻ x, g x ∂gaussianReal 0 1) ∧
      (∫⁻ x, f x ∂gaussianReal 0 1) * (∫⁻ x, f x ∂gaussianReal 0 1) ≤
        ∫⁻ x, f x * f x ∂gaussianReal 0 1 := by
  intro f g
  have hf_meas : Measurable f := by fun_prop
  have hf_even : ∀ x : ℝ, f (-x) = f x := fun x ↦ by simp [f]
  have hf_qc : QuasiconcaveOn ℝ Set.univ f := by
    intro a x hx y hy c d hc hd hcd
    simp only [mem_ofPred_eq, mem_univ, true_and, smul_eq_mul, f] at hx hy ⊢
    have hsq : (c * x + d * y) ^ 2 ≤ max (x ^ 2) (y ^ 2) := by
      have hconv : (c * x + d * y) ^ 2 ≤ c * x ^ 2 + d * y ^ 2 := by
        nlinarith [sq_nonneg (x - y), mul_nonneg hc hd]
      calc
        (c * x + d * y) ^ 2 ≤ c * x ^ 2 + d * y ^ 2 := hconv
        _ ≤ c * max (x ^ 2) (y ^ 2) + d * max (x ^ 2) (y ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hc)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hd)
        _ = max (x ^ 2) (y ^ 2) := by rw [← add_mul, hcd, one_mul]
    rcases le_total (x ^ 2) (y ^ 2) with hxy | hyx
    · rw [max_eq_right hxy] at hsq
      exact hy.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))
    · rw [max_eq_left hyx] at hsq
      exact hx.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith)))
  have hg_meas : Measurable g := by fun_prop
  have hg_even : ∀ x : ℝ, g (-x) = g x := fun x ↦ by simp [g]
  have hg_qx : QuasiconvexOn ℝ Set.univ g := by
    intro a x hx y hy c d hc hd hcd
    simp only [mem_ofPred_eq, mem_univ, true_and, smul_eq_mul, g] at hx hy ⊢
    have hsq : (c * x + d * y) ^ 2 ≤ max (x ^ 2) (y ^ 2) := by
      have hconv : (c * x + d * y) ^ 2 ≤ c * x ^ 2 + d * y ^ 2 := by
        nlinarith [sq_nonneg (x - y), mul_nonneg hc hd]
      calc
        (c * x + d * y) ^ 2 ≤ c * x ^ 2 + d * y ^ 2 := hconv
        _ ≤ c * max (x ^ 2) (y ^ 2) + d * max (x ^ 2) (y ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hc)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hd)
        _ = max (x ^ 2) (y ^ 2) := by rw [← add_mul, hcd, one_mul]
    rcases le_total (x ^ 2) (y ^ 2) with hxy | hyx
    · rw [max_eq_right hxy] at hsq
      exact (ENNReal.ofReal_le_ofReal hsq).trans hy
    · rw [max_eq_left hyx] at hsq
      exact (ENNReal.ofReal_le_ofReal hsq).trans hx
  have hmean : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := by simp [integral_id_gaussianReal]
  exact ⟨IsGaussian.lintegral_mul_le_of_quasiconcave_quasiconvex (gaussianReal 0 1) hmean
      hf_meas hf_even hf_qc hg_meas hg_even hg_qx,
    IsGaussian.mul_lintegral_le_lintegral_mul_of_quasiconcave (gaussianReal 0 1) hmean
      hf_meas hf_even hf_qc hf_meas hf_even hf_qc⟩

/-- Sharpness witness for the functional Gaussian correlation inequality: evenness (`f (-x) = f x`)
is essential. On `ℝ` with `gaussianReal 0 1`, the half-line indicators `1_{[0, ∞)}` and
`1_{(-∞, 0]}` are measurable and quasiconcave, yet
`∫⁻ x, f x * g x ∂gaussianReal 0 1 = 0 < (∫⁻ x, f x ∂gaussianReal 0 1) *`
`(∫⁻ x, g x ∂gaussianReal 0 1)`. -/
theorem quasiconcave_gci_not_even_witness :
    ∃ (f g : ℝ → ℝ≥0∞),
      Measurable f ∧ QuasiconcaveOn ℝ Set.univ f ∧
      Measurable g ∧ QuasiconcaveOn ℝ Set.univ g ∧
      ∫⁻ x, f x * g x ∂gaussianReal 0 1 <
        (∫⁻ x, f x ∂gaussianReal 0 1) * (∫⁻ x, g x ∂gaussianReal 0 1) := by
  let f : ℝ → ℝ≥0∞ := (Ici (0 : ℝ)).indicator (fun _ ↦ 1)
  let g : ℝ → ℝ≥0∞ := (Iic (0 : ℝ)).indicator (fun _ ↦ 1)
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Ici
  have hg_meas : Measurable g := measurable_const.indicator measurableSet_Iic
  have hf_qc : QuasiconcaveOn ℝ Set.univ f := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0; simpa using convex_univ
    · by_cases ha1 : a ≤ 1
      · have hset : {x : ℝ | x ∈ Set.univ ∧ a ≤ f x} = Ici 0 := by
          ext x
          simp only [mem_ofPred_eq, mem_univ, true_and, mem_Ici, f, Set.indicator_apply]
          by_cases hx : (0 : ℝ) ≤ x <;> simp [hx, ha0, ha1]
        rw [hset]
        exact convex_Ici 0
      · have hset : {x : ℝ | x ∈ Set.univ ∧ a ≤ f x} = ∅ := by
          ext x
          simp only [mem_ofPred_eq, mem_univ, true_and, mem_empty_iff_false, iff_false, f,
            Set.indicator_apply]
          by_cases hx : (0 : ℝ) ≤ x <;> simp [hx, ha0, ha1]
        rw [hset]
        exact convex_empty
  have hg_qc : QuasiconcaveOn ℝ Set.univ g := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0; simpa using convex_univ
    · by_cases ha1 : a ≤ 1
      · have hset : {x : ℝ | x ∈ Set.univ ∧ a ≤ g x} = Iic 0 := by
          ext x
          simp only [mem_ofPred_eq, mem_univ, true_and, mem_Iic, g, Set.indicator_apply]
          by_cases hx : x ≤ (0 : ℝ) <;> simp [hx, ha0, ha1]
        rw [hset]
        exact convex_Iic 0
      · have hset : {x : ℝ | x ∈ Set.univ ∧ a ≤ g x} = ∅ := by
          ext x
          simp only [mem_ofPred_eq, mem_univ, true_and, mem_empty_iff_false, iff_false, g,
            Set.indicator_apply]
          by_cases hx : x ≤ (0 : ℝ) <;> simp [hx, ha0, ha1]
        rw [hset]
        exact convex_empty
  have hprod : (fun x : ℝ ↦ f x * g x) = ({0} : Set ℝ).indicator (fun _ ↦ 1) := by
    funext x
    simp only [f, g, Set.indicator_apply, mem_Ici, mem_Iic, mem_singleton_iff]
    by_cases hx : x = 0
    · subst hx; simp
    · rcases lt_or_gt_of_ne hx with hlt | hgt
      · simp [hx, not_le.mpr hlt]
      · simp [hx, not_le.mpr hgt]
  have hzero : ∫⁻ x, f x * g x ∂gaussianReal 0 1 = 0 := by
    rw [hprod, lintegral_indicator (measurableSet_singleton 0), setLIntegral_const, one_mul,
      gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (measurableSet_singleton 0)]
    exact setLIntegral_measure_zero _ _ (by simp)
  have hpos_Icc : ∀ (a b : ℝ), a < b → 0 < gaussianReal 0 1 (Icc a b) := by
    intro a b hab
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Icc]
    set M : ℝ := max |a| |b|
    have hmin : gaussianPDF 0 1 M * volume (Icc a b) ≤ ∫⁻ x in Icc a b, gaussianPDF 0 1 x := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
      simp only [gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (by positivity))
      have hax : |x| ≤ M := by
        rw [abs_le]
        exact ⟨by linarith [neg_le_abs a, le_max_left |a| |b|, hx.1],
          by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
      have hsq : x ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs x, abs_nonneg x, hax]
      linarith
    exact lt_of_lt_of_le (ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 1 M one_ne_zero)).ne'
      (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')) hmin
  have hf_pos : 0 < ∫⁻ x, f x ∂gaussianReal 0 1 := by
    rw [lintegral_indicator measurableSet_Ici, setLIntegral_const, one_mul]
    exact lt_of_lt_of_le (hpos_Icc 0 1 (by norm_num)) (measure_mono fun x hx ↦ hx.1)
  have hg_pos : 0 < ∫⁻ x, g x ∂gaussianReal 0 1 := by
    rw [lintegral_indicator measurableSet_Iic, setLIntegral_const, one_mul]
    exact lt_of_lt_of_le (hpos_Icc (-1) 0 (by norm_num)) (measure_mono fun x hx ↦ hx.2)
  refine ⟨f, g, hf_meas, hf_qc, hg_meas, hg_qc, ?_⟩
  rw [hzero]
  exact ENNReal.mul_pos hf_pos.ne' hg_pos.ne'

end Witnesses

end ProbabilityTheory
