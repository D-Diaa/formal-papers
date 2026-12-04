module

public import PaperLib.Probability.StochasticControl.LinearSDE

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Deterministic-Kernel Multidimensional Wiener–Itô Integrals on `(a, b]`

This module develops deterministic-kernel multidimensional Wiener–Itô stochastic integrals on
half-open intervals `(a, b]` over raw filtrations under standard Lean axioms, together with
Carathéodory `BrownianIntegrable` constructors and deterministic $L^2$ predictability criteria:

1. **Deterministic-kernel multidimensional Wiener–Itô integrals (`detWienerIntegralIoc`)**:
   `ProbabilityTheory.detWienerIntegralIoc`, `detWienerIntegralIoc_def`,
   `detWienerIntegralIoc_apply`, `detWienerIntegralIoc_of_le`, `detWienerIntegralIoc_self`,
   `detWienerIntegralIoc_zero`.
2. **Measurability, `L²(P)` integrability, zero mean, and algebraic calculus**:
   `ProbabilityTheory.brownianIntegrable_Ioc_of_le`,
   `ProbabilityTheory.brownianIntegrable_Ioc_of_bounded`,
   `ProbabilityTheory.isPredictableL2ProcessOn_of_memLp_Icc`,
   `ProbabilityTheory.stronglyMeasurable_detWienerIntegralIoc_coord`,
   `ProbabilityTheory.stronglyMeasurable_detWienerIntegralIoc`,
   `ProbabilityTheory.memLp_detWienerIntegralIoc_coord`,
   `ProbabilityTheory.memLp_detWienerIntegralIoc`,
   `ProbabilityTheory.integral_detWienerIntegralIoc_eq_zero`,
   `ProbabilityTheory.detWienerIntegralIoc_congr_ae`,
   `ProbabilityTheory.detWienerIntegralIoc_add_ae_eq`,
   `ProbabilityTheory.detWienerIntegralIoc_sub_ae_eq`,
   `ProbabilityTheory.mulVec_detWienerIntegralIoc_ae_eq`,
   `ProbabilityTheory.detWienerIntegralIoc_split_ae_eq`, and
   `ProbabilityTheory.detWienerIntegralIoc_zero_left_ae_eq`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix Matrix.Norms.L2Operator

namespace ProbabilityTheory

section PrivateHelpers

private lemma ite_left {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun h ↦ absurd hp h

private lemma ite_right {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

private lemma comap_Ioc_eq_timeMeasure (S : ℝ≥0) :
    Measure.comap ((↑) : ℝ≥0 → ℝ) (volume.restrict (Set.Ioc 0 (S : ℝ))) = timeMeasure S := by
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]

private lemma timeMeasure_eq_nnvolume_restrict_local (T : ℝ≥0) :
    timeMeasure T = nnvolume.restrict (Set.Ioc 0 T) := by
  rw [timeMeasure_def]
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    (NNReal.isClosedEmbedding_coe.measurableEmbedding).comap_apply, TauCeti.nnvolume_apply]

private lemma brownianIntegrable_of_timeMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ H)
    (hmem : ∀ S : ℝ≥0, MemLp (Function.uncurry H) 2 ((timeMeasure S).prod P)) :
    BrownianIntegrable ℱ P H :=
  ⟨hpred, fun S ↦ by simpa only [comap_Ioc_eq_timeMeasure] using hmem S⟩

private lemma isStronglyPredictable_ite_le_of_indicator {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace E] [Zero E] (ℱ : Filtration ℝ≥0 mΩ) {T : ℝ≥0} {g : ℝ → E}
    (hg : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator g)) :
    IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ if s ≤ T then g (s : ℝ) else 0) := by
  have hm : @Measurable (ℝ≥0 × Ω) ℝ ℱ.predictable _ (fun p ↦ (p.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (Filtration.measurable_fst_predictable ℱ)
  have heq : (fun p : ℝ≥0 × Ω ↦ if p.1 ≤ T then g (p.1 : ℝ) else 0) =
      fun p ↦ (Set.Icc (0 : ℝ) (T : ℝ)).indicator g (p.1 : ℝ) := by
    ext ⟨s, _⟩
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
    by_cases hsT : s ≤ T
    · have hmem : (s : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨hs0, NNReal.coe_le_coe.mpr hsT⟩
      rw [ite_left hsT, Set.indicator_of_mem hmem]
    · have hnmem : (s : ℝ) ∉ Set.Icc (0 : ℝ) (T : ℝ) := fun h ↦ hsT (NNReal.coe_le_coe.mp h.2)
      rw [ite_right hsT, Set.indicator_of_notMem hnmem]
  change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ if p.1 ≤ T then g (p.1 : ℝ) else 0)
  rw [heq]; exact hg.comp_measurable hm

private lemma ae_timeMeasure_of_ae_Icc {a b : ℝ≥0} (S : ℝ≥0) {p : ℝ → Prop}
    (hp : ∀ᵐ u ∂volume.restrict (Set.Icc (a : ℝ) (b : ℝ)), p u) :
    ∀ᵐ s ∂timeMeasure S, s ∈ Set.Ioc a b → p (s : ℝ) := by
  rw [ae_iff] at hp ⊢
  rw [Measure.restrict_apply' measurableSet_Icc] at hp
  have hsub : (((↑) : ℝ≥0 → ℝ) '' ({s : ℝ≥0 | ¬(s ∈ Set.Ioc a b → p (s : ℝ))} ∩ Set.Ioc 0 S)) ⊆
      {u : ℝ | ¬p u} ∩ Set.Icc (a : ℝ) (b : ℝ) := by
    rintro _ ⟨s, ⟨hs, _⟩, rfl⟩
    push Not at hs
    exact ⟨hs.2, NNReal.coe_le_coe.mpr hs.1.1.le, NNReal.coe_le_coe.mpr hs.1.2⟩
  rw [timeMeasure_eq_nnvolume_restrict_local,
    Measure.restrict_apply' (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := S)),
    TauCeti.nnvolume_apply]
  exact le_antisymm ((measure_mono hsub).trans (le_of_eq hp)) zero_le

private lemma ae_prod_of_ae_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (ν : Measure β) [SFinite ν] {p : α → Prop} (hp : ∀ᵐ a ∂μ, p a) :
    ∀ᵐ q : α × β ∂(μ.prod ν), p q.1 := by
  let N := toMeasurable μ {a | ¬p a}
  have hN0 : μ N = 0 := by rw [measure_toMeasurable, ← ae_iff]; exact hp
  rw [ae_iff]
  refine measure_mono_null (s := {q : α × β | ¬p q.1}) (t := N ×ˢ Set.univ)
    (fun q hq ↦ ⟨subset_toMeasurable μ _ hq, Set.mem_univ _⟩) ?_
  rw [Measure.prod_prod, hN0, zero_mul]

private lemma nnvolume_map_coe_Ioc (a b : ℝ≥0) :
    (nnvolume.restrict (Set.Ioc a b)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Ioc (a : ℝ) (b : ℝ)) := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, Measure.restrict_apply (hemb.measurable hs),
    Measure.restrict_apply hs]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' s ∩ Set.Ioc a b =
      ((↑) : ℝ≥0 → ℝ) ⁻¹' (s ∩ Set.Ioc (a : ℝ) (b : ℝ)) := by
    ext u; simp [NNReal.coe_lt_coe, NNReal.coe_le_coe]
  rw [hpre, ← Measure.map_apply hemb.measurable (hs.inter measurableSet_Ioc),
    TauCeti.map_coe_nnvolume, Measure.restrict_apply (hs.inter measurableSet_Ioc)]
  congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici]
  exact ⟨fun ⟨⟨h1, h2, h3⟩, _⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2, h3⟩, a.coe_nonneg.trans h2.le⟩⟩

private lemma itoIntegral_finsetSum_indist {Ω ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ k : ι, BrownianIntegrable ℱ P (H k)) :
    hW.itoIntegral (∑ k : ι, H k) ≡ᵐ[P] fun t ω ↦ ∑ k : ι, hW.itoIntegral (H k) t ω := by
  classical
  have hsum : ∀ s : Finset ι,
      (∀ k ∈ s, BrownianIntegrable ℱ P (H k)) →
      hW.itoIntegral (∑ k ∈ s, H k) ≡ᵐ[P] fun t ω ↦ ∑ k ∈ s, hW.itoIntegral (H k) t ω := by
    refine Finset.induction (fun _ ↦ ?_) (fun k s hks ih hsub ↦ ?_)
    · simp only [Finset.sum_empty]
      exact hW.itoIntegral_zero_indist hc
    · rw [Finset.sum_insert hks]
      have hk : BrownianIntegrable ℱ P (H k) := hsub k (Finset.mem_insert_self k s)
      have hs_aux : ∀ s' : Finset ι,
          (∀ m ∈ s', BrownianIntegrable ℱ P (H m)) →
          BrownianIntegrable ℱ P (∑ j ∈ s', H j) :=
        Finset.induction (fun _ ↦ ⟨stronglyMeasurable_const, fun _ ↦ MemLp.zero⟩)
          fun a s' ha ih' hsub' ↦ by
            rw [Finset.sum_insert ha]
            exact (hsub' a (Finset.mem_insert_self a s')).add
              (ih' fun m hm ↦ hsub' m (Finset.mem_insert_of_mem hm))
      have hs : BrownianIntegrable ℱ P (∑ j ∈ s, H j) :=
        hs_aux s fun m hm ↦ hsub m (Finset.mem_insert_of_mem hm)
      have hadd := hW.itoIntegral_add_indist hc hk hs
      have ih' := ih fun m hm ↦ hsub m (Finset.mem_insert_of_mem hm)
      filter_upwards [hadd, ih'] with ω h1 h2 t
      have h1t := h1 t
      have h2t := h2 t
      simp only [Finset.sum_insert hks, Pi.add_apply] at h1t h2t ⊢
      linarith
  exact hsum Finset.univ fun k _ ↦ hH k

end PrivateHelpers

/-! ### Deterministic-Kernel Multidimensional Wiener–Itô Integrals on `(a, b]` -/

section DetWienerIntegral

variable {Ω n m ι : Type*} {mΩ : MeasurableSpace Ω}

/-- **Deterministic-kernel multidimensional Brownian–Itô integral on `(a, b]`**:
$\bigl(\int_{(a, b]} K(s)\,dW_s\bigr)_i =
\sum_{j \in \iota} \bigl(I^{(j)}(\mathbf{1}_{(a, b]} K_{i j})_b -
I^{(j)}(\mathbf{1}_{(a, b]} K_{i j})_a\bigr)$ when $a < b$, and $0$ when $b \le a$. -/
noncomputable def detWienerIntegralIoc [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (a b : ℝ≥0) (K : ℝ → Matrix n ι ℝ) (ω : Ω) (i : n) : ℝ :=
  if a < b then
    ∑ j : ι,
      ((hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) b ω -
       (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) a ω)
  else 0

/-- Definitional unfolding of `ProbabilityTheory.detWienerIntegralIoc`. -/
theorem detWienerIntegralIoc_def [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (a b : ℝ≥0) (K : ℝ → Matrix n ι ℝ) :
    detWienerIntegralIoc hW a b K = fun ω i ↦ if a < b then
      ∑ j : ι,
        ((hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) b ω -
         (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) a ω)
    else 0 := by
  rfl

/-- Coordinatewise unfolding of `ProbabilityTheory.detWienerIntegralIoc`. -/
theorem detWienerIntegralIoc_apply [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (a b : ℝ≥0) (K : ℝ → Matrix n ι ℝ) (ω : Ω) (i : n) :
    detWienerIntegralIoc hW a b K ω i = if a < b then
      ∑ j : ι,
        ((hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) b ω -
         (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) a ω)
    else 0 := by
  rfl

/-- `detWienerIntegralIoc` vanishes whenever `b ≤ a`. -/
@[simp]
theorem detWienerIntegralIoc_of_le [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    {a b : ℝ≥0} (hba : b ≤ a) (K : ℝ → Matrix n ι ℝ) (ω : Ω) :
    detWienerIntegralIoc hW a b K ω = 0 := by
  ext i; simp [detWienerIntegralIoc_apply, not_lt_of_ge hba]

/-- `detWienerIntegralIoc` vanishes on degenerate intervals `(a, a]`. -/
theorem detWienerIntegralIoc_self [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (a : ℝ≥0) (K : ℝ → Matrix n ι ℝ) (ω : Ω) :
    detWienerIntegralIoc hW a a K ω = 0 :=
  detWienerIntegralIoc_of_le hW le_rfl K ω

/-- `detWienerIntegralIoc` of the zero matrix kernel vanishes almost everywhere. -/
@[simp]
theorem detWienerIntegralIoc_zero [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (a b : ℝ≥0) :
    detWienerIntegralIoc hW a b (0 : ℝ → Matrix n ι ℝ) =ᵐ[P] 0 := by
  by_cases hab : a < b
  · have hzero : ∀ j : ι, (hW j).itoIntegral 0 ≡ᵐ[P] 0 :=
      fun j ↦ (hW j).itoIntegral_zero_indist (hW_cont j)
    filter_upwards [ae_all_iff.mpr hzero] with ω hω
    ext i
    rw [detWienerIntegralIoc_apply, ite_left hab, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hz : (fun s (_ : Ω) ↦
        if s ∈ Set.Ioc a b then (0 : ℝ → Matrix n ι ℝ) (s : ℝ) i j else 0) = 0 := by
      ext s ω'; simp
    rw [hz]
    have hb : (hW j).itoIntegral 0 b ω = 0 := hω j b
    have ha : (hW j).itoIntegral 0 a ω = 0 := hω j a
    rw [hb, ha, sub_zero]
  · filter_upwards with ω
    exact detWienerIntegralIoc_of_le hW (not_lt.mp hab) _ ω

/-- Any deterministic Borel vector function in $L^2([0, T])$ defines a predictable $L^2$ process
on `[0, T]` when `P` is a finite measure. -/
theorem isPredictableL2ProcessOn_of_memLp_Icc [Fintype m] (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] (T : ℝ≥0) {g : ℝ → (m → ℝ)}
    (hg_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator g))
    (hg_lp : MemLp g 2 (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)))) :
    IsPredictableL2ProcessOn ℱ P T (fun t _ ↦ g (t : ℝ)) := by
  rw [isPredictableL2ProcessOn_iff]
  intro k
  have hk_ind : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun u ↦ g u k) := by
    have heq : ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun u ↦ g u k) =
        fun u ↦ (Set.Icc (0 : ℝ) (T : ℝ)).indicator g u k := by
      ext u; by_cases hu : u ∈ Set.Icc (0 : ℝ) (T : ℝ) <;> simp [hu]
    rw [heq]; exact (continuous_apply k).comp_stronglyMeasurable hg_meas
  have hpred := isStronglyPredictable_ite_le_of_indicator ℱ hk_ind
  refine brownianIntegrable_of_timeMeasure hpred fun S ↦ ?_
  have hm : AEStronglyMeasurable (Function.uncurry fun t (_ : Ω) ↦ if t ≤ T then g (t : ℝ) k else 0)
      ((timeMeasure S).prod P) :=
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hm).mpr ⟨hm.pow 2, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod (fun p ↦ ‖Function.uncurry
      (fun t (_ : Ω) ↦ if t ≤ T then g (t : ℝ) k else 0) p ^ 2‖ₑ) (hm.pow 2).eNorm]
  let φ : ℝ≥0 → ℝ := fun t ↦ if t ≤ T then g (t : ℝ) k else 0
  have hφ_eq : φ =
      fun t : ℝ≥0 ↦ ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun u ↦ g u k) (t : ℝ) := by
    ext t; dsimp only [φ]
    by_cases ht : t ≤ T
    · have ht_mem : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) := ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
      rw [ite_left ht, Set.indicator_of_mem ht_mem]
    · have ht_nmem : (t : ℝ) ∉ Set.Icc (0 : ℝ) (T : ℝ) := fun h ↦ ht (NNReal.coe_le_coe.mp h.2)
      rw [ite_right ht, Set.indicator_of_notMem ht_nmem]
  have hφ_meas : Measurable (fun t : ℝ≥0 ↦ ‖φ t ^ 2‖ₑ) := by
    have h1 : Measurable φ := by
      rw [hφ_eq]; exact hk_ind.measurable.comp NNReal.continuous_coe.measurable
    exact (h1.pow_const 2).eNorm
  have hinner : ∀ t : ℝ≥0, ∫⁻ (_ : Ω), ‖(if t ≤ T then g (t : ℝ) k else 0) ^ 2‖ₑ ∂P =
      ‖φ t ^ 2‖ₑ * P Set.univ := fun t ↦ lintegral_const _
  simp_rw [Function.uncurry_apply_pair, hinner]
  rw [lintegral_mul_const _ hφ_meas, timeMeasure_eq_nnvolume_restrict_local]
  have hbd_nn : ∫⁻ t in Set.Ioc 0 S, ‖φ t ^ 2‖ₑ ∂nnvolume ≤
      ∫⁻ u in Set.Icc (0 : ℝ) (T : ℝ), ‖g u‖ₑ ^ (2 : ℝ) ∂volume := by
    have heq_Ioc : ∫⁻ t in Set.Ioc 0 S, ‖φ t ^ 2‖ₑ ∂nnvolume ≤
        ∫⁻ t in Set.Ioc 0 (min S T), ‖g (t : ℝ)‖ₑ ^ (2 : ℝ) ∂nnvolume := by
      rw [← lintegral_indicator (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := S)),
        ← lintegral_indicator (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := min S T))]
      refine lintegral_mono fun t ↦ ?_
      by_cases ht1 : t ∈ Set.Ioc 0 S
      · by_cases htT : t ≤ T
        · have ht_min : t ∈ Set.Ioc 0 (min S T) := ⟨ht1.1, le_min ht1.2 htT⟩
          rw [Set.indicator_of_mem ht1, Set.indicator_of_mem ht_min]
          dsimp only [φ]
          rw [ite_left htT, eNorm_pow, ← ENNReal.rpow_natCast, Nat.cast_ofNat]
          have hle : ‖g (t : ℝ) k‖ₑ ≤ ‖g (t : ℝ)‖ₑ :=
            ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (norm_le_pi_norm (g (t : ℝ)) k))
          exact ENNReal.rpow_le_rpow hle zero_le_two
        · rw [Set.indicator_of_mem ht1]
          dsimp only [φ]; rw [ite_right htT]; simp
      · rw [Set.indicator_of_notMem ht1]; exact zero_le
    refine heq_Ioc.trans ?_
    have hm_g : Measurable (fun u : ℝ ↦ ‖((Set.Icc (0 : ℝ) (T : ℝ)).indicator g u)‖ₑ ^ (2 : ℝ)) :=
      (hg_meas.measurable.eNorm.pow_const 2)
    have hmap := lintegral_map (μ := nnvolume.restrict (Set.Ioc 0 (min S T))) hm_g
      NNReal.continuous_coe.measurable
    rw [nnvolume_map_coe_Ioc, NNReal.coe_zero] at hmap
    have h1 : ∫⁻ t in Set.Ioc 0 (min S T), ‖g (t : ℝ)‖ₑ ^ (2 : ℝ) ∂nnvolume =
        ∫⁻ u in Set.Ioc (0 : ℝ) ((min S T : ℝ≥0) : ℝ),
          ‖(Set.Icc (0 : ℝ) (T : ℝ)).indicator g u‖ₑ ^ (2 : ℝ) ∂volume := by
      rw [hmap]
      refine setLIntegral_congr_fun (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := min S T))
        fun t ht ↦ ?_
      have htT : (t : ℝ) ∈ Set.Icc (0 : ℝ) (T : ℝ) :=
        ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr (ht.2.trans (min_le_right S T))⟩
      rw [Set.indicator_of_mem htT]
    rw [h1]
    have h2 : ∫⁻ u in Set.Ioc (0 : ℝ) ((min S T : ℝ≥0) : ℝ),
          ‖(Set.Icc (0 : ℝ) (T : ℝ)).indicator g u‖ₑ ^ (2 : ℝ) ∂volume ≤
        ∫⁻ u in Set.Icc (0 : ℝ) (T : ℝ),
          ‖(Set.Icc (0 : ℝ) (T : ℝ)).indicator g u‖ₑ ^ (2 : ℝ) ∂volume :=
      lintegral_mono_set (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (min_le_right S T))))
    refine h2.trans_eq ?_
    exact setLIntegral_congr_fun measurableSet_Icc fun u hu ↦ by rw [Set.indicator_of_mem hu]
  have hfin_g : ∫⁻ u in Set.Icc (0 : ℝ) (T : ℝ), ‖g u‖ₑ ^ (2 : ℝ) ∂volume < ∞ := by
    have hlt := hg_lp.norm.integrable_sq.2
    rw [HasFiniteIntegral] at hlt
    simpa only [eNorm_pow, ENNReal.rpow_two, eNorm_norm] using hlt
  exact ENNReal.mul_lt_top (hbd_nn.trans_lt hfin_g) (measure_lt_top P Set.univ)

/-- Restricting a `BrownianIntegrable` horizon cutoff `[0, T]` to `(a, b]` with `b ≤ T` preserves
`BrownianIntegrable`. -/
theorem brownianIntegrable_Ioc_of_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {K : ℝ → Matrix n ι ℝ} {a b T : ℝ≥0} (hbT : b ≤ T)
    (hK : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then K (s : ℝ) i j else 0)) :
    ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) := by
  intro i j
  have hcut := (hK i j).isStronglyPredictable.measurable.isStronglyPredictable_ite_zero
    (P := fun s ↦ s ∈ Set.Ioc a b) (measurableSet_Ioc (a := a) (b := b))
  have heq : (fun s (_ : Ω) ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) =
      fun s (_ : Ω) ↦ if s ∈ Set.Ioc a b then (if s ≤ T then K (s : ℝ) i j else 0) else 0 := by
    ext s _
    by_cases hs : s ∈ Set.Ioc a b
    · rw [ite_left hs, ite_left hs, ite_left (hs.2.trans hbT)]
    · rw [ite_right hs, ite_right hs]
  have hpred : IsStronglyPredictable ℱ
      (fun s (_ : Ω) ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) := by
    rw [heq]; exact hcut
  refine ⟨hpred, fun S ↦ ((hK i j).memLp S).mono
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨s, _⟩ ↦ ?_)⟩
  dsimp only [Function.uncurry]
  by_cases hs : s ∈ Set.Ioc a b
  · rw [ite_left hs, ite_left (hs.2.trans hbT)]
  · rw [ite_right hs, norm_zero]; exact norm_nonneg _

/-- Any Borel matrix-valued function essentially bounded in operator norm on `[a, b]` has
`BrownianIntegrable` coordinates on `(a, b]` when `P` is a finite measure. -/
theorem brownianIntegrable_Ioc_of_bounded [Fintype n] [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {K : ℝ → Matrix n ι ℝ} {a b : ℝ≥0} {CK : ℝ}
    (hK_meas : StronglyMeasurable ((Set.Icc (a : ℝ) (b : ℝ)).indicator K))
    (hK_bdd : ∀ᵐ u ∂volume.restrict (Set.Icc (a : ℝ) (b : ℝ)), ‖K u‖ ≤ CK) :
    ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) := by
  intro i j
  have hproj : Continuous (fun M : Matrix n ι ℝ ↦ M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hsm_ind : StronglyMeasurable ((Set.Icc (a : ℝ) (b : ℝ)).indicator fun u ↦ K u i j) := by
    have heq : ((Set.Icc (a : ℝ) (b : ℝ)).indicator fun u ↦ K u i j) =
        fun u ↦ (Set.Icc (a : ℝ) (b : ℝ)).indicator K u i j := by
      ext u; by_cases hu : u ∈ Set.Icc (a : ℝ) (b : ℝ) <;> simp [hu]
    rw [heq]; exact hproj.comp_stronglyMeasurable hK_meas
  have hm_s : @Measurable (ℝ≥0 × Ω) ℝ≥0 ℱ.predictable _ Prod.fst :=
    Filtration.measurable_fst_predictable ℱ
  have hm_r : @Measurable (ℝ≥0 × Ω) ℝ ℱ.predictable _ (fun p ↦ (p.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp hm_s
  have heq : Function.uncurry (fun s (_ : Ω) ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) =
      fun p : ℝ≥0 × Ω ↦ if p.1 ∈ Set.Ioc a b then
        (Set.Icc (a : ℝ) (b : ℝ)).indicator (fun u ↦ K u i j) (p.1 : ℝ) else 0 := by
    ext ⟨s, _⟩
    dsimp only [Function.uncurry]
    by_cases hs : s ∈ Set.Ioc a b
    · have hmem : (s : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) :=
        ⟨NNReal.coe_le_coe.mpr hs.1.le, NNReal.coe_le_coe.mpr hs.2⟩
      rw [ite_left hs, ite_left hs, Set.indicator_of_mem hmem]
    · rw [ite_right hs, ite_right hs]
  have hpred : IsStronglyPredictable ℱ
      (fun s (_ : Ω) ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) := by
    change StronglyMeasurable[ℱ.predictable] _
    rw [heq]
    exact (hsm_ind.comp_measurable hm_r).ite
      ((measurableSet_Ioc (a := a) (b := b)).preimage hm_s) stronglyMeasurable_const
  refine brownianIntegrable_of_timeMeasure hpred fun S ↦ MemLp.of_bound
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (max CK 0) ?_
  filter_upwards [ae_prod_of_ae_fst P (ae_timeMeasure_of_ae_Icc S hK_bdd)] with ⟨s, _⟩ hs
  dsimp only [Function.uncurry]
  by_cases hsab : s ∈ Set.Ioc a b
  · rw [ite_left hsab]
    exact (Matrix.norm_apply_le_l2_opNorm (K (s : ℝ)) i j).trans ((hs hsab).trans (le_max_left _ _))
  · rw [ite_right hsab, norm_zero]; exact le_max_right _ _

/-- Each coordinate of `detWienerIntegralIoc hW a b K` is `ℱ b`-strongly measurable. -/
theorem stronglyMeasurable_detWienerIntegralIoc_coord [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {a b : ℝ≥0} {K : ℝ → Matrix n ι ℝ}
    (hK : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0))
    (i : n) :
    StronglyMeasurable[ℱ b] (fun ω ↦ detWienerIntegralIoc hW a b K ω i) := by
  by_cases hab : a < b
  · simp_rw [detWienerIntegralIoc_apply, ite_left hab]
    refine Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset ι) fun j _ ↦ ?_
    have hm := (hW j).martingale_itoIntegral (hW_cont j) (hK i j)
    exact (hm.stronglyAdapted b).sub ((hm.stronglyAdapted a).mono (ℱ.mono hab.le))
  · simp_rw [detWienerIntegralIoc_apply, ite_right hab]
    exact stronglyMeasurable_const

/-- The vector-valued deterministic-kernel Itô integral `detWienerIntegralIoc hW a b K` is
`ℱ b`-strongly measurable when `[Finite n]`. -/
theorem stronglyMeasurable_detWienerIntegralIoc [Finite n] [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {a b : ℝ≥0} {K : ℝ → Matrix n ι ℝ}
    (hK : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0)) :
    StronglyMeasurable[ℱ b] (detWienerIntegralIoc hW a b K) := by
  classical
  have _ : Fintype n := Fintype.ofFinite n
  have heq : detWienerIntegralIoc hW a b K =
      fun ω ↦ ∑ i : n, detWienerIntegralIoc hW a b K ω i • (Pi.single i (1 : ℝ) : n → ℝ) := by
    ext ω k; simp [Pi.single_apply]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset n) fun i _ ↦
    (stronglyMeasurable_detWienerIntegralIoc_coord hW hW_cont hK i).smul stronglyMeasurable_const

/-- Each coordinate of `detWienerIntegralIoc hW a b K` lies in `L²(P)`. -/
theorem memLp_detWienerIntegralIoc_coord [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {a b : ℝ≥0} {K : ℝ → Matrix n ι ℝ}
    (hK : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0))
    (i : n) :
    MemLp (fun ω ↦ detWienerIntegralIoc hW a b K ω i) 2 P := by
  by_cases hab : a < b
  · simp_rw [detWienerIntegralIoc_apply, ite_left hab]
    exact memLp_finsetSum (Finset.univ : Finset ι) fun j _ ↦
      ((hW j).memLp_itoIntegral (hW_cont j) (hK i j) b).sub
        ((hW j).memLp_itoIntegral (hW_cont j) (hK i j) a)
  · simp_rw [detWienerIntegralIoc_apply, ite_right hab]
    exact MemLp.zero

/-- The vector-valued integral `detWienerIntegralIoc hW a b K` lies in `L²(P)`. -/
theorem memLp_detWienerIntegralIoc [Fintype n] [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {a b : ℝ≥0} {K : ℝ → Matrix n ι ℝ}
    (hK : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0)) :
    MemLp (detWienerIntegralIoc hW a b K) 2 P := by
  classical
  have heq : detWienerIntegralIoc hW a b K =
      fun ω ↦ ∑ i : n, detWienerIntegralIoc hW a b K ω i • (Pi.single i (1 : ℝ) : n → ℝ) := by
    ext ω k; simp [Pi.single_apply]
  rw [heq]
  refine memLp_finsetSum (Finset.univ : Finset n) fun i _ ↦ ?_
  exact (memLp_detWienerIntegralIoc_coord hW hW_cont hK i).smul
    (memLp_top_const (Pi.single i (1 : ℝ) : n → ℝ))

/-- `detWienerIntegralIoc` has expectation zero. -/
theorem integral_detWienerIntegralIoc_eq_zero [Fintype n] [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {a b : ℝ≥0} {K : ℝ → Matrix n ι ℝ}
    (hK : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0)) :
    ∫ ω, detWienerIntegralIoc hW a b K ω ∂P = 0 := by
  by_cases hι : IsEmpty ι
  · have h0 : detWienerIntegralIoc hW a b K = 0 := by
      ext ω k; by_cases hab : a < b <;> simp [detWienerIntegralIoc_apply, hab]
    rw [h0]; simp
  · rw [not_isEmpty_iff] at hι
    obtain ⟨j₀⟩ := hι
    have : IsProbabilityMeasure P := ((hW j₀).hasLaw_eval 0).isProbabilityMeasure
    have hint : Integrable (detWienerIntegralIoc hW a b K) P :=
      (memLp_detWienerIntegralIoc hW hW_cont hK).integrable one_le_two
    ext i
    rw [eval_integral (integrable_pi_iff.mp hint) i]
    by_cases hab : a < b
    · have hsum_int : ∀ j : ι, Integrable (fun ω ↦
          (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) b ω -
            (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) a ω)
          P := fun j ↦
        (((hW j).memLp_itoIntegral (hW_cont j) (hK i j) b).sub
          ((hW j).memLp_itoIntegral (hW_cont j) (hK i j) a)).integrable one_le_two
      simp_rw [detWienerIntegralIoc_apply, ite_left hab, Pi.zero_apply]
      refine (integral_finsetSum (Finset.univ : Finset ι) fun j _ ↦ hsum_int j).trans ?_
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_sub
          (((hW j).memLp_itoIntegral (hW_cont j) (hK i j) b).integrable one_le_two)
          (((hW j).memLp_itoIntegral (hW_cont j) (hK i j) a).integrable one_le_two),
        (hW j).integral_itoIntegral_eq_zero (hW_cont j) (hK i j) b,
        (hW j).integral_itoIntegral_eq_zero (hW_cont j) (hK i j) a, sub_zero]
    · simp [detWienerIntegralIoc_apply, hab]

/-- Almost-everywhere congruence on `(a, b]` yields `P`-a.e. equal `detWienerIntegralIoc`. -/
theorem detWienerIntegralIoc_congr_ae [Countable n] [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {a b : ℝ≥0} {K₁ K₂ : ℝ → Matrix n ι ℝ}
    (hK₁ : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then K₁ (s : ℝ) i j else 0))
    (hK₂ : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then K₂ (s : ℝ) i j else 0))
    (heq : ∀ᵐ u ∂volume.restrict (Set.Icc (a : ℝ) (b : ℝ)), K₁ u = K₂ u) :
    detWienerIntegralIoc hW a b K₁ =ᵐ[P] detWienerIntegralIoc hW a b K₂ := by
  by_cases hab : a < b
  · have hcoord : ∀ i : n, ∀ j : ι,
        (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K₁ (s : ℝ) i j else 0) ≡ᵐ[P]
          (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K₂ (s : ℝ) i j else 0) :=
      fun i j ↦ (hW j).itoIntegral_congr_indist (hW_cont j) (hK₁ i j)
        (hK₂ i j).isStronglyPredictable fun S ↦ by
          filter_upwards [ae_prod_of_ae_fst P (ae_timeMeasure_of_ae_Icc S heq)] with ⟨s, _⟩ hs
          dsimp only [Function.uncurry]
          by_cases hsab : s ∈ Set.Ioc a b
          · rw [ite_left hsab, ite_left hsab, hs hsab]
          · rw [ite_right hsab, ite_right hsab]
    have hcoord_all : ∀ᵐ ω ∂P, ∀ i : n, ∀ j : ι, ∀ t : ℝ≥0,
        (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K₁ (s : ℝ) i j else 0) t ω =
          (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K₂ (s : ℝ) i j else 0) t ω :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hcoord i j
    filter_upwards [hcoord_all] with ω hω
    ext i
    simp_rw [detWienerIntegralIoc_apply, ite_left hab]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hω i j b, hω i j a]
  · filter_upwards with ω
    rw [detWienerIntegralIoc_of_le hW (not_lt.mp hab),
      detWienerIntegralIoc_of_le hW (not_lt.mp hab)]

/-- Additivity in the deterministic matrix kernel `K₁ + K₂`. -/
theorem detWienerIntegralIoc_add_ae_eq [Countable n] [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {a b : ℝ≥0} {K₁ K₂ : ℝ → Matrix n ι ℝ}
    (hK₁ : ∀ i j,
      BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then K₁ (s : ℝ) i j else 0))
    (hK₂ : ∀ i j,
      BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then K₂ (s : ℝ) i j else 0)) :
    detWienerIntegralIoc hW a b (fun s ↦ K₁ s + K₂ s) =ᵐ[P]
      fun ω ↦ detWienerIntegralIoc hW a b K₁ ω + detWienerIntegralIoc hW a b K₂ ω := by
  by_cases hab : a < b
  · have hsum : ∀ i : n, ∀ j : ι,
        (hW j).itoIntegral (fun s _ ↦
            if s ∈ Set.Ioc a b then (K₁ (s : ℝ) + K₂ (s : ℝ)) i j else 0) ≡ᵐ[P]
          (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K₁ (s : ℝ) i j else 0) +
            (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K₂ (s : ℝ) i j else 0) :=
      fun i j ↦ by
        have heq :
            (fun s (_ : Ω) ↦ if s ∈ Set.Ioc a b then (K₁ (s : ℝ) + K₂ (s : ℝ)) i j else 0) =
            (fun s _ ↦ if s ∈ Set.Ioc a b then K₁ (s : ℝ) i j else 0) +
              (fun s _ ↦ if s ∈ Set.Ioc a b then K₂ (s : ℝ) i j else 0) := by
          ext s _; dsimp only [Pi.add_apply]
          by_cases hs : s ∈ Set.Ioc a b
          · rw [ite_left hs, ite_left hs, ite_left hs, Matrix.add_apply]
          · rw [ite_right hs, ite_right hs, ite_right hs, add_zero]
        rw [heq]; exact (hW j).itoIntegral_add_indist (hW_cont j) (hK₁ i j) (hK₂ i j)
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hsum i j] with ω hω
    ext i
    simp_rw [Pi.add_apply, detWienerIntegralIoc_apply, ite_left hab]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hb := hω i j b; have ha := hω i j a
    simp only [Pi.add_apply] at hb ha; rw [hb, ha]; ring
  · filter_upwards with ω
    simp [detWienerIntegralIoc_of_le hW (not_lt.mp hab)]

/-- Subtraction linearity in the deterministic matrix kernel `K₁ - K₂`. -/
theorem detWienerIntegralIoc_sub_ae_eq [Countable n] [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {a b : ℝ≥0} {K₁ K₂ : ℝ → Matrix n ι ℝ}
    (hK₁ : ∀ i j,
      BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then K₁ (s : ℝ) i j else 0))
    (hK₂ : ∀ i j,
      BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then K₂ (s : ℝ) i j else 0)) :
    detWienerIntegralIoc hW a b (fun s ↦ K₁ s - K₂ s) =ᵐ[P]
      fun ω ↦ detWienerIntegralIoc hW a b K₁ ω - detWienerIntegralIoc hW a b K₂ ω := by
  by_cases hab : a < b
  · have hsub : ∀ i : n, ∀ j : ι,
        (hW j).itoIntegral (fun s _ ↦
            if s ∈ Set.Ioc a b then (K₁ (s : ℝ) - K₂ (s : ℝ)) i j else 0) ≡ᵐ[P]
          (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K₁ (s : ℝ) i j else 0) -
            (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K₂ (s : ℝ) i j else 0) :=
      fun i j ↦ by
        have heq :
            (fun s (_ : Ω) ↦ if s ∈ Set.Ioc a b then (K₁ (s : ℝ) - K₂ (s : ℝ)) i j else 0) =
            (fun s _ ↦ if s ∈ Set.Ioc a b then K₁ (s : ℝ) i j else 0) -
              (fun s _ ↦ if s ∈ Set.Ioc a b then K₂ (s : ℝ) i j else 0) := by
          ext s _; dsimp only [Pi.sub_apply]
          by_cases hs : s ∈ Set.Ioc a b
          · rw [ite_left hs, ite_left hs, ite_left hs, Matrix.sub_apply]
          · rw [ite_right hs, ite_right hs, ite_right hs, sub_zero]
        rw [heq]; exact (hW j).itoIntegral_sub_indist (hW_cont j) (hK₁ i j) (hK₂ i j)
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hsub i j] with ω hω
    ext i
    simp_rw [Pi.sub_apply, detWienerIntegralIoc_apply, ite_left hab]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hb := hω i j b; have ha := hω i j a
    simp only [Pi.sub_apply] at hb ha; rw [hb, ha]; ring
  · filter_upwards with ω
    simp [detWienerIntegralIoc_of_le hW (not_lt.mp hab)]

/-- Left multiplication by a deterministic constant matrix `M : Matrix m n ℝ` commutes `P`-a.e.
with `detWienerIntegralIoc`. -/
theorem mulVec_detWienerIntegralIoc_ae_eq [Countable m] [Fintype n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (M : Matrix m n ℝ) {a b : ℝ≥0} {K : ℝ → Matrix n ι ℝ}
    (hK : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0)) :
    (fun ω ↦ M *ᵥ detWienerIntegralIoc hW a b K ω) =ᵐ[P]
      detWienerIntegralIoc hW a b (fun s ↦ M * K s) := by
  by_cases hab : a < b
  · have hlin : ∀ k : m, ∀ j : ι,
        (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then (M * K (s : ℝ)) k j else 0) ≡ᵐ[P]
          fun t ω ↦ ∑ i : n, M k i *
            (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) t ω :=
      fun k j ↦ by
        let H : n → ℝ≥0 → Ω → ℝ :=
          fun i s _ ↦ M k i * (if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0)
        have hH_bi : ∀ i : n, BrownianIntegrable ℱ P (H i) := fun i ↦ (hK i j).const_mul (M k i)
        have heq : (fun s (_ : Ω) ↦ if s ∈ Set.Ioc a b then (M * K (s : ℝ)) k j else 0) =
            ∑ i : n, H i := by
          ext s _
          rw [Finset.sum_apply, Finset.sum_apply]
          by_cases hs : s ∈ Set.Ioc a b
          · rw [ite_left hs, Matrix.mul_apply]
            exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [H]; rw [ite_left hs]
          · rw [ite_right hs]
            exact (Finset.sum_eq_zero fun i _ ↦ by dsimp only [H]; rw [ite_right hs, mul_zero]).symm
        rw [heq]
        refine (itoIntegral_finsetSum_indist (hW j) (hW_cont j) hH_bi).trans ?_
        have hcm : ∀ i : n, (hW j).itoIntegral (H i) ≡ᵐ[P] fun t ω ↦
            M k i * (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0)
              t ω :=
          fun i ↦ (hW j).itoIntegral_const_mul_indist (hW_cont j) (hK i j) (M k i)
        filter_upwards [ae_all_iff.mpr hcm] with ω hω t
        exact Finset.sum_congr rfl fun i _ ↦ hω i t
    filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ hlin k j] with ω hω
    ext k
    rw [Matrix.mulVec, dotProduct]
    simp_rw [detWienerIntegralIoc_apply, ite_left hab, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hω k j b, hω k j a, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · filter_upwards with ω
    rw [detWienerIntegralIoc_of_le hW (not_lt.mp hab),
      detWienerIntegralIoc_of_le hW (not_lt.mp hab), Matrix.mulVec_zero]

/-- **Interval additivity (`(a, b] ∪ (b, c] = (a, c]`)** for `detWienerIntegralIoc`. -/
theorem detWienerIntegralIoc_split_ae_eq [Countable n] [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {a b c : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) {K : ℝ → Matrix n ι ℝ}
    (hK : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc a c then K (s : ℝ) i j else 0)) :
    (fun ω ↦ detWienerIntegralIoc hW a b K ω + detWienerIntegralIoc hW b c K ω) =ᵐ[P]
      detWienerIntegralIoc hW a c K := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · filter_upwards with ω; rw [detWienerIntegralIoc_self, zero_add]
  · rcases eq_or_lt_of_le hbc with rfl | hbc_lt
    · filter_upwards with ω; rw [detWienerIntegralIoc_self, add_zero]
    · have hac_lt : a < c := hab_lt.trans hbc_lt
      have hcoord : ∀ i : n, ∀ j : ι, ∀ᵐ ω ∂P,
          ((hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) b ω -
           (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0) a ω) +
          ((hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc b c then K (s : ℝ) i j else 0) c ω -
           (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc b c then K (s : ℝ) i j else 0) b ω) =
          ((hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a c then K (s : ℝ) i j else 0) c ω -
           (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc a c then K (s : ℝ) i j else 0) a ω) := by
        intro i j
        let H_ac : ℝ≥0 → Ω → ℝ := fun s _ ↦ if s ∈ Set.Ioc a c then K (s : ℝ) i j else 0
        let H_ab : ℝ≥0 → Ω → ℝ := fun s _ ↦ if s ∈ Set.Ioc a b then K (s : ℝ) i j else 0
        let H_bc : ℝ≥0 → Ω → ℝ := fun s _ ↦ if s ∈ Set.Ioc b c then K (s : ℝ) i j else 0
        have hH_ab_eq : H_ab = fun s ω ↦ if s ≤ b then H_ac s ω else 0 := by
          ext s _
          by_cases hsb : s ≤ b
          · rw [ite_left hsb]; dsimp only [H_ab, H_ac]
            by_cases hsa : a < s
            · rw [ite_left ⟨hsa, hsb⟩, ite_left ⟨hsa, hsb.trans hbc⟩]
            · rw [ite_right fun h ↦ hsa h.1, ite_right fun h ↦ hsa h.1]
          · rw [ite_right hsb]; dsimp only [H_ab]; rw [ite_right fun h ↦ hsb h.2]
        have hH_bc_eq : H_bc = H_ac - H_ab := by
          ext s _
          dsimp only [Pi.sub_apply, H_bc, H_ac, H_ab]
          by_cases hsb : b < s
          · by_cases hsc : s ≤ c
            · rw [ite_left ⟨hsb, hsc⟩, ite_left ⟨hab_lt.trans hsb, hsc⟩,
                ite_right fun h ↦ hsb.not_ge h.2, sub_zero]
            · rw [ite_right fun h ↦ hsc h.2, ite_right fun h ↦ hsc h.2,
                ite_right fun h ↦ hsb.not_ge h.2, sub_zero]
          · rw [not_lt] at hsb
            by_cases hsa : a < s
            · rw [ite_right fun h ↦ hsb.not_gt h.1, ite_left ⟨hsa, hsb.trans hbc⟩,
                ite_left ⟨hsa, hsb⟩, sub_self]
            · rw [ite_right fun h ↦ hsb.not_gt h.1, ite_right fun h ↦ hsa h.1,
                ite_right fun h ↦ hsa h.1, sub_self]
        have hH_ab_bi : BrownianIntegrable ℱ P H_ab := by
          rw [hH_ab_eq]; exact (hK i j).ite_le_const b
        have hstop := (hW j).itoIntegral_indicator_Iic_indist (hW_cont j) (hK i j) b
        rw [← hH_ab_eq] at hstop
        have hsub := (hW j).itoIntegral_sub_indist (hW_cont j) (hK i j) hH_ab_bi
        rw [← hH_bc_eq] at hsub
        filter_upwards [hstop.ae_eq_eval a, hstop.ae_eq_eval b, hstop.ae_eq_eval c,
          hsub.ae_eq_eval b, hsub.ae_eq_eval c] with ω ha' hb' hc' hsb' hsc'
        simp only [Pi.sub_apply, min_eq_left hab, min_eq_right le_rfl,
          min_eq_right hbc] at ha' hb' hc' hsb' hsc'
        dsimp only [H_ab, H_bc, H_ac] at ha' hb' hc' hsb' hsc'
        rw [ha', hb', hsb', hsc', hc', hb']; ring
      filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hcoord i j] with ω hω
      ext i
      simp_rw [Pi.add_apply, detWienerIntegralIoc_apply, ite_left hab_lt, ite_left hbc_lt,
        ite_left hac_lt]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hω i j

/-- Identification of `detWienerIntegralIoc hW 0 t σ` with the `0`-based sum of Itô integrals
when `t ≤ T`. -/
theorem detWienerIntegralIoc_zero_left_ae_eq [Countable n] [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ}
    {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    (hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T t : ℝ≥0} (ht : t ≤ T) {σ : ℝ → Matrix n ι ℝ}
    (hσ : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0)) :
    detWienerIntegralIoc hW 0 t σ =ᵐ[P] fun ω i ↦
      ∑ j : ι, (hW j).itoIntegral (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0) t ω := by
  by_cases ht0 : 0 < t
  · have hcoord : ∀ i : n, ∀ j : ι, ∀ᵐ ω ∂P,
        ((hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc 0 t then σ (s : ℝ) i j else 0) t ω -
         (hW j).itoIntegral (fun s _ ↦ if s ∈ Set.Ioc 0 t then σ (s : ℝ) i j else 0) 0 ω) =
        (hW j).itoIntegral (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0) t ω := by
      intro i j
      let H_T : ℝ≥0 → Ω → ℝ := fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0
      let H_Ioc : ℝ≥0 → Ω → ℝ := fun s _ ↦ if s ∈ Set.Ioc 0 t then σ (s : ℝ) i j else 0
      have hH_Ioc_bi : BrownianIntegrable ℱ P H_Ioc :=
        brownianIntegrable_Ioc_of_le ht hσ i j
      have hcongr : (hW j).itoIntegral H_Ioc ≡ᵐ[P]
          (hW j).itoIntegral (fun s ω ↦ if s ≤ t then H_T s ω else 0) :=
        (hW j).itoIntegral_congr_indist (hW_cont j) hH_Ioc_bi
          ((hσ i j).ite_le_const t).isStronglyPredictable fun S ↦ by
            have h0 : ((timeMeasure S).prod P) ({0} ×ˢ (Set.univ : Set Ω)) = 0 := by
              rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
            filter_upwards [compl_mem_ae_iff.mpr h0] with ⟨s, _⟩ hs
            have hs0 : 0 < s := pos_iff_ne_zero.mpr fun h ↦ hs ⟨h, trivial⟩
            dsimp only [Function.uncurry, H_Ioc, H_T]
            by_cases hst : s ≤ t
            · rw [ite_left ⟨hs0, hst⟩, ite_left hst, ite_left (hst.trans ht)]
            · rw [ite_right fun h ↦ hst h.2, ite_right hst]
      have hstop := (hW j).itoIntegral_indicator_Iic_indist (hW_cont j) (hσ i j) t
      have hz := (hW j).itoIntegral_zero_ae_eq (hW_cont j) hH_Ioc_bi
      filter_upwards [hcongr.ae_eq_eval t, hstop.ae_eq_eval t, hz] with ω h1 h2 h3
      have h3' : (hW j).itoIntegral H_Ioc 0 ω = 0 := h3
      rw [h3', sub_zero, h1, h2, min_self]
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hcoord i j] with ω hω
    ext i
    simp_rw [detWienerIntegralIoc_apply, ite_left ht0]
    exact Finset.sum_congr rfl fun j _ ↦ hω i j
  · have ht_eq : t = 0 := le_antisymm (not_lt.mp ht0) zero_le
    subst ht_eq
    have hz : ∀ i : n, ∀ j : ι,
        (hW j).itoIntegral (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0) 0 =ᵐ[P] 0 :=
      fun i j ↦ (hW j).itoIntegral_zero_ae_eq (hW_cont j) (hσ i j)
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hz i j] with ω hω
    ext i
    rw [detWienerIntegralIoc_self, Pi.zero_apply]
    exact (Finset.sum_eq_zero fun j _ ↦ hω i j).symm

end DetWienerIntegral

end ProbabilityTheory

end

