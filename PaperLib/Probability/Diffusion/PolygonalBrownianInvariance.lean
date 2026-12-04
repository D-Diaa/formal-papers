module

public import PaperLib.Probability.Diffusion.MartingaleFactorization
public import PaperLib.Probability.Diffusion.StationaryOrnsteinUhlenbeck

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Two-Dimensional Polygonal Brownian Invariance and Duhamel Pushforward

This module proves joint convergence in distribution of an `ℱ₀`-measurable initial state and a pair
of rate-`c n` piecewise-linear polygonal martingale paths in `(ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ)` to an
independent pair `(Y₀', scaledWienerPath2D v₁ v₂)`, and pushes this joint path limit forward along
the continuous two-dimensional Ornstein–Uhlenbeck Duhamel map `ouDuhamelMap2D`.

## Main declarations

* `ProbabilityTheory.tendstoInDistribution_initial_and_polygonal_brownian2D`:
  joint convergence in distribution of `(Y₀ n, (polygonalPath (c n) d₁, polygonalPath (c n) d₂))`
  in `(ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ)` to `(fun p ↦ (Y₀' p.1, scaledWienerPath2D v₁ v₂ p.2))` under
  `P'.prod (stdWienerInfinitePi.prod stdWienerInfinitePi)`.
* `ProbabilityTheory.tendstoInDistribution_ouDuhamelMap2D_of_initial_and_martingale_diff`:
  continuous pushforward along `ouDuhamelMap2D α₁ α₂` for a general initial limit law `Y₀'`.
* `ProbabilityTheory.tendstoInDistribution_ouDuhamelMap2D_of_martingale_diff`:
  specialization to the stationary Gaussian initial law, converging in `C(ℝ≥0, ℝ × ℝ)` to
  `stationaryIndependentOU2D α₁ α₂ v₁ v₂` under `stationaryOU2DMeasure α₁ α₂ v₁ v₂`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section PolygonalBrownianInvariance2D

private lemma isTightMeasureSet_range_prod
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    {E₁ E₂ : Type*} [TopologicalSpace E₁] [MeasurableSpace E₁]
    [OpensMeasurableSpace E₁] [T2Space E₁] [TopologicalSpace E₂] [SecondCountableTopology E₂]
    [MeasurableSpace E₂] [OpensMeasurableSpace E₂] [T2Space E₂]
    {X₁ : (n : ℕ) → Ω n → E₁} {X₂ : (n : ℕ) → Ω n → E₂}
    (hX₁ : ∀ n, AEMeasurable (X₁ n) (P n)) (hX₂ : ∀ n, AEMeasurable (X₂ n) (P n))
    (hT₁ : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X₁ n)))
    (hT₂ : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X₂ n))) :
    IsTightMeasureSet (Set.range fun n ↦ (P n).map (fun ω ↦ (X₁ n ω, X₂ n ω))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT₁ hT₂ ⊢
  intro ε hε
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨K₁, hK₁, hK₁S⟩ := hT₁ (ε / 2) hε2
  obtain ⟨K₂, hK₂, hK₂S⟩ := hT₂ (ε / 2) hε2
  refine ⟨K₁ ×ˢ K₂, hK₁.prod hK₂, ?_⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [Measure.map_apply_of_aemeasurable ((hX₁ n).prodMk (hX₂ n))
    (hK₁.prod hK₂).isClosed.measurableSet.compl]
  have hsub : (fun ω ↦ (X₁ n ω, X₂ n ω)) ⁻¹' (K₁ ×ˢ K₂)ᶜ ⊆
      X₁ n ⁻¹' K₁ᶜ ∪ X₂ n ⁻¹' K₂ᶜ := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at hnot
    exact hω ⟨hnot.1, hnot.2⟩
  calc P n ((fun ω ↦ (X₁ n ω, X₂ n ω)) ⁻¹' (K₁ ×ˢ K₂)ᶜ)
      ≤ P n (X₁ n ⁻¹' K₁ᶜ ∪ X₂ n ⁻¹' K₂ᶜ) := measure_mono hsub
    _ ≤ P n (X₁ n ⁻¹' K₁ᶜ) + P n (X₂ n ⁻¹' K₂ᶜ) := measure_union_le _ _
    _ = ((P n).map (X₁ n)) K₁ᶜ + ((P n).map (X₂ n)) K₂ᶜ := by
        rw [Measure.map_apply_of_aemeasurable (hX₁ n) hK₁.isClosed.measurableSet.compl,
          Measure.map_apply_of_aemeasurable (hX₂ n) hK₂.isClosed.measurableSet.compl]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hK₁S _ ⟨n, rfl⟩) (hK₂S _ ⟨n, rfl⟩)
    _ = ε := ENNReal.add_halves ε

private lemma eq_of_forall_finset_map_initial_and_evalFinset_eq
    {μ₁ μ₂ : Measure ((ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ))} [IsFiniteMeasure μ₁]
    (h : ∀ I : Finset ℝ≥0,
      μ₁.map (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) ↦ (p.1, ContinuousMap.evalFinset I p.2)) =
        μ₂.map (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) ↦ (p.1, ContinuousMap.evalFinset I p.2))) :
    μ₁ = μ₂ := by
  let embedInit : (ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) → C(ℝ≥0, (ℝ × ℝ) × (ℝ × ℝ)) :=
    fun p ↦ (ContinuousMap.const ℝ≥0 p.1).prodMk p.2
  let unembedInit : C(ℝ≥0, (ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) :=
    fun Γ ↦ ((Γ 0).1, ContinuousMap.snd.comp Γ)
  have hembed_cont : Continuous embedInit :=
    ContinuousMap.continuous_of_continuous_uncurry _ <|
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hunembed_cont : Continuous unembedInit :=
    (continuous_fst.comp (continuous_eval_const (0 : ℝ≥0))).prodMk
      (ContinuousMap.continuous_postcomp ContinuousMap.snd)
  have hret : unembedInit ∘ embedInit = id := by
    funext ⟨y₀, γ⟩
    refine Prod.ext rfl ?_
    ext t <;> rfl
  have hmap_eq : μ₁.map embedInit = μ₂.map embedInit := by
    rw [Measure.eq_iff_forall_finset_map_evalFinset_eq]
    intro I
    let liftI : (ℝ × ℝ) × (I → ℝ × ℝ) → (I → (ℝ × ℝ) × (ℝ × ℝ)) :=
      fun q i ↦ (q.1, q.2 i)
    have hlift_meas : Measurable liftI :=
      Measurable.of_eval fun i ↦ measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    have hcomp : ContinuousMap.evalFinset I ∘ embedInit =
        liftI ∘ fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) ↦ (p.1, ContinuousMap.evalFinset I p.2) := by
      funext ⟨y₀, γ⟩; ext i <;> simp [ContinuousMap.evalFinset_apply, embedInit, liftI]
    have hev_meas : Measurable
        (fun p : (ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) ↦ (p.1, ContinuousMap.evalFinset I p.2)) :=
      measurable_fst.prodMk ((ContinuousMap.measurable_evalFinset I).comp measurable_snd)
    rw [Measure.map_map (ContinuousMap.measurable_evalFinset I) hembed_cont.measurable,
      Measure.map_map (ContinuousMap.measurable_evalFinset I) hembed_cont.measurable, hcomp,
      ← Measure.map_map hlift_meas hev_meas, ← Measure.map_map hlift_meas hev_meas, h I]
  calc μ₁ = μ₁.map (unembedInit ∘ embedInit) := by rw [hret, Measure.map_id]
    _ = (μ₁.map embedInit).map unembedInit :=
        (Measure.map_map hunembed_cont.measurable hembed_cont.measurable).symm
    _ = (μ₂.map embedInit).map unembedInit := by rw [hmap_eq]
    _ = μ₂.map (unembedInit ∘ embedInit) :=
        Measure.map_map hunembed_cont.measurable hembed_cont.measurable
    _ = μ₂ := by rw [hret, Measure.map_id]

private def toFddEuc (I : Finset ℝ≥0) (q : (ℝ × ℝ) × (I → ℝ × ℝ)) :
    EuclideanSpace ℝ (Bool ⊕ (I × Bool)) :=
  toLp 2 fun idx ↦ match idx with
    | Sum.inl false => q.1.1
    | Sum.inl true => q.1.2
    | Sum.inr (t, false) => (q.2 t).1
    | Sum.inr (t, true) => (q.2 t).2

private def ofFddEuc (I : Finset ℝ≥0) (x : EuclideanSpace ℝ (Bool ⊕ (I × Bool))) :
    (ℝ × ℝ) × (I → ℝ × ℝ) :=
  ((x.ofLp (Sum.inl false), x.ofLp (Sum.inl true)),
    fun t ↦ (x.ofLp (Sum.inr (t, false)), x.ofLp (Sum.inr (t, true))))

private lemma continuous_toFddEuc (I : Finset ℝ≥0) : Continuous (toFddEuc I) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
  rcases idx with (_ | _) | ⟨t, _ | _⟩
  · exact continuous_fst.comp continuous_fst
  · exact continuous_snd.comp continuous_fst
  · exact continuous_fst.comp ((continuous_apply t).comp continuous_snd)
  · exact continuous_snd.comp ((continuous_apply t).comp continuous_snd)

private lemma continuous_ofFddEuc (I : Finset ℝ≥0) : Continuous (ofFddEuc I) := by
  have heval (idx : Bool ⊕ (I × Bool)) :
      Continuous (fun x : EuclideanSpace ℝ (Bool ⊕ (I × Bool)) ↦ x.ofLp idx) :=
    (continuous_apply idx).comp (PiLp.continuous_ofLp 2 _)
  exact ((heval (Sum.inl false)).prodMk (heval (Sum.inl true))).prodMk
    (continuous_pi fun t ↦ (heval (Sum.inr (t, false))).prodMk (heval (Sum.inr (t, true))))

private lemma inner_toFddEuc (I : Finset ℝ≥0) (q : (ℝ × ℝ) × (I → ℝ × ℝ))
    (ξ : EuclideanSpace ℝ (Bool ⊕ (I × Bool))) :
    ⟪toFddEuc I q, ξ⟫ =
      ξ.ofLp (Sum.inl false) * q.1.1 + ξ.ofLp (Sum.inl true) * q.1.2 +
        ∑ t : I, (ξ.ofLp (Sum.inr (t, false)) * (q.2 t).1 +
          ξ.ofLp (Sum.inr (t, true)) * (q.2 t).2) := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type]
  simp only [toFddEuc, ofLp_toLp, RCLike.inner_apply, conj_trivial]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Fintype.sum_bool]; ring

private lemma floor_mul_min_eq_min_floor {c : ℝ} (hc : 0 ≤ c) (s t : ℝ≥0) :
    ⌊c * (min (s : ℝ) (t : ℝ))⌋₊ = min ⌊c * (s : ℝ)⌋₊ ⌊c * (t : ℝ)⌋₊ := by
  rcases le_total s t with hst | hts
  · have hle : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
    rw [min_eq_left hle, min_eq_left (Nat.floor_mono (mul_le_mul_of_nonneg_left hle hc))]
  · have hle : (t : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hts
    rw [min_eq_right hle, min_eq_right (Nat.floor_mono (mul_le_mul_of_nonneg_left hle hc))]

private lemma sum_step_weight_bilin_eq (I : Finset ℝ≥0) {c : ℝ} (hc : 0 ≤ c) {K : ℕ}
    (hK : ∀ t : I, ⌊c * (t.1 : ℝ)⌋₊ ≤ K) (κ : ℝ) (a₁ a₂ : I → ℝ) (q : ℕ → ℝ) :
    ∑ j ∈ Finset.range K,
        κ * ((∑ s : I, if j < ⌊c * (s.1 : ℝ)⌋₊ then a₁ s else 0) *
          (∑ t : I, if j < ⌊c * (t.1 : ℝ)⌋₊ then a₂ t else 0)) * q j =
      ∑ s : I, ∑ t : I, (κ * a₁ s * a₂ t) *
        ∑ j ∈ Finset.range ⌊c * min (s.1 : ℝ) (t.1 : ℝ)⌋₊, q j := by
  have hexp (j : ℕ) :
      κ * ((∑ s : I, if j < ⌊c * (s.1 : ℝ)⌋₊ then a₁ s else 0) *
          (∑ t : I, if j < ⌊c * (t.1 : ℝ)⌋₊ then a₂ t else 0)) * q j =
        ∑ s : I, ∑ t : I,
          (κ * a₁ s * a₂ t) * (if j < ⌊c * min (s.1 : ℝ) (t.1 : ℝ)⌋₊ then q j else 0) := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hm : j < ⌊c * min (s.1 : ℝ) (t.1 : ℝ)⌋₊ ↔
        j < ⌊c * (s.1 : ℝ)⌋₊ ∧ j < ⌊c * (t.1 : ℝ)⌋₊ := by
      rw [floor_mul_min_eq_min_floor hc s.1 t.1, lt_min_iff]
    by_cases hs : j < ⌊c * (s.1 : ℝ)⌋₊ <;> by_cases ht : j < ⌊c * (t.1 : ℝ)⌋₊ <;>
      simp only [hm, hs, ht, and_self, and_false, false_and, ↓reduceIte] <;> ring
  simp_rw [hexp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [← Finset.mul_sum]; congr 1
  have hmin_le : ⌊c * min (s.1 : ℝ) (t.1 : ℝ)⌋₊ ≤ K := by
    rw [floor_mul_min_eq_min_floor hc s.1 t.1]; exact (min_le_left _ _).trans (hK s)
  rw [← Finset.sum_range_add_sum_Ico _ hmin_le]
  have h1 : ∑ j ∈ Finset.range ⌊c * min (s.1 : ℝ) (t.1 : ℝ)⌋₊,
      (if j < ⌊c * min (s.1 : ℝ) (t.1 : ℝ)⌋₊ then q j else 0) =
      ∑ j ∈ Finset.range ⌊c * min (s.1 : ℝ) (t.1 : ℝ)⌋₊, q j :=
    Finset.sum_congr rfl fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)
  have h2 : ∑ j ∈ Finset.Ico ⌊c * min (s.1 : ℝ) (t.1 : ℝ)⌋₊ K,
      (if j < ⌊c * min (s.1 : ℝ) (t.1 : ℝ)⌋₊ then q j else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hj).1)
  rw [h1, h2, add_zero]

private lemma tendsto_probReal_finsetSum_abs_sub {ι : Type*} (S : Finset ι)
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ι → (n : ℕ) → Ω n → ℝ} {L : ι → ℝ}
    (hX : ∀ i ∈ S, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |X i n ω - L i|}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |∑ i ∈ S, X i n ω - ∑ i ∈ S, L i|}) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on generalizing ε with
  | empty =>
    simp only [Finset.sum_empty, sub_self, abs_zero, not_le.mpr hε, Set.ofPred_false,
      measureReal_empty, tendsto_const_nhds]
  | @insert a S ha ih =>
    have h1 := hX a (Finset.mem_insert_self a S) (ε / 2) (half_pos hε)
    have h2 := ih (fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)) (ε / 2) (half_pos hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h1.add h2) (fun _ ↦ ENNReal.toReal_nonneg) fun n ↦ ?_
    have hsub : {ω : Ω n | ε ≤ |∑ i ∈ insert a S, X i n ω - ∑ i ∈ insert a S, L i|} ⊆
        {ω : Ω n | ε / 2 ≤ |X a n ω - L a|} ∪
          {ω : Ω n | ε / 2 ≤ |∑ i ∈ S, X i n ω - ∑ i ∈ S, L i|} := fun ω hω ↦ by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      simp only [Set.mem_ofPred_eq, Finset.sum_insert ha] at hω
      have htri := abs_add_le (X a n ω - L a) (∑ i ∈ S, X i n ω - ∑ i ∈ S, L i)
      rw [show (X a n ω - L a) + (∑ i ∈ S, X i n ω - ∑ i ∈ S, L i) =
        (X a n ω + ∑ i ∈ S, X i n ω) - (L a + ∑ i ∈ S, L i) by ring] at htri
      linarith
    exact (measureReal_mono (μ := P n) hsub).trans (measureReal_union_le _ _)

private lemma variance_gluedWiener_linearComb (I : Finset ℝ≥0) (b : I → ℝ) :
    Var[fun w ↦ ∑ t : I, b t * gluedWienerProcess t.1 w; stdWienerInfinitePi] =
      ∑ s : I, ∑ t : I, b s * b t * min (s.1 : ℝ) (t.1 : ℝ) := by
  have hW : IsWienerMeasure 1 (stdWienerMeasure : Measure C(unitInterval, ℝ)) :=
    isWienerMeasure_wienerMeasure 1
  have hGP : IsGaussianProcess gluedWienerProcess stdWienerInfinitePi := by
    rw [stdWienerInfinitePi_def]; exact hW.isGaussianProcess_gluedWienerProcess
  have hB_mem (t : ℝ≥0) : MemLp (gluedWienerProcess t) 2 stdWienerInfinitePi :=
    ((hGP.hasGaussianLaw {t}).map_fun
      (ContinuousLinearMap.proj (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℝ≥0)))).memLp_two
  have hm : AEMeasurable (fun w ↦ ∑ t : I, b t * gluedWienerProcess t.1 w) stdWienerInfinitePi :=
    Finset.aemeasurable_fun_sum _ fun t _ ↦
      ((measurable_gluedWienerProcess t.1).const_mul _).aemeasurable
  rw [← covariance_self hm,
    covariance_fun_sum_fun_sum' (fun s _ ↦ (hB_mem s.1).const_mul _)
      (fun t _ ↦ (hB_mem t.1).const_mul _)]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, stdWienerInfinitePi_def,
    hW.covariance_gluedWienerProcess s.1 t.1]
  simp only [NNReal.coe_one, one_mul]; ring

private lemma integral_exp_scaledWiener_linearComb
    {v : ℝ} (hv : 0 ≤ v) (I : Finset ℝ≥0) (a : I → ℝ) :
    ∫ w : ℕ → C(unitInterval, ℝ),
      Complex.exp (Complex.I * ↑(∑ t : I, a t * (Real.sqrt v * gluedWienerProcess t.1 w)))
        ∂stdWienerInfinitePi =
      Complex.exp
        (-(((v * ∑ s : I, ∑ t : I, a s * a t * min (s.1 : ℝ) (t.1 : ℝ) : ℝ) : ℂ)) / 2) := by
  have hW : IsWienerMeasure 1 (stdWienerMeasure : Measure C(unitInterval, ℝ)) :=
    isWienerMeasure_wienerMeasure 1
  have hGP : IsGaussianProcess gluedWienerProcess stdWienerInfinitePi := by
    rw [stdWienerInfinitePi_def]; exact hW.isGaussianProcess_gluedWienerProcess
  let L : (I → ℝ) →L[ℝ] ℝ :=
    { toFun z := ∑ t : I, a t * (Real.sqrt v * z t)
      map_add' z₁ z₂ := by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      map_smul' r z := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let Z : (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun w ↦ ∑ t : I, a t * (Real.sqrt v * gluedWienerProcess t.1 w)
  have hZ_gauss : HasGaussianLaw Z stdWienerInfinitePi := (hGP.hasGaussianLaw I).map_fun L
  have hcf := hZ_gauss.charFun_map_eq 1
  have hcf_lhs : charFun (stdWienerInfinitePi.map Z) 1 =
      ∫ w, Complex.exp (Complex.I * ↑(Z w)) ∂stdWienerInfinitePi := by
    rw [charFun_apply_real, integral_map hZ_gauss.aemeasurable (by fun_prop)]
    exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_comm])
  have hB_mem (t : ℝ≥0) : MemLp (gluedWienerProcess t) 2 stdWienerInfinitePi :=
    ((hGP.hasGaussianLaw {t}).map_fun
      (ContinuousLinearMap.proj (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℝ≥0)))).memLp_two
  have hmean : stdWienerInfinitePi[fun w ↦ ⟪(1 : ℝ), Z w⟫] = 0 := by
    simp only [RCLike.inner_apply, conj_trivial, mul_one, Z]
    rw [integral_finsetSum _ fun t _ ↦ ((hB_mem t.1).integrable one_le_two).const_mul _
      |>.const_mul _]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [integral_const_mul, integral_const_mul]
    have h0 : ∫ w, gluedWienerProcess t.1 w ∂stdWienerInfinitePi = 0 := by
      rw [stdWienerInfinitePi_def]; exact hW.integral_gluedWienerProcess t.1
    rw [h0, mul_zero, mul_zero]
  have hvar : Var[fun w ↦ ⟪(1 : ℝ), Z w⟫; stdWienerInfinitePi] =
      v * ∑ s : I, ∑ t : I, a s * a t * min (s.1 : ℝ) (t.1 : ℝ) := by
    have heq : (fun w ↦ ⟪(1 : ℝ), Z w⟫) =
        fun w ↦ ∑ t : I, (a t * Real.sqrt v) * gluedWienerProcess t.1 w := by
      ext w; simp only [RCLike.inner_apply, conj_trivial, mul_one, Z]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq, variance_gluedWiener_linearComb I (fun t ↦ a t * Real.sqrt v), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hsq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv
    calc (a s * Real.sqrt v) * (a t * Real.sqrt v) * min (s.1 : ℝ) (t.1 : ℝ)
        = (Real.sqrt v * Real.sqrt v) * (a s * a t * min (s.1 : ℝ) (t.1 : ℝ)) := by ring
      _ = v * (a s * a t * min (s.1 : ℝ) (t.1 : ℝ)) := by rw [hsq]
  rw [← hcf_lhs, hcf, hmean, hvar]
  simp only [Complex.ofReal_zero, zero_mul, zero_sub, neg_div]

private lemma integral_exp_limit_fdd
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y₀' : Ω' → ℝ × ℝ} {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (I : Finset ℝ≥0) (u : ℝ × ℝ) (a₁ a₂ : I → ℝ) :
    ∫ p : Ω' × ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))),
      Complex.exp (Complex.I * ↑(u.1 * (Y₀' p.1).1 + u.2 * (Y₀' p.1).2 +
        ∑ t : I, (a₁ t * (scaledWienerPath2D v₁ v₂ p.2 t.1).1 +
          a₂ t * (scaledWienerPath2D v₁ v₂ p.2 t.1).2)))
      ∂(P'.prod (stdWienerInfinitePi.prod stdWienerInfinitePi)) =
    (∫ ω', Complex.exp (Complex.I * ↑(u.1 * (Y₀' ω').1 + u.2 * (Y₀' ω').2)) ∂P') *
      Complex.exp (-(((v₁ * ∑ s : I, ∑ t : I, a₁ s * a₁ t * min (s.1 : ℝ) (t.1 : ℝ) +
        v₂ * ∑ s : I, ∑ t : I, a₂ s * a₂ t * min (s.1 : ℝ) (t.1 : ℝ) : ℝ) : ℂ)) / 2) := by
  let f₀ (ω' : Ω') : ℂ := Complex.exp (Complex.I * ↑(u.1 * (Y₀' ω').1 + u.2 * (Y₀' ω').2))
  let f₁ (w₁ : ℕ → C(unitInterval, ℝ)) : ℂ :=
    Complex.exp (Complex.I * ↑(∑ t : I, a₁ t * (Real.sqrt v₁ * gluedWienerProcess t.1 w₁)))
  let f₂ (w₂ : ℕ → C(unitInterval, ℝ)) : ℂ :=
    Complex.exp (Complex.I * ↑(∑ t : I, a₂ t * (Real.sqrt v₂ * gluedWienerProcess t.1 w₂)))
  let g₁₂ (w : (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) : ℂ := f₁ w.1 * f₂ w.2
  have hfactor (p : Ω' × ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)))) :
      Complex.exp (Complex.I * ↑(u.1 * (Y₀' p.1).1 + u.2 * (Y₀' p.1).2 +
        ∑ t : I, (a₁ t * (scaledWienerPath2D v₁ v₂ p.2 t.1).1 +
          a₂ t * (scaledWienerPath2D v₁ v₂ p.2 t.1).2))) =
        f₀ p.1 * g₁₂ p.2 := by
    dsimp only [f₀, f₁, f₂, g₁₂, scaledWienerPath2D_apply]
    rw [← Complex.exp_add, ← Complex.exp_add, Finset.sum_add_distrib]; congr 1; push_cast; ring
  simp_rw [hfactor]
  rw [integral_prod_mul f₀ g₁₂]
  dsimp only [g₁₂]
  rw [integral_prod_mul f₁ f₂,
    integral_exp_scaledWiener_linearComb hv₁ I a₁,
    integral_exp_scaledWiener_linearComb hv₂ I a₂, ← Complex.exp_add]
  congr 2; push_cast; ring

private lemma norm_exp_I_sub_le_abs (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  let d : ℝ := a - b
  have hfac : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp ((d : ℂ) * Complex.I) - 1) := by
    dsimp only [d]; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have heul : Complex.exp ((d : ℂ) * Complex.I) - 1 =
      ((Real.cos d - 1 : ℝ) : ℂ) + ((Real.sin d : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  have hnsq : ‖Complex.exp ((d : ℂ) * Complex.I) - 1‖ ^ 2 ≤ d ^ 2 := by
    rw [heul, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add_mul_I (Real.cos d - 1) (Real.sin d)]
    have htrig : (Real.cos d - 1) ^ 2 + Real.sin d ^ 2 = 4 * Real.sin (d / 2) ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq d
      have h2 : Real.cos d = 1 - 2 * Real.sin (d / 2) ^ 2 := by
        have hc2 := Real.cos_two_mul (d / 2)
        have hs2 := Real.cos_sq_add_sin_sq (d / 2)
        rw [show 2 * (d / 2) = d by ring] at hc2; linarith
      nlinarith
    have hsin : Real.sin (d / 2) ^ 2 ≤ (d / 2) ^ 2 := by
      rw [← sq_abs, ← sq_abs (d / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    nlinarith
  have hdiff : 0 ≤ (|d| - ‖Complex.exp ((d : ℂ) * Complex.I) - 1‖) *
      (|d| + ‖Complex.exp ((d : ℂ) * Complex.I) - 1‖) := by nlinarith [sq_abs d, hnsq]
  by_contra hlt
  have hpos : 0 < |d| + ‖Complex.exp ((d : ℂ) * Complex.I) - 1‖ := by
    linarith [abs_nonneg d, not_le.mp hlt]
  nlinarith

private lemma abs_pow_four_eq (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    _ = (x ^ 2) ^ 2 := by rw [sq_abs]
    _ = x ^ 4 := by ring

private lemma integrable_pow_four {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {f : Ω₀ → ℝ} (hf : MemLp f (4 : ℕ) μ) : Integrable (fun ω ↦ f ω ^ 4) μ :=
  (hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr
    (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_eq_abs, abs_pow_four_eq])

private lemma integral_abs_le_of_pow_four {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] {f : Ω₀ → ℝ} (hf : MemLp f (4 : ℕ) μ) {M : ℝ} (hM : 0 ≤ M)
    (h4 : ∫ ω, f ω ^ 4 ∂μ ≤ M) :
    ∫ ω, |f ω| ∂μ ≤ M ^ ((1 : ℝ) / 4) := by
  have hf1 : Integrable (fun ω ↦ |f ω|) μ :=
    ((hf.mono_exponent (by norm_num)).integrable le_rfl).abs
  have hf4 : Integrable (fun ω ↦ f ω ^ 4) μ := integrable_pow_four hf
  by_cases hM0 : M = 0
  · subst hM0
    have h0 : ∫ ω, f ω ^ 4 ∂μ = 0 :=
      le_antisymm h4 (integral_nonneg fun ω ↦ by
        rw [show f ω ^ 4 = (f ω ^ 2) ^ 2 by ring]; exact sq_nonneg _)
    have hae4 : (fun ω ↦ f ω ^ 4) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ by
        rw [show f ω ^ 4 = (f ω ^ 2) ^ 2 by ring]; exact sq_nonneg _) hf4).mp h0
    have hae : (fun ω ↦ |f ω|) =ᵐ[μ] 0 := hae4.mono fun ω hω ↦ by
      have hf0 : f ω = 0 := by
        by_contra hne
        have hp : 0 < f ω ^ 4 := by positivity
        linarith [show f ω ^ 4 = 0 from hω]
      simp [hf0]
    rw [integral_congr_ae hae]; simp
  · have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    let r : ℝ := M ^ ((1 : ℝ) / 4)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hM_pos _
    have hr4 : r ^ 4 = M := by
      dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hM]; norm_num
    have hyoung (x : ℝ) : |x| ≤ (3 / 4 : ℝ) * r + (1 / (4 * r ^ 3)) * x ^ 4 := by
      have hsq : 0 ≤ (|x| - r) ^ 2 * (|x| ^ 2 + 2 * r * |x| + 3 * r ^ 2) :=
        mul_nonneg (sq_nonneg _) (by positivity)
      have hexp : (|x| - r) ^ 2 * (|x| ^ 2 + 2 * r * |x| + 3 * r ^ 2) =
          x ^ 4 - 4 * r ^ 3 * |x| + 3 * r ^ 4 := by
        calc (|x| - r) ^ 2 * (|x| ^ 2 + 2 * r * |x| + 3 * r ^ 2)
            = |x| ^ 4 - 4 * r ^ 3 * |x| + 3 * r ^ 4 := by ring
          _ = x ^ 4 - 4 * r ^ 3 * |x| + 3 * r ^ 4 := by rw [abs_pow_four_eq]
      have hlin : 4 * r ^ 3 * |x| ≤ 3 * r ^ 4 + x ^ 4 := by linarith
      calc |x| = (4 * r ^ 3 * |x|) / (4 * r ^ 3) := by field_simp [hr_pos.ne']
        _ ≤ (3 * r ^ 4 + x ^ 4) / (4 * r ^ 3) := div_le_div_of_nonneg_right hlin (by positivity)
        _ = (3 / 4 : ℝ) * r + (1 / (4 * r ^ 3)) * x ^ 4 := by field_simp [hr_pos.ne']
    have hint_le : ∫ ω, |f ω| ∂μ ≤
        ∫ ω, ((3 / 4 : ℝ) * r + (1 / (4 * r ^ 3)) * f ω ^ 4) ∂μ :=
      integral_mono hf1 ((integrable_const ((3 / 4 : ℝ) * r)).add
        (hf4.const_mul (1 / (4 * r ^ 3)))) fun ω ↦ hyoung (f ω)
    rw [integral_add (f := fun _ ↦ (3 / 4 : ℝ) * r) (g := fun ω ↦ (1 / (4 * r ^ 3)) * f ω ^ 4)
        (integrable_const _) (hf4.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hint_le
    have h4' : (1 / (4 * r ^ 3)) * ∫ ω, f ω ^ 4 ∂μ ≤ (1 / 4 : ℝ) * r := by
      calc (1 / (4 * r ^ 3)) * ∫ ω, f ω ^ 4 ∂μ
          ≤ (1 / (4 * r ^ 3)) * M := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = (1 / (4 * r ^ 3)) * r ^ 4 := by rw [hr4]
        _ = (1 / 4 : ℝ) * r := by field_simp [hr_pos.ne']
    linarith

private lemma condExp_linearComb_sq_ae_eq {Ω₀ : Type*} {m m₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} {g₁ g₂ : Ω₀ → ℝ}
    (hg₁ : MemLp g₁ 2 μ) (hg₂ : MemLp g₂ 2 μ) (c₁ c₂ : ℝ) :
    μ[fun ω ↦ (c₁ * g₁ ω + c₂ * g₂ ω) ^ 2 | m] =ᵐ[μ] fun ω ↦
      c₁ ^ 2 * (μ[fun ω' ↦ g₁ ω' ^ 2 | m]) ω +
        c₂ ^ 2 * (μ[fun ω' ↦ g₂ ω' ^ 2 | m]) ω +
        2 * (c₁ * c₂) * (μ[fun ω' ↦ g₁ ω' * g₂ ω' | m]) ω := by
  let q₁ : Ω₀ → ℝ := fun ω ↦ g₁ ω ^ 2
  let q₂ : Ω₀ → ℝ := fun ω ↦ g₂ ω ^ 2
  let q₁₂ : Ω₀ → ℝ := fun ω ↦ g₁ ω * g₂ ω
  have hq₁ : Integrable q₁ μ := hg₁.integrable_sq
  have hq₂ : Integrable q₂ μ := hg₂.integrable_sq
  have hq₁₂ : Integrable q₁₂ μ := hg₁.integrable_mul hg₂
  have hexp : (fun ω ↦ (c₁ * g₁ ω + c₂ * g₂ ω) ^ 2) =
      ((c₁ ^ 2) • q₁ + (c₂ ^ 2) • q₂) + (2 * (c₁ * c₂)) • q₁₂ := by
    ext ω; simp only [q₁, q₂, q₁₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hexp]
  have ha1 := condExp_add ((hq₁.smul (c₁ ^ 2)).add (hq₂.smul (c₂ ^ 2)))
    (hq₁₂.smul (2 * (c₁ * c₂))) m
  have ha2 := condExp_add (hq₁.smul (c₁ ^ 2)) (hq₂.smul (c₂ ^ 2)) m
  have hs1 := condExp_smul (μ := μ) (c₁ ^ 2) q₁ m
  have hs2 := condExp_smul (μ := μ) (c₂ ^ 2) q₂ m
  have hs3 := condExp_smul (μ := μ) (2 * (c₁ * c₂)) q₁₂ m
  filter_upwards [ha1, ha2, hs1, hs2, hs3] with ω h1 h2 h3 h4 h5
  exact h1.trans (by
    simp only [Pi.add_apply]; rw [h2]
    simp only [Pi.add_apply, h3, h4, h5, Pi.smul_apply, smul_eq_mul, q₁, q₂, q₁₂])

/-- **Two-dimensional polygonal Brownian invariance with initial state**:
given an `ℱ n 0`-measurable initial vector `Y₀ n →ᵈ Y₀'` and martingale difference sequences
`d₁, d₂` at clock rate `c n → ∞` with almost-sure conditional variance bound `A / c n`, vanishing
4th-moment bound `B n / c n` (`B n → 0`), predictable quadratic variations converging in
probability to `v₁ t` and `v₂ t`, and predictable cross-variation converging in probability to `0`,
the joint pair `(Y₀ n, (polygonalPath (c n) d₁, polygonalPath (c n) d₂))` converges in distribution
in `(ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ)` to `(fun p ↦ (Y₀' p.1, scaledWienerPath2D v₁ v₂ p.2))` under
`P'.prod (stdWienerInfinitePi.prod stdWienerInfinitePi)`. -/
theorem tendstoInDistribution_initial_and_polygonal_brownian2D
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)}
    {d₁ d₂ : (n : ℕ) → ℕ → Ω n → ℝ}
    {Y₀ : (n : ℕ) → Ω n → ℝ × ℝ} {Y₀' : Ω' → ℝ × ℝ}
    {c B : ℕ → ℝ} {A v₁ v₂ : ℝ}
    (hc_pos : ∀ n, 0 < c n) (hc_top : Tendsto c atTop atTop)
    (hA : 0 ≤ A) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hB_nn : ∀ n, 0 ≤ B n) (hB_lim : Tendsto B atTop (𝓝 0))
    (hY₀_sm : ∀ n, StronglyMeasurable[ℱ n 0] (Y₀ n))
    (hY₀_dist : TendstoInDistribution Y₀ atTop Y₀' P P')
    (hd₁_adapt : ∀ n k, StronglyMeasurable[ℱ n (k + 1)] (d₁ n k))
    (hd₂_adapt : ∀ n k, StronglyMeasurable[ℱ n (k + 1)] (d₂ n k))
    (hd₁_lp : ∀ n k, MemLp (d₁ n k) (4 : ℕ) (P n))
    (hd₂_lp : ∀ n k, MemLp (d₂ n k) (4 : ℕ) (P n))
    (hd₁_zero : ∀ n k, (P n)[d₁ n k | ℱ n k] =ᵐ[P n] 0)
    (hd₂_zero : ∀ n k, (P n)[d₂ n k | ℱ n k] =ᵐ[P n] 0)
    (hd₁_sq_le : ∀ n k, ∀ᵐ ω ∂P n, ((P n)[fun ω' ↦ d₁ n k ω' ^ 2 | ℱ n k]) ω ≤ A / c n)
    (hd₂_sq_le : ∀ n k, ∀ᵐ ω ∂P n, ((P n)[fun ω' ↦ d₂ n k ω' ^ 2 | ℱ n k]) ω ≤ A / c n)
    (hd₁_four : ∀ n k, ∫ ω, d₁ n k ω ^ 4 ∂P n ≤ B n / c n)
    (hd₂_four : ∀ n k, ∫ ω, d₂ n k ω ^ 4 ∂P n ≤ B n / c n)
    (hqv₁ : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |∑ j ∈ Finset.range ⌊c n * (t : ℝ)⌋₊, ((P n)[fun ω' ↦ d₁ n j ω' ^ 2 | ℱ n j]) ω -
          v₁ * (t : ℝ)|}) atTop (𝓝 0))
    (hqv₂ : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |∑ j ∈ Finset.range ⌊c n * (t : ℝ)⌋₊, ((P n)[fun ω' ↦ d₂ n j ω' ^ 2 | ℱ n j]) ω -
          v₂ * (t : ℝ)|}) atTop (𝓝 0))
    (hcross : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |∑ j ∈ Finset.range ⌊c n * (t : ℝ)⌋₊,
          ((P n)[fun ω' ↦ d₁ n j ω' * d₂ n j ω' | ℱ n j]) ω|}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω ↦ (Y₀ n ω,
        (polygonalPath (c n) (fun k ↦ d₁ n k ω)).prodMk
          (polygonalPath (c n) (fun k ↦ d₂ n k ω))))
      atTop
      (fun p : Ω' × ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) ↦
        (Y₀' p.1, scaledWienerPath2D v₁ v₂ p.2))
      P (P'.prod (stdWienerInfinitePi.prod stdWienerInfinitePi)) := by
  let P'' := P'.prod (stdWienerInfinitePi.prod stdWienerInfinitePi)
  let W₁ (n : ℕ) (ω : Ω n) : C(ℝ≥0, ℝ) := polygonalPath (c n) (fun k ↦ d₁ n k ω)
  let W₂ (n : ℕ) (ω : Ω n) : C(ℝ≥0, ℝ) := polygonalPath (c n) (fun k ↦ d₂ n k ω)
  let W (n : ℕ) (ω : Ω n) : C(ℝ≥0, ℝ × ℝ) := (W₁ n ω).prodMk (W₂ n ω)
  let F (n : ℕ) (ω : Ω n) : (ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) := (Y₀ n ω, W n ω)
  let F' (p : Ω' × ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)))) :
      (ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) := (Y₀' p.1, scaledWienerPath2D v₁ v₂ p.2)
  have hW₁_ae (n : ℕ) : AEMeasurable (W₁ n) (P n) :=
    aemeasurable_polygonalPath (c n) fun k ↦
      ((hd₁_adapt n k).mono ((ℱ n).le (k + 1))).aemeasurable
  have hW₂_ae (n : ℕ) : AEMeasurable (W₂ n) (P n) :=
    aemeasurable_polygonalPath (c n) fun k ↦
      ((hd₂_adapt n k).mono ((ℱ n).le (k + 1))).aemeasurable
  have hW_ae (n : ℕ) : AEMeasurable (W n) (P n) := by
    let pairMap : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ × ℝ) := fun p ↦ p.1.prodMk p.2
    have hp_cont : Continuous pairMap :=
      ContinuousMap.continuous_of_continuous_uncurry pairMap <|
        (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
          (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd))
    exact hp_cont.measurable.comp_aemeasurable ((hW₁_ae n).prodMk (hW₂_ae n))
  have hF_ae (n : ℕ) : AEMeasurable (F n) (P n) := (hY₀_dist.forall_aemeasurable n).prodMk (hW_ae n)
  have hF'_ae : AEMeasurable F' P'' :=
    (hY₀_dist.aemeasurable_limit.comp_quasiMeasurePreserving
      measurePreserving_fst.quasiMeasurePreserving).prodMk
      ((measurable_scaledWienerPath2D v₁ v₂).comp measurable_snd).aemeasurable
  -- Step 1: Tightness of `F n` in `(ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ)`.
  have hTight_Y₀ : IsTightMeasureSet (Set.range fun n ↦ (P n).map (Y₀ n)) :=
    (ProbabilityMeasure.tendsto_iff_isTightMeasureSet_and_subseq_tendsto.mp hY₀_dist.tendsto).1
  have hTight_W : IsTightMeasureSet (Set.range fun n ↦ (P n).map (W n)) := by
    refine isTightMeasureSet_continuousMap_nnreal_of_restrict_Icc fun N ↦ ?_
    have hT₁ := isTightMeasureSet_polygonalPath_Icc_of_martingale_diff N hc_pos hc_top hA
      hB_nn hB_lim hd₁_adapt (fun n k _ ↦ hd₁_lp n k) (fun n k _ ↦ hd₁_zero n k)
      (fun n k _ ↦ hd₁_sq_le n k) (fun n k _ ↦ hd₁_four n k)
    have hT₂ := isTightMeasureSet_polygonalPath_Icc_of_martingale_diff N hc_pos hc_top hA
      hB_nn hB_lim hd₂_adapt (fun n k _ ↦ hd₂_lp n k) (fun n k _ ↦ hd₂_zero n k)
      (fun n k _ ↦ hd₂_sq_le n k) (fun n k _ ↦ hd₂_four n k)
    have hTprod := isTightMeasureSet_polygonalPath_prod_Icc
      (fun n ↦ (ContinuousMap.continuous_restrictIccReal N).measurable.comp_aemeasurable (hW₁_ae n))
      (fun n ↦ (ContinuousMap.continuous_restrictIccReal N).measurable.comp_aemeasurable (hW₂_ae n))
      hT₁ hT₂
    let eN := (ContinuousMap.homeomorphIccNNRealReal (E := ℝ × ℝ) N).symm
    have hTeN : IsTightMeasureSet ((fun μ : Measure C(Set.Icc (0 : ℝ) N, ℝ × ℝ) ↦
        μ.map eN) '' Set.range fun n ↦ (P n).map (fun ω ↦
          (polygonalPathIcc N (c n) (fun k ↦ d₁ n k ω)).prodMk
            (polygonalPathIcc N (c n) (fun k ↦ d₂ n k ω)))) := by
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hTprod ⊢
      intro ε hε
      obtain ⟨K, hK, hKS⟩ := hTprod ε hε
      refine ⟨eN '' K, hK.image eN.continuous, ?_⟩
      rintro _ ⟨μ, ⟨n, rfl⟩, rfl⟩
      rw [Measure.map_apply eN.continuous.measurable
          (hK.image eN.continuous).isClosed.measurableSet.compl,
        show eN ⁻¹' (eN '' K)ᶜ = Kᶜ by ext γ; simp]
      exact hKS _ ⟨n, rfl⟩
    refine hTeN.subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    dsimp only
    have hWIcc_ae : AEMeasurable
        (fun ω ↦ (polygonalPathIcc N (c n) (fun k ↦ d₁ n k ω)).prodMk
          (polygonalPathIcc N (c n) (fun k ↦ d₂ n k ω))) (P n) :=
      ((ContinuousMap.continuous_restrictIccReal N).measurable.comp_aemeasurable (hW_ae n)).congr
        (.of_forall fun _ ↦ by ext t <;> rfl)
    rw [AEMeasurable.map_map_of_aemeasurable eN.continuous.measurable.aemeasurable hWIcc_ae,
      AEMeasurable.map_map_of_aemeasurable
        (ContinuousMap.continuous_restrict _).measurable.aemeasurable (hW_ae n)]
    congr 1
  have hTight_F : IsTightMeasureSet (Set.range fun n ↦ (P n).map (F n)) :=
    isTightMeasureSet_range_prod hY₀_dist.forall_aemeasurable hW_ae hTight_Y₀ hTight_W
  -- Step 2: Finite-dimensional convergence for every `I : Finset ℝ≥0` via Lévy's theorem.
  have hfdd : ∀ I : Finset ℝ≥0,
      TendstoInDistribution (fun n ω ↦ (Y₀ n ω, ContinuousMap.evalFinset I (W n ω))) atTop
        (fun p ↦ (Y₀' p.1, ContinuousMap.evalFinset I (scaledWienerPath2D v₁ v₂ p.2))) P P'' := by
    intro I
    let evF (n : ℕ) (ω : Ω n) : (ℝ × ℝ) × (I → ℝ × ℝ) :=
      (Y₀ n ω, ContinuousMap.evalFinset I (W n ω))
    let evF' (p : Ω' × ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)))) :
        (ℝ × ℝ) × (I → ℝ × ℝ) :=
      (Y₀' p.1, ContinuousMap.evalFinset I (scaledWienerPath2D v₁ v₂ p.2))
    have hevF_ae (n : ℕ) : AEMeasurable (evF n) (P n) :=
      (measurable_fst.prodMk ((ContinuousMap.measurable_evalFinset I).comp
        measurable_snd)).comp_aemeasurable (hF_ae n)
    have hevF'_ae : AEMeasurable evF' P'' :=
      (measurable_fst.prodMk ((ContinuousMap.measurable_evalFinset I).comp
        measurable_snd)).comp_aemeasurable hF'_ae
    have heuc_dist : TendstoInDistribution (fun n ↦ toFddEuc I ∘ evF n) atTop
        (toFddEuc I ∘ evF') P P'' := by
      refine TendstoInDistribution.of_tendsto_charFun
        (fun n ↦ (continuous_toFddEuc I).measurable.comp_aemeasurable (hevF_ae n))
        ((continuous_toFddEuc I).measurable.comp_aemeasurable hevF'_ae) fun ξ ↦ ?_
      let u : ℝ × ℝ := (ξ.ofLp (Sum.inl false), ξ.ofLp (Sum.inl true))
      let a₁ : I → ℝ := fun t ↦ ξ.ofLp (Sum.inr (t, false))
      let a₂ : I → ℝ := fun t ↦ ξ.ofLp (Sum.inr (t, true))
      let T_max : ℝ≥0 := I.sup id
      let k (n : ℕ) : ℕ := ⌊c n * (T_max : ℝ)⌋₊
      have hk_le (n : ℕ) (t : I) : ⌊c n * (t.1 : ℝ)⌋₊ ≤ k n :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left
          (NNReal.coe_le_coe.mpr (Finset.le_sup (f := id) t.2)) (hc_pos n).le)
      let w₁ (n j : ℕ) : ℝ := ∑ t : I, if j < ⌊c n * (t.1 : ℝ)⌋₊ then a₁ t else 0
      let w₂ (n j : ℕ) : ℝ := ∑ t : I, if j < ⌊c n * (t.1 : ℝ)⌋₊ then a₂ t else 0
      let ζ (n j : ℕ) (ω : Ω n) : ℝ := w₁ n j * d₁ n j ω + w₂ n j * d₂ n j ω
      let C_a : ℝ := (∑ t : I, |a₁ t|) + (∑ t : I, |a₂ t|)
      have hw_le (b : I → ℝ) (n j : ℕ) :
          |∑ t : I, if j < ⌊c n * (t.1 : ℝ)⌋₊ then b t else 0| ≤ ∑ t : I, |b t| :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun t _ ↦ by
          by_cases h : j < ⌊c n * (t.1 : ℝ)⌋₊ <;> simp [h]
      have hw₁_le (n j : ℕ) : |w₁ n j| ≤ C_a :=
        (hw_le a₁ n j).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      have hw₂_le (n j : ℕ) : |w₂ n j| ≤ C_a :=
        (hw_le a₂ n j).trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      have hζ_lp4 (n j : ℕ) : MemLp (ζ n j) (4 : ℕ) (P n) :=
        ((hd₁_lp n j).const_mul (w₁ n j)).add ((hd₂_lp n j).const_mul (w₂ n j))
      have hζ_mda : IsMartingaleDiffArray ζ ℱ k P := by
        rw [isMartingaleDiffArray_iff]; intro n j _
        have hlp2 : MemLp (ζ n j) 2 (P n) := (hζ_lp4 n j).mono_exponent (by norm_num)
        have hd₁_int : Integrable (d₁ n j) (P n) :=
          ((hd₁_lp n j).mono_exponent (by norm_num)).integrable one_le_two
        have hd₂_int : Integrable (d₂ n j) (P n) :=
          ((hd₂_lp n j).mono_exponent (by norm_num)).integrable one_le_two
        have hadd := condExp_add (hd₁_int.smul (w₁ n j)) (hd₂_int.smul (w₂ n j)) (ℱ n j)
        have hc₁ := condExp_smul (μ := P n) (w₁ n j) (d₁ n j) (ℱ n j)
        have hc₂ := condExp_smul (μ := P n) (w₂ n j) (d₂ n j) (ℱ n j)
        refine ⟨((hd₁_adapt n j).const_mul _).add ((hd₂_adapt n j).const_mul _),
          hlp2, hlp2.integrable one_le_two, ?_⟩
        filter_upwards [hadd, hc₁, hc₂, hd₁_zero n j, hd₂_zero n j] with ω ha hs₁ hs₂ hz₁ hz₂
        change (P n)[(w₁ n j • d₁ n j) + (w₂ n j • d₂ n j) | ℱ n j] ω = 0
        exact ha.trans (by simp [Pi.add_apply, Pi.smul_apply, hs₁, hs₂, hz₁, hz₂])
      let v_quad_real : ℝ :=
        v₁ * ∑ s : I, ∑ t : I, a₁ s * a₁ t * min (s.1 : ℝ) (t.1 : ℝ) +
          v₂ * ∑ s : I, ∑ t : I, a₂ s * a₂ t * min (s.1 : ℝ) (t.1 : ℝ)
      have hv_quad_nn : 0 ≤ v_quad_real := by
        have hp (b : I → ℝ) : 0 ≤ ∑ s : I, ∑ t : I, b s * b t * min (s.1 : ℝ) (t.1 : ℝ) := by
          rw [← variance_gluedWiener_linearComb I b]; exact variance_nonneg _ _
        exact add_nonneg (mul_nonneg hv₁ (hp a₁)) (mul_nonneg hv₂ (hp a₂))
      let v_quad : ℝ≥0 := ⟨v_quad_real, hv_quad_nn⟩
      -- Predictable quadratic variation of `ζ` converges in probability to `v_quad`:
      have hV_prob : ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n ↦ (P n).real {ω | ε ≤ |rowPredictableQuadVar ζ ℱ k P n ω - (v_quad : ℝ)|})
            atTop (𝓝 0) := by
        intro ε hε
        let Q₁ (p : I × I) (n : ℕ) (ω : Ω n) : ℝ := (1 * a₁ p.1 * a₁ p.2) *
          ∑ j ∈ Finset.range ⌊c n * min (p.1.1 : ℝ) (p.2.1 : ℝ)⌋₊,
            ((P n)[fun ω' ↦ d₁ n j ω' ^ 2 | ℱ n j]) ω
        let Q₂ (p : I × I) (n : ℕ) (ω : Ω n) : ℝ := (1 * a₂ p.1 * a₂ p.2) *
          ∑ j ∈ Finset.range ⌊c n * min (p.1.1 : ℝ) (p.2.1 : ℝ)⌋₊,
            ((P n)[fun ω' ↦ d₂ n j ω' ^ 2 | ℱ n j]) ω
        let Q₁₂ (p : I × I) (n : ℕ) (ω : Ω n) : ℝ := (2 * a₁ p.1 * a₂ p.2) *
          ∑ j ∈ Finset.range ⌊c n * min (p.1.1 : ℝ) (p.2.1 : ℝ)⌋₊,
            ((P n)[fun ω' ↦ d₁ n j ω' * d₂ n j ω' | ℱ n j]) ω
        let L₁ (p : I × I) : ℝ := (1 * a₁ p.1 * a₁ p.2) * (v₁ * min (p.1.1 : ℝ) (p.2.1 : ℝ))
        let L₂ (p : I × I) : ℝ := (1 * a₂ p.1 * a₂ p.2) * (v₂ * min (p.1.1 : ℝ) (p.2.1 : ℝ))
        have hQV_ae (n : ℕ) : rowPredictableQuadVar ζ ℱ k P n =ᵐ[P n]
            fun ω ↦ (∑ p ∈ Finset.univ, Q₁ p n ω) + (∑ p ∈ Finset.univ, Q₂ p n ω) +
              (∑ p ∈ Finset.univ, Q₁₂ p n ω) := by
          have hj_ae : ∀ j : Fin (k n),
              (P n)[fun ω' ↦ ζ n j.1 ω' ^ 2 | ℱ n j.1] =ᵐ[P n] fun ω ↦
                (w₁ n j.1) ^ 2 * ((P n)[fun ω' ↦ d₁ n j.1 ω' ^ 2 | ℱ n j.1]) ω +
                  (w₂ n j.1) ^ 2 * ((P n)[fun ω' ↦ d₂ n j.1 ω' ^ 2 | ℱ n j.1]) ω +
                  2 * (w₁ n j.1 * w₂ n j.1) *
                    ((P n)[fun ω' ↦ d₁ n j.1 ω' * d₂ n j.1 ω' | ℱ n j.1]) ω := fun j ↦
            condExp_linearComb_sq_ae_eq ((hd₁_lp n j.1).mono_exponent (by norm_num))
              ((hd₂_lp n j.1).mono_exponent (by norm_num)) (w₁ n j.1) (w₂ n j.1)
          filter_upwards [eventually_all.mpr hj_ae] with ω hω
          rw [rowPredictableQuadVar_def]
          have hsum_eq : ∑ j ∈ Finset.range (k n), ((P n)[fun ω' ↦ ζ n j ω' ^ 2 | ℱ n j]) ω =
              (∑ j ∈ Finset.range (k n),
                1 * (w₁ n j * w₁ n j) * ((P n)[fun ω' ↦ d₁ n j ω' ^ 2 | ℱ n j]) ω) +
              (∑ j ∈ Finset.range (k n),
                1 * (w₂ n j * w₂ n j) * ((P n)[fun ω' ↦ d₂ n j ω' ^ 2 | ℱ n j]) ω) +
              (∑ j ∈ Finset.range (k n),
                2 * (w₁ n j * w₂ n j) *
                  ((P n)[fun ω' ↦ d₁ n j ω' * d₂ n j ω' | ℱ n j]) ω) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [hω ⟨j, Finset.mem_range.mp hj⟩]; ring
          rw [hsum_eq, sum_step_weight_bilin_eq I (hc_pos n).le (hk_le n) 1 a₁ a₁,
            sum_step_weight_bilin_eq I (hc_pos n).le (hk_le n) 1 a₂ a₂,
            sum_step_weight_bilin_eq I (hc_pos n).le (hk_le n) 2 a₁ a₂,
            Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hscaled_tendsto {c_wt : ℝ} {Y_seq : (n : ℕ) → Ω n → ℝ} {y_lim : ℝ}
            (hY : ∀ η : ℝ, 0 < η →
              Tendsto (fun n ↦ (P n).real {ω | η ≤ |Y_seq n ω - y_lim|}) atTop (𝓝 0))
            (η : ℝ) (hη : 0 < η) :
            Tendsto (fun n ↦ (P n).real {ω | η ≤ |c_wt * Y_seq n ω - c_wt * y_lim|})
              atTop (𝓝 0) := by
          by_cases hc0 : c_wt = 0
          · subst hc0
            simp only [zero_mul, sub_self, abs_zero, not_le.mpr hη, Set.ofPred_false,
              measureReal_empty, tendsto_const_nhds]
          · have hc_pos_abs : 0 < |c_wt| := abs_pos.mpr hc0
            refine (hY (η / |c_wt|) (div_pos hη hc_pos_abs)).congr fun n ↦ measureReal_congr
              (.of_forall fun ω ↦ ?_)
            simp only [Set.mem_ofPred_eq, ← mul_sub, abs_mul, div_le_iff₀' hc_pos_abs]
        have hmin_coe (p : I × I) :
            ((min p.1.1 p.2.1 : ℝ≥0) : ℝ) = min (p.1.1 : ℝ) (p.2.1 : ℝ) :=
          NNReal.coe_min p.1.1 p.2.1
        have hQ₁_lim : ∀ p ∈ (Finset.univ : Finset (I × I)), ∀ η : ℝ, 0 < η →
            Tendsto (fun n ↦ (P n).real {ω | η ≤ |Q₁ p n ω - L₁ p|}) atTop (𝓝 0) :=
          fun p _ η hη ↦ hscaled_tendsto
            (fun δ hδ ↦ by simpa [hmin_coe p] using hqv₁ (min p.1.1 p.2.1) δ hδ) η hη
        have hQ₂_lim : ∀ p ∈ (Finset.univ : Finset (I × I)), ∀ η : ℝ, 0 < η →
            Tendsto (fun n ↦ (P n).real {ω | η ≤ |Q₂ p n ω - L₂ p|}) atTop (𝓝 0) :=
          fun p _ η hη ↦ hscaled_tendsto
            (fun δ hδ ↦ by simpa [hmin_coe p] using hqv₂ (min p.1.1 p.2.1) δ hδ) η hη
        have hQ₁₂_lim : ∀ p ∈ (Finset.univ : Finset (I × I)), ∀ η : ℝ, 0 < η →
            Tendsto (fun n ↦ (P n).real {ω | η ≤ |Q₁₂ p n ω - 0|}) atTop (𝓝 0) :=
          fun p _ η hη ↦ by
            simpa only [mul_zero] using hscaled_tendsto (c_wt := 2 * a₁ p.1 * a₂ p.2) (y_lim := 0)
              (fun δ hδ ↦ by simpa [hmin_coe p] using hcross (min p.1.1 p.2.1) δ hδ) η hη
        have ht₁ := tendsto_probReal_finsetSum_abs_sub Finset.univ hQ₁_lim (ε / 3) (by positivity)
        have ht₂ := tendsto_probReal_finsetSum_abs_sub Finset.univ hQ₂_lim (ε / 3) (by positivity)
        have ht₃ := tendsto_probReal_finsetSum_abs_sub Finset.univ hQ₁₂_lim (ε / 3) (by positivity)
        have hv_eq : (v_quad : ℝ) = (∑ p : I × I, L₁ p) + (∑ p : I × I, L₂ p) + 0 := by
          change v_quad_real = (∑ p : I × I, L₁ p) + (∑ p : I × I, L₂ p) + 0
          dsimp only [v_quad_real, L₁, L₂]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum,
            add_zero]
          congr 1 <;> refine Finset.sum_congr rfl fun s _ ↦ ?_
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using (ht₁.add ht₂).add ht₃) (fun _ ↦ ENNReal.toReal_nonneg) fun n ↦ ?_
        have hcongr : (P n).real {ω | ε ≤ |rowPredictableQuadVar ζ ℱ k P n ω - (v_quad : ℝ)|} =
            (P n).real {ω | ε ≤ |((∑ p : I × I, Q₁ p n ω) + (∑ p : I × I, Q₂ p n ω) +
              (∑ p : I × I, Q₁₂ p n ω)) - (v_quad : ℝ)|} :=
          measureReal_congr ((hQV_ae n).mono fun ω hω ↦ by simp [hω])
        rw [hcongr, hv_eq]
        let E₁ : Set (Ω n) := {ω | ε / 3 ≤ |(∑ p : I × I, Q₁ p n ω) - ∑ p : I × I, L₁ p|}
        let E₂ : Set (Ω n) := {ω | ε / 3 ≤ |(∑ p : I × I, Q₂ p n ω) - ∑ p : I × I, L₂ p|}
        let E₃ : Set (Ω n) := {ω | ε / 3 ≤ |∑ p : I × I, Q₁₂ p n ω|}
        have hsub : {ω : Ω n | ε ≤ |((∑ p : I × I, Q₁ p n ω) + (∑ p : I × I, Q₂ p n ω) +
            (∑ p : I × I, Q₁₂ p n ω)) - ((∑ p : I × I, L₁ p) + (∑ p : I × I, L₂ p) + 0)|} ⊆
            (E₁ ∪ E₂) ∪ E₃ := fun ω hω ↦ by
          by_contra hnot
          simp only [E₁, E₂, E₃, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
          simp only [Set.mem_ofPred_eq] at hω
          have h1 := abs_add_le
            (((∑ p : I × I, Q₁ p n ω) - ∑ p : I × I, L₁ p) +
              ((∑ p : I × I, Q₂ p n ω) - ∑ p : I × I, L₂ p))
            (∑ p : I × I, Q₁₂ p n ω)
          have h2 := abs_add_le ((∑ p : I × I, Q₁ p n ω) - ∑ p : I × I, L₁ p)
            ((∑ p : I × I, Q₂ p n ω) - ∑ p : I × I, L₂ p)
          have hid : ((∑ p : I × I, Q₁ p n ω) + (∑ p : I × I, Q₂ p n ω) +
              (∑ p : I × I, Q₁₂ p n ω)) - ((∑ p : I × I, L₁ p) + (∑ p : I × I, L₂ p) + 0) =
              (((∑ p : I × I, Q₁ p n ω) - ∑ p : I × I, L₁ p) +
                ((∑ p : I × I, Q₂ p n ω) - ∑ p : I × I, L₂ p)) +
                (∑ p : I × I, Q₁₂ p n ω) := by ring
          rw [hid] at hω; linarith [hnot.1.1, hnot.1.2, hnot.2]
        have hu1 := measureReal_mono (μ := P n) hsub
        have hu2 := measureReal_union_le (μ := P n) (E₁ ∪ E₂) E₃
        have hu3 := measureReal_union_le (μ := P n) E₁ E₂
        linarith
      -- Fourth-moment sum of `ζ` tends to `0`:
      have hfour_sum : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, ζ n j ω ^ 4 ∂P n)
          atTop (𝓝 0) := by
        have hdom (n : ℕ) : ∑ j ∈ Finset.range (k n), ∫ ω, ζ n j ω ^ 4 ∂P n ≤
            16 * C_a ^ 4 * (T_max : ℝ) * B n := by
          have hj_le (j : ℕ) : ∫ ω, ζ n j ω ^ 4 ∂P n ≤ 16 * C_a ^ 4 * (B n / c n) := by
            have hpt (ω : Ω n) : ζ n j ω ^ 4 ≤
                8 * C_a ^ 4 * d₁ n j ω ^ 4 + 8 * C_a ^ 4 * d₂ n j ω ^ 4 := by
              have h24 (x y : ℝ) : (x + y) ^ 4 ≤ 8 * x ^ 4 + 8 * y ^ 4 := by
                have h1 : 0 ≤ (x - y) ^ 4 := (even_iff_two_dvd.mpr ⟨2, rfl⟩).pow_nonneg _
                nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
              have hw14 : (w₁ n j) ^ 4 ≤ C_a ^ 4 := by
                rw [← abs_pow_four_eq]; exact pow_le_pow_left₀ (abs_nonneg _) (hw₁_le n j) 4
              have hw24 : (w₂ n j) ^ 4 ≤ C_a ^ 4 := by
                rw [← abs_pow_four_eq]; exact pow_le_pow_left₀ (abs_nonneg _) (hw₂_le n j) 4
              have hd1_nn : 0 ≤ d₁ n j ω ^ 4 := by
                rw [show d₁ n j ω ^ 4 = (d₁ n j ω ^ 2) ^ 2 by ring]; exact sq_nonneg _
              have hd2_nn : 0 ≤ d₂ n j ω ^ 4 := by
                rw [show d₂ n j ω ^ 4 = (d₂ n j ω ^ 2) ^ 2 by ring]; exact sq_nonneg _
              calc ζ n j ω ^ 4 ≤ 8 * (w₁ n j * d₁ n j ω) ^ 4 + 8 * (w₂ n j * d₂ n j ω) ^ 4 :=
                    h24 _ _
                _ = 8 * (w₁ n j) ^ 4 * d₁ n j ω ^ 4 + 8 * (w₂ n j) ^ 4 * d₂ n j ω ^ 4 := by ring
                _ ≤ 8 * C_a ^ 4 * d₁ n j ω ^ 4 + 8 * C_a ^ 4 * d₂ n j ω ^ 4 :=
                    add_le_add (mul_le_mul_of_nonneg_right (by linarith) hd1_nn)
                      (mul_le_mul_of_nonneg_right (by linarith) hd2_nn)
            have hζ4_int := integrable_pow_four (hζ_lp4 n j)
            have hd₁4_int := integrable_pow_four (hd₁_lp n j)
            have hd₂4_int := integrable_pow_four (hd₂_lp n j)
            have hint : ∫ ω, ζ n j ω ^ 4 ∂P n ≤
                ∫ ω, (8 * C_a ^ 4 * d₁ n j ω ^ 4 + 8 * C_a ^ 4 * d₂ n j ω ^ 4) ∂P n :=
              integral_mono hζ4_int ((hd₁4_int.const_mul _).add (hd₂4_int.const_mul _)) hpt
            rw [integral_add (f := fun ω ↦ 8 * C_a ^ 4 * d₁ n j ω ^ 4)
                (g := fun ω ↦ 8 * C_a ^ 4 * d₂ n j ω ^ 4)
                (hd₁4_int.const_mul _) (hd₂4_int.const_mul _),
              integral_const_mul, integral_const_mul] at hint
            have h1 := hd₁_four n j; have h2 := hd₂_four n j
            have hCa4 : 0 ≤ C_a ^ 4 := by positivity
            nlinarith
          have hk_div : (k n : ℝ) * (B n / c n) ≤ (T_max : ℝ) * B n := by
            have hfl : (k n : ℝ) ≤ c n * (T_max : ℝ) :=
              Nat.floor_le (mul_nonneg (hc_pos n).le T_max.coe_nonneg)
            calc (k n : ℝ) * (B n / c n)
                ≤ (c n * (T_max : ℝ)) * (B n / c n) :=
                  mul_le_mul_of_nonneg_right hfl (div_nonneg (hB_nn n) (hc_pos n).le)
              _ = (T_max : ℝ) * B n := by field_simp [(hc_pos n).ne']
          calc ∑ j ∈ Finset.range (k n), ∫ ω, ζ n j ω ^ 4 ∂P n
              ≤ ∑ _ ∈ Finset.range (k n), 16 * C_a ^ 4 * (B n / c n) :=
                Finset.sum_le_sum fun j _ ↦ hj_le j
            _ = 16 * C_a ^ 4 * ((k n : ℝ) * (B n / c n)) := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            _ ≤ 16 * C_a ^ 4 * ((T_max : ℝ) * B n) :=
                mul_le_mul_of_nonneg_left hk_div (by positivity)
            _ = 16 * C_a ^ 4 * (T_max : ℝ) * B n := by ring
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hB_lim.const_mul (16 * C_a ^ 4 * (T_max : ℝ)))
          (fun n ↦ Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ by
            rw [show ζ n j ω ^ 4 = (ζ n j ω ^ 2) ^ 2 by ring]; exact sq_nonneg _)
          hdom
      have hclt := tendsto_integral_exp_initial_add_martingale_sum_of_fourth_moment
        (v := v_quad) hζ_mda hV_prob (fun n j _ ↦ hζ_lp4 n j) hfour_sum hY₀_sm hY₀_dist u
      -- Fractional-step remainder between `polygonalPath` and discrete sum vanishes in `L¹`:
      have hrem_zero :
          Tendsto (fun n ↦
            (∫ ω, Complex.exp (Complex.I * ↑(⟪toFddEuc I (evF n ω), ξ⟫)) ∂P n) -
              ∫ ω, Complex.exp
                (Complex.I * ↑(u.1 * (Y₀ n ω).1 + u.2 * (Y₀ n ω).2 +
                  ∑ j ∈ Finset.range (k n), ζ n j ω)) ∂P n) atTop (𝓝 0) := by
        have hsum_ζ_eq (n : ℕ) (ω : Ω n) :
            ∑ j ∈ Finset.range (k n), ζ n j ω =
              ∑ t : I, (a₁ t * ∑ j ∈ Finset.range ⌊c n * (t.1 : ℝ)⌋₊, d₁ n j ω +
                a₂ t * ∑ j ∈ Finset.range ⌊c n * (t.1 : ℝ)⌋₊, d₂ n j ω) := by
          have hlin (b : I → ℝ) (x : ℕ → ℝ) (t : I) :
              ∑ j ∈ Finset.range (k n), (if j < ⌊c n * (t.1 : ℝ)⌋₊ then b t * x j else 0) =
                b t * ∑ j ∈ Finset.range ⌊c n * (t.1 : ℝ)⌋₊, x j := by
            rw [← Finset.sum_range_add_sum_Ico _ (hk_le n t), Finset.mul_sum]
            have h1 : ∑ j ∈ Finset.range ⌊c n * (t.1 : ℝ)⌋₊,
                (if j < ⌊c n * (t.1 : ℝ)⌋₊ then b t * x j else 0) =
                ∑ j ∈ Finset.range ⌊c n * (t.1 : ℝ)⌋₊, b t * x j :=
              Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
            have h2 : ∑ j ∈ Finset.Ico ⌊c n * (t.1 : ℝ)⌋₊ (k n),
                (if j < ⌊c n * (t.1 : ℝ)⌋₊ then b t * x j else 0) = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by simp [not_lt.mpr (Finset.mem_Ico.mp hj).1]
            rw [h1, h2, add_zero]
          have hexp_j (j : ℕ) : ζ n j ω =
              ∑ t : I, ((if j < ⌊c n * (t.1 : ℝ)⌋₊ then a₁ t * d₁ n j ω else 0) +
                (if j < ⌊c n * (t.1 : ℝ)⌋₊ then a₂ t * d₂ n j ω else 0)) := by
            dsimp only [ζ, w₁, w₂]; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun t _ ↦ by
              by_cases h : j < ⌊c n * (t.1 : ℝ)⌋₊ <;> simp [h]
          simp_rw [hexp_j]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_add_distrib, hlin a₁ (fun j ↦ d₁ n j ω) t, hlin a₂ (fun j ↦ d₂ n j ω) t]
        have hnorm_le (n : ℕ) :
            ‖(∫ ω, Complex.exp (Complex.I * ↑(⟪toFddEuc I (evF n ω), ξ⟫)) ∂P n) -
              ∫ ω, Complex.exp
                (Complex.I * ↑(u.1 * (Y₀ n ω).1 + u.2 * (Y₀ n ω).2 +
                  ∑ j ∈ Finset.range (k n), ζ n j ω)) ∂P n‖ ≤
              C_a * (B n / c n) ^ ((1 : ℝ) / 4) := by
          have hint1 : Integrable
              (fun ω ↦ Complex.exp (Complex.I * ↑(⟪toFddEuc I (evF n ω), ξ⟫))) (P n) := by
            have hc1 : Continuous fun z : (ℝ × ℝ) × (I → ℝ × ℝ) ↦
                Complex.exp (Complex.I * ↑(⟪toFddEuc I z, ξ⟫)) :=
              Complex.continuous_exp.comp (continuous_const.mul
                (Complex.continuous_ofReal.comp ((continuous_toFddEuc I).inner continuous_const)))
            exact Integrable.of_bound (hc1.aestronglyMeasurable.comp_aemeasurable (hevF_ae n)) 1
              (.of_forall fun _ ↦ by rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
          have hint2 : Integrable
              (fun ω ↦ Complex.exp (Complex.I * ↑(u.1 * (Y₀ n ω).1 + u.2 * (Y₀ n ω).2 +
                ∑ j ∈ Finset.range (k n), ζ n j ω))) (P n) := by
            have hS_sm : StronglyMeasurable (fun ω ↦ ∑ j ∈ Finset.range (k n), ζ n j ω) :=
              Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
                hζ_mda.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)
            have hc2 : Continuous fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ)) :=
              Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
            have hae := hc2.aestronglyMeasurable.comp_aemeasurable
              (((by fun_prop : Continuous fun y : ℝ × ℝ ↦ u.1 * y.1 + u.2 * y.2).measurable
                |>.comp_aemeasurable (hY₀_dist.forall_aemeasurable n)).add hS_sm.aemeasurable)
            exact Integrable.of_bound hae 1 (.of_forall fun _ ↦ by
              rw [mul_comm, Complex.norm_exp_ofReal_mul_I])
          rw [← integral_sub hint1 hint2]
          have hpt (ω : Ω n) :
              ‖Complex.exp (Complex.I * ↑(⟪toFddEuc I (evF n ω), ξ⟫)) -
                Complex.exp (Complex.I * ↑(u.1 * (Y₀ n ω).1 + u.2 * (Y₀ n ω).2 +
                  ∑ j ∈ Finset.range (k n), ζ n j ω))‖ ≤
              ∑ t : I, (|a₁ t| * |d₁ n ⌊c n * (t.1 : ℝ)⌋₊ ω| +
                |a₂ t| * |d₂ n ⌊c n * (t.1 : ℝ)⌋₊ ω|) := by
            refine (norm_exp_I_sub_le_abs _ _).trans ?_
            rw [inner_toFddEuc I (evF n ω) ξ, hsum_ζ_eq n ω]
            have hcancel :
                (ξ.ofLp (Sum.inl false) * (evF n ω).1.1 +
                  ξ.ofLp (Sum.inl true) * (evF n ω).1.2 +
                  ∑ t : I, (ξ.ofLp (Sum.inr (t, false)) * ((evF n ω).2 t).1 +
                    ξ.ofLp (Sum.inr (t, true)) * ((evF n ω).2 t).2)) -
                (u.1 * (Y₀ n ω).1 + u.2 * (Y₀ n ω).2 +
                  ∑ t : I, (a₁ t * ∑ j ∈ Finset.range ⌊c n * (t.1 : ℝ)⌋₊, d₁ n j ω +
                    a₂ t * ∑ j ∈ Finset.range ⌊c n * (t.1 : ℝ)⌋₊, d₂ n j ω)) =
                ∑ t : I, (a₁ t * (W₁ n ω t.1 - ∑ j ∈ Finset.range ⌊c n * (t.1 : ℝ)⌋₊, d₁ n j ω) +
                  a₂ t * (W₂ n ω t.1 - ∑ j ∈ Finset.range ⌊c n * (t.1 : ℝ)⌋₊, d₂ n j ω)) := by
              dsimp only [evF, u, a₁, a₂, W]
              simp only [ContinuousMap.evalFinset_apply, ContinuousMap.prod_eval]
              rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hcancel]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
            refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
            have hr1 := norm_polygonalPath_sub_sum_le (hc_pos n).le (fun j ↦ d₁ n j ω) t.1
            have hr2 := norm_polygonalPath_sub_sum_le (hc_pos n).le (fun j ↦ d₂ n j ω) t.1
            simp only [Real.norm_eq_abs] at hr1 hr2
            exact add_le_add (mul_le_mul_of_nonneg_left hr1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hr2 (abs_nonneg _))
          have hterm_int (t : I) : Integrable
              (fun ω ↦ |a₁ t| * |d₁ n ⌊c n * (t.1 : ℝ)⌋₊ ω| +
                |a₂ t| * |d₂ n ⌊c n * (t.1 : ℝ)⌋₊ ω|) (P n) :=
            ((((hd₁_lp n _).mono_exponent (by norm_num)).integrable le_rfl).abs.const_mul _).add
              ((((hd₂_lp n _).mono_exponent (by norm_num)).integrable le_rfl).abs.const_mul _)
          calc ‖∫ ω, (Complex.exp (Complex.I * ↑(⟪toFddEuc I (evF n ω), ξ⟫)) -
                  Complex.exp (Complex.I * ↑(u.1 * (Y₀ n ω).1 + u.2 * (Y₀ n ω).2 +
                    ∑ j ∈ Finset.range (k n), ζ n j ω))) ∂P n‖
              ≤ ∫ ω, ‖Complex.exp (Complex.I * ↑(⟪toFddEuc I (evF n ω), ξ⟫)) -
                  Complex.exp (Complex.I * ↑(u.1 * (Y₀ n ω).1 + u.2 * (Y₀ n ω).2 +
                    ∑ j ∈ Finset.range (k n), ζ n j ω))‖ ∂P n :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ ω, ∑ t : I, (|a₁ t| * |d₁ n ⌊c n * (t.1 : ℝ)⌋₊ ω| +
                  |a₂ t| * |d₂ n ⌊c n * (t.1 : ℝ)⌋₊ ω|) ∂P n :=
                integral_mono (hint1.sub hint2).norm
                  (integrable_finsetSum _ fun t _ ↦ hterm_int t) hpt
            _ = ∑ t : I, (|a₁ t| * ∫ ω, |d₁ n ⌊c n * (t.1 : ℝ)⌋₊ ω| ∂P n +
                  |a₂ t| * ∫ ω, |d₂ n ⌊c n * (t.1 : ℝ)⌋₊ ω| ∂P n) := by
                rw [integral_finsetSum Finset.univ fun t _ ↦ hterm_int t]
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                rw [integral_add
                  (f := fun ω ↦ |a₁ t| * |d₁ n ⌊c n * (t.1 : ℝ)⌋₊ ω|)
                  (g := fun ω ↦ |a₂ t| * |d₂ n ⌊c n * (t.1 : ℝ)⌋₊ ω|)
                  ((((hd₁_lp n _).mono_exponent (by norm_num)).integrable le_rfl).abs.const_mul _)
                  ((((hd₂_lp n _).mono_exponent (by norm_num)).integrable le_rfl).abs.const_mul _),
                  integral_const_mul, integral_const_mul]
            _ ≤ ∑ t : I, (|a₁ t| * (B n / c n) ^ ((1 : ℝ) / 4) +
                  |a₂ t| * (B n / c n) ^ ((1 : ℝ) / 4)) :=
                Finset.sum_le_sum fun t _ ↦ add_le_add
                  (mul_le_mul_of_nonneg_left
                    (integral_abs_le_of_pow_four (hd₁_lp n _)
                      (div_nonneg (hB_nn n) (hc_pos n).le) (hd₁_four n _)) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left
                    (integral_abs_le_of_pow_four (hd₂_lp n _)
                      (div_nonneg (hB_nn n) (hc_pos n).le) (hd₂_four n _)) (abs_nonneg _))
            _ = C_a * (B n / c n) ^ ((1 : ℝ) / 4) := by
                dsimp only [C_a]
                rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, add_mul]
        have hBc_lim : Tendsto (fun n ↦ B n / c n) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using hB_lim.mul (tendsto_inv_atTop_zero.comp hc_top)
        have hrpow_lim : Tendsto (fun n ↦ C_a * (B n / c n) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
          have hr : Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4)) (𝓝 0) (𝓝 0) := by
            simpa using (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).tendsto 0
          simpa using (hr.comp hBc_lim).const_mul C_a
        exact squeeze_zero_norm hnorm_le hrpow_lim
      have hsum_lim := hrem_zero.add hclt
      rw [zero_add] at hsum_lim
      have hcf_n (n : ℕ) : charFun ((P n).map (toFddEuc I ∘ evF n)) ξ =
          ∫ ω, Complex.exp (Complex.I * ↑(⟪toFddEuc I (evF n ω), ξ⟫)) ∂P n := by
        rw [charFun_apply, integral_map
          ((continuous_toFddEuc I).measurable.comp_aemeasurable (hevF_ae n)) (by fun_prop)]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only [Function.comp_apply]; rw [mul_comm _ Complex.I]
      have hcf_lim : charFun (P''.map (toFddEuc I ∘ evF')) ξ =
          (∫ ω', Complex.exp (Complex.I * ↑(u.1 * (Y₀' ω').1 + u.2 * (Y₀' ω').2)) ∂P') *
            Complex.exp (-(v_quad : ℂ) / 2) := by
        rw [charFun_apply, integral_map
          ((continuous_toFddEuc I).measurable.comp_aemeasurable hevF'_ae) (by fun_prop)]
        have heq_int :
            (∫ p, Complex.exp (↑(⟪(toFddEuc I ∘ evF') p, ξ⟫) * Complex.I) ∂P'') =
              ∫ p, Complex.exp (Complex.I * ↑(u.1 * (Y₀' p.1).1 + u.2 * (Y₀' p.1).2 +
                ∑ t : I, (a₁ t * (scaledWienerPath2D v₁ v₂ p.2 t.1).1 +
                  a₂ t * (scaledWienerPath2D v₁ v₂ p.2 t.1).2))) ∂P'' := by
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          dsimp only [Function.comp_apply]; rw [mul_comm _ Complex.I]; congr 3
          simpa only [evF', u, a₁, a₂, ContinuousMap.evalFinset_apply] using
            inner_toFddEuc I (evF' p) ξ
        rw [heq_int, integral_exp_limit_fdd hv₁ hv₂ I u a₁ a₂]; rfl
      rw [hcf_lim]
      exact hsum_lim.congr fun n ↦ by rw [sub_add_cancel, hcf_n n]
    have hback := heuc_dist.continuous_comp (continuous_ofFddEuc I)
    convert hback using 1 <;> [ext n ω; ext p] <;> rfl
  -- Step 3: Combine tightness and finite-dimensional uniqueness via Prokhorov subsequence lemma.
  refine tendstoInDistribution_of_isTightMeasureSet_of_subseq hF_ae hF'_ae hTight_F
    fun φ ν hφ hν ↦ eq_of_forall_finset_map_initial_and_evalFinset_eq fun I ↦ ?_
  let projI : (ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) → (ℝ × ℝ) × (I → ℝ × ℝ) :=
    fun p ↦ (p.1, ContinuousMap.evalFinset I p.2)
  have hprojI_cont : Continuous projI :=
    continuous_fst.prodMk ((ContinuousMap.continuous_evalFinset I).comp continuous_snd)
  have hprojI_meas : Measurable projI := hprojI_cont.measurable
  have hsub_ν := ((ProbabilityMeasure.continuous_map hprojI_cont).tendsto ν).comp hν
  have hsub_lim := (hfdd I).tendsto.comp hφ.tendsto_atTop
  have hsub_ν' : Tendsto
      (fun m ↦ ((P (φ m)).map
        (fun ω ↦ (Y₀ (φ m) ω, ContinuousMap.evalFinset I (W (φ m) ω)))).toProbabilityMeasure)
      atTop (𝓝 (ν.map projI)) := by
    refine hsub_ν.congr fun m ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (((P (φ m)).map (F (φ m))).toProbabilityMeasure : Measure _).map projI =
      (P (φ m)).map (projI ∘ F (φ m))
    rw [Measure.coe_toProbabilityMeasure]
    exact AEMeasurable.map_map_of_aemeasurable hprojI_meas.aemeasurable (hF_ae (φ m))
  have heq_pm := congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hsub_ν' hsub_lim)
  change (ν : Measure _).map projI = (P''.map F').map projI
  simpa using heq_pm.trans
    (AEMeasurable.map_map_of_aemeasurable hprojI_meas.aemeasurable hF'_ae).symm

/-- **Two-dimensional Duhamel pushforward for martingale differences (general initial law)**:
pushing `tendstoInDistribution_initial_and_polygonal_brownian2D` forward along the continuous map
`ouDuhamelMap2D α₁ α₂` yields convergence in distribution in `C(ℝ≥0, ℝ × ℝ)` to
`fun p ↦ ouDuhamelMap2D α₁ α₂ (Y₀' p.1, scaledWienerPath2D v₁ v₂ p.2)`. -/
theorem tendstoInDistribution_ouDuhamelMap2D_of_initial_and_martingale_diff
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {d₁ d₂ : (n : ℕ) → ℕ → Ω n → ℝ}
    {Y₀ : (n : ℕ) → Ω n → ℝ × ℝ} {Y₀' : Ω' → ℝ × ℝ} {c B : ℕ → ℝ} {α₁ α₂ A v₁ v₂ : ℝ}
    (hc_pos : ∀ n, 0 < c n) (hc_top : Tendsto c atTop atTop)
    (hA : 0 ≤ A) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hB_nn : ∀ n, 0 ≤ B n) (hB_lim : Tendsto B atTop (𝓝 0))
    (hY₀_sm : ∀ n, StronglyMeasurable[ℱ n 0] (Y₀ n))
    (hY₀_dist : TendstoInDistribution Y₀ atTop Y₀' P P')
    (hd₁_adapt : ∀ n k, StronglyMeasurable[ℱ n (k + 1)] (d₁ n k))
    (hd₂_adapt : ∀ n k, StronglyMeasurable[ℱ n (k + 1)] (d₂ n k))
    (hd₁_lp : ∀ n k, MemLp (d₁ n k) (4 : ℕ) (P n))
    (hd₂_lp : ∀ n k, MemLp (d₂ n k) (4 : ℕ) (P n))
    (hd₁_zero : ∀ n k, (P n)[d₁ n k | ℱ n k] =ᵐ[P n] 0)
    (hd₂_zero : ∀ n k, (P n)[d₂ n k | ℱ n k] =ᵐ[P n] 0)
    (hd₁_sq_le : ∀ n k, ∀ᵐ ω ∂P n, ((P n)[fun ω' ↦ d₁ n k ω' ^ 2 | ℱ n k]) ω ≤ A / c n)
    (hd₂_sq_le : ∀ n k, ∀ᵐ ω ∂P n, ((P n)[fun ω' ↦ d₂ n k ω' ^ 2 | ℱ n k]) ω ≤ A / c n)
    (hd₁_four : ∀ n k, ∫ ω, d₁ n k ω ^ 4 ∂P n ≤ B n / c n)
    (hd₂_four : ∀ n k, ∫ ω, d₂ n k ω ^ 4 ∂P n ≤ B n / c n)
    (hqv₁ : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |∑ j ∈ Finset.range ⌊c n * (t : ℝ)⌋₊, ((P n)[fun ω' ↦ d₁ n j ω' ^ 2 | ℱ n j]) ω -
          v₁ * (t : ℝ)|}) atTop (𝓝 0))
    (hqv₂ : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |∑ j ∈ Finset.range ⌊c n * (t : ℝ)⌋₊, ((P n)[fun ω' ↦ d₂ n j ω' ^ 2 | ℱ n j]) ω -
          v₂ * (t : ℝ)|}) atTop (𝓝 0))
    (hcross : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |∑ j ∈ Finset.range ⌊c n * (t : ℝ)⌋₊,
          ((P n)[fun ω' ↦ d₁ n j ω' * d₂ n j ω' | ℱ n j]) ω|}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω ↦ ouDuhamelMap2D α₁ α₂ (Y₀ n ω,
        (polygonalPath (c n) (fun k ↦ d₁ n k ω)).prodMk
          (polygonalPath (c n) (fun k ↦ d₂ n k ω))))
      atTop
      (fun p : Ω' × ((ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ))) ↦
        ouDuhamelMap2D α₁ α₂ (Y₀' p.1, scaledWienerPath2D v₁ v₂ p.2))
      P (P'.prod (stdWienerInfinitePi.prod stdWienerInfinitePi)) :=
  (tendstoInDistribution_initial_and_polygonal_brownian2D hc_pos hc_top hA hv₁ hv₂ hB_nn hB_lim
    hY₀_sm hY₀_dist hd₁_adapt hd₂_adapt hd₁_lp hd₂_lp hd₁_zero hd₂_zero hd₁_sq_le hd₂_sq_le
    hd₁_four hd₂_four hqv₁ hqv₂ hcross).continuous_comp (continuous_ouDuhamelMap2D α₁ α₂)

/-- **Two-dimensional stationary Ornstein–Uhlenbeck Duhamel limit for martingale differences**:
when `Y₀ n` converges in distribution to the stationary Gaussian product measure
`gaussianReal 0 (v₁ / (2 α₁)) ⊗ gaussianReal 0 (v₂ / (2 α₂))`, the Duhamel pushforward of the
polygonal martingale pair converges in distribution in `C(ℝ≥0, ℝ × ℝ)` to
`stationaryIndependentOU2D α₁ α₂ v₁ v₂` under `stationaryOU2DMeasure α₁ α₂ v₁ v₂`. -/
theorem tendstoInDistribution_ouDuhamelMap2D_of_martingale_diff
    {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {d₁ d₂ : (n : ℕ) → ℕ → Ω n → ℝ}
    {Y₀ : (n : ℕ) → Ω n → ℝ × ℝ} {c B : ℕ → ℝ} {α₁ α₂ A v₁ v₂ : ℝ}
    (hc_pos : ∀ n, 0 < c n) (hc_top : Tendsto c atTop atTop)
    (hA : 0 ≤ A) (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (hB_nn : ∀ n, 0 ≤ B n) (hB_lim : Tendsto B atTop (𝓝 0))
    (hY₀_sm : ∀ n, StronglyMeasurable[ℱ n 0] (Y₀ n))
    (hY₀_dist : TendstoInDistribution Y₀ atTop id P
      ((gaussianReal 0 (Real.toNNReal (v₁ / (2 * α₁)))).prod
        (gaussianReal 0 (Real.toNNReal (v₂ / (2 * α₂))))))
    (hd₁_adapt : ∀ n k, StronglyMeasurable[ℱ n (k + 1)] (d₁ n k))
    (hd₂_adapt : ∀ n k, StronglyMeasurable[ℱ n (k + 1)] (d₂ n k))
    (hd₁_lp : ∀ n k, MemLp (d₁ n k) (4 : ℕ) (P n))
    (hd₂_lp : ∀ n k, MemLp (d₂ n k) (4 : ℕ) (P n))
    (hd₁_zero : ∀ n k, (P n)[d₁ n k | ℱ n k] =ᵐ[P n] 0)
    (hd₂_zero : ∀ n k, (P n)[d₂ n k | ℱ n k] =ᵐ[P n] 0)
    (hd₁_sq_le : ∀ n k, ∀ᵐ ω ∂P n, ((P n)[fun ω' ↦ d₁ n k ω' ^ 2 | ℱ n k]) ω ≤ A / c n)
    (hd₂_sq_le : ∀ n k, ∀ᵐ ω ∂P n, ((P n)[fun ω' ↦ d₂ n k ω' ^ 2 | ℱ n k]) ω ≤ A / c n)
    (hd₁_four : ∀ n k, ∫ ω, d₁ n k ω ^ 4 ∂P n ≤ B n / c n)
    (hd₂_four : ∀ n k, ∫ ω, d₂ n k ω ^ 4 ∂P n ≤ B n / c n)
    (hqv₁ : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |∑ j ∈ Finset.range ⌊c n * (t : ℝ)⌋₊, ((P n)[fun ω' ↦ d₁ n j ω' ^ 2 | ℱ n j]) ω -
          v₁ * (t : ℝ)|}) atTop (𝓝 0))
    (hqv₂ : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |∑ j ∈ Finset.range ⌊c n * (t : ℝ)⌋₊, ((P n)[fun ω' ↦ d₂ n j ω' ^ 2 | ℱ n j]) ω -
          v₂ * (t : ℝ)|}) atTop (𝓝 0))
    (hcross : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤
        |∑ j ∈ Finset.range ⌊c n * (t : ℝ)⌋₊,
          ((P n)[fun ω' ↦ d₁ n j ω' * d₂ n j ω' | ℱ n j]) ω|}) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω ↦ ouDuhamelMap2D α₁ α₂ (Y₀ n ω,
        (polygonalPath (c n) (fun k ↦ d₁ n k ω)).prodMk
          (polygonalPath (c n) (fun k ↦ d₂ n k ω))))
      atTop
      (stationaryIndependentOU2D α₁ α₂ v₁ v₂)
      P (stationaryOU2DMeasure α₁ α₂ v₁ v₂) :=
  tendstoInDistribution_ouDuhamelMap2D_of_initial_and_martingale_diff
    (α₁ := α₁) (α₂ := α₂) hc_pos hc_top hA hv₁ hv₂ hB_nn hB_lim hY₀_sm hY₀_dist
    hd₁_adapt hd₂_adapt hd₁_lp hd₂_lp hd₁_zero hd₂_zero hd₁_sq_le hd₂_sq_le hd₁_four hd₂_four
    hqv₁ hqv₂ hcross

end PolygonalBrownianInvariance2D

end ProbabilityTheory
