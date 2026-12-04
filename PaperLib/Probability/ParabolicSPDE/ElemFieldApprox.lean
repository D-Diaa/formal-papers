module

public import PaperLib.Probability.ParabolicSPDE.PredictableField
public import PaperLib.Probability.ParabolicSPDE.StochasticHalfKernel

import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.MeasureTheory.Function.Lp.Convolution

/-!
# Elementary Predictable Approximation, Dyadic Refinement, and Stochastic Kernel Identities

This module completes the `L^p(ℓ²)` approximation of stopped Bessel-lifted noise fields by bounded
adapted `spatialElemField`s, establishes dyadic grid refinement invariance for `cylElemIntegrand`
and `cylElemIntegral`, and proves exact Fourier duality and `L¹`-Lipschitz time-continuity
identities for `stochasticHalfKernel`.

## Main Results
1. `exists_spatialElemField_approx_stopped_besselPotential`: full `L^p(ℓ²)` approximation of
   stopped `G_δ σ` by bounded adapted `spatialElemField`s on dyadic grids.
2. `cylElemIntegrand_dyadic_refine`, `cylElemIntegral_dyadic_refine`: invariance under dyadic
   refinement and mode padding.
3. `besselDualityKernel_conv_heatKernel_two_sub_laplacian_stoch`,
   `besselDualityKernel_one_conv_heatKernel_two_sub_laplacian_stoch`: exact stochastic duality
   identities relating `R_δ ⋆ (K_u ⋆ (2 ψ - Δ ψ))` and `N_u`.
4. `exists_integral_abs_stochasticHalfKernel_sub_time_le`: `L¹`-Lipschitz continuity in time of
   `u ↦ stochasticHalfKernel d u` on `[ε, ∞)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Topology TauCeti
open scoped Real ENNReal NNReal Convolution Laplacian FourierTransform

namespace ProbabilityTheory

/-! ### Section 1: `L^p(ℓ²)` elementary predictable approximation of stopped `G_δ σ` -/

section StoppedElemApprox

variable {d : ℕ} {Ω : Type*}

/-- Mode-tail `L^p(ℓ²)` convergence to zero as the mode cutoff `K → ∞`. -/
private lemma tendsto_mode_tail_lintegral [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} {p : ℝ} (hp : 2 ≤ p)
    {F : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_joint : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 k q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hF_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, (∑' k : ℕ, ‖F r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P < ⊤) :
    Tendsto (fun K : ℕ => ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, (∑' k : ℕ, ‖F r ω (k + K) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P)
      atTop (𝓝 0) := by
  have hp2_pos : 0 < p / 2 := by linarith
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let μ := (P.prod μT).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hmp : MeasurePreserving
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => (z.1.2, (z.1.1, z.2)))
      μ (μT.prod (P.prod volume)) := by
    have h1 := (Measure.measurePreserving_swap (μ := P) (ν := μT)).prod
      (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin d))))
    have h2 := measurePreserving_prodAssoc (μa := μT) (μb := P)
      (μc := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    exact h2.comp h1
  have hqm : QuasiMeasurePreserving
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => (z.1.2, (z.1.1, z.2)))
      μ (nnvolume.prod (P.prod volume)) :=
    hmp.quasiMeasurePreserving.mono Measure.AbsolutelyContinuous.rfl
      (Measure.prod_mono Measure.restrict_le_self le_rfl).absolutelyContinuous
  have hFk_am (k : ℕ) : AEMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => ‖F z.1.2 z.1.1 k z.2‖ₑ ^ (2 : ℝ)) μ :=
    ((hF_joint k).comp_quasiMeasurePreserving hqm).eNorm.pow_const 2
  have htail_am (K : ℕ) : AEMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
        (∑' k : ℕ, ‖F z.1.2 z.1.1 (k + K) z.2‖ₑ ^ (2 : ℝ)) ^ (p / 2)) μ :=
    (AEMeasurable.tsum fun k => hFk_am (k + K)).pow_const (p / 2)
  have hB_am : AEMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
        (∑' k : ℕ, ‖F z.1.2 z.1.1 k z.2‖ₑ ^ (2 : ℝ)) ^ (p / 2)) μ := by
    simpa only [add_zero] using htail_am 0
  have hB_fin : ∫⁻ z, (∑' k : ℕ, ‖F z.1.2 z.1.1 k z.2‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂μ ≠ ⊤ := by
    rw [lintegral_prod _ hB_am, lintegral_prod _ hB_am.lintegral_prod_right']
    exact hF_fin.ne
  have hB_lt : ∀ᵐ z ∂μ, (∑' k : ℕ, ‖F z.1.2 z.1.1 k z.2‖ₑ ^ (2 : ℝ)) ^ (p / 2) < ⊤ :=
    ae_lt_top' hB_am hB_fin
  have htail_bd (K : ℕ) :
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
        (∑' k : ℕ, ‖F z.1.2 z.1.1 (k + K) z.2‖ₑ ^ (2 : ℝ)) ^ (p / 2)) ≤ᵐ[μ]
      (fun z => (∑' k : ℕ, ‖F z.1.2 z.1.1 k z.2‖ₑ ^ (2 : ℝ)) ^ (p / 2)) := .of_forall fun z =>
    ENNReal.rpow_le_rpow
      (tsum_comp_le_tsum_of_injective (add_left_injective K)
        (fun k => ‖F z.1.2 z.1.1 k z.2‖ₑ ^ (2 : ℝ)))
      hp2_pos.le
  have htail_lim : ∀ᵐ z ∂μ,
      Tendsto (fun K : ℕ => (∑' k : ℕ, ‖F z.1.2 z.1.1 (k + K) z.2‖ₑ ^ (2 : ℝ)) ^ (p / 2))
        atTop (𝓝 0) := by
    filter_upwards [hB_lt] with z hz
    set f : ℕ → ℝ≥0∞ := fun k => ‖F z.1.2 z.1.1 k z.2‖ₑ ^ (2 : ℝ)
    have hsum_ne : (∑' k : ℕ, f k) ≠ ⊤ :=
      ((ENNReal.rpow_lt_top_iff_of_pos hp2_pos).mp hz).ne
    have htend_sum : Tendsto (fun K : ℕ => ∑' k : ℕ, f (k + K)) atTop (𝓝 0) := by
      have hrange : Tendsto (Finset.range : ℕ → Finset ℕ) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun s =>
          ⟨s.sup id + 1, fun n hn x hx =>
            Finset.mem_range.mpr
              (lt_of_le_of_lt (Finset.le_sup (f := id) hx) (Nat.lt_of_succ_le hn))⟩
      have hcompl := (ENNReal.tendsto_tsum_compl_atTop_zero hsum_ne).comp hrange
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcompl
        (fun _ => bot_le) fun K => ?_
      have hinj : Function.Injective
          (fun k : ℕ => (⟨k + K, by simp⟩ : {x : ℕ // x ∉ range K})) :=
        fun _ _ h => Nat.add_right_cancel (congrArg Subtype.val h)
      exact tsum_comp_le_tsum_of_injective hinj (fun b : {x : ℕ // x ∉ range K} => f b)
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos hp2_pos] using
      (ENNReal.continuous_rpow_const (y := p / 2)).continuousAt.tendsto.comp htend_sum
  refine (tendsto_lintegral_of_dominated_convergence_ae htail_am htail_bd hB_fin htail_lim).congr
    fun K => ?_
  rw [lintegral_prod _ (htail_am K), lintegral_prod _ (htail_am K).lintegral_prod_right']

/-- Pull back joint `AEStronglyMeasurable` across the swap `(ω, r, x) ↦ (r, ω, x)`. -/
private lemma aestronglyMeasurable_swap_qmp {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} {G : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => G q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume))) :
    AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => G z.1.2 z.1.1 z.2)
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume) := by
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  have hmp : MeasurePreserving
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => (z.1.2, (z.1.1, z.2)))
      ((P.prod μT).prod volume) (μT.prod (P.prod volume)) :=
    (measurePreserving_prodAssoc (μa := μT) (μb := P)
      (μc := (volume : Measure (EuclideanSpace ℝ (Fin d))))).comp
      ((Measure.measurePreserving_swap (μ := P) (ν := μT)).prod
        (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin d)))))
  exact hG.comp_quasiMeasurePreserving (hmp.quasiMeasurePreserving.mono
    Measure.AbsolutelyContinuous.rfl
    (Measure.prod_mono Measure.restrict_le_self le_rfl).absolutelyContinuous)

/-- Operator `enorm` of scalar multiplication `lsmul ℝ ℝ` on `ℝ` is at most `1`. -/
private lemma enorm_lsmul_le_one : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound
    (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)) zero_le_one fun x : ℝ => ?_)
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ) x)
    (norm_nonneg x) fun y : ℝ => by
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul, le_rfl]

/-- Additivity of triple `lintegral` over `P × nnvolume.restrict (Ioc 0 T) × volume`. -/
private lemma lintegral_triple_add {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : ℝ≥0}
    {f g : Ω → ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : AEMeasurable (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => f z.1.1 z.1.2 z.2)
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume))
    (hg : AEMeasurable (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => g z.1.1 z.1.2 z.2)
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume)) :
    (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, (f ω r x + g ω r x) ∂volume ∂nnvolume ∂P) =
      (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, f ω r x ∂volume ∂nnvolume ∂P) +
        (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, g ω r x ∂volume ∂nnvolume ∂P) := by
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let μ := (P.prod μT).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hfg : AEMeasurable (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      f z.1.1 z.1.2 z.2 + g z.1.1 z.1.2 z.2) μ := hf.add hg
  rw [← lintegral_prod _ hfg.lintegral_prod_right', ← lintegral_prod _ hfg,
    ← lintegral_prod _ hf.lintegral_prod_right', ← lintegral_prod _ hf,
    ← lintegral_prod _ hg.lintegral_prod_right', ← lintegral_prod _ hg]
  exact lintegral_add_left' hf _

/-- Finite-sum additivity of triple `lintegral` over `P × nnvolume.restrict (Ioc 0 T) × volume`. -/
private lemma lintegral_triple_finset_sum {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : ℝ≥0}
    (s : Finset ℕ)
    {f : ℕ → Ω → ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : ∀ k ∈ s, AEMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => f k z.1.1 z.1.2 z.2)
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume)) :
    (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, (∑ k ∈ s, f k ω r x) ∂volume ∂nnvolume ∂P) =
      ∑ k ∈ s, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, f k ω r x ∂volume ∂nnvolume ∂P := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    rw [lintegral_triple_add (hf a (Finset.mem_cons_self a s))
        (Finset.aemeasurable_fun_sum s fun k hk => hf k (Finset.mem_cons_of_mem hk)),
      ih (fun k hk => hf k (Finset.mem_cons_of_mem hk))]

/-- Joint `AEStronglyMeasurable` of `shiftedTimeAvg` on `(P × μT) × volume`. -/
private lemma aestronglyMeasurable_shiftedTimeAvg_prod {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} (m : ℕ)
    {H : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => H z.1.2 z.1.1 z.2)
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume)) :
    AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
        shiftedTimeAvg T m (fun s => H s z.1.1 z.2) z.1.2)
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume) := by
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let μ := (P.prod μT).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hmp : MeasurePreserving
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => ((z.1.1, z.2), z.1.2))
      μ ((P.prod volume).prod μT) :=
    (Measure.measurePreserving_swap (μ := μT) (ν := P.prod volume)).comp
      ((measurePreserving_prodAssoc (μa := μT) (μb := P)
        (μc := (volume : Measure (EuclideanSpace ℝ (Fin d))))).comp
        ((Measure.measurePreserving_swap (μ := P) (ν := μT)).prod
          (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin d))))))
  have hmp_inv : MeasurePreserving
      (fun z : (Ω × EuclideanSpace ℝ (Fin d)) × ℝ≥0 => ((z.1.1, z.2), z.1.2))
      ((P.prod volume).prod μT) μ :=
    ((Measure.measurePreserving_swap (μ := μT) (ν := P)).prod
      (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ (Fin d))))).comp
      ((measurePreserving_prodAssoc (μa := μT) (μb := P)
        (μc := (volume : Measure (EuclideanSpace ℝ (Fin d))))).symm.comp
        (Measure.measurePreserving_swap (μ := P.prod volume) (ν := μT)))
  have hH_re : AEStronglyMeasurable
      (fun z : (Ω × EuclideanSpace ℝ (Fin d)) × ℝ≥0 => H z.2 z.1.1 z.1.2)
      ((P.prod volume).prod μT) := hH.comp_measurePreserving hmp_inv
  have heq : (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
        shiftedTimeAvg T m (fun s => H s z.1.1 z.2) z.1.2) =
      fun z => ∑ j ∈ range (2 ^ m - 1),
        ((fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => z.1.2) ⁻¹'
          Set.Ioc (dyadicTimeGrid T m (j + 1)) (dyadicTimeGrid T m (j + 2))).indicator
          (fun z => ((2 : ℝ) ^ m / (T : ℝ)) *
            ∫ s in Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1)),
              H s z.1.1 z.2 ∂nnvolume) z := by
    ext z; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hz : z.1.2 ∈ Set.Ioc (dyadicTimeGrid T m (j + 1)) (dyadicTimeGrid T m (j + 2))
    · have hz' : z ∈ (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => z.1.2) ⁻¹'
          Set.Ioc (dyadicTimeGrid T m (j + 1)) (dyadicTimeGrid T m (j + 2)) := hz
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
    · have hz' : z ∉ (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => z.1.2) ⁻¹'
          Set.Ioc (dyadicTimeGrid T m (j + 1)) (dyadicTimeGrid T m (j + 2)) := hz
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum _ fun j hj => ?_
  have hj_lt : j < 2 ^ m - 1 := Finset.mem_range.mp hj
  refine (AEStronglyMeasurable.const_mul ?_ _).indicator
    (measurableSet_Ioc.preimage (measurable_snd.comp measurable_fst))
  have hj_sub : Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1)) ⊆ Set.Ioc (0 : ℝ≥0) T :=
    Set.Ioc_subset_Ioc zero_le (dyadicTimeGrid_le_T T m (by omega))
  have hqm_j : QuasiMeasurePreserving
      (id : (Ω × EuclideanSpace ℝ (Fin d)) × ℝ≥0 → (Ω × EuclideanSpace ℝ (Fin d)) × ℝ≥0)
      ((P.prod volume).prod
        (nnvolume.restrict (Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1)))))
      ((P.prod volume).prod μT) :=
    (QuasiMeasurePreserving.id _).mono
      (Measure.prod_mono le_rfl (Measure.restrict_mono hj_sub le_rfl)).absolutelyContinuous
      Measure.AbsolutelyContinuous.rfl
  have hint_j := (hH_re.comp_quasiMeasurePreserving hqm_j).integral_prod_right'
  exact hint_j.comp_fst.comp_measurePreserving hmp

/-- Strict finite-range sum inequality in `ℝ≥0∞` for `K ≠ 0`. -/
private lemma finset_sum_range_lt_of_lt {K : ℕ} (hK : K ≠ 0) {f : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (hf : ∀ k < K, f k < c) :
    ∑ k ∈ range K, f k < ∑ _k ∈ range K, c := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  induction K' with
  | zero => simpa using hf 0 (Nat.zero_lt_succ 0)
  | succ n ih =>
    rw [Finset.sum_range_succ (n := n + 1), Finset.sum_range_succ (n := n + 1)]
    exact ENNReal.add_lt_add (ih (Nat.succ_ne_zero n) fun k hk => hf k (Nat.lt_succ_of_lt hk))
      (hf (n + 1) (Nat.lt_succ_self (n + 1)))

/-- Four-step triangle inequality for `‖·‖ₑ ^ p` (`p > 0`). -/
private lemma enorm_sub_rpow_four_le {p : ℝ} (hp : 0 < p) (a b c d e : ℝ) :
    ‖a - e‖ₑ ^ p ≤ ENNReal.ofReal ((4 : ℝ) ^ p) *
      ((‖a - b‖ₑ ^ p + ‖b - c‖ₑ ^ p) + (‖c - d‖ₑ ^ p + ‖d - e‖ₑ ^ p)) := by
  have h1 := enorm_sub_rpow_le_two_rpow hp.le (a - c) (e - c)
  have h2 := enorm_sub_rpow_le_two_rpow hp.le (a - b) (c - b)
  have h3 := enorm_sub_rpow_le_two_rpow hp.le (c - d) (e - d)
  rw [show (a - c) - (e - c) = a - e by ring, ← eNorm_neg (e - c), neg_sub] at h1
  rw [show (a - b) - (c - b) = a - c by ring, ← eNorm_neg (c - b), neg_sub] at h2
  rw [show (c - d) - (e - d) = c - e by ring, ← eNorm_neg (e - d), neg_sub] at h3
  have h4eq : ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal ((2 : ℝ) ^ p) =
      ENNReal.ofReal ((4 : ℝ) ^ p) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    norm_num
  calc ‖a - e‖ₑ ^ p
      ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
          (ENNReal.ofReal ((2 : ℝ) ^ p) * (‖a - b‖ₑ ^ p + ‖b - c‖ₑ ^ p) +
            ENNReal.ofReal ((2 : ℝ) ^ p) * (‖c - d‖ₑ ^ p + ‖d - e‖ₑ ^ p)) :=
        h1.trans (mul_le_mul_right (add_le_add h2 h3) _)
    _ = ENNReal.ofReal ((4 : ℝ) ^ p) *
          ((‖a - b‖ₑ ^ p + ‖b - c‖ₑ ^ p) + (‖c - d‖ₑ ^ p + ‖d - e‖ₑ ^ p)) := by
        rw [← mul_add, ← mul_assoc, h4eq]

/-- Young `L^p` contraction for spatial heat-kernel convolution. -/
private lemma lintegral_heatKernel_conv_rpow_le {ε p : ℝ} (hε : 0 < ε) (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEStronglyMeasurable f volume) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖(heatKernel ε ⋆ f) x‖ₑ ^ p ∂volume ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖f x‖ₑ ^ p ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hqtoReal : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hK1 : eLpNorm (heatKernel ε : EuclideanSpace ℝ (Fin d) → ℝ) 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm (integrable_heatKernel hε).aestronglyMeasurable]
    have hnn : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ heatKernel ε x :=
      fun x => (heatKernel_pos hε x).le
    have heq : (fun x : EuclideanSpace ℝ (Fin d) => ‖heatKernel ε x‖ₑ) =
        fun x => ENNReal.ofReal (heatKernel ε x) :=
      funext fun x => Real.eNorm_eq_ofReal (hnn x)
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel hε) (.of_forall hnn),
      integral_heatKernel hε, ENNReal.ofReal_one]
  have hy : eLpNorm (heatKernel ε ⋆ f) q volume ≤ eLpNorm f q volume := by
    refine (MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_heatKernel hε).aestronglyMeasurable hf hq1).trans ?_
    rw [hK1, mul_one]
    exact mul_le_of_le_one_left' enorm_lsmul_le_one
  have hm : AEStronglyMeasurable (heatKernel ε ⋆ f) volume :=
    (integrable_heatKernel hε).aestronglyMeasurable.convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) hf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hf, hqtoReal] at hy
  have hpow := ENNReal.rpow_le_rpow hy hp0.le
  simpa only [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] using hpow

/-- Pairwise disjointness of consecutive half-open intervals `(u j, u (j + 1)]` for monotone `u`. -/
private lemma disjoint_Ioc_monotone {u : ℕ → ℝ≥0} (hu : Monotone u) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Set.Ioc (u i) (u (i + 1))) (Set.Ioc (u j) (u (j + 1))) := by
  rw [Set.disjoint_left]
  intro r hri hrj
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · have : u (i + 1) ≤ u j := hu hlt
    exact not_lt_of_ge (hri.2.trans this) hrj.1
  · have : u (j + 1) ≤ u i := hu hgt
    exact not_lt_of_ge (hrj.2.trans this) hri.1

/-- Pointwise identity for clamping the coefficients of a `spatialElemField` to `[-M, M]`. -/
private lemma spatialElemField_clamp_eq {u : ℕ → ℝ≥0} (hu : Monotone u) (N K : ℕ) {h : ℝ}
    (hh : 0 < h) (S : Finset (Fin d → ℤ)) (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (r : ℝ≥0) (ω : Ω) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialElemField u N K h S (fun j ω k α => max (-M) (min M (a j ω k α))) r ω k x =
      max (-M) (min M (spatialElemField u N K h S a r ω k x)) := by
  have hclamp0 : max (-M) (min M (0 : ℝ)) = 0 := by
    rw [min_eq_right hM, max_eq_right (neg_nonpos.mpr hM)]
  by_cases hk : k < K
  · simp only [spatialElemField_eq_cylElemIntegrand, cylElemIntegrand_def, ite_eq_left hk]
    by_cases hj : ∃ j₀ ∈ range N, r ∈ Set.Ioc (u j₀) (u (j₀ + 1))
    · obtain ⟨j₀, hj₀_mem, hrj₀⟩ := hj
      have hsum_t (c : ℕ → ℝ) :
          (∑ j ∈ range N, (Set.Ioc (u j) (u (j + 1))).indicator (fun _ => c j) r) = c j₀ := by
        rw [Finset.sum_eq_single j₀]
        · exact Set.indicator_of_mem hrj₀ _
        · intro j _ hne
          exact Set.indicator_of_notMem
            (Set.disjoint_right.mp (disjoint_Ioc_monotone hu hne) hrj₀) _
        · intro h; exact absurd hj₀_mem h
      rw [hsum_t, hsum_t]
      by_cases hα : ∃ α₀ ∈ S, x ∈ spatialBox h α₀
      · obtain ⟨α₀, hα₀_mem, hxα₀⟩ := hα
        have hsum_x (b : (Fin d → ℤ) → ℝ) :
            (∑ α ∈ S, (spatialBox h α).indicator (fun _ => b α) x) = b α₀ := by
          rw [Finset.sum_eq_single α₀]
          · exact Set.indicator_of_mem hxα₀ _
          · intro α _ hne
            exact Set.indicator_of_notMem
              (Set.disjoint_right.mp (pairwise_disjoint_spatialBox hh hne) hxα₀) _
          · intro h; exact absurd hα₀_mem h
        rw [hsum_x, hsum_x]
      · have hα' : ∀ α ∈ S, x ∉ spatialBox h α := by simpa only [not_exists, not_and] using hα
        rw [Finset.sum_eq_zero fun α hαm => Set.indicator_of_notMem (hα' α hαm) _,
          Finset.sum_eq_zero fun α hαm => Set.indicator_of_notMem (hα' α hαm) _, hclamp0]
    · have hj' : ∀ j ∈ range N, r ∉ Set.Ioc (u j) (u (j + 1)) := by
        simpa only [not_exists, not_and] using hj
      rw [Finset.sum_eq_zero fun j hjm => Set.indicator_of_notMem (hj' j hjm) _,
        Finset.sum_eq_zero fun j hjm => Set.indicator_of_notMem (hj' j hjm) _, hclamp0]
  · simp only [spatialElemField_of_ge _ _ _ _ _ _ _ _ (not_lt.mp hk), hclamp0]

/-- Pointwise bound `|clamp_M(y) - y| ≤ |y|` for `M ≥ 0`. -/
private lemma abs_clamp_sub_le {M y : ℝ} (hM : 0 ≤ M) :
    |max (-M) (min M y) - y| ≤ |y| := by
  rcases le_total y (-M) with h1 | h1
  · rw [min_eq_right (h1.trans (by linarith)), max_eq_left h1, abs_of_nonneg (by linarith),
      abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total y M with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonneg (by linarith)]
      linarith

/-- `L^p` convergence of clamped `spatialElemField`s to the unclamped field as the clamp bound
`M → ∞`. -/
private lemma tendsto_spatialElemField_clamp_prod {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℝ≥0} {p : ℝ} (hp1 : 1 ≤ p)
    {u : ℕ → ℝ≥0} (hu : Monotone u) (N K : ℕ) {h : ℝ} (hh : 0 < h) (S : Finset (Fin d → ℤ))
    (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ)
    (ha_sm : ∀ j < N, ∀ k < K, ∀ α ∈ S, StronglyMeasurable (fun ω => a j ω k α))
    (k : ℕ)
    (hH_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖spatialElemField u N K h S a r ω k x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤) :
    Tendsto (fun M : ℕ => ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x,
      ‖spatialElemField u N K h S
          (fun j ω k α => max (-(M : ℝ)) (min (M : ℝ) (a j ω k α))) r ω k x -
        spatialElemField u N K h S a r ω k x‖ₑ ^ p ∂volume ∂nnvolume ∂P) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let μ := (P.prod μT).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))
  let H_raw : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun r ω x => spatialElemField u N K h S a r ω k x
  let H_cl : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun M r ω x =>
    spatialElemField u N K h S (fun j ω k α => max (-(M : ℝ)) (min (M : ℝ) (a j ω k α))) r ω k x
  have hraw_sm : AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => H_raw z.1.2 z.1.1 z.2) μ :=
    aestronglyMeasurable_swap_qmp (T := T)
      (spatialElemField_joint_stronglyMeasurable ha_sm k).aestronglyMeasurable
  have hcl_sm (M : ℕ) : AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => H_cl M z.1.2 z.1.1 z.2) μ := by
    have hcl_a : ∀ j < N, ∀ k' < K, ∀ α ∈ S, StronglyMeasurable
        (fun ω => max (-(M : ℝ)) (min (M : ℝ) (a j ω k' α))) := fun j hj k' hk' α hα =>
      stronglyMeasurable_const.sup (stronglyMeasurable_const.inf (ha_sm j hj k' hk' α hα))
    exact aestronglyMeasurable_swap_qmp (T := T)
      (spatialElemField_joint_stronglyMeasurable
        (u := u) (N := N) (K := K) (h := h) (S := S) hcl_a k).aestronglyMeasurable
  have hF_am (M : ℕ) : AEMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
        ‖H_cl M z.1.2 z.1.1 z.2 - H_raw z.1.2 z.1.1 z.2‖ₑ ^ p) μ :=
    ((hcl_sm M).sub hraw_sm).eNorm.pow_const p
  have hB_fin : ∫⁻ z, ‖H_raw z.1.2 z.1.1 z.2‖ₑ ^ p ∂μ ≠ ⊤ := by
    have hB_am := hraw_sm.eNorm.pow_const p
    rw [lintegral_prod _ hB_am, lintegral_prod _ hB_am.lintegral_prod_right']
    exact hH_fin.ne
  have hF_bd (M : ℕ) :
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
        ‖H_cl M z.1.2 z.1.1 z.2 - H_raw z.1.2 z.1.1 z.2‖ₑ ^ p) ≤ᵐ[μ]
      (fun z => ‖H_raw z.1.2 z.1.1 z.2‖ₑ ^ p) := .of_forall fun z => by
    refine ENNReal.rpow_le_rpow ?_ hp0.le
    have hcl_eq : H_cl M z.1.2 z.1.1 z.2 =
        max (-(M : ℝ)) (min (M : ℝ) (H_raw z.1.2 z.1.1 z.2)) :=
      spatialElemField_clamp_eq hu N K hh S a (Nat.cast_nonneg M) z.1.2 z.1.1 k z.2
    rw [hcl_eq, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_clamp_sub_le (Nat.cast_nonneg M))
  have hF_lim : ∀ᵐ z ∂μ,
      Tendsto (fun M : ℕ => ‖H_cl M z.1.2 z.1.1 z.2 - H_raw z.1.2 z.1.1 z.2‖ₑ ^ p) atTop (𝓝 0) :=
    .of_forall fun z => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil |H_raw z.1.2 z.1.1 z.2|)] with M hM
      have hcl_eq : H_cl M z.1.2 z.1.1 z.2 =
          max (-(M : ℝ)) (min (M : ℝ) (H_raw z.1.2 z.1.1 z.2)) :=
        spatialElemField_clamp_eq hu N K hh S a (Nat.cast_nonneg M) z.1.2 z.1.1 k z.2
      have habs : |H_raw z.1.2 z.1.1 z.2| ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hM)
      rw [abs_le] at habs
      rw [hcl_eq, min_eq_right habs.2, max_eq_right habs.1, sub_self, eNorm_zero,
        ENNReal.zero_rpow_of_pos hp0]
  refine (tendsto_lintegral_of_dominated_convergence_ae hF_am hF_bd hB_fin hF_lim).congr fun M => ?_
  rw [lintegral_prod _ (hF_am M), lintegral_prod _ (hF_am M).lintegral_prod_right']

/-- Finite-index simultaneous smallness for a family of `ℝ≥0∞`-valued sequences tending to `0`. -/
private lemma exists_forall_mem_range_lt_of_tendsto {K : ℕ} {f : ℕ → ℕ → ℝ≥0∞}
    (hf : ∀ k < K, Tendsto (f k) atTop (𝓝 0)) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ N : ℕ, ∀ k < K, f k N < η := by
  have hex : ∀ k ∈ range K, ∃ N : ℕ, ∀ n ≥ N, f k n < η := fun k hk =>
    ((hf k (Finset.mem_range.mp hk)).eventually (gt_mem_nhds hη)).exists_forall_of_atTop
  choose Ns hNs using hex
  refine ⟨(range K).sup fun k => if hk : k ∈ range K then Ns k hk else 0, fun k hk => ?_⟩
  have hkm : k ∈ range K := Finset.mem_range.mpr hk
  have hle : Ns k hkm ≤ (range K).sup fun j => if hj : j ∈ range K then Ns j hj else 0 := by
    have := Finset.le_sup (f := fun j => if hj : j ∈ range K then Ns j hj else 0) hkm
    simpa only [dite_eq_left hkm] using this
  exact hNs k hkm _ hle

/-- Joint measurability, section measurability, and finite `L^p` energy for each stopped mode
of `besselPotentialOp δ (σ r ω k)`. -/
private lemma stopped_besselPotential_props {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ} {T : ℝ≥0} {p δ : ℝ} (hp : 2 ≤ p)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    {σ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_joint : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => besselPotentialOp δ (σ q.1 q.2.1 k) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hG_sec : ∀ r ω k, AEStronglyMeasurable (besselPotentialOp δ (σ r ω k)) volume)
    (hG_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω),
      ∫⁻ x, (∑' k : ℕ, ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P < ⊤)
    (k : ℕ) :
    let F : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ := fun r ω x =>
      (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator (fun r => besselPotentialOp δ (σ r ω k) x) r
    AEStronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
        (nnvolume.prod (P.prod volume)) ∧
      (∀ r ω, AEStronglyMeasurable (F r ω) volume) ∧
      ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
        ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤ := by
  intro F
  have hp0 : 0 < p := by linarith
  have hτ_meas : Measurable τ := measurable_of_Iic fun c => by
    have hset : τ ⁻¹' Set.Iic c = {ω | (τ ω : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, WithTop.coe_le_coe]
    rw [hset]; exact ℱ.le c _ (hτ c)
  have hF_joint : AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2)
      (nnvolume.prod (P.prod volume)) := by
    have hset : MeasurableSet
        {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.1 ∈ Set.Ioc (0 : ℝ≥0) (τ q.2.1)} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst (hτ_meas.comp (measurable_fst.comp measurable_snd)))
    have heq : (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => F q.1 q.2.1 q.2.2) =
        {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.1 ∈ Set.Ioc (0 : ℝ≥0) (τ q.2.1)}.indicator
          (fun q => besselPotentialOp δ (σ q.1 q.2.1 k) q.2.2) := by
      ext q
      by_cases hq : q.1 ∈ Set.Ioc (0 : ℝ≥0) (τ q.2.1)
      · have hq' : q ∈
            {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.1 ∈ Set.Ioc (0 : ℝ≥0) (τ q.2.1)} := hq
        simp only [F, Set.indicator_of_mem hq, Set.indicator_of_mem hq']
      · have hq' : q ∉
            {q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) | q.1 ∈ Set.Ioc (0 : ℝ≥0) (τ q.2.1)} := hq
        simp only [F, Set.indicator_of_notMem hq, Set.indicator_of_notMem hq']
    rw [heq]; exact (hG_joint k).indicator hset
  have hF_sec (r : ℝ≥0) (ω : Ω) : AEStronglyMeasurable (F r ω) volume := by
    by_cases hr : r ∈ Set.Ioc (0 : ℝ≥0) (τ ω)
    · simpa only [F, Set.indicator_of_mem hr] using hG_sec r ω k
    · simpa only [F, Set.indicator_of_notMem hr] using aestronglyMeasurable_const
  refine ⟨hF_joint, hF_sec, lt_of_le_of_lt ?_ hG_fin⟩
  refine lintegral_mono fun ω => ?_
  have hsub : Set.Ioc (0 : ℝ≥0) (τ ω) ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc_right (hτT ω)
  have hr_eq : (∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume ∂nnvolume) =
      ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω),
        ∫⁻ x, ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ p ∂volume ∂nnvolume := by
    have hind : (fun r => ∫⁻ x, ‖F r ω x‖ₑ ^ p ∂volume) =
        (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
          (fun r => ∫⁻ x, ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ p ∂volume) := by
      ext r
      by_cases hr : r ∈ Set.Ioc (0 : ℝ≥0) (τ ω)
      · simp [F, Set.indicator_of_mem hr]
      · simp [F, Set.indicator_of_notMem hr, ENNReal.zero_rpow_of_pos hp0]
    rw [hind, lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left hsub]
  rw [hr_eq]
  refine lintegral_mono fun r => lintegral_mono fun x => ?_
  rw [show ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ p =
      (‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) by
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]]
  exact ENNReal.rpow_le_rpow
    (le_tsum (f := fun j : ℕ => ‖besselPotentialOp δ (σ r ω j) x‖ₑ ^ (2 : ℝ)) k) (by positivity)

/-- Combine a four-step per-mode `L^p` approximation on modes `k < K` with a mode-tail `L^p(ℓ²)`
bound on modes `k ≥ K`. -/
private lemma lintegral_ell2_rpow_sub_lt_of_four_step {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℝ≥0} {p : ℝ} (hp : 2 ≤ p) {K : ℕ} (hK0 : K ≠ 0)
    {δ_step η_tail η : ℝ} (hδs_pos : 0 < δ_step) (hη_tail_pos : 0 < η_tail)
    (hbudget : (2 : ℝ) ^ (p / 2) *
      ((K : ℝ) ^ (p / 2) * ((K : ℝ) * ((4 : ℝ) ^ p * (4 * δ_step))) + η_tail) ≤ η)
    {H_cl H_raw H₃ H₂ H₁ F : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hHcl_mu : ∀ k, AEStronglyMeasurable (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      H_cl z.1.2 z.1.1 k z.2) ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume))
    (hHraw_mu : ∀ k, AEStronglyMeasurable (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      H_raw z.1.2 z.1.1 k z.2) ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume))
    (hH₃_mu : ∀ k < K, AEStronglyMeasurable (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      H₃ z.1.2 z.1.1 k z.2) ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume))
    (hH₂_mu : ∀ k, AEStronglyMeasurable (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      H₂ z.1.2 z.1.1 k z.2) ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume))
    (hH₁_mu : ∀ k, AEStronglyMeasurable (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      H₁ z.1.2 z.1.1 k z.2) ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume))
    (hF_mu : ∀ k, AEStronglyMeasurable (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      F z.1.2 z.1.1 k z.2) ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume))
    (hHcl_zero : ∀ k, K ≤ k → ∀ r ω x, H_cl r ω k x = 0)
    (hraw_eq_H₃ : ∀ᵐ ω ∂P, ∀ k < K, ∀ r x, H_raw r ω k x = H₃ r ω k x)
    (hM : ∀ k < K, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖H_cl r ω k x - H_raw r ω k x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ENNReal.ofReal δ_step)
    (hl : ∀ k < K, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖H₃ r ω k x - H₂ r ω k x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ENNReal.ofReal δ_step)
    (hm : ∀ k < K, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖H₂ r ω k x - H₁ r ω k x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ENNReal.ofReal δ_step)
    (hn₀ : ∀ k < K, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖H₁ r ω k x - F r ω k x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ENNReal.ofReal δ_step)
    (hK_tail : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, (∑' k : ℕ, ‖F r ω (k + K) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P <
        ENNReal.ofReal η_tail) :
    ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x,
      (∑' k : ℕ, ‖H_cl r ω k x - F r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P <
        ENNReal.ofReal η := by
  have hp0 : 0 < p := by linarith
  have hp2 : 1 ≤ p / 2 := by linarith
  have hp2_pos : 0 < p / 2 := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
  have hmode_err (k : ℕ) (hk : k < K) :
      ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
        ∫⁻ x, ‖H_cl r ω k x - F r ω k x‖ₑ ^ p ∂volume ∂nnvolume ∂P <
        ENNReal.ofReal ((4 : ℝ) ^ p * (4 * δ_step)) := by
    have h4sum : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x,
        ((‖H_cl r ω k x - H_raw r ω k x‖ₑ ^ p + ‖H₃ r ω k x - H₂ r ω k x‖ₑ ^ p) +
          (‖H₂ r ω k x - H₁ r ω k x‖ₑ ^ p + ‖H₁ r ω k x - F r ω k x‖ₑ ^ p))
          ∂volume ∂nnvolume ∂P < ENNReal.ofReal (4 * δ_step) := by
      have hm0 := ((hHcl_mu k).sub (hHraw_mu k)).eNorm.pow_const p
      have hm1 := ((hH₃_mu k hk).sub (hH₂_mu k)).eNorm.pow_const p
      have hm2 := ((hH₂_mu k).sub (hH₁_mu k)).eNorm.pow_const p
      have hm3 := ((hH₁_mu k).sub (hF_mu k)).eNorm.pow_const p
      rw [lintegral_triple_add (hm0.add hm1) (hm2.add hm3), lintegral_triple_add hm0 hm1,
        lintegral_triple_add hm2 hm3]
      have heq4 : (ENNReal.ofReal δ_step + ENNReal.ofReal δ_step) +
          (ENNReal.ofReal δ_step + ENNReal.ofReal δ_step) = ENNReal.ofReal (4 * δ_step) := by
        rw [← ENNReal.ofReal_add hδs_pos.le hδs_pos.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      rw [← heq4]
      exact ENNReal.add_lt_add (ENNReal.add_lt_add (hM k hk) (hl k hk))
        (ENNReal.add_lt_add (hm k hk) (hn₀ k hk))
    have hpt_ae : ∀ᵐ ω ∂P, ∀ r x,
        ‖H_cl r ω k x - F r ω k x‖ₑ ^ p ≤ ENNReal.ofReal ((4 : ℝ) ^ p) *
          ((‖H_cl r ω k x - H_raw r ω k x‖ₑ ^ p + ‖H₃ r ω k x - H₂ r ω k x‖ₑ ^ p) +
            (‖H₂ r ω k x - H₁ r ω k x‖ₑ ^ p + ‖H₁ r ω k x - F r ω k x‖ₑ ^ p)) := by
      filter_upwards [hraw_eq_H₃] with ω hω r x
      simpa only [hω k hk r x] using enorm_sub_rpow_four_le hp0
        (H_cl r ω k x) (H_raw r ω k x) (H₂ r ω k x) (H₁ r ω k x) (F r ω k x)
    calc ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
          ∫⁻ x, ‖H_cl r ω k x - F r ω k x‖ₑ ^ p ∂volume ∂nnvolume ∂P
        ≤ ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, ENNReal.ofReal ((4 : ℝ) ^ p) *
            ((‖H_cl r ω k x - H_raw r ω k x‖ₑ ^ p + ‖H₃ r ω k x - H₂ r ω k x‖ₑ ^ p) +
              (‖H₂ r ω k x - H₁ r ω k x‖ₑ ^ p + ‖H₁ r ω k x - F r ω k x‖ₑ ^ p))
            ∂volume ∂nnvolume ∂P :=
          lintegral_mono_ae (hpt_ae.mono fun ω hω =>
            lintegral_mono fun r => lintegral_mono fun x => hω r x)
      _ = ENNReal.ofReal ((4 : ℝ) ^ p) * ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x,
            ((‖H_cl r ω k x - H_raw r ω k x‖ₑ ^ p + ‖H₃ r ω k x - H₂ r ω k x‖ₑ ^ p) +
              (‖H₂ r ω k x - H₁ r ω k x‖ₑ ^ p + ‖H₁ r ω k x - F r ω k x‖ₑ ^ p))
            ∂volume ∂nnvolume ∂P := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ < ENNReal.ofReal ((4 : ℝ) ^ p) * ENNReal.ofReal (4 * δ_step) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
            ENNReal.ofReal_ne_top h4sum
      _ = ENNReal.ofReal ((4 : ℝ) ^ p * (4 * δ_step)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  have hpt_tot (ω : Ω) (r : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
      (∑' k : ℕ, ‖H_cl r ω k x - F r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (p / 2)) *
          (ENNReal.ofReal ((K : ℝ) ^ (p / 2)) *
            (∑ k ∈ range K, ‖H_cl r ω k x - F r ω k x‖ₑ ^ p) +
            (∑' k : ℕ, ‖F r ω (k + K) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)) := by
    rw [← (CompleteLattice.summable
      (f := fun k => ‖H_cl r ω (k + K) x - F r ω (k + K) x‖ₑ ^ (2 : ℝ))).sum_add_tsum_nat_add'
      (f := fun k => ‖H_cl r ω k x - F r ω k x‖ₑ ^ (2 : ℝ))]
    have htail_eq : (∑' k : ℕ, ‖H_cl r ω (k + K) x - F r ω (k + K) x‖ₑ ^ (2 : ℝ)) =
        ∑' k : ℕ, ‖F r ω (k + K) x‖ₑ ^ (2 : ℝ) :=
      tsum_congr fun k => by
        rw [hHcl_zero (k + K) (Nat.le_add_left K k) r ω x, zero_sub, eNorm_neg]
    rw [htail_eq]
    refine (add_rpow_le_two_rpow hp2_pos.le _ _).trans (mul_le_mul_right (add_le_add ?_ le_rfl) _)
    have hfin := finset_sum_rpow_le_card_rpow hp2_pos (range K)
      (fun k => ‖H_cl r ω k x - F r ω k x‖ₑ ^ (2 : ℝ))
    rw [Finset.card_range] at hfin
    refine hfin.trans (mul_le_mul_right (Finset.sum_le_sum fun k _ => ?_) _)
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
  have hsum_fin_eq : (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x,
      (∑ k ∈ range K, ‖H_cl r ω k x - F r ω k x‖ₑ ^ p) ∂volume ∂nnvolume ∂P) =
      ∑ k ∈ range K, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
        ∫⁻ x, ‖H_cl r ω k x - F r ω k x‖ₑ ^ p ∂volume ∂nnvolume ∂P :=
    lintegral_triple_finset_sum (range K) fun k _ =>
      ((hHcl_mu k).sub (hF_mu k)).eNorm.pow_const p
  have hsum_fin_lt : (∑ k ∈ range K, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
        ∫⁻ x, ‖H_cl r ω k x - F r ω k x‖ₑ ^ p ∂volume ∂nnvolume ∂P) <
      ENNReal.ofReal ((K : ℝ) * ((4 : ℝ) ^ p * (4 * δ_step))) := by
    calc ∑ k ∈ range K, ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
          ∫⁻ x, ‖H_cl r ω k x - F r ω k x‖ₑ ^ p ∂volume ∂nnvolume ∂P
        < ∑ _k ∈ range K, ENNReal.ofReal ((4 : ℝ) ^ p * (4 * δ_step)) :=
          finset_sum_range_lt_of_lt hK0 hmode_err
      _ = (K : ℝ≥0∞) * ENNReal.ofReal ((4 : ℝ) ^ p * (4 * δ_step)) := by simp
      _ = ENNReal.ofReal ((K : ℝ) * ((4 : ℝ) ^ p * (4 * δ_step))) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg K)]
  have hpart1 : ENNReal.ofReal ((K : ℝ) ^ (p / 2)) *
      (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x,
        (∑ k ∈ range K, ‖H_cl r ω k x - F r ω k x‖ₑ ^ p) ∂volume ∂nnvolume ∂P) <
      ENNReal.ofReal ((K : ℝ) ^ (p / 2) * ((K : ℝ) * ((4 : ℝ) ^ p * (4 * δ_step)))) := by
    rw [ENNReal.ofReal_mul (by positivity), hsum_fin_eq]
    exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top hsum_fin_lt
  refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r =>
    lintegral_mono fun x => hpt_tot ω r x) ?_
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have ham_fin : AEMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => ENNReal.ofReal ((K : ℝ) ^ (p / 2)) *
        ∑ k ∈ range K, ‖H_cl z.1.2 z.1.1 k z.2 - F z.1.2 z.1.1 k z.2‖ₑ ^ p)
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume) :=
    (Finset.aemeasurable_fun_sum (range K) fun k _ =>
      ((hHcl_mu k).sub (hF_mu k)).eNorm.pow_const p).const_mul _
  have ham_tail : AEMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
        (∑' k : ℕ, ‖F z.1.2 z.1.1 (k + K) z.2‖ₑ ^ (2 : ℝ)) ^ (p / 2))
      ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume) :=
    (AEMeasurable.tsum fun k => (hF_mu (k + K)).eNorm.pow_const 2).pow_const (p / 2)
  rw [lintegral_triple_add ham_fin ham_tail]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal ((2 : ℝ) ^ (p / 2)) *
        (ENNReal.ofReal ((K : ℝ) ^ (p / 2)) *
          (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x,
            (∑ k ∈ range K, ‖H_cl r ω k x - F r ω k x‖ₑ ^ p) ∂volume ∂nnvolume ∂P) +
          (∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x,
            (∑' k : ℕ, ‖F r ω (k + K) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P))
      < ENNReal.ofReal ((2 : ℝ) ^ (p / 2)) *
          (ENNReal.ofReal ((K : ℝ) ^ (p / 2) * ((K : ℝ) * ((4 : ℝ) ^ p * (4 * δ_step)))) +
            ENNReal.ofReal η_tail) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          ENNReal.ofReal_ne_top (ENNReal.add_lt_add hpart1 hK_tail)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (p / 2) *
          ((K : ℝ) ^ (p / 2) * ((K : ℝ) * ((4 : ℝ) ^ p * (4 * δ_step))) + η_tail)) := by
        rw [← ENNReal.ofReal_add (by positivity) hη_tail_pos.le,
          ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hbudget

/-- Pointwise identity matching raw `spatialElemField` with box-averaged `shiftedTimeAvg`. -/
private lemma spatialElemField_eq_box_shiftedTimeAvg {T : ℝ≥0} {m K : ℕ} {h : ℝ}
    {S : Finset (Fin d → ℤ)} {a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ}
    {H₁ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {ω : Ω} {k : ℕ} (hk : k < K) (ha0 : ∀ α, a 0 ω k α = 0)
    (ha_succ : ∀ j' < 2 ^ m - 1, ∀ α ∈ S, a (j' + 1) ω k α =
      ((2 : ℝ) ^ m / (T : ℝ)) * ∫ s in Set.Ioc (dyadicTimeGrid T m j')
        (dyadicTimeGrid T m (j' + 1)), H₁ s ω k (spatialBoxPoint h α) ∂nnvolume)
    (r : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a r ω k x =
      ∑ α ∈ S, (spatialBox h α).indicator (fun _ =>
        shiftedTimeAvg T m (fun s => H₁ s ω k (spatialBoxPoint h α)) r) x := by
  let u := dyadicTimeGrid T m
  have hpos_pow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  simp only [spatialElemField_eq_cylElemIntegrand, cylElemIntegrand_def, ite_eq_left hk]
  have hrew : (∑ j ∈ range (2 ^ m), (Set.Ioc (u j) (u (j + 1))).indicator
      (fun _ => ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a j ω k α) x) r) =
      ∑ j' ∈ range (2 ^ m - 1), (Set.Ioc (u (j' + 1)) (u (j' + 2))).indicator
        (fun _ => ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a (j' + 1) ω k α) x) r := by
    rw [show 2 ^ m = (2 ^ m - 1) + 1 by omega, Finset.sum_range_succ']
    have h0 : (Set.Ioc (u 0) (u 1)).indicator
        (fun _ => ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a 0 ω k α) x) r = 0 := by
      simp [ha0]
    rw [h0, add_zero]; rfl
  rw [hrew]
  have hswap : (∑ j' ∈ range (2 ^ m - 1), (Set.Ioc (u (j' + 1)) (u (j' + 2))).indicator
      (fun _ => ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a (j' + 1) ω k α) x) r) =
      ∑ α ∈ S, (spatialBox h α).indicator (fun _ =>
        ∑ j' ∈ range (2 ^ m - 1), (Set.Ioc (u (j' + 1)) (u (j' + 2))).indicator
          (fun _ => a (j' + 1) ω k α) r) x := by
    trans ∑ j' ∈ range (2 ^ m - 1), ∑ α ∈ S, (Set.Ioc (u (j' + 1)) (u (j' + 2))).indicator
        (fun _ => (spatialBox h α).indicator (fun _ => a (j' + 1) ω k α) x) r
    · refine Finset.sum_congr rfl fun j' _ => ?_
      by_cases hr : r ∈ Set.Ioc (u (j' + 1)) (u (j' + 2)) <;> simp [hr]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases hx : x ∈ spatialBox h α <;> simp [hx]
  rw [hswap]
  refine Finset.sum_congr rfl fun α hα => ?_
  by_cases hx : x ∈ spatialBox h α
  · simp only [Set.indicator_of_mem hx]
    refine Finset.sum_congr rfl fun j' hj' => ?_
    dsimp only [u]
    by_cases hr : r ∈ Set.Ioc (dyadicTimeGrid T m (j' + 1)) (dyadicTimeGrid T m (j' + 2))
    · simp only [Set.indicator_of_mem hr, ha_succ j' (Finset.mem_range.mp hj') α hα]
    · simp only [Set.indicator_of_notMem hr]
  · simp [hx]

/-- Finiteness of the single-mode `L^p` norm of `H_raw` from three-step approximation bounds. -/
private lemma lintegral_raw_lt_top_of_three_step {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {T : ℝ≥0} {p δ_step : ℝ} (hp0 : 0 < p)
    {H_raw H₃ H₂ H₁ F : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₃_mu : AEStronglyMeasurable (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      H₃ z.1.2 z.1.1 z.2) ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume))
    (hH₂_mu : AEStronglyMeasurable (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      H₂ z.1.2 z.1.1 z.2) ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume))
    (hH₁_mu : AEStronglyMeasurable (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      H₁ z.1.2 z.1.1 z.2) ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume))
    (hF_mu : AEStronglyMeasurable (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) =>
      F z.1.2 z.1.1 z.2) ((P.prod (nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T))).prod volume))
    (hraw_eq : ∀ᵐ ω ∂P, ∀ r x, H_raw r ω x = H₃ r ω x)
    (hl : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, ‖H₃ r ω x - H₂ r ω x‖ₑ ^ p
      ∂volume ∂nnvolume ∂P < ENNReal.ofReal δ_step)
    (hm : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, ‖H₂ r ω x - H₁ r ω x‖ₑ ^ p
      ∂volume ∂nnvolume ∂P < ENNReal.ofReal δ_step)
    (hn₀ : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, ‖H₁ r ω x - F r ω x‖ₑ ^ p
      ∂volume ∂nnvolume ∂P < ENNReal.ofReal δ_step)
    (hF_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, ‖F r ω x‖ₑ ^ p
      ∂volume ∂nnvolume ∂P < ⊤) :
    ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x, ‖H_raw r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤ := by
  have hH₃_err : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x,
      ‖H₃ r ω x - F r ω x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤ := by
    have hpt (ω : Ω) (r : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
        ‖H₃ r ω x - F r ω x‖ₑ ^ p ≤ ENNReal.ofReal ((4 : ℝ) ^ p) *
          (‖H₃ r ω x - H₂ r ω x‖ₑ ^ p +
            (‖H₂ r ω x - H₁ r ω x‖ₑ ^ p + ‖H₁ r ω x - F r ω x‖ₑ ^ p)) := by
      simpa only [sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp0, zero_add] using
        enorm_sub_rpow_four_le hp0 (H₃ r ω x) (H₃ r ω x) (H₂ r ω x) (H₁ r ω x) (F r ω x)
    refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r =>
      lintegral_mono fun x => hpt ω r x) ?_
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hm1 := (hH₃_mu.sub hH₂_mu).eNorm.pow_const p
    have hm2 := (hH₂_mu.sub hH₁_mu).eNorm.pow_const p
    have hm3 := (hH₁_mu.sub hF_mu).eNorm.pow_const p
    rw [lintegral_triple_add hm1 (hm2.add hm3), lintegral_triple_add hm2 hm3]
    exact (ENNReal.add_lt_add hl (ENNReal.add_lt_add hm hn₀)).trans
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
        ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩)
  rw [lintegral_congr_ae (hraw_eq.mono fun ω hω =>
    lintegral_congr fun r => lintegral_congr fun x => by rw [hω r x])]
  have hpt (ω : Ω) (r : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
      ‖H₃ r ω x‖ₑ ^ p ≤ ENNReal.ofReal ((2 : ℝ) ^ p) *
        (‖H₃ r ω x - F r ω x‖ₑ ^ p + ‖F r ω x‖ₑ ^ p) := by
    simpa only [sub_neg_eq_add, sub_add_cancel, eNorm_neg] using
      enorm_sub_rpow_le_two_rpow hp0.le (H₃ r ω x - F r ω x) (-F r ω x)
  refine lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r =>
    lintegral_mono fun x => hpt ω r x) ?_
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [lintegral_triple_add ((hH₃_mu.sub hF_mu).eNorm.pow_const p) (hF_mu.eNorm.pow_const p)]
  exact ENNReal.add_lt_top.mpr ⟨hH₃_err, hF_fin⟩

/-- **Full `L^p(ℓ²)` approximation of stopped Bessel-lifted noise by bounded adapted
`spatialElemField`s** on dyadic time grids. -/
theorem exists_spatialElemField_approx_stopped_besselPotential
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : @Measure Ω mΩ}
    {T : ℝ≥0} (hT : 0 < T) {p δ : ℝ} (hp : 2 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hτT : ∀ ω, τ ω ≤ T)
    {β : ℕ → ℝ≥0 → Ω → ℝ} (hβ : IsCylindricalPreBrownian ℱ β P)
    (hβ_cont : ∀ k ω, Continuous (fun r => β k r ω))
    {σ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ≥0 → Ω → ℝ}
    (hI : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      IsCylindricalWienerIntegral ℱ P T β (fun r ω k => ∫ x, σ r ω k x * φ x) (I φ))
    (hσ_loc : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∀ r ≤ T, ∀ ω, ∀ k : ℕ, Integrable (fun x => σ r ω k x * φ x) volume)
    (hG_joint : ∀ k, AEStronglyMeasurable
      (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) => besselPotentialOp δ (σ q.1 q.2.1 k) q.2.2)
      (nnvolume.prod (P.prod volume)))
    (hG_sec : ∀ r ω k, AEStronglyMeasurable (besselPotentialOp δ (σ r ω k)) volume)
    (hG_fin : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) (τ ω),
      ∫⁻ x, (∑' k : ℕ, ‖besselPotentialOp δ (σ r ω k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)
        ∂volume ∂nnvolume ∂P < ⊤)
    (hσ_ae : ∀ᵐ ω ∂P, ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc (0 : ℝ≥0) (τ ω))),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ∀ k : ℕ,
        Integrable (fun y => besselKernel δ (x - y) * σ r ω k y) volume)
    {η : ℝ} (hη : 0 < η) :
    ∃ (m K : ℕ) (h : ℝ) (S : Finset (Fin d → ℤ)) (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ),
      0 < h ∧
      (∀ j k α, StronglyMeasurable[ℱ (dyadicTimeGrid T m j)] (fun ω => a j ω k α)) ∧
      (∃ M : ℝ, ∀ j ω k α, |a j ω k α| ≤ M) ∧
      ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x,
        (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a r ω k x -
          (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator
            (fun r => besselPotentialOp δ (σ r ω k) x) r‖ₑ ^ (2 : ℝ)) ^ (p / 2)
          ∂volume ∂nnvolume ∂P < ENNReal.ofReal η := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hp2_pos : 0 < p / 2 := by linarith
  set F : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun r ω k x =>
    (Set.Ioc (0 : ℝ≥0) (τ ω)).indicator (fun r => besselPotentialOp δ (σ r ω k) x) r
  have hF_prop := fun k => stopped_besselPotential_props hp hτ hτT hG_joint hG_sec hG_fin k
  have hF_fin_all : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, (∑' k : ℕ, ‖F r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr fun ω => ?_) hG_fin
    have hsub : Set.Ioc (0 : ℝ≥0) (τ ω) ⊆ Set.Ioc (0 : ℝ≥0) T :=
      Set.Ioc_subset_Ioc_right (hτT ω)
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun r => ?_
    by_cases hrτ : r ∈ Set.Ioc (0 : ℝ≥0) (τ ω)
    · simp only [Set.indicator_of_mem hrτ, Set.indicator_of_mem (hsub hrτ), F]
    · by_cases hrT : r ∈ Set.Ioc (0 : ℝ≥0) T
      · simp only [Set.indicator_of_mem hrT, Set.indicator_of_notMem hrτ, F, eNorm_zero,
          ENNReal.zero_rpow_of_pos two_pos, tsum_zero, ENNReal.zero_rpow_of_pos hp2_pos,
          lintegral_zero]
      · simp only [Set.indicator_of_notMem hrT, Set.indicator_of_notMem hrτ]
  have htail_lim := tendsto_mode_tail_lintegral hp (fun k => (hF_prop k).1) hF_fin_all
  set η_tail : ℝ := η / (2 * (2 : ℝ) ^ (p / 2))
  have hη_tail_pos : 0 < η_tail := by positivity
  obtain ⟨K, hK_tail⟩ :=
    (htail_lim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη_tail_pos))).exists
  by_cases hK0 : K = 0
  · subst hK0
    refine ⟨0, 0, 1, ∅, fun _ _ _ _ => 0, one_pos, fun _ _ _ => stronglyMeasurable_const,
      ⟨0, fun _ _ _ _ => by simp⟩, ?_⟩
    have hrew : (fun ω => ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x,
        (∑' k : ℕ, ‖spatialElemField (dyadicTimeGrid T 0) (2 ^ 0) 0 1 ∅
          (fun _ _ _ _ => 0) r ω k x - F r ω k x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume) =
        fun ω => ∫⁻ r in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x,
          (∑' k : ℕ, ‖F r ω (k + 0) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume := by
      ext ω; refine lintegral_congr fun r => lintegral_congr fun x => ?_
      congr 1; refine tsum_congr fun k => ?_
      rw [spatialElemField_of_ge _ _ _ _ _ _ _ _ (Nat.zero_le k), zero_sub, eNorm_neg, add_zero]
    rw [hrew]
    refine hK_tail.trans_le (ENNReal.ofReal_le_ofReal ?_)
    have hge1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (p / 2) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (p / 2) := Real.one_le_rpow one_le_two hp2_pos.le
      linarith
    exact div_le_self hη.le hge1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
  set C_K : ℝ := (2 : ℝ) ^ (p / 2) * (K : ℝ) ^ (p / 2) * (4 : ℝ) ^ p
  set δ_step : ℝ := η / (16 * (K : ℝ) * C_K)
  have hδs_pos : 0 < δ_step := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_forall_mem_range_lt_of_tendsto (K := K)
    (fun k _ => tendsto_lintegral_heatKernel_conv_sub_prod hp1 (hF_prop k).1 (hF_prop k).2.1
      (hF_prop k).2.2) (ENNReal.ofReal_pos.mpr hδs_pos)
  set ε : ℝ := 1 / ((n₀ : ℝ) + 1)
  have hε : 0 < ε := by positivity
  set H₁ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun r ω k x => (heatKernel ε ⋆ F r ω k) x
  have hH₁_joint (k : ℕ) :=
    aestronglyMeasurable_heatKernel_conv_joint (P := P) (T := T) ε
      (F := fun r ω x => F r ω k x) (hF_prop k).1
  have hH₁_fin (k : ℕ) : ∫⁻ ω, ∫⁻ r in Set.Ioc (0 : ℝ≥0) T,
      ∫⁻ x, ‖H₁ r ω k x‖ₑ ^ p ∂volume ∂nnvolume ∂P < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun ω => lintegral_mono fun r =>
      lintegral_heatKernel_conv_rpow_le hε hp1 ((hF_prop k).2.1 r ω)) (hF_prop k).2.2
  obtain ⟨m, hm⟩ := exists_forall_mem_range_lt_of_tendsto (K := K)
    (fun k _ => tendsto_lintegral_shiftedTimeAvg_sub_prod hT hp1 (hH₁_joint k) (hH₁_fin k))
    (ENNReal.ofReal_pos.mpr hδs_pos)
  set H₂ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun r ω k x => shiftedTimeAvg T m (fun s => H₁ s ω k x) r
  obtain ⟨l, hl⟩ := exists_forall_mem_range_lt_of_tendsto (K := K)
    (fun k _ => tendsto_lintegral_spatialBox_approx_prod hT hp1 hε m (hF_prop k).1
      (hF_prop k).2.1 (hF_prop k).2.2) (ENNReal.ofReal_pos.mpr hδs_pos)
  set h : ℝ := (2 : ℝ)⁻¹ ^ l
  have hh_pos : 0 < h := by positivity
  set S : Finset (Fin d → ℤ) := spatialBoxGrid d (l + 1) l
  set H₃ : ℝ≥0 → Ω → ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun r ω k x =>
    ∑ α ∈ S, (spatialBox h α).indicator (fun _ => H₂ r ω k (spatialBoxPoint h α)) x
  let u := dyadicTimeGrid T m
  have hg_ex (j' : ℕ) (hj' : j' < 2 ^ m - 1) (k : ℕ) (α : Fin d → ℤ) :
      ∃ g : Ω → ℝ, StronglyMeasurable[ℱ (u (j' + 1))] g ∧
        g =ᵐ[P] fun ω => ∫ s in Set.Ioc (u j') (u (j' + 1)),
          ∫ y, F s ω k y * heatKernel ε (spatialBoxPoint h α - y) ∂volume ∂nnvolume :=
    exists_stronglyMeasurable_ae_eq_setIntegral_besselPotential_mul_heatKernel hT
      (dyadicTimeGrid_monotone T m (Nat.le_succ j'))
      (dyadicTimeGrid_le_T T m (by omega)) hp hδ0 hδ1 hε hτ hτT hβ hβ_cont hI hσ_loc
      hG_joint hG_sec hG_fin hσ_ae k (spatialBoxPoint h α)
  choose g hg_sm hg_ae using hg_ex
  set a_raw : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ := fun j ω k α =>
    if h1 : 1 ≤ j ∧ j < 2 ^ m ∧ k < K ∧ α ∈ S then
      ((2 : ℝ) ^ m / (T : ℝ)) * g (j - 1) (by omega) k α ω
    else 0
  have ha_raw_sm (j k : ℕ) (α : Fin d → ℤ) :
      StronglyMeasurable[ℱ (u j)] (fun ω => a_raw j ω k α) := by
    by_cases h1 : 1 ≤ j ∧ j < 2 ^ m ∧ k < K ∧ α ∈ S
    · rw [show (fun ω => a_raw j ω k α) =
          fun ω => ((2 : ℝ) ^ m / (T : ℝ)) * g (j - 1) (by omega) k α ω from
        funext fun ω => by simp only [a_raw, dite_eq_left h1]]
      exact stronglyMeasurable_const.mul
        ((hg_sm (j - 1) (by omega) k α).mono (ℱ.mono (le_of_eq (congrArg u (by omega)))))
    · rw [show (fun ω => a_raw j ω k α) = fun _ => 0 from
        funext fun ω => by simp only [a_raw, dite_eq_right h1]]
      exact stronglyMeasurable_const
  have hraw_ae : ∀ᵐ ω ∂P, ∀ j' : ℕ, ∀ hj' : j' < 2 ^ m - 1, ∀ k < K, ∀ α ∈ S,
      g j' hj' k α ω = ∫ s in Set.Ioc (u j') (u (j' + 1)),
        H₁ s ω k (spatialBoxPoint h α) ∂nnvolume := by
    let Q : Finset ((ℕ × ℕ) × (Fin d → ℤ)) := (range (2 ^ m - 1) ×ˢ range K) ×ˢ S
    have hall : ∀ᵐ ω ∂P, ∀ q ∈ (Q : Set ((ℕ × ℕ) × (Fin d → ℤ))),
        ∀ hj' : q.1.1 < 2 ^ m - 1,
          g q.1.1 hj' q.1.2 q.2 ω = ∫ s in Set.Ioc (u q.1.1) (u (q.1.1 + 1)),
            ∫ y, F s ω q.1.2 y * heatKernel ε (spatialBoxPoint h q.2 - y) ∂volume ∂nnvolume := by
      rw [ae_ball_iff (Finset.countable_toSet Q)]
      intro q hq
      have hj' : q.1.1 < 2 ^ m - 1 := Finset.mem_range.mp
        (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_coe.mp hq)).1).1
      filter_upwards [hg_ae q.1.1 hj' q.1.2 q.2] with ω hω _ using hω
    filter_upwards [hall] with ω hω j' hj' k hk α hα
    have hq_mem : ((j', k), α) ∈ Q := Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj', Finset.mem_range.mpr hk⟩, hα⟩
    rw [hω ((j', k), α) (Finset.mem_coe.mpr hq_mem) hj']
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    dsimp only [H₁]; rw [convolution_lsmul_swap]
    exact integral_congr_ae (.of_forall fun y => by simp only [smul_eq_mul, mul_comm])
  have hraw_eq_H₃ : ∀ᵐ ω ∂P, ∀ k < K, ∀ r x,
      spatialElemField u (2 ^ m) K h S a_raw r ω k x = H₃ r ω k x := by
    filter_upwards [hraw_ae] with ω hω k hk r x
    exact spatialElemField_eq_box_shiftedTimeAvg hk
      (fun α => by simp only [a_raw]; split_ifs with h1 <;> [omega; rfl])
      (fun j' hj' α hα => by
        have hcond : 1 ≤ j' + 1 ∧ j' + 1 < 2 ^ m ∧ k < K ∧ α ∈ S := ⟨by omega, by omega, hk, hα⟩
        simp only [a_raw, dite_eq_left hcond, Nat.add_sub_cancel, hω j' hj' k hk α hα, u]) r x
  let μT : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) T)
  let μ := (P.prod μT).prod (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hF_mu (k : ℕ) :=
    aestronglyMeasurable_swap_qmp (P := P) (T := T) (G := fun r ω x => F r ω k x) (hF_prop k).1
  have hH₁_mu (k : ℕ) : AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => H₁ z.1.2 z.1.1 k z.2) μ := hH₁_joint k
  have hH₂_mu (k : ℕ) := aestronglyMeasurable_shiftedTimeAvg_prod (P := P) (T := T) m
    (H := fun r ω x => H₁ r ω k x) (hH₁_mu k)
  have hHraw_mu (k : ℕ) := aestronglyMeasurable_swap_qmp (P := P) (T := T)
    (G := fun r ω x => spatialElemField u (2 ^ m) K h S a_raw r ω k x)
    (spatialElemField_joint_stronglyMeasurable
      (fun j _ k' _ α _ => (ha_raw_sm j k' α).mono (ℱ.le (u j))) k).aestronglyMeasurable
  have hH₃_mu (k : ℕ) (hk : k < K) : AEStronglyMeasurable
      (fun z : (Ω × ℝ≥0) × EuclideanSpace ℝ (Fin d) => H₃ z.1.2 z.1.1 k z.2) μ :=
    (hHraw_mu k).congr ((((Measure.quasiMeasurePreserving_fst (μ := P) (ν := μT)).comp
      (Measure.quasiMeasurePreserving_fst (μ := P.prod μT) (ν := volume))).ae hraw_eq_H₃).mono
        fun z hz => hz k hk z.1.2 z.2)
  have hraw_fin (k : ℕ) (hk : k < K) := lintegral_raw_lt_top_of_three_step hp0
    (hH₃_mu k hk) (hH₂_mu k) (hH₁_mu k) (hF_mu k)
    (hraw_eq_H₃.mono fun ω hω r x => hω k hk r x) (hl k hk) (hm k hk) (hn₀ k hk) (hF_prop k).2.2
  obtain ⟨M, hM⟩ := exists_forall_mem_range_lt_of_tendsto (K := K)
    (fun k hk => tendsto_spatialElemField_clamp_prod hp1 (dyadicTimeGrid_monotone T m) (2 ^ m) K
      hh_pos S a_raw (fun j _ k' _ α _ => (ha_raw_sm j k' α).mono (ℱ.le (u j))) k (hraw_fin k hk))
    (ENNReal.ofReal_pos.mpr hδs_pos)
  set a_cl : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ :=
    fun j ω k α => max (-(M : ℝ)) (min (M : ℝ) (a_raw j ω k α))
  have ha_cl_sm (j k : ℕ) (α : Fin d → ℤ) :
      StronglyMeasurable[ℱ (u j)] (fun ω => a_cl j ω k α) :=
    (continuous_const.sup (continuous_const.inf continuous_id)).comp_stronglyMeasurable
      (ha_raw_sm j k α)
  refine ⟨m, K, h, S, a_cl, hh_pos, ha_cl_sm, ⟨(M : ℝ), fun j ω k α => ?_⟩, ?_⟩
  · have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · have hHcl_mu (k : ℕ) := aestronglyMeasurable_swap_qmp (P := P) (T := T)
      (G := fun r ω x => spatialElemField u (2 ^ m) K h S a_cl r ω k x)
      (spatialElemField_joint_stronglyMeasurable
        (fun j _ k' _ α _ => (ha_cl_sm j k' α).mono (ℱ.le (u j))) k).aestronglyMeasurable
    have hbudget : (2 : ℝ) ^ (p / 2) *
        ((K : ℝ) ^ (p / 2) * ((K : ℝ) * ((4 : ℝ) ^ p * (4 * δ_step))) + η_tail) ≤ η := by
      have h1 : (2 : ℝ) ^ (p / 2) *
          ((K : ℝ) ^ (p / 2) * ((K : ℝ) * ((4 : ℝ) ^ p * (4 * δ_step)))) = η / 4 := by
        dsimp only [δ_step, C_K]
        have hne2 : (2 : ℝ) ^ (p / 2) ≠ 0 := by positivity
        have hneK : (K : ℝ) ≠ 0 := hK_pos.ne'
        have hneKp : (K : ℝ) ^ (p / 2) ≠ 0 := by positivity
        have hne4 : (4 : ℝ) ^ p ≠ 0 := by positivity
        field_simp; ring
      have h2 : (2 : ℝ) ^ (p / 2) * η_tail = η / 2 := by
        dsimp only [η_tail]
        have hne2 : (2 : ℝ) ^ (p / 2) ≠ 0 := by positivity
        field_simp
      linarith
    exact lintegral_ell2_rpow_sub_lt_of_four_step (P := P) (T := T)
      (H_cl := spatialElemField u (2 ^ m) K h S a_cl)
      (H_raw := spatialElemField u (2 ^ m) K h S a_raw)
      (H₃ := H₃) (H₂ := H₂) (H₁ := H₁) (F := F)
      hp hK0 hδs_pos hη_tail_pos hbudget hHcl_mu hHraw_mu hH₃_mu hH₂_mu hH₁_mu hF_mu
      (fun k hk r ω x => spatialElemField_of_ge u (2 ^ m) K h S a_cl r ω hk x)
      hraw_eq_H₃ hM hl hm hn₀ hK_tail

end StoppedElemApprox

/-! ### Section 2: Dyadic grid refinement for `cylElemIntegrand` and `cylElemIntegral` -/

section DyadicRefinement

variable {Ω : Type*}

/-- Exact coincidence of refined dyadic grid points at multiples of `2 ^ r`. -/
theorem dyadicTimeGrid_refine (T : ℝ≥0) (m r j : ℕ) :
    dyadicTimeGrid T (m + r) (j * 2 ^ r) = dyadicTimeGrid T m j := by
  ext
  change (((j * 2 ^ r : ℕ) : ℝ) * (T : ℝ)) / (2 : ℝ) ^ (m + r) =
    ((j : ℝ) * (T : ℝ)) / (2 : ℝ) ^ m
  push_cast; rw [pow_add]
  have h2r : ((2 : ℝ) ^ r) ≠ 0 := by positivity
  have h2m : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  field_simp

/-- Lower bound comparing coarse index `i / 2 ^ r` to refined grid point `i`. -/
theorem dyadicTimeGrid_div_le (T : ℝ≥0) (m r i : ℕ) :
    dyadicTimeGrid T m (i / 2 ^ r) ≤ dyadicTimeGrid T (m + r) i := by
  rw [← dyadicTimeGrid_refine T m r (i / 2 ^ r)]
  exact dyadicTimeGrid_monotone T (m + r) (Nat.div_mul_le_self i (2 ^ r))

/-- Partition of a coarse dyadic interval `(u_m j, u_m (j + 1)]` into `2 ^ r` refined
subintervals. -/
private lemma indicator_Ioc_dyadic_refine (T : ℝ≥0) (m r j : ℕ) (x : ℝ) (s : ℝ≥0) :
    (Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))).indicator (fun _ => x) s =
      ∑ q ∈ range (2 ^ r),
        (Set.Ioc (dyadicTimeGrid T (m + r) (j * 2 ^ r + q))
          (dyadicTimeGrid T (m + r) (j * 2 ^ r + q + 1))).indicator (fun _ => x) s := by
  let v := dyadicTimeGrid T (m + r)
  have hleft : dyadicTimeGrid T m j = v (j * 2 ^ r) := (dyadicTimeGrid_refine T m r j).symm
  have hright : dyadicTimeGrid T m (j + 1) = v (j * 2 ^ r + 2 ^ r) := by
    rw [← dyadicTimeGrid_refine T m r (j + 1), add_mul, one_mul]
  rw [hleft, hright]
  have haux : ∀ n : ℕ, (Set.Ioc (v (j * 2 ^ r)) (v (j * 2 ^ r + n))).indicator (fun _ => x) s =
      ∑ q ∈ range n,
        (Set.Ioc (v (j * 2 ^ r + q)) (v (j * 2 ^ r + q + 1))).indicator (fun _ => x) s := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih, ← add_assoc]
      have h1 : v (j * 2 ^ r) ≤ v (j * 2 ^ r + n) :=
        dyadicTimeGrid_monotone T (m + r) (Nat.le_add_right _ _)
      have h2 : v (j * 2 ^ r + n) ≤ v (j * 2 ^ r + n + 1) :=
        dyadicTimeGrid_monotone T (m + r) (Nat.le_succ _)
      by_cases hs1 : v (j * 2 ^ r) < s
      · by_cases hs2 : s ≤ v (j * 2 ^ r + n)
        · have hs3 : s ≤ v (j * 2 ^ r + n + 1) := hs2.trans h2
          rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hs1, hs3⟩),
            Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hs1, hs2⟩),
            Set.indicator_of_notMem (fun h => not_lt_of_ge hs2 (Set.mem_Ioc.mp h).1), add_zero]
        · have hs2' : v (j * 2 ^ r + n) < s := lt_of_not_ge hs2
          by_cases hs3 : s ≤ v (j * 2 ^ r + n + 1)
          · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hs1, hs3⟩),
              Set.indicator_of_notMem (fun h => hs2 (Set.mem_Ioc.mp h).2),
              Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hs2', hs3⟩), zero_add]
          · rw [Set.indicator_of_notMem (fun h => hs3 (Set.mem_Ioc.mp h).2),
              Set.indicator_of_notMem (fun h => hs2 (Set.mem_Ioc.mp h).2),
              Set.indicator_of_notMem (fun h => hs3 (Set.mem_Ioc.mp h).2), add_zero]
      · have hnot2 : ¬ v (j * 2 ^ r + n) < s := fun h => hs1 (lt_of_le_of_lt h1 h)
        rw [Set.indicator_of_notMem (fun h => hs1 (Set.mem_Ioc.mp h).1),
          Set.indicator_of_notMem (fun h => hs1 (Set.mem_Ioc.mp h).1),
          Set.indicator_of_notMem (fun h => hnot2 (Set.mem_Ioc.mp h).1), add_zero]
  exact haux (2 ^ r)

/-- Block decomposition of a range sum of length `a * b`. -/
private lemma sum_range_mul_eq {α : Type*} [AddCommMonoid α] (a b : ℕ) (f : ℕ → α) :
    ∑ i ∈ range (a * b), f i = ∑ j ∈ range a, ∑ q ∈ range b, f (j * b + q) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Dyadic refinement and mode-padding invariance of `cylElemIntegrand`. -/
theorem cylElemIntegrand_dyadic_refine (T : ℝ≥0) (m r K K' : ℕ) (hK : K ≤ K')
    (c : ℕ → Ω → ℕ → ℝ) (s : ℝ≥0) (ω : Ω) (k : ℕ) :
    cylElemIntegrand (dyadicTimeGrid T m) (2 ^ m) K c s ω k =
      cylElemIntegrand (dyadicTimeGrid T (m + r)) (2 ^ (m + r)) K'
        (fun i ω k => if k < K then c (i / 2 ^ r) ω k else 0) s ω k := by
  by_cases hk : k < K
  · have hk' : k < K' := hk.trans_le hK
    simp only [cylElemIntegrand_def, ite_eq_left hk, ite_eq_left hk']
    rw [pow_add, sum_range_mul_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [indicator_Ioc_dyadic_refine T m r j (c j ω k) s]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_lt : q < 2 ^ r := Finset.mem_range.mp hq
    have hdiv : (j * 2 ^ r + q) / 2 ^ r = j := by
      rw [mul_comm j (2 ^ r), Nat.mul_add_div (Nat.two_pow_pos r), Nat.div_eq_of_lt hq_lt, add_zero]
    rw [hdiv]
  · simp only [cylElemIntegrand_def, ite_eq_right hk]
    split_ifs
    · exact (Finset.sum_eq_zero fun i _ => by simp [Set.indicator_zero]).symm
    · rfl

/-- Dyadic refinement and mode-padding invariance of `cylElemIntegral`. -/
theorem cylElemIntegral_dyadic_refine (β : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (m r K K' : ℕ)
    (hK : K ≤ K') (c : ℕ → Ω → ℕ → ℝ) (t : ℝ≥0) (ω : Ω) :
    cylElemIntegral β (dyadicTimeGrid T m) (2 ^ m) K c t ω =
      cylElemIntegral β (dyadicTimeGrid T (m + r)) (2 ^ (m + r)) K'
        (fun i ω k => if k < K then c (i / 2 ^ r) ω k else 0) t ω := by
  simp only [cylElemIntegral_def]; rw [pow_add, sum_range_mul_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have hsplit : (∑ k ∈ range K', ∑ q ∈ range (2 ^ r),
      (if k < K then c ((j * 2 ^ r + q) / 2 ^ r) ω k else 0) *
        (β k (min t (dyadicTimeGrid T (m + r) (j * 2 ^ r + q + 1))) ω -
          β k (min t (dyadicTimeGrid T (m + r) (j * 2 ^ r + q))) ω)) =
      ∑ k ∈ range K, ∑ q ∈ range (2 ^ r),
        c j ω k *
          (β k (min t (dyadicTimeGrid T (m + r) (j * 2 ^ r + q + 1))) ω -
            β k (min t (dyadicTimeGrid T (m + r) (j * 2 ^ r + q))) ω) := by
    rw [← Finset.sum_subset (Finset.range_mono hK)]
    · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun q hq => ?_
      have hk_lt : k < K := Finset.mem_range.mp hk
      have hq_lt : q < 2 ^ r := Finset.mem_range.mp hq
      have hdiv : (j * 2 ^ r + q) / 2 ^ r = j := by
        rw [mul_comm j (2 ^ r), Nat.mul_add_div (Nat.two_pow_pos r), Nat.div_eq_of_lt hq_lt,
          add_zero]
      rw [ite_eq_left hk_lt, hdiv]
    · intro k _ hnk
      have hnot : ¬ k < K := by simpa [Finset.mem_range] using hnk
      exact Finset.sum_eq_zero fun q _ => by rw [ite_eq_right hnot, zero_mul]
  rw [hsplit]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]; congr 1
  have htele := Finset.sum_range_sub
    (fun q => β k (min t (dyadicTimeGrid T (m + r) (j * 2 ^ r + q))) ω) (2 ^ r)
  have hleft : dyadicTimeGrid T (m + r) (j * 2 ^ r + 0) = dyadicTimeGrid T m j := by
    rw [add_zero, dyadicTimeGrid_refine]
  have hright : dyadicTimeGrid T (m + r) (j * 2 ^ r + 2 ^ r) = dyadicTimeGrid T m (j + 1) := by
    rw [← dyadicTimeGrid_refine T m r (j + 1), add_mul, one_mul]
  rw [hleft, hright] at htele; exact htele.symm

end DyadicRefinement

/-! ### Section 3: Stochastic Fourier duality identities and `L¹`-Lipschitz time continuity -/

section StochasticKernelIdentities

variable {d : ℕ}

/-- **Exact stochastic Fourier duality identity (`0 < δ < 1`)**: for `u > 0` and `ψ ∈ C_c²`,
`R_δ ⋆ (K_u ⋆ (2 ψ - Δ ψ)) = N_u ⋆ (G_{1 - δ} ⋆ ψ)`. -/
theorem besselDualityKernel_conv_heatKernel_two_sub_laplacian_stoch {δ u : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hu : 0 < u)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ∀ x : EuclideanSpace ℝ (Fin d),
      (besselDualityKernel δ ⋆ (heatKernel u ⋆ fun y => 2 * ψ y - Δ ψ y)) x =
        (stochasticHalfKernel d u ⋆ (besselKernel (1 - δ) ⋆ ψ)) x := by
  let E := EuclideanSpace ℝ (Fin d)
  set ψ₂ : E → ℝ := fun y => 2 * ψ y - Δ ψ y
  have hψ₂_cont : Continuous ψ₂ :=
    (continuous_const.mul hψ.continuous).sub hψ.continuous_laplacian
  have hψ₂_cs : HasCompactSupport ψ₂ := hc.mul_left.sub hc.laplacian
  have hψ₂_int : Integrable ψ₂ volume := hψ₂_cont.integrable_of_hasCompactSupport hψ₂_cs
  have hψ_int : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hc
  have hR := integrable_besselDualityKernel (E := E) hδ0 (by linarith)
  have hK := integrable_heatKernel (E := E) hu
  have hN := integrable_stochasticHalfKernel (d := d) hu
  have hG := integrable_besselKernel (E := E) (sub_pos.mpr hδ1)
  have hG2_2 := integrable_shiftedBesselKernel (E := E) zero_lt_two zero_lt_two
  have hae : (besselDualityKernel δ ⋆ (heatKernel u ⋆ ψ₂)) =ᵐ[volume]
      (stochasticHalfKernel d u ⋆ (besselKernel (1 - δ) ⋆ ψ)) := by
    refine ae_eq_of_fourier_eq
      (integrable_convolution_real hR (integrable_convolution_real hK hψ₂_int))
      (integrable_convolution_real hN (integrable_convolution_real hG hψ_int)) fun ξ => ?_
    have h2 : shiftedBesselKernel 2 2 ⋆ ψ₂ = ψ := by
      ext x
      have h := shiftedBesselKernel_two_conv_sub_laplacian zero_lt_two hψ hc x
      rw [convolution_lsmul_swap]; simpa [ψ₂] using h
    have hf2 : 𝓕 (fun x : E => (shiftedBesselKernel 2 2 x : ℂ)) ξ *
        𝓕 (fun x : E => (ψ₂ x : ℂ)) ξ = 𝓕 (fun x : E => (ψ x : ℂ)) ξ := by
      rw [← fourier_convolution_real hG2_2 hψ₂_int, h2]
    rw [fourier_shiftedBesselKernel zero_lt_two zero_lt_two] at hf2
    set c : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2
    have h1c : 0 < 1 + c := by positivity
    rw [show -((2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one] at hf2
    rw [fourier_convolution_real hR (integrable_convolution_real hK hψ₂_int),
      fourier_convolution_real hK hψ₂_int,
      fourier_convolution_real hN (integrable_convolution_real hG hψ_int),
      fourier_convolution_real hG hψ_int,
      fourier_besselDualityKernel hδ0 (by linarith),
      fourier_heatKernel hu, fourier_stochasticHalfKernel hu,
      fourier_besselKernel (sub_pos.mpr hδ1)]
    have hsplit : (((1 + c) ^ (δ / 2) / (2 + c) : ℝ) : ℂ) =
        (((1 + c) ^ (δ / 2) : ℝ) : ℂ) * (((2 + c)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_eq_mul_inv]
    have hexp : (1 + c) ^ (δ / 2) = (1 + c) ^ (1 / 2 : ℝ) * (1 + c) ^ (-((1 - δ) / 2)) := by
      rw [← Real.rpow_add h1c]; congr 1; ring
    rw [hsplit]
    calc (((1 + c) ^ (δ / 2) : ℝ) : ℂ) * (((2 + c)⁻¹ : ℝ) : ℂ) *
            (((Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
              𝓕 (fun x : E => (ψ₂ x : ℂ)) ξ)
        = (((1 + c) ^ (δ / 2) * Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
            ((((2 + c)⁻¹ : ℝ) : ℂ) * 𝓕 (fun x : E => (ψ₂ x : ℂ)) ξ) := by
            rw [Complex.ofReal_mul]; ring
      _ = (((1 + c) ^ (δ / 2) * Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
            𝓕 (fun x : E => (ψ x : ℂ)) ξ := by rw [hf2]
      _ = (((1 + c) ^ (1 / 2 : ℝ) * Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
            ((((1 + c) ^ (-((1 - δ) / 2)) : ℝ) : ℂ) * 𝓕 (fun x : E => (ψ x : ℂ)) ξ) := by
            rw [hexp, ← mul_assoc, ← Complex.ofReal_mul]; congr 2; ring
  obtain ⟨M₂, hM₂⟩ := hψ₂_cont.bounded_above_of_compact_support hψ₂_cs
  obtain ⟨M₀, hM₀⟩ := hψ.continuous.bounded_above_of_compact_support hc
  have hM₂' : ∀ x : E, |ψ₂ x| ≤ M₂ := fun x => by simpa [Real.norm_eq_abs] using hM₂ x
  have hM₀' : ∀ x : E, |ψ x| ≤ M₀ := fun x => by simpa [Real.norm_eq_abs] using hM₀ x
  have hcK₂ := continuous_convolution_of_integrable_of_bdd_continuous hK hψ₂_cont M₂ hM₂'
  have hcL := continuous_convolution_of_integrable_of_bdd_continuous hR hcK₂ _
    (abs_convolution_le_of_bdd hK hψ₂_cont hM₂')
  have hcGψ := continuous_convolution_of_integrable_of_bdd_continuous hG hψ.continuous M₀ hM₀'
  have hcR := continuous_convolution_of_integrable_of_bdd_continuous hN hcGψ _
    (abs_convolution_le_of_bdd hG hψ.continuous hM₀')
  exact fun x => congr_fun ((hcL.ae_eq_iff_eq volume hcR).mp hae) x

/-- **Exact stochastic Fourier duality identity at the endpoint `δ = 1`**: for `u > 0` and
`ψ ∈ C_c²`, `R_1 ⋆ (K_u ⋆ (2 ψ - Δ ψ)) = N_u ⋆ ψ`. -/
theorem besselDualityKernel_one_conv_heatKernel_two_sub_laplacian_stoch {u : ℝ} (hu : 0 < u)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ∀ x : EuclideanSpace ℝ (Fin d),
      (besselDualityKernel 1 ⋆ (heatKernel u ⋆ fun y => 2 * ψ y - Δ ψ y)) x =
        (stochasticHalfKernel d u ⋆ ψ) x := by
  let E := EuclideanSpace ℝ (Fin d)
  set ψ₂ : E → ℝ := fun y => 2 * ψ y - Δ ψ y
  have hψ₂_cont : Continuous ψ₂ :=
    (continuous_const.mul hψ.continuous).sub hψ.continuous_laplacian
  have hψ₂_cs : HasCompactSupport ψ₂ := hc.mul_left.sub hc.laplacian
  have hψ₂_int : Integrable ψ₂ volume := hψ₂_cont.integrable_of_hasCompactSupport hψ₂_cs
  have hψ_int : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hc
  have hR := integrable_besselDualityKernel (E := E) zero_lt_one one_lt_two
  have hK := integrable_heatKernel (E := E) hu
  have hN := integrable_stochasticHalfKernel (d := d) hu
  have hG2_2 := integrable_shiftedBesselKernel (E := E) zero_lt_two zero_lt_two
  have hae : (besselDualityKernel 1 ⋆ (heatKernel u ⋆ ψ₂)) =ᵐ[volume]
      (stochasticHalfKernel d u ⋆ ψ) := by
    refine ae_eq_of_fourier_eq
      (integrable_convolution_real hR (integrable_convolution_real hK hψ₂_int))
      (integrable_convolution_real hN hψ_int) fun ξ => ?_
    have h2 : shiftedBesselKernel 2 2 ⋆ ψ₂ = ψ := by
      ext x
      have h := shiftedBesselKernel_two_conv_sub_laplacian zero_lt_two hψ hc x
      rw [convolution_lsmul_swap]; simpa [ψ₂] using h
    have hf2 : 𝓕 (fun x : E => (shiftedBesselKernel 2 2 x : ℂ)) ξ *
        𝓕 (fun x : E => (ψ₂ x : ℂ)) ξ = 𝓕 (fun x : E => (ψ x : ℂ)) ξ := by
      rw [← fourier_convolution_real hG2_2 hψ₂_int, h2]
    rw [fourier_shiftedBesselKernel zero_lt_two zero_lt_two] at hf2
    set c : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2
    rw [show -((2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one] at hf2
    rw [fourier_convolution_real hR (integrable_convolution_real hK hψ₂_int),
      fourier_convolution_real hK hψ₂_int,
      fourier_convolution_real hN hψ_int,
      fourier_besselDualityKernel zero_lt_one one_lt_two,
      fourier_heatKernel hu, fourier_stochasticHalfKernel hu]
    have hsplit : (((1 + c) ^ ((1 : ℝ) / 2) / (2 + c) : ℝ) : ℂ) =
        (((1 + c) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (((2 + c)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_eq_mul_inv]
    rw [hsplit]
    calc (((1 + c) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (((2 + c)⁻¹ : ℝ) : ℂ) *
            (((Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
              𝓕 (fun x : E => (ψ₂ x : ℂ)) ξ)
        = (((1 + c) ^ ((1 : ℝ) / 2) * Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
            ((((2 + c)⁻¹ : ℝ) : ℂ) * 𝓕 (fun x : E => (ψ₂ x : ℂ)) ξ) := by
            rw [Complex.ofReal_mul]; ring
      _ = (((1 + c) ^ ((1 : ℝ) / 2) * Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) : ℝ) : ℂ) *
            𝓕 (fun x : E => (ψ x : ℂ)) ξ := by rw [hf2]
  obtain ⟨M₂, hM₂⟩ := hψ₂_cont.bounded_above_of_compact_support hψ₂_cs
  obtain ⟨M₀, hM₀⟩ := hψ.continuous.bounded_above_of_compact_support hc
  have hM₂' : ∀ x : E, |ψ₂ x| ≤ M₂ := fun x => by simpa [Real.norm_eq_abs] using hM₂ x
  have hM₀' : ∀ x : E, |ψ x| ≤ M₀ := fun x => by simpa [Real.norm_eq_abs] using hM₀ x
  have hcK₂ := continuous_convolution_of_integrable_of_bdd_continuous hK hψ₂_cont M₂ hM₂'
  have hcL := continuous_convolution_of_integrable_of_bdd_continuous hR hcK₂ _
    (abs_convolution_le_of_bdd hK hψ₂_cont hM₂')
  have hcR := continuous_convolution_of_integrable_of_bdd_continuous hN hψ.continuous M₀ hM₀'
  exact fun x => congr_fun ((hcL.ae_eq_iff_eq volume hcR).mp hae) x

/-- Explicit `L¹` bound for `stochasticHalfKernel d u` (`u > 0`). -/
theorem integral_abs_stochasticHalfKernel_le {u : ℝ} (hu : 0 < u) :
    ∫ x : EuclideanSpace ℝ (Fin d), |stochasticHalfKernel d u x| ≤
      1 + stochasticLapL1Const d * u ^ (-1 / 2 : ℝ) := by
  have h1 : ∫ x : EuclideanSpace ℝ (Fin d), |stochasticSmoothKernel d u x| = 1 := by
    simpa only [abs_of_nonneg (stochasticSmoothKernel_nonneg u _)] using
      integral_stochasticSmoothKernel (d := d) hu
  have h2 := integral_abs_stochasticLapKernel_le (d := d) hu
  calc ∫ x : EuclideanSpace ℝ (Fin d), |stochasticHalfKernel d u x|
      ≤ ∫ x : EuclideanSpace ℝ (Fin d),
          (|stochasticSmoothKernel d u x| + |stochasticLapKernel d u x|) :=
        integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
          ((integrable_stochasticSmoothKernel hu).abs.add
            (integrable_stochasticLapKernel hu).abs)
          (.of_forall fun x => by
            dsimp only; rw [stochasticHalfKernel_def]; exact abs_add_le _ _)
    _ = (∫ x : EuclideanSpace ℝ (Fin d), |stochasticSmoothKernel d u x|) +
          ∫ x : EuclideanSpace ℝ (Fin d), |stochasticLapKernel d u x| :=
        integral_add (integrable_stochasticSmoothKernel hu).abs
          (integrable_stochasticLapKernel hu).abs
    _ ≤ 1 + stochasticLapL1Const d * u ^ (-1 / 2 : ℝ) := by rw [h1]; linarith

/-- Scale-invariant temporal difference `L¹` bound for `heatKernel`. -/
private lemma exists_integral_abs_heatKernel_sub_time_le (d : ℕ) :
    ∃ C > 0, ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 2 * a →
      ∫ x : EuclideanSpace ℝ (Fin d), |heatKernel b x - heatKernel a x| ≤
        C * (b - a) * a ^ (-1 : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨C₀, hC₀, hbd⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_sub_mul_rpow_le
    (E := E) 0 le_rfl
  refine ⟨C₀, hC₀, fun a b ha hab hb2 => ?_⟩
  have hb : 0 < b := ha.trans_le hab
  have hpt (x : E) : |heatKernel b x - heatKernel a x| ≤
      ‖iteratedFDeriv ℝ 0 (heatKernel b : E → ℝ) x -
        iteratedFDeriv ℝ 0 (heatKernel a : E → ℝ) x‖ := by
    have heval : (iteratedFDeriv ℝ 0 (heatKernel b : E → ℝ) x -
        iteratedFDeriv ℝ 0 (heatKernel a : E → ℝ) x) ![] = heatKernel b x - heatKernel a x := by
      simp [iteratedFDeriv_zero_apply]
    rw [← Real.norm_eq_abs, ← heval]
    simpa using (iteratedFDeriv ℝ 0 (heatKernel b : E → ℝ) x -
      iteratedFDeriv ℝ 0 (heatKernel a : E → ℝ) x).le_opNorm ![]
  have hint_rhs : Integrable (fun x : E =>
      ‖iteratedFDeriv ℝ 0 (heatKernel b : E → ℝ) x -
        iteratedFDeriv ℝ 0 (heatKernel a : E → ℝ) x‖) volume := by
    have h1 := integrable_norm_iteratedFDeriv_heatKernel_mul_rpow (E := E) hb 0 le_rfl
    have h2 := integrable_norm_iteratedFDeriv_heatKernel_mul_rpow (E := E) ha 0 le_rfl
    simp only [Real.rpow_zero, mul_one] at h1 h2
    have hmeas : AEStronglyMeasurable (fun x : E =>
        ‖iteratedFDeriv ℝ 0 (heatKernel b : E → ℝ) x -
          iteratedFDeriv ℝ 0 (heatKernel a : E → ℝ) x‖) volume :=
      ((((contDiff_heatKernel (k := ⊤) b).continuous_iteratedFDeriv le_top).sub
        ((contDiff_heatKernel (k := ⊤) a).continuous_iteratedFDeriv
          le_top)).norm).aestronglyMeasurable
    exact (h1.add h2).mono' hmeas (.of_forall fun x => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le _ _)
  have hbd' := hbd a b ha hab hb2
  simp only [Real.rpow_zero, mul_one, Nat.cast_zero, zero_sub] at hbd'
  rw [show (-0 - 2 : ℝ) / 2 = -1 by norm_num] at hbd'
  exact (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hint_rhs
    (.of_forall hpt)).trans hbd'

/-- **`L¹`-Lipschitz continuity in time of `stochasticHalfKernel d u`** on `[ε, ∞)`: for every
`ε > 0`, there exists `L > 0` such that `∫ |N_b - N_a| ≤ L * |b - a|` whenever `ε ≤ a, b` and
`|b - a| ≤ ε`. -/
theorem exists_integral_abs_stochasticHalfKernel_sub_time_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∀ a b : ℝ, ε ≤ a → ε ≤ b → |b - a| ≤ ε →
      ∫ x : EuclideanSpace ℝ (Fin d),
        |stochasticHalfKernel d b x - stochasticHalfKernel d a x| ≤ L * |b - a| := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨C₀, hC₀, hheat⟩ := exists_integral_abs_heatKernel_sub_time_le d
  obtain ⟨C₁, hC₁, hlap⟩ := exists_integral_abs_stochasticLapKernel_sub_time_le d
  set L : ℝ := C₀ * ε ^ (-1 : ℝ) + C₁ * ε ^ (-3 / 2 : ℝ)
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hord (a b : ℝ) (haε : ε ≤ a) (hab : a ≤ b) (hbaε : b - a ≤ ε) :
      ∫ x : E, |stochasticHalfKernel d b x - stochasticHalfKernel d a x| ≤ L * (b - a) := by
    have ha : 0 < a := hε.trans_le haε
    have hb : 0 < b := ha.trans_le hab
    have hb2 : b ≤ 2 * a := by linarith
    have hsmooth_diff : ∫ x : E,
        |stochasticSmoothKernel d b x - stochasticSmoothKernel d a x| ≤
          C₀ * (b - a) * a ^ (-1 : ℝ) := by
      have heq_conv : (stochasticSmoothKernel d b - stochasticSmoothKernel d a) =
          besselKernel 1 ⋆ (heatKernel b - heatKernel a) := by
        ext x
        simp only [Pi.sub_apply]
        rw [stochasticSmoothKernel_eq_besselKernel_conv_heatKernel hb,
          stochasticSmoothKernel_eq_besselKernel_conv_heatKernel ha,
          convolution_def, convolution_def, convolution_def]
        simp only [ContinuousLinearMap.lsmul_apply, Pi.sub_apply, smul_eq_mul, mul_sub]
        have hG := integrable_besselKernel (E := E) zero_lt_one
        have hint (u : ℝ) (hu : 0 < u) :
            Integrable (fun y : E => besselKernel 1 y * heatKernel u (x - y)) volume := by
          set M : ℝ := (4 * π * u) ^ (-(Module.finrank ℝ E : ℝ) / 2)
          exact (hG.norm.mul_const M).mono'
            (hG.aestronglyMeasurable.mul
              ((contDiff_heatKernel (k := ⊤) u).continuous.comp
                (continuous_const.sub continuous_id)).aestronglyMeasurable)
            (.of_forall fun y => by
              rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hu _).le]
              exact mul_le_mul_of_nonneg_left (heatKernel_le hu _) (norm_nonneg _))
        exact (integral_sub (hint b hb) (hint a ha)).symm
      have hG1 : eLpNorm (besselKernel 1 : E → ℝ) 1 volume = 1 := by
        rw [eLpNorm_one_eq_lintegral_eNorm
          (integrable_besselKernel (E := E) zero_lt_one).aestronglyMeasurable]
        have hnn : ∀ x : E, 0 ≤ besselKernel 1 x := besselKernel_nonneg zero_lt_one
        rw [show (fun x : E => ‖besselKernel 1 x‖ₑ) = fun x => ENNReal.ofReal (besselKernel 1 x)
            from funext fun x => Real.eNorm_eq_ofReal (hnn x),
          ← ofReal_integral_eq_lintegral_ofReal (integrable_besselKernel zero_lt_one)
            (.of_forall hnn), integral_besselKernel zero_lt_one, ENNReal.ofReal_one]
      have hyoung := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
        (integrable_besselKernel (E := E) zero_lt_one).aestronglyMeasurable
        ((integrable_heatKernel (E := E) hb).sub
          (integrable_heatKernel (E := E) ha)).aestronglyMeasurable
        (le_refl (1 : ℝ≥0∞))
      rw [hG1, mul_one, ← heq_conv] at hyoung
      have hle1 : eLpNorm (stochasticSmoothKernel d b - stochasticSmoothKernel d a) 1 volume ≤
          eLpNorm (heatKernel b - heatKernel a) 1 volume :=
        hyoung.trans (mul_le_of_le_one_left' enorm_lsmul_le_one)
      rw [eLpNorm_one_eq_lintegral_eNorm ((integrable_stochasticSmoothKernel (d := d) hb).sub
            (integrable_stochasticSmoothKernel (d := d) ha)).aestronglyMeasurable,
        eLpNorm_one_eq_lintegral_eNorm ((integrable_heatKernel (E := E) hb).sub
            (integrable_heatKernel (E := E) ha)).aestronglyMeasurable] at hle1
      have hconv_ofReal (f : E → ℝ) (hf : Integrable f volume) :
          ∫⁻ x, ‖f x‖ₑ ∂volume = ENNReal.ofReal (∫ x, |f x|) := by
        rw [ofReal_integral_eq_lintegral_ofReal hf.abs (.of_forall fun _ => abs_nonneg _)]
        exact lintegral_congr fun x => Real.eNorm_eq_ofReal_abs (f x)
      rw [hconv_ofReal _ ((integrable_stochasticSmoothKernel hb).sub
            (integrable_stochasticSmoothKernel ha)),
        hconv_ofReal _ ((integrable_heatKernel hb).sub (integrable_heatKernel ha))] at hle1
      have hreal : ∫ x : E, |stochasticSmoothKernel d b x - stochasticSmoothKernel d a x| ≤
          ∫ x : E, |heatKernel b x - heatKernel a x| :=
        (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => abs_nonneg _)).mp hle1
      exact hreal.trans (hheat a b ha hab hb2)
    have hlap_diff := hlap a b ha hab hb2
    have hpow1 : a ^ (-1 : ℝ) ≤ ε ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hε haε (by norm_num)
    have hpow2 : a ^ (-3 / 2 : ℝ) ≤ ε ^ (-3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hε haε (by norm_num)
    have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
    calc ∫ x : E, |stochasticHalfKernel d b x - stochasticHalfKernel d a x|
        ≤ ∫ x : E, (|stochasticSmoothKernel d b x - stochasticSmoothKernel d a x| +
            |stochasticLapKernel d b x - stochasticLapKernel d a x|) :=
          integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
            (((integrable_stochasticSmoothKernel hb).sub
              (integrable_stochasticSmoothKernel ha)).abs.add
             ((integrable_stochasticLapKernel hb).sub
              (integrable_stochasticLapKernel ha)).abs)
            (.of_forall fun x => by
              dsimp only
              rw [stochasticHalfKernel_def, stochasticHalfKernel_def,
                show (stochasticSmoothKernel d b x + stochasticLapKernel d b x) -
                    (stochasticSmoothKernel d a x + stochasticLapKernel d a x) =
                  (stochasticSmoothKernel d b x - stochasticSmoothKernel d a x) +
                    (stochasticLapKernel d b x - stochasticLapKernel d a x) by ring]
              exact abs_add_le _ _)
      _ = (∫ x : E, |stochasticSmoothKernel d b x - stochasticSmoothKernel d a x|) +
            ∫ x : E, |stochasticLapKernel d b x - stochasticLapKernel d a x| :=
          integral_add
            ((integrable_stochasticSmoothKernel hb).sub
              (integrable_stochasticSmoothKernel ha)).abs
            ((integrable_stochasticLapKernel hb).sub (integrable_stochasticLapKernel ha)).abs
      _ ≤ C₀ * (b - a) * a ^ (-1 : ℝ) + C₁ * (b - a) * a ^ (-3 / 2 : ℝ) :=
          add_le_add hsmooth_diff hlap_diff
      _ ≤ C₀ * (b - a) * ε ^ (-1 : ℝ) + C₁ * (b - a) * ε ^ (-3 / 2 : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hpow1 (by positivity))
            (mul_le_mul_of_nonneg_left hpow2 (by positivity))
      _ = L * (b - a) := by dsimp only [L]; ring
  refine ⟨L, hL_pos, fun a b haε hbε hdiff => ?_⟩
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hdiff ⊢
    exact hord a b haε hab hdiff
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hba)] at hdiff ⊢
    have heq : (fun x : E => |stochasticHalfKernel d b x - stochasticHalfKernel d a x|) =
        fun x => |stochasticHalfKernel d a x - stochasticHalfKernel d b x| :=
      funext fun x => abs_sub_comm _ _
    rw [heq]; exact hord b a hbε hba hdiff

end StochasticKernelIdentities

end ProbabilityTheory
