module

public import PaperLib.Dynamics.YoungTower.ExcursionWords
public import PaperLib.Dynamics.YoungTower.HyperbolicTower
public import PaperLib.Dynamics.YoungTower.TiltedDifferentiability

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sinai–Bowen Hyperbolic Coboundary Reduction and Tilted Exponential Tail Parameters

Constructs the canonical Sinai–Bowen hyperbolic coboundary reduction of a centered bounded Hölder
observable on a hyperbolic Young tower to a centered measurable quotient observable satisfying
`IsSinaiBowenObs` on `GoodRoofSet`, together with excursion Birkhoff-sum error bounds on
`YoungTower R` and compatible exponential-tail parameter selection under standard Lean axioms.

## Main declarations

- `Dynamics.IsHyperbolicYoungTower.exists_sinaiBowen_reduction`
- `Dynamics.IsHyperbolicYoungTower.exists_tilted_exp_params`
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

open PaperLib.Dynamics

namespace Dynamics

section SinaiBowenReduction

private lemma holder_exponent_shrink_aux {M : Type*} [MetricSpace M] {η B_φ C_φ : ℝ}
    (hη : 0 < η) (hBφ : 0 ≤ B_φ) (hCφ : 0 ≤ C_φ) {φ : M → ℝ}
    (hφ_bdd : ∀ z, |φ z| ≤ B_φ)
    (hφ_hol : ∀ z₁ z₂, |φ z₁ - φ z₂| ≤ C_φ * dist z₁ z₂ ^ η) :
    ∀ z₁ z₂ : M, |φ z₁ - φ z₂| ≤ (C_φ + 2 * B_φ) * dist z₁ z₂ ^ (min η 1) := by
  set η₀ : ℝ := min η 1
  set C_hol : ℝ := C_φ + 2 * B_φ
  have hη₀_pos : 0 < η₀ := lt_min hη zero_lt_one
  have hη₀_le : η₀ ≤ η := min_le_left _ _
  intro z₁ z₂
  by_cases hd0 : dist z₁ z₂ = 0
  · rw [dist_eq_zero.mp hd0, sub_self, abs_zero, dist_self, Real.zero_rpow hη₀_pos.ne', mul_zero]
  · have hd_pos : 0 < dist z₁ z₂ := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
    by_cases hd1 : dist z₁ z₂ ≤ 1
    · have hrpow : dist z₁ z₂ ^ η ≤ dist z₁ z₂ ^ η₀ :=
        Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hη₀_le
      calc |φ z₁ - φ z₂| ≤ C_φ * dist z₁ z₂ ^ η := hφ_hol z₁ z₂
        _ ≤ C_φ * dist z₁ z₂ ^ η₀ := mul_le_mul_of_nonneg_left hrpow hCφ
        _ ≤ C_hol * dist z₁ z₂ ^ η₀ :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_hol]; linarith)
            (Real.rpow_nonneg dist_nonneg η₀)
    · have hd_gt1 : 1 ≤ dist z₁ z₂ := (not_le.mp hd1).le
      have h1_rpow : 1 ≤ dist z₁ z₂ ^ η₀ := Real.one_le_rpow hd_gt1 hη₀_pos.le
      calc |φ z₁ - φ z₂| ≤ |φ z₁| + |φ z₂| := abs_sub _ _
        _ ≤ 2 * B_φ := by linarith [hφ_bdd z₁, hφ_bdd z₂]
        _ ≤ (2 * B_φ) * dist z₁ z₂ ^ η₀ :=
          le_mul_of_one_le_right (by positivity) h1_rpow
        _ ≤ C_hol * dist z₁ z₂ ^ η₀ :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_hol]; linarith)
            (Real.rpow_nonneg dist_nonneg η₀)

private lemma measurable_comp_nat_index {X : Type*} [MeasurableSpace X] {R : X → ℕ}
    (hRm : Measurable R) {g : ℕ → X → ℝ} (hg : ∀ n, Measurable (g n)) :
    Measurable (fun x : X ↦ g (R x) x) := by
  intro U hU
  have hpre : (fun x : X ↦ g (R x) x) ⁻¹' U =
      ⋃ n : ℕ, { x : X | R x = n } ∩ (g n ⁻¹' U) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨R x, rfl, hx⟩, fun ⟨n, hn, hx⟩ ↦ hn ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hRm (measurableSet_singleton n)).inter (hg n hU)

namespace IsHyperbolicYoungTower

variable {M Q J : Type*} [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {T : M → M} {Λ : Set M} {Ws Wu : Λ → Set Λ}
  {R : Λ → ℕ} {f : Λ → Λ} {ν : Measure Λ}
  {πbar : Λ → Q} {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q}
  {β₁ K : ℝ}

private noncomputable def baseOrigin
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) : Λ :=
  ⟨Classical.choose h.nonempty_base, Classical.choose_spec h.nonempty_base⟩

private noncomputable def unstableSection
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) (y : Q) : Λ :=
  Classical.choose
    (h.product_structure (Function.surjInv h.surjective_πbar y) h.baseOrigin)

private lemma unstableSection_spec
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    (∀ y : Q, πbar (h.unstableSection y) = y) ∧
    (∀ y₁ y₂ : Q, h.unstableSection y₂ ∈ Wu (h.unstableSection y₁)) ∧
    (∀ y₁ y₂ : Q,
      dist ((h.unstableSection y₁ : Λ) : M) ((h.unstableSection y₂ : Λ) : M) ≤
        K * dist y₁ y₂) ∧
    Measurable h.unstableSection := by
  have hspec : ∀ y : Q,
      h.unstableSection y ∈ Ws (Function.surjInv h.surjective_πbar y) ∧
        h.unstableSection y ∈ Wu h.baseOrigin :=
    fun y ↦ (Classical.choose_spec
      (h.product_structure (Function.surjInv h.surjective_πbar y) h.baseOrigin)).1
  have hπ : ∀ y : Q, πbar (h.unstableSection y) = y := fun y ↦ by
    rw [← (h.πbar_eq_iff _ _).mpr (hspec y).1, Function.surjInv_eq h.surjective_πbar y]
  have hwu : ∀ y₁ y₂ : Q, h.unstableSection y₂ ∈ Wu (h.unstableSection y₁) :=
    fun y₁ y₂ ↦ h.wu_trans (h.wu_symm (hspec y₁).2) (hspec y₂).2
  have hlip : ∀ y₁ y₂ : Q,
      dist ((h.unstableSection y₁ : Λ) : M) ((h.unstableSection y₂ : Λ) : M) ≤
        K * dist y₁ y₂ := fun y₁ y₂ ↦ by
    cases hsep : separationTime fbar P y₁ y₂ with
    | top =>
      have heq : y₁ = y₂ := h.gibbsMarkov.separates_points y₁ y₂ hsep
      subst heq
      simp
    | coe s =>
      have hdist : dist y₁ y₂ = β₁ ^ s := by
        rw [h.gibbsMarkov.dist_eq_symbolic, symbolicDist_def, hsep]
      have hs_le : ((0 + s : ℕ) : ℕ∞) ≤
          separationTime fbar P (πbar (h.unstableSection y₁))
            (πbar (h.unstableSection y₂)) := by
        rw [hπ y₁, hπ y₂, Nat.zero_add, hsep]
      rw [hdist, dist_comm]
      exact h.unstable_contract (hwu y₁ y₂) 0 s hs_le
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one h.one_le_K
  have hcont_M : Continuous (fun y : Q ↦ ((h.unstableSection y : Λ) : M)) :=
    Metric.continuous_iff.mpr fun y₁ ε hε ↦
      ⟨ε / K, div_pos hε hK_pos, fun y₂ hy₂ ↦
        (hlip y₂ y₁).trans_lt ((mul_lt_mul_of_pos_left hy₂ hK_pos).trans_eq
          (mul_div_cancel₀ ε hK_pos.ne'))⟩
  exact ⟨hπ, hwu, hlip, hcont_M.measurable.subtype_mk⟩

private lemma integral_induced_obs_eq_zero
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {φ : M → ℝ} (hφ_m : Measurable φ) {B_φ : ℝ} (hBφ : 0 ≤ B_φ) (hφ_bdd : ∀ z, |φ z| ≤ B_φ)
    (hφ_mean : ∫ z, φ z ∂(towerModeledMeasure T (R := R) ν) = 0) :
    ∫ x : Λ, birkhoffSum T φ (R x) (x : M) ∂ν = 0 := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_ν
  have : IsProbabilityMeasure (YoungTower.measure ν R) := h.isProbabilityMeasure_towerMeasure
  have : IsProbabilityMeasure (towerModeledMeasure T (R := R) ν) :=
    h.isProbabilityMeasure_towerModeledMeasure
  let ψ : M → ℝ := fun z ↦ φ z + B_φ
  have hψ_nn : ∀ z : M, 0 ≤ ψ z := fun z ↦ by dsimp only [ψ]; linarith [neg_abs_le (φ z), hφ_bdd z]
  have hψ_m : Measurable ψ := hφ_m.add measurable_const
  have hφ_tower_int : Integrable (fun p : YoungTower R ↦ φ (towerProj T p))
      (YoungTower.measure ν R) :=
    Integrable.of_bound (hφ_m.comp (measurable_towerProj h.measurable_T)).aestronglyMeasurable B_φ
      (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using hφ_bdd _)
  have hψ_tower_int : Integrable (fun p : YoungTower R ↦ ψ (towerProj T p))
      (YoungTower.measure ν R) :=
    hφ_tower_int.add (integrable_const B_φ)
  have hφ_tower_mean : ∫ p, φ (towerProj T p) ∂(YoungTower.measure ν R) = 0 := by
    rw [towerModeledMeasure_def, integral_map (measurable_towerProj h.measurable_T).aemeasurable
      (towerModeledMeasure_def T ν ▸
        (Integrable.of_bound hφ_m.aestronglyMeasurable B_φ
          (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hφ_bdd z) :
            Integrable φ (towerModeledMeasure T (R := R) ν)).aestronglyMeasurable)] at hφ_mean
    exact hφ_mean
  have hψ_tower_int_val : ∫ p, ψ (towerProj T p) ∂(YoungTower.measure ν R) = B_φ := by
    change ∫ p, (φ (towerProj T p) + B_φ) ∂(YoungTower.measure ν R) = B_φ
    rw [integral_add hφ_tower_int (integrable_const B_φ), hφ_tower_mean, zero_add]
    simp
  have hR_pos : 0 < ∫ x : Λ, (R x : ℝ) ∂ν :=
    lt_of_lt_of_le zero_lt_one <| (by simp : (1 : ℝ) = ∫ _x : Λ, (1 : ℝ) ∂ν).trans_le
      (integral_mono (integrable_const 1) h.integrable_R fun x ↦ by exact_mod_cast h.one_le_R x)
  have hlin_raw : ∫⁻ p : YoungTower R, ENNReal.ofReal (ψ (towerProj T p))
      ∂(YoungTower.rawMeasure ν R) = ENNReal.ofReal ((∫ x : Λ, (R x : ℝ) ∂ν) * B_φ) := by
    have hsmul : ∫⁻ p : YoungTower R, ENNReal.ofReal (ψ (towerProj T p)) ∂(YoungTower.measure ν R) =
        ENNReal.ofReal B_φ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hψ_tower_int
        (ae_of_all _ fun p ↦ hψ_nn _), hψ_tower_int_val]
    rw [YoungTower.measure_def, lintegral_smul_measure, smul_eq_mul,
      lintegral_roof_eq_ofReal_excur h.integrable_R] at hsmul
    have h1 := congrArg (ENNReal.ofReal (∫ x : Λ, (R x : ℝ) ∂ν) * ·) hsmul
    rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hR_pos).ne'
      ENNReal.ofReal_ne_top, one_mul, ← ENNReal.ofReal_mul hR_pos.le] at h1
    exact h1
  have hlin_base : ∫⁻ p : YoungTower R, ENNReal.ofReal (ψ (towerProj T p))
      ∂(YoungTower.rawMeasure ν R) =
      ∫⁻ x : Λ, ENNReal.ofReal (birkhoffSum T ψ (R x) (x : M)) ∂ν := by
    have hf_m : Measurable (fun p : YoungTower R ↦ ENNReal.ofReal (ψ (towerProj T p))) :=
      ENNReal.measurable_ofReal.comp (hψ_m.comp (measurable_towerProj h.measurable_T))
    have hraw_eq : YoungTower.rawMeasure ν R =
        Measure.sum fun k : ℕ ↦ (ν.comap ((↑) : { x : Λ // k < R x } → Λ)).map
          fun x : { x : Λ // k < R x } ↦ (⟨x.1, k, x.2⟩ : YoungTower R) := by
      refine Measure.ext fun S hS ↦ ?_
      rw [YoungTower.rawMeasure_apply h.measurable_R hS, Measure.sum_apply _ hS]
      refine tsum_congr fun k ↦ ?_
      have hkm : MeasurableSet { x : Λ | k < R x } :=
        measurableSet_lt measurable_const h.measurable_R
      have hmi : Measurable (fun x : { x : Λ // k < R x } ↦ (⟨x.1, k, x.2⟩ : YoungTower R)) :=
        YoungTower.measurable_mk measurable_subtype_coe measurable_const (fun x ↦ x.2)
      rw [Measure.map_apply hmi hS, Measure.comap_apply ((↑) : { x : Λ // k < R x } → Λ)
        Subtype.coe_injective
        (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hkm).measurableSet_image' hs) ν (hmi hS)]
      refine congrArg ν (Set.ext fun x ↦ ?_)
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hx, hxS⟩ ↦ ⟨⟨x, hx⟩, hxS, rfl⟩,
        fun ⟨⟨y, hy⟩, hyS, hyx⟩ ↦ by subst hyx; exact ⟨hy, hyS⟩⟩
    rw [hraw_eq, lintegral_sum_measure]
    have hterm : ∀ k : ℕ,
        ∫⁻ p, ENNReal.ofReal (ψ (towerProj T p))
          ∂((ν.comap ((↑) : { x : Λ // k < R x } → Λ)).map
            fun x : { x : Λ // k < R x } ↦ (⟨x.1, k, x.2⟩ : YoungTower R)) =
        ∫⁻ x : Λ, ({ y : Λ | k < R y }).indicator
          (fun y : Λ ↦ ENNReal.ofReal (ψ (T^[k] (y : M)))) x ∂ν := fun k ↦ by
      have hkm : MeasurableSet { x : Λ | k < R x } :=
        measurableSet_lt measurable_const h.measurable_R
      have hmi : Measurable (fun x : { x : Λ // k < R x } ↦ (⟨x.1, k, x.2⟩ : YoungTower R)) :=
        YoungTower.measurable_mk measurable_subtype_coe measurable_const (fun x ↦ x.2)
      calc ∫⁻ p, ENNReal.ofReal (ψ (towerProj T p))
            ∂((ν.comap ((↑) : { x : Λ // k < R x } → Λ)).map
              fun x : { x : Λ // k < R x } ↦ (⟨x.1, k, x.2⟩ : YoungTower R))
        _ = ∫⁻ a : { x : Λ // k < R x },
              ENNReal.ofReal (ψ (T^[k] ((a.1 : Λ) : M)))
                ∂(ν.comap ((↑) : { x : Λ // k < R x } → Λ)) := by
            rw [lintegral_map hf_m hmi]
            exact lintegral_congr fun a ↦ by rw [towerProj_mk]
        _ = ∫⁻ x in { y : Λ | k < R y }, ENNReal.ofReal (ψ (T^[k] (x : M))) ∂ν :=
            lintegral_subtype_comap hkm (fun y : Λ ↦ ENNReal.ofReal (ψ (T^[k] (y : M))))
        _ = ∫⁻ x : Λ, ({ y : Λ | k < R y }).indicator
              (fun y : Λ ↦ ENNReal.ofReal (ψ (T^[k] (y : M)))) x ∂ν :=
            (lintegral_indicator hkm _).symm
    simp_rw [hterm]
    have htsum_lin := lintegral_tsum (μ := ν)
      (f := fun k (x : Λ) ↦ ({ y : Λ | k < R y }).indicator
        (fun y : Λ ↦ ENNReal.ofReal (ψ (T^[k] (y : M)))) x)
      fun k ↦ ((ENNReal.measurable_ofReal.comp
        (hψ_m.comp ((h.measurable_T.iterate k).comp measurable_subtype_coe))).indicator
        (measurableSet_lt measurable_const h.measurable_R)).aemeasurable
    rw [← htsum_lin]
    refine lintegral_congr fun x ↦ ?_
    rw [tsum_eq_sum (s := Finset.range (R x)) fun k hk ↦ by
      have hk' : ¬ k < R x := by simpa [Finset.mem_range] using hk
      simp [hk']]
    have hsum_eq : ∑ k ∈ Finset.range (R x),
        ({ y : Λ | k < R y }).indicator (fun y : Λ ↦ ENNReal.ofReal (ψ (T^[k] (y : M)))) x =
        ∑ k ∈ Finset.range (R x), ENNReal.ofReal (ψ (T^[k] (x : M))) :=
      Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem (Finset.mem_range.mp hk) _
    rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hψ_nn _]
    rfl
  have hΦR_m : Measurable (fun x : Λ ↦ birkhoffSum T φ (R x) (x : M)) :=
    measurable_comp_nat_index h.measurable_R
      (g := fun n (x : Λ) ↦ birkhoffSum T φ n (x : M)) fun n ↦ by
        unfold birkhoffSum
        exact Finset.measurable_sum _ fun i _ ↦
          hφ_m.comp ((h.measurable_T.iterate i).comp measurable_subtype_coe)
  have hΦR_int : Integrable (fun x : Λ ↦ birkhoffSum T φ (R x) (x : M)) ν := by
    refine Integrable.mono' (h.integrable_R.const_mul B_φ) hΦR_m.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |birkhoffSum T φ (R x) (x : M)|
      _ ≤ ∑ i ∈ Finset.range (R x), |φ (T^[i] (x : M))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (R x), B_φ := Finset.sum_le_sum fun i _ ↦ hφ_bdd _
      _ = B_φ * (R x : ℝ) := by simp [mul_comm]
  have hBS_ψ_eq : ∀ x : Λ,
      birkhoffSum T ψ (R x) (x : M) = birkhoffSum T φ (R x) (x : M) + B_φ * (R x : ℝ) :=
      fun x ↦ by
    unfold birkhoffSum
    dsimp only [ψ]
    rw [Finset.sum_add_distrib]
    simp [mul_comm]
  have hBS_ψ_int : Integrable (fun x : Λ ↦ birkhoffSum T ψ (R x) (x : M)) ν :=
    (integrable_congr (ae_of_all _ hBS_ψ_eq)).mpr (hΦR_int.add (h.integrable_R.const_mul B_φ))
  have hBS_ψ_nn : ∀ x : Λ, 0 ≤ birkhoffSum T ψ (R x) (x : M) :=
    fun x ↦ Finset.sum_nonneg fun i _ ↦ hψ_nn _
  have hofReal_eq : ENNReal.ofReal (∫ x : Λ, birkhoffSum T ψ (R x) (x : M) ∂ν) =
      ENNReal.ofReal ((∫ x : Λ, (R x : ℝ) ∂ν) * B_φ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hBS_ψ_int (ae_of_all _ hBS_ψ_nn), ← hlin_base,
      hlin_raw]
  have hint_eq : ∫ x : Λ, birkhoffSum T ψ (R x) (x : M) ∂ν =
      (∫ x : Λ, (R x : ℝ) ∂ν) * B_φ := by
    have hto := congrArg ENNReal.toReal hofReal_eq
    rwa [ENNReal.toReal_ofReal (integral_nonneg hBS_ψ_nn),
      ENNReal.toReal_ofReal (mul_nonneg hR_pos.le hBφ)] at hto
  rw [integral_congr_ae (ae_of_all _ hBS_ψ_eq),
    integral_add hΦR_int (h.integrable_R.const_mul B_φ), integral_const_mul] at hint_eq
  linarith

private lemma integrable_roofEnvelope_quot
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1) :
    Integrable (roofEnvelope fbar h.quotRoof ρ) νbar := by
  have : IsProbabilityMeasure νbar := h.gibbsMarkov.isProbabilityMeasure_inv
  have hVm : Measurable (roofEnvelope fbar h.quotRoof ρ) :=
    measurable_roofEnvelope h.gibbsMarkov.measurable_f h.measurable_quotRoof ρ
  refine ⟨hVm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ roofEnvelope_nonneg _ _ _ y)]
  have hae_good : ∀ᵐ y ∂νbar, y ∈ GoodRoofSet fbar h.quotRoof ρ := ae_iff.mpr
    (measure_compl_goodRoofSet_eq_zero h.gibbsMarkov.measurePreserving_inv
      h.measurable_quotRoof h.integrable_quotRoof hρ_pos hρ_lt1)
  have hle_sum : ∫⁻ y, ENNReal.ofReal (roofEnvelope fbar h.quotRoof ρ y) ∂νbar ≤
      ∑' i : ℕ, ∫⁻ y, ENNReal.ofReal ((h.quotRoof (fbar^[i] y) : ℝ) * ρ ^ i) ∂νbar := by
    have htsum_lin := lintegral_tsum (μ := νbar)
      (f := fun i (y : Q) ↦ ENNReal.ofReal ((h.quotRoof (fbar^[i] y) : ℝ) * ρ ^ i))
      fun i ↦ (ENNReal.measurable_ofReal.comp
        ((measurable_from_top.comp
          (h.measurable_quotRoof.comp (h.gibbsMarkov.measurable_f.iterate i))).mul_const
          (ρ ^ i))).aemeasurable
    rw [← htsum_lin]
    refine lintegral_mono_ae (hae_good.mono fun y hy ↦ ?_)
    have hs := hasSum_roofEnvelope hρ_pos hy
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs.summable, hs.tsum_eq]
  have hterm : ∀ i : ℕ,
      ∫⁻ y, ENNReal.ofReal ((h.quotRoof (fbar^[i] y) : ℝ) * ρ ^ i) ∂νbar =
        (∫⁻ y, (h.quotRoof y : ℝ≥0∞) ∂νbar) * (ENNReal.ofReal ρ) ^ i := fun i ↦ by
    have hmul : (fun y : Q ↦ ENNReal.ofReal ((h.quotRoof (fbar^[i] y) : ℝ) * ρ ^ i)) =
        fun y : Q ↦ (h.quotRoof (fbar^[i] y) : ℝ≥0∞) * (ENNReal.ofReal ρ) ^ i :=
      funext fun _ ↦ by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow hρ_pos.le]
    rw [hmul, lintegral_mul_const
      (f := fun y : Q ↦ (h.quotRoof (fbar^[i] y) : ℝ≥0∞)) _
      (measurable_from_top.comp
        (h.measurable_quotRoof.comp (h.gibbsMarkov.measurable_f.iterate i))),
      (h.gibbsMarkov.measurePreserving_inv.iterate i).lintegral_comp
        (f := fun y : Q ↦ (h.quotRoof y : ℝ≥0∞))
        (measurable_from_top.comp h.measurable_quotRoof)]
  simp_rw [hterm] at hle_sum
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
    lintegral_roof_eq_ofReal_excur h.integrable_quotRoof] at hle_sum
  exact lt_of_le_of_lt hle_sum (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hρ_lt1))))

private lemma baseIncl_map_iterate_sum_roof
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {φ : M → ℝ} (x : Λ) :
    ∀ m_ret : ℕ,
      h.towerMap^[∑ i ∈ Finset.range m_ret, R (f^[i] x)]
        (YoungTower.baseIncl h.one_le_R x) =
        YoungTower.baseIncl h.one_le_R (f^[m_ret] x) ∧
      birkhoffSum h.towerMap (φ ∘ towerProj T (R := R))
        (∑ i ∈ Finset.range m_ret, R (f^[i] x)) (YoungTower.baseIncl h.one_le_R x) =
        birkhoffSum f (fun z : Λ ↦ birkhoffSum T φ (R z) (z : M)) m_ret x
  | 0 => by simp [birkhoffSum_zero]
  | m_ret + 1 => by
    rcases h.baseIncl_map_iterate_sum_roof (φ := φ) x m_ret with ⟨hmap_m, hbs_m⟩
    have hcol_bs : ∀ z : Λ,
        birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) (R z)
          (YoungTower.baseIncl h.one_le_R z) = birkhoffSum T φ (R z) (z : M) := fun z ↦ by
      unfold birkhoffSum
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < R z := Finset.mem_range.mp hi
      rw [Function.comp_apply, towerMap_def,
        YoungTower.map_iterate_of_lt f h.one_le_R hi_lt, towerProj_mk]
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_range_succ, Nat.add_comm _ (R (f^[m_ret] x)), Function.iterate_add_apply,
        hmap_m, towerMap_def, YoungTower.map_iterate_return, Function.iterate_succ_apply']
    · rw [Finset.sum_range_succ, birkhoffSum_add_eq_aux, hbs_m, hmap_m, hcol_bs,
        birkhoffSum_succ, Pi.add_apply, Function.comp_apply]

/-- **Sinai–Bowen Hyperbolic Coboundary Reduction**: Given a centered bounded `η`-Hölder observable
`φ : M → ℝ` on a hyperbolic Young tower, produces `ρ, γ ∈ (0, 1)` (`β₁ ^ γ = ρ`), constants
`C₀ > 0`, `C_u ≥ 0`, `C_err ≥ 0`, a base coboundary `u_sb : Λ → ℝ`, and a centered measurable
quotient observable `Φbar : Q → ℝ` satisfying `IsSinaiBowenObs`, base cohomology on
`πbar ⁻¹' GoodRoofSet`, and the uniform excursion Birkhoff-sum error bound on `YoungTower R`. -/
theorem exists_sinaiBowen_reduction
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {Rj : J → ℕ} (hRj_eq : ∀ j, ∀ y ∈ P j, h.quotRoof y = Rj j)
    {η B_φ C_φ : ℝ} (hη : 0 < η) (hBφ : 0 ≤ B_φ) (hCφ : 0 ≤ C_φ) {φ : M → ℝ}
    (hφ_m : Measurable φ) (hφ_bdd : ∀ z, |φ z| ≤ B_φ)
    (hφ_hol : ∀ z₁ z₂, |φ z₁ - φ z₂| ≤ C_φ * dist z₁ z₂ ^ η)
    (hφ_mean : ∫ z, φ z ∂(towerModeledMeasure T (R := R) ν) = 0) :
    ∃ (ρ γ C₀ C_u C_err : ℝ) (u_sb : Λ → ℝ) (Φbar : Q → ℝ),
      let S := GoodRoofSet fbar h.quotRoof ρ
      let V := roofEnvelope fbar h.quotRoof ρ
      0 < ρ ∧ ρ < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ β₁ ^ γ = ρ ∧
      0 < C₀ ∧ 0 ≤ C_u ∧ 0 ≤ C_err ∧
      Measurable u_sb ∧ Measurable Φbar ∧
      (∀ x : Λ, |u_sb x| ≤ C_u * V (πbar x)) ∧
      (∀ x : Λ, πbar x ∈ S →
        birkhoffSum T φ (R x) (x : M) = Φbar (πbar x) - u_sb (f x) + u_sb x) ∧
      ∫ w, Φbar w ∂νbar = 0 ∧
      h.gibbsMarkov.IsSinaiBowenObs h.quotRoof Rj ρ γ C₀ Φbar ∧
      (∀ (n : ℕ) (p : YoungTower R), (h.quotTowerProj p).baseProj ∈ S →
        |birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) n p -
            birkhoffSum fbar Φbar
              (YoungTower.returnCount fbar h.one_le_quotRoof n (h.quotTowerProj p))
              (h.quotTowerProj p).baseProj| ≤
          C_err * (V (h.quotTowerProj p).baseProj +
            V (fbar^[YoungTower.returnCount fbar h.one_le_quotRoof n (h.quotTowerProj p)]
              (h.quotTowerProj p).baseProj))) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_ν
  have : IsProbabilityMeasure νbar := h.gibbsMarkov.isProbabilityMeasure_inv
  have hβ₁_pos : 0 < β₁ := h.gibbsMarkov.beta_pos
  have hβ₁_lt : β₁ < 1 := h.gibbsMarkov.beta_lt_one
  have hK1 : 1 ≤ K := h.one_le_K
  set η₀ : ℝ := min η 1
  have hη₀_pos : 0 < η₀ := lt_min hη zero_lt_one
  have hη₀_le1 : η₀ ≤ 1 := min_le_right _ _
  set C_hol : ℝ := C_φ + 2 * B_φ
  have hChol_nn : 0 ≤ C_hol := by positivity
  have hφ_hol₀ : ∀ z₁ z₂ : M, |φ z₁ - φ z₂| ≤ C_hol * dist z₁ z₂ ^ η₀ :=
    holder_exponent_shrink_aux hη hBφ hCφ hφ_bdd hφ_hol
  set γ : ℝ := η₀ / 4
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_le1 : γ ≤ 1 := by dsimp only [γ]; linarith
  set ρ : ℝ := β₁ ^ γ
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hβ₁_pos γ
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one hβ₁_pos.le hβ₁_lt hγ_pos
  have hβ_pow_η₀ : ∀ k : ℕ, (β₁ ^ k) ^ η₀ = ρ ^ (4 * k) := fun k ↦ by
    rw [← Real.rpow_natCast β₁ k, ← Real.rpow_mul hβ₁_pos.le,
      show (k : ℝ) * η₀ = γ * ((4 * k : ℕ) : ℝ) by push_cast; dsimp only [γ]; ring,
      Real.rpow_mul hβ₁_pos.le, Real.rpow_natCast]
  rcases h.unstableSection_spec with ⟨hσ_π, hσ_wu, _, hσ_m⟩
  let σ_sec := h.unstableSection
  let S := GoodRoofSet fbar h.quotRoof ρ
  let V := roofEnvelope fbar h.quotRoof ρ
  have hSm : MeasurableSet S :=
    measurableSet_goodRoofSet h.gibbsMarkov.measurable_f h.measurable_quotRoof ρ
  let Φ_R : Λ → ℝ := fun x ↦ birkhoffSum T φ (R x) (x : M)
  have hΦR_m : Measurable Φ_R :=
    measurable_comp_nat_index h.measurable_R
      (g := fun n (x : Λ) ↦ birkhoffSum T φ n (x : M)) fun n ↦ by
        unfold birkhoffSum
        exact Finset.measurable_sum _ fun i _ ↦
          hφ_m.comp ((h.measurable_T.iterate i).comp measurable_subtype_coe)
  have hΦR_bdd : ∀ x : Λ, |Φ_R x| ≤ B_φ * (R x : ℝ) := fun x ↦ by
    calc |Φ_R x| ≤ ∑ i ∈ Finset.range (R x), |φ (T^[i] (x : M))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (R x), B_φ := Finset.sum_le_sum fun i _ ↦ hφ_bdd _
      _ = B_φ * (R x : ℝ) := by simp [mul_comm]
  set D_s : ℝ := C_hol * (K ^ 2 * (1 + β₁)) ^ η₀
  have hDs_nn : 0 ≤ D_s := by positivity
  have hstable_step : ∀ (z₁ z₂ : Λ), πbar z₁ = πbar z₂ → ∀ k : ℕ,
      |Φ_R (f^[k] z₁) - Φ_R (f^[k] z₂)| ≤
        D_s * (h.quotRoof (fbar^[k] (πbar z₁)) : ℝ) * ρ ^ (4 * k) := fun z₁ z₂ hπeq k ↦ by
    have hws : z₂ ∈ Ws z₁ := (h.πbar_eq_iff z₁ z₂).mp hπeq
    have hπk : πbar (f^[k] z₁) = fbar^[k] (πbar z₁) := (h.semiconj_πbar.iterate_right k) z₁
    have hπk₂ : πbar (f^[k] z₂) = fbar^[k] (πbar z₁) := by
      rw [(h.semiconj_πbar.iterate_right k) z₂, hπeq]
    have hRk₁ : R (f^[k] z₁) = h.quotRoof (fbar^[k] (πbar z₁)) := by
      rw [← h.quotRoof_apply (f^[k] z₁), hπk]
    have hRk₂ : R (f^[k] z₂) = R (f^[k] z₁) :=
      h.roof_eq_of_πbar_eq (hπk₂.trans hπk.symm)
    dsimp only [Φ_R]
    rw [hRk₂]
    unfold birkhoffSum
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ ℓ ∈ Finset.range (R (f^[k] z₁)),
        |φ (T^[ℓ] ((f^[k] z₁ : Λ) : M)) - φ (T^[ℓ] ((f^[k] z₂ : Λ) : M))| ≤
          D_s * ρ ^ (4 * k) := fun ℓ hℓ ↦ by
      have hℓ_le : ℓ ≤ min (R (f^[k] z₁)) (R (f^[k] z₂)) := by
        rw [hRk₂, min_self]; exact (Finset.mem_range.mp hℓ).le
      have hd1 : dist ((f^[k] z₁ : Λ) : M) ((f^[k] z₂ : Λ) : M) ≤ K * β₁ ^ k := by
        rw [dist_comm]; exact h.stable_contract hws k
      have hd2 : dist ((f (f^[k] z₁) : Λ) : M) ((f (f^[k] z₂) : Λ) : M) ≤
          K * β₁ ^ (k + 1) := by
        rw [← Function.iterate_succ_apply' f k z₁, ← Function.iterate_succ_apply' f k z₂,
          dist_comm]
        exact h.stable_contract hws (k + 1)
      have hdlip : dist (T^[ℓ] ((f^[k] z₁ : Λ) : M)) (T^[ℓ] ((f^[k] z₂ : Λ) : M)) ≤
          (K ^ 2 * (1 + β₁)) * β₁ ^ k := by
        calc dist (T^[ℓ] ((f^[k] z₁ : Λ) : M)) (T^[ℓ] ((f^[k] z₂ : Λ) : M))
          _ ≤ K * (dist ((f^[k] z₁ : Λ) : M) ((f^[k] z₂ : Λ) : M) +
                dist ((f (f^[k] z₁) : Λ) : M) ((f (f^[k] z₂) : Λ) : M)) :=
              h.excursion_lip _ _ ℓ hℓ_le
          _ ≤ K * (K * β₁ ^ k + K * β₁ ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) (by linarith)
          _ = (K ^ 2 * (1 + β₁)) * β₁ ^ k := by rw [pow_succ]; ring
      calc |φ (T^[ℓ] ((f^[k] z₁ : Λ) : M)) - φ (T^[ℓ] ((f^[k] z₂ : Λ) : M))|
        _ ≤ C_hol * dist (T^[ℓ] ((f^[k] z₁ : Λ) : M)) (T^[ℓ] ((f^[k] z₂ : Λ) : M)) ^ η₀ :=
            hφ_hol₀ _ _
        _ ≤ C_hol * ((K ^ 2 * (1 + β₁)) * β₁ ^ k) ^ η₀ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdlip hη₀_pos.le) hChol_nn
        _ = D_s * ρ ^ (4 * k) := by
            rw [Real.mul_rpow (by positivity) (pow_nonneg hβ₁_pos.le k), hβ_pow_η₀ k]
            dsimp only [D_s]; ring
    calc |∑ ℓ ∈ Finset.range (R (f^[k] z₁)),
            (φ (T^[ℓ] ((f^[k] z₁ : Λ) : M)) - φ (T^[ℓ] ((f^[k] z₂ : Λ) : M)))|
      _ ≤ ∑ ℓ ∈ Finset.range (R (f^[k] z₁)),
            |φ (T^[ℓ] ((f^[k] z₁ : Λ) : M)) - φ (T^[ℓ] ((f^[k] z₂ : Λ) : M))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ℓ ∈ Finset.range (R (f^[k] z₁)), D_s * ρ ^ (4 * k) := Finset.sum_le_sum hterm
      _ = D_s * (h.quotRoof (fbar^[k] (πbar z₁)) : ℝ) * ρ ^ (4 * k) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hRk₁]; ring
  have hstable_sum : ∀ (z₁ z₂ : Λ), πbar z₁ = πbar z₂ → πbar z₁ ∈ S →
      Summable (fun k : ℕ ↦ Φ_R (f^[k] z₁) - Φ_R (f^[k] z₂)) ∧
        (∑' k : ℕ, |Φ_R (f^[k] z₁) - Φ_R (f^[k] z₂)|) ≤ D_s * V (πbar z₁) :=
      fun z₁ z₂ hπeq hyS ↦ by
    have hv_hs := (hasSum_roofEnvelope hρ_pos hyS).mul_left D_s
    have hle : ∀ k : ℕ, |Φ_R (f^[k] z₁) - Φ_R (f^[k] z₂)| ≤
        D_s * ((h.quotRoof (fbar^[k] (πbar z₁)) : ℝ) * ρ ^ k) := fun k ↦ by
      have hpow : ρ ^ (4 * k) ≤ ρ ^ k :=
        pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le (by omega)
      exact (hstable_step z₁ z₂ hπeq k).trans
        ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring))
    have hsum_abs : Summable (fun k : ℕ ↦ |Φ_R (f^[k] z₁) - Φ_R (f^[k] z₂)|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle hv_hs.summable
    have hsum : Summable (fun k : ℕ ↦ Φ_R (f^[k] z₁) - Φ_R (f^[k] z₂)) :=
      Summable.of_norm_bounded hv_hs.summable fun k ↦ by rw [Real.norm_eq_abs]; exact hle k
    exact ⟨hsum, (Summable.tsum_le_tsum hle hsum_abs hv_hs.summable).trans_eq hv_hs.tsum_eq⟩
  let u_sb : Λ → ℝ := fun x ↦
    @dite ℝ (πbar x ∈ S) (Classical.propDecidable _)
      (fun _ ↦ ∑' k : ℕ, (Φ_R (f^[k] x) - Φ_R (f^[k] (σ_sec (πbar x)))))
      (fun _ ↦ 0)
  let Φbar : Q → ℝ := fun w ↦
    @dite ℝ (w ∈ S) (Classical.propDecidable _)
      (fun _ ↦ Φ_R (σ_sec w) +
        ∑' k : ℕ, (Φ_R (f^[k + 1] (σ_sec w)) - Φ_R (f^[k] (σ_sec (fbar w)))))
      (fun _ ↦ 0)
  have hf_m : Measurable f := h.measurePreserving_f.measurable
  have hu_m : Measurable u_sb := by
    classical
    let u_part : ℕ → Λ → ℝ := fun N x ↦
      if πbar x ∈ S then ∑ k ∈ Finset.range N, (Φ_R (f^[k] x) - Φ_R (f^[k] (σ_sec (πbar x))))
      else 0
    refine measurable_of_tendsto_metrizable (f := u_part)
      (fun N ↦ Measurable.ite (h.measurable_πbar hSm)
        (Finset.measurable_sum _ fun k _ ↦
          (hΦR_m.comp (hf_m.iterate k)).sub
            (hΦR_m.comp ((hf_m.iterate k).comp (hσ_m.comp h.measurable_πbar))))
        measurable_const)
      (tendsto_pi_nhds.mpr fun x ↦ ?_)
    by_cases hxS : πbar x ∈ S
    · have hs := (hstable_sum x (σ_sec (πbar x)) (hσ_π (πbar x)).symm hxS).1
      dsimp only [u_part, u_sb]
      simp only [hxS, ↓reduceIte, ↓reduceDIte]
      exact hs.hasSum.tendsto_sum_nat
    · dsimp only [u_part, u_sb]
      simp only [hxS, ↓reduceIte, ↓reduceDIte]
      exact tendsto_const_nhds
  have hΦbar_m : Measurable Φbar := by
    classical
    let Φ_part : ℕ → Q → ℝ := fun N w ↦
      if w ∈ S then Φ_R (σ_sec w) +
        ∑ k ∈ Finset.range N, (Φ_R (f^[k + 1] (σ_sec w)) - Φ_R (f^[k] (σ_sec (fbar w))))
      else 0
    refine measurable_of_tendsto_metrizable (f := Φ_part)
      (fun N ↦ Measurable.ite hSm
        ((hΦR_m.comp hσ_m).add (Finset.measurable_sum _ fun k _ ↦
          (hΦR_m.comp ((hf_m.iterate (k + 1)).comp hσ_m)).sub
            (hΦR_m.comp ((hf_m.iterate k).comp (hσ_m.comp h.gibbsMarkov.measurable_f)))))
        measurable_const)
      (tendsto_pi_nhds.mpr fun w ↦ ?_)
    by_cases hwS : w ∈ S
    · have hfwS : fbar w ∈ S := (mem_goodRoofSet_iff_fbar hρ_pos w).mp hwS
      have hπ_fw : πbar (f (σ_sec w)) = πbar (σ_sec (fbar w)) := by
        rw [h.semiconj_πbar (σ_sec w), hσ_π w, hσ_π (fbar w)]
      have hs := (hstable_sum (f (σ_sec w)) (σ_sec (fbar w)) hπ_fw
        (by rw [h.semiconj_πbar, hσ_π]; exact hfwS)).1
      have hs' : Summable (fun k : ℕ ↦
          Φ_R (f^[k + 1] (σ_sec w)) - Φ_R (f^[k] (σ_sec (fbar w)))) :=
        hs.congr fun k ↦ by rw [Function.iterate_succ_apply]
      dsimp only [Φ_part, Φbar]
      simp only [hwS, ↓reduceIte, ↓reduceDIte]
      exact hs'.hasSum.tendsto_sum_nat.const_add (Φ_R (σ_sec w))
    · dsimp only [Φ_part, Φbar]
      simp only [hwS, ↓reduceIte, ↓reduceDIte]
      exact tendsto_const_nhds
  have hu_bdd : ∀ x : Λ, |u_sb x| ≤ D_s * V (πbar x) := fun x ↦ by
    classical
    dsimp only [u_sb]
    by_cases hxS : πbar x ∈ S
    · simp only [hxS, ↓reduceDIte]
      have hs := hstable_sum x (σ_sec (πbar x)) (hσ_π (πbar x)).symm hxS
      exact (abs_tsum_le_tsum_abs_aux hs.1).trans hs.2
    · simp only [hxS, ↓reduceDIte, abs_zero]
      exact mul_nonneg hDs_nn (roofEnvelope_nonneg _ _ _ _)
  have hcohom : ∀ x : Λ, πbar x ∈ S → Φ_R x = Φbar (πbar x) - u_sb (f x) + u_sb x :=
      fun x hxS ↦ by
    classical
    set w := πbar x
    have hfwS : fbar w ∈ S := (mem_goodRoofSet_iff_fbar hρ_pos w).mp hxS
    have hfxS : πbar (f x) ∈ S := by rw [h.semiconj_πbar]; exact hfwS
    have hs_x := (hstable_sum x (σ_sec w) (hσ_π w).symm hxS).1
    have hs_fx : Summable (fun k : ℕ ↦
        Φ_R (f^[k + 1] x) - Φ_R (f^[k] (σ_sec (fbar w)))) := by
      have h1 := (hstable_sum (f x) (σ_sec (fbar w))
        (by rw [h.semiconj_πbar, hσ_π]) hfxS).1
      exact h1.congr fun k ↦ by rw [Function.iterate_succ_apply]
    have hs_w : Summable (fun k : ℕ ↦
        Φ_R (f^[k + 1] (σ_sec w)) - Φ_R (f^[k] (σ_sec (fbar w)))) := by
      have h1 := (hstable_sum (f (σ_sec w)) (σ_sec (fbar w))
        (by rw [h.semiconj_πbar, hσ_π, hσ_π])
        (by rw [h.semiconj_πbar, hσ_π]; exact hfwS)).1
      exact h1.congr fun k ↦ by rw [Function.iterate_succ_apply]
    have hu_split : u_sb x = (Φ_R x - Φ_R (σ_sec w)) +
        ∑' k : ℕ, (Φ_R (f^[k + 1] x) - Φ_R (f^[k + 1] (σ_sec w))) := by
      change @dite ℝ (w ∈ S) (Classical.propDecidable _)
          (fun _ ↦ ∑' k : ℕ, (Φ_R (f^[k] x) - Φ_R (f^[k] (σ_sec w)))) (fun _ ↦ 0) = _
      simp only [hxS, ↓reduceDIte]
      exact hs_x.tsum_eq_zero_add
    have htail_eq : (∑' k : ℕ, (Φ_R (f^[k + 1] x) - Φ_R (f^[k + 1] (σ_sec w)))) =
        u_sb (f x) - ∑' k : ℕ, (Φ_R (f^[k + 1] (σ_sec w)) - Φ_R (f^[k] (σ_sec (fbar w)))) := by
      have hsub := hs_fx.tsum_sub hs_w
      have hlhs : (fun k : ℕ ↦ (Φ_R (f^[k + 1] x) - Φ_R (f^[k] (σ_sec (fbar w)))) -
          (Φ_R (f^[k + 1] (σ_sec w)) - Φ_R (f^[k] (σ_sec (fbar w))))) =
          fun k : ℕ ↦ Φ_R (f^[k + 1] x) - Φ_R (f^[k + 1] (σ_sec w)) := funext fun _ ↦ by ring
      rw [hlhs] at hsub
      rw [hsub]
      congr 1
      dsimp only [u_sb]
      simp only [hfxS, ↓reduceDIte]
      rw [h.semiconj_πbar x]
      exact tsum_congr fun k ↦ by rw [Function.iterate_succ_apply]
    have hΦw : Φbar w = Φ_R (σ_sec w) +
        ∑' k : ℕ, (Φ_R (f^[k + 1] (σ_sec w)) - Φ_R (f^[k] (σ_sec (fbar w)))) := by
      dsimp only [Φbar]
      simp only [hxS, ↓reduceDIte]
    rw [hu_split, htail_eq, hΦw]
    ring
  have hV_int : Integrable V νbar := h.integrable_roofEnvelope_quot hρ_pos hρ_lt1
  have hΦbar_mean : ∫ w, Φbar w ∂νbar = 0 := by
    have hmp_π : MeasurePreserving πbar ν νbar := ⟨h.measurable_πbar, h.map_πbar_ν⟩
    have hV_comp_int : Integrable (fun x : Λ ↦ V (πbar x)) ν :=
      hmp_π.integrable_comp_of_integrable hV_int
    have hu_int : Integrable u_sb ν :=
      Integrable.mono' (hV_comp_int.const_mul D_s) hu_m.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hu_bdd x)
    have huf_int : Integrable (fun x : Λ ↦ u_sb (f x)) ν :=
      h.measurePreserving_f.integrable_comp_of_integrable hu_int
    have hΦR_int : Integrable Φ_R ν :=
      Integrable.mono' (h.integrable_R.const_mul B_φ) hΦR_m.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hΦR_bdd x)
    have hae_S : ∀ᵐ x ∂ν, πbar x ∈ S :=
      hmp_π.quasiMeasurePreserving.ae (ae_iff.mpr
        (measure_compl_goodRoofSet_eq_zero h.gibbsMarkov.measurePreserving_inv
          h.measurable_quotRoof h.integrable_quotRoof hρ_pos hρ_lt1))
    have hae_Φcomp : (fun x : Λ ↦ Φbar (πbar x)) =ᵐ[ν] fun x ↦ Φ_R x + u_sb (f x) - u_sb x :=
      hae_S.mono fun x hx ↦ by linarith [hcohom x hx]
    have hint_map : ∫ w, Φbar w ∂νbar = ∫ x, Φbar (πbar x) ∂ν := by
      rw [← h.map_πbar_ν, integral_map h.measurable_πbar.aemeasurable
        (h.map_πbar_ν.symm ▸ hΦbar_m.aestronglyMeasurable)]
    have hint_uf : ∫ a : Λ, u_sb (f a) ∂ν = ∫ a : Λ, u_sb a ∂ν := by
      calc ∫ a : Λ, u_sb (f a) ∂ν
        _ = ∫ a : Λ, u_sb a ∂(ν.map f) :=
            (integral_map h.measurePreserving_f.measurable.aemeasurable
              (h.measurePreserving_f.map_eq.symm ▸ hu_m.aestronglyMeasurable)).symm
        _ = ∫ a : Λ, u_sb a ∂ν := by rw [h.measurePreserving_f.map_eq]
    have h1_int : Integrable (fun x : Λ ↦ Φ_R x + u_sb (f x)) ν := hΦR_int.add huf_int
    rw [hint_map, integral_congr_ae hae_Φcomp, integral_sub h1_int hu_int,
      integral_add hΦR_int huf_int,
      h.integral_induced_obs_eq_zero hφ_m hBφ hφ_bdd hφ_mean, hint_uf]
    ring
  set D_u0 : ℝ := C_hol * (2 * K ^ 2) ^ η₀
  set D_u1 : ℝ := 2 * C_hol * (K ^ 2 * (1 + β₁⁻¹)) ^ η₀
  set C₀ : ℝ := max 1 (max B_φ D_s + D_u0 + 2 * max D_u1 D_s)
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hSB : h.gibbsMarkov.IsSinaiBowenObs h.quotRoof Rj ρ γ C₀ Φbar := by
    refine ⟨hC₀_pos, fun j y ↦ ?_, fun j a b hVab ↦ ?_⟩
    · classical
      let gy := h.gibbsMarkov.inverseBranch j y.1
      have hgyS : gy ∈ S := (h.gibbsMarkov.inverseBranch_mem_goodRoofSet_iff hρ_pos j y.1).mpr y.2
      have hfgy : fbar gy = y.1 := h.gibbsMarkov.apply_inverseBranch j y.1
      have hR_gy : R (σ_sec gy) = Rj j := by
        rw [← h.quotRoof_apply, hσ_π gy]
        exact hRj_eq j gy (h.gibbsMarkov.inverseBranch_mem j y.1)
      have hΦ_gy : Φbar gy = Φ_R (σ_sec gy) +
          ∑' k : ℕ, (Φ_R (f^[k + 1] (σ_sec gy)) - Φ_R (f^[k] (σ_sec (fbar gy)))) := by
        dsimp only [Φbar]; simp only [hgyS, ↓reduceDIte]
      have htail_le : |∑' k : ℕ,
          (Φ_R (f^[k + 1] (σ_sec gy)) - Φ_R (f^[k] (σ_sec (fbar gy))))| ≤ D_s * V y.1 := by
        have hπ_eq : πbar (f (σ_sec gy)) = πbar (σ_sec (fbar gy)) := by
          rw [h.semiconj_πbar, hσ_π, hσ_π]
        have hs := hstable_sum (f (σ_sec gy)) (σ_sec (fbar gy)) hπ_eq
          (by rw [h.semiconj_πbar, hσ_π, hfgy]; exact y.2)
        have hcongr : (fun k : ℕ ↦
            Φ_R (f^[k + 1] (σ_sec gy)) - Φ_R (f^[k] (σ_sec (fbar gy)))) =
            fun k : ℕ ↦ Φ_R (f^[k] (f (σ_sec gy))) - Φ_R (f^[k] (σ_sec (fbar gy))) :=
          funext fun k ↦ by rw [Function.iterate_succ_apply]
        have hπ_gy : πbar (f (σ_sec gy)) = y.1 := by
          rw [h.semiconj_πbar, hσ_π, hfgy]
        rw [hcongr]
        exact (abs_tsum_le_tsum_abs_aux hs.1).trans (by simpa only [hπ_gy] using hs.2)
      calc |Φbar gy|
        _ ≤ |Φ_R (σ_sec gy)| +
              |∑' k : ℕ, (Φ_R (f^[k + 1] (σ_sec gy)) - Φ_R (f^[k] (σ_sec (fbar gy))))| := by
            rw [hΦ_gy]; exact abs_add_le _ _
        _ ≤ B_φ * (Rj j : ℝ) + D_s * V y.1 := by
            have hb1 := hΦR_bdd (σ_sec gy)
            rw [hR_gy] at hb1
            exact add_le_add hb1 htail_le
        _ ≤ max B_φ D_s * ((Rj j : ℝ) + V y.1) := by
            have := le_max_left B_φ D_s; have := le_max_right B_φ D_s
            have := Nat.cast_nonneg (α := ℝ) (Rj j)
            have := roofEnvelope_nonneg fbar h.quotRoof ρ y.1
            nlinarith
        _ ≤ C₀ * ((Rj j : ℝ) + V y.1) := by
            refine mul_le_mul_of_nonneg_right ?_
              (add_nonneg (Nat.cast_nonneg _) (roofEnvelope_nonneg _ _ _ _))
            have h1 : max B_φ D_s + D_u0 + 2 * max D_u1 D_s ≤ C₀ := le_max_right _ _
            have : 0 ≤ D_u0 := by dsimp only [D_u0]; positivity
            have : 0 ≤ max D_u1 D_s := le_max_of_le_right hDs_nn
            linarith
    · classical
      cases hsep : separationTime fbar P a.1 b.1 with
      | top =>
        have heq : a.1 = b.1 := h.gibbsMarkov.separates_points a.1 b.1 hsep
        rw [heq, sub_self, abs_zero]
        exact mul_nonneg
          (mul_nonneg hC₀_pos.le (add_nonneg (Nat.cast_nonneg _) (roofEnvelope_nonneg _ _ _ _)))
          (Real.rpow_nonneg dist_nonneg γ)
      | coe N =>
        let ga := h.gibbsMarkov.inverseBranch j a.1
        let gb := h.gibbsMarkov.inverseBranch j b.1
        have hdist_ab : dist a.1 b.1 ^ γ = ρ ^ N := by
          have hd : dist a.1 b.1 = β₁ ^ N := by
            rw [h.gibbsMarkov.dist_eq_symbolic, symbolicDist_def, hsep]
          rw [hd, ← Real.rpow_natCast β₁ N, ← Real.rpow_mul hβ₁_pos.le, mul_comm (N : ℝ) γ,
            Real.rpow_mul hβ₁_pos.le, Real.rpow_natCast]
        have hgaS : ga ∈ S := (h.gibbsMarkov.inverseBranch_mem_goodRoofSet_iff hρ_pos j a.1).mpr a.2
        have hgbS : gb ∈ S := (h.gibbsMarkov.inverseBranch_mem_goodRoofSet_iff hρ_pos j b.1).mpr b.2
        have hfga : fbar ga = a.1 := h.gibbsMarkov.apply_inverseBranch j a.1
        have hfgb : fbar gb = b.1 := h.gibbsMarkov.apply_inverseBranch j b.1
        have hsep_g : separationTime fbar P ga gb = ((N + 1 : ℕ) : ℕ∞) := by
          rw [separationTime_of_samePartitionPiece
              ⟨j, h.gibbsMarkov.inverseBranch_mem j a.1, h.gibbsMarkov.inverseBranch_mem j b.1⟩,
            hfga, hfgb, hsep, Nat.cast_add, Nat.cast_one, add_comm]
        have hR_ga : R (σ_sec ga) = Rj j := by
          rw [← h.quotRoof_apply, hσ_π ga]
          exact hRj_eq j ga (h.gibbsMarkov.inverseBranch_mem j a.1)
        have hR_gb : R (σ_sec gb) = Rj j := by
          rw [← h.quotRoof_apply, hσ_π gb]
          exact hRj_eq j gb (h.gibbsMarkov.inverseBranch_mem j b.1)
        have hhead : |Φ_R (σ_sec ga) - Φ_R (σ_sec gb)| ≤ D_u0 * (Rj j : ℝ) * ρ ^ N := by
          dsimp only [Φ_R]
          rw [hR_ga, hR_gb]
          unfold birkhoffSum
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ ℓ ∈ Finset.range (Rj j),
              |φ (T^[ℓ] ((σ_sec ga : Λ) : M)) - φ (T^[ℓ] ((σ_sec gb : Λ) : M))| ≤
                D_u0 * ρ ^ N := fun ℓ hℓ ↦ by
            have hℓ_le : ℓ ≤ min (R (σ_sec ga)) (R (σ_sec gb)) := by
              rw [hR_ga, hR_gb, min_self]; exact (Finset.mem_range.mp hℓ).le
            have hd0 : dist ((σ_sec gb : Λ) : M) ((σ_sec ga : Λ) : M) ≤ K * β₁ ^ N := by
              refine (h.unstable_contract (hσ_wu ga gb) 0 (N + 1) ?_).trans
                (mul_le_mul_of_nonneg_left
                  (pow_le_pow_of_le_one hβ₁_pos.le hβ₁_lt.le (Nat.le_succ N)) (by linarith))
              rw [hσ_π ga, hσ_π gb, hsep_g, Nat.zero_add]
            have hd1 : dist ((f (σ_sec gb) : Λ) : M) ((f (σ_sec ga) : Λ) : M) ≤ K * β₁ ^ N := by
              simpa only [Function.iterate_one] using
                h.unstable_contract (hσ_wu ga gb) 1 N
                  (by rw [hσ_π ga, hσ_π gb, hsep_g, Nat.add_comm 1 N])
            have hdlip : dist (T^[ℓ] ((σ_sec ga : Λ) : M)) (T^[ℓ] ((σ_sec gb : Λ) : M)) ≤
                (2 * K ^ 2) * β₁ ^ N := by
              calc dist (T^[ℓ] ((σ_sec ga : Λ) : M)) (T^[ℓ] ((σ_sec gb : Λ) : M))
                _ ≤ K * (dist ((σ_sec ga : Λ) : M) ((σ_sec gb : Λ) : M) +
                      dist ((f (σ_sec ga) : Λ) : M) ((f (σ_sec gb) : Λ) : M)) :=
                    h.excursion_lip _ _ ℓ hℓ_le
                _ ≤ K * (K * β₁ ^ N + K * β₁ ^ N) := by
                    rw [dist_comm ((σ_sec ga : Λ) : M), dist_comm ((f (σ_sec ga) : Λ) : M)]
                    exact mul_le_mul_of_nonneg_left (add_le_add hd0 hd1) (by linarith)
                _ = (2 * K ^ 2) * β₁ ^ N := by ring
            have hpow_le : ρ ^ (4 * N) ≤ ρ ^ N :=
              pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le (by omega)
            calc |φ (T^[ℓ] ((σ_sec ga : Λ) : M)) - φ (T^[ℓ] ((σ_sec gb : Λ) : M))|
              _ ≤ C_hol * dist (T^[ℓ] ((σ_sec ga : Λ) : M)) (T^[ℓ] ((σ_sec gb : Λ) : M)) ^ η₀ :=
                  hφ_hol₀ _ _
              _ ≤ C_hol * ((2 * K ^ 2) * β₁ ^ N) ^ η₀ :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdlip hη₀_pos.le)
                    hChol_nn
              _ = D_u0 * ρ ^ (4 * N) := by
                  rw [Real.mul_rpow (by positivity) (pow_nonneg hβ₁_pos.le N), hβ_pow_η₀ N]
                  dsimp only [D_u0]; ring
              _ ≤ D_u0 * ρ ^ N :=
                  mul_le_mul_of_nonneg_left hpow_le (by dsimp only [D_u0]; positivity)
          calc |∑ ℓ ∈ Finset.range (Rj j),
                  (φ (T^[ℓ] ((σ_sec ga : Λ) : M)) - φ (T^[ℓ] ((σ_sec gb : Λ) : M)))|
            _ ≤ ∑ ℓ ∈ Finset.range (Rj j),
                  |φ (T^[ℓ] ((σ_sec ga : Λ) : M)) - φ (T^[ℓ] ((σ_sec gb : Λ) : M))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ℓ ∈ Finset.range (Rj j), D_u0 * ρ ^ N := Finset.sum_le_sum hterm
            _ = D_u0 * (Rj j : ℝ) * ρ ^ N := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        let Δ_fn : Q → ℕ → ℝ := fun w k ↦
          Φ_R (f^[k + 1] (σ_sec w)) - Φ_R (f^[k] (σ_sec (fbar w)))
        have hs_a : Summable (Δ_fn ga) := by
          have h1 := (hstable_sum (f (σ_sec ga)) (σ_sec (fbar ga))
            (by rw [h.semiconj_πbar, hσ_π, hσ_π])
            (by rw [h.semiconj_πbar, hσ_π, hfga]; exact a.2)).1
          exact h1.congr fun k ↦ by dsimp only [Δ_fn]; rw [Function.iterate_succ_apply]
        have hs_b : Summable (Δ_fn gb) := by
          have h1 := (hstable_sum (f (σ_sec gb)) (σ_sec (fbar gb))
            (by rw [h.semiconj_πbar, hσ_π, hσ_π])
            (by rw [h.semiconj_πbar, hσ_π, hfgb]; exact b.2)).1
          exact h1.congr fun k ↦ by dsimp only [Δ_fn]; rw [Function.iterate_succ_apply]
        have hunst_pair : ∀ (z₁ z₂ : Λ) (m_i s_i : ℕ),
            z₂ ∈ Wu z₁ → 1 ≤ s_i →
            ((m_i + s_i : ℕ) : ℕ∞) ≤ separationTime fbar P (πbar z₁) (πbar z₂) →
            |Φ_R (f^[m_i] z₁) - Φ_R (f^[m_i] z₂)| ≤
              C_hol * (K ^ 2 * (1 + β₁⁻¹)) ^ η₀ *
                (R (f^[m_i] z₂) : ℝ) * ρ ^ (4 * s_i) :=
            fun z₁ z₂ m_i s_i hwu hs_i hsep_i ↦ by
          have hReq : R (f^[m_i] z₁) = R (f^[m_i] z₂) :=
            h.roof_iterate_eq_of_le_separationTime
              ((Nat.cast_le.mpr (by omega : m_i + 1 ≤ m_i + s_i)).trans hsep_i) m_i le_rfl
          dsimp only [Φ_R]
          rw [hReq]
          unfold birkhoffSum
          rw [← Finset.sum_sub_distrib]
          have hterm : ∀ ℓ ∈ Finset.range (R (f^[m_i] z₂)),
              |φ (T^[ℓ] ((f^[m_i] z₁ : Λ) : M)) - φ (T^[ℓ] ((f^[m_i] z₂ : Λ) : M))| ≤
                C_hol * (K ^ 2 * (1 + β₁⁻¹)) ^ η₀ * ρ ^ (4 * s_i) := fun ℓ hℓ ↦ by
            have hℓ_le : ℓ ≤ min (R (f^[m_i] z₁)) (R (f^[m_i] z₂)) := by
              rw [hReq, min_self]; exact (Finset.mem_range.mp hℓ).le
            have hd1 : dist ((f^[m_i] z₂ : Λ) : M) ((f^[m_i] z₁ : Λ) : M) ≤ K * β₁ ^ s_i :=
              h.unstable_contract hwu m_i s_i hsep_i
            have hd2 : dist ((f (f^[m_i] z₂) : Λ) : M) ((f (f^[m_i] z₁) : Λ) : M) ≤
                K * (β₁⁻¹ * β₁ ^ s_i) := by
              rw [← Function.iterate_succ_apply' f m_i z₂, ← Function.iterate_succ_apply' f m_i z₁]
              have h1 := h.unstable_contract hwu (m_i + 1) (s_i - 1)
                ((Nat.cast_le.mpr (by omega : (m_i + 1) + (s_i - 1) ≤ m_i + s_i)).trans hsep_i)
              have hpow : β₁ ^ (s_i - 1) = β₁⁻¹ * β₁ ^ s_i := by
                calc β₁ ^ (s_i - 1) = β₁⁻¹ * (β₁ * β₁ ^ (s_i - 1)) := by field_simp [hβ₁_pos.ne']
                  _ = β₁⁻¹ * β₁ ^ s_i := by rw [← pow_succ', Nat.sub_add_cancel hs_i]
              rwa [hpow] at h1
            have hdlip : dist (T^[ℓ] ((f^[m_i] z₁ : Λ) : M)) (T^[ℓ] ((f^[m_i] z₂ : Λ) : M)) ≤
                (K ^ 2 * (1 + β₁⁻¹)) * β₁ ^ s_i := by
              calc dist (T^[ℓ] ((f^[m_i] z₁ : Λ) : M)) (T^[ℓ] ((f^[m_i] z₂ : Λ) : M))
                _ ≤ K * (dist ((f^[m_i] z₁ : Λ) : M) ((f^[m_i] z₂ : Λ) : M) +
                      dist ((f (f^[m_i] z₁) : Λ) : M) ((f (f^[m_i] z₂) : Λ) : M)) :=
                    h.excursion_lip _ _ ℓ hℓ_le
                _ ≤ K * (K * β₁ ^ s_i + K * (β₁⁻¹ * β₁ ^ s_i)) := by
                    rw [dist_comm ((f^[m_i] z₁ : Λ) : M), dist_comm ((f (f^[m_i] z₁) : Λ) : M)]
                    exact mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) (by linarith)
                _ = (K ^ 2 * (1 + β₁⁻¹)) * β₁ ^ s_i := by ring
            calc |φ (T^[ℓ] ((f^[m_i] z₁ : Λ) : M)) - φ (T^[ℓ] ((f^[m_i] z₂ : Λ) : M))|
              _ ≤ C_hol * dist (T^[ℓ] ((f^[m_i] z₁ : Λ) : M))
                    (T^[ℓ] ((f^[m_i] z₂ : Λ) : M)) ^ η₀ := hφ_hol₀ _ _
              _ ≤ C_hol * ((K ^ 2 * (1 + β₁⁻¹)) * β₁ ^ s_i) ^ η₀ :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdlip hη₀_pos.le)
                    hChol_nn
              _ = C_hol * (K ^ 2 * (1 + β₁⁻¹)) ^ η₀ * ρ ^ (4 * s_i) := by
                  rw [Real.mul_rpow (by positivity) (pow_nonneg hβ₁_pos.le s_i), hβ_pow_η₀ s_i]
                  ring
          calc |∑ ℓ ∈ Finset.range (R (f^[m_i] z₂)),
                  (φ (T^[ℓ] ((f^[m_i] z₁ : Λ) : M)) - φ (T^[ℓ] ((f^[m_i] z₂ : Λ) : M)))|
            _ ≤ ∑ ℓ ∈ Finset.range (R (f^[m_i] z₂)),
                  |φ (T^[ℓ] ((f^[m_i] z₁ : Λ) : M)) - φ (T^[ℓ] ((f^[m_i] z₂ : Λ) : M))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ℓ ∈ Finset.range (R (f^[m_i] z₂)),
                  C_hol * (K ^ 2 * (1 + β₁⁻¹)) ^ η₀ * ρ ^ (4 * s_i) := Finset.sum_le_sum hterm
            _ = C_hol * (K ^ 2 * (1 + β₁⁻¹)) ^ η₀ * (R (f^[m_i] z₂) : ℝ) * ρ ^ (4 * s_i) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have hΔ_bound : ∀ k : ℕ,
            |Δ_fn ga k - Δ_fn gb k| ≤
              max D_u1 D_s * ((h.quotRoof (fbar^[k] a.1) : ℝ) * ρ ^ k +
                (h.quotRoof (fbar^[k] b.1) : ℝ) * ρ ^ k) * ρ ^ N := fun k ↦ by
          by_cases hkN : 2 * k < N
          · have hs1 : 1 ≤ N - k := by omega
            have hpow_le : ρ ^ (4 * (N - k)) ≤ ρ ^ N * ρ ^ k := by
              rw [← pow_add]
              exact pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le (by omega)
            have hp1 := hunst_pair (σ_sec ga) (σ_sec gb) (k + 1) (N - k) (hσ_wu ga gb) hs1
              (by rw [hσ_π ga, hσ_π gb, hsep_g]; exact Nat.cast_le.mpr (by omega))
            have hp2 := hunst_pair (σ_sec a.1) (σ_sec b.1) k (N - k) (hσ_wu a.1 b.1) hs1
              (by rw [hσ_π a.1, hσ_π b.1, hsep]; exact Nat.cast_le.mpr (by omega))
            have hR_b1 : R (f^[k + 1] (σ_sec gb)) = h.quotRoof (fbar^[k] b.1) := by
              rw [← h.quotRoof_apply, (h.semiconj_πbar.iterate_right (k + 1)) (σ_sec gb),
                hσ_π gb, Function.iterate_succ_apply, hfgb]
            have hR_b2 : R (f^[k] (σ_sec b.1)) = h.quotRoof (fbar^[k] b.1) := by
              rw [← h.quotRoof_apply, (h.semiconj_πbar.iterate_right k) (σ_sec b.1), hσ_π b.1]
            rw [hR_b1] at hp1
            rw [hR_b2] at hp2
            have hsplit : Δ_fn ga k - Δ_fn gb k =
                (Φ_R (f^[k + 1] (σ_sec ga)) - Φ_R (f^[k + 1] (σ_sec gb))) -
                (Φ_R (f^[k] (σ_sec a.1)) - Φ_R (f^[k] (σ_sec b.1))) := by
              dsimp only [Δ_fn]; rw [hfga, hfgb]; ring
            have hsum12 : |Δ_fn ga k - Δ_fn gb k| ≤
                D_u1 * ((h.quotRoof (fbar^[k] b.1) : ℝ) * ρ ^ k) * ρ ^ N := by
              rw [hsplit]
              calc |(Φ_R (f^[k + 1] (σ_sec ga)) - Φ_R (f^[k + 1] (σ_sec gb))) -
                      (Φ_R (f^[k] (σ_sec a.1)) - Φ_R (f^[k] (σ_sec b.1)))|
                _ ≤ |Φ_R (f^[k + 1] (σ_sec ga)) - Φ_R (f^[k + 1] (σ_sec gb))| +
                      |Φ_R (f^[k] (σ_sec a.1)) - Φ_R (f^[k] (σ_sec b.1))| := abs_sub _ _
                _ ≤ D_u1 * (h.quotRoof (fbar^[k] b.1) : ℝ) * ρ ^ (4 * (N - k)) := by
                    dsimp only [D_u1]; linarith [hp1, hp2]
                _ ≤ D_u1 * (h.quotRoof (fbar^[k] b.1) : ℝ) * (ρ ^ N * ρ ^ k) :=
                    mul_le_mul_of_nonneg_left hpow_le (by dsimp only [D_u1]; positivity)
                _ = D_u1 * ((h.quotRoof (fbar^[k] b.1) : ℝ) * ρ ^ k) * ρ ^ N := by ring
            refine hsum12.trans ?_
            have hDu_le : D_u1 ≤ max D_u1 D_s := le_max_left _ _
            have hRa_nn : 0 ≤ (h.quotRoof (fbar^[k] a.1) : ℝ) * ρ ^ k := by positivity
            have hRb_nn : 0 ≤ (h.quotRoof (fbar^[k] b.1) : ℝ) * ρ ^ k := by positivity
            have hρN_nn : 0 ≤ ρ ^ N := pow_nonneg hρ_pos.le N
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hDu_le (by linarith) hRb_nn (le_max_of_le_right hDs_nn)) hρN_nn
          · have hpow_le : ρ ^ (4 * k) ≤ ρ ^ N * ρ ^ k := by
              rw [← pow_add]
              exact pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le (by omega)
            have hsa_k : |Δ_fn ga k| ≤ D_s * (h.quotRoof (fbar^[k] a.1) : ℝ) * ρ ^ (4 * k) := by
              dsimp only [Δ_fn]
              rw [Function.iterate_succ_apply]
              have hπ_a : πbar (f (σ_sec ga)) = a.1 := by rw [h.semiconj_πbar, hσ_π, hfga]
              simpa only [hπ_a] using
                hstable_step (f (σ_sec ga)) (σ_sec (fbar ga))
                  (by rw [hπ_a, hσ_π, hfga]) k
            have hsb_k : |Δ_fn gb k| ≤ D_s * (h.quotRoof (fbar^[k] b.1) : ℝ) * ρ ^ (4 * k) := by
              dsimp only [Δ_fn]
              rw [Function.iterate_succ_apply]
              have hπ_b : πbar (f (σ_sec gb)) = b.1 := by rw [h.semiconj_πbar, hσ_π, hfgb]
              simpa only [hπ_b] using
                hstable_step (f (σ_sec gb)) (σ_sec (fbar gb))
                  (by rw [hπ_b, hσ_π, hfgb]) k
            calc |Δ_fn ga k - Δ_fn gb k|
              _ ≤ |Δ_fn ga k| + |Δ_fn gb k| := abs_sub _ _
              _ ≤ D_s * ((h.quotRoof (fbar^[k] a.1) : ℝ) +
                    (h.quotRoof (fbar^[k] b.1) : ℝ)) * ρ ^ (4 * k) := by
                  linarith [hsa_k, hsb_k]
              _ ≤ D_s * ((h.quotRoof (fbar^[k] a.1) : ℝ) +
                    (h.quotRoof (fbar^[k] b.1) : ℝ)) * (ρ ^ N * ρ ^ k) :=
                  mul_le_mul_of_nonneg_left hpow_le (by positivity)
              _ = D_s * ((h.quotRoof (fbar^[k] a.1) : ℝ) * ρ ^ k +
                    (h.quotRoof (fbar^[k] b.1) : ℝ) * ρ ^ k) * ρ ^ N := by ring
              _ ≤ max D_u1 D_s * ((h.quotRoof (fbar^[k] a.1) : ℝ) * ρ ^ k +
                    (h.quotRoof (fbar^[k] b.1) : ℝ) * ρ ^ k) * ρ ^ N := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
                    (pow_nonneg hρ_pos.le N)
        have hmaj_hs := (((hasSum_roofEnvelope hρ_pos a.2).add
          (hasSum_roofEnvelope hρ_pos b.2)).mul_left (max D_u1 D_s)).mul_right (ρ ^ N)
        have htail_diff : |∑' k : ℕ, (Δ_fn ga k - Δ_fn gb k)| ≤
            (2 * max D_u1 D_s) * V b.1 * ρ ^ N := by
          have hsum_abs : Summable (fun k : ℕ ↦ |Δ_fn ga k - Δ_fn gb k|) :=
            Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hΔ_bound hmaj_hs.summable
          have h1 := (abs_tsum_le_tsum_abs_aux (hs_a.sub hs_b)).trans
            ((Summable.tsum_le_tsum hΔ_bound hsum_abs hmaj_hs.summable).trans_eq
              hmaj_hs.tsum_eq)
          have hsum_ab : roofEnvelope fbar h.quotRoof ρ a.1 +
              roofEnvelope fbar h.quotRoof ρ b.1 ≤ 2 * V b.1 := by
            dsimp only [V]; linarith [hVab]
          refine h1.trans ?_
          have hmax_nn : 0 ≤ max D_u1 D_s := le_max_of_le_right hDs_nn
          have hρN_nn : 0 ≤ ρ ^ N := pow_nonneg hρ_pos.le N
          exact (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_ab hmax_nn) hρN_nn).trans_eq (by ring)
        have hΦ_diff : Φbar ga - Φbar gb =
            (Φ_R (σ_sec ga) - Φ_R (σ_sec gb)) + ∑' k : ℕ, (Δ_fn ga k - Δ_fn gb k) := by
          dsimp only [Φbar]
          simp only [hgaS, hgbS, ↓reduceDIte]
          change (Φ_R (σ_sec ga) + ∑' k : ℕ, Δ_fn ga k) -
            (Φ_R (σ_sec gb) + ∑' k : ℕ, Δ_fn gb k) = _
          rw [hs_a.tsum_sub hs_b]
          ring
        rw [hΦ_diff, hdist_ab]
        calc |(Φ_R (σ_sec ga) - Φ_R (σ_sec gb)) + ∑' k : ℕ, (Δ_fn ga k - Δ_fn gb k)|
          _ ≤ |Φ_R (σ_sec ga) - Φ_R (σ_sec gb)| + |∑' k : ℕ, (Δ_fn ga k - Δ_fn gb k)| :=
              abs_add_le _ _
          _ ≤ D_u0 * (Rj j : ℝ) * ρ ^ N + (2 * max D_u1 D_s) * V b.1 * ρ ^ N :=
              add_le_add hhead htail_diff
          _ ≤ (D_u0 + 2 * max D_u1 D_s) * ((Rj j : ℝ) + V b.1) * ρ ^ N := by
              have hDu0_nn : 0 ≤ D_u0 := by dsimp only [D_u0]; positivity
              have hmax_nn : 0 ≤ max D_u1 D_s := le_max_of_le_right hDs_nn
              have hRj_nn : 0 ≤ (Rj j : ℝ) := Nat.cast_nonneg _
              have hVb_nn : 0 ≤ V b.1 := roofEnvelope_nonneg _ _ _ _
              have hρN_nn : 0 ≤ ρ ^ N := pow_nonneg hρ_pos.le N
              have hlin : D_u0 * (Rj j : ℝ) + (2 * max D_u1 D_s) * V b.1 ≤
                  (D_u0 + 2 * max D_u1 D_s) * ((Rj j : ℝ) + V b.1) := by nlinarith
              exact (by ring : D_u0 * (Rj j : ℝ) * ρ ^ N + (2 * max D_u1 D_s) * V b.1 * ρ ^ N =
                (D_u0 * (Rj j : ℝ) + (2 * max D_u1 D_s) * V b.1) * ρ ^ N) ▸
                mul_le_mul_of_nonneg_right hlin hρN_nn
          _ ≤ C₀ * ((Rj j : ℝ) + V b.1) * ρ ^ N := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right ?_
                  (add_nonneg (Nat.cast_nonneg _) (roofEnvelope_nonneg _ _ _ _)))
                (pow_nonneg hρ_pos.le N)
              have h1 : max B_φ D_s + D_u0 + 2 * max D_u1 D_s ≤ C₀ := le_max_right _ _
              have : 0 ≤ max B_φ D_s := le_max_of_le_right hDs_nn
              linarith
  set C_err : ℝ := B_φ + D_s
  have hCerr_nn : 0 ≤ C_err := by positivity
  refine ⟨ρ, γ, C₀, D_s, C_err, u_sb, Φbar, hρ_pos, hρ_lt1, hγ_pos, hγ_le1, rfl,
    hC₀_pos, hDs_nn, hCerr_nn, hu_m, hΦbar_m, hu_bdd, hcohom, hΦbar_mean, hSB, ?_⟩
  intro n p hpS
  set y : Q := (h.quotTowerProj p).baseProj
  have hy_eq : y = πbar p.baseProj := rfl
  set m_ret : ℕ := YoungTower.returnCount fbar h.one_le_quotRoof n (h.quotTowerProj p)
  have hm_eq : m_ret = YoungTower.returnCount f h.one_le_R n p :=
    h.returnCount_quotTowerProj n p
  let p₀ : YoungTower R := YoungTower.baseIncl h.one_le_R p.baseProj
  have hp₀_iter : h.towerMap^[p.level] p₀ = p := by
    rw [towerMap_def, YoungTower.map_iterate_of_lt f h.one_le_R p.level_lt]
  set T_ret : ℕ := ∑ i ∈ Finset.range m_ret, R (f^[i] p.baseProj)
  set ℓ_end : ℕ := (h.towerMap^[n] p).level
  have htime_eq : p.level + n = T_ret + ℓ_end := by
    have hex := excursion_time_eq f h.one_le_R n p
    rw [← h.towerMap_def, ← hm_eq] at hex
    dsimp only [T_ret, ℓ_end]
    omega
  rcases h.baseIncl_map_iterate_sum_roof (φ := φ) p.baseProj m_ret with ⟨hmap_Tret, hbs_Tret⟩
  have hbs_split1 : birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) (p.level + n) p₀ =
      birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) p.level p₀ +
        birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) n p := by
    rw [birkhoffSum_add_eq_aux, hp₀_iter]
  have hbs_split2 : birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) (T_ret + ℓ_end) p₀ =
      birkhoffSum f Φ_R m_ret p.baseProj +
        birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) ℓ_end
          (YoungTower.baseIncl h.one_le_R (f^[m_ret] p.baseProj)) := by
    rw [birkhoffSum_add_eq_aux, hbs_Tret, hmap_Tret]
  have htele : birkhoffSum f Φ_R m_ret p.baseProj - birkhoffSum fbar Φbar m_ret y =
      u_sb p.baseProj - u_sb (f^[m_ret] p.baseProj) := by
    have hstep : ∀ k : ℕ,
        birkhoffSum f Φ_R k p.baseProj - birkhoffSum fbar Φbar k y =
          u_sb p.baseProj - u_sb (f^[k] p.baseProj) := by
      intro k; induction k with
      | zero => simp [birkhoffSum_zero]
      | succ k ih =>
        have hfkS : πbar (f^[k] p.baseProj) ∈ S := by
          rw [(h.semiconj_πbar.iterate_right k) p.baseProj, ← hy_eq]
          exact iterate_mem_goodRoofSet hρ_pos hpS k
        rw [birkhoffSum_succ, birkhoffSum_succ, Pi.add_apply, Pi.add_apply,
          Function.comp_apply, Function.comp_apply, Function.iterate_succ_apply',
          show birkhoffSum f Φ_R k p.baseProj + Φ_R (f^[k] p.baseProj) -
              (birkhoffSum fbar Φbar k y + Φbar (fbar^[k] y)) =
            (birkhoffSum f Φ_R k p.baseProj - birkhoffSum fbar Φbar k y) +
              (Φ_R (f^[k] p.baseProj) - Φbar (fbar^[k] y)) by ring,
          ih, hcohom (f^[k] p.baseProj) hfkS,
          (h.semiconj_πbar.iterate_right k) p.baseProj, ← hy_eq]
        ring
    exact hstep m_ret
  have hcol_bound : ∀ (z : Λ) (L_len : ℕ), L_len ≤ R z →
      |birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) L_len
          (YoungTower.baseIncl h.one_le_R z)| ≤ B_φ * (R z : ℝ) := fun z L_len hLR ↦ by
    calc |birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) L_len
            (YoungTower.baseIncl h.one_le_R z)|
      _ ≤ ∑ i ∈ Finset.range L_len,
            |φ (towerProj T (h.towerMap^[i] (YoungTower.baseIncl h.one_le_R z)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range L_len, B_φ := Finset.sum_le_sum fun _ _ ↦ hφ_bdd _
      _ = (L_len : ℝ) * B_φ := by simp
      _ ≤ B_φ * (R z : ℝ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hLR) hBφ
  have hR_le_V : ∀ w : Q, w ∈ S → (h.quotRoof w : ℝ) ≤ V w := fun w hw ↦ by
    dsimp only [V]
    rw [roofEnvelope_eq_add_mul hρ_pos hw]
    exact le_add_of_nonneg_right (mul_nonneg hρ_pos.le (roofEnvelope_nonneg _ _ _ _))
  have hb_init : |birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) p.level p₀| ≤ B_φ * V y := by
    refine (hcol_bound p.baseProj p.level p.level_lt.le).trans ?_
    rw [← h.quotRoof_apply p.baseProj, ← hy_eq]
    exact mul_le_mul_of_nonneg_left (hR_le_V y hpS) hBφ
  have hfyS : fbar^[m_ret] y ∈ S := iterate_mem_goodRoofSet hρ_pos hpS m_ret
  have hb_end : |birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) ℓ_end
      (YoungTower.baseIncl h.one_le_R (f^[m_ret] p.baseProj))| ≤ B_φ * V (fbar^[m_ret] y) := by
    have hbp_end : (h.towerMap^[n] p).baseProj = f^[m_ret] p.baseProj := by
      rw [towerMap_def, YoungTower.baseProj_map_iterate, ← hm_eq]
    have hℓ_le : ℓ_end ≤ R (f^[m_ret] p.baseProj) := (hbp_end ▸ (h.towerMap^[n] p).level_lt).le
    refine (hcol_bound (f^[m_ret] p.baseProj) ℓ_end hℓ_le).trans ?_
    rw [← h.quotRoof_apply (f^[m_ret] p.baseProj),
      (h.semiconj_πbar.iterate_right m_ret) p.baseProj, ← hy_eq]
    exact mul_le_mul_of_nonneg_left (hR_le_V (fbar^[m_ret] y) hfyS) hBφ
  have hdiff_eq : birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) n p -
      birkhoffSum fbar Φbar m_ret y =
      (u_sb p.baseProj - birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) p.level p₀) +
        (birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) ℓ_end
          (YoungTower.baseIncl h.one_le_R (f^[m_ret] p.baseProj)) -
          u_sb (f^[m_ret] p.baseProj)) := by
    have h12 : birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) p.level p₀ +
        birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) n p =
        birkhoffSum f Φ_R m_ret p.baseProj +
          birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) ℓ_end
            (YoungTower.baseIncl h.one_le_R (f^[m_ret] p.baseProj)) := by
      rw [← hbs_split1, htime_eq, hbs_split2]
    linarith [htele, h12]
  have hu_start : |u_sb p.baseProj| ≤ D_s * V y := hu_bdd p.baseProj
  have hu_end : |u_sb (f^[m_ret] p.baseProj)| ≤ D_s * V (fbar^[m_ret] y) := by
    simpa only [(h.semiconj_πbar.iterate_right m_ret) p.baseProj, ← hy_eq] using
      hu_bdd (f^[m_ret] p.baseProj)
  rw [hdiff_eq]
  calc |(u_sb p.baseProj - birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) p.level p₀) +
          (birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) ℓ_end
            (YoungTower.baseIncl h.one_le_R (f^[m_ret] p.baseProj)) -
            u_sb (f^[m_ret] p.baseProj))|
    _ ≤ (|u_sb p.baseProj| + |birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) p.level p₀|) +
          (|birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) ℓ_end
              (YoungTower.baseIncl h.one_le_R (f^[m_ret] p.baseProj))| +
            |u_sb (f^[m_ret] p.baseProj)|) :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) (abs_sub _ _))
    _ ≤ (D_s * V y + B_φ * V y) + (B_φ * V (fbar^[m_ret] y) + D_s * V (fbar^[m_ret] y)) :=
        add_le_add (add_le_add hu_start hb_init) (add_le_add hb_end hu_end)
    _ = C_err * (V y + V (fbar^[m_ret] y)) := by dsimp only [C_err]; ring

/-- Selects compatible exponential-tail parameters `(α, M_α, δ₀)` satisfying `β₁ ^ γ * M_α < 1`,
`hSum_high`, and exponential integrability of `V, 2 * V, 3 * V` on `(Q, νbar)`. -/
theorem exists_tilted_exp_params
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {Rj : J → ℕ} (hRj1 : ∀ j, 1 ≤ Rj j) (hRj_eq : ∀ j, ∀ y ∈ P j, h.quotRoof y = Rj j)
    {C₂ β₂ : ℝ} (_hC₂ : 0 < C₂) (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < 1)
    (htail : ∀ j : ℕ,
      (YoungTower.measure ν R).real { p | j < R p.baseProj } ≤ C₂ * β₂ ^ j)
    {ρ γ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ_eq : β₁ ^ γ = ρ) :
    ∃ (α M_α δ₀ : ℝ),
      0 < α ∧ 1 ≤ M_α ∧ β₁ ^ γ * M_α < 1 ∧ 0 < δ₀ ∧
      (∀ y : Q,
        Summable (fun j : J ↦ h.gibbsMarkov.normWeight j y * Real.exp (α * (Rj j : ℝ))) ∧
          (∑' j : J, h.gibbsMarkov.normWeight j y * Real.exp (α * (Rj j : ℝ))) ≤ M_α) ∧
      Summable (fun j : J ↦ νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))) ∧
      Integrable (fun y : Q ↦ Real.exp (α * roofEnvelope fbar h.quotRoof ρ y)) νbar ∧
      Integrable (fun y : Q ↦ Real.exp (2 * α * roofEnvelope fbar h.quotRoof ρ y)) νbar ∧
      Integrable (fun y : Q ↦ Real.exp (3 * α * roofEnvelope fbar h.quotRoof ρ y)) νbar := by
  have htail_q : ∀ j : ℕ,
      (YoungTower.measure νbar h.quotRoof).real { q | j < h.quotRoof q.baseProj } ≤
        C₂ * β₂ ^ j := fun j ↦ (h.quotTower_tail_eq_tower_tail j).trans_le (htail j)
  set θ_max : ℝ := (-Real.log β₂) / 2
  have hlog_neg : Real.log β₂ < 0 := Real.log_neg hβ₂_pos hβ₂_lt
  have hθ_pos : 0 < θ_max := by dsimp only [θ_max]; linarith
  have hexp_θ : Real.exp θ_max * β₂ < 1 := by
    rw [← Real.exp_log hβ₂_pos, ← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by dsimp only [θ_max]; linarith)
  have hsum_θ : Summable (fun j : J ↦
      νbar.real (P j) * Real.exp (θ_max * ((Rj j - 1 : ℕ) : ℝ))) :=
    PaperLib.Dynamics.IsFullBranchGibbsMarkov.summable_piece_mul_exp h.gibbsMarkov
      h.measurable_quotRoof h.one_le_quotRoof h.integrable_quotRoof hRj1 hRj_eq hβ₂_pos
      htail_q hexp_θ
  have hsum_θ_full : Summable (fun j : J ↦ νbar.real (P j) * Real.exp (θ_max * (Rj j : ℝ))) := by
    refine (hsum_θ.mul_left (Real.exp θ_max)).congr fun j ↦ ?_
    have hsub : ((Rj j - 1 : ℕ) : ℝ) + 1 = (Rj j : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (hRj1 j)
    calc Real.exp θ_max * (νbar.real (P j) * Real.exp (θ_max * ((Rj j - 1 : ℕ) : ℝ)))
      _ = νbar.real (P j) * (Real.exp θ_max * Real.exp (θ_max * ((Rj j - 1 : ℕ) : ℝ))) := by ring
      _ = νbar.real (P j) * Real.exp (θ_max * (Rj j : ℝ)) := by
          rw [← Real.exp_add, ← hsub]; congr 2; ring
  set α_hi : ℝ := θ_max / 2
  set δ₀ : ℝ := θ_max / 4
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hsum_R1 : Summable (fun j : J ↦
      νbar.real (P j) * ((Rj j : ℝ) * Real.exp (α_hi * (Rj j : ℝ)))) := by
    have hsum_split : Summable (fun j : J ↦
        νbar.real (P j) * Real.exp ((α_hi + 2 * δ₀) * (Rj j : ℝ))) :=
      hsum_θ_full.congr fun j ↦ by congr 2; dsimp only [α_hi, δ₀]; ring
    have h1 := summable_piece_pow_mul_exp (fun _ ↦ measureReal_nonneg) hδ₀_pos hsum_split 1
    refine Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg measureReal_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le))
      (fun j ↦ ?_) h1
    rw [pow_one]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))
        (Nat.cast_nonneg _))
      measureReal_nonneg
  set C_tail : ℝ := h.gibbsMarkov.weightUpperConst *
    ∑' j : J, νbar.real (P j) * ((Rj j : ℝ) * Real.exp (α_hi * (Rj j : ℝ)))
  have hCt_nn : 0 ≤ C_tail :=
    mul_nonneg h.gibbsMarkov.weightUpperConst_pos.le
      (tsum_nonneg fun _ ↦ by positivity)
  have h1_sub_ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hden_pos : 0 < 2 * ρ * (C_tail + 1) :=
    mul_pos (mul_pos zero_lt_two hρ0) (by linarith [hCt_nn])
  set α : ℝ := min (α_hi / 2) (min ((1 - ρ) * θ_max / 4) ((1 - ρ) / (2 * ρ * (C_tail + 1))))
  have hα_pos : 0 < α :=
    lt_min (by dsimp only [α_hi]; positivity)
      (lt_min (by positivity) (div_pos h1_sub_ρ hden_pos))
  have hα_le_hi : α ≤ α_hi :=
    (min_le_left _ _).trans (by dsimp only [α_hi]; linarith)
  have h3α_le : 3 * α ≤ (1 - ρ) * θ_max := by
    have h1 : α ≤ (1 - ρ) * θ_max / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hSum_high : Summable (fun j : J ↦
      νbar.real (P j) * Real.exp ((α + 2 * δ₀) * (Rj j : ℝ))) := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le) (fun j ↦ ?_) hsum_θ_full
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_
      (Nat.cast_nonneg _))) measureReal_nonneg
    have h1 : α ≤ α_hi / 2 := min_le_left _ _
    dsimp only [α_hi, δ₀] at h1 ⊢
    linarith
  set M_α : ℝ := 1 + α * C_tail
  have hM_α1 : 1 ≤ M_α := le_add_of_nonneg_right (mul_nonneg hα_pos.le hCt_nn)
  have hβM_α : β₁ ^ γ * M_α < 1 := by
    rw [hγ_eq]
    have h1 : α ≤ (1 - ρ) / (2 * ρ * (C_tail + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ρ * α * (C_tail + 1) ≤ (1 - ρ) / 2 := by
      have hm := mul_le_mul_of_nonneg_right h1 hden_pos.le
      rw [div_mul_cancel₀ _ hden_pos.ne'] at hm
      linarith
    have h3 : ρ * α * C_tail ≤ ρ * α * (C_tail + 1) := by nlinarith [mul_pos hρ0 hα_pos]
    dsimp only [M_α]
    nlinarith
  refine ⟨α, M_α, δ₀, hα_pos, hM_α1, hβM_α, hδ₀_pos, fun y ↦ ?_, hSum_high,
    h.gibbsMarkov.integrable_exp_mul_roofEnvelope h.measurable_quotRoof h.integrable_quotRoof
      hRj1 hRj_eq hθ_pos hsum_θ hρ0 hρ1 hα_pos.le (by linarith),
    h.gibbsMarkov.integrable_exp_mul_roofEnvelope h.measurable_quotRoof h.integrable_quotRoof
      hRj1 hRj_eq hθ_pos hsum_θ hρ0 hρ1 (by positivity) (by linarith),
    h.gibbsMarkov.integrable_exp_mul_roofEnvelope h.measurable_quotRoof h.integrable_quotRoof
      hRj1 hRj_eq hθ_pos hsum_θ hρ0 hρ1 (by positivity) h3α_le⟩
  have hterm_le : ∀ j : J,
      h.gibbsMarkov.normWeight j y * (Real.exp (α * (Rj j : ℝ)) - 1) ≤
        α * h.gibbsMarkov.weightUpperConst *
          (νbar.real (P j) * ((Rj j : ℝ) * Real.exp (α_hi * (Rj j : ℝ)))) := fun j ↦ by
    set x_j : ℝ := α * (Rj j : ℝ)
    have hexp_sub : Real.exp x_j - 1 ≤ x_j * Real.exp x_j := by
      have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x_j)) (Real.exp_pos x_j).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
      linarith
    have hexp_nn : 0 ≤ Real.exp x_j - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα_pos.le (Nat.cast_nonneg _)))
    have hexp_hi : Real.exp x_j ≤ Real.exp (α_hi * (Rj j : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα_le_hi (Nat.cast_nonneg _))
    calc h.gibbsMarkov.normWeight j y * (Real.exp x_j - 1)
      _ ≤ (h.gibbsMarkov.weightUpperConst * νbar.real (P j)) *
            (x_j * Real.exp (α_hi * (Rj j : ℝ))) :=
          mul_le_mul (h.gibbsMarkov.normWeight_le_weightUpperConst_mul j y)
            (hexp_sub.trans (mul_le_mul_of_nonneg_left hexp_hi
              (mul_nonneg hα_pos.le (Nat.cast_nonneg _))))
            hexp_nn (mul_nonneg h.gibbsMarkov.weightUpperConst_pos.le measureReal_nonneg)
      _ = α * h.gibbsMarkov.weightUpperConst *
            (νbar.real (P j) * ((Rj j : ℝ) * Real.exp (α_hi * (Rj j : ℝ)))) := by
          dsimp only [x_j]; ring
  have hs_diff : Summable (fun j : J ↦
      h.gibbsMarkov.normWeight j y * (Real.exp (α * (Rj j : ℝ)) - 1)) :=
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (h.gibbsMarkov.normWeight_pos j y).le
        (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hα_pos.le (Nat.cast_nonneg _)))))
      hterm_le (hsum_R1.mul_left (α * h.gibbsMarkov.weightUpperConst))
  have hs_w := (h.gibbsMarkov.hasSum_normWeight y).summable
  have hs_tot : Summable (fun j : J ↦
      h.gibbsMarkov.normWeight j y * Real.exp (α * (Rj j : ℝ))) :=
    (hs_w.add hs_diff).congr fun j ↦ by ring
  refine ⟨hs_tot, ?_⟩
  have hsplit : (∑' j : J, h.gibbsMarkov.normWeight j y * Real.exp (α * (Rj j : ℝ))) =
      (∑' j : J, h.gibbsMarkov.normWeight j y) +
        ∑' j : J, h.gibbsMarkov.normWeight j y * (Real.exp (α * (Rj j : ℝ)) - 1) := by
    rw [← hs_w.tsum_add hs_diff]
    exact tsum_congr fun j ↦ by ring
  rw [hsplit, (h.gibbsMarkov.hasSum_normWeight y).tsum_eq]
  have htsum_le := (hs_diff.tsum_le_tsum hterm_le
    (hsum_R1.mul_left (α * h.gibbsMarkov.weightUpperConst))).trans_eq (tsum_mul_left)
  dsimp only [M_α, C_tail]
  linarith

end IsHyperbolicYoungTower

end SinaiBowenReduction

end Dynamics

end
