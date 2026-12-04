module

public import PaperLib.Analysis.Sobolev.Stratified.FractionalZero

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional Sobolev Embeddings on Stratified Carnot Groups

Establishes the homogeneous fractional Sobolev inequality $W^{s,p}(G) \hookrightarrow L^{p_s^*}(G)$
via level-set isoperimetry and dyadic level-set summation, continuous global embeddings
$W^{s,p}(G) \hookrightarrow L^r(G)$ for $p \le r \le p_s^*$, exterior vanishing outside $\Omega$
for $X_0^{s,p}(\Omega)$, and continuous Dirichlet embeddings
$X_0^{s,p}(\Omega) \hookrightarrow L^r(\Omega)$ for $p \le r \le p_s^*$ (and $1 \le r \le p_s^*$ on
bounded domains $\Omega$).

## Main declarations

- `PaperLib.CarnotGroup.exists_homFracSobolev_memFracSobolev_le`,
  `PaperLib.CarnotGroup.exists_homFracSobolev_le`,
  `PaperLib.CarnotGroup.exists_homFracSobolev_eLpNorm_le`: homogeneous fractional Sobolev
  inequality at the critical exponent $p_s^* = Q p / (Q - p s)$.
- `PaperLib.CarnotGroup.exists_fracSobolev_embedding_le`: continuous global embedding $W^{s,p}(G)
  \hookrightarrow L^r(G)$ for $p \le r \le p_s^*$.
- `PaperLib.CarnotGroup.ae_eq_zero_of_mem_fracSobolevExtZero`: elements of $X_0^{s,p}(\Omega)$
  vanish almost everywhere on $\Omega^{\mathrm{c}}$.
- `PaperLib.CarnotGroup.exists_fracSobolevExtZero_embedding_le`,
  `PaperLib.CarnotGroup.exists_fracSobolevExtZero_embedding_bounded_le`: continuous Dirichlet
  embeddings $X_0^{s,p}(\Omega) \hookrightarrow L^r(\Omega)$ for $p \le r \le p_s^*$ on any
  $\Omega$ and for $1 \le r \le p_s^*$ on bounded $\Omega$.
-/

public section

noncomputable section

namespace PaperLib.CarnotGroup

open _root_.CarnotGroup

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

private abbrev μG (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] : Measure G :=
  HomogeneousGroup.haarMeasure G

private abbrev μR {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] (Ω : Set G) : Measure G :=
  (HomogeneousGroup.haarMeasure G).restrict Ω

/-! ### 1. Homogeneous Fractional Sobolev Inequality -/

section HomFracSobolev

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

private def quasiBallVolConst (N : G → ℝ) : ℝ :=
  (HomogeneousGroup.unitSphereMeasure N (HomogeneousGroup.unitSphere N)).toReal /
    HomogeneousGroup.homDim G

private lemma quasiBallVolConst_pos (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N] :
    0 < quasiBallVolConst (G := G) N := by
  have hQ : 0 < HomogeneousGroup.homDim G := HomogeneousGroup.homDim_pos
  have hσ_pos : 0 < HomogeneousGroup.unitSphereMeasure N (HomogeneousGroup.unitSphere N) :=
    HomogeneousGroup.unitSphereMeasure_pos N
  have hσ_top : HomogeneousGroup.unitSphereMeasure N (HomogeneousGroup.unitSphere N) ≠ ⊤ :=
    ne_top_of_le_ne_top (HomogeneousGroup.unitSphereMeasure_ne_top N) (measure_mono (subset_univ _))
  exact div_pos (ENNReal.toReal_pos hσ_pos.ne' hσ_top) hQ

private lemma haarMeasure_quasiBall_eq_ofReal (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N]
    (x : G) {R : ℝ} (hR : 0 < R) :
    μG G (HomogeneousGroup.quasiBall N x R) =
      ENNReal.ofReal (quasiBallVolConst (G := G) N * R ^ HomogeneousGroup.homDim G) := by
  have hQ : 0 < HomogeneousGroup.homDim G := HomogeneousGroup.homDim_pos
  have hσ_top : HomogeneousGroup.unitSphereMeasure N (HomogeneousGroup.unitSphere N) ≠ ⊤ :=
    ne_top_of_le_ne_top (HomogeneousGroup.unitSphereMeasure_ne_top N) (measure_mono (subset_univ _))
  rw [HomogeneousGroup.haarMeasure_quasiBall (N := N) x hR,
    ← ENNReal.ofReal_toReal hσ_top,
    ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hR.le _) hQ.le)]
  congr 1
  unfold quasiBallVolConst
  ring

private lemma haarMeasure_quasiBall_toReal (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N]
    (x : G) {R : ℝ} (hR : 0 < R) :
    (μG G (HomogeneousGroup.quasiBall N x R)).toReal =
      quasiBallVolConst (G := G) N * R ^ HomogeneousGroup.homDim G := by
  rw [haarMeasure_quasiBall_eq_ofReal N x hR, ENNReal.toReal_ofReal
    (mul_nonneg (quasiBallVolConst_pos N).le (Real.rpow_nonneg hR.le _))]

/-- Level-set fractional isoperimetric lower bound on `G`: for every measurable set `E` with
`0 < μ(E) < ∞` and every `x : G`, the integral of `N(y⁻¹ * x)^{-(Q + ps)}` over `Eᶜ` is bounded
below by `c₁ * μ(E)^{-ps / Q}`. -/
private lemma lintegral_inv_quasiNorm_compl_ge (N : G → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N]
    {s p : ℝ} (hs : 0 < s) (hp : 0 < p) {E : Set G} (hE_meas : MeasurableSet E)
    (hE_pos : 0 < μG G E) (hE_top : μG G E ≠ ⊤) (x : G) :
    ENNReal.ofReal ((quasiBallVolConst (G := G) N / 2) ^
        (1 + p * s / HomogeneousGroup.homDim G) *
        (μG G E).toReal ^ (-(p * s / HomogeneousGroup.homDim G))) ≤
      ∫⁻ y in Eᶜ, ENNReal.ofReal (1 / N (y⁻¹ * x) ^ (HomogeneousGroup.homDim G + p * s)) ∂μG G := by
  set Q : ℝ := HomogeneousGroup.homDim G
  set cB : ℝ := quasiBallVolConst (G := G) N
  set m : ℝ := (μG G E).toReal
  have hQ : 0 < Q := HomogeneousGroup.homDim_pos
  have hcB : 0 < cB := quasiBallVolConst_pos N
  have hm : 0 < m := ENNReal.toReal_pos hE_pos.ne' hE_top
  set R : ℝ := (2 * m / cB) ^ Q⁻¹
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos (by positivity) hcB) _
  have hRQ : cB * R ^ Q = 2 * m := by
    rw [show R ^ Q = 2 * m / cB by
      rw [← Real.rpow_mul (div_nonneg (by positivity) hcB.le), inv_mul_cancel₀ hQ.ne',
        Real.rpow_one]]
    field_simp [hcB.ne']
  have hball_meas : μG G (HomogeneousGroup.quasiBall N x R) = 2 * μG G E := by
    rw [haarMeasure_quasiBall_eq_ofReal N x hR_pos, hRQ,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal hE_top]
  set B : Set G := HomogeneousGroup.quasiBall N x R
  have hB_compl_ge : μG G E ≤ μG G (B ∩ Eᶜ) := by
    have hsub : B ⊆ (B ∩ Eᶜ) ∪ E := fun y hy ↦ by
      by_cases hyE : y ∈ E
      · exact Or.inr hyE
      · exact Or.inl ⟨hy, hyE⟩
    have h1 : 2 * μG G E ≤ μG G (B ∩ Eᶜ) + μG G E := by
      calc 2 * μG G E = μG G B := hball_meas.symm
        _ ≤ μG G ((B ∩ Eᶜ) ∪ E) := measure_mono hsub
        _ ≤ μG G (B ∩ Eᶜ) + μG G E := measure_union_le _ _
    rw [two_mul] at h1
    exact ENNReal.le_of_add_le_add_right hE_top h1
  set S : Set G := (B ∩ Eᶜ) \ {x}
  have hx_null : μG G ({x} : Set G) = 0 := by
    have hEq : ({x} : Set G) = {y : G | N (x⁻¹ * y) = 0} := by
      ext y; simp [hN.eq_zero_iff, inv_mul_eq_one, eq_comm]
    rw [hEq]; exact HomogeneousGroup.haarMeasure_quasiSphere_eq_zero (N := N) x 0
  have hS_meas : μG G S = μG G (B ∩ Eᶜ) := by
    simpa [S] using measure_sdiff_null hx_null
  have hS_sub : S ⊆ Eᶜ := fun y hy ↦ hy.1.2
  have hS_measurable : MeasurableSet S :=
    ((HomogeneousGroup.measurableSet_quasiBall N x R).inter hE_meas.compl).diff
      (measurableSet_singleton x)
  have hα_pos : 0 < Q + p * s := by positivity
  have hpt : ∀ y ∈ S, ENNReal.ofReal (R ^ (-(Q + p * s))) ≤
      ENNReal.ofReal (1 / N (y⁻¹ * x) ^ (Q + p * s)) := by
    intro y hy
    have hyB : N (x⁻¹ * y) < R := HomogeneousGroup.mem_quasiBall_iff.mp hy.1.1
    have hyne : y ≠ x := hy.2
    have hN_symm : N (y⁻¹ * x) = N (x⁻¹ * y) := by
      rw [← hN.norm_inv (x⁻¹ * y), mul_inv_rev, inv_inv]
    have hN_pos : 0 < N (y⁻¹ * x) := by
      refine hN.pos_of_ne_one fun h ↦ hyne (inv_mul_eq_one.mp h)
    have hN_lt : N (y⁻¹ * x) < R := hN_symm ▸ hyB
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_neg hR_pos.le, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _)
      (Real.rpow_le_rpow hN_pos.le hN_lt.le hα_pos.le)
  have hconst_eq : R ^ (-(Q + p * s)) * m =
      (cB / 2) ^ (1 + p * s / Q) * m ^ (-(p * s / Q)) := by
    have hbase : 0 < 2 * m / cB := div_pos (by positivity) hcB
    have hexp : Q⁻¹ * -(Q + p * s) = -(1 + p * s / Q) := by field_simp [hQ.ne']
    rw [show R ^ (-(Q + p * s)) = (2 * m / cB) ^ (-(1 + p * s / Q)) by
      rw [← Real.rpow_mul hbase.le, hexp]]
    rw [Real.rpow_neg hbase.le, ← Real.inv_rpow hbase.le, inv_div,
      show cB / (2 * m) = (cB / 2) * m⁻¹ by ring,
      Real.mul_rpow (div_nonneg hcB.le (by norm_num)) (inv_nonneg.mpr hm.le),
      Real.inv_rpow hm.le, ← Real.rpow_neg hm.le, mul_assoc,
      ← Real.rpow_add_one hm.ne']
    congr 2; ring
  calc ENNReal.ofReal ((cB / 2) ^ (1 + p * s / Q) * m ^ (-(p * s / Q)))
      = ENNReal.ofReal (R ^ (-(Q + p * s)) * m) := by rw [hconst_eq]
    _ = ENNReal.ofReal (R ^ (-(Q + p * s))) * μG G E := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR_pos.le _), ENNReal.ofReal_toReal hE_top]
    _ ≤ ENNReal.ofReal (R ^ (-(Q + p * s))) * μG G S := by
        rw [hS_meas]; exact mul_le_mul_right hB_compl_ge _
    _ = ∫⁻ _ in S, ENNReal.ofReal (R ^ (-(Q + p * s))) ∂μG G := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ y in S, ENNReal.ofReal (1 / N (y⁻¹ * x) ^ (Q + p * s)) ∂μG G :=
        setLIntegral_mono' hS_measurable hpt
    _ ≤ ∫⁻ y in Eᶜ, ENNReal.ofReal (1 / N (y⁻¹ * x) ^ (Q + p * s)) ∂μG G :=
        lintegral_mono_set hS_sub

private lemma sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    {q : ℝ} (hq : 1 ≤ q) :
    ∑ i ∈ s, f i ^ q ≤ (∑ i ∈ s, f i) ^ q := by
  have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
  calc ∑ i ∈ s, f i ^ q
      = ∑ i ∈ s, f i * f i ^ (q - 1) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        by_cases h0 : f i = 0
        · rw [h0, zero_mul, Real.zero_rpow (by linarith)]
        · rw [← Real.rpow_one_add' (hf i hi) (by linarith : (1 : ℝ) + (q - 1) ≠ 0)]
          ring_nf
    _ ≤ ∑ i ∈ s, f i * (∑ j ∈ s, f j) ^ (q - 1) := by
        refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hf i hi)
        exact Real.rpow_le_rpow (hf i hi) (Finset.single_le_sum hf hi) (by linarith)
    _ = (∑ i ∈ s, f i) * (∑ j ∈ s, f j) ^ (q - 1) := by rw [← Finset.sum_mul]
    _ = (∑ i ∈ s, f i) ^ q := by
        by_cases h0 : ∑ i ∈ s, f i = 0
        · rw [h0, zero_mul, Real.zero_rpow (by linarith)]
        · rw [← Real.rpow_one_add' hsum_nn (by linarith : (1 : ℝ) + (q - 1) ≠ 0)]
          ring_nf

private def homFracSobolevConst (N : G → ℝ) (s p : ℝ) : ℝ :=
  let Q := HomogeneousGroup.homDim G
  let θ := 1 - p * s / Q
  let pStar := Q * p / (Q - p * s)
  let c1 := (quasiBallVolConst (G := G) N / 2) ^ (1 + p * s / Q)
  let C2 := (2 : ℝ) ^ (p * (1 - θ) / θ) * ((2 : ℝ) ^ p * c1⁻¹ / (1 - (2 : ℝ) ^ (-p)))
  (2 : ℝ) ^ pStar * C2 ^ (pStar / p)

private lemma homFracSobolevConst_pos (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N] {s p : ℝ}
    (hp1 : 1 ≤ p) :
    0 < homFracSobolevConst (G := G) N s p := by
  unfold homFracSobolevConst
  dsimp only
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hcB : 0 < quasiBallVolConst (G := G) N := quasiBallVolConst_pos N
  have hc1 : 0 < (quasiBallVolConst (G := G) N / 2) ^ (1 + p * s / HomogeneousGroup.homDim G) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hden : 0 < 1 - (2 : ℝ) ^ (-p) := by
    have hlt : (2 : ℝ) ^ (-p) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr hp)
    rw [Real.rpow_zero] at hlt; linarith
  have hC2 : 0 < (2 : ℝ) ^ (p * (1 - (1 - p * s / HomogeneousGroup.homDim G)) /
      (1 - p * s / HomogeneousGroup.homDim G)) *
      ((2 : ℝ) ^ p * ((quasiBallVolConst (G := G) N / 2) ^
        (1 + p * s / HomogeneousGroup.homDim G))⁻¹ / (1 - (2 : ℝ) ^ (-p))) := by
    positivity
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hC2 _)

/-- Dyadic level-set fractional Sobolev bound for a bounded nonnegative measurable function `v`
whose support `{v > 0}` has finite Haar measure and whose Gagliardo energy is finite. -/
private lemma lintegral_rpow_trunc_le (N : G → ℝ) [hN : HomogeneousGroup.IsQuasiNorm N]
    {s p : ℝ} (hs0 : 0 < s) (hp1 : 1 ≤ p) (hQ : p * s < HomogeneousGroup.homDim G)
    {v : G → ℝ} (hv_meas : Measurable v) (hv_nn : ∀ x, 0 ≤ v x)
    {K0 : ℤ} (hv_bd : ∀ x, v x ≤ (2 : ℝ) ^ (K0 : ℝ))
    (hv_supp : μG G {x : G | 0 < v x} ≠ ⊤)
    (hv_en : gagliardoEnergy N s p Set.univ v ≠ ⊤) :
    let pStar := HomogeneousGroup.homDim G * p / (HomogeneousGroup.homDim G - p * s)
    ∫⁻ x : G, ENNReal.ofReal (v x ^ pStar) ∂μG G ≤
      ENNReal.ofReal (homFracSobolevConst (G := G) N s p *
        ((gagliardoEnergy N s p Set.univ v).toReal) ^ (pStar / p)) := by
  intro pStar
  set Q : ℝ := HomogeneousGroup.homDim G
  set θ : ℝ := 1 - p * s / Q
  set cB : ℝ := quasiBallVolConst (G := G) N
  set c1 : ℝ := (cB / 2) ^ (1 + p * s / Q)
  set J : ℝ≥0∞ := gagliardoEnergy N s p Set.univ v
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hQ_pos : 0 < Q := HomogeneousGroup.homDim_pos
  have hQps : 0 < Q - p * s := sub_pos.mpr hQ
  have hpStar_pos : 0 < pStar := div_pos (mul_pos hQ_pos hp) hQps
  have hθ_pos : 0 < θ := by
    have : p * s / Q < 1 := (div_lt_one hQ_pos).mpr hQ
    linarith
  have hθ_lt_one : θ < 1 := by
    have : 0 < p * s / Q := div_pos (mul_pos hp hs0) hQ_pos
    linarith
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have h1mθ_eq : 1 - θ = p * s / Q := by ring
  have hpStar_div_p : pStar / p = θ⁻¹ := by
    have h1 : pStar / p = Q / (Q - p * s) := by
      dsimp only [pStar]; rw [mul_div_right_comm, mul_div_cancel_right₀ _ hp.ne']
    have h2 : θ = (Q - p * s) / Q := by
      dsimp only [θ]; rw [sub_div, div_self hQ_pos.ne']
    rw [h1, h2, inv_div]
  have hp_div_θ : p * θ⁻¹ = pStar := by
    rw [← hpStar_div_p]; field_simp [hp.ne']
  have hinvθ_gt_one : 1 < θ⁻¹ := one_lt_inv₀ hθ_pos |>.mpr hθ_lt_one
  have hcB_pos : 0 < cB := quasiBallVolConst_pos N
  have hc1_pos : 0 < c1 := Real.rpow_pos_of_pos (by positivity) _
  have h2m_pos : 0 < 1 - (2 : ℝ) ^ (-p) := by
    have hlt : (2 : ℝ) ^ (-p) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_zero.mpr hp)
    rw [Real.rpow_zero] at hlt; linarith
  let E : ℤ → Set G := fun k ↦ {x : G | (2 : ℝ) ^ (k : ℝ) < v x}
  let A : ℤ → Set G := fun k ↦ E k \ E (k + 1)
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ measurableSet_lt measurable_const hv_meas
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ (hE_meas k).diff (hE_meas (k + 1))
  have hE_anti : ∀ k l : ℤ, k ≤ l → E l ⊆ E k := fun k l hkl x hx ↦
    lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.cast_le.mpr hkl)) hx
  have hE_empty : ∀ k : ℤ, K0 ≤ k → E k = ∅ := fun k hk ↦ by
    ext x; simp only [E, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    exact (hv_bd x).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.cast_le.mpr hk))
  have hE_fin : ∀ k : ℤ, μG G (E k) ≠ ⊤ := fun k ↦
    ne_top_of_le_ne_top hv_supp (measure_mono fun x hx ↦
      lt_trans (Real.rpow_pos_of_pos (by norm_num) _) hx)
  have hA_disj : Pairwise fun k l : ℤ ↦ Disjoint (A k) (A l) := by
    intro k l hkl
    rw [Set.disjoint_left]
    intro x hxk hxl
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · exact hxk.2 (hE_anti (k + 1) l (by omega) hxl.1)
    · exact hxl.2 (hE_anti (l + 1) k (by omega) hxk.1)
  let d : ℤ → ℝ := fun k ↦ (μG G (E k)).toReal
  let a : ℤ → ℝ := fun k ↦ (μG G (A k)).toReal
  have hd_nn : ∀ k, 0 ≤ d k := fun _ ↦ ENNReal.toReal_nonneg
  have ha_nn : ∀ k, 0 ≤ a k := fun _ ↦ ENNReal.toReal_nonneg
  have ha_le_d : ∀ k, a k ≤ d k := fun k ↦
    ENNReal.toReal_mono (hE_fin k) (measure_mono sdiff_subset)
  have hd_zero : ∀ k, K0 ≤ k → d k = 0 := fun k hk ↦ by simp [d, hE_empty k hk]
  have hE_union_A : ∀ k : ℤ, E k = ⋃ l ∈ Finset.Ico k K0, A l := fun k ↦ by
    ext x
    simp only [mem_iUnion, Finset.mem_Ico]
    constructor
    · intro hxk
      have hlt : k < K0 := by
        by_contra hle; push Not at hle
        have := hE_empty k hle; rw [this] at hxk; exact hxk
      set S_x : Finset ℤ := (Finset.Ico k K0).filter (fun l ↦ (2 : ℝ) ^ (l : ℝ) < v x)
      have hSx_ne : S_x.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩,
        hxk⟩⟩
      let l₀ := S_x.max' hSx_ne
      have hl₀_mem := Finset.mem_filter.mp (Finset.max'_mem S_x hSx_ne)
      have hl₀_ico := Finset.mem_Ico.mp hl₀_mem.1
      refine ⟨l₀, hl₀_ico, hl₀_mem.2, fun hl1 ↦ ?_⟩
      by_cases htop : l₀ + 1 < K0
      · have hle := Finset.le_max' S_x (l₀ + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, htop⟩, hl1⟩)
        omega
      · have := hE_empty (l₀ + 1) (by omega); rw [this] at hl1; exact hl1
    · rintro ⟨l, ⟨hkl, _⟩, hxl⟩
      exact hE_anti k l hkl hxl.1
  let K : G → G → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (1 / N (y⁻¹ * x) ^ (Q + p * s))
  let D_enn : ℤ → ℝ≥0∞ := fun k ↦ ∫⁻ x in A k, ∫⁻ y in (E (k - 1))ᶜ, K x y ∂μG G ∂μG G
  let D : ℤ → ℝ := fun k ↦ (D_enn k).toReal
  have hD_nn : ∀ k, 0 ≤ D k := fun _ ↦ ENNReal.toReal_nonneg
  -- Step A: ∑_{k : ℤ} 2^{(k-1)p} D_enn k ≤ J
  have htsum_D_enn :
      ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (((k - 1 : ℤ) : ℝ) * p)) * D_enn k ≤ J := by
    have hterm : ∀ k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (((k - 1 : ℤ) : ℝ) * p)) * D_enn k ≤
        ∫⁻ x in A k, ∫⁻ y : G,
          ENNReal.ofReal (|v x - v y| ^ p / N (y⁻¹ * x) ^ (Q + p * s)) ∂μG G ∂μG G := by
      intro k
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (hA_meas k) fun x hx ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' (hE_meas (k - 1)).compl fun y hy ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      have hvx : (2 : ℝ) ^ (k : ℝ) < v x := hx.1
      have hvy : v y ≤ (2 : ℝ) ^ ((k - 1 : ℤ) : ℝ) := not_lt.mp hy
      have hdiff_ge : (2 : ℝ) ^ ((k - 1 : ℤ) : ℝ) ≤ |v x - v y| := by
        have h2 :
            (2 : ℝ) ^ (k : ℝ) = (2 : ℝ) ^ ((k - 1 : ℤ) : ℝ) + (2 : ℝ) ^ ((k - 1 : ℤ) : ℝ) := by
          have hk1 : (k : ℝ) = 1 + ((k - 1 : ℤ) : ℝ) := by push_cast; ring
          rw [hk1, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, two_mul]
        have hpos : (2 : ℝ) ^ ((k - 1 : ℤ) : ℝ) ≤ v x - v y := by linarith
        exact hpos.trans (le_abs_self _)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_one_div]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (hN.nonneg _) _)
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hdiff_ge hp.le
    calc ∑' k : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (((k - 1 : ℤ) : ℝ) * p)) * D_enn k
        ≤ ∑' k : ℤ, ∫⁻ x in A k, ∫⁻ y : G,
            ENNReal.ofReal (|v x - v y| ^ p / N (y⁻¹ * x) ^ (Q + p * s)) ∂μG G ∂μG G :=
          tsum_le_tsum hterm
      _ = ∫⁻ x in ⋃ k : ℤ, A k, ∫⁻ y : G,
            ENNReal.ofReal (|v x - v y| ^ p / N (y⁻¹ * x) ^ (Q + p * s)) ∂μG G ∂μG G :=
          (lintegral_iUnion hA_meas hA_disj _).symm
      _ ≤ ∫⁻ x : G, ∫⁻ y : G,
            ENNReal.ofReal (|v x - v y| ^ p / N (y⁻¹ * x) ^ (Q + p * s)) ∂μG G ∂μG G :=
          setLIntegral_le_lintegral _ _
      _ = J := by
          dsimp only [J, Q, μG]
          rw [gagliardoEnergy_def, Measure.restrict_univ]
  have hD_fin : ∀ k : ℤ, D_enn k ≠ ⊤ := fun k ↦ by
    have hle : ENNReal.ofReal ((2 : ℝ) ^ (((k - 1 : ℤ) : ℝ) * p)) * D_enn k ≤ J :=
      (le_tsum (fun j : ℤ ↦ ENNReal.ofReal ((2 : ℝ) ^ (((j - 1 : ℤ) : ℝ) * p)) * D_enn j) k).trans
        htsum_D_enn
    have hpos : ENNReal.ofReal ((2 : ℝ) ^ (((k - 1 : ℤ) : ℝ) * p)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
    intro htop; rw [htop, ENNReal.mul_top hpos] at hle
    exact hv_en (top_le_iff.mp hle)
  have hsum_D_le :
      ∀ F : Finset ℤ, ∑ k ∈ F, (2 : ℝ) ^ ((k : ℝ) * p) * D k ≤ (2 : ℝ) ^ p * J.toReal := by
    intro F
    have h1 : ∑ k ∈ F, ENNReal.ofReal ((2 : ℝ) ^ (((k - 1 : ℤ) : ℝ) * p)) * D_enn k ≤ J :=
      (sum_le_tsum F).trans htsum_D_enn
    have h2 : ∑ k ∈ F, (2 : ℝ) ^ (((k - 1 : ℤ) : ℝ) * p) * D k ≤ J.toReal := by
      have htoReal := ENNReal.toReal_mono hv_en h1
      rw [ENNReal.toReal_sum fun k _ ↦
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hD_fin k)] at htoReal
      refine (le_of_eq ?_).trans htoReal
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _)]
    calc ∑ k ∈ F, (2 : ℝ) ^ ((k : ℝ) * p) * D k
        = (2 : ℝ) ^ p * ∑ k ∈ F, (2 : ℝ) ^ (((k - 1 : ℤ) : ℝ) * p) * D k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          push_cast; congr 2; ring
      _ ≤ (2 : ℝ) ^ p * J.toReal := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by norm_num) _)
  -- Step B: for every k : ℤ, c1 * d k * d (k - 1) ^ (-(1 - θ)) ≤ ∑ l ∈ Ico k K0, D l
  have hlevel : ∀ k : ℤ, c1 * d k * d (k - 1) ^ (-(1 - θ)) ≤ ∑ l ∈ Finset.Ico k K0, D l := by
    intro k
    by_cases hdk : d k = 0
    · rw [hdk, mul_zero, zero_mul]; exact Finset.sum_nonneg fun l _ ↦ hD_nn l
    · have hEk_pos : 0 < μG G (E k) := by
        by_contra h0; push Not at h0
        have := le_antisymm h0 zero_le; exact hdk (by simp [d, this])
      have hEk1_pos : 0 < μG G (E (k - 1)) :=
        lt_of_lt_of_le hEk_pos (measure_mono (hE_anti (k - 1) k (by omega)))
      have hiso : ∀ x : G, ENNReal.ofReal (c1 * d (k - 1) ^ (-(1 - θ))) ≤
          ∫⁻ y in (E (k - 1))ᶜ, K x y ∂μG G := fun x ↦ by
        simpa only [c1, cB, d, h1mθ_eq, K] using
          lintegral_inv_quasiNorm_compl_ge N hs0 hp (hE_meas (k - 1)) hEk1_pos (hE_fin (k - 1)) x
      have hE_enn : ENNReal.ofReal (c1 * d k * d (k - 1) ^ (-(1 - θ))) ≤
          ∑ l ∈ Finset.Ico k K0, D_enn l := by
        calc ENNReal.ofReal (c1 * d k * d (k - 1) ^ (-(1 - θ)))
            = ENNReal.ofReal (c1 * d (k - 1) ^ (-(1 - θ))) * μG G (E k) := by
              rw [show c1 * d k * d (k - 1) ^ (-(1 - θ)) =
                  c1 * d (k - 1) ^ (-(1 - θ)) * d k by ring,
                ENNReal.ofReal_mul (mul_nonneg hc1_pos.le (Real.rpow_nonneg (hd_nn _) _)),
                ENNReal.ofReal_toReal (hE_fin k)]
          _ = ∫⁻ _ in E k, ENNReal.ofReal (c1 * d (k - 1) ^ (-(1 - θ))) ∂μG G :=
              (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ x in E k, ∫⁻ y in (E (k - 1))ᶜ, K x y ∂μG G ∂μG G :=
              setLIntegral_mono' (hE_meas k) fun x _ ↦ hiso x
          _ = ∑ l ∈ Finset.Ico k K0, ∫⁻ x in A l, ∫⁻ y in (E (k - 1))ᶜ, K x y ∂μG G ∂μG G := by
              rw [hE_union_A k, lintegral_biUnion_finset (fun l _ m _ hlm ↦ hA_disj hlm)
                (fun l _ ↦ hA_meas l)]
          _ ≤ ∑ l ∈ Finset.Ico k K0, D_enn l := by
              refine Finset.sum_le_sum fun l hl ↦ ?_
              refine setLIntegral_mono' (hA_meas l) fun x _ ↦ ?_
              exact lintegral_mono_set (compl_subset_compl.mpr
                (hE_anti (k - 1) (l - 1) (by have := (Finset.mem_Ico.mp hl).1; omega)))
      have hto := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun l _ ↦ hD_fin l) hE_enn
      rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hc1_pos.le (hd_nn k))
          (Real.rpow_nonneg (hd_nn _) _)),
        ENNReal.toReal_sum fun l _ ↦ hD_fin l] at hto
      exact hto
  -- Step C: Finite weighted sum bound via summation by parts + geometric series
  have hsum_weighted : ∀ N0 : ℕ,
      ∑ k ∈ Finset.Ico (-(N0 : ℤ)) K0, (2 : ℝ) ^ ((k : ℝ) * p) * (d k * d (k - 1) ^ (-(1 - θ))) ≤
        (2 : ℝ) ^ p * c1⁻¹ / (1 - (2 : ℝ) ^ (-p)) * J.toReal := by
    intro N0
    set I : Finset ℤ := Finset.Ico (-(N0 : ℤ)) K0
    have h1 : c1 * ∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * p) * (d k * d (k - 1) ^ (-(1 - θ))) ≤
        ∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * p) * ∑ l ∈ Finset.Ico k K0, D l := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [show c1 * ((2 : ℝ) ^ ((k : ℝ) * p) * (d k * d (k - 1) ^ (-(1 - θ)))) =
        (2 : ℝ) ^ ((k : ℝ) * p) * (c1 * d k * d (k - 1) ^ (-(1 - θ))) by ring]
      exact mul_le_mul_of_nonneg_left (hlevel k) (Real.rpow_nonneg (by norm_num) _)
    have h2 : ∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * p) * ∑ l ∈ Finset.Ico k K0, D l ≤
        (1 - (2 : ℝ) ^ (-p))⁻¹ * ∑ l ∈ I, (2 : ℝ) ^ ((l : ℝ) * p) * D l := by
      have hcomm : ∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * p) * ∑ l ∈ Finset.Ico k K0, D l =
          ∑ l ∈ I, (∑ k ∈ I.filter (fun k ↦ k ≤ l), (2 : ℝ) ^ ((k : ℝ) * p)) * D l := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        calc ∑ k ∈ I, ∑ l ∈ Finset.Ico k K0, (2 : ℝ) ^ ((k : ℝ) * p) * D l
            = ∑ k ∈ I, ∑ l ∈ I, if k ≤ l then (2 : ℝ) ^ ((k : ℝ) * p) * D l else 0 := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext l; simp only [I, Finset.mem_Ico, Finset.mem_filter]
              have hk1 := (Finset.mem_Ico.mp hk).1
              constructor
              · intro hl; exact ⟨⟨by omega, hl.2⟩, hl.1⟩
              · intro hl; exact ⟨hl.2, hl.1.2⟩
          _ = ∑ l ∈ I, ∑ k ∈ I, if k ≤ l then (2 : ℝ) ^ ((k : ℝ) * p) * D l else 0 :=
              Finset.sum_comm
          _ = ∑ l ∈ I, ∑ k ∈ I.filter (fun k ↦ k ≤ l), (2 : ℝ) ^ ((k : ℝ) * p) * D l := by
              refine Finset.sum_congr rfl fun l _ ↦ (Finset.sum_filter _ _).symm
      rw [hcomm, Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl ↦ ?_
      rw [show (1 - (2 : ℝ) ^ (-p))⁻¹ * ((2 : ℝ) ^ ((l : ℝ) * p) * D l) =
        ((2 : ℝ) ^ ((l : ℝ) * p) / (1 - (2 : ℝ) ^ (-p))) * D l by ring]
      refine mul_le_mul_of_nonneg_right ?_ (hD_nn l)
      set m0 : ℕ := (l - (-(N0 : ℤ))).toNat
      have hm0 : (m0 : ℤ) = l + N0 := by
        have := (Finset.mem_Ico.mp hl).1; omega
      have hgeom : ∑ k ∈ I.filter (fun k ↦ k ≤ l), (2 : ℝ) ^ ((k : ℝ) * p) =
          (2 : ℝ) ^ ((l : ℝ) * p) * ∑ j ∈ Finset.range (m0 + 1), ((2 : ℝ) ^ (-p)) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ ↦ (l - k).toNat) ?_ ?_ ?_ ?_
        · intro k hk
          have h1' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1).1
          have h2' := (Finset.mem_filter.mp hk).2
          rw [Finset.mem_range]; omega
        · intro k1 hk1 k2 hk2 heq
          have h21 := (Finset.mem_filter.mp hk1).2
          have h22 := (Finset.mem_filter.mp hk2).2
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨l - j, ?_, by omega⟩
          rw [Finset.mem_filter]
          have hll := Finset.mem_Ico.mp hl
          exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          have hkl := (Finset.mem_filter.mp hk).2
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have hcast : (((l - k).toNat : ℕ) : ℝ) = (l : ℝ) - (k : ℝ) := by
            have : ((l - k).toNat : ℤ) = l - k := Int.toNat_of_nonneg (by omega)
            exact_mod_cast this
          rw [hcast]; congr 1; ring
      rw [hgeom, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
      have hr0 : 0 ≤ (2 : ℝ) ^ (-p) := Real.rpow_nonneg (by norm_num) _
      have hr1 : (2 : ℝ) ^ (-p) < 1 := by linarith
      rw [geom_sum_eq hr1.ne]
      have hnum : 1 - ((2 : ℝ) ^ (-p)) ^ (m0 + 1) ≤ 1 := by
        linarith [pow_nonneg hr0 (m0 + 1)]
      calc (((2 : ℝ) ^ (-p)) ^ (m0 + 1) - 1) / ((2 : ℝ) ^ (-p) - 1)
          = (1 - ((2 : ℝ) ^ (-p)) ^ (m0 + 1)) / (1 - (2 : ℝ) ^ (-p)) := by
            rw [← neg_div_neg_eq]; congr 1 <;> ring
        _ ≤ 1 / (1 - (2 : ℝ) ^ (-p)) := div_le_div_of_nonneg_right hnum h2m_pos.le
        _ = (1 - (2 : ℝ) ^ (-p))⁻¹ := one_div _
    have h3 : c1 * ∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * p) * (d k * d (k - 1) ^ (-(1 - θ))) ≤
        (1 - (2 : ℝ) ^ (-p))⁻¹ * ((2 : ℝ) ^ p * J.toReal) :=
      h1.trans (h2.trans (mul_le_mul_of_nonneg_left (hsum_D_le I) (inv_nonneg.mpr h2m_pos.le)))
    calc ∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * p) * (d k * d (k - 1) ^ (-(1 - θ)))
        ≤ c1⁻¹ * ((1 - (2 : ℝ) ^ (-p))⁻¹ * ((2 : ℝ) ^ p * J.toReal)) := by
          rw [← inv_mul_cancel_left₀ hc1_pos.ne' (∑ k ∈ I, _)]
          exact mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hc1_pos.le)
      _ = (2 : ℝ) ^ p * c1⁻¹ / (1 - (2 : ℝ) ^ (-p)) * J.toReal := by ring
  -- Step D: Summability of T = ∑' k : ℤ, 2^{kp} d_k^θ and self-improving Hölder bound
  set M : ℝ := (μG G {x : G | 0 < v x}).toReal
  have hd_le_M : ∀ k : ℤ, d k ≤ M := fun k ↦
    ENNReal.toReal_mono hv_supp (measure_mono fun x hx ↦
      lt_trans (Real.rpow_pos_of_pos (by norm_num) _) hx)
  have hT_summable : Summable (fun k : ℤ ↦ (2 : ℝ) ^ ((k : ℝ) * p) * d k ^ θ) := by
    have hgeom_sum : Summable (fun n : ℕ ↦ (2 : ℝ) ^ (((K0 : ℝ) - (n : ℝ)) * p) * M ^ θ) := by
      have hEq : (fun n : ℕ ↦ (2 : ℝ) ^ (((K0 : ℝ) - (n : ℝ)) * p) * M ^ θ) =
          fun n : ℕ ↦ ((2 : ℝ) ^ ((K0 : ℝ) * p) * M ^ θ) * ((2 : ℝ) ^ (-p)) ^ n := by
        ext n
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((2 : ℝ) ^ ((K0 : ℝ) * p) * M ^ θ) * (2 : ℝ) ^ (-p * (n : ℝ)) =
            ((2 : ℝ) ^ ((K0 : ℝ) * p) * (2 : ℝ) ^ (-p * (n : ℝ))) * M ^ θ by ring,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 2; ring
      rw [hEq]
      exact (summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _)
        (by linarith)).mul_left _
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (hd_nn k) _))
      (f := fun k : ℤ ↦ if k < K0 then (2 : ℝ) ^ ((k : ℝ) * p) * M ^ θ else 0) ?_ ?_
    · intro k
      by_cases hk : k < K0
      · simp only [hk, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hd_nn k) (hd_le_M k) hθ_pos.le) (Real.rpow_nonneg (by norm_num) _)
      · simp only [hk, ↓reduceIte, hd_zero k (by omega), Real.zero_rpow hθ_pos.ne', mul_zero,
          le_rfl]
    · have hEquiv : (fun k : ℤ ↦ if k < K0 then (2 : ℝ) ^ ((k : ℝ) * p) * M ^ θ else 0) =
          (fun k : ℤ ↦ if 0 ≤ K0 - k then (2 : ℝ) ^ ((k : ℝ) * p) * M ^ θ else 0) -
            fun k : ℤ ↦ if k = K0 then (2 : ℝ) ^ ((k : ℝ) * p) * M ^ θ else 0 := by
        ext k; simp only [Pi.sub_apply]
        rcases lt_trichotomy k K0 with hk | rfl | hk
        · simp [hk, hk.le, hk.ne]
        · simp
        · simp [hk.not_gt, hk.not_ge, hk.ne']
      have hpos_side : Summable (fun k : ℤ ↦
          if 0 ≤ K0 - k then (2 : ℝ) ^ ((k : ℝ) * p) * M ^ θ else 0) := by
        rw [← (Equiv.subLeft K0).summable_iff]
        have hcomp :
            ((fun k : ℤ ↦ if 0 ≤ K0 - k then (2 : ℝ) ^ ((k : ℝ) * p) * M ^ θ else 0) ∘
              Equiv.subLeft K0) =
            fun m : ℤ ↦ if 0 ≤ m then (2 : ℝ) ^ (((K0 - m : ℤ) : ℝ) * p) * M ^ θ else 0 := by
          ext m; simp [Equiv.subLeft]
        rw [hcomp]
        refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
        · simpa using hgeom_sum
        · have h0 : (fun n : ℕ ↦ if (0 : ℤ) ≤ -((n : ℤ)) then
              (2 : ℝ) ^ (((K0 - -(n : ℤ) : ℤ) : ℝ) * p) * M ^ θ else 0) =
              fun n : ℕ ↦ if n = 0 then (2 : ℝ) ^ ((K0 : ℝ) * p) * M ^ θ else 0 := by
            ext n; cases n with
            | zero => simp
            | succ m =>
              have hneg : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by omega
              simp only [hneg, ↓reduceIte, Nat.succ_ne_zero]
          rw [h0]
          exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
            simp only [Finset.mem_singleton] at hn; simp [hn]
      rw [hEquiv]
      exact hpos_side.sub (summable_of_ne_finset_zero (s := {K0}) fun k hk ↦ by
        simp only [Finset.mem_singleton] at hk; simp [hk])
  set T : ℝ := ∑' k : ℤ, (2 : ℝ) ^ ((k : ℝ) * p) * d k ^ θ
  have hT_nn : 0 ≤ T := tsum_nonneg fun k ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_nonneg (hd_nn k) _)
  set B_val : ℝ := (2 : ℝ) ^ p * c1⁻¹ / (1 - (2 : ℝ) ^ (-p)) * J.toReal
  have hB_nn : 0 ≤ B_val := by positivity
  -- Hölder on Ico (-N0) K0 gives S_N0 ≤ B_val ^ θ * (2^p * T) ^ (1 - θ)
  have hSN_le : ∀ N0 : ℕ,
      ∑ k ∈ Finset.Ico (-(N0 : ℤ)) K0, (2 : ℝ) ^ ((k : ℝ) * p) * d k ^ θ ≤
        B_val ^ θ * ((2 : ℝ) ^ p * T) ^ (1 - θ) := by
    intro N0
    set I : Finset ℤ := Finset.Ico (-(N0 : ℤ)) K0
    let f1 : ℤ → ℝ := fun k ↦ ((2 : ℝ) ^ ((k : ℝ) * p) * (d k * d (k - 1) ^ (-(1 - θ)))) ^ θ
    let f2 : ℤ → ℝ := fun k ↦ ((2 : ℝ) ^ ((k : ℝ) * p) * d (k - 1) ^ θ) ^ (1 - θ)
    have hsplit : ∀ k : ℤ, (2 : ℝ) ^ ((k : ℝ) * p) * d k ^ θ = f1 k * f2 k := fun k ↦ by
      dsimp only [f1, f2]
      by_cases hdk1 : d (k - 1) = 0
      · have hdk : d k = 0 := le_antisymm
          ((ENNReal.toReal_mono (hE_fin (k - 1))
              (measure_mono (hE_anti (k - 1) k (by omega)))).trans
            (le_of_eq hdk1)) (hd_nn k)
        rw [hdk, hdk1, Real.zero_rpow hθ_pos.ne', mul_zero, zero_mul, mul_zero,
          Real.zero_rpow hθ_pos.ne', zero_mul]
      · have hdk1_pos : 0 < d (k - 1) := lt_of_le_of_ne (hd_nn _) (Ne.symm hdk1)
        have h2p : 0 < (2 : ℝ) ^ ((k : ℝ) * p) := Real.rpow_pos_of_pos (by norm_num) _
        rw [Real.mul_rpow h2p.le (mul_nonneg (hd_nn k) (Real.rpow_nonneg hdk1_pos.le _)),
          Real.mul_rpow (hd_nn k) (Real.rpow_nonneg hdk1_pos.le _),
          Real.mul_rpow h2p.le (Real.rpow_nonneg hdk1_pos.le _),
          ← Real.rpow_mul hdk1_pos.le, ← Real.rpow_mul hdk1_pos.le]
        calc (2 : ℝ) ^ ((k : ℝ) * p) * d k ^ θ
            = (((2 : ℝ) ^ ((k : ℝ) * p)) ^ θ * ((2 : ℝ) ^ ((k : ℝ) * p)) ^ (1 - θ)) * d k ^ θ *
                (d (k - 1) ^ (-(1 - θ) * θ) * d (k - 1) ^ (θ * (1 - θ))) := by
              rw [← Real.rpow_add h2p, ← Real.rpow_add hdk1_pos]
              have h1' : θ + (1 - θ) = 1 := by ring
              have h2' : -(1 - θ) * θ + θ * (1 - θ) = 0 := by ring
              rw [h1', h2', Real.rpow_one, Real.rpow_zero, mul_one]
          _ = (((2 : ℝ) ^ ((k : ℝ) * p)) ^ θ * (d k ^ θ * d (k - 1) ^ (-(1 - θ) * θ))) *
                (((2 : ℝ) ^ ((k : ℝ) * p)) ^ (1 - θ) * d (k - 1) ^ (θ * (1 - θ))) := by ring
    have hconj : Real.HolderConjugate θ⁻¹ (1 - θ)⁻¹ := by
      refine Real.holderConjugate_iff.mpr ⟨hinvθ_gt_one, ?_⟩
      rw [inv_inv, inv_inv]; ring
    have hholder := Real.inner_le_Lp_mul_Lq I f1 f2 hconj
    have hf1_pow : ∀ k, |f1 k| ^ θ⁻¹ =
        (2 : ℝ) ^ ((k : ℝ) * p) * (d k * d (k - 1) ^ (-(1 - θ))) := fun k ↦ by
      have hnn : 0 ≤ (2 : ℝ) ^ ((k : ℝ) * p) * (d k * d (k - 1) ^ (-(1 - θ))) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (mul_nonneg (hd_nn k) (Real.rpow_nonneg (hd_nn _) _))
      rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
        mul_inv_cancel₀ hθ_pos.ne', Real.rpow_one]
    have hf2_pow : ∀ k, |f2 k| ^ (1 - θ)⁻¹ = (2 : ℝ) ^ ((k : ℝ) * p) * d (k - 1) ^ θ := fun k ↦ by
      have hnn : 0 ≤ (2 : ℝ) ^ ((k : ℝ) * p) * d (k - 1) ^ θ :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (hd_nn _) _)
      rw [abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
        mul_inv_cancel₀ h1mθ_pos.ne', Real.rpow_one]
    simp_rw [hf1_pow, hf2_pow, one_div, inv_inv] at hholder
    have hshift : ∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * p) * d (k - 1) ^ θ ≤ (2 : ℝ) ^ p * T := by
      have hEq : ∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * p) * d (k - 1) ^ θ =
          (2 : ℝ) ^ p * ∑ j ∈ I.image (fun k : ℤ ↦ k - 1), (2 : ℝ) ^ ((j : ℝ) * p) * d j ^ θ := by
        rw [Finset.mul_sum, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        push_cast; congr 2; ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_left
        (hT_summable.sum_le_tsum _ fun k _ ↦
          mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (hd_nn k) _))
        (Real.rpow_nonneg (by norm_num) _)
    calc ∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * p) * d k ^ θ
        = ∑ k ∈ I, f1 k * f2 k := Finset.sum_congr rfl fun k _ ↦ hsplit k
      _ ≤ (∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * p) * (d k * d (k - 1) ^ (-(1 - θ)))) ^ θ *
            (∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * p) * d (k - 1) ^ θ) ^ (1 - θ) := hholder
      _ ≤ B_val ^ θ * ((2 : ℝ) ^ p * T) ^ (1 - θ) :=
          mul_le_mul (Real.rpow_le_rpow
              (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                (mul_nonneg (hd_nn k) (Real.rpow_nonneg (hd_nn _) _)))
              (hsum_weighted N0) hθ_pos.le)
            (Real.rpow_le_rpow
              (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                (Real.rpow_nonneg (hd_nn _) _))
              hshift h1mθ_pos.le)
            (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg
              (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (hd_nn _) _)) _)
            (Real.rpow_nonneg hB_nn _)
  -- Step E: Pass to limit N0 → ∞ to get T ≤ 2^{p(1-θ)/θ} * B_val
  have hT_le_holder : T ≤ B_val ^ θ * ((2 : ℝ) ^ p * T) ^ (1 - θ) := by
    have htend : Tendsto (fun N0 : ℕ ↦
        ∑ k ∈ Finset.Ico (-(N0 : ℤ)) (max K0 (N0 : ℤ)), (2 : ℝ) ^ ((k : ℝ) * p) * d k ^ θ)
        atTop (𝓝 T) := by
      have hhas := hT_summable.hasSum
      rw [HasSum] at hhas
      refine hhas.comp ?_
      rw [SummationFilter.unconditional_filter, Filter.tendsto_atTop_atTop]
      intro F
      by_cases hF : F.Nonempty
      · set m1 : ℕ := (F.image Int.natAbs).max' (hF.image _)
        refine ⟨m1 + 1, fun N0 hN0 ↦ ?_⟩
        intro k hk
        rw [Finset.mem_Ico]
        have hle : k.natAbs ≤ m1 := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hk)
        have h1' : -(N0 : ℤ) ≤ k := by omega
        have h2' : k < (N0 : ℤ) := by omega
        exact ⟨h1', lt_of_lt_of_le h2' (le_max_right _ _)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hF
        exact ⟨0, fun N0 _ ↦ by simp [hF]⟩
    have htend_Ico : Tendsto (fun N0 : ℕ ↦
        ∑ k ∈ Finset.Ico (-(N0 : ℤ)) K0, (2 : ℝ) ^ ((k : ℝ) * p) * d k ^ θ) atTop (𝓝 T) := by
      refine htend.congr fun N0 ↦ ?_
      refine (Finset.sum_subset (Finset.Ico_subset_Ico_right (le_max_left _ _)) ?_).symm
      intro k hk hnot
      have hkge : K0 ≤ k := by
        have h1' := Finset.mem_Ico.mp hk
        by_contra hlt; push Not at hlt
        exact hnot (Finset.mem_Ico.mpr ⟨h1'.1, hlt⟩)
      simp [hd_zero k hkge, Real.zero_rpow hθ_pos.ne']
    exact le_of_tendsto htend_Ico (Filter.Eventually.of_forall hSN_le)
  have hT_bound : T ≤ (2 : ℝ) ^ (p * (1 - θ) / θ) * B_val := by
    by_cases hT0 : T = 0
    · rw [hT0]; positivity
    · have hT_pos : 0 < T := lt_of_le_of_ne hT_nn (Ne.symm hT0)
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hT_pos.le, ← mul_assoc] at hT_le_holder
      have hT_rpow : T ^ θ ≤ B_val ^ θ * ((2 : ℝ) ^ p) ^ (1 - θ) := by
        have hdiv :=
          div_le_div_of_nonneg_right hT_le_holder (Real.rpow_pos_of_pos hT_pos (1 - θ)).le
        rw [mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hT_pos (1 - θ)).ne'] at hdiv
        rwa [show T / T ^ (1 - θ) = T ^ θ by
          rw [div_eq_mul_inv, ← Real.rpow_neg hT_pos.le,
            ← Real.rpow_one_add' hT_pos.le (by linarith : (1 : ℝ) + -(1 - θ) ≠ 0)]
          congr 1; ring] at hdiv
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hT_pos.le _) hT_rpow (inv_nonneg.mpr hθ_pos.le)
      rw [← Real.rpow_mul hT_pos.le, mul_inv_cancel₀ hθ_pos.ne', Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg hB_nn _)
          (Real.rpow_nonneg (Real.rpow_nonneg (by norm_num) _) _),
        ← Real.rpow_mul hB_nn, mul_inv_cancel₀ hθ_pos.ne', Real.rpow_one,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hr
      simpa only [mul_comm, div_eq_mul_inv, mul_assoc] using hr
  -- Step F: Bound ∫⁻ v^{p*} via dyadic decomposition and ℓ¹ ↪ ℓ^{1/θ}
  have hsupp_eq : {x : G | 0 < v x} = ⋃ N0 : ℕ, ⋃ k ∈ Finset.Ico (-(N0 : ℤ)) K0, A k := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_Ico]
    constructor
    · intro hvx
      obtain ⟨N0, hN0⟩ := exists_nat_gt ((v x)⁻¹)
      have h2lt : (2 : ℝ) ^ ((-(N0 : ℤ) : ℤ) : ℝ) < v x := by
        have hpow : (N0 : ℝ) < (2 : ℝ) ^ N0 := by
          exact_mod_cast Nat.lt_two_pow_self (n := N0)
        have hinv : ((2 : ℝ) ^ N0)⁻¹ < v x := by
          rw [inv_lt_comm₀ (by positivity) hvx]; exact hN0.trans hpow
        simpa [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast] using hinv
      have hmem : x ∈ E (-(N0 : ℤ)) := h2lt
      rw [hE_union_A (-(N0 : ℤ))] at hmem
      simp only [mem_iUnion, Finset.mem_Ico] at hmem
      exact ⟨N0, hmem⟩
    · rintro ⟨N0, k, _, hxk⟩
      exact lt_trans (Real.rpow_pos_of_pos (by norm_num) _) hxk.1
  have hpart : ∀ N0 : ℕ,
      ∫⁻ x in ⋃ k ∈ Finset.Ico (-(N0 : ℤ)) K0, A k, ENNReal.ofReal (v x ^ pStar) ∂μG G ≤
        ENNReal.ofReal (homFracSobolevConst (G := G) N s p * J.toReal ^ (pStar / p)) := by
    intro N0
    set I : Finset ℤ := Finset.Ico (-(N0 : ℤ)) K0
    have h1 : ∫⁻ x in ⋃ k ∈ I, A k, ENNReal.ofReal (v x ^ pStar) ∂μG G ≤
        ENNReal.ofReal ((2 : ℝ) ^ pStar * ∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * pStar) * a k) := by
      rw [lintegral_biUnion_finset (fun k _ l _ hkl ↦ hA_disj hkl) (fun k _ ↦ hA_meas k)]
      have hterm : ∀ k ∈ I, ∫⁻ x in A k, ENNReal.ofReal (v x ^ pStar) ∂μG G ≤
          ENNReal.ofReal ((2 : ℝ) ^ pStar * ((2 : ℝ) ^ ((k : ℝ) * pStar) * a k)) := fun k _ ↦ by
        calc ∫⁻ x in A k, ENNReal.ofReal (v x ^ pStar) ∂μG G
            ≤ ∫⁻ _ in A k, ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℤ) : ℝ) * pStar)) ∂μG G := by
              refine setLIntegral_mono' (hA_meas k) fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
              have hle : v x ≤ (2 : ℝ) ^ ((k + 1 : ℤ) : ℝ) := not_lt.mp hx.2
              rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              exact Real.rpow_le_rpow (hv_nn x) hle hpStar_pos.le
          _ = ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℤ) : ℝ) * pStar)) * μG G (A k) :=
              setLIntegral_const _ _
          _ = ENNReal.ofReal ((2 : ℝ) ^ pStar * ((2 : ℝ) ^ ((k : ℝ) * pStar) * a k)) := by
              have hAfin : μG G (A k) ≠ ⊤ :=
                ne_top_of_le_ne_top (hE_fin k) (measure_mono sdiff_subset)
              rw [← ENNReal.ofReal_toReal hAfin,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
              congr 1
              rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              push_cast; congr 2; ring
      calc ∑ k ∈ I, ∫⁻ x in A k, ENNReal.ofReal (v x ^ pStar) ∂μG G
          ≤ ∑ k ∈ I, ENNReal.ofReal ((2 : ℝ) ^ pStar * ((2 : ℝ) ^ ((k : ℝ) * pStar) * a k)) :=
            Finset.sum_le_sum hterm
        _ = ENNReal.ofReal (∑ k ∈ I, (2 : ℝ) ^ pStar * ((2 : ℝ) ^ ((k : ℝ) * pStar) * a k)) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by
              exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (ha_nn k))).symm
        _ = ENNReal.ofReal ((2 : ℝ) ^ pStar * ∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * pStar) * a k) := by
            rw [← Finset.mul_sum]
    have h2 : ∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * pStar) * a k ≤ T ^ θ⁻¹ := by
      calc ∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * pStar) * a k
          ≤ ∑ k ∈ I, ((2 : ℝ) ^ ((k : ℝ) * p) * d k ^ θ) ^ θ⁻¹ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (hd_nn k) _),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (hd_nn k),
              mul_inv_cancel₀ hθ_pos.ne', Real.rpow_one, mul_assoc, hp_div_θ]
            exact mul_le_mul_of_nonneg_left (ha_le_d k) (Real.rpow_nonneg (by norm_num) _)
        _ ≤ (∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * p) * d k ^ θ) ^ θ⁻¹ :=
            sum_rpow_le_rpow_sum I (fun k _ ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _)
              (Real.rpow_nonneg (hd_nn k) _)) hinvθ_gt_one.le
        _ ≤ T ^ θ⁻¹ := Real.rpow_le_rpow
            (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _)
              (Real.rpow_nonneg (hd_nn k) _))
            (hT_summable.sum_le_tsum I fun k _ ↦ mul_nonneg (Real.rpow_nonneg (by norm_num) _)
              (Real.rpow_nonneg (hd_nn k) _))
            (inv_nonneg.mpr hθ_pos.le)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    have h3 : T ^ θ⁻¹ ≤ ((2 : ℝ) ^ (p * (1 - θ) / θ) *
        ((2 : ℝ) ^ p * c1⁻¹ / (1 - (2 : ℝ) ^ (-p)))) ^ (pStar / p) * J.toReal ^ (pStar / p) := by
      rw [hpStar_div_p, ← Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
      have hB_eq : (2 : ℝ) ^ (p * (1 - θ) / θ) * B_val =
          ((2 : ℝ) ^ (p * (1 - θ) / θ) * ((2 : ℝ) ^ p * c1⁻¹ / (1 - (2 : ℝ) ^ (-p)))) *
            J.toReal := by dsimp only [B_val]; ring
      rw [← hB_eq]
      exact Real.rpow_le_rpow hT_nn hT_bound (inv_nonneg.mpr hθ_pos.le)
    calc (2 : ℝ) ^ pStar * ∑ k ∈ I, (2 : ℝ) ^ ((k : ℝ) * pStar) * a k
        ≤ (2 : ℝ) ^ pStar * T ^ θ⁻¹ :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by norm_num) _)
      _ ≤ (2 : ℝ) ^ pStar * (((2 : ℝ) ^ (p * (1 - θ) / θ) *
            ((2 : ℝ) ^ p * c1⁻¹ / (1 - (2 : ℝ) ^ (-p)))) ^ (pStar / p) *
            J.toReal ^ (pStar / p)) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by norm_num) _)
      _ = homFracSobolevConst (G := G) N s p * J.toReal ^ (pStar / p) := by
          unfold homFracSobolevConst; dsimp only [Q, θ, pStar, c1, cB]; ring
  -- Pass from partial unions to {v > 0}, then to univ
  have huniv_eq : ∫⁻ x : G, ENNReal.ofReal (v x ^ pStar) ∂μG G =
      ∫⁻ x in {x : G | 0 < v x}, ENNReal.ofReal (v x ^ pStar) ∂μG G := by
    rw [← lintegral_indicator (measurableSet_lt measurable_const hv_meas)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : 0 < v x
    · simp [hx]
    · have h0 : v x = 0 := le_antisymm (not_lt.mp hx) (hv_nn x)
      simp [h0, Real.zero_rpow hpStar_pos.ne']
  rw [huniv_eq, hsupp_eq]
  have hU_meas : ∀ N0 : ℕ, MeasurableSet (⋃ k ∈ Finset.Ico (-(N0 : ℤ)) K0, A k) := fun N0 ↦
    Finset.measurableSet_biUnion _ fun k _ ↦ hA_meas k
  have hmono : Monotone (fun N0 : ℕ ↦ ⋃ k ∈ Finset.Ico (-(N0 : ℤ)) K0, A k) := by
    intro m n hmn
    exact biUnion_subset_biUnion_left fun k hk ↦ Finset.mem_Ico.mpr
      ⟨by have := (Finset.mem_Ico.mp hk).1; omega, (Finset.mem_Ico.mp hk).2⟩
  rw [← lintegral_indicator (MeasurableSet.iUnion hU_meas)]
  have hind_eq : (⋃ N0 : ℕ, ⋃ k ∈ Finset.Ico (-(N0 : ℤ)) K0, A k).indicator
      (fun x ↦ ENNReal.ofReal (v x ^ pStar)) =
      fun x ↦ ⨆ N0 : ℕ, (⋃ k ∈ Finset.Ico (-(N0 : ℤ)) K0, A k).indicator
        (fun x ↦ ENNReal.ofReal (v x ^ pStar)) x := by
    ext x
    by_cases hx : x ∈ ⋃ N0 : ℕ, ⋃ k ∈ Finset.Ico (-(N0 : ℤ)) K0, A k
    · rw [indicator_of_mem hx]
      obtain ⟨N0, hN0⟩ := mem_iUnion.mp hx
      refine le_antisymm ?_ (iSup_le fun n ↦ indicator_le_self _ _ x)
      exact le_iSup_of_le N0 (by rw [indicator_of_mem hN0])
    · rw [indicator_of_notMem hx]
      symm
      exact le_antisymm (iSup_le fun N0 ↦ by
        rw [indicator_of_notMem (fun h ↦ hx (mem_iUnion.mpr ⟨N0, h⟩))]) zero_le
  rw [hind_eq, lintegral_iSup]
  · refine iSup_le fun N0 ↦ ?_
    rw [lintegral_indicator (hU_meas N0)]
    exact hpart N0
  · intro N0
    exact (hv_meas.pow_const pStar).ennreal_ofReal.indicator (hU_meas N0)
  · intro m n hmn x
    exact indicator_le_indicator_of_subset (hmono hmn) (fun _ ↦ zero_le) x

/-- Monotone convergence removes the truncation from `lintegral_rpow_trunc_le` for any
`u ∈ W^{s,p}(G)`. -/
private lemma lintegral_rpow_abs_le_of_memFracSobolev (N : G → ℝ)
    [hN : HomogeneousGroup.IsQuasiNorm N]
    {s p : ℝ} (hs0 : 0 < s) (hp1 : 1 ≤ p) (hQ : p * s < HomogeneousGroup.homDim G)
    {u : G → ℝ} (hu : MemFracSobolev N s p Set.univ u) :
    let pStar := HomogeneousGroup.homDim G * p / (HomogeneousGroup.homDim G - p * s)
    ∫⁻ x : G, ENNReal.ofReal (|u x| ^ pStar) ∂μG G ≤
      ENNReal.ofReal (homFracSobolevConst (G := G) N s p *
        (gagliardoSeminorm N s p Set.univ u) ^ pStar) := by
  intro pStar
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hQ_pos : 0 < HomogeneousGroup.homDim G := HomogeneousGroup.homDim_pos
  have hQps : 0 < HomogeneousGroup.homDim G - p * s := sub_pos.mpr hQ
  have hpStar_pos : 0 < pStar := div_pos (mul_pos hQ_pos hp) hQps
  obtain ⟨hu_lp_raw, hu_en_lt⟩ := (memFracSobolev_iff N s p Set.univ u).mp hu
  have hu_lp : MemLp u (ENNReal.ofReal p) (μG G) := by
    simpa [μG, Measure.restrict_univ] using hu_lp_raw
  have hu_aem : AEMeasurable u (μG G) := hu_lp.aestronglyMeasurable.aemeasurable
  let u0 : G → ℝ := hu_aem.mk u
  have hu0_meas : Measurable u0 := hu_aem.measurable_mk
  have hu0_ae : u =ᵐ[μG G] u0 := hu_aem.ae_eq_mk
  have hu0_en_eq : gagliardoEnergy N s p Set.univ u0 = gagliardoEnergy N s p Set.univ u :=
    gagliardoEnergy_congr_ae hp (by simpa [Measure.restrict_univ] using hu0_meas.aemeasurable)
      (by simpa [Measure.restrict_univ] using hu0_ae.symm)
  have hu0_lp : MemLp u0 (ENNReal.ofReal p) (μG G) := hu_lp.ae_eq hu0_ae
  let v : ℕ → G → ℝ := fun n x ↦ min (max (|u0 x| - ((n + 1 : ℝ))⁻¹) 0) (n + 1 : ℝ)
  have hv_meas : ∀ n, Measurable (v n) := fun n ↦
    (((continuous_abs.measurable.comp hu0_meas).sub measurable_const).max measurable_const).min
      measurable_const
  have hv_nn : ∀ n x, 0 ≤ v n x := fun n x ↦ le_min (le_max_right _ _) (by positivity)
  have hv_bd : ∀ n x, v n x ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℤ) : ℝ) := fun n x ↦ by
    have hle : (n + 1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
    exact (min_le_right _ _).trans (by rw [Int.cast_natCast, Real.rpow_natCast]; exact hle)
  have hv_lip : ∀ n x y, |v n x - v n y| ≤ |u0 x - u0 y| := fun n x y ↦ by
    have h1 : ∀ a b c : ℝ, |min a c - min b c| ≤ |a - b| := fun a b c ↦ by
      rw [abs_le]; constructor <;>
        rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb <;>
        simp [*] <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    have h2 : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b ↦ by
      rw [abs_le]; constructor <;>
        rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
        simp [*] <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    calc |v n x - v n y|
        ≤ |max (|u0 x| - ((n + 1 : ℝ))⁻¹) 0 - max (|u0 y| - ((n + 1 : ℝ))⁻¹) 0| := h1 _ _ _
      _ ≤ |(|u0 x| - ((n + 1 : ℝ))⁻¹) - (|u0 y| - ((n + 1 : ℝ))⁻¹)| := h2 _ _
      _ = abs (|u0 x| - |u0 y|) := by ring_nf
      _ ≤ |u0 x - u0 y| := abs_abs_sub_abs_le_abs_sub (u0 x) (u0 y)
  have hv_en_le : ∀ n, gagliardoEnergy N s p Set.univ (v n) ≤ gagliardoEnergy N s p Set.univ u := by
    intro n
    rw [← hu0_en_eq, gagliardoEnergy_def, gagliardoEnergy_def]
    refine lintegral_mono fun x ↦ lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (hv_lip n x y) hp.le) (Real.rpow_nonneg (hN.nonneg _) _)
  have hv_supp : ∀ n, μG G {x : G | 0 < v n x} ≠ ⊤ := fun n ↦ by
    have hsub : {x : G | 0 < v n x} ⊆ {x : G | ENNReal.ofReal (((n + 1 : ℝ))⁻¹) ≤ ‖u0 x‖ₑ} := by
      intro x hx
      have h1 : 0 < max (|u0 x| - ((n + 1 : ℝ))⁻¹) 0 := lt_of_lt_of_le hx (min_le_left _ _)
      have h2 : ((n + 1 : ℝ))⁻¹ ≤ |u0 x| := by
        by_contra hlt; push Not at hlt
        have : max (|u0 x| - ((n + 1 : ℝ))⁻¹) 0 = 0 := max_eq_right (by linarith)
        linarith
      rw [mem_ofPred_eq, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal h2
    have hmarkov := mul_meas_ge_le_pow_eLpNorm' (μ := μG G) (p := ENNReal.ofReal p)
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top (f := u0)
      (ENNReal.ofReal (((n + 1 : ℝ))⁻¹))
    rw [ENNReal.toReal_ofReal hp.le] at hmarkov
    have hε_pos : (ENNReal.ofReal (((n + 1 : ℝ))⁻¹)) ^ p ≠ 0 := by
      have : 0 < ENNReal.ofReal (((n + 1 : ℝ))⁻¹) := ENNReal.ofReal_pos.mpr (by positivity)
      exact (ENNReal.rpow_pos_of_nonneg this hp.le).ne'
    have hfin : μG G {x : G | ENNReal.ofReal (((n + 1 : ℝ))⁻¹) ≤ ‖u0 x‖ₑ} < ⊤ := by
      have hlt : eLpNorm u0 (ENNReal.ofReal p) (μG G) ^ p < ⊤ :=
        ENNReal.rpow_lt_top_of_nonneg hp.le hu0_lp.eLpNorm_lt_top.ne
      by_contra htop; push Not at htop
      rw [top_le_iff.mp htop, ENNReal.mul_top hε_pos] at hmarkov
      exact hlt.not_ge hmarkov
    exact ne_top_of_le_ne_top hfin.ne (measure_mono hsub)
  have hv_mono : Monotone v := fun m n hmn x ↦ by
    have hinv : ((n + 1 : ℝ))⁻¹ ≤ ((m + 1 : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    have hle : (m + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact min_le_min (max_le_max_right 0 (sub_le_sub_left hinv _)) hle
  have hv_iSup :
      ∀ x, (⨆ n : ℕ, ENNReal.ofReal (v n x ^ pStar)) = ENNReal.ofReal (|u0 x| ^ pStar) := by
    intro x
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (hv_nn n x) ?_ hpStar_pos.le)) ?_
    · exact (min_le_left _ _).trans
        (max_le (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)]) (abs_nonneg _))
    · have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (v n x ^ pStar)) atTop
          (𝓝 (ENNReal.ofReal (|u0 x| ^ pStar))) := by
        have hvn : Tendsto (fun n : ℕ ↦ v n x) atTop (𝓝 |u0 x|) := by
          obtain ⟨N0, hN0⟩ := exists_nat_gt |u0 x|
          have hev : (fun n : ℕ ↦ v n x) =ᶠ[atTop]
              fun n : ℕ ↦ max (|u0 x| - ((n + 1 : ℝ))⁻¹) 0 := by
            filter_upwards [eventually_ge_atTop N0] with n hn
            refine min_eq_left (max_le ?_ (by positivity))
            have hle : (N0 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (hn.trans (Nat.le_succ n))
            linarith [inv_pos.mpr (by positivity : (0 : ℝ) < n + 1)]
          refine (Filter.tendsto_congr' hev).mpr ?_
          have hsub : Tendsto (fun n : ℕ ↦ |u0 x| - ((n + 1 : ℝ))⁻¹) atTop (𝓝 (|u0 x| - 0)) :=
            tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          simpa [max_eq_left (abs_nonneg (u0 x))] using hsub.max (tendsto_const_nhds (x := (0 : ℝ)))
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((Real.continuous_rpow_const hpStar_pos.le).continuousAt.tendsto.comp hvn)
      exact le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
        le_iSup (fun n ↦ ENNReal.ofReal (v n x ^ pStar)) n)
  calc ∫⁻ x : G, ENNReal.ofReal (|u x| ^ pStar) ∂μG G
      = ∫⁻ x : G, ENNReal.ofReal (|u0 x| ^ pStar) ∂μG G :=
        lintegral_congr_ae (hu0_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    _ = ∫⁻ x : G, ⨆ n : ℕ, ENNReal.ofReal (v n x ^ pStar) ∂μG G :=
        lintegral_congr fun x ↦ (hv_iSup x).symm
    _ = ⨆ n : ℕ, ∫⁻ x : G, ENNReal.ofReal (v n x ^ pStar) ∂μG G :=
        lintegral_iSup (fun n ↦ ((hv_meas n).pow_const pStar).ennreal_ofReal)
          (fun m n hmn x ↦ ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (hv_nn m x) (hv_mono hmn x) hpStar_pos.le))
    _ ≤ ENNReal.ofReal (homFracSobolevConst (G := G) N s p *
          (gagliardoSeminorm N s p Set.univ u) ^ pStar) := by
        refine iSup_le fun n ↦ ?_
        have hstep := lintegral_rpow_trunc_le N hs0 hp1 hQ (hv_meas n) (hv_nn n) (hv_bd n)
          (hv_supp n) (ne_top_of_le_ne_top hu_en_lt.ne (hv_en_le n))
        refine hstep.trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_left ?_ (homFracSobolevConst_pos N hp1).le
        have hmono_en : (gagliardoEnergy N s p Set.univ (v n)).toReal ≤
            (gagliardoEnergy N s p Set.univ u).toReal :=
          ENNReal.toReal_mono hu_en_lt.ne (hv_en_le n)
        calc (gagliardoEnergy N s p Set.univ (v n)).toReal ^ (pStar / p)
            ≤ (gagliardoEnergy N s p Set.univ u).toReal ^ (pStar / p) :=
              Real.rpow_le_rpow ENNReal.toReal_nonneg hmono_en (div_nonneg hpStar_pos.le hp.le)
          _ = (gagliardoSeminorm N s p Set.univ u) ^ pStar := by
              rw [gagliardoSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg, inv_mul_eq_div]

/-- **Homogeneous fractional Sobolev inequality (`MemFracSobolev` form)**: for `0 < s`,
`1 ≤ p`, and `p * s < homDim G`, every `u` with `MemFracSobolev N s p Set.univ u` lies in
`L^{p_s^*}(G)` with `∫ |u|^{p_s^*} ≤ C * [u]_{s,p,G}^{p_s^*}`. -/
theorem exists_homFracSobolev_memFracSobolev_le (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N]
    {s p : ℝ} (hs0 : 0 < s) (hp1 : 1 ≤ p)
    (hQ : p * s < HomogeneousGroup.homDim G) :
    let pStar := HomogeneousGroup.homDim G * p / (HomogeneousGroup.homDim G - p * s)
    ∃ C : ℝ, 0 < C ∧ ∀ u : G → ℝ, MemFracSobolev N s p Set.univ u →
      MemLp u (ENNReal.ofReal pStar) (HomogeneousGroup.haarMeasure G) ∧
      ∫ x : G, |u x| ^ pStar ∂HomogeneousGroup.haarMeasure G ≤
        C * (gagliardoSeminorm N s p Set.univ u) ^ pStar := by
  intro pStar
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hQ_pos : 0 < HomogeneousGroup.homDim G := HomogeneousGroup.homDim_pos
  have hQps : 0 < HomogeneousGroup.homDim G - p * s := sub_pos.mpr hQ
  have hpStar_pos : 0 < pStar := div_pos (mul_pos hQ_pos hp) hQps
  refine ⟨homFracSobolevConst (G := G) N s p, homFracSobolevConst_pos N hp1, fun u hu ↦ ?_⟩
  have hlin := lintegral_rpow_abs_le_of_memFracSobolev N hs0 hp1 hQ hu
  have hu_asm : AEStronglyMeasurable u (μG G) := by
    have hu_lp := ((memFracSobolev_iff N s p Set.univ u).mp hu).1
    simpa [μG, Measure.restrict_univ] using hu_lp.aestronglyMeasurable
  have hlint_eq : ∫⁻ x : G, ‖u x‖ₑ ^ pStar ∂μG G = ∫⁻ x : G, ENNReal.ofReal (|u x| ^ pStar) ∂μG G :=
    lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpStar_pos.le]
  have hmem : MemLp u (ENNReal.ofReal pStar) (μG G) := by
    rw [memLp_iff,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpStar_pos).ne'
        ENNReal.ofReal_ne_top hu_asm,
      ENNReal.toReal_ofReal hpStar_pos.le, one_div, hlint_eq]
    exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hpStar_pos.le)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin)
  refine ⟨hmem, ?_⟩
  have hint_eq : ∫ x : G, |u x| ^ pStar ∂μG G =
      (∫⁻ x : G, ENNReal.ofReal (|u x| ^ pStar) ∂μG G).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
      ((Real.continuous_rpow_const hpStar_pos.le).comp_aestronglyMeasurable hu_asm.norm)
  rw [hint_eq]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
  rwa [ENNReal.toReal_ofReal (mul_nonneg (homFracSobolevConst_pos N hp1).le
    (Real.rpow_nonneg (gagliardoSeminorm_nonneg N s p Set.univ u) _))] at hto

/-- **Homogeneous fractional Sobolev inequality on `FracSobolev`**: for `0 < s`, `1 ≤ p`, and
`p * s < homDim G`, there exists `C > 0` such that every `u : FracSobolev G N Set.univ (ofReal p) s`
belongs to `L^{p_s^*}(G)` with `∫ |u|^{p_s^*} ≤ C * [u]_{s,p,G}^{p_s^*}`. -/
theorem exists_homFracSobolev_le (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N]
    {s p : ℝ} (hs0 : 0 < s) (hp1 : 1 ≤ p)
    (hQ : p * s < HomogeneousGroup.homDim G) [Fact (1 ≤ ENNReal.ofReal p)] :
    let pStar := HomogeneousGroup.homDim G * p / (HomogeneousGroup.homDim G - p * s)
    ∃ C : ℝ, 0 < C ∧ ∀ u : FracSobolev G N Set.univ (ENNReal.ofReal p) s,
      MemLp (u.toLp : G → ℝ) (ENNReal.ofReal pStar) (HomogeneousGroup.haarMeasure G) ∧
      ∫ x : G, |u.toLp x| ^ pStar ∂HomogeneousGroup.haarMeasure G ≤
        C * (gagliardoSeminorm N s p Set.univ u.toLp) ^ pStar := by
  intro pStar
  have hp : 0 < p := zero_lt_one.trans_le hp1
  obtain ⟨C, hC_pos, hC⟩ := exists_homFracSobolev_memFracSobolev_le (G := G) N hs0 hp1 hQ
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  have hu : MemFracSobolev N s p Set.univ (u.toLp : G → ℝ) := by
    have := FracSobolev.memFracSobolev_toLp (N := N) (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top u
    rwa [ENNReal.toReal_ofReal hp.le] at this
  exact hC u.toLp hu

/-- **`eLpNorm` form of the homogeneous fractional Sobolev inequality**: for `0 < s`, `1 ≤ p`,
and `p * s < homDim G`, there exists `C > 0` such that
`(eLpNorm u.toLp (ofReal p_s^*) μ).toReal ≤ C * gagliardoSeminorm N s p Set.univ u.toLp`. -/
theorem exists_homFracSobolev_eLpNorm_le (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N]
    {s p : ℝ} (hs0 : 0 < s) (hp1 : 1 ≤ p)
    (hQ : p * s < HomogeneousGroup.homDim G) [Fact (1 ≤ ENNReal.ofReal p)] :
    let pStar := HomogeneousGroup.homDim G * p / (HomogeneousGroup.homDim G - p * s)
    ∃ C : ℝ, 0 < C ∧ ∀ u : FracSobolev G N Set.univ (ENNReal.ofReal p) s,
      MemLp (u.toLp : G → ℝ) (ENNReal.ofReal pStar) (HomogeneousGroup.haarMeasure G) ∧
      (eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal pStar)
          (HomogeneousGroup.haarMeasure G)).toReal ≤
        C * gagliardoSeminorm N s p Set.univ u.toLp := by
  intro pStar
  have hp : 0 < p := zero_lt_one.trans_le hp1
  have hQ_pos : 0 < HomogeneousGroup.homDim G := HomogeneousGroup.homDim_pos
  have hQps : 0 < HomogeneousGroup.homDim G - p * s := sub_pos.mpr hQ
  have hpStar_pos : 0 < pStar := div_pos (mul_pos hQ_pos hp) hQps
  obtain ⟨C, hC_pos, hC⟩ := exists_homFracSobolev_le (G := G) N hs0 hp1 hQ
  refine ⟨C ^ pStar⁻¹, Real.rpow_pos_of_pos hC_pos _, fun u ↦ ?_⟩
  obtain ⟨hmem, hint⟩ := hC u
  refine ⟨hmem, ?_⟩
  have heq : (eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal pStar) (μG G)).toReal =
      (∫ x : G, |u.toLp x| ^ pStar ∂μG G) ^ pStar⁻¹ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpStar_pos).ne'
        ENNReal.ofReal_ne_top hmem.aestronglyMeasurable,
      ENNReal.toReal_ofReal hpStar_pos.le, one_div, ← ENNReal.toReal_rpow,
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
        ((Real.continuous_rpow_const hpStar_pos.le).comp_aestronglyMeasurable
          hmem.aestronglyMeasurable.norm)]
    congr 2
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hpStar_pos.le]
  rw [heq]
  have hnn : 0 ≤ ∫ x : G, |u.toLp x| ^ pStar ∂μG G :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  calc (∫ x : G, |u.toLp x| ^ pStar ∂μG G) ^ pStar⁻¹
      ≤ (C * (gagliardoSeminorm N s p Set.univ u.toLp) ^ pStar) ^ pStar⁻¹ :=
        Real.rpow_le_rpow hnn hint (inv_nonneg.mpr hpStar_pos.le)
    _ = C ^ pStar⁻¹ * gagliardoSeminorm N s p Set.univ u.toLp := by
        rw [Real.mul_rpow hC_pos.le (Real.rpow_nonneg (gagliardoSeminorm_nonneg _ _ _ _ _) _),
          ← Real.rpow_mul (gagliardoSeminorm_nonneg _ _ _ _ _),
          mul_inv_cancel₀ hpStar_pos.ne', Real.rpow_one]

end HomFracSobolev

/-! ### 2. Continuous Global and Dirichlet Fractional Sobolev Embeddings -/

section ContinuousEmbeddings

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- `L^p`-`L^q` Hölder interpolation for `0 < p < r < q` on any measure space. -/
private lemma memLp_and_eLpNorm_interpolation {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {p r q : ℝ} (hp : 0 < p) (hpr : p < r) (hrq : r < q)
    (hfp : MemLp f (ENNReal.ofReal p) μ) (hfq : MemLp f (ENNReal.ofReal q) μ) :
    let θ := p * (q - r) / (r * (q - p))
    MemLp f (ENNReal.ofReal r) μ ∧
      (eLpNorm f (ENNReal.ofReal r) μ).toReal ≤
        (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ θ *
          (eLpNorm f (ENNReal.ofReal q) μ).toReal ^ (1 - θ) := by
  intro θ
  have hr : 0 < r := hp.trans hpr
  have hq : 0 < q := hr.trans hrq
  have hqp : 0 < q - p := sub_pos.mpr (hpr.trans hrq)
  have hqr : 0 < q - r := sub_pos.mpr hrq
  have hrp : 0 < r - p := sub_pos.mpr hpr
  have hθ_pos : 0 < θ := div_pos (mul_pos hp hqr) (mul_pos hr hqp)
  have h1mθ : 1 - θ = q * (r - p) / (r * (q - p)) := by
    dsimp only [θ]; field_simp [hr.ne', hqp.ne']; ring
  have h1mθ_pos : 0 < 1 - θ := by rw [h1mθ]; exact div_pos (mul_pos hq hrp) (mul_pos hr hqp)
  set a : ℝ := p / (θ * r)
  set b : ℝ := q / ((1 - θ) * r)
  have ha_eq : a = (q - p) / (q - r) := by
    dsimp only [a, θ]; field_simp [hp.ne', hr.ne', hqp.ne', hqr.ne']
  have hb_eq : b = (q - p) / (r - p) := by
    dsimp only [b]; rw [h1mθ]; field_simp [hq.ne', hr.ne', hqp.ne', hrp.ne']
  have hconj : Real.HolderConjugate a b := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · rw [ha_eq, one_lt_div hqr]; linarith
    · rw [ha_eq, hb_eq, inv_div, inv_div, ← add_div]; field_simp [hqp.ne']; ring
  have hsplit : ∀ x, ‖f x‖ₑ ^ r = ‖f x‖ₑ ^ (θ * r) * ‖f x‖ₑ ^ ((1 - θ) * r) := fun x ↦ by
    rw [← ENNReal.rpow_add_of_nonneg (θ * r) ((1 - θ) * r)
      (mul_nonneg hθ_pos.le hr.le) (mul_nonneg h1mθ_pos.le hr.le)]
    congr 1; ring
  have hlint_le : ∫⁻ x, ‖f x‖ₑ ^ r ∂μ ≤
      (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / a) * (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ (1 / b) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
      (hfp.aestronglyMeasurable.eNorm.pow_const (θ * r))
      (hfq.aestronglyMeasurable.eNorm.pow_const ((1 - θ) * r))
    have he1 : ∀ x, (‖f x‖ₑ ^ (θ * r)) ^ a = ‖f x‖ₑ ^ p := fun x ↦ by
      rw [← ENNReal.rpow_mul, show θ * r * a = p by
        dsimp only [a]; field_simp [hθ_pos.ne', hr.ne']]
    have he2 : ∀ x, (‖f x‖ₑ ^ ((1 - θ) * r)) ^ b = ‖f x‖ₑ ^ q := fun x ↦ by
      rw [← ENNReal.rpow_mul, show (1 - θ) * r * b = q by
        dsimp only [b]; field_simp [h1mθ_pos.ne', hr.ne']]
    simp_rw [hsplit, he1, he2] at h1 ⊢
    exact h1
  have heLp_le : eLpNorm f (ENNReal.ofReal r) μ ≤
      eLpNorm f (ENNReal.ofReal p) μ ^ θ * eLpNorm f (ENNReal.ofReal q) μ ^ (1 - θ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
        ENNReal.ofReal_ne_top hfp.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
        ENNReal.ofReal_ne_top hfp.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq).ne'
        ENNReal.ofReal_ne_top hfq.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le]
    calc (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) ^ (1 / r)
        ≤ ((∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / a) * (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ (1 / b)) ^ (1 / r) :=
          ENNReal.rpow_le_rpow hlint_le (by positivity)
      _ = ((∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p)) ^ θ *
            ((∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ (1 / q)) ^ (1 - θ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 2
          · dsimp only [a]; field_simp [hp.ne', hr.ne', hθ_pos.ne']
          · dsimp only [b]; field_simp [hq.ne', hr.ne', h1mθ_pos.ne']
  have hmem : MemLp f (ENNReal.ofReal r) μ :=
    memLp_iff.mpr <| lt_of_le_of_lt heLp_le <| ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hθ_pos.le hfp.eLpNorm_lt_top.ne)
      (ENNReal.rpow_lt_top_of_nonneg h1mθ_pos.le hfq.eLpNorm_lt_top.ne)
  refine ⟨hmem, ?_⟩
  have hto := ENNReal.toReal_mono
    (ENNReal.mul_ne_top
      (ENNReal.rpow_lt_top_of_nonneg hθ_pos.le hfp.eLpNorm_lt_top.ne).ne
      (ENNReal.rpow_lt_top_of_nonneg h1mθ_pos.le hfq.eLpNorm_lt_top.ne).ne)
    heLp_le
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hto

/-- **Continuous global fractional Sobolev embedding**: for `0 < s`, `1 ≤ p`,
`p * s < homDim G`, and `p ≤ r ≤ p_s^*`, `FracSobolev G N Set.univ (ofReal p) s` embeds
continuously into `L^r(G)`. -/
theorem exists_fracSobolev_embedding_le (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N]
    {s p r : ℝ} (hs0 : 0 < s) (hp1 : 1 ≤ p)
    (hQ : p * s < HomogeneousGroup.homDim G) (hpr : p ≤ r)
    (hrpStar : r ≤ HomogeneousGroup.homDim G * p / (HomogeneousGroup.homDim G - p * s))
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ C : ℝ, 0 < C ∧ ∀ u : FracSobolev G N Set.univ (ENNReal.ofReal p) s,
      MemLp (u.toLp : G → ℝ) (ENNReal.ofReal r) (HomogeneousGroup.haarMeasure G) ∧
      (eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal r)
          (HomogeneousGroup.haarMeasure G)).toReal ≤ C * ‖u‖ := by
  set pStar := HomogeneousGroup.homDim G * p / (HomogeneousGroup.homDim G - p * s)
  have hp : 0 < p := zero_lt_one.trans_le hp1
  obtain ⟨C1, hC1_pos, hC1⟩ := exists_homFracSobolev_eLpNorm_le (G := G) N hs0 hp1 hQ
  have hnorm_p : ∀ u : FracSobolev G N Set.univ (ENNReal.ofReal p) s,
      MemLp (u.toLp : G → ℝ) (ENNReal.ofReal p) (μG G) ∧
      (eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal p) (μG G)).toReal ≤ ‖u‖ := fun u ↦ by
    have hmem : MemLp (u.toLp : G → ℝ) (ENNReal.ofReal p) (μG G) := by
      simpa [μG, Measure.restrict_univ] using Lp.memLp u.toLp
    refine ⟨hmem, ?_⟩
    have heq : (eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal p) (μG G)).toReal = ‖u.toLp‖ := by
      rw [Lp.norm_def]; simp [μG, Measure.restrict_univ]
    rw [heq]; exact FracSobolev.norm_toLp_le u
  have hnorm_pStar : ∀ u : FracSobolev G N Set.univ (ENNReal.ofReal p) s,
      MemLp (u.toLp : G → ℝ) (ENNReal.ofReal pStar) (μG G) ∧
      (eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal pStar) (μG G)).toReal ≤ C1 * ‖u‖ := fun u ↦ by
    obtain ⟨hmem, hle⟩ := hC1 u
    refine ⟨hmem, hle.trans (mul_le_mul_of_nonneg_left ?_ hC1_pos.le)⟩
    have hgd := FracSobolev.norm_diffQuot_eq_gagliardoSeminorm (N := N) ENNReal.ofReal_ne_top u
    rw [ENNReal.toReal_ofReal hp.le] at hgd
    rw [← hgd]; exact FracSobolev.norm_diffQuot_le u
  rcases eq_or_lt_of_le hpr with rfl | hpr_lt
  · exact ⟨1, zero_lt_one, fun u ↦ by simpa using hnorm_p u⟩
  · rcases eq_or_lt_of_le hrpStar with rfl | hrpStar_lt
    · exact ⟨C1, hC1_pos, hnorm_pStar⟩
    · set θ := p * (pStar - r) / (r * (pStar - p))
      have hθ_pos : 0 < θ :=
        div_pos (mul_pos hp (sub_pos.mpr hrpStar_lt))
          (mul_pos (hp.trans hpr_lt) (sub_pos.mpr (hpr_lt.trans hrpStar_lt)))
      have h1mθ_pos : 0 < 1 - θ := by
        have : 1 - θ = pStar * (r - p) / (r * (pStar - p)) := by
          dsimp only [θ]
          field_simp [(hp.trans hpr_lt).ne', (sub_pos.mpr (hpr_lt.trans hrpStar_lt)).ne']; ring
        rw [this]
        exact div_pos (mul_pos (hp.trans (hpr_lt.trans hrpStar_lt)) (sub_pos.mpr hpr_lt))
          (mul_pos (hp.trans hpr_lt) (sub_pos.mpr (hpr_lt.trans hrpStar_lt)))
      refine ⟨C1 ^ (1 - θ), Real.rpow_pos_of_pos hC1_pos _, fun u ↦ ?_⟩
      obtain ⟨hp_mem, hp_le⟩ := hnorm_p u
      obtain ⟨hq_mem, hq_le⟩ := hnorm_pStar u
      obtain ⟨hr_mem, hr_le⟩ := memLp_and_eLpNorm_interpolation hp hpr_lt hrpStar_lt hp_mem hq_mem
      refine ⟨hr_mem, hr_le.trans ?_⟩
      calc (eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal p) (μG G)).toReal ^ θ *
            (eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal pStar) (μG G)).toReal ^ (1 - θ)
          ≤ ‖u‖ ^ θ * (C1 * ‖u‖) ^ (1 - θ) :=
            mul_le_mul (Real.rpow_le_rpow ENNReal.toReal_nonneg hp_le hθ_pos.le)
              (Real.rpow_le_rpow ENNReal.toReal_nonneg hq_le h1mθ_pos.le)
              (Real.rpow_nonneg ENNReal.toReal_nonneg _)
              (Real.rpow_nonneg (norm_nonneg u) _)
        _ = C1 ^ (1 - θ) * ‖u‖ := by
            rw [Real.mul_rpow hC1_pos.le (norm_nonneg u),
              show ‖u‖ ^ θ * (C1 ^ (1 - θ) * ‖u‖ ^ (1 - θ)) =
                C1 ^ (1 - θ) * (‖u‖ ^ θ * ‖u‖ ^ (1 - θ)) by ring]
            by_cases hu0 : ‖u‖ = 0
            · rw [hu0, Real.zero_rpow hθ_pos.ne', zero_mul, mul_zero]
            · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)),
                add_sub_cancel, Real.rpow_one]

/-- Every element of `FracSobolevExtZero G N Ω p s` vanishes a.e. on `Ωᶜ`. -/
theorem ae_eq_zero_of_mem_fracSobolevExtZero (N : G → ℝ) {Ω : Set G} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {s : ℝ} {u : FracSobolev G N Set.univ p s} (hu : u ∈ FracSobolevExtZero G N Ω p s) :
    (u.toLp : G → ℝ) =ᵐ[(HomogeneousGroup.haarMeasure G).restrict Ωᶜ] (0 : G → ℝ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hle_meas : μR Ωᶜ ≤ μR Set.univ := by
    dsimp only [μR]; rw [Measure.restrict_univ]; exact Measure.restrict_le_self
  let Z : Submodule ℝ (FracSobolev G N Set.univ p s) :=
    { carrier := {v | (v.toLp : G → ℝ) =ᵐ[μR Ωᶜ] (0 : G → ℝ)}
      zero_mem' := by
        change ((0 : FracSobolev G N Set.univ p s).toLp : G → ℝ) =ᵐ[μR Ωᶜ] (0 : G → ℝ)
        rw [FracSobolev.toLp_zero]
        exact (Lp.coeFn_zero ℝ p (μR Set.univ)).filter_mono (ae_mono hle_meas)
      add_mem' := fun {v w} hv hw ↦ by
        have hv' : (v.toLp : G → ℝ) =ᵐ[μR Ωᶜ] (0 : G → ℝ) := hv
        have hw' : (w.toLp : G → ℝ) =ᵐ[μR Ωᶜ] (0 : G → ℝ) := hw
        change ((v + w).toLp : G → ℝ) =ᵐ[μR Ωᶜ] (0 : G → ℝ)
        rw [FracSobolev.toLp_add]
        have hadd := (Lp.coeFn_add v.toLp w.toLp).filter_mono (ae_mono hle_meas)
        filter_upwards [hadd, hv', hw'] with x h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3, Pi.zero_apply, add_zero]
      smul_mem' := fun c {v} hv ↦ by
        have hv' : (v.toLp : G → ℝ) =ᵐ[μR Ωᶜ] (0 : G → ℝ) := hv
        change ((c • v).toLp : G → ℝ) =ᵐ[μR Ωᶜ] (0 : G → ℝ)
        rw [FracSobolev.toLp_smul]
        have hsmul := (Lp.coeFn_smul c v.toLp).filter_mono (ae_mono hle_meas)
        filter_upwards [hsmul, hv'] with x h1 h2
        rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero] }
  have hZ_closed : IsClosed (Z : Set (FracSobolev G N Set.univ p s)) := by
    rw [← isSeqClosed_iff_isClosed]
    intro v w hv htend
    have htoLp : Tendsto (fun n ↦ (v n).toLp) atTop (𝓝 w.toLp) := by
      simp_rw [← FracSobolev.toLpL_apply (N := N) (Ω := Set.univ) (p := p) (s := s)]
      have hcont := (FracSobolev.toLpL (G := G) (N := N) (Ω := Set.univ) (p := p)
        (s := s)).continuous
      exact (hcont.tendsto w).comp htend
    have heLp_tend : Tendsto (fun n ↦ eLpNorm ((w.toLp : G → ℝ) - ((v n).toLp : G → ℝ)) p (μR Ωᶜ))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun n ↦ eLpNorm ((w.toLp : G → ℝ) - ((v n).toLp : G → ℝ)) p (μR Set.univ)) ?_
        (fun _ ↦ zero_le) (fun n ↦ eLpNorm_mono_measure _ hle_meas)
      have hsub : Tendsto (fun n ↦ ‖w.toLp - (v n).toLp‖) atTop (𝓝 0) := by
        simpa [dist_eq_norm] using (tendsto_const_nhds (x := w.toLp)).dist htoLp
      have hconv : Tendsto (fun n ↦ ENNReal.ofReal ‖w.toLp - (v n).toLp‖) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
      refine hconv.congr fun n ↦ ?_
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact eLpNorm_congr_ae (Lp.coeFn_sub w.toLp (v n).toLp)
    have hconst : ∀ n, eLpNorm ((w.toLp : G → ℝ) - ((v n).toLp : G → ℝ)) p (μR Ωᶜ) =
        eLpNorm (w.toLp : G → ℝ) p (μR Ωᶜ) := fun n ↦ by
      refine eLpNorm_congr_ae ?_
      filter_upwards [hv n] with x hx
      simp [hx]
    simp_rw [hconst] at heLp_tend
    have hzero : eLpNorm (w.toLp : G → ℝ) p (μR Ωᶜ) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds heLp_tend
    exact (eLpNorm_eq_zero_iff hp0).mp hzero
  have hle : FracSobolevExtZero G N Ω p s ≤ Z := by
    rw [fracSobolevExtZero_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hZ_closed
    rintro v ⟨φ, hφ, hφ_ae⟩
    change (v.toLp : G → ℝ) =ᵐ[μR Ωᶜ] (0 : G → ℝ)
    have h1 : (v.toLp : G → ℝ) =ᵐ[μR Ωᶜ] φ := ae_restrict_of_ae hφ_ae
    have h2 : φ =ᵐ[μR (tsupport φ)ᶜ] (0 : G → ℝ) :=
      ae_restrict_of_forall_mem (isClosed_tsupport φ).measurableSet.compl fun x hx ↦
        image_eq_zero_of_notMem_tsupport hx
    have h2' : φ =ᵐ[μR Ωᶜ] (0 : G → ℝ) :=
      h2.filter_mono (ae_mono (Measure.restrict_mono
        (compl_subset_compl.mpr (isSmoothCompactSupport_iff.mp hφ).2.2) le_rfl))
    exact h1.trans h2'
  exact hle hu

/-- **Continuous Dirichlet fractional Sobolev embedding**: for `0 < s`, `1 ≤ p`,
`p * s < homDim G`, `p ≤ r ≤ p_s^*`, and any `Ω : Set G`, `FracSobolevExtZero G N Ω (ofReal p) s`
embeds continuously into `L^r(Ω)`. -/
theorem exists_fracSobolevExtZero_embedding_le (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N]
    {s p r : ℝ} (hs0 : 0 < s) (hp1 : 1 ≤ p)
    (hQ : p * s < HomogeneousGroup.homDim G) (hpr : p ≤ r)
    (hrpStar : r ≤ HomogeneousGroup.homDim G * p / (HomogeneousGroup.homDim G - p * s))
    [Fact (1 ≤ ENNReal.ofReal p)] (Ω : Set G) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ FracSobolevExtZero G N Ω (ENNReal.ofReal p) s,
      MemLp (u.toLp : G → ℝ) (ENNReal.ofReal r) ((HomogeneousGroup.haarMeasure G).restrict Ω) ∧
      (eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal r)
          ((HomogeneousGroup.haarMeasure G).restrict Ω)).toReal ≤ C * ‖u‖ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_fracSobolev_embedding_le (G := G) N hs0 hp1 hQ hpr hrpStar
  refine ⟨C, hC_pos, fun u _ ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hC u
  refine ⟨hmem.mono_measure Measure.restrict_le_self, ?_⟩
  exact (ENNReal.toReal_mono hmem.eLpNorm_lt_top.ne
    (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans hle

/-- **Continuous bounded-domain Dirichlet fractional Sobolev embedding**: for `0 < s`, `1 ≤ p`,
`p * s < homDim G`, `1 ≤ r ≤ p_s^*`, and any bounded `Ω : Set G`,
`FracSobolevExtZero G N Ω (ofReal p) s` embeds continuously into `L^r(Ω)`. -/
theorem exists_fracSobolevExtZero_embedding_bounded_le (N : G → ℝ) [HomogeneousGroup.IsQuasiNorm N]
    {s p r : ℝ} (hs0 : 0 < s) (hp1 : 1 ≤ p)
    (hQ : p * s < HomogeneousGroup.homDim G) (hr1 : 1 ≤ r)
    (hrpStar : r ≤ HomogeneousGroup.homDim G * p / (HomogeneousGroup.homDim G - p * s))
    [Fact (1 ≤ ENNReal.ofReal p)] {Ω : Set G} (hΩ : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ FracSobolevExtZero G N Ω (ENNReal.ofReal p) s,
      MemLp (u.toLp : G → ℝ) (ENNReal.ofReal r) ((HomogeneousGroup.haarMeasure G).restrict Ω) ∧
      (eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal r)
          ((HomogeneousGroup.haarMeasure G).restrict Ω)).toReal ≤ C * ‖u‖ := by
  rcases le_or_gt p r with hpr | hrp
  · exact exists_fracSobolevExtZero_embedding_le (G := G) N hs0 hp1 hQ hpr hrpStar Ω
  · have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hp_pos : 0 < p := hr_pos.trans hrp
    have hexp_nn : 0 ≤ 1 / r - 1 / p :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hr_pos hrp.le)
    obtain ⟨R, hR⟩ := hΩ.subset_closedBall (1 : G)
    set R' : ℝ := max R 0 + 1
    have hR'_pos : 0 < R' := by positivity
    have hsub : Ω ⊆ HomogeneousGroup.quasiBall (homNorm : G → ℝ) 1 R' := fun x hx ↦ by
      rw [HomogeneousGroup.mem_quasiBall_iff, inv_one, one_mul, homNorm_def, dist_comm]
      exact (mem_closedBall.mp (hR hx)).trans_lt (by linarith [le_max_left R 0])
    have hball_ne_top : μG G (HomogeneousGroup.quasiBall (homNorm : G → ℝ) 1 R') ≠ ⊤ := by
      rw [haarMeasure_quasiBall_eq_ofReal (N := homNorm) 1 hR'_pos]
      exact ENNReal.ofReal_ne_top
    have hΩ_ne_top : μG G Ω ≠ ⊤ := ne_top_of_le_ne_top hball_ne_top (measure_mono hsub)
    set C : ℝ := max 1 ((μG G Ω).toReal ^ (1 / r - 1 / p))
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C, hC_pos, fun u _ ↦ ?_⟩
    have hp_mem : MemLp (u.toLp : G → ℝ) (ENNReal.ofReal p) (μR Ω) := by
      have hmemG : MemLp (u.toLp : G → ℝ) (ENNReal.ofReal p) (μG G) := by
        simpa [μG, Measure.restrict_univ] using Lp.memLp u.toLp
      exact hmemG.mono_measure Measure.restrict_le_self
    have hle_enn : eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal r) (μR Ω) ≤
        eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal p) (μR Ω) *
          (μR Ω Set.univ) ^ (1 / r - 1 / p) := by
      have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μR Ω)
        (ENNReal.ofReal_le_ofReal hrp.le) hp_mem.aestronglyMeasurable
      rwa [ENNReal.toReal_ofReal hr_pos.le, ENNReal.toReal_ofReal hp_pos.le] at h
    have hmeas_eq : μR Ω Set.univ = μG G Ω := by
      simp [μR]
    rw [hmeas_eq] at hle_enn
    have hpow_ne_top : (μG G Ω) ^ (1 / r - 1 / p) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg hexp_nn hΩ_ne_top).ne
    have hr_mem : MemLp (u.toLp : G → ℝ) (ENNReal.ofReal r) (μR Ω) :=
      memLp_iff.mpr <| lt_of_le_of_lt hle_enn <|
        ENNReal.mul_lt_top hp_mem.eLpNorm_lt_top (lt_top_iff_ne_top.mpr hpow_ne_top)
    refine ⟨hr_mem, ?_⟩
    have hto :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top hp_mem.eLpNorm_lt_top.ne hpow_ne_top) hle_enn
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hto
    have hp_le : (eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal p) (μR Ω)).toReal ≤ ‖u‖ := by
      have hmemG : MemLp (u.toLp : G → ℝ) (ENNReal.ofReal p) (μG G) := by
        simpa [μG, Measure.restrict_univ] using Lp.memLp u.toLp
      have heq : (eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal p) (μG G)).toReal = ‖u.toLp‖ := by
        rw [Lp.norm_def]; simp [μG, Measure.restrict_univ]
      calc (eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal p) (μR Ω)).toReal
          ≤ (eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal p) (μG G)).toReal :=
            ENNReal.toReal_mono hmemG.eLpNorm_lt_top.ne
              (eLpNorm_mono_measure _ Measure.restrict_le_self)
        _ = ‖u.toLp‖ := heq
        _ ≤ ‖u‖ := FracSobolev.norm_toLp_le u
    calc (eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal r) (μR Ω)).toReal
        ≤ (eLpNorm (u.toLp : G → ℝ) (ENNReal.ofReal p) (μR Ω)).toReal *
            (μG G Ω).toReal ^ (1 / r - 1 / p) := hto
      _ ≤ ‖u‖ * C :=
          mul_le_mul hp_le (le_max_right _ _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
            (norm_nonneg u)
      _ = C * ‖u‖ := mul_comm _ _

end ContinuousEmbeddings

end PaperLib.CarnotGroup
