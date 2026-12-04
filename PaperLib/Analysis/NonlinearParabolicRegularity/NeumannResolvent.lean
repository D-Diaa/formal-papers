module

public import PaperLib.Analysis.NonlinearParabolicRegularity.NeumannParametrix
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exact Shifted Parabolic Neumann Resolvent

Constructs a fine `CollarGridConfig` at any prescribed metric oscillation tolerance `ε > 0`,
inverts `1 + parametrixDefect` via a Neumann series (`Units.oneSub`), and establishes existence
and uniform `L^p` maximal regularity estimates for the exact shifted parabolic homogeneous
Neumann problem `(∂_t + λ₀ - Δ_w) u = f` with zero initial trace on any smooth bounded domain.
-/

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace ContinuousLinearMap
open PaperLib.PDE
open scoped ContDiff ENNReal

namespace TauCeti.PDE

public section

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Existence of a Fine Collar Grid Configuration -/

section CollarGridExistence

private lemma gridWeight_eq_zero_of_neg_zero_nonneg {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ)
    {m : Fin N → ℤ} (hm : m ⟨0, hN⟩ < 0)
    {y : Euc N} (hy : 0 ≤ y ⟨0, hN⟩) :
    gridWeight δ m y = 0 := by
  let e0 : Euc N := e0Vec N hN
  have hcont : Continuous (fun t : ℝ => gridWeight δ m (y + t • e0)) :=
    (contDiff_gridWeight δ m).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have htend : Tendsto (fun n : ℕ => gridWeight δ m (y + (((n : ℝ) + 1)⁻¹) • e0))
      atTop (𝓝 (gridWeight δ m y)) := by
    have h0 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [Function.comp_def, zero_smul, add_zero] using
      (hcont.continuousAt (x := 0)).tendsto.comp h0
  have hzero : (fun n : ℕ => gridWeight δ m (y + (((n : ℝ) + 1)⁻¹) • e0)) = fun _ => 0 := by
    ext n
    refine gridWeight_eq_zero_of_neg_zero hN hδ hm ?_
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.2 (by positivity)
    have hcoord : (y + (((n : ℝ) + 1)⁻¹) • e0) ⟨0, hN⟩ = y ⟨0, hN⟩ + ((n : ℝ) + 1)⁻¹ := by
      simp [e0, e0Vec_apply_zero]
    linarith
  rw [hzero] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private lemma exists_chart_collar_params {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (Euc N)}
    (A : NeumannAtlas hN Ω) {ε : ℝ} (hε : 0 < ε) (j : Fin A.nBdy) :
    ∃ (r ρ R : ℝ), 0 < r ∧ 0 < ρ ∧ 0 < R ∧
      Metric.thickening r ((A.chart j).Ψ '' tsupport (A.χBdy j)) ⊆ (A.chart j).W.1 ∧
      (∀ y ∈ (A.chart j).Ψ '' tsupport (A.χBdy j), ‖y‖ ≤ R) ∧
      ∀ y₁ ∈ Metric.cthickening (r / 2) ((A.chart j).Ψ '' tsupport (A.χBdy j)),
        ∀ y₂ ∈ Metric.cthickening (r / 2) ((A.chart j).Ψ '' tsupport (A.χBdy j)),
          dist y₁ y₂ < ρ → ‖(A.chart j).metricOp y₁ - (A.chart j).metricOp y₂‖ ≤ ε := by
  let C := A.chart j
  let K : Set (Euc N) := C.Ψ '' tsupport (A.χBdy j)
  have hK_cpt : IsCompact K :=
    (A.hχBdy_cpt j).isCompact.image_of_continuousOn
      (C.hΨ_smooth.continuousOn.mono (A.hχBdy_supp j))
  have hK_sub : K ⊆ C.W.1 := by
    rintro y ⟨x, hx, rfl⟩
    exact C.hmaps_Ψ (A.hχBdy_supp j hx)
  obtain ⟨r, hr0, hr_sub⟩ := hK_cpt.exists_thickening_subset_open C.W.isOpen hK_sub
  obtain ⟨R₀, hR₀⟩ := hK_cpt.isBounded.subset_closedBall (0 : Euc N)
  let R : ℝ := max R₀ 1
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_R : ∀ y ∈ K, ‖y‖ ≤ R := fun y hy => by
    have h1 : ‖y‖ ≤ R₀ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR₀ hy
    exact h1.trans (le_max_left _ _)
  let K' : Set (Euc N) := Metric.cthickening (r / 2) K
  have hK'_sub_th : K' ⊆ Metric.thickening r K :=
    Metric.cthickening_subset_thickening' hr0 (by linarith) K
  have hK'_sub_W : K' ⊆ C.W.1 := hK'_sub_th.trans hr_sub
  have hK'_ball : K' ⊆ Metric.closedBall (0 : Euc N) (R + r) := fun y hy => by
    obtain ⟨z, hzK, hdist⟩ := Metric.mem_thickening_iff.1 (hK'_sub_th hy)
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y - z) z
    rw [dist_eq_norm] at hdist
    linarith [hK_R z hzK]
  have hK'_cpt : IsCompact K' :=
    (isCompact_closedBall (0 : Euc N) (R + r)).of_isClosed_subset Metric.isClosed_cthickening
      hK'_ball
  have huc := hK'_cpt.uniformContinuousOn_of_continuous
    (C.contDiffOn_metricOp.continuousOn.mono hK'_sub_W)
  obtain ⟨ρ, hρ0, hρ⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨r, ρ, R, hr0, hρ0, hR0, hr_sub, hK_R, fun y₁ hy₁ y₂ hy₂ hdist => ?_⟩
  have hlt := hρ y₁ hy₁ y₂ hy₂ hdist
  rw [dist_eq_norm] at hlt
  exact hlt.le

/-- Every `NeumannAtlas` admits a finite `CollarGridConfig` at any metric oscillation tolerance
`ε > 0`. -/
theorem exists_collarGridConfig {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (A : NeumannAtlas hN Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, Nonempty (CollarGridConfig A δ ε) := by
  classical
  choose r ρ R hr0 hρ0 hR0 hr_sub hK_R hosc using fun j : Fin A.nBdy =>
    exists_chart_collar_params A hε j
  have hη_pos : ∀ j : Fin A.nBdy, 0 < min (r j / 2) (ρ j) := fun j =>
    lt_min (half_pos (hr0 j)) (hρ0 j)
  have hη_min : ∃ η : ℝ, 0 < η ∧ ∀ j : Fin A.nBdy, η ≤ min (r j / 2) (ρ j) := by
    by_cases hne : (Finset.univ : Finset (Fin A.nBdy)).Nonempty
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ
        (fun j : Fin A.nBdy => min (r j / 2) (ρ j)) hne
      exact ⟨min (r j₀ / 2) (ρ j₀), hη_pos j₀, fun j => hj₀ j (Finset.mem_univ j)⟩
    · refine ⟨1, zero_lt_one, fun j => absurd ⟨j, Finset.mem_univ j⟩ hne⟩
  obtain ⟨η, hη0, hη_le⟩ := hη_min
  let δ : ℝ := η / (2 * (√(N : ℝ) + 1))
  have hδ0 : 0 < δ := by positivity
  have hsqrt_δ_lt : ∀ j : Fin A.nBdy, √(N : ℝ) * δ < min (r j / 2) (ρ j) := fun j => by
    have h1 : √(N : ℝ) * δ < (√(N : ℝ) + 1) * δ :=
      mul_lt_mul_of_pos_right (by linarith) hδ0
    have h2 : (√(N : ℝ) + 1) * δ = η / 2 := by
      dsimp only [δ]
      have hpos : (0 : ℝ) < √(N : ℝ) + 1 := by positivity
      field_simp [hpos.ne']
    linarith [hη_le j]
  let B : Fin A.nBdy → ℕ := fun j => ⌈2 * R j / δ⌉₊ + 2
  let S : Fin A.nBdy → Finset (Fin N → ℤ) := fun j =>
    (gridBox N (B j)).filter fun m =>
      0 ≤ m ⟨0, hN⟩ ∧ ∃ y ∈ (A.chart j).Ψ '' tsupport (A.χBdy j), gridWeight δ m y ≠ 0
  have hmem_K' : ∀ (j : Fin A.nBdy) {y y₀ : Euc N},
      y₀ ∈ (A.chart j).Ψ '' tsupport (A.χBdy j) → dist y y₀ ≤ r j / 2 →
      y ∈ Metric.cthickening (r j / 2) ((A.chart j).Ψ '' tsupport (A.χBdy j)) := by
    intro j y y₀ hy₀ hdist
    rw [Metric.mem_cthickening_iff]
    refine (Metric.infEDist_le_edist_of_mem hy₀).trans ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hdist
  have hK'_sub_W : ∀ j : Fin A.nBdy,
      Metric.cthickening (r j / 2) ((A.chart j).Ψ '' tsupport (A.χBdy j)) ⊆ (A.chart j).W.1 :=
    fun j => (Metric.cthickening_subset_thickening' (hr0 j) (by linarith [hr0 j]) _).trans
      (hr_sub j)
  have hwt_sub_eta : ∀ (m : Fin N → ℤ) {y : Euc N}, gridWeight δ m y ≠ 0 →
      y ∈ tsupport (gridEta δ m) := fun m y hy => by
    have h1 : gridEta δ m y = 1 :=
      interior_subset (tsupport_gridWeight_subset_interior_gridEta δ m (subset_tsupport _ hy))
    exact subset_tsupport _ (Function.mem_support.2 (by rw [h1]; exact one_ne_zero))
  refine ⟨δ, ⟨⟨hδ0, hε, S, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · intro j m hm
    exact (Finset.mem_filter.1 hm).2.1
  · intro j m hm
    obtain ⟨y₀, hy₀, hne⟩ := (Finset.mem_filter.1 hm).2.2
    have hdist : dist (gridCenter δ m) y₀ ≤ r j / 2 := by
      rw [dist_comm, dist_eq_norm]
      have h1 := norm_sub_gridCenter_le_of_mem_tsupport_gridEta hδ0 m (hwt_sub_eta m hne)
      have h2 := (hsqrt_δ_lt j).trans_le (min_le_left _ _)
      have h3 : √(N : ℝ) * (δ / 2) ≤ √(N : ℝ) * δ :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      linarith
    exact hK'_sub_W j (hmem_K' j hy₀ hdist)
  · intro j m hm y hy
    obtain ⟨y₀, hy₀, hne⟩ := (Finset.mem_filter.1 hm).2.2
    have h1 := norm_sub_gridCenter_le_of_mem_tsupport_gridEta hδ0 m hy
    have h2 := norm_sub_gridCenter_le_of_mem_tsupport_gridEta hδ0 m (hwt_sub_eta m hne)
    have hdist : dist y y₀ ≤ r j / 2 := by
      rw [dist_eq_norm]
      have htri : ‖y - y₀‖ ≤ ‖y - gridCenter δ m‖ + ‖y₀ - gridCenter δ m‖ := by
        have heq : y - y₀ = (y - gridCenter δ m) - (y₀ - gridCenter δ m) := by abel
        rw [heq]; exact norm_sub_le _ _
      have hlt := (hsqrt_δ_lt j).trans_le (min_le_left _ _)
      linarith
    exact hK'_sub_W j (hmem_K' j hy₀ hdist)
  · intro j m hm y hy
    obtain ⟨y₀, hy₀, hne⟩ := (Finset.mem_filter.1 hm).2.2
    have h1 := norm_sub_gridCenter_le_of_mem_tsupport_gridEta hδ0 m hy
    have h2 := norm_sub_gridCenter_le_of_mem_tsupport_gridEta hδ0 m (hwt_sub_eta m hne)
    have hlt_r := (hsqrt_δ_lt j).trans_le (min_le_left _ _)
    have hlt_ρ := (hsqrt_δ_lt j).trans_le (min_le_right _ _)
    have hy_K' : y ∈ Metric.cthickening (r j / 2) ((A.chart j).Ψ '' tsupport (A.χBdy j)) := by
      refine hmem_K' j hy₀ ?_
      rw [dist_eq_norm]
      have htri : ‖y - y₀‖ ≤ ‖y - gridCenter δ m‖ + ‖y₀ - gridCenter δ m‖ := by
        have heq : y - y₀ = (y - gridCenter δ m) - (y₀ - gridCenter δ m) := by abel
        rw [heq]; exact norm_sub_le _ _
      linarith
    have hc_K' : gridCenter δ m ∈
        Metric.cthickening (r j / 2) ((A.chart j).Ψ '' tsupport (A.χBdy j)) := by
      refine hmem_K' j hy₀ ?_
      rw [dist_comm, dist_eq_norm]
      have h3 : √(N : ℝ) * (δ / 2) ≤ √(N : ℝ) * δ :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      linarith
    have hdist_ρ : dist y (gridCenter δ m) < ρ j := by
      rw [dist_eq_norm]
      have h3 : √(N : ℝ) * (δ / 2) ≤ √(N : ℝ) * δ :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      linarith
    exact hosc j y hy_K' (gridCenter δ m) hc_K' hdist_ρ
  · intro j y hy hy0
    have hbox : 1 ≤ ∑ m ∈ gridBox N (B j), gridWeight δ m y := by
      refine one_le_sum_gridWeight δ fun i => ?_
      have hcoord : |y i| ≤ ‖y‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      have hR : ‖y‖ ≤ R j := hK_R j y hy
      have h1 : |2 * y i / δ| ≤ 2 * R j / δ := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hδ0]
        exact div_le_div_of_nonneg_right (by linarith) hδ0.le
      have h2 : 2 * R j / δ ≤ (⌈2 * R j / δ⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈2 * R j / δ⌉₊ : ℝ) ≤ (B j : ℝ) := by
        dsimp only [B]; push_cast; linarith
      exact h1.trans (h2.trans h3)
    have hsum_eq : ∑ m ∈ S j, gridWeight δ m y = ∑ m ∈ gridBox N (B j), gridWeight δ m y := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun m hmBox hmNot => ?_
      by_contra hne
      have hm0 : 0 ≤ m ⟨0, hN⟩ := by
        by_contra hlt
        push Not at hlt
        exact hne (gridWeight_eq_zero_of_neg_zero_nonneg hN hδ0 hlt hy0)
      exact hmNot (Finset.mem_filter.2 ⟨hmBox, hm0, y, hy, hne⟩)
    rw [hsum_eq]
    exact hbox

end CollarGridExistence

/-! ### Section 2: Neumann Series Inversion and Exact Shifted Resolvent -/

section ShiftedResolvent

private lemma exists_right_inv_one_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (K : E →L[ℝ] E) (hK : ‖K‖ ≤ 1 / 2) :
    ∃ R : E →L[ℝ] E, (∀ f, R f + K (R f) = f) ∧ (∀ f, ‖R f‖ ≤ 2 * ‖f‖) := by
  have hlt : ‖-K‖ < 1 := by rw [norm_neg]; linarith
  let u := Units.oneSub (-K) hlt
  let R : E →L[ℝ] E := (u⁻¹).1
  have hinv : ∀ f, R f + K (R f) = f := fun f => by
    have hmul : u.1 * R = 1 := u.mul_inv
    have hval : u.1 = 1 + K := by
      change (Units.oneSub (-K) hlt : E →L[ℝ] E) = 1 + K
      rw [Units.val_oneSub, sub_neg_eq_add]
    rw [hval] at hmul
    have happ := congrArg (fun L : E →L[ℝ] E => L f) hmul
    simpa only [mul_apply_eq_comp, add_apply, one_apply_eq_self] using happ
  refine ⟨R, hinv, fun f => ?_⟩
  have heq : R f = f - K (R f) := eq_sub_of_add_eq (hinv f)
  have h1 : ‖R f‖ ≤ ‖f‖ + ‖K (R f)‖ :=
    (congrArg norm heq).le.trans (norm_sub_le f (K (R f)))
  have h2 : ‖K (R f)‖ ≤ (1 / 2 : ℝ) * ‖R f‖ :=
    (K.le_opNorm (R f)).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  linarith

private lemma ae_slice_eq_of_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U V : Lp (Lp ℝ p μ) p ν} (hUV : U = V)
    {F : X × Y → ℝ}
    (hV : ∀ᵐ t ∂ν, ((V : Y → Lp ℝ p μ) t : X → ℝ) =ᵐ[μ] fun x => F (x, t)) :
    ∀ᵐ t ∂ν, ((U : Y → Lp ℝ p μ) t : X → ℝ) =ᵐ[μ] fun x => F (x, t) :=
  hUV.symm ▸ hV

private lemma ae_apply_compLpL_eq {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] E) (U_sp : Lp F p ν) (W : Lp E p ν)
    (heq : L.compLpL p ν U_sp = W) :
    ∀ᵐ t ∂ν, L (U_sp t) = W t := by
  have hcomp : (W : Y → E) =ᵐ[ν] fun t => L (U_sp t) :=
    heq ▸ L.coeFn_compLpL (p := p) (μ := ν) U_sp
  filter_upwards [hcomp] with t ht
  exact ht.symm

private lemma ae_apply_add_smul_sub_compLpL {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (lam : ℝ) (L : F →L[ℝ] E)
    (U_dt U_val W : Lp E p ν) (U_sp : Lp F p ν)
    (hpde : U_dt + lam • U_val - L.compLpL p ν U_sp = W) :
    ∀ᵐ t ∂ν, U_dt t + lam • U_val t - L (U_sp t) = W t := by
  have h1 : (W : Y → E) =ᵐ[ν] fun t => (U_dt + lam • U_val) t - (L.compLpL p ν U_sp) t :=
    hpde ▸ Lp.coeFn_sub (U_dt + lam • U_val) (L.compLpL p ν U_sp)
  have h2 := Lp.coeFn_add U_dt (lam • U_val)
  have h3 := Lp.coeFn_smul lam U_val
  have h4 := L.coeFn_compLpL (p := p) (μ := ν) U_sp
  filter_upwards [h1, h2, h3, h4] with t hs ha hsm hl
  rw [hs, ha, Pi.add_apply, hsm, Pi.smul_apply, hl]

private lemma ae_eq_of_lp_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    {u v : Lp ℝ p μ} (huv : u = v) {g : X → ℝ} (hv : (v : X → ℝ) =ᵐ[μ] g) :
    (u : X → ℝ) =ᵐ[μ] g :=
  huv.symm ▸ hv

/-- Exact strong parabolic homogeneous Neumann resolvent on `(0, T)` for a sufficiently large
spectral shift `λ₀ > 0`: for every `f ∈ L^p(Ω × (0, T))`, there exists `(U_sp, U_tm, u_cyl, v_dt)`
solving `∂_t u + λ₀ u - Δ_w u = f` with zero initial trace, a.e. homogeneous Neumann compatibility,
and uniform maximal `L^p` estimate `‖U_sp‖ + ‖U_tm‖ + ‖v_dt‖ ≤ C * ‖f‖`. -/
theorem exists_shifted_neumann_resolvent {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ lam₀ C : ℝ, 0 < lam₀ ∧ 0 < C ∧
      ∀ f : Lp ℝ p (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T),
        ∃ (U_sp : Lp (TauCeti.Wkp volume Ω p 2) p (volume.restrict (Ioo (0 : ℝ) T)))
          (U_tm : BochnerW1p T p
            (Lp ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))))
          (u_cyl v_dt : Lp ℝ p
            (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) T)),
          (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
            (TauCeti.Wkp.value 2 (U_sp t) : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
              fun x => (u_cyl : _ → ℝ) (x, t)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
            ((bochnerW1pValue U_tm : ℝ → Lp ℝ p (volume.restrict ↑Ω)) t : _ → ℝ)
              =ᵐ[volume.restrict ↑Ω] fun x => (u_cyl : _ → ℝ) (x, t)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
            ((bochnerW1pDeriv U_tm : ℝ → Lp ℝ p (volume.restrict ↑Ω)) t : _ → ℝ)
              =ᵐ[volume.restrict ↑Ω] fun x => (v_dt : _ → ℝ) (x, t)) ∧
          bochnerW1pHasTraceZero U_tm 0 ∧
          (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), IsNeumannCompatibleW2p Ω p (U_sp t)) ∧
          (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
            (((bochnerW1pDeriv U_tm t + lam₀ • bochnerW1pValue U_tm t -
                wkpWeakLaplacian (U_sp t)) : Lp ℝ p (volume.restrict ↑Ω)) : _ → ℝ)
              =ᵐ[volume.restrict ↑Ω] fun x => (f : _ → ℝ) (x, t)) ∧
          ‖U_sp‖ + ‖U_tm‖ + ‖v_dt‖ ≤ C * ‖f‖ := by
  let A := Classical.choice (exists_neumannAtlas hN hΩ)
  refine (exists_opNorm_parametrixDefect_le A hp1 hpt).elim fun ε₀ hε₀_all => ?_
  refine (exists_collarGridConfig A hε₀_all.1).elim fun δ hcfg_ne => ?_
  let cfg := Classical.choice hcfg_ne
  refine (hε₀_all.2 cfg le_rfl).elim fun lam₀ hlam₀_all => ?_
  have hlam₀ : 0 < lam₀ := hlam₀_all.1
  refine (exists_right_inv_one_add
    (parametrixDefect cfg T lam₀ hlam₀ p hpt.ne) (hlam₀_all.2 hlam₀ le_rfl)).elim fun R hR_all => ?_
  have hR_inv := hR_all.1
  have hR_norm := hR_all.2
  let P_sp := parametrixSp cfg T lam₀ hlam₀ p hpt.ne
  let P_tm := parametrixTm cfg T lam₀ hlam₀ p hpt.ne
  let P_dt := parametrixDt cfg T lam₀ hlam₀ p hpt.ne
  let P_cyl := parametrixCyl cfg T lam₀ p hpt.ne
  let C : ℝ := 2 * (‖P_sp‖ + ‖P_tm‖ + ‖P_dt‖) + 1
  have hC0 : 0 < C := by positivity
  refine ⟨lam₀, C, hlam₀, hC0, fun f => ?_⟩
  let g := R f
  refine ⟨P_sp g, P_tm g, P_cyl g, P_dt g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcomp := ae_apply_compLpL_eq (wkp2ValL Ω p) (P_sp g) (curryCylOpenL Ω T p (P_cyl g))
      (valueL_compLpL_parametrixSp cfg hlam₀ hp1 hpt g)
    filter_upwards [hcomp, coeFn_curryCylOpenL hpt.ne (P_cyl g)] with t ht1 ht2
    exact ae_eq_of_lp_eq ((wkp2ValL_apply (P_sp g t)).symm.trans ht1) ht2
  · exact ae_slice_eq_of_eq (bochnerW1pValue_parametrixTm cfg hlam₀ hp1 hpt g)
      (coeFn_curryCylOpenL hpt.ne (P_cyl g))
  · exact ae_slice_eq_of_eq (bochnerW1pDeriv_parametrixTm cfg hlam₀ hp1 hpt g)
      (coeFn_curryCylOpenL hpt.ne (P_dt g))
  · exact bochnerW1pHasTraceZero_parametrixTm cfg hT hlam₀ hp1 hpt g
  · exact isNeumannCompatibleW2p_parametrixSp hΩ.isBounded cfg hlam₀ hp1 hpt g
  · have hpde : bochnerW1pDeriv (P_tm g) + lam₀ • bochnerW1pValue (P_tm g) -
        (wkpWeakLaplacianL Ω p).compLpL p (volume.restrict (Ioo (0 : ℝ) T)) (P_sp g) =
        curryCylOpenL Ω T p f :=
      (parametrix_pde cfg hlam₀ hp1 hpt g).trans (congrArg (curryCylOpenL Ω T p) (hR_inv f))
    have hae := ae_apply_add_smul_sub_compLpL lam₀ (wkpWeakLaplacianL Ω p)
      (bochnerW1pDeriv (P_tm g)) (bochnerW1pValue (P_tm g)) (curryCylOpenL Ω T p f)
      (P_sp g) hpde
    filter_upwards [hae, coeFn_curryCylOpenL hpt.ne f] with t ht hcf
    exact ae_eq_of_lp_eq
      ((congrArg (bochnerW1pDeriv (P_tm g) t + lam₀ • bochnerW1pValue (P_tm g) t - ·)
        (wkpWeakLaplacianL_apply (P_sp g t))).symm.trans ht) hcf
  · have h1 := (P_sp.le_opNorm g).trans (mul_le_mul_of_nonneg_left (hR_norm f) (norm_nonneg _))
    have h2 := (P_tm.le_opNorm g).trans (mul_le_mul_of_nonneg_left (hR_norm f) (norm_nonneg _))
    have h3 := (P_dt.le_opNorm g).trans (mul_le_mul_of_nonneg_left (hR_norm f) (norm_nonneg _))
    have hsum : ‖P_sp g‖ + ‖P_tm g‖ + ‖P_dt g‖ ≤ 2 * (‖P_sp‖ + ‖P_tm‖ + ‖P_dt‖) * ‖f‖ := by
      linarith
    have hle : 2 * (‖P_sp‖ + ‖P_tm‖ + ‖P_dt‖) ≤ C := by dsimp only [C]; linarith
    exact hsum.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg f))

end ShiftedResolvent

end
end TauCeti.PDE
