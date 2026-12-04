module

public import PaperLib.Topology.MetricSpace.IntermediateDimension.Basic
public import PaperLib.Topology.MetricSpace.IntermediateDimension.ProfileClass
public import PaperLib.Topology.MetricSpace.AssouadDimension

/-!
# Banaji--Rutar Dimension Bounds for Intermediate Dimensions

This module establishes the Banaji--Rutar two-scale Möbius lower bounds relating the lower and
upper $\theta$-intermediate dimensions (`Metric.lowerIntermediateDim`,
`Metric.upperIntermediateDim`) to the lower dimension (`Metric.lowerDim`), lower and upper
box-counting dimensions (`Metric.lowerBoxDim`, `Metric.upperBoxDim`), and Assouad dimension
(`Metric.assouadDim`) on arbitrary metric spaces, proved unconditionally under standard Lean
axioms.

## Main declarations

- `Metric.banajiRutarBound_mono_lam`, `Metric.banajiRutarBound_anti_alpha`: monotonicity of
  `Metric.banajiRutarBound` in the lower parameter $\lambda$ and antitonicity in the upper
  parameter $\alpha$ for $0 < \theta \le \varphi$.
- `Metric.lowerDim_le_lowerBoxDim`: the lower dimension of any subset of a pseudometric space is
  at most its lower box-counting dimension.
- `Metric.banajiRutarBound_le_lowerIntermediateDim`,
  `Metric.banajiRutarBound_le_upperIntermediateDim`: general Banaji--Rutar Möbius lower bounds
  $$\mathrm{banajiRutarBound}(\dim_{\mathrm{L}}(E), \dim_{\mathrm{A}}(E), \theta, 1,
      \underline{\dim}_{\mathrm{B}}(E)) \le \underline{\dim}_\theta(E),$$
  $$\mathrm{banajiRutarBound}(\dim_{\mathrm{L}}(E), \dim_{\mathrm{A}}(E), \theta, 1,
      \overline{\dim}_{\mathrm{B}}(E)) \le \overline{\dim}_\theta(E)$$
  for bounded metric subsets $E \subseteq X$ with $\dim_{\mathrm{L}}(E) < \dim_{\mathrm{A}}(E) <
  \infty$ and $\theta \in (0, 1]$.
- `Metric.div_one_sub_le_lowerIntermediateDim_of_assouadDim_le_one`,
  `Metric.div_one_sub_le_upperIntermediateDim_of_assouadDim_le_one`: specialization to nonempty
  bounded sets with $\dim_{\mathrm{A}}(E) \le 1$ across $\theta \in [0, 1]$, giving
  $$\frac{\theta \underline{\dim}_{\mathrm{B}}(E)}{1 - (1 - \theta)\underline{\dim}_{\mathrm{B}}(E)}
    \le \underline{\dim}_\theta(E), \qquad
    \frac{\theta \overline{\dim}_{\mathrm{B}}(E)}{1 - (1 - \theta)\overline{\dim}_{\mathrm{B}}(E)}
    \le \overline{\dim}_\theta(E).$$
-/

public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Metric

/-! ### Endpoint Monotonicity of `banajiRutarBound` -/

section EndpointMonotonicity

/-- Monotonicity of `Metric.banajiRutarBound` in the lower endpoint $\lambda$ whenever
$\lambda_1 \le \lambda_2 < \alpha$, $0 < \theta \le \varphi$, and $y \in [\lambda_2, \alpha]$. -/
theorem banajiRutarBound_mono_lam {lam₁ lam₂ alpha θ φ y : ℝ} (hlam : lam₁ ≤ lam₂)
    (hla : lam₂ < alpha) (hθ : 0 < θ) (hθφ : θ ≤ φ) (hy : y ∈ Icc lam₂ alpha) :
    banajiRutarBound lam₁ alpha θ φ y ≤ banajiRutarBound lam₂ alpha θ φ y := by
  have hφ : 0 < φ := hθ.trans_le hθφ
  have hy₁ : y ∈ Icc lam₁ alpha := ⟨hlam.trans hy.1, hy.2⟩
  rw [banajiRutarBound_def, banajiRutarBound_def,
    div_le_div_iff₀ (banajiRutarBound_den_pos (hlam.trans_lt hla) hθ hφ hy₁)
      (banajiRutarBound_den_pos hla hθ hφ hy)]
  have hnonneg : 0 ≤ φ * (φ - θ) * (alpha - y) ^ 2 * (lam₂ - lam₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg hφ.le (sub_nonneg.mpr hθφ)) (sq_nonneg _))
      (sub_nonneg.mpr hlam)
  linarith [show
    (θ * alpha * (y - lam₂) + φ * lam₂ * (alpha - y)) * (θ * (y - lam₁) + φ * (alpha - y)) -
    (θ * alpha * (y - lam₁) + φ * lam₁ * (alpha - y)) * (θ * (y - lam₂) + φ * (alpha - y)) =
    φ * (φ - θ) * (alpha - y) ^ 2 * (lam₂ - lam₁) by ring]

/-- Antitonicity of `Metric.banajiRutarBound` in the upper endpoint $\alpha$ whenever
$\lambda < \alpha_1 \le \alpha_2$, $0 < \theta \le \varphi$, and $y \in [\lambda, \alpha_1]$. -/
theorem banajiRutarBound_anti_alpha {lam alpha₁ alpha₂ θ φ y : ℝ} (hla : lam < alpha₁)
    (halpha : alpha₁ ≤ alpha₂) (hθ : 0 < θ) (hθφ : θ ≤ φ) (hy : y ∈ Icc lam alpha₁) :
    banajiRutarBound lam alpha₂ θ φ y ≤ banajiRutarBound lam alpha₁ θ φ y := by
  have hφ : 0 < φ := hθ.trans_le hθφ
  have hy₂ : y ∈ Icc lam alpha₂ := ⟨hy.1, hy.2.trans halpha⟩
  rw [banajiRutarBound_def, banajiRutarBound_def,
    div_le_div_iff₀ (banajiRutarBound_den_pos (hla.trans_le halpha) hθ hφ hy₂)
      (banajiRutarBound_den_pos hla hθ hφ hy)]
  have hnonneg : 0 ≤ θ * (φ - θ) * (y - lam) ^ 2 * (alpha₂ - alpha₁) :=
    mul_nonneg (mul_nonneg (mul_nonneg hθ.le (sub_nonneg.mpr hθφ)) (sq_nonneg _))
      (sub_nonneg.mpr halpha)
  linarith [show
    (θ * alpha₁ * (y - lam) + φ * lam * (alpha₁ - y)) * (θ * (y - lam) + φ * (alpha₂ - y)) -
    (θ * alpha₂ * (y - lam) + φ * lam * (alpha₂ - y)) * (θ * (y - lam) + φ * (alpha₁ - y)) =
    θ * (φ - θ) * (y - lam) ^ 2 * (alpha₂ - alpha₁) by ring]

private lemma banajiRutarBound_zero_one_eq (θ y : ℝ) :
    banajiRutarBound 0 1 θ 1 y = θ * y / (1 - (1 - θ) * y) := by
  rw [banajiRutarBound_def]
  congr 1 <;> ring

private lemma div_one_sub_le_self {θ y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hy : y ∈ Icc 0 1) :
    θ * y / (1 - (1 - θ) * y) ≤ y := by
  have hy0 : 0 ≤ y := hy.1
  have hy1 : y ≤ 1 := hy.2
  have hden : 0 < 1 - (1 - θ) * y := by nlinarith
  rw [div_le_iff₀ hden]
  have hnonneg : 0 ≤ y * (1 - θ) * (1 - y) :=
    mul_nonneg (mul_nonneg hy0 (sub_nonneg.mpr hθ1)) (sub_nonneg.mpr hy1)
  linarith [show y * (1 - (1 - θ) * y) - θ * y = y * (1 - θ) * (1 - y) by ring]

end EndpointMonotonicity

/-! ### Dimension Hierarchy and Single-Scale Covering Bound -/

section SingleScaleCoveringBound

/-- The lower dimension of a subset of a pseudometric space is at most its lower box-counting
dimension. -/
theorem lowerDim_le_lowerBoxDim {X : Type*} [PseudoMetricSpace X] (E : Set X) :
    lowerDim E ≤ lowerBoxDim E := by
  rw [lowerDim_def, lowerBoxDim_def]
  refine iSup₂_le fun s ⟨c, ⟨x₀, hx₀⟩, hc, hlow⟩ ↦ le_iInf₂ fun t ⟨C, _, hbox⟩ ↦ ?_
  by_contra! hts
  have hts_r : (t : ℝ) < (s : ℝ) := by exact_mod_cast hts
  have hdiff_pos : 0 < (s : ℝ) - (t : ℝ) := sub_pos.mpr hts_r
  have hc_pos : (0 : ℝ) < c := hc
  have h2s_pos : 0 < (2 : ℝ)⁻¹ ^ (s : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((s : ℝ) - (t : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hdiff_pos).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (htend.eventually_gt_atTop ((C : ℝ) / ((c : ℝ) * (2 : ℝ)⁻¹ ^ (s : ℝ))))
  let N : ℕ := max N₀ 3
  have hN_ge_3 : 3 ≤ N := le_max_right N₀ 3
  have hN_pos : 0 < N := by omega
  let δ₀ : ℝ≥0 := (N : ℝ≥0)⁻¹
  have hδ₀_pos : 0 < δ₀ := inv_pos.mpr (Nat.cast_pos.mpr hN_pos)
  obtain ⟨r, hr0, hr_le, hcov⟩ := hbox hδ₀_pos
  have hr_r : (0 : ℝ) < r := hr0
  have hN_le_rinv : (N : ℝ) ≤ (r : ℝ)⁻¹ := by
    have h1 : (r : ℝ) ≤ (N : ℝ)⁻¹ := by
      simpa [δ₀, NNReal.coe_inv] using NNReal.coe_le_coe.mpr hr_le
    exact (le_inv_comm₀ hr_r (by positivity)).mp h1
  have hr_lt_half : r < 1 / 2 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN_ge_3
    have h1 : (r : ℝ) ≤ (N : ℝ)⁻¹ := by
      simpa [δ₀, NNReal.coe_inv] using NNReal.coe_le_coe.mpr hr_le
    have h2 : (N : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hN3
    linarith
  let ε : ℝ≥0 := 2 * r
  let ρ : ℝ≥0 := 1 / 2
  have hε0 : 0 < ε := mul_pos zero_lt_two hr0
  have hε1 : ε < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one]
    have h1 : (r : ℝ) < 1 / 2 := NNReal.coe_lt_coe.mpr hr_lt_half
    linarith
  have hρ0 : 0 < ρ := by norm_num
  have hρ1 : ρ < 1 := by norm_num
  have hερ : ε * ρ = r := by
    ext; dsimp [ε, ρ]; ring
  have hcomb : (↑(c * ε⁻¹ ^ (s : ℝ)) : ℝ≥0∞) ≤ ↑(C * r⁻¹ ^ (t : ℝ)) := by
    refine (hlow hx₀ hε0 hε1 hρ0 hρ1).trans ?_
    rw [hερ]
    exact (ENat.toENNReal_mono ((externalCoveringNumber_mono_set inter_subset_left).trans
      (externalCoveringNumber_le_coveringNumber r E))).trans hcov
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcomb
  dsimp [ε] at hcomb
  have hε_eq : ((2 * (r : ℝ))⁻¹) ^ (s : ℝ) = (2 : ℝ)⁻¹ ^ (s : ℝ) * (r : ℝ)⁻¹ ^ (s : ℝ) := by
    rw [mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hr_r.le)]
  rw [hε_eq] at hcomb
  have hrinv_pos : 0 < (r : ℝ)⁻¹ := inv_pos.mpr hr_r
  have hpow_ge : (N : ℝ) ^ ((s : ℝ) - (t : ℝ)) * (r : ℝ)⁻¹ ^ (t : ℝ) ≤ (r : ℝ)⁻¹ ^ (s : ℝ) := by
    calc
      (N : ℝ) ^ ((s : ℝ) - (t : ℝ)) * (r : ℝ)⁻¹ ^ (t : ℝ)
        ≤ (r : ℝ)⁻¹ ^ ((s : ℝ) - (t : ℝ)) * (r : ℝ)⁻¹ ^ (t : ℝ) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) hN_le_rinv hdiff_pos.le)
            (Real.rpow_nonneg hrinv_pos.le _)
      _ = (r : ℝ)⁻¹ ^ (s : ℝ) := by
          rw [← Real.rpow_add hrinv_pos, sub_add_cancel]
  have hgt : (C : ℝ) < ((c : ℝ) * (2 : ℝ)⁻¹ ^ (s : ℝ)) * (N : ℝ) ^ ((s : ℝ) - (t : ℝ)) :=
    (div_lt_iff₀' (mul_pos hc_pos h2s_pos)).mp (hN₀ N (le_max_left N₀ 3))
  have hgt_mul := mul_lt_mul_of_pos_right hgt (Real.rpow_pos_of_pos hrinv_pos (t : ℝ))
  have hmul_le : ((c : ℝ) * (2 : ℝ)⁻¹ ^ (s : ℝ)) *
      ((N : ℝ) ^ ((s : ℝ) - (t : ℝ)) * (r : ℝ)⁻¹ ^ (t : ℝ)) ≤
      (c : ℝ) * ((2 : ℝ)⁻¹ ^ (s : ℝ) * (r : ℝ)⁻¹ ^ (s : ℝ)) :=
    (mul_le_mul_of_nonneg_left hpow_ge (mul_pos hc_pos h2s_pos).le).trans_eq (mul_assoc _ _ _)
  linarith

private lemma gamma_bounds {lam' alpha' θ s : ℝ} (hla' : lam' < alpha') (hθ : θ ∈ Ioo 0 1)
    (hs_gt : lam' < s) (hs_lt : s < alpha') :
    let γ : ℝ := (θ * (alpha' - s) + (s - lam')) / (θ * (alpha' - lam'))
    1 < γ ∧ γ < θ⁻¹ ∧
      (alpha' - s) - γ * alpha' = -γ * banajiRutarBound lam' alpha' 1 θ s ∧
      (-((s - lam') / θ)) - γ * lam' = -γ * banajiRutarBound lam' alpha' 1 θ s := by
  intro γ
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : θ < 1 := hθ.2
  have hla0 : 0 < alpha' - lam' := sub_pos.mpr hla'
  have hden_γ : 0 < θ * (alpha' - lam') := mul_pos hθ0 hla0
  have hγ_gt_one : 1 < γ := by
    dsimp [γ]
    rw [one_lt_div hden_γ]
    nlinarith
  have hγ_lt_inv : γ < θ⁻¹ := by
    dsimp [γ]
    rw [div_lt_iff₀ hden_γ]
    have h1 : θ⁻¹ * (θ * (alpha' - lam')) = alpha' - lam' := by field_simp [hθ0.ne']
    rw [h1]
    nlinarith
  have hden_b := banajiRutarBound_den_pos hla' zero_lt_one hθ0 ⟨hs_gt.le, hs_lt.le⟩
  have hnum_γ_pos : 0 < θ * (alpha' - s) + (s - lam') := by
    have : 0 < θ * (alpha' - s) := mul_pos hθ0 (sub_pos.mpr hs_lt)
    linarith
  have hid1 : (alpha' - s) - γ * alpha' = -γ * banajiRutarBound lam' alpha' 1 θ s := by
    dsimp [γ]
    rw [banajiRutarBound_def]
    field_simp [hθ0.ne', hla0.ne', hden_b.ne', hnum_γ_pos.ne']
    ring
  have hid2 : (-((s - lam') / θ)) - γ * lam' = -γ * banajiRutarBound lam' alpha' 1 θ s := by
    dsimp [γ]
    rw [banajiRutarBound_def]
    field_simp [hθ0.ne', hla0.ne', hden_b.ne', hnum_γ_pos.ne']
    ring
  exact ⟨hγ_gt_one, hγ_lt_inv, hid1, hid2⟩

private lemma maximal_separated_finset_of_assouad {X : Type*} [PseudoMetricSpace X]
    {E : Set X} {x₀ : X} {R₀ : ℝ} {C_A s_A : ℝ≥0} (hx₀ : x₀ ∈ E) (hR₀ : 1 ≤ R₀)
    (hE_sub : E ⊆ closedBall x₀ R₀) (hAssouad : IsAssouadHomogeneous C_A s_A E)
    {r_sep : ℝ≥0} (hr0 : 0 < r_sep) (hr1 : (r_sep : ℝ) ≤ 1) :
    ∃ P : Finset X, (P : Set X) ⊆ E ∧ IsSeparated r_sep (P : Set X) ∧
      (coveringNumber r_sep E : ℝ≥0∞) ≤ (P.card : ℝ≥0∞) := by
  let R₀_nn : ℝ≥0 := Real.toNNReal R₀
  have hR₀_coe : (R₀_nn : ℝ) = R₀ := Real.coe_toNNReal R₀ (zero_le_one.trans hR₀)
  let r_half : ℝ≥0 := r_sep / 2
  have hr_half_pos : 0 < r_half := half_pos hr0
  have hr_half_le : r_half ≤ R₀_nn := by
    rw [← NNReal.coe_le_coe, hR₀_coe]
    have : (r_half : ℝ) = (r_sep : ℝ) / 2 := rfl
    linarith
  have hE_eq : E ∩ closedBall x₀ (R₀_nn : ℝ) = E :=
    inter_eq_left.mpr (hR₀_coe ▸ hE_sub)
  have h2half : 2 * r_half = r_sep := by
    ext; dsimp [r_half]; ring
  have hpack_enn : (packingNumber r_sep E : ℝ≥0∞) < ⊤ := by
    calc
      (packingNumber r_sep E : ℝ≥0∞)
        = (packingNumber (2 * r_half) E : ℝ≥0∞) := by rw [h2half]
      _ ≤ (externalCoveringNumber r_half E : ℝ≥0∞) :=
          ENat.toENNReal_mono (packingNumber_two_mul_le_externalCoveringNumber r_half E)
      _ = (externalCoveringNumber r_half (E ∩ closedBall x₀ (R₀_nn : ℝ)) : ℝ≥0∞) := by
          rw [hE_eq]
      _ ≤ ((C_A * (R₀_nn / r_half) ^ (s_A : ℝ) : ℝ≥0) : ℝ≥0∞) :=
          hAssouad hx₀ hr_half_pos hr_half_le
      _ < ⊤ := ENNReal.coe_lt_top
  have hpack_ne : packingNumber r_sep E ≠ ⊤ := by
    intro htop
    rw [htop, ENat.toENNReal_top] at hpack_enn
    exact lt_irrefl ⊤ hpack_enn
  have hP_fin : (maximalSeparatedSet r_sep E).Finite := by
    refine Set.encard_ne_top_iff.mp fun htop ↦ ?_
    rw [encard_maximalSeparatedSet hpack_ne] at htop
    exact hpack_ne htop
  refine ⟨hP_fin.toFinset, ?_, ?_, ?_⟩
  · simpa using maximalSeparatedSet_subset (ε := r_sep) (A := E)
  · simpa using isSeparated_maximalSeparatedSet (ε := r_sep) (A := E)
  · have hcov := (isCover_maximalSeparatedSet hpack_ne).coveringNumber_le_encard
      maximalSeparatedSet_subset
    have henc : (maximalSeparatedSet r_sep E).encard = (hP_fin.toFinset.card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, hP_fin.coe_toFinset]
    rw [henc] at hcov
    exact ENat.toENNReal_mono hcov

private lemma dist_lt_of_isSeparated_nnreal {X : Type*} [PseudoMetricSpace X]
    {r : ℝ≥0} {S : Set X} (hsep : IsSeparated r S) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) : (r : ℝ) < dist x y := by
  have hed : (r : ℝ≥0∞) < edist x y := hsep hx hy hne
  rw [← ENNReal.ofReal_coe_nnreal, edist_dist] at hed
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg).mp hed

private lemma card_fiber_le_of_assouad {X : Type*} [PseudoMetricSpace X]
    {E : Set X} {C_A s_A : ℝ≥0} {alpha' R : ℝ} (hs_A : (s_A : ℝ) ≤ alpha')
    (hAssouad : IsAssouadHomogeneous C_A s_A E) {r_sep : ℝ≥0} (hr_coe : (r_sep : ℝ) = R)
    (hR0 : 0 < R) {P : Finset X} (hP_sub : (P : Set X) ⊆ E) (hP_sep : IsSeparated r_sep (P : Set X))
    {u : Set X} (hu_bdd : Bornology.IsBounded u) (hdiam_lo : R / 4 ≤ diam u)
    {P_u : Finset X} (hPu_sub : P_u ⊆ P)
    (hPu_hit : ∀ x ∈ P_u, (u ∩ (E ∩ ball x (R / 4))).Nonempty) :
    (P_u.card : ℝ) ≤ (C_A : ℝ) * (10 : ℝ) ^ alpha' * diam u ^ alpha' * R ^ (-alpha') := by
  rcases P_u.eq_empty_or_nonempty with rfl | ⟨x₁, hx₁⟩
  · simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
  · have hdiam_pos : 0 < diam u := lt_of_lt_of_le (by positivity) hdiam_lo
    rcases hPu_hit x₁ hx₁ with ⟨z₁, hz₁u, _, hz₁b⟩
    have hz₁_dist : dist z₁ x₁ < R / 4 := mem_ball.mp hz₁b
    have hPu_ball : (P_u : Set X) ⊆ E ∩ closedBall x₁ (5 * diam u) := by
      intro x hx
      have hxPu : x ∈ P_u := Finset.mem_coe.mp hx
      refine ⟨hP_sub (hPu_sub hxPu), ?_⟩
      rcases hPu_hit x hxPu with ⟨zx, hzxu, _, hzxb⟩
      have hzx_dist : dist x zx < R / 4 := dist_comm zx x ▸ mem_ball.mp hzxb
      have hz_diam : dist zx z₁ ≤ diam u := dist_le_diam_of_mem hu_bdd hzxu hz₁u
      rw [mem_closedBall]
      have htri := dist_triangle4 x zx z₁ x₁
      linarith
    let r_half : ℝ≥0 := r_sep / 2
    let R_out : ℝ≥0 := Real.toNNReal (5 * diam u)
    have hr_half_coe : (r_half : ℝ) = R / 2 := by
      dsimp [r_half]; rw [hr_coe]
    have hR_out_coe : (R_out : ℝ) = 5 * diam u := Real.coe_toNNReal _ (by positivity)
    have hr_half_pos : 0 < r_half := NNReal.coe_pos.mp (hr_half_coe ▸ half_pos hR0)
    have hr_half_le : r_half ≤ R_out := by
      rw [← NNReal.coe_le_coe, hr_half_coe, hR_out_coe]; linarith
    have hpack : ((P_u.card : ℕ) : ℝ≥0∞) ≤
        packingNumber r_sep (E ∩ closedBall x₁ (5 * diam u)) := by
      have henc : ((P_u.card : ℕ) : ℕ∞) = (P_u : Set X).encard :=
        (Set.encard_coe_eq_coe_finsetCard P_u).symm
      rw [← ENat.toENNReal_coe, henc]
      exact ENat.toENNReal_mono (le_iSup_of_le (P_u : Set X) <|
        le_iSup_of_le hPu_ball <| le_iSup_of_le (hP_sep.mono (by exact_mod_cast hPu_sub)) le_rfl)
    have h2half : 2 * r_half = r_sep := by ext; dsimp [r_half]; ring
    have hass := hAssouad (hP_sub (hPu_sub hx₁)) hr_half_pos hr_half_le
    rw [hR_out_coe] at hass
    have hcomb : ((P_u.card : ℕ) : ℝ≥0∞) ≤ ↑(C_A * (R_out / r_half) ^ (s_A : ℝ)) := by
      refine hpack.trans ?_
      rw [← h2half]
      exact (ENat.toENNReal_mono
        (packingNumber_two_mul_le_externalCoveringNumber r_half _)).trans hass
    rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hcomb
    push_cast at hcomb
    rw [hr_half_coe, hR_out_coe] at hcomb
    have hratio_eq : 5 * diam u / (R / 2) = 10 * (diam u / R) := by field_simp [hR0.ne']; ring
    rw [hratio_eq] at hcomb
    have hratio_ge_one : 1 ≤ 10 * (diam u / R) := by
      have h1 : (1 : ℝ) / 4 ≤ diam u / R := by
        rw [div_le_div_iff₀ (by norm_num) hR0]; linarith
      linarith
    have hpow_le : (10 * (diam u / R)) ^ (s_A : ℝ) ≤ (10 * (diam u / R)) ^ alpha' :=
      Real.rpow_le_rpow_of_exponent_le hratio_ge_one hs_A
    have hpow_expand : (10 * (diam u / R)) ^ alpha' =
        (10 : ℝ) ^ alpha' * diam u ^ alpha' * R ^ (-alpha') := by
      rw [Real.mul_rpow (by norm_num) (div_nonneg hdiam_pos.le hR0.le),
        Real.div_rpow hdiam_pos.le hR0.le, Real.rpow_neg hR0.le, div_eq_mul_inv, mul_assoc]
    calc
      (P_u.card : ℝ) ≤ (C_A : ℝ) * (10 * (diam u / R)) ^ (s_A : ℝ) := by simpa using hcomb
      _ ≤ (C_A : ℝ) * (10 * (diam u / R)) ^ alpha' :=
          mul_le_mul_of_nonneg_left hpow_le C_A.coe_nonneg
      _ = (C_A : ℝ) * (10 : ℝ) ^ alpha' * diam u ^ alpha' * R ^ (-alpha') := by
          rw [hpow_expand]; ring

private lemma exists_coveringNumber_le_of_intermed_cover {X : Type*} [PseudoMetricSpace X]
    {E : Set X} {x₀ : X} {R₀ lam' alpha' θ c_L δ : ℝ} {C_A s_A s : ℝ≥0}
    {U : Finset (Set X)} (hx₀ : x₀ ∈ E) (hR₀ : 1 ≤ R₀) (hE_sub : E ⊆ closedBall x₀ R₀)
    (hθ : θ ∈ Ioo 0 1) (hlam' : 0 ≤ lam') (hla' : lam' < alpha') (hc_L : 0 < c_L)
    (hFrostman : ∀ x ∈ E, ∀ η : ℝ, 0 < η ∧ η < 1 → ∀ r_min : ℝ, 0 < r_min ∧ r_min ≤ η →
      ∀ V : Finset (Set X), E ∩ ball x η ⊆ ⋃ v ∈ V, v →
        (∀ v ∈ V, ediam v ≤ ENNReal.ofReal η) →
        c_L ≤ ∑ v ∈ V, (max (diam v) r_min / η) ^ lam')
    (hs_A : (s_A : ℝ) ≤ alpha') (hAssouad : IsAssouadHomogeneous C_A s_A E)
    (hs_gt : lam' < (s : ℝ)) (hs_lt : (s : ℝ) < alpha')
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hEU : E ⊆ ⋃ u ∈ U, u) (hediam : ∀ u ∈ U, ediam u ≤ ENNReal.ofReal δ)
    (hsum : ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) ≤ 1) :
    let γ : ℝ := (θ * (alpha' - (s : ℝ)) + ((s : ℝ) - lam')) / (θ * (alpha' - lam'))
    let r_sep : ℝ≥0 := Real.toNNReal (δ ^ γ)
    let C_tot : ℝ := (C_A : ℝ) * (10 : ℝ) ^ alpha' + (4 : ℝ) ^ lam' / c_L
    1 < γ ∧ γ < θ⁻¹ ∧ 0 < r_sep ∧ (r_sep : ℝ) = δ ^ γ ∧
      (coveringNumber r_sep E : ℝ≥0∞) ≤
        ↑(Real.toNNReal C_tot * r_sep⁻¹ ^ (banajiRutarBound lam' alpha' 1 θ (s : ℝ))) := by
  classical
  intro γ r_sep C_tot
  obtain ⟨hγ_gt1, hγ_lt_inv, hid1, hid2⟩ := gamma_bounds hla' hθ hs_gt hs_lt
  have hδ1 : δ < 1 := by linarith
  let R : ℝ := δ ^ γ
  have hR0 : 0 < R := Real.rpow_pos_of_pos hδ0 γ
  have hR_le_δ : R ≤ δ := by
    simpa [R, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le hγ_gt1.le
  have hr_coe : (r_sep : ℝ) = R := Real.coe_toNNReal R hR0.le
  have hr0 : 0 < r_sep := NNReal.coe_pos.mp (hr_coe ▸ hR0)
  have hr1 : (r_sep : ℝ) ≤ 1 := by rw [hr_coe]; linarith
  obtain ⟨P, hP_sub, hP_sep, hcov_P⟩ :=
    maximal_separated_finset_of_assouad hx₀ hR₀ hE_sub hAssouad hr0 hr1
  let Ux : X → Finset (Set X) := fun x ↦ U.filter fun u ↦ (u ∩ (E ∩ ball x (R / 4))).Nonempty
  let P_big : Finset X := P.filter fun x ↦ ∃ u ∈ Ux x, R / 4 ≤ diam u
  let P_small : Finset X := P.filter fun x ↦ ¬ ∃ u ∈ Ux x, R / 4 ≤ diam u
  let t_exp : ℝ := banajiRutarBound lam' alpha' 1 θ (s : ℝ)
  have hR_inv_pow : R ^ (-t_exp) = (r_sep : ℝ)⁻¹ ^ t_exp := by
    rw [← hr_coe, Real.rpow_neg r_sep.coe_nonneg, Real.inv_rpow r_sep.coe_nonneg]
  have hP_big_bound :
      (P_big.card : ℝ) ≤ (C_A : ℝ) * (10 : ℝ) ^ alpha' * (r_sep : ℝ)⁻¹ ^ t_exp := by
    have hex : ∀ x : P_big, ∃ u ∈ Ux x.1, R / 4 ≤ diam u := fun x ↦ (Finset.mem_filter.mp x.2).2
    choose f hf_mem hf_diam using hex
    let U_big : Finset (Set X) := P_big.attach.image f
    have hU_big_sub : U_big ⊆ U := fun u hu ↦ by
      rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
      exact (Finset.mem_filter.mp (hf_mem x)).1
    have hcard_sum : P_big.card =
        ∑ u ∈ U_big, (P_big.attach.filter fun x ↦ f x = u).card := by
      rw [← Finset.card_attach (s := P_big)]
      exact Finset.card_eq_sum_card_fiberwise fun x _ ↦
        Finset.mem_image_of_mem f (Finset.mem_attach _ x)
    have hfiber_le : ∀ u ∈ U_big,
        ((P_big.attach.filter fun x ↦ f x = u).card : ℝ) ≤
          ((C_A : ℝ) * (10 : ℝ) ^ alpha' * (r_sep : ℝ)⁻¹ ^ t_exp) *
            max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := fun u hu ↦ by
      rcases Finset.mem_image.mp hu with ⟨x₀_b, _, rfl⟩
      set u₀ := f x₀_b
      have hu₀U : u₀ ∈ U := (Finset.mem_filter.mp (hf_mem x₀_b)).1
      have hu₀_bdd : Bornology.IsBounded u₀ :=
        isBounded_iff_ediam_ne_top.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hediam u₀ hu₀U))
      have hdiam_le_δ : diam u₀ ≤ δ :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hediam u₀ hu₀U)).trans_eq
          (ENNReal.toReal_ofReal hδ0.le)
      let P_u : Finset X := (P_big.attach.filter fun x ↦ f x = u₀).image Subtype.val
      have hPu_card : P_u.card = (P_big.attach.filter fun x ↦ f x = u₀).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hPu_sub : P_u ⊆ P := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
        exact (Finset.mem_filter.mp y.2).1
      have hPu_hit : ∀ x ∈ P_u, (u₀ ∩ (E ∩ ball x (R / 4))).Nonempty := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        have hfy : f y = u₀ := (Finset.mem_filter.mp hy).2
        simpa [hfy] using (Finset.mem_filter.mp (hf_mem y)).2
      have hcard_a := card_fiber_le_of_assouad hs_A hAssouad hr_coe hR0 hP_sub hP_sep
        hu₀_bdd (hf_diam x₀_b) hPu_sub hPu_hit
      rw [hPu_card] at hcard_a
      have hdiff_a : 0 < alpha' - (s : ℝ) := sub_pos.mpr hs_lt
      have hdiam_pow :
          diam u₀ ^ alpha' ≤ δ ^ (alpha' - (s : ℝ)) * max (diam u₀) (δ ^ θ⁻¹) ^ (s : ℝ) := by
        have hdiam_pos : 0 < diam u₀ := lt_of_lt_of_le (by positivity) (hf_diam x₀_b)
        have hsplit : diam u₀ ^ alpha' = diam u₀ ^ (alpha' - (s : ℝ)) * diam u₀ ^ (s : ℝ) := by
          rw [← Real.rpow_add hdiam_pos, sub_add_cancel]
        rw [hsplit]
        exact mul_le_mul (Real.rpow_le_rpow diam_nonneg hdiam_le_δ hdiff_a.le)
          (Real.rpow_le_rpow diam_nonneg (le_max_left _ _) s.coe_nonneg)
          (Real.rpow_nonneg diam_nonneg _) (Real.rpow_nonneg hδ0.le _)
      have hexp_eq : δ ^ (alpha' - (s : ℝ)) * R ^ (-alpha') = (r_sep : ℝ)⁻¹ ^ t_exp := by
        have hexp_ring : (alpha' - (s : ℝ)) + γ * (-alpha') = γ * (-t_exp) := by linarith [hid1]
        dsimp [R]
        rw [← Real.rpow_mul hδ0.le, ← Real.rpow_add hδ0, hexp_ring, Real.rpow_mul hδ0.le]
        exact hR_inv_pow
      calc
        ((P_big.attach.filter fun x ↦ f x = u₀).card : ℝ)
          ≤ (C_A : ℝ) * (10 : ℝ) ^ alpha' * diam u₀ ^ alpha' * R ^ (-alpha') := hcard_a
        _ ≤ (C_A : ℝ) * (10 : ℝ) ^ alpha' *
              (δ ^ (alpha' - (s : ℝ)) * max (diam u₀) (δ ^ θ⁻¹) ^ (s : ℝ)) * R ^ (-alpha') :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiam_pow (by positivity))
              (Real.rpow_nonneg hR0.le _)
        _ = ((C_A : ℝ) * (10 : ℝ) ^ alpha' * (δ ^ (alpha' - (s : ℝ)) * R ^ (-alpha'))) *
              max (diam u₀) (δ ^ θ⁻¹) ^ (s : ℝ) := by ring
        _ = ((C_A : ℝ) * (10 : ℝ) ^ alpha' * (r_sep : ℝ)⁻¹ ^ t_exp) *
              max (diam u₀) (δ ^ θ⁻¹) ^ (s : ℝ) := by rw [hexp_eq]
    calc
      (P_big.card : ℝ)
        = ∑ u ∈ U_big, ((P_big.attach.filter fun x ↦ f x = u).card : ℝ) := by
          exact_mod_cast hcard_sum
      _ ≤ ∑ u ∈ U_big, ((C_A : ℝ) * (10 : ℝ) ^ alpha' * (r_sep : ℝ)⁻¹ ^ t_exp) *
            max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := Finset.sum_le_sum hfiber_le
      _ = ((C_A : ℝ) * (10 : ℝ) ^ alpha' * (r_sep : ℝ)⁻¹ ^ t_exp) *
            ∑ u ∈ U_big, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((C_A : ℝ) * (10 : ℝ) ^ alpha' * (r_sep : ℝ)⁻¹ ^ t_exp) *
            ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hU_big_sub fun u _ _ ↦
              Real.rpow_nonneg ((Real.rpow_pos_of_pos hδ0 _).le.trans (le_max_right _ _)) _)
            (by positivity)
      _ ≤ (C_A : ℝ) * (10 : ℝ) ^ alpha' * (r_sep : ℝ)⁻¹ ^ t_exp := by
          simpa using mul_le_mul_of_nonneg_left hsum
            (by positivity : 0 ≤ (C_A : ℝ) * (10 : ℝ) ^ alpha' * (r_sep : ℝ)⁻¹ ^ t_exp)
  have hP_small_bound :
      (P_small.card : ℝ) ≤ ((4 : ℝ) ^ lam' / c_L) * (r_sep : ℝ)⁻¹ ^ t_exp := by
    have hdisj : (P_small : Set X).PairwiseDisjoint Ux := by
      intro x hx y hy hne
      refine Finset.disjoint_left.mpr fun u hux huy ↦ ?_
      have hx_small : ¬ ∃ v ∈ Ux x, R / 4 ≤ diam v :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hdiam_lt : diam u < R / 4 := lt_of_not_ge fun hge ↦ hx_small ⟨u, hux, hge⟩
      rcases (Finset.mem_filter.mp hux).2 with ⟨wx, hwxu, hwxb⟩
      rcases (Finset.mem_filter.mp huy).2 with ⟨wy, hwyu, hwyb⟩
      have huU : u ∈ U := (Finset.mem_filter.mp hux).1
      have hu_bdd : Bornology.IsBounded u :=
        isBounded_iff_ediam_ne_top.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hediam u huU))
      have hsep_d : R < dist x y :=
        hr_coe ▸ dist_lt_of_isSeparated_nnreal hP_sep
          (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
          (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1 hne
      have h1 : dist x wx < R / 4 := dist_comm wx x ▸ mem_ball.mp hwxb.2
      have h2 : dist wx wy ≤ diam u := dist_le_diam_of_mem hu_bdd hwxu hwyu
      have h3 : dist wy y < R / 4 := mem_ball.mp hwyb.2
      linarith [dist_triangle4 x wx wy y]
    have hx_bound : ∀ x ∈ P_small,
        c_L ≤ ((4 : ℝ) ^ lam' * R ^ (-lam') * δ ^ (-(((s : ℝ) - lam') / θ))) *
          ∑ u ∈ Ux x, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := fun x hx ↦ by
      have hxP : x ∈ P := (Finset.mem_filter.mp hx).1
      have hx_small : ¬ ∃ v ∈ Ux x, R / 4 ≤ diam v := (Finset.mem_filter.mp hx).2
      have hcov_x : E ∩ ball x (R / 4) ⊆ ⋃ u ∈ Ux x, u := fun z ⟨hzE, hzb⟩ ↦ by
        rcases mem_iUnion₂.mp (hEU hzE) with ⟨u, huU, hzu⟩
        exact mem_iUnion₂.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, ⟨z, hzu, ⟨hzE, hzb⟩⟩⟩, hzu⟩
      have hed_x : ∀ u ∈ Ux x, ediam u ≤ ENNReal.ofReal (R / 4) := fun u hu ↦ by
        have huU : u ∈ U := (Finset.mem_filter.mp hu).1
        have htop : ediam u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hediam u huU)
        have hdiam_le : diam u ≤ R / 4 := (lt_of_not_ge fun hge ↦ hx_small ⟨u, hu, hge⟩).le
        exact (ENNReal.ofReal_toReal htop).symm.trans_le (ENNReal.ofReal_le_ofReal hdiam_le)
      let r_min : ℝ := min (δ ^ θ⁻¹) (R / 4)
      have hr_min_pos : 0 < r_min := lt_min (Real.rpow_pos_of_pos hδ0 _) (by positivity)
      have hfr := hFrostman x (hP_sub hxP) (R / 4) ⟨by positivity, by linarith⟩
        r_min ⟨hr_min_pos, min_le_right _ _⟩ (Ux x) hcov_x hed_x
      have hterm : ∀ u ∈ Ux x,
          (max (diam u) r_min / (R / 4)) ^ lam' ≤
            ((4 : ℝ) ^ lam' * R ^ (-lam') * δ ^ (-(((s : ℝ) - lam') / θ))) *
              max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := fun u _ ↦ by
        have hm_pos : 0 < max (diam u) (δ ^ θ⁻¹) :=
          (Real.rpow_pos_of_pos hδ0 _).trans_le (le_max_right _ _)
        have hq_le : max (diam u) r_min / (R / 4) ≤ 4 * R⁻¹ * max (diam u) (δ ^ θ⁻¹) := by
          have h1 : max (diam u) r_min ≤ max (diam u) (δ ^ θ⁻¹) :=
            max_le_max_left _ (min_le_left _ _)
          have h2 : max (diam u) (δ ^ θ⁻¹) / (R / 4) = 4 * R⁻¹ * max (diam u) (δ ^ θ⁻¹) := by
            field_simp [hR0.ne']
          exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq h2
        have hpow1 : (max (diam u) r_min / (R / 4)) ^ lam' ≤
            (4 : ℝ) ^ lam' * R ^ (-lam') * max (diam u) (δ ^ θ⁻¹) ^ lam' := by
          refine (Real.rpow_le_rpow (by positivity) hq_le hlam').trans_eq ?_
          rw [Real.mul_rpow (by positivity) hm_pos.le,
            Real.mul_rpow (by norm_num) (inv_nonneg.mpr hR0.le),
            Real.inv_rpow hR0.le, Real.rpow_neg hR0.le]
        have hpow2 : max (diam u) (δ ^ θ⁻¹) ^ lam' ≤
            δ ^ (-(((s : ℝ) - lam') / θ)) * max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := by
          have hexp_neg : lam' - (s : ℝ) ≤ 0 := sub_nonpos.mpr hs_gt.le
          have hsplit : max (diam u) (δ ^ θ⁻¹) ^ lam' =
              max (diam u) (δ ^ θ⁻¹) ^ (lam' - (s : ℝ)) * max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := by
            rw [← Real.rpow_add hm_pos, sub_add_cancel]
          have hbase : max (diam u) (δ ^ θ⁻¹) ^ (lam' - (s : ℝ)) ≤
              (δ ^ θ⁻¹) ^ (lam' - (s : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hδ0 _) (le_max_right _ _) hexp_neg
          have hδ_eq : (δ ^ θ⁻¹) ^ (lam' - (s : ℝ)) = δ ^ (-(((s : ℝ) - lam') / θ)) := by
            rw [← Real.rpow_mul hδ0.le]
            congr 1; field_simp [hθ.1.ne']; ring
          rw [hsplit, ← hδ_eq]
          exact mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg hm_pos.le _)
        calc
          (max (diam u) r_min / (R / 4)) ^ lam'
            ≤ (4 : ℝ) ^ lam' * R ^ (-lam') * max (diam u) (δ ^ θ⁻¹) ^ lam' := hpow1
          _ ≤ (4 : ℝ) ^ lam' * R ^ (-lam') *
                (δ ^ (-(((s : ℝ) - lam') / θ)) * max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow2 (by positivity)
          _ = ((4 : ℝ) ^ lam' * R ^ (-lam') * δ ^ (-(((s : ℝ) - lam') / θ))) *
                max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := by ring
      exact hfr.trans ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm)
    have hsum_all : (P_small.card : ℝ) * c_L ≤
        (4 : ℝ) ^ lam' * R ^ (-lam') * δ ^ (-(((s : ℝ) - lam') / θ)) := by
      calc
        (P_small.card : ℝ) * c_L
          = ∑ _x ∈ P_small, c_L := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ P_small, ((4 : ℝ) ^ lam' * R ^ (-lam') * δ ^ (-(((s : ℝ) - lam') / θ))) *
              ∑ u ∈ Ux x, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := Finset.sum_le_sum hx_bound
        _ = ((4 : ℝ) ^ lam' * R ^ (-lam') * δ ^ (-(((s : ℝ) - lam') / θ))) *
              ∑ x ∈ P_small, ∑ u ∈ Ux x, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ = ((4 : ℝ) ^ lam' * R ^ (-lam') * δ ^ (-(((s : ℝ) - lam') / θ))) *
              ∑ u ∈ P_small.biUnion Ux, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := by
            rw [Finset.sum_biUnion hdisj]
        _ ≤ ((4 : ℝ) ^ lam' * R ^ (-lam') * δ ^ (-(((s : ℝ) - lam') / θ))) *
              ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ U)
                fun u _ _ ↦ Real.rpow_nonneg
                  ((Real.rpow_pos_of_pos hδ0 _).le.trans (le_max_right _ _)) _)
              (by positivity)
        _ ≤ (4 : ℝ) ^ lam' * R ^ (-lam') * δ ^ (-(((s : ℝ) - lam') / θ)) := by
            simpa using mul_le_mul_of_nonneg_left hsum (by positivity)
    have hexp_eq : R ^ (-lam') * δ ^ (-(((s : ℝ) - lam') / θ)) = (r_sep : ℝ)⁻¹ ^ t_exp := by
      have hexp_ring :
          (-(((s : ℝ) - lam') / θ)) + γ * (-lam') = γ * (-t_exp) := by linarith [hid2]
      dsimp [R]
      rw [← Real.rpow_mul hδ0.le, ← Real.rpow_add hδ0, add_comm, hexp_ring, Real.rpow_mul hδ0.le]
      exact hR_inv_pow
    rw [mul_assoc, hexp_eq] at hsum_all
    exact ((le_div_iff₀ hc_L).mpr hsum_all).trans_eq (by ring)
  have hP_card_eq : (P.card : ℝ) = (P_big.card : ℝ) + (P_small.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not
      (fun x ↦ ∃ u ∈ Ux x, R / 4 ≤ diam u) (s := P)).symm
  have hP_tot : (P.card : ℝ) ≤ C_tot * (r_sep : ℝ)⁻¹ ^ t_exp := by
    dsimp [C_tot]; linarith
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  have hP_enn : (P.card : ℝ≥0∞) ≤ ↑(Real.toNNReal C_tot * r_sep⁻¹ ^ t_exp) := by
    rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal C_tot hC_tot_pos.le]
    exact hP_tot
  exact ⟨hγ_gt1, hγ_lt_inv, hr0, hr_coe, hcov_P.trans hP_enn⟩

private lemma exists_coveringNumber_le_of_intermed_cover_le_lam {X : Type*} [PseudoMetricSpace X]
    {E : Set X} {x₀ : X} {R₀ lam' alpha' θ c_L δ : ℝ} {C_A s_A s : ℝ≥0}
    {U : Finset (Set X)} (hx₀ : x₀ ∈ E) (hR₀ : 1 ≤ R₀) (hE_sub : E ⊆ closedBall x₀ R₀)
    (hθ : θ ∈ Ioc 0 1) (hlam' : 0 ≤ lam') (hla' : lam' < alpha') (hc_L : 0 < c_L)
    (hFrostman : ∀ x ∈ E, ∀ η : ℝ, 0 < η ∧ η < 1 → ∀ r_min : ℝ, 0 < r_min ∧ r_min ≤ η →
      ∀ V : Finset (Set X), E ∩ ball x η ⊆ ⋃ v ∈ V, v →
        (∀ v ∈ V, ediam v ≤ ENNReal.ofReal η) →
        c_L ≤ ∑ v ∈ V, (max (diam v) r_min / η) ^ lam')
    (hs_A : (s_A : ℝ) ≤ alpha') (hAssouad : IsAssouadHomogeneous C_A s_A E)
    (hs_le : (s : ℝ) ≤ lam') (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hEU : E ⊆ ⋃ u ∈ U, u) (hediam : ∀ u ∈ U, ediam u ≤ ENNReal.ofReal δ)
    (hsum : ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) ≤ 1) :
    let r_sep : ℝ≥0 := Real.toNNReal δ
    let C_tot : ℝ := (C_A : ℝ) * (10 : ℝ) ^ alpha' * (4 : ℝ) ^ (s : ℝ) + (4 : ℝ) ^ lam' / c_L
    0 < r_sep ∧ (r_sep : ℝ) = δ ∧
      (coveringNumber r_sep E : ℝ≥0∞) ≤ ↑(Real.toNNReal C_tot * r_sep⁻¹ ^ (s : ℝ)) := by
  classical
  intro r_sep C_tot
  have hδ1 : δ < 1 := by linarith
  have hr_coe : (r_sep : ℝ) = δ := Real.coe_toNNReal δ hδ0.le
  have hr0 : 0 < r_sep := NNReal.coe_pos.mp (hr_coe ▸ hδ0)
  have hr1 : (r_sep : ℝ) ≤ 1 := by rw [hr_coe]; linarith
  obtain ⟨P, hP_sub, hP_sep, hcov_P⟩ :=
    maximal_separated_finset_of_assouad hx₀ hR₀ hE_sub hAssouad hr0 hr1
  let Ux : X → Finset (Set X) := fun x ↦ U.filter fun u ↦ (u ∩ (E ∩ ball x (δ / 4))).Nonempty
  let P_big : Finset X := P.filter fun x ↦ ∃ u ∈ Ux x, δ / 4 ≤ diam u
  let P_small : Finset X := P.filter fun x ↦ ¬ ∃ u ∈ Ux x, δ / 4 ≤ diam u
  have hP_big_bound : (P_big.card : ℝ) ≤
      (C_A : ℝ) * (10 : ℝ) ^ alpha' * (4 : ℝ) ^ (s : ℝ) * (r_sep : ℝ)⁻¹ ^ (s : ℝ) := by
    have hex : ∀ x : P_big, ∃ u ∈ Ux x.1, δ / 4 ≤ diam u := fun x ↦ (Finset.mem_filter.mp x.2).2
    choose f hf_mem hf_diam using hex
    let U_big : Finset (Set X) := P_big.attach.image f
    have hU_big_sub : U_big ⊆ U := fun u hu ↦ by
      rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
      exact (Finset.mem_filter.mp (hf_mem x)).1
    have hcard_sum : P_big.card =
        ∑ u ∈ U_big, (P_big.attach.filter fun x ↦ f x = u).card := by
      rw [← Finset.card_attach (s := P_big)]
      exact Finset.card_eq_sum_card_fiberwise fun x _ ↦
        Finset.mem_image_of_mem f (Finset.mem_attach _ x)
    have hfiber_le : ∀ u ∈ U_big,
        ((P_big.attach.filter fun x ↦ f x = u).card : ℝ) ≤
          ((C_A : ℝ) * (10 : ℝ) ^ alpha' * (4 : ℝ) ^ (s : ℝ) * (r_sep : ℝ)⁻¹ ^ (s : ℝ)) *
            max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := fun u hu ↦ by
      rcases Finset.mem_image.mp hu with ⟨x₀_b, _, rfl⟩
      set u₀ := f x₀_b
      have hu₀U : u₀ ∈ U := (Finset.mem_filter.mp (hf_mem x₀_b)).1
      have hu₀_bdd : Bornology.IsBounded u₀ :=
        isBounded_iff_ediam_ne_top.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hediam u₀ hu₀U))
      have hdiam_le_δ : diam u₀ ≤ δ :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hediam u₀ hu₀U)).trans_eq
          (ENNReal.toReal_ofReal hδ0.le)
      let P_u : Finset X := (P_big.attach.filter fun x ↦ f x = u₀).image Subtype.val
      have hPu_card : P_u.card = (P_big.attach.filter fun x ↦ f x = u₀).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hPu_sub : P_u ⊆ P := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
        exact (Finset.mem_filter.mp y.2).1
      have hPu_hit : ∀ x ∈ P_u, (u₀ ∩ (E ∩ ball x (δ / 4))).Nonempty := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        have hfy : f y = u₀ := (Finset.mem_filter.mp hy).2
        simpa [hfy] using (Finset.mem_filter.mp (hf_mem y)).2
      have hcard_a := card_fiber_le_of_assouad hs_A hAssouad hr_coe hδ0 hP_sub hP_sep
        hu₀_bdd (hf_diam x₀_b) hPu_sub hPu_hit
      rw [hPu_card] at hcard_a
      have halpha_pos : 0 < alpha' := hlam'.trans_lt hla'
      have hdiam_pow1 : diam u₀ ^ alpha' * δ ^ (-alpha') ≤ 1 := by
        rw [Real.rpow_neg hδ0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hδ0 _)]
        exact Real.rpow_le_rpow diam_nonneg hdiam_le_δ halpha_pos.le
      have h1_le_term : (1 : ℝ) ≤
          ((4 : ℝ) ^ (s : ℝ) * (r_sep : ℝ)⁻¹ ^ (s : ℝ)) * max (diam u₀) (δ ^ θ⁻¹) ^ (s : ℝ) := by
        have hge : δ / 4 ≤ max (diam u₀) (δ ^ θ⁻¹) := (hf_diam x₀_b).trans (le_max_left _ _)
        have hpow := Real.rpow_le_rpow (by positivity) hge s.coe_nonneg
        have h4_eq : (4 : ℝ) ^ (s : ℝ) * (δ / 4) ^ (s : ℝ) = δ ^ (s : ℝ) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity), mul_div_cancel₀ _ (by norm_num)]
        have h1_eq :
            (1 : ℝ) = ((4 : ℝ) ^ (s : ℝ) * (r_sep : ℝ)⁻¹ ^ (s : ℝ)) * (δ / 4) ^ (s : ℝ) := by
          rw [hr_coe, Real.inv_rpow hδ0.le]
          calc
            (1 : ℝ) = (δ ^ (s : ℝ))⁻¹ * δ ^ (s : ℝ) :=
              (inv_mul_cancel₀ (Real.rpow_pos_of_pos hδ0 _).ne').symm
            _ = (δ ^ (s : ℝ))⁻¹ * ((4 : ℝ) ^ (s : ℝ) * (δ / 4) ^ (s : ℝ)) := by rw [h4_eq]
            _ = ((4 : ℝ) ^ (s : ℝ) * (δ ^ (s : ℝ))⁻¹) * (δ / 4) ^ (s : ℝ) := by ring
        exact h1_eq.trans_le (mul_le_mul_of_nonneg_left hpow (by positivity))
      calc
        ((P_big.attach.filter fun x ↦ f x = u₀).card : ℝ)
          ≤ (C_A : ℝ) * (10 : ℝ) ^ alpha' * (diam u₀ ^ alpha' * δ ^ (-alpha')) := by
            simpa [mul_assoc] using hcard_a
        _ ≤ (C_A : ℝ) * (10 : ℝ) ^ alpha' * 1 :=
            mul_le_mul_of_nonneg_left hdiam_pow1 (by positivity)
        _ ≤ (C_A : ℝ) * (10 : ℝ) ^ alpha' *
              (((4 : ℝ) ^ (s : ℝ) * (r_sep : ℝ)⁻¹ ^ (s : ℝ)) * max (diam u₀) (δ ^ θ⁻¹) ^ (s : ℝ)) :=
            mul_le_mul_of_nonneg_left h1_le_term (by positivity)
        _ = ((C_A : ℝ) * (10 : ℝ) ^ alpha' * (4 : ℝ) ^ (s : ℝ) * (r_sep : ℝ)⁻¹ ^ (s : ℝ)) *
              max (diam u₀) (δ ^ θ⁻¹) ^ (s : ℝ) := by ring
    calc
      (P_big.card : ℝ)
        = ∑ u ∈ U_big, ((P_big.attach.filter fun x ↦ f x = u).card : ℝ) := by
          exact_mod_cast hcard_sum
      _ ≤ ∑ u ∈ U_big, ((C_A : ℝ) * (10 : ℝ) ^ alpha' * (4 : ℝ) ^ (s : ℝ) *
            (r_sep : ℝ)⁻¹ ^ (s : ℝ)) * max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) :=
          Finset.sum_le_sum hfiber_le
      _ = ((C_A : ℝ) * (10 : ℝ) ^ alpha' * (4 : ℝ) ^ (s : ℝ) * (r_sep : ℝ)⁻¹ ^ (s : ℝ)) *
            ∑ u ∈ U_big, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((C_A : ℝ) * (10 : ℝ) ^ alpha' * (4 : ℝ) ^ (s : ℝ) * (r_sep : ℝ)⁻¹ ^ (s : ℝ)) *
            ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hU_big_sub fun u _ _ ↦
              Real.rpow_nonneg ((Real.rpow_pos_of_pos hδ0 _).le.trans (le_max_right _ _)) _)
            (by positivity)
      _ ≤ (C_A : ℝ) * (10 : ℝ) ^ alpha' * (4 : ℝ) ^ (s : ℝ) * (r_sep : ℝ)⁻¹ ^ (s : ℝ) := by
          simpa using mul_le_mul_of_nonneg_left hsum (by positivity)
  have hP_small_bound :
      (P_small.card : ℝ) ≤ ((4 : ℝ) ^ lam' / c_L) * (r_sep : ℝ)⁻¹ ^ (s : ℝ) := by
    have hdisj : (P_small : Set X).PairwiseDisjoint Ux := by
      intro x hx y hy hne
      refine Finset.disjoint_left.mpr fun u hux huy ↦ ?_
      have hx_small : ¬ ∃ v ∈ Ux x, δ / 4 ≤ diam v :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hdiam_lt : diam u < δ / 4 := lt_of_not_ge fun hge ↦ hx_small ⟨u, hux, hge⟩
      rcases (Finset.mem_filter.mp hux).2 with ⟨wx, hwxu, hwxb⟩
      rcases (Finset.mem_filter.mp huy).2 with ⟨wy, hwyu, hwyb⟩
      have huU : u ∈ U := (Finset.mem_filter.mp hux).1
      have hu_bdd : Bornology.IsBounded u :=
        isBounded_iff_ediam_ne_top.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hediam u huU))
      have hsep_d : δ < dist x y :=
        hr_coe ▸ dist_lt_of_isSeparated_nnreal hP_sep
          (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
          (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1 hne
      have h1 : dist x wx < δ / 4 := dist_comm wx x ▸ mem_ball.mp hwxb.2
      have h2 : dist wx wy ≤ diam u := dist_le_diam_of_mem hu_bdd hwxu hwyu
      have h3 : dist wy y < δ / 4 := mem_ball.mp hwyb.2
      linarith [dist_triangle4 x wx wy y]
    have hx_bound : ∀ x ∈ P_small,
        c_L ≤ ((4 : ℝ) ^ lam' * (r_sep : ℝ)⁻¹ ^ (s : ℝ)) *
          ∑ u ∈ Ux x, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := fun x hx ↦ by
      have hxP : x ∈ P := (Finset.mem_filter.mp hx).1
      have hx_small : ¬ ∃ v ∈ Ux x, δ / 4 ≤ diam v := (Finset.mem_filter.mp hx).2
      have hcov_x : E ∩ ball x (δ / 4) ⊆ ⋃ u ∈ Ux x, u := fun z ⟨hzE, hzb⟩ ↦ by
        rcases mem_iUnion₂.mp (hEU hzE) with ⟨u, huU, hzu⟩
        exact mem_iUnion₂.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, ⟨z, hzu, ⟨hzE, hzb⟩⟩⟩, hzu⟩
      have hed_x : ∀ u ∈ Ux x, ediam u ≤ ENNReal.ofReal (δ / 4) := fun u hu ↦ by
        have huU : u ∈ U := (Finset.mem_filter.mp hu).1
        have htop : ediam u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hediam u huU)
        have hdiam_le : diam u ≤ δ / 4 := (lt_of_not_ge fun hge ↦ hx_small ⟨u, hu, hge⟩).le
        exact (ENNReal.ofReal_toReal htop).symm.trans_le (ENNReal.ofReal_le_ofReal hdiam_le)
      let r_min : ℝ := min (δ ^ θ⁻¹) (δ / 4)
      have hr_min_pos : 0 < r_min := lt_min (Real.rpow_pos_of_pos hδ0 _) (by positivity)
      have hfr := hFrostman x (hP_sub hxP) (δ / 4) ⟨by positivity, by linarith⟩
        r_min ⟨hr_min_pos, min_le_right _ _⟩ (Ux x) hcov_x hed_x
      have hterm : ∀ u ∈ Ux x,
          (max (diam u) r_min / (δ / 4)) ^ lam' ≤
            ((4 : ℝ) ^ lam' * (r_sep : ℝ)⁻¹ ^ (s : ℝ)) *
              max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := fun u hu ↦ by
        have huU : u ∈ U := (Finset.mem_filter.mp hu).1
        have hdiam_le_δ : diam u ≤ δ :=
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hediam u huU)).trans_eq
            (ENNReal.toReal_ofReal hδ0.le)
        have hm_pos : 0 < max (diam u) (δ ^ θ⁻¹) :=
          (Real.rpow_pos_of_pos hδ0 _).trans_le (le_max_right _ _)
        have hm_le_δ : max (diam u) (δ ^ θ⁻¹) ≤ δ := max_le hdiam_le_δ <| by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1.le ((one_le_inv₀ hθ.1).mpr hθ.2)
        have hq_le : max (diam u) r_min / (δ / 4) ≤ 4 * (max (diam u) (δ ^ θ⁻¹) / δ) := by
          have h1 : max (diam u) r_min ≤ max (diam u) (δ ^ θ⁻¹) :=
            max_le_max_left _ (min_le_left _ _)
          have h2 : max (diam u) (δ ^ θ⁻¹) / (δ / 4) = 4 * (max (diam u) (δ ^ θ⁻¹) / δ) := by
            field_simp [hδ0.ne']
          exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq h2
        have hpow1 : (max (diam u) r_min / (δ / 4)) ^ lam' ≤
            (4 : ℝ) ^ lam' * (max (diam u) (δ ^ θ⁻¹) / δ) ^ lam' := by
          refine (Real.rpow_le_rpow (by positivity) hq_le hlam').trans_eq ?_
          rw [Real.mul_rpow (by norm_num) (by positivity)]
        have hpow2 :
            (max (diam u) (δ ^ θ⁻¹) / δ) ^ lam' ≤ (max (diam u) (δ ^ θ⁻¹) / δ) ^ (s : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge
            (div_pos hm_pos hδ0) ((div_le_one hδ0).mpr hm_le_δ) hs_le
        have hpow3 : (max (diam u) (δ ^ θ⁻¹) / δ) ^ (s : ℝ) =
            (r_sep : ℝ)⁻¹ ^ (s : ℝ) * max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := by
          rw [Real.div_rpow hm_pos.le hδ0.le, hr_coe, Real.inv_rpow hδ0.le,
            div_eq_mul_inv, mul_comm]
        calc
          (max (diam u) r_min / (δ / 4)) ^ lam'
            ≤ (4 : ℝ) ^ lam' * (max (diam u) (δ ^ θ⁻¹) / δ) ^ lam' := hpow1
          _ ≤ (4 : ℝ) ^ lam' * (max (diam u) (δ ^ θ⁻¹) / δ) ^ (s : ℝ) :=
              mul_le_mul_of_nonneg_left hpow2 (by positivity)
          _ = ((4 : ℝ) ^ lam' * (r_sep : ℝ)⁻¹ ^ (s : ℝ)) * max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := by
              rw [hpow3]; ring
      exact hfr.trans ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm)
    have hsum_all : (P_small.card : ℝ) * c_L ≤ (4 : ℝ) ^ lam' * (r_sep : ℝ)⁻¹ ^ (s : ℝ) := by
      calc
        (P_small.card : ℝ) * c_L
          = ∑ _x ∈ P_small, c_L := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ P_small, ((4 : ℝ) ^ lam' * (r_sep : ℝ)⁻¹ ^ (s : ℝ)) *
              ∑ u ∈ Ux x, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := Finset.sum_le_sum hx_bound
        _ = ((4 : ℝ) ^ lam' * (r_sep : ℝ)⁻¹ ^ (s : ℝ)) *
              ∑ x ∈ P_small, ∑ u ∈ Ux x, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) :=
            (Finset.mul_sum _ _ _).symm
        _ = ((4 : ℝ) ^ lam' * (r_sep : ℝ)⁻¹ ^ (s : ℝ)) *
              ∑ u ∈ P_small.biUnion Ux, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := by
            rw [Finset.sum_biUnion hdisj]
        _ ≤ ((4 : ℝ) ^ lam' * (r_sep : ℝ)⁻¹ ^ (s : ℝ)) *
              ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ U)
                fun u _ _ ↦ Real.rpow_nonneg
                  ((Real.rpow_pos_of_pos hδ0 _).le.trans (le_max_right _ _)) _)
              (by positivity)
        _ ≤ (4 : ℝ) ^ lam' * (r_sep : ℝ)⁻¹ ^ (s : ℝ) := by
            simpa using mul_le_mul_of_nonneg_left hsum (by positivity)
    exact ((le_div_iff₀ hc_L).mpr hsum_all).trans_eq (by ring)
  have hP_card_eq : (P.card : ℝ) = (P_big.card : ℝ) + (P_small.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not
      (fun x ↦ ∃ u ∈ Ux x, δ / 4 ≤ diam u) (s := P)).symm
  have hP_tot : (P.card : ℝ) ≤ C_tot * (r_sep : ℝ)⁻¹ ^ (s : ℝ) := by
    dsimp [C_tot]; linarith
  have hC_tot_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  have hP_enn : (P.card : ℝ≥0∞) ≤ ↑(Real.toNNReal C_tot * r_sep⁻¹ ^ (s : ℝ)) := by
    rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal C_tot hC_tot_pos.le]
    exact hP_tot
  exact ⟨hr0, hr_coe, hcov_P.trans hP_enn⟩

end SingleScaleCoveringBound

/-! ### General Banaji--Rutar Lower Bounds -/

section MainBounds

private lemma banajiRutarBound_le_of_hasLowerIntermediateScaling {X : Type*} [MetricSpace X]
    {E : Set X} {lam' alpha' θ : ℝ} {s : ℝ≥0} (hE : Bornology.IsBounded E)
    (hθ : θ ∈ Ioo 0 1) (hlam' : 0 ≤ lam')
    (hlam'_spec : (lam' = 0 ∧ E.Nonempty) ∨ (0 < lam' ∧ ENNReal.ofReal lam' < lowerDim E))
    (hlam'_le : lam' ≤ (lowerDim E).toReal)
    (ha' : (assouadDim E).toReal < alpha') (ha_top : assouadDim E < ⊤)
    (hs : HasLowerIntermediateScaling θ s E) :
    banajiRutarBound lam' alpha' θ 1 (lowerBoxDim E).toReal ≤ (s : ℝ) := by
  have hE_ne : E.Nonempty := by
    rcases hlam'_spec with ⟨_, hne⟩ | ⟨_, hlt⟩
    · exact hne
    · by_contra hempty
      rw [not_nonempty_iff_eq_empty.mp hempty, lowerDim_empty] at hlt
      exact not_lt_of_ge zero_le hlt
  rcases hE_ne with ⟨x₀, hx₀⟩
  obtain ⟨R₀, hR₀_gt, hE_sub⟩ := hE.subset_closedBall_lt 1 x₀
  have hR₀ : 1 ≤ R₀ := hR₀_gt.le
  have hl_le_lb : lowerDim E ≤ lowerBoxDim E := lowerDim_le_lowerBoxDim E
  have hlb_le_ub : lowerBoxDim E ≤ upperBoxDim E := lowerBoxDim_le_upperBoxDim E
  have hub_le_a : upperBoxDim E ≤ assouadDim E := hE.upperBoxDim_le_assouadDim
  have hlb_top : lowerBoxDim E ≠ ⊤ := ((hlb_le_ub.trans hub_le_a).trans_lt ha_top).ne
  have hl_le_lb_r : (lowerDim E).toReal ≤ (lowerBoxDim E).toReal :=
    ENNReal.toReal_mono hlb_top hl_le_lb
  have hlb_le_a_r : (lowerBoxDim E).toReal ≤ (assouadDim E).toReal :=
    ENNReal.toReal_mono ha_top.ne (hlb_le_ub.trans hub_le_a)
  set y : ℝ := (lowerBoxDim E).toReal
  have hla' : lam' < alpha' := (hlam'_le.trans (hl_le_lb_r.trans hlb_le_a_r)).trans_lt ha'
  have hy_Icc : y ∈ Icc lam' alpha' :=
    ⟨hlam'_le.trans hl_le_lb_r, (hlb_le_a_r.trans ha'.le)⟩
  rcases le_or_gt alpha' (s : ℝ) with hs_ge_a | hs_lt_a
  · exact (banajiRutarBound_mem_Icc hla' hθ.1 zero_lt_one hy_Icc).2.trans hs_ge_a
  · obtain ⟨c_L, hc_L, hFrostman⟩ := exists_local_cover_rpow_sum_ge_of_lt_lowerDim hlam'_spec
    have ha_enn : assouadDim E < ENNReal.ofReal alpha' := by
      have ha_pos : 0 < alpha' := hlam'.trans_lt hla'
      rw [← ENNReal.ofReal_toReal ha_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr ha'
    obtain ⟨s_A, hs_A_lt, C_A, hAssouad⟩ := exists_isAssouadHomogeneous_of_assouadDim_lt ha_enn
    have hs_A : (s_A : ℝ) ≤ alpha' := by
      have h1 : (s_A : ℝ) < alpha' :=
        (ENNReal.ofReal_lt_ofReal_iff (hlam'.trans_lt hla')).mp
          (by simpa [ENNReal.ofReal_coe_nnreal] using hs_A_lt)
      exact h1.le
    rcases le_or_gt (s : ℝ) lam' with hs_le_l | hs_gt_l
    · let C_tot : ℝ := (C_A : ℝ) * (10 : ℝ) ^ alpha' * (4 : ℝ) ^ (s : ℝ) + (4 : ℝ) ^ lam' / c_L
      have hbox : HasLowerBoxScaling (Real.toNNReal C_tot) s E := by
        rw [hasLowerBoxScaling_iff]
        refine ⟨hE, ?_⟩
        intro δ₀ hδ₀
        let δ_thr : ℝ := min (δ₀ : ℝ) (1 / 2)
        have hδ_thr_pos : 0 < δ_thr := lt_min (NNReal.coe_pos.mpr hδ₀) (by norm_num)
        obtain ⟨δ, hδ0, hδ_le, U, hEU, hediam, hsum⟩ := hs.2 (ε := 1) zero_lt_one hδ_thr_pos
        have hδ_half : δ ≤ 1 / 2 := hδ_le.trans (min_le_right _ _)
        obtain ⟨hr0, hr_coe, hcov⟩ := exists_coveringNumber_le_of_intermed_cover_le_lam
          hx₀ hR₀ hE_sub ⟨hθ.1, hθ.2.le⟩ hlam' hla' hc_L hFrostman hs_A hAssouad
          hs_le_l hδ0 hδ_half hEU hediam hsum
        refine ⟨Real.toNNReal δ, hr0, ?_, hcov⟩
        rw [← NNReal.coe_le_coe, hr_coe]
        exact hδ_le.trans (min_le_left _ _)
      have hy_le_s : y ≤ (s : ℝ) := by
        have h1 : lowerBoxDim E ≤ s := lowerBoxDim_le_of_hasLowerBoxScaling hbox
        simpa [y] using ENNReal.toReal_mono ENNReal.coe_ne_top h1
      have hy_eq : y = lam' := le_antisymm (hy_le_s.trans hs_le_l) hy_Icc.1
      have hs_eq : (s : ℝ) = lam' := le_antisymm hs_le_l (hy_eq ▸ hy_le_s)
      rw [hy_eq, banajiRutarBound_eval_left one_ne_zero hla'.ne, hs_eq]
    · let γ : ℝ := (θ * (alpha' - (s : ℝ)) + ((s : ℝ) - lam')) / (θ * (alpha' - lam'))
      obtain ⟨hγ_gt1, hγ_lt_inv, _, _⟩ := gamma_bounds hla' hθ hs_gt_l hs_lt_a
      have hγ_pos : 0 < γ := zero_lt_one.trans hγ_gt1
      let t_exp : ℝ := banajiRutarBound lam' alpha' 1 θ (s : ℝ)
      have ht_mem := banajiRutarBound_mem_Icc hla' zero_lt_one hθ.1 ⟨hs_gt_l.le, hs_lt_a.le⟩
      have ht_nonneg : 0 ≤ t_exp := hlam'.trans ht_mem.1
      let t_nn : ℝ≥0 := Real.toNNReal t_exp
      have ht_coe : (t_nn : ℝ) = t_exp := Real.coe_toNNReal t_exp ht_nonneg
      let C_tot : ℝ := (C_A : ℝ) * (10 : ℝ) ^ alpha' + (4 : ℝ) ^ lam' / c_L
      have hbox : HasLowerBoxScaling (Real.toNNReal C_tot) t_nn E := by
        rw [hasLowerBoxScaling_iff]
        refine ⟨hE, ?_⟩
        intro δ₀ hδ₀
        have hδ₀_r : (0 : ℝ) < δ₀ := hδ₀
        let δ_thr : ℝ := min (δ₀ ^ γ⁻¹) (1 / 2)
        have hδ_thr_pos : 0 < δ_thr := lt_min (Real.rpow_pos_of_pos hδ₀_r _) (by norm_num)
        obtain ⟨δ, hδ0, hδ_le, U, hEU, hediam, hsum⟩ := hs.2 (ε := 1) zero_lt_one hδ_thr_pos
        have hδ_half : δ ≤ 1 / 2 := hδ_le.trans (min_le_right _ _)
        obtain ⟨_, _, hr0, hr_coe, hcov⟩ := exists_coveringNumber_le_of_intermed_cover
          hx₀ hR₀ hE_sub hθ hlam' hla' hc_L hFrostman hs_A hAssouad hs_gt_l hs_lt_a
          hδ0 hδ_half hEU hediam hsum
        refine ⟨Real.toNNReal (δ ^ γ), hr0, ?_, by simpa [ht_coe] using hcov⟩
        rw [← NNReal.coe_le_coe, hr_coe]
        exact (Real.rpow_le_rpow hδ0.le (hδ_le.trans (min_le_left _ _)) hγ_pos.le).trans_eq
          (by rw [← Real.rpow_mul hδ₀_r.le, inv_mul_cancel₀ hγ_pos.ne', Real.rpow_one])
      have hy_le_t : y ≤ t_exp := by
        have h1 : lowerBoxDim E ≤ t_nn := lowerBoxDim_le_of_hasLowerBoxScaling hbox
        simpa [y, ht_coe] using ENNReal.toReal_mono ENNReal.coe_ne_top h1
      exact (banajiRutarBound_le_iff_le_banajiRutarBound hla' hθ.1 zero_lt_one
        ⟨hs_gt_l.le, hs_lt_a.le⟩ hy_Icc).mpr hy_le_t

private lemma banajiRutarBound_le_of_hasUpperIntermediateScaling {X : Type*} [MetricSpace X]
    {E : Set X} {lam' alpha' θ : ℝ} {s : ℝ≥0} (hE : Bornology.IsBounded E)
    (hθ : θ ∈ Ioo 0 1) (hlam' : 0 ≤ lam')
    (hlam'_spec : (lam' = 0 ∧ E.Nonempty) ∨ (0 < lam' ∧ ENNReal.ofReal lam' < lowerDim E))
    (hlam'_le : lam' ≤ (lowerDim E).toReal)
    (ha' : (assouadDim E).toReal < alpha') (ha_top : assouadDim E < ⊤)
    (hs : HasUpperIntermediateScaling θ s E) :
    banajiRutarBound lam' alpha' θ 1 (upperBoxDim E).toReal ≤ (s : ℝ) := by
  have hE_ne : E.Nonempty := by
    rcases hlam'_spec with ⟨_, hne⟩ | ⟨_, hlt⟩
    · exact hne
    · by_contra hempty
      rw [not_nonempty_iff_eq_empty.mp hempty, lowerDim_empty] at hlt
      exact not_lt_of_ge zero_le hlt
  rcases hE_ne with ⟨x₀, hx₀⟩
  obtain ⟨R₀, hR₀_gt, hE_sub⟩ := hE.subset_closedBall_lt 1 x₀
  have hR₀ : 1 ≤ R₀ := hR₀_gt.le
  have hl_le_lb : lowerDim E ≤ lowerBoxDim E := lowerDim_le_lowerBoxDim E
  have hlb_le_ub : lowerBoxDim E ≤ upperBoxDim E := lowerBoxDim_le_upperBoxDim E
  have hub_le_a : upperBoxDim E ≤ assouadDim E := hE.upperBoxDim_le_assouadDim
  have hub_top : upperBoxDim E ≠ ⊤ := (hub_le_a.trans_lt ha_top).ne
  have hl_le_ub_r : (lowerDim E).toReal ≤ (upperBoxDim E).toReal :=
    ENNReal.toReal_mono hub_top (hl_le_lb.trans hlb_le_ub)
  have hub_le_a_r : (upperBoxDim E).toReal ≤ (assouadDim E).toReal :=
    ENNReal.toReal_mono ha_top.ne hub_le_a
  set y : ℝ := (upperBoxDim E).toReal
  have hla' : lam' < alpha' := (hlam'_le.trans (hl_le_ub_r.trans hub_le_a_r)).trans_lt ha'
  have hy_Icc : y ∈ Icc lam' alpha' :=
    ⟨hlam'_le.trans hl_le_ub_r, (hub_le_a_r.trans ha'.le)⟩
  rcases le_or_gt alpha' (s : ℝ) with hs_ge_a | hs_lt_a
  · exact (banajiRutarBound_mem_Icc hla' hθ.1 zero_lt_one hy_Icc).2.trans hs_ge_a
  · obtain ⟨c_L, hc_L, hFrostman⟩ := exists_local_cover_rpow_sum_ge_of_lt_lowerDim hlam'_spec
    have ha_enn : assouadDim E < ENNReal.ofReal alpha' := by
      have ha_pos : 0 < alpha' := hlam'.trans_lt hla'
      rw [← ENNReal.ofReal_toReal ha_top.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr ha'
    obtain ⟨s_A, hs_A_lt, C_A, hAssouad⟩ := exists_isAssouadHomogeneous_of_assouadDim_lt ha_enn
    have hs_A : (s_A : ℝ) ≤ alpha' := by
      have h1 : (s_A : ℝ) < alpha' :=
        (ENNReal.ofReal_lt_ofReal_iff (hlam'.trans_lt hla')).mp
          (by simpa [ENNReal.ofReal_coe_nnreal] using hs_A_lt)
      exact h1.le
    obtain ⟨δ₀, hδ₀_pos, hcov_up⟩ := hs.2 zero_lt_one
    rcases le_or_gt (s : ℝ) lam' with hs_le_l | hs_gt_l
    · let C_tot : ℝ := (C_A : ℝ) * (10 : ℝ) ^ alpha' * (4 : ℝ) ^ (s : ℝ) + (4 : ℝ) ^ lam' / c_L
      let C₀ : ℝ≥0 := Real.toNNReal C_tot
      let r₁ : ℝ≥0 := min (Real.toNNReal δ₀) (1 / 2)
      have hr₁_pos : 0 < r₁ := lt_min (Real.toNNReal_pos.mpr hδ₀_pos) (by norm_num)
      have hsmall : ∀ ⦃r : ℝ≥0⦄, 0 < r → r ≤ r₁ →
          (coveringNumber r E : ℝ≥0∞) ≤ ↑(C₀ * r⁻¹ ^ (s : ℝ)) := fun r hr0 hr_le ↦ by
        obtain ⟨U, hEU, hediam, hsum⟩ := hcov_up (NNReal.coe_pos.mpr hr0)
          ((NNReal.coe_le_coe.mpr (hr_le.trans (min_le_left _ _))).trans_eq
            (Real.coe_toNNReal _ hδ₀_pos.le))
        have hr_half : (r : ℝ) ≤ 1 / 2 := by
          simpa using NNReal.coe_le_coe.mpr (hr_le.trans (min_le_right _ _))
        obtain ⟨_, _, hcov⟩ := exists_coveringNumber_le_of_intermed_cover_le_lam
          hx₀ hR₀ hE_sub ⟨hθ.1, hθ.2.le⟩ hlam' hla' hc_L hFrostman hs_A hAssouad
          hs_le_l (NNReal.coe_pos.mpr hr0) hr_half hEU hediam hsum
        simpa [Real.toNNReal_coe] using hcov
      let C_box : ℝ≥0 := max C₀ (C₀ * r₁⁻¹ ^ (s : ℝ))
      have hbox : HasBoxScaling C_box s E := by
        refine hasBoxScaling_iff.mpr ⟨hE, fun r hr0 hr1 ↦ ?_⟩
        rcases le_or_gt r r₁ with hr_le | hr_gt
        · exact (hsmall hr0 hr_le).trans
            (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le))
        · have hone_le : (1 : ℝ≥0) ≤ r⁻¹ ^ (s : ℝ) := by
            simpa only [NNReal.one_rpow] using
              NNReal.rpow_le_rpow ((one_le_inv₀ hr0).mpr hr1) s.coe_nonneg
          have hC_le : C₀ * r₁⁻¹ ^ (s : ℝ) ≤ C_box * r⁻¹ ^ (s : ℝ) :=
            (le_max_right _ _).trans ((mul_one C_box).symm.trans_le
              (mul_le_mul_of_nonneg_left hone_le zero_le))
          exact (ENat.toENNReal_mono (coveringNumber_anti hr_gt.le)).trans
            ((hsmall hr₁_pos le_rfl).trans (ENNReal.coe_le_coe.mpr hC_le))
      have hy_le_s : y ≤ (s : ℝ) := by
        have h1 : upperBoxDim E ≤ s := upperBoxDim_le_of_hasBoxScaling hbox
        simpa [y] using ENNReal.toReal_mono ENNReal.coe_ne_top h1
      have hy_eq : y = lam' := le_antisymm (hy_le_s.trans hs_le_l) hy_Icc.1
      have hs_eq : (s : ℝ) = lam' := le_antisymm hs_le_l (hy_eq ▸ hy_le_s)
      rw [hy_eq, banajiRutarBound_eval_left one_ne_zero hla'.ne, hs_eq]
    · let γ : ℝ := (θ * (alpha' - (s : ℝ)) + ((s : ℝ) - lam')) / (θ * (alpha' - lam'))
      obtain ⟨hγ_gt1, hγ_lt_inv, _, _⟩ := gamma_bounds hla' hθ hs_gt_l hs_lt_a
      have hγ_pos : 0 < γ := zero_lt_one.trans hγ_gt1
      let t_exp : ℝ := banajiRutarBound lam' alpha' 1 θ (s : ℝ)
      have ht_mem := banajiRutarBound_mem_Icc hla' zero_lt_one hθ.1 ⟨hs_gt_l.le, hs_lt_a.le⟩
      have ht_nonneg : 0 ≤ t_exp := hlam'.trans ht_mem.1
      let t_nn : ℝ≥0 := Real.toNNReal t_exp
      have ht_coe : (t_nn : ℝ) = t_exp := Real.coe_toNNReal t_exp ht_nonneg
      let C_tot : ℝ := (C_A : ℝ) * (10 : ℝ) ^ alpha' + (4 : ℝ) ^ lam' / c_L
      let C₀ : ℝ≥0 := Real.toNNReal C_tot
      let r₁ : ℝ≥0 := min (Real.toNNReal ((min δ₀ (1 / 2)) ^ γ)) 1
      have hr₁_pos : 0 < r₁ := lt_min
        (Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (lt_min hδ₀_pos (by norm_num)) _)) zero_lt_one
      have hsmall : ∀ ⦃r : ℝ≥0⦄, 0 < r → r ≤ r₁ →
          (coveringNumber r E : ℝ≥0∞) ≤ ↑(C₀ * r⁻¹ ^ t_exp) := fun r hr0 hr_le ↦ by
        have hr_r : (0 : ℝ) < r := hr0
        let δ : ℝ := (r : ℝ) ^ γ⁻¹
        have hδ0 : 0 < δ := Real.rpow_pos_of_pos hr_r _
        have hr_le_pow : (r : ℝ) ≤ (min δ₀ (1 / 2)) ^ γ :=
          (NNReal.coe_le_coe.mpr (hr_le.trans (min_le_left _ _))).trans_eq
            (Real.coe_toNNReal _ (Real.rpow_nonneg (le_min hδ₀_pos.le (by norm_num)) _))
        have hδ_le_min : δ ≤ min δ₀ (1 / 2) :=
          (Real.rpow_le_rpow hr_r.le hr_le_pow (inv_nonneg.mpr hγ_pos.le)).trans_eq
            (by rw [← Real.rpow_mul (le_min hδ₀_pos.le (by norm_num)),
              mul_inv_cancel₀ hγ_pos.ne', Real.rpow_one])
        obtain ⟨U, hEU, hediam, hsum⟩ := hcov_up hδ0 (hδ_le_min.trans (min_le_left _ _))
        obtain ⟨_, _, _, hr_coe, hcov⟩ := exists_coveringNumber_le_of_intermed_cover
          hx₀ hR₀ hE_sub hθ hlam' hla' hc_L hFrostman hs_A hAssouad hs_gt_l hs_lt_a
          hδ0 (hδ_le_min.trans (min_le_right _ _)) hEU hediam hsum
        have hδγ : δ ^ γ = (r : ℝ) := by
          dsimp [δ]; rw [← Real.rpow_mul hr_r.le, inv_mul_cancel₀ hγ_pos.ne', Real.rpow_one]
        have hr_eq : Real.toNNReal (δ ^ γ) = r := by
          ext; rw [hr_coe, hδγ]
        rwa [hr_eq] at hcov
      let C_box : ℝ≥0 := max C₀ (C₀ * r₁⁻¹ ^ t_exp)
      have hbox : HasBoxScaling C_box t_nn E := by
        refine hasBoxScaling_iff.mpr ⟨hE, fun r hr0 hr1 ↦ ?_⟩
        rw [ht_coe]
        rcases le_or_gt r r₁ with hr_le | hr_gt
        · exact (hsmall hr0 hr_le).trans
            (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le))
        · have hone_le : (1 : ℝ≥0) ≤ r⁻¹ ^ t_exp := by
            simpa only [NNReal.one_rpow] using
              NNReal.rpow_le_rpow ((one_le_inv₀ hr0).mpr hr1) ht_nonneg
          have hC_le : C₀ * r₁⁻¹ ^ t_exp ≤ C_box * r⁻¹ ^ t_exp :=
            (le_max_right _ _).trans ((mul_one C_box).symm.trans_le
              (mul_le_mul_of_nonneg_left hone_le zero_le))
          exact (ENat.toENNReal_mono (coveringNumber_anti hr_gt.le)).trans
            ((hsmall hr₁_pos le_rfl).trans (ENNReal.coe_le_coe.mpr hC_le))
      have hy_le_t : y ≤ t_exp := by
        have h1 : upperBoxDim E ≤ t_nn := upperBoxDim_le_of_hasBoxScaling hbox
        simpa [y, ht_coe] using ENNReal.toReal_mono ENNReal.coe_ne_top h1
      exact (banajiRutarBound_le_iff_le_banajiRutarBound hla' hθ.1 zero_lt_one
        ⟨hs_gt_l.le, hs_lt_a.le⟩ hy_Icc).mpr hy_le_t

private lemma banajiRutarBound_le_lowerIntermediateDim_of_approx {X : Type*} [MetricSpace X]
    {E : Set X} {lam' alpha' θ : ℝ} (hE : Bornology.IsBounded E)
    (hθ : θ ∈ Ioo 0 1) (hlam' : 0 ≤ lam')
    (hlam'_spec : (lam' = 0 ∧ E.Nonempty) ∨ (0 < lam' ∧ ENNReal.ofReal lam' < lowerDim E))
    (hlam'_le : lam' ≤ (lowerDim E).toReal)
    (ha' : (assouadDim E).toReal < alpha') (ha_top : assouadDim E < ⊤) :
    ENNReal.ofReal (banajiRutarBound lam' alpha' θ 1 (lowerBoxDim E).toReal) ≤
      lowerIntermediateDim θ E := by
  rw [lowerIntermediateDim_of_pos hθ.1]
  refine le_iInf₂ fun s hs ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal
    (banajiRutarBound_le_of_hasLowerIntermediateScaling
      hE hθ hlam' hlam'_spec hlam'_le ha' ha_top hs)

private lemma banajiRutarBound_le_upperIntermediateDim_of_approx {X : Type*} [MetricSpace X]
    {E : Set X} {lam' alpha' θ : ℝ} (hE : Bornology.IsBounded E)
    (hθ : θ ∈ Ioo 0 1) (hlam' : 0 ≤ lam')
    (hlam'_spec : (lam' = 0 ∧ E.Nonempty) ∨ (0 < lam' ∧ ENNReal.ofReal lam' < lowerDim E))
    (hlam'_le : lam' ≤ (lowerDim E).toReal)
    (ha' : (assouadDim E).toReal < alpha') (ha_top : assouadDim E < ⊤) :
    ENNReal.ofReal (banajiRutarBound lam' alpha' θ 1 (upperBoxDim E).toReal) ≤
      upperIntermediateDim θ E := by
  rw [upperIntermediateDim_of_pos hθ.1]
  refine le_iInf₂ fun s hs ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal
    (banajiRutarBound_le_of_hasUpperIntermediateScaling
      hE hθ hlam' hlam'_spec hlam'_le ha' ha_top hs)

private lemma tendsto_banajiRutarBound_alpha {lam alpha θ y : ℝ} (hla : lam < alpha)
    (hθ : 0 < θ) (hy : y ∈ Icc lam alpha) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (banajiRutarBound lam (alpha + 1 / ((n : ℝ) + 1)) θ 1 y))
      atTop (𝓝 (ENNReal.ofReal (banajiRutarBound lam alpha θ 1 y))) := by
  have hd := banajiRutarBound_den_pos hla hθ zero_lt_one hy
  have hcont : ContinuousAt (fun a : ℝ ↦ banajiRutarBound lam a θ 1 y) alpha := by
    simp only [banajiRutarBound_def]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hd.ne'
  have htend_a : Tendsto (fun n : ℕ ↦ alpha + 1 / ((n : ℝ) + 1)) atTop (𝓝 alpha) := by
    simpa [one_div] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact (ENNReal.continuous_ofReal.tendsto _).comp (hcont.tendsto.comp htend_a)

private lemma tendsto_banajiRutarBound_lam {lam alpha θ y : ℝ}
    (hla : lam < alpha) (hθ : 0 < θ) (hy : y ∈ Icc lam alpha) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (banajiRutarBound (lam * (1 - 1 / ((n : ℝ) + 2))) alpha θ 1 y))
      atTop (𝓝 (ENNReal.ofReal (banajiRutarBound lam alpha θ 1 y))) := by
  have hd := banajiRutarBound_den_pos hla hθ zero_lt_one hy
  have hcont : ContinuousAt (fun l : ℝ ↦ banajiRutarBound l alpha θ 1 y) lam := by
    simp only [banajiRutarBound_def]
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hd.ne'
  have htend_0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hcomp := tendsto_inv_atTop_zero.comp hshift
    convert hcomp using 1
    ext n; simp [Nat.cast_add, Nat.cast_one]; ring
  have htend_l : Tendsto (fun n : ℕ ↦ lam * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 lam) := by
    simpa [one_div] using
      (tendsto_const_nhds (x := lam)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub htend_0)
  exact (ENNReal.continuous_ofReal.tendsto _).comp (hcont.tendsto.comp htend_l)

private lemma tendsto_banajiRutarBound_symm_approx {θ y : ℝ} (hθ0 : 0 < θ) (hy0 : 0 < y) :
    Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (banajiRutarBound (y - y / ((n : ℝ) + 2)) (y + y / ((n : ℝ) + 2)) θ 1 y))
      atTop (𝓝 (ENNReal.ofReal y)) := by
  have h1θ : (1 : ℝ) + θ ≠ 0 := by linarith
  have heq : ∀ n : ℕ,
      banajiRutarBound (y - y / ((n : ℝ) + 2)) (y + y / ((n : ℝ) + 2)) θ 1 y =
        y - ((1 - θ) / (1 + θ)) * (y / ((n : ℝ) + 2)) := fun n ↦ by
    set d : ℝ := y / ((n : ℝ) + 2)
    have hd0 : d ≠ 0 := by positivity
    have hden_b : θ * (y - (y - d)) + 1 * ((y + d) - y) ≠ 0 := by
      have : θ * (y - (y - d)) + 1 * ((y + d) - y) = (1 + θ) * d := by ring
      rw [this]; exact mul_ne_zero h1θ hd0
    rw [banajiRutarBound_def, div_eq_iff hden_b]
    field_simp [h1θ]
    ring
  simp_rw [heq]
  have hshift : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have htend_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    have hcomp := tendsto_inv_atTop_zero.comp hshift
    convert hcomp using 1
    ext n; simp [Nat.cast_add, Nat.cast_one]; ring
  have htend_div : Tendsto (fun n : ℕ ↦ y / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := y)).mul htend_inv
  have htend_r : Tendsto (fun n : ℕ ↦ y - ((1 - θ) / (1 + θ)) * (y / ((n : ℝ) + 2)))
      atTop (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).sub
      ((tendsto_const_nhds (x := (1 - θ) / (1 + θ))).mul htend_div)
  exact (ENNReal.continuous_ofReal.tendsto y).comp htend_r

/-- **Banaji--Rutar Lower Bound for Lower $\theta$-Intermediate Dimension**: For any bounded subset
$E \subseteq X$ of a metric space with $\dim_{\mathrm{L}}(E) < \dim_{\mathrm{A}}(E) < \infty$ and
any $\theta \in (0, 1]$,
$$\mathrm{banajiRutarBound}\bigl(\dim_{\mathrm{L}}(E), \dim_{\mathrm{A}}(E), \theta, 1,
    \underline{\dim}_{\mathrm{B}}(E)\bigr) \le \underline{\dim}_\theta(E).$$ -/
theorem banajiRutarBound_le_lowerIntermediateDim {X : Type*} [MetricSpace X]
    {E : Set X} {θ : ℝ} (hE : Bornology.IsBounded E)
    (hla : lowerDim E < assouadDim E) (ha_top : assouadDim E < ⊤)
    (hθ : θ ∈ Ioc 0 1) :
    ENNReal.ofReal
      (banajiRutarBound (lowerDim E).toReal (assouadDim E).toReal θ 1 (lowerBoxDim E).toReal) ≤
      lowerIntermediateDim θ E := by
  have hE_ne : E.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, lowerDim_empty, assouadDim_empty] at hla
    exact lt_irrefl 0 hla
  have hl_top : lowerDim E ≠ ⊤ := (hla.trans ha_top).ne
  have hlb_le_a : lowerBoxDim E ≤ assouadDim E :=
    (lowerBoxDim_le_upperBoxDim E).trans hE.upperBoxDim_le_assouadDim
  have hlb_top : lowerBoxDim E ≠ ⊤ := (hlb_le_a.trans_lt ha_top).ne
  set lam : ℝ := (lowerDim E).toReal
  set alpha : ℝ := (assouadDim E).toReal
  set y : ℝ := (lowerBoxDim E).toReal
  have hla_r : lam < alpha := ENNReal.toReal_strict_mono ha_top.ne hla
  have hy_Icc : y ∈ Icc lam alpha :=
    ⟨ENNReal.toReal_mono hlb_top (lowerDim_le_lowerBoxDim E),
      ENNReal.toReal_mono ha_top.ne hlb_le_a⟩
  rcases hθ.2.eq_or_lt with rfl | hθ1
  · rw [banajiRutarBound_self_scale one_ne_zero hla_r.ne y, lowerIntermediateDim_one]
    exact (ENNReal.ofReal_toReal hlb_top).le
  · have hθ_ioo : θ ∈ Ioo 0 1 := ⟨hθ.1, hθ1⟩
    have h_approx : ∀ {lam' : ℝ}, 0 ≤ lam' →
        ((lam' = 0 ∧ E.Nonempty) ∨ (0 < lam' ∧ ENNReal.ofReal lam' < lowerDim E)) →
        lam' ≤ lam →
        ENNReal.ofReal (banajiRutarBound lam' alpha θ 1 y) ≤ lowerIntermediateDim θ E := by
      intro lam' hlam' hspec hle
      refine le_of_tendsto_of_tendsto
        (tendsto_banajiRutarBound_alpha (hle.trans_lt hla_r) hθ.1 ⟨hle.trans hy_Icc.1, hy_Icc.2⟩)
        tendsto_const_nhds (Eventually.of_forall fun n ↦ ?_)
      have ha_lt : alpha < alpha + 1 / ((n : ℝ) + 1) := by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      exact banajiRutarBound_le_lowerIntermediateDim_of_approx
        hE hθ_ioo hlam' hspec hle ha_lt ha_top
    rcases (zero_le : 0 ≤ lowerDim E).eq_or_lt with hl0 | hl_pos
    · have hlam0 : lam = 0 := by simp [lam, ← hl0]
      rw [hlam0]
      exact h_approx le_rfl (Or.inl ⟨rfl, hE_ne⟩) hlam0.ge
    · have hlam_pos : 0 < lam := ENNReal.toReal_pos hl_pos.ne' hl_top
      refine le_of_tendsto_of_tendsto
        (tendsto_banajiRutarBound_lam hla_r hθ.1 hy_Icc)
        tendsto_const_nhds (Eventually.of_forall fun n ↦ ?_)
      have hsub_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        have h1 : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
      have hsub_lt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
      let lam' : ℝ := lam * (1 - 1 / ((n : ℝ) + 2))
      have hlam'_pos : 0 < lam' := mul_pos hlam_pos hsub_pos
      have hlam'_lt : lam' < lam := mul_lt_of_lt_one_right hlam_pos hsub_lt1
      have hlam'_enn : ENNReal.ofReal lam' < lowerDim E := by
        rw [← ENNReal.ofReal_toReal hl_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hlam_pos).mpr hlam'_lt
      exact h_approx hlam'_pos.le (Or.inr ⟨hlam'_pos, hlam'_enn⟩) hlam'_lt.le

/-- **Banaji--Rutar Lower Bound for Upper $\theta$-Intermediate Dimension**: For any bounded subset
$E \subseteq X$ of a metric space with $\dim_{\mathrm{L}}(E) < \dim_{\mathrm{A}}(E) < \infty$ and
any $\theta \in (0, 1]$,
$$\mathrm{banajiRutarBound}\bigl(\dim_{\mathrm{L}}(E), \dim_{\mathrm{A}}(E), \theta, 1,
    \overline{\dim}_{\mathrm{B}}(E)\bigr) \le \overline{\dim}_\theta(E).$$ -/
theorem banajiRutarBound_le_upperIntermediateDim {X : Type*} [MetricSpace X]
    {E : Set X} {θ : ℝ} (hE : Bornology.IsBounded E)
    (hla : lowerDim E < assouadDim E) (ha_top : assouadDim E < ⊤)
    (hθ : θ ∈ Ioc 0 1) :
    ENNReal.ofReal
      (banajiRutarBound (lowerDim E).toReal (assouadDim E).toReal θ 1 (upperBoxDim E).toReal) ≤
      upperIntermediateDim θ E := by
  have hE_ne : E.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty.mp hempty, lowerDim_empty, assouadDim_empty] at hla
    exact lt_irrefl 0 hla
  have hl_top : lowerDim E ≠ ⊤ := (hla.trans ha_top).ne
  have hub_le_a : upperBoxDim E ≤ assouadDim E := hE.upperBoxDim_le_assouadDim
  have hub_top : upperBoxDim E ≠ ⊤ := (hub_le_a.trans_lt ha_top).ne
  set lam : ℝ := (lowerDim E).toReal
  set alpha : ℝ := (assouadDim E).toReal
  set y : ℝ := (upperBoxDim E).toReal
  have hla_r : lam < alpha := ENNReal.toReal_strict_mono ha_top.ne hla
  have hy_Icc : y ∈ Icc lam alpha :=
    ⟨ENNReal.toReal_mono hub_top ((lowerDim_le_lowerBoxDim E).trans (lowerBoxDim_le_upperBoxDim E)),
      ENNReal.toReal_mono ha_top.ne hub_le_a⟩
  rcases hθ.2.eq_or_lt with rfl | hθ1
  · rw [banajiRutarBound_self_scale one_ne_zero hla_r.ne y, upperIntermediateDim_one]
    exact (ENNReal.ofReal_toReal hub_top).le
  · have hθ_ioo : θ ∈ Ioo 0 1 := ⟨hθ.1, hθ1⟩
    have h_approx : ∀ {lam' : ℝ}, 0 ≤ lam' →
        ((lam' = 0 ∧ E.Nonempty) ∨ (0 < lam' ∧ ENNReal.ofReal lam' < lowerDim E)) →
        lam' ≤ lam →
        ENNReal.ofReal (banajiRutarBound lam' alpha θ 1 y) ≤ upperIntermediateDim θ E := by
      intro lam' hlam' hspec hle
      refine le_of_tendsto_of_tendsto
        (tendsto_banajiRutarBound_alpha (hle.trans_lt hla_r) hθ.1 ⟨hle.trans hy_Icc.1, hy_Icc.2⟩)
        tendsto_const_nhds (Eventually.of_forall fun n ↦ ?_)
      have ha_lt : alpha < alpha + 1 / ((n : ℝ) + 1) := by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      exact banajiRutarBound_le_upperIntermediateDim_of_approx
        hE hθ_ioo hlam' hspec hle ha_lt ha_top
    rcases (zero_le : 0 ≤ lowerDim E).eq_or_lt with hl0 | hl_pos
    · have hlam0 : lam = 0 := by simp [lam, ← hl0]
      rw [hlam0]
      exact h_approx le_rfl (Or.inl ⟨rfl, hE_ne⟩) hlam0.ge
    · have hlam_pos : 0 < lam := ENNReal.toReal_pos hl_pos.ne' hl_top
      refine le_of_tendsto_of_tendsto
        (tendsto_banajiRutarBound_lam hla_r hθ.1 hy_Icc)
        tendsto_const_nhds (Eventually.of_forall fun n ↦ ?_)
      have hsub_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        have h1 : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
      have hsub_lt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
      let lam' : ℝ := lam * (1 - 1 / ((n : ℝ) + 2))
      have hlam'_pos : 0 < lam' := mul_pos hlam_pos hsub_pos
      have hlam'_lt : lam' < lam := mul_lt_of_lt_one_right hlam_pos hsub_lt1
      have hlam'_enn : ENNReal.ofReal lam' < lowerDim E := by
        rw [← ENNReal.ofReal_toReal hl_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hlam_pos).mpr hlam'_lt
      exact h_approx hlam'_pos.le (Or.inr ⟨hlam'_pos, hlam'_enn⟩) hlam'_lt.le

end MainBounds

/-! ### Specialization to Sets with $\dim_{\mathrm{A}}(E) \le 1$ -/

section AssouadLeOne

/-- Specialization of the Banaji--Rutar lower bound to nonempty bounded metric subsets
$E \subseteq X$ with $\dim_{\mathrm{A}}(E) \le 1$: for every $\theta \in [0, 1]$,
$$\frac{\theta \underline{\dim}_{\mathrm{B}}(E)}{1 - (1 - \theta)\underline{\dim}_{\mathrm{B}}(E)}
  \le \underline{\dim}_\theta(E).$$ -/
theorem div_one_sub_le_lowerIntermediateDim_of_assouadDim_le_one {X : Type*} [MetricSpace X]
    {E : Set X} {θ : ℝ} (hE_ne : E.Nonempty) (hE : Bornology.IsBounded E)
    (ha1 : assouadDim E ≤ 1) (hθ : θ ∈ Icc 0 1) :
    ENNReal.ofReal
      (θ * (lowerBoxDim E).toReal / (1 - (1 - θ) * (lowerBoxDim E).toReal)) ≤
      lowerIntermediateDim θ E := by
  rcases hθ.1.eq_or_lt with rfl | hθ0
  · simp
  · have ha_top : assouadDim E < ⊤ := ha1.trans_lt ENNReal.one_lt_top
    have hl_le_lb : lowerDim E ≤ lowerBoxDim E := lowerDim_le_lowerBoxDim E
    have hlb_le_a : lowerBoxDim E ≤ assouadDim E :=
      (lowerBoxDim_le_upperBoxDim E).trans hE.upperBoxDim_le_assouadDim
    have hlb_top : lowerBoxDim E ≠ ⊤ := (hlb_le_a.trans_lt ha_top).ne
    set y : ℝ := (lowerBoxDim E).toReal
    have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
    have hy1 : y ≤ 1 := by
      simpa [y] using ENNReal.toReal_mono ENNReal.one_ne_top (hlb_le_a.trans ha1)
    rcases (hl_le_lb.trans hlb_le_a).eq_or_lt with hla_eq | hla_lt
    · rcases hθ.2.eq_or_lt with rfl | hθ1
      · rw [lowerIntermediateDim_one]
        have hle_y : 1 * y / (1 - (1 - 1) * y) ≤ y := by simp
        exact (ENNReal.ofReal_le_ofReal hle_y).trans (ENNReal.ofReal_toReal hlb_top).le
      · have hy_le_dim : ENNReal.ofReal y ≤ lowerIntermediateDim θ E := by
          have hlb_eq_a : lowerBoxDim E = assouadDim E :=
            le_antisymm hlb_le_a (hla_eq ▸ hl_le_lb)
          have hl_eq_y : (lowerDim E).toReal = y :=
            congrArg ENNReal.toReal (hla_eq.trans hlb_eq_a.symm)
          have ha_eq_y : (assouadDim E).toReal = y :=
            congrArg ENNReal.toReal hlb_eq_a.symm
          rcases hy0.eq_or_lt with hy_eq0 | hy_pos
          · have h0 := banajiRutarBound_le_lowerIntermediateDim_of_approx hE ⟨hθ0, hθ1⟩
              le_rfl (Or.inl ⟨rfl, hE_ne⟩) (by linarith [hl_eq_y, hy_eq0])
              (by linarith [ha_eq_y, hy_eq0] : (assouadDim E).toReal < 1) ha_top
            have hlb0 : (lowerBoxDim E).toReal = 0 := hy_eq0.symm
            rw [hlb0, banajiRutarBound_eval_left one_ne_zero zero_ne_one] at h0
            rwa [← hy_eq0]
          · have hl_ofReal : lowerDim E = ENNReal.ofReal y := by
              rw [← hl_eq_y, ENNReal.ofReal_toReal (hla_eq ▸ ha_top.ne)]
            have hseq : ∀ n : ℕ,
                ENNReal.ofReal
                  (banajiRutarBound (y - y / ((n : ℝ) + 2)) (y + y / ((n : ℝ) + 2)) θ 1 y) ≤
                  lowerIntermediateDim θ E := fun n ↦ by
              have hdiv_pos : 0 < y / ((n : ℝ) + 2) := by positivity
              have hdiv_lt : y / ((n : ℝ) + 2) < y := div_lt_self hy_pos (by linarith)
              have hlam'_enn : ENNReal.ofReal (y - y / ((n : ℝ) + 2)) < lowerDim E := by
                rw [hl_ofReal]
                exact (ENNReal.ofReal_lt_ofReal_iff hy_pos).mpr (by linarith)
              exact banajiRutarBound_le_lowerIntermediateDim_of_approx hE ⟨hθ0, hθ1⟩ (by linarith)
                (Or.inr ⟨by linarith, hlam'_enn⟩)
                (by linarith [hl_eq_y]) (by linarith [ha_eq_y]) ha_top
            exact le_of_tendsto_of_tendsto (tendsto_banajiRutarBound_symm_approx hθ0 hy_pos)
              tendsto_const_nhds (Eventually.of_forall hseq)
        exact (ENNReal.ofReal_le_ofReal (div_one_sub_le_self hθ0 hθ.2 ⟨hy0, hy1⟩)).trans hy_le_dim
    · set lam : ℝ := (lowerDim E).toReal
      set alpha : ℝ := (assouadDim E).toReal
      have hla_r : lam < alpha := ENNReal.toReal_strict_mono ha_top.ne hla_lt
      have halpha_pos : 0 < alpha := ENNReal.toReal_nonneg.trans_lt hla_r
      have halpha1 : alpha ≤ 1 := by simpa [alpha] using ENNReal.toReal_mono ENNReal.one_ne_top ha1
      have hy_Icc : y ∈ Icc lam alpha :=
        ⟨ENNReal.toReal_mono hlb_top hl_le_lb, ENNReal.toReal_mono ha_top.ne hlb_le_a⟩
      have h0_le : banajiRutarBound 0 1 θ 1 y ≤ banajiRutarBound lam alpha θ 1 y :=
        (banajiRutarBound_anti_alpha halpha_pos halpha1 hθ0 hθ.2 ⟨hy0, hy_Icc.2⟩).trans
          (banajiRutarBound_mono_lam ENNReal.toReal_nonneg hla_r hθ0 hθ.2 hy_Icc)
      rw [banajiRutarBound_zero_one_eq] at h0_le
      exact (ENNReal.ofReal_le_ofReal h0_le).trans
        (banajiRutarBound_le_lowerIntermediateDim hE hla_lt ha_top ⟨hθ0, hθ.2⟩)

/-- Specialization of the Banaji--Rutar lower bound to nonempty bounded metric subsets
$E \subseteq X$ with $\dim_{\mathrm{A}}(E) \le 1$: for every $\theta \in [0, 1]$,
$$\frac{\theta \overline{\dim}_{\mathrm{B}}(E)}{1 - (1 - \theta)\overline{\dim}_{\mathrm{B}}(E)}
  \le \overline{\dim}_\theta(E).$$ -/
theorem div_one_sub_le_upperIntermediateDim_of_assouadDim_le_one {X : Type*} [MetricSpace X]
    {E : Set X} {θ : ℝ} (hE_ne : E.Nonempty) (hE : Bornology.IsBounded E)
    (ha1 : assouadDim E ≤ 1) (hθ : θ ∈ Icc 0 1) :
    ENNReal.ofReal
      (θ * (upperBoxDim E).toReal / (1 - (1 - θ) * (upperBoxDim E).toReal)) ≤
      upperIntermediateDim θ E := by
  rcases hθ.1.eq_or_lt with rfl | hθ0
  · simp
  · have ha_top : assouadDim E < ⊤ := ha1.trans_lt ENNReal.one_lt_top
    have hl_le_ub : lowerDim E ≤ upperBoxDim E :=
      (lowerDim_le_lowerBoxDim E).trans (lowerBoxDim_le_upperBoxDim E)
    have hub_le_a : upperBoxDim E ≤ assouadDim E := hE.upperBoxDim_le_assouadDim
    have hub_top : upperBoxDim E ≠ ⊤ := (hub_le_a.trans_lt ha_top).ne
    set y : ℝ := (upperBoxDim E).toReal
    have hy0 : 0 ≤ y := ENNReal.toReal_nonneg
    have hy1 : y ≤ 1 := by
      simpa [y] using ENNReal.toReal_mono ENNReal.one_ne_top (hub_le_a.trans ha1)
    rcases (hl_le_ub.trans hub_le_a).eq_or_lt with hla_eq | hla_lt
    · rcases hθ.2.eq_or_lt with rfl | hθ1
      · rw [upperIntermediateDim_one]
        have hle_y : 1 * y / (1 - (1 - 1) * y) ≤ y := by simp
        exact (ENNReal.ofReal_le_ofReal hle_y).trans (ENNReal.ofReal_toReal hub_top).le
      · have hy_le_dim : ENNReal.ofReal y ≤ upperIntermediateDim θ E := by
          have hub_eq_a : upperBoxDim E = assouadDim E :=
            le_antisymm hub_le_a (hla_eq ▸ hl_le_ub)
          have hl_eq_y : (lowerDim E).toReal = y :=
            congrArg ENNReal.toReal (hla_eq.trans hub_eq_a.symm)
          have ha_eq_y : (assouadDim E).toReal = y :=
            congrArg ENNReal.toReal hub_eq_a.symm
          rcases hy0.eq_or_lt with hy_eq0 | hy_pos
          · have h0 := banajiRutarBound_le_upperIntermediateDim_of_approx hE ⟨hθ0, hθ1⟩
              le_rfl (Or.inl ⟨rfl, hE_ne⟩) (by linarith [hl_eq_y, hy_eq0])
              (by linarith [ha_eq_y, hy_eq0] : (assouadDim E).toReal < 1) ha_top
            have hub0 : (upperBoxDim E).toReal = 0 := hy_eq0.symm
            rw [hub0, banajiRutarBound_eval_left one_ne_zero zero_ne_one] at h0
            rwa [← hy_eq0]
          · have hl_ofReal : lowerDim E = ENNReal.ofReal y := by
              rw [← hl_eq_y, ENNReal.ofReal_toReal (hla_eq ▸ ha_top.ne)]
            have hseq : ∀ n : ℕ,
                ENNReal.ofReal
                  (banajiRutarBound (y - y / ((n : ℝ) + 2)) (y + y / ((n : ℝ) + 2)) θ 1 y) ≤
                  upperIntermediateDim θ E := fun n ↦ by
              have hdiv_pos : 0 < y / ((n : ℝ) + 2) := by positivity
              have hdiv_lt : y / ((n : ℝ) + 2) < y := div_lt_self hy_pos (by linarith)
              have hlam'_enn : ENNReal.ofReal (y - y / ((n : ℝ) + 2)) < lowerDim E := by
                rw [hl_ofReal]
                exact (ENNReal.ofReal_lt_ofReal_iff hy_pos).mpr (by linarith)
              exact banajiRutarBound_le_upperIntermediateDim_of_approx hE ⟨hθ0, hθ1⟩ (by linarith)
                (Or.inr ⟨by linarith, hlam'_enn⟩)
                (by linarith [hl_eq_y]) (by linarith [ha_eq_y]) ha_top
            exact le_of_tendsto_of_tendsto (tendsto_banajiRutarBound_symm_approx hθ0 hy_pos)
              tendsto_const_nhds (Eventually.of_forall hseq)
        exact (ENNReal.ofReal_le_ofReal (div_one_sub_le_self hθ0 hθ.2 ⟨hy0, hy1⟩)).trans hy_le_dim
    · set lam : ℝ := (lowerDim E).toReal
      set alpha : ℝ := (assouadDim E).toReal
      have hla_r : lam < alpha := ENNReal.toReal_strict_mono ha_top.ne hla_lt
      have halpha_pos : 0 < alpha := ENNReal.toReal_nonneg.trans_lt hla_r
      have halpha1 : alpha ≤ 1 := by simpa [alpha] using ENNReal.toReal_mono ENNReal.one_ne_top ha1
      have hy_Icc : y ∈ Icc lam alpha :=
        ⟨ENNReal.toReal_mono hub_top hl_le_ub, ENNReal.toReal_mono ha_top.ne hub_le_a⟩
      have h0_le : banajiRutarBound 0 1 θ 1 y ≤ banajiRutarBound lam alpha θ 1 y :=
        (banajiRutarBound_anti_alpha halpha_pos halpha1 hθ0 hθ.2 ⟨hy0, hy_Icc.2⟩).trans
          (banajiRutarBound_mono_lam ENNReal.toReal_nonneg hla_r hθ0 hθ.2 hy_Icc)
      rw [banajiRutarBound_zero_one_eq] at h0_le
      exact (ENNReal.ofReal_le_ofReal h0_le).trans
        (banajiRutarBound_le_upperIntermediateDim hE hla_lt ha_top ⟨hθ0, hθ.2⟩)

end AssouadLeOne

end Metric

end
