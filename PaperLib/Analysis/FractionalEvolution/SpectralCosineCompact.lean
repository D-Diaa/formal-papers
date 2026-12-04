/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FractionalEvolution.FractionalVolterra
public import PaperLib.Analysis.FractionalEvolution.MittagLefflerCosine

/-!
# Spectral Multipliers, Boundedness, and Compactness for Fractional Cosine Families

Develops global operator-norm boundedness, spectral multiplier representations for the associated
sine and Riemann–Liouville operator families $S_q(\theta)$ and $P_q(\theta)$, operator-norm
continuity on $(0, \infty)$, operator compactness for $\theta > 0$ under cofinite eigenvalue
divergence $\mu_i \to \infty$, boundary non-compactness at $\theta = 0$ in infinite dimensions,
and a concrete realization on $\ell^2(\mathbb{N}, \mathbb{R})$.

## Main declarations

- `HilbertBasis.exists_isUniformlyBounded_all`,
  `HilbertBasis.isExponentiallyBounded_fractionalCosineFamily`,
  `HilbertBasis.isUniformlyBoundedOn_fractionalCosineFamily`,
  `HilbertBasis.exists_isUniformlyBoundedOn_fractionalCosineFamily`: global and compact-interval
  uniform operator-norm boundedness for `fractionalCosineFamily`.
- `HilbertBasis.bdd_sinOp_symbol`, `HilbertBasis.bdd_rlOp_symbol`,
  `HilbertBasis.repr_sinOp_apply`, `HilbertBasis.hasSum_sinOp_apply`, `HilbertBasis.sinOp_basis`,
  `HilbertBasis.sinOp_eq_spectralMultiplier`, `HilbertBasis.repr_rlOp_apply`,
  `HilbertBasis.hasSum_rlOp_apply`, `HilbertBasis.rlOp_basis`,
  `HilbertBasis.rlOp_eq_spectralMultiplier`: spectral multiplier formulas for $S_q(\theta)$ and
  $P_q(\theta)$.
- `HilbertBasis.isCompactOperator_cosOp_of_pos`, `HilbertBasis.continuousOn_cosOp_Ioi`,
  `HilbertBasis.continuousOn_cosOp_Ioc`, `HilbertBasis.isCompactOperator_sinOp`,
  `HilbertBasis.isCompactOperator_rlOp`, `HilbertBasis.not_isCompactOperator_cosOp_zero`,
  `HilbertBasis.exists_compact_fractionalCosineFamily_l2Nat`: operator-norm continuity on
  $(0, \infty)$, compactness for $\theta > 0$, boundary non-compactness at $\theta = 0$ in
  infinite dimensions, and concrete $\ell^2(\mathbb{N}, \mathbb{R})$ realization.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace lp Topology

namespace HilbertBasis

section CompactnessAndMultipliers

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H)

private lemma isCompactOperator_spectralMultiplier {f : ι → ℝ} (hf : ∃ C, ∀ i, |f i| ≤ C)
    (htend : Tendsto (fun i ↦ |f i|) cofinite (𝓝 0)) :
    IsCompactOperator (b.spectralMultiplier f hf) := by
  let d : ℓ^∞(ι, ℝ) := ⟨f, memℓp_infty ⟨hf.choose, by
    rintro _ ⟨i, rfl⟩; simpa [Real.norm_eq_abs] using hf.choose_spec i⟩⟩
  have hd : Tendsto (fun i ↦ ‖d i‖) cofinite (𝓝 0) := by
    simpa [d, Real.norm_eq_abs] using htend
  have hcomp : IsCompactOperator
      (b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((lp.diagonalCLM (p := 2) d).comp
          b.repr.toContinuousLinearEquiv.toContinuousLinearMap)) :=
    ((lp.isCompactOperator_diagonalCLM (p := 2) d hd).comp_clm
      b.repr.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
      b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcoe : ⇑(b.spectralMultiplier f hf) =
      ⇑(b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((lp.diagonalCLM (p := 2) d).comp
          b.repr.toContinuousLinearEquiv.toContinuousLinearMap)) :=
    funext (b.spectralMultiplier_def f hf)
  change IsCompactOperator ⇑(b.spectralMultiplier f hf)
  rwa [hcoe]

/-- Global uniform operator-norm bound across all $\theta \in \mathbb{R}$: there exists $M \ge 1$
such that $\|C_q(\theta)\| \le M$ for every $\theta \in \mathbb{R}$. -/
theorem exists_isUniformlyBounded_all (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    ∃ M ≥ 1, ∀ θ : ℝ, ‖(b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp θ‖ ≤ M := by
  obtain ⟨M, hM₁, hM_spec⟩ := exists_one_le_abs_mittagLeffler_neg_symbol hq₁ hq₂ hμ 1
  refine ⟨M, hM₁, fun θ ↦ ?_⟩
  rcases le_or_gt 0 θ with hθ | hneg
  · rw [b.cosOp_fractionalCosineFamily_of_nonneg q hq₁ hq₂ μ hμ hθ]
    exact b.norm_spectralMultiplier_le _ _ (zero_le_one.trans hM₁) fun i ↦ (hM_spec i hθ).2
  · rw [b.cosOp_fractionalCosineFamily_of_nonpos q hq₁ hq₂ μ hμ hneg.le]
    exact ContinuousLinearMap.norm_id_le.trans hM₁

/-- Every spectral fractional cosine family ($1 < q < 2$, $\mu_i \ge 0$) is exponentially bounded
(with growth exponent $\eta = 0$). -/
theorem isExponentiallyBounded_fractionalCosineFamily (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    (b.fractionalCosineFamily q hq₁ hq₂ μ hμ).IsExponentiallyBounded := by
  obtain ⟨M, hM₁, hM⟩ := b.exists_isUniformlyBounded_all q hq₁ hq₂ μ hμ
  exact ⟨M, hM₁, 0, le_rfl, fun θ _ ↦ by simpa using hM θ⟩

/-- If $|E_{q, 1}(-\xi)| \le M$ for all $\xi \ge 0$ with $M \ge 0$, then
`b.fractionalCosineFamily q hq₁ hq₂ μ hμ` is uniformly bounded by $M$ on $[0, a]$ for every
$a \in \mathbb{R}$. -/
theorem isUniformlyBoundedOn_fractionalCosineFamily (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ ⦃ξ : ℝ⦄, 0 ≤ ξ → |Real.mittagLeffler q 1 (-ξ)| ≤ M) (a : ℝ) :
    (b.fractionalCosineFamily q hq₁ hq₂ μ hμ).IsUniformlyBoundedOn a M := by
  intro θ hθ
  rw [b.cosOp_fractionalCosineFamily_of_nonneg q hq₁ hq₂ μ hμ hθ.1]
  exact b.norm_spectralMultiplier_le _ _ hM₀ fun i ↦ by
    simpa [neg_mul] using hM (mul_nonneg (hμ i) (Real.rpow_nonneg hθ.1 q))

/-- Uniform operator-norm bound on every compact interval $[0, a]$ with a single horizon-independent
constant $M \ge 1$. -/
theorem exists_isUniformlyBoundedOn_fractionalCosineFamily (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    ∃ M ≥ 1, ∀ a : ℝ, (b.fractionalCosineFamily q hq₁ hq₂ μ hμ).IsUniformlyBoundedOn a M := by
  obtain ⟨M, hM₁, hM⟩ := b.exists_isUniformlyBounded_all q hq₁ hq₂ μ hμ
  exact ⟨M, hM₁, fun _ θ _ ↦ hM θ⟩

/-- Under cofinite divergence $\mu_i \to \infty$, $C_q(\theta)$ is a compact operator on $H$ for
every $\theta > 0$. -/
theorem isCompactOperator_cosOp_of_pos (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hμ_tendsto : Tendsto μ cofinite atTop)
    {θ : ℝ} (hθ : 0 < θ) :
    IsCompactOperator ((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp θ) := by
  obtain ⟨C, _, hC_spec⟩ := exists_one_le_abs_mittagLeffler_neg_symbol hq₁ hq₂ hμ 1
  rw [b.cosOp_fractionalCosineFamily_of_nonneg q hq₁ hq₂ μ hμ hθ.le]
  refine b.isCompactOperator_spectralMultiplier _ ?_
  have hθq : 0 < θ ^ q := Real.rpow_pos_of_pos hθ q
  have hden : Tendsto (fun i ↦ 1 + μ i * θ ^ q) cofinite atTop :=
    tendsto_const_nhds.add_atTop (hμ_tendsto.atTop_mul_const hθq)
  have hmaj : Tendsto (fun i ↦ C / (1 + μ i * θ ^ q)) cofinite (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun i ↦ (hC_spec i hθ.le).1) hmaj

/-- Under cofinite divergence $\mu_i \to \infty$, $\theta \mapsto C_q(\theta)$ is continuous on
$(0, \infty)$ with respect to the uniform operator norm on $\mathcal{B}(H)$. -/
theorem continuousOn_cosOp_Ioi (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hμ_tendsto : Tendsto μ cofinite atTop) :
    ContinuousOn (b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp (Ioi 0) := by
  have hq₀ : 0 < q := zero_lt_one.trans hq₁
  obtain ⟨C, hC₁, hC_spec⟩ := exists_one_le_abs_mittagLeffler_neg_symbol hq₁ hq₂ hμ 1
  have hC_pos : 0 < C := zero_lt_one.trans_le hC₁
  let m : ℝ → ι → ℝ := fun θ i ↦ Real.mittagLeffler q 1 (-μ i * θ ^ q)
  intro θ₀ hθ₀
  rw [mem_Ioi] at hθ₀
  rw [continuousWithinAt_iff_continuousAt (Ioi_mem_nhds hθ₀), Metric.continuousAt_iff]
  intro ε hε
  let η : ℝ := ε / 2
  have hη : 0 < η := half_pos hε
  have hhalf_q : 0 < (θ₀ / 2) ^ q := Real.rpow_pos_of_pos (half_pos hθ₀) q
  have hmaj : Tendsto (fun i ↦ 2 * C / (1 + μ i * (θ₀ / 2) ^ q)) cofinite (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_const_nhds.add_atTop (hμ_tendsto.atTop_mul_const hhalf_q))
  let S : Set ι := {i : ι | ¬ 2 * C / (1 + μ i * (θ₀ / 2) ^ q) ≤ η}
  have hS_fin : S.Finite := eventually_cofinite.mp (hmaj.eventually (ge_mem_nhds hη))
  let _ : Finite S := hS_fin
  have hfin_ev : ∀ᶠ θ in 𝓝 θ₀, ∀ j : S, |m θ j.1 - m θ₀ j.1| ≤ η := by
    refine Filter.eventually_all.mpr fun j ↦ ?_
    have hc : ContinuousAt (fun θ : ℝ ↦ m θ j.1) θ₀ :=
      (Real.contDiff_mittagLeffler hq₀ 1).continuous.continuousAt.comp
        ((Real.continuousAt_rpow_const θ₀ q (Or.inl hθ₀.ne')).const_mul (-μ j.1))
    have hc_zero : Tendsto (fun θ : ℝ ↦ |m θ j.1 - m θ₀ j.1|) (𝓝 θ₀) (𝓝 0) := by
      simpa using ((hc.sub (continuousAt_const (y := m θ₀ j.1))).abs).tendsto
    exact hc_zero.eventually (ge_mem_nhds hη)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (Filter.inter_mem (Ioi_mem_nhds (half_lt_self hθ₀)) hfin_ev)
  refine ⟨δ, hδ_pos, fun {θ} hdist ↦ ?_⟩
  obtain ⟨hθ_gt, hθ_S⟩ := hδ hdist
  rw [mem_Ioi] at hθ_gt
  have hθ_nn : 0 ≤ θ := (half_pos hθ₀).le.trans hθ_gt.le
  rw [dist_eq_norm, b.cosOp_fractionalCosineFamily_of_nonneg q hq₁ hq₂ μ hμ hθ_nn,
    b.cosOp_fractionalCosineFamily_of_nonneg q hq₁ hq₂ μ hμ hθ₀.le, b.spectralMultiplier_sub]
  refine (b.norm_spectralMultiplier_le _ _ hη.le fun i ↦ ?_).trans_lt (half_lt_self hε)
  by_cases hi : i ∈ S
  · exact hθ_S ⟨i, hi⟩
  · have hle_η : 2 * C / (1 + μ i * (θ₀ / 2) ^ q) ≤ η := not_not.mp hi
    have hmon : ∀ ⦃t : ℝ⦄, θ₀ / 2 ≤ t →
        |m t i| ≤ C / (1 + μ i * (θ₀ / 2) ^ q) := fun {t} ht ↦ by
      have ht_nn : 0 ≤ t := (half_pos hθ₀).le.trans ht
      refine (hC_spec i ht_nn).1.trans (div_le_div_of_nonneg_left hC_pos.le
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hμ i) hhalf_q.le)) ?_)
      linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (half_pos hθ₀).le ht hq₀.le) (hμ i)]
    calc |m θ i - m θ₀ i| ≤ |m θ i| + |m θ₀ i| := abs_sub _ _
      _ ≤ C / (1 + μ i * (θ₀ / 2) ^ q) + C / (1 + μ i * (θ₀ / 2) ^ q) :=
          add_le_add (hmon hθ_gt.le) (hmon (half_lt_self hθ₀).le)
      _ = 2 * C / (1 + μ i * (θ₀ / 2) ^ q) := by ring
      _ ≤ η := hle_η

/-- Under cofinite divergence $\mu_i \to \infty$, $\theta \mapsto C_q(\theta)$ is continuous in
operator norm on $(0, a]$ for every $a \in \mathbb{R}$. -/
theorem continuousOn_cosOp_Ioc (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hμ_tendsto : Tendsto μ cofinite atTop) (a : ℝ) :
    ContinuousOn (b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp (Ioc 0 a) :=
  (b.continuousOn_cosOp_Ioi q hq₁ hq₂ μ hμ hμ_tendsto).mono Ioc_subset_Ioi_self

/-- Whenever the index type $\iota$ is infinite, the initial operator $C_q(0) = I$ is not compact on
$H$. -/
theorem not_isCompactOperator_cosOp_zero [Infinite ι] (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    ¬ IsCompactOperator ((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp 0) := by
  intro hcomp
  change IsCompactOperator
    (((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp 0) : H →ₗ[ℝ] H) at hcomp
  obtain ⟨K, hK_comp, hK_sub⟩ := hcomp.image_closedBall_subset_compact 1
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hK_comp.totallyBounded (1 / 2)
    (by norm_num)
  have hmem : ∀ i : ι, ∃ z ∈ t, b i ∈ ball z (1 / 2) := fun i ↦ by
    have hbi : b i ∈ K := by
      have himg : ((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp 0 : H →ₗ[ℝ] H) (b i) ∈
          ((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp 0 : H →ₗ[ℝ] H) ''
            closedBall (0 : H) 1 :=
        mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (b.orthonormal.1 i).le)
      have hid : ((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).cosOp 0 : H →ₗ[ℝ] H) (b i) = b i := by
        simp
      exact hK_sub (hid ▸ himg)
    obtain ⟨z, hzt, hzb⟩ := mem_iUnion₂.mp (ht_cov hbi)
    exact ⟨z, hzt, hzb⟩
  choose center hcenter_mem hcenter_ball using hmem
  let _ : Finite t := ht_fin
  obtain ⟨i, j, hij, heq_c⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ι ↦ (⟨center k, hcenter_mem k⟩ : t))
  have hdist_lt : ‖b i - b j‖ < 1 := by
    rw [← dist_eq_norm]
    have h1 : dist (b i) (center i) < 1 / 2 := mem_ball.mp (hcenter_ball i)
    have h2 : dist (b j) (center i) < 1 / 2 := by
      have hc : center j = center i := congrArg Subtype.val heq_c.symm
      simpa [hc] using mem_ball.mp (hcenter_ball j)
    linarith [dist_triangle_right (b i) (b j) (center i)]
  have hsq_eq : ‖b i - b j‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
    norm_num
  have hsq_lt : ‖b i - b j‖ ^ 2 < 1 ^ 2 :=
    pow_lt_pow_left₀ hdist_lt (norm_nonneg _) two_ne_zero
  linarith

end CompactnessAndMultipliers

/-! ### Spectral Multiplier Formulas and Compactness for `sinOp` and `rlOp` -/

section SineAndRL

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (b : HilbertBasis ι ℝ H)

/-- Uniform boundedness of the sine symbol $i \mapsto \theta E_{q, 2}(-\mu_i \theta^q)$ across
$\iota$ for $\theta \ge 0$, $1 < q < 2$, and $\mu_i \ge 0$. -/
theorem bdd_sinOp_symbol {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ C, ∀ i : ι, |θ * Real.mittagLeffler q 2 (-μ i * θ ^ q)| ≤ C := by
  obtain ⟨C, _, hC⟩ := exists_one_le_abs_mittagLeffler_neg_symbol hq₁ hq₂ hμ 2
  exact ⟨|θ| * C, fun i ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC i hθ).2 (abs_nonneg θ)⟩

/-- Uniform boundedness of the Riemann–Liouville symbol
$i \mapsto \theta^{q - 1} E_{q, q}(-\mu_i \theta^q)$ across $\iota$ for $\theta \ge 0$,
$1 < q < 2$, and $\mu_i \ge 0$. -/
theorem bdd_rlOp_symbol {q : ℝ} (hq₁ : 1 < q) (hq₂ : q < 2)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ C, ∀ i : ι, |θ ^ (q - 1) * Real.mittagLeffler q q (-μ i * θ ^ q)| ≤ C := by
  obtain ⟨C, _, hC⟩ := exists_one_le_abs_mittagLeffler_neg_symbol hq₁ hq₂ hμ q
  exact ⟨|θ ^ (q - 1)| * C, fun i ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hC i hθ).2 (abs_nonneg _)⟩

/-- Coordinate evaluation of $S_q(\theta) x$ ($\theta \ge 0$):
$\langle e_i, S_q(\theta) x \rangle = \theta E_{q, 2}(-\mu_i \theta^q) \langle e_i, x \rangle$. -/
theorem repr_sinOp_apply (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : 0 ≤ θ) (x : H) (i : ι) :
    b.repr ((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).sinOp θ x) i =
      θ * Real.mittagLeffler q 2 (-μ i * θ ^ q) * b.repr x i := by
  set C := b.fractionalCosineFamily q hq₁ hq₂ μ hμ
  have hint : IntegrableOn (fun ν ↦ C.cosOp ν x) (Ioo 0 θ) :=
    (C.continuousOn_cosOp_orbit_Icc θ x).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [C.sinOp_apply, b.repr_setIntegral_apply hint i, ← riemannLiouvilleIntegral_one]
  have hcongr : riemannLiouvilleIntegral 1 0 (fun ν ↦ b.repr (C.cosOp ν x) i) θ =
      b.repr x i * riemannLiouvilleIntegral 1 0
        (fun ν ↦ Real.mittagLeffler q 1 (-μ i * ν ^ q)) θ := by
    have h1 : riemannLiouvilleIntegral 1 0 (fun ν ↦ b.repr (C.cosOp ν x) i) θ =
        riemannLiouvilleIntegral 1 0
          ((b.repr x i) • fun ν ↦ Real.mittagLeffler q 1 (-μ i * ν ^ q)) θ :=
      riemannLiouvilleIntegral_congr fun ν hν ↦ by
        rw [b.repr_cosOp_apply q hq₁ hq₂ μ hμ hν.1.le, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h1, riemannLiouvilleIntegral_const_smul, smul_eq_mul]
  rw [hcongr, Real.riemannLiouvilleIntegral_mittagLeffler_one (zero_lt_one.trans hq₁)
    zero_lt_one (-μ i) hθ, Real.rpow_one, one_add_one_eq_two]
  ring

/-- Spectral multiplier identity for $S_q(\theta)$ ($\theta \ge 0$). -/
theorem sinOp_eq_spectralMultiplier (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : 0 ≤ θ)
    (hf : ∃ C, ∀ i : ι, |θ * Real.mittagLeffler q 2 (-μ i * θ ^ q)| ≤ C :=
      bdd_sinOp_symbol hq₁ hq₂ hμ hθ) :
    (b.fractionalCosineFamily q hq₁ hq₂ μ hμ).sinOp θ =
      b.spectralMultiplier (fun i ↦ θ * Real.mittagLeffler q 2 (-μ i * θ ^ q)) hf := by
  ext x; apply b.repr.injective; ext i
  rw [b.repr_sinOp_apply q hq₁ hq₂ μ hμ hθ, b.repr_spectralMultiplier]

/-- Unconditional orthogonal series expansion of $S_q(\theta) x$ ($\theta \ge 0$):
$S_q(\theta) x = \sum_{i \in \iota} \theta E_{q, 2}(-\mu_i \theta^q) \langle e_i, x \rangle e_i$.
-/
theorem hasSum_sinOp_apply (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : 0 ≤ θ) (x : H) :
    HasSum (fun i ↦ (θ * Real.mittagLeffler q 2 (-μ i * θ ^ q) * b.repr x i) • b i)
      ((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).sinOp θ x) :=
  (b.hasSum_repr ((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).sinOp θ x)).congr_fun fun i ↦ by
    rw [b.repr_sinOp_apply q hq₁ hq₂ μ hμ hθ]

/-- Action of $S_q(\theta)$ ($\theta \ge 0$) on basis vectors:
$S_q(\theta) e_i = \theta E_{q, 2}(-\mu_i \theta^q) e_i$. -/
theorem sinOp_basis (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : 0 ≤ θ) (i : ι) :
    (b.fractionalCosineFamily q hq₁ hq₂ μ hμ).sinOp θ (b i) =
      (θ * Real.mittagLeffler q 2 (-μ i * θ ^ q)) • b i := by
  rw [b.sinOp_eq_spectralMultiplier q hq₁ hq₂ μ hμ hθ, b.spectralMultiplier_apply_basis]

/-- Coordinate evaluation of $P_q(\theta) x$ ($\theta \ge 0$):
$\langle e_i, P_q(\theta) x \rangle = \theta^{q - 1} E_{q, q}(-\mu_i \theta^q)
\langle e_i, x \rangle$. -/
theorem repr_rlOp_apply (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : 0 ≤ θ) (x : H) (i : ι) :
    b.repr ((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).rlOp θ x) i =
      θ ^ (q - 1) * Real.mittagLeffler q q (-μ i * θ ^ q) * b.repr x i := by
  set C := b.fractionalCosineFamily q hq₁ hq₂ μ hμ
  have hrl : RiemannLiouvilleIntegrable (q - 1) 0 (fun ν ↦ C.cosOp ν x) θ :=
    (C.continuousOn_cosOp_orbit_Icc θ x).riemannLiouvilleIntegrable (sub_pos.mpr hq₁)
  rw [C.rlOp_apply_of_gt_one hq₁, b.repr_riemannLiouvilleIntegral_apply hrl i]
  have hcongr : riemannLiouvilleIntegral (q - 1) 0 (fun ν ↦ b.repr (C.cosOp ν x) i) θ =
      b.repr x i * riemannLiouvilleIntegral (q - 1) 0
        (fun ν ↦ Real.mittagLeffler q 1 (-μ i * ν ^ q)) θ := by
    have h1 : riemannLiouvilleIntegral (q - 1) 0 (fun ν ↦ b.repr (C.cosOp ν x) i) θ =
        riemannLiouvilleIntegral (q - 1) 0
          ((b.repr x i) • fun ν ↦ Real.mittagLeffler q 1 (-μ i * ν ^ q)) θ :=
      riemannLiouvilleIntegral_congr fun ν hν ↦ by
        rw [b.repr_cosOp_apply q hq₁ hq₂ μ hμ hν.1.le, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h1, riemannLiouvilleIntegral_const_smul, smul_eq_mul]
  rw [hcongr, Real.riemannLiouvilleIntegral_mittagLeffler_one (zero_lt_one.trans hq₁)
    (sub_pos.mpr hq₁) (-μ i) hθ, sub_add_cancel]
  ring

/-- Spectral multiplier identity for $P_q(\theta)$ ($\theta \ge 0$). -/
theorem rlOp_eq_spectralMultiplier (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : 0 ≤ θ)
    (hf : ∃ C, ∀ i : ι, |θ ^ (q - 1) * Real.mittagLeffler q q (-μ i * θ ^ q)| ≤ C :=
      bdd_rlOp_symbol hq₁ hq₂ hμ hθ) :
    (b.fractionalCosineFamily q hq₁ hq₂ μ hμ).rlOp θ =
      b.spectralMultiplier (fun i ↦ θ ^ (q - 1) * Real.mittagLeffler q q (-μ i * θ ^ q)) hf := by
  ext x; apply b.repr.injective; ext i
  rw [b.repr_rlOp_apply q hq₁ hq₂ μ hμ hθ, b.repr_spectralMultiplier]

/-- Unconditional orthogonal series expansion of $P_q(\theta) x$ ($\theta \ge 0$):
$P_q(\theta) x = \sum_{i \in \iota} \theta^{q - 1} E_{q, q}(-\mu_i \theta^q)
\langle e_i, x \rangle e_i$. -/
theorem hasSum_rlOp_apply (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : 0 ≤ θ) (x : H) :
    HasSum (fun i ↦ (θ ^ (q - 1) * Real.mittagLeffler q q (-μ i * θ ^ q) * b.repr x i) • b i)
      ((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).rlOp θ x) :=
  (b.hasSum_repr ((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).rlOp θ x)).congr_fun fun i ↦ by
    rw [b.repr_rlOp_apply q hq₁ hq₂ μ hμ hθ]

/-- Action of $P_q(\theta)$ ($\theta \ge 0$) on basis vectors:
$P_q(\theta) e_i = \theta^{q - 1} E_{q, q}(-\mu_i \theta^q) e_i$. -/
theorem rlOp_basis (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) {θ : ℝ} (hθ : 0 ≤ θ) (i : ι) :
    (b.fractionalCosineFamily q hq₁ hq₂ μ hμ).rlOp θ (b i) =
      (θ ^ (q - 1) * Real.mittagLeffler q q (-μ i * θ ^ q)) • b i := by
  rw [b.rlOp_eq_spectralMultiplier q hq₁ hq₂ μ hμ hθ, b.spectralMultiplier_apply_basis]

/-- Under cofinite divergence $\mu_i \to \infty$, $S_q(\theta)$ is a compact operator on $H$ for
every $\theta \in \mathbb{R}$ (in particular for all $\theta \ge 0$). -/
theorem isCompactOperator_sinOp (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hμ_tendsto : Tendsto μ cofinite atTop) (θ : ℝ) :
    IsCompactOperator ((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).sinOp θ) := by
  rcases le_or_gt θ 0 with hle | hpos
  · rw [(b.fractionalCosineFamily q hq₁ hq₂ μ hμ).sinOp_of_nonpos hle]
    exact isCompactOperator_zero
  · exact (b.fractionalCosineFamily q hq₁ hq₂ μ hμ).isCompactOperator_sinOp
      (b.continuousOn_cosOp_Ioc q hq₁ hq₂ μ hμ hμ_tendsto θ)
      (fun t ht ↦ b.isCompactOperator_cosOp_of_pos q hq₁ hq₂ μ hμ hμ_tendsto ht.1)
      ⟨hpos.le, le_rfl⟩

/-- Under cofinite divergence $\mu_i \to \infty$, $P_q(\theta)$ is a compact operator on $H$ for
every $\theta \in \mathbb{R}$ (in particular for all $\theta \ge 0$). -/
theorem isCompactOperator_rlOp (q : ℝ) (hq₁ : 1 < q) (hq₂ : q < 2)
    (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hμ_tendsto : Tendsto μ cofinite atTop) (θ : ℝ) :
    IsCompactOperator ((b.fractionalCosineFamily q hq₁ hq₂ μ hμ).rlOp θ) := by
  rcases le_or_gt θ 0 with hle | hpos
  · rw [(b.fractionalCosineFamily q hq₁ hq₂ μ hμ).rlOp_of_nonpos hle]
    exact isCompactOperator_zero
  · exact (b.fractionalCosineFamily q hq₁ hq₂ μ hμ).isCompactOperator_rlOp
      (b.continuousOn_cosOp_Ioc q hq₁ hq₂ μ hμ hμ_tendsto θ)
      (fun t ht ↦ b.isCompactOperator_cosOp_of_pos q hq₁ hq₂ μ hμ hμ_tendsto ht.1)
      ⟨hpos.le, le_rfl⟩

end SineAndRL

/-! ### Concrete Infinite-Dimensional Witness on $\ell^2(\mathbb{N}, \mathbb{R})$ -/

/-- Concrete infinite-dimensional realization on $\ell^2(\mathbb{N}, \mathbb{R})$ at $q = 3 / 2$
with unbounded eigenvalues $\mu_n = n + 1$: `fractionalCosineFamily` yields an operator-norm
continuous family on $(0, \infty)$ whose cosine, sine, and Riemann–Liouville operators are compact
for all $\theta > 0$, whereas $C_{3/2}(0) = I$ is not compact. -/
theorem exists_compact_fractionalCosineFamily_l2Nat :
    ∃ (A : ℓ²(ℕ, ℝ) →ₗ.[ℝ] ℓ²(ℕ, ℝ))
      (C : FractionalEvolution.FractionalCosineFamily (3 / 2 : ℝ) A),
      Dense (A.domain : Set ℓ²(ℕ, ℝ)) ∧
      ContinuousOn C.cosOp (Ioi 0) ∧
      (∀ θ > 0, IsCompactOperator (C.cosOp θ)) ∧
      (∀ θ : ℝ, IsCompactOperator (C.sinOp θ)) ∧
      (∀ θ : ℝ, IsCompactOperator (C.rlOp θ)) ∧
      ¬ IsCompactOperator (C.cosOp 0) := by
  let b₀ : HilbertBasis ℕ ℝ ℓ²(ℕ, ℝ) := default
  let μ₀ : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hμ₀ : ∀ n : ℕ, 0 ≤ μ₀ n := fun n ↦ by positivity
  have hμ₀_tendsto : Tendsto μ₀ cofinite atTop := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hq₁ : (1 : ℝ) < 3 / 2 := by norm_num
  have hq₂ : (3 / 2 : ℝ) < 2 := by norm_num
  refine ⟨b₀.negSpectralGen μ₀, b₀.fractionalCosineFamily (3 / 2) hq₁ hq₂ μ₀ hμ₀,
    b₀.dense_negSpectralGen_domain μ₀,
    b₀.continuousOn_cosOp_Ioi (3 / 2) hq₁ hq₂ μ₀ hμ₀ hμ₀_tendsto,
    fun θ hθ ↦ b₀.isCompactOperator_cosOp_of_pos (3 / 2) hq₁ hq₂ μ₀ hμ₀ hμ₀_tendsto hθ,
    b₀.isCompactOperator_sinOp (3 / 2) hq₁ hq₂ μ₀ hμ₀ hμ₀_tendsto,
    b₀.isCompactOperator_rlOp (3 / 2) hq₁ hq₂ μ₀ hμ₀ hμ₀_tendsto,
    b₀.not_isCompactOperator_cosOp_zero (3 / 2) hq₁ hq₂ μ₀ hμ₀⟩

end HilbertBasis

end
