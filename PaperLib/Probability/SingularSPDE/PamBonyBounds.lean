module

public import PaperLib.Probability.SingularSPDE.PamHeatKernel

/-!
# Periodic Bony Paraproduct, Resonant Product, and Young Product Bounds on $\mathbb{T}^2$

standard Lean axioms Littlewood–Paley shell bounds and Bony calculus estimates on
$\mathbb{T}^2 = (\mathbb{R}/\mathbb{Z})^2$:

* Shell decomposition `torusParaShell` of $u \prec v$ with sharp dyadic spectral localization
  $k_0 - 3 \le j \le k_0 + 4$.
* Sharp $L^\infty$ left-argument paraproduct bound (`exists_paraproduct_rep_bound_const`),
  positive-regularity (`exists_paraproduct_pos_const`) and negative-regularity
  (`exists_paraproduct_neg_const`) paraproduct bounds, and little-Besov preservation
  (`memLittleTorusBesovHolder_torusParaproduct`).
* Resonant shell decomposition `torusResShell` of $u \circ v$ with localization $j \ge k_0 - 2$,
  modewise convergence `HasTorusResonantProduct`, $\mathcal{C}^{\alpha+\beta}$ bound
  (`exists_resonant_const`), and bilinearity.
* Young product bound `exists_young_product_const` in $\mathcal{C}^{\min(\alpha,\beta)}$ for all
  $\alpha + \beta > 0$, bilinearity, identification with pointwise multiplication of continuous
  representatives (`torusProduct_eq_ofFun_rep`), and finite-Fourier convolution formula
  (`torusProduct_val_of_finite_freq`).
-/

@[expose] public section

open Filter MeasureTheory Topology UnitAddTorus

namespace ProbabilityTheory

section BonyAlgebraHelpers

private lemma torusFreqVec_sub' (k₁ k₂ : Fin 2 → ℤ) :
    torusFreqVec (k₁ - k₂) = torusFreqVec k₁ - torusFreqVec k₂ := by
  ext m; simp [torusFreqVec_apply]

private lemma torusFreqVec_add' (k₁ k₂ : Fin 2 → ℤ) :
    torusFreqVec (k₁ + k₂) = torusFreqVec k₁ + torusFreqVec k₂ := by
  ext m; simp [torusFreqVec_apply]

/-- Symmetry of block-product Fourier coefficients:
$\widehat{(\Delta_i u)(\Delta_j v)}(k) = \widehat{(\Delta_j v)(\Delta_i u)}(k)$. -/
theorem pamBlockMulHat_comm {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (i j : ℤ) (u v : TorusDistribution 2) (k : Fin 2 → ℤ) :
    torusBlockMulHat χ ϱ i j u v k = torusBlockMulHat χ ϱ j i v u k := by
  rw [torusBlockMulHat_eq_mFourierCoeff hLP, torusBlockMulHat_eq_mFourierCoeff hLP]
  congr 1; funext x; ring

theorem torusBlockMulHat_add_left (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : ℤ)
    (u₁ u₂ v : TorusDistribution 2) (k : Fin 2 → ℤ) :
    torusBlockMulHat χ ϱ i j (u₁ + u₂) v k =
      torusBlockMulHat χ ϱ i j u₁ v k + torusBlockMulHat χ ϱ i j u₂ v k := by
  simp only [torusBlockMulHat_def, Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem torusBlockMulHat_add_right (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : ℤ)
    (u v₁ v₂ : TorusDistribution 2) (k : Fin 2 → ℤ) :
    torusBlockMulHat χ ϱ i j u (v₁ + v₂) k =
      torusBlockMulHat χ ϱ i j u v₁ k + torusBlockMulHat χ ϱ i j u v₂ k := by
  simp only [torusBlockMulHat_def, Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem torusBlockMulHat_smul_left (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : ℤ) (c : ℂ)
    (u v : TorusDistribution 2) (k : Fin 2 → ℤ) :
    torusBlockMulHat χ ϱ i j (c • u) v k = c * torusBlockMulHat χ ϱ i j u v k := by
  simp only [torusBlockMulHat_def, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem torusBlockMulHat_smul_right (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) (i j : ℤ) (c : ℂ)
    (u v : TorusDistribution 2) (k : Fin 2 → ℤ) :
    torusBlockMulHat χ ϱ i j u (c • v) k = c * torusBlockMulHat χ ϱ i j u v k := by
  simp only [torusBlockMulHat_def, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem torusBlockMulDist_comm {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (i j : ℤ) (u v : TorusDistribution 2) :
    torusBlockMulDist χ ϱ i j u v = torusBlockMulDist χ ϱ j i v u := by
  ext k; simp only [torusBlockMulDist_val hLP, pamBlockMulHat_comm hLP]

theorem torusBlockMulDist_add_left {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (i j : ℤ) (u₁ u₂ v : TorusDistribution 2) :
    torusBlockMulDist χ ϱ i j (u₁ + u₂) v =
      torusBlockMulDist χ ϱ i j u₁ v + torusBlockMulDist χ ϱ i j u₂ v := by
  ext k; simp only [Submodule.coe_add, Pi.add_apply, torusBlockMulDist_val hLP,
    torusBlockMulHat_add_left]

theorem torusBlockMulDist_add_right {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (i j : ℤ) (u v₁ v₂ : TorusDistribution 2) :
    torusBlockMulDist χ ϱ i j u (v₁ + v₂) =
      torusBlockMulDist χ ϱ i j u v₁ + torusBlockMulDist χ ϱ i j u v₂ := by
  ext k; simp only [Submodule.coe_add, Pi.add_apply, torusBlockMulDist_val hLP,
    torusBlockMulHat_add_right]

theorem torusBlockMulDist_smul_left {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (i j : ℤ) (c : ℂ) (u v : TorusDistribution 2) :
    torusBlockMulDist χ ϱ i j (c • u) v = c • torusBlockMulDist χ ϱ i j u v := by
  ext k; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, torusBlockMulDist_val hLP,
    torusBlockMulHat_smul_left]

theorem torusBlockMulDist_smul_right {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (i j : ℤ) (c : ℂ) (u v : TorusDistribution 2) :
    torusBlockMulDist χ ϱ i j u (c • v) = c • torusBlockMulDist χ ϱ i j u v := by
  ext k; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, torusBlockMulDist_val hLP,
    torusBlockMulHat_smul_right]

end BonyAlgebraHelpers

section ParaproductBounds

/-- Dyadic shell $j \in \mathbb{N}$ of the Bony low-high paraproduct:
$(S_{j+1} u)(\Delta_{j+1} v) = \sum_{i=-1}^{j-1} (\Delta_i u)(\Delta_{j+1} v)$. -/
noncomputable def torusParaShell (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) (j : ℕ)
    (u v : TorusDistribution 2) : TorusDistribution 2 :=
  ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1), torusBlockMulDist χ ϱ i ((j : ℤ) + 1) u v

theorem torusParaShell_val {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (j : ℕ) (u v : TorusDistribution 2) (k : Fin 2 → ℤ) :
    (torusParaShell χ ϱ j u v).val k =
      ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
        torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k := by
  unfold torusParaShell
  rw [Submodule.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [torusBlockMulDist_val hLP]

/-- Lower spectral cutoff for a paraproduct block product:
$\widehat{(\Delta_i u)(\Delta_{j+1} v)}(k) = 0$ if $|k| < \frac{1}{6} 2^j$ and
$-1 \le i \le j-1$. -/
theorem torusBlockMulHat_para_eq_zero_of_norm_lt {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {i : ℤ} {j : ℕ} (hi_lo : -1 ≤ i) (hi_hi : i ≤ (j : ℤ) - 1)
    (u v : TorusDistribution 2) {k : Fin 2 → ℤ}
    (hk : ‖torusFreqVec k‖ < (1 / 6 : ℝ) * (2 : ℝ) ^ j) :
    torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k = 0 := by
  rw [torusBlockMulHat_def]
  refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
  by_cases h1 : lpSymbol χ ϱ i (torusFreqVec k₁) = 0
  · simp [h1]
  by_cases h2 : lpSymbol χ ϱ ((j : ℤ) + 1) (torusFreqVec (k - k₁)) = 0
  · simp [h2]
  exfalso
  have hk₁_le : ‖torusFreqVec k₁‖ ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ j := by
    rcases eq_or_lt_of_le hi_lo with rfl | higt
    · have hle := norm_mem_tsupport_lpSymbol_neg_one hLP h1
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
    · have hle := (norm_mem_tsupport_lpSymbol_nonneg hLP (by omega) h1).2
      have hpow : (2 : ℝ) ^ i * 2 ≤ (2 : ℝ) ^ j := by
        have h1' : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (j : ℤ) :=
          zpow_le_zpow_right₀ one_le_two (by omega)
        rwa [zpow_add₀ (by norm_num), zpow_one, zpow_natCast] at h1'
      linarith
  have hk₂_ge : (3 / 2 : ℝ) * (2 : ℝ) ^ j ≤ ‖torusFreqVec (k - k₁)‖ := by
    have hlo := (norm_mem_tsupport_lpSymbol_nonneg hLP (by omega : 0 ≤ (j : ℤ) + 1) h2).1
    rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_one] at hlo
    linarith
  have htri : ‖torusFreqVec (k - k₁)‖ ≤ ‖torusFreqVec k‖ + ‖torusFreqVec k₁‖ := by
    rw [torusFreqVec_sub']; exact norm_sub_le _ _
  linarith

/-- Upper spectral cutoff for a paraproduct block product:
$\widehat{(\Delta_i u)(\Delta_{j+1} v)}(k) = 0$ if $|k| > \frac{20}{3} 2^j$ and
$-1 \le i \le j-1$. -/
theorem torusBlockMulHat_para_eq_zero_of_norm_gt {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {i : ℤ} {j : ℕ} (hi_lo : -1 ≤ i) (hi_hi : i ≤ (j : ℤ) - 1)
    (u v : TorusDistribution 2) {k : Fin 2 → ℤ}
    (hk : (20 / 3 : ℝ) * (2 : ℝ) ^ j < ‖torusFreqVec k‖) :
    torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k = 0 := by
  rw [torusBlockMulHat_def]
  refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
  by_cases h1 : lpSymbol χ ϱ i (torusFreqVec k₁) = 0
  · simp [h1]
  by_cases h2 : lpSymbol χ ϱ ((j : ℤ) + 1) (torusFreqVec (k - k₁)) = 0
  · simp [h2]
  exfalso
  have hk₁_le : ‖torusFreqVec k₁‖ ≤ (4 / 3 : ℝ) * (2 : ℝ) ^ j := by
    rcases eq_or_lt_of_le hi_lo with rfl | higt
    · have hle := norm_mem_tsupport_lpSymbol_neg_one hLP h1
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
    · have hle := (norm_mem_tsupport_lpSymbol_nonneg hLP (by omega) h1).2
      have hpow : (2 : ℝ) ^ i * 2 ≤ (2 : ℝ) ^ j := by
        have h1' : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (j : ℤ) :=
          zpow_le_zpow_right₀ one_le_two (by omega)
        rwa [zpow_add₀ (by norm_num), zpow_one, zpow_natCast] at h1'
      linarith
  have hk₂_le : ‖torusFreqVec (k - k₁)‖ ≤ (16 / 3 : ℝ) * (2 : ℝ) ^ j := by
    have hhi := (norm_mem_tsupport_lpSymbol_nonneg hLP (by omega : 0 ≤ (j : ℤ) + 1) h2).2
    rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_one] at hhi
    linarith
  have htri : ‖torusFreqVec k‖ ≤ ‖torusFreqVec k₁‖ + ‖torusFreqVec (k - k₁)‖ := by
    have heq : torusFreqVec k = torusFreqVec k₁ + torusFreqVec (k - k₁) := by
      rw [torusFreqVec_sub']; abel
    rw [heq]; exact norm_add_le _ _
  linarith

theorem summable_torusParaShell_val {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (u v : TorusDistribution 2) (k : Fin 2 → ℤ) :
    Summable fun j : ℕ ↦ (torusParaShell χ ϱ j u v).val k := by
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * ‖torusFreqVec k‖)
  refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj ↦ ?_
  rw [torusParaShell_val hLP]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi; rw [Finset.mem_range, not_lt] at hj
  have hpow : (N : ℝ) ≤ (2 : ℝ) ^ j :=
    (Nat.cast_le.mpr hj).trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  exact torusBlockMulHat_para_eq_zero_of_norm_lt hLP hi.1 hi.2 u v (by linarith)

theorem torusParaproduct_add_left {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} {u₁ u₂ v : TorusDistribution 2}
    (hu₁ : MemTorusBesovHolder χ ϱ α u₁) (hu₂ : MemTorusBesovHolder χ ϱ α u₂)
    (hv : MemTorusBesovHolder χ ϱ β v) :
    torusParaproduct χ ϱ (u₁ + u₂) v = torusParaproduct χ ϱ u₁ v + torusParaproduct χ ϱ u₂ v := by
  ext k
  rw [Submodule.coe_add, Pi.add_apply, torusParaproduct_val_of_mem hLP (hu₁.add hu₂) hv,
    torusParaproduct_val_of_mem hLP hu₁ hv, torusParaproduct_val_of_mem hLP hu₂ hv]
  have hs1 := summable_torusParaShell_val hLP u₁ v k
  have hs2 := summable_torusParaShell_val hLP u₂ v k
  simp_rw [torusParaShell_val hLP] at hs1 hs2
  rw [← hs1.tsum_add hs2]
  exact tsum_congr fun j ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ torusBlockMulHat_add_left χ ϱ i _ u₁ u₂ v k

theorem torusParaproduct_add_right {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} {u v₁ v₂ : TorusDistribution 2}
    (hu : MemTorusBesovHolder χ ϱ α u) (hv₁ : MemTorusBesovHolder χ ϱ β v₁)
    (hv₂ : MemTorusBesovHolder χ ϱ β v₂) :
    torusParaproduct χ ϱ u (v₁ + v₂) = torusParaproduct χ ϱ u v₁ + torusParaproduct χ ϱ u v₂ := by
  ext k
  rw [Submodule.coe_add, Pi.add_apply, torusParaproduct_val_of_mem hLP hu (hv₁.add hv₂),
    torusParaproduct_val_of_mem hLP hu hv₁, torusParaproduct_val_of_mem hLP hu hv₂]
  have hs1 := summable_torusParaShell_val hLP u v₁ k
  have hs2 := summable_torusParaShell_val hLP u v₂ k
  simp_rw [torusParaShell_val hLP] at hs1 hs2
  rw [← hs1.tsum_add hs2]
  exact tsum_congr fun j ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ torusBlockMulHat_add_right χ ϱ i _ u v₁ v₂ k

theorem torusParaproduct_smul_left {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (c : ℂ) {u v : TorusDistribution 2}
    (hu : MemTorusBesovHolder χ ϱ α u) (hv : MemTorusBesovHolder χ ϱ β v) :
    torusParaproduct χ ϱ (c • u) v = c • torusParaproduct χ ϱ u v := by
  ext k
  rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    torusParaproduct_val_of_mem hLP (hu.smul c) hv, torusParaproduct_val_of_mem hLP hu hv,
    ← tsum_mul_left]
  exact tsum_congr fun j ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ torusBlockMulHat_smul_left χ ϱ i _ c u v k

theorem torusParaproduct_smul_right {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (c : ℂ) {u v : TorusDistribution 2}
    (hu : MemTorusBesovHolder χ ϱ α u) (hv : MemTorusBesovHolder χ ϱ β v) :
    torusParaproduct χ ϱ u (c • v) = c • torusParaproduct χ ϱ u v := by
  ext k
  rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    torusParaproduct_val_of_mem hLP hu (hv.smul c), torusParaproduct_val_of_mem hLP hu hv,
    ← tsum_mul_left]
  exact tsum_congr fun j ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ torusBlockMulHat_smul_right χ ϱ i _ c u v k

/-- Spectral localization: `lpSymbol k₀` annihilates `torusParaShell j` outside
`k₀ - 3 ≤ j ≤ k₀ + 4`. -/
theorem lpSymbol_mul_torusParaShell_val_eq_zero {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {k₀ : ℤ} (hk₀ : -1 ≤ k₀) {j : ℕ}
    (hj : (j : ℤ) < k₀ - 3 ∨ k₀ + 4 < (j : ℤ)) (u v : TorusDistribution 2) (k : Fin 2 → ℤ) :
    (lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ) * (torusParaShell χ ϱ j u v).val k = 0 := by
  by_cases hsym : lpSymbol χ ϱ k₀ (torusFreqVec k) = 0
  · simp [hsym]
  rw [torusParaShell_val hLP]
  suffices h0 : ∀ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
      torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v k = 0 by
    rw [Finset.sum_eq_zero h0, mul_zero]
  intro i hi
  rw [Finset.mem_Icc] at hi
  rcases hj with hlt | hgt
  · have hk₀0 : 0 ≤ k₀ := by omega
    have hlo := (norm_mem_tsupport_lpSymbol_nonneg hLP hk₀0 hsym).1
    have hpow : (2 : ℝ) ^ ((j : ℤ) + 4) ≤ (2 : ℝ) ^ k₀ :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    rw [zpow_add₀ (by norm_num), zpow_natCast] at hpow
    have h2j : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos two_pos j
    norm_num at hpow
    exact torusBlockMulHat_para_eq_zero_of_norm_gt hLP hi.1 hi.2 u v (by linarith)
  · rcases eq_or_lt_of_le hk₀ with rfl | hk₀gt
    · have hhi := norm_mem_tsupport_lpSymbol_neg_one hLP hsym
      have hpow : (2 : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ one_le_two (by omega)
      norm_num at hpow
      exact torusBlockMulHat_para_eq_zero_of_norm_lt hLP hi.1 hi.2 u v (by linarith)
    · have hhi := (norm_mem_tsupport_lpSymbol_nonneg hLP (by omega) hsym).2
      have hpow : (2 : ℝ) ^ (k₀ + 5) ≤ (2 : ℝ) ^ (j : ℤ) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      rw [zpow_add₀ (by norm_num), zpow_natCast] at hpow
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k₀ := zpow_pos two_pos k₀
      norm_num at hpow
      exact torusBlockMulHat_para_eq_zero_of_norm_lt hLP hi.1 hi.2 u v (by linarith)

/-- Exact finite-shell expansion of a Littlewood–Paley block of $u \prec v$: at most 8 shells
$j \in [\max(0, k_0 - 3), k_0 + 4]$ contribute. -/
theorem pamLPBlock_para_eq_sum {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} {u v : TorusDistribution 2}
    (hu : MemTorusBesovHolder χ ϱ α u) (hv : MemTorusBesovHolder χ ϱ β v)
    {k₀ : ℤ} (hk₀ : -1 ≤ k₀) (x : UnitAddTorus (Fin 2)) :
    torusLPBlock χ ϱ k₀ (torusParaproduct χ ϱ u v) x =
      ∑ j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat,
        torusLPBlock χ ϱ k₀ (torusParaShell χ ϱ j u v) x := by
  let S := Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat
  rw [torusLPBlock_def]
  have hterm : ∀ k ∈ torusFreqCube 2 k₀,
      (lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ) * (torusParaproduct χ ϱ u v).val k * mFourier k x =
      ∑ j ∈ S, (lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ) *
        (torusParaShell χ ϱ j u v).val k * mFourier k x := fun k _ ↦ by
    rw [torusParaproduct_val_of_mem hLP hu hv]
    simp_rw [← torusParaShell_val hLP]
    rw [← tsum_mul_left, ← tsum_mul_right]
    refine tsum_eq_sum fun j hj ↦ ?_
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hj
    have hdisj : (j : ℤ) < k₀ - 3 ∨ k₀ + 4 < (j : ℤ) := by omega
    rw [lpSymbol_mul_torusParaShell_val_eq_zero hLP hk₀ hdisj u v k, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [torusLPBlock_def]

/-- Master $L^\infty$ bound for a Littlewood–Paley block of a single paraproduct shell
`torusParaShell j u v`. -/
theorem norm_torusLPBlock_torusParaShell_le {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {k₀ : ℤ} (hk₀ : -1 ≤ k₀) (j : ℕ)
    {u v : TorusDistribution 2} {M : ℝ}
    (hM : ∀ y : UnitAddTorus (Fin 2), ‖torusLPPartialSum χ ϱ (j + 1) u y‖ ≤ M)
    (x : UnitAddTorus (Fin 2)) :
    ‖torusLPBlock χ ϱ k₀ (torusParaShell χ ϱ j u v) x‖ ≤
      lpKernelConst χ ϱ * M * torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) v := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let R : ℤ := 3 * (2 : ℤ) ^ j + 3 * (2 : ℤ) ^ (j + 1)
  let Q : Finset (Fin 2 → ℤ) := Fintype.piFinset (fun _ : Fin 2 ↦ Finset.Icc (-R) R)
  have huS : ∀ m : Fin 2 → ℤ, m ∉ Q → (torusParaShell χ ϱ j u v).val m = 0 := fun m hm ↦ by
    rw [torusParaShell_val hLP]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [torusBlockMulHat_def]
    simp only [Q, Fintype.mem_piFinset, Finset.mem_Icc, not_forall] at hm
    rcases hm with ⟨idx, hidx⟩
    have habs : R < |m idx| := (not_and_or.mp hidx).elim
      (fun h ↦ (lt_neg.mp (not_le.mp h)).trans_le (neg_le_abs _))
      fun h ↦ (not_le.mp h).trans_le (le_abs_self _)
    refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
    have hk₁' := (mem_torusFreqCube_iff i k₁).mp hk₁ idx
    have hnot : m - k₁ ∉ torusFreqCube 2 ((j : ℤ) + 1) := fun hmem ↦ by
      have hk₂' := (mem_torusFreqCube_iff ((j : ℤ) + 1) (m - k₁)).mp hmem idx
      have htri : |m idx| ≤ |k₁ idx| + |(m - k₁) idx| := by
        simpa [Pi.sub_apply] using abs_add_le (k₁ idx) (m idx - k₁ idx)
      have h1 := abs_le.mpr hk₁'
      have h2 := abs_le.mpr hk₂'
      have hpow1 : (2 : ℤ) ^ i.toNat ≤ (2 : ℤ) ^ j :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow2 : ((j : ℤ) + 1).toNat = j + 1 := by omega
      rw [hpow2] at h2
      dsimp only [R] at habs; omega
    rw [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP _ hnot,
      Complex.ofReal_zero, mul_zero, zero_mul]
  have hblock_poly : ∀ (i : ℤ), -1 ≤ i → i ≤ (j : ℤ) - 1 → ∀ y : UnitAddTorus (Fin 2),
      ∑ m ∈ Q, torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v m * mFourier m y =
        torusLPBlock χ ϱ i u y * torusLPBlock χ ϱ ((j : ℤ) + 1) v y := fun i hi_lo hi_hi y ↦ by
    rw [torusLPBlock_def, torusLPBlock_def, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hcongr : ∀ m ∈ Q, torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v m * mFourier m y =
        ∑ k₁ ∈ torusFreqCube 2 i,
          (lpSymbol χ ϱ i (torusFreqVec k₁) : ℂ) * u.val k₁ *
            (lpSymbol χ ϱ ((j : ℤ) + 1) (torusFreqVec (m - k₁)) : ℂ) *
              v.val (m - k₁) * mFourier m y := fun m _ ↦ by
      rw [torusBlockMulHat_def, Finset.sum_mul]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    have hsub : (torusFreqCube 2 ((j : ℤ) + 1)).image (fun k₂ ↦ k₁ + k₂) ⊆ Q := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k₂, hk₂, rfl⟩
      simp only [Q, Fintype.mem_piFinset, Finset.mem_Icc, Pi.add_apply]
      intro idx
      have h1 := (mem_torusFreqCube_iff i k₁).mp hk₁ idx
      have h2 := (mem_torusFreqCube_iff ((j : ℤ) + 1) k₂).mp hk₂ idx
      have hpow1 : (2 : ℤ) ^ i.toNat ≤ (2 : ℤ) ^ j :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow2 : ((j : ℤ) + 1).toNat = j + 1 := by omega
      rw [hpow2] at h2
      dsimp only [R]; omega
    rw [← Finset.sum_subset hsub (fun m _ hm ↦ by
      have hnot : m - k₁ ∉ torusFreqCube 2 ((j : ℤ) + 1) := fun hmem ↦
        hm (Finset.mem_image.mpr ⟨m - k₁, hmem, add_sub_cancel k₁ m⟩)
      rw [lpSymbol_torusFreqVec_eq_zero_of_notMem_torusFreqCube hLP _ hnot,
        Complex.ofReal_zero, mul_zero, zero_mul, zero_mul]),
      Finset.sum_image (fun a _ b _ h ↦ add_left_cancel h)]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [add_sub_cancel_left, mFourier_add_mode]; ring
  have hsum_eq : ∀ y : UnitAddTorus (Fin 2),
      ∑ m ∈ Q, (torusParaShell χ ϱ j u v).val m * mFourier m y =
        torusLPPartialSum χ ϱ (j + 1) u y * torusLPBlock χ ϱ ((j : ℤ) + 1) v y := fun y ↦ by
    simp_rw [torusParaShell_val hLP, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1),
        ∑ m ∈ Q, torusBlockMulHat χ ϱ i ((j : ℤ) + 1) u v m * mFourier m y =
        (∑ i ∈ Finset.Icc (-1 : ℤ) ((j : ℤ) - 1), torusLPBlock χ ϱ i u y) *
          torusLPBlock χ ϱ ((j : ℤ) + 1) v y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      exact hblock_poly i hi.1 hi.2 y
    rw [h1]; congr 1
    rw [torusLPPartialSum_apply]
    refine Finset.sum_bij (fun (i : ℤ) _ ↦ (i + 1).toNat) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
    · intro n hn; rw [Finset.mem_range] at hn
      exact ⟨(n : ℤ) - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro i hi; rw [Finset.mem_Icc] at hi; congr 1; omega
  have hM' : ∀ y : UnitAddTorus (Fin 2),
      ‖∑ m ∈ Q, (torusParaShell χ ϱ j u v).val m * mFourier m y‖ ≤
        M * torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) v := fun y ↦ by
    rw [hsum_eq y, norm_mul]
    exact mul_le_mul (hM y) (norm_torusLPBlock_le_supNorm χ ϱ _ v y) (norm_nonneg _) hM0
  exact (norm_torusLPBlock_le_of_finite_freq hLP k₀ hk₀ huS hM' x).trans_eq
    (mul_assoc _ _ _).symm

/-- Weighted blockwise bound for `torusParaproduct` in terms of an $L^\infty$ bound on
`torusContinuousRep u` and the individual neighboring block norms of `v`. -/
theorem rpow_mul_norm_torusLPBlock_torusParaproduct_le_sum {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hα : 0 < α) {u v : TorusDistribution 2}
    (hu : MemTorusBesovHolder χ ϱ α u) (hv : MemTorusBesovHolder χ ϱ β v)
    {M : ℝ} (hM : ∀ y : UnitAddTorus (Fin 2), ‖torusContinuousRep χ ϱ u y‖ ≤ M)
    {k₀ : ℤ} (hk₀ : -1 ≤ k₀) (x : UnitAddTorus (Fin 2)) :
    (2 : ℝ) ^ ((k₀ : ℝ) * β) * ‖torusLPBlock χ ϱ k₀ (torusParaproduct χ ϱ u v) x‖ ≤
      lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |β|) * M *
        ∑ j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat,
          (2 : ℝ) ^ ((((j : ℤ) + 1 : ℤ) : ℝ) * β) *
            torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) v := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hK0 : 0 ≤ lpKernelConst χ ϱ := (lpKernelConst_pos χ ϱ).le
  rw [pamLPBlock_para_eq_sum hLP hu hv hk₀ x]
  calc (2 : ℝ) ^ ((k₀ : ℝ) * β) *
        ‖∑ j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat,
          torusLPBlock χ ϱ k₀ (torusParaShell χ ϱ j u v) x‖
      ≤ (2 : ℝ) ^ ((k₀ : ℝ) * β) *
          ∑ j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat,
            ‖torusLPBlock χ ϱ k₀ (torusParaShell χ ϱ j u v) x‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat,
          (2 : ℝ) ^ ((k₀ : ℝ) * β) *
            ‖torusLPBlock χ ϱ k₀ (torusParaShell χ ϱ j u v) x‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat,
          lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |β|) * M *
            ((2 : ℝ) ^ ((((j : ℤ) + 1 : ℤ) : ℝ) * β) *
              torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) v) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        have hpart : ∀ y, ‖torusLPPartialSum χ ϱ (j + 1) u y‖ ≤ lpKernelConst χ ϱ * M :=
          fun y ↦ norm_torusLPPartialSum_le_of_rep_bound hLP hα hu hM (by omega) y
        have hsh := norm_torusLPBlock_torusParaShell_le hLP hk₀ j (v := v) hpart x
        have hdiff : |(k₀ : ℝ) - (((j : ℤ) + 1 : ℤ) : ℝ)| ≤ 5 := by
          have hj1 : k₀ - 3 ≤ (j : ℤ) := by omega
          have hj2 : (j : ℤ) ≤ k₀ + 4 := by omega
          have h1 : (k₀ : ℝ) - 3 ≤ (j : ℝ) := by exact_mod_cast hj1
          have h2 : (j : ℝ) ≤ (k₀ : ℝ) + 4 := by exact_mod_cast hj2
          rw [abs_le]; push_cast; constructor <;> linarith
        have hexp : (k₀ : ℝ) * β ≤ 5 * |β| + (((j : ℤ) + 1 : ℤ) : ℝ) * β := by
          have h1 : ((k₀ : ℝ) - (((j : ℤ) + 1 : ℤ) : ℝ)) * β ≤
              |(k₀ : ℝ) - (((j : ℤ) + 1 : ℤ) : ℝ)| * |β| :=
            (le_abs_self _).trans_eq (abs_mul _ _)
          have h2 : |(k₀ : ℝ) - (((j : ℤ) + 1 : ℤ) : ℝ)| * |β| ≤ 5 * |β| :=
            mul_le_mul_of_nonneg_right hdiff (abs_nonneg β)
          linarith
        have h2le : (2 : ℝ) ^ ((k₀ : ℝ) * β) ≤
            (2 : ℝ) ^ (5 * |β|) * (2 : ℝ) ^ ((((j : ℤ) + 1 : ℤ) : ℝ) * β) := by
          refine (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq ?_
          rw [Real.rpow_add two_pos]
        calc (2 : ℝ) ^ ((k₀ : ℝ) * β) *
              ‖torusLPBlock χ ϱ k₀ (torusParaShell χ ϱ j u v) x‖
            ≤ (2 : ℝ) ^ ((k₀ : ℝ) * β) *
                (lpKernelConst χ ϱ * (lpKernelConst χ ϱ * M) *
                  torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) v) :=
              mul_le_mul_of_nonneg_left hsh (by positivity)
          _ ≤ ((2 : ℝ) ^ (5 * |β|) * (2 : ℝ) ^ ((((j : ℤ) + 1 : ℤ) : ℝ) * β)) *
                (lpKernelConst χ ϱ * (lpKernelConst χ ϱ * M) *
                  torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) v) :=
              mul_le_mul_of_nonneg_right h2le
                (mul_nonneg (mul_nonneg hK0 (mul_nonneg hK0 hM0))
                  (torusLPBlockSupNorm_nonneg _ _ _ _))
          _ = lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |β|) * M *
                ((2 : ℝ) ^ ((((j : ℤ) + 1 : ℤ) : ℝ) * β) *
                  torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) v) := by ring
    _ = lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |β|) * M *
          ∑ j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat,
            (2 : ℝ) ^ ((((j : ℤ) + 1 : ℤ) : ℝ) * β) *
              torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) v := (Finset.mul_sum _ _ _).symm

/-- **Sharp $L^\infty$ left-argument paraproduct bound**: for any $\alpha > 0$,
$\beta \in \mathbb{R}$, $u \in \mathcal{C}^\alpha$, $v \in \mathcal{C}^\beta$ with
$\|u\|_\infty \le M$,
$\|u \prec v\|_{\mathcal{C}^\beta} \le C(\chi, \varrho, \beta) M \|v\|_{\mathcal{C}^\beta}$
with constant independent of $\alpha$. -/
theorem exists_paraproduct_rep_bound_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : ℝ}, 0 < α → ∀ {u v : TorusDistribution 2},
      MemTorusBesovHolder χ ϱ α u → MemTorusBesovHolder χ ϱ β v →
      ∀ {M : ℝ}, (∀ y : UnitAddTorus (Fin 2), ‖torusContinuousRep χ ϱ u y‖ ≤ M) →
        MemTorusBesovHolder χ ϱ β (torusParaproduct χ ϱ u v) ∧
        torusBesovNorm χ ϱ β (torusParaproduct χ ϱ u v) ≤
          C * M * torusBesovNorm χ ϱ β v := by
  let C : ℝ := 8 * lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |β|)
  have hK : 0 < lpKernelConst χ ϱ := lpKernelConst_pos χ ϱ
  refine ⟨C, by positivity, fun {α} hα {u v} hu hv {M} hM ↦ ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hpt : ∀ {k₀ : ℤ}, -1 ≤ k₀ → ∀ x : UnitAddTorus (Fin 2),
      ‖torusLPBlock χ ϱ k₀ (torusParaproduct χ ϱ u v) x‖ ≤
        (C * M * torusBesovNorm χ ϱ β v) * (2 : ℝ) ^ (-(k₀ : ℝ) * β) := fun {k₀} hk₀ x ↦ by
    have hsum := rpow_mul_norm_torusLPBlock_torusParaproduct_le_sum hLP hα hu hv hM hk₀ x
    have hcard : ((Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat).card : ℝ) ≤ 8 := by
      rw [Nat.card_Icc]; exact_mod_cast (show (k₀ + 4).toNat + 1 - (k₀ - 3).toNat ≤ 8 by omega)
    have hS : ∑ j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat,
        (2 : ℝ) ^ ((((j : ℤ) + 1 : ℤ) : ℝ) * β) *
          torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) v ≤
        8 * torusBesovNorm χ ϱ β v := by
      have hterm : ∀ j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat,
          (2 : ℝ) ^ ((((j : ℤ) + 1 : ℤ) : ℝ) * β) *
            torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) v ≤
          torusBesovNorm χ ϱ β v := fun j _ ↦ by
        have hsup := (torusLPBlockSupNorm_le_iff χ ϱ ((j : ℤ) + 1) v).mpr
          (hv.norm_torusLPBlock_le (by omega))
        refine (mul_le_mul_of_nonneg_left hsup (by positivity)).trans_eq ?_
        rw [mul_left_comm, ← Real.rpow_add two_pos,
          show (((j : ℤ) + 1 : ℤ) : ℝ) * β + -(((j : ℤ) + 1 : ℤ) : ℝ) * β = 0 by ring,
          Real.rpow_zero, mul_one]
      calc ∑ j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat,
            (2 : ℝ) ^ ((((j : ℤ) + 1 : ℤ) : ℝ) * β) *
              torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) v
          ≤ ∑ _j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat,
              torusBesovNorm χ ϱ β v := Finset.sum_le_sum hterm
        _ = ((Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat).card : ℝ) *
              torusBesovNorm χ ϱ β v := by simp
        _ ≤ 8 * torusBesovNorm χ ϱ β v :=
            mul_le_mul_of_nonneg_right hcard (torusBesovNorm_nonneg _ _ _ _)
    have hbd : (2 : ℝ) ^ ((k₀ : ℝ) * β) *
        ‖torusLPBlock χ ϱ k₀ (torusParaproduct χ ϱ u v) x‖ ≤
        C * M * torusBesovNorm χ ϱ β v := by
      refine hsum.trans ?_
      refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq ?_
      dsimp only [C]; ring
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((k₀ : ℝ) * β) := by positivity
    calc ‖torusLPBlock χ ϱ k₀ (torusParaproduct χ ϱ u v) x‖
        = (2 : ℝ) ^ (-(k₀ : ℝ) * β) *
            ((2 : ℝ) ^ ((k₀ : ℝ) * β) *
              ‖torusLPBlock χ ϱ k₀ (torusParaproduct χ ϱ u v) x‖) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos,
            show -(k₀ : ℝ) * β + (k₀ : ℝ) * β = 0 by ring, Real.rpow_zero, one_mul]
      _ ≤ (2 : ℝ) ^ (-(k₀ : ℝ) * β) * (C * M * torusBesovNorm χ ϱ β v) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (C * M * torusBesovNorm χ ϱ β v) * (2 : ℝ) ^ (-(k₀ : ℝ) * β) := mul_comm _ _
  exact ⟨⟨C * M * torusBesovNorm χ ϱ β v,
      mul_nonneg (mul_nonneg (by positivity) hM0) (torusBesovNorm_nonneg _ _ _ _),
      fun _ hk₀ x ↦ hpt hk₀ x⟩,
    torusBesovNorm_le_of_bound fun _ hk₀ x ↦ hpt hk₀ x⟩

/-- **Positive-regularity paraproduct bound**: for $\alpha > 0$, $\beta \in \mathbb{R}$,
$\|u \prec v\|_{\mathcal{C}^\beta} \le C \|u\|_{\mathcal{C}^\alpha} \|v\|_{\mathcal{C}^\beta}$. -/
theorem exists_paraproduct_pos_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u v : TorusDistribution 2},
      MemTorusBesovHolder χ ϱ α u → MemTorusBesovHolder χ ϱ β v →
        MemTorusBesovHolder χ ϱ β (torusParaproduct χ ϱ u v) ∧
        torusBesovNorm χ ϱ β (torusParaproduct χ ϱ u v) ≤
          C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v := by
  obtain ⟨C₀, hC₀, hrep⟩ := exists_paraproduct_rep_bound_const hLP β
  have hr : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  let Kα : ℝ := (2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹
  have hKα : 0 < Kα := by
    have hinv : 0 < (1 - (2 : ℝ) ^ (-α))⁻¹ := inv_pos.mpr (sub_pos.mpr hr)
    dsimp only [Kα]; positivity
  refine ⟨C₀ * Kα, mul_pos hC₀ hKα, fun {u v} hu hv ↦ ?_⟩
  obtain ⟨hmem, hbd⟩ := hrep hα hu hv (M := Kα * torusBesovNorm χ ϱ α u)
    (fun y ↦ norm_torusContinuousRep_le hα hu y)
  exact ⟨hmem, hbd.trans_eq (by ring)⟩

/-- **Little-Besov preservation of the paraproduct**: for $\alpha > 0$,
$u \in \mathcal{C}^\alpha$ and $v \in c^\beta$ imply $u \prec v \in c^\beta$. -/
theorem memLittleTorusBesovHolder_torusParaproduct {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hα : 0 < α) {u v : TorusDistribution 2}
    (hu : MemTorusBesovHolder χ ϱ α u) (hv : MemLittleTorusBesovHolder χ ϱ β v) :
    MemLittleTorusBesovHolder χ ϱ β (torusParaproduct χ ϱ u v) := by
  obtain ⟨C, _, hbd⟩ := exists_paraproduct_pos_const hLP hα β
  refine ⟨(hbd hu hv.1).1, fun ε hε ↦ ?_⟩
  have hr : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  let M : ℝ := ((2 : ℝ) ^ α + (1 - (2 : ℝ) ^ (-α))⁻¹) * torusBesovNorm χ ϱ α u
  have hM0 : 0 ≤ M := by
    have hinv : 0 ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr.le)
    exact mul_nonneg (by positivity) (torusBesovNorm_nonneg _ _ _ _)
  let A : ℝ := lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |β|) * (M + 1)
  have hK : 0 < lpKernelConst χ ϱ := lpKernelConst_pos χ ϱ
  have hA : 0 < A := by dsimp only [A]; positivity
  obtain ⟨J₀, hJ₀⟩ := hv.2 (ε / (8 * A)) (div_pos hε (by positivity))
  refine ⟨J₀ + 3, fun k₀ hk₀ x ↦ ?_⟩
  have hsum := rpow_mul_norm_torusLPBlock_torusParaproduct_le_sum hLP hα hu hv.1
    (M := M) (fun y ↦ norm_torusContinuousRep_le hα hu y) (k₀ := (k₀ : ℤ)) (by omega) x
  have hcard : ((Finset.Icc ((k₀ : ℤ) - 3).toNat ((k₀ : ℤ) + 4).toNat).card : ℝ) ≤ 8 := by
    rw [Nat.card_Icc]
    exact_mod_cast (show ((k₀ : ℤ) + 4).toNat + 1 - ((k₀ : ℤ) - 3).toNat ≤ 8 by omega)
  have hS : ∑ j ∈ Finset.Icc ((k₀ : ℤ) - 3).toNat ((k₀ : ℤ) + 4).toNat,
      (2 : ℝ) ^ ((((j : ℤ) + 1 : ℤ) : ℝ) * β) *
        torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) v ≤ 8 * (ε / (8 * A)) := by
    have hterm : ∀ j ∈ Finset.Icc ((k₀ : ℤ) - 3).toNat ((k₀ : ℤ) + 4).toNat,
        (2 : ℝ) ^ ((((j : ℤ) + 1 : ℤ) : ℝ) * β) *
          torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) v ≤ ε / (8 * A) := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      have hj_ge : J₀ ≤ j + 1 := by omega
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * β) := by positivity
      have hsup : torusLPBlockSupNorm χ ϱ ((j + 1 : ℕ) : ℤ) v ≤
          (ε / (8 * A)) / (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * β) :=
        (torusLPBlockSupNorm_le_iff χ ϱ _ v).mpr fun y ↦
          (le_div_iff₀' hpos).mpr (hJ₀ (j + 1) hj_ge y)
      have hcast1 : (((j : ℤ) + 1 : ℤ) : ℝ) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      have hcast2 : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by omega
      rw [hcast1, hcast2]
      exact (mul_le_mul_of_nonneg_left hsup hpos.le).trans_eq (mul_div_cancel₀ _ hpos.ne')
    calc ∑ j ∈ Finset.Icc ((k₀ : ℤ) - 3).toNat ((k₀ : ℤ) + 4).toNat,
          (2 : ℝ) ^ ((((j : ℤ) + 1 : ℤ) : ℝ) * β) *
            torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) v
        ≤ ∑ _j ∈ Finset.Icc ((k₀ : ℤ) - 3).toNat ((k₀ : ℤ) + 4).toNat,
            (ε / (8 * A)) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc ((k₀ : ℤ) - 3).toNat ((k₀ : ℤ) + 4).toNat).card : ℝ) *
            (ε / (8 * A)) := by simp
      _ ≤ 8 * (ε / (8 * A)) := mul_le_mul_of_nonneg_right hcard (by positivity)
  rw [Int.cast_natCast] at hsum
  calc (2 : ℝ) ^ ((k₀ : ℝ) * β) *
        ‖torusLPBlock χ ϱ (k₀ : ℤ) (torusParaproduct χ ϱ u v) x‖
      ≤ lpKernelConst χ ϱ ^ 2 * (2 : ℝ) ^ (5 * |β|) * M * (8 * (ε / (8 * A))) :=
        hsum.trans (mul_le_mul_of_nonneg_left hS (by positivity))
    _ ≤ A * (8 * (ε / (8 * A))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp only [A]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε := by field_simp

/-- **Negative-regularity paraproduct bound**: for $\alpha < 0$, $\beta \in \mathbb{R}$,
$\|u \prec v\|_{\mathcal{C}^{\alpha+\beta}} \le
C \|u\|_{\mathcal{C}^\alpha} \|v\|_{\mathcal{C}^\beta}$. -/
theorem exists_paraproduct_neg_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α : ℝ} (hα : α < 0) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u v : TorusDistribution 2},
      MemTorusBesovHolder χ ϱ α u → MemTorusBesovHolder χ ϱ β v →
        MemTorusBesovHolder χ ϱ (α + β) (torusParaproduct χ ϱ u v) ∧
        torusBesovNorm χ ϱ (α + β) (torusParaproduct χ ϱ u v) ≤
          C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v := by
  have hr : (2 : ℝ) ^ α < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hα
  have h1r : 0 < 1 - (2 : ℝ) ^ α := sub_pos.mpr hr
  let Kα : ℝ := (2 : ℝ) ^ α * (1 - (2 : ℝ) ^ α)⁻¹
  have hKα : 0 < Kα := by dsimp only [Kα]; positivity
  let C : ℝ := 8 * lpKernelConst χ ϱ * Kα * (2 : ℝ) ^ (|β| + 4 * |α + β|)
  have hK : 0 < lpKernelConst χ ϱ := lpKernelConst_pos χ ϱ
  refine ⟨C, by positivity, fun {u v} hu hv ↦ ?_⟩
  have hpart : ∀ (j : ℕ) (y : UnitAddTorus (Fin 2)),
      ‖torusLPPartialSum χ ϱ (j + 1) u y‖ ≤
        Kα * (2 : ℝ) ^ (-(j : ℝ) * α) * torusBesovNorm χ ϱ α u := fun j y ↦ by
    rw [torusLPPartialSum_apply]
    have htri : ‖∑ n ∈ Finset.range (j + 1), torusLPBlock χ ϱ ((n : ℤ) - 1) u y‖ ≤
        ∑ n ∈ Finset.range (j + 1),
          torusBesovNorm χ ϱ α u * (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℤ) : ℝ) * α) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ hu.norm_torusLPBlock_le (by omega) y)
    have hgeom : ∑ n ∈ Finset.range (j + 1),
        (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℤ) : ℝ) * α) ≤
        Kα * (2 : ℝ) ^ (-(j : ℝ) * α) := by
      have hfac : ∀ n ∈ Finset.range (j + 1),
          (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℤ) : ℝ) * α) =
            (2 : ℝ) ^ (α + -(j : ℝ) * α) * ((2 : ℝ) ^ α) ^ (j - n) := fun n hn ↦ by
        rw [Finset.mem_range] at hn
        rw [← Real.rpow_natCast ((2 : ℝ) ^ α), ← Real.rpow_mul two_pos.le,
          ← Real.rpow_add two_pos]
        congr 1; push_cast [Nat.cast_sub (by omega : n ≤ j)]; ring
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
      have hreidx : ∑ n ∈ Finset.range (j + 1), ((2 : ℝ) ^ α) ^ (j - n) =
          ∑ m ∈ Finset.range (j + 1), ((2 : ℝ) ^ α) ^ m := by
        refine Finset.sum_bij (fun n _ ↦ j - n) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_range] at hn ⊢; omega
        · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_range] at hn₁ hn₂; omega
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨j - m, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [hreidx]
      have hsum_le : ∑ m ∈ Finset.range (j + 1), ((2 : ℝ) ^ α) ^ m ≤ (1 - (2 : ℝ) ^ α)⁻¹ :=
        (summable_geometric_of_lt_one (by positivity) hr).sum_le_tsum (Finset.range (j + 1))
          (fun _ _ ↦ by positivity) |>.trans_eq (tsum_geometric_of_lt_one (by positivity) hr)
      calc (2 : ℝ) ^ (α + -(j : ℝ) * α) * ∑ m ∈ Finset.range (j + 1), ((2 : ℝ) ^ α) ^ m
          ≤ (2 : ℝ) ^ (α + -(j : ℝ) * α) * (1 - (2 : ℝ) ^ α)⁻¹ :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = Kα * (2 : ℝ) ^ (-(j : ℝ) * α) := by
            rw [Real.rpow_add two_pos]; dsimp only [Kα]; ring
    calc ‖∑ n ∈ Finset.range (j + 1), torusLPBlock χ ϱ ((n : ℤ) - 1) u y‖
        ≤ ∑ n ∈ Finset.range (j + 1),
            torusBesovNorm χ ϱ α u * (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℤ) : ℝ) * α) := htri
      _ = torusBesovNorm χ ϱ α u *
            ∑ n ∈ Finset.range (j + 1), (2 : ℝ) ^ (-(((n : ℤ) - 1 : ℤ) : ℝ) * α) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ torusBesovNorm χ ϱ α u * (Kα * (2 : ℝ) ^ (-(j : ℝ) * α)) :=
          mul_le_mul_of_nonneg_left hgeom (torusBesovNorm_nonneg _ _ _ _)
      _ = Kα * (2 : ℝ) ^ (-(j : ℝ) * α) * torusBesovNorm χ ϱ α u := by ring
  have hpt : ∀ {k₀ : ℤ}, -1 ≤ k₀ → ∀ x : UnitAddTorus (Fin 2),
      ‖torusLPBlock χ ϱ k₀ (torusParaproduct χ ϱ u v) x‖ ≤
        (C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v) *
          (2 : ℝ) ^ (-(k₀ : ℝ) * (α + β)) := fun {k₀} hk₀ x ↦ by
    rw [pamLPBlock_para_eq_sum hLP hu hv hk₀ x]
    have hcard : ((Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat).card : ℝ) ≤ 8 := by
      rw [Nat.card_Icc]; exact_mod_cast (show (k₀ + 4).toNat + 1 - (k₀ - 3).toNat ≤ 8 by omega)
    let B : ℝ := lpKernelConst χ ϱ * Kα * (2 : ℝ) ^ (|β| + 4 * |α + β|) *
      torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (-(k₀ : ℝ) * (α + β))
    have hterm : ∀ j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat,
        ‖torusLPBlock χ ϱ k₀ (torusParaShell χ ϱ j u v) x‖ ≤ B := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      have hsh := norm_torusLPBlock_torusParaShell_le hLP hk₀ j (v := v) (hpart j) x
      have hv_sup : torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) v ≤
          torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (-(((j : ℤ) + 1 : ℤ) : ℝ) * β) :=
        (torusLPBlockSupNorm_le_iff χ ϱ _ v).mpr (hv.norm_torusLPBlock_le (by omega))
      have hdiff : |(k₀ : ℝ) - (j : ℝ)| ≤ 4 := by
        have hj1 : k₀ - 3 ≤ (j : ℤ) := by omega
        have hj2 : (j : ℤ) ≤ k₀ + 4 := by omega
        have h1 : (k₀ : ℝ) - 3 ≤ (j : ℝ) := by exact_mod_cast hj1
        have h2 : (j : ℝ) ≤ (k₀ : ℝ) + 4 := by exact_mod_cast hj2
        rw [abs_le]; constructor <;> linarith
      have hexp : -(j : ℝ) * α + -(((j : ℤ) + 1 : ℤ) : ℝ) * β ≤
          (|β| + 4 * |α + β|) + -(k₀ : ℝ) * (α + β) := by
        have h1 : ((k₀ : ℝ) - (j : ℝ)) * (α + β) ≤ |(k₀ : ℝ) - (j : ℝ)| * |α + β| :=
          (le_abs_self _).trans_eq (abs_mul _ _)
        have h2 : |(k₀ : ℝ) - (j : ℝ)| * |α + β| ≤ 4 * |α + β| :=
          mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
        have h3 : -β ≤ |β| := neg_le_abs β
        push_cast; linarith
      have h2le : (2 : ℝ) ^ (-(j : ℝ) * α) * (2 : ℝ) ^ (-(((j : ℤ) + 1 : ℤ) : ℝ) * β) ≤
          (2 : ℝ) ^ (|β| + 4 * |α + β|) * (2 : ℝ) ^ (-(k₀ : ℝ) * (α + β)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp
      have hmul : Kα * (2 : ℝ) ^ (-(j : ℝ) * α) * torusBesovNorm χ ϱ α u *
          torusLPBlockSupNorm χ ϱ ((j : ℤ) + 1) v ≤
          Kα * (2 : ℝ) ^ (|β| + 4 * |α + β|) * torusBesovNorm χ ϱ α u *
            torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (-(k₀ : ℝ) * (α + β)) := by
        have h1 := mul_le_mul_of_nonneg_left hv_sup
          (mul_nonneg (mul_nonneg hKα.le (Real.rpow_nonneg two_pos.le (-(j : ℝ) * α)))
            (torusBesovNorm_nonneg χ ϱ α u))
        have h2 := mul_le_mul_of_nonneg_left h2le
          (mul_nonneg hKα.le (mul_nonneg (torusBesovNorm_nonneg χ ϱ α u)
            (torusBesovNorm_nonneg χ ϱ β v)))
        linarith
      refine hsh.trans ?_
      have := mul_le_mul_of_nonneg_left hmul hK.le
      dsimp only [B]; linarith
    calc ‖∑ j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat,
          torusLPBlock χ ϱ k₀ (torusParaShell χ ϱ j u v) x‖
        ≤ ∑ j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat,
            ‖torusLPBlock χ ϱ k₀ (torusParaShell χ ϱ j u v) x‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat, B := Finset.sum_le_sum hterm
      _ = ((Finset.Icc (k₀ - 3).toNat (k₀ + 4).toNat).card : ℝ) * B := by simp
      _ ≤ 8 * B := by
          refine mul_le_mul_of_nonneg_right hcard ?_
          have hu0 := torusBesovNorm_nonneg χ ϱ α u
          have hv0 := torusBesovNorm_nonneg χ ϱ β v
          dsimp only [B]; positivity
      _ = (C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v) *
            (2 : ℝ) ^ (-(k₀ : ℝ) * (α + β)) := by dsimp only [C, B]; ring
  have hu0 := torusBesovNorm_nonneg χ ϱ α u
  have hv0 := torusBesovNorm_nonneg χ ϱ β v
  exact ⟨⟨C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v, by positivity,
      fun _ hk₀ x ↦ hpt hk₀ x⟩,
    torusBesovNorm_le_of_bound fun _ hk₀ x ↦ hpt hk₀ x⟩

end ParaproductBounds

section ResonantBounds

/-- Dyadic shell $j \in \mathbb{N}$ of the Bony resonant product $u \circ v$:
$\sum_{i = \max(-1, j-2)}^j (\Delta_i u)(\Delta_{j-1} v)$. -/
noncomputable def torusResShell (χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ) (j : ℕ)
    (u v : TorusDistribution 2) : TorusDistribution 2 :=
  ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
    torusBlockMulDist χ ϱ i ((j : ℤ) - 1) u v

theorem torusResShell_val {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) (j : ℕ) (u v : TorusDistribution 2) (k : Fin 2 → ℤ) :
    (torusResShell χ ϱ j u v).val k =
      ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k := by
  unfold torusResShell
  rw [Submodule.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [torusBlockMulDist_val hLP]

/-- Upper spectral cutoff for a resonant block product:
$\widehat{(\Delta_i u)(\Delta_{j-1} v)}(k) = 0$ if $|k| > \frac{16}{3} 2^j$ and
$\max(-1, j-2) \le i \le j$. -/
theorem torusBlockMulHat_res_eq_zero_of_norm_gt {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {i : ℤ} {j : ℕ}
    (hi_lo : max (-1 : ℤ) ((j : ℤ) - 2) ≤ i) (hi_hi : i ≤ (j : ℤ))
    (u v : TorusDistribution 2) {k : Fin 2 → ℤ}
    (hk : (16 / 3 : ℝ) * (2 : ℝ) ^ j < ‖torusFreqVec k‖) :
    torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k = 0 := by
  rw [torusBlockMulHat_def]
  refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
  by_cases h1 : lpSymbol χ ϱ i (torusFreqVec k₁) = 0
  · simp [h1]
  by_cases h2 : lpSymbol χ ϱ ((j : ℤ) - 1) (torusFreqVec (k - k₁)) = 0
  · simp [h2]
  exfalso
  have hi_ge : -1 ≤ i := (le_max_left _ _).trans hi_lo
  have hk₁_le : ‖torusFreqVec k₁‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
    rcases eq_or_lt_of_le hi_ge with rfl | higt
    · have hle := norm_mem_tsupport_lpSymbol_neg_one hLP h1
      linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
    · have hle := (norm_mem_tsupport_lpSymbol_nonneg hLP (by omega) h1).2
      have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two hi_hi
      linarith
  have hk₂_le : ‖torusFreqVec (k - k₁)‖ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ j := by
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [Nat.cast_zero, zero_sub] at h2
      have hle := norm_mem_tsupport_lpSymbol_neg_one hLP h2
      norm_num; linarith
    · have hle := (norm_mem_tsupport_lpSymbol_nonneg hLP (by omega) h2).2
      have hpow : (2 : ℝ) ^ ((j : ℤ) - 1) ≤ (2 : ℝ) ^ j := by
        rw [← zpow_natCast]; exact zpow_le_zpow_right₀ one_le_two (by omega)
      linarith
  have htri : ‖torusFreqVec k‖ ≤ ‖torusFreqVec k₁‖ + ‖torusFreqVec (k - k₁)‖ := by
    have heq : torusFreqVec k = torusFreqVec k₁ + torusFreqVec (k - k₁) := by
      rw [torusFreqVec_sub']; abel
    rw [heq]; exact norm_add_le _ _
  linarith

/-- Spectral localization: `lpSymbol k₀` annihilates `torusResShell j` whenever $j + 3 \le k_0$. -/
theorem lpSymbol_mul_torusResShell_val_eq_zero {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {k₀ : ℤ} {j : ℕ} (hj : (j : ℤ) + 3 ≤ k₀)
    (u v : TorusDistribution 2) (k : Fin 2 → ℤ) :
    (lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ) * (torusResShell χ ϱ j u v).val k = 0 := by
  by_cases hsym : lpSymbol χ ϱ k₀ (torusFreqVec k) = 0
  · simp [hsym]
  rw [torusResShell_val hLP]
  have hk₀0 : 0 ≤ k₀ := by omega
  have hlo := (norm_mem_tsupport_lpSymbol_nonneg hLP hk₀0 hsym).1
  have hpow : (2 : ℝ) ^ ((j : ℤ) + 3) ≤ (2 : ℝ) ^ k₀ :=
    zpow_le_zpow_right₀ one_le_two hj
  rw [zpow_add₀ (by norm_num), zpow_natCast] at hpow
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos two_pos j
  norm_num at hpow
  suffices h0 : ∀ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
      torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k = 0 by
    rw [Finset.sum_eq_zero h0, mul_zero]
  intro i hi; rw [Finset.mem_Icc] at hi
  exact torusBlockMulHat_res_eq_zero_of_norm_gt hLP hi.1 hi.2 u v (by linarith)

/-- Modewise convergence of the Bony resonant series for $\alpha + \beta > 0$. -/
theorem hasTorusResonantProduct_of_add_pos {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β)
    {u v : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u)
    (hv : MemTorusBesovHolder χ ϱ β v) :
    HasTorusResonantProduct χ ϱ u v (torusResonant χ ϱ u v) := by
  have hr : (2 : ℝ) ^ (-(α + β)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hαβ)
  let B : ℝ := 3 * (2 : ℝ) ^ (2 * |α| + |β|) *
    torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v
  have hB0 : 0 ≤ B := by
    have hu0 := torusBesovNorm_nonneg χ ϱ α u
    have hv0 := torusBesovNorm_nonneg χ ϱ β v
    dsimp only [B]; positivity
  have hterm : ∀ (k : Fin 2 → ℤ) (j : ℕ),
      ‖∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k‖ ≤
      B * ((2 : ℝ) ^ (-(α + β))) ^ j := fun k j ↦ by
    have hcard : ((Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ)).card : ℝ) ≤ 3 := by
      rw [Int.card_Icc]
      exact_mod_cast (show ((j : ℤ) + 1 - max (-1 : ℤ) ((j : ℤ) - 2)).toNat ≤ 3 by omega)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
          ‖torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k‖
        ≤ ∑ _i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
            (2 : ℝ) ^ (2 * |α| + |β|) * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v *
              ((2 : ℝ) ^ (-(α + β))) ^ j := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          have hi_ge : -1 ≤ i := (le_max_left _ _).trans hi.1
          have hi_ge2 : (j : ℤ) - 2 ≤ i := (le_max_right _ _).trans hi.1
          have h1 := norm_torusBlockMulHat_le hLP hu hv (i := i) (j := (j : ℤ) - 1)
            hi_ge (by omega) k
          have hexp : -(i : ℝ) * α + -(((j : ℤ) - 1 : ℤ) : ℝ) * β ≤
              (2 * |α| + |β|) + -(j : ℝ) * (α + β) := by
            have hji : |(j : ℝ) - (i : ℝ)| ≤ 2 := by
              have hlo' : (j : ℝ) - 2 ≤ (i : ℝ) := by exact_mod_cast hi_ge2
              have hhi' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hi.2
              rw [abs_le]; constructor <;> linarith
            have ha : ((j : ℝ) - (i : ℝ)) * α ≤ |(j : ℝ) - (i : ℝ)| * |α| :=
              (le_abs_self _).trans_eq (abs_mul _ _)
            have ha2 : |(j : ℝ) - (i : ℝ)| * |α| ≤ 2 * |α| :=
              mul_le_mul_of_nonneg_right hji (abs_nonneg α)
            have hb : β ≤ |β| := le_abs_self β
            push_cast; linarith
          have h2le : (2 : ℝ) ^ (-(i : ℝ) * α + -(((j : ℤ) - 1 : ℤ) : ℝ) * β) ≤
              (2 : ℝ) ^ (2 * |α| + |β|) * ((2 : ℝ) ^ (-(α + β))) ^ j := by
            refine (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq ?_
            rw [Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ (-(α + β))),
              ← Real.rpow_mul two_pos.le]
            congr 2; ring
          refine h1.trans ?_
          have hu0 := torusBesovNorm_nonneg χ ϱ α u
          have hv0 := torusBesovNorm_nonneg χ ϱ β v
          exact (mul_le_mul_of_nonneg_left h2le (mul_nonneg hu0 hv0)).trans_eq (by ring)
      _ = ((Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ)).card : ℝ) *
            ((2 : ℝ) ^ (2 * |α| + |β|) * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v *
              ((2 : ℝ) ^ (-(α + β))) ^ j) := by simp
      _ ≤ 3 * ((2 : ℝ) ^ (2 * |α| + |β|) * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v *
              ((2 : ℝ) ^ (-(α + β))) ^ j) := by
          have hu0 := torusBesovNorm_nonneg χ ϱ α u
          have hv0 := torusBesovNorm_nonneg χ ϱ β v
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = B * ((2 : ℝ) ^ (-(α + β))) ^ j := by dsimp only [B]; ring
  have hs_norm : ∀ k : Fin 2 → ℤ, Summable (fun j : ℕ ↦
      ‖∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k‖) := fun k ↦
    ((summable_geometric_of_lt_one (by positivity) hr).mul_left B).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (hterm k)
  have htemp : IsTemperateFourierSeq fun k : Fin 2 → ℤ ↦ ∑' j : ℕ,
      ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
        torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k := by
    refine isTemperateFourierSeq_of_bounded (C := B * (1 - (2 : ℝ) ^ (-(α + β)))⁻¹)
      (mul_nonneg hB0 (inv_nonneg.mpr (sub_nonneg.mpr hr.le))) fun k ↦ ?_
    exact (norm_tsum_le_tsum_norm (hs_norm k)).trans <|
      ((hs_norm k).tsum_le_tsum (hterm k)
        ((summable_geometric_of_lt_one (by positivity) hr).mul_left B)).trans_eq <| by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr]
  intro k
  rw [torusResonant_def, congr_fun (torusDistOfFourierSeq_val_of_temperate htemp) k]
  exact (Summable.of_norm (hs_norm k)).hasSum

/-- **Bony resonant product bound**: for $\alpha + \beta > 0$,
$\|u \circ v\|_{\mathcal{C}^{\alpha+\beta}} \le
C \|u\|_{\mathcal{C}^\alpha} \|v\|_{\mathcal{C}^\beta}$. -/
theorem exists_resonant_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u v : TorusDistribution 2},
      MemTorusBesovHolder χ ϱ α u → MemTorusBesovHolder χ ϱ β v →
        HasTorusResonantProduct χ ϱ u v (torusResonant χ ϱ u v) ∧
        MemTorusBesovHolder χ ϱ (α + β) (torusResonant χ ϱ u v) ∧
        torusBesovNorm χ ϱ (α + β) (torusResonant χ ϱ u v) ≤
          C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v := by
  have hr : (2 : ℝ) ^ (-(α + β)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hαβ)
  have h1r : 0 < 1 - (2 : ℝ) ^ (-(α + β)) := sub_pos.mpr hr
  have hK : 0 < lpKernelConst χ ϱ := lpKernelConst_pos χ ϱ
  let C : ℝ := 3 * lpKernelConst χ ϱ * (2 : ℝ) ^ (2 * |α| + |β| + 2 * (α + β)) *
    (1 - (2 : ℝ) ^ (-(α + β)))⁻¹
  refine ⟨C, by positivity, fun {u v} hu hv ↦ ?_⟩
  have hres := hasTorusResonantProduct_of_add_pos hLP hαβ hu hv
  have hu0 := torusBesovNorm_nonneg χ ϱ α u
  have hv0 := torusBesovNorm_nonneg χ ϱ β v
  let A : ℝ := 3 * lpKernelConst χ ϱ * (2 : ℝ) ^ (2 * |α| + |β|) *
    torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v
  have hA0 : 0 ≤ A := by dsimp only [A]; positivity
  have hshell_bd : ∀ {k₀ : ℤ}, -1 ≤ k₀ → ∀ (j : ℕ) (x : UnitAddTorus (Fin 2)),
      ‖torusLPBlock χ ϱ k₀ (torusResShell χ ϱ j u v) x‖ ≤
        A * ((2 : ℝ) ^ (-(α + β))) ^ j := fun {k₀} hk₀ j x ↦ by
    have hcard : ((Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ)).card : ℝ) ≤ 3 := by
      rw [Int.card_Icc]
      exact_mod_cast (show ((j : ℤ) + 1 - max (-1 : ℤ) ((j : ℤ) - 2)).toNat ≤ 3 by omega)
    have hlin : torusLPBlock χ ϱ k₀ (torusResShell χ ϱ j u v) x =
        ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
          torusLPBlock χ ϱ k₀ (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) u v) x := by
      rw [torusLPBlock_def]
      simp_rw [torusResShell_val hLP, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [torusLPBlock_def]; simp_rw [torusBlockMulDist_val hLP]
    rw [hlin]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
          ‖torusLPBlock χ ϱ k₀ (torusBlockMulDist χ ϱ i ((j : ℤ) - 1) u v) x‖
        ≤ ∑ _i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
            lpKernelConst χ ϱ * (2 : ℝ) ^ (2 * |α| + |β|) *
              torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v *
                ((2 : ℝ) ^ (-(α + β))) ^ j := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          have hi_ge : -1 ≤ i := (le_max_left _ _).trans hi.1
          have hi_ge2 : (j : ℤ) - 2 ≤ i := (le_max_right _ _).trans hi.1
          have h1 := norm_torusLPBlock_torusBlockMulDist_le hLP hk₀ u v x (i := i)
            (j := (j : ℤ) - 1)
          have hu_sup : torusLPBlockSupNorm χ ϱ i u ≤
              torusBesovNorm χ ϱ α u * (2 : ℝ) ^ (-(i : ℝ) * α) :=
            (torusLPBlockSupNorm_le_iff χ ϱ i u).mpr (hu.norm_torusLPBlock_le hi_ge)
          have hv_sup : torusLPBlockSupNorm χ ϱ ((j : ℤ) - 1) v ≤
              torusBesovNorm χ ϱ β v * (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * β) :=
            (torusLPBlockSupNorm_le_iff χ ϱ _ v).mpr (hv.norm_torusLPBlock_le (by omega))
          have hexp : -(i : ℝ) * α + -(((j : ℤ) - 1 : ℤ) : ℝ) * β ≤
              (2 * |α| + |β|) + -(j : ℝ) * (α + β) := by
            have hji : |(j : ℝ) - (i : ℝ)| ≤ 2 := by
              have hlo' : (j : ℝ) - 2 ≤ (i : ℝ) := by exact_mod_cast hi_ge2
              have hhi' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hi.2
              rw [abs_le]; constructor <;> linarith
            have ha : ((j : ℝ) - (i : ℝ)) * α ≤ |(j : ℝ) - (i : ℝ)| * |α| :=
              (le_abs_self _).trans_eq (abs_mul _ _)
            have ha2 : |(j : ℝ) - (i : ℝ)| * |α| ≤ 2 * |α| :=
              mul_le_mul_of_nonneg_right hji (abs_nonneg α)
            have hb : β ≤ |β| := le_abs_self β
            push_cast; linarith
          have h2le : (2 : ℝ) ^ (-(i : ℝ) * α) * (2 : ℝ) ^ (-(((j : ℤ) - 1 : ℤ) : ℝ) * β) ≤
              (2 : ℝ) ^ (2 * |α| + |β|) * ((2 : ℝ) ^ (-(α + β))) ^ j := by
            rw [← Real.rpow_add two_pos]
            refine (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq ?_
            rw [Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ (-(α + β))),
              ← Real.rpow_mul two_pos.le]
            congr 2; ring
          refine h1.trans ?_
          have hmul : torusLPBlockSupNorm χ ϱ i u * torusLPBlockSupNorm χ ϱ ((j : ℤ) - 1) v ≤
              (2 : ℝ) ^ (2 * |α| + |β|) * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v *
                ((2 : ℝ) ^ (-(α + β))) ^ j := by
            have hprod := mul_le_mul hu_sup hv_sup (torusLPBlockSupNorm_nonneg _ _ _ _)
              (by positivity)
            have hprod2 := mul_le_mul_of_nonneg_left h2le (mul_nonneg hu0 hv0)
            linarith
          have := mul_le_mul_of_nonneg_left hmul hK.le
          linarith
      _ = ((Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ)).card : ℝ) *
            (lpKernelConst χ ϱ * (2 : ℝ) ^ (2 * |α| + |β|) *
              torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v *
                ((2 : ℝ) ^ (-(α + β))) ^ j) := by simp
      _ ≤ 3 * (lpKernelConst χ ϱ * (2 : ℝ) ^ (2 * |α| + |β|) *
              torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v *
                ((2 : ℝ) ^ (-(α + β))) ^ j) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = A * ((2 : ℝ) ^ (-(α + β))) ^ j := by dsimp only [A]; ring
  have hpt : ∀ {k₀ : ℤ}, -1 ≤ k₀ → ∀ x : UnitAddTorus (Fin 2),
      ‖torusLPBlock χ ϱ k₀ (torusResonant χ ϱ u v) x‖ ≤
        (C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v) *
          (2 : ℝ) ^ (-(k₀ : ℝ) * (α + β)) := fun {k₀} hk₀ x ↦ by
    have hblk_hasSum : HasSum (fun j : ℕ ↦ torusLPBlock χ ϱ k₀ (torusResShell χ ϱ j u v) x)
        (torusLPBlock χ ϱ k₀ (torusResonant χ ϱ u v) x) := by
      have hterm : ∀ k ∈ torusFreqCube 2 k₀,
          HasSum (fun j : ℕ ↦ (lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ) *
            (torusResShell χ ϱ j u v).val k * mFourier k x)
            ((lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ) *
              (torusResonant χ ϱ u v).val k * mFourier k x) := fun k _ ↦ by
        have hk := ((hres k).mul_left (lpSymbol χ ϱ k₀ (torusFreqVec k) : ℂ)).mul_right
          (mFourier k x)
        simpa only [torusResShell_val hLP] using hk
      have hfin := hasSum_sum hterm
      simpa only [torusLPBlock_def] using hfin
    rw [← hblk_hasSum.tsum_eq]
    let N₀ : ℕ := (k₀ - 2).toNat
    have hzero : ∀ j < N₀, torusLPBlock χ ϱ k₀ (torusResShell χ ϱ j u v) x = 0 := fun j hj ↦ by
      rw [torusLPBlock_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [lpSymbol_mul_torusResShell_val_eq_zero hLP (by omega) u v k, zero_mul]
    have hshift : ∑' j : ℕ, torusLPBlock χ ϱ k₀ (torusResShell χ ϱ j u v) x =
        ∑' m : ℕ, torusLPBlock χ ϱ k₀ (torusResShell χ ϱ (m + N₀) u v) x := by
      rw [← hblk_hasSum.summable.sum_add_tsum_nat_add N₀,
        Finset.sum_eq_zero (fun j hj ↦ hzero j (Finset.mem_range.mp hj)), zero_add]
    rw [hshift]
    have hbd_m : ∀ m : ℕ,
        ‖torusLPBlock χ ϱ k₀ (torusResShell χ ϱ (m + N₀) u v) x‖ ≤
          (A * ((2 : ℝ) ^ (-(α + β))) ^ N₀) * ((2 : ℝ) ^ (-(α + β))) ^ m := fun m ↦
      (hshell_bd hk₀ (m + N₀) x).trans_eq (by rw [pow_add]; ring)
    have hs_m : Summable (fun m : ℕ ↦
        ‖torusLPBlock χ ϱ k₀ (torusResShell χ ϱ (m + N₀) u v) x‖) :=
      ((summable_geometric_of_lt_one (by positivity) hr).mul_left _).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) hbd_m
    have hN₀_le : ((2 : ℝ) ^ (-(α + β))) ^ N₀ ≤
        (2 : ℝ) ^ (2 * (α + β)) * (2 : ℝ) ^ (-(k₀ : ℝ) * (α + β)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(α + β))), ← Real.rpow_mul two_pos.le,
        ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hge : (k₀ : ℝ) - 2 ≤ (N₀ : ℝ) := by exact_mod_cast (show k₀ - 2 ≤ (N₀ : ℤ) by omega)
      nlinarith
    calc ‖∑' m : ℕ, torusLPBlock χ ϱ k₀ (torusResShell χ ϱ (m + N₀) u v) x‖
        ≤ ∑' m : ℕ, ‖torusLPBlock χ ϱ k₀ (torusResShell χ ϱ (m + N₀) u v) x‖ :=
          norm_tsum_le_tsum_norm hs_m
      _ ≤ (A * ((2 : ℝ) ^ (-(α + β))) ^ N₀) * (1 - (2 : ℝ) ^ (-(α + β)))⁻¹ :=
          (hs_m.tsum_le_tsum hbd_m
            ((summable_geometric_of_lt_one (by positivity) hr).mul_left _)).trans_eq <| by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr]
      _ ≤ (A * ((2 : ℝ) ^ (2 * (α + β)) * (2 : ℝ) ^ (-(k₀ : ℝ) * (α + β)))) *
            (1 - (2 : ℝ) ^ (-(α + β)))⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN₀_le hA0)
            (inv_nonneg.mpr h1r.le)
      _ = (C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v) *
            (2 : ℝ) ^ (-(k₀ : ℝ) * (α + β)) := by
          dsimp only [C, A]
          rw [show (2 : ℝ) ^ (2 * |α| + |β| + 2 * (α + β)) =
            (2 : ℝ) ^ (2 * |α| + |β|) * (2 : ℝ) ^ (2 * (α + β)) from
              Real.rpow_add two_pos _ _]
          ring
  exact ⟨hres,
    ⟨C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v, by positivity,
      fun _ hk₀ x ↦ hpt hk₀ x⟩,
    torusBesovNorm_le_of_bound fun _ hk₀ x ↦ hpt hk₀ x⟩

/-- Symmetry of the Bony resonant product $u \circ v = v \circ u$ when $\alpha + \beta > 0$. -/
theorem torusResonant_comm {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β)
    {u v : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u)
    (hv : MemTorusBesovHolder χ ϱ β v) :
    torusResonant χ ϱ u v = torusResonant χ ϱ v u := by
  have h1 := hasTorusResonantProduct_of_add_pos hLP hαβ hu hv
  have h2 := hasTorusResonantProduct_of_add_pos hLP (by linarith : 0 < β + α) hv hu
  ext k
  have hdiff : ∀ N : ℕ,
      (∑ j ∈ Finset.range (N + 1),
        ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
          torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k) -
      (∑ j ∈ Finset.range (N + 1),
        ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
          torusBlockMulHat χ ϱ i ((j : ℤ) - 1) v u k) =
      torusBlockMulHat χ ϱ (N : ℤ) ((N : ℤ) - 1) u v k -
        torusBlockMulHat χ ϱ ((N : ℤ) - 1) (N : ℤ) u v k := by
    intro N
    induction N with
    | zero =>
      change (∑ j ∈ Finset.range 1,
        ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
          torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k) -
        (∑ j ∈ Finset.range 1,
          ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
            torusBlockMulHat χ ϱ i ((j : ℤ) - 1) v u k) = _
      simp only [Finset.sum_range_one, Nat.cast_zero, zero_sub]
      rw [show max (-1 : ℤ) (-2) = -1 by omega, show Finset.Icc (-1 : ℤ) 0 = {-1, 0} by decide,
        Finset.sum_pair (by omega : (-1 : ℤ) ≠ 0), Finset.sum_pair (by omega : (-1 : ℤ) ≠ 0),
        pamBlockMulHat_comm hLP (-1) (-1) v u k, pamBlockMulHat_comm hLP 0 (-1) v u k]
      ring
    | succ M ih =>
      rw [Finset.sum_range_succ (n := M + 1), Finset.sum_range_succ (n := M + 1)]
      have hIcc : Finset.Icc (max (-1 : ℤ) (((M + 1 : ℕ) : ℤ) - 2)) ((M + 1 : ℕ) : ℤ) =
          {(M : ℤ) - 1, (M : ℤ), (M : ℤ) + 1} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        push_cast; omega
      have hnotmem : ((M : ℤ) - 1) ∉ ({(M : ℤ), (M : ℤ) + 1} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_pair (by omega),
        Finset.sum_insert hnotmem, Finset.sum_pair (by omega)]
      have hcast : (((M + 1 : ℕ) : ℤ) - 1) = (M : ℤ) := by omega
      rw [hcast, pamBlockMulHat_comm hLP ((M : ℤ) - 1) (M : ℤ) v u k,
        pamBlockMulHat_comm hLP (M : ℤ) (M : ℤ) v u k,
        pamBlockMulHat_comm hLP ((M : ℤ) + 1) (M : ℤ) v u k]
      have hcast2 : ((M + 1 : ℕ) : ℤ) = (M : ℤ) + 1 := by omega
      rw [hcast2]
      linear_combination ih
  have ht_sub : Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range (N + 1),
        ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
          torusBlockMulHat χ ϱ i ((j : ℤ) - 1) u v k) -
      (∑ j ∈ Finset.range (N + 1),
        ∑ i ∈ Finset.Icc (max (-1 : ℤ) ((j : ℤ) - 2)) (j : ℤ),
          torusBlockMulHat χ ϱ i ((j : ℤ) - 1) v u k))
      atTop (𝓝 ((torusResonant χ ϱ u v).val k - (torusResonant χ ϱ v u).val k)) :=
    ((h1 k).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub
      ((h2 k).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have hr : (2 : ℝ) ^ (-(α + β)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hαβ)
  have ht_zero : Tendsto (fun N : ℕ ↦
      torusBlockMulHat χ ϱ (N : ℤ) ((N : ℤ) - 1) u v k -
        torusBlockMulHat χ ϱ ((N : ℤ) - 1) (N : ℤ) u v k) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun N : ℕ ↦
        torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v *
          ((2 : ℝ) ^ β + (2 : ℝ) ^ α) * ((2 : ℝ) ^ (-(α + β))) ^ N) atTop (𝓝 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul
        (torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v * ((2 : ℝ) ^ β + (2 : ℝ) ^ α))
      rwa [mul_zero] at h
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ ?_) ht0)
    have hb1 := norm_torusBlockMulHat_le hLP hu hv (i := (N : ℤ)) (j := (N : ℤ) - 1)
      (by omega) (by omega) k
    have hb2 := norm_torusBlockMulHat_le hLP hu hv (i := (N : ℤ) - 1) (j := (N : ℤ))
      (by omega) (by omega) k
    have he1 : (2 : ℝ) ^ (-((N : ℤ) : ℝ) * α + -(((N : ℤ) - 1 : ℤ) : ℝ) * β) =
        (2 : ℝ) ^ β * ((2 : ℝ) ^ (-(α + β))) ^ N := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(α + β))), ← Real.rpow_mul two_pos.le,
        ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    have he2 : (2 : ℝ) ^ (-(((N : ℤ) - 1 : ℤ) : ℝ) * α + -((N : ℤ) : ℝ) * β) =
        (2 : ℝ) ^ α * ((2 : ℝ) ^ (-(α + β))) ^ N := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(α + β))), ← Real.rpow_mul two_pos.le,
        ← Real.rpow_add two_pos]
      congr 1; push_cast; ring
    rw [he1] at hb1; rw [he2] at hb2
    calc ‖torusBlockMulHat χ ϱ (N : ℤ) ((N : ℤ) - 1) u v k -
            torusBlockMulHat χ ϱ ((N : ℤ) - 1) (N : ℤ) u v k‖
        ≤ ‖torusBlockMulHat χ ϱ (N : ℤ) ((N : ℤ) - 1) u v k‖ +
            ‖torusBlockMulHat χ ϱ ((N : ℤ) - 1) (N : ℤ) u v k‖ := norm_sub_le _ _
      _ ≤ torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v * ((2 : ℝ) ^ β + (2 : ℝ) ^ α) *
            ((2 : ℝ) ^ (-(α + β))) ^ N := by linarith
  simp_rw [hdiff] at ht_sub
  exact sub_eq_zero.mp (tendsto_nhds_unique ht_sub ht_zero)

theorem torusResonant_add_left {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β)
    {u₁ u₂ v : TorusDistribution 2} (hu₁ : MemTorusBesovHolder χ ϱ α u₁)
    (hu₂ : MemTorusBesovHolder χ ϱ α u₂) (hv : MemTorusBesovHolder χ ϱ β v) :
    torusResonant χ ϱ (u₁ + u₂) v = torusResonant χ ϱ u₁ v + torusResonant χ ϱ u₂ v := by
  refine (HasTorusResonantProduct.eq_torusResonant (fun k ↦ ?_)).symm
  have h1 := hasTorusResonantProduct_of_add_pos hLP hαβ hu₁ hv k
  have h2 := hasTorusResonantProduct_of_add_pos hLP hαβ hu₂ hv k
  simpa only [Submodule.coe_add, Pi.add_apply, torusBlockMulHat_add_left, Finset.sum_add_distrib]
    using h1.add h2

theorem torusResonant_add_right {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β)
    {u v₁ v₂ : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u)
    (hv₁ : MemTorusBesovHolder χ ϱ β v₁) (hv₂ : MemTorusBesovHolder χ ϱ β v₂) :
    torusResonant χ ϱ u (v₁ + v₂) = torusResonant χ ϱ u v₁ + torusResonant χ ϱ u v₂ := by
  refine (HasTorusResonantProduct.eq_torusResonant (fun k ↦ ?_)).symm
  have h1 := hasTorusResonantProduct_of_add_pos hLP hαβ hu hv₁ k
  have h2 := hasTorusResonantProduct_of_add_pos hLP hαβ hu hv₂ k
  simpa only [Submodule.coe_add, Pi.add_apply, torusBlockMulHat_add_right, Finset.sum_add_distrib]
    using h1.add h2

theorem torusResonant_sub_left {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β)
    {u₁ u₂ v : TorusDistribution 2} (hu₁ : MemTorusBesovHolder χ ϱ α u₁)
    (hu₂ : MemTorusBesovHolder χ ϱ α u₂) (hv : MemTorusBesovHolder χ ϱ β v) :
    torusResonant χ ϱ (u₁ - u₂) v = torusResonant χ ϱ u₁ v - torusResonant χ ϱ u₂ v := by
  refine (HasTorusResonantProduct.eq_torusResonant (fun k ↦ ?_)).symm
  have h1 := hasTorusResonantProduct_of_add_pos hLP hαβ hu₁ hv k
  have h2 := hasTorusResonantProduct_of_add_pos hLP hαβ hu₂ hv k
  simpa only [Submodule.coe_sub, Pi.sub_apply, torusBlockMulHat_sub_left, Finset.sum_sub_distrib]
    using h1.sub h2

theorem torusResonant_sub_right {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β)
    {u v₁ v₂ : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u)
    (hv₁ : MemTorusBesovHolder χ ϱ β v₁) (hv₂ : MemTorusBesovHolder χ ϱ β v₂) :
    torusResonant χ ϱ u (v₁ - v₂) = torusResonant χ ϱ u v₁ - torusResonant χ ϱ u v₂ := by
  refine (HasTorusResonantProduct.eq_torusResonant (fun k ↦ ?_)).symm
  have h1 := hasTorusResonantProduct_of_add_pos hLP hαβ hu hv₁ k
  have h2 := hasTorusResonantProduct_of_add_pos hLP hαβ hu hv₂ k
  simpa only [Submodule.coe_sub, Pi.sub_apply, torusBlockMulHat_sub_right, Finset.sum_sub_distrib]
    using h1.sub h2

theorem torusResonant_smul_left {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β) (c : ℂ)
    {u v : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u)
    (hv : MemTorusBesovHolder χ ϱ β v) :
    torusResonant χ ϱ (c • u) v = c • torusResonant χ ϱ u v := by
  refine (HasTorusResonantProduct.eq_torusResonant (fun k ↦ ?_)).symm
  have h1 := (hasTorusResonantProduct_of_add_pos hLP hαβ hu hv k).mul_left c
  simpa only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, torusBlockMulHat_smul_left,
    Finset.mul_sum] using h1

theorem torusResonant_smul_right {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β) (c : ℂ)
    {u v : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u)
    (hv : MemTorusBesovHolder χ ϱ β v) :
    torusResonant χ ϱ u (c • v) = c • torusResonant χ ϱ u v := by
  refine (HasTorusResonantProduct.eq_torusResonant (fun k ↦ ?_)).symm
  have h1 := (hasTorusResonantProduct_of_add_pos hLP hαβ hu hv k).mul_left c
  simpa only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, torusBlockMulHat_smul_right,
    Finset.mul_sum] using h1

end ResonantBounds

section YoungProductBounds

/-- Symmetry of the Bony–Young product $u \cdot v = v \cdot u$ when $\alpha + \beta > 0$. -/
theorem torusProduct_comm {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β)
    {u v : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u)
    (hv : MemTorusBesovHolder χ ϱ β v) :
    torusProduct χ ϱ u v = torusProduct χ ϱ v u := by
  rw [torusProduct_def, torusProduct_def, torusResonant_comm hLP hαβ hu hv]; abel

theorem torusProduct_add_left {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β)
    {u₁ u₂ v : TorusDistribution 2} (hu₁ : MemTorusBesovHolder χ ϱ α u₁)
    (hu₂ : MemTorusBesovHolder χ ϱ α u₂) (hv : MemTorusBesovHolder χ ϱ β v) :
    torusProduct χ ϱ (u₁ + u₂) v = torusProduct χ ϱ u₁ v + torusProduct χ ϱ u₂ v := by
  rw [torusProduct_def, torusProduct_def, torusProduct_def,
    torusParaproduct_add_left hLP hu₁ hu₂ hv, torusParaproduct_add_right hLP hv hu₁ hu₂,
    torusResonant_add_left hLP hαβ hu₁ hu₂ hv]; abel

theorem torusProduct_add_right {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β)
    {u v₁ v₂ : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u)
    (hv₁ : MemTorusBesovHolder χ ϱ β v₁) (hv₂ : MemTorusBesovHolder χ ϱ β v₂) :
    torusProduct χ ϱ u (v₁ + v₂) = torusProduct χ ϱ u v₁ + torusProduct χ ϱ u v₂ := by
  rw [torusProduct_def, torusProduct_def, torusProduct_def,
    torusParaproduct_add_right hLP hu hv₁ hv₂, torusParaproduct_add_left hLP hv₁ hv₂ hu,
    torusResonant_add_right hLP hαβ hu hv₁ hv₂]; abel

theorem torusProduct_sub_left {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β)
    {u₁ u₂ v : TorusDistribution 2} (hu₁ : MemTorusBesovHolder χ ϱ α u₁)
    (hu₂ : MemTorusBesovHolder χ ϱ α u₂) (hv : MemTorusBesovHolder χ ϱ β v) :
    torusProduct χ ϱ (u₁ - u₂) v = torusProduct χ ϱ u₁ v - torusProduct χ ϱ u₂ v := by
  rw [torusProduct_def, torusProduct_def, torusProduct_def,
    torusParaproduct_sub_left hLP hu₁ hu₂ hv, torusParaproduct_sub_right hLP hv hu₁ hu₂,
    torusResonant_sub_left hLP hαβ hu₁ hu₂ hv]; abel

theorem torusProduct_sub_right {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β)
    {u v₁ v₂ : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u)
    (hv₁ : MemTorusBesovHolder χ ϱ β v₁) (hv₂ : MemTorusBesovHolder χ ϱ β v₂) :
    torusProduct χ ϱ u (v₁ - v₂) = torusProduct χ ϱ u v₁ - torusProduct χ ϱ u v₂ := by
  rw [torusProduct_def, torusProduct_def, torusProduct_def,
    torusParaproduct_sub_right hLP hu hv₁ hv₂, torusParaproduct_sub_left hLP hv₁ hv₂ hu,
    torusResonant_sub_right hLP hαβ hu hv₁ hv₂]; abel

theorem torusProduct_smul_left {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β) (c : ℂ)
    {u v : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u)
    (hv : MemTorusBesovHolder χ ϱ β v) :
    torusProduct χ ϱ (c • u) v = c • torusProduct χ ϱ u v := by
  rw [torusProduct_def, torusProduct_def, torusParaproduct_smul_left hLP c hu hv,
    torusParaproduct_smul_right hLP c hv hu, torusResonant_smul_left hLP hαβ c hu hv,
    smul_add, smul_add]

theorem torusProduct_smul_right {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β) (c : ℂ)
    {u v : TorusDistribution 2} (hu : MemTorusBesovHolder χ ϱ α u)
    (hv : MemTorusBesovHolder χ ϱ β v) :
    torusProduct χ ϱ u (c • v) = c • torusProduct χ ϱ u v := by
  rw [torusProduct_def, torusProduct_def, torusParaproduct_smul_right hLP c hu hv,
    torusParaproduct_smul_left hLP c hv hu, torusResonant_smul_right hLP hαβ c hu hv,
    smul_add, smul_add]

private lemma exists_young_product_pos_left {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hα : 0 < α) (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u v : TorusDistribution 2},
      MemTorusBesovHolder χ ϱ α u → MemTorusBesovHolder χ ϱ β v →
        MemTorusBesovHolder χ ϱ (min α β) (torusProduct χ ϱ u v) ∧
        torusBesovNorm χ ϱ (min α β) (torusProduct χ ϱ u v) ≤
          C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v := by
  obtain ⟨C₁, hC₁, hp₁⟩ := exists_paraproduct_pos_const hLP hα β
  obtain ⟨C₃, hC₃, hres⟩ := exists_resonant_const hLP hαβ
  have hle_b : min α β ≤ β := min_le_right α β
  have hle_a : min α β ≤ α := min_le_left α β
  have hle_ab : min α β ≤ α + β := by
    rcases le_total α β with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hvu : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {u v : TorusDistribution 2},
      MemTorusBesovHolder χ ϱ α u → MemTorusBesovHolder χ ϱ β v →
        MemTorusBesovHolder χ ϱ (min α β) (torusParaproduct χ ϱ v u) ∧
        torusBesovNorm χ ϱ (min α β) (torusParaproduct χ ϱ v u) ≤
          C₂ * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v := by
    rcases lt_trichotomy β 0 with hβneg | rfl | hβpos
    · obtain ⟨C₂, hC₂, hp₂⟩ := exists_paraproduct_neg_const hLP hβneg α
      refine ⟨(2 : ℝ) ^ (β + α - min α β) * C₂, by positivity, fun {u v} hu hv ↦ ?_⟩
      obtain ⟨hm, hb⟩ := hp₂ hv hu
      have hle : min α β ≤ β + α := by linarith
      refine ⟨hm.mono hle, (torusBesovNorm_le_of_le hle hm).trans ?_⟩
      exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
    · obtain ⟨C₂, hC₂, hp₂⟩ := exists_paraproduct_neg_const hLP (α := -(α / 2)) (by linarith) α
      refine ⟨(2 : ℝ) ^ (-(α / 2) + α - min α 0) * C₂ * (2 : ℝ) ^ (0 - -(α / 2)), by positivity,
        fun {u v} hu hv ↦ ?_⟩
      have hv' : MemTorusBesovHolder χ ϱ (-(α / 2)) v := hv.mono (by linarith)
      obtain ⟨hm, hb⟩ := hp₂ hv' hu
      have hle : min α 0 ≤ -(α / 2) + α := by simp [min_eq_right hα.le]; linarith
      have hv_norm : torusBesovNorm χ ϱ (-(α / 2)) v ≤
          (2 : ℝ) ^ (0 - -(α / 2)) * torusBesovNorm χ ϱ 0 v :=
        torusBesovNorm_le_of_le (by linarith) hv
      refine ⟨hm.mono hle, (torusBesovNorm_le_of_le hle hm).trans ?_⟩
      have h1 : C₂ * torusBesovNorm χ ϱ (-(α / 2)) v * torusBesovNorm χ ϱ α u ≤
          C₂ * ((2 : ℝ) ^ (0 - -(α / 2)) * torusBesovNorm χ ϱ 0 v) * torusBesovNorm χ ϱ α u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_norm hC₂.le)
          (torusBesovNorm_nonneg _ _ _ _)
      exact (mul_le_mul_of_nonneg_left (hb.trans h1) (by positivity)).trans_eq (by ring)
    · obtain ⟨C₂, hC₂, hp₂⟩ := exists_paraproduct_pos_const hLP hβpos α
      refine ⟨(2 : ℝ) ^ (α - min α β) * C₂, by positivity, fun {u v} hu hv ↦ ?_⟩
      obtain ⟨hm, hb⟩ := hp₂ hv hu
      refine ⟨hm.mono hle_a, (torusBesovNorm_le_of_le hle_a hm).trans ?_⟩
      exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)
  obtain ⟨C₂, hC₂, hp₂⟩ := hvu
  let C : ℝ := (2 : ℝ) ^ (β - min α β) * C₁ + C₂ + (2 : ℝ) ^ (α + β - min α β) * C₃
  refine ⟨C, by positivity, fun {u v} hu hv ↦ ?_⟩
  obtain ⟨hm1, hb1⟩ := hp₁ hu hv
  obtain ⟨hm2, hb2⟩ := hp₂ hu hv
  obtain ⟨_, hm3, hb3⟩ := hres hu hv
  have hm1' := hm1.mono hle_b
  have hm3' := hm3.mono hle_ab
  rw [torusProduct_def]
  refine ⟨(hm1'.add hm2).add hm3', ?_⟩
  have htri1 := torusBesovNorm_add_le (min α β) (hm1'.add hm2) hm3'
  have htri2 := torusBesovNorm_add_le (min α β) hm1' hm2
  have hb1' : torusBesovNorm χ ϱ (min α β) (torusParaproduct χ ϱ u v) ≤
      (2 : ℝ) ^ (β - min α β) * C₁ * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v :=
    (torusBesovNorm_le_of_le hle_b hm1).trans
      ((mul_le_mul_of_nonneg_left hb1 (by positivity)).trans_eq (by ring))
  have hb3' : torusBesovNorm χ ϱ (min α β) (torusResonant χ ϱ u v) ≤
      (2 : ℝ) ^ (α + β - min α β) * C₃ * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v :=
    (torusBesovNorm_le_of_le hle_ab hm3).trans
      ((mul_le_mul_of_nonneg_left hb3 (by positivity)).trans_eq (by ring))
  dsimp only [C]; linarith

/-- **Bony–Young product theorem** on $\mathbb{T}^2$: whenever $\alpha + \beta > 0$,
$\|u \cdot v\|_{\mathcal{C}^{\min(\alpha,\beta)}} \le C \|u\|_{\mathcal{C}^\alpha}
\|v\|_{\mathcal{C}^\beta}$. -/
theorem exists_young_product_const {χ ϱ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hLP : IsDyadicLPPartition 2 χ ϱ) {α β : ℝ} (hαβ : 0 < α + β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u v : TorusDistribution 2},
      MemTorusBesovHolder χ ϱ α u → MemTorusBesovHolder χ ϱ β v →
        MemTorusBesovHolder χ ϱ (min α β) (torusProduct χ ϱ u v) ∧
        torusBesovNorm χ ϱ (min α β) (torusProduct χ ϱ u v) ≤
          C * torusBesovNorm χ ϱ α u * torusBesovNorm χ ϱ β v := by
  by_cases hα : 0 < α
  · exact exists_young_product_pos_left hLP hα hαβ
  · have hβ : 0 < β := by linarith
    obtain ⟨C, hC, hbd⟩ := exists_young_product_pos_left hLP hβ (by linarith : 0 < β + α)
    refine ⟨C, hC, fun {u v} hu hv ↦ ?_⟩
    rw [torusProduct_comm hLP hαβ hu hv, min_comm]
    obtain ⟨hm, hb⟩ := hbd hv hu
    exact ⟨hm, hb.trans_eq (by ring)⟩

end YoungProductBounds

end ProbabilityTheory

