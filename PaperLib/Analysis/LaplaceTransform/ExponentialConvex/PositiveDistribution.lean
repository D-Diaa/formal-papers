module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Positive Distributions on $\mathbb{R}$ and Schwartz–Riesz Measure Representation

This module proves the Schwartz–Riesz positive distribution theorem on $\mathbb{R}$: every positive
$\mathbb{R}$-linear functional $\Lambda : \mathcal{D}(\mathbb{R}, \mathbb{R}) \to \mathbb{R}$
(and its Hermitian $\mathbb{C}$-linear counterpart on $\mathcal{D}(\mathbb{R}, \mathbb{C})$) is
automatically of order zero and is represented by a unique locally finite Borel measure $\mu$ on
$\mathbb{R}$, constructed by extending $\Lambda$ along smooth compactly supported mollifications to
$C_c(\mathbb{R}, \mathbb{R})$ and applying the Riesz–Markov–Kakutani theorem.

## Main declarations

- `plateauTestFunction`, `mollifierBump`, `mollifyCompactlySupported`,
  `extendPositiveLinearToCompactlySupported`: smooth plateau cutoffs, approximate-identity bumps,
  compactly supported mollification into $\mathcal{D}(\mathbb{R}, \mathbb{R})$, and positive linear
  extension to $C_c(\mathbb{R}, \mathbb{R})$.
- `existsUnique_measure_of_positiveLinear_testFunction`,
  `ofRealTestFunction`, `reTestFunction`, `imTestFunction`,
  `existsUnique_measure_of_positiveComplexLinear_testFunction`: Schwartz–Riesz representation and
  uniqueness of locally finite Borel measures for real and complex positive distributions on
  $\mathbb{R}$.
-/

@[expose] public section

section SchwartzRieszReal

open Set Filter MeasureTheory ContinuousLinearMap
open scoped CompactlySupported Distributions

/-- Smooth plateau test function $\chi_R \in \mathcal{D}(\mathbb{R}, \mathbb{R})$ for $R > 0$,
equal to $1$ on $[-R, R]$, valued in $[0, 1]$, and supported in $[-(R + 1), R + 1]$. -/
noncomputable def plateauTestFunction {R : ℝ} (hR : 0 < R) : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) :=
  let b : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
  ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩

/-- Pointwise evaluation of `plateauTestFunction`. -/
@[simp, grind =]
theorem plateauTestFunction_apply {R : ℝ} (hR : 0 < R) (x : ℝ) :
    plateauTestFunction hR x =
      (⟨R, R + 1, hR, by linarith⟩ : ContDiffBump (0 : ℝ)) x :=
  rfl

/-- Unfolding lemma for `plateauTestFunction`. -/
lemma plateauTestFunction_def {R : ℝ} (hR : 0 < R) :
    plateauTestFunction hR =
      let b : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by linarith⟩
      ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩ :=
  rfl

/-- Pointwise nonnegativity of `plateauTestFunction`. -/
theorem plateauTestFunction_nonneg {R : ℝ} (hR : 0 < R) (x : ℝ) :
    0 ≤ plateauTestFunction hR x := by
  rw [plateauTestFunction_apply]
  exact ContDiffBump.nonneg' _ x

/-- On $[-R, R]$, `plateauTestFunction` evaluates to $1$. -/
theorem plateauTestFunction_eq_one_of_mem_Icc {R : ℝ} (hR : 0 < R) {x : ℝ}
    (hx : x ∈ Icc (-R) R) :
    plateauTestFunction hR x = 1 := by
  rw [plateauTestFunction_apply]
  refine ContDiffBump.one_of_mem_closedBall _ ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact abs_le.mpr hx

/-- For any positive linear functional
$\Lambda : \mathcal{D}(\mathbb{R}, \mathbb{R}) \to \mathbb{R}$, if
$u \in \mathcal{D}(\mathbb{R}, \mathbb{R})$ has $\mathrm{tsupport}\,u \subseteq [-R, R]$ ($R > 0$)
and $|u(x)| \le M$ ($M \ge 0$) everywhere, then $|\Lambda(u)| \le M \, \Lambda(\chi_R)$. -/
theorem abs_apply_le_of_tsupport_subset_Icc
    (Λ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ v : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ), (∀ x, 0 ≤ v x) → 0 ≤ Λ v)
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)} (hu_supp : tsupport u ⊆ Icc (-R) R)
    (hu_bnd : ∀ x, |u x| ≤ M) :
    |Λ u| ≤ M * Λ (plateauTestFunction hR) := by
  have hχ_one : ∀ x ∈ Icc (-R) R, plateauTestFunction hR x = 1 := fun _ ↦
    plateauTestFunction_eq_one_of_mem_Icc hR
  have hχ_nonneg : ∀ x, 0 ≤ plateauTestFunction hR x := plateauTestFunction_nonneg hR
  have hsub_pos : ∀ x, 0 ≤ (M • plateauTestFunction hR - u) x := by
    intro x
    simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ Icc (-R) R
    · rw [hχ_one x hx, mul_one]
      linarith [(abs_le.mp (hu_bnd x)).2]
    · have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hu_supp hm)
      rw [hu0, sub_zero]
      exact mul_nonneg hM (hχ_nonneg x)
  have hadd_pos : ∀ x, 0 ≤ (M • plateauTestFunction hR + u) x := by
    intro x
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ Icc (-R) R
    · rw [hχ_one x hx, mul_one]
      linarith [(abs_le.mp (hu_bnd x)).1]
    · have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hu_supp hm)
      rw [hu0, add_zero]
      exact mul_nonneg hM (hχ_nonneg x)
  have h1 := hpos _ hsub_pos
  have h2 := hpos _ hadd_pos
  rw [map_sub, map_smul, smul_eq_mul] at h1
  rw [map_add, map_smul, smul_eq_mul] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Standard smooth bump at $0$ with inner radius $1 / (2(n + 1))$ and outer radius
$1 / (n + 1)$. -/
noncomputable def mollifierBump (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity,
    div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)⟩

/-- The inner radius of `mollifierBump n` is $1 / (2(n + 1))$. -/
@[simp, grind =]
lemma mollifierBump_rIn (n : ℕ) : (mollifierBump n).rIn = 1 / (2 * ((n : ℝ) + 1)) := rfl

/-- The outer radius of `mollifierBump n` is $1 / (n + 1)$. -/
@[simp, grind =]
lemma mollifierBump_rOut (n : ℕ) : (mollifierBump n).rOut = 1 / ((n : ℝ) + 1) := rfl

/-- Unfolding lemma for `mollifierBump`. -/
lemma mollifierBump_def (n : ℕ) :
    mollifierBump n = ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity,
      div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)⟩ := rfl

/-- Smooth compactly supported mollification $g_n \in \mathcal{D}(\mathbb{R}, \mathbb{R})$ of
$g \in C_c(\mathbb{R}, \mathbb{R})$ at scale $1 / (n + 1)$. -/
noncomputable def mollifyCompactlySupported (n : ℕ) (g : C_c(ℝ, ℝ)) :
    𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) :=
  ⟨convolution ((mollifierBump n).normed volume) g (lsmul ℝ ℝ) volume,
    (mollifierBump n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (mollifierBump n).contDiff_normed g.continuous.locallyIntegrable,
    (mollifierBump n).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) g.hasCompactSupport,
    subset_univ _⟩

/-- Pointwise integral formula for `mollifyCompactlySupported`. -/
@[simp, grind =]
theorem mollifyCompactlySupported_apply (n : ℕ) (g : C_c(ℝ, ℝ)) (x : ℝ) :
    mollifyCompactlySupported n g x =
      ∫ t : ℝ, (mollifierBump n).normed volume t * g (x - t) :=
  rfl

/-- Unfolding lemma for `mollifyCompactlySupported`. -/
lemma mollifyCompactlySupported_def (n : ℕ) (g : C_c(ℝ, ℝ)) :
    mollifyCompactlySupported n g =
      ⟨convolution ((mollifierBump n).normed volume) g (lsmul ℝ ℝ) volume,
        (mollifierBump n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
          (mollifierBump n).contDiff_normed g.continuous.locallyIntegrable,
        (mollifierBump n).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) g.hasCompactSupport,
        subset_univ _⟩ :=
  rfl

/-- Mollification of the zero compactly supported function is zero. -/
@[simp, grind =]
lemma mollifyCompactlySupported_zero (n : ℕ) : mollifyCompactlySupported n 0 = 0 := by
  ext x; simp

/-- Integrability of the mollification integrand $t \mapsto \varphi_n(t) g(x - t)$ for
$g \in C_c(\mathbb{R}, \mathbb{R})$. -/
theorem integrable_mollifierBump_mul_shift (n : ℕ) (g : C_c(ℝ, ℝ)) (x : ℝ) :
    Integrable (fun t : ℝ ↦ (mollifierBump n).normed volume t * g (x - t)) volume :=
  (((mollifierBump n).contDiff_normed (n := 0)).continuous.mul
    (g.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (mollifierBump n).hasCompactSupport_normed.mul_right

/-- Additivity of `mollifyCompactlySupported` in $g \in C_c(\mathbb{R}, \mathbb{R})$. -/
theorem mollifyCompactlySupported_add (n : ℕ) (g₁ g₂ : C_c(ℝ, ℝ)) :
    mollifyCompactlySupported n (g₁ + g₂) =
      mollifyCompactlySupported n g₁ + mollifyCompactlySupported n g₂ := by
  ext x
  simp only [_root_.add_apply, mollifyCompactlySupported_apply,
    CompactlySupportedContinuousMap.coe_add, Pi.add_apply, mul_add]
  exact integral_add (integrable_mollifierBump_mul_shift n g₁ x)
    (integrable_mollifierBump_mul_shift n g₂ x)

/-- Scalar homogeneity of `mollifyCompactlySupported` in $g \in C_c(\mathbb{R}, \mathbb{R})$. -/
theorem mollifyCompactlySupported_smul (n : ℕ) (c : ℝ) (g : C_c(ℝ, ℝ)) :
    mollifyCompactlySupported n (c • g) = c • mollifyCompactlySupported n g := by
  ext x
  exact congrFun (convolution_smul (L := lsmul ℝ ℝ)) x

/-- Order preservation of `mollifyCompactlySupported`: if $g_1 \le g_2$, then
the difference of `mollifyCompactlySupported` values at $g_2$ and $g_1$ is pointwise nonnegative. -/
theorem mollifyCompactlySupported_sub_nonneg (n : ℕ) {g₁ g₂ : C_c(ℝ, ℝ)} (hle : g₁ ≤ g₂)
    (x : ℝ) :
    0 ≤ (mollifyCompactlySupported n g₂ - mollifyCompactlySupported n g₁) x := by
  simp only [_root_.sub_apply, mollifyCompactlySupported_apply]
  rw [← integral_sub (integrable_mollifierBump_mul_shift n g₂ x)
    (integrable_mollifierBump_mul_shift n g₁ x)]
  refine integral_nonneg fun t ↦ ?_
  dsimp only
  rw [← mul_sub]
  exact mul_nonneg ((mollifierBump n).nonneg_normed t) (sub_nonneg.mpr (hle (x - t)))

/-- If $\mathrm{tsupport}\,g \subseteq [-R_0, R_0]$, then for every $n \in \mathbb{N}$ the
mollification `mollifyCompactlySupported` of $(n, g)$ has topological support inside
$[-(R_0 + 1), R_0 + 1]$. -/
theorem tsupport_mollifyCompactlySupported_subset {g : C_c(ℝ, ℝ)} {R₀ : ℝ}
    (hg : tsupport g ⊆ Icc (-R₀) R₀) (n : ℕ) :
    tsupport (mollifyCompactlySupported n g) ⊆ Icc (-(R₀ + 1)) (R₀ + 1) := by
  let φ := mollifierBump n
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  by_contra hx_out
  apply hx
  rw [mollifyCompactlySupported_apply]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : |t| < 1 / ((n : ℝ) + 1)
  · have hrad : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hxt_out : x - t ∉ Icc (-R₀) R₀ := by
      intro hmem
      apply hx_out
      rcases abs_lt.mp ht with ⟨ht1, ht2⟩
      exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hg0 : g (x - t) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxt_out (hg hm)
    simp [hg0]
  · have ht_not : t ∉ Function.support (φ.normed volume) := by
      rw [φ.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
      exact ht
    dsimp only
    rw [Function.notMem_support.mp ht_not, zero_mul, Pi.zero_apply]

/-- Uniform convergence on $\mathbb{R}$ of `mollifyCompactlySupported` of $(n, g)$ to
$g \in C_c(\mathbb{R},
\mathbb{R})$ as $n \to \infty$. -/
theorem tendstoUniformly_mollifyCompactlySupported (g : C_c(ℝ, ℝ)) :
    TendstoUniformly (fun n x ↦ mollifyCompactlySupported n g x) g atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have huc : UniformContinuous g :=
    g.hasCompactSupport.uniformContinuous_of_continuous g.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop N₀] with n hn x
  let φ := mollifierBump n
  have hr_lt_δ : φ.rOut < δ := by
    simp only [φ, mollifierBump_rOut]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN₀
    have h2 : (N₀ : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hn
    nlinarith
  have hconv := φ.dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := ε / 2)
    g.continuous.aestronglyMeasurable fun y hy ↦ (hδ (Metric.mem_ball.mp hy |>.trans hr_lt_δ)).le
  rw [dist_comm]
  exact hconv.trans_lt (half_lt_self hε)

/-- Existence of a positive radius $R_0 > 0$ enclosing $\mathrm{tsupport}\,g$ inside $[-R_0, R_0]$
for any $g \in C_c(\mathbb{R}, \mathbb{R})$. -/
theorem exists_pos_tsupport_subset_Icc (g : C_c(ℝ, ℝ)) :
    ∃ R₀ > 0, tsupport g ⊆ Icc (-R₀) R₀ := by
  obtain ⟨R, hR⟩ := g.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R 1, by positivity, hR.trans fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hx
  exact abs_le.mp (hx.trans (le_max_left R 1))

/-- For any positive linear functional $\Lambda : \mathcal{D}(\mathbb{R}, \mathbb{R}) \to
\mathbb{R}$ and any $g \in C_c(\mathbb{R}, \mathbb{R})$, the sequence obtained by applying
$\Lambda$ to `mollifyCompactlySupported` of $(n, g)$ is Cauchy in $\mathbb{R}$. -/
theorem cauchySeq_apply_mollifyCompactlySupported
    (Λ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ v : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ), (∀ x, 0 ≤ v x) → 0 ≤ Λ v)
    (g : C_c(ℝ, ℝ)) :
    CauchySeq (fun n ↦ Λ (mollifyCompactlySupported n g)) := by
  obtain ⟨R₀, hR₀_pos, hR₀_supp⟩ := exists_pos_tsupport_subset_Icc g
  have hR₁_pos : 0 < R₀ + 1 := by positivity
  let C : ℝ := Λ (plateauTestFunction hR₁_pos) + 1
  have hC_pos : 0 < C := by
    have h0 : 0 ≤ Λ (plateauTestFunction hR₁_pos) :=
      hpos _ (plateauTestFunction_nonneg hR₁_pos)
    dsimp [C]
    linarith
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hunif := Metric.tendstoUniformly_iff.mp (tendstoUniformly_mollifyCompactlySupported g)
    (ε / (4 * C)) (div_pos hε (by positivity))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hunif
  refine ⟨N₀, fun n hn m hm ↦ ?_⟩
  rw [Real.dist_eq, ← map_sub]
  have hsupp_nm : tsupport (mollifyCompactlySupported n g - mollifyCompactlySupported m g) ⊆
      Icc (-(R₀ + 1)) (R₀ + 1) := by
    refine (tsupport_sub _ _).trans (union_subset
      (tsupport_mollifyCompactlySupported_subset hR₀_supp n)
      (tsupport_mollifyCompactlySupported_subset hR₀_supp m))
  have hbnd_nm : ∀ x, |(mollifyCompactlySupported n g - mollifyCompactlySupported m g) x| ≤
      ε / (2 * C) := by
    intro x
    simp only [_root_.sub_apply]
    have h1 : |g x - mollifyCompactlySupported n g x| < ε / (4 * C) := hN₀ n hn x
    have h2 : |g x - mollifyCompactlySupported m g x| < ε / (4 * C) := hN₀ m hm x
    have htri : |mollifyCompactlySupported n g x - mollifyCompactlySupported m g x| ≤
        |g x - mollifyCompactlySupported n g x| + |g x - mollifyCompactlySupported m g x| := by
      rw [abs_sub_comm (g x)]
      exact abs_sub_le _ (g x) _
    have hsum : ε / (4 * C) + ε / (4 * C) = ε / (2 * C) := by field_simp [hC_pos.ne']; ring
    linarith
  have hle := abs_apply_le_of_tsupport_subset_Icc Λ hpos hR₁_pos (by positivity) hsupp_nm hbnd_nm
  have hlt : (ε / (2 * C)) * Λ (plateauTestFunction hR₁_pos) ≤ (ε / (2 * C)) * C := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    dsimp [C]
    linarith
  have hprod : (ε / (2 * C)) * C = ε / 2 := by field_simp [hC_pos.ne']
  linarith

/-- Positive linear extension $\widetilde{\Lambda} : C_c(\mathbb{R}, \mathbb{R}) \to_p \mathbb{R}$
of a positive linear functional $\Lambda : \mathcal{D}(\mathbb{R}, \mathbb{R}) \to \mathbb{R}$. -/
noncomputable def extendPositiveLinearToCompactlySupported
    (Λ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ v : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ), (∀ x, 0 ≤ v x) → 0 ≤ Λ v) :
    C_c(ℝ, ℝ) →ₚ[ℝ] ℝ where
  toFun g := limUnder atTop (fun n ↦ Λ (mollifyCompactlySupported n g))
  map_add' g₁ g₂ := by
    obtain ⟨l₁, hl₁⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_apply_mollifyCompactlySupported Λ hpos g₁)
    obtain ⟨l₂, hl₂⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_apply_mollifyCompactlySupported Λ hpos g₂)
    have hl₁₂ : Tendsto (fun n ↦ Λ (mollifyCompactlySupported n (g₁ + g₂))) atTop
        (nhds (l₁ + l₂)) := by
      simp_rw [mollifyCompactlySupported_add, map_add]
      exact hl₁.add hl₂
    rw [hl₁₂.limUnder_eq, hl₁.limUnder_eq, hl₂.limUnder_eq]
  map_smul' c g := by
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_apply_mollifyCompactlySupported Λ hpos g)
    have hlc : Tendsto (fun n ↦ Λ (mollifyCompactlySupported n (c • g))) atTop
        (nhds (c * l)) := by
      simp_rw [mollifyCompactlySupported_smul, map_smul, smul_eq_mul]
      exact hl.const_mul c
    rw [hlc.limUnder_eq, hl.limUnder_eq, RingHom.id_apply, smul_eq_mul]
  monotone' g₁ g₂ hle := by
    obtain ⟨l₁, hl₁⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_apply_mollifyCompactlySupported Λ hpos g₁)
    obtain ⟨l₂, hl₂⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_apply_mollifyCompactlySupported Λ hpos g₂)
    dsimp only
    rw [hl₁.limUnder_eq, hl₂.limUnder_eq]
    refine le_of_tendsto_of_tendsto hl₁ hl₂ (Eventually.of_forall fun n ↦ ?_)
    rw [← sub_nonneg, ← map_sub]
    exact hpos _ (mollifyCompactlySupported_sub_nonneg n hle)

/-- Evaluation formula for `extendPositiveLinearToCompactlySupported` as a mollification limit. -/
@[simp, grind =]
lemma extendPositiveLinearToCompactlySupported_apply
    (Λ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ v : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ), (∀ x, 0 ≤ v x) → 0 ≤ Λ v)
    (g : C_c(ℝ, ℝ)) :
    extendPositiveLinearToCompactlySupported Λ hpos g =
      limUnder atTop (fun n ↦ Λ (mollifyCompactlySupported n g)) :=
  rfl

/-- Unfolding lemma for the underlying map of `extendPositiveLinearToCompactlySupported`. -/
lemma extendPositiveLinearToCompactlySupported_def
    (Λ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ v : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ), (∀ x, 0 ≤ v x) → 0 ≤ Λ v) :
    (extendPositiveLinearToCompactlySupported Λ hpos : C_c(ℝ, ℝ) → ℝ) =
      fun g ↦ limUnder atTop (fun n ↦ Λ (mollifyCompactlySupported n g)) :=
  rfl

/-- On smooth test functions $u \in \mathcal{D}(\mathbb{R}, \mathbb{R})$, the extension
`extendPositiveLinearToCompactlySupported` agrees with $\Lambda(u)$. -/
theorem extendPositiveLinearToCompactlySupported_coe_testFunction
    (Λ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ v : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ), (∀ x, 0 ≤ v x) → 0 ≤ Λ v)
    (u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    extendPositiveLinearToCompactlySupported Λ hpos
      ⟨⟨u, u.continuous⟩, u.hasCompactSupport⟩ = Λ u := by
  let u_cc : C_c(ℝ, ℝ) := ⟨⟨u, u.continuous⟩, u.hasCompactSupport⟩
  obtain ⟨R₀, hR₀_pos, hR₀_supp⟩ := exists_pos_tsupport_subset_Icc u_cc
  have hR₁_pos : 0 < R₀ + 1 := by positivity
  let C : ℝ := Λ (plateauTestFunction hR₁_pos) + 1
  have hC_pos : 0 < C := by
    have h0 : 0 ≤ Λ (plateauTestFunction hR₁_pos) :=
      hpos _ (plateauTestFunction_nonneg hR₁_pos)
    dsimp [C]
    linarith
  have htend : Tendsto (fun n ↦ Λ (mollifyCompactlySupported n u_cc)) atTop (nhds (Λ u)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hunif := Metric.tendstoUniformly_iff.mp (tendstoUniformly_mollifyCompactlySupported u_cc)
      (ε / (2 * C)) (div_pos hε (by positivity))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hunif
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, ← map_sub]
    have hsupp_n : tsupport (mollifyCompactlySupported n u_cc - u) ⊆
        Icc (-(R₀ + 1)) (R₀ + 1) := by
      refine (tsupport_sub _ _).trans (union_subset
        (tsupport_mollifyCompactlySupported_subset hR₀_supp n)
        (hR₀_supp.trans (Icc_subset_Icc (by linarith) (by linarith))))
    have hbnd_n : ∀ x, |(mollifyCompactlySupported n u_cc - u) x| ≤ ε / (2 * C) := fun x ↦ by
      simp only [_root_.sub_apply]
      have hu_eq : u x = u_cc x := rfl
      rw [hu_eq]
      rw [abs_sub_comm]
      exact (hN₀ n hn x).le
    have hle := abs_apply_le_of_tsupport_subset_Icc Λ hpos hR₁_pos (by positivity) hsupp_n hbnd_n
    have hlt : (ε / (2 * C)) * Λ (plateauTestFunction hR₁_pos) ≤ (ε / (2 * C)) * C :=
      mul_le_mul_of_nonneg_left (by dsimp [C]; linarith) (by positivity)
    have hprod : (ε / (2 * C)) * C = ε / 2 := by field_simp [hC_pos.ne']
    linarith
  exact htend.limUnder_eq

/-- **Schwartz–Riesz positive distribution theorem on $\mathbb{R}$**: every positive
$\mathbb{R}$-linear functional $\Lambda : \mathcal{D}(\mathbb{R}, \mathbb{R}) \to \mathbb{R}$ is
represented by a unique locally finite Borel measure $\mu$ on $\mathbb{R}$ satisfying
$\Lambda(u) = \int_{\mathbb{R}} u(x)\,d\mu(x)$ for all $u \in \mathcal{D}(\mathbb{R}, \mathbb{R})$.
-/
theorem existsUnique_measure_of_positiveLinear_testFunction
    (Λ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ), (∀ x, 0 ≤ u x) → 0 ≤ Λ u) :
    ∃! μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧
      ∀ u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ), Λ u = ∫ x : ℝ, u x ∂μ := by
  let Λ_ext := extendPositiveLinearToCompactlySupported Λ hpos
  let μ : Measure ℝ := RealRMK.rieszMeasure Λ_ext
  refine ⟨μ, ⟨inferInstance, fun u ↦ ?_⟩, ?_⟩
  · let u_cc : C_c(ℝ, ℝ) := ⟨⟨u, u.continuous⟩, u.hasCompactSupport⟩
    calc Λ u
      _ = Λ_ext u_cc := (extendPositiveLinearToCompactlySupported_coe_testFunction Λ hpos u).symm
      _ = ∫ x : ℝ, u_cc x ∂μ := (RealRMK.integral_rieszMeasure Λ_ext u_cc).symm
      _ = ∫ x : ℝ, u x ∂μ := rfl
  · intro ν ⟨hν_loc, hν_eq⟩
    have : IsLocallyFiniteMeasure ν := hν_loc
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
    obtain ⟨R₀, hR₀_pos, hR₀_supp⟩ := exists_pos_tsupport_subset_Icc g
    let K : Set ℝ := Icc (-(R₀ + 1)) (R₀ + 1)
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -R₀) (b := R₀)).exists_bound_of_continuousOn
      g.continuous.continuousOn
    have hg_le : ∀ x : ℝ, ‖g x‖ ≤ max M₀ 0 := fun x ↦ by
      by_cases hx : x ∈ Icc (-R₀) R₀
      · exact (hM₀ x hx).trans (le_max_left M₀ 0)
      · have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hR₀_supp hm)
        simp [hg0]
    have hgn_le : ∀ n : ℕ, ∀ x : ℝ,
        ‖mollifyCompactlySupported n g x‖ ≤ K.indicator (fun _ ↦ max M₀ 0 + 1) x := by
      intro n x
      by_cases hxK : x ∈ K
      · simp only [hxK, indicator_of_mem]
        let φ := mollifierBump n
        rw [mollifyCompactlySupported_apply]
        have h1 : ‖∫ t : ℝ, φ.normed volume t * g (x - t)‖ ≤
            ∫ t : ℝ, (max M₀ 0) * φ.normed volume t := by
          refine norm_integral_le_of_norm_le
            (((φ.contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport
              φ.hasCompactSupport_normed).const_mul _) (ae_of_all _ fun t ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed t), mul_comm]
          exact mul_le_mul_of_nonneg_right (hg_le (x - t)) (φ.nonneg_normed t)
        rw [integral_const_mul, φ.integral_normed, mul_one] at h1
        linarith
      · have h0 : mollifyCompactlySupported n g x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦
            hxK (tsupport_mollifyCompactlySupported_subset hR₀_supp n hm)
        simp [hxK, h0]
    have hdom_ν : Integrable (K.indicator (fun _ : ℝ ↦ max M₀ 0 + 1)) ν :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    have htend_ν : Tendsto (fun n ↦ ∫ x : ℝ, mollifyCompactlySupported n g x ∂ν) atTop
        (nhds (∫ x : ℝ, g x ∂ν)) :=
      tendsto_integral_of_dominated_convergence (K.indicator (fun _ ↦ max M₀ 0 + 1))
        (fun n ↦ (mollifyCompactlySupported n g).continuous.aestronglyMeasurable)
        hdom_ν (fun n ↦ ae_of_all _ (hgn_le n))
        (ae_of_all _ fun x ↦ (tendstoUniformly_mollifyCompactlySupported g).tendsto_at x)
    have htend_Λ : Tendsto (fun n ↦ Λ (mollifyCompactlySupported n g)) atTop
        (nhds (extendPositiveLinearToCompactlySupported Λ hpos g)) := by
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
        (cauchySeq_apply_mollifyCompactlySupported Λ hpos g)
      have heq : extendPositiveLinearToCompactlySupported Λ hpos g = l := hl.limUnder_eq
      rwa [heq]
    have hlim_eq : ∫ x : ℝ, g x ∂ν = Λ_ext g :=
      tendsto_nhds_unique htend_ν (htend_Λ.congr fun n ↦ hν_eq (mollifyCompactlySupported n g))
    rw [hlim_eq, RealRMK.integral_rieszMeasure Λ_ext g]

/-- Promotion of a real test function $u \in \mathcal{D}(\mathbb{R}, \mathbb{R})$ to a complex test
function in $\mathcal{D}(\mathbb{R}, \mathbb{C})$. -/
noncomputable def ofRealTestFunction (u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ) :=
  ⟨fun x ↦ (u x : ℂ), Complex.ofRealCLM.contDiff.comp u.contDiff,
    u.hasCompactSupport.comp_left Complex.ofReal_zero, subset_univ _⟩

/-- Taking the real part of $w \in \mathcal{D}(\mathbb{R}, \mathbb{C})$ yields a real test function
in $\mathcal{D}(\mathbb{R}, \mathbb{R})$. -/
noncomputable def reTestFunction (w : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)) :
    𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) :=
  ⟨fun x ↦ (w x).re, Complex.reCLM.contDiff.comp w.contDiff,
    w.hasCompactSupport.comp_left Complex.reCLM.map_zero, subset_univ _⟩

/-- Taking the imaginary part of $w \in \mathcal{D}(\mathbb{R}, \mathbb{C})$ yields a real test
function in $\mathcal{D}(\mathbb{R}, \mathbb{R})$. -/
noncomputable def imTestFunction (w : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)) :
    𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) :=
  ⟨fun x ↦ (w x).im, Complex.imCLM.contDiff.comp w.contDiff,
    w.hasCompactSupport.comp_left Complex.imCLM.map_zero, subset_univ _⟩

/-- Pointwise evaluation of `ofRealTestFunction`. -/
@[simp, grind =]
theorem ofRealTestFunction_apply (u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) (x : ℝ) :
    ofRealTestFunction u x = (u x : ℂ) :=
  rfl

/-- Unfolding lemma for `ofRealTestFunction`. -/
lemma ofRealTestFunction_def (u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    ofRealTestFunction u = ⟨fun x ↦ (u x : ℂ), Complex.ofRealCLM.contDiff.comp u.contDiff,
      u.hasCompactSupport.comp_left Complex.ofReal_zero, subset_univ _⟩ :=
  rfl

/-- Complexification maps the zero real test function to zero. -/
@[simp, grind =]
lemma ofRealTestFunction_zero : ofRealTestFunction 0 = 0 := by
  ext x; simp

/-- `ofRealTestFunction` is additive on real test functions. -/
lemma ofRealTestFunction_add (u₁ u₂ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    ofRealTestFunction (u₁ + u₂) = ofRealTestFunction u₁ + ofRealTestFunction u₂ := by
  ext x; simp

/-- `ofRealTestFunction` commutes with subtraction of real test functions. -/
lemma ofRealTestFunction_sub (u₁ u₂ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    ofRealTestFunction (u₁ - u₂) = ofRealTestFunction u₁ - ofRealTestFunction u₂ := by
  ext x; simp

/-- `ofRealTestFunction` commutes with real scalar multiplication. -/
lemma ofRealTestFunction_smul (c : ℝ) (u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    ofRealTestFunction (c • u) = (c : ℂ) • ofRealTestFunction u := by
  ext x; simp

/-- Pointwise evaluation of `reTestFunction`. -/
@[simp, grind =]
theorem reTestFunction_apply (w : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)) (x : ℝ) :
    reTestFunction w x = (w x).re :=
  rfl

/-- Unfolding lemma for `reTestFunction`. -/
lemma reTestFunction_def (w : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)) :
    reTestFunction w = ⟨fun x ↦ (w x).re, Complex.reCLM.contDiff.comp w.contDiff,
      w.hasCompactSupport.comp_left Complex.reCLM.map_zero, subset_univ _⟩ :=
  rfl

/-- The real part of the zero complex test function is zero. -/
@[simp, grind =]
lemma reTestFunction_zero : reTestFunction 0 = 0 := by
  ext x; simp

/-- Pointwise evaluation of `imTestFunction`. -/
@[simp, grind =]
theorem imTestFunction_apply (w : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)) (x : ℝ) :
    imTestFunction w x = (w x).im :=
  rfl

/-- Unfolding lemma for `imTestFunction`. -/
lemma imTestFunction_def (w : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ)) :
    imTestFunction w = ⟨fun x ↦ (w x).im, Complex.imCLM.contDiff.comp w.contDiff,
      w.hasCompactSupport.comp_left Complex.imCLM.map_zero, subset_univ _⟩ :=
  rfl

/-- The imaginary part of the zero complex test function is zero. -/
@[simp, grind =]
lemma imTestFunction_zero : imTestFunction 0 = 0 := by
  ext x; simp

/-- **Complex Schwartz–Riesz positive distribution theorem on $\mathbb{R}$**: every
$\mathbb{C}$-linear functional $\Lambda : \mathcal{D}(\mathbb{R}, \mathbb{C}) \to \mathbb{C}$
mapping nonnegative real-valued test functions to nonnegative real numbers is represented by a
unique locally finite Borel measure $\mu$ on $\mathbb{R}$ via
$\Lambda(w) = \int_{\mathbb{R}} w(x)\,d\mu(x)$. -/
theorem existsUnique_measure_of_positiveComplexLinear_testFunction
    (Λ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ) →ₗ[ℂ] ℂ)
    (hpos : ∀ u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ),
      (∀ x, 0 ≤ u x) → (Λ (ofRealTestFunction u)).im = 0 ∧ 0 ≤ (Λ (ofRealTestFunction u)).re) :
    ∃! μ : Measure ℝ, IsLocallyFiniteMeasure μ ∧
      ∀ w : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℂ), Λ w = ∫ x : ℝ, w x ∂μ := by
  let Λ_real : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) →ₗ[ℝ] ℝ :=
    { toFun u := (Λ (ofRealTestFunction u)).re
      map_add' u₁ u₂ := by rw [ofRealTestFunction_add, map_add, Complex.add_re]
      map_smul' c u := by rw [ofRealTestFunction_smul, map_smul]; simp [smul_eq_mul] }
  have hreal_im : ∀ u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ),
      (Λ (ofRealTestFunction u)).im = 0 := by
    intro u
    obtain ⟨M₀, hM₀⟩ := u.hasCompactSupport.isCompact.exists_bound_of_continuousOn
      u.continuous.continuousOn
    let M : ℝ := max M₀ 0
    have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
    have hu_le : ∀ x, |u x| ≤ M := fun x ↦ by
      by_cases hx : x ∈ tsupport u
      · exact (hM₀ x hx).trans (le_max_left M₀ 0)
      · simp [image_eq_zero_of_notMem_tsupport hx, hM_nonneg]
    obtain ⟨R₀, hR₀_pos, hR₀_supp⟩ : ∃ R₀ > 0, tsupport u ⊆ Icc (-R₀) R₀ :=
      exists_pos_tsupport_subset_Icc ⟨⟨u, u.continuous⟩, u.hasCompactSupport⟩
    let v₁ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) := M • plateauTestFunction hR₀_pos + u
    let v₂ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) := M • plateauTestFunction hR₀_pos
    have hv₂_nonneg : ∀ x, 0 ≤ v₂ x := fun x ↦
      mul_nonneg hM_nonneg (plateauTestFunction_nonneg hR₀_pos x)
    have hv₁_nonneg : ∀ x, 0 ≤ v₁ x := by
      intro x
      simp only [v₁, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
      by_cases hx : x ∈ Icc (-R₀) R₀
      · have h1 : plateauTestFunction hR₀_pos x = 1 :=
          plateauTestFunction_eq_one_of_mem_Icc hR₀_pos hx
        rw [h1, mul_one]
        linarith [(abs_le.mp (hu_le x)).1]
      · have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hR₀_supp hm)
        rw [hu0, add_zero]
        exact hv₂_nonneg x
    have heq_u : ofRealTestFunction u = ofRealTestFunction v₁ - ofRealTestFunction v₂ := by
      ext x; simp [v₁, v₂]
    rw [heq_u, map_sub, Complex.sub_im, (hpos v₁ hv₁_nonneg).1, (hpos v₂ hv₂_nonneg).1, sub_zero]
  obtain ⟨μ, ⟨hμ_loc, hμ_eq⟩, hμ_uniq⟩ :=
    existsUnique_measure_of_positiveLinear_testFunction Λ_real fun u hu ↦ (hpos u hu).2
  have : IsLocallyFiniteMeasure μ := hμ_loc
  refine ⟨μ, ⟨hμ_loc, fun w ↦ ?_⟩, fun ν ⟨hν_loc, hν_eq⟩ ↦ hμ_uniq ν ⟨hν_loc, fun u ↦ ?_⟩⟩
  · have hw_decomp : w = ofRealTestFunction (reTestFunction w) +
        Complex.I • ofRealTestFunction (imTestFunction w) := by
      ext x
      simp [mul_comm Complex.I, Complex.re_add_im]
    have h_ofReal : ∀ u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ),
        Λ (ofRealTestFunction u) = ((∫ x : ℝ, u x ∂μ : ℝ) : ℂ) := fun u ↦ by
      apply Complex.ext
      · simpa [Λ_real] using hμ_eq u
      · simp [hreal_im u]
    have hre_int : Integrable (reTestFunction w) μ :=
      (reTestFunction w).continuous.integrable_of_hasCompactSupport
        (reTestFunction w).hasCompactSupport
    have him_int : Integrable (imTestFunction w) μ :=
      (imTestFunction w).continuous.integrable_of_hasCompactSupport
        (imTestFunction w).hasCompactSupport
    nth_rw 1 [hw_decomp]
    rw [map_add, map_smul, h_ofReal, h_ofReal]
    have hc1 : ((∫ x : ℝ, reTestFunction w x ∂μ : ℝ) : ℂ) =
        ∫ x : ℝ, ((reTestFunction w x : ℝ) : ℂ) ∂μ := by norm_cast
    have hc2 : ((∫ x : ℝ, imTestFunction w x ∂μ : ℝ) : ℂ) =
        ∫ x : ℝ, ((imTestFunction w x : ℝ) : ℂ) ∂μ := by norm_cast
    have hre_c : Integrable (fun x : ℝ ↦ ((reTestFunction w x : ℝ) : ℂ)) μ := hre_int.ofReal
    have him_c : Integrable (fun x : ℝ ↦ Complex.I * ((imTestFunction w x : ℝ) : ℂ)) μ :=
      him_int.ofReal.const_mul Complex.I
    rw [hc1, hc2, smul_eq_mul, ← integral_const_mul, ← integral_add hre_c him_c]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [reTestFunction_apply, imTestFunction_apply]
    rw [mul_comm Complex.I]
    exact Complex.re_add_im (w x)
  · have hν_u := hν_eq (ofRealTestFunction u)
    have hc : ∫ x : ℝ, (ofRealTestFunction u) x ∂ν = ((∫ x : ℝ, u x ∂ν : ℝ) : ℂ) := by
      simp only [ofRealTestFunction_apply]
      norm_cast
    rw [hc] at hν_u
    simpa [Λ_real] using congrArg Complex.re hν_u

/-- Active non-vacuity witness: Dirac evaluation $u \mapsto u(0)$ is a nonzero positive
$\mathbb{R}$-linear functional on $\mathcal{D}(\mathbb{R}, \mathbb{R})$. -/
theorem exists_positiveLinear_testFunction_witness :
    ∃ Λ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ) →ₗ[ℝ] ℝ,
      (∀ u : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ), (∀ x, 0 ≤ u x) → 0 ≤ Λ u) ∧
        Λ (plateauTestFunction zero_lt_one) = 1 := by
  refine ⟨{ toFun := fun u ↦ u 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
    fun u hu ↦ hu 0, ?_⟩
  exact plateauTestFunction_eq_one_of_mem_Icc zero_lt_one ⟨by norm_num, by norm_num⟩

end SchwartzRieszReal
