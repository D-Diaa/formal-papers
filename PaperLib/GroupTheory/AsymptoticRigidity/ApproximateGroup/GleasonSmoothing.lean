module

public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.CompactApprox
public import PaperLib.GroupTheory.AsymptoticRigidity.ApproximateGroup.EscapeNorm
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.UrysohnsLemma

/-!
# Gleason Smoothing and Variable-Size Escape-Time Lemma

This module constructs (under standard Lean axioms) `L¹` right-convolution Gleason smoothing on
locally compact
Hausdorff topological groups (using only left Haar measure, with zero unimodularity or spectral
theory) and proves the variable-size Gleason escape-time lemma on groups without small subgroups.

## Main declarations

* `Group.exists_compact_symm_nhds_one_subset`, `Group.exists_continuous_bump_nhds_one`:
  compact symmetric neighborhoods and compactly supported continuous bump functions at `1`.
* `Group.exists_nhds_one_right_unif_cont`,
  `Group.exists_uniform_ultraFilter_limit_of_right_equicont`: uniform right-continuity and
  uniform `Group.ultraFilter`-convergence for bounded right-equicontinuous sequences.
* `Group.rightConv`, `Group.rightConv_left_translate`, `Group.abs_integral_mul_le`:
  left-equivariant Haar right-convolution and compact-support integral bounds.
* `Group.leftStabilizer`, `Group.isCompact_leftStabilizer`: left-translation stabilizer subgroup.
* `Group.leftTransNorm`: uniform left-translation oscillation norm `sup_x |F (a⁻¹ * x) - F x|`.
* `Group.weightedBump`: weighted escape-norm supremum bump function.
* `Group.exists_list_prod_mem_of_escapeNorm_sum_lt`: **Variable-Size Gleason Escape-Time Lemma**
  for compact symmetric identity neighborhoods `U₀` with no nontrivial subgroup in `U₀ ^ 3`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Pointwise Topology

namespace Group

/-! ### Continuous Bumps and Uniform Right-Equicontinuity -/

section BumpEquicont

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every identity neighborhood in a locally compact Hausdorff topological group contains a
compact symmetric identity neighborhood. -/
theorem exists_compact_symm_nhds_one_subset [LocallyCompactSpace G] [T2Space G]
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ K : Set G, IsCompact K ∧ K ∈ 𝓝 (1 : G) ∧ K⁻¹ = K ∧ K ⊆ U := by
  obtain ⟨W, hWU, hWo, h1W⟩ := mem_nhds_iff.mp hU
  obtain ⟨C, hCc, h1intC, hCW⟩ := exists_compact_subset hWo h1W
  have hCnhds : C ∈ 𝓝 (1 : G) :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds h1intC) interior_subset
  refine ⟨C ∩ C⁻¹, hCc.inter_right hCc.inv.isClosed, ?_, by ext x; simp [and_comm],
    Set.inter_subset_left.trans (hCW.trans hWU)⟩
  exact Filter.inter_mem hCnhds
    (continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hCnhds))

/-- Every identity neighborhood `U ∈ 𝓝 1` in a locally compact Hausdorff topological group contains
the support of a continuous bump function `φ : G → [0, 1]` with `φ 1 = 1` vanishing outside a
compact set `K ⊆ U`. -/
theorem exists_continuous_bump_nhds_one [LocallyCompactSpace G]
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ (K : Set G) (φ : G → ℝ),
      IsCompact K ∧ K ⊆ U ∧ Continuous φ ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      φ 1 = 1 ∧ (∀ x, x ∉ K → φ x = 0) := by
  obtain ⟨W, hWU, hWo, h1W⟩ := mem_nhds_iff.mp hU
  obtain ⟨K, hKc, h1intK, hKW⟩ := exists_compact_subset hWo h1W
  have hdisj : Disjoint ({1} : Set G) (interior K)ᶜ := by
    rw [Set.disjoint_singleton_left]
    exact fun h ↦ h h1intK
  obtain ⟨f, hf1, hf0, -, hf01⟩ :=
    exists_continuous_one_zero_of_isCompact isCompact_singleton isOpen_interior.isClosed_compl hdisj
  refine ⟨K, f, hKc, hKW.trans hWU, f.continuous, fun x ↦ hf01 x, ?_, fun x hx ↦ ?_⟩
  · simpa using hf1 (Set.mem_singleton (1 : G))
  · exact hf0 fun hmem ↦ hx (interior_subset hmem)

/-- Every continuous function vanishing outside a compact set `K` in a locally compact Hausdorff
topological group is uniformly right-continuous. -/
theorem exists_nhds_one_right_unif_cont [LocallyCompactSpace G] [T2Space G]
    {K : Set G} (hK : IsCompact K) {φ : G → ℝ} (hφc : Continuous φ)
    (hφ0 : ∀ x, x ∉ K → φ x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ W ∈ 𝓝 (1 : G), ∀ x : G, ∀ w ∈ W, |φ (x * w) - φ x| < ε := by
  obtain ⟨V₀, hV₀c, hV₀nhds, hV₀inv, -⟩ :=
    exists_compact_symm_nhds_one_subset (Filter.univ_mem : (Set.univ : Set G) ∈ 𝓝 (1 : G))
  have h1V₀ : (1 : G) ∈ V₀ := mem_of_mem_nhds hV₀nhds
  let K₁ : Set G := K * V₀
  have hK₁c : IsCompact K₁ := hK.mul hV₀c
  have hloc : ∀ z : G, ∃ (Uz Wz : Set G),
      IsOpen Uz ∧ z ∈ Uz ∧ IsOpen Wz ∧ (1 : G) ∈ Wz ∧
      ∀ x ∈ Uz, ∀ w ∈ Wz, |φ (x * w) - φ x| < ε := fun z ↦ by
    have hcont : Continuous (fun p : G × G ↦ φ (p.1 * p.2) - φ p.1) :=
      (hφc.comp continuous_mul).sub (hφc.comp continuous_fst)
    have hpre : (fun p : G × G ↦ φ (p.1 * p.2) - φ p.1) ⁻¹' Metric.ball 0 ε ∈
        𝓝 (z, (1 : G)) := by
      refine hcont.continuousAt.preimage_mem_nhds ?_
      simpa using Metric.ball_mem_nhds (0 : ℝ) hε
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨U', hU', W', hW', hsub⟩ := hpre
    obtain ⟨Uz, hUzU', hUzo, hzUz⟩ := mem_nhds_iff.mp hU'
    obtain ⟨Wz, hWzW', hWzo, h1Wz⟩ := mem_nhds_iff.mp hW'
    refine ⟨Uz, Wz, hUzo, hzUz, hWzo, h1Wz, fun x hx w hw ↦ ?_⟩
    have hmem := hsub (Set.mk_mem_prod (hUzU' hx) (hWzW' hw))
    simpa [Real.dist_eq] using hmem
  choose Uz Wz hUzo hzUz hWzo h1Wz hbd using hloc
  obtain ⟨s, hs⟩ := hK₁c.elim_finite_subcover Uz hUzo fun z _ ↦ Set.mem_iUnion.mpr ⟨z, hzUz z⟩
  let W : Set G := V₀ ∩ ⋂ z ∈ s, Wz z
  have hWnhds : W ∈ 𝓝 (1 : G) :=
    Filter.inter_mem hV₀nhds
      ((Filter.biInter_finset_mem s).mpr fun z _ ↦ (hWzo z).mem_nhds (h1Wz z))
  refine ⟨W, hWnhds, fun x w hw ↦ ?_⟩
  by_cases hxK₁ : x ∈ K₁
  · obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.mp (hs hxK₁)
    exact hbd z x hxz w (Set.mem_iInter₂.mp hw.2 z hzs)
  · have hxnotK : x ∉ K := fun hxK ↦ hxK₁ ⟨x, hxK, 1, h1V₀, mul_one x⟩
    have hxwnotK : x * w ∉ K := fun hxwK ↦ hxK₁ <| by
      have hwV₀ : w⁻¹ ∈ V₀ := by rw [← hV₀inv]; exact Set.inv_mem_inv.mpr hw.1
      exact ⟨x * w, hxwK, w⁻¹, hwV₀, by simp⟩
    rw [hφ0 x hxnotK, hφ0 (x * w) hxwnotK, sub_self, abs_zero]
    exact hε

/-- Uniform convergence along `Group.ultraFilter` for a sequence of uniformly bounded,
uniformly right-equicontinuous functions vanishing outside a fixed compact set `K`. -/
theorem exists_uniform_ultraFilter_limit_of_right_equicont
    {K : Set G} (hK : IsCompact K) {M : ℝ} {f : ℕ → G → ℝ}
    (hf_bdd : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : G, |f n x| ≤ M)
    (hf_supp : ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : G, x ∉ K → f n x = 0)
    (hf_equi : ∀ ε : ℝ, 0 < ε → ∃ W ∈ 𝓝 (1 : G),
      ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : G, ∀ w ∈ W, |f n (x * w) - f n x| ≤ ε) :
    ∃ f_lim : G → ℝ,
      Continuous f_lim ∧ (∀ x : G, |f_lim x| ≤ M) ∧ (∀ x : G, x ∉ K → f_lim x = 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : G, |f n x - f_lim x| ≤ ε) := by
  have hpt : ∀ x : G, ∃ y ∈ Set.Icc (-M) M,
      Tendsto (fun n ↦ f n x) (ultraFilter : Filter ℕ) (𝓝 y) := fun x ↦
    exists_tendsto_ultraFilter_of_isCompact isCompact_Icc
      (hf_bdd.mono fun n hn ↦ abs_le.mp (hn x))
  choose f_lim hflim_mem hflim_lim using hpt
  have hflim_bdd : ∀ x : G, |f_lim x| ≤ M := fun x ↦ abs_le.mpr (hflim_mem x)
  have hflim_supp : ∀ x : G, x ∉ K → f_lim x = 0 := fun x hx ↦ by
    have h0 : Tendsto (fun n ↦ f n x) (ultraFilter : Filter ℕ) (𝓝 0) :=
      tendsto_const_nhds.congr' (hf_supp.mono fun n hn ↦ (hn x hx).symm)
    exact tendsto_nhds_unique (hflim_lim x) h0
  have hflim_equi : ∀ ε : ℝ, 0 < ε → ∃ W ∈ 𝓝 (1 : G),
      (∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : G, ∀ w ∈ W, |f n (x * w) - f n x| ≤ ε) ∧
      (∀ x : G, ∀ w ∈ W, |f_lim (x * w) - f_lim x| ≤ ε) := fun ε hε ↦ by
    obtain ⟨W, hW, hWev⟩ := hf_equi ε hε
    refine ⟨W, hW, hWev, fun x w hw ↦ ?_⟩
    have hlim : Tendsto (fun n ↦ |f n (x * w) - f n x|) (ultraFilter : Filter ℕ)
        (𝓝 |f_lim (x * w) - f_lim x|) :=
      ((hflim_lim (x * w)).sub (hflim_lim x)).abs
    exact le_of_tendsto hlim (hWev.mono fun n hn ↦ hn x w hw)
  have hflim_cont : Continuous f_lim := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨W, hW, -, hWlim⟩ := hflim_equi (ε / 2) (by linarith)
    have hpre : (fun x : G ↦ x₀⁻¹ * x) ⁻¹' W ∈ 𝓝 x₀ :=
      (continuous_const_mul x₀⁻¹).continuousAt.preimage_mem_nhds (by simpa using hW)
    refine Filter.mem_of_superset hpre fun x hx ↦ ?_
    change dist (f_lim x) (f_lim x₀) < ε
    rw [Real.dist_eq]
    have hle := hWlim x₀ (x₀⁻¹ * x) hx
    rw [mul_inv_cancel_left] at hle
    linarith
  have hunif : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : G, |f n x - f_lim x| ≤ ε := fun ε hε ↦ by
    obtain ⟨W, hW, hWev, hWlim⟩ := hflim_equi (ε / 3) (by linarith)
    obtain ⟨W₀, hW₀W, hW₀o, h1W₀⟩ := mem_nhds_iff.mp hW
    have hopen : ∀ z : G, IsOpen ((z * ·) '' W₀) := fun z ↦
      (Homeomorph.mulLeft z).isOpenMap W₀ hW₀o
    obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun z : G ↦ (z * ·) '' W₀) hopen
      fun z _ ↦ Set.mem_iUnion.mpr ⟨z, 1, h1W₀, mul_one z⟩
    have hs_ev_all : ∀ t : Finset G,
        ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ z ∈ t, |f n z - f_lim z| ≤ ε / 3 := fun t ↦ by
      induction t using Finset.cons_induction with
      | empty => exact Filter.Eventually.of_forall fun _ _ hz ↦ (Finset.notMem_empty _ hz).elim
      | cons a t hat ih =>
        have ha : ∀ᶠ n in (ultraFilter : Filter ℕ), |f n a - f_lim a| ≤ ε / 3 := by
          have h := (Metric.tendsto_nhds.mp (hflim_lim a)) (ε / 3) (by linarith)
          exact h.mono fun n hn ↦ le_of_lt (by simpa [Real.dist_eq] using hn)
        exact (ha.and ih).mono fun n ⟨hna, hnt⟩ z hz ↦ by
          rcases Finset.mem_cons.mp hz with rfl | hzt
          · exact hna
          · exact hnt z hzt
    have hs_ev := hs_ev_all s
    refine (hf_supp.and (hWev.and hs_ev)).mono fun n ⟨hsupp, hwn, hsn⟩ x ↦ ?_
    by_cases hxK : x ∈ K
    · obtain ⟨z, hzs, w, hwW₀, rfl⟩ := Set.mem_iUnion₂.mp (hs hxK)
      have h1 := hwn z w (hW₀W hwW₀)
      have h2 := hsn z hzs
      have h3 := hWlim z w (hW₀W hwW₀)
      have htri : |f n (z * w) - f_lim (z * w)| ≤
          |f n (z * w) - f n z| + |f n z - f_lim z| + |f_lim z - f_lim (z * w)| := by
        calc |f n (z * w) - f_lim (z * w)|
            = |(f n (z * w) - f n z) + (f n z - f_lim z) + (f_lim z - f_lim (z * w))| := by
              ring_nf
          _ ≤ |(f n (z * w) - f n z) + (f n z - f_lim z)| + |f_lim z - f_lim (z * w)| :=
              abs_add_le _ _
          _ ≤ |f n (z * w) - f n z| + |f n z - f_lim z| + |f_lim z - f_lim (z * w)| := by
              linarith [abs_add_le (f n (z * w) - f n z) (f n z - f_lim z)]
      rw [abs_sub_comm (f_lim z)] at htri
      linarith
    · rw [hsupp x hxK, hflim_supp x hxK, sub_self, abs_zero]
      linarith
  exact ⟨f_lim, hflim_cont, hflim_bdd, hflim_supp, hunif⟩

end BumpEquicont

/-! ### Left-Equivariant Haar Right-Convolution -/

section RightConv

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G]

omit [Group G] [IsTopologicalGroup G] in
/-- Compact-support integral bound for products of continuous functions. -/
theorem abs_integral_mul_le [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {K : Set G} (hK : IsCompact K) {f g : G → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ y, y ∉ K → f y = 0) {M C : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ y, |f y| ≤ M) (hgC : ∀ y, |g y| ≤ C) :
    |∫ y, f y * g y ∂μ| ≤ M * C * (μ K).toReal := by
  have hset : (∫ y, f y * g y ∂μ) = ∫ y in K, f y * g y ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by simp [hf0 y hy]).symm
  rw [hset]
  have hint1 : IntegrableOn (fun y ↦ ‖f y * g y‖) K μ :=
    (hf.mul hg).norm.continuousOn.integrableOn_compact hK
  have hint2 : IntegrableOn (fun _ : G ↦ M * C) K μ :=
    continuousOn_const.integrableOn_compact hK
  calc |∫ y in K, f y * g y ∂μ|
      = ‖∫ y in K, f y * g y ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y in K, ‖f y * g y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in K, M * C ∂μ := by
        refine setIntegral_mono_on hint1 hint2 hK.isClosed.measurableSet fun y _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hfM y) (hgC y) (abs_nonneg _) hM
    _ = μ.real K • (M * C) := setIntegral_const (M * C)
    _ = M * C * (μ K).toReal := by simp [Measure.real, mul_comm]

/-- Left-equivariant right-convolution `(f * h)(x) = ∫ y, f y * h (y⁻¹ * x) ∂μ` with respect to
a left Haar measure `μ`. -/
noncomputable def rightConv (μ : Measure G) (f h : G → ℝ) (x : G) : ℝ :=
  ∫ y, f y * h (y⁻¹ * x) ∂μ

/-- Exact left-equivariance of `rightConv` under left-invariant Haar measure (requiring zero
unimodularity). -/
theorem rightConv_left_translate (μ : Measure G) [Measure.IsMulLeftInvariant μ]
    (f h : G → ℝ) (g x : G) :
    rightConv μ f h (g⁻¹ * x) = rightConv μ (fun y ↦ f (g⁻¹ * y)) h x := by
  unfold rightConv
  rw [← integral_mul_left_eq_self (μ := μ) (fun y ↦ f y * h (y⁻¹ * (g⁻¹ * x))) g⁻¹]
  congr 1; ext y
  simp [mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
/-- Support bound for `rightConv`. -/
theorem rightConv_eq_zero_of_not_mem (μ : Measure G) {K L : Set G} {f h : G → ℝ}
    (hf0 : ∀ y, y ∉ K → f y = 0) (hh0 : ∀ z, z ∉ L → h z = 0) {x : G} (hx : x ∉ K * L) :
    rightConv μ f h x = 0 := by
  unfold rightConv
  have hzero : ∀ y : G, f y * h (y⁻¹ * x) = 0 := fun y ↦ by
    by_cases hy : y ∈ K
    · have hnotL : y⁻¹ * x ∉ L := fun hmem ↦ hx ⟨y, hy, y⁻¹ * x, hmem, mul_inv_cancel_left y x⟩
      rw [hh0 _ hnotL, mul_zero]
    · rw [hf0 y hy, zero_mul]
  simp [hzero]

/-- Integrability of the convolution integrand for continuous `f` of compact support and continuous
`h`. -/
theorem integrable_rightConv_integrand (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {K : Set G} (hK : IsCompact K) {f h : G → ℝ} (hf : Continuous f) (hh : Continuous h)
    (hf0 : ∀ y, y ∉ K → f y = 0) (x : G) :
    Integrable (fun y ↦ f y * h (y⁻¹ * x)) μ := by
  have hcont : Continuous (fun y : G ↦ f y * h (y⁻¹ * x)) :=
    hf.mul (hh.comp (continuous_inv.mul continuous_const))
  have hsupp : HasCompactSupport (fun y ↦ f y * h (y⁻¹ * x)) :=
    HasCompactSupport.of_support_subset_isCompact hK fun y hy ↦ by
      by_contra hnot
      exact hy (by simp [hf0 y hnot])
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Linearity of `rightConv` in subtraction on the left. -/
theorem rightConv_sub_left (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {K : Set G} (hK : IsCompact K) {f₁ f₂ h : G → ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hh : Continuous h)
    (hf₁0 : ∀ y, y ∉ K → f₁ y = 0) (hf₂0 : ∀ y, y ∉ K → f₂ y = 0) (x : G) :
    rightConv μ f₁ h x - rightConv μ f₂ h x = rightConv μ (fun y ↦ f₁ y - f₂ y) h x := by
  unfold rightConv
  rw [← integral_sub (integrable_rightConv_integrand μ hK hf₁ hh hf₁0 x)
    (integrable_rightConv_integrand μ hK hf₂ hh hf₂0 x)]
  congr 1; ext y; ring

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] in
/-- Scalar multiplication on the left of `rightConv`. -/
theorem rightConv_smul_left (μ : Measure G) (c : ℝ) (f h : G → ℝ) (x : G) :
    c * rightConv μ f h x = rightConv μ (fun y ↦ c * f y) h x := by
  unfold rightConv
  rw [← integral_const_mul]
  congr 1; ext y; ring

/-- Uniform bound for `rightConv`. -/
theorem abs_rightConv_le [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {K : Set G} (hK : IsCompact K) {f h : G → ℝ} (hf : Continuous f) (hh : Continuous h)
    (hf0 : ∀ y, y ∉ K → f y = 0) {M H : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ y, |f y| ≤ M) (hhH : ∀ z, |h z| ≤ H) (x : G) :
    |rightConv μ f h x| ≤ M * H * (μ K).toReal :=
  abs_integral_mul_le μ hK hf (hh.comp (continuous_inv.mul continuous_const)) hf0 hM hfM
    (fun y ↦ hhH (y⁻¹ * x))

/-- Right-increment bound for `rightConv` in terms of right-continuity of `h`. -/
theorem abs_rightConv_right_sub_le [T2Space G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {K : Set G} (hK : IsCompact K) {f h : G → ℝ} (hf : Continuous f) (hh : Continuous h)
    (hf0 : ∀ y, y ∉ K → f y = 0) {M ε : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ y, |f y| ≤ M) {w : G} (hhw : ∀ z, |h (z * w) - h z| ≤ ε) (x : G) :
    |rightConv μ f h (x * w) - rightConv μ f h x| ≤ M * ε * (μ K).toReal := by
  have heq : rightConv μ f h (x * w) - rightConv μ f h x =
      ∫ y, f y * (h (y⁻¹ * (x * w)) - h (y⁻¹ * x)) ∂μ := by
    unfold rightConv
    rw [← integral_sub (integrable_rightConv_integrand μ hK hf hh hf0 (x * w))
      (integrable_rightConv_integrand μ hK hf hh hf0 x)]
    congr 1; ext y; ring
  rw [heq]
  have hgcont : Continuous (fun y : G ↦ h (y⁻¹ * (x * w)) - h (y⁻¹ * x)) :=
    (hh.comp (continuous_inv.mul continuous_const)).sub
      (hh.comp (continuous_inv.mul continuous_const))
  refine abs_integral_mul_le μ hK hf hgcont hf0 hM hfM (fun y ↦ ?_)
  rw [← mul_assoc]
  exact hhw (y⁻¹ * x)

/-- Continuity of `rightConv μ f h` when `f` and `h` are continuous with compact supports. -/
theorem continuous_rightConv [LocallyCompactSpace G] [T2Space G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    {K L : Set G} (hK : IsCompact K) (hL : IsCompact L) {f h : G → ℝ}
    (hf : Continuous f) (hh : Continuous h)
    (hf0 : ∀ y, y ∉ K → f y = 0) (hh0 : ∀ z, z ∉ L → h z = 0)
    {M : ℝ} (hM : 0 ≤ M) (hfM : ∀ y, |f y| ≤ M) :
    Continuous (rightConv μ f h) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := M * (μ K).toReal + 1
  have hCpos : 0 < C := by positivity
  obtain ⟨W, hW, hWbd⟩ := exists_nhds_one_right_unif_cont hL hh hh0 (ε := ε / C) (by positivity)
  have hpre : (fun x : G ↦ x₀⁻¹ * x) ⁻¹' W ∈ 𝓝 x₀ :=
    (continuous_const_mul x₀⁻¹).continuousAt.preimage_mem_nhds (by simpa using hW)
  refine Filter.mem_of_superset hpre fun x hx ↦ ?_
  change dist (rightConv μ f h x) (rightConv μ f h x₀) < ε
  rw [Real.dist_eq]
  have hle := abs_rightConv_right_sub_le μ hK hf hh hf0 hM hfM
    (fun z ↦ le_of_lt (hWbd z (x₀⁻¹ * x) hx)) x₀
  rw [mul_inv_cancel_left] at hle
  calc |rightConv μ f h x - rightConv μ f h x₀|
      ≤ M * (ε / C) * (μ K).toReal := hle
    _ = (M * (μ K).toReal) * (ε / C) := by ring
    _ < C * (ε / C) := by
        have hlt : M * (μ K).toReal < C := by dsimp [C]; linarith
        exact mul_lt_mul_of_pos_right hlt (by positivity)
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hCpos)

/-- Positivity of `rightConv μ f h 1` for nonnegative continuous compactly supported functions
positive at `1`. -/
theorem rightConv_pos_at_one (μ : Measure G) [Measure.IsHaarMeasure μ]
    {K : Set G} (hK : IsCompact K) {f h : G → ℝ} (hf : Continuous f) (hh : Continuous h)
    (hf0 : ∀ y, y ∉ K → f y = 0) (hfnn : ∀ y, 0 ≤ f y) (hhnn : ∀ y, 0 ≤ h y)
    (hf1 : 0 < f 1) (hh1 : 0 < h 1) :
    0 < rightConv μ f h 1 := by
  unfold rightConv
  have hcont : Continuous (fun y : G ↦ f y * h (y⁻¹ * 1)) :=
    hf.mul (hh.comp (continuous_inv.mul continuous_const))
  have hsupp : HasCompactSupport (fun y : G ↦ f y * h (y⁻¹ * 1)) :=
    HasCompactSupport.of_support_subset_isCompact hK fun y hy ↦ by
      by_contra hnot
      exact hy (by simp [hf0 y hnot])
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := (1 : G)) hsupp
    (fun y ↦ mul_nonneg (hfnn y) (hhnn _))
    (ne_of_gt (by simpa using mul_pos hf1 hh1))

end RightConv

/-! ### Left-Translation Stabilizer and Oscillation Norm -/

section LeftStabilizer

variable {G : Type*} [Group G]

/-- The left-translation stabilizer subgroup of a function `F : G → ℝ`. -/
def leftStabilizer (F : G → ℝ) : Subgroup G where
  carrier := {g : G | ∀ x : G, F (g⁻¹ * x) = F x}
  one_mem' x := by simp
  mul_mem' {a b} ha hb x := by rw [mul_inv_rev, mul_assoc, hb, ha]
  inv_mem' {a} ha x := by
    have h := ha (a * x)
    simpa [mul_assoc] using h.symm

/-- If `F 1 ≠ 0` and `F` vanishes outside `K`, then `leftStabilizer F ⊆ K⁻¹`. -/
theorem leftStabilizer_subset_inv {K : Set G} {F : G → ℝ} (hF1 : F 1 ≠ 0)
    (hF0 : ∀ x, x ∉ K → F x = 0) :
    (leftStabilizer F : Set G) ⊆ K⁻¹ := fun g hg ↦ by
  have h1 : F g⁻¹ = F 1 := by simpa using hg 1
  have hmem : g⁻¹ ∈ K := by
    by_contra hnot
    exact hF1 (h1.symm.trans (hF0 g⁻¹ hnot))
  exact Set.mem_inv.mpr hmem

/-- If `F : G → ℝ` is continuous with `F 1 ≠ 0` and vanishes outside a compact set `K`, then
`leftStabilizer F` is a compact subgroup contained in `K⁻¹`. -/
theorem isCompact_leftStabilizer [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Set G} (hK : IsCompact K) {F : G → ℝ} (hFc : Continuous F) (hF1 : F 1 ≠ 0)
    (hF0 : ∀ x, x ∉ K → F x = 0) :
    IsCompact (leftStabilizer F : Set G) := by
  have hclosed : IsClosed (leftStabilizer F : Set G) := by
    have heq : (leftStabilizer F : Set G) = ⋂ x : G, {g : G | F (g⁻¹ * x) = F x} := by
      ext g; simp [leftStabilizer]
    rw [heq]
    refine isClosed_iInter fun x ↦ isClosed_eq ?_ continuous_const
    exact hFc.comp (continuous_inv.mul continuous_const)
  exact hK.inv.of_isClosed_subset hclosed (leftStabilizer_subset_inv hF1 hF0)

/-- Uniform left-translation oscillation norm `sup_x |F (a⁻¹ * x) - F x|`. -/
noncomputable def leftTransNorm (F : G → ℝ) (a : G) : ℝ :=
  sSup {r : ℝ | ∃ x : G, r = |F (a⁻¹ * x) - F x|}

theorem leftTransNorm_bddAbove {F : G → ℝ} {M : ℝ} (hFM : ∀ x, |F x| ≤ M) (a : G) :
    BddAbove {r : ℝ | ∃ x : G, r = |F (a⁻¹ * x) - F x|} := by
  refine ⟨2 * M, ?_⟩
  rintro r ⟨x, rfl⟩
  calc |F (a⁻¹ * x) - F x| ≤ |F (a⁻¹ * x)| + |F x| := abs_sub _ _
    _ ≤ M + M := add_le_add (hFM _) (hFM _)
    _ = 2 * M := by ring

theorem leftTransNorm_nonneg {F : G → ℝ} {M : ℝ} (hFM : ∀ x, |F x| ≤ M) (a : G) :
    0 ≤ leftTransNorm F a :=
  le_trans (abs_nonneg _)
    (le_csSup (leftTransNorm_bddAbove hFM a) ⟨1, rfl⟩)

theorem abs_left_translate_sub_le {F : G → ℝ} {M : ℝ} (hFM : ∀ x, |F x| ≤ M) (a x : G) :
    |F (a⁻¹ * x) - F x| ≤ leftTransNorm F a :=
  le_csSup (leftTransNorm_bddAbove hFM a) ⟨x, rfl⟩

theorem leftTransNorm_le {F : G → ℝ} {a : G} {C : ℝ}
    (hC : ∀ x : G, |F (a⁻¹ * x) - F x| ≤ C) :
    leftTransNorm F a ≤ C :=
  csSup_le ⟨|F (a⁻¹ * 1) - F 1|, 1, rfl⟩ fun _ ⟨x, hr⟩ ↦ hr ▸ hC x

@[simp] theorem leftTransNorm_one (F : G → ℝ) : leftTransNorm F 1 = 0 := by
  apply le_antisymm
  · exact leftTransNorm_le fun x ↦ by simp
  · exact le_csSup ⟨0, by rintro _ ⟨x, rfl⟩; simp⟩ ⟨1, by simp⟩

theorem leftTransNorm_mul_le {F : G → ℝ} {M : ℝ} (hFM : ∀ x, |F x| ≤ M) (a b : G) :
    leftTransNorm F (a * b) ≤ leftTransNorm F a + leftTransNorm F b := by
  refine leftTransNorm_le fun x ↦ ?_
  rw [mul_inv_rev, mul_assoc]
  calc |F (b⁻¹ * (a⁻¹ * x)) - F x|
      ≤ |F (b⁻¹ * (a⁻¹ * x)) - F (a⁻¹ * x)| + |F (a⁻¹ * x) - F x| := abs_sub_le _ _ _
    _ ≤ leftTransNorm F b + leftTransNorm F a :=
        add_le_add (abs_left_translate_sub_le hFM b _) (abs_left_translate_sub_le hFM a x)
    _ = leftTransNorm F a + leftTransNorm F b := add_comm _ _

theorem leftTransNorm_list_prod_le {F : G → ℝ} {M : ℝ} (hFM : ∀ x, |F x| ≤ M) (L : List G) :
    leftTransNorm F L.prod ≤ (L.map (leftTransNorm F)).sum := by
  induction L with
  | nil => simp [leftTransNorm_one]
  | cons a t ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    exact le_trans (leftTransNorm_mul_le hFM a t.prod) (add_le_add le_rfl ih)

/-- Exact telescoping identity for iterated left-translations. -/
theorem telescope_left_translate (F : G → ℝ) (b x : G) (M : ℕ) :
    F ((b ^ M)⁻¹ * x) - F x =
      ∑ j ∈ Finset.range M, (F (b⁻¹ * ((b ^ j)⁻¹ * x)) - F ((b ^ j)⁻¹ * x)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih, pow_succ, mul_inv_rev, mul_assoc]
    ring

end LeftStabilizer

/-! ### Weighted Bump Functions and Finite List Minimization -/

section WeightedEscape

variable {G : Type*} [Group G]

omit [Group G] in
/-- Finset of all lists of exact length `k` with entries in `S`. -/
def listsOfLen [DecidableEq G] (S : Finset G) : ℕ → Finset (List G)
  | 0 => {[]}
  | k + 1 => (S ×ˢ listsOfLen S k).image fun p ↦ p.1 :: p.2

omit [Group G] in
theorem mem_listsOfLen_iff [DecidableEq G] {S : Finset G} {k : ℕ} {L : List G} :
    L ∈ listsOfLen S k ↔ (∀ a ∈ L, a ∈ S) ∧ L.length = k := by
  induction k generalizing L with
  | zero =>
    simp only [listsOfLen, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨fun a ha ↦ by simp [h] at ha, h⟩, fun h ↦ h.2⟩
  | succ k ih =>
    simp only [listsOfLen, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, t, ⟨haS, ht⟩, rfl⟩
      obtain ⟨htS, htlen⟩ := ih.mp ht
      refine ⟨fun x hx ↦ ?_, by simp [htlen]⟩
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact haS
      · exact htS x hxt
    · rintro ⟨hS, hlen⟩
      cases L with
      | nil => simp at hlen
      | cons a t =>
        refine ⟨a, t, ⟨hS a (by simp), ih.mpr ⟨fun x hx ↦ hS x (by simp [hx]), ?_⟩⟩, rfl⟩
        simpa using hlen

omit [Group G] in
/-- Finset of all lists of length `≤ N` with entries in `S`. -/
def listsOfLenLE [DecidableEq G] (S : Finset G) (N : ℕ) : Finset (List G) :=
  (Finset.range (N + 1)).biUnion (listsOfLen S)

omit [Group G] in
theorem mem_listsOfLenLE_iff [DecidableEq G] {S : Finset G} {N : ℕ} {L : List G} :
    L ∈ listsOfLenLE S N ↔ (∀ a ∈ L, a ∈ S) ∧ L.length ≤ N := by
  simp only [listsOfLenLE, Finset.mem_biUnion, Finset.mem_range, mem_listsOfLen_iff]
  constructor
  · rintro ⟨k, hk, hS, rfl⟩
    exact ⟨hS, Nat.lt_succ_iff.mp hk⟩
  · rintro ⟨hS, hle⟩
    exact ⟨L.length, Nat.lt_succ_of_le hle, hS, rfl⟩

/-- Given a finite alphabet `S` with strictly positive weights `w` and an escaping list `L₀` over
`S`, there exists a list `w_min` over `S` with `w_min.prod ∉ U₀` minimizing total weight `(w_min.map
w).sum` among ALL escaping lists over `S`. -/
theorem exists_min_escaping_list {U₀ : Set G} {S : Finset G} {w : G → ℝ}
    (hwpos : ∀ a ∈ S, 0 < w a) {L₀ : List G} (hL₀S : ∀ a ∈ L₀, a ∈ S) (hL₀not : L₀.prod ∉ U₀)
    (h1U₀ : (1 : G) ∈ U₀) :
    ∃ L : List G,
      (∀ a ∈ L, a ∈ S) ∧ L.prod ∉ U₀ ∧ (L.map w).sum ≤ (L₀.map w).sum ∧
      ∀ v : List G, (∀ a ∈ v, a ∈ S) → (v.map w).sum < (L.map w).sum → v.prod ∈ U₀ := by
  classical
  have hL₀ne : L₀ ≠ [] := fun h ↦ by subst h; exact hL₀not h1U₀
  have hSne : S.Nonempty := by
    cases L₀ with
    | nil => exact (hL₀ne rfl).elim
    | cons a _ => exact ⟨a, hL₀S a (by simp)⟩
  let m : ℝ := S.inf' hSne w
  have hmpos : 0 < m := (Finset.lt_inf'_iff hSne).mpr hwpos
  let B : ℝ := (L₀.map w).sum
  let N : ℕ := Nat.floor (B / m)
  have hmul : ∀ v : List G, (∀ a ∈ v, a ∈ S) → (v.length : ℝ) * m ≤ (v.map w).sum := fun v hvS ↦ by
    induction v with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        List.map_cons, List.sum_cons]
      have ha : m ≤ w a := Finset.inf'_le w (hvS a (by simp))
      have ht := ih (fun x hx ↦ hvS x (by simp [hx]))
      linarith
  have hlen_le : ∀ v : List G, (∀ a ∈ v, a ∈ S) → (v.map w).sum ≤ B → v.length ≤ N :=
    fun v hvS hvle ↦
      Nat.le_floor ((le_div_iff₀ hmpos).mpr (le_trans (hmul v hvS) hvle))
  let cand : Finset (List G) := (listsOfLenLE S N).filter fun v ↦ v.prod ∉ U₀
  have hL₀mem : L₀ ∈ cand := by
    rw [Finset.mem_filter]
    exact ⟨mem_listsOfLenLE_iff.mpr ⟨hL₀S, hlen_le L₀ hL₀S le_rfl⟩, hL₀not⟩
  obtain ⟨L, hLmem, hLmin⟩ := cand.exists_min_image (fun v ↦ (v.map w).sum) ⟨L₀, hL₀mem⟩
  rw [Finset.mem_filter, mem_listsOfLenLE_iff] at hLmem
  refine ⟨L, hLmem.1.1, hLmem.2, hLmin L₀ hL₀mem, fun v hvS hvlt ↦ ?_⟩
  by_contra hvnot
  have hvleB : (v.map w).sum ≤ B := le_trans (le_of_lt hvlt) (hLmin L₀ hL₀mem)
  have hvmem : v ∈ cand := by
    rw [Finset.mem_filter]
    exact ⟨mem_listsOfLenLE_iff.mpr ⟨hvS, hlen_le v hvS hvleB⟩, hvnot⟩
  exact not_le_of_gt hvlt (hLmin v hvmem)

/-- Weighted Gleason supremum bump function associated to a finite symmetric alphabet `S`,
weight function `w`, threshold `E > 0`, and base bump `φ`. -/
noncomputable def weightedBump (S : Finset G) (w : G → ℝ) (E : ℝ) (φ : G → ℝ) (x : G) : ℝ :=
  sSup {r : ℝ | ∃ v : List G, (∀ a ∈ v, a ∈ S) ∧ (v.map w).sum < E ∧
    r = (1 - (v.map w).sum / E) * φ (v.prod⁻¹ * x)}

omit [Group G] in
private lemma weightedBump_factor_bounds {S : Finset G} {w : G → ℝ} {E : ℝ} {v : List G}
    (hwnn : ∀ a ∈ S, 0 ≤ w a) (hE : 0 < E) (hvS : ∀ a ∈ v, a ∈ S) (hvlt : (v.map w).sum < E) :
    0 ≤ 1 - (v.map w).sum / E ∧ 1 - (v.map w).sum / E ≤ 1 := by
  have hsum_nn : 0 ≤ (v.map w).sum := List.sum_nonneg fun z hz ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact hwnn a (hvS a ha)
  have hdiv_nn : 0 ≤ (v.map w).sum / E := div_nonneg hsum_nn (le_of_lt hE)
  have hdiv_lt : (v.map w).sum / E < 1 := (div_lt_one hE).mpr hvlt
  exact ⟨by linarith, by linarith⟩

theorem weightedBump_bddAbove {S : Finset G} {w : G → ℝ} {E : ℝ} {φ : G → ℝ}
    (hwnn : ∀ a ∈ S, 0 ≤ w a) (hE : 0 < E) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (x : G) :
    BddAbove {r : ℝ | ∃ v : List G, (∀ a ∈ v, a ∈ S) ∧ (v.map w).sum < E ∧
      r = (1 - (v.map w).sum / E) * φ (v.prod⁻¹ * x)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨v, hvS, hvlt, rfl⟩
  have ⟨_, hfac_le⟩ := weightedBump_factor_bounds hwnn hE hvS hvlt
  calc (1 - (v.map w).sum / E) * φ (v.prod⁻¹ * x)
      ≤ 1 * 1 := mul_le_mul hfac_le (hφ01 _).2 (hφ01 _).1 zero_le_one
    _ = 1 := one_mul 1

theorem le_weightedBump {S : Finset G} {w : G → ℝ} {E : ℝ} {φ : G → ℝ}
    (hwnn : ∀ a ∈ S, 0 ≤ w a) (hE : 0 < E) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (x : G) :
    φ x ≤ weightedBump S w E φ x := by
  refine le_csSup (weightedBump_bddAbove hwnn hE hφ01 x) ⟨[], by simp, by simpa using hE, ?_⟩
  simp

theorem weightedBump_le_one {S : Finset G} {w : G → ℝ} {E : ℝ} {φ : G → ℝ}
    (hwnn : ∀ a ∈ S, 0 ≤ w a) (hE : 0 < E) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (x : G) :
    weightedBump S w E φ x ≤ 1 := by
  refine csSup_le ⟨φ x, [], by simp, by simpa using hE, by simp⟩ ?_
  rintro r ⟨v, hvS, hvlt, rfl⟩
  have ⟨_, hfac_le⟩ := weightedBump_factor_bounds hwnn hE hvS hvlt
  calc (1 - (v.map w).sum / E) * φ (v.prod⁻¹ * x)
      ≤ 1 * 1 := mul_le_mul hfac_le (hφ01 _).2 (hφ01 _).1 zero_le_one
    _ = 1 := one_mul 1

theorem weightedBump_nonneg {S : Finset G} {w : G → ℝ} {E : ℝ} {φ : G → ℝ}
    (hwnn : ∀ a ∈ S, 0 ≤ w a) (hE : 0 < E) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (x : G) :
    0 ≤ weightedBump S w E φ x :=
  le_trans (hφ01 x).1 (le_weightedBump hwnn hE hφ01 x)

theorem weightedBump_eq_zero_of_not_mem {S : Finset G} {w : G → ℝ} {E : ℝ} {φ : G → ℝ}
    {U₀ U₁ : Set G} (hwnn : ∀ a ∈ S, 0 ≤ w a) (hE : 0 < E) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hprod : ∀ v : List G, (∀ a ∈ v, a ∈ S) → (v.map w).sum < E → v.prod ∈ U₀)
    (hφ0 : ∀ y, y ∉ U₁ → φ y = 0) {x : G} (hx : x ∉ U₀ * U₁) :
    weightedBump S w E φ x = 0 := by
  apply le_antisymm
  · refine csSup_le ⟨φ x, [], by simp, by simpa using hE, by simp⟩ ?_
    rintro r ⟨v, hvS, hvlt, rfl⟩
    have hvU₀ : v.prod ∈ U₀ := hprod v hvS hvlt
    have hnotU₁ : v.prod⁻¹ * x ∉ U₁ := fun hmem ↦
      hx ⟨v.prod, hvU₀, v.prod⁻¹ * x, hmem, mul_inv_cancel_left _ _⟩
    rw [hφ0 _ hnotU₁, mul_zero]
  · exact weightedBump_nonneg hwnn hE hφ01 x

/-- Uniform right-continuity inheritance for `weightedBump`. -/
theorem weightedBump_right_sub_le {S : Finset G} {w : G → ℝ} {E : ℝ} {φ : G → ℝ}
    (hwnn : ∀ a ∈ S, 0 ≤ w a) (hE : 0 < E) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    {g : G} {ε : ℝ} (hε : 0 ≤ ε) (hφg : ∀ z : G, |φ (z * g) - φ z| ≤ ε) (x : G) :
    |weightedBump S w E φ (x * g) - weightedBump S w E φ x| ≤ ε := by
  have hle_dir : ∀ (y h : G), (∀ z : G, φ (z * h) ≤ φ z + ε) →
      weightedBump S w E φ (y * h) ≤ weightedBump S w E φ y + ε := fun y h hφh ↦ by
    refine csSup_le ⟨φ (y * h), [], by simp, by simpa using hE, by simp⟩ ?_
    rintro r ⟨v, hvS, hvlt, rfl⟩
    have ⟨hfac_nn, hfac_le⟩ := weightedBump_factor_bounds hwnn hE hvS hvlt
    have hmem : (1 - (v.map w).sum / E) * φ (v.prod⁻¹ * y) ≤ weightedBump S w E φ y :=
      le_csSup (weightedBump_bddAbove hwnn hE hφ01 y) ⟨v, hvS, hvlt, rfl⟩
    have hstep := hφh (v.prod⁻¹ * y)
    rw [← mul_assoc]
    calc (1 - (v.map w).sum / E) * φ (v.prod⁻¹ * y * h)
        ≤ (1 - (v.map w).sum / E) * (φ (v.prod⁻¹ * y) + ε) :=
          mul_le_mul_of_nonneg_left hstep hfac_nn
      _ = (1 - (v.map w).sum / E) * φ (v.prod⁻¹ * y) + (1 - (v.map w).sum / E) * ε := by ring
      _ ≤ weightedBump S w E φ y + 1 * ε := by
          gcongr
      _ = weightedBump S w E φ y + ε := by ring
  rw [abs_sub_le_iff]
  constructor
  · have h1 := hle_dir x g fun z ↦ by linarith [(abs_sub_le_iff.mp (hφg z)).1]
    linarith
  · have h2 := hle_dir (x * g) g⁻¹ fun z ↦ by
      have h := (abs_sub_le_iff.mp (hφg (z * g⁻¹))).2
      rw [inv_mul_cancel_right] at h
      linarith
    rw [mul_inv_cancel_right] at h2
    linarith

/-- Continuity of `weightedBump` when `φ` is continuous and vanishes outside a compact set. -/
theorem continuous_weightedBump [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]
    {S : Finset G} {w : G → ℝ} {E : ℝ} {φ : G → ℝ} {K : Set G}
    (hK : IsCompact K) (hwnn : ∀ a ∈ S, 0 ≤ w a) (hE : 0 < E)
    (hφc : Continuous φ) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (hφ0 : ∀ x, x ∉ K → φ x = 0) :
    Continuous (weightedBump S w E φ) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨W, hW, hWbd⟩ := exists_nhds_one_right_unif_cont hK hφc hφ0 (ε := ε / 2) (by linarith)
  have hpre : (fun x : G ↦ x₀⁻¹ * x) ⁻¹' W ∈ 𝓝 x₀ :=
    (continuous_const_mul x₀⁻¹).continuousAt.preimage_mem_nhds (by simpa using hW)
  refine Filter.mem_of_superset hpre fun x hx ↦ ?_
  change dist (weightedBump S w E φ x) (weightedBump S w E φ x₀) < ε
  rw [Real.dist_eq]
  have hle := weightedBump_right_sub_le hwnn hE hφ01 (by linarith)
    (fun z ↦ le_of_lt (hWbd z (x₀⁻¹ * x) hx)) x₀
  rw [mul_inv_cancel_left] at hle
  linarith

/-- Weighted left-Lipschitz bound for `weightedBump`: for every `a ∈ S`,
`|f (a⁻¹ * x) - f x| ≤ w a / E`. -/
theorem weightedBump_left_lipschitz {S : Finset G} {w : G → ℝ} {E : ℝ} {φ : G → ℝ}
    (hwnn : ∀ a ∈ S, 0 ≤ w a) (hSinv : ∀ a ∈ S, a⁻¹ ∈ S ∧ w a⁻¹ = w a)
    (hE : 0 < E) (hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {a : G} (ha : a ∈ S) (x : G) :
    |weightedBump S w E φ (a⁻¹ * x) - weightedBump S w E φ x| ≤ w a / E := by
  have hdir : ∀ {b : G} (hb : b ∈ S) (y : G),
      weightedBump S w E φ (b⁻¹ * y) ≤ weightedBump S w E φ y + w b / E := fun {b} hb y ↦ by
    refine csSup_le ⟨φ (b⁻¹ * y), [], by simp, by simpa using hE, by simp⟩ ?_
    rintro r ⟨v, hvS, hvlt, rfl⟩
    by_cases hlt : w b + (v.map w).sum < E
    · have hbvS : ∀ c ∈ b :: v, c ∈ S := fun c hc ↦ by
        rcases List.mem_cons.mp hc with rfl | hcv
        · exact hb
        · exact hvS c hcv
      have hbvsum : ((b :: v).map w).sum < E := by simpa using hlt
      have hmem : (1 - ((b :: v).map w).sum / E) * φ ((b :: v).prod⁻¹ * y) ≤
          weightedBump S w E φ y :=
        le_csSup (weightedBump_bddAbove hwnn hE hφ01 y) ⟨b :: v, hbvS, hbvsum, rfl⟩
      have hprod : (b :: v).prod⁻¹ * y = v.prod⁻¹ * (b⁻¹ * y) := by
        simp [mul_inv_rev, mul_assoc]
      rw [hprod, List.map_cons, List.sum_cons] at hmem
      have hφle : φ (v.prod⁻¹ * (b⁻¹ * y)) ≤ 1 := (hφ01 _).2
      have hwb : 0 ≤ w b / E := div_nonneg (hwnn b hb) (le_of_lt hE)
      have hdiff : (1 - (v.map w).sum / E) * φ (v.prod⁻¹ * (b⁻¹ * y)) =
          (1 - (w b + (v.map w).sum) / E) * φ (v.prod⁻¹ * (b⁻¹ * y)) +
            (w b / E) * φ (v.prod⁻¹ * (b⁻¹ * y)) := by ring
      rw [hdiff]
      have hmul : (w b / E) * φ (v.prod⁻¹ * (b⁻¹ * y)) ≤ w b / E := by
        calc (w b / E) * φ (v.prod⁻¹ * (b⁻¹ * y)) ≤ (w b / E) * 1 :=
              mul_le_mul_of_nonneg_left hφle hwb
          _ = w b / E := mul_one _
      linarith
    · push Not at hlt
      have hfac_le : 1 - (v.map w).sum / E ≤ w b / E := by
        have h1 : E / E ≤ (w b + (v.map w).sum) / E := div_le_div_of_nonneg_right hlt (le_of_lt hE)
        rw [div_self (ne_of_gt hE), add_div] at h1
        linarith
      have hle1 : (1 - (v.map w).sum / E) * φ (v.prod⁻¹ * (b⁻¹ * y)) ≤ w b / E := by
        calc (1 - (v.map w).sum / E) * φ (v.prod⁻¹ * (b⁻¹ * y))
            ≤ (w b / E) * 1 := mul_le_mul hfac_le (hφ01 _).2 (hφ01 _).1
              (div_nonneg (hwnn b hb) (le_of_lt hE))
          _ = w b / E := mul_one _
      have hfnn : 0 ≤ weightedBump S w E φ y := weightedBump_nonneg hwnn hE hφ01 y
      linarith
  rw [abs_sub_le_iff]
  constructor
  · linarith [hdir ha x]
  · obtain ⟨hainv, hwainv⟩ := hSinv a ha
    have h2 := hdir hainv (a⁻¹ * x)
    rw [inv_inv, mul_inv_cancel_left, hwainv] at h2
    linarith

/-! ### Variable-Size Gleason Escape-Time Lemma -/

/-- **Variable-Size Gleason Escape-Time Lemma**: if `U₀` is a compact symmetric identity
neighborhood in a locally compact Hausdorff topological group `G` such that `U₀ ^ 3` contains no
nontrivial subgroup of `G`, then there exists `δ > 0` such that every finite list `L` with
`∑_{a ∈ L} escapeNorm U₀ a < δ` satisfies `L.prod ∈ U₀`. -/
theorem exists_list_prod_mem_of_escapeNorm_sum_lt [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G]
    {U₀ : Set G} (hU₀c : IsCompact U₀) (hU₀nhds : U₀ ∈ 𝓝 (1 : G)) (hU₀inv : U₀⁻¹ = U₀)
    (hnss3 : ∀ H : Subgroup G, (H : Set G) ⊆ U₀ ^ 3 → H = ⊥) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L : List G, (L.map (escapeNorm U₀)).sum < δ → L.prod ∈ U₀ := by
  classical
  have h1U₀ : (1 : G) ∈ U₀ := mem_of_mem_nhds hU₀nhds
  have hU₀sub3 : U₀ ⊆ U₀ ^ 3 := fun x hx ↦ by
    rw [pow_succ, pow_succ, pow_one]
    exact ⟨x * 1, ⟨x, hx, 1, h1U₀, rfl⟩, 1, h1U₀, by simp⟩
  have hnss1 : ∀ H : Subgroup G, (H : Set G) ⊆ U₀ → H = ⊥ := fun H hH ↦
    hnss3 H (hH.trans hU₀sub3)
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  obtain ⟨U₁, hU₁c, hU₁nhds, hU₁inv, hU₁sub⟩ := exists_compact_symm_nhds_one_subset hU₀nhds
  obtain ⟨Kφ, φ, hKφc, hKφsub, hφc, hφ01, hφ1, hφ0⟩ := exists_continuous_bump_nhds_one hU₁nhds
  obtain ⟨Kh, h, hKhc, hKhsub, hhc, hh01, hh1, hh0⟩ := exists_continuous_bump_nhds_one hU₁nhds
  have hφ0_U₁ : ∀ x, x ∉ U₁ → φ x = 0 := fun x hx ↦ hφ0 x fun hmem ↦ hx (hKφsub hmem)
  have hh0_U₁ : ∀ x, x ∉ U₁ → h x = 0 := fun x hx ↦ hh0 x fun hmem ↦ hx (hKhsub hmem)
  have hbase_pos : 0 < rightConv μ φ h 1 :=
    rightConv_pos_at_one μ hKφc hφc hhc hφ0 (fun y ↦ (hφ01 y).1) (fun y ↦ (hh01 y).1)
      (by linarith) (by linarith)
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ L : List G,
      (L.map (escapeNorm U₀)).sum < (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ∧ L.prod ∉ U₀ := fun n ↦
    hnot ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) (by positivity)
  choose L₀ hL₀sum hL₀not using hex
  have hmin_ex : ∀ n : ℕ, ∃ (S : Finset G) (w : List G),
      (∀ a ∈ S, 0 < escapeNorm U₀ a) ∧ (∀ a ∈ S, a⁻¹ ∈ S) ∧
      (∀ a ∈ w, a ∈ S) ∧ w.prod ∉ U₀ ∧
      (w.map (escapeNorm U₀)).sum < (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ∧
      ∀ v : List G, (∀ a ∈ v, a ∈ S) →
        (v.map (escapeNorm U₀)).sum < (w.map (escapeNorm U₀)).sum → v.prod ∈ U₀ := fun n ↦ by
    let L₁ : List G := (L₀ n).filter fun a ↦ a ≠ 1
    have hL₁prod : L₁.prod = (L₀ n).prod := by
      dsimp only [L₁]
      generalize L₀ n = L
      induction L with
      | nil => rfl
      | cons a t ih =>
        rw [List.filter_cons]
        by_cases ha : a = 1
        · subst ha
          have hdec : decide ((1 : G) ≠ 1) = false := decide_eq_false (not_not.mpr rfl)
          rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte, List.prod_cons, one_mul, ih]
        · have hdec : decide (a ≠ 1) = true := decide_eq_true ha
          rw [hdec]; simp only [↓reduceIte, List.prod_cons, ih]
    have hL₁sum : (L₁.map (escapeNorm U₀)).sum = ((L₀ n).map (escapeNorm U₀)).sum := by
      dsimp only [L₁]
      generalize L₀ n = L
      induction L with
      | nil => rfl
      | cons a t ih =>
        rw [List.filter_cons]
        by_cases ha : a = 1
        · subst ha
          have hdec : decide ((1 : G) ≠ 1) = false := decide_eq_false (not_not.mpr rfl)
          rw [hdec]
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
            escapeNorm_one h1U₀, zero_add, ih]
        · have hdec : decide (a ≠ 1) = true := decide_eq_true ha
          rw [hdec]; simp only [↓reduceIte, List.map_cons, List.sum_cons, ih]
    let S : Finset G := L₁.toFinset ∪ L₁.toFinset.image Inv.inv
    have hSne1 : ∀ a ∈ S, a ≠ 1 := fun a ha h1 ↦ by
      subst h1
      rcases Finset.mem_union.mp ha with hmem | hmem
      · exact (List.mem_filter.mp (List.mem_toFinset.mp hmem)).2 |> of_decide_eq_true <| rfl
      · obtain ⟨b, hb, hbinv⟩ := Finset.mem_image.mp hmem
        have hb1 : b = 1 := inv_eq_one.mp hbinv
        subst hb1
        exact (List.mem_filter.mp (List.mem_toFinset.mp hb)).2 |> of_decide_eq_true <| rfl
    have hSpos : ∀ a ∈ S, 0 < escapeNorm U₀ a := fun a ha ↦ by
      refine lt_of_le_of_ne (escapeNorm_nonneg U₀ a) fun h0 ↦ hSne1 a ha ?_
      have hsub : (Subgroup.zpowers a : Set G) ⊆ U₀ := by
        rintro _ ⟨k, rfl⟩
        exact (escapeNorm_eq_zero_iff_zpow h1U₀ hU₀inv a).mp h0.symm k
      exact Subgroup.mem_bot.mp (hnss1 (Subgroup.zpowers a) hsub ▸ Subgroup.mem_zpowers a)
    have hSinv : ∀ a ∈ S, a⁻¹ ∈ S := fun a ha ↦ by
      rcases Finset.mem_union.mp ha with hmem | hmem
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hmem
        rw [inv_inv]
        exact Finset.mem_union_left _ hb
    have hL₁S : ∀ a ∈ L₁, a ∈ S := fun a ha ↦ Finset.mem_union_left _ (List.mem_toFinset.mpr ha)
    obtain ⟨w, hwS, hwnot, hwle, hwmin⟩ :=
      exists_min_escaping_list hSpos hL₁S (hL₁prod ▸ hL₀not n) h1U₀
    exact ⟨S, w, hSpos, hSinv, hwS, hwnot, lt_of_le_of_lt hwle (hL₁sum ▸ hL₀sum n), hwmin⟩
  choose S w hSpos hSinv hwS hwnot hwsum hwmin using hmin_ex
  let E : ℕ → ℝ := fun n ↦ (w n |>.map (escapeNorm U₀)).sum
  have hwne : ∀ n : ℕ, w n ≠ [] := fun n h ↦ hwnot n (by rw [h, List.prod_nil]; exact h1U₀)
  have hEpos : ∀ n : ℕ, 0 < E n := fun n ↦ by
    cases hw : w n with
    | nil => exact (hwne n hw).elim
    | cons a t =>
      dsimp [E]; rw [hw, List.map_cons, List.sum_cons]
      have ha : 0 < escapeNorm U₀ a := hSpos n a (hwS n a (by rw [hw]; simp))
      have ht : 0 ≤ (t.map (escapeNorm U₀)).sum := List.sum_nonneg fun z hz ↦ by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
        exact escapeNorm_nonneg U₀ b
      linarith
  have hwprod_U₀2 : ∀ n : ℕ, (w n).prod ∈ U₀ * U₀ := fun n ↦ by
    let v : List G := (w n).dropLast
    let a : G := (w n).getLast (hwne n)
    have hveq : w n = v ++ [a] := (List.dropLast_append_getLast (hwne n)).symm
    have haS : a ∈ S n := hwS n a (by rw [hveq]; simp)
    have hvS : ∀ b ∈ v, b ∈ S n := fun b hb ↦ hwS n b (by rw [hveq]; simp [hb])
    have hvlt : (v.map (escapeNorm U₀)).sum < E n := by
      dsimp [E]; rw [hveq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      linarith [hSpos n a haS]
    have hvU₀ : v.prod ∈ U₀ := hwmin n v hvS hvlt
    have halt1 : escapeNorm U₀ a < 1 := by
      have hale : escapeNorm U₀ a ≤ E n := by
        dsimp [E]
        rw [hveq, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have hvnn : 0 ≤ (v.map (escapeNorm U₀)).sum := List.sum_nonneg fun z hz ↦ by
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
          exact escapeNorm_nonneg U₀ b
        linarith
      have h1lt : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast (by omega : 1 < n + 2)
      exact lt_trans (lt_of_le_of_lt hale (hwsum n)) h1lt
    have haU₀ : a ∈ U₀ := by
      have hpow := pow_mem_of_escapeNorm_lt h1U₀ (Nat.zero_lt_one)
        (by simpa using halt1) 1 le_rfl
      simpa using hpow
    rw [hveq, List.prod_append, List.prod_singleton]
    exact ⟨v.prod, hvU₀, a, haU₀, rfl⟩
  obtain ⟨w_lim, ⟨hwlim_mem, hwlim_lim⟩⟩ :
      ∃ w_lim ∈ U₀ * U₀, Tendsto (fun n ↦ (w n).prod) (ultraFilter : Filter ℕ) (𝓝 w_lim) :=
    exists_tendsto_ultraFilter_of_isCompact (hU₀c.mul hU₀c) (Filter.Eventually.of_forall hwprod_U₀2)
  have hwlim_notint : w_lim ∉ interior U₀ :=
    isOpen_interior.isClosed_compl.mem_of_tendsto hwlim_lim
      (Filter.Eventually.of_forall fun n hmem ↦ hwnot n (interior_subset hmem))
  have hwlim_ne1 : w_lim ≠ 1 := fun h1 ↦
    hwlim_notint (h1 ▸ mem_interior_iff_mem_nhds.mpr hU₀nhds)
  -- Build weighted bumps `f n` and smoothed Gleason functions `F n = rightConv μ (f n) h`.
  let f : ℕ → G → ℝ := fun n ↦ weightedBump (S n) (escapeNorm U₀) (E n) φ
  let F : ℕ → G → ℝ := fun n ↦ rightConv μ (f n) h
  let Kf : Set G := U₀ * U₁
  have hKfc : IsCompact Kf := hU₀c.mul hU₁c
  let KF : Set G := Kf * U₁
  have hKFc : IsCompact KF := hKfc.mul hU₁c
  have hf_cont : ∀ n, Continuous (f n) := fun n ↦
    continuous_weightedBump hKφc (fun a _ ↦ escapeNorm_nonneg U₀ a) (hEpos n) hφc hφ01 hφ0
  have hf_bdd : ∀ n x, |f n x| ≤ 1 := fun n x ↦ by
    rw [abs_of_nonneg (weightedBump_nonneg (fun a _ ↦ escapeNorm_nonneg U₀ a) (hEpos n) hφ01 x)]
    exact weightedBump_le_one (fun a _ ↦ escapeNorm_nonneg U₀ a) (hEpos n) hφ01 x
  have hf_supp : ∀ n x, x ∉ Kf → f n x = 0 := fun n x hx ↦
    weightedBump_eq_zero_of_not_mem (fun a _ ↦ escapeNorm_nonneg U₀ a) (hEpos n) hφ01
      (hwmin n) hφ0_U₁ hx
  have hF_bdd : ∀ n x, |F n x| ≤ (μ Kf).toReal := fun n x ↦ by
    have hle := abs_rightConv_le μ hKfc (hf_cont n) hhc (hf_supp n) zero_le_one
      (hf_bdd n) (fun z ↦ by rw [abs_of_nonneg (hh01 z).1]; exact (hh01 z).2) x
    simpa using hle
  have hF_supp : ∀ n x, x ∉ KF → F n x = 0 := fun n x hx ↦
    rightConv_eq_zero_of_not_mem μ (hf_supp n) hh0_U₁ hx
  have hF_equi : ∀ ε : ℝ, 0 < ε → ∃ W ∈ 𝓝 (1 : G),
      ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : G, ∀ z ∈ W, |F n (x * z) - F n x| ≤ ε :=
    fun ε hε ↦ by
      let C : ℝ := (μ Kf).toReal + 1
      have hCpos : 0 < C := by positivity
      obtain ⟨W, hW, hWbd⟩ :=
        exists_nhds_one_right_unif_cont hKhc hhc hh0 (ε := ε / C) (by positivity)
      refine ⟨W, hW, Filter.Eventually.of_forall fun n x z hz ↦ ?_⟩
      have hle := abs_rightConv_right_sub_le μ hKfc (hf_cont n) hhc (hf_supp n) zero_le_one
        (hf_bdd n) (fun y ↦ le_of_lt (hWbd y z hz)) x
      calc |F n (x * z) - F n x| ≤ 1 * (ε / C) * (μ Kf).toReal := hle
        _ = (μ Kf).toReal * (ε / C) := by ring
        _ ≤ C * (ε / C) := by
            have : (μ Kf).toReal ≤ C := by dsimp [C]; linarith
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hCpos)
  obtain ⟨F_lim, hFlim_cont, -, hFlim_supp, hFlim_unif⟩ :=
    exists_uniform_ultraFilter_limit_of_right_equicont hKFc
      (Filter.Eventually.of_forall hF_bdd) (Filter.Eventually.of_forall hF_supp) hF_equi
  have hF_ge_base : ∀ n, rightConv μ φ h 1 ≤ F n 1 := fun n ↦ by
    unfold F rightConv
    refine integral_mono (integrable_rightConv_integrand μ hKφc hφc hhc hφ0 1)
      (integrable_rightConv_integrand μ hKfc (hf_cont n) hhc (hf_supp n) 1) fun y ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (le_weightedBump (fun a _ ↦ escapeNorm_nonneg U₀ a) (hEpos n) hφ01 y) (hh01 _).1
  have hFlim_pos : 0 < F_lim 1 := by
    have hlim1 : Tendsto (fun n ↦ F n 1) (ultraFilter : Filter ℕ) (𝓝 (F_lim 1)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      exact (hFlim_unif (ε / 2) (by linarith)).mono fun n hn ↦ by
        change |F n 1 - F_lim 1| < ε
        linarith [hn 1]
    exact lt_of_lt_of_le hbase_pos (ge_of_tendsto hlim1 (Filter.Eventually.of_forall hF_ge_base))
  -- Choose `b n ∈ w n` maximizing `leftTransNorm (F n) a / escapeNorm U₀ a` over `w n`.
  have hb_ex : ∀ n : ℕ, ∃ b ∈ w n,
      ∀ a ∈ w n, leftTransNorm (F n) a / escapeNorm U₀ a ≤
        leftTransNorm (F n) b / escapeNorm U₀ b := fun n ↦ by
    have hne : (w n).toFinset.Nonempty := by
      cases hw : w n with
      | nil => exact (hwne n hw).elim
      | cons a _ => exact ⟨a, List.mem_toFinset.mpr (by simp)⟩
    obtain ⟨b, hbmem, hbmax⟩ :=
      (w n).toFinset.exists_max_image (fun a ↦ leftTransNorm (F n) a / escapeNorm U₀ a) hne
    exact ⟨b, List.mem_toFinset.mp hbmem, fun a ha ↦ hbmax a (List.mem_toFinset.mpr ha)⟩
  choose b hbmem hbmax using hb_ex
  have hbS : ∀ n, b n ∈ S n := fun n ↦ hwS n (b n) (hbmem n)
  have hbpos : ∀ n, 0 < escapeNorm U₀ (b n) := fun n ↦ hSpos n (b n) (hbS n)
  have hbleE : ∀ n, escapeNorm U₀ (b n) ≤ E n := fun n ↦ by
    dsimp [E]
    exact List.single_le_sum
      (fun z hz ↦ by
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz
        exact escapeNorm_nonneg U₀ a)
      _ (List.mem_map_of_mem (hbmem n))
  have hbU₀ : ∀ n, b n ∈ U₀ := fun n ↦ by
    have hlt1 : escapeNorm U₀ (b n) < 1 := by
      have h1 : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast (by omega : 1 < n + 2)
      exact lt_trans (lt_of_le_of_lt (hbleE n) (hwsum n)) h1
    have hpow := pow_mem_of_escapeNorm_lt h1U₀ Nat.zero_lt_one (by simpa using hlt1) 1 le_rfl
    simpa using hpow
  -- Define rescaled discrete derivative `u n x = (E n / ‖b n‖) * (F n ((b n)⁻¹ * x) - F n x)`.
  let v : ℕ → G → ℝ := fun n y ↦
    (E n / escapeNorm U₀ (b n)) * (f n ((b n)⁻¹ * y) - f n y)
  let u : ℕ → G → ℝ := fun n x ↦
    (E n / escapeNorm U₀ (b n)) * (F n ((b n)⁻¹ * x) - F n x)
  let Kv : Set G := U₀ * Kf
  have hKvc : IsCompact Kv := hU₀c.mul hKfc
  let Ku : Set G := Kv * U₁
  have hKuc : IsCompact Ku := hKvc.mul hU₁c
  have hv_cont : ∀ n, Continuous (v n) := fun n ↦
    continuous_const.mul (((hf_cont n).comp (continuous_const_mul _)).sub (hf_cont n))
  have hv_bdd : ∀ n y, |v n y| ≤ 1 := fun n y ↦ by
    dsimp [v]
    rw [abs_mul, abs_of_pos (div_pos (hEpos n) (hbpos n))]
    have hlip := weightedBump_left_lipschitz (fun a _ ↦ escapeNorm_nonneg U₀ a)
      (fun a ha ↦ ⟨hSinv n a ha, escapeNorm_inv hU₀inv a⟩) (hEpos n) hφ01 (hbS n) y
    calc (E n / escapeNorm U₀ (b n)) * |f n ((b n)⁻¹ * y) - f n y|
        ≤ (E n / escapeNorm U₀ (b n)) * (escapeNorm U₀ (b n) / E n) :=
          mul_le_mul_of_nonneg_left hlip (le_of_lt (div_pos (hEpos n) (hbpos n)))
      _ = 1 := by
          have h1 : E n ≠ 0 := ne_of_gt (hEpos n)
          have h2 : escapeNorm U₀ (b n) ≠ 0 := ne_of_gt (hbpos n)
          field_simp [h1, h2]
  have hv_supp : ∀ n y, y ∉ Kv → v n y = 0 := fun n y hy ↦ by
    dsimp [v]
    have hnotKf : y ∉ Kf := fun hmem ↦ hy ⟨1, h1U₀, y, hmem, one_mul y⟩
    have hnotKf2 : (b n)⁻¹ * y ∉ Kf := fun hmem ↦
      hy ⟨b n, hbU₀ n, (b n)⁻¹ * y, hmem, mul_inv_cancel_left _ _⟩
    rw [hf_supp n _ hnotKf2, hf_supp n _ hnotKf, sub_self, mul_zero]
  have hu_eq : ∀ n x, u n x = rightConv μ (v n) h x := fun n x ↦ by
    have hf_shift : Continuous (fun y ↦ f n ((b n)⁻¹ * y)) :=
      (hf_cont n).comp (continuous_const_mul _)
    dsimp only [u, F, v]
    rw [rightConv_left_translate, rightConv_sub_left μ hKvc hf_shift (hf_cont n) hhc
      (fun y hy ↦ hf_supp n _ fun hmem ↦ hy ⟨b n, hbU₀ n, (b n)⁻¹ * y, hmem,
        mul_inv_cancel_left _ _⟩)
      (fun y hy ↦ hf_supp n _ fun hmem ↦ hy ⟨1, h1U₀, y, hmem, one_mul y⟩),
      rightConv_smul_left]
  have hu_bdd : ∀ n x, |u n x| ≤ (μ Kv).toReal := fun n x ↦ by
    rw [hu_eq n x]
    have hle := abs_rightConv_le μ hKvc (hv_cont n) hhc (hv_supp n) zero_le_one
      (hv_bdd n) (fun z ↦ by rw [abs_of_nonneg (hh01 z).1]; exact (hh01 z).2) x
    simpa using hle
  have hu_supp : ∀ n x, x ∉ Ku → u n x = 0 := fun n x hx ↦ by
    rw [hu_eq n x]
    exact rightConv_eq_zero_of_not_mem μ (hv_supp n) hh0_U₁ hx
  have hu_equi : ∀ ε : ℝ, 0 < ε → ∃ W ∈ 𝓝 (1 : G),
      ∀ᶠ n in (ultraFilter : Filter ℕ), ∀ x : G, ∀ z ∈ W, |u n (x * z) - u n x| ≤ ε :=
    fun ε hε ↦ by
      let C : ℝ := (μ Kv).toReal + 1
      have hCpos : 0 < C := by positivity
      obtain ⟨W, hW, hWbd⟩ :=
        exists_nhds_one_right_unif_cont hKhc hhc hh0 (ε := ε / C) (by positivity)
      refine ⟨W, hW, Filter.Eventually.of_forall fun n x z hz ↦ ?_⟩
      rw [hu_eq n (x * z), hu_eq n x]
      have hle := abs_rightConv_right_sub_le μ hKvc (hv_cont n) hhc (hv_supp n) zero_le_one
        (hv_bdd n) (fun y ↦ le_of_lt (hWbd y z hz)) x
      calc |rightConv μ (v n) h (x * z) - rightConv μ (v n) h x|
          ≤ 1 * (ε / C) * (μ Kv).toReal := hle
        _ = (μ Kv).toReal * (ε / C) := by ring
        _ ≤ C * (ε / C) := by
            have : (μ Kv).toReal ≤ C := by dsimp [C]; linarith
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hCpos)
  obtain ⟨u_lim, hulim_cont, -, -, hulim_unif⟩ :=
    exists_uniform_ultraFilter_limit_of_right_equicont hKuc
      (Filter.Eventually.of_forall hu_bdd) (Filter.Eventually.of_forall hu_supp) hu_equi
  -- Show `u_lim = 0` by telescoping along `b n` for `M n = ⌊E n / ‖b n‖⌋₊` steps.
  have hulim_zero : ∀ x : G, u_lim x = 0 := fun x ↦ by
    let M : ℕ → ℕ := fun n ↦ Nat.floor (E n / escapeNorm U₀ (b n))
    have hMge1 : ∀ n, 1 ≤ M n := fun n ↦
      Nat.le_floor (by simpa using (one_le_div (hbpos n)).mpr (hbleE n))
    have hM_mul_le : ∀ n, (M n : ℝ) * escapeNorm U₀ (b n) ≤ E n := fun n ↦
      (le_div_iff₀ (hbpos n)).mp (Nat.floor_le (le_of_lt (div_pos (hEpos n) (hbpos n))))
    have hM_half : ∀ n, (1 : ℝ) / 2 ≤ (M n : ℝ) * (escapeNorm U₀ (b n) / E n) := fun n ↦ by
      have hlt : E n / escapeNorm U₀ (b n) < (M n : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : (1 : ℝ) ≤ (M n : ℝ) := by exact_mod_cast hMge1 n
      have h2 : E n / escapeNorm U₀ (b n) < 2 * (M n : ℝ) := by linarith
      have h3 : E n < 2 * (M n : ℝ) * escapeNorm U₀ (b n) := by
        have := (div_lt_iff₀ (hbpos n)).mp h2
        linarith
      have h4 : (1 : ℝ) / 2 < (M n : ℝ) * (escapeNorm U₀ (b n) / E n) := by
        have hE : (0 : ℝ) < E n := hEpos n
        rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have : E n / E n < (M n : ℝ) * escapeNorm U₀ (b n) * 2 / E n :=
          (div_lt_div_iff_of_pos_right hE).mpr (by linarith)
        rw [div_self (ne_of_gt hE)] at this
        linarith [show (M n : ℝ) * (escapeNorm U₀ (b n) / E n) * 2 =
          (M n : ℝ) * escapeNorm U₀ (b n) * 2 / E n by ring]
      exact le_of_lt h4
    have hpow_small : ∀ W ∈ 𝓝 (1 : G), ∀ᶠ n in (ultraFilter : Filter ℕ),
        ∀ j : ℕ, j ≤ M n → ((b n) ^ j)⁻¹ ∈ W := fun W hW ↦ by
      obtain ⟨δ, hδpos, hδ⟩ := exists_escapeNorm_lt_imp_mem_of_nss hU₀c h1U₀ hU₀inv hnss1 hW
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((1 : ℝ) / δ)
      have hev : ∀ᶠ n in (ultraFilter : Filter ℕ), N₀ ≤ n := by
        refine Filter.hyperfilter_le_cofinite ?_
        rw [Filter.mem_cofinite]
        exact (Set.finite_lt_nat N₀).subset fun n hn ↦ by simp at hn ⊢; omega
      refine hev.mono fun n hn j hj ↦ hδ _ ?_
      rw [escapeNorm_inv hU₀inv]
      have hN₀lt : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) < δ := by
        have hlt : (1 : ℝ) / δ < ((n + 2 : ℕ) : ℝ) := by
          have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have : (n : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n < n + 2)
          linarith
        rwa [div_lt_iff₀ (by positivity), mul_comm, ← div_lt_iff₀ hδpos]
      calc escapeNorm U₀ (b n ^ j) ≤ (j : ℝ) * escapeNorm U₀ (b n) :=
            escapeNorm_pow_le h1U₀ (b n) j
        _ ≤ (M n : ℝ) * escapeNorm U₀ (b n) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (escapeNorm_nonneg U₀ _)
        _ ≤ E n := hM_mul_le n
        _ < (1 : ℝ) / ((n + 2 : ℕ) : ℝ) := hwsum n
        _ < δ := hN₀lt
    by_contra hne
    have hpos : 0 < |u_lim x| := abs_pos.mpr hne
    let ε : ℝ := |u_lim x| / 4
    have hε : 0 < ε := by positivity
    have hWF : (fun z : G ↦ F_lim (z * x) - F_lim x) ⁻¹' Metric.ball 0 (ε / 4) ∈ 𝓝 (1 : G) := by
      have hcont : Continuous (fun z : G ↦ F_lim (z * x) - F_lim x) :=
        (hFlim_cont.comp (continuous_id.mul continuous_const)).sub continuous_const
      refine hcont.continuousAt.preimage_mem_nhds ?_
      simpa using Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < ε / 4)
    have hWu : (fun z : G ↦ u_lim (z * x) - u_lim x) ⁻¹' Metric.ball 0 (ε / 2) ∈ 𝓝 (1 : G) := by
      have hcont : Continuous (fun z : G ↦ u_lim (z * x) - u_lim x) :=
        (hulim_cont.comp (continuous_id.mul continuous_const)).sub continuous_const
      refine hcont.continuousAt.preimage_mem_nhds ?_
      simpa using Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < ε / 2)
    have hev_all :=
      ((hFlim_unif (ε / 4) (by positivity)).and (hulim_unif (ε / 2) (by positivity))).and
        ((hpow_small _ hWF).and (hpow_small _ hWu))
    obtain ⟨n, ⟨hFn, hun⟩, ⟨hbpF, hbpu⟩⟩ := hev_all.exists
    have hFdiff : |F n (((b n) ^ M n)⁻¹ * x) - F n x| ≤ 3 * ε / 4 := by
      have h1 := hFn (((b n) ^ M n)⁻¹ * x)
      have h2 := hFn x
      have h3 : |F_lim (((b n) ^ M n)⁻¹ * x) - F_lim x| < ε / 4 := by
        simpa [Real.dist_eq] using hbpF (M n) le_rfl
      calc |F n (((b n) ^ M n)⁻¹ * x) - F n x|
          = |(F n (((b n) ^ M n)⁻¹ * x) - F_lim (((b n) ^ M n)⁻¹ * x)) +
              (F_lim (((b n) ^ M n)⁻¹ * x) - F_lim x) + (F_lim x - F n x)| := by ring_nf
        _ ≤ |F n (((b n) ^ M n)⁻¹ * x) - F_lim (((b n) ^ M n)⁻¹ * x)| +
              |F_lim (((b n) ^ M n)⁻¹ * x) - F_lim x| + |F_lim x - F n x| := by
            linarith [abs_add_le (F n (((b n) ^ M n)⁻¹ * x) - F_lim (((b n) ^ M n)⁻¹ * x) +
              (F_lim (((b n) ^ M n)⁻¹ * x) - F_lim x)) (F_lim x - F n x),
              abs_add_le (F n (((b n) ^ M n)⁻¹ * x) - F_lim (((b n) ^ M n)⁻¹ * x))
                (F_lim (((b n) ^ M n)⁻¹ * x) - F_lim x)]
        _ ≤ ε / 4 + ε / 4 + ε / 4 := by rw [abs_sub_comm (F_lim x)]; linarith
        _ = 3 * ε / 4 := by ring
    have havg : |(1 / (M n : ℝ)) * (∑ j ∈ Finset.range (M n), u n (((b n) ^ j)⁻¹ * x)) -
        u_lim x| ≤ ε := by
      have hMposR : (0 : ℝ) < (M n : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hMge1 n)
      have hrew : (1 / (M n : ℝ)) * (∑ j ∈ Finset.range (M n), u n (((b n) ^ j)⁻¹ * x)) -
          u_lim x =
          (1 / (M n : ℝ)) * ∑ j ∈ Finset.range (M n),
            (u n (((b n) ^ j)⁻¹ * x) - u_lim x) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
        field_simp [ne_of_gt hMposR]
      rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hMposR)]
      have hsum_le : |∑ j ∈ Finset.range (M n), (u n (((b n) ^ j)⁻¹ * x) - u_lim x)| ≤
          (M n : ℝ) * ε := by
        calc |∑ j ∈ Finset.range (M n), (u n (((b n) ^ j)⁻¹ * x) - u_lim x)|
            ≤ ∑ j ∈ Finset.range (M n), |u n (((b n) ^ j)⁻¹ * x) - u_lim x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ Finset.range (M n), ε := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjle : j ≤ M n := le_of_lt (Finset.mem_range.mp hj)
              have h1 := hun (((b n) ^ j)⁻¹ * x)
              have h2 : |u_lim (((b n) ^ j)⁻¹ * x) - u_lim x| < ε / 2 := by
                simpa [Real.dist_eq] using hbpu j hjle
              linarith [abs_sub_le (u n (((b n) ^ j)⁻¹ * x)) (u_lim (((b n) ^ j)⁻¹ * x))
                (u_lim x)]
          _ = (M n : ℝ) * ε := by simp
      calc (1 / (M n : ℝ)) * |∑ j ∈ Finset.range (M n), (u n (((b n) ^ j)⁻¹ * x) - u_lim x)|
          ≤ (1 / (M n : ℝ)) * ((M n : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hsum_le (le_of_lt (one_div_pos.mpr hMposR))
        _ = ε := by field_simp [ne_of_gt hMposR]
    have htel : F n (((b n) ^ M n)⁻¹ * x) - F n x =
        ((M n : ℝ) * (escapeNorm U₀ (b n) / E n)) *
          ((1 / (M n : ℝ)) * ∑ j ∈ Finset.range (M n), u n (((b n) ^ j)⁻¹ * x)) := by
      rw [telescope_left_translate]
      have hMne : (M n : ℝ) ≠ 0 :=
        ne_of_gt (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hMge1 n))
      have hEne : E n ≠ 0 := ne_of_gt (hEpos n)
      have hbne : escapeNorm U₀ (b n) ≠ 0 := ne_of_gt (hbpos n)
      have hterm : ∀ j, F n ((b n)⁻¹ * (((b n) ^ j)⁻¹ * x)) - F n (((b n) ^ j)⁻¹ * x) =
          (escapeNorm U₀ (b n) / E n) * u n (((b n) ^ j)⁻¹ * x) := fun j ↦ by
        dsimp [u]
        field_simp [hEne, hbne]
      simp_rw [hterm, ← Finset.mul_sum]
      field_simp [hMne]
    let avg : ℝ := (1 / (M n : ℝ)) * ∑ j ∈ Finset.range (M n), u n (((b n) ^ j)⁻¹ * x)
    have havg_ge : |u_lim x| - ε ≤ |avg| := by
      have htri := abs_sub_abs_le_abs_sub (u_lim x) avg
      rw [abs_sub_comm] at htri
      linarith
    have hF_ge : (1 / 2) * (|u_lim x| - ε) ≤ |F n (((b n) ^ M n)⁻¹ * x) - F n x| := by
      rw [htel, abs_mul, abs_of_pos (lt_of_lt_of_le (by norm_num) (hM_half n))]
      exact mul_le_mul (hM_half n) havg_ge (by dsimp [ε]; linarith) (by linarith [hM_half n])
    dsimp [ε] at hF_ge hFdiff
    linarith
  -- Deduce `F_lim (w_lim⁻¹ * x) = F_lim x` for all `x`, contradicting `hnss3` and `w_lim ≠ 1`.
  have hstab : w_lim ∈ leftStabilizer F_lim := by
    intro x
    by_contra hne
    have hpos : 0 < |F_lim (w_lim⁻¹ * x) - F_lim x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    let ε : ℝ := |F_lim (w_lim⁻¹ * x) - F_lim x| / 4
    have hε : 0 < ε := by positivity
    have hW_lim : (fun z : G ↦ F_lim (z⁻¹ * x) - F_lim (w_lim⁻¹ * x)) ⁻¹' Metric.ball 0 ε ∈
        𝓝 w_lim := by
      have hcont : Continuous (fun z : G ↦ F_lim (z⁻¹ * x) - F_lim (w_lim⁻¹ * x)) :=
        (hFlim_cont.comp (continuous_inv.mul continuous_const)).sub continuous_const
      refine hcont.continuousAt.preimage_mem_nhds ?_
      simpa using Metric.ball_mem_nhds (0 : ℝ) hε
    have hev :=
      ((hFlim_unif ε hε).and (hulim_unif ε hε)).and (hwlim_lim.eventually hW_lim)
    obtain ⟨n, ⟨hFn, hun⟩, hwn_close⟩ := hev.exists
    have hu_le : ∀ z : G, |u n z| ≤ ε := fun z ↦ by
      have h := hun z
      rwa [hulim_zero z, sub_zero] at h
    have hnorm_b : leftTransNorm (F n) (b n) / escapeNorm U₀ (b n) ≤ ε / E n := by
      have hle : leftTransNorm (F n) (b n) ≤ (escapeNorm U₀ (b n) / E n) * ε := by
        refine leftTransNorm_le fun z ↦ ?_
        have hu := hu_le z
        dsimp [u] at hu
        rw [abs_mul, abs_of_pos (div_pos (hEpos n) (hbpos n))] at hu
        have hmul := mul_le_mul_of_nonneg_left hu (le_of_lt (div_pos (hbpos n) (hEpos n)))
        have hEne : E n ≠ 0 := ne_of_gt (hEpos n)
        have hbne : escapeNorm U₀ (b n) ≠ 0 := ne_of_gt (hbpos n)
        have hsimp : (escapeNorm U₀ (b n) / E n) * ((E n / escapeNorm U₀ (b n)) *
            |F n ((b n)⁻¹ * z) - F n z|) = |F n ((b n)⁻¹ * z) - F n z| := by
          field_simp [hEne, hbne]
        linarith
      exact (div_le_iff₀ (hbpos n)).mpr (by
        calc leftTransNorm (F n) (b n) ≤ (escapeNorm U₀ (b n) / E n) * ε := hle
          _ = ε / E n * escapeNorm U₀ (b n) := by ring)
    have hnorm_a : ∀ a ∈ w n, leftTransNorm (F n) a ≤ (ε / E n) * escapeNorm U₀ a :=
      fun a ha ↦ by
        have h1 := le_trans (hbmax n a ha) hnorm_b
        exact (div_le_iff₀ (hSpos n a (hwS n a ha))).mp h1
    have hprod_le : leftTransNorm (F n) (w n).prod ≤ ε := by
      calc leftTransNorm (F n) (w n).prod
          ≤ ((w n).map (leftTransNorm (F n))).sum := leftTransNorm_list_prod_le (hF_bdd n) (w n)
        _ ≤ ((w n).map (fun a ↦ (ε / E n) * escapeNorm U₀ a)).sum := by
            have hrel : ∀ L : List G, (∀ a ∈ L, a ∈ w n) →
                (L.map (leftTransNorm (F n))).sum ≤
                  (L.map (fun a ↦ (ε / E n) * escapeNorm U₀ a)).sum := fun L hL ↦ by
              induction L with
              | nil => simp
              | cons a t ih =>
                simp only [List.map_cons, List.sum_cons]
                exact add_le_add (hnorm_a a (hL a (by simp)))
                  (ih fun c hc ↦ hL c (by simp [hc]))
            exact hrel (w n) fun _ ha ↦ ha
        _ = (ε / E n) * E n := by
            have hscale : ∀ (c : ℝ) (L : List G),
                (L.map fun a ↦ c * escapeNorm U₀ a).sum = c * (L.map (escapeNorm U₀)).sum :=
              fun c L ↦ by
                induction L with
                | nil => simp
                | cons a t ih => simp [List.map_cons, List.sum_cons, mul_add, ih]
            exact hscale (ε / E n) (w n)
        _ = ε := div_mul_cancel₀ ε (ne_of_gt (hEpos n))
    have hFn_w : |F n ((w n).prod⁻¹ * x) - F n x| ≤ ε :=
      le_trans (abs_left_translate_sub_le (hF_bdd n) (w n).prod x) hprod_le
    have h1 := hFn ((w n).prod⁻¹ * x)
    have h2 := hFn x
    have h3 : |F_lim (w_lim⁻¹ * x) - F_lim ((w n).prod⁻¹ * x)| < ε := by
      rw [abs_sub_comm]
      simpa [Real.dist_eq] using hwn_close
    have htri : |F_lim (w_lim⁻¹ * x) - F_lim x| ≤
        |F_lim (w_lim⁻¹ * x) - F_lim ((w n).prod⁻¹ * x)| +
          |F n ((w n).prod⁻¹ * x) - F_lim ((w n).prod⁻¹ * x)| +
          |F n ((w n).prod⁻¹ * x) - F n x| + |F n x - F_lim x| := by
      have hA := abs_sub_le (F_lim (w_lim⁻¹ * x)) (F_lim ((w n).prod⁻¹ * x)) (F_lim x)
      have hB := abs_sub_le (F_lim ((w n).prod⁻¹ * x)) (F n ((w n).prod⁻¹ * x)) (F_lim x)
      have hC := abs_sub_le (F n ((w n).prod⁻¹ * x)) (F n x) (F_lim x)
      rw [abs_sub_comm (F_lim ((w n).prod⁻¹ * x)) (F n ((w n).prod⁻¹ * x))] at hB
      linarith
    dsimp [ε] at htri h1 h2 h3 hFn_w
    linarith
  have hsub3 : (leftStabilizer F_lim : Set G) ⊆ U₀ ^ 3 := by
    have hinv : (leftStabilizer F_lim : Set G) ⊆ KF⁻¹ :=
      leftStabilizer_subset_inv (ne_of_gt hFlim_pos) hFlim_supp
    refine hinv.trans ?_
    rintro g hg
    obtain ⟨z, ⟨u, huU₀, v, hvU₁, rfl⟩, w', hw'U₁, hge⟩ := Set.mem_inv.mp hg
    have hg_eq : g = w'⁻¹ * v⁻¹ * u⁻¹ := by
      have h := congrArg Inv.inv hge
      simpa [mul_inv_rev, mul_assoc] using h.symm
    rw [hg_eq, pow_succ, pow_succ, pow_one]
    have hw'U₀ : w'⁻¹ ∈ U₀ := hU₁sub (by rw [← hU₁inv]; exact Set.inv_mem_inv.mpr hw'U₁)
    have hvU₀ : v⁻¹ ∈ U₀ := hU₁sub (by rw [← hU₁inv]; exact Set.inv_mem_inv.mpr hvU₁)
    have huU₀' : u⁻¹ ∈ U₀ := by rw [← hU₀inv]; exact Set.inv_mem_inv.mpr huU₀
    exact ⟨w'⁻¹ * v⁻¹, ⟨w'⁻¹, hw'U₀, v⁻¹, hvU₀, rfl⟩, u⁻¹, huU₀', rfl⟩
  have hbot : leftStabilizer F_lim = ⊥ := hnss3 (leftStabilizer F_lim) hsub3
  exact hwlim_ne1 (Subgroup.mem_bot.mp (hbot ▸ hstab))

/-- On any locally compact Hausdorff topological group with no small subgroups, there exists a
compact symmetric identity neighborhood `U₀` such that `U₀ ^ 3` contains no nontrivial subgroup
and the variable-size Gleason escape-time lemma holds on `U₀`. -/
theorem exists_compact_symm_nhds_one_strong_escape [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (hnss : TopologicalGroup.HasNoSmallSubgroups G) :
    ∃ (U₀ : Set G) (δ : ℝ),
      IsCompact U₀ ∧ U₀ ∈ 𝓝 (1 : G) ∧ U₀⁻¹ = U₀ ∧
      (∀ H : Subgroup G, (H : Set G) ⊆ U₀ ^ 3 → H = ⊥) ∧
      0 < δ ∧ ∀ L : List G, (L.map (escapeNorm U₀)).sum < δ → L.prod ∈ U₀ := by
  obtain ⟨Unss, hUnss, hUnss_bot⟩ := hnss
  obtain ⟨W, hWo, h1W, -, hW3⟩ := exists_open_symm_nhds_one_pow_subset hUnss 3
  obtain ⟨U₀, hU₀c, hU₀nhds, hU₀inv, hU₀W⟩ :=
    exists_compact_symm_nhds_one_subset (hWo.mem_nhds h1W)
  have hnss3 : ∀ H : Subgroup G, (H : Set G) ⊆ U₀ ^ 3 → H = ⊥ := fun H hH ↦
    hUnss_bot H (hH.trans ((Set.pow_subset_pow_left hU₀W).trans hW3))
  obtain ⟨δ, hδpos, hδ⟩ := exists_list_prod_mem_of_escapeNorm_sum_lt hU₀c hU₀nhds hU₀inv hnss3
  exact ⟨U₀, δ, hU₀c, hU₀nhds, hU₀inv, hnss3, hδpos, hδ⟩

end WeightedEscape

end Group
