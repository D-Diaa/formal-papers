module

public import PaperLib.Optimization.FirstOrder.BregmanProjection.Basic

/-!
# Cyclic Kullback–Leibler Bregman Projections and Bregman's Convergence Theorem

This module completes the theory of affine Kullback–Leibler Bregman projections initiated in
`PaperLib.Optimization.FirstOrder.BregmanProjection.Basic` and proves Bregman's (1967) convergence
and minimum-divergence optimality theorem for cyclic KL projections onto finite intersections of
affine slices:

1. **Sequential convergence from vanishing KL divergence**:
   `PaperLib.Optimization.BregmanProjection.sum_sq_sub_le_two_mul_vecKL_of_nonneg`,
   `PaperLib.Optimization.BregmanProjection.tendsto_of_tendsto_vecKL_zero`, and cluster-point
   convergence criteria
   `PaperLib.Optimization.BregmanProjection.tendsto_of_subseq_tendsto_of_tendsto_vecKL` and
   `PaperLib.Optimization.BregmanProjection.tendsto_of_subseq_tendsto_of_antitone_vecKL` showing
   that if $x^* \in \mathbb{R}_+^\iota$ is a subsequential limit of $u_l \in \mathbb{R}_{++}^\iota$
   and $\mathrm{KL}(x^* \mid u_l)$ is antitone (or convergent), then $u_l \to x^*$.
2. **Global minimality over the closed nonnegative slice and interior existence**:
   `PaperLib.Optimization.BregmanProjection.IsKLProjection.isMinOn_nonnegOrthant`,
   `PaperLib.Optimization.BregmanProjection.isKLProjection_iff_isMinOn_nonnegOrthant`,
   `PaperLib.Optimization.BregmanProjection.IsKLProjection.eq_of_le_nonnegOrthant`, and
   `PaperLib.Optimization.BregmanProjection.exists_isKLProjection` establishing existence of an
   interior KL projection whenever `posOrthant ι ∩ affineSlice A b` is nonempty via sublevel
   compactness and infinite boundary slope of the scalar KL divergence.
3. **Single-cycle permutations**:
   `PaperLib.Optimization.BregmanProjection.IsSingleCycle`, orbit exhaustion within
   `Fintype.card κ` steps
   (`PaperLib.Optimization.BregmanProjection.IsSingleCycle.exists_mem_range_card`,
   `PaperLib.Optimization.BregmanProjection.IsSingleCycle.setOf_iterate_lt_card_eq_univ`), and
   the minimal period characterizations
   `PaperLib.Optimization.BregmanProjection.isSingleCycle_iff_period_at` and
   `PaperLib.Optimization.BregmanProjection.isSingleCycle_iff_period`.
4. **Cyclic KL projections and Bregman's theorem**:
   `PaperLib.Optimization.BregmanProjection.cyclicKLIter`, feasible convergence
   `PaperLib.Optimization.BregmanProjection.tendsto_cyclicKLIter` and
   `PaperLib.Optimization.BregmanProjection.tendsto_cyclicKLIter_of_pos_inter_nonempty`, and unique
   minimum-KL optimality under dual-range initialization
   `PaperLib.Optimization.BregmanProjection.isMinOn_cyclicKLIter_limit`,
   `PaperLib.Optimization.BregmanProjection.isMinOn_cyclicKLIter_limit_self`, and
   `PaperLib.Optimization.BregmanProjection.exists_tendsto_and_isMinOn_cyclicKLIter`.

## Main definitions

- `PaperLib.Optimization.BregmanProjection.IsSingleCycle`,
  `PaperLib.Optimization.BregmanProjection.cyclicKLIter`.

## Main results

- `PaperLib.Optimization.BregmanProjection.sum_sq_sub_le_two_mul_vecKL_of_nonneg`,
  `PaperLib.Optimization.BregmanProjection.tendsto_of_tendsto_vecKL_zero`,
  `PaperLib.Optimization.BregmanProjection.tendsto_of_subseq_tendsto_of_tendsto_vecKL`,
  `PaperLib.Optimization.BregmanProjection.tendsto_of_subseq_tendsto_of_antitone_vecKL`.
- `PaperLib.Optimization.BregmanProjection.IsKLProjection.isMinOn_nonnegOrthant`,
  `PaperLib.Optimization.BregmanProjection.isKLProjection_iff_isMinOn_nonnegOrthant`,
  `PaperLib.Optimization.BregmanProjection.IsKLProjection.eq_of_le_nonnegOrthant`,
  `PaperLib.Optimization.BregmanProjection.exists_isKLProjection`,
  `PaperLib.Optimization.BregmanProjection.isKLProjection_klProjection`.
- `PaperLib.Optimization.BregmanProjection.IsSingleCycle.bijective`,
  `PaperLib.Optimization.BregmanProjection.IsSingleCycle.exists_mem_range_card`,
  `PaperLib.Optimization.BregmanProjection.IsSingleCycle.setOf_iterate_lt_card_eq_univ`,
  `PaperLib.Optimization.BregmanProjection.isSingleCycle_iff_period_at`,
  `PaperLib.Optimization.BregmanProjection.isSingleCycle_iff_period`.
- `PaperLib.Optimization.BregmanProjection.cyclicKLIter_zero`,
  `PaperLib.Optimization.BregmanProjection.cyclicKLIter_succ`,
  `PaperLib.Optimization.BregmanProjection.cyclicKLIter_mem_posOrthant`,
  `PaperLib.Optimization.BregmanProjection.cyclicKLIter_succ_isKLProjection`,
  `PaperLib.Optimization.BregmanProjection.tendsto_cyclicKLIter`,
  `PaperLib.Optimization.BregmanProjection.tendsto_cyclicKLIter_of_pos_inter_nonempty`,
  `PaperLib.Optimization.BregmanProjection.isMinOn_cyclicKLIter_limit`,
  `PaperLib.Optimization.BregmanProjection.isMinOn_cyclicKLIter_limit_self`,
  `PaperLib.Optimization.BregmanProjection.exists_tendsto_and_isMinOn_cyclicKLIter`.

## References

- L. M. Bregman, *The relaxation method of finding the common point of convex sets and its
  application to the solution of problems in convex programming*, USSR Comput. Math. Math. Phys.
  7 (1967), 200–217, `doi:10.1016/0041-5553(67)90040-7`.
- Y. Censor and A. Lent, *An iterative row-action method for interval convex programming*,
  J. Optim. Theory Appl. 34 (1981), 321–353, `doi:10.1007/bf00934676`.
- Y. Censor and T. Elfving, *A multiprojection algorithm using Bregman projections in a product
  space*, Numer. Algorithms 8 (1994), 221–239, `doi:10.1007/bf02142692`.
- Y. I. Alber and D. Butnariu, *Convergence of Bregman projection methods for solving consistent
  convex feasibility problems in reflexive Banach spaces*, J. Optim. Theory Appl. 92 (1997),
  33–61, `doi:10.1023/a:1022631928592`.
- D. Butnariu, A. N. Iusem, and C. Zălinescu, *On uniform convexity, total convexity and
  convergence of the proximal point and outer Bregman projection algorithms in Banach spaces*,
  J. Convex Anal. 10 (2003), 35–61, `doi:10.68381/jca1002`.
-/

public section

open Complementarity Filter Function PaperLib.InformationTheory Matrix Set
open scoped Topology

namespace PaperLib.Optimization.BregmanProjection

/-! ### Vanishing KL Divergence and Sequential Convergence -/

section VecKLConvergence

variable {ι : Type*} [Fintype ι]

/-- Vector quadratic lower bound on $[0, B]^\iota \times (0, B]^\iota$: if
$x \in \mathbb{R}_+^\iota$ and $y \in \mathbb{R}_{++}^\iota$ satisfy $x_i \le B$ and $y_i \le B$
for all $i$, then $\sum_i (x_i - y_i)^2 \le 2 B \, \mathrm{KL}(x \mid y)$. -/
theorem sum_sq_sub_le_two_mul_vecKL_of_nonneg {x y : ι → ℝ} {B : ℝ}
    (hx : x ∈ nonnegOrthant ι) (hy : y ∈ posOrthant ι)
    (hxB : ∀ i, x i ≤ B) (hyB : ∀ i, y i ≤ B) :
    ∑ i, (x i - y i) ^ 2 ≤ 2 * B * vecKL x y := by
  rw [vecKL_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hxi : 0 ≤ x i := mem_nonnegOrthant.mp hx i
  have hyi : 0 < y i := mem_posOrthant.mp hy i
  rcases hxi.eq_or_lt with hzero | hpos
  · rw [← hzero, scalarBregmanDivReal_klGen_of_pos le_rfl hyi]
    simp only [zero_sub, neg_sq, zero_div, Real.log_zero, zero_mul]
    have h1 : y i ^ 2 ≤ B * y i := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hyB i) hyi.le
    have h2 : 0 ≤ B * y i := mul_nonneg (hyi.le.trans (hyB i)) hyi.le
    linarith
  · exact sq_sub_le_mul_scalarBregmanDivReal_klGen hpos hyi (hxB i) (hyB i)

/-- **Sequential convergence from vanishing right-argument KL divergence**: if
$x^* \in \mathbb{R}_+^\iota$, $u_l \in \mathbb{R}_{++}^\iota$ for all $l$, and
$\mathrm{KL}(x^* \mid u_l) \to 0$ as $l \to \infty$, then $u_l \to x^*$ in $\mathbb{R}^\iota$. -/
theorem tendsto_of_tendsto_vecKL_zero {xStar : ι → ℝ} {u : ℕ → ι → ℝ}
    (hxStar : xStar ∈ nonnegOrthant ι) (hu : ∀ l, u l ∈ posOrthant ι)
    (hkl : Tendsto (fun l ↦ vecKL xStar (u l)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 xStar) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hkl.eventually (Iic_mem_nhds zero_lt_one))
  let v : ℕ → ι → ℝ := fun n ↦ u (n + N)
  have hv_pos : ∀ n, v n ∈ posOrthant ι := fun n ↦ hu (n + N)
  have hkl_v : Tendsto (fun n ↦ vecKL xStar (v n)) atTop (𝓝 0) :=
    hkl.comp (tendsto_add_atTop_nat N)
  let K : Set (ι → ℝ) := Set.univ.pi fun i ↦ Icc 0 (2 + 2 * xStar i * Real.log 2)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hvK : ∀ n, v n ∈ K := fun n i _ ↦ by
    refine ⟨(mem_posOrthant.mp (hv_pos n) i).le, ?_⟩
    have hle1 : vecKL xStar (v n) ≤ 1 := hN (n + N) (Nat.le_add_left N n)
    have hle2 := le_of_vecKL_le hxStar (hv_pos n) i
    linarith
  have hv_tend : Tendsto v atTop (𝓝 xStar) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ n in atTop, ε ≤ dist (v n) xStar := frequently_atTop.mpr hfreq
    obtain ⟨φ, hφ_mono, hφ_dist⟩ := extraction_of_frequently_atTop hfreq'
    obtain ⟨xLim, hxLimK, ψ, hψ_mono, hsub⟩ := hK.tendsto_subseq fun k ↦ hvK (φ k)
    have hxLim_nn : xLim ∈ nonnegOrthant ι :=
      mem_nonnegOrthant.mpr fun i ↦ (hxLimK i trivial).1
    have hkl_sub : Tendsto (fun k ↦ vecKL xStar (v (φ (ψ k)))) atTop (𝓝 0) :=
      hkl_v.comp (hφ_mono.comp hψ_mono).tendsto_atTop
    have heq : xStar = xLim :=
      eq_of_tendsto_vecKL_zero hxStar hxLim_nn (fun k ↦ hv_pos (φ (ψ k))) hsub hkl_sub
    rw [← heq] at hsub
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hsub ε hε
    exact (hM M le_rfl).not_ge (hφ_dist (ψ M))
  exact (tendsto_add_atTop_iff_nat N).mp hv_tend

/-- If $x^* \in \mathbb{R}_+^\iota$ is the limit of a subsequence $u \circ \varphi$ along
$\varphi \to \infty$ of $u_l \in \mathbb{R}_{++}^\iota$, and $\mathrm{KL}(x^* \mid u_l)$ converges
to some finite limit, then $\mathrm{KL}(x^* \mid u_l) \to 0$ and $u_l \to x^*$. -/
theorem tendsto_of_subseq_tendsto_of_tendsto_vecKL {xStar : ι → ℝ} {u : ℕ → ι → ℝ}
    {φ : ℕ → ℕ} {c : ℝ} (hxStar : xStar ∈ nonnegOrthant ι) (hu : ∀ l, u l ∈ posOrthant ι)
    (hφ : Tendsto φ atTop atTop) (hsub : Tendsto (u ∘ φ) atTop (𝓝 xStar))
    (hconv : Tendsto (fun l ↦ vecKL xStar (u l)) atTop (𝓝 c)) :
    Tendsto (fun l ↦ vecKL xStar (u l)) atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 xStar) := by
  have hsub_kl : Tendsto (fun k ↦ vecKL xStar (u (φ k))) atTop (𝓝 0) :=
    tendsto_vecKL_zero_of_tendsto hxStar (fun k ↦ hu (φ k)) hsub
  have hc0 : c = 0 := tendsto_nhds_unique (hconv.comp hφ) hsub_kl
  have hkl0 : Tendsto (fun l ↦ vecKL xStar (u l)) atTop (𝓝 0) := hc0 ▸ hconv
  exact ⟨hkl0, tendsto_of_tendsto_vecKL_zero hxStar hu hkl0⟩

/-- If $x^* \in \mathbb{R}_+^\iota$ is the limit of a subsequence $u \circ \varphi$ along
$\varphi \to \infty$ of $u_l \in \mathbb{R}_{++}^\iota$, and $l \mapsto \mathrm{KL}(x^* \mid u_l)$
is antitone, then $\mathrm{KL}(x^* \mid u_l) \to 0$ and $u_l \to x^*$. -/
theorem tendsto_of_subseq_tendsto_of_antitone_vecKL {xStar : ι → ℝ} {u : ℕ → ι → ℝ}
    {φ : ℕ → ℕ} (hxStar : xStar ∈ nonnegOrthant ι) (hu : ∀ l, u l ∈ posOrthant ι)
    (hφ : Tendsto φ atTop atTop) (hsub : Tendsto (u ∘ φ) atTop (𝓝 xStar))
    (hanti : Antitone (fun l ↦ vecKL xStar (u l))) :
    Tendsto (fun l ↦ vecKL xStar (u l)) atTop (𝓝 0) ∧ Tendsto u atTop (𝓝 xStar) := by
  have hbdd : BddBelow (range fun l ↦ vecKL xStar (u l)) :=
    ⟨0, forall_mem_range.mpr fun l ↦ vecKL_nonneg hxStar (hu l)⟩
  exact tendsto_of_subseq_tendsto_of_tendsto_vecKL hxStar hu hφ hsub
    (tendsto_atTop_ciInf hanti hbdd)

end VecKLConvergence

/-! ### Global Minimality and Interior Existence of Affine KL Projections -/

section KLProjectionExistence

variable {μ ι : Type*} [Fintype ι]

/-- An interior KL projection minimizes `z ↦ vecKL z x` over the entire closed nonnegative slice
`nonnegOrthant ι ∩ affineSlice A b`, including boundary points with zero coordinates. -/
theorem IsKLProjection.isMinOn_nonnegOrthant {A : Matrix μ ι ℝ} {b : μ → ℝ} {x y : ι → ℝ}
    (hx : x ∈ posOrthant ι) (hy : IsKLProjection A b x y) :
    IsMinOn (fun z ↦ vecKL z x) (nonnegOrthant ι ∩ affineSlice A b) y := by
  rw [isMinOn_iff]
  intro z hz
  have hpyth := hy.pythagorean hx hz
  have hnn := vecKL_nonneg hz.1 hy.mem_posOrthant
  linarith

/-- Equivalence between minimality of `z ↦ vecKL z x` over `posOrthant ι ∩ affineSlice A b` and
over `nonnegOrthant ι ∩ affineSlice A b` for an interior candidate $y \in \mathbb{R}_{++}^\iota$. -/
theorem isKLProjection_iff_isMinOn_nonnegOrthant {A : Matrix μ ι ℝ} {b : μ → ℝ} {x y : ι → ℝ}
    (hx : x ∈ posOrthant ι) :
    IsKLProjection A b x y ↔
      y ∈ posOrthant ι ∩ affineSlice A b ∧
        IsMinOn (fun z ↦ vecKL z x) (nonnegOrthant ι ∩ affineSlice A b) y := by
  refine ⟨fun hy ↦ ⟨⟨hy.mem_posOrthant, hy.mem_affineSlice⟩, hy.isMinOn_nonnegOrthant hx⟩,
    fun ⟨hy_mem, hmin⟩ ↦ isKLProjection_iff.mpr ⟨hy_mem, hmin.of_subset ?_⟩⟩
  exact inter_subset_inter_left _ posOrthant_subset_nonnegOrthant

/-- **Uniqueness of the KL projection over the closed nonnegative slice**: if
$x \in \mathbb{R}_{++}^\iota$, `IsKLProjection A b x y` holds, and
$z \in \mathbb{R}_+^\iota \cap \{w \mid A w = b\}$ satisfies
$\mathrm{KL}(z \mid x) \le \mathrm{KL}(y \mid x)$, then $z = y$. -/
theorem IsKLProjection.eq_of_le_nonnegOrthant {A : Matrix μ ι ℝ} {b : μ → ℝ} {x y z : ι → ℝ}
    (hx : x ∈ posOrthant ι) (hy : IsKLProjection A b x y)
    (hz : z ∈ nonnegOrthant ι ∩ affineSlice A b) (hle : vecKL z x ≤ vecKL y x) :
    z = y := by
  have hpyth := hy.pythagorean hx hz
  have hnn := vecKL_nonneg hz.1 hy.mem_posOrthant
  have hzero : vecKL z y = 0 := by linarith
  exact (vecKL_eq_zero_iff hz.1 hy.mem_posOrthant).mp hzero

private lemma le_max_exp_two_mul_of_kl_le {u v M : ℝ} (hv : 0 < v)
    (h : u * Real.log (u / v) - u + v ≤ M) :
    u ≤ max (Real.exp 2 * v) M := by
  rcases le_or_gt u (Real.exp 2 * v) with hle | hgt
  · exact hle.trans (le_max_left _ _)
  · have hu_pos : 0 < u := (mul_pos (Real.exp_pos 2) hv).trans hgt
    have hdiv : Real.exp 2 < u / v := (lt_div_iff₀ hv).mpr hgt
    have hlog : 2 < Real.log (u / v) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hdiv
    have hmul : u * 1 < u * (Real.log (u / v) - 1) :=
      mul_lt_mul_of_pos_left (by linarith) hu_pos
    have huM : u ≤ M := by linarith
    exact huM.trans (le_max_right _ _)

/-- **Existence of the interior KL projection**: if $x \in \mathbb{R}_{++}^\iota$ and the open
positive affine slice `posOrthant ι ∩ affineSlice A b` is nonempty, then `x` admits an interior
KL projection `y` satisfying `IsKLProjection A b x y`. -/
theorem exists_isKLProjection {A : Matrix μ ι ℝ} {b : μ → ℝ} {x : ι → ℝ}
    (hx : x ∈ posOrthant ι) (hne : (posOrthant ι ∩ affineSlice A b).Nonempty) :
    ∃ y, IsKLProjection A b x y := by
  obtain ⟨z₀, hz₀_pos, hz₀_aff⟩ := hne
  let M : ℝ := vecKL z₀ x
  let S : Set (ι → ℝ) := (nonnegOrthant ι ∩ (fun y ↦ vecKL y x) ⁻¹' Iic M) ∩ affineSlice A b
  have hS_closed : IsClosed S :=
    ((continuousOn_vecKL_left hx).preimage_isClosed_of_isClosed
      isClosed_nonnegOrthant isClosed_Iic).inter (isClosed_affineSlice A b)
  let Box : Set (ι → ℝ) := Set.univ.pi fun i ↦ Icc 0 (max (Real.exp 2 * x i) M)
  have hS_sub : S ⊆ Box := fun y hy i _ ↦ by
    have hy_nn : y ∈ nonnegOrthant ι := hy.1.1
    have hy_kl : vecKL y x ≤ M := hy.1.2
    refine ⟨mem_nonnegOrthant.mp hy_nn i, ?_⟩
    have hsum := vecKL_eq_sum_log_sub_add hy_nn hx
    have hsingle : y i * Real.log (y i / x i) - y i + x i ≤ vecKL y x := by
      rw [hsum]
      refine Finset.single_le_sum (f := fun j ↦ y j * Real.log (y j / x j) - y j + x j)
        (fun j _ ↦ ?_) (Finset.mem_univ i)
      have hxj : 0 < x j := mem_posOrthant.mp hx j
      rw [← scalarBregmanDivReal_klGen_of_pos (mem_nonnegOrthant.mp hy_nn j) hxj]
      exact scalarBregmanDivReal_nonneg isStrictBregmanGenerator_klGen.isBregmanGenerator
        (mem_nonnegOrthant.mp hy_nn j) hxj.le (Or.inl hxj)
    exact le_max_exp_two_mul_of_kl_le (mem_posOrthant.mp hx i) (hsingle.trans hy_kl)
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hz₀_nn : z₀ ∈ nonnegOrthant ι := posOrthant_subset_nonnegOrthant hz₀_pos
  have hS_ne : S.Nonempty := ⟨z₀, ⟨hz₀_nn, le_rfl⟩, hz₀_aff⟩
  have hcont_S : ContinuousOn (fun y ↦ vecKL y x) S :=
    (continuousOn_vecKL_left hx).mono fun _ hy ↦ hy.1.1
  obtain ⟨yStar, hyStar_S, hyStar_minS⟩ := hS_compact.exists_isMinOn hS_ne hcont_S
  have hyStar_nn : yStar ∈ nonnegOrthant ι := hyStar_S.1.1
  have hyStar_aff : yStar ∈ affineSlice A b := hyStar_S.2
  have hyStar_min : IsMinOn (fun y ↦ vecKL y x) (nonnegOrthant ι ∩ affineSlice A b) yStar := by
    rw [isMinOn_iff]
    intro y hy
    rcases le_or_gt (vecKL y x) M with hle | hgt
    · exact isMinOn_iff.mp hyStar_minS y ⟨⟨hy.1, hle⟩, hy.2⟩
    · exact hyStar_S.1.2.trans hgt.le
  have hyStar_pos : yStar ∈ posOrthant ι := by
    rw [mem_posOrthant]
    intro i₀
    rcases (mem_nonnegOrthant.mp hyStar_nn i₀).eq_or_lt with hzero | hpos
    · exfalso
      classical
      have hy0 : yStar i₀ = 0 := hzero.symm
      have hz₀_i₀ : 0 < z₀ i₀ := mem_posOrthant.mp hz₀_pos i₀
      have hx_i₀ : 0 < x i₀ := mem_posOrthant.mp hx i₀
      let f : ι → ℝ → ℝ := fun i u ↦ scalarBregmanDivReal klGen u (x i)
      let C : ℝ := ∑ i ∈ Finset.univ.erase i₀, (f i (z₀ i) - f i (yStar i))
      let K : ℝ := |C| / z₀ i₀ + 1
      let θ : ℝ := min (1 / 2) (x i₀ / z₀ i₀ * Real.exp (-K))
      have hθ_pos : 0 < θ :=
        lt_min (by norm_num) (mul_pos (div_pos hx_i₀ hz₀_i₀) (Real.exp_pos (-K)))
      have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have h1θ_nn : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_lt1.le
      let yθ : ι → ℝ := (1 - θ) • yStar + θ • z₀
      have hyθ_pos : yθ ∈ posOrthant ι := by
        rw [mem_posOrthant]
        intro i
        simp only [yθ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_pos_of_nonneg_of_pos
          (mul_nonneg h1θ_nn (mem_nonnegOrthant.mp hyStar_nn i))
          (mul_pos hθ_pos (mem_posOrthant.mp hz₀_pos i))
      have hyθ_nn : yθ ∈ nonnegOrthant ι := posOrthant_subset_nonnegOrthant hyθ_pos
      have hyθ_aff : yθ ∈ affineSlice A b :=
        convex_affineSlice A b hyStar_aff hz₀_aff h1θ_nn hθ_pos.le (sub_add_cancel 1 θ)
      have hmin_le : vecKL yStar x ≤ vecKL yθ x :=
        isMinOn_iff.mp hyStar_min yθ ⟨hyθ_nn, hyθ_aff⟩
      have hdiff_other : ∀ i ∈ Finset.univ.erase i₀,
          f i (yθ i) - f i (yStar i) ≤ θ * (f i (z₀ i) - f i (yStar i)) := fun i _ ↦ by
        have hconv := (strictConvexOn_scalarBregmanDivReal isStrictBregmanGenerator_klGen
          (mem_posOrthant.mp hx i).le).convexOn
        have hci := hconv.2 (mem_nonnegOrthant.mp hyStar_nn i)
          (mem_nonnegOrthant.mp hz₀_nn i) h1θ_nn hθ_pos.le (sub_add_cancel 1 θ)
        simp only [f, yθ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hci ⊢
        linarith
      have hsum_other : ∑ i ∈ Finset.univ.erase i₀, (f i (yθ i) - f i (yStar i)) ≤ θ * C := by
        simpa only [C, Finset.mul_sum] using Finset.sum_le_sum hdiff_other
      have hdiff_i₀ : f i₀ (yθ i₀) - f i₀ (yStar i₀) =
          θ * (z₀ i₀ * (Real.log (θ * z₀ i₀ / x i₀) - 1)) := by
        have hyθ_i₀ : yθ i₀ = θ * z₀ i₀ := by
          simp only [yθ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy0, mul_zero, zero_add]
        have h0_le : 0 ≤ θ * z₀ i₀ := (mul_pos hθ_pos hz₀_i₀).le
        simp only [f, hyθ_i₀, hy0, scalarBregmanDivReal_klGen_of_pos h0_le hx_i₀,
          scalarBregmanDivReal_klGen_of_pos le_rfl hx_i₀, zero_div, Real.log_zero, zero_mul,
          zero_sub]
        ring
      have hkl_diff : vecKL yθ x - vecKL yStar x =
          (f i₀ (yθ i₀) - f i₀ (yStar i₀)) +
            ∑ i ∈ Finset.univ.erase i₀, (f i (yθ i) - f i (yStar i)) := by
        rw [vecKL_def, vecKL_def, ← Finset.sum_sub_distrib,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hθ_bound : θ * z₀ i₀ / x i₀ ≤ Real.exp (-K) := by
        have h1 : θ ≤ x i₀ / z₀ i₀ * Real.exp (-K) := min_le_right _ _
        have h2 : θ * z₀ i₀ ≤ x i₀ / z₀ i₀ * Real.exp (-K) * z₀ i₀ :=
          mul_le_mul_of_nonneg_right h1 hz₀_i₀.le
        have h3 : x i₀ / z₀ i₀ * Real.exp (-K) * z₀ i₀ = x i₀ * Real.exp (-K) := by
          field_simp [hz₀_i₀.ne']
        rw [h3] at h2
        exact (div_le_iff₀ hx_i₀).mpr (by linarith)
      have hlog_le : Real.log (θ * z₀ i₀ / x i₀) ≤ -K := by
        simpa only [Real.log_exp] using
          Real.log_le_log (div_pos (mul_pos hθ_pos hz₀_i₀) hx_i₀) hθ_bound
      have hterm_neg : z₀ i₀ * (Real.log (θ * z₀ i₀ / x i₀) - 1) + C ≤ -2 * z₀ i₀ := by
        have hmul : z₀ i₀ * (Real.log (θ * z₀ i₀ / x i₀) - 1) ≤ z₀ i₀ * (-K - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hz₀_i₀.le
        have hexpand : z₀ i₀ * (-K - 1) = -|C| - 2 * z₀ i₀ := by
          simp only [K]
          field_simp [hz₀_i₀.ne']
          ring
        have hC_abs : C ≤ |C| := le_abs_self C
        linarith
      have htot_neg : vecKL yθ x - vecKL yStar x < 0 := by
        rw [hkl_diff, hdiff_i₀]
        have hle1 : θ * (z₀ i₀ * (Real.log (θ * z₀ i₀ / x i₀) - 1)) +
            ∑ i ∈ Finset.univ.erase i₀, (f i (yθ i) - f i (yStar i)) ≤
            θ * (z₀ i₀ * (Real.log (θ * z₀ i₀ / x i₀) - 1) + C) := by linarith
        have hle2 : θ * (z₀ i₀ * (Real.log (θ * z₀ i₀ / x i₀) - 1) + C) ≤
            θ * (-2 * z₀ i₀) := mul_le_mul_of_nonneg_left hterm_neg hθ_pos.le
        have hlt3 : θ * (-2 * z₀ i₀) < 0 :=
          mul_neg_of_pos_of_neg hθ_pos (by linarith)
        exact lt_of_le_of_lt (hle1.trans hle2) hlt3
      linarith
    · exact hpos
  exact ⟨yStar, (isKLProjection_iff_isMinOn_nonnegOrthant hx).mpr
    ⟨⟨hyStar_pos, hyStar_aff⟩, hyStar_min⟩⟩

/-- When `posOrthant ι ∩ affineSlice A b` is nonempty and $x \in \mathbb{R}_{++}^\iota$,
`klProjection A b x` satisfies `IsKLProjection A b x (klProjection A b x)`. -/
theorem isKLProjection_klProjection {A : Matrix μ ι ℝ} {b : μ → ℝ} {x : ι → ℝ}
    (hx : x ∈ posOrthant ι) (hne : (posOrthant ι ∩ affineSlice A b).Nonempty) :
    IsKLProjection A b x (klProjection A b x) :=
  klProjection_spec (exists_isKLProjection hx hne)

end KLProjectionExistence

/-! ### Single-Cycle Permutations -/

section SingleCycle

/-- A map `p : κ → κ` is a *single-cycle permutation* if `p` is bijective and every pair of
elements of `κ` lies in a single forward `ℕ`-orbit under `p`. -/
def IsSingleCycle {κ : Type*} (p : κ → κ) : Prop :=
  Function.Bijective p ∧ ∀ i j : κ, ∃ k : ℕ, (p^[k]) i = j

/-- Definitional unfolding of `IsSingleCycle`. -/
lemma isSingleCycle_def {κ : Type*} (p : κ → κ) :
    IsSingleCycle p = (Function.Bijective p ∧ ∀ i j : κ, ∃ k : ℕ, (p^[k]) i = j) := by rfl

@[grind =]
lemma isSingleCycle_iff {κ : Type*} {p : κ → κ} :
    IsSingleCycle p ↔ Function.Bijective p ∧ ∀ i j : κ, ∃ k : ℕ, (p^[k]) i = j := Iff.rfl

/-- Every single-cycle permutation is bijective. -/
theorem IsSingleCycle.bijective {κ : Type*} {p : κ → κ} (hp : IsSingleCycle p) :
    Function.Bijective p :=
  hp.1

private lemma iterate_mod_eq_of_iterate_eq {κ : Type*} {p : κ → κ} {i : κ} {d : ℕ}
    (h : (p^[d]) i = i) (m : ℕ) : (p^[m]) i = (p^[m % d]) i := by
  have hmul : ∀ q : ℕ, (p^[d * q]) i = i := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, h]
  conv_lhs => rw [← Nat.div_add_mod m d, add_comm, Function.iterate_add_apply, hmul]

private lemma injective_fin_iterate_of_isSingleCycle {κ : Type*} [Fintype κ] {p : κ → κ}
    (hp : IsSingleCycle p) (i : κ) :
    Function.Injective (fun k : Fin (Fintype.card κ) ↦ (p^[k.1]) i) := by
  intro k₁ k₂ heq
  by_contra hne
  have hval_ne : k₁.1 ≠ k₂.1 := Fin.val_ne_of_ne hne
  wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
  · exact this heq.symm (Ne.symm hne) hval_ne.symm (lt_of_le_of_ne (not_lt.mp hlt) hval_ne.symm)
  let d : ℕ := k₂.1 - k₁.1
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
  have hd_lt : d < Fintype.card κ := Nat.lt_of_le_of_lt (Nat.sub_le _ _) k₂.2
  have hk₂_eq : k₁.1 + d = k₂.1 := Nat.add_sub_of_le hlt.le
  have hiter_eq : (p^[k₁.1]) ((p^[d]) i) = (p^[k₁.1]) i := by
    rw [← Function.iterate_add_apply, hk₂_eq]
    exact heq.symm
  have hd_fix : (p^[d]) i = i := hp.1.1.iterate k₁.1 hiter_eq
  have hsurj : Function.Surjective (fun r : Fin d ↦ (p^[r.1]) i) := by
    intro x
    obtain ⟨m, hm⟩ := hp.2 i x
    refine ⟨⟨m % d, Nat.mod_lt m hd_pos⟩, ?_⟩
    dsimp only
    rw [← iterate_mod_eq_of_iterate_eq hd_fix m, hm]
  have hcard_le : Fintype.card κ ≤ Fintype.card (Fin d) := Fintype.card_le_of_surjective _ hsurj
  rw [Fintype.card_fin] at hcard_le
  exact hd_lt.not_ge hcard_le

/-- On a finite type `κ`, a single-cycle permutation reaches every target `j` from any starting
point `i` in fewer than `Fintype.card κ` steps. -/
theorem IsSingleCycle.exists_mem_range_card {κ : Type*} [Fintype κ] {p : κ → κ}
    (hp : IsSingleCycle p) (i j : κ) :
    ∃ k ∈ Finset.range (Fintype.card κ), (p^[k]) i = j := by
  have hbij : Function.Bijective (fun k : Fin (Fintype.card κ) ↦ (p^[k.1]) i) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨injective_fin_iterate_of_isSingleCycle hp i, Fintype.card_fin _⟩
  obtain ⟨k, hk⟩ := hbij.2 j
  exact ⟨k.1, Finset.mem_range.mpr k.2, hk⟩

/-- On a finite type `κ`, the first `Fintype.card κ` iterates of a single-cycle permutation from
any starting point `i` exhaust `Set.univ`. -/
theorem IsSingleCycle.setOf_iterate_lt_card_eq_univ {κ : Type*} [Fintype κ] {p : κ → κ}
    (hp : IsSingleCycle p) (i : κ) :
    {x : κ | ∃ k < Fintype.card κ, (p^[k]) i = x} = Set.univ := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_univ, iff_true]
  obtain ⟨k, hk, hkx⟩ := hp.exists_mem_range_card i x
  exact ⟨k, Finset.mem_range.mp hk, hkx⟩

/-- Period characterization of `IsSingleCycle` at a basepoint `i₀`: on a finite type `κ`,
`IsSingleCycle p` holds if and only if `(p^[k]) i₀ ≠ i₀` for all `0 < k < Fintype.card κ` and
`(p^[Fintype.card κ]) i₀ = i₀`. -/
theorem isSingleCycle_iff_period_at {κ : Type*} [Fintype κ] {p : κ → κ} (i₀ : κ) :
    IsSingleCycle p ↔
      (∀ k, 0 < k → k < Fintype.card κ → (p^[k]) i₀ ≠ i₀) ∧
        (p^[Fintype.card κ]) i₀ = i₀ := by
  let N : ℕ := Fintype.card κ
  have hN_pos : 0 < N := Fintype.card_pos_iff.mpr ⟨i₀⟩
  constructor
  · intro hp
    have hinj := injective_fin_iterate_of_isSingleCycle hp i₀
    refine ⟨fun k hk0 hkN heq ↦ ?_, ?_⟩
    · have hfin_eq : (⟨k, hkN⟩ : Fin N) = ⟨0, hN_pos⟩ := hinj (by simpa using heq)
      exact hk0.ne' (congrArg Fin.val hfin_eq)
    · obtain ⟨k, hk_mem, hk_eq⟩ := hp.exists_mem_range_card i₀ ((p^[N]) i₀)
      have hkN : k < N := Finset.mem_range.mp hk_mem
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simpa using hk_eq.symm
      · exfalso
        have hsub_lt : N - k < N := Nat.sub_lt hN_pos hk_pos
        have hsub_pos : 0 < N - k := Nat.sub_pos_of_lt hkN
        have hadd : k + (N - k) = N := Nat.add_sub_of_le hkN.le
        have hiter : (p^[k]) ((p^[N - k]) i₀) = (p^[k]) i₀ := by
          rw [← Function.iterate_add_apply, hadd, hk_eq]
        have hfix : (p^[N - k]) i₀ = i₀ := hp.1.1.iterate k hiter
        have hfin_eq : (⟨N - k, hsub_lt⟩ : Fin N) = ⟨0, hN_pos⟩ := hinj (by simpa using hfix)
        exact hsub_pos.ne' (congrArg Fin.val hfin_eq)
  · rintro ⟨hne, hN_fix⟩
    have hinj : Function.Injective (fun k : Fin N ↦ (p^[k.1]) i₀) := by
      intro k₁ k₂ heq
      by_contra hk_ne
      have hval_ne : k₁.1 ≠ k₂.1 := Fin.val_ne_of_ne hk_ne
      wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
      · exact this heq.symm (Ne.symm hk_ne) hval_ne.symm
          (lt_of_le_of_ne (not_lt.mp hlt) hval_ne.symm)
      let m : ℕ := N - k₂.1 + k₁.1
      have hm_pos : 0 < m := Nat.add_pos_left (Nat.sub_pos_of_lt k₂.2) k₁.1
      have hm_lt : m < N := by omega
      have h1 : (p^[N - k₂.1]) ((p^[k₁.1]) i₀) = (p^[N - k₂.1]) ((p^[k₂.1]) i₀) :=
        congrArg (p^[N - k₂.1]) heq
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        Nat.sub_add_cancel k₂.2.le, hN_fix] at h1
      exact hne m hm_pos hm_lt h1
    have hbij_orb : Function.Bijective (fun k : Fin N ↦ (p^[k.1]) i₀) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, Fintype.card_fin N⟩
    have hp_surj : Function.Surjective p := by
      intro y
      obtain ⟨k, rfl⟩ := hbij_orb.2 y
      dsimp only
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
      · refine ⟨(p^[N - 1]) i₀, ?_⟩
        rw [hk0, Function.iterate_zero_apply, ← Function.iterate_succ_apply' p (N - 1) i₀,
          Nat.succ_eq_add_one, Nat.sub_add_cancel hN_pos, hN_fix]
      · refine ⟨(p^[k.1 - 1]) i₀, ?_⟩
        rw [← Function.iterate_succ_apply' p (k.1 - 1) i₀, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hk_pos]
    have hp_bij : Function.Bijective p :=
      (Fintype.bijective_iff_surjective_and_card p).mpr ⟨hp_surj, rfl⟩
    refine ⟨hp_bij, fun x y ↦ ?_⟩
    obtain ⟨kx, rfl⟩ := hbij_orb.2 x
    obtain ⟨ky, rfl⟩ := hbij_orb.2 y
    refine ⟨ky.1 + (N - kx.1), ?_⟩
    rw [← Function.iterate_add_apply, add_assoc, Nat.sub_add_cancel kx.2.le,
      Function.iterate_add_apply, hN_fix]

/-- Period characterization of `IsSingleCycle` on a finite nonempty type `κ`: `IsSingleCycle p`
holds if and only if every `i : κ` has minimal positive period `Fintype.card κ` under `p`. -/
theorem isSingleCycle_iff_period {κ : Type*} [Fintype κ] [Nonempty κ] {p : κ → κ} :
    IsSingleCycle p ↔
      ∀ i : κ, (∀ k, 0 < k → k < Fintype.card κ → (p^[k]) i ≠ i) ∧
        (p^[Fintype.card κ]) i = i := by
  constructor
  · intro hp i
    exact (isSingleCycle_iff_period_at i).mp hp
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty κ›
    exact (isSingleCycle_iff_period_at i₀).mpr (h i₀)

end SingleCycle

/-! ### Cyclic KL Iteration and Bregman's Theorem -/

section CyclicKLBasic

variable {ι κ : Type*} [Fintype ι] {μ : κ → Type*}

/-- The cyclic Kullback–Leibler projection sequence starting from `x₀` at constraint index `i₀`
along the schedule `p : κ → κ`, defined recursively by
`x(0) = x₀` and `x(l + 1) = klProjection (A (p^[l] i₀)) (b (p^[l] i₀)) (x(l))`. -/
noncomputable def cyclicKLIter (A : ∀ k, Matrix (μ k) ι ℝ) (b : ∀ k, μ k → ℝ)
    (p : κ → κ) (i₀ : κ) (x₀ : ι → ℝ) : ℕ → ι → ℝ :=
  Nat.rec x₀ fun l x ↦ klProjection (A ((p^[l]) i₀)) (b ((p^[l]) i₀)) x

/-- Definitional unfolding of `cyclicKLIter`. -/
lemma cyclicKLIter_def (A : ∀ k, Matrix (μ k) ι ℝ) (b : ∀ k, μ k → ℝ)
    (p : κ → κ) (i₀ : κ) (x₀ : ι → ℝ) :
    cyclicKLIter A b p i₀ x₀ =
      Nat.rec x₀ fun l x ↦ klProjection (A ((p^[l]) i₀)) (b ((p^[l]) i₀)) x := by rfl

@[simp, grind =]
lemma cyclicKLIter_zero (A : ∀ k, Matrix (μ k) ι ℝ) (b : ∀ k, μ k → ℝ)
    (p : κ → κ) (i₀ : κ) (x₀ : ι → ℝ) :
    cyclicKLIter A b p i₀ x₀ 0 = x₀ := by rfl

@[simp, grind =]
lemma cyclicKLIter_succ (A : ∀ k, Matrix (μ k) ι ℝ) (b : ∀ k, μ k → ℝ)
    (p : κ → κ) (i₀ : κ) (x₀ : ι → ℝ) (l : ℕ) :
    cyclicKLIter A b p i₀ x₀ (l + 1) =
      klProjection (A ((p^[l]) i₀)) (b ((p^[l]) i₀)) (cyclicKLIter A b p i₀ x₀ l) := by rfl

/-- Under existence of interior KL projections for each constraint and positive initialization
$x_0 \in \mathbb{R}_{++}^\iota$, every iterate of `cyclicKLIter` remains in `posOrthant ι`. -/
theorem cyclicKLIter_mem_posOrthant {A : ∀ k, Matrix (μ k) ι ℝ} {b : ∀ k, μ k → ℝ}
    (p : κ → κ) (i₀ : κ) {x₀ : ι → ℝ}
    (hproj : ∀ k, ∀ x ∈ posOrthant ι, ∃ y, IsKLProjection (A k) (b k) x y)
    (hx₀ : x₀ ∈ posOrthant ι) (l : ℕ) :
    cyclicKLIter A b p i₀ x₀ l ∈ posOrthant ι := by
  induction l with
  | zero => simpa using hx₀
  | succ l ih =>
    rw [cyclicKLIter_succ]
    exact (klProjection_spec (hproj ((p^[l]) i₀) _ ih)).mem_posOrthant

/-- Each step `cyclicKLIter A b p i₀ x₀ (l + 1)` is the interior KL projection of
`cyclicKLIter A b p i₀ x₀ l` onto the active slice at `(p^[l]) i₀`. -/
theorem cyclicKLIter_succ_isKLProjection {A : ∀ k, Matrix (μ k) ι ℝ} {b : ∀ k, μ k → ℝ}
    (p : κ → κ) (i₀ : κ) {x₀ : ι → ℝ}
    (hproj : ∀ k, ∀ x ∈ posOrthant ι, ∃ y, IsKLProjection (A k) (b k) x y)
    (hx₀ : x₀ ∈ posOrthant ι) (l : ℕ) :
    IsKLProjection (A ((p^[l]) i₀)) (b ((p^[l]) i₀))
      (cyclicKLIter A b p i₀ x₀ l) (cyclicKLIter A b p i₀ x₀ (l + 1)) := by
  rw [cyclicKLIter_succ]
  exact klProjection_spec (hproj ((p^[l]) i₀) _ (cyclicKLIter_mem_posOrthant p i₀ hproj hx₀ l))

private lemma vecKL_cyclicKLIter_pythagorean {A : ∀ k, Matrix (μ k) ι ℝ} {b : ∀ k, μ k → ℝ}
    (p : κ → κ) (i₀ : κ) {x₀ z : ι → ℝ}
    (hproj : ∀ k, ∀ x ∈ posOrthant ι, ∃ y, IsKLProjection (A k) (b k) x y)
    (hx₀ : x₀ ∈ posOrthant ι)
    (hz : z ∈ nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k)) (l : ℕ) :
    vecKL z (cyclicKLIter A b p i₀ x₀ l) =
      vecKL z (cyclicKLIter A b p i₀ x₀ (l + 1)) +
        vecKL (cyclicKLIter A b p i₀ x₀ (l + 1)) (cyclicKLIter A b p i₀ x₀ l) :=
  (cyclicKLIter_succ_isKLProjection p i₀ hproj hx₀ l).pythagorean
    (cyclicKLIter_mem_posOrthant p i₀ hproj hx₀ l) ⟨hz.1, mem_iInter.mp hz.2 ((p^[l]) i₀)⟩

private lemma antitone_vecKL_cyclicKLIter {A : ∀ k, Matrix (μ k) ι ℝ} {b : ∀ k, μ k → ℝ}
    (p : κ → κ) (i₀ : κ) {x₀ z : ι → ℝ}
    (hproj : ∀ k, ∀ x ∈ posOrthant ι, ∃ y, IsKLProjection (A k) (b k) x y)
    (hx₀ : x₀ ∈ posOrthant ι)
    (hz : z ∈ nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k)) :
    Antitone (fun l ↦ vecKL z (cyclicKLIter A b p i₀ x₀ l)) := by
  refine antitone_nat_of_succ_le fun l ↦ ?_
  have hpyth := vecKL_cyclicKLIter_pythagorean p i₀ hproj hx₀ hz l
  have hnn := vecKL_nonneg
    (posOrthant_subset_nonnegOrthant (cyclicKLIter_mem_posOrthant p i₀ hproj hx₀ (l + 1)))
    (cyclicKLIter_mem_posOrthant p i₀ hproj hx₀ l)
  linarith

/-- Specialization of `isMinOn_cyclicKLIter_limit` to self-anchored initialization
$\tilde{x} = x_0$: for any index family `κ` and row types `μ`, if `cyclicKLIter A b p i₀ x₀`
converges to a feasible point $x^* \in \mathbb{R}_+^\iota \cap \bigcap_k \{x \mid A_k x = b_k\}$,
then $x^*$ uniquely minimizes $z \mapsto \mathrm{KL}(z \mid x_0)$ over
`nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k)`. -/
theorem isMinOn_cyclicKLIter_limit_self {A : ∀ k, Matrix (μ k) ι ℝ} {b : ∀ k, μ k → ℝ}
    {p : κ → κ} {i₀ : κ} {x₀ xStar : ι → ℝ}
    (hproj : ∀ k, ∀ x ∈ posOrthant ι, ∃ y, IsKLProjection (A k) (b k) x y)
    (hx₀ : x₀ ∈ posOrthant ι)
    (hxStar : xStar ∈ nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k))
    (htend : Tendsto (cyclicKLIter A b p i₀ x₀) atTop (𝓝 xStar)) :
    IsMinOn (fun z ↦ vecKL z x₀) (nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k)) xStar ∧
      ∀ z ∈ nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k),
        z ≠ xStar → vecKL xStar x₀ < vecKL z x₀ := by
  let x : ℕ → ι → ℝ := cyclicKLIter A b p i₀ x₀
  have hx_pos : ∀ l, x l ∈ posOrthant ι := cyclicKLIter_mem_posOrthant p i₀ hproj hx₀
  have hdiff_id : ∀ z ∈ nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k), ∀ l : ℕ,
      vecKL z x₀ - vecKL xStar x₀ = vecKL z (x l) - vecKL xStar (x l) := by
    intro z hz l
    induction l with
    | zero => rfl
    | succ l ih =>
      have hpyth_z := vecKL_cyclicKLIter_pythagorean p i₀ hproj hx₀ hz l
      have hpyth_s := vecKL_cyclicKLIter_pythagorean p i₀ hproj hx₀ hxStar l
      linarith
  have hkl_xStar_zero : Tendsto (fun l ↦ vecKL xStar (x l)) atTop (𝓝 0) :=
    tendsto_vecKL_zero_of_tendsto hxStar.1 hx_pos htend
  have hle_all : ∀ z ∈ nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k),
      vecKL xStar x₀ ≤ vecKL z x₀ := by
    intro z hz
    have hlim : Tendsto (fun l ↦ vecKL z (x l)) atTop
        (𝓝 (vecKL z x₀ - vecKL xStar x₀)) := by
      have heq : (fun l ↦ vecKL z (x l)) =
          fun l ↦ (vecKL z x₀ - vecKL xStar x₀) + vecKL xStar (x l) := by
        ext l; linarith [hdiff_id z hz l]
      rw [heq]
      simpa only [add_zero] using
        (tendsto_const_nhds (x := vecKL z x₀ - vecKL xStar x₀)).add hkl_xStar_zero
    have hnn : 0 ≤ vecKL z x₀ - vecKL xStar x₀ :=
      ge_of_tendsto' hlim fun l ↦ vecKL_nonneg hz.1 (hx_pos l)
    linarith
  refine ⟨isMinOn_iff.mpr hle_all, fun z hz hne ↦ ?_⟩
  rcases (hle_all z hz).eq_or_lt with heq | hlt
  · exfalso
    have hkl_z_zero : Tendsto (fun l ↦ vecKL z (x l)) atTop (𝓝 0) := by
      have hfun_eq : (fun l ↦ vecKL z (x l)) = fun l ↦ vecKL xStar (x l) := by
        ext l; linarith [hdiff_id z hz l]
      rwa [hfun_eq]
    exact hne (eq_of_tendsto_vecKL_zero hz.1 hxStar.1 hx_pos htend hkl_z_zero)
  · exact hlt

end CyclicKLBasic

section BregmanConvergence

variable {ι κ : Type*} [Fintype ι] [Finite κ] {μ : κ → Type*}

/-- **Bregman's cyclic KL-projection theorem (feasible convergence)**: if `p : κ → κ` is a
single-cycle permutation on a finite index type `κ`, the joint nonnegative intersection
`nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k)` is nonempty, each individual slice admits
interior KL projections on `posOrthant ι`, and $x_0 \in \mathbb{R}_{++}^\iota$, then the cyclic
KL-projection sequence `cyclicKLIter A b p i₀ x₀` converges to a feasible point
$x^* \in \mathbb{R}_+^\iota \cap \bigcap_k \{x \mid A_k x = b_k\}$. -/
theorem tendsto_cyclicKLIter {A : ∀ k, Matrix (μ k) ι ℝ} {b : ∀ k, μ k → ℝ}
    {p : κ → κ} (i₀ : κ) {x₀ : ι → ℝ}
    (hp : IsSingleCycle p)
    (hfeas : (nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k)).Nonempty)
    (hproj : ∀ k, ∀ x ∈ posOrthant ι, ∃ y, IsKLProjection (A k) (b k) x y)
    (hx₀ : x₀ ∈ posOrthant ι) :
    ∃ xStar ∈ nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k),
      Tendsto (cyclicKLIter A b p i₀ x₀) atTop (𝓝 xStar) := by
  cases nonempty_fintype κ
  let x : ℕ → ι → ℝ := cyclicKLIter A b p i₀ x₀
  have hx_pos : ∀ l, x l ∈ posOrthant ι := cyclicKLIter_mem_posOrthant p i₀ hproj hx₀
  obtain ⟨z₀, hz₀⟩ := hfeas
  have hanti_z₀ : Antitone (fun l ↦ vecKL z₀ (x l)) :=
    antitone_vecKL_cyclicKLIter p i₀ hproj hx₀ hz₀
  have hbdd_z₀ : BddBelow (range fun l ↦ vecKL z₀ (x l)) :=
    ⟨0, forall_mem_range.mpr fun l ↦ vecKL_nonneg hz₀.1 (hx_pos l)⟩
  have hconv_z₀ := tendsto_atTop_ciInf hanti_z₀ hbdd_z₀
  have hstep_kl : Tendsto (fun l ↦ vecKL (x (l + 1)) (x l)) atTop (𝓝 0) := by
    have hdiff : (fun l ↦ vecKL (x (l + 1)) (x l)) =
        fun l ↦ vecKL z₀ (x l) - vecKL z₀ (x (l + 1)) := by
      ext l
      linarith [vecKL_cyclicKLIter_pythagorean p i₀ hproj hx₀ hz₀ l]
    rw [hdiff, ← sub_self (⨅ l, vecKL z₀ (x l))]
    exact hconv_z₀.sub (hconv_z₀.comp (tendsto_add_atTop_nat 1))
  let B : ℝ := 1 + ∑ r : ι, (2 * vecKL z₀ (x 0) + 2 * z₀ r * Real.log 2)
  have hxB : ∀ l r, x l r ≤ B := fun l r ↦ by
    have h1 := le_of_vecKL_le hz₀.1 (hx_pos l) r
    have h2 : vecKL z₀ (x l) ≤ vecKL z₀ (x 0) := hanti_z₀ (Nat.zero_le l)
    have hsingle : 2 * vecKL z₀ (x 0) + 2 * z₀ r * Real.log 2 ≤
        ∑ j : ι, (2 * vecKL z₀ (x 0) + 2 * z₀ j * Real.log 2) := by
      refine Finset.single_le_sum (f := fun j ↦ 2 * vecKL z₀ (x 0) + 2 * z₀ j * Real.log 2)
        (fun j _ ↦ ?_) (Finset.mem_univ r)
      have hkl0 : 0 ≤ vecKL z₀ (x 0) := vecKL_nonneg hz₀.1 (hx_pos 0)
      have hz0j : 0 ≤ z₀ j := mem_nonnegOrthant.mp hz₀.1 j
      positivity
    dsimp only [B]
    linarith
  have hstep_zero : Tendsto (fun l ↦ x (l + 1) - x l) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro r
    have hsq : Tendsto (fun l ↦ (x (l + 1) r - x l r) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun l ↦ ?_)
        (by simpa only [mul_zero] using hstep_kl.const_mul (2 * B))
      have hle1 : (x (l + 1) r - x l r) ^ 2 ≤ ∑ j : ι, (x (l + 1) j - x l j) ^ 2 :=
        Finset.single_le_sum (f := fun j ↦ (x (l + 1) j - x l j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
      exact hle1.trans (sum_sq_sub_le_two_mul_vecKL (hx_pos (l + 1)) (hx_pos l)
        (hxB (l + 1)) (hxB l))
    have habs : Tendsto (fun l ↦ |x (l + 1) r - x l r|) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
      simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr habs
  have hshift_zero : ∀ d : ℕ, Tendsto (fun l ↦ x (l + d) - x l) atTop (𝓝 0) := by
    intro d
    induction d with
    | zero => simp only [Nat.add_zero, sub_self, tendsto_const_nhds]
    | succ d ih =>
      have heq : (fun l ↦ x (l + (d + 1)) - x l) =
          fun l ↦ (x (l + d + 1) - x (l + d)) + (x (l + d) - x l) := by
        ext l r
        simp only [← Nat.add_assoc, Pi.sub_apply, Pi.add_apply]
        ring
      rw [heq, ← add_zero (0 : ι → ℝ)]
      exact (hstep_zero.comp (tendsto_add_atTop_nat d)).add ih
  let Box : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Icc 0 B
  have hBox_compact : IsCompact Box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hx_Box : ∀ l, x l ∈ Box := fun l r _ ↦ ⟨(mem_posOrthant.mp (hx_pos l) r).le, hxB l r⟩
  obtain ⟨xStar, hxStar_Box, φ, hφ_mono, hφ_tend⟩ := hBox_compact.tendsto_subseq hx_Box
  have hxStar_nn : xStar ∈ nonnegOrthant ι :=
    mem_nonnegOrthant.mpr fun r ↦ (hxStar_Box r trivial).1
  have hxStar_aff : xStar ∈ ⋂ k, affineSlice (A k) (b k) := by
    rw [mem_iInter]
    intro k
    let m : ℕ := Fintype.card κ
    have hex : ∀ n : ℕ, ∃ d ∈ Finset.range m, (p^[φ n + d]) i₀ = k := fun n ↦ by
      obtain ⟨d, hd_mem, hd_eq⟩ := hp.exists_mem_range_card ((p^[φ n]) i₀) k
      refine ⟨d, hd_mem, ?_⟩
      rw [add_comm, Function.iterate_add_apply, hd_eq]
    choose d hd_mem hd_eq using hex
    let y : ℕ → ι → ℝ := fun n ↦ x (φ n + (d n + 1))
    have hy_mem : ∀ n, y n ∈ affineSlice (A k) (b k) := fun n ↦ by
      have hproj_step :=
        (cyclicKLIter_succ_isKLProjection p i₀ hproj hx₀ (φ n + d n)).mem_affineSlice
      rw [hd_eq n] at hproj_step
      simpa only [y, Nat.add_assoc] using hproj_step
    have hy_diff : Tendsto (fun n ↦ y n - x (φ n)) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro r
      have hterm_tend : ∀ j ∈ Finset.range m,
          Tendsto (fun n ↦ |x (φ n + (j + 1)) r - x (φ n) r|) atTop (𝓝 0) := fun j _ ↦ by
        have hj := ((continuous_apply r).tendsto (0 : ι → ℝ)).comp
          ((hshift_zero (j + 1)).comp hφ_mono.tendsto_atTop)
        simpa only [Function.comp_def, Pi.zero_apply, Pi.sub_apply, abs_zero] using hj.abs
      have hsum_tend : Tendsto
          (fun n ↦ ∑ j ∈ Finset.range m, |x (φ n + (j + 1)) r - x (φ n) r|) atTop (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range m) hterm_tend
      have habs : Tendsto (fun n ↦ |y n r - x (φ n) r|) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ abs_nonneg _)
          (fun n ↦ Finset.single_le_sum
            (f := fun j ↦ |x (φ n + (j + 1)) r - x (φ n) r|)
            (fun _ _ ↦ abs_nonneg _) (hd_mem n)) hsum_tend
      exact tendsto_zero_iff_norm_tendsto_zero.mpr habs
    have hy_tend : Tendsto y atTop (𝓝 xStar) := by
      have heq : y = fun n ↦ (y n - x (φ n)) + x (φ n) := by ext n r; simp
      rw [heq, ← zero_add xStar]
      exact hy_diff.add hφ_tend
    exact (isClosed_affineSlice (A k) (b k)).mem_of_tendsto hy_tend (Eventually.of_forall hy_mem)
  have hxStar_feas : xStar ∈ nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k) :=
    ⟨hxStar_nn, hxStar_aff⟩
  have hfull := (tendsto_of_subseq_tendsto_of_antitone_vecKL hxStar_nn hx_pos
    hφ_mono.tendsto_atTop hφ_tend (antitone_vecKL_cyclicKLIter p i₀ hproj hx₀ hxStar_feas)).2
  exact ⟨xStar, hxStar_feas, hfull⟩

/-- Variant of `tendsto_cyclicKLIter` assuming each individual affine slice meets `posOrthant ι`
(so interior KL projections exist automatically by `exists_isKLProjection`). -/
theorem tendsto_cyclicKLIter_of_pos_inter_nonempty {A : ∀ k, Matrix (μ k) ι ℝ}
    {b : ∀ k, μ k → ℝ} {p : κ → κ} (i₀ : κ) {x₀ : ι → ℝ}
    (hp : IsSingleCycle p)
    (hfeas : (nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k)).Nonempty)
    (hpos : ∀ k, (posOrthant ι ∩ affineSlice (A k) (b k)).Nonempty)
    (hx₀ : x₀ ∈ posOrthant ι) :
    ∃ xStar ∈ nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k),
      Tendsto (cyclicKLIter A b p i₀ x₀) atTop (𝓝 xStar) :=
  tendsto_cyclicKLIter i₀ hp hfeas (fun k _ hx ↦ exists_isKLProjection hx (hpos k)) hx₀

end BregmanConvergence

section BregmanOptimality

variable {ι κ : Type*} [Fintype ι] {μ : κ → Type*} [∀ k, Fintype (μ k)]

private lemma log_div_cyclicKLIter_mem_iSup_range {A : ∀ k, Matrix (μ k) ι ℝ}
    {b : ∀ k, μ k → ℝ} (p : κ → κ) (i₀ : κ) {x₀ xTilde : ι → ℝ}
    (hproj : ∀ k, ∀ x ∈ posOrthant ι, ∃ y, IsKLProjection (A k) (b k) x y)
    (hx₀ : x₀ ∈ posOrthant ι) (hxTilde : xTilde ∈ posOrthant ι)
    (hgrad : (fun r ↦ Real.log (x₀ r / xTilde r)) ∈ ⨆ k : κ, LinearMap.range (A k)ᵀ.mulVecLin)
    (l : ℕ) :
    (fun r ↦ Real.log (cyclicKLIter A b p i₀ x₀ l r / xTilde r)) ∈
      ⨆ k : κ, LinearMap.range (A k)ᵀ.mulVecLin := by
  let V : Submodule ℝ (ι → ℝ) := ⨆ k : κ, LinearMap.range (A k)ᵀ.mulVecLin
  induction l with
  | zero => simpa using hgrad
  | succ l ih =>
    have hx_l := cyclicKLIter_mem_posOrthant p i₀ hproj hx₀ l
    have hx_succ := cyclicKLIter_mem_posOrthant p i₀ hproj hx₀ (l + 1)
    have hstep_range :=
      (cyclicKLIter_succ_isKLProjection p i₀ hproj hx₀ l).log_div_mem_range_transpose hx_l
    have hstep_V : (fun r ↦
        Real.log (cyclicKLIter A b p i₀ x₀ (l + 1) r / cyclicKLIter A b p i₀ x₀ l r)) ∈ V :=
      le_iSup (fun k : κ ↦ LinearMap.range (A k)ᵀ.mulVecLin) ((p^[l]) i₀) hstep_range
    have hsum_eq : (fun r ↦ Real.log (cyclicKLIter A b p i₀ x₀ (l + 1) r / xTilde r)) =
        (fun r ↦ Real.log (cyclicKLIter A b p i₀ x₀ (l + 1) r / cyclicKLIter A b p i₀ x₀ l r)) +
          fun r ↦ Real.log (cyclicKLIter A b p i₀ x₀ l r / xTilde r) := by
      ext r
      simp only [Pi.add_apply]
      have h1 : 0 < cyclicKLIter A b p i₀ x₀ (l + 1) r := mem_posOrthant.mp hx_succ r
      have h2 : 0 < cyclicKLIter A b p i₀ x₀ l r := mem_posOrthant.mp hx_l r
      have h3 : 0 < xTilde r := mem_posOrthant.mp hxTilde r
      rw [← Real.log_mul (div_pos h1 h2).ne' (div_pos h2 h3).ne', div_mul_div_cancel₀ h2.ne']
    rw [hsum_eq]
    exact V.add_mem hstep_V ih

private lemma dotProduct_eq_zero_of_mem_iSup_range {A : ∀ k, Matrix (μ k) ι ℝ}
    {b : ∀ k, μ k → ℝ} {z xStar w : ι → ℝ}
    (hz : z ∈ ⋂ k, affineSlice (A k) (b k))
    (hxStar : xStar ∈ ⋂ k, affineSlice (A k) (b k))
    (hw : w ∈ ⨆ k : κ, LinearMap.range (A k)ᵀ.mulVecLin) :
    (z - xStar) ⬝ᵥ w = 0 := by
  let φ : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ (z - xStar) ⬝ᵥ v
      map_add' := fun u v ↦ dotProduct_add (z - xStar) u v
      map_smul' := fun c v ↦ by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply] }
  have hle : (⨆ k : κ, LinearMap.range (A k)ᵀ.mulVecLin) ≤ LinearMap.ker φ := by
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨u, rfl⟩
    simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, mulVecLin_apply]
    rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec, mulVec_sub,
      mem_affineSlice_iff.mp (mem_iInter.mp hz k),
      mem_affineSlice_iff.mp (mem_iInter.mp hxStar k), sub_self, dotProduct_zero]
  exact hle hw

/-- **Bregman's cyclic KL-projection theorem (minimum-KL optimality under dual-range
initialization)**: if `cyclicKLIter A b p i₀ x₀` converges to a feasible point
$x^* \in \mathbb{R}_+^\iota \cap \bigcap_k \{x \mid A_k x = b_k\}$ and
$(r \mapsto \log(x_0(r) / \tilde{x}_r)) \in \sum_k \mathrm{range}(A_k^\top)$ for an anchor
$\tilde{x} \in \mathbb{R}_{++}^\iota$, then $x^*$ is the unique minimizer of
$z \mapsto \mathrm{KL}(z \mid \tilde{x})$ over
`nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k)`. -/
theorem isMinOn_cyclicKLIter_limit {A : ∀ k, Matrix (μ k) ι ℝ} {b : ∀ k, μ k → ℝ}
    {p : κ → κ} {i₀ : κ} {x₀ xTilde xStar : ι → ℝ}
    (hproj : ∀ k, ∀ x ∈ posOrthant ι, ∃ y, IsKLProjection (A k) (b k) x y)
    (hx₀ : x₀ ∈ posOrthant ι) (hxTilde : xTilde ∈ posOrthant ι)
    (hgrad : (fun r ↦ Real.log (x₀ r / xTilde r)) ∈ ⨆ k : κ, LinearMap.range (A k)ᵀ.mulVecLin)
    (hxStar : xStar ∈ nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k))
    (htend : Tendsto (cyclicKLIter A b p i₀ x₀) atTop (𝓝 xStar)) :
    IsMinOn (fun z ↦ vecKL z xTilde) (nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k)) xStar ∧
      ∀ z ∈ nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k),
        z ≠ xStar → vecKL xStar xTilde < vecKL z xTilde := by
  let x : ℕ → ι → ℝ := cyclicKLIter A b p i₀ x₀
  have hx_pos : ∀ l, x l ∈ posOrthant ι := cyclicKLIter_mem_posOrthant p i₀ hproj hx₀
  have hdiff_id : ∀ z ∈ nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k), ∀ l : ℕ,
      vecKL z xTilde - vecKL xStar xTilde = vecKL z (x l) - vecKL xStar (x l) := by
    intro z hz l
    have h3z := vecKL_three_point hz.1 (hx_pos l) hxTilde
    have h3s := vecKL_three_point hxStar.1 (hx_pos l) hxTilde
    have hv_mem := log_div_cyclicKLIter_mem_iSup_range p i₀ hproj hx₀ hxTilde hgrad l
    have horth := dotProduct_eq_zero_of_mem_iSup_range hz.2 hxStar.2 hv_mem
    have hcross : (∑ r, (z r - x l r) * Real.log (x l r / xTilde r)) -
        (∑ r, (xStar r - x l r) * Real.log (x l r / xTilde r)) =
        (z - xStar) ⬝ᵥ fun r ↦ Real.log (x l r / xTilde r) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Pi.sub_apply]
      ring
    linarith
  have hkl_xStar_zero : Tendsto (fun l ↦ vecKL xStar (x l)) atTop (𝓝 0) :=
    tendsto_vecKL_zero_of_tendsto hxStar.1 hx_pos htend
  have hle_all : ∀ z ∈ nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k),
      vecKL xStar xTilde ≤ vecKL z xTilde := by
    intro z hz
    have hlim : Tendsto (fun l ↦ vecKL z (x l)) atTop
        (𝓝 (vecKL z xTilde - vecKL xStar xTilde)) := by
      have heq : (fun l ↦ vecKL z (x l)) =
          fun l ↦ (vecKL z xTilde - vecKL xStar xTilde) + vecKL xStar (x l) := by
        ext l; linarith [hdiff_id z hz l]
      rw [heq]
      simpa only [add_zero] using
        (tendsto_const_nhds (x := vecKL z xTilde - vecKL xStar xTilde)).add hkl_xStar_zero
    have hnn : 0 ≤ vecKL z xTilde - vecKL xStar xTilde :=
      ge_of_tendsto' hlim fun l ↦ vecKL_nonneg hz.1 (hx_pos l)
    linarith
  refine ⟨isMinOn_iff.mpr hle_all, fun z hz hne ↦ ?_⟩
  rcases (hle_all z hz).eq_or_lt with heq | hlt
  · exfalso
    have hkl_z_zero : Tendsto (fun l ↦ vecKL z (x l)) atTop (𝓝 0) := by
      have hfun_eq : (fun l ↦ vecKL z (x l)) = fun l ↦ vecKL xStar (x l) := by
        ext l; linarith [hdiff_id z hz l]
      rwa [hfun_eq]
    exact hne (eq_of_tendsto_vecKL_zero hz.1 hxStar.1 hx_pos htend hkl_z_zero)
  · exact hlt

/-- **Combined Bregman cyclic KL-projection convergence and optimality theorem**: under a
single-cycle permutation `p`, nonempty nonnegative intersection, slice projection existence, and
dual-range initialization relative to $\tilde{x} \in \mathbb{R}_{++}^\iota$, `cyclicKLIter`
converges to the unique minimizer of $z \mapsto \mathrm{KL}(z \mid \tilde{x})$ on
`nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k)`. -/
theorem exists_tendsto_and_isMinOn_cyclicKLIter [Finite κ]
    {A : ∀ k, Matrix (μ k) ι ℝ} {b : ∀ k, μ k → ℝ} {p : κ → κ} (i₀ : κ) {x₀ xTilde : ι → ℝ}
    (hp : IsSingleCycle p)
    (hfeas : (nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k)).Nonempty)
    (hproj : ∀ k, ∀ x ∈ posOrthant ι, ∃ y, IsKLProjection (A k) (b k) x y)
    (hx₀ : x₀ ∈ posOrthant ι) (hxTilde : xTilde ∈ posOrthant ι)
    (hgrad : (fun r ↦ Real.log (x₀ r / xTilde r)) ∈ ⨆ k : κ, LinearMap.range (A k)ᵀ.mulVecLin) :
    ∃ xStar ∈ nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k),
      Tendsto (cyclicKLIter A b p i₀ x₀) atTop (𝓝 xStar) ∧
        IsMinOn (fun z ↦ vecKL z xTilde)
          (nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k)) xStar ∧
        ∀ z ∈ nonnegOrthant ι ∩ ⋂ k, affineSlice (A k) (b k),
          z ≠ xStar → vecKL xStar xTilde < vecKL z xTilde := by
  obtain ⟨xStar, hxStar, htend⟩ := tendsto_cyclicKLIter i₀ hp hfeas hproj hx₀
  exact ⟨xStar, hxStar, htend,
    isMinOn_cyclicKLIter_limit hproj hx₀ hxTilde hgrad hxStar htend⟩

end BregmanOptimality

/-! ### Two-Dimensional Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Two-dimensional positive convergence witness**: on $\mathbb{R}^2$ (`Fin 2`) with coordinate
slices $x_0 = 1$ and $x_1 = 2$, single-cycle swap permutation `Equiv.swap 0 1`, starting index
`0`, and initialization $\tilde{x} = x_0 = (1, 1)$, every hypothesis of `tendsto_cyclicKLIter`
and `isMinOn_cyclicKLIter_limit` holds, the single-step projections are $(u_0, u_1) \mapsto
(1, u_1)$ and $(u_0, u_1) \mapsto (u_0, 2)$, the cyclic iterates equal $(1, 1)$ at $l = 0, 1$ and
$(1, 2)$ for all $l \ge 2$, and the sequence converges to the unique feasible minimizer $(1, 2)$. -/
private theorem cyclicKLIter_fin2_coord_witness :
    let μ : Fin 2 → Type := fun _ ↦ Fin 1
    let A : ∀ k : Fin 2, Matrix (μ k) (Fin 2) ℝ :=
      ![Matrix.of fun _ ↦ ![1, 0], Matrix.of fun _ ↦ ![0, 1]]
    let b : ∀ k : Fin 2, μ k → ℝ := ![![1], ![2]]
    let p : Fin 2 → Fin 2 := Equiv.swap 0 1
    let x₀ : Fin 2 → ℝ := ![1, 1]
    IsSingleCycle p ∧
      (nonnegOrthant (Fin 2) ∩ ⋂ k, affineSlice (A k) (b k)).Nonempty ∧
      (∀ k, ∀ u ∈ posOrthant (Fin 2), ∃ y, IsKLProjection (A k) (b k) u y) ∧
      x₀ ∈ posOrthant (Fin 2) ∧
      ((fun r ↦ Real.log (x₀ r / x₀ r)) ∈ ⨆ k : Fin 2, LinearMap.range (A k)ᵀ.mulVecLin) ∧
      (∀ u ∈ posOrthant (Fin 2),
        klProjection (A 0) (b 0) u = ![1, u 1] ∧ klProjection (A 1) (b 1) u = ![u 0, 2]) ∧
      cyclicKLIter A b p 0 x₀ 0 = ![1, 1] ∧
      cyclicKLIter A b p 0 x₀ 1 = ![1, 1] ∧
      (∀ l ≥ 2, cyclicKLIter A b p 0 x₀ l = ![1, 2]) ∧
      nonnegOrthant (Fin 2) ∩ (⋂ k, affineSlice (A k) (b k)) = {![1, 2]} ∧
      Tendsto (cyclicKLIter A b p 0 x₀) atTop (𝓝 ![1, 2]) ∧
      IsMinOn (fun x ↦ vecKL x x₀)
        (nonnegOrthant (Fin 2) ∩ ⋂ k, affineSlice (A k) (b k)) ![1, 2] ∧
      ∀ z ∈ nonnegOrthant (Fin 2) ∩ ⋂ k, affineSlice (A k) (b k),
        z ≠ ![1, 2] → vecKL ![1, 2] x₀ < vecKL z x₀ := by
  intro μ A b p x₀
  have hp : IsSingleCycle p := by
    rw [isSingleCycle_iff_period_at (0 : Fin 2)]
    refine ⟨fun k hk0 hk2 ↦ ?_, ?_⟩
    · rw [Fintype.card_fin] at hk2
      have hk1 : k = 1 := by omega
      subst hk1
      decide
    · rw [Fintype.card_fin]
      decide
  have hx12_pos : (![1, 2] : Fin 2 → ℝ) ∈ posOrthant (Fin 2) := by
    rw [mem_posOrthant]
    intro i; fin_cases i <;> norm_num
  have hx12_aff : (![1, 2] : Fin 2 → ℝ) ∈ ⋂ k, affineSlice (A k) (b k) := by
    rw [mem_iInter]
    intro k
    rw [mem_affineSlice_iff]
    fin_cases k <;>
      · ext m; fin_cases m
        simp [A, b, mulVec, dotProduct, Fin.sum_univ_two]
  have hfeas : (nonnegOrthant (Fin 2) ∩ ⋂ k, affineSlice (A k) (b k)).Nonempty :=
    ⟨![1, 2], posOrthant_subset_nonnegOrthant hx12_pos, hx12_aff⟩
  have hproj0 : ∀ u ∈ posOrthant (Fin 2), IsKLProjection (A 0) (b 0) u ![1, u 1] := by
    intro u hu
    rw [isKLProjection_iff_mem_range_transpose hu]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_posOrthant]
      intro i
      fin_cases i
      · norm_num
      · exact mem_posOrthant.mp hu 1
    · rw [mem_affineSlice_iff]
      ext m; fin_cases m
      simp [A, b, mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨![Real.log (1 / u 0)], ?_⟩
      ext i
      have hu1 : 0 < u 1 := mem_posOrthant.mp hu 1
      fin_cases i
      · simp [A, mulVec, dotProduct, Function.swap]
      · simp [A, mulVec, dotProduct, Function.swap, div_self hu1.ne']
  have hproj1 : ∀ u ∈ posOrthant (Fin 2), IsKLProjection (A 1) (b 1) u ![u 0, 2] := by
    intro u hu
    rw [isKLProjection_iff_mem_range_transpose hu]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_posOrthant]
      intro i
      fin_cases i
      · exact mem_posOrthant.mp hu 0
      · norm_num
    · rw [mem_affineSlice_iff]
      ext m; fin_cases m
      simp [A, b, mulVec, dotProduct, Fin.sum_univ_two]
    · refine ⟨![Real.log (2 / u 1)], ?_⟩
      ext i
      have hu0 : 0 < u 0 := mem_posOrthant.mp hu 0
      fin_cases i
      · simp [A, mulVec, dotProduct, Function.swap, div_self hu0.ne']
      · simp [A, mulVec, dotProduct, Function.swap]
  have hproj : ∀ k, ∀ u ∈ posOrthant (Fin 2), ∃ y, IsKLProjection (A k) (b k) u y := by
    intro k u hu
    fin_cases k
    · exact ⟨![1, u 1], hproj0 u hu⟩
    · exact ⟨![u 0, 2], hproj1 u hu⟩
  have hx₀_pos : x₀ ∈ posOrthant (Fin 2) := by
    rw [mem_posOrthant]
    intro i; fin_cases i <;> norm_num [x₀]
  have hgrad : (fun r ↦ Real.log (x₀ r / x₀ r)) ∈
      ⨆ k : Fin 2, LinearMap.range (A k)ᵀ.mulVecLin := by
    have hzero : (fun r ↦ Real.log (x₀ r / x₀ r)) = 0 := by
      ext r
      rw [div_self (mem_posOrthant.mp hx₀_pos r).ne', Real.log_one, Pi.zero_apply]
    rw [hzero]
    exact Submodule.zero_mem _
  have hklProj : ∀ u ∈ posOrthant (Fin 2),
      klProjection (A 0) (b 0) u = ![1, u 1] ∧ klProjection (A 1) (b 1) u = ![u 0, 2] :=
    fun u hu ↦ ⟨klProjection_eq hu (hproj0 u hu), klProjection_eq hu (hproj1 u hu)⟩
  have hiter0 : cyclicKLIter A b p 0 x₀ 0 = ![1, 1] := rfl
  have hiter1 : cyclicKLIter A b p 0 x₀ 1 = ![1, 1] := by
    rw [cyclicKLIter_succ, Function.iterate_zero_apply, hiter0, (hklProj x₀ hx₀_pos).1]
    ext i; fin_cases i <;> rfl
  have hiter2 : cyclicKLIter A b p 0 x₀ 2 = ![1, 2] := by
    rw [cyclicKLIter_succ, Function.iterate_one, hiter1]
    have hp0 : p 0 = 1 := by decide
    rw [hp0, (hklProj x₀ hx₀_pos).2]
    ext i; fin_cases i <;> rfl
  have hiter_ge2 : ∀ l ≥ 2, cyclicKLIter A b p 0 x₀ l = ![1, 2] := by
    intro l hl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    induction d with
    | zero => exact hiter2
    | succ d ih =>
      have hd : 2 ≤ 2 + d := Nat.le_add_right 2 d
      rw [← Nat.add_assoc, cyclicKLIter_succ, ih hd]
      rcases Fin.exists_fin_two.mp ⟨(p^[2 + d]) 0, rfl⟩ with hk | hk
      · rw [hk, (hklProj ![1, 2] hx12_pos).1]
        ext i; fin_cases i <;> rfl
      · rw [hk, (hklProj ![1, 2] hx12_pos).2]
        ext i; fin_cases i <;> rfl
  have hset_eq : nonnegOrthant (Fin 2) ∩ (⋂ k, affineSlice (A k) (b k)) = {![1, 2]} := by
    ext z
    simp only [mem_inter_iff, mem_iInter, mem_singleton_iff]
    constructor
    · rintro ⟨_, haff⟩
      have h0 := congrFun (mem_affineSlice_iff.mp (haff 0)) 0
      have h1 := congrFun (mem_affineSlice_iff.mp (haff 1)) 0
      simp only [A, b, cons_val_zero, cons_val_one, of_apply, mulVec, dotProduct,
        Fin.sum_univ_two, Fin.isValue, one_mul, zero_mul, add_zero,
        zero_add] at h0 h1
      ext i
      fin_cases i
      · exact h0
      · exact h1
    · rintro rfl
      exact ⟨posOrthant_subset_nonnegOrthant hx12_pos, mem_iInter.mp hx12_aff⟩
  have htend : Tendsto (cyclicKLIter A b p 0 x₀) atTop (𝓝 ![1, 2]) :=
    tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨2, fun l hl ↦ (hiter_ge2 l hl).symm⟩)
  have hopt := isMinOn_cyclicKLIter_limit_self hproj hx₀_pos
    ⟨posOrthant_subset_nonnegOrthant hx12_pos, hx12_aff⟩ htend
  exact ⟨hp, hfeas, hproj, hx₀_pos, hgrad, hklProj, hiter0, hiter1, hiter_ge2, hset_eq,
    htend, hopt.1, hopt.2⟩

/-- **Two-dimensional sharpness counterexample for dual-range initialization**: on $\mathbb{R}^2$
(`Fin 2`) with a single constraint $x_0 + x_1 = 2$ (`κ = Fin 1`), anchor $\tilde{x} = (1, 1)$, and
initialization $x_0 = (1, 3)$, the dual-range hypothesis
$(r \mapsto \log(x_0(r) / \tilde{x}_r)) \in \mathrm{range}(A^\top)$ fails, all hypotheses of
`tendsto_cyclicKLIter` hold, every iterate for $l \ge 1$ equals $x^* = (1/2, 3/2)$, and
$0 = \mathrm{KL}((1, 1) \mid (1, 1)) < \frac{1}{2}\log(27/16) = \mathrm{KL}(x^* \mid \tilde{x})$,
so $x^*$ fails to minimize $z \mapsto \mathrm{KL}(z \mid \tilde{x})$ on the feasible slice. -/
private theorem cyclicKLIter_fin2_hyperplane_counterexample :
    let μ : Fin 1 → Type := fun _ ↦ Fin 1
    let A : ∀ k : Fin 1, Matrix (μ k) (Fin 2) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let b : ∀ k : Fin 1, μ k → ℝ := fun _ _ ↦ 2
    let p : Fin 1 → Fin 1 := id
    let xTilde : Fin 2 → ℝ := ![1, 1]
    let x₀ : Fin 2 → ℝ := ![1, 3]
    let xStar : Fin 2 → ℝ := ![1 / 2, 3 / 2]
    ((fun r ↦ Real.log (x₀ r / xTilde r)) ∉
      ⨆ k : Fin 1, LinearMap.range (A k)ᵀ.mulVecLin) ∧
      IsSingleCycle p ∧
      (nonnegOrthant (Fin 2) ∩ ⋂ k, affineSlice (A k) (b k)).Nonempty ∧
      (∀ k, ∀ u ∈ posOrthant (Fin 2), ∃ y, IsKLProjection (A k) (b k) u y) ∧
      x₀ ∈ posOrthant (Fin 2) ∧
      xTilde ∈ posOrthant (Fin 2) ∧
      xStar ∈ posOrthant (Fin 2) ∩ (⋂ k, affineSlice (A k) (b k)) ∧
      (∀ l ≥ 1, cyclicKLIter A b p 0 x₀ l = xStar) ∧
      Tendsto (cyclicKLIter A b p 0 x₀) atTop (𝓝 xStar) ∧
      xTilde ∈ nonnegOrthant (Fin 2) ∩ (⋂ k, affineSlice (A k) (b k)) ∧
      vecKL xTilde xTilde = 0 ∧
      vecKL xStar xTilde = (1 / 2 : ℝ) * Real.log (27 / 16) ∧
      vecKL xTilde xTilde < vecKL xStar xTilde ∧
      ¬ IsMinOn (fun x ↦ vecKL x xTilde)
        (nonnegOrthant (Fin 2) ∩ ⋂ k, affineSlice (A k) (b k)) xStar := by
  intro μ A b p xTilde x₀ xStar
  have hnot_range : (fun r ↦ Real.log (x₀ r / xTilde r)) ∉
      ⨆ k : Fin 1, LinearMap.range (A k)ᵀ.mulVecLin := by
    have hiSup_eq : (⨆ k : Fin 1, LinearMap.range (A k)ᵀ.mulVecLin) =
        LinearMap.range (A 0)ᵀ.mulVecLin := by
      refine le_antisymm (iSup_le fun k ↦ ?_)
        (le_iSup (fun k : Fin 1 ↦ LinearMap.range (A k)ᵀ.mulVecLin) 0)
      fin_cases k
      exact le_rfl
    rw [hiSup_eq]
    rintro ⟨u, hu⟩
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    simp only [A, x₀, xTilde, mulVecLin_apply, mulVec_transpose, vecMul, dotProduct,
      of_apply, mul_one, cons_val_zero, cons_val_one, Fin.isValue,
      div_one, Real.log_one] at h0 h1
    have hlog3 : Real.log 3 = 0 := h1.symm.trans h0
    exact (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne' hlog3
  have hp : IsSingleCycle p := by
    refine ⟨Function.bijective_id, fun i j ↦ ⟨0, ?_⟩⟩
    fin_cases i; fin_cases j; rfl
  have hxTilde_pos : xTilde ∈ posOrthant (Fin 2) := by
    rw [mem_posOrthant]
    intro i; fin_cases i <;> norm_num [xTilde]
  have hxTilde_aff : xTilde ∈ ⋂ k, affineSlice (A k) (b k) := by
    rw [mem_iInter]
    intro k; fin_cases k
    rw [mem_affineSlice_iff]
    ext m; fin_cases m
    norm_num [A, b, xTilde, mulVec, dotProduct, Fin.sum_univ_two]
  have hfeas : (nonnegOrthant (Fin 2) ∩ ⋂ k, affineSlice (A k) (b k)).Nonempty :=
    ⟨xTilde, posOrthant_subset_nonnegOrthant hxTilde_pos, hxTilde_aff⟩
  have hproj : ∀ k, ∀ u ∈ posOrthant (Fin 2), ∃ y, IsKLProjection (A k) (b k) u y :=
    fun k _ hu ↦ exists_isKLProjection hu ⟨xTilde, hxTilde_pos, mem_iInter.mp hxTilde_aff k⟩
  have hx₀_pos : x₀ ∈ posOrthant (Fin 2) := by
    rw [mem_posOrthant]
    intro i; fin_cases i <;> norm_num [x₀]
  have hxStar_pos : xStar ∈ posOrthant (Fin 2) := by
    rw [mem_posOrthant]
    intro i; fin_cases i <;> norm_num [xStar]
  have hxStar_aff : xStar ∈ ⋂ k, affineSlice (A k) (b k) := by
    rw [mem_iInter]
    intro k; fin_cases k
    rw [mem_affineSlice_iff]
    ext m; fin_cases m
    norm_num [A, b, xStar, mulVec, dotProduct, Fin.sum_univ_two]
  have hproj_step1 : IsKLProjection (A 0) (b 0) x₀ xStar := by
    rw [isKLProjection_iff_mem_range_transpose hx₀_pos]
    refine ⟨⟨hxStar_pos, mem_iInter.mp hxStar_aff 0⟩, ⟨![Real.log (1 / 2)], ?_⟩⟩
    ext i
    fin_cases i
    · simp [A, xStar, x₀, mulVec, dotProduct, Function.swap]
    · have h32 : (3 / 2 : ℝ) / 3 = 1 / 2 := by norm_num
      simp [A, xStar, x₀, mulVec, dotProduct, Function.swap, h32]
  have hproj_fix : IsKLProjection (A 0) (b 0) xStar xStar := by
    rw [isKLProjection_iff_mem_range_transpose hxStar_pos]
    refine ⟨⟨hxStar_pos, mem_iInter.mp hxStar_aff 0⟩, ⟨0, ?_⟩⟩
    ext i
    have hi : 0 < xStar i := mem_posOrthant.mp hxStar_pos i
    simp [div_self hi.ne']
  have hiter_ge1 : ∀ l ≥ 1, cyclicKLIter A b p 0 x₀ l = xStar := by
    intro l hl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    induction d with
    | zero =>
      rw [Nat.add_zero, cyclicKLIter_succ, Function.iterate_zero_apply, cyclicKLIter_zero]
      exact klProjection_eq hx₀_pos hproj_step1
    | succ d ih =>
      have hd : 1 ≤ 1 + d := Nat.le_add_right 1 d
      rw [← Nat.add_assoc, cyclicKLIter_succ, ih hd]
      have hp_id : (p^[1 + d]) 0 = 0 := by simp [p]
      rw [hp_id]
      exact klProjection_eq hxStar_pos hproj_fix
  have htend : Tendsto (cyclicKLIter A b p 0 x₀) atTop (𝓝 xStar) :=
    tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨1, fun l hl ↦ (hiter_ge1 l hl).symm⟩)
  have hxTilde_feas : xTilde ∈ nonnegOrthant (Fin 2) ∩ ⋂ k, affineSlice (A k) (b k) :=
    ⟨posOrthant_subset_nonnegOrthant hxTilde_pos, hxTilde_aff⟩
  have hkl_self : vecKL xTilde xTilde = 0 := vecKL_self hxTilde_feas.1
  have hkl_xStar : vecKL xStar xTilde = (1 / 2 : ℝ) * Real.log (27 / 16) := by
    rw [vecKL_eq_sum_log_sub_add (posOrthant_subset_nonnegOrthant hxStar_pos) hxTilde_pos,
      Fin.sum_univ_two]
    simp only [xStar, xTilde, cons_val_zero, cons_val_one, Fin.isValue, div_one]
    have hpow : (3 : ℝ) * Real.log (3 / 2) = Real.log ((3 / 2 : ℝ) ^ 3) := by
      simp [Real.log_pow]
    have hmul : Real.log (1 / 2 : ℝ) + Real.log ((3 / 2 : ℝ) ^ 3) =
        Real.log ((1 / 2 : ℝ) * (3 / 2 : ℝ) ^ 3) :=
      (Real.log_mul (by norm_num) (by positivity)).symm
    have hnum : (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ 3 = 27 / 16 := by norm_num
    linarith [hpow, hmul, congrArg Real.log hnum]
  have hkl_lt : vecKL xTilde xTilde < vecKL xStar xTilde := by
    rw [hkl_self, hkl_xStar]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hnot_min : ¬ IsMinOn (fun x ↦ vecKL x xTilde)
      (nonnegOrthant (Fin 2) ∩ ⋂ k, affineSlice (A k) (b k)) xStar := by
    intro hmin
    exact hkl_lt.not_ge (isMinOn_iff.mp hmin xTilde hxTilde_feas)
  exact ⟨hnot_range, hp, hfeas, hproj, hx₀_pos, hxTilde_pos, ⟨hxStar_pos, hxStar_aff⟩,
    hiter_ge1, htend, hxTilde_feas, hkl_self, hkl_xStar, hkl_lt, hnot_min⟩

end Witnesses

end PaperLib.Optimization.BregmanProjection
