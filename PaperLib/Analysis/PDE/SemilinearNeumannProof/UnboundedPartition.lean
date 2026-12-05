module

public import PaperLib.Analysis.ParabolicEllipticSchauder.CutoffExtension

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.Basic

/-!
# Unbounded-Domain Neumann-Flat Partition of Unity and Locally Finite Sums

Generalizes the bounded-domain partition of unity (`NeumannPartition`) and cutoff extension
(`CutoffExtension`) to arbitrary (possibly unbounded, possibly boundaryless) open domains
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$) equipped with uniform straightened boundary charts:

1. `tsumScaledLatticeBump` and `tsumScaledLatticeBump_bounds`: locally finite sums of scaled
   lattice bumps over arbitrary (possibly infinite) index sets $S \subseteq \mathbb{Z}^n$,
   inheriting the exact $S$-independent $C^\infty$ and $C^{2,\delta}$ bounds of
   `sum_scaledLatticeBump_bounds`.
2. `UnboundedNeumannPartition` and `exists_unboundedNeumannPartition`: scale-$r$ Neumann-flat
   partition of unity with possibly infinite (or empty) boundary index set
   `bdryIdx : Set (Fin n → ℤ)`, dependent boundary centers/charts/cutoffs, uniform $C^{2,\delta}$
   bounds on both $\eta$ and $\zeta$, interior separation `eta0_eq_zero_of_dist_bdry_lt`, and
   uniform $r$-independent ball-overlap `overlap_ball`.
3. `tsumSupportedBCF`, `tsumSupportedHolder`, and `tsumSupportedParabolicC2`: locally finite
   `tsum` constructors for families of slab functions supported in `tsupport (P.zeta j hj)`, with
   uniform `P.overlapPair`-only norm bounds (free of any finite-cardinality factor) and local
   finite-sum reduction on `ball x r`. -/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Finset TauCeti ParabolicSpaceTime
  ParabolicC2HolderSpace
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Laplacian
  BoundedContinuousFunction

open TauCeti.PDE

namespace PaperLib.PDE

private local instance instNormedGradU (n : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance instNormedSpaceGradU (n : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := inferInstance

private local instance instNormedHessU (n : ℕ) :
    NormedAddCommGroup
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

private local instance instNormedSpaceHessU (n : ℕ) :
    NormedSpace ℝ
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
  inferInstance

/-! ### 1. Locally Finite Scaled Lattice Bump Sums -/

section TsumLattice

variable {n : ℕ}

/-- Locally finite sum of scaled lattice bumps over an arbitrary index set `S ⊆ ℤ^n`. -/
def tsumScaledLatticeBump (h : ℝ) (S : Set (Fin n → ℤ)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑' j : Fin n → ℤ, @ite _ (j ∈ S) (Classical.dec _) (scaledLatticeBump h j x) 0

private lemma tsumScaledLatticeBump_eq_sum_ball {h : ℝ} (hh : 0 < h)
    (S : Set (Fin n → ℤ)) (x₀ y : EuclideanSpace ℝ (Fin n)) (hy : ‖y - x₀‖ ≤ h) :
    tsumScaledLatticeBump h S y =
      ∑ j ∈ @Finset.filter _ (· ∈ S) (Classical.decPred _) (latticeCube n h 3 x₀),
        scaledLatticeBump h j y := by
  classical
  set F : Finset (Fin n → ℤ) :=
    @Finset.filter _ (· ∈ S) (Classical.decPred _) (latticeCube n h 3 x₀)
  have hzero : ∀ j ∉ F,
      (@ite _ (j ∈ S) (Classical.dec _) (scaledLatticeBump h j y) 0) = 0 := fun j hj ↦ by
    by_cases hjS : j ∈ S
    · have hjc : j ∉ latticeCube n h 3 x₀ := fun hmem ↦
        hj ((@Finset.mem_filter _ (· ∈ S) (Classical.decPred _) _ j).mpr ⟨hmem, hjS⟩)
      simp only [hjS, ↓reduceIte]
      exact scaledLatticeBump_eq_zero_of_not_mem_latticeCube hh hy le_rfl hjc
    · simp only [hjS, ↓reduceIte]
  rw [tsumScaledLatticeBump, tsum_eq_sum hzero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjS : j ∈ S := ((@Finset.mem_filter _ (· ∈ S) (Classical.decPred _) _ j).mp hj).2
  simp only [hjS, ↓reduceIte]

theorem tsumScaledLatticeBump_eventuallyEq_sum {h : ℝ} (hh : 0 < h)
    (S : Set (Fin n → ℤ)) (x₀ : EuclideanSpace ℝ (Fin n)) :
    tsumScaledLatticeBump h S =ᶠ[𝓝 x₀]
      fun y ↦ ∑ j ∈ @Finset.filter _ (· ∈ S) (Classical.decPred _) (latticeCube n h 3 x₀),
        scaledLatticeBump h j y := by
  filter_upwards [ball_mem_nhds x₀ hh] with y hy
  rw [mem_ball, dist_eq_norm] at hy
  exact tsumScaledLatticeBump_eq_sum_ball hh S x₀ y hy.le

/-- Any locally finite sum of scaled lattice bumps over an arbitrary (possibly infinite) set
`S ⊆ ℤ^n` inherits the exact `S`-independent `C^∞` and `C^{2,δ}` bounds of finite sums. -/
theorem tsumScaledLatticeBump_bounds {δ h : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hh : 0 < h)
    (S : Set (Fin n → ℤ)) :
    let g := tsumScaledLatticeBump h S
    ContDiff ℝ ∞ g ∧
    (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧
    (∀ x, ‖fderiv ℝ g x‖ ≤ (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2) ∧
    (∀ a b, |g a - g b| ≤ 2 * (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ δ * ‖a - b‖ ^ δ) ∧
    (∀ a b, ‖fderiv ℝ (fderiv ℝ g) a - fderiv ℝ (fderiv ℝ g) b‖ ≤
      2 * ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2) * h⁻¹ ^ δ * ‖a - b‖ ^ δ) := by
  intro g
  have hB_nn : 0 ≤ latticeBumpConst n := by linarith [one_le_latticeBumpConst n]
  have hcd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    let F := @Finset.filter _ (· ∈ S) (Classical.decPred _) (latticeCube n h 3 x₀)
    have hfin := (sum_scaledLatticeBump_bounds hδ₀ hδ₁ hh F).1.contDiffAt (x := x₀)
    exact hfin.congr_of_eventuallyEq (tsumScaledLatticeBump_eventuallyEq_sum hh S x₀)
  have hnn : ∀ x, 0 ≤ g x := fun x ↦ by
    dsimp only [g]
    rw [tsumScaledLatticeBump_eq_sum_ball hh S x x (by simp [hh.le])]
    exact (sum_scaledLatticeBump_bounds hδ₀ hδ₁ hh _).2.1 x
  have hle1 : ∀ x, g x ≤ 1 := fun x ↦ by
    dsimp only [g]
    rw [tsumScaledLatticeBump_eq_sum_ball hh S x x (by simp [hh.le])]
    exact (sum_scaledLatticeBump_bounds hδ₀ hδ₁ hh _).2.2.1 x
  have hD1 : ∀ x, ‖fderiv ℝ g x‖ ≤ (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ := fun x ↦ by
    have hev := tsumScaledLatticeBump_eventuallyEq_sum hh S x
    rw [hev.fderiv_eq]
    exact (sum_scaledLatticeBump_bounds hδ₀ hδ₁ hh _).2.2.2.1 x
  have hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2 :=
    fun x ↦ by
      have hev := tsumScaledLatticeBump_eventuallyEq_sum hh S x
      have hfd_ev : fderiv ℝ g =ᶠ[𝓝 x]
          fderiv ℝ (fun y ↦ ∑ j ∈ @Finset.filter _ (· ∈ S) (Classical.decPred _)
            (latticeCube n h 3 x), scaledLatticeBump h j y) := by
        filter_upwards [hev.eventuallyEq_nhds] with y hy
        exact hy.fderiv_eq
      rw [hfd_ev.fderiv_eq]
      exact (sum_scaledLatticeBump_bounds hδ₀ hδ₁ hh _).2.2.2.2.1 x
  have hH0 : ∀ a b, |g a - g b| ≤
      2 * (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ δ * ‖a - b‖ ^ δ := fun a b ↦ by
    have hlip : |g a - g b| ≤ ((7 : ℝ) ^ n * latticeBumpConst n) * h⁻¹ * ‖a - b‖ := by
      have hd : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin n))), DifferentiableAt ℝ g x :=
        fun x _ ↦ hcd.differentiable (by simp) x
      simpa [Real.norm_eq_abs, mul_assoc] using
        convex_univ.norm_image_sub_le_of_norm_fderiv_le hd (fun x _ ↦ hD1 x) (mem_univ b)
          (mem_univ a)
    have hsup : |g a - g b| ≤ 2 * ((7 : ℝ) ^ n * latticeBumpConst n) := by
      have h1 : (1 : ℝ) ≤ (7 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hB1 := one_le_latticeBumpConst n
      have hprod : (1 : ℝ) ≤ (7 : ℝ) ^ n * latticeBumpConst n := by nlinarith
      rw [abs_le]
      constructor <;> linarith [hnn a, hle1 a, hnn b, hle1 b]
    have hres := rpow_interp_bound hδ₀ hδ₁ hh (by positivity) (norm_nonneg _) hlip hsup
    linarith
  have hH2 : ∀ a b, ‖fderiv ℝ (fderiv ℝ g) a - fderiv ℝ (fderiv ℝ g) b‖ ≤
      2 * ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2) * h⁻¹ ^ δ * ‖a - b‖ ^ δ := fun a b ↦ by
    rcases lt_or_ge ‖b - a‖ h with hlt | hge
    · let F := @Finset.filter _ (· ∈ S) (Classical.decPred _) (latticeCube n h 3 a)
      let gF := fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ F, scaledLatticeBump h j y
      have hball : ∀ y ∈ ball a h, g y = gF y := fun y hy ↦ by
        rw [mem_ball, dist_eq_norm] at hy
        exact tsumScaledLatticeBump_eq_sum_ball hh S a y hy.le
      have hev_a : g =ᶠ[𝓝 a] gF :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball a h, ball_mem_nhds a hh, hball⟩
      have hev_b : g =ᶠ[𝓝 b] gF :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨ball a h, isOpen_ball.mem_nhds (by rwa [mem_ball, dist_eq_norm]), hball⟩
      have hfd2_eq : ∀ z, g =ᶠ[𝓝 z] gF →
          fderiv ℝ (fderiv ℝ g) z = fderiv ℝ (fderiv ℝ gF) z := fun z hev ↦ by
        have h1 : fderiv ℝ g =ᶠ[𝓝 z] fderiv ℝ gF := by
          filter_upwards [hev.eventuallyEq_nhds] with y hy; exact hy.fderiv_eq
        exact h1.fderiv_eq
      rw [hfd2_eq a hev_a, hfd2_eq b hev_b]
      exact (sum_scaledLatticeBump_bounds hδ₀ hδ₁ hh F).2.2.2.2.2.2 a b
    · have hab : h ≤ ‖a - b‖ := by rwa [norm_sub_rev]
      have hdiv : 1 ≤ ‖a - b‖ / h := (one_le_div hh).mpr hab
      have hpow : 1 ≤ h⁻¹ ^ δ * ‖a - b‖ ^ δ := by
        have h1 : 1 ≤ (‖a - b‖ / h) ^ δ := Real.one_le_rpow hdiv hδ₀.le
        rw [div_eq_mul_inv, Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr hh.le), mul_comm] at h1
        exact h1
      have hsup : ‖fderiv ℝ (fderiv ℝ g) a - fderiv ℝ (fderiv ℝ g) b‖ ≤
          2 * ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2) :=
        (norm_sub_le _ _).trans (by linarith [hD2 a, hD2 b])
      calc ‖fderiv ℝ (fderiv ℝ g) a - fderiv ℝ (fderiv ℝ g) b‖
          ≤ 2 * ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2) * 1 := by linarith
        _ ≤ 2 * ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2) * (h⁻¹ ^ δ * ‖a - b‖ ^ δ) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = 2 * ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2) * h⁻¹ ^ δ * ‖a - b‖ ^ δ := by ring
  exact ⟨hcd, hnn, hle1, hD1, hD2, hH0, hH2⟩

private lemma isPreconnected_subset_open_of_disjoint_frontier_u {E : Type*} [TopologicalSpace E]
    {U S : Set E} (hU : IsOpen U) (hS : IsPreconnected S)
    (hmeet : (S ∩ closure U).Nonempty) (hdisj : Disjoint S (frontier U)) :
    S ⊆ U := by
  obtain ⟨x₀, hx₀S, hx₀cl⟩ := hmeet
  have hx₀U : x₀ ∈ U := by
    by_contra hnot
    exact hdisj.le_bot ⟨hx₀S, ⟨hx₀cl, by rwa [hU.interior_eq]⟩⟩
  have hcov : S ⊆ U ∪ (closure U)ᶜ := by
    intro x hx
    by_cases hmem : x ∈ U
    · exact Or.inl hmem
    · refine Or.inr fun hcl ↦ hdisj.le_bot ⟨hx, ⟨hcl, by rwa [hU.interior_eq]⟩⟩
  exact hS.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
    (Set.disjoint_iff.mpr fun x ⟨hxU, hxcompl⟩ ↦ hxcompl (subset_closure hxU))
    hcov ⟨x₀, hx₀S, hx₀U⟩

end TsumLattice

/-! ### 2. Unbounded Neumann-Flat Partition of Unity -/

section UnboundedPartitionPackage

variable {n : ℕ}

/-- A scale-$r$ Neumann-flat partition of unity on an arbitrary (possibly unbounded, possibly
boundaryless) open domain $D \subseteq \mathbb{R}^n$, with locally finite boundary index set
`bdryIdx : Set (Fin n → ℤ)` and uniform $r$-independent ball overlap `overlap_ball`. -/
structure UnboundedNeumannPartition (δ : ℝ) (D : GaussGreenBundle n)
    (ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ) where
  /-- Index set $J_{\mathrm{bdry}} \subseteq \mathbb{Z}^n$ of active boundary charts. -/
  bdryIdx : Set (Fin n → ℤ)
  /-- Boundary basepoint $z_j \in \partial\Omega$ for each $j \in J_{\mathrm{bdry}}$. -/
  center : (j : Fin n → ℤ) → j ∈ bdryIdx → EuclideanSpace ℝ (Fin n)
  /-- Straightened boundary chart $\Phi_j$ centered at `center j hj`. -/
  chart : (j : Fin n → ℤ) → (hj : j ∈ bdryIdx) →
    StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv (center j hj)
  /-- Interior partition piece $\eta_0$ supported away from $\partial\Omega$. -/
  eta0 : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Interior cutoff $\zeta_0$ equal to $1$ on $\mathrm{tsupport}(\eta_0)$ with support in
  $\Omega$. -/
  zeta0 : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Boundary partition piece $\eta_j$ associated with index $j$. -/
  eta : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Neumann-flat boundary cutoff $\zeta_j$ equal to $1$ on $\mathrm{tsupport}(\eta_j)$. -/
  zeta : (j : Fin n → ℤ) → j ∈ bdryIdx → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Uniform $r$-independent Hölder constant for $\eta_j$ (scaled by $r^{-\delta}$). -/
  etaHolderConst : ℝ
  /-- Uniform $r$-dependent $C^\delta$ constant for $\eta_0$. -/
  eta0HolderConst : ℝ
  /-- Uniform $r$-dependent $C^2$ bound for $\eta_0$ and every $\eta_j$. -/
  etaC2Const : ℝ
  /-- Uniform $r$-dependent $C^{2,\delta}$ constant for $\zeta_0$. -/
  zeta0Const : ℝ
  /-- Uniform $r$-dependent $C^{2,\delta}$ constant for every $\zeta_j$. -/
  zetaConst : ℝ
  /-- Uniform $r$-independent overlap bound for any ball of radius $r$. -/
  overlapPair : ℕ
  etaHolderConst_nonneg : 0 ≤ etaHolderConst
  eta0HolderConst_nonneg : 0 ≤ eta0HolderConst
  etaC2Const_nonneg : 0 ≤ etaC2Const
  zeta0Const_nonneg : 0 ≤ zeta0Const
  zetaConst_nonneg : 0 ≤ zetaConst
  center_mem : ∀ j hj, center j hj ∈ D.boundarySet
  contDiff_eta0 : ContDiff ℝ 2 eta0
  contDiff_zeta0 : ContDiff ℝ 2 zeta0
  contDiff_eta : ∀ j, ContDiff ℝ 2 (eta j)
  contDiff_zeta : ∀ j hj, ContDiff ℝ 2 (zeta j hj)
  eta0_nonneg : ∀ x, 0 ≤ eta0 x
  eta0_le_one : ∀ x, eta0 x ≤ 1
  zeta0_nonneg : ∀ x, 0 ≤ zeta0 x
  zeta0_le_one : ∀ x, zeta0 x ≤ 1
  eta_nonneg : ∀ j x, 0 ≤ eta j x
  eta_le_one : ∀ j x, eta j x ≤ 1
  zeta_nonneg : ∀ j hj x, 0 ≤ zeta j hj x
  zeta_le_one : ∀ j hj x, zeta j hj x ≤ 1
  sum_eta_eq_one : ∀ x ∈ closure D.interiorSet,
    eta0 x + (∑' j : Fin n → ℤ, @ite _ (j ∈ bdryIdx) (Classical.dec _) (eta j x) 0) = 1
  eta0_eq_zero_of_dist_bdry_lt : ∀ x z, z ∈ D.boundarySet → ‖x - z‖ < r / 16 → eta0 x = 0
  zeta0_eq_one_on_tsupport : ∀ x ∈ tsupport eta0, zeta0 x = 1
  tsupport_eta0_subset : tsupport eta0 ⊆ D.interiorSet
  tsupport_zeta0_subset : tsupport zeta0 ⊆ D.interiorSet
  zeta_eq_one_on_tsupport : ∀ j hj, ∀ x ∈ tsupport (eta j), zeta j hj x = 1
  tsupport_eta_inv_subset : ∀ j hj, ∀ x ∈ tsupport (eta j), ‖(chart j hj).invFun x‖ ≤ r / 2
  tsupport_zeta_inv_subset : ∀ j hj, ∀ x ∈ tsupport (zeta j hj),
    ‖(chart j hj).invFun x‖ ≤ Real.sqrt 2 * r
  tsupport_zeta_dist_center : ∀ j hj, ∀ x ∈ tsupport (zeta j hj), ‖x - center j hj‖ ≤ 3 * r
  zeta0_neumann : ∀ x ∈ D.boundarySet, ⟪gradient zeta0 x, D.outwardNormal x⟫_ℝ = 0
  zeta_neumann : ∀ j hj, ∀ x ∈ D.boundarySet,
    ⟪gradient (zeta j hj) x, D.outwardNormal x⟫_ℝ = 0
  hold_eta : ∀ j a b, |eta j a - eta j b| ≤ etaHolderConst * r⁻¹ ^ δ * ‖a - b‖ ^ δ
  hold_eta0 : ∀ a b, |eta0 a - eta0 b| ≤ eta0HolderConst * ‖a - b‖ ^ δ
  norm_fderiv_eta0 : ∀ x, ‖fderiv ℝ eta0 x‖ ≤ etaC2Const
  norm_fderiv2_eta0 : ∀ x, ‖fderiv ℝ (fderiv ℝ eta0) x‖ ≤ etaC2Const
  norm_fderiv_eta : ∀ j x, ‖fderiv ℝ (eta j) x‖ ≤ etaC2Const
  norm_fderiv2_eta : ∀ j x, ‖fderiv ℝ (fderiv ℝ (eta j)) x‖ ≤ etaC2Const
  norm_fderiv_zeta0 : ∀ x, ‖fderiv ℝ zeta0 x‖ ≤ zeta0Const
  norm_fderiv2_zeta0 : ∀ x, ‖fderiv ℝ (fderiv ℝ zeta0) x‖ ≤ zeta0Const
  hold_fderiv2_zeta0 : ∀ a b,
    ‖fderiv ℝ (fderiv ℝ zeta0) a - fderiv ℝ (fderiv ℝ zeta0) b‖ ≤ zeta0Const * ‖a - b‖ ^ δ
  norm_fderiv_zeta : ∀ j hj x, ‖fderiv ℝ (zeta j hj) x‖ ≤ zetaConst
  norm_fderiv2_zeta : ∀ j hj x, ‖fderiv ℝ (fderiv ℝ (zeta j hj)) x‖ ≤ zetaConst
  hold_fderiv2_zeta : ∀ j hj a b,
    ‖fderiv ℝ (fderiv ℝ (zeta j hj)) a - fderiv ℝ (fderiv ℝ (zeta j hj)) b‖ ≤
      zetaConst * ‖a - b‖ ^ δ
  overlap_ball : ∀ x : EuclideanSpace ℝ (Fin n),
    ∃ S : Finset (Fin n → ℤ), (∀ j ∈ S, j ∈ bdryIdx) ∧ S.card ≤ overlapPair ∧
      ∀ j (hj : j ∈ bdryIdx), ∀ y ∈ closedBall x r, y ∈ tsupport (zeta j hj) → j ∈ S

/-- Any open domain `D` in `ℝ^n` (`n ≥ 1`) with `D.boundarySet = frontier D.interiorSet` and
uniform straightened boundary charts admits a scale-$r$ `UnboundedNeumannPartition` for every
`0 < r ≤ min 1 (ρ₁ / 4)`, with `etaHolderConst` and `overlapPair` independent of `r`. -/
theorem exists_unboundedNeumannPartition (hn : 0 < n) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    {D : GaussGreenBundle n} (hopen : IsOpen D.interiorSet)
    (hbdry_eq : D.boundarySet = frontier D.interiorSet)
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv)
    (hcharts : ∀ z₀ ∈ D.boundarySet,
      Nonempty (StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)) :
    ∃ (C_eta : ℝ) (N_pair : ℕ), 0 ≤ C_eta ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 → 4 * r ≤ ρ₁ →
        ∃ P : UnboundedNeumannPartition δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv r,
          P.etaHolderConst = C_eta ∧ P.overlapPair = N_pair := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsqrt_ge : 1 ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]; exact_mod_cast hn
  let C_eta : ℝ := 2 * latticeBumpConst n * (32 * Real.sqrt n)
  let K_pair : ℕ := ⌈160 * Real.sqrt n⌉₊ + 1
  let N_pair : ℕ := (2 * K_pair + 1) ^ n
  have hC_eta_nn : 0 ≤ C_eta := by
    have := one_le_latticeBumpConst n; positivity
  refine ⟨C_eta, N_pair, hC_eta_nn, fun r hr hr₁ h4r ↦ ?_⟩
  let h : ℝ := r / (32 * Real.sqrt n)
  have hh : 0 < h := div_pos hr (by positivity)
  have hh_sqrt : h * Real.sqrt n = r / 32 := by
    dsimp only [h]; field_simp
  let pCov : (Fin n → ℤ) → Prop :=
    fun j ↦ ∃ x ∈ closure D.interiorSet, ‖x - scaledLatticeCenter h j‖ ≤ r / 32
  let pBdry : (Fin n → ℤ) → Prop :=
    fun j ↦ ∃ z ∈ D.boundarySet, ‖z - scaledLatticeCenter h j‖ ≤ r / 8
  let J_bdry : Set (Fin n → ℤ) := {j | pCov j ∧ pBdry j}
  let J_int : Set (Fin n → ℤ) := {j | pCov j ∧ ¬ pBdry j}
  let J_int_plus : Set (Fin n → ℤ) :=
    {k | ∃ j ∈ J_int, ∀ i : Fin n, |k i - j i| ≤ 1}
  let center : (j : Fin n → ℤ) → j ∈ J_bdry → EuclideanSpace ℝ (Fin n) :=
    fun _ hj ↦ Classical.choose hj.2
  have hcenter_mem : ∀ j hj, center j hj ∈ D.boundarySet :=
    fun _ hj ↦ (Classical.choose_spec hj.2).1
  have hcenter_dist : ∀ j hj, ‖center j hj - scaledLatticeCenter h j‖ ≤ r / 8 :=
    fun _ hj ↦ (Classical.choose_spec hj.2).2
  let chart : (j : Fin n → ℤ) → (hj : j ∈ J_bdry) →
      StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv (center j hj) :=
    fun j hj ↦ Classical.choice (hcharts (center j hj) (hcenter_mem j hj))
  let eta0 : EuclideanSpace ℝ (Fin n) → ℝ := tsumScaledLatticeBump h J_int
  let zeta0 : EuclideanSpace ℝ (Fin n) → ℝ := tsumScaledLatticeBump h J_int_plus
  let eta : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ := fun j x ↦ scaledLatticeBump h j x
  let zeta : (j : Fin n → ℤ) → j ∈ J_bdry → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun j hj x ↦ straightenedCutoff hn (chart j hj) r x
  obtain ⟨heta0_cd, heta0_nn, heta0_le1, heta0_D1, heta0_D2, heta0_H0, _⟩ :=
    tsumScaledLatticeBump_bounds hδ₀ hδ₁ hh J_int
  obtain ⟨hzeta0_cd, hzeta0_nn, hzeta0_le1, hzeta0_D1, hzeta0_D2, _, hzeta0_H2⟩ :=
    tsumScaledLatticeBump_bounds hδ₀ hδ₁ hh J_int_plus
  let C_eta0 : ℝ := 2 * (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ δ
  let C_etaC2 : ℝ := max ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹)
    ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2)
  let C_zeta0 : ℝ := max ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹)
    (max ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2)
      (2 * ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2) * h⁻¹ ^ δ))
  let B_rect := max (radialBumpConst (n - 1)) (radialBumpConst 1)
  let C_zeta : ℝ := 64 * B_rect ^ 2 * r⁻¹ ^ 3 * (1 + K₂_inv + K_δ_inv)
  have hB_nn : 0 ≤ latticeBumpConst n := by linarith [one_le_latticeBumpConst n]
  have hBrect_nn : 0 ≤ B_rect := by
    linarith [one_le_radialBumpConst 1, le_max_right (radialBumpConst (n - 1)) (radialBumpConst 1)]
  have hsum_eq : ∀ x ∈ closure D.interiorSet,
      eta0 x + (∑' j : Fin n → ℤ, @ite _ (j ∈ J_bdry) (Classical.dec _) (eta j x) 0) = 1 := by
    intro x hx
    classical
    let C := latticeCube n h 3 x
    have h_int : eta0 x =
        ∑ j ∈ @Finset.filter _ (· ∈ J_int) (Classical.decPred _) C, scaledLatticeBump h j x :=
      tsumScaledLatticeBump_eq_sum_ball hh J_int x x (by simp [hh.le])
    have h_bdry : (∑' j : Fin n → ℤ, @ite _ (j ∈ J_bdry) (Classical.dec _) (eta j x) 0) =
        ∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) C, scaledLatticeBump h j x :=
      tsumScaledLatticeBump_eq_sum_ball hh J_bdry x x (by simp [hh.le])
    rw [h_int, h_bdry]
    have hfilt_eq :
        (∑ j ∈ @Finset.filter _ (· ∈ J_int) (Classical.decPred _) C, scaledLatticeBump h j x) +
        (∑ j ∈ @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) C, scaledLatticeBump h j x) =
        ∑ j ∈ @Finset.filter _ pCov (Classical.decPred _) C, scaledLatticeBump h j x := by
      have h1 : @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) C =
          @Finset.filter _ pBdry (Classical.decPred _)
            (@Finset.filter _ pCov (Classical.decPred _) C) := by
        ext j; simp [J_bdry, and_assoc]
      have h2 : @Finset.filter _ (· ∈ J_int) (Classical.decPred _) C =
          @Finset.filter _ (fun j ↦ ¬ pBdry j) (Classical.decPred _)
            (@Finset.filter _ pCov (Classical.decPred _) C) := by
        ext j; simp [J_int, and_assoc]
      rw [h1, h2, add_comm]
      exact @Finset.sum_filter_add_sum_filter_not _ _ _
        (@Finset.filter _ pCov (Classical.decPred _) C) pBdry
        (Classical.decPred pBdry) (Classical.decPred _) (fun j ↦ scaledLatticeBump h j x)
    rw [hfilt_eq]
    have hout : ∀ j ∉ @Finset.filter _ pCov (Classical.decPred _) C,
        scaledLatticeBump h j x = 0 := fun j hj ↦ by
      by_contra hne
      apply hj
      refine (@Finset.mem_filter _ pCov (Classical.decPred _) C j).mpr ⟨?_, x, hx, ?_⟩
      · by_contra hnotC
        exact hne (scaledLatticeBump_eq_zero_of_not_mem_latticeCube hh (by simp [hh.le]) le_rfl
          hnotC)
      · rw [← hh_sqrt]
        exact norm_sub_center_le_of_scaledLatticeBump_ne_zero hh hne
    have hsum1 : HasSum (fun j ↦ scaledLatticeBump h j x) 1 := by
      simpa only [scaledLatticeBump_def] using hasSum_latticeBump_sub (h⁻¹ • x)
    exact (hasSum_sum_of_ne_finset_zero hout).unique hsum1
  have heta0_zero_bdry : ∀ x z, z ∈ D.boundarySet → ‖x - z‖ < r / 16 → eta0 x = 0 := by
    intro x z hz hxz
    dsimp only [eta0]
    rw [tsumScaledLatticeBump_eq_sum_ball hh J_int x x (by simp [hh.le])]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_not_bdry : ¬ pBdry j :=
      ((@Finset.mem_filter _ (· ∈ J_int) (Classical.decPred _) _ j).mp hj).2.2
    by_contra hne
    have hxc : ‖x - scaledLatticeCenter h j‖ ≤ r / 32 := by
      rw [← hh_sqrt]
      exact norm_sub_center_le_of_scaledLatticeBump_ne_zero hh hne
    have hzc : ‖z - scaledLatticeCenter h j‖ ≤ r / 8 := by
      have htri : ‖z - scaledLatticeCenter h j‖ ≤
          ‖z - x‖ + ‖x - scaledLatticeCenter h j‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - x) (x - scaledLatticeCenter h j)
      rw [norm_sub_rev z x] at htri
      linarith
    exact hj_not_bdry ⟨z, hz, hzc⟩
  have hzeta0_one : ∀ x ∈ tsupport eta0, zeta0 x = 1 := by
    have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) | zeta0 x = 1} :=
      isClosed_eq hzeta0_cd.continuous continuous_const
    refine closure_minimal (fun x hx ↦ ?_) hclosed
    change eta0 x ≠ 0 at hx
    dsimp only [eta0] at hx
    rw [tsumScaledLatticeBump_eq_sum_ball hh J_int x x (by simp [hh.le])] at hx
    obtain ⟨j₀, hj₀, hj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hj₀_int : j₀ ∈ J_int :=
      ((@Finset.mem_filter _ (· ∈ J_int) (Classical.decPred _) _ j₀).mp hj₀).2
    change zeta0 x = 1
    dsimp only [zeta0]
    rw [tsumScaledLatticeBump_eq_sum_ball hh J_int_plus x x (by simp [hh.le])]
    have hout : ∀ k ∉ @Finset.filter _ (· ∈ J_int_plus) (Classical.decPred _)
        (latticeCube n h 3 x), scaledLatticeBump h k x = 0 := fun k hk ↦ by
      by_contra hkne
      apply hk
      refine (@Finset.mem_filter _ (· ∈ J_int_plus) (Classical.decPred _) _ k).mpr ⟨?_, j₀, hj₀_int,
        fun i ↦ ?_⟩
      · by_contra hnotC
        exact hkne (scaledLatticeBump_eq_zero_of_not_mem_latticeCube hh (by simp [hh.le]) le_rfl
          hnotC)
      · rw [scaledLatticeBump_def] at hj₀_ne hkne
        rw [abs_sub_comm]
        exact abs_sub_le_one_of_latticeBump_mul_ne_zero (mul_ne_zero hj₀_ne hkne) i
    have hsum1 : HasSum (fun k ↦ scaledLatticeBump h k x) 1 := by
      simpa only [scaledLatticeBump_def] using hasSum_latticeBump_sub (h⁻¹ • x)
    exact (hasSum_sum_of_ne_finset_zero hout).unique hsum1
  have hball_int : ∀ j ∈ J_int, closedBall (scaledLatticeCenter h j) (r / 8) ⊆ D.interiorSet := by
    intro j hj
    obtain ⟨⟨x₀, hx₀, hx₀_dist⟩, hnot⟩ := hj
    refine isPreconnected_subset_open_of_disjoint_frontier_u hopen
      (convex_closedBall _ _).isPreconnected ⟨x₀, ?_, hx₀⟩ ?_
    · rw [mem_closedBall, dist_eq_norm]; linarith
    · rw [Set.disjoint_left]
      intro z hz_ball hz_fr
      rw [← hbdry_eq] at hz_fr
      rw [mem_closedBall, dist_eq_norm] at hz_ball
      exact hnot ⟨z, hz_fr, hz_ball⟩
  have htsupp_zeta0_sub : tsupport zeta0 ⊆ D.interiorSet := by
    intro x hx
    let F := @Finset.filter _ (· ∈ J_int_plus) (Classical.decPred _) (latticeCube n h 3 x)
    have hsub_ball : tsupport zeta0 ∩ ball x h ⊆ ⋃ k ∈ F, tsupport (scaledLatticeBump h k) := by
      intro y ⟨hy_ts, hy_ball⟩
      have hsub_u : tsupport (fun z ↦ ∑ k ∈ F, scaledLatticeBump h k z) ⊆
          ⋃ k ∈ F, tsupport (scaledLatticeBump h k) := by
        refine closure_minimal (fun z hz ↦ ?_)
          (isClosed_biUnion_finset fun k _ ↦ isClosed_tsupport _)
        obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
        exact Set.mem_biUnion hk (subset_tsupport _ hkne)
      have hev_y : zeta0 =ᶠ[𝓝 y] fun z ↦ ∑ k ∈ F, scaledLatticeBump h k z := by
        filter_upwards [isOpen_ball.mem_nhds hy_ball] with z hz
        rw [mem_ball, dist_eq_norm] at hz
        exact tsumScaledLatticeBump_eq_sum_ball hh J_int_plus x z hz.le
      have hy_fin : y ∈ tsupport (fun z ↦ ∑ k ∈ F, scaledLatticeBump h k z) := by
        by_contra hnot
        rw [notMem_tsupport_iff_eventuallyEq] at hnot
        exact (notMem_tsupport_iff_eventuallyEq.mpr (hev_y.trans hnot)) hy_ts
      exact hsub_u hy_fin
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp (hsub_ball ⟨hx, mem_ball_self hh⟩)
    obtain ⟨j, hj, hkj⟩ :=
      ((@Finset.mem_filter _ (· ∈ J_int_plus) (Classical.decPred _) _ k).mp hk).2
    have hxk_d : ‖x - scaledLatticeCenter h k‖ ≤ r / 32 := by
      rw [← hh_sqrt]; exact norm_sub_center_le_of_mem_tsupport_scaledLatticeBump hh hxk
    have hkc_d : ‖scaledLatticeCenter h k - scaledLatticeCenter h j‖ ≤ r / 32 := by
      rw [← hh_sqrt, scaledLatticeCenter_def, scaledLatticeCenter_def, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos hh]
      refine mul_le_mul_of_nonneg_left ?_ hh.le
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ i : Fin n, ‖(latticePoint k - latticePoint j) i‖ ^ 2
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have habs : |(k i : ℝ) - (j i : ℝ)| ≤ 1 := by
              have hi := hkj i
              rw [abs_le] at hi ⊢
              constructor <;> exact_mod_cast (by omega : _)
            rw [PiLp.sub_apply, latticePoint_apply, latticePoint_apply, Real.norm_eq_abs]
            nlinarith [abs_nonneg ((k i : ℝ) - (j i : ℝ))]
        _ = (n : ℝ) := by simp
    have hxj : x ∈ closedBall (scaledLatticeCenter h j) (r / 8) := by
      rw [mem_closedBall, dist_eq_norm]
      have htri : ‖x - scaledLatticeCenter h j‖ ≤
          ‖x - scaledLatticeCenter h k‖ + ‖scaledLatticeCenter h k - scaledLatticeCenter h j‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (x - scaledLatticeCenter h k)
            (scaledLatticeCenter h k - scaledLatticeCenter h j)
      linarith
    exact hball_int j hj hxj
  have htsupp_eta0_sub : tsupport eta0 ⊆ D.interiorSet := by
    intro x hx
    have h1 := hzeta0_one x hx
    exact htsupp_zeta0_sub (subset_tsupport _ (by change zeta0 x ≠ 0; linarith))
  have hzeta0_neum : ∀ x ∈ D.boundarySet, ⟪gradient zeta0 x, D.outwardNormal x⟫_ℝ = 0 := by
    intro x hx
    have hnot : x ∉ tsupport zeta0 := fun hmem ↦ by
      have hint := htsupp_zeta0_sub hmem
      rw [hbdry_eq] at hx
      exact hx.2 (by rwa [hopen.interior_eq])
    have hev : zeta0 =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport zeta0).isOpen_compl.mem_nhds hnot] with y hy
      by_contra hne
      exact hy (subset_tsupport _ hne)
    rw [inner_gradient_eq_fderiv, hev.fderiv_eq]
    simp
  have htsupp_eta_inv : ∀ j hj, ∀ x ∈ tsupport (eta j), ‖(chart j hj).invFun x‖ ≤ r / 2 := by
    intro j hj x hx
    have hxc : ‖x - scaledLatticeCenter h j‖ ≤ r / 32 := by
      rw [← hh_sqrt]; exact norm_sub_center_le_of_mem_tsupport_scaledLatticeBump hh hx
    have hzc : ‖center j hj - scaledLatticeCenter h j‖ ≤ r / 8 := hcenter_dist j hj
    have hxz : ‖x - center j hj‖ ≤ 5 * r / 32 := by
      have htri : ‖x - center j hj‖ ≤
          ‖x - scaledLatticeCenter h j‖ + ‖center j hj - scaledLatticeCenter h j‖ := by
        have hrew : x - center j hj =
            (x - scaledLatticeCenter h j) - (center j hj - scaledLatticeCenter h j) := by abel
        rw [hrew]; exact norm_sub_le _ _
      linarith
    have hinv := (chart j hj).lip_invFun x (center j hj)
    rw [(chart j hj).inv_center, sub_zero] at hinv
    linarith
  have hzeta_one : ∀ j hj, ∀ x ∈ tsupport (eta j), zeta j hj x = 1 := fun j hj x hx ↦
    straightenedCutoff_eq_one_of_norm_inv_le hn hr (chart j hj) (htsupp_eta_inv j hj x hx)
  have htsupp_zeta_inv : ∀ j hj, ∀ x ∈ tsupport (zeta j hj),
      ‖(chart j hj).invFun x‖ ≤ Real.sqrt 2 * r := by
    intro j hj x hx
    have hsub : tsupport (zeta j hj) ⊆ {y | ‖(chart j hj).invFun y‖ ≤ Real.sqrt 2 * r} := by
      refine closure_minimal (fun y hy ↦ ?_)
        (isClosed_le (chart j hj).contDiff_invFun.continuous.norm continuous_const)
      by_contra hgt
      have hgt' : Real.sqrt 2 * r < ‖(chart j hj).invFun y‖ :=
        not_le.mp (show ¬ ‖(chart j hj).invFun y‖ ≤ Real.sqrt 2 * r from hgt)
      exact hy (straightenedCutoff_eq_zero_of_sqrt_two_mul_le hn hr (chart j hj) hgt'.le)
    exact hsub hx
  have htsupp_zeta_dist : ∀ j hj, ∀ x ∈ tsupport (zeta j hj), ‖x - center j hj‖ ≤ 3 * r := by
    intro j hj x hx
    have hinv := htsupp_zeta_inv j hj x hx
    have hlip := (chart j hj).lip_toFun ((chart j hj).invFun x) 0
    rw [(chart j hj).right_inv, (chart j hj).map_zero, sub_zero] at hlip
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have hhold_eta : ∀ j a b, |eta j a - eta j b| ≤ C_eta * r⁻¹ ^ δ * ‖a - b‖ ^ δ := fun j a b ↦ by
    have hbase := abs_scaledLatticeBump_sub_le_rpow hδ₀ hδ₁ hh j a b
    have hh_inv : h⁻¹ = (32 * Real.sqrt n) * r⁻¹ := by
      dsimp only [h]; field_simp
    have hpow : h⁻¹ ^ δ ≤ (32 * Real.sqrt n) * r⁻¹ ^ δ := by
      rw [hh_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hr.le)]
      have hge1 : 1 ≤ 32 * Real.sqrt n := by linarith
      have hle : (32 * Real.sqrt n) ^ δ ≤ 32 * Real.sqrt n := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge1 hδ₁
      exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _)
    calc |eta j a - eta j b|
        ≤ 2 * latticeBumpConst n * h⁻¹ ^ δ * ‖a - b‖ ^ δ := hbase
      _ ≤ 2 * latticeBumpConst n * ((32 * Real.sqrt n) * r⁻¹ ^ δ) * ‖a - b‖ ^ δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ = C_eta * r⁻¹ ^ δ * ‖a - b‖ ^ δ := by dsimp only [C_eta]; ring
  have h7ge1 : (1 : ℝ) ≤ (7 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hoverlap : ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ S : Finset (Fin n → ℤ), (∀ j ∈ S, j ∈ J_bdry) ∧ S.card ≤ N_pair ∧
        ∀ j (hj : j ∈ J_bdry), ∀ y ∈ closedBall x r, y ∈ tsupport (zeta j hj) → j ∈ S := by
    intro x
    let S := @Finset.filter _ (· ∈ J_bdry) (Classical.decPred _) (latticeCube n h K_pair x)
    refine ⟨S, fun j hj ↦ ((@Finset.mem_filter _ (· ∈ J_bdry) (Classical.decPred _) _ j).mp hj).2,
      ?_, fun j hj y hy hyts ↦ ?_⟩
    · exact (@Finset.card_filter_le _ (latticeCube n h K_pair x) (· ∈ J_bdry)
        (Classical.decPred _)).trans_eq (card_latticeCube n h K_pair x)
    · refine (@Finset.mem_filter _ (· ∈ J_bdry) (Classical.decPred _) _ j).mpr ⟨?_, hj⟩
      rw [mem_closedBall, dist_eq_norm] at hy
      have hyz := htsupp_zeta_dist j hj y hyts
      have hzc := hcenter_dist j hj
      have hx_c : ‖x - scaledLatticeCenter h j‖ ≤ 5 * r := by
        have htri1 : ‖x - center j hj‖ ≤ ‖x - y‖ + ‖y - center j hj‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - center j hj)
        have htri2 : ‖x - scaledLatticeCenter h j‖ ≤
            ‖x - center j hj‖ + ‖center j hj - scaledLatticeCenter h j‖ := by
          simpa [sub_add_sub_cancel] using
            norm_add_le (x - center j hj) (center j hj - scaledLatticeCenter h j)
        rw [norm_sub_rev] at hy
        linarith
      have hK_ge : (5 * r) / h + 1 ≤ (K_pair : ℝ) := by
        have hratio : (5 * r) / h = 160 * Real.sqrt n := by
          dsimp only [h]; field_simp; ring
        rw [hratio]
        dsimp only [K_pair]
        push_cast
        linarith [Nat.le_ceil (160 * Real.sqrt n)]
      exact mem_latticeCube_of_norm_sub_le hh hx_c hK_ge
  refine ⟨{
    bdryIdx := J_bdry
    center := center
    chart := chart
    eta0 := eta0
    zeta0 := zeta0
    eta := eta
    zeta := zeta
    etaHolderConst := C_eta
    eta0HolderConst := C_eta0
    etaC2Const := C_etaC2
    zeta0Const := C_zeta0
    zetaConst := C_zeta
    overlapPair := N_pair
    etaHolderConst_nonneg := hC_eta_nn
    eta0HolderConst_nonneg := by dsimp only [C_eta0]; positivity
    etaC2Const_nonneg := le_trans (by positivity) (le_max_left _ _)
    zeta0Const_nonneg := le_trans (by positivity) (le_max_left _ _)
    zetaConst_nonneg := by dsimp only [C_zeta]; positivity
    center_mem := hcenter_mem
    contDiff_eta0 := heta0_cd.of_le (by simp)
    contDiff_zeta0 := hzeta0_cd.of_le (by simp)
    contDiff_eta := fun j ↦ (contDiff_scaledLatticeBump h j).of_le (by simp)
    contDiff_zeta := fun j hj ↦ contDiff_straightenedCutoff hn (chart j hj) r
    eta0_nonneg := heta0_nn
    eta0_le_one := heta0_le1
    zeta0_nonneg := hzeta0_nn
    zeta0_le_one := hzeta0_le1
    eta_nonneg := fun j x ↦ scaledLatticeBump_nonneg h j x
    eta_le_one := fun j x ↦ scaledLatticeBump_le_one h j x
    zeta_nonneg := fun j hj x ↦ straightenedCutoff_nonneg hn (chart j hj) r x
    zeta_le_one := fun j hj x ↦ straightenedCutoff_le_one hn (chart j hj) r x
    sum_eta_eq_one := hsum_eq
    eta0_eq_zero_of_dist_bdry_lt := heta0_zero_bdry
    zeta0_eq_one_on_tsupport := hzeta0_one
    tsupport_eta0_subset := htsupp_eta0_sub
    tsupport_zeta0_subset := htsupp_zeta0_sub
    zeta_eq_one_on_tsupport := hzeta_one
    tsupport_eta_inv_subset := htsupp_eta_inv
    tsupport_zeta_inv_subset := htsupp_zeta_inv
    tsupport_zeta_dist_center := htsupp_zeta_dist
    zeta0_neumann := hzeta0_neum
    zeta_neumann := fun j hj x hx ↦
      straightenedCutoff_neumann hn hr (by linarith) (chart j hj) hx
    hold_eta := hhold_eta
    hold_eta0 := heta0_H0
    norm_fderiv_eta0 := fun x ↦ (heta0_D1 x).trans (le_max_left _ _)
    norm_fderiv2_eta0 := fun x ↦ (heta0_D2 x).trans (le_max_right _ _)
    norm_fderiv_eta := fun j x ↦ (norm_fderiv_scaledLatticeBump_le hh j x).trans
      ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB_nn h7ge1)
        (inv_nonneg.mpr hh.le)).trans (le_max_left _ _))
    norm_fderiv2_eta := fun j x ↦ (norm_fderiv_fderiv_scaledLatticeBump_le h j x).trans
      ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB_nn h7ge1)
        (sq_nonneg h⁻¹)).trans (le_max_right _ _))
    norm_fderiv_zeta0 := fun x ↦ (hzeta0_D1 x).trans (le_max_left _ _)
    norm_fderiv2_zeta0 := fun x ↦ (hzeta0_D2 x).trans ((le_max_left _ _).trans (le_max_right _ _))
    hold_fderiv2_zeta0 := fun a b ↦ (hzeta0_H2 a b).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (Real.rpow_nonneg (norm_nonneg _) _))
    norm_fderiv_zeta := fun j hj x ↦
      (straightenedCutoff_c2_bounds hn hδ₀ hδ₁ hr hr₁ hK₂i hKδi (chart j hj)).1 x
    norm_fderiv2_zeta := fun j hj x ↦
      (straightenedCutoff_c2_bounds hn hδ₀ hδ₁ hr hr₁ hK₂i hKδi (chart j hj)).2.1 x
    hold_fderiv2_zeta := fun j hj a b ↦
      (straightenedCutoff_c2_bounds hn hδ₀ hδ₁ hr hr₁ hK₂i hKδi (chart j hj)).2.2 a b
    overlap_ball := hoverlap
  }, rfl, rfl⟩

end UnboundedPartitionPackage

/-! ### 3. Locally Finite `tsum` Constructors on Slabs -/

section LocallyFiniteSlabSums

variable {n : ℕ}

/-- Pointwise locally finite sum of a family indexed by `P.bdryIdx`. -/
def bdryTsum {δ : ℝ} {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : UnboundedNeumannPartition δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    (g : (j : Fin n → ℤ) → j ∈ P.bdryIdx → F) : F :=
  ∑' j : Fin n → ℤ, @dite _ (j ∈ P.bdryIdx) (Classical.dec _) (fun hj ↦ g j hj) (fun _ ↦ 0)

theorem bdryTsum_eq_sum_of_supp {δ : ℝ} {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (P : UnboundedNeumannPartition δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    {g : (j : Fin n → ℤ) → j ∈ P.bdryIdx → F} {S : Finset (Fin n → ℤ)}
    (_hS : ∀ j ∈ S, j ∈ P.bdryIdx)
    (hzero : ∀ j (hj : j ∈ P.bdryIdx), j ∉ S → g j hj = 0) :
    bdryTsum P g =
      ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _) (fun hj ↦ g j hj) (fun _ ↦ 0) := by
  rw [bdryTsum]
  refine tsum_eq_sum fun j hjS ↦ ?_
  by_cases hj : j ∈ P.bdryIdx
  · simp only [hj, ↓reduceDIte]
    exact hzero j hj hjS
  · simp only [hj, ↓reduceDIte]

/-- Locally finite `tsum` in `BoundedContinuousFunction` on a parabolic slab. -/
def tsumSupportedBCF {δ : ℝ} {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hr : 0 < r) (P : UnboundedNeumannPartition δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} {F : Type*} [NormedAddCommGroup F]
    (g : (j : Fin n → ℤ) → j ∈ P.bdryIdx → slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ F)
    (hsupp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → g j hj p = 0)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ j hj, ‖g j hj‖ ≤ M) :
    slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ F :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ bdryTsum P fun j hj ↦ g j hj p)
    (by
      rw [continuous_iff_continuousAt]
      intro p
      obtain ⟨S, hS, _, hScov⟩ := P.overlap_ball p.1.space
      let U : Set (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :=
        {q | q.1.space ∈ ball p.1.space r}
      have hU_open : IsOpen U :=
        isOpen_ball.preimage ((continuous_space (E := EuclideanSpace ℝ (Fin n))).comp
          continuous_subtype_val)
      have hpU : p ∈ U := mem_ball_self hr
      have hfin_cont : ∀ T : Finset (Fin n → ℤ),
          Continuous fun q : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦
            ∑ j ∈ T, @dite _ (j ∈ P.bdryIdx) (Classical.dec _) (fun hj ↦ g j hj q) (fun _ ↦ 0) :=
        fun T ↦ by
          induction T using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert a s ha ih =>
            have ha_c : Continuous fun q : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ ↦
                @dite _ (a ∈ P.bdryIdx) (Classical.dec _) (fun hj ↦ g a hj q) (fun _ ↦ 0) := by
              by_cases hj : a ∈ P.bdryIdx
              · simp only [hj, ↓reduceDIte]; exact (g a hj).continuous
              · simp only [hj, ↓reduceDIte]; exact continuous_const
            exact (ha_c.add ih).congr fun q ↦ by simp [Finset.sum_insert ha]
      refine (hfin_cont S).continuousAt.congr ?_
      filter_upwards [hU_open.mem_nhds hpU] with q hq
      symm
      exact bdryTsum_eq_sum_of_supp P hS fun j hj hjS ↦
        hsupp j hj q fun hts ↦ hjS (hScov j hj q.1.space (ball_subset_closedBall hq) hts))
    ((P.overlapPair : ℝ) * M)
    (fun p ↦ by
      obtain ⟨S, hS, hScard, hScov⟩ := P.overlap_ball p.1.space
      rw [bdryTsum_eq_sum_of_supp P hS fun j hj hjS ↦
        hsupp j hj p fun hts ↦ hjS (hScov j hj p.1.space (mem_closedBall_self hr.le) hts)]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ S, ‖@dite _ (j ∈ P.bdryIdx) (Classical.dec _)
              (fun hj ↦ g j hj p) (fun _ ↦ 0)‖
          ≤ ∑ _j ∈ S, M := Finset.sum_le_sum fun j hjS ↦ by
            have hj := hS j hjS
            simp only [hj, ↓reduceDIte]
            exact ((g j hj).norm_coe_le_norm p).trans (hbd j hj)
        _ = (S.card : ℝ) * M := by simp
        _ ≤ (P.overlapPair : ℝ) * M :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hM)

@[simp]
theorem tsumSupportedBCF_apply {δ : ℝ} {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hr : 0 < r) (P : UnboundedNeumannPartition δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} {F : Type*} [NormedAddCommGroup F]
    (g : (j : Fin n → ℤ) → j ∈ P.bdryIdx → slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ F)
    (hsupp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → g j hj p = 0)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ j hj, ‖g j hj‖ ≤ M)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    tsumSupportedBCF hr P g hsupp hM hbd p = bdryTsum P fun j hj ↦ g j hj p := by
  rw [tsumSupportedBCF]; rfl

theorem norm_tsumSupportedBCF_le {δ : ℝ} {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hr : 0 < r) (P : UnboundedNeumannPartition δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} {F : Type*} [NormedAddCommGroup F]
    (g : (j : Fin n → ℤ) → j ∈ P.bdryIdx → slab (E := EuclideanSpace ℝ (Fin n)) 0 τ →ᵇ F)
    (hsupp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → g j hj p = 0)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ j hj, ‖g j hj‖ ≤ M) :
    ‖tsumSupportedBCF hr P g hsupp hM hbd‖ ≤ (P.overlapPair : ℝ) * M := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p ↦ ?_
  rw [tsumSupportedBCF_apply]
  obtain ⟨S, hS, hScard, hScov⟩ := P.overlap_ball p.1.space
  rw [bdryTsum_eq_sum_of_supp P hS fun j hj hjS ↦
    hsupp j hj p fun hts ↦ hjS (hScov j hj p.1.space (mem_closedBall_self hr.le) hts)]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ S, ‖@dite _ (j ∈ P.bdryIdx) (Classical.dec _) (fun hj ↦ g j hj p) (fun _ ↦ 0)‖
      ≤ ∑ _j ∈ S, M := Finset.sum_le_sum fun j hjS ↦ by
        have hj := hS j hjS
        simp only [hj, ↓reduceDIte]
        exact ((g j hj).norm_coe_le_norm p).trans (hbd j hj)
    _ = (S.card : ℝ) * M := by simp
    _ ≤ (P.overlapPair : ℝ) * M :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) hM

private theorem holderWith_tsumSupportedBCF {α : ℝ≥0} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (j : Fin n → ℤ) → j ∈ P.bdryIdx →
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) F)
    (hsupp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → g j hj p = 0)
    {M_H M_sup : ℝ} (hMH : 0 ≤ M_H) (hMsup : 0 ≤ M_sup)
    (hnorm : ∀ j hj, ‖g j hj‖ ≤ M_H)
    (hbcf : ∀ j hj, ‖(g j hj).toBoundedContinuousFunction‖ ≤ M_sup) :
    HolderWith
      ⟨(P.overlapPair : ℝ) * M_H +
        2 * (P.overlapPair : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup, by positivity⟩ α
      (tsumSupportedBCF hr P (fun j hj ↦ (g j hj).toBoundedContinuousFunction)
        (fun j hj p hp ↦ by
          simpa [HolderSpace.coe_toBoundedContinuousFunction] using hsupp j hj p hp)
        hMsup hbcf : _ → _) := by
  let bcf := tsumSupportedBCF hr P (fun j hj ↦ (g j hj).toBoundedContinuousFunction)
    (fun j hj p hp ↦ by simpa [HolderSpace.coe_toBoundedContinuousFunction] using hsupp j hj p hp)
    hMsup hbcf
  have hpt : ∀ p, ‖bcf p‖ ≤ (P.overlapPair : ℝ) * M_sup := fun p ↦
    (bcf.norm_coe_le_norm p).trans (norm_tsumSupportedBCF_le hr P _ _ hMsup hbcf)
  refine holderWith_of_norm_sub_le_rpow fun p q ↦ ?_
  rcases le_or_gt (dist p q) r with hle | hgt
  · have hsp0 : ‖p.1.space - q.1.space‖ ≤ dist p q := by
      simpa [Subtype.dist_eq, dist_eq_norm] using dist_space_le p.1 q.1
    have hsp : ‖p.1.space - q.1.space‖ ≤ r := hsp0.trans hle
    obtain ⟨S, hS, hScard, hScov⟩ := P.overlap_ball p.1.space
    have hqp_mem : q.1.space ∈ closedBall p.1.space r := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]; exact hsp
    have hp_eq : bcf p = ∑ j ∈ S,
        @dite _ (j ∈ P.bdryIdx) (Classical.dec _) (fun hj ↦ g j hj p) (fun _ ↦ 0) := by
      dsimp only [bcf]
      rw [tsumSupportedBCF_apply]
      simp only [HolderSpace.toBoundedContinuousFunction_apply]
      exact bdryTsum_eq_sum_of_supp P hS fun j hj hjS ↦
        hsupp j hj p fun hts ↦ hjS (hScov j hj p.1.space (mem_closedBall_self hr.le) hts)
    have hq_eq : bcf q = ∑ j ∈ S,
        @dite _ (j ∈ P.bdryIdx) (Classical.dec _) (fun hj ↦ g j hj q) (fun _ ↦ 0) := by
      dsimp only [bcf]
      rw [tsumSupportedBCF_apply]
      simp only [HolderSpace.toBoundedContinuousFunction_apply]
      exact bdryTsum_eq_sum_of_supp P hS fun j hj hjS ↦
        hsupp j hj q fun hts ↦ hjS (hScov j hj q.1.space hqp_mem hts)
    rw [hp_eq, hq_eq, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ S,
        ‖(@dite _ (j ∈ P.bdryIdx) (Classical.dec _) (fun hj ↦ g j hj p) (fun _ ↦ 0)) -
          (@dite _ (j ∈ P.bdryIdx) (Classical.dec _) (fun hj ↦ g j hj q) (fun _ ↦ 0))‖ ≤
        M_H * dist p q ^ (α : ℝ) := fun j hjS ↦ by
      have hj := hS j hjS
      simp only [hj, ↓reduceDIte]
      have hh := (g j hj).holderWith p q
      rw [edist_dist, edist_dist, dist_eq_norm,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at hh
      have hreal : ‖g j hj p - g j hj q‖ ≤
          (nnHolderNorm α (g j hj : _ → _) : ℝ) * dist p q ^ (α : ℝ) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
      have hnn1 : (nnHolderNorm α (g j hj : _ → _) : ℝ) ≤ ‖g j hj‖ := by
        simpa only [HolderSpace.coe_toBoundedContinuousFunction] using (g j hj).nnHolderNorm_le
      exact hreal.trans (mul_le_mul_of_nonneg_right (hnn1.trans (hnorm j hj))
        (Real.rpow_nonneg dist_nonneg _))
    calc ∑ j ∈ S, _
        ≤ ∑ _j ∈ S, (M_H * dist p q ^ (α : ℝ)) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (M_H * dist p q ^ (α : ℝ)) := by simp
      _ ≤ (P.overlapPair : ℝ) * M_H * dist p q ^ (α : ℝ) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) (by positivity)
      _ ≤ ((P.overlapPair : ℝ) * M_H +
          2 * (P.overlapPair : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) * dist p q ^ (α : ℝ) := by
          have hnn : 0 ≤ 2 * (P.overlapPair : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup *
              dist p q ^ (α : ℝ) := by positivity
          linarith
  · have hge : 1 ≤ dist p q / r := (one_le_div hr).mpr hgt.le
    have hpow : 1 ≤ r⁻¹ ^ (α : ℝ) * dist p q ^ (α : ℝ) := by
      have h1 : 1 ≤ (dist p q / r) ^ (α : ℝ) := Real.one_le_rpow hge α.coe_nonneg
      rw [div_eq_mul_inv, Real.mul_rpow dist_nonneg (inv_nonneg.mpr hr.le), mul_comm] at h1
      exact h1
    have htri : ‖bcf p - bcf q‖ ≤ 2 * (P.overlapPair : ℝ) * M_sup :=
      (norm_sub_le _ _).trans (by linarith [hpt p, hpt q])
    calc ‖bcf p - bcf q‖
        ≤ (2 * (P.overlapPair : ℝ) * M_sup) * 1 := by linarith
      _ ≤ (2 * (P.overlapPair : ℝ) * M_sup) * (r⁻¹ ^ (α : ℝ) * dist p q ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 * (P.overlapPair : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) * dist p q ^ (α : ℝ) := by ring
      _ ≤ ((P.overlapPair : ℝ) * M_H +
          2 * (P.overlapPair : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) * dist p q ^ (α : ℝ) := by
          have hnn : 0 ≤ (P.overlapPair : ℝ) * M_H * dist p q ^ (α : ℝ) := by positivity
          linarith

/-- Locally finite `tsum` in `HolderSpace α` on a parabolic slab, with uniform `P.overlapPair`
norm bound (independent of `bdryIdx` cardinality). -/
def tsumSupportedHolder {α : ℝ≥0} {D : GaussGreenBundle n} {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ}
    (hr : 0 < r) (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (j : Fin n → ℤ) → j ∈ P.bdryIdx →
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) F)
    (hsupp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → g j hj p = 0)
    {M_H M_sup : ℝ} (hMH : 0 ≤ M_H) (hMsup : 0 ≤ M_sup)
    (hnorm : ∀ j hj, ‖g j hj‖ ≤ M_H)
    (hbcf : ∀ j hj, ‖(g j hj).toBoundedContinuousFunction‖ ≤ M_sup) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) F :=
  HolderSpace.ofBoundedContinuousFunction
    (tsumSupportedBCF hr P (fun j hj ↦ (g j hj).toBoundedContinuousFunction)
      (fun j hj p hp ↦ by
        simpa [HolderSpace.coe_toBoundedContinuousFunction] using hsupp j hj p hp)
      hMsup hbcf)
    (holderWith_tsumSupportedBCF hr P g hsupp hMH hMsup hnorm hbcf).memHolder

@[simp]
theorem tsumSupportedHolder_apply {α : ℝ≥0} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (j : Fin n → ℤ) → j ∈ P.bdryIdx →
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) F)
    (hsupp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → g j hj p = 0)
    {M_H M_sup : ℝ} (hMH : 0 ≤ M_H) (hMsup : 0 ≤ M_sup)
    (hnorm : ∀ j hj, ‖g j hj‖ ≤ M_H)
    (hbcf : ∀ j hj, ‖(g j hj).toBoundedContinuousFunction‖ ≤ M_sup)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    tsumSupportedHolder hr P g hsupp hMH hMsup hnorm hbcf p =
      bdryTsum P fun j hj ↦ g j hj p := by
  rw [tsumSupportedHolder, HolderSpace.ofBoundedContinuousFunction_apply, tsumSupportedBCF_apply]
  simp only [HolderSpace.toBoundedContinuousFunction_apply]

theorem norm_tsumSupportedHolder_le {α : ℝ≥0} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : (j : Fin n → ℤ) → j ∈ P.bdryIdx →
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) F)
    (hsupp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → g j hj p = 0)
    {M_H M_sup : ℝ} (hMH : 0 ≤ M_H) (hMsup : 0 ≤ M_sup)
    (hnorm : ∀ j hj, ‖g j hj‖ ≤ M_H)
    (hbcf : ∀ j hj, ‖(g j hj).toBoundedContinuousFunction‖ ≤ M_sup) :
    ‖tsumSupportedHolder hr P g hsupp hMH hMsup hnorm hbcf‖ ≤
      (P.overlapPair : ℝ) * M_H +
        (P.overlapPair : ℝ) * (1 + 2 * r⁻¹ ^ (α : ℝ)) * M_sup := by
  let bcf := tsumSupportedBCF hr P (fun j hj ↦ (g j hj).toBoundedContinuousFunction)
    (fun j hj p hp ↦ by simpa [HolderSpace.coe_toBoundedContinuousFunction] using hsupp j hj p hp)
    hMsup hbcf
  let Ssum := tsumSupportedHolder hr P g hsupp hMH hMsup hnorm hbcf
  have hcoe : (Ssum : _ → F) = (bcf : _ → F) := funext fun p ↦ by
    dsimp only [Ssum, bcf]
    rw [tsumSupportedHolder_apply, tsumSupportedBCF_apply]
    simp only [HolderSpace.toBoundedContinuousFunction_apply]
  have hpt : ∀ p, ‖Ssum p‖ ≤ (P.overlapPair : ℝ) * M_sup := fun p ↦ by
    rw [congrFun hcoe p]
    exact (bcf.norm_coe_le_norm p).trans (norm_tsumSupportedBCF_le hr P _ _ hMsup hbcf)
  have hhold : HolderWith
      ⟨(P.overlapPair : ℝ) * M_H +
        2 * (P.overlapPair : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup, by positivity⟩ α (Ssum : _ → F) := by
    rw [hcoe]
    exact holderWith_tsumSupportedBCF hr P g hsupp hMH hMsup hnorm hbcf
  refine (HolderSpace.norm_le_of_norm_le_of_holderWith (f := Ssum)
    (M := (P.overlapPair : ℝ) * M_sup)
    (K := ⟨(P.overlapPair : ℝ) * M_H +
      2 * (P.overlapPair : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup, by positivity⟩)
    (by positivity) hpt hhold).trans_eq ?_
  change (P.overlapPair : ℝ) * M_sup + ((P.overlapPair : ℝ) * M_H +
    2 * (P.overlapPair : ℝ) * r⁻¹ ^ (α : ℝ) * M_sup) = _
  ring

private lemma parabolicC2_derivs_zero_of_closed_compl {α : ℝ≥0} {τ : ℝ} {hτ : 0 < τ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsClosed K)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hsupp : ∀ p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ, p.1.space ∉ K → u p = 0)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) (hp : p.1.space ∉ K) :
    spatialFDerivL u p = 0 ∧ spatialSecondFDerivL u p = 0 ∧ timeDerivL u p = 0 := by
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  rw [space_slabMk] at hp
  have hopen_c : IsOpen Kᶜ := hK.isOpen_compl
  have hval_ev : ∀ s : Icc (0 : ℝ) τ, (fun y ↦ u (slabMk y s)) =ᶠ[𝓝 x] 0 := fun s ↦ by
    filter_upwards [hopen_c.mem_nhds hp] with y hy
    exact hsupp (slabMk y s) (by simpa [space_slabMk] using hy)
  have hfd_ev : ∀ y ∈ Kᶜ, spatialFDerivL u (slabMk y t) = 0 := fun y hy ↦ by
    have hev : (fun z ↦ u (slabMk z t)) =ᶠ[𝓝 y] 0 := by
      filter_upwards [hopen_c.mem_nhds hy] with z hz
      exact hsupp (slabMk z t) (by simpa [space_slabMk] using hz)
    rw [← (u.hasSpatialFDerivAt t y).fderiv, hev.fderiv_eq]
    simp
  have hfd_at : spatialFDerivL u (slabMk x t) = 0 := hfd_ev x hp
  have hfd2_at : spatialSecondFDerivL u (slabMk x t) = 0 := by
    have hev : (fun y ↦ spatialFDerivL u (slabMk y t)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen_c.mem_nhds hp] with y hy
      exact hfd_ev y hy
    rw [← (u.hasSpatialSecondFDerivAt t x).fderiv, hev.fderiv_eq]
    simp
  have hdt_at : timeDerivL u (slabMk x t) = 0 := by
    have hconst : timeExtension hτ.le (valueL u) x = fun _ ↦ 0 := by
      funext s
      rw [timeExtension_def]
      exact hsupp _ (by simpa [space_slabMk] using hp)
    have h1 := u.hasTimeDerivWithinAt x t
    rw [hconst] at h1
    have h2 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Icc 0 τ) t :=
      hasDerivWithinAt_const (t : ℝ) (Icc 0 τ) (0 : ℝ)
    rw [← h1.derivWithin (uniqueDiffOn_Icc hτ t t.2), h2.derivWithin (uniqueDiffOn_Icc hτ t t.2)]
  exact ⟨hfd_at, hfd2_at, hdt_at⟩

/-- Locally finite `tsum` in `ParabolicC2HolderSpace` for a family of boundary-localized elements
supported spatially in `tsupport (P.zeta j hj)`, with uniform `P.overlapPair`-only norm bound. -/
def tsumSupportedParabolicC2 {α : ℝ≥0} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ)
    (u : (j : Fin n → ℤ) → j ∈ P.bdryIdx →
      ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hsupp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → u j hj p = 0)
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ j hj, ‖u j hj‖ ≤ M) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ :=
  have hval_bd : ∀ j hj, ‖valueL (u j hj)‖ ≤ M := fun j hj ↦ by
    have h1 := ParabolicC2HolderSpace.norm_eq (u j hj)
    have hnn1 := norm_nonneg (spatialFDerivL (u j hj))
    have hnn2 := norm_nonneg (spatialSecondFDerivL (u j hj))
    have hnn3 := norm_nonneg (timeDerivL (u j hj))
    linarith [hnorm j hj]
  have hfd_bd : ∀ j hj, ‖spatialFDerivL (u j hj)‖ ≤ M := fun j hj ↦ by
    have h1 := ParabolicC2HolderSpace.norm_eq (u j hj)
    have hnn1 := norm_nonneg (valueL (u j hj))
    have hnn2 := norm_nonneg (spatialSecondFDerivL (u j hj))
    have hnn3 := norm_nonneg (timeDerivL (u j hj))
    linarith [hnorm j hj]
  have hfd2_bd : ∀ j hj, ‖spatialSecondFDerivL (u j hj)‖ ≤ M := fun j hj ↦ by
    have h1 := ParabolicC2HolderSpace.norm_eq (u j hj)
    have hnn1 := norm_nonneg (valueL (u j hj))
    have hnn2 := norm_nonneg (spatialFDerivL (u j hj))
    have hnn3 := norm_nonneg (timeDerivL (u j hj))
    linarith [hnorm j hj]
  have hdt_bd : ∀ j hj, ‖timeDerivL (u j hj)‖ ≤ M := fun j hj ↦ by
    have h1 := ParabolicC2HolderSpace.norm_eq (u j hj)
    have hnn1 := norm_nonneg (valueL (u j hj))
    have hnn2 := norm_nonneg (spatialFDerivL (u j hj))
    have hnn3 := norm_nonneg (spatialSecondFDerivL (u j hj))
    linarith [hnorm j hj]
  have hfd_supp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) →
      spatialFDerivL (u j hj) p = 0 := fun j hj p hp ↦
    (parabolicC2_derivs_zero_of_closed_compl (isClosed_tsupport _) (u j hj) (hsupp j hj) p hp).1
  have hfd2_supp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) →
      spatialSecondFDerivL (u j hj) p = 0 := fun j hj p hp ↦
    (parabolicC2_derivs_zero_of_closed_compl (isClosed_tsupport _) (u j hj) (hsupp j hj) p hp).2.1
  have hdt_supp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) →
      timeDerivL (u j hj) p = 0 := fun j hj p hp ↦
    (parabolicC2_derivs_zero_of_closed_compl (isClosed_tsupport _) (u j hj) (hsupp j hj) p hp).2.2
  ParabolicC2HolderSpace.mk
    (tsumSupportedBCF hr P (fun j hj ↦ valueL (u j hj)) hsupp hM hval_bd)
    (tsumSupportedBCF hr P (fun j hj ↦ spatialFDerivL (u j hj)) hfd_supp hM hfd_bd)
    (tsumSupportedHolder hr P (fun j hj ↦ spatialSecondFDerivL (u j hj)) hfd2_supp hM hM hfd2_bd
      fun j hj ↦ (HolderSpace.norm_toBoundedContinuousFunction_le _).trans (hfd2_bd j hj))
    (tsumSupportedHolder hr P (fun j hj ↦ timeDerivL (u j hj)) hdt_supp hM hM hdt_bd
      fun j hj ↦ (HolderSpace.norm_toBoundedContinuousFunction_le _).trans (hdt_bd j hj))
    (fun t x ↦ by
      obtain ⟨S, hS, _, hScov⟩ := P.overlap_ball x
      have hfin : HasFDerivAt
          (fun y ↦ ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
            (fun hj ↦ valueL (u j hj) (slabMk y t)) (fun _ ↦ 0))
          (∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
            (fun hj ↦ spatialFDerivL (u j hj) (slabMk x t)) (fun _ ↦ 0)) x :=
        HasFDerivAt.fun_sum fun j _ ↦ by
          by_cases hj : j ∈ P.bdryIdx
          · simp only [hj, ↓reduceDIte]; exact (u j hj).hasSpatialFDerivAt t x
          · simp only [hj, ↓reduceDIte]; exact hasFDerivAt_const _ _
      have hev : (fun y ↦ tsumSupportedBCF hr P (fun j hj ↦ valueL (u j hj)) hsupp hM hval_bd
            (slabMk y t)) =ᶠ[𝓝 x]
          (fun y ↦ ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
            (fun hj ↦ valueL (u j hj) (slabMk y t)) (fun _ ↦ 0)) := by
        filter_upwards [ball_mem_nhds x hr] with y hy
        rw [tsumSupportedBCF_apply]
        exact bdryTsum_eq_sum_of_supp P hS fun j hj hjS ↦
          hsupp j hj (slabMk y t) fun hts ↦
            hjS (hScov j hj y (ball_subset_closedBall hy) (by simpa [space_slabMk] using hts))
      have hfd_eq : tsumSupportedBCF hr P (fun j hj ↦ spatialFDerivL (u j hj)) hfd_supp hM hfd_bd
            (slabMk x t) =
          ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
            (fun hj ↦ spatialFDerivL (u j hj) (slabMk x t)) (fun _ ↦ 0) := by
        rw [tsumSupportedBCF_apply]
        exact bdryTsum_eq_sum_of_supp P hS fun j hj hjS ↦
          hfd_supp j hj (slabMk x t) fun hts ↦
            hjS (hScov j hj x (mem_closedBall_self hr.le) (by simpa [space_slabMk] using hts))
      rw [hfd_eq]
      exact hfin.congr_of_eventuallyEq hev)
    (fun t x ↦ by
      obtain ⟨S, hS, _, hScov⟩ := P.overlap_ball x
      have hfin : HasFDerivAt
          (fun y ↦ ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
            (fun hj ↦ spatialFDerivL (u j hj) (slabMk y t)) (fun _ ↦ 0))
          (∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
            (fun hj ↦ spatialSecondFDerivL (u j hj) (slabMk x t)) (fun _ ↦ 0)) x :=
        HasFDerivAt.fun_sum fun j _ ↦ by
          by_cases hj : j ∈ P.bdryIdx
          · simp only [hj, ↓reduceDIte]; exact (u j hj).hasSpatialSecondFDerivAt t x
          · simp only [hj, ↓reduceDIte]; exact hasFDerivAt_const _ _
      have hev : (fun y ↦ tsumSupportedBCF hr P (fun j hj ↦ spatialFDerivL (u j hj)) hfd_supp hM
            hfd_bd (slabMk y t)) =ᶠ[𝓝 x]
          (fun y ↦ ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
            (fun hj ↦ spatialFDerivL (u j hj) (slabMk y t)) (fun _ ↦ 0)) := by
        filter_upwards [ball_mem_nhds x hr] with y hy
        rw [tsumSupportedBCF_apply]
        exact bdryTsum_eq_sum_of_supp P hS fun j hj hjS ↦
          hfd_supp j hj (slabMk y t) fun hts ↦
            hjS (hScov j hj y (ball_subset_closedBall hy) (by simpa [space_slabMk] using hts))
      have hfd2_eq : tsumSupportedHolder hr P (fun j hj ↦ spatialSecondFDerivL (u j hj)) hfd2_supp
            hM hM hfd2_bd
            (fun j hj ↦ (HolderSpace.norm_toBoundedContinuousFunction_le _).trans (hfd2_bd j hj))
            (slabMk x t) =
          ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
            (fun hj ↦ spatialSecondFDerivL (u j hj) (slabMk x t)) (fun _ ↦ 0) := by
        rw [tsumSupportedHolder_apply]
        exact bdryTsum_eq_sum_of_supp P hS fun j hj hjS ↦
          hfd2_supp j hj (slabMk x t) fun hts ↦
            hjS (hScov j hj x (mem_closedBall_self hr.le) (by simpa [space_slabMk] using hts))
      rw [hfd2_eq]
      exact hfin.congr_of_eventuallyEq hev)
    (fun x t ↦ by
      obtain ⟨S, hS, _, hScov⟩ := P.overlap_ball x
      have hfin : HasDerivWithinAt
          (fun s ↦ ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
            (fun hj ↦ timeExtension hτ.le (valueL (u j hj)) x s) (fun _ ↦ 0))
          (∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
            (fun hj ↦ timeDerivL (u j hj) (slabMk x t)) (fun _ ↦ 0)) (Icc 0 τ) t :=
        HasDerivWithinAt.fun_sum fun j _ ↦ by
          by_cases hj : j ∈ P.bdryIdx
          · simp only [hj, ↓reduceDIte]; exact (u j hj).hasTimeDerivWithinAt x t
          · simp only [hj, ↓reduceDIte]; exact hasDerivWithinAt_const (t : ℝ) (Icc 0 τ) (0 : ℝ)
      have hfun_eq : timeExtension hτ.le
            (tsumSupportedBCF hr P (fun j hj ↦ valueL (u j hj)) hsupp hM hval_bd) x =
          fun s ↦ ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
            (fun hj ↦ timeExtension hτ.le (valueL (u j hj)) x s) (fun _ ↦ 0) := by
        funext s
        rw [timeExtension_def]
        dsimp only
        rw [tsumSupportedBCF_apply]
        refine (bdryTsum_eq_sum_of_supp P hS fun j hj hjS ↦
          hsupp j hj _ fun hts ↦ hjS (hScov j hj x (mem_closedBall_self hr.le)
            (by simpa [space_slabMk] using hts))).trans
          (Finset.sum_congr rfl fun j _ ↦ ?_)
        by_cases hj : j ∈ P.bdryIdx
        · simp only [hj, ↓reduceDIte, timeExtension_def]
        · simp only [hj, ↓reduceDIte]
      have hdt_eq : tsumSupportedHolder hr P (fun j hj ↦ timeDerivL (u j hj)) hdt_supp hM hM hdt_bd
            (fun j hj ↦ (HolderSpace.norm_toBoundedContinuousFunction_le _).trans (hdt_bd j hj))
            (slabMk x t) =
          ∑ j ∈ S, @dite _ (j ∈ P.bdryIdx) (Classical.dec _)
            (fun hj ↦ timeDerivL (u j hj) (slabMk x t)) (fun _ ↦ 0) := by
        rw [tsumSupportedHolder_apply]
        exact bdryTsum_eq_sum_of_supp P hS fun j hj hjS ↦
          hdt_supp j hj (slabMk x t) fun hts ↦
            hjS (hScov j hj x (mem_closedBall_self hr.le) (by simpa [space_slabMk] using hts))
      rw [hfun_eq, hdt_eq]
      exact hfin)

@[simp]
theorem tsumSupportedParabolicC2_apply {α : ℝ≥0} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ)
    (u : (j : Fin n → ℤ) → j ∈ P.bdryIdx →
      ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hsupp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → u j hj p = 0)
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ j hj, ‖u j hj‖ ≤ M)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    tsumSupportedParabolicC2 hr P hτ u hsupp hM hnorm p =
      bdryTsum P fun j hj ↦ u j hj p := by
  rw [← valueL_apply, tsumSupportedParabolicC2, ParabolicC2HolderSpace.valueL_mk,
    tsumSupportedBCF_apply]

@[simp]
theorem spatialFDerivL_tsumSupportedParabolicC2 {α : ℝ≥0} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ)
    (u : (j : Fin n → ℤ) → j ∈ P.bdryIdx →
      ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hsupp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → u j hj p = 0)
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ j hj, ‖u j hj‖ ≤ M)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    spatialFDerivL (tsumSupportedParabolicC2 hr P hτ u hsupp hM hnorm) p =
      bdryTsum P fun j hj ↦ spatialFDerivL (u j hj) p := by
  rw [tsumSupportedParabolicC2, ParabolicC2HolderSpace.spatialFDerivL_mk, tsumSupportedBCF_apply]

@[simp]
theorem spatialSecondFDerivL_tsumSupportedParabolicC2 {α : ℝ≥0} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ)
    (u : (j : Fin n → ℤ) → j ∈ P.bdryIdx →
      ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hsupp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → u j hj p = 0)
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ j hj, ‖u j hj‖ ≤ M)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    spatialSecondFDerivL (tsumSupportedParabolicC2 hr P hτ u hsupp hM hnorm) p =
      bdryTsum P fun j hj ↦ spatialSecondFDerivL (u j hj) p := by
  rw [tsumSupportedParabolicC2, ParabolicC2HolderSpace.spatialSecondFDerivL_mk,
    tsumSupportedHolder_apply]

@[simp]
theorem timeDerivL_tsumSupportedParabolicC2 {α : ℝ≥0} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ)
    (u : (j : Fin n → ℤ) → j ∈ P.bdryIdx →
      ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hsupp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → u j hj p = 0)
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ j hj, ‖u j hj‖ ≤ M)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) 0 τ) :
    timeDerivL (tsumSupportedParabolicC2 hr P hτ u hsupp hM hnorm) p =
      bdryTsum P fun j hj ↦ timeDerivL (u j hj) p := by
  rw [tsumSupportedParabolicC2, ParabolicC2HolderSpace.timeDerivL_mk, tsumSupportedHolder_apply]

theorem norm_tsumSupportedParabolicC2_le {α : ℝ≥0} {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ)
    (u : (j : Fin n → ℤ) → j ∈ P.bdryIdx →
      ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hsupp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → u j hj p = 0)
    {M : ℝ} (hM : 0 ≤ M) (hnorm : ∀ j hj, ‖u j hj‖ ≤ M) :
    ‖tsumSupportedParabolicC2 hr P hτ u hsupp hM hnorm‖ ≤
      (P.overlapPair : ℝ) * (6 + 4 * r⁻¹ ^ (α : ℝ)) * M := by
  rw [ParabolicC2HolderSpace.norm_eq, tsumSupportedParabolicC2,
    ParabolicC2HolderSpace.valueL_mk, ParabolicC2HolderSpace.spatialFDerivL_mk,
    ParabolicC2HolderSpace.spatialSecondFDerivL_mk, ParabolicC2HolderSpace.timeDerivL_mk]
  have h1 := norm_tsumSupportedBCF_le hr P (fun j hj ↦ valueL (u j hj)) hsupp hM
    (fun j hj ↦ by
      have := ParabolicC2HolderSpace.norm_eq (u j hj)
      linarith [hnorm j hj, norm_nonneg (spatialFDerivL (u j hj)),
        norm_nonneg (spatialSecondFDerivL (u j hj)), norm_nonneg (timeDerivL (u j hj))])
  have h2 := norm_tsumSupportedBCF_le hr P (fun j hj ↦ spatialFDerivL (u j hj))
    (fun j hj p hp ↦ (parabolicC2_derivs_zero_of_closed_compl (isClosed_tsupport _) (u j hj)
      (hsupp j hj) p hp).1) hM
    (fun j hj ↦ by
      have := ParabolicC2HolderSpace.norm_eq (u j hj)
      linarith [hnorm j hj, norm_nonneg (valueL (u j hj)),
        norm_nonneg (spatialSecondFDerivL (u j hj)), norm_nonneg (timeDerivL (u j hj))])
  have h3 := norm_tsumSupportedHolder_le hr P (fun j hj ↦ spatialSecondFDerivL (u j hj))
    (fun j hj p hp ↦ (parabolicC2_derivs_zero_of_closed_compl (isClosed_tsupport _) (u j hj)
      (hsupp j hj) p hp).2.1) hM hM
    (fun j hj ↦ by
      have := ParabolicC2HolderSpace.norm_eq (u j hj)
      linarith [hnorm j hj, norm_nonneg (valueL (u j hj)),
        norm_nonneg (spatialFDerivL (u j hj)), norm_nonneg (timeDerivL (u j hj))])
    (fun j hj ↦ (HolderSpace.norm_toBoundedContinuousFunction_le _).trans (by
      have := ParabolicC2HolderSpace.norm_eq (u j hj)
      linarith [hnorm j hj, norm_nonneg (valueL (u j hj)),
        norm_nonneg (spatialFDerivL (u j hj)), norm_nonneg (timeDerivL (u j hj))]))
  have h4 := norm_tsumSupportedHolder_le hr P (fun j hj ↦ timeDerivL (u j hj))
    (fun j hj p hp ↦ (parabolicC2_derivs_zero_of_closed_compl (isClosed_tsupport _) (u j hj)
      (hsupp j hj) p hp).2.2) hM hM
    (fun j hj ↦ by
      have := ParabolicC2HolderSpace.norm_eq (u j hj)
      linarith [hnorm j hj, norm_nonneg (valueL (u j hj)),
        norm_nonneg (spatialFDerivL (u j hj)), norm_nonneg (spatialSecondFDerivL (u j hj))])
    (fun j hj ↦ (HolderSpace.norm_toBoundedContinuousFunction_le _).trans (by
      have := ParabolicC2HolderSpace.norm_eq (u j hj)
      linarith [hnorm j hj, norm_nonneg (valueL (u j hj)),
        norm_nonneg (spatialFDerivL (u j hj)), norm_nonneg (spatialSecondFDerivL (u j hj))]))
  linarith

theorem norm_valueHolderL_add_spatialFDerivHolderL_tsumSupportedParabolicC2_le
    {α : ℝ≥0} (hα₁ : α ≤ 1) {D : GaussGreenBundle n}
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ} (hr : 0 < r)
    (P : UnboundedNeumannPartition (α : ℝ) D ρ₁ K₂ K_δ K₂_inv K_δ_inv r)
    {τ : ℝ} (hτ : 0 < τ)
    (u : (j : Fin n → ℤ) → j ∈ P.bdryIdx →
      ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hτ)
    (hsupp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) → u j hj p = 0)
    {M M_low : ℝ} (hM : 0 ≤ M) (hMlow : 0 ≤ M_low) (hnorm : ∀ j hj, ‖u j hj‖ ≤ M)
    (hlow : ∀ j hj,
      ‖valueHolderL hα₁ (u j hj)‖ + ‖spatialFDerivHolderL hα₁ (u j hj)‖ ≤ M_low) :
    ‖valueHolderL hα₁ (tsumSupportedParabolicC2 hr P hτ u hsupp hM hnorm)‖ +
      ‖spatialFDerivHolderL hα₁ (tsumSupportedParabolicC2 hr P hτ u hsupp hM hnorm)‖ ≤
      2 * (P.overlapPair : ℝ) * (2 + 2 * r⁻¹ ^ (α : ℝ)) * M_low := by
  have hv_le : ∀ j hj, ‖valueHolderL hα₁ (u j hj)‖ ≤ M_low := fun j hj ↦ by
    linarith [hlow j hj, norm_nonneg (spatialFDerivHolderL hα₁ (u j hj))]
  have hg_le : ∀ j hj, ‖spatialFDerivHolderL hα₁ (u j hj)‖ ≤ M_low := fun j hj ↦ by
    linarith [hlow j hj, norm_nonneg (valueHolderL hα₁ (u j hj))]
  have hv_supp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) →
      valueHolderL hα₁ (u j hj) p = 0 := fun j hj p hp ↦ by
    rw [valueHolderL_apply]; exact hsupp j hj p hp
  have hv_eq : valueHolderL hα₁ (tsumSupportedParabolicC2 hr P hτ u hsupp hM hnorm) =
      tsumSupportedHolder hr P (fun j hj ↦ valueHolderL hα₁ (u j hj)) hv_supp hMlow hMlow hv_le
        (fun j hj ↦ (HolderSpace.norm_toBoundedContinuousFunction_le _).trans (hv_le j hj)) := by
    ext p; simp [valueHolderL_apply]
  have hfd_supp : ∀ j hj p, p.1.space ∉ tsupport (P.zeta j hj) →
      spatialFDerivHolderL hα₁ (u j hj) p = 0 := fun j hj p hp ↦ by
    rw [spatialFDerivHolderL_apply]
    exact (parabolicC2_derivs_zero_of_closed_compl (isClosed_tsupport _) (u j hj) (hsupp j hj)
      p hp).1
  have hg_eq : spatialFDerivHolderL hα₁ (tsumSupportedParabolicC2 hr P hτ u hsupp hM hnorm) =
      tsumSupportedHolder hr P (fun j hj ↦ spatialFDerivHolderL hα₁ (u j hj)) hfd_supp hMlow hMlow
        hg_le
        (fun j hj ↦ (HolderSpace.norm_toBoundedContinuousFunction_le _).trans (hg_le j hj)) := by
    ext p; simp [spatialFDerivHolderL_apply]
  rw [hv_eq, hg_eq]
  have h1 := norm_tsumSupportedHolder_le hr P (fun j hj ↦ valueHolderL hα₁ (u j hj)) hv_supp hMlow
    hMlow hv_le (fun j hj ↦ (HolderSpace.norm_toBoundedContinuousFunction_le _).trans (hv_le j hj))
  have h2 := norm_tsumSupportedHolder_le hr P (fun j hj ↦ spatialFDerivHolderL hα₁ (u j hj))
    hfd_supp hMlow hMlow hg_le
    (fun j hj ↦ (HolderSpace.norm_toBoundedContinuousFunction_le _).trans (hg_le j hj))
  linarith

end LocallyFiniteSlabSums

end PaperLib.PDE
