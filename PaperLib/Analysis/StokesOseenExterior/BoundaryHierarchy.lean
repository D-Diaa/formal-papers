module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Exterior Domain Geometry, Boundary Regularity Hierarchy, and Measure-Theoretic Rigidity

This module establishes the geometric and measure-theoretic foundations for exterior domains in
$\mathbb{R}^n$ used throughout the Stokes and Oseen exterior-flow theory:

1. **Boundary regularity hierarchy ($C^{k,\gamma} \implies C^{1,1}$ for $k \ge 2$) and exterior
   ball charts**: unconditional downgrade from `MeasureTheory.HasCkHolderBoundary k γ r₀ M Ω`
   ($k \ge 2$) to $C^{1,1}$ boundary regularity with identical parameters $(r_0, M)$, together
   with chart reflection showing that the exterior complement $(\overline{B}(x_0, R))^c \subset
   \mathbb{R}^3$ ($R > 0$) has a uniformly $C^{k,\gamma}$ boundary for every $k \ge 1$ and
   $\gamma \in [0, 1]$.
2. **Exterior domain predicates and geometric regions**: `TauCeti.PDE.IsExteriorOpenSet`,
   `TauCeti.PDE.IsExteriorCkHolderDomain`, truncated bounded subdomains
   `TauCeti.PDE.truncatedDomain` ($\Omega_R = \Omega \cap B(0, R)$), and open spherical shells
   `TauCeti.PDE.sphericalShell` ($\{x \in \mathbb{R}^n : r_1 < \|x\| < r_2\}$), with full
   membership, openness, inclusion, monotonicity, boundedness, nonemptiness, and volume APIs.
3. **Measure-theoretic exterior rigidity**: infinite Lebesgue measure of every exterior open set
   in $\mathbb{R}^n$ ($n > 0$) and vanishing of any $L^r(\Omega)$ function ($0 < r < \infty$) that
   is almost everywhere constant on an exterior open set.
4. **Non-vacuity and non-tautology witnesses**: positive exterior-domain witnesses on complements
   of closed balls (including full $C^{k,\gamma}$ exterior domains in $\mathbb{R}^3$) and negative
   witnesses showing that $\mathbb{R}^n$ and open balls fail the exterior-domain predicates.

## Main declarations

* `TauCeti.PDE.hasCkHolderBoundary_to_c11_of_two_le`: boundary regularity downgrade
  $C^{k,\gamma} \implies C^{1,1}$ ($k \ge 2$) preserving chart parameters $(r_0, M)$.
* `TauCeti.PDE.exists_hasCkHolderBoundary_compl_closedBall3`: uniform $C^{k,\gamma}$ boundary
  charts on $(\overline{B}(x_0, R))^c \subset \mathbb{R}^3$ for $R > 0$, $k \ge 1$,
  $\gamma \in [0, 1]$.
* `TauCeti.PDE.IsExteriorOpenSet`, `TauCeti.PDE.IsExteriorCkHolderDomain`,
  `TauCeti.PDE.isExteriorCkHolderDomain_to_c11_of_two_le`,
  `TauCeti.PDE.isExteriorCkHolderDomain_to_c11_of_c3`: exterior open sets and exterior
  $C^{k,\gamma}$ domains with regularity downgrades.
* `TauCeti.PDE.truncatedDomain`, `TauCeti.PDE.sphericalShell`,
  `TauCeti.PDE.volume_truncatedDomain_lt_top`, `TauCeti.PDE.truncatedDomain_nonempty_of_large`,
  `TauCeti.PDE.volume_sphericalShell_pos`, `TauCeti.PDE.volume_sphericalShell_lt_top`: truncated
  exterior domains and spherical shells.
* `TauCeti.PDE.volume_eq_top_of_isExteriorOpenSet`,
  `TauCeti.PDE.eq_zero_of_ae_eq_const_of_memLp_exterior`,
  `TauCeti.PDE.ae_eq_zero_of_ae_eq_const_of_memLp_exterior`: infinite exterior Lebesgue volume and
  $L^r$-rigidity of constants.
* `TauCeti.PDE.isExteriorOpenSet_compl_closedBall`, `TauCeti.PDE.isConnected_compl_closedBall`,
  `TauCeti.PDE.isConnected_compl_closedBall3`,
  `TauCeti.PDE.isExteriorCkHolderDomain_compl_closedBall3`,
  `TauCeti.PDE.not_isExteriorOpenSet_univ`, `TauCeti.PDE.not_isExteriorOpenSet_ball`,
  `TauCeti.PDE.not_isExteriorCkHolderDomain_ball3`: positive and negative domain witnesses.
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set
open scoped ContDiff ENNReal

/-! ### Boundary regularity hierarchy and exterior ball charts -/

section BoundaryRegularity

/-- Every open set $\Omega \subseteq \mathbb{R}^n$ with a uniformly $C^{k,\gamma}$ boundary for
$k \ge 2$ has a uniformly $C^{1,1}$ boundary with identical cylinder radius $r_0$ and derivative
bound $M$. -/
theorem hasCkHolderBoundary_to_c11_of_two_le {n k : ℕ} {γ r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hk : 2 ≤ k)
    (h : HasCkHolderBoundary k γ r₀ M Ω) :
    HasCkHolderBoundary 1 1 r₀ M Ω := by
  rcases hasCkHolderBoundary_iff.mp h with ⟨hn, _, _, _, hr₀, hM, hopen, hcharts⟩
  refine hasCkHolderBoundary_iff.mpr
    ⟨hn, le_rfl, zero_le_one, le_rfl, hr₀, hM, hopen, fun z hz ↦ ?_⟩
  obtain ⟨C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts z hz
  have hcd2 : ContDiff ℝ (2 : ℕ) C.profile := hcd.of_le (by exact_mod_cast hk)
  have hcd1 : ContDiff ℝ (1 : ℕ) C.profile := hcd.of_le (by exact_mod_cast (by omega : 1 ≤ k))
  have hd : Differentiable ℝ (iteratedFDeriv ℝ 1 C.profile) :=
    hcd2.differentiable_iteratedFDeriv (by norm_cast)
  have hfd_le : ∀ x, ‖fderiv ℝ (iteratedFDeriv ℝ 1 C.profile) x‖ ≤ M := fun x ↦ by
    rw [norm_fderiv_iteratedFDeriv]
    exact hbd 2 hk x
  refine ⟨C, hcent, h0, hcd1, fun m hm x ↦ hbd m (hm.trans (by omega)) x, fun _ a b ↦ ?_, hmatch⟩
  simpa only [Real.rpow_one] using
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hd x) (fun x _ ↦ hfd_le x)
      (mem_univ b) (mem_univ a)

private lemma tangentialCoord_neg {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    tangentialCoord (-y) = -tangentialCoord y := by
  ext i
  simp

private lemma verticalCoord_neg {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    verticalCoord (-y) = -verticalCoord y := by
  by_cases hn : 0 < n
  · simp [hn]
  · simp [verticalCoord_def, hn]

private lemma mem_boundaryCylinder_neg_iff {n : ℕ} {r₀ M : ℝ} {y : EuclideanSpace ℝ (Fin n)} :
    -y ∈ boundaryCylinder n r₀ M ↔ y ∈ boundaryCylinder n r₀ M := by
  simp [tangentialCoord_neg, verticalCoord_neg]

private def reflectChart {n : ℕ} (C : BoundaryGraphChart n) : BoundaryGraphChart n where
  center := C.center
  rotation := C.rotation.trans (LinearIsometryEquiv.neg ℝ)
  profile := fun y' ↦ -C.profile (-y')

private lemma reflectChart_fromCoord {n : ℕ} (C : BoundaryGraphChart n)
    (y : EuclideanSpace ℝ (Fin n)) :
    (reflectChart C).fromCoord y = C.fromCoord (-y) := by
  simp [reflectChart, BoundaryGraphChart.fromCoord_apply]

private lemma iteratedFDeriv_reflect_profile {n : ℕ} {k : ℕ}
    {ψ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ} (hψ : ContDiff ℝ k ψ) {m : ℕ} (hm : m ≤ k)
    (x : EuclideanSpace ℝ (Fin (n - 1))) :
    iteratedFDeriv ℝ m (fun y' ↦ -ψ (-y')) x =
      -((iteratedFDeriv ℝ m ψ (-x)).compContinuousLinearMap
        fun _ ↦ ((LinearIsometryEquiv.neg ℝ :
          EuclideanSpace ℝ (Fin (n - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1))) :
          EuclideanSpace ℝ (Fin (n - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)))) := by
  let g : EuclideanSpace ℝ (Fin (n - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
    LinearIsometryEquiv.neg ℝ
  have hfn : (fun y' ↦ -ψ (-y')) = -(ψ ∘ (g : _ →L[ℝ] _)) := rfl
  rw [hfn, iteratedFDeriv_neg_apply]
  congr 1
  exact (g : _ →L[ℝ] _).iteratedFDeriv_comp_right hψ x (by exact_mod_cast hm)

/-- Every exterior complement $(\overline{B}(x_0, R))^c \subset \mathbb{R}^3$ ($R > 0$) has a
uniformly $C^{k,\gamma}$ boundary for all $k \ge 1$ and $\gamma \in [0, 1]$, obtained by
negating the rotation and graph profile of local charts for $B(x_0, R)$. -/
theorem exists_hasCkHolderBoundary_compl_closedBall3 {x₀ : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hR : 0 < R) {k : ℕ} {γ : ℝ} (hk : 1 ≤ k) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∃ r₀ M : ℝ, HasCkHolderBoundary k γ r₀ M (closedBall x₀ R)ᶜ := by
  obtain ⟨r₀, M, hball⟩ := exists_hasCkHolderBoundary_ball3 hk hγ₀ hγ₁ hR x₀
  rcases hasCkHolderBoundary_iff.mp hball with ⟨_, _, _, _, hr₀, hM, _, hcharts⟩
  have hfront_eq : frontier (closedBall x₀ R)ᶜ = frontier (ball x₀ R) := by
    rw [frontier_compl, frontier_closedBall x₀ hR.ne', frontier_ball x₀ hR.ne']
  refine ⟨r₀, M, hasCkHolderBoundary_iff.mpr
    ⟨by omega, hk, hγ₀, hγ₁, hr₀, hM, isClosed_closedBall.isOpen_compl, fun z hz ↦ ?_⟩⟩
  rw [hfront_eq] at hz
  obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts z hz
  let C' : BoundaryGraphChart 3 := reflectChart C
  have hC'_from : ∀ y, C'.fromCoord y = C.fromCoord (-y) := reflectChart_fromCoord C
  have hcd' : ContDiff ℝ k C'.profile := (hcd.comp contDiff_neg).neg
  refine ⟨C', hcent, by simp [C', reflectChart, h0], hcd', fun m hm x ↦ ?_, fun hγ a b ↦ ?_, ?_⟩
  · change ‖iteratedFDeriv ℝ m (fun y' ↦ -C.profile (-y')) x‖ ≤ M
    rw [iteratedFDeriv_reflect_profile hcd hm x, norm_neg,
      ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv
        (iteratedFDeriv ℝ m C.profile (-x)) (fun _ ↦ LinearIsometryEquiv.neg ℝ)]
    exact hbd m hm (-x)
  · change ‖iteratedFDeriv ℝ k (fun y' ↦ -C.profile (-y')) a -
        iteratedFDeriv ℝ k (fun y' ↦ -C.profile (-y')) b‖ ≤ M * ‖a - b‖ ^ γ
    let g : EuclideanSpace ℝ (Fin (3 - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 - 1)) :=
      LinearIsometryEquiv.neg ℝ
    rw [iteratedFDeriv_reflect_profile hcd le_rfl a, iteratedFDeriv_reflect_profile hcd le_rfl b,
      neg_sub_neg]
    have hcomp_sub :
        ((iteratedFDeriv ℝ k C.profile (-b)).compContinuousLinearMap
            fun _ ↦ (g : EuclideanSpace ℝ (Fin (3 - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (3 - 1)))) -
          ((iteratedFDeriv ℝ k C.profile (-a)).compContinuousLinearMap
            fun _ ↦ (g : EuclideanSpace ℝ (Fin (3 - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (3 - 1)))) =
        (iteratedFDeriv ℝ k C.profile (-b) -
          iteratedFDeriv ℝ k C.profile (-a)).compContinuousLinearMap
          fun _ ↦ (g : EuclideanSpace ℝ (Fin (3 - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (3 - 1))) := by
      ext v
      simp
    rw [hcomp_sub,
      ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv
        (iteratedFDeriv ℝ k C.profile (-b) - iteratedFDeriv ℝ k C.profile (-a)) (fun _ ↦ g),
      norm_sub_rev]
    have hnorm : ‖-a - -b‖ = ‖a - b‖ := by
      rw [neg_sub_neg, norm_sub_rev]
    simpa only [hnorm] using hhold hγ (-a) (-b)
  · rcases BoundaryGraphChart.matchesCylinder_iff.mp hmatch with ⟨hmatch1, hmatch2⟩
    have hmatch_ball : ∀ y ∈ boundaryCylinder 3 r₀ M,
        C.fromCoord y ∈ ball x₀ R ↔ C.profile (tangentialCoord y) < verticalCoord y := fun y hy ↦ by
      have hmem := Set.ext_iff.mp hmatch1 y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hy, and_true, true_and] at hmem
      exact hmem
    have hmatch_front : ∀ y ∈ boundaryCylinder 3 r₀ M,
        C.fromCoord y ∈ frontier (ball x₀ R) ↔
          verticalCoord y = C.profile (tangentialCoord y) := fun y hy ↦ by
      have hmem := Set.ext_iff.mp hmatch2 y
      simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq, hy, and_true, true_and] at hmem
      exact hmem
    rw [BoundaryGraphChart.matchesCylinder_iff, hfront_eq]
    constructor
    · ext y
      simp only [mem_inter_iff, C'.mem_image_toCoord, mem_ofPred_eq, hC'_from]
      refine ⟨fun ⟨hcompl, hy⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hlt⟩ ↦ ⟨?_, hy⟩⟩
      · have hny : -y ∈ boundaryCylinder 3 r₀ M := mem_boundaryCylinder_neg_iff.mpr hy
        have hnot_ball : C.fromCoord (-y) ∉ ball x₀ R :=
          fun hb ↦ hcompl (ball_subset_closedBall hb)
        have hnot_front : C.fromCoord (-y) ∉ frontier (ball x₀ R) := by
          rw [frontier_ball x₀ hR.ne']
          exact fun hs ↦ hcompl (sphere_subset_closedBall hs)
        have hle : verticalCoord (-y) ≤ C.profile (tangentialCoord (-y)) :=
          not_lt.mp ((hmatch_ball (-y) hny).not.mp hnot_ball)
        have hne : verticalCoord (-y) ≠ C.profile (tangentialCoord (-y)) :=
          (hmatch_front (-y) hny).not.mp hnot_front
        have hlt_neg : verticalCoord (-y) < C.profile (tangentialCoord (-y)) :=
          lt_of_le_of_ne hle hne
        rw [verticalCoord_neg, tangentialCoord_neg] at hlt_neg
        change -C.profile (-tangentialCoord y) < verticalCoord y
        linarith
      · have hny : -y ∈ boundaryCylinder 3 r₀ M := mem_boundaryCylinder_neg_iff.mpr hy
        change -C.profile (-tangentialCoord y) < verticalCoord y at hlt
        have hlt_neg : verticalCoord (-y) < C.profile (tangentialCoord (-y)) := by
          rw [verticalCoord_neg, tangentialCoord_neg]; linarith
        intro hcb
        rcases lt_or_eq_of_le (mem_closedBall.mp hcb) with hdist_lt | hdist_eq
        · exact hlt_neg.not_gt ((hmatch_ball (-y) hny).mp hdist_lt)
        · have hsf : C.fromCoord (-y) ∈ frontier (ball x₀ R) := by
            rw [frontier_ball x₀ hR.ne']; exact hdist_eq
          exact hlt_neg.ne ((hmatch_front (-y) hny).mp hsf)
    · ext y
      simp only [mem_inter_iff, C'.mem_image_toCoord, mem_ofPred_eq, hC'_from]
      refine ⟨fun ⟨hf, hy⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, heq⟩ ↦ ⟨?_, hy⟩⟩
      · have hny : -y ∈ boundaryCylinder 3 r₀ M := mem_boundaryCylinder_neg_iff.mpr hy
        have h := (hmatch_front (-y) hny).mp hf
        rw [verticalCoord_neg, tangentialCoord_neg] at h
        change verticalCoord y = -C.profile (-tangentialCoord y)
        linarith
      · have hny : -y ∈ boundaryCylinder 3 r₀ M := mem_boundaryCylinder_neg_iff.mpr hy
        change verticalCoord y = -C.profile (-tangentialCoord y) at heq
        refine (hmatch_front (-y) hny).mpr ?_
        rw [verticalCoord_neg, tangentialCoord_neg]
        linarith

end BoundaryRegularity

/-! ### Exterior domain predicates -/

section ExteriorDomains

variable {n : ℕ}

/-- An open set $\Omega \subseteq \mathbb{R}^n$ is an *exterior open set* if its complement
$\Omega^c$ is compact and nonempty. -/
def IsExteriorOpenSet (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ IsCompact Ωᶜ ∧ Ωᶜ.Nonempty

/-- Characterization of `IsExteriorOpenSet`. -/
@[simp, grind =]
theorem isExteriorOpenSet_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsExteriorOpenSet Ω ↔ IsOpen Ω ∧ IsCompact Ωᶜ ∧ Ωᶜ.Nonempty :=
  Iff.rfl

/-- Every exterior open set is open. -/
theorem IsExteriorOpenSet.isOpen {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsExteriorOpenSet Ω) : IsOpen Ω :=
  h.1

/-- The complement of an exterior open set is compact. -/
theorem IsExteriorOpenSet.isCompact_compl {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsExteriorOpenSet Ω) : IsCompact Ωᶜ :=
  h.2.1

/-- The complement (obstacle) of an exterior open set is nonempty. -/
theorem IsExteriorOpenSet.compl_nonempty {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsExteriorOpenSet Ω) : Ωᶜ.Nonempty :=
  h.2.2

/-- Every exterior open set $\Omega \subseteq \mathbb{R}^n$ contains the exterior complement
$(\overline{B}(0, R))^c$ for some radius $R > 0$. -/
theorem IsExteriorOpenSet.exists_closedBall_compl_subset {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsExteriorOpenSet Ω) :
    ∃ R > 0, (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ⊆ Ω := by
  obtain ⟨R₀, hR₀⟩ := h.isCompact_compl.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  refine ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  exact compl_subset_comm.mp (hR₀.trans (closedBall_subset_closedBall (le_max_left _ _)))

/-- An exterior $C^{k,\gamma}$ domain $\Omega \subseteq \mathbb{R}^n$ is a connected exterior open
set whose boundary is uniformly $C^{k,\gamma}$ for some chart parameters $(r_0, M)$. -/
def IsExteriorCkHolderDomain (k : ℕ) (γ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsExteriorOpenSet Ω ∧ IsConnected Ω ∧ ∃ r₀ M : ℝ, HasCkHolderBoundary k γ r₀ M Ω

/-- Characterization of `IsExteriorCkHolderDomain`. -/
@[simp, grind =]
theorem isExteriorCkHolderDomain_iff {k : ℕ} {γ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsExteriorCkHolderDomain k γ Ω ↔
      IsExteriorOpenSet Ω ∧ IsConnected Ω ∧ ∃ r₀ M : ℝ, HasCkHolderBoundary k γ r₀ M Ω :=
  Iff.rfl

/-- Every exterior $C^{k,\gamma}$ domain is an exterior open set. -/
theorem IsExteriorCkHolderDomain.isExteriorOpenSet {k : ℕ} {γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsExteriorCkHolderDomain k γ Ω) :
    IsExteriorOpenSet Ω :=
  h.1

/-- Every exterior $C^{k,\gamma}$ domain is open. -/
theorem IsExteriorCkHolderDomain.isOpen {k : ℕ} {γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsExteriorCkHolderDomain k γ Ω) :
    IsOpen Ω :=
  h.1.isOpen

/-- Every exterior $C^{k,\gamma}$ domain is connected. -/
theorem IsExteriorCkHolderDomain.isConnected {k : ℕ} {γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsExteriorCkHolderDomain k γ Ω) :
    IsConnected Ω :=
  h.2.1

/-- Every exterior $C^{k,\gamma}$ domain admits uniform $C^{k,\gamma}$ boundary charts. -/
theorem IsExteriorCkHolderDomain.hasCkHolderBoundary {k : ℕ} {γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsExteriorCkHolderDomain k γ Ω) :
    ∃ r₀ M : ℝ, HasCkHolderBoundary k γ r₀ M Ω :=
  h.2.2

/-- Every exterior $C^{k,\gamma}$ domain admits uniform Lipschitz boundary charts. -/
theorem IsExteriorCkHolderDomain.hasLipschitzBoundary {k : ℕ} {γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (h : IsExteriorCkHolderDomain k γ Ω) :
    ∃ r₀ M : ℝ, HasLipschitzBoundary r₀ M Ω := by
  obtain ⟨r₀, M, hck⟩ := h.hasCkHolderBoundary
  exact ⟨r₀, M, hck.hasLipschitzBoundary⟩

/-- Every exterior $C^{k,\gamma}$ domain in $\mathbb{R}^n$ with $k \ge 2$ is an exterior $C^{1,1}$
domain. -/
theorem isExteriorCkHolderDomain_to_c11_of_two_le {k : ℕ} {γ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hk : 2 ≤ k) (hΩ : IsExteriorCkHolderDomain k γ Ω) :
    IsExteriorCkHolderDomain 1 1 Ω := by
  obtain ⟨hext, hconn, r₀, M, hck⟩ := hΩ
  exact ⟨hext, hconn, r₀, M, hasCkHolderBoundary_to_c11_of_two_le hk hck⟩

/-- Every exterior $C^3$ domain ($k = 3$, $\gamma = 0$) in $\mathbb{R}^n$ is an exterior $C^{1,1}$
domain ($k = 1$, $\gamma = 1$). -/
theorem isExteriorCkHolderDomain_to_c11_of_c3 {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsExteriorCkHolderDomain 3 0 Ω) :
    IsExteriorCkHolderDomain 1 1 Ω :=
  isExteriorCkHolderDomain_to_c11_of_two_le (by omega) hΩ

end ExteriorDomains

/-! ### Truncated domains and spherical shells -/

section GeometricRegions

variable {n : ℕ}

/-- The truncated domain $\Omega_R = \Omega \cap B(0, R)$ of radius $R$ inside $\mathbb{R}^n$. -/
def truncatedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Ω ∩ ball 0 R

/-- Set-level unfolding of `truncatedDomain`. -/
theorem truncatedDomain_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ) :
    truncatedDomain Ω R = Ω ∩ ball 0 R := by
  rfl

/-- Membership characterization for `truncatedDomain`. -/
@[simp, grind =]
theorem mem_truncatedDomain {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ truncatedDomain Ω R ↔ x ∈ Ω ∧ ‖x‖ < R := by
  simp [truncatedDomain_def]

/-- Truncation of an open set is open. -/
theorem isOpen_truncatedDomain {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (R : ℝ) :
    IsOpen (truncatedDomain Ω R) :=
  hΩ.inter isOpen_ball

/-- The truncated domain $\Omega_R$ is a subset of $\Omega$. -/
theorem truncatedDomain_subset (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ) :
    truncatedDomain Ω R ⊆ Ω :=
  inter_subset_left

/-- The truncated domain $\Omega_R$ is contained in $B(0, R)$. -/
theorem truncatedDomain_subset_ball (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ) :
    truncatedDomain Ω R ⊆ ball 0 R :=
  inter_subset_right

/-- Truncated domains are monotone in the truncation radius. -/
theorem truncatedDomain_mono (Ω : Set (EuclideanSpace ℝ (Fin n))) {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) :
    truncatedDomain Ω R₁ ⊆ truncatedDomain Ω R₂ :=
  inter_subset_inter_right Ω (ball_subset_ball h)

/-- Every truncated domain $\Omega_R$ is bounded. -/
theorem isBounded_truncatedDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ) :
    Bornology.IsBounded (truncatedDomain Ω R) :=
  isBounded_ball.subset (truncatedDomain_subset_ball Ω R)

/-- Every truncated domain $\Omega_R$ has finite Lebesgue measure. -/
theorem volume_truncatedDomain_lt_top (Ω : Set (EuclideanSpace ℝ (Fin n))) (R : ℝ) :
    volume (truncatedDomain Ω R) < ⊤ :=
  (measure_mono (truncatedDomain_subset_ball Ω R)).trans_lt measure_ball_lt_top

/-- The open spherical shell $\{x \in \mathbb{R}^n : r_1 < \|x\| < r_2\}$. -/
def sphericalShell (n : ℕ) (r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | r₁ < ‖x‖ ∧ ‖x‖ < r₂}

/-- Set-level unfolding of `sphericalShell`. -/
theorem sphericalShell_def (n : ℕ) (r₁ r₂ : ℝ) :
    sphericalShell n r₁ r₂ = {x | r₁ < ‖x‖ ∧ ‖x‖ < r₂} := by
  rfl

/-- Membership characterization for `sphericalShell`. -/
@[simp, grind =]
theorem mem_sphericalShell {r₁ r₂ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sphericalShell n r₁ r₂ ↔ r₁ < ‖x‖ ∧ ‖x‖ < r₂ := by
  rfl

/-- Every spherical shell in $\mathbb{R}^n$ is open. -/
theorem isOpen_sphericalShell (n : ℕ) (r₁ r₂ : ℝ) : IsOpen (sphericalShell n r₁ r₂) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Every spherical shell $\{r_1 < \|x\| < r_2\}$ is contained in $B(0, r_2)$. -/
theorem sphericalShell_subset_ball (n : ℕ) (r₁ r₂ : ℝ) :
    sphericalShell n r₁ r₂ ⊆ ball 0 r₂ := fun _ hx ↦ by
  simpa using hx.2

/-- Every spherical shell $\{r_1 < \|x\| < r_2\}$ is contained in $(\overline{B}(0, r_1))^c$. -/
theorem sphericalShell_subset_compl_closedBall (n : ℕ) (r₁ r₂ : ℝ) :
    sphericalShell n r₁ r₂ ⊆ (closedBall 0 r₁)ᶜ := fun _ hx ↦ by
  simpa using hx.1

private lemma norm_euclideanSingle_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i

/-- For $n > 0$ and $0 \le r_1 < r_2$, the open spherical shell $\{r_1 < \|x\| < r_2\}$ is
nonempty. -/
theorem sphericalShell_nonempty_of_lt (hn : 0 < n) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    (sphericalShell n r₁ r₂).Nonempty := by
  let x : EuclideanSpace ℝ (Fin n) := ((r₁ + r₂) / 2) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  refine ⟨x, ?_⟩
  have hmid : 0 ≤ (r₁ + r₂) / 2 := by linarith
  have hx_norm : ‖x‖ = (r₁ + r₂) / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hmid, norm_euclideanSingle_one, mul_one]
  rw [mem_sphericalShell, hx_norm]
  constructor <;> linarith

/-- For $n > 0$ and $0 \le r_1 < r_2$, the open spherical shell $\{r_1 < \|x\| < r_2\}$ has
strictly positive Lebesgue measure. -/
theorem volume_sphericalShell_pos (hn : 0 < n) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ < r₂) :
    0 < volume (sphericalShell n r₁ r₂) :=
  (isOpen_sphericalShell n r₁ r₂).measure_pos volume (sphericalShell_nonempty_of_lt hn hr₁ h)

/-- Every spherical shell has finite Lebesgue measure. -/
theorem volume_sphericalShell_lt_top (n : ℕ) (r₁ r₂ : ℝ) :
    volume (sphericalShell n r₁ r₂) < ⊤ :=
  (measure_mono (sphericalShell_subset_ball n r₁ r₂)).trans_lt measure_ball_lt_top

/-- For every exterior open set $\Omega \subseteq \mathbb{R}^n$ with $n > 0$, there exists $R_0 > 0$
such that $\Omega_R$ is nonempty for all $R > R_0$. -/
theorem truncatedDomain_nonempty_of_large (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsExteriorOpenSet Ω) :
    ∃ R₀ > 0, ∀ R > R₀, (truncatedDomain Ω R).Nonempty := by
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := hΩ.exists_closedBall_compl_subset
  refine ⟨R₀, hR₀_pos, fun R hR ↦ ?_⟩
  obtain ⟨x, hx⟩ := sphericalShell_nonempty_of_lt hn hR₀_pos.le hR
  exact ⟨x, hR₀_sub (sphericalShell_subset_compl_closedBall n R₀ R hx),
    sphericalShell_subset_ball n R₀ R hx⟩

end GeometricRegions

/-! ### Measure-theoretic exterior rigidity -/

section ExteriorMeasureRigidity

/-- Every exterior open set $\Omega \subseteq \mathbb{R}^n$ ($n > 0$) has infinite Lebesgue
measure. -/
theorem volume_eq_top_of_isExteriorOpenSet {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsExteriorOpenSet Ω) :
    volume Ω = ⊤ := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), 0, ?_⟩⟩
    intro h0
    have hnorm := congrArg norm h0
    rw [norm_euclideanSingle_one, norm_zero] at hnorm
    exact one_ne_zero hnorm
  obtain ⟨R, _, hR⟩ := hΩ.exists_closedBall_compl_subset
  have huniv : volume (univ : Set (EuclideanSpace ℝ (Fin n))) = ⊤ :=
    measure_univ_of_isAddLeftInvariant volume
  have hcompl : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ = ⊤ := by
    by_contra hlt
    rw [← Ne, ← lt_top_iff_ne_top] at hlt
    have hle := measure_union_le (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
      (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ
    rw [union_compl_self, huniv] at hle
    exact (hle.trans_lt (ENNReal.add_lt_top.mpr ⟨measure_closedBall_lt_top, hlt⟩)).false
  exact top_unique (hcompl ▸ measure_mono hR)

/-- On an exterior open set $\Omega \subseteq \mathbb{R}^n$ ($n > 0$), any vector $c \in E$ such
that a function $u \in L^r(\Omega; E)$ ($0 < r < \infty$) satisfies $u = c$ almost everywhere on
$\Omega$ must vanish ($c = 0$). -/
theorem eq_zero_of_ae_eq_const_of_memLp_exterior {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsExteriorOpenSet Ω)
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → E} {c : E}
    (hu : MemLp u r (volume.restrict Ω))
    (hc : u =ᵐ[volume.restrict Ω] fun _ ↦ c) :
    c = 0 := by
  have hc_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) r (volume.restrict Ω) := hu.ae_eq hc
  by_contra hc_ne
  have hvol : (volume.restrict Ω : Measure (EuclideanSpace ℝ (Fin n))) univ = ⊤ := by
    rw [Measure.restrict_apply_univ, volume_eq_top_of_isExteriorOpenSet hn hΩ]
  have hμ_ne0 : (volume.restrict Ω : Measure (EuclideanSpace ℝ (Fin n))) ≠ 0 := by
    intro h0
    have htop := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin n)) ↦ ν univ) h0
    simp [hvol] at htop
  have heq := eLpNorm_const c hr0 hμ_ne0
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  rw [hvol, ENNReal.top_rpow_of_pos (one_div_pos.mpr hr_pos),
    ENNReal.mul_top (eNorm_ne_zero.mpr hc_ne)] at heq
  exact hc_mem.eLpNorm_ne_top heq

/-- On an exterior open set $\Omega \subseteq \mathbb{R}^n$ ($n > 0$), any function
$u \in L^r(\Omega; E)$ ($0 < r < \infty$) that is almost everywhere constant on $\Omega$ vanishes
almost everywhere on $\Omega$. -/
theorem ae_eq_zero_of_ae_eq_const_of_memLp_exterior {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsExteriorOpenSet Ω)
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ⊤)
    {u : EuclideanSpace ℝ (Fin n) → E} {c : E}
    (hu : MemLp u r (volume.restrict Ω))
    (hc : u =ᵐ[volume.restrict Ω] fun _ ↦ c) :
    u =ᵐ[volume.restrict Ω] 0 := by
  have hc0 : c = 0 := eq_zero_of_ae_eq_const_of_memLp_exterior hn hΩ hr0 hrtop hu hc
  simpa [hc0, Pi.zero_def] using hc

end ExteriorMeasureRigidity

/-! ### Positive and negative domain witnesses -/

section Witnesses

/-- Positive witness: for every $R \ge 0$, the exterior complement $(\overline{B}(0, R))^c
\subseteq \mathbb{R}^n$ is an exterior open set. -/
theorem isExteriorOpenSet_compl_closedBall {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    IsExteriorOpenSet (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ :=
  ⟨isClosed_closedBall.isOpen_compl,
    by simpa using isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
    ⟨0, by simp [hR]⟩⟩

/-- For every dimension $n \ge 2$, center $x_0 \in \mathbb{R}^n$, and radius $R \in \mathbb{R}$,
the exterior complement $(\overline{B}(x_0, R))^c$ is connected. -/
theorem isConnected_compl_closedBall {n : ℕ} (hn : 2 ≤ n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    IsConnected (closedBall x₀ R)ᶜ := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)
  exact (TauCeti.isPathConnected_compl_closedBall hrank x₀ R).isConnected

/-- Positive witness: for every radius $R \in \mathbb{R}$, the exterior complement
$(\overline{B}(0, R))^c \subset \mathbb{R}^3$ is connected. -/
theorem isConnected_compl_closedBall3 (R : ℝ) :
    IsConnected (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ :=
  isConnected_compl_closedBall (by omega) 0 R

/-- Positive witness: for every $R > 0$, $k \ge 1$, and $\gamma \in [0, 1]$, the exterior
complement $(\overline{B}(0, R))^c \subset \mathbb{R}^3$ is an exterior $C^{k,\gamma}$ domain. -/
theorem isExteriorCkHolderDomain_compl_closedBall3 {R : ℝ} (hR : 0 < R) {k : ℕ} {γ : ℝ}
    (hk : 1 ≤ k) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    IsExteriorCkHolderDomain k γ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ :=
  ⟨isExteriorOpenSet_compl_closedBall hR.le, isConnected_compl_closedBall3 R,
    exists_hasCkHolderBoundary_compl_closedBall3 hR hk hγ₀ hγ₁⟩

/-- Negative witness: the whole space $\mathbb{R}^n$ is not an exterior open set (its complement is
empty). -/
theorem not_isExteriorOpenSet_univ {n : ℕ} :
    ¬ IsExteriorOpenSet (univ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro h
  rcases h.compl_nonempty with ⟨x, hx⟩
  exact hx (mem_univ x)

/-- Negative witness: for $n > 0$ and any radius $R \in \mathbb{R}$, the open ball $B(0, R)
\subseteq \mathbb{R}^n$ is not an exterior open set (its complement is unbounded, hence not
compact). -/
theorem not_isExteriorOpenSet_ball {n : ℕ} (hn : 0 < n) (R : ℝ) :
    ¬ IsExteriorOpenSet (ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
  intro h
  obtain ⟨M, hM⟩ := h.isCompact_compl.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let r : ℝ := max R (max M 0) + 1
  let x : EuclideanSpace ℝ (Fin n) := r • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have hx_norm : ‖x‖ = r := by
    have hr_nn : 0 ≤ r := by
      dsimp [r]; linarith [le_max_right M 0, le_max_right R (max M 0)]
    rw [norm_smul, Real.norm_of_nonneg hr_nn, norm_euclideanSingle_one, mul_one]
  have hx_compl : x ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ := by
    rw [mem_compl_iff, mem_ball_zero_iff, hx_norm, not_lt]
    dsimp [r]
    linarith [le_max_left R (max M 0)]
  have hx_le : ‖x‖ ≤ M := mem_closedBall_zero_iff.mp (hM hx_compl)
  rw [hx_norm] at hx_le
  dsimp [r] at hx_le
  linarith [le_max_left M 0, le_max_right R (max M 0)]

/-- Negative witness: for every $k \in \mathbb{N}$ and $\gamma, R \in \mathbb{R}$, the open ball
$B(0, R) \subset \mathbb{R}^3$ is not an exterior $C^{k,\gamma}$ domain. -/
theorem not_isExteriorCkHolderDomain_ball3 (k : ℕ) (γ R : ℝ) :
    ¬ IsExteriorCkHolderDomain k γ (ball (0 : EuclideanSpace ℝ (Fin 3)) R) :=
  fun h ↦ not_isExteriorOpenSet_ball (by omega) R h.isExteriorOpenSet

end Witnesses

end TauCeti.PDE
