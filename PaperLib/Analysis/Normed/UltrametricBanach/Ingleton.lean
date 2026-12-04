/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Topology.MetricSpace.SphericallyComplete

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.Pi
import TauCeti.Analysis.Normed.Group.Quotient
import TauCeti.Analysis.Normed.Module.Quotient

/-!
# Ingleton's Ultrametric Hahn–Banach Theorem and Dual Separation

This module establishes Cauchy completeness of spherically complete pseudometric spaces, defines
ultrametric seminorms on modules over seminormed rings, and proves Ingleton's non-Archimedean
Hahn–Banach theorem together with its operator-norm, support-functional, quotient-separation, and
biorthogonal-system consequences over spherically complete ultrametric fields.

## Main definitions

* `PaperLib.Seminorm.IsUltrametric`: predicate characterizing ultrametric (non-Archimedean)
  seminorms satisfying `p (x + y) ≤ max (p x) (p y)`.

## Main results

* `PaperLib.SphericallyCompleteSpace.completeSpace`,
  `PaperLib.SphericallyCompleteSpace.toCompleteSpace`: every spherically complete pseudometric
  space is Cauchy complete.
* `PaperLib.Seminorm.isUltrametric_def`, `PaperLib.Seminorm.isUltrametric_iff`,
  `PaperLib.Seminorm.IsUltrametric.map_sub_le_max`, `PaperLib.Seminorm.IsUltrametric.zero`,
  `PaperLib.Seminorm.IsUltrametric.sup`, `PaperLib.Seminorm.IsUltrametric.smul`,
  `PaperLib.Seminorm.isUltrametric_normSeminorm`: basic API and closure properties for ultrametric
  seminorms.
* `PaperLib.Seminorm.IsUltrametric.exists_extension_of_sphericallyComplete`: Ingleton's ultrametric
  Hahn–Banach extension theorem for linear functionals dominated by an ultrametric seminorm.
* `PaperLib.StrongDual.exists_extension_norm_eq_of_sphericallyComplete`,
  `PaperLib.LinearIsometry.exists_extension_norm_eq_of_sphericallyComplete`: norm-preserving
  extensions of continuous linear functionals from submodules and along linear isometries.
* `PaperLib.StrongDual.exists_eq_one_norm_inv_of_sphericallyComplete`,
  `PaperLib.StrongDual.exists_eq_one_norm_inv_of_ne_zero`,
  `PaperLib.NormedSpace.separatingDual_of_sphericallyComplete`,
  `PaperLib.Submodule.exists_dual_eq_one_norm_inv_of_sphericallyComplete`,
  `PaperLib.Submodule.exists_dual_forall_mem_eq_zero_eq_one_of_sphericallyComplete`: norm-attaining
  support functionals, separating continuous duals, and norm-sharp separation from closed
  submodules.
* `PaperLib.LinearIndependent.exists_biorthogonal_vector`,
  `PaperLib.LinearIndependent.exists_biorthogonal_vector_strongDual`,
  `PaperLib.LinearIndependent.exists_biorthogonal_strongDual_of_sphericallyComplete`: finite
  biorthogonal systems of vectors and continuous linear functionals.
* `PaperLib.Padic.exists_strongDual_fin_two_eq_one_norm_eq`,
  `PaperLib.Padic.exists_biorthogonal_strongDual_fin_two`,
  `PaperLib.Real.not_isUltrametricDist`,
  `PaperLib.Seminorm.not_isUltrametric_normSeminorm_real`: concrete `p`-adic witnesses on
  `Fin 2 → ℚ_[p]` and Archimedean counterexamples on `ℝ`.

## References

* A. W. Ingleton, *The Hahn–Banach theorem for non-Archimedean-valued fields*,
  Math. Proc. Cambridge Philos. Soc. 48 (1952), 41–45, DOI: 10.1017/s0305004100027353.
* C. Perez-Garcia and W. H. Schikhof, *Locally Convex Spaces over Non-Archimedean Valued Fields*,
  Cambridge University Press, 2010, DOI: 10.1017/cbo9780511729959.
* W. H. Schikhof, *Ultrametric Calculus*, Cambridge University Press, 1985,
  DOI: 10.1017/cbo9780511623844.
-/

public section

namespace PaperLib

open Filter Function Metric Set Submodule
open scoped NNReal Topology

/-! ### 1. Completeness of spherically complete pseudometric spaces -/

namespace SphericallyCompleteSpace

/-- Every spherically complete pseudometric space is Cauchy complete. -/
theorem completeSpace {α : Type*} [PseudoMetricSpace α]
    [TauCeti.SphericallyCompleteSpace α] : CompleteSpace α := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n ↦ (1 / 2 : ℝ) ^ (n + 1))
    (fun _ ↦ by positivity) fun u hu ↦ ?_
  have hr : ∀ n : ℕ, 0 ≤ (1 / 2 : ℝ) ^ n := fun _ ↦ by positivity
  have hanti : Antitone fun n ↦ closedBall (u n) ((1 / 2 : ℝ) ^ n) := by
    refine antitone_nat_of_succ_le fun n x hx ↦ ?_
    rw [mem_closedBall] at hx ⊢
    have hstep : dist (u (n + 1)) (u n) < (1 / 2 : ℝ) ^ (n + 1) :=
      hu n (n + 1) n (Nat.le_succ n) le_rfl
    calc
      dist x (u n) ≤ dist x (u (n + 1)) + dist (u (n + 1)) (u n) := dist_triangle _ _ _
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) := add_le_add hx hstep.le
      _ = (1 / 2 : ℝ) ^ n := by ring
  obtain ⟨a, ha⟩ := TauCeti.SphericallyCompleteSpace.nonempty_iInter_closedBall hr hanti
  refine ⟨a, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hmem : dist a (u n) ≤ (1 / 2 : ℝ) ^ n := mem_closedBall.1 (Set.mem_iInter.1 ha n)
  exact (dist_comm (u n) a ▸ hmem).trans_lt (hN n hn)

/-- Scoped `CompleteSpace` instance for spherically complete pseudometric spaces. -/
scoped instance (priority := 100) toCompleteSpace {α : Type*}
    [PseudoMetricSpace α] [TauCeti.SphericallyCompleteSpace α] : CompleteSpace α :=
  completeSpace

end SphericallyCompleteSpace

/-! ### 2. Ultrametric seminorms and Ingleton's Hahn–Banach theorem -/

namespace Seminorm

section Defs

variable {𝕜 E : Type*} [SeminormedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- A seminorm `p` on a `𝕜`-module `E` is *ultrametric* (or non-Archimedean) if
`p (x + y) ≤ max (p x) (p y)` for all `x, y : E`. -/
def IsUltrametric (p : Seminorm 𝕜 E) : Prop :=
  ∀ x y : E, p (x + y) ≤ max (p x) (p y)

/-- Definitional equality unfolding `PaperLib.Seminorm.IsUltrametric`. -/
theorem isUltrametric_def (p : Seminorm 𝕜 E) :
    IsUltrametric p = ∀ x y : E, p (x + y) ≤ max (p x) (p y) := by
  unfold IsUltrametric
  rfl

/-- Characterization of `PaperLib.Seminorm.IsUltrametric` by the strong triangle inequality. -/
@[grind =]
theorem isUltrametric_iff {p : Seminorm 𝕜 E} :
    IsUltrametric p ↔ ∀ x y : E, p (x + y) ≤ max (p x) (p y) := by
  unfold IsUltrametric
  rfl

/-- An ultrametric seminorm satisfies `p (x - y) ≤ max (p x) (p y)`. -/
theorem IsUltrametric.map_sub_le_max {p : Seminorm 𝕜 E} (hp : IsUltrametric p) (x y : E) :
    p (x - y) ≤ max (p x) (p y) := by
  rw [isUltrametric_iff] at hp
  simpa only [sub_eq_add_neg, map_neg_eq_map] using hp x (-y)

/-- The zero seminorm is ultrametric. -/
theorem IsUltrametric.zero : IsUltrametric (0 : Seminorm 𝕜 E) := by
  rw [isUltrametric_iff]
  intro x y
  simp

/-- The pointwise maximum of two ultrametric seminorms is ultrametric. -/
theorem IsUltrametric.sup {p q : Seminorm 𝕜 E} (hp : IsUltrametric p) (hq : IsUltrametric q) :
    IsUltrametric (p ⊔ q) := by
  rw [isUltrametric_iff] at hp hq ⊢
  intro x y
  simp only [_root_.Seminorm.sup_apply]
  exact max_le
    ((hp x y).trans (max_le_max (le_max_left _ _) (le_max_left _ _)))
    ((hq x y).trans (max_le_max (le_max_right _ _) (le_max_right _ _)))

/-- Scaling an ultrametric seminorm by a nonnegative real scalar preserves ultrametricity. -/
theorem IsUltrametric.smul {p : Seminorm 𝕜 E} (hp : IsUltrametric p) (c : ℝ≥0) :
    IsUltrametric (c • p) := by
  rw [isUltrametric_iff] at hp ⊢
  intro x y
  simp only [smul_apply, NNReal.smul_def, smul_eq_mul,
    ← mul_max_of_nonneg _ _ c.coe_nonneg]
  exact mul_le_mul_of_nonneg_left (hp x y) c.coe_nonneg

end Defs

section NormSeminorm

/-- On an ultrametric seminormed space, the canonical `normSeminorm` is ultrametric. -/
theorem isUltrametric_normSeminorm {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [IsUltrametricDist E] : IsUltrametric (normSeminorm 𝕜 E) := by
  rw [isUltrametric_iff]
  exact fun x y ↦ IsUltrametricDist.norm_add_le_max x y

end NormSeminorm

section Ingleton

section BallNested

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- Nestedness of the Ingleton closed balls `B y = Metric.closedBall (f y) (p (x₀ - y))` with
respect to the radii `p (x₀ - y)`. -/
private lemma IsUltrametric.closedBall_subset_of_le {p : Seminorm 𝕜 E} (hp : IsUltrametric p)
    {f : E →ₗ.[𝕜] 𝕜} (hf : ∀ x : f.domain, ‖f x‖ ≤ p x) {x₀ : E} {y y' : f.domain}
    (hle : p (x₀ - y) ≤ p (x₀ - y')) :
    Metric.closedBall (f y) (p (x₀ - y)) ⊆ Metric.closedBall (f y') (p (x₀ - y')) := by
  have hmem : f y ∈ Metric.closedBall (f y') (p (x₀ - y')) := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← f.map_sub]
    refine (hf (y - y')).trans ?_
    have heq : ((y - y' : f.domain) : E) = (x₀ - y') - (x₀ - y) := by
      simp only [AddSubgroupClass.coe_sub]
      abel
    rw [heq]
    exact (hp.map_sub_le_max (x₀ - y') (x₀ - y)).trans (max_eq_left hle).le
  rw [IsUltrametricDist.closedBall_eq_of_mem hmem]
  exact Metric.closedBall_subset_closedBall hle

end BallNested

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜]
  [TauCeti.SphericallyCompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- One-dimensional extension step for Ingleton's theorem: given a partial linear functional `f`
dominated by an ultrametric seminorm `p` and `x₀ : E`, there is a scalar `c : 𝕜` lying in every
closed ball `Metric.closedBall (f y) (p (x₀ - y))` for `y : f.domain`. -/
private lemma IsUltrametric.exists_mem_closedBall_domain {p : Seminorm 𝕜 E} (hp : IsUltrametric p)
    {f : E →ₗ.[𝕜] 𝕜} (hf : ∀ x : f.domain, ‖f x‖ ≤ p x) (x₀ : E) :
    ∃ c : 𝕜, ∀ y : f.domain, c ∈ Metric.closedBall (f y) (p (x₀ - y)) := by
  by_cases hatt : ∃ y₀ : f.domain, ∀ y : f.domain, p (x₀ - y₀) ≤ p (x₀ - y)
  · obtain ⟨y₀, hy₀⟩ := hatt
    exact ⟨f y₀, fun y ↦ hp.closedBall_subset_of_le hf (hy₀ y)
      (Metric.mem_closedBall_self (apply_nonneg p _))⟩
  · push Not at hatt
    let D : Set ℝ := range fun y : f.domain ↦ p (x₀ - y)
    have hD_ne : D.Nonempty := ⟨p (x₀ - (0 : f.domain)), 0, rfl⟩
    have hD_bdd : BddBelow D := ⟨0, by rintro _ ⟨y, rfl⟩; exact apply_nonneg p _⟩
    have hlt_inf (y : f.domain) : sInf D < p (x₀ - y) := by
      refine lt_of_le_of_ne (csInf_le hD_bdd ⟨y, rfl⟩) fun heq ↦ ?_
      obtain ⟨y', hy'⟩ := hatt y
      exact hy'.not_ge (heq ▸ csInf_le hD_bdd ⟨y', rfl⟩)
    obtain ⟨r, hr_anti, hr_lim, hr_mem⟩ := exists_seq_tendsto_sInf hD_ne hD_bdd
    choose u hu using hr_mem
    have hu_eq (n : ℕ) : p (x₀ - u n) = r n := hu n
    have hballs : Antitone fun n ↦ Metric.closedBall (f (u n)) (p (x₀ - u n)) := fun m n hmn ↦
      hp.closedBall_subset_of_le hf (by rw [hu_eq n, hu_eq m]; exact hr_anti hmn)
    obtain ⟨c, hc⟩ := TauCeti.SphericallyCompleteSpace.nonempty_iInter_closedBall
      (fun n ↦ apply_nonneg p _) hballs
    refine ⟨c, fun y ↦ ?_⟩
    obtain ⟨n, hn⟩ := (hr_lim.eventually (gt_mem_nhds (hlt_inf y))).exists
    exact hp.closedBall_subset_of_le hf (hu_eq n ▸ hn.le) (Set.mem_iInter.1 hc n)

/-- One-step `LinearPMap` extension in Ingleton's theorem. -/
private lemma IsUltrametric.step_linearPMap {p : Seminorm 𝕜 E} (hp : IsUltrametric p)
    {f : E →ₗ.[𝕜] 𝕜} (hf : ∀ x : f.domain, ‖f x‖ ≤ p x) (hdom : f.domain ≠ ⊤) :
    ∃ g : E →ₗ.[𝕜] 𝕜, f < g ∧ ∀ x : g.domain, ‖g x‖ ≤ p x := by
  obtain ⟨x₀, -, hx₀⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.2 hdom)
  obtain ⟨c, hc⟩ := hp.exists_mem_closedBall_domain hf x₀
  refine ⟨f.supSpanSingleton x₀ c hx₀, ?_, ?_⟩
  · refine lt_iff_le_not_ge.2 ⟨f.left_le_sup _ _, fun hge ↦ hx₀ ?_⟩
    have hsub := LinearPMap.domain_mono.monotone hge
    rw [LinearPMap.domain_supSpanSingleton, sup_le_iff, span_le, singleton_subset_iff] at hsub
    exact hsub.2
  · rintro ⟨z, hz⟩
    rcases mem_sup.1 hz with ⟨y, hy, w, hw, rfl⟩
    rcases mem_span_singleton.1 hw with ⟨a, rfl⟩
    rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hy]
    simp only [RingHom.id_apply, smul_eq_mul]
    change _ ≤ p (y + a • x₀)
    by_cases ha : a = 0
    · subst ha
      simpa using hf ⟨y, hy⟩
    · let y' : f.domain := -(a⁻¹ • ⟨y, hy⟩)
      have hcy' : ‖c - f y'‖ ≤ p (x₀ - y') := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hc y'
      have hfy' : f y' = -(a⁻¹ * f ⟨y, hy⟩) := by
        rw [show y' = -(a⁻¹ • ⟨y, hy⟩) from rfl, f.map_neg, f.map_smul, smul_eq_mul]
      have hval : f ⟨y, hy⟩ + a * c = a * (c - f y') := by
        rw [hfy', sub_neg_eq_add, mul_add, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, add_comm]
      have hvec : y + a • x₀ = a • (x₀ - (y' : E)) := by
        have hy'E : (y' : E) = -(a⁻¹ • y) := rfl
        rw [hy'E, sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul, add_comm]
      rw [hval, hvec, norm_mul, map_smul_eq_mul]
      exact mul_le_mul_of_nonneg_left hcy' (norm_nonneg a)

/-- **Ingleton's Hahn–Banach Theorem** for ultrametric seminorms: over a spherically complete
ultrametric nontrivially normed field `𝕜`, every `𝕜`-linear functional on a submodule `M` of `E`
dominated by an ultrametric seminorm `p` extends to a `𝕜`-linear functional on `E` dominated by
`p`. -/
theorem IsUltrametric.exists_extension_of_sphericallyComplete {p : Seminorm 𝕜 E}
    (hp : IsUltrametric p) (M : Submodule 𝕜 E) (f : M →ₗ[𝕜] 𝕜) (hf : ∀ x : M, ‖f x‖ ≤ p x) :
    ∃ g : E →ₗ[𝕜] 𝕜, (∀ x : M, g x = f x) ∧ ∀ x : E, ‖g x‖ ≤ p x := by
  let S : Set (E →ₗ.[𝕜] 𝕜) := { q | ∀ x : q.domain, ‖q x‖ ≤ p x }
  let f₀ : E →ₗ.[𝕜] 𝕜 := ⟨M, f⟩
  have hSc : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcs c_chain y hy
    have cne : c.Nonempty := ⟨y, hy⟩
    have hcd : DirectedOn (· ≤ ·) c := c_chain.directedOn
    refine ⟨LinearPMap.sSup c hcd, ?_, fun _ hz ↦ LinearPMap.le_sSup hcd hz⟩
    rintro ⟨x, hx⟩
    obtain ⟨q, hqc, hxq⟩ := (LinearPMap.mem_domain_sSup_iff cne hcd).1 hx
    have heq : LinearPMap.sSup c hcd ⟨x, hx⟩ = q ⟨x, hxq⟩ :=
      LinearPMap.sSup_apply hcd hqc ⟨x, hxq⟩
    rw [heq]
    exact hcs hqc ⟨x, hxq⟩
  obtain ⟨q, hfq, hqS, hq_max⟩ := zorn_le_nonempty₀ S hSc f₀ hf
  have hdom : q.domain = ⊤ := by
    by_contra hne
    obtain ⟨r, hqr, hrS⟩ := hp.step_linearPMap hqS hne
    exact hqr.ne (le_antisymm hqr.le (hq_max hrS hqr.le))
  rcases q with ⟨q_dom, g₀⟩
  subst hdom
  refine ⟨g₀.comp (LinearMap.id.codRestrict ⊤ fun _ ↦ trivial), fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hfq.2 rfl).symm
  · exact hqS ⟨x, trivial⟩

end Ingleton

end Seminorm

/-! ### 3. Norm-preserving StrongDual extensions and isometric embeddings -/

namespace StrongDual

section Seminormed

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜]
  [TauCeti.SphericallyCompleteSpace 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [IsUltrametricDist E]

/-- **Ingleton's Hahn–Banach Theorem** for continuous linear functionals: over a spherically
complete ultrametric nontrivially normed field `𝕜`, every continuous linear functional on a
submodule `M` of an ultrametric seminormed space `E` extends to `StrongDual 𝕜 E` with the same
operator norm. -/
theorem exists_extension_norm_eq_of_sphericallyComplete (M : Submodule 𝕜 E)
    (f : StrongDual 𝕜 M) :
    ∃ g : StrongDual 𝕜 E, (∀ x : M, g x = f x) ∧ ‖g‖ = ‖f‖ := by
  have hp : Seminorm.IsUltrametric (‖f‖₊ • normSeminorm 𝕜 E) :=
    Seminorm.isUltrametric_normSeminorm.smul ‖f‖₊
  obtain ⟨g₀, hg₀_ext, hg₀_le⟩ :=
    hp.exists_extension_of_sphericallyComplete M f.toLinearMap fun x ↦ by
      simpa only [smul_apply, coe_normSeminorm, NNReal.smul_def, coe_nnNorm,
        smul_eq_mul, norm_coe, ContinuousLinearMap.coe_coe] using f.le_opNorm x
  have hbound : ∀ x : E, ‖g₀ x‖ ≤ ‖f‖ * ‖x‖ := by
    intro x
    simpa only [smul_apply, coe_normSeminorm, NNReal.smul_def, coe_nnNorm,
      smul_eq_mul] using hg₀_le x
  let g : StrongDual 𝕜 E := g₀.mkContinuous ‖f‖ hbound
  refine ⟨g, fun x ↦ hg₀_ext x, le_antisymm (g₀.mkContinuous_norm_le (norm_nonneg f) hbound) ?_⟩
  refine f.opNorm_le_bound (norm_nonneg g) fun x ↦ ?_
  have hgx : g (x : E) = f x := hg₀_ext x
  simpa only [hgx, norm_coe] using g.le_opNorm (x : E)

/-- **Ingleton's Support Functional Theorem**: in an ultrametric seminormed space `E` over a
spherically complete ultrametric nontrivially normed field `𝕜`, any vector `z : E` with `‖z‖ ≠ 0`
admits a continuous linear functional `ξ : StrongDual 𝕜 E` satisfying `ξ z = 1` and
`‖ξ‖ = ‖z‖⁻¹`. -/
theorem exists_eq_one_norm_inv_of_sphericallyComplete {z : E} (hz : ‖z‖ ≠ 0) :
    ∃ ξ : StrongDual 𝕜 E, ξ z = 1 ∧ ‖ξ‖ = ‖z‖⁻¹ := by
  have hz0 : z ≠ 0 := ne_zero_of_norm_ne_zero hz
  have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
  have hp : Seminorm.IsUltrametric (‖z‖₊⁻¹ • normSeminorm 𝕜 E) :=
    Seminorm.isUltrametric_normSeminorm.smul ‖z‖₊⁻¹
  let e := LinearEquiv.toSpanNonzeroSingleton 𝕜 E z hz0
  let f₀ : span 𝕜 {z} →ₗ[𝕜] 𝕜 := e.symm.toLinearMap
  have hf₀ : ∀ y : span 𝕜 {z}, ‖f₀ y‖ ≤ (‖z‖₊⁻¹ • normSeminorm 𝕜 E) y := by
    intro y
    obtain ⟨a, rfl⟩ := e.surjective y
    have hfa : f₀ (e a) = a := e.symm_apply_apply a
    have hea : (e a : E) = a • z := rfl
    rw [hfa, hea]
    simp only [smul_apply, coe_normSeminorm, NNReal.smul_def, NNReal.coe_inv,
      coe_nnNorm, smul_eq_mul, norm_smul]
    rw [mul_left_comm, inv_mul_cancel₀ hz, mul_one]
  obtain ⟨ξ₀, hξ₀_ext, hξ₀_le⟩ := hp.exists_extension_of_sphericallyComplete (span 𝕜 {z}) f₀ hf₀
  have hbound : ∀ x : E, ‖ξ₀ x‖ ≤ ‖z‖⁻¹ * ‖x‖ := by
    intro x
    simpa only [smul_apply, coe_normSeminorm, NNReal.smul_def, NNReal.coe_inv,
      coe_nnNorm, smul_eq_mul] using hξ₀_le x
  let ξ : StrongDual 𝕜 E := ξ₀.mkContinuous ‖z‖⁻¹ hbound
  have hξz : ξ z = 1 := by
    change ξ₀ z = 1
    have hz_e : (e 1 : E) = z := one_smul 𝕜 z
    rw [← hz_e, hξ₀_ext (e 1)]
    exact e.symm_apply_apply 1
  refine ⟨ξ, hξz, le_antisymm (ξ₀.mkContinuous_norm_le (inv_nonneg.2 hz_pos.le) hbound) ?_⟩
  have h1 : (1 : ℝ) ≤ ‖z‖ * ‖ξ‖ := by
    simpa only [hξz, norm_one, mul_comm ‖ξ‖ ‖z‖] using ξ.le_opNorm z
  exact (inv_le_iff_one_le_mul₀' hz_pos).2 h1

end Seminormed

section Normed

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜]
  [TauCeti.SphericallyCompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [IsUltrametricDist E]

/-- In an ultrametric normed space `E` over a spherically complete ultrametric nontrivially normed
field `𝕜`, any nonzero vector `z : E` admits `ξ : StrongDual 𝕜 E` with `ξ z = 1` and
`‖ξ‖ = ‖z‖⁻¹`. -/
theorem exists_eq_one_norm_inv_of_ne_zero {z : E} (hz : z ≠ 0) :
    ∃ ξ : StrongDual 𝕜 E, ξ z = 1 ∧ ‖ξ‖ = ‖z‖⁻¹ :=
  exists_eq_one_norm_inv_of_sphericallyComplete (norm_ne_zero_iff.mpr hz)

end Normed

end StrongDual

namespace LinearIsometry

/-- Every continuous linear functional on a seminormed space `E` extends along any linear isometry
`i : E →ₗᵢ[𝕜] F` into an ultrametric seminormed space `F` over a spherically complete ultrametric
nontrivially normed field `𝕜` with the same operator norm. -/
theorem exists_extension_norm_eq_of_sphericallyComplete
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜]
    [TauCeti.SphericallyCompleteSpace 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [IsUltrametricDist F]
    (i : E →ₗᵢ[𝕜] F) (f : StrongDual 𝕜 E) :
    ∃ g : StrongDual 𝕜 F, g.comp i.toContinuousLinearMap = f ∧ ‖g‖ = ‖f‖ := by
  have hker : LinearMap.ker i.toLinearMap ≤ LinearMap.ker f.toLinearMap := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    change i x = 0 at hx
    have hnx : ‖x‖ = 0 := by rw [← i.norm_map, hx, norm_zero]
    exact norm_le_zero_iff.1 ((f.le_opNorm x).trans (by simp [hnx]))
  let M : Submodule 𝕜 F := LinearMap.range i.toLinearMap
  let f₀ : M →ₗ[𝕜] 𝕜 :=
    ((LinearMap.ker i.toLinearMap).liftQ f.toLinearMap hker).comp
      i.toLinearMap.quotKerEquivRange.symm.toLinearMap
  have hf₀_apply (x : E) : f₀ ⟨i x, ⟨x, rfl⟩⟩ = f x := by
    have heq : i.toLinearMap.quotKerEquivRange.symm ⟨i x, ⟨x, rfl⟩⟩ =
        (LinearMap.ker i.toLinearMap).mkQ x := by
      apply i.toLinearMap.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    simp [f₀, heq]
  have hp : Seminorm.IsUltrametric (‖f‖₊ • normSeminorm 𝕜 F) :=
    Seminorm.isUltrametric_normSeminorm.smul ‖f‖₊
  obtain ⟨g₀, hg₀_ext, hg₀_le⟩ :=
    hp.exists_extension_of_sphericallyComplete M f₀ fun y ↦ by
      obtain ⟨x, hx⟩ := y.2
      have hy : y = ⟨i x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
      rw [hy, hf₀_apply x]
      simpa only [smul_apply, coe_normSeminorm, NNReal.smul_def, coe_nnNorm,
        smul_eq_mul, i.norm_map] using f.le_opNorm x
  have hbound : ∀ y : F, ‖g₀ y‖ ≤ ‖f‖ * ‖y‖ := by
    intro y
    simpa only [smul_apply, coe_normSeminorm, NNReal.smul_def, coe_nnNorm,
      smul_eq_mul] using hg₀_le y
  let g : StrongDual 𝕜 F := g₀.mkContinuous ‖f‖ hbound
  have hcomp : g.comp i.toContinuousLinearMap = f := by
    ext x
    change g₀ (i x) = f x
    rw [show i x = (⟨i x, ⟨x, rfl⟩⟩ : M) from rfl, hg₀_ext, hf₀_apply]
  refine ⟨g, hcomp, le_antisymm (g₀.mkContinuous_norm_le (norm_nonneg f) hbound) ?_⟩
  exact f.opNorm_le_bound (norm_nonneg g) fun x ↦ by
    rw [← hcomp, ContinuousLinearMap.comp_apply, _root_.LinearIsometry.coe_toContinuousLinearMap,
      ← i.norm_map]
    exact g.le_opNorm (i x)

end LinearIsometry

/-! ### 4. Separating duals and separation from closed submodules -/

/-- Every ultrametric normed space over a spherically complete ultrametric nontrivially normed
field has a separating continuous dual. -/
theorem NormedSpace.separatingDual_of_sphericallyComplete
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜]
    [TauCeti.SphericallyCompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [IsUltrametricDist E] : SeparatingDual 𝕜 E where
  exists_ne_zero' x hx :=
    let ⟨ξ, hξ, _⟩ := StrongDual.exists_eq_one_norm_inv_of_ne_zero (𝕜 := 𝕜) hx
    ⟨ξ, by rw [hξ]; exact one_ne_zero⟩

namespace Submodule

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜]
  [TauCeti.SphericallyCompleteSpace 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [IsUltrametricDist E]

/-- Given a closed submodule `S` of an ultrametric seminormed space `E` over a spherically complete
ultrametric nontrivially normed field `𝕜` and `x ∉ S`, there exists `f : StrongDual 𝕜 E` vanishing
on `S` with `f x = 1` and `‖f‖ = (Metric.infDist x S)⁻¹`. -/
theorem exists_dual_eq_one_norm_inv_of_sphericallyComplete {S : Submodule 𝕜 E}
    (hS : IsClosed (S : Set E)) {x : E} (hx : x ∉ S) :
    ∃ f : StrongDual 𝕜 E,
      (∀ y ∈ S, f y = 0) ∧ f x = 1 ∧ ‖f‖ = (infDist x (S : Set E))⁻¹ := by
  have : IsClosed (S : Set E) := hS
  have hqx : S.mkQ x ≠ 0 := mt (_root_.Submodule.Quotient.mk_eq_zero S).1 hx
  obtain ⟨ξ, hξx, hξnorm⟩ := StrongDual.exists_eq_one_norm_inv_of_ne_zero (𝕜 := 𝕜) hqx
  refine ⟨ξ.comp S.mkQL, fun y hy ↦ ?_, ?_, ?_⟩
  · simp [(_root_.Submodule.Quotient.mk_eq_zero S).2 hy]
  · simpa only [ContinuousLinearMap.comp_apply, _root_.Submodule.coe_mkQL] using hξx
  · rw [_root_.Submodule.norm_comp_mkQL, hξnorm, ← _root_.Submodule.coe_mkQL,
      _root_.Submodule.norm_mkQL_apply]

/-- Given a closed submodule `S` of an ultrametric seminormed space `E` over a spherically complete
ultrametric nontrivially normed field `𝕜` and `x ∉ S`, there exists `f : StrongDual 𝕜 E` vanishing
on `S` with `f x = 1`. -/
theorem exists_dual_forall_mem_eq_zero_eq_one_of_sphericallyComplete {S : Submodule 𝕜 E}
    (hS : IsClosed (S : Set E)) {x : E} (hx : x ∉ S) :
    ∃ f : StrongDual 𝕜 E, (∀ y ∈ S, f y = 0) ∧ f x = 1 :=
  let ⟨f, hfS, hfx, _⟩ := exists_dual_eq_one_norm_inv_of_sphericallyComplete hS hx
  ⟨f, hfS, hfx⟩

end Submodule

/-! ### 5. Finite biorthogonal systems -/

namespace LinearIndependent

/-- Any finite linearly independent family of linear functionals `φ : ι → E →ₗ[𝕜] 𝕜` on a vector
space `E` admits a biorthogonal family of vectors `x : ι → E` satisfying
`φ j (x k) = if j = k then 1 else 0`. -/
theorem exists_biorthogonal_vector {𝕜 E ι : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Finite ι] [DecidableEq ι] {φ : ι → E →ₗ[𝕜] 𝕜} (hφ : LinearIndependent 𝕜 φ) :
    ∃ x : ι → E, ∀ j k : ι, φ j (x k) = if j = k then 1 else 0 := by
  let := Fintype.ofFinite ι
  let Φ : E →ₗ[𝕜] (ι → 𝕜) := LinearMap.pi φ
  have hsurj : Surjective Φ := by
    rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
    intro ψ hψ
    have hrel : ∑ j : ι, ψ (Pi.single j 1) • φ j = 0 := by
      apply LinearMap.ext
      intro v
      rw [LinearMap.sum_apply, LinearMap.zero_apply]
      have hv : Φ v = ∑ j : ι, φ j v • Pi.single j 1 := by
        ext j
        simp [Φ, Pi.single_apply]
      have h0 : ψ (Φ v) = 0 := by
        simpa only [LinearMap.dualMap_apply, LinearMap.zero_apply] using LinearMap.congr_fun hψ v
      rw [hv, map_sum] at h0
      simpa only [LinearMap.smul_apply, map_smul, smul_eq_mul, mul_comm] using h0
    have hcoeff : ∀ j : ι, ψ (Pi.single j 1) = 0 :=
      fun j ↦ Fintype.linearIndependent_iff.1 hφ (fun i ↦ ψ (Pi.single i 1)) hrel j
    apply LinearMap.ext
    intro w
    have hw : w = ∑ j : ι, w j • Pi.single j 1 := by
      ext j
      simp [Pi.single_apply]
    rw [hw, map_sum]
    simp [hcoeff]
  choose x hx using fun k : ι ↦ hsurj (Pi.single k 1)
  refine ⟨x, fun j k ↦ ?_⟩
  have hjk := congr_fun (hx k) j
  simpa only [Φ, LinearMap.pi_apply, Pi.single_apply] using hjk

/-- Any finite linearly independent family of continuous linear functionals `φ : ι → StrongDual 𝕜 E`
admits a biorthogonal family of vectors `x : ι → E` satisfying
`φ j (x k) = if j = k then 1 else 0`. -/
theorem exists_biorthogonal_vector_strongDual {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [TopologicalSpace E] [Module 𝕜 E] [Finite ι] [DecidableEq ι]
    {φ : ι → StrongDual 𝕜 E} (hφ : LinearIndependent 𝕜 φ) :
    ∃ x : ι → E, ∀ j k : ι, φ j (x k) = if j = k then 1 else 0 := by
  have hli : LinearIndependent 𝕜 (fun j ↦ (φ j : E →ₗ[𝕜] 𝕜)) :=
    hφ.map' (ContinuousLinearMap.coeLM 𝕜)
      (LinearMap.ker_eq_bot.2 ContinuousLinearMap.coe_injective)
  exact exists_biorthogonal_vector hli

/-- Any finite linearly independent family of vectors `x : ι → E` in an ultrametric normed space
`E` over a spherically complete ultrametric nontrivially normed field `𝕜` admits a biorthogonal
family of continuous linear functionals `φ : ι → StrongDual 𝕜 E` satisfying
`φ j (x k) = if j = k then 1 else 0`. -/
theorem exists_biorthogonal_strongDual_of_sphericallyComplete {𝕜 E ι : Type*}
    [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜] [TauCeti.SphericallyCompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [IsUltrametricDist E] [Finite ι] [DecidableEq ι]
    {x : ι → E} (hx : LinearIndependent 𝕜 x) :
    ∃ φ : ι → StrongDual 𝕜 E, ∀ j k : ι, φ j (x k) = if j = k then 1 else 0 := by
  let := Fintype.ofFinite ι
  have : SeparatingDual 𝕜 E := NormedSpace.separatingDual_of_sphericallyComplete
  let f : (ι → 𝕜) →ₗ[𝕜] E := Fintype.linearCombination 𝕜 x
  have hfinj : Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext k
    exact Fintype.linearIndependent_iff.1 hx c hc k
  have hsurj : Surjective (f.dualMap ∘ ContinuousLinearMap.toLinearMap) :=
    SeparatingDual.dualMap_surjective_iff.2 hfinj
  choose φ hφ using fun j : ι ↦ hsurj (LinearMap.proj j)
  refine ⟨φ, fun j k ↦ ?_⟩
  have hjk := LinearMap.congr_fun (hφ j) (Pi.single k 1)
  simpa only [Function.comp_apply, LinearMap.dualMap_apply, ContinuousLinearMap.coe_coe,
    f, Fintype.linearCombination_apply_single, one_smul, LinearMap.proj_apply,
    Pi.single_apply] using hjk

end LinearIndependent

/-! ### 6. Concrete witnesses on `Fin 2 → ℚ_[p]` and Archimedean counterexamples -/

namespace Padic

/-- Concrete Ingleton support-functional witness on `Fin 2 → ℚ_[p]`: the vector
`Pi.single 0 (p : ℚ_[p])` of `p`-adic supremum norm `p⁻¹` admits a continuous `ℚ_[p]`-linear
functional `ξ : StrongDual ℚ_[p] (Fin 2 → ℚ_[p])` with `ξ (Pi.single 0 p) = 1` and operator norm
`‖ξ‖ = p`. -/
theorem exists_strongDual_fin_two_eq_one_norm_eq (p : ℕ) [Fact p.Prime] :
    ∃ ξ : StrongDual ℚ_[p] (Fin 2 → ℚ_[p]),
      ξ (Pi.single 0 (p : ℚ_[p])) = 1 ∧ ‖ξ‖ = (p : ℝ) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hz : (Pi.single (0 : Fin 2) (p : ℚ_[p]) : Fin 2 → ℚ_[p]) ≠ 0 :=
    Pi.single_ne_zero_iff.2 hp0
  obtain ⟨ξ, hξz, hξnorm⟩ :=
    StrongDual.exists_eq_one_norm_inv_of_ne_zero (𝕜 := ℚ_[p]) hz
  refine ⟨ξ, hξz, ?_⟩
  rw [hξnorm, Pi.norm_single, _root_.Padic.norm_p, inv_inv]

/-- Concrete biorthogonal-pair witness on `Fin 2 → ℚ_[p]` for the upper-triangular `ℚ_[p]`-linearly
independent pair `((1, p), (0, 1))`. -/
theorem exists_biorthogonal_strongDual_fin_two (p : ℕ) [Fact p.Prime] :
    ∃ φ : Fin 2 → StrongDual ℚ_[p] (Fin 2 → ℚ_[p]),
      ∀ j k : Fin 2,
        φ j (fun i ↦ if k = 0 then (if i = 0 then 1 else (p : ℚ_[p]))
          else if i = 0 then 0 else 1) = if j = k then 1 else 0 := by
  let x : Fin 2 → Fin 2 → ℚ_[p] :=
    fun k i ↦ if k = 0 then (if i = 0 then 1 else (p : ℚ_[p])) else if i = 0 then 0 else 1
  have hx : LinearIndependent ℚ_[p] x := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 : c 0 = 0 := by
      have := congr_fun hc 0
      simpa [x, Fin.sum_univ_two] using this
    have h1 : c 1 = 0 := by
      have := congr_fun hc 1
      simpa [x, Fin.sum_univ_two, h0] using this
    fin_cases k
    · exact h0
    · exact h1
  exact LinearIndependent.exists_biorthogonal_strongDual_of_sphericallyComplete hx

end Padic

/-- The standard Euclidean metric on `ℝ` is not ultrametric. -/
theorem Real.not_isUltrametricDist : ¬ IsUltrametricDist ℝ := by
  intro h
  have hle := @IsUltrametricDist.norm_add_le_max ℝ _ h 1 1
  norm_num at hle

/-- The standard norm seminorm on `ℝ` is not ultrametric. -/
theorem Seminorm.not_isUltrametric_normSeminorm_real :
    ¬ Seminorm.IsUltrametric (normSeminorm ℝ ℝ) := by
  rw [Seminorm.isUltrametric_iff]
  push Not
  refine ⟨1, 1, ?_⟩
  norm_num

end PaperLib
