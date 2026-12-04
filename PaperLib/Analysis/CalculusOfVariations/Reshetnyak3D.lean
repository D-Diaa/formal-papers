/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Polar Decomposition of Vector Measures and Reshetnyak Lower Semicontinuity

This module develops sublinear positively $1$-homogeneous functionals on Euclidean space
$\mathbb{R}^m$, their Hahn–Banach polar duality representation, the polar Radon–Nikodym
decomposition and Reshetnyak functional on $\mathbb{R}^m$-valued vector measures of finite total
variation, weak$^*$ sequential compactness on compact supports, and Reshetnyak's lower
semicontinuity theorem:

1. **Sublinear positively $1$-homogeneous functionals and polar duality
   (`\label{def:resh-sublinear}`, `\label{thm:resh-polar-duality}`)**: defines
   `CalculusOfVariations.IsSublinearHomogeneous` and `CalculusOfVariations.sublinearPolarSet`,
   proves subadditivity, continuity, linear growth, Lipschitz continuity, compactness and
   nonemptiness of the polar set via Hahn–Banach extension, and both full and countable polar
   supremum representations (`IsSublinearHomogeneous.eq_sSup_polarSet`,
   `IsSublinearHomogeneous.exists_seq_polarSet_iSup_eq`).
2. **Coordinate signed measures, polar Radon–Nikodym density, and Reshetnyak functional
   (`\label{def:resh-polar-rn}`, `\label{thm:resh-polar-properties}`,
   `\label{def:resh-functional}`, `\label{thm:resh-density-coercivity}`)**: defines
   `CalculusOfVariations.coordSignedMeasure`, `CalculusOfVariations.polarRNDeriv`,
   `CalculusOfVariations.reshetnyakFunctional`, and
   `CalculusOfVariations.vectorMeasureWithDensity`, proving coordinate set-integral recovery,
   Jordan-decomposition duality against bounded continuous functions, unit norm
   `‖polarRNDeriv M x‖ = 1` almost everywhere with respect to `M.variation`, classical density
   agreement `reshetnyakFunctional_withDensity`, and total-variation coercivity
   `variation_univ_le_of_coercive`.
3. **Weak$^*$ convergence, Reshetnyak lower semicontinuity, and Prokhorov compactness
   (`\label{def:resh-weak-star}`, `\label{thm:resh-lsc}`, `\label{thm:resh-compactness}`)**:
   defines `CalculusOfVariations.TendstoWeakStarVectorMeasure`, proves Reshetnyak lower
   semicontinuity (`reshetnyakFunctional_ereal_le_liminf`, `reshetnyakFunctional_le_liminf`,
   `reshetnyakFunctional_le_of_tendsto`) and total-variation lower semicontinuity on general
   metric Borel spaces via Urysohn telescoping partitions, and proves sequential weak$^*$
   compactness (`exists_subseq_tendstoWeakStar_of_variation_le_of_isCompact`) for uniformly
   variation-bounded vector measures supported on a compact set.

## Main declarations

- `CalculusOfVariations.IsSublinearHomogeneous`, `CalculusOfVariations.sublinearPolarSet`,
  `CalculusOfVariations.IsSublinearHomogeneous.eq_sSup_polarSet`,
  `CalculusOfVariations.IsSublinearHomogeneous.exists_seq_polarSet_iSup_eq`
- `CalculusOfVariations.coordSignedMeasure`, `CalculusOfVariations.polarRNDeriv`,
  `CalculusOfVariations.setIntegral_polarRNDeriv`,
  `CalculusOfVariations.integral_bddCont_inner_polarRNDeriv`,
  `CalculusOfVariations.ae_norm_polarRNDeriv_eq_one`
- `CalculusOfVariations.reshetnyakFunctional`, `CalculusOfVariations.vectorMeasureWithDensity`,
  `CalculusOfVariations.reshetnyakFunctional_withDensity`,
  `CalculusOfVariations.variation_univ_le_of_coercive`
- `CalculusOfVariations.TendstoWeakStarVectorMeasure`,
  `CalculusOfVariations.TendstoWeakStarVectorMeasure.tendsto_integral_bddCont_inner_polarRNDeriv`,
  `CalculusOfVariations.reshetnyakFunctional_ereal_le_liminf`,
  `CalculusOfVariations.reshetnyakFunctional_le_liminf`,
  `CalculusOfVariations.exists_subseq_tendstoWeakStar_of_variation_le_of_isCompact`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Function InnerProductSpace NNReal Topology

namespace CalculusOfVariations

/-! ### Section 1: Sublinear Positively 1-Homogeneous Functions and Polar Duality -/

/-- A real-valued function $\Phi$ on $\mathbb{R}^m$ is sublinear (positively $1$-homogeneous and
convex) if it is convex on all of $\mathbb{R}^m$ and satisfies $\Phi(t v) = t \Phi(v)$ for all
$t \ge 0$ and $v \in \mathbb{R}^m$. -/
def IsSublinearHomogeneous {m : ℕ} (Φ : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ConvexOn ℝ Set.univ Φ ∧
    ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin m)), 0 ≤ t → Φ (t • v) = t * Φ v

/-- Definitional unfolding of `IsSublinearHomogeneous`. -/
theorem isSublinearHomogeneous_def {m : ℕ} (Φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsSublinearHomogeneous Φ ↔
      ConvexOn ℝ Set.univ Φ ∧
        ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin m)), 0 ≤ t → Φ (t • v) = t * Φ v := by
  rfl

/-- Equivalence characterizing `IsSublinearHomogeneous`. -/
@[simp, grind =]
theorem isSublinearHomogeneous_iff {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℝ} :
    IsSublinearHomogeneous Φ ↔
      ConvexOn ℝ Set.univ Φ ∧
        ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin m)), 0 ≤ t → Φ (t • v) = t * Φ v := by
  rfl

/-- Convexity of a sublinear positively $1$-homogeneous functional on `Set.univ`. -/
theorem IsSublinearHomogeneous.convexOn {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦ : IsSublinearHomogeneous Φ) : ConvexOn ℝ Set.univ Φ :=
  hΦ.1

/-- Positive $1$-homogeneity of `Φ` for nonnegative scalars `0 ≤ t`. -/
theorem IsSublinearHomogeneous.map_smul_of_nonneg {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦ : IsSublinearHomogeneous Φ) {t : ℝ} (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin m)) :
    Φ (t • v) = t * Φ v :=
  hΦ.2 t v ht

/-- Every sublinear positively $1$-homogeneous functional vanishes at the origin. -/
theorem IsSublinearHomogeneous.map_zero {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦ : IsSublinearHomogeneous Φ) : Φ 0 = 0 := by
  simpa using hΦ.map_smul_of_nonneg le_rfl (0 : EuclideanSpace ℝ (Fin m))

/-- Subadditivity $\Phi(u + v) \le \Phi(u) + \Phi(v)$ from convexity and $1$-homogeneity. -/
theorem IsSublinearHomogeneous.map_add_le {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦ : IsSublinearHomogeneous Φ) (u v : EuclideanSpace ℝ (Fin m)) :
    Φ (u + v) ≤ Φ u + Φ v := by
  have hmid := hΦ.convexOn.2 (mem_univ u) (mem_univ v)
    (show (0 : ℝ) ≤ 1 / 2 by positivity) (show (0 : ℝ) ≤ 1 / 2 by positivity) (by norm_num)
  rw [← smul_add, hΦ.map_smul_of_nonneg (by positivity)] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

/-- Continuity of any sublinear positively $1$-homogeneous functional on $\mathbb{R}^m$. -/
@[fun_prop]
theorem IsSublinearHomogeneous.continuous {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦ : IsSublinearHomogeneous Φ) : Continuous Φ :=
  continuousOn_univ.mp (hΦ.convexOn.continuousOn isOpen_univ)

/-- Linear growth bound $|\Phi(v)| \le C \lVert v \rVert$ on $\mathbb{R}^m$. -/
theorem IsSublinearHomogeneous.exists_bound_norm {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦ : IsSublinearHomogeneous Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : EuclideanSpace ℝ (Fin m), |Φ v| ≤ C * ‖v‖ := by
  obtain ⟨v₀, -, hmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hΦ.continuous.abs.continuousOn
  refine ⟨|Φ v₀|, abs_nonneg _, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv, hΦ.map_zero]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hle : |Φ (‖v‖⁻¹ • v)| ≤ |Φ v₀| :=
      hmax (by simp [Metric.mem_closedBall, norm_smul, inv_mul_cancel₀ hpos.ne'])
    rw [hΦ.map_smul_of_nonneg (inv_nonneg.mpr hpos.le), abs_mul, abs_of_pos (inv_pos.mpr hpos)]
      at hle
    linarith [(inv_mul_le_iff₀ hpos).mp hle]

/-- Global Lipschitz bound $|\Phi(u) - \Phi(v)| \le C \lVert u - v \rVert$ on $\mathbb{R}^m$. -/
theorem IsSublinearHomogeneous.lipschitz_bound {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦ : IsSublinearHomogeneous Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : EuclideanSpace ℝ (Fin m), |Φ u - Φ v| ≤ C * ‖u - v‖ := by
  obtain ⟨C, hC, hbound⟩ := hΦ.exists_bound_norm
  refine ⟨C, hC, fun u v ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · have h1 : Φ u ≤ Φ (u - v) + Φ v := by simpa [sub_add_cancel] using hΦ.map_add_le (u - v) v
    linarith [le_abs_self (Φ (u - v)), hbound (u - v)]
  · have h2 : Φ v ≤ Φ (v - u) + Φ u := by simpa [sub_add_cancel] using hΦ.map_add_le (v - u) u
    linarith [le_abs_self (Φ (v - u)), norm_sub_rev v u ▸ hbound (v - u)]

/-- The Euclidean norm on $\mathbb{R}^m$ is sublinear and positively $1$-homogeneous. -/
theorem isSublinearHomogeneous_norm {m : ℕ} :
    IsSublinearHomogeneous (fun v : EuclideanSpace ℝ (Fin m) ↦ ‖v‖) :=
  ⟨convexOn_univ_norm, fun _ _ ht ↦ norm_smul_of_nonneg ht _⟩

/-- The polar (subdifferential at $0$) set $\{w \in \mathbb{R}^m \mid \forall v,\;
\langle w, v \rangle_{\mathbb{R}} \le \Phi(v)\}$ of a functional $\Phi$ on $\mathbb{R}^m$. -/
def sublinearPolarSet {m : ℕ} (Φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {w | ∀ v, ⟪w, v⟫_ℝ ≤ Φ v}

/-- Definitional unfolding of `sublinearPolarSet`. -/
theorem sublinearPolarSet_def {m : ℕ} (Φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    sublinearPolarSet Φ = {w | ∀ v, ⟪w, v⟫_ℝ ≤ Φ v} := by
  rfl

/-- Membership in `sublinearPolarSet Φ` is pointwise domination of the inner product by `Φ`. -/
@[simp, grind =]
theorem mem_sublinearPolarSet {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    {w : EuclideanSpace ℝ (Fin m)} :
    w ∈ sublinearPolarSet Φ ↔ ∀ v, ⟪w, v⟫_ℝ ≤ Φ v := by
  rfl

/-- The polar set `sublinearPolarSet Φ` is closed for every functional `Φ`. -/
theorem isClosed_sublinearPolarSet {m : ℕ} (Φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsClosed (sublinearPolarSet Φ) := by
  have heq : sublinearPolarSet Φ = ⋂ v : EuclideanSpace ℝ (Fin m), {w | ⟪w, v⟫_ℝ ≤ Φ v} := by
    ext w; simp [sublinearPolarSet]
  exact heq ▸ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const

/-- The polar set `sublinearPolarSet Φ` is convex for every functional `Φ`. -/
theorem convex_sublinearPolarSet {m : ℕ} (Φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    Convex ℝ (sublinearPolarSet Φ) := fun w₁ hw₁ w₂ hw₂ a b ha hb hab v ↦ by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  calc
    a * ⟪w₁, v⟫_ℝ + b * ⟪w₂, v⟫_ℝ ≤ a * Φ v + b * Φ v :=
      add_le_add (mul_le_mul_of_nonneg_left (hw₁ v) ha) (mul_le_mul_of_nonneg_left (hw₂ v) hb)
    _ = Φ v := by rw [← add_mul, hab, one_mul]

/-- The polar set of a sublinear positively $1$-homogeneous functional is norm-bounded. -/
theorem IsSublinearHomogeneous.isBounded_sublinearPolarSet {m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : IsSublinearHomogeneous Φ) :
    Bornology.IsBounded (sublinearPolarSet Φ) := by
  obtain ⟨C, hC0, hC⟩ := hΦ.exists_bound_norm
  refine isBounded_iff_forall_norm_le.mpr ⟨C, fun w hw ↦ ?_⟩
  by_cases hw0 : w = 0
  · simpa [hw0] using hC0
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hsq : ‖w‖ ^ 2 ≤ C * ‖w‖ :=
      (real_inner_self_eq_norm_sq w).symm.trans_le ((hw w).trans ((le_abs_self _).trans (hC w)))
    nlinarith

/-- Hahn–Banach exact supporting vector: for every $v_0 \in \mathbb{R}^m$, there exists
$w \in \mathrm{sublinearPolarSet}(\Phi)$ with $\langle w, v_0 \rangle_{\mathbb{R}} = \Phi(v_0)$. -/
theorem IsSublinearHomogeneous.exists_mem_sublinearPolarSet_inner_eq {m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : IsSublinearHomogeneous Φ)
    (v₀ : EuclideanSpace ℝ (Fin m)) :
    ∃ w ∈ sublinearPolarSet Φ, ⟪w, v₀⟫_ℝ = Φ v₀ := by
  by_cases hv₀ : v₀ = 0
  · subst hv₀
    let f : EuclideanSpace ℝ (Fin m) →ₗ.[ℝ] ℝ := ⟨⊥, 0⟩
    obtain ⟨g, -, hgle⟩ := exists_extension_of_le_sublinear f Φ
      (fun c hc x ↦ hΦ.map_smul_of_nonneg hc.le x) hΦ.map_add_le
      (fun ⟨x, hx⟩ ↦ by
        rcases (Submodule.mem_bot ℝ).mp hx with rfl
        simp [f, hΦ.map_zero])
    let w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm g.toContinuousLinearMap
    exact ⟨w, fun v ↦ by simpa [w, InnerProductSpace.toDual_symm_apply] using hgle v,
      by simp [hΦ.map_zero]⟩
  · have hnorm_ne : ‖v₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀)
    let f₀ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ :=
      (Φ v₀ / ‖v₀‖ ^ 2) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) v₀).toLinearMap
    let p : Submodule ℝ (EuclideanSpace ℝ (Fin m)) := ℝ ∙ v₀
    let f : EuclideanSpace ℝ (Fin m) →ₗ.[ℝ] ℝ := ⟨p, f₀.domRestrict p⟩
    have hf_span : ∀ t : ℝ, f₀ (t • v₀) = t * Φ v₀ := fun t ↦ by
      simp only [f₀, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.toDual_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq,
        smul_eq_mul]
      field_simp [hnorm_ne]
    obtain ⟨g, hgeq, hgle⟩ := exists_extension_of_le_sublinear f Φ
      (fun c hc x ↦ hΦ.map_smul_of_nonneg hc.le x) hΦ.map_add_le
      (fun ⟨x, hx⟩ ↦ by
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
        change f₀ (t • v₀) ≤ Φ (t • v₀)
        rw [hf_span t]
        rcases le_or_gt 0 t with ht | ht
        · rw [hΦ.map_smul_of_nonneg ht]
        · have hsub : 0 ≤ Φ (t • v₀) + Φ ((-t) • v₀) := by
            simpa [hΦ.map_zero] using hΦ.map_add_le (t • v₀) ((-t) • v₀)
          rw [hΦ.map_smul_of_nonneg (by linarith : 0 ≤ -t)] at hsub
          linarith)
    let w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm g.toContinuousLinearMap
    refine ⟨w, fun v ↦ by simpa [w, InnerProductSpace.toDual_symm_apply] using hgle v, ?_⟩
    have hv₀_mem : v₀ ∈ p := Submodule.mem_span_singleton_self v₀
    have hfv₀ : f ⟨v₀, hv₀_mem⟩ = Φ v₀ := by simpa [f] using hf_span 1
    simpa [w, InnerProductSpace.toDual_symm_apply, hfv₀] using hgeq ⟨v₀, hv₀_mem⟩

/-- The polar set of a sublinear positively $1$-homogeneous functional is nonempty. -/
theorem IsSublinearHomogeneous.nonempty_sublinearPolarSet {m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : IsSublinearHomogeneous Φ) :
    (sublinearPolarSet Φ).Nonempty :=
  let ⟨w, hw, _⟩ := hΦ.exists_mem_sublinearPolarSet_inner_eq 0
  ⟨w, hw⟩

/-- The polar set of a sublinear positively $1$-homogeneous functional on $\mathbb{R}^m$ is
compact. -/
theorem IsSublinearHomogeneous.isCompact_sublinearPolarSet {m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : IsSublinearHomogeneous Φ) :
    IsCompact (sublinearPolarSet Φ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_sublinearPolarSet Φ)
    hΦ.isBounded_sublinearPolarSet

/-- Hahn–Banach polar duality representation:
$\Phi(v) = \sup \{\langle w, v \rangle_{\mathbb{R}} \mid w \in \mathrm{sublinearPolarSet}(\Phi)\}$.
-/
theorem IsSublinearHomogeneous.eq_sSup_polarSet {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦ : IsSublinearHomogeneous Φ) (v : EuclideanSpace ℝ (Fin m)) :
    Φ v = sSup ((fun w ↦ ⟪w, v⟫_ℝ) '' sublinearPolarSet Φ) := by
  obtain ⟨w₀, hw₀, heq⟩ := hΦ.exists_mem_sublinearPolarSet_inner_eq v
  have hbdd : BddAbove ((fun w ↦ ⟪w, v⟫_ℝ) '' sublinearPolarSet Φ) :=
    ⟨Φ v, by rintro _ ⟨w, hw, rfl⟩; exact hw v⟩
  refine le_antisymm (heq ▸ le_csSup hbdd ⟨w₀, hw₀, rfl⟩)
    (csSup_le ⟨⟪w₀, v⟫_ℝ, w₀, hw₀, rfl⟩ ?_)
  rintro _ ⟨w, hw, rfl⟩; exact hw v

/-- Countable Hahn–Banach polar supremum representation on $\mathbb{R}^m$: there exists a sequence
$(w_k)_{k \in \mathbb{N}}$ in `sublinearPolarSet Φ` such that
$\Phi(v) = \sup_{k \in \mathbb{N}} \langle w_k, v \rangle_{\mathbb{R}}$ for all
$v \in \mathbb{R}^m$. -/
theorem IsSublinearHomogeneous.exists_seq_polarSet_iSup_eq {m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : IsSublinearHomogeneous Φ) :
    ∃ w : ℕ → EuclideanSpace ℝ (Fin m),
      (∀ k, w k ∈ sublinearPolarSet Φ) ∧ ∀ v, Φ v = ⨆ k : ℕ, ⟪w k, v⟫_ℝ := by
  have : Nonempty (sublinearPolarSet Φ) := hΦ.nonempty_sublinearPolarSet.to_subtype
  obtain ⟨u, hu_dense⟩ := exists_dense_seq (sublinearPolarSet Φ)
  refine ⟨fun k ↦ (u k).1, fun k ↦ (u k).2, fun v ↦ ?_⟩
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ⟪(u k).1, v⟫_ℝ) :=
    ⟨Φ v, by rintro _ ⟨k, rfl⟩; exact (u k).2 v⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (ciSup_le fun k ↦ (u k).2 v)
  by_cases hv : v = 0
  · simpa [hv, hΦ.map_zero] using hε.le
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨w₀, hw₀, heq⟩ := hΦ.exists_mem_sublinearPolarSet_inner_eq v
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp
      (hu_dense.closure_eq ▸ mem_univ (⟨w₀, hw₀⟩ : sublinearPolarSet Φ)) (ε / ‖v‖)
      (div_pos hε hv_pos)
    have hdist : ‖w₀ - (u k).1‖ < ε / ‖v‖ := by simpa [Subtype.dist_eq, dist_eq_norm] using hk
    have hdiff : Φ v - ⟪(u k).1, v⟫_ℝ ≤ ε := calc
      Φ v - ⟪(u k).1, v⟫_ℝ = ⟪w₀ - (u k).1, v⟫_ℝ := by rw [← heq, inner_sub_left]
      _ ≤ ‖w₀ - (u k).1‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ (ε / ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hdist.le hv_pos.le
      _ = ε := div_mul_cancel₀ ε hv_pos.ne'
    linarith [le_ciSup hbdd k]

/-! ### Section 2: Coordinate Signed Measures, Polar RN Derivative, and Reshetnyak Functional -/

/-- The $i$-th coordinate signed measure $s \mapsto (M(s))_i$ of an $\mathbb{R}^m$-valued vector
measure $M$. -/
def coordSignedMeasure {X : Type*} [MeasurableSpace X] {m : ℕ}
    (M : VectorMeasure X (EuclideanSpace ℝ (Fin m))) (i : Fin m) : SignedMeasure X where
  measureOf' s := M s i
  empty' := by simp
  not_measurable' s hs := by simp [M.not_measurable hs]
  m_iUnion' f hf hd :=
    (M.m_iUnion hf hd).map (EuclideanSpace.proj i).toLinearMap.toAddMonoidHom
      (EuclideanSpace.proj i).continuous

/-- Evaluating `coordSignedMeasure M i` on a set `s` returns the `i`-th coordinate `M s i`. -/
@[simp, grind =]
theorem coordSignedMeasure_apply {X : Type*} [MeasurableSpace X] {m : ℕ}
    (M : VectorMeasure X (EuclideanSpace ℝ (Fin m))) (i : Fin m) (s : Set X) :
    coordSignedMeasure M i s = M s i := by
  rfl

/-- Each coordinate signed measure has variation bounded by the variation of `M`. -/
theorem variation_coordSignedMeasure_le {X : Type*} [MeasurableSpace X] {m : ℕ}
    (M : VectorMeasure X (EuclideanSpace ℝ (Fin m))) (i : Fin m) :
    (coordSignedMeasure M i).variation ≤ M.variation :=
  MeasureTheory.VectorMeasure.variation_le_of_forall_eNorm_le fun E _ ↦
    (eNorm_le_iff_norm_le.mpr (PiLp.norm_apply_le (M E) i)).trans (M.eNorm_measure_le_variation E)

/-- The polar Radon–Nikodym derivative $\frac{dM}{d|M|} : X \to \mathbb{R}^m$ of an
$\mathbb{R}^m$-valued vector measure $M$, assembled coordinatewise from
`(coordSignedMeasure M i).rnDeriv M.variation`. -/
def polarRNDeriv {X : Type*} [MeasurableSpace X] {m : ℕ}
    (M : VectorMeasure X (EuclideanSpace ℝ (Fin m))) (x : X) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ (coordSignedMeasure M i).rnDeriv M.variation x

/-- Definitional unfolding of `polarRNDeriv`. -/
theorem polarRNDeriv_def {X : Type*} [MeasurableSpace X] {m : ℕ}
    (M : VectorMeasure X (EuclideanSpace ℝ (Fin m))) (x : X) :
    polarRNDeriv M x =
      WithLp.toLp 2 fun i : Fin m ↦ (coordSignedMeasure M i).rnDeriv M.variation x := by
  rfl

/-- Coordinatewise evaluation of `polarRNDeriv M`. -/
@[simp, grind =]
theorem polarRNDeriv_apply {X : Type*} [MeasurableSpace X] {m : ℕ}
    (M : VectorMeasure X (EuclideanSpace ℝ (Fin m))) (x : X) (i : Fin m) :
    polarRNDeriv M x i = (coordSignedMeasure M i).rnDeriv M.variation x := by
  rfl

/-- The polar Radon–Nikodym derivative `polarRNDeriv M` is Borel measurable. -/
@[fun_prop]
theorem measurable_polarRNDeriv {X : Type*} [MeasurableSpace X] {m : ℕ}
    (M : VectorMeasure X (EuclideanSpace ℝ (Fin m))) :
    Measurable (polarRNDeriv M) :=
  (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp
    (measurable_pi_iff.mpr fun _ ↦ SignedMeasure.measurable_rnDeriv _ _)

/-- The polar Radon–Nikodym derivative `polarRNDeriv M` is Bochner integrable with respect to
`M.variation`. -/
theorem integrable_polarRNDeriv {X : Type*} [MeasurableSpace X] {m : ℕ}
    (M : VectorMeasure X (EuclideanSpace ℝ (Fin m))) :
    Integrable (polarRNDeriv M) M.variation :=
  integrable_piLp_iff.mpr fun _ ↦ SignedMeasure.integrable_rnDeriv _ _

/-- Coordinatewise polar decomposition set-integral formula: when `M.variation` is finite,
integrating `(polarRNDeriv M x) i` over a measurable set `s` with respect to `M.variation`
recovers `M s i`. -/
theorem setIntegral_polarRNDeriv {X : Type*} [MeasurableSpace X] {m : ℕ}
    (M : VectorMeasure X (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure M.variation] (i : Fin m)
    ⦃s : Set X⦄ (hs : MeasurableSet s) :
    ∫ x in s, polarRNDeriv M x i ∂M.variation = M s i := by
  have hrn := SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation (coordSignedMeasure M i)
    M.variation (Measure.absolutelyContinuous_of_le (variation_coordSignedMeasure_le M i))
  simpa [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs] using
    congrArg (fun ν : SignedMeasure X ↦ ν s) hrn

/-- Vector-valued polar decomposition set-integral formula: when `M.variation` is finite,
$\int_s \frac{dM}{d|M|} \, d|M| = M(s)$ for every measurable set $s$. -/
theorem setIntegral_polarRNDeriv_eq {X : Type*} [MeasurableSpace X] {m : ℕ}
    (M : VectorMeasure X (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure M.variation]
    ⦃s : Set X⦄ (hs : MeasurableSet s) :
    ∫ x in s, polarRNDeriv M x ∂M.variation = M s := by
  ext i
  rw [eval_integral_piLp (fun j ↦ ((integrable_polarRNDeriv M).integrableOn (s := s)).eval_piLp j),
    setIntegral_polarRNDeriv M i hs]

private lemma integrable_bddCont_mul {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} (φ : X →ᵇ ℝ) {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (fun x ↦ φ x * f x) μ :=
  hf.bdd_mul φ.continuous.aestronglyMeasurable (Eventually.of_forall φ.norm_coe_le_norm)

private lemma integral_bddCont_sub_of_toSignedMeasure_sub_eq {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ₁ μ₂ ν₁ ν₂ : Measure X}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (heq : μ₁.toSignedMeasure - μ₂.toSignedMeasure = ν₁.toSignedMeasure - ν₂.toSignedMeasure)
    (φ : X →ᵇ ℝ) :
    ∫ x, φ x ∂μ₁ - ∫ x, φ x ∂μ₂ = ∫ x, φ x ∂ν₁ - ∫ x, φ x ∂ν₂ := by
  have hmeas : μ₁ + ν₂ = ν₁ + μ₂ := by
    ext E hE
    have hE_eq := congrArg (fun s : SignedMeasure X ↦ s E) heq
    simp only [Measure.toSignedMeasure_sub_apply hE, measureReal_def] at hE_eq
    have hreal : (μ₁ E).toReal + (ν₂ E).toReal = (ν₁ E).toReal + (μ₂ E).toReal := by linarith
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
    exact (ENNReal.toReal_eq_toReal_iff'
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)).mp hreal
  have hint_add : ∫ x, φ x ∂μ₁ + ∫ x, φ x ∂ν₂ = ∫ x, φ x ∂ν₁ + ∫ x, φ x ∂μ₂ := by
    rw [← integral_add_measure (φ.integrable μ₁) (φ.integrable ν₂), hmeas,
      integral_add_measure (φ.integrable ν₁) (φ.integrable μ₂)]
  linarith

/-- Pairing a bounded continuous function $\varphi$ against $\langle w, \frac{dM}{d|M|} \rangle$
with respect to $|M|$ equals the coordinatewise Jordan-decomposition signed integrals. -/
theorem integral_bddCont_inner_polarRNDeriv {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {m : ℕ} (M : VectorMeasure X (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure M.variation] (φ : X →ᵇ ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    ∫ x, φ x * ⟪w, polarRNDeriv M x⟫_ℝ ∂M.variation =
      ∑ i : Fin m, w i *
        (∫ x, φ x ∂(coordSignedMeasure M i).toJordanDecomposition.posPart -
          ∫ x, φ x ∂(coordSignedMeasure M i).toJordanDecomposition.negPart) := by
  have hcoord : ∀ i : Fin m,
      ∫ x, φ x * polarRNDeriv M x i ∂M.variation =
        ∫ x, φ x ∂(coordSignedMeasure M i).toJordanDecomposition.posPart -
          ∫ x, φ x ∂(coordSignedMeasure M i).toJordanDecomposition.negPart := fun i ↦ by
    let s := coordSignedMeasure M i
    let r := s.rnDeriv M.variation
    have hr_int : Integrable r M.variation := SignedMeasure.integrable_rnDeriv s M.variation
    have hr_meas : Measurable r := SignedMeasure.measurable_rnDeriv s M.variation
    have hwd : M.variation.withDensityᵥ r = s :=
      SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation s M.variation
        (Measure.absolutelyContinuous_of_le (variation_coordSignedMeasure_le M i))
    have : IsFiniteMeasure (M.variation.withDensity fun x ↦ ENNReal.ofReal (r x)) :=
      isFiniteMeasure_withDensity_ofReal hr_int.2
    have : IsFiniteMeasure (M.variation.withDensity fun x ↦ ENNReal.ofReal (-r x)) :=
      isFiniteMeasure_withDensity_ofReal hr_int.neg.2
    have hdecomp := ((withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hr_int).symm
      |>.trans hwd).trans s.toSignedMeasure_toJordanDecomposition.symm
    rw [← integral_bddCont_sub_of_toSignedMeasure_sub_eq hdecomp φ,
      integral_withDensity_eq_integral_toReal_smul hr_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul (f := fun x ↦ ENNReal.ofReal (-r x))
        (measurable_neg.comp hr_meas).ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hint_pos : Integrable (fun x ↦ (ENNReal.ofReal (r x)).toReal * φ x) M.variation :=
      ((integrable_bddCont_mul φ hr_int.pos_part).congr
        (Eventually.of_forall fun x ↦ by simp [ENNReal.toReal_ofReal', mul_comm]))
    have hint_neg : Integrable (fun x ↦ (ENNReal.ofReal (-r x)).toReal * φ x) M.variation :=
      ((integrable_bddCont_mul φ hr_int.neg.pos_part).congr
        (Eventually.of_forall fun x ↦ by simp [ENNReal.toReal_ofReal', mul_comm]))
    simp only [smul_eq_mul]
    rw [← integral_sub hint_pos hint_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [polarRNDeriv_apply, r, s, ENNReal.toReal_ofReal']
    rcases le_total 0 (coordSignedMeasure M i |>.rnDeriv M.variation x) with hx | hx
    · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), mul_comm]
    · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), mul_comm]
  have hpoint : (fun x ↦ φ x * ⟪w, polarRNDeriv M x⟫_ℝ) =
      fun x ↦ ∑ i : Fin m, w i * (φ x * polarRNDeriv M x i) := by
    ext x; rw [PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [RCLike.inner_apply, mul_left_comm, mul_comm]
  rw [hpoint, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, hcoord i]
  · exact fun i _ ↦ (integrable_bddCont_mul φ (SignedMeasure.integrable_rnDeriv _ _)).const_mul _

/-- Polar Radon–Nikodym unit-sphere theorem: when `M.variation` is finite,
$\lVert \mathrm{polarRNDeriv}(M)(x) \rVert = 1$ for `M.variation`-almost every $x \in X$. -/
theorem ae_norm_polarRNDeriv_eq_one {X : Type*} [MeasurableSpace X] {m : ℕ}
    (M : VectorMeasure X (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure M.variation] :
    ∀ᵐ x ∂M.variation, ‖polarRNDeriv M x‖ = 1 := by
  have hle_var : M.variation ≤ M.variation.withDensity (fun x ↦ ‖polarRNDeriv M x‖ₑ) :=
    MeasureTheory.VectorMeasure.variation_le_of_forall_eNorm_le fun s hs ↦ by
      rw [← setIntegral_polarRNDeriv_eq M hs, MeasureTheory.withDensity_apply _ hs]
      exact eNorm_integral_le_lintegral_eNorm (polarRNDeriv M)
  obtain ⟨w, hw_mem, hw_sup⟩ := isSublinearHomogeneous_norm (m := m).exists_seq_polarSet_iSup_eq
  have hw_norm : ∀ k, ‖w k‖ ≤ 1 := fun k ↦ by
    by_cases hwk : w k = 0
    · simp [hwk]
    · have hpos : 0 < ‖w k‖ := norm_pos_iff.mpr hwk
      have hsq : ‖w k‖ ^ 2 ≤ ‖w k‖ := by simpa [real_inner_self_eq_norm_sq] using hw_mem k (w k)
      nlinarith
  have hae_le_one : ∀ᵐ x ∂M.variation, ‖polarRNDeriv M x‖ ≤ 1 := by
    have hk_ae : ∀ k : ℕ, ∀ᵐ x ∂M.variation, ⟪w k, polarRNDeriv M x⟫_ℝ ≤ 1 := fun k ↦ by
      rw [ae_iff]
      have hsub : {x : X | ¬⟪w k, polarRNDeriv M x⟫_ℝ ≤ 1} =
          ⋃ n : ℕ, {x : X | 1 + 1 / (n + 1 : ℝ) ≤ ⟪w k, polarRNDeriv M x⟫_ℝ} := by
        ext x; simp only [mem_ofPred_eq, not_le, mem_iUnion]
        refine ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx); ⟨n, by linarith⟩,
          fun ⟨n, hn⟩ ↦ ?_⟩
        have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
        linarith
      rw [hsub, measure_iUnion_null_iff]
      intro n
      let E : Set X := {x : X | 1 + 1 / (n + 1 : ℝ) ≤ ⟪w k, polarRNDeriv M x⟫_ℝ}
      have hE_meas : MeasurableSet E := measurableSet_le measurable_const
        ((InnerProductSpace.toDual ℝ _ (w k)).continuous.measurable.comp
          (measurable_polarRNDeriv M))
      have hint_inner : IntegrableOn (fun x ↦ ⟪w k, polarRNDeriv M x⟫_ℝ) E M.variation :=
        (InnerProductSpace.toDual ℝ _ (w k)).integrable_comp
          ((integrable_polarRNDeriv M).integrableOn (s := E))
      have hlow : (1 + 1 / (n + 1 : ℝ)) * (M.variation E).toReal ≤
          ∫ x in E, ⟪w k, polarRNDeriv M x⟫_ℝ ∂M.variation := by
        have hconst : ∫ _ in E, (1 + 1 / (n + 1 : ℝ)) ∂M.variation =
            (1 + 1 / (n + 1 : ℝ)) * (M.variation E).toReal := by simp [measureReal_def, mul_comm]
        exact hconst ▸ setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint_inner
          hE_meas fun _ hx ↦ hx
      have hupp : ∫ x in E, ⟪w k, polarRNDeriv M x⟫_ℝ ∂M.variation ≤ (M.variation E).toReal := by
        have hcomm := (InnerProductSpace.toDual ℝ _ (w k)).integral_comp_comm
          ((integrable_polarRNDeriv M).integrableOn (s := E))
        have hinner_eq : ∫ x in E, ⟪w k, polarRNDeriv M x⟫_ℝ ∂M.variation = ⟪w k, M E⟫_ℝ := by
          simpa [InnerProductSpace.toDual_apply_apply, setIntegral_polarRNDeriv_eq M hE_meas]
            using hcomm
        rw [hinner_eq]
        calc
          ⟪w k, M E⟫_ℝ ≤ ‖w k‖ * ‖M E‖ := real_inner_le_norm _ _
          _ ≤ 1 * ‖M E‖ := mul_le_mul_of_nonneg_right (hw_norm k) (norm_nonneg _)
          _ = (‖M E‖ₑ).toReal := by simp
          _ ≤ (M.variation E).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (M.eNorm_measure_le_variation E)
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      have hzero : (M.variation E).toReal = 0 := by
        nlinarith [ENNReal.toReal_nonneg (a := M.variation E)]
      exact (ENNReal.toReal_eq_zero_iff (M.variation E)).mp hzero |>.resolve_right
        (measure_ne_top _ _)
    filter_upwards [ae_all_iff.mpr hk_ae] with x hx
    rw [hw_sup (polarRNDeriv M x)]
    exact ciSup_le hx
  have hge_var : M.variation.withDensity (fun x ↦ ‖polarRNDeriv M x‖ₑ) ≤
      M.variation.withDensity (fun _ ↦ 1) := by
    refine withDensity_mono ?_
    filter_upwards [hae_le_one] with x hx
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr hx
  have hd : M.variation.withDensity (fun x ↦ ‖polarRNDeriv M x‖ₑ) =
      M.variation.withDensity (fun _ ↦ 1) :=
    le_antisymm hge_var (by simpa using hle_var)
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (measurable_polarRNDeriv M).eNorm.aemeasurable measurable_const.aemeasurable).mp hd
  filter_upwards [hae] with x hx
  simpa using congrArg ENNReal.toReal hx

/-- The Reshetnyak functional $\mathcal{F}_\Phi(M) \coloneqq \int_X \Phi\!\left(\frac{dM}{d|M|}(x)
\right) d|M|(x)$ associated to an integrand $\Phi : \mathbb{R}^m \to \mathbb{R}$ and a vector
measure $M$. -/
def reshetnyakFunctional {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (M : VectorMeasure X (EuclideanSpace ℝ (Fin m))) : ℝ :=
  ∫ x, Φ (polarRNDeriv M x) ∂M.variation

/-- Definitional unfolding of `reshetnyakFunctional`. -/
theorem reshetnyakFunctional_def {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) (M : VectorMeasure X (EuclideanSpace ℝ (Fin m))) :
    reshetnyakFunctional Φ M = ∫ x, Φ (polarRNDeriv M x) ∂M.variation := by
  rfl

/-- The Reshetnyak functional of the zero vector measure vanishes. -/
@[simp, grind =]
theorem reshetnyakFunctional_zero {X : Type*} [MeasurableSpace X] {m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    reshetnyakFunctional Φ (0 : VectorMeasure X (EuclideanSpace ℝ (Fin m))) = 0 := by
  simp [reshetnyakFunctional]

/-- For the Euclidean norm $\Phi(v) = \lVert v \rVert$, the Reshetnyak functional equals the total
variation mass $|M|(X)$. -/
theorem reshetnyakFunctional_norm {X : Type*} [MeasurableSpace X] {m : ℕ}
    (M : VectorMeasure X (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure M.variation] :
    reshetnyakFunctional (fun v ↦ ‖v‖) M = (M.variation Set.univ).toReal := by
  rw [reshetnyakFunctional, integral_congr_ae (ae_norm_polarRNDeriv_eq_one M)]
  simp [measureReal_def]

/-- Integrability of $\Phi \circ \mathrm{polarRNDeriv}(M)$ with respect to `M.variation` whenever
$\Phi$ is sublinear and `M.variation` is finite. -/
theorem IsSublinearHomogeneous.integrable_polarRNDeriv {X : Type*} [MeasurableSpace X] {m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : IsSublinearHomogeneous Φ)
    (M : VectorMeasure X (EuclideanSpace ℝ (Fin m))) [IsFiniteMeasure M.variation] :
    Integrable (fun x ↦ Φ (polarRNDeriv M x)) M.variation := by
  obtain ⟨C, _, hC⟩ := hΦ.exists_bound_norm
  refine Integrable.mono' (integrable_const C)
    (hΦ.continuous.measurable.comp (measurable_polarRNDeriv M)).aestronglyMeasurable ?_
  filter_upwards [ae_norm_polarRNDeriv_eq_one M] with x hx
  simpa [Real.norm_eq_abs, hx] using hC (polarRNDeriv M x)

/-- The $\mathbb{R}^m$-valued vector measure $\nu.\mathrm{withDensity}_v\,g$ sending each measurable
set $s \subseteq X$ to $\int_s g \, d\nu$ when $g \in L^1(\nu; \mathbb{R}^m)$ (and $0$ otherwise).
-/
def vectorMeasureWithDensity {X : Type*} [MeasurableSpace X] {m : ℕ}
    (ν : Measure X) (g : X → EuclideanSpace ℝ (Fin m)) :
    VectorMeasure X (EuclideanSpace ℝ (Fin m)) :=
  ν.withDensityᵥ g

/-- Definitional unfolding of `vectorMeasureWithDensity`. -/
theorem vectorMeasureWithDensity_def {X : Type*} [MeasurableSpace X] {m : ℕ}
    (ν : Measure X) (g : X → EuclideanSpace ℝ (Fin m)) :
    vectorMeasureWithDensity ν g = ν.withDensityᵥ g := by
  rfl

/-- Evaluating `vectorMeasureWithDensity ν g` on a measurable set `s` gives the Bochner set
integral $\int_s g \, d\nu$. -/
theorem vectorMeasureWithDensity_apply {X : Type*} [MeasurableSpace X] {m : ℕ}
    {ν : Measure X} {g : X → EuclideanSpace ℝ (Fin m)} (hg : Integrable g ν)
    ⦃s : Set X⦄ (hs : MeasurableSet s) :
    vectorMeasureWithDensity ν g s = ∫ x in s, g x ∂ν :=
  withDensityᵥ_apply hg hs

/-- Coordinatewise evaluation of `vectorMeasureWithDensity ν g` on a measurable set `s`. -/
@[simp, grind =]
theorem vectorMeasureWithDensity_coord_apply {X : Type*} [MeasurableSpace X] {m : ℕ}
    {ν : Measure X} {g : X → EuclideanSpace ℝ (Fin m)} (hg : Integrable g ν) (i : Fin m)
    ⦃s : Set X⦄ (hs : MeasurableSet s) :
    vectorMeasureWithDensity ν g s i = ∫ x in s, g x i ∂ν := by
  rw [vectorMeasureWithDensity_apply hg hs,
    eval_integral_piLp (fun j ↦ (hg.integrableOn (s := s)).eval_piLp j)]

/-- The total variation of `vectorMeasureWithDensity ν g` is always a finite measure. -/
instance instIsFiniteMeasureVariationVectorMeasureWithDensity {X : Type*} [MeasurableSpace X]
    {m : ℕ} (ν : Measure X) (g : X → EuclideanSpace ℝ (Fin m)) :
    IsFiniteMeasure (vectorMeasureWithDensity ν g).variation := by
  classical
  rw [vectorMeasureWithDensity_def]
  by_cases hg : Integrable g ν
  · have : IsFiniteMeasure (ν.withDensity fun x ↦ ‖g x‖ₑ) := isFiniteMeasure_withDensity hg.2.ne
    exact isFiniteMeasure_of_le _ (Measure.variation_withDensityᵥ_le ν g)
  · have hzero : ν.withDensityᵥ g = 0 := dite_eq_right_iff.mpr fun h ↦ absurd h hg
    rw [hzero, VectorMeasure.variation_zero]
    infer_instance

/-- Exact variation density formula: $|\nu.\mathrm{withDensity}_v\,g| = \lVert g \rVert_e \cdot \nu$
for $g \in L^1(\nu; \mathbb{R}^m)$. -/
theorem variation_vectorMeasureWithDensity {X : Type*} [MeasurableSpace X] {m : ℕ}
    {ν : Measure X} {g : X → EuclideanSpace ℝ (Fin m)} (hg : Integrable g ν) :
    (vectorMeasureWithDensity ν g).variation = ν.withDensity (fun x ↦ ‖g x‖ₑ) :=
  Measure.variation_withDensityᵥ hg

/-- Classical density representation of the Reshetnyak functional on `ν.withDensityᵥ g`:
for $g \in L^1(\nu; \mathbb{R}^m)$ and sublinear positively $1$-homogeneous $\Phi$,
$\mathcal{F}_\Phi(\nu.\mathrm{withDensity}_v\,g) = \int_X \Phi(g(x)) \, d\nu(x)$. -/
theorem reshetnyakFunctional_withDensityᵥ {X : Type*} [MeasurableSpace X] {m : ℕ}
    {ν : Measure X} {g : X → EuclideanSpace ℝ (Fin m)} {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦ : IsSublinearHomogeneous Φ) (hg : Integrable g ν) :
    reshetnyakFunctional Φ (ν.withDensityᵥ g) = ∫ x, Φ (g x) ∂ν := by
  let M := ν.withDensityᵥ g
  have hvar : M.variation = ν.withDensity (fun x ↦ ‖g x‖ₑ) := Measure.variation_withDensityᵥ hg
  have : IsFiniteMeasure M.variation := hvar ▸ isFiniteMeasure_withDensity hg.2.ne
  let u : X → EuclideanSpace ℝ (Fin m) := fun x ↦ (‖g x‖)⁻¹ • g x
  have hu_aesm_ν : AEStronglyMeasurable u ν :=
    hg.aestronglyMeasurable.norm.aemeasurable.inv.aestronglyMeasurable.smul hg.aestronglyMeasurable
  have hu_aesm : AEStronglyMeasurable u M.variation :=
    hvar ▸ hu_aesm_ν.mono_ac (withDensity_absolutelyContinuous ν _)
  have hu_int : Integrable u M.variation := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hu_aesm (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : g x = 0
    · simp [u, hx]
    · simp [u, norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hx).ne']
  have hae_polar : polarRNDeriv M =ᵐ[M.variation] u := by
    refine (integrable_polarRNDeriv M).ae_eq_of_forall_setIntegral_eq _ _ hu_int fun s hs _ ↦ ?_
    rw [setIntegral_polarRNDeriv_eq M hs, show M s = ∫ x in s, g x ∂ν from withDensityᵥ_apply hg hs,
      hvar, setIntegral_withDensity_eq_setIntegral_toReal_smul₀
        hg.aestronglyMeasurable.eNorm.restrict (Eventually.of_forall fun _ ↦ eNorm_lt_top) u hs]
    refine setIntegral_congr_ae hs (Eventually.of_forall fun x _ ↦ ?_)
    by_cases hx : g x = 0
    · simp [u, hx]
    · simp [u, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne']
  rw [reshetnyakFunctional, integral_congr_ae (hae_polar.mono fun x hx ↦ congrArg Φ hx), hvar,
    integral_withDensity_eq_integral_toReal_smul₀ hg.aestronglyMeasurable.eNorm
      (Eventually.of_forall fun _ ↦ eNorm_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [toReal_eNorm, smul_eq_mul, u]
  by_cases hx : g x = 0
  · simp [hx, hΦ.map_zero]
  · have hpos : 0 < ‖g x‖ := norm_pos_iff.mpr hx
    rw [hΦ.map_smul_of_nonneg (inv_nonneg.mpr hpos.le), ← mul_assoc, mul_inv_cancel₀ hpos.ne',
      one_mul]

/-- Classical density representation of the Reshetnyak functional on
`vectorMeasureWithDensity ν g`. -/
theorem reshetnyakFunctional_withDensity {X : Type*} [MeasurableSpace X] {m : ℕ}
    {ν : Measure X} {g : X → EuclideanSpace ℝ (Fin m)} {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦ : IsSublinearHomogeneous Φ) (hg : Integrable g ν) :
    reshetnyakFunctional Φ (vectorMeasureWithDensity ν g) = ∫ x, Φ (g x) ∂ν :=
  reshetnyakFunctional_withDensityᵥ hΦ hg

/-- Coercivity of the Reshetnyak functional: if $\Phi$ is sublinear and satisfies
$c \lVert v \rVert \le \Phi(v)$ with $c > 0$, then $0 \le \mathcal{F}_\Phi(M)$ and
$|M|(X) \le c^{-1} \mathcal{F}_\Phi(M)$. -/
theorem variation_univ_le_of_coercive {X : Type*} [MeasurableSpace X] {m : ℕ}
    {Φ : EuclideanSpace ℝ (Fin m) → ℝ} (hΦ : IsSublinearHomogeneous Φ) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v, c * ‖v‖ ≤ Φ v) (M : VectorMeasure X (EuclideanSpace ℝ (Fin m)))
    [IsFiniteMeasure M.variation] :
    0 ≤ reshetnyakFunctional Φ M ∧
      (M.variation Set.univ).toReal ≤ c⁻¹ * reshetnyakFunctional Φ M := by
  have hbound : c * (M.variation Set.univ).toReal ≤ reshetnyakFunctional Φ M := by
    have hconst : ∫ _ : X, c ∂M.variation = c * (M.variation Set.univ).toReal := by
      simp [measureReal_def, mul_comm]
    rw [← hconst, reshetnyakFunctional]
    refine integral_mono_ae (integrable_const c) (hΦ.integrable_polarRNDeriv M) ?_
    filter_upwards [ae_norm_polarRNDeriv_eq_one M] with x hx
    simpa [hx] using hcoerc (polarRNDeriv M x)
  exact ⟨le_trans (mul_nonneg hc.le ENNReal.toReal_nonneg) hbound, (le_inv_mul_iff₀ hc).mpr hbound⟩

/-! ### Section 3: Weak* Convergence, Reshetnyak LSC, and Sequential Compactness -/

/-- Weak$^*$ convergence of $\mathbb{R}^m$-valued vector measures against bounded continuous
functions $X \to_b \mathbb{R}$, formulated coordinatewise via Jordan decompositions. -/
def TendstoWeakStarVectorMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {m : ℕ}
    (M : ℕ → VectorMeasure X (EuclideanSpace ℝ (Fin m)))
    (M₀ : VectorMeasure X (EuclideanSpace ℝ (Fin m))) : Prop :=
  ∀ (i : Fin m) (φ : X →ᵇ ℝ),
    Tendsto (fun n ↦ ∫ x, φ x ∂(coordSignedMeasure (M n) i).toJordanDecomposition.posPart -
        ∫ x, φ x ∂(coordSignedMeasure (M n) i).toJordanDecomposition.negPart)
      atTop (𝓝 (∫ x, φ x ∂(coordSignedMeasure M₀ i).toJordanDecomposition.posPart -
        ∫ x, φ x ∂(coordSignedMeasure M₀ i).toJordanDecomposition.negPart))

/-- Definitional unfolding of `TendstoWeakStarVectorMeasure`. -/
theorem tendstoWeakStarVectorMeasure_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {m : ℕ} (M : ℕ → VectorMeasure X (EuclideanSpace ℝ (Fin m)))
    (M₀ : VectorMeasure X (EuclideanSpace ℝ (Fin m))) :
    TendstoWeakStarVectorMeasure M M₀ ↔
      ∀ (i : Fin m) (φ : X →ᵇ ℝ),
        Tendsto (fun n ↦ ∫ x, φ x ∂(coordSignedMeasure (M n) i).toJordanDecomposition.posPart -
            ∫ x, φ x ∂(coordSignedMeasure (M n) i).toJordanDecomposition.negPart)
          atTop (𝓝 (∫ x, φ x ∂(coordSignedMeasure M₀ i).toJordanDecomposition.posPart -
            ∫ x, φ x ∂(coordSignedMeasure M₀ i).toJordanDecomposition.negPart)) := by
  rfl

/-- Under finite total variation, weak$^*$ convergence implies convergence of polar-density pairings
$\int_X \varphi(x) \langle w, \frac{dM_n}{d|M_n|}(x) \rangle \, d|M_n|(x)$ for all
$\varphi \in C_b(X, \mathbb{R})$ and $w \in \mathbb{R}^m$. -/
theorem TendstoWeakStarVectorMeasure.tendsto_integral_bddCont_inner_polarRNDeriv
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {m : ℕ}
    {M : ℕ → VectorMeasure X (EuclideanSpace ℝ (Fin m))}
    {M₀ : VectorMeasure X (EuclideanSpace ℝ (Fin m))}
    [∀ n, IsFiniteMeasure (M n).variation] [IsFiniteMeasure M₀.variation]
    (hM : TendstoWeakStarVectorMeasure M M₀) (φ : X →ᵇ ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun n ↦ ∫ x, φ x * ⟪w, polarRNDeriv (M n) x⟫_ℝ ∂(M n).variation)
      atTop (𝓝 (∫ x, φ x * ⟪w, polarRNDeriv M₀ x⟫_ℝ ∂M₀.variation)) := by
  simp_rw [integral_bddCont_inner_polarRNDeriv]
  exact tendsto_finsetSum _ fun i _ ↦ (hM i φ).const_mul (w i)

private lemma sum_telescoping_urysohn (N : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range N, (g k * ∏ j ∈ Finset.range k, (1 - g j)) =
      1 - ∏ k ∈ Finset.range N, (1 - g k) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, Finset.prod_range_succ, ih]; ring

private lemma exists_bddCont_partition_of_disjoint_isClosed {X : Type*} [TopologicalSpace X]
    [NormalSpace X] (N : ℕ) (F : ℕ → Set X) (hF_closed : ∀ k ≤ N, IsClosed (F k))
    (hF_disj : Pairwise (Disjoint on F)) :
    ∃ φ : ℕ → (X →ᵇ ℝ),
      (∀ k ≤ N, ∀ x, 0 ≤ φ k x) ∧
      (∀ k ≤ N, ∀ x, φ k x ≤ 1) ∧
      (∀ x, ∑ k ∈ Finset.range (N + 1), φ k x ≤ 1) ∧
      (∀ m ≤ N, ∀ x ∈ F m, ∀ k ≤ N, φ k x = if k = m then 1 else 0) := by
  have hex : ∀ k : ℕ, ∃ ψ : X →ᵇ ℝ,
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      (k ≤ N → (∀ x ∈ F k, ψ x = 1) ∧ ∀ j ≤ N, j ≠ k → ∀ x ∈ F j, ψ x = 0) := fun k ↦ by
    by_cases hk : k ≤ N
    · let C : Set X := ⋃ j ∈ (Finset.range (N + 1)).erase k, F j
      have hC_closed : IsClosed C := isClosed_biUnion_finset fun j hj ↦
        hF_closed j (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj)))
      have hdisj : Disjoint C (F k) :=
        disjoint_iUnion₂_left.mpr fun j hj ↦ hF_disj (Finset.ne_of_mem_erase hj)
      obtain ⟨f, hf0, hf1, hfIcc⟩ :=
        exists_continuous_zero_one_of_isClosed hC_closed (hF_closed k hk) hdisj
      let ψ : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f f.continuous 1 fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hfIcc x).1]; exact (hfIcc x).2
      refine ⟨ψ, fun x ↦ ?_, fun _ ↦ ⟨fun x hx ↦ ?_, fun j hj hjk x hx ↦ ?_⟩⟩
      · simpa [ψ, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hfIcc x
      · simpa [ψ, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hf1 hx
      · have hxC : x ∈ C := mem_iUnion₂.mpr
          ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩, hx⟩
        simpa [ψ, BoundedContinuousFunction.coe_ofNormedAddCommGroup] using hf0 hxC
    · exact ⟨0, fun _ ↦ by simp, fun h ↦ absurd h hk⟩
  choose ψ hψ_Icc hψ_sep using hex
  let φ : ℕ → (X →ᵇ ℝ) := fun k ↦ ψ k * ∏ j ∈ Finset.range k, (1 - ψ j)
  have hφ_eval : ∀ k x, φ k x = ψ k x * ∏ j ∈ Finset.range k, (1 - ψ j x) := fun k x ↦ by simp [φ]
  have hprod_nonneg : ∀ k x, 0 ≤ ∏ j ∈ Finset.range k, (1 - ψ j x) :=
    fun k x ↦ Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hψ_Icc j x).2
  have hprod_le_one : ∀ k x, ∏ j ∈ Finset.range k, (1 - ψ j x) ≤ 1 :=
    fun k x ↦ Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (hψ_Icc j x).2)
      (fun j _ ↦ sub_le_self 1 (hψ_Icc j x).1)
  refine ⟨φ, fun k _ x ↦ ?_, fun k _ x ↦ ?_, fun x ↦ ?_, fun m hm x hx k hk ↦ ?_⟩
  · rw [hφ_eval]; exact mul_nonneg (hψ_Icc k x).1 (hprod_nonneg k x)
  · rw [hφ_eval]
    simpa using mul_le_mul (hψ_Icc k x).2 (hprod_le_one k x) (hprod_nonneg k x) zero_le_one
  · simp_rw [hφ_eval, sum_telescoping_urysohn (N + 1) (fun k ↦ ψ k x)]
    linarith [hprod_nonneg (N + 1) x]
  · rw [hφ_eval]
    rcases lt_trichotomy k m with hkm | rfl | hmk
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm.ne, (hψ_sep k hk).2 m hm hkm.ne' x hx, zero_mul]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, (hψ_sep k hk).1 x hx, one_mul]
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [(hψ_sep j (hjk.le.trans hk)).2 k hk hjk.ne' x hx, sub_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmk.ne']
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.mpr hmk) ?_)
      rw [(hψ_sep m hm).1 x hx, sub_self]

private lemma eventually_le_reshetnyakFunctional_of_lt {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦ : IsSublinearHomogeneous Φ) (hΦ_nonneg : ∀ v, 0 ≤ Φ v)
    {M : ℕ → VectorMeasure X (EuclideanSpace ℝ (Fin m))}
    {M₀ : VectorMeasure X (EuclideanSpace ℝ (Fin m))}
    [∀ n, IsFiniteMeasure (M n).variation] [IsFiniteMeasure M₀.variation]
    (hM : TendstoWeakStarVectorMeasure M M₀) {r : ℝ} (hr : r < reshetnyakFunctional Φ M₀) :
    ∀ᶠ n in atTop, r ≤ reshetnyakFunctional Φ (M n) := by
  obtain ⟨w_raw, hw_raw_mem, hw_raw_sup⟩ := hΦ.exists_seq_polarSet_iSup_eq
  let w : ℕ → EuclideanSpace ℝ (Fin m) := fun k ↦ Nat.casesOn k 0 w_raw
  have hw0 : w 0 = 0 := rfl
  have hw_mem : ∀ k, w k ∈ sublinearPolarSet Φ := fun k ↦ by
    cases k with
    | zero => intro v; rw [hw0, inner_zero_left]; exact hΦ_nonneg v
    | succ k => exact hw_raw_mem k
  have hw_sup : ∀ v, Φ v = ⨆ k : ℕ, ⟪w k, v⟫_ℝ := fun v ↦ by
    have hbdd : BddAbove (Set.range fun k : ℕ ↦ ⟪w k, v⟫_ℝ) :=
      ⟨Φ v, by rintro _ ⟨k, rfl⟩; exact hw_mem k v⟩
    refine le_antisymm ?_ (ciSup_le fun k ↦ hw_mem k v)
    rw [hw_raw_sup v]
    exact ciSup_le fun k ↦ le_ciSup hbdd (k + 1)
  let g : ℕ → X → ℝ := fun N x ↦
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun k ↦ ⟪w k, polarRNDeriv M₀ x⟫_ℝ
  have hg_nonneg : ∀ N x, 0 ≤ g N x := fun N x ↦ by
    simpa [hw0] using Finset.le_sup' (fun k ↦ ⟪w k, polarRNDeriv M₀ x⟫_ℝ)
      (Finset.mem_range.mpr (Nat.zero_lt_succ N))
  have hg_le : ∀ N x, g N x ≤ Φ (polarRNDeriv M₀ x) :=
    fun N x ↦ Finset.sup'_le _ _ fun k _ ↦ hw_mem k (polarRNDeriv M₀ x)
  have hg_meas : ∀ N, Measurable (g N) := fun N ↦ by
    have hge : g N = (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun k x ↦ ⟪w k, polarRNDeriv M₀ x⟫_ℝ) := by ext x; simp [g, Finset.sup'_apply]
    rw [hge]
    exact Finset.measurable_sup' _ fun k _ ↦
      (InnerProductSpace.toDual ℝ _ (w k)).continuous.measurable.comp (measurable_polarRNDeriv M₀)
  have hg_mono : ∀ x, Monotone (fun N ↦ g N x) := fun x _ _ h12 ↦
    Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right h12 1))
      Finset.nonempty_range_add_one
  have hg_tendsto_pt : ∀ x, Tendsto (fun N ↦ g N x) atTop (𝓝 (Φ (polarRNDeriv M₀ x))) := fun x ↦ by
    have hbdd_g : BddAbove (Set.range fun N ↦ g N x) :=
      ⟨Φ (polarRNDeriv M₀ x), by rintro _ ⟨N, rfl⟩; exact hg_le N x⟩
    have hsup_eq : (⨆ N, g N x) = Φ (polarRNDeriv M₀ x) := by
      apply le_antisymm (ciSup_le fun N ↦ hg_le N x)
      rw [hw_sup (polarRNDeriv M₀ x)]
      exact ciSup_le fun k ↦ (Finset.le_sup' (fun j ↦ ⟪w j, polarRNDeriv M₀ x⟫_ℝ)
        (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (le_ciSup hbdd_g k)
    exact hsup_eq ▸ tendsto_atTop_ciSup (hg_mono x) hbdd_g
  have hg_int_tendsto :
      Tendsto (fun N ↦ ∫ x, g N x ∂M₀.variation) atTop (𝓝 (reshetnyakFunctional Φ M₀)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ Φ (polarRNDeriv M₀ x))
      (fun N ↦ (hg_meas N).aestronglyMeasurable) (hΦ.integrable_polarRNDeriv M₀)
      (fun N ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall hg_tendsto_pt)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg N x)]; exact hg_le N x
  let ε : ℝ := (reshetnyakFunctional Φ M₀ - r) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N, hN⟩ := (hg_int_tendsto.eventually (Ioi_mem_nhds
    (show reshetnyakFunctional Φ M₀ - ε < reshetnyakFunctional Φ M₀ by linarith))).exists
  let A : ℕ → Set X := fun k ↦
    if k ≤ N then {x : X | ⟪w k, polarRNDeriv M₀ x⟫_ℝ = g N x} else ∅
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦ by
    by_cases hk : k ≤ N
    · simp only [A, hk, ↓reduceIte]
      exact measurableSet_eq_fun ((InnerProductSpace.toDual ℝ _ (w k)).continuous.measurable.comp
        (measurable_polarRNDeriv M₀)) (hg_meas N)
    · simp [A, hk]
  let B : ℕ → Set X := disjointed A
  have hB_meas : ∀ k, MeasurableSet (B k) := MeasurableSet.disjointed hA_meas
  have hB_disj : Pairwise (Disjoint on B) := disjoint_disjointed A
  have hB_cover : (⋃ k ∈ Finset.range (N + 1), B k) = Set.univ := by
    refine eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨k, hk_mem, hk_eq⟩ := (Finset.range (N + 1)).exists_mem_eq_sup'
      Finset.nonempty_range_add_one (fun j ↦ ⟪w j, polarRNDeriv M₀ x⟫_ℝ)
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    have hx_univ : x ∈ ⋃ j, B j := (iUnion_disjointed (f := A)).symm ▸ mem_iUnion.mpr ⟨k, by
      simp only [A, hkN, ↓reduceIte, mem_ofPred_eq]; exact hk_eq.symm⟩
    obtain ⟨j, hjB⟩ := mem_iUnion.mp hx_univ
    have hjN : j ≤ N := by
      by_contra hnj
      have hsub : B j ⊆ ∅ := (disjointed_subset A j).trans (by simp [A, hnj])
      exact notMem_empty x (hsub hjB)
    exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjN), hjB⟩
  let W : ℝ := 1 + ∑ k ∈ Finset.range (N + 1), ‖w k‖
  have hW_pos : 0 < W :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let δ : ℝ := ε / (2 * (N + 1 : ℝ) * W)
  have hδ_pos : 0 < δ := by positivity
  have hexF : ∀ k : ℕ, ∃ F : Set X,
      F ⊆ B k ∧ IsClosed F ∧ (k ≤ N → M₀.variation (B k \ F) < ENNReal.ofReal δ) := fun k ↦ by
    by_cases hk : k ≤ N
    · obtain ⟨F, hFB, hFc, hFdiff⟩ := (hB_meas k).exists_isClosed_sdiff_lt
        (measure_ne_top M₀.variation (B k)) (ENNReal.ofReal_pos.mpr hδ_pos).ne'
      exact ⟨F, hFB, hFc, fun _ ↦ hFdiff⟩
    · exact ⟨∅, empty_subset _, isClosed_empty, fun h ↦ absurd h hk⟩
  choose F hFB hF_closed hF_diff using hexF
  obtain ⟨φ, hφ_nonneg, hφ_le_one, hφ_sum_le, hφ_on_F⟩ :=
    exists_bddCont_partition_of_disjoint_isClosed N F (fun k _ ↦ hF_closed k)
      (fun i j hij ↦ (hB_disj hij).mono (hFB i) (hFB j))
  let UF : Set X := ⋃ m ∈ Finset.range (N + 1), F m
  have hUF_closed : IsClosed UF := isClosed_biUnion_finset fun m _ ↦ hF_closed m
  have hUF_compl_meas : M₀.variation UFᶜ ≤ (N + 1 : ℕ) • ENNReal.ofReal δ := by
    have hsub : UFᶜ ⊆ ⋃ m ∈ Finset.range (N + 1), (B m \ F m) := fun x hx ↦ by
      obtain ⟨m, hm, hxBm⟩ := mem_iUnion₂.mp (hB_cover.symm ▸ mem_univ x)
      exact mem_iUnion₂.mpr ⟨m, hm, hxBm, fun hFm ↦ hx (mem_iUnion₂.mpr ⟨m, hm, hFm⟩)⟩
    calc
      M₀.variation UFᶜ ≤ M₀.variation (⋃ m ∈ Finset.range (N + 1), (B m \ F m)) :=
        measure_mono hsub
      _ ≤ ∑ m ∈ Finset.range (N + 1), M₀.variation (B m \ F m) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ Finset.range (N + 1), ENNReal.ofReal δ :=
        Finset.sum_le_sum fun m hm ↦ (hF_diff m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).le
      _ = (N + 1 : ℕ) • ENNReal.ofReal δ := by simp
  let S₀ : X → ℝ := fun x ↦ ∑ k ∈ Finset.range (N + 1), φ k x * ⟪w k, polarRNDeriv M₀ x⟫_ℝ
  have hg_int : Integrable (g N) M₀.variation := by
    refine Integrable.mono' (hΦ.integrable_polarRNDeriv M₀) (hg_meas N).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg N x)]; exact hg_le N x
  have hS₀_int_term : ∀ k ∈ Finset.range (N + 1),
      Integrable (fun x ↦ φ k x * ⟪w k, polarRNDeriv M₀ x⟫_ℝ) M₀.variation := fun k _ ↦
    integrable_bddCont_mul (φ k)
      ((InnerProductSpace.toDual ℝ _ (w k)).integrable_comp (integrable_polarRNDeriv M₀))
  have hS₀_int : Integrable S₀ M₀.variation := integrable_finsetSum _ hS₀_int_term
  have hdiff_le_ε : ∫ x, g N x ∂M₀.variation - ∫ x, S₀ x ∂M₀.variation ≤ ε := by
    rw [← integral_sub hg_int hS₀_int,
      ← integral_add_compl (f := fun x ↦ g N x - S₀ x) hUF_closed.measurableSet
        (hg_int.sub hS₀_int)]
    have hon_UF : ∫ x in UF, (g N x - S₀ x) ∂M₀.variation = 0 := by
      have hzero_on : EqOn (fun x ↦ g N x - S₀ x) 0 UF := fun x hx ↦ by
        obtain ⟨m, hm_mem, hxFm⟩ := mem_iUnion₂.mp hx
        have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
        have hgm : ⟪w m, polarRNDeriv M₀ x⟫_ℝ = g N x := by
          simpa [A, hmN] using disjointed_subset A m (hFB m hxFm)
        have hsum_m : S₀ x = ⟪w m, polarRNDeriv M₀ x⟫_ℝ := by
          dsimp [S₀]; rw [Finset.sum_eq_single m]
          · rw [hφ_on_F m hmN x hxFm m hmN, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul]
          · intro k hk hkm
            rw [hφ_on_F m hmN x hxFm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
              ite_eq_right_iff.mpr fun h ↦ absurd h hkm, zero_mul]
          · exact fun hm_not ↦ absurd hm_mem hm_not
        simp [hsum_m, hgm]
      rw [setIntegral_congr_fun hUF_closed.measurableSet hzero_on]; simp
    rw [hon_UF, zero_add]
    have hae_bound : ∀ᵐ x ∂M₀.variation.restrict UFᶜ, g N x - S₀ x ≤ 2 * W := by
      filter_upwards [ae_restrict_of_ae (ae_norm_polarRNDeriv_eq_one M₀)] with x hx
      have hgW : g N x ≤ W := Finset.sup'_le _ _ fun k hk ↦ calc
        ⟪w k, polarRNDeriv M₀ x⟫_ℝ ≤ ‖w k‖ * ‖polarRNDeriv M₀ x‖ := real_inner_le_norm _ _
        _ = ‖w k‖ := by rw [hx, mul_one]
        _ ≤ ∑ j ∈ Finset.range (N + 1), ‖w j‖ :=
          Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hk
        _ ≤ W := by dsimp [W]; linarith
      have habs : |S₀ x| ≤ W := calc
        |S₀ x| ≤ ∑ k ∈ Finset.range (N + 1), |φ k x * ⟪w k, polarRNDeriv M₀ x⟫_ℝ| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (N + 1), ‖w k‖ := Finset.sum_le_sum fun k hk ↦ by
          have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [abs_mul, abs_of_nonneg (hφ_nonneg k hkN x)]
          calc
            φ k x * |⟪w k, polarRNDeriv M₀ x⟫_ℝ| ≤ 1 * (‖w k‖ * ‖polarRNDeriv M₀ x‖) :=
              mul_le_mul (hφ_le_one k hkN x) (abs_real_inner_le_norm _ _) (abs_nonneg _)
                zero_le_one
            _ = ‖w k‖ := by rw [one_mul, hx, mul_one]
        _ ≤ W := by dsimp [W]; linarith
      linarith [neg_abs_le (S₀ x)]
    calc
      ∫ x in UFᶜ, (g N x - S₀ x) ∂M₀.variation ≤ ∫ _ in UFᶜ, (2 * W) ∂M₀.variation :=
        integral_mono_ae (hg_int.sub hS₀_int).integrableOn
          (integrableOn_const (measure_ne_top _ _)) hae_bound
      _ = 2 * W * (M₀.variation UFᶜ).toReal := by simp [measureReal_def, mul_comm]
      _ ≤ 2 * W * ((N + 1 : ℝ) * δ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hfin : (N + 1 : ℕ) • ENNReal.ofReal δ ≠ ∞ := by
          rw [nsmul_eq_mul]; exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
        have hle := ENNReal.toReal_mono hfin hUF_compl_meas
        rw [nsmul_eq_mul, ENNReal.toReal_mul, Nat.cast_add, Nat.cast_one,
          ENNReal.toReal_add (ENNReal.natCast_ne_top N) ENNReal.one_ne_top,
          ENNReal.toReal_natCast, ENNReal.toReal_one, ENNReal.toReal_ofReal hδ_pos.le] at hle
        exact hle
      _ = ε := by dsimp [δ]; field_simp [hW_pos.ne']
  have hS₀_split : ∫ x, S₀ x ∂M₀.variation =
      ∑ k ∈ Finset.range (N + 1), ∫ x, φ k x * ⟪w k, polarRNDeriv M₀ x⟫_ℝ ∂M₀.variation :=
    integral_finsetSum _ hS₀_int_term
  have hMn_le : ∀ n : ℕ,
      (∑ k ∈ Finset.range (N + 1),
        ∫ x, φ k x * ⟪w k, polarRNDeriv (M n) x⟫_ℝ ∂(M n).variation) ≤
          reshetnyakFunctional Φ (M n) := fun n ↦ by
    have hterm_int : ∀ k ∈ Finset.range (N + 1),
        Integrable (fun x ↦ φ k x * ⟪w k, polarRNDeriv (M n) x⟫_ℝ) (M n).variation := fun k _ ↦
      integrable_bddCont_mul (φ k)
        ((InnerProductSpace.toDual ℝ _ (w k)).integrable_comp (integrable_polarRNDeriv (M n)))
    rw [← integral_finsetSum _ hterm_int, reshetnyakFunctional]
    refine integral_mono (integrable_finsetSum _ hterm_int) (hΦ.integrable_polarRNDeriv (M n))
      fun x ↦ calc
        ∑ k ∈ Finset.range (N + 1), φ k x * ⟪w k, polarRNDeriv (M n) x⟫_ℝ ≤
            ∑ k ∈ Finset.range (N + 1), φ k x * Φ (polarRNDeriv (M n) x) :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hw_mem k _)
            (hφ_nonneg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) x)
        _ = (∑ k ∈ Finset.range (N + 1), φ k x) * Φ (polarRNDeriv (M n) x) :=
          (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * Φ (polarRNDeriv (M n) x) :=
          mul_le_mul_of_nonneg_right (hφ_sum_le x) (hΦ_nonneg _)
        _ = Φ (polarRNDeriv (M n) x) := one_mul _
  have htendsto_sum :
      Tendsto (fun n ↦ ∑ k ∈ Finset.range (N + 1),
        ∫ x, φ k x * ⟪w k, polarRNDeriv (M n) x⟫_ℝ ∂(M n).variation)
        atTop (𝓝 (∫ x, S₀ x ∂M₀.variation)) :=
    hS₀_split ▸ tendsto_finsetSum _ fun k _ ↦
      hM.tendsto_integral_bddCont_inner_polarRNDeriv (φ k) (w k)
  filter_upwards [htendsto_sum.eventually
    (Ioi_mem_nhds (show ∫ x, S₀ x ∂M₀.variation - ε < ∫ x, S₀ x ∂M₀.variation by linarith))]
    with n hn
  have hr_eq : r = reshetnyakFunctional Φ M₀ - 3 * ε := by dsimp [ε]; ring
  have hN_gt : reshetnyakFunctional Φ M₀ - ε < ∫ x, g N x ∂M₀.variation := hN
  have hn_gt : ∫ x, S₀ x ∂M₀.variation - ε <
      ∑ k ∈ Finset.range (N + 1),
        ∫ x, φ k x * ⟪w k, polarRNDeriv (M n) x⟫_ℝ ∂(M n).variation := hn
  linarith [hMn_le n]

/-- **Reshetnyak lower semicontinuity theorem (`EReal` formulation)**: for a nonnegative sublinear
positively $1$-homogeneous integrand $\Phi : \mathbb{R}^m \to \mathbb{R}$ on a metric Borel space
$X$, if $M_n \stackrel{*}{\rightharpoonup} M_0$, then
$\mathcal{F}_\Phi(M_0) \le \liminf_{n \to \infty} \mathcal{F}_\Phi(M_n)$ in `EReal`. -/
theorem reshetnyakFunctional_ereal_le_liminf {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦ : IsSublinearHomogeneous Φ) (hΦ_nonneg : ∀ v, 0 ≤ Φ v)
    {M : ℕ → VectorMeasure X (EuclideanSpace ℝ (Fin m))}
    {M₀ : VectorMeasure X (EuclideanSpace ℝ (Fin m))}
    [∀ n, IsFiniteMeasure (M n).variation] [IsFiniteMeasure M₀.variation]
    (hM : TendstoWeakStarVectorMeasure M M₀) :
    ((reshetnyakFunctional Φ M₀ : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦ ((reshetnyakFunctional Φ (M n) : ℝ) : EReal)) atTop := by
  have hseq : ∀ k : ℕ, ((reshetnyakFunctional Φ M₀ - 1 / (k + 1 : ℝ) : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦ ((reshetnyakFunctional Φ (M n) : ℝ) : EReal)) atTop := fun k ↦ by
    refine Filter.le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun _ ↦ le_top) ?_
    have hlt : reshetnyakFunctional Φ M₀ - 1 / (k + 1 : ℝ) < reshetnyakFunctional Φ M₀ := by
      have : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      linarith
    filter_upwards [eventually_le_reshetnyakFunctional_of_lt hΦ hΦ_nonneg hM hlt] with n hn
    exact EReal.coe_le_coe_iff.mpr hn
  have htend : Tendsto
      (fun k : ℕ ↦ ((reshetnyakFunctional Φ M₀ - 1 / (k + 1 : ℝ) : ℝ) : EReal))
      atTop (𝓝 ((reshetnyakFunctional Φ M₀ : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr
      (by simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  exact le_of_tendsto htend (Eventually.of_forall hseq)

/-- **Reshetnyak lower semicontinuity theorem (real-valued formulation)**: if
$\mathcal{F}_\Phi(M_n)$ is bounded above and $M_n \stackrel{*}{\rightharpoonup} M_0$, then
$\mathcal{F}_\Phi(M_0) \le \liminf_{n \to \infty} \mathcal{F}_\Phi(M_n)$ in $\mathbb{R}$. -/
theorem reshetnyakFunctional_le_liminf {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦ : IsSublinearHomogeneous Φ) (hΦ_nonneg : ∀ v, 0 ≤ Φ v)
    {M : ℕ → VectorMeasure X (EuclideanSpace ℝ (Fin m))}
    {M₀ : VectorMeasure X (EuclideanSpace ℝ (Fin m))}
    [∀ n, IsFiniteMeasure (M n).variation] [IsFiniteMeasure M₀.variation]
    (hM : TendstoWeakStarVectorMeasure M M₀)
    (hB : ∃ B : ℝ, ∀ n, reshetnyakFunctional Φ (M n) ≤ B) :
    reshetnyakFunctional Φ M₀ ≤
      Filter.liminf (fun n ↦ reshetnyakFunctional Φ (M n)) atTop := by
  obtain ⟨B, hB⟩ := hB
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hsub : reshetnyakFunctional Φ M₀ - δ ≤
      Filter.liminf (fun n ↦ reshetnyakFunctional Φ (M n)) atTop :=
    Filter.le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hB)
      (eventually_le_reshetnyakFunctional_of_lt hΦ hΦ_nonneg hM (by linarith))
  linarith

/-- Convergent-energy corollary of Reshetnyak lower semicontinuity: if
$M_n \stackrel{*}{\rightharpoonup} M_0$ and $\mathcal{F}_\Phi(M_n) \to L$, then
$\mathcal{F}_\Phi(M_0) \le L$. -/
theorem reshetnyakFunctional_le_of_tendsto {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {m : ℕ} {Φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hΦ : IsSublinearHomogeneous Φ) (hΦ_nonneg : ∀ v, 0 ≤ Φ v)
    {M : ℕ → VectorMeasure X (EuclideanSpace ℝ (Fin m))}
    {M₀ : VectorMeasure X (EuclideanSpace ℝ (Fin m))}
    [∀ n, IsFiniteMeasure (M n).variation] [IsFiniteMeasure M₀.variation]
    (hM : TendstoWeakStarVectorMeasure M M₀) {L : ℝ}
    (hL : Tendsto (fun n ↦ reshetnyakFunctional Φ (M n)) atTop (𝓝 L)) :
    reshetnyakFunctional Φ M₀ ≤ L := by
  by_contra! hlt
  let r := (L + reshetnyakFunctional Φ M₀) / 2
  obtain ⟨n, hn_lt, hn_le⟩ :=
    ((hL.eventually (Iio_mem_nhds (show L < r by dsimp [r]; linarith))).and
      (eventually_le_reshetnyakFunctional_of_lt hΦ hΦ_nonneg hM
        (show r < reshetnyakFunctional Φ M₀ by dsimp [r]; linarith))).exists
  have : reshetnyakFunctional Φ (M n) < r := hn_lt
  linarith

/-- Lower semicontinuity of total variation under weak$^*$ convergence: if
$M_n \stackrel{*}{\rightharpoonup} M_0$ and $|M_n|(X) \le C$ for all $n$, then $|M_0|(X) \le C$. -/
theorem variation_univ_le_of_tendstoWeakStar {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {m : ℕ} {M : ℕ → VectorMeasure X (EuclideanSpace ℝ (Fin m))}
    {M₀ : VectorMeasure X (EuclideanSpace ℝ (Fin m))}
    [∀ n, IsFiniteMeasure (M n).variation] [IsFiniteMeasure M₀.variation]
    (hM : TendstoWeakStarVectorMeasure M M₀) {C : ℝ≥0}
    (hC : ∀ n, (M n).variation Set.univ ≤ C) :
    M₀.variation Set.univ ≤ C := by
  have hreal_n : ∀ n, reshetnyakFunctional (fun v ↦ ‖v‖) (M n) ≤ C := fun n ↦ by
    rw [reshetnyakFunctional_norm]; exact ENNReal.toReal_le_coe_of_le_coe (hC n)
  have hliminf : reshetnyakFunctional (fun v ↦ ‖v‖) M₀ ≤
      Filter.liminf (fun n ↦ reshetnyakFunctional (fun v ↦ ‖v‖) (M n)) atTop :=
    reshetnyakFunctional_le_liminf isSublinearHomogeneous_norm (fun _ ↦ norm_nonneg _) hM
      ⟨C, hreal_n⟩
  have hliminf_le :
      Filter.liminf (fun n ↦ reshetnyakFunctional (fun v ↦ ‖v‖) (M n)) atTop ≤ C := by
    refine Filter.liminf_le_of_le (isBoundedUnder_of ⟨0, fun n ↦ ?_⟩) fun b hb ↦ ?_
    · rw [reshetnyakFunctional_norm]; exact ENNReal.toReal_nonneg
    · obtain ⟨n, hn⟩ := hb.exists; exact hn.trans (hreal_n n)
  rw [reshetnyakFunctional_norm] at hliminf
  have htoReal : (M₀.variation Set.univ).toReal ≤ C := hliminf.trans hliminf_le
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal htoReal

private lemma isSeqCompact_prod {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {s : Set α} {t : Set β} (hs : IsSeqCompact s) (ht : IsSeqCompact t) :
    IsSeqCompact (s ×ˢ t) := fun u hu ↦ by
  obtain ⟨a, ha, σ₁, hσ₁, ha_lim⟩ := hs (fun n ↦ (hu n).1)
  obtain ⟨b, hb, σ₂, hσ₂, hb_lim⟩ := ht (fun k ↦ (hu (σ₁ k)).2)
  exact ⟨(a, b), ⟨ha, hb⟩, σ₁ ∘ σ₂, hσ₁.comp hσ₂,
    (ha_lim.comp hσ₂.tendsto_atTop).prodMk_nhds hb_lim⟩

private lemma isSeqCompact_fin_pi {Y : Type*} [TopologicalSpace Y] {s : Set Y}
    (hs : IsSeqCompact s) :
    ∀ m : ℕ, IsSeqCompact {f : Fin m → Y | ∀ i, f i ∈ s}
  | 0 => fun _ _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, id, strictMono_id,
      tendsto_pi_nhds.mpr fun i ↦ i.elim0⟩
  | m + 1 => fun u hu ↦ by
    obtain ⟨y₀, hy₀, σ₁, hσ₁, hy₀_lim⟩ := hs (fun n ↦ hu n 0)
    obtain ⟨y_tail, hy_tail, σ₂, hσ₂, hy_tail_lim⟩ :=
      isSeqCompact_fin_pi hs m (x := fun k j ↦ u (σ₁ k) j.succ) (fun k j ↦ hu (σ₁ k) j.succ)
    exact ⟨Fin.cons y₀ y_tail, fun i ↦ Fin.cases hy₀ (fun j ↦ hy_tail j) i,
      σ₁ ∘ σ₂, hσ₁.comp hσ₂, tendsto_pi_nhds.mpr fun i ↦
        Fin.cases (hy₀_lim.comp hσ₂.tendsto_atTop) (fun j ↦ tendsto_pi_nhds.mp hy_tail_lim j) i⟩

private lemma isSeqCompact_finiteMeasure_le_of_isCompact {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (C : ℝ≥0) {K : Set X}
    (hK : IsCompact K) :
    IsSeqCompact {μ : FiniteMeasure X | μ.mass ≤ C ∧ μ Kᶜ = 0} := fun μ hμ ↦ by
  obtain ⟨m₀, hm₀_mem, σ₁, hσ₁, hm₀_lim⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := C)).isSeqCompact fun n ↦ ⟨zero_le, (hμ n).1⟩
  by_cases hm₀ : m₀ = 0
  · subst hm₀
    refine ⟨0, ⟨zero_le, by simp⟩, σ₁, hσ₁,
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_⟩
    simp only [FiniteMeasure.toMeasure_zero, integral_zero_measure]
    refine squeeze_zero_norm
      (fun k ↦ BoundedContinuousFunction.norm_integral_le_mul_norm (μ (σ₁ k) : Measure X) f)
      (by simpa [FiniteMeasure.mass] using (NNReal.tendsto_coe.mpr hm₀_lim).mul_const ‖f‖)
  · have hm₀_pos : 0 < m₀ := pos_iff_ne_zero.mpr hm₀
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hm₀_lim.eventually (Ioi_mem_nhds hm₀_pos))
    let σ₂ : ℕ → ℕ := fun k ↦ σ₁ (k + N₀)
    have hσ₂ : StrictMono σ₂ := hσ₁.comp (strictMono_id.add_const N₀)
    have hm_lim₂ : Tendsto (fun k ↦ (μ (σ₂ k)).mass) atTop (𝓝 m₀) :=
      hm₀_lim.comp (tendsto_add_atTop_nat N₀)
    have hm_pos₂ : ∀ k, 0 < (μ (σ₂ k)).mass := fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    let P : ℕ → ProbabilityMeasure X := fun k ↦
      ⟨((μ (σ₂ k)).mass⁻¹ • μ (σ₂ k) : FiniteMeasure X).toMeasure, ⟨by
        rw [FiniteMeasure.toMeasure_smul, smul_apply, ENNReal.smul_def, smul_eq_mul,
          ← FiniteMeasure.ennreal_mass, ← ENNReal.coe_mul,
          inv_mul_cancel₀ (hm_pos₂ k).ne', ENNReal.coe_one]⟩⟩
    have hP_toFM : ∀ k, (P k).toFiniteMeasure = (μ (σ₂ k)).mass⁻¹ • μ (σ₂ k) := by
      intro k; ext s hs; rfl
    let S_prob : Set (ProbabilityMeasure X) :=
      ProbabilityMeasure.toFiniteMeasure ⁻¹' {ν : FiniteMeasure X | ν.mass ≤ 1 ∧ ν Kᶜ = 0}
    have hS_prob_compact : IsCompact S_prob := by
      refine (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).isCompact_iff.mpr ?_
      rw [image_preimage_eq_inter_range, ProbabilityMeasure.range_toFiniteMeasure]
      exact (isCompact_setOfPred_finiteMeasure_le_of_isCompact 1 hK).inter_right
        (isClosed_eq (by fun_prop) continuous_const)
    have hP_mem : ∀ k, P k ∈ S_prob := fun k ↦
      ⟨by simp, by rw [hP_toFM]; simp [(hμ (σ₂ k)).2]⟩
    obtain ⟨P₀, hP₀_mem, τ, hτ, hP_lim⟩ := hS_prob_compact.isSeqCompact hP_mem
    have hP_fm_lim : Tendsto (fun j ↦ (P (τ j)).toFiniteMeasure) atTop (𝓝 P₀.toFiniteMeasure) :=
      (ProbabilityMeasure.toFiniteMeasure_isEmbedding X).continuous.tendsto _ |>.comp hP_lim
    have hprod_lim : Tendsto (fun j ↦ (μ (σ₂ (τ j))).mass • (P (τ j)).toFiniteMeasure)
        atTop (𝓝 (m₀ • P₀.toFiniteMeasure)) :=
      (hm_lim₂.comp hτ.tendsto_atTop).smul hP_fm_lim
    have hprod_eq : (fun j ↦ (μ (σ₂ (τ j))).mass • (P (τ j)).toFiniteMeasure) =
        fun j ↦ μ (σ₂ (τ j)) := by
      ext j s hs; rw [hP_toFM, smul_smul, mul_inv_cancel₀ (hm_pos₂ (τ j)).ne', one_smul]
    rw [hprod_eq] at hprod_lim
    refine ⟨m₀ • P₀.toFiniteMeasure, ⟨?_, ?_⟩, σ₂ ∘ τ, hσ₂.comp hτ, hprod_lim⟩
    · have hm0_mass : (m₀ • P₀.toFiniteMeasure).mass = m₀ := by
        rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_smul,
          smul_apply, ENNReal.smul_def, smul_eq_mul, ← FiniteMeasure.ennreal_mass,
          ProbabilityMeasure.mass_toFiniteMeasure, ENNReal.coe_one, mul_one]
      rw [hm0_mass]
      exact hm₀_mem.2
    · have hP₀_Kc : P₀.toFiniteMeasure Kᶜ = 0 := hP₀_mem.2
      simp [hP₀_Kc]

private def vectorMeasureOfCoordSigned {X : Type*} [MeasurableSpace X] {m : ℕ}
    (s : Fin m → SignedMeasure X) : VectorMeasure X (EuclideanSpace ℝ (Fin m)) where
  measureOf' E := WithLp.toLp 2 fun i ↦ s i E
  empty' := by ext i; simp
  not_measurable' E hE := by ext i; simp [(s i).not_measurable hE]
  m_iUnion' f hf hd := by
    have hpi : HasSum (fun n i ↦ s i (f n)) (fun i ↦ s i (⋃ n, f n)) :=
      Pi.hasSum.mpr fun i ↦ (s i).m_iUnion hf hd
    exact hpi.map
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toLinearMap.toAddMonoidHom
      (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ))

private lemma variation_vectorMeasureOfCoordSigned_le {X : Type*} [MeasurableSpace X] {m : ℕ}
    (s : Fin m → SignedMeasure X) :
    (vectorMeasureOfCoordSigned s).variation ≤ ∑ i : Fin m, (s i).variation := by
  refine MeasureTheory.VectorMeasure.variation_le_of_forall_eNorm_le fun E _ ↦ ?_
  let v : EuclideanSpace ℝ (Fin m) := vectorMeasureOfCoordSigned s E
  have hv_eq : v = ∑ i : Fin m, PiLp.single 2 i (s i E) := by
    ext j
    change s j E = (∑ i : Fin m, PiLp.single 2 i (s i E)).ofLp j
    simp
  have hnorm : ‖v‖ ≤ ∑ i : Fin m, ‖s i E‖ := by
    rw [hv_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [PiLp.norm_single]
  calc
    ‖v‖ₑ = ENNReal.ofReal ‖v‖ := (ofReal_norm v).symm
    _ ≤ ENNReal.ofReal (∑ i : Fin m, ‖s i E‖) := ENNReal.ofReal_le_ofReal hnorm
    _ = ∑ i : Fin m, ENNReal.ofReal ‖s i E‖ :=
      ENNReal.ofReal_sum_of_nonneg fun i _ ↦ norm_nonneg _
    _ = ∑ i : Fin m, ‖s i E‖ₑ := by simp_rw [ofReal_norm]
    _ ≤ ∑ i : Fin m, (s i).variation E :=
      Finset.sum_le_sum fun i _ ↦ (s i).eNorm_measure_le_variation E
    _ = (∑ i : Fin m, (s i).variation) E := (sum_apply _ _ E).symm

/-- **Sequential weak$^*$ compactness of vector measures on compact sets**: given a compact set
$K \subseteq X$, a variation bound $C \ge 0$, and a sequence $(M_n)_{n \in \mathbb{N}}$ of
$\mathbb{R}^m$-valued vector measures with $|M_n|(X) \le C$ and $|M_n|(K^c) = 0$, there exist a
strictly increasing subsequence $(\sigma(k))_{k \in \mathbb{N}}$ and a limit vector measure $M_0$
of finite variation with $|M_0|(K^c) = 0$, $|M_0|(X) \le C$, and
$M_{\sigma(k)} \stackrel{*}{\rightharpoonup} M_0$. -/
theorem exists_subseq_tendstoWeakStar_of_variation_le_of_isCompact
    {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {m : ℕ} {K : Set X} (hK : IsCompact K) (C : ℝ≥0)
    (M : ℕ → VectorMeasure X (EuclideanSpace ℝ (Fin m))) [∀ n, IsFiniteMeasure (M n).variation]
    (hC : ∀ n, (M n).variation Set.univ ≤ C) (hK_supp : ∀ n, (M n).variation Kᶜ = 0) :
    ∃ (σ : ℕ → ℕ) (M₀ : VectorMeasure X (EuclideanSpace ℝ (Fin m))),
      StrictMono σ ∧
      IsFiniteMeasure M₀.variation ∧
      M₀.variation Kᶜ = 0 ∧
      M₀.variation Set.univ ≤ C ∧
      TendstoWeakStarVectorMeasure (fun k ↦ M (σ k)) M₀ := by
  let S : Set (FiniteMeasure X) := {μ : FiniteMeasure X | μ.mass ≤ C ∧ μ Kᶜ = 0}
  have hS_seq : IsSeqCompact S := isSeqCompact_finiteMeasure_le_of_isCompact C hK
  let u : ℕ → Fin m → FiniteMeasure X × FiniteMeasure X := fun n i ↦
    (⟨(coordSignedMeasure (M n) i).toJordanDecomposition.posPart, inferInstance⟩,
     ⟨(coordSignedMeasure (M n) i).toJordanDecomposition.negPart, inferInstance⟩)
  have hu_mem : ∀ n, ∀ i : Fin m, u n i ∈ S ×ˢ S := fun n i ↦ by
    have htot : (coordSignedMeasure (M n) i).toJordanDecomposition.posPart +
        (coordSignedMeasure (M n) i).toJordanDecomposition.negPart ≤ (M n).variation := by
      change (coordSignedMeasure (M n) i).totalVariation ≤ (M n).variation
      rw [SignedMeasure.totalVariation_eq_variation]
      exact variation_coordSignedMeasure_le (M n) i
    have hpos_le : (coordSignedMeasure (M n) i).toJordanDecomposition.posPart ≤
        (M n).variation := le_trans (fun _ ↦ le_self_add) htot
    have hneg_le : (coordSignedMeasure (M n) i).toJordanDecomposition.negPart ≤
        (M n).variation := le_trans (fun _ ↦ le_add_self) htot
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
      exact (hpos_le Set.univ).trans (hC n)
    · rw [← ENNReal.coe_eq_zero, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact nonpos_iff_eq_zero.mp ((hpos_le Kᶜ).trans_eq (hK_supp n))
    · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
      exact (hneg_le Set.univ).trans (hC n)
    · rw [← ENNReal.coe_eq_zero, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact nonpos_iff_eq_zero.mp ((hneg_le Kᶜ).trans_eq (hK_supp n))
  obtain ⟨ν, hν_mem, σ, hσ, hν_lim⟩ :=
    isSeqCompact_fin_pi (isSeqCompact_prod hS_seq hS_seq) m hu_mem
  let s₀ : Fin m → SignedMeasure X := fun i ↦
    ((ν i).1 : Measure X).toSignedMeasure - ((ν i).2 : Measure X).toSignedMeasure
  let M₀ : VectorMeasure X (EuclideanSpace ℝ (Fin m)) := vectorMeasureOfCoordSigned s₀
  have hcoord_M₀ : ∀ i, coordSignedMeasure M₀ i = s₀ i := fun i ↦ by ext E _; rfl
  have hs₀_var_le : ∀ i : Fin m,
      (s₀ i).variation ≤ ((ν i).1 : Measure X) + ((ν i).2 : Measure X) := fun i ↦ by
    refine MeasureTheory.VectorMeasure.variation_le_of_forall_eNorm_le fun E hE ↦ ?_
    have hnorm : ‖s₀ i E‖ ≤ ((ν i).1 : Measure X).real E + ((ν i).2 : Measure X).real E := by
      simp only [s₀, Measure.toSignedMeasure_sub_apply hE, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by simp)
    calc
      ‖s₀ i E‖ₑ = ENNReal.ofReal ‖s₀ i E‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (((ν i).1 : Measure X).real E + ((ν i).2 : Measure X).real E) :=
        ENNReal.ofReal_le_ofReal hnorm
      _ = (((ν i).1 : Measure X) + ((ν i).2 : Measure X)) E := by
        rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
          ofReal_measureReal, ofReal_measureReal]
        rfl
  have hM₀_var_le :
      M₀.variation ≤ ∑ i : Fin m, (((ν i).1 : Measure X) + ((ν i).2 : Measure X)) :=
    (variation_vectorMeasureOfCoordSigned_le s₀).trans (Finset.sum_le_sum fun i _ ↦ hs₀_var_le i)
  have hM₀_fin : IsFiniteMeasure M₀.variation := isFiniteMeasure_of_le _ hM₀_var_le
  have hM₀_Kc : M₀.variation Kᶜ = 0 := by
    refine nonpos_iff_eq_zero.mp ((hM₀_var_le Kᶜ).trans ?_)
    rw [sum_apply]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).le
    have h1 : ((ν i).1 : Measure X) Kᶜ = 0 := by
      rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, (hν_mem i).1.2, ENNReal.coe_zero]
    have h2 : ((ν i).2 : Measure X) Kᶜ = 0 := by
      rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, (hν_mem i).2.2, ENNReal.coe_zero]
    simp [h1, h2]
  have hweak : TendstoWeakStarVectorMeasure (fun k ↦ M (σ k)) M₀ := fun i φ ↦ by
    have hi_lim := tendsto_pi_nhds.mp hν_lim i
    have hpos_lim : Tendsto
        (fun k ↦ ∫ x, φ x ∂(coordSignedMeasure (M (σ k)) i).toJordanDecomposition.posPart)
        atTop (𝓝 (∫ x, φ x ∂((ν i).1 : Measure X))) := by
      simpa [u] using
        FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
          ((continuous_fst.tendsto (ν i)).comp hi_lim) φ
    have hneg_lim : Tendsto
        (fun k ↦ ∫ x, φ x ∂(coordSignedMeasure (M (σ k)) i).toJordanDecomposition.negPart)
        atTop (𝓝 (∫ x, φ x ∂((ν i).2 : Measure X))) := by
      simpa [u] using
        FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
          ((continuous_snd.tendsto (ν i)).comp hi_lim) φ
    have htarget : ∫ x, φ x ∂(coordSignedMeasure M₀ i).toJordanDecomposition.posPart -
        ∫ x, φ x ∂(coordSignedMeasure M₀ i).toJordanDecomposition.negPart =
        ∫ x, φ x ∂((ν i).1 : Measure X) - ∫ x, φ x ∂((ν i).2 : Measure X) := by
      rw [hcoord_M₀ i]
      exact integral_bddCont_sub_of_toSignedMeasure_sub_eq
        (s₀ i).toSignedMeasure_toJordanDecomposition φ
    exact htarget ▸ hpos_lim.sub hneg_lim
  exact ⟨σ, M₀, hσ, hM₀_fin, hM₀_Kc,
    variation_univ_le_of_tendstoWeakStar hweak fun k ↦ hC (σ k), hweak⟩

end CalculusOfVariations
