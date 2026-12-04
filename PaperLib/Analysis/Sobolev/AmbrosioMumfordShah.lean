/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import PaperLib.Analysis.BoundedVariation.TruncationLebesgue
public import PaperLib.Analysis.BoundedVariation.BVCaccioppoliPerimeter
public import PaperLib.MeasureTheory.Covering.ApproximateContinuity
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.BoundedVariation.Composition
import TauCeti.Analysis.BoundedVariation.Slicing.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Federer–Vol'pert Jump Sets, Ambrosio SBV Compactness, and the Mumford–Shah Functional

This module develops the approximate discontinuity and jump-triple theory of functions of bounded
variation, truncation and slicing permanence of Ambrosio–Fusco–Pallara special functions of bounded
variation (`MemSBV`), the `SBV` formulation of the Mumford–Shah free-discontinuity functional,
Ambrosio's `SBV` compactness and lower semicontinuity pillar, De Giorgi–Carriero–Leaci essential
closedness of the jump set, and non-degenerate witnesses separating `SBV` from `BV`:

1. **Approximate discontinuity sets and approximate jump triples**:
   `PaperLib.MeasureTheory.bvApproxDiscontinuitySet`, `PaperLib.MeasureTheory.HasApproxJumpAt`,
   and `PaperLib.MeasureTheory.bvJumpSet` over arbitrary finite-dimensional Borel real inner
   product spaces `E`, built on `MeasureTheory.HasApproxLimitAt`, with invariance under
   `volume.restrict Ω`-almost everywhere congruence, vanishing on continuous functions,
   monotonicity under continuous post-composition, and the inclusion
   `bvJumpSet Ω u ⊆ bvApproxDiscontinuitySet Ω u` via orthogonal hyperplane reflection.
2. **Truncation closure in `SBV`, one-dimensional slicing, and `SBV` Mumford–Shah energy**:
   symmetric truncation `PaperLib.MeasureTheory.sbvClip M u = max (min u M) (-M)` (`0 ≤ M`),
   global `MemSBV` closure without bounded-domain assumptions, almost-everywhere contraction of
   `TauCeti.acDerivativeDensity`, contraction of `bvApproxDiscontinuitySet`, line-slicing variation
   bounds for `MemSBV`, and the extended-nonnegative-real Mumford–Shah functional
   `PaperLib.MeasureTheory.sbvMumfordShahEnergy α β g Ω u` together with its truncation inequality
   `sbvMumfordShahEnergy α β g Ω (sbvClip M u) ≤ sbvMumfordShahEnergy α β g Ω u` whenever
   `|g| ≤ M` almost everywhere on `Ω`.
3. **Standard-Lean-axiom witnesses and compactness sharpness**:
   exact evaluation on the one-dimensional Heaviside step (`bvApproxDiscontinuitySet = {1 / 2}`,
   `sbvMumfordShahEnergy = ENNReal.ofReal β`) versus the continuous Cantor–Vitali staircase
   (`bvApproxDiscontinuitySet = ∅`, `acDerivativeDensity = 0` a.e., purely Cantor-singular unit
   variation, `¬ MemSBV`), plus dyadic `SBV` step approximations to `TauCeti.cantorFunction`
   establishing sharpness of the uniform `ℋ^{d-1}` jump-measure bound in Ambrosio's compactness
   theorem.
4. **Ambrosio `SBV` compactness, direct-method Mumford–Shah existence, and jump-set closedness**:
   atomic published literature pillars `PaperLib.MeasureTheory.ambrosio_sbv_compactness` and
   `PaperLib.MeasureTheory.de_giorgi_carriero_leaci_mumford_shah_regularity`, from which
   `PaperLib.MeasureTheory.mumford_shah_existence_from_sbv` and
   `PaperLib.MeasureTheory.ambrosio_sbv_compactness_dcl` are proved via truncation, minimizing
   sequences, Riesz subsequential extraction, and Fatou's lemma.

## Main definitions

* `PaperLib.MeasureTheory.bvApproxDiscontinuitySet`, `PaperLib.MeasureTheory.HasApproxJumpAt`,
  `PaperLib.MeasureTheory.bvJumpSet`.
* `PaperLib.MeasureTheory.sbvClip`, `PaperLib.MeasureTheory.sbvMumfordShahEnergy`.
* `PaperLib.MeasureTheory.unitIntervalOpens`, `PaperLib.MeasureTheory.heavisideHalfStep`,
  `PaperLib.MeasureTheory.cantorDyadicStep`.

## Main results

* `PaperLib.MeasureTheory.bvJumpSet_subset_bvApproxDiscontinuitySet`.
* `PaperLib.MeasureTheory.memSBV_sbvClip`,
  `PaperLib.MeasureTheory.sbvMumfordShahEnergy_sbvClip_le`.
* `PaperLib.MeasureTheory.memSBV_heavisideHalfStep`,
  `PaperLib.MeasureTheory.bvApproxDiscontinuitySet_heavisideHalfStep`,
  `PaperLib.MeasureTheory.acDerivativeDensity_heavisideHalfStep_ae_zero`,
  `PaperLib.MeasureTheory.not_memSBV_limit_cantorDyadicStep`.
* `PaperLib.MeasureTheory.ambrosio_sbv_compactness`,
  `PaperLib.MeasureTheory.de_giorgi_carriero_leaci_mumford_shah_regularity`,
  `PaperLib.MeasureTheory.mumford_shah_existence_from_sbv`,
  `PaperLib.MeasureTheory.ambrosio_sbv_compactness_dcl`.

## References

* L. Ambrosio, *A compactness theorem for a new class of functions of bounded variation*,
  Boll. Un. Mat. Ital. B (7) **3** (1989), no. 4, 857–881.
* L. Ambrosio, *Existence theory for a new class of variational problems*,
  Arch. Ration. Mech. Anal. **111** (1990), no. 4, 291–322 (DOI: `10.1007/BF00376024`).
* E. De Giorgi, M. Carriero, and A. Leaci, *Existence theorem for a minimum problem with free
  discontinuity set*, Arch. Ration. Mech. Anal. **108** (1989), no. 3, 195–218
  (DOI: `10.1007/BF01052971`).
* D. Mumford and J. Shah, *Optimal approximations by piecewise smooth functions and associated
  variational problems*, Comm. Pure Appl. Math. **42** (1989), no. 5, 577–685
  (DOI: `10.1002/cpa.3160420503`).
* L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford Mathematical Monographs, Oxford University Press, 2000, Chapters 3, 4, and 7
  (ISBN `978-0-19-850245-6`, DOI: `10.1093/oso/9780198502456.001.0001`).
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, Berlin, 2001, Ch. 9, Theorem 9.11
  (DOI: `10.1007/978-3-642-61798-0`).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Approximate discontinuity sets and approximate jump triples -/

section ApproxDiscontinuityAndJump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The *approximate discontinuity set* `S_u ⊆ Ω` of `u : E → ℝ` on an open domain `Ω : Opens E`
(Ambrosio–Fusco–Pallara Def. 3.63), consisting of points `x ∈ Ω` at which `u` admits no real
approximate limit (`MeasureTheory.HasApproxLimitAt volume u x z`). -/
def bvApproxDiscontinuitySet (Ω : Opens E) (u : E → ℝ) : Set E :=
  {x ∈ (Ω : Set E) | ¬ ∃ z : ℝ, HasApproxLimitAt volume u x z}

/-- Definitional unfolding of `bvApproxDiscontinuitySet`. -/
theorem bvApproxDiscontinuitySet_def (Ω : Opens E) (u : E → ℝ) :
    bvApproxDiscontinuitySet Ω u =
      {x ∈ (Ω : Set E) | ¬ ∃ z : ℝ, HasApproxLimitAt volume u x z} := by
  rfl

/-- Membership characterization for `bvApproxDiscontinuitySet`. -/
@[grind =]
theorem mem_bvApproxDiscontinuitySet_iff {Ω : Opens E} {u : E → ℝ} {x : E} :
    x ∈ bvApproxDiscontinuitySet Ω u ↔
      x ∈ (Ω : Set E) ∧ ¬ ∃ z : ℝ, HasApproxLimitAt volume u x z :=
  Iff.rfl

/-- `bvApproxDiscontinuitySet Ω u` is contained in `Ω`. -/
theorem bvApproxDiscontinuitySet_subset (Ω : Opens E) (u : E → ℝ) :
    bvApproxDiscontinuitySet Ω u ⊆ (Ω : Set E) :=
  fun _ hx ↦ hx.1

/-- `bvApproxDiscontinuitySet Ω u` is invariant as an exact set under `volume.restrict Ω`-almost
everywhere modification of `u`. -/
theorem bvApproxDiscontinuitySet_congr_ae {Ω : Opens E} {u v : E → ℝ}
    (huv : u =ᵐ[volume.restrict (Ω : Set E)] v) :
    bvApproxDiscontinuitySet Ω u = bvApproxDiscontinuitySet Ω v := by
  ext x
  simp only [mem_bvApproxDiscontinuitySet_iff]
  refine and_congr_right fun hx ↦ not_congr <| exists_congr fun z ↦ ?_
  exact hasApproxLimitAt_congr_ae_nhds (Ω.isOpen.mem_nhds hx) huv

/-- Every function continuous on an open domain `Ω` has empty approximate discontinuity set. -/
theorem bvApproxDiscontinuitySet_eq_empty_of_continuousOn {Ω : Opens E} {u : E → ℝ}
    (hu : ContinuousOn u (Ω : Set E)) :
    bvApproxDiscontinuitySet Ω u = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx.2 ?_
  exact ⟨u x, (hu.continuousAt (Ω.isOpen.mem_nhds hx.1)).isApproxContinuousAt volume⟩

/-- Every constant function has empty approximate discontinuity set on `Ω`. -/
@[simp]
theorem bvApproxDiscontinuitySet_const_eq_empty (Ω : Opens E) (c : ℝ) :
    bvApproxDiscontinuitySet Ω (fun _ ↦ c) = ∅ :=
  bvApproxDiscontinuitySet_eq_empty_of_continuousOn continuousOn_const

/-- Post-composition with any continuous function `f : ℝ → ℝ` shrinks `bvApproxDiscontinuitySet`. -/
theorem bvApproxDiscontinuitySet_comp_continuous_subset {Ω : Opens E} {u : E → ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) :
    bvApproxDiscontinuitySet Ω (f ∘ u) ⊆ bvApproxDiscontinuitySet Ω u := by
  intro x hx
  exact ⟨hx.1, fun ⟨z, hz⟩ ↦ hx.2 ⟨f z, hf.continuousAt.comp_hasApproxLimitAt hz⟩⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- An *approximate jump triple* `(a, b, ν)` of `u : E → ℝ` at `x : E` with respect to `μ`
(Ambrosio–Fusco–Pallara Def. 3.67): `ν` is a unit vector, `a ≠ b`, and `u` has approximate
one-sided limits `a` and `b` on the positive and negative half-spaces `{y | 0 < ⟪y - x, ν⟫}` and
`{y | ⟪y - x, ν⟫ < 0}`. -/
def HasApproxJumpAt (μ : Measure E) (u : E → ℝ) (x : E) (a b : ℝ) (ν : E) : Prop :=
  ‖ν‖ = 1 ∧ a ≠ b ∧
    (∀ ε : ℝ, 0 < ε →
      TauCeti.HasDensityAt μ {y : E | 0 < ⟪y - x, ν⟫ ∧ ε ≤ |u y - a|} x 0) ∧
    (∀ ε : ℝ, 0 < ε →
      TauCeti.HasDensityAt μ {y : E | ⟪y - x, ν⟫ < 0 ∧ ε ≤ |u y - b|} x 0)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Definitional unfolding of `HasApproxJumpAt`. -/
theorem hasApproxJumpAt_def (μ : Measure E) (u : E → ℝ) (x : E) (a b : ℝ) (ν : E) :
    HasApproxJumpAt μ u x a b ν =
      (‖ν‖ = 1 ∧ a ≠ b ∧
        (∀ ε : ℝ, 0 < ε →
          TauCeti.HasDensityAt μ {y : E | 0 < ⟪y - x, ν⟫ ∧ ε ≤ |u y - a|} x 0) ∧
        (∀ ε : ℝ, 0 < ε →
          TauCeti.HasDensityAt μ {y : E | ⟪y - x, ν⟫ < 0 ∧ ε ≤ |u y - b|} x 0)) := by
  rfl

/-- The *approximate jump set* `J_u ⊆ Ω` of `u : E → ℝ` on an open domain `Ω : Opens E`
(Ambrosio–Fusco–Pallara Def. 3.67). -/
def bvJumpSet (Ω : Opens E) (u : E → ℝ) : Set E :=
  {x ∈ (Ω : Set E) | ∃ a b : ℝ, ∃ ν : E, HasApproxJumpAt volume u x a b ν}

/-- Definitional unfolding of `bvJumpSet`. -/
theorem bvJumpSet_def (Ω : Opens E) (u : E → ℝ) :
    bvJumpSet Ω u = {x ∈ (Ω : Set E) | ∃ a b : ℝ, ∃ ν : E, HasApproxJumpAt volume u x a b ν} := by
  rfl

/-- Almost-everywhere congruence invariance of `bvJumpSet Ω u` on `Ω`. -/
theorem bvJumpSet_congr_ae {Ω : Opens E} {u v : E → ℝ}
    (huv : u =ᵐ[volume.restrict (Ω : Set E)] v) :
    bvJumpSet Ω u = bvJumpSet Ω v := by
  ext x
  rw [bvJumpSet_def, bvJumpSet_def, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine and_congr_right fun hx ↦ ?_
  obtain ⟨r₀, hr₀, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
  have hnull : volume ({y : E | u y ≠ v y} ∩ (Ω : Set E)) = 0 := by
    rw [← Measure.restrict_apply' Ω.isOpen.measurableSet]
    exact ae_iff.mp huv
  have hside : ∀ {f₁ f₂ : E → ℝ} {p : E → Prop} {c : ℝ},
      volume ({y : E | f₁ y ≠ f₂ y} ∩ (Ω : Set E)) = 0 →
      (∀ ε : ℝ, 0 < ε → TauCeti.HasDensityAt volume {y : E | p y ∧ ε ≤ |f₁ y - c|} x 0) →
      (∀ ε : ℝ, 0 < ε → TauCeti.HasDensityAt volume {y : E | p y ∧ ε ≤ |f₂ y - c|} x 0) := by
    intro f₁ f₂ p c hn hf₁ ε hε
    rw [TauCeti.hasDensityAt_iff]
    refine (TauCeti.hasDensityAt_iff.mp (hf₁ ε hε)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    have hrΩ : closedBall x r ⊆ (Ω : Set E) :=
      (closedBall_subset_closedBall hr.2.le).trans hball
    have hmeq : volume ({y | p y ∧ ε ≤ |f₁ y - c|} ∩ closedBall x r) =
        volume ({y | p y ∧ ε ≤ |f₂ y - c|} ∩ closedBall x r) := by
      refine measure_congr (ae_iff.mpr (measure_mono_null (fun y hy ↦ ?_) hn))
      by_cases hyB : y ∈ closedBall x r
      · refine ⟨fun heq ↦ hy ?_, hrΩ hyB⟩
        simp [hyB, heq]
      · exact absurd (by simp [hyB]) hy
    rw [hmeq]
  have hnull_symm : volume ({y : E | v y ≠ u y} ∩ (Ω : Set E)) = 0 := by
    simpa [ne_comm] using hnull
  refine exists_congr fun a ↦ exists_congr fun b ↦ exists_congr fun ν ↦ ?_
  simp only [hasApproxJumpAt_def]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨hside hnull h1, hside hnull h2⟩,
     fun ⟨h1, h2⟩ ↦ ⟨hside hnull_symm h1, hside hnull_symm h2⟩⟩

/-- Orthogonal hyperplane reflection centered at `x` along unit normal `ν` shows that every
approximate jump point is an approximate discontinuity point: `bvJumpSet Ω u ⊆
bvApproxDiscontinuitySet Ω u`. -/
theorem bvJumpSet_subset_bvApproxDiscontinuitySet (Ω : Opens E) (u : E → ℝ) :
    bvJumpSet Ω u ⊆ bvApproxDiscontinuitySet Ω u := by
  intro x hx
  rcases hx with ⟨hxΩ, a, b, ν, hν, hab, hpos, hneg⟩
  refine ⟨hxΩ, ?_⟩
  rintro ⟨z, hz⟩
  let ε : ℝ := |a - b| / 4
  have hε : 0 < ε := by
    have := abs_pos.mpr (sub_ne_zero.mpr hab)
    dsimp only [ε]; linarith
  have hν_sq : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hz_eps : TauCeti.HasDensityAt volume {y : E | ε ≤ |u y - z|} x 0 := by
    have hmem : Metric.ball z ε ∈ 𝓝 z := Metric.ball_mem_nhds z hε
    have hext := hz (Metric.ball z ε) hmem
    rw [TauCeti.mem_essentialExterior] at hext
    have hset : {y : E | u y ∉ Metric.ball z ε} = {y : E | ε ≤ |u y - z|} := by
      ext y
      simp [Metric.mem_ball, Real.dist_eq]
    rwa [hset] at hext
  let L : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hL_inner : ∀ w : E, ⟪L w, ν⟫ = -⟪w, ν⟫ := fun w ↦ inner_neg_left w ν
  let R : E → E := ((x + ·) ∘ (L : E → E)) ∘ (· - x)
  have hR_sub : ∀ w : E, R w - x = L (w - x) := fun w ↦ by
    dsimp only [R, Function.comp_apply]
    exact add_sub_cancel_left x (L (w - x))
  have hR_dist : ∀ w : E, dist (R w) x = dist w x := fun w ↦ by
    rw [dist_eq_norm, hR_sub, L.norm_map, dist_eq_norm]
  have hR_mp : MeasurePreserving R volume volume :=
    ((measurePreserving_add_left volume x).comp L.measurePreserving).comp
      (measurePreserving_sub_right volume x)
  have hpos_meas : ∀ r : ℝ,
      MeasurableSet ({y : E | 0 < ⟪y - x, ν⟫} ∩ closedBall x r) := fun r ↦
    (isOpen_lt continuous_const
      ((continuous_id.sub continuous_const).inner continuous_const)).measurableSet.inter
      measurableSet_closedBall
  have hR_img : ∀ r : ℝ,
      R ⁻¹' ({y : E | 0 < ⟪y - x, ν⟫} ∩ closedBall x r) =
        {y : E | ⟪y - x, ν⟫ < 0} ∩ closedBall x r := fun r ↦ by
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Metric.mem_closedBall,
      hR_sub, hL_inner, hR_dist, neg_pos]
  have hhalf_pos : ∀ r : ℝ, 0 < r →
      volume (closedBall x r) ≤
        2 * volume ({y : E | 0 < ⟪y - x, ν⟫} ∩ closedBall x r) := by
    intro r _
    let H0 : Set E := {y : E | ⟪y - x, ν⟫ = 0}
    have hH0_aff : H0 = (AffineSubspace.mk' x (Submodule.span ℝ {ν})ᗮ : Set E) := by
      ext y
      rw [Set.mem_ofPred_eq, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
    have hH0_ne_top : (Submodule.span ℝ {ν})ᗮ ≠ ⊤ := by
      intro htop
      have hν_mem : ν ∈ (Submodule.span ℝ {ν})ᗮ := htop ▸ Submodule.mem_top
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, hν_sq] at hν_mem
      exact one_ne_zero hν_mem
    have hH0_null : volume H0 = 0 := by
      rw [hH0_aff]
      exact Measure.addHaar_affineSubspace volume _ (by
        intro htop
        apply hH0_ne_top
        simpa [AffineSubspace.direction_mk'] using congrArg AffineSubspace.direction htop)
    have hneg_eq : volume ({y : E | ⟪y - x, ν⟫ < 0} ∩ closedBall x r) =
        volume ({y : E | 0 < ⟪y - x, ν⟫} ∩ closedBall x r) := by
      rw [← hR_img r]
      exact hR_mp.measure_preimage (hpos_meas r).nullMeasurableSet
    have hcov : closedBall x r ⊆
        ({y : E | 0 < ⟪y - x, ν⟫} ∩ closedBall x r) ∪
          ({y : E | ⟪y - x, ν⟫ < 0} ∩ closedBall x r) ∪ H0 := by
      intro y hy
      rcases lt_trichotomy ⟪y - x, ν⟫ 0 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hlt, hy⟩)
      · exact Or.inr heq
      · exact Or.inl (Or.inl ⟨hgt, hy⟩)
    calc volume (closedBall x r)
        ≤ volume (({y : E | 0 < ⟪y - x, ν⟫} ∩ closedBall x r) ∪
            ({y : E | ⟪y - x, ν⟫ < 0} ∩ closedBall x r) ∪ H0) := measure_mono hcov
      _ ≤ volume (({y : E | 0 < ⟪y - x, ν⟫} ∩ closedBall x r) ∪
            ({y : E | ⟪y - x, ν⟫ < 0} ∩ closedBall x r)) + volume H0 := measure_union_le _ _
      _ ≤ (volume ({y : E | 0 < ⟪y - x, ν⟫} ∩ closedBall x r) +
            volume ({y : E | ⟪y - x, ν⟫ < 0} ∩ closedBall x r)) + volume H0 :=
          add_le_add (measure_union_le _ _) le_rfl
      _ = 2 * volume ({y : E | 0 < ⟪y - x, ν⟫} ∩ closedBall x r) := by
          rw [hneg_eq, hH0_null, add_zero, two_mul]
  have htri_ab : 2 * ε ≤ |a - z| ∨ 2 * ε ≤ |z - b| := by
    by_contra! hlt
    have := abs_sub_le a z b
    dsimp only [ε] at hlt
    linarith
  rcases htri_ab with haz | hzb
  · have hsum : Tendsto
        (fun r ↦ volume ({y | 0 < ⟪y - x, ν⟫ ∧ ε ≤ |u y - a|} ∩ closedBall x r) /
            volume (closedBall x r) +
          volume ({y | ε ≤ |u y - z|} ∩ closedBall x r) / volume (closedBall x r))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (TauCeti.hasDensityAt_iff.mp (hpos ε hε)).add
        (TauCeti.hasDensityAt_iff.mp hz_eps)
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ((2 : ℝ≥0∞)⁻¹) ≤
          volume ({y | 0 < ⟪y - x, ν⟫ ∧ ε ≤ |u y - a|} ∩ closedBall x r) /
              volume (closedBall x r) +
            volume ({y | ε ≤ |u y - z|} ∩ closedBall x r) / volume (closedBall x r) := by
      filter_upwards [self_mem_nhdsWithin,
        Metric.eventually_measure_closedBall_ne_zero_ne_top volume x] with r (hr : 0 < r) ⟨hr0, hrt⟩
      have hsub : {y : E | 0 < ⟪y - x, ν⟫} ∩ closedBall x r ⊆
          ({y | 0 < ⟪y - x, ν⟫ ∧ ε ≤ |u y - a|} ∩ closedBall x r) ∪
            ({y | ε ≤ |u y - z|} ∩ closedBall x r) := by
        rintro y ⟨hy_in, hyB⟩
        by_cases hya : ε ≤ |u y - a|
        · exact Or.inl ⟨⟨hy_in, hya⟩, hyB⟩
        · push Not at hya
          refine Or.inr ⟨?_, hyB⟩
          change ε ≤ |u y - z|
          have htri : |a - z| ≤ |a - u y| + |u y - z| := abs_sub_le a (u y) z
          rw [abs_sub_comm a (u y)] at htri
          linarith
      have hle_m : volume (closedBall x r) ≤
          2 * (volume ({y | 0 < ⟪y - x, ν⟫ ∧ ε ≤ |u y - a|} ∩ closedBall x r) +
            volume ({y | ε ≤ |u y - z|} ∩ closedBall x r)) :=
        (hhalf_pos r hr).trans (mul_le_mul_of_nonneg_left
          ((measure_mono hsub).trans (measure_union_le _ _)) bot_le)
      rw [← ENNReal.add_div, ENNReal.le_div_iff_mul_le (Or.inl hr0) (Or.inl hrt)]
      calc (2 : ℝ≥0∞)⁻¹ * volume (closedBall x r)
          ≤ (2 : ℝ≥0∞)⁻¹ * (2 * (volume ({y | 0 < ⟪y - x, ν⟫ ∧ ε ≤ |u y - a|} ∩ closedBall x r) +
              volume ({y | ε ≤ |u y - z|} ∩ closedBall x r))) :=
            mul_le_mul_of_nonneg_left hle_m bot_le
        _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    exact absurd (le_of_tendsto_of_tendsto tendsto_const_nhds hsum hev) (by simp)
  · have hhalf_neg : ∀ r : ℝ, 0 < r →
        volume (closedBall x r) ≤
          2 * volume ({y : E | ⟪y - x, ν⟫ < 0} ∩ closedBall x r) := by
      intro r hr
      rw [← hR_img r, hR_mp.measure_preimage (hpos_meas r).nullMeasurableSet]
      exact hhalf_pos r hr
    have hsum : Tendsto
        (fun r ↦ volume ({y | ⟪y - x, ν⟫ < 0 ∧ ε ≤ |u y - b|} ∩ closedBall x r) /
            volume (closedBall x r) +
          volume ({y | ε ≤ |u y - z|} ∩ closedBall x r) / volume (closedBall x r))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (TauCeti.hasDensityAt_iff.mp (hneg ε hε)).add
        (TauCeti.hasDensityAt_iff.mp hz_eps)
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ((2 : ℝ≥0∞)⁻¹) ≤
          volume ({y | ⟪y - x, ν⟫ < 0 ∧ ε ≤ |u y - b|} ∩ closedBall x r) /
              volume (closedBall x r) +
            volume ({y | ε ≤ |u y - z|} ∩ closedBall x r) / volume (closedBall x r) := by
      filter_upwards [self_mem_nhdsWithin,
        Metric.eventually_measure_closedBall_ne_zero_ne_top volume x] with r (hr : 0 < r) ⟨hr0, hrt⟩
      have hsub : {y : E | ⟪y - x, ν⟫ < 0} ∩ closedBall x r ⊆
          ({y | ⟪y - x, ν⟫ < 0 ∧ ε ≤ |u y - b|} ∩ closedBall x r) ∪
            ({y | ε ≤ |u y - z|} ∩ closedBall x r) := by
        rintro y ⟨hy_in, hyB⟩
        by_cases hyb : ε ≤ |u y - b|
        · exact Or.inl ⟨⟨hy_in, hyb⟩, hyB⟩
        · push Not at hyb
          refine Or.inr ⟨?_, hyB⟩
          change ε ≤ |u y - z|
          have htri : |z - b| ≤ |z - u y| + |u y - b| := abs_sub_le z (u y) b
          rw [abs_sub_comm z (u y)] at htri
          linarith
      have hle_m : volume (closedBall x r) ≤
          2 * (volume ({y | ⟪y - x, ν⟫ < 0 ∧ ε ≤ |u y - b|} ∩ closedBall x r) +
            volume ({y | ε ≤ |u y - z|} ∩ closedBall x r)) :=
        (hhalf_neg r hr).trans (mul_le_mul_of_nonneg_left
          ((measure_mono hsub).trans (measure_union_le _ _)) bot_le)
      rw [← ENNReal.add_div, ENNReal.le_div_iff_mul_le (Or.inl hr0) (Or.inl hrt)]
      calc (2 : ℝ≥0∞)⁻¹ * volume (closedBall x r)
          ≤ (2 : ℝ≥0∞)⁻¹ * (2 * (volume ({y | ⟪y - x, ν⟫ < 0 ∧ ε ≤ |u y - b|} ∩ closedBall x r) +
              volume ({y | ε ≤ |u y - z|} ∩ closedBall x r))) :=
            mul_le_mul_of_nonneg_left hle_m bot_le
        _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    exact absurd (le_of_tendsto_of_tendsto tendsto_const_nhds hsum hev) (by simp)

end ApproxDiscontinuityAndJump

/-! ### 2. Symmetric truncation in `SBV`, line slicing, and the `SBV` Mumford–Shah functional -/

section TruncationClipHelpers

variable {α : Type*}

/-- Symmetric truncation `u^M(x) = max(-M, min(u(x), M))` clipping a scalar function `u : α → ℝ` to
`[-M, M]`. -/
def sbvClip (M : ℝ) (u : α → ℝ) (x : α) : ℝ :=
  max (min (u x) M) (-M)

/-- Definitional unfolding of `sbvClip`. -/
theorem sbvClip_def (M : ℝ) (u : α → ℝ) (x : α) :
    sbvClip M u x = max (min (u x) M) (-M) := by
  rfl

/-- Pointwise `L^∞` bound `|sbvClip M u x| ≤ M` whenever `0 ≤ M`. -/
theorem abs_sbvClip_le {M : ℝ} (hM : 0 ≤ M) (u : α → ℝ) (x : α) :
    |sbvClip M u x| ≤ M := by
  rw [sbvClip_def, abs_le]
  exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

/-- Distance contraction of `sbvClip M` toward any target value `w ∈ [-M, M]`. -/
theorem abs_sbvClip_sub_le {M w : ℝ} (hw : |w| ≤ M) (u : α → ℝ) (x : α) :
    |sbvClip M u x - w| ≤ |u x - w| := by
  obtain ⟨hw1, hw2⟩ := abs_le.mp hw
  rw [sbvClip_def]
  rcases lt_or_ge (u x) (-M) with h1 | h1
  · have hmin : min (u x) M = u x := min_eq_left (h1.le.trans (by linarith))
    rw [hmin, max_eq_right h1.le, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rcases le_or_gt (u x) M with h2 | h2
    · rw [min_eq_left h2, max_eq_left h1]
    · rw [min_eq_right h2.le, max_eq_left (by linarith),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

end TruncationClipHelpers

/-- Scalar symmetric clipping `t ↦ max (min t M) (-M)` is `1`-Lipschitz. -/
theorem lipschitzWith_sbvClip (M : ℝ) :
    LipschitzWith 1 (fun t : ℝ ↦ max (min t M) (-M)) := by
  have h := (LipschitzWith.id.min (LipschitzWith.const M)).max (LipschitzWith.const (-M))
  simpa using h

section TruncationSlicingAndMumfordShah

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma sigmaFinite_comap_opens_aux (Ω : Opens E) :
    SigmaFinite (volume.comap ((↑) : Ω → E)) := by
  have hme : MeasurableEmbedding ((↑) : Ω → E) :=
    MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  refine ⟨⟨{
    set := fun n ↦ ((↑) : Ω → E) ⁻¹' spanningSets (volume : Measure E) n
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [hme.comap_apply]
      exact (measure_mono (Set.image_preimage_subset _ _)).trans_lt
        (measure_spanningSets_lt_top volume n)
    spanning := by
      rw [← Set.preimage_iUnion, iUnion_spanningSets, Set.preimage_univ] }⟩⟩

/-- Symmetric truncation `sbvClip M u` (`0 ≤ M`) preserves `MemSBV Ω` on arbitrary open sets `Ω`
(without any finite-volume assumption on `Ω`). -/
theorem memSBV_sbvClip {Ω : Opens E} {u : E → ℝ} (hu : MemSBV Ω u) {M : ℝ} (hM : 0 ≤ M) :
    MemSBV Ω (sbvClip M u) := by
  obtain ⟨hbu, S, hS, hsing⟩ := memSBV_iff.mp hu
  let ν : Measure Ω := volume.comap ((↑) : Ω → E)
  have : SigmaFinite ν := sigmaFinite_comap_opens_aux Ω
  have hcomp_eq : sbvClip M u = (fun t : ℝ ↦ max (min t M) (-M)) ∘ u := rfl
  have hclip0 : (fun t : ℝ ↦ max (min t M) (-M)) 0 = 0 := by
    dsimp only
    rw [min_eq_left hM, max_eq_left (neg_nonpos.mpr hM)]
  have hbv_clip : TauCeti.MemBV volume Ω (sbvClip M u) := by
    rw [hcomp_eq]
    exact hbu.comp_lipschitz (lipschitzWith_sbvClip M) hclip0
  refine memSBV_iff.mpr ⟨hbv_clip, S, hS, ?_⟩
  have hloc : LocallyIntegrableOn u Ω volume := hbu.integrableOn.locallyIntegrableOn
  have hloc_c : LocallyIntegrableOn (sbvClip M u) Ω volume :=
    hbv_clip.integrableOn.locallyIntegrableOn
  have hfin : ∀ K, IsCompact K → K ⊆ (Ω : Set E) →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn volume U u ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hbu.totalVariationOn_lt_top.ne⟩
  have hfin_c : ∀ K, IsCompact K → K ⊆ (Ω : Set E) →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧
        TauCeti.totalVariationOn volume U (sbvClip M u) ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hbv_clip.totalVariationOn_lt_top.ne⟩
  have : IsFiniteMeasure (TauCeti.variationMeasure volume Ω u) :=
    ⟨by rw [TauCeti.variationMeasure_univ hloc hfin]; exact hbu.totalVariationOn_lt_top⟩
  have : IsFiniteMeasure (TauCeti.variationMeasure volume Ω (sbvClip M u)) :=
    ⟨by rw [TauCeti.variationMeasure_univ hloc_c hfin_c]; exact hbv_clip.totalVariationOn_lt_top⟩
  have hvar_le : TauCeti.variationMeasure volume Ω (sbvClip M u) ≤
      TauCeti.variationMeasure volume Ω u := by
    intro A
    rw [Set.measure_eq_iInf_isOpen A (TauCeti.variationMeasure volume Ω u)]
    refine le_iInf fun W ↦ le_iInf fun hAW ↦ le_iInf fun hW ↦ ?_
    let U : Opens E := ⟨((↑) : Ω → E) '' W, Ω.isOpen.isOpenMap_subtype_val W hW⟩
    have hUΩ : U ≤ Ω := Subtype.coe_image_subset (Ω : Set E) W
    have hpre : ((↑) : Ω → E) ⁻¹' (U : Set E) = W :=
      Set.preimage_image_eq W Subtype.val_injective
    refine (measure_mono hAW).trans ?_
    rw [← hpre, TauCeti.variationMeasure_preimage_coe hloc_c hfin_c hUΩ,
      TauCeti.variationMeasure_preimage_coe hloc hfin hUΩ, hcomp_eq]
    simpa using TauCeti.totalVariationOn_comp_lipschitz_le (hloc.mono_set hUΩ)
      (lipschitzWith_sbvClip M)
  have hsing_le := Measure.singularPart_mono ν hvar_le (((↑) : Ω → E) ⁻¹' S)ᶜ
  exact nonpos_iff_eq_zero.mp (hsing_le.trans hsing.le)

/-- Almost-everywhere norm contraction of the absolutely continuous derivative density under
`sbvClip M` (`0 ≤ M`). -/
theorem norm_acDerivativeDensity_sbvClip_le_ae {Ω : Opens E} {u : E → ℝ} (hu : MemSBV Ω u)
    (M : ℝ) :
    ∀ᵐ x : Ω ∂volume.comap ((↑) : Ω → E),
      ‖TauCeti.acDerivativeDensity volume Ω (sbvClip M u) (volume.comap ((↑) : Ω → E)) x‖ ≤
        ‖TauCeti.acDerivativeDensity volume Ω u (volume.comap ((↑) : Ω → E)) x‖ := by
  have hloc : LocallyIntegrableOn u Ω volume := hu.memBV.integrableOn.locallyIntegrableOn
  have hfin : ∀ K, IsCompact K → K ⊆ (Ω : Set E) →
      ∃ U : Opens E, K ⊆ (U : Set E) ∧ TauCeti.totalVariationOn volume U u ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hu.memBV.totalVariationOn_lt_top.ne⟩
  filter_upwards [TauCeti.acDerivativeDensity_max_min_const_ae hloc hfin (-M) M] with x hx
  change ‖TauCeti.acDerivativeDensity volume Ω (fun y ↦ max (min (u y) M) (-M))
      (volume.comap Subtype.val) x‖ ≤ _
  rw [hx]
  by_cases hm : -M < u x ∧ u x ≤ M <;> simp [hm]

/-- Symmetric truncation shrinks the approximate discontinuity set:
`bvApproxDiscontinuitySet Ω (sbvClip M u) ⊆ bvApproxDiscontinuitySet Ω u`. -/
theorem bvApproxDiscontinuitySet_sbvClip_subset (Ω : Opens E) (u : E → ℝ) (M : ℝ) :
    bvApproxDiscontinuitySet Ω (sbvClip M u) ⊆ bvApproxDiscontinuitySet Ω u :=
  bvApproxDiscontinuitySet_comp_continuous_subset (lipschitzWith_sbvClip M).continuous

/-- **One-dimensional line-slicing variation inequality for `MemSBV` on `E`**: for every unit
direction `e : E` (`‖e‖ = 1`) and `u ∈ SBV(E)`, the integral over `(ℝ ∙ e)ᗮ` of the one-dimensional
total variations `|D(t ↦ u(y + t • e))|(ℝ)` is bounded by `totalVariationOn volume ⊤ u`. -/
theorem memSBV_lintegral_totalVariationOn_line_le {u : E → ℝ} (hu : MemSBV (⊤ : Opens E) u)
    {e : E} (he : ‖e‖ = 1) :
    (∫⁻ y : (ℝ ∙ e)ᗮ,
        TauCeti.totalVariationOn volume (⊤ : Opens ℝ) (fun t : ℝ ↦ u (y + t • e))) ≤
      TauCeti.totalVariationOn volume (⊤ : Opens E) u :=
  TauCeti.lintegral_totalVariationOn_line_le (integrableOn_univ.mp hu.memBV.integrableOn) e he

/-- Almost every one-dimensional parallel line slice of `u ∈ SBV(E)` has finite variation on `ℝ`. -/
theorem memSBV_ae_totalVariationOn_line_lt_top {u : E → ℝ} (hu : MemSBV (⊤ : Opens E) u)
    {e : E} (he : ‖e‖ = 1) :
    ∀ᵐ y : (ℝ ∙ e)ᗮ,
      TauCeti.totalVariationOn volume (⊤ : Opens ℝ) (fun t : ℝ ↦ u (y + t • e)) < ∞ :=
  TauCeti.ae_totalVariationOn_line_lt_top (integrableOn_univ.mp hu.memBV.integrableOn)
    hu.memBV.totalVariationOn_lt_top.ne e he

/-- The **`SBV` Mumford–Shah free-discontinuity functional** `MS_{α,β}(u; g, Ω)` on an open domain
`Ω : Opens E` in a finite-dimensional real inner product space `E` (Ambrosio–Fusco–Pallara Ch. 7):
for `u ∈ SBV(Ω)`,
`∫_Ω ‖∇u‖² dx + α ∫_Ω (u - g)² dx + β ℋ^{d-1}(S_u)`,
taking the value `⊤` when `¬ MemSBV Ω u`. -/
def sbvMumfordShahEnergy (α β : ℝ) (g : E → ℝ) (Ω : Opens E) (u : E → ℝ) : ℝ≥0∞ :=
  let _ := Classical.propDecidable (MemSBV Ω u)
  if MemSBV Ω u then
    (∫⁻ x : Ω, ENNReal.ofReal
        (‖TauCeti.acDerivativeDensity volume Ω u (volume.comap ((↑) : Ω → E)) x‖ ^ 2)
        ∂volume.comap ((↑) : Ω → E)) +
      ENNReal.ofReal α *
        (∫⁻ x in (Ω : Set E), ENNReal.ofReal ((u x - g x) ^ 2) ∂volume) +
      ENNReal.ofReal β *
        μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω u)
  else ⊤

/-- Definitional unfolding of `sbvMumfordShahEnergy`. -/
theorem sbvMumfordShahEnergy_def (α β : ℝ) (g : E → ℝ) (Ω : Opens E) (u : E → ℝ)
    [Decidable (MemSBV Ω u)] :
    sbvMumfordShahEnergy α β g Ω u =
      if MemSBV Ω u then
        (∫⁻ x : Ω, ENNReal.ofReal
            (‖TauCeti.acDerivativeDensity volume Ω u (volume.comap ((↑) : Ω → E)) x‖ ^ 2)
            ∂volume.comap ((↑) : Ω → E)) +
          ENNReal.ofReal α *
            (∫⁻ x in (Ω : Set E), ENNReal.ofReal ((u x - g x) ^ 2) ∂volume) +
          ENNReal.ofReal β *
            μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω u)
      else ⊤ := by
  unfold sbvMumfordShahEnergy
  dsimp only
  split_ifs <;> rfl

/-- Evaluation of `sbvMumfordShahEnergy α β g Ω u` when `MemSBV Ω u` holds, decomposing the energy
into bulk Sobolev gradient, `L²` fidelity, and `(d - 1)`-dimensional Hausdorff jump terms. -/
theorem sbvMumfordShahEnergy_of_memSBV {α β : ℝ} {g : E → ℝ} {Ω : Opens E} {u : E → ℝ}
    (hu : MemSBV Ω u) :
    sbvMumfordShahEnergy α β g Ω u =
      (∫⁻ x : Ω, ENNReal.ofReal
          (‖TauCeti.acDerivativeDensity volume Ω u (volume.comap ((↑) : Ω → E)) x‖ ^ 2)
          ∂volume.comap ((↑) : Ω → E)) +
        ENNReal.ofReal α *
          (∫⁻ x in (Ω : Set E), ENNReal.ofReal ((u x - g x) ^ 2) ∂volume) +
        ENNReal.ofReal β *
          μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω u) := by
  classical
  rw [sbvMumfordShahEnergy_def, ite_eq_left hu]

/-- Infinite-energy barrier evaluation `sbvMumfordShahEnergy α β g Ω u = ⊤` whenever `u` fails to
belong to `MemSBV Ω u`. -/
theorem sbvMumfordShahEnergy_of_not_memSBV {α β : ℝ} {g : E → ℝ} {Ω : Opens E} {u : E → ℝ}
    (hu : ¬ MemSBV Ω u) :
    sbvMumfordShahEnergy α β g Ω u = ⊤ := by
  classical
  rw [sbvMumfordShahEnergy_def, ite_eq_right hu]

/-- Almost-everywhere congruence invariance of `sbvMumfordShahEnergy` in both `u` and `g`. -/
theorem sbvMumfordShahEnergy_congr_ae {α β : ℝ} {g₁ g₂ : E → ℝ} {Ω : Opens E} {u₁ u₂ : E → ℝ}
    (hg : g₁ =ᵐ[volume.restrict (Ω : Set E)] g₂)
    (hu : u₁ =ᵐ[volume.restrict (Ω : Set E)] u₂) :
    sbvMumfordShahEnergy α β g₁ Ω u₁ = sbvMumfordShahEnergy α β g₂ Ω u₂ := by
  by_cases hsbv₁ : MemSBV Ω u₁
  · have hsbv₂ : MemSBV Ω u₂ := (memSBV_congr_ae hu).mp hsbv₁
    rw [sbvMumfordShahEnergy_of_memSBV hsbv₁, sbvMumfordShahEnergy_of_memSBV hsbv₂,
      bvApproxDiscontinuitySet_congr_ae hu]
    congr 2
    · refine lintegral_congr_ae ?_
      filter_upwards [TauCeti.acDerivativeDensity_congr_ae (ν := volume.comap ((↑) : Ω → E)) hu]
        with x hx
      rw [hx]
    · congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [hu, hg] with x hxu hxg
      rw [hxu, hxg]
  · have hsbv₂ : ¬ MemSBV Ω u₂ := fun h ↦ hsbv₁ ((memSBV_congr_ae hu).mpr h)
    rw [sbvMumfordShahEnergy_of_not_memSBV hsbv₁, sbvMumfordShahEnergy_of_not_memSBV hsbv₂]

/-- Zero-energy ground state: `sbvMumfordShahEnergy α β 0 Ω 0 = 0`. -/
@[simp]
theorem sbvMumfordShahEnergy_zero_zero (α β : ℝ) (Ω : Opens E) :
    sbvMumfordShahEnergy α β 0 Ω 0 = 0 := by
  rw [sbvMumfordShahEnergy_of_memSBV (MemSBV.zero Ω)]
  have h0 : TauCeti.variationMeasure volume Ω (0 : E → ℝ) = 0 := by
    rw [← Measure.measure_univ_eq_zero,
      TauCeti.variationMeasure_univ TauCeti.MemBV.zero.integrableOn.locallyIntegrableOn
        (fun _ _ hKΩ ↦ ⟨Ω, hKΩ, TauCeti.MemBV.zero.totalVariationOn_lt_top.ne⟩)]
    exact TauCeti.totalVariationOn_const 0
  have hgrad : (∫⁻ x : Ω, ENNReal.ofReal
      (‖TauCeti.acDerivativeDensity volume Ω (0 : E → ℝ) (volume.comap ((↑) : Ω → E)) x‖ ^ 2)
      ∂volume.comap ((↑) : Ω → E)) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [Measure.rnDeriv_zero (volume.comap ((↑) : Ω → E))] with x hx
    simp [TauCeti.acDerivativeDensity_def, h0, hx]
  have hdisc : bvApproxDiscontinuitySet Ω (0 : E → ℝ) = ∅ :=
    bvApproxDiscontinuitySet_const_eq_empty Ω 0
  rw [hgrad, hdisc]
  simp

/-- Constant ground state on finite-volume open domains: for any `c : ℝ` on `Ω` with
`volume (Ω : Set E) < ∞`, `sbvMumfordShahEnergy α β (fun _ ↦ c) Ω (fun _ ↦ c) = 0`. -/
theorem sbvMumfordShahEnergy_const_self (α β c : ℝ) {Ω : Opens E}
    (hΩ : volume (Ω : Set E) < ∞) :
    sbvMumfordShahEnergy α β (fun _ ↦ c) Ω (fun _ ↦ c) = 0 := by
  have hsbv : MemSBV Ω (fun _ : E ↦ c) :=
    memSBV_of_hasWeakFDerivOn (integrableOn_const (hs := hΩ.ne)) integrableOn_zero
      (TauCeti.hasWeakFDerivOn_iff.mpr fun _ ↦ TauCeti.hasWeakLineDerivOn_const c)
  rw [sbvMumfordShahEnergy_of_memSBV hsbv, bvApproxDiscontinuitySet_const_eq_empty]
  have h0 : TauCeti.variationMeasure volume Ω (fun _ : E ↦ c) = 0 := by
    rw [← Measure.measure_univ_eq_zero,
      TauCeti.variationMeasure_univ hsbv.memBV.integrableOn.locallyIntegrableOn
        (fun _ _ hKΩ ↦ ⟨Ω, hKΩ, hsbv.memBV.totalVariationOn_lt_top.ne⟩)]
    exact TauCeti.totalVariationOn_const c
  have hgrad : (∫⁻ x : Ω, ENNReal.ofReal
      (‖TauCeti.acDerivativeDensity volume Ω (fun _ ↦ c) (volume.comap ((↑) : Ω → E)) x‖ ^ 2)
      ∂volume.comap ((↑) : Ω → E)) = 0 := by
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [Measure.rnDeriv_zero (volume.comap ((↑) : Ω → E))] with x hx
    simp [TauCeti.acDerivativeDensity_def, h0, hx]
  rw [hgrad]
  simp

/-- **Truncation Monotonicity of the `SBV` Mumford–Shah Functional**: whenever `0 ≤ M` and
`|g x| ≤ M` almost everywhere on `Ω`, symmetric clipping `sbvClip M u` never increases
`sbvMumfordShahEnergy α β g Ω`. -/
theorem sbvMumfordShahEnergy_sbvClip_le {α β M : ℝ} (hM : 0 ≤ M) {g : E → ℝ} {Ω : Opens E}
    (hg : ∀ᵐ x ∂volume.restrict (Ω : Set E), |g x| ≤ M) (u : E → ℝ) :
    sbvMumfordShahEnergy α β g Ω (sbvClip M u) ≤ sbvMumfordShahEnergy α β g Ω u := by
  by_cases hu : MemSBV Ω u
  · rw [sbvMumfordShahEnergy_of_memSBV hu, sbvMumfordShahEnergy_of_memSBV (memSBV_sbvClip hu hM)]
    have h1 : (∫⁻ x : Ω, ENNReal.ofReal
        (‖TauCeti.acDerivativeDensity volume Ω (sbvClip M u) (volume.comap ((↑) : Ω → E)) x‖ ^ 2)
        ∂volume.comap ((↑) : Ω → E)) ≤
        ∫⁻ x : Ω, ENNReal.ofReal
          (‖TauCeti.acDerivativeDensity volume Ω u (volume.comap ((↑) : Ω → E)) x‖ ^ 2)
          ∂volume.comap ((↑) : Ω → E) := by
      refine lintegral_mono_ae ?_
      filter_upwards [norm_acDerivativeDensity_sbvClip_le_ae hu M] with x hx
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    have h2 : (∫⁻ x in (Ω : Set E), ENNReal.ofReal ((sbvClip M u x - g x) ^ 2) ∂volume) ≤
        ∫⁻ x in (Ω : Set E), ENNReal.ofReal ((u x - g x) ^ 2) ∂volume := by
      refine lintegral_mono_ae ?_
      filter_upwards [hg] with x hxg
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← sq_abs (sbvClip M u x - g x), ← sq_abs (u x - g x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sbvClip_sub_le hxg u x) 2
    have h3 : μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω (sbvClip M u)) ≤
        μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω u) :=
      measure_mono (bvApproxDiscontinuitySet_sbvClip_subset Ω u M)
    exact add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 bot_le))
      (mul_le_mul_of_nonneg_left h3 bot_le)
  · rw [sbvMumfordShahEnergy_of_not_memSBV hu]
    exact le_top

end TruncationSlicingAndMumfordShah

/-! ### 3. Non-degenerate Heaviside vs Cantor–Vitali witnesses and compactness sharpness -/

section WitnessesAndSharpness

/-- The canonical open unit interval `(0, 1)` as an `Opens ℝ` domain. -/
@[expose] def unitIntervalOpens : Opens ℝ :=
  ⟨Set.Ioo 0 1, isOpen_Ioo⟩

/-- Carrier set of `unitIntervalOpens` is `(0, 1)`. -/
@[simp]
theorem coe_unitIntervalOpens : (unitIntervalOpens : Set ℝ) = Set.Ioo 0 1 :=
  rfl

/-- The Heaviside step function `1_{(1/2, ∞)}` jumping from `0` to `1` at `x = 1/2`. -/
def heavisideHalfStep (x : ℝ) : ℝ :=
  (Set.Ioi (1 / 2 : ℝ)).indicator 1 x

/-- Definitional unfolding of `heavisideHalfStep`. -/
theorem heavisideHalfStep_def (x : ℝ) :
    heavisideHalfStep x = (Set.Ioi (1 / 2 : ℝ)).indicator 1 x := by
  rfl

private lemma hasFinitePerimeterOn_Ioo_real {a b : ℝ} (hab : a < b) (Ω : Opens ℝ) :
    HasFinitePerimeterOn volume Ω (Set.Ioo a b) := by
  have hball : Set.Ioo a b = Metric.ball ((a + b) / 2) ((b - a) / 2) := by
    rw [Real.ball_eq_Ioo]
    congr 1 <;> ring
  rw [hball]
  exact (hasFinitePerimeterOn_ball volume ((a + b) / 2) (half_pos (sub_pos.mpr hab))).mono_opens
    le_top

/-- `heavisideHalfStep` belongs to `MemSBV unitIntervalOpens`. -/
theorem memSBV_heavisideHalfStep : MemSBV unitIntervalOpens heavisideHalfStep := by
  have hper := hasFinitePerimeterOn_Ioo_real (by norm_num : (1 / 2 : ℝ) < 1) unitIntervalOpens
  have hfin : volume (Set.Ioo (1 / 2 : ℝ) 1 ∩ (unitIntervalOpens : Set ℝ)) < ∞ := by
    refine lt_of_le_of_lt (measure_mono Set.inter_subset_left) ?_
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hae : (Set.Ioo (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℝ) =ᵐ[volume.restrict unitIntervalOpens]
      heavisideHalfStep := by
    filter_upwards [ae_restrict_mem unitIntervalOpens.isOpen.measurableSet] with x hx
    change (Set.Ioo (1 / 2 : ℝ) 1).indicator (1 : ℝ → ℝ) x =
      (Set.Ioi (1 / 2 : ℝ)).indicator (1 : ℝ → ℝ) x
    by_cases hgt : (1 / 2 : ℝ) < x
    · have hxmem : x ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨hgt, hx.2⟩
      rw [Set.indicator_of_mem hxmem, Set.indicator_of_mem hgt]
    · have hxnot : x ∉ Set.Ioo (1 / 2 : ℝ) 1 := fun hm ↦ hgt hm.1
      rw [Set.indicator_of_notMem hxnot, Set.indicator_of_notMem hgt]
  exact (memSBV_congr_ae hae).mp (hper.memSBV_indicator hfin)

/-- The approximate discontinuity set of `heavisideHalfStep` on `(0, 1)` is `{1 / 2}`, which is
also an approximate jump point with jump triple `(1, 0, 1)`. -/
theorem bvApproxDiscontinuitySet_heavisideHalfStep :
    bvApproxDiscontinuitySet unitIntervalOpens heavisideHalfStep = {1 / 2} ∧
      (1 / 2 : ℝ) ∈ bvJumpSet unitIntervalOpens heavisideHalfStep := by
  have hjump : HasApproxJumpAt volume heavisideHalfStep (1 / 2 : ℝ) 1 0 (1 : ℝ) := by
    refine ⟨by norm_num, one_ne_zero, ?_, ?_⟩
    · intro ε _
      rw [TauCeti.hasDensityAt_iff]
      refine tendsto_const_nhds.congr' (.of_forall fun r ↦ ?_)
      dsimp only
      have hemp : {y : ℝ | 0 < ⟪y - 1 / 2, (1 : ℝ)⟫ ∧ ε ≤ |heavisideHalfStep y - 1|} ∩
          closedBall (1 / 2) r = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun y ⟨⟨hy_pos, hge⟩, _⟩ ↦ ?_
        have hy_gt : (1 / 2 : ℝ) < y := by
          simpa [RCLike.inner_apply] using hy_pos
        rw [heavisideHalfStep_def, Set.indicator_of_mem hy_gt] at hge
        simp only [Pi.one_apply, sub_self, abs_zero] at hge
        linarith
      rw [hemp, measure_empty, ENNReal.zero_div]
    · intro ε _
      rw [TauCeti.hasDensityAt_iff]
      refine tendsto_const_nhds.congr' (.of_forall fun r ↦ ?_)
      dsimp only
      have hemp : {y : ℝ | ⟪y - 1 / 2, (1 : ℝ)⟫ < 0 ∧ ε ≤ |heavisideHalfStep y - 0|} ∩
          closedBall (1 / 2) r = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun y ⟨⟨hy_neg, hge⟩, _⟩ ↦ ?_
        have hy_lt : y < (1 / 2 : ℝ) := by
          simpa [RCLike.inner_apply] using hy_neg
        have hynot : y ∉ Set.Ioi (1 / 2 : ℝ) := not_lt.mpr hy_lt.le
        rw [heavisideHalfStep_def, Set.indicator_of_notMem hynot] at hge
        simp only [sub_zero, abs_zero] at hge
        linarith
      rw [hemp, measure_empty, ENNReal.zero_div]
  have hmemJ : (1 / 2 : ℝ) ∈ bvJumpSet unitIntervalOpens heavisideHalfStep := by
    rw [bvJumpSet_def, Set.mem_ofPred_eq]
    exact ⟨by norm_num [unitIntervalOpens], 1, 0, 1, hjump⟩
  refine ⟨Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
    (bvJumpSet_subset_bvApproxDiscontinuitySet unitIntervalOpens heavisideHalfStep hmemJ)), hmemJ⟩
  intro x hx
  rw [Set.mem_singleton_iff]
  by_contra hxne
  rcases lt_or_gt_of_ne (Ne.symm hxne) with hgt | hlt
  · have hcont : ContinuousAt heavisideHalfStep x := by
      refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) x).congr
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ ?_)
      rw [heavisideHalfStep_def, Set.indicator_of_mem hy]
      rfl
    exact hx.2 ⟨heavisideHalfStep x, hcont.isApproxContinuousAt volume⟩
  · have hcont : ContinuousAt heavisideHalfStep x := by
      refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) x).congr
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun y hy ↦ ?_)
      rw [heavisideHalfStep_def, Set.indicator_of_notMem (not_lt.mpr (Set.mem_Iio.mp hy).le)]
    exact hx.2 ⟨heavisideHalfStep x, hcont.isApproxContinuousAt volume⟩

/-- The absolutely continuous derivative density of `heavisideHalfStep` vanishes almost everywhere
on `(0, 1)`. -/
theorem acDerivativeDensity_heavisideHalfStep_ae_zero :
    TauCeti.acDerivativeDensity volume unitIntervalOpens heavisideHalfStep
        (volume.comap ((↑) : unitIntervalOpens → ℝ)) =ᵐ[
      volume.comap ((↑) : unitIntervalOpens → ℝ)] 0 := by
  let Ω := unitIntervalOpens
  have hloc := memSBV_heavisideHalfStep.memBV.integrableOn.locallyIntegrableOn
  have hfin : ∀ K, IsCompact K → K ⊆ (Ω : Set ℝ) →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ TauCeti.totalVariationOn volume U heavisideHalfStep ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨Ω, hKΩ, memSBV_heavisideHalfStep.memBV.totalVariationOn_lt_top.ne⟩
  filter_upwards [TauCeti.ae_acDerivativeDensity_eq_zero_of_eq hloc hfin 0,
    TauCeti.ae_acDerivativeDensity_eq_zero_of_eq hloc hfin 1] with x h0 h1
  by_cases hx : (1 / 2 : ℝ) < (x : ℝ)
  · exact h1 (Set.indicator_of_mem hx _)
  · exact h0 (Set.indicator_of_notMem hx _)

/-- **Non-Degenerate Witness Separating `SBV((0, 1))` from `BV((0, 1))`**:
on `(0, 1)`, `heavisideHalfStep` lies in `SBV((0, 1))` with vanishing approximate gradient,
singleton jump set `{1 / 2}`, and Mumford–Shah energy `ENNReal.ofReal β` (for `g = h`), whereas
`TauCeti.cantorFunction` lies in `BV((0, 1)) \ SBV((0, 1))` despite having empty jump and
approximate discontinuity sets and almost-everywhere vanishing approximate gradient. -/
example (α β : ℝ) :
    MemSBV unitIntervalOpens heavisideHalfStep ∧
      bvApproxDiscontinuitySet unitIntervalOpens heavisideHalfStep = {1 / 2} ∧
      sbvMumfordShahEnergy α β heavisideHalfStep unitIntervalOpens heavisideHalfStep =
        ENNReal.ofReal β ∧
      TauCeti.MemBV volume unitIntervalOpens TauCeti.cantorFunction ∧
      ¬ MemSBV unitIntervalOpens TauCeti.cantorFunction ∧
      bvApproxDiscontinuitySet unitIntervalOpens TauCeti.cantorFunction = ∅ ∧
      bvJumpSet unitIntervalOpens TauCeti.cantorFunction = ∅ ∧
      (TauCeti.acDerivativeDensity volume unitIntervalOpens TauCeti.cantorFunction
          (volume.comap ((↑) : unitIntervalOpens → ℝ)) =ᵐ[
        volume.comap ((↑) : unitIntervalOpens → ℝ)] 0) ∧
      (TauCeti.variationMeasure volume unitIntervalOpens TauCeti.cantorFunction).singularPart
          (volume.comap ((↑) : unitIntervalOpens → ℝ)) Set.univ = 1 := by
  obtain ⟨hS_heav, _⟩ := bvApproxDiscontinuitySet_heavisideHalfStep
  have hc_pair := memBV_and_not_memSBV_cantorFunction_Ioo
  change TauCeti.MemBV volume unitIntervalOpens TauCeti.cantorFunction ∧
    ¬ MemSBV unitIntervalOpens TauCeti.cantorFunction at hc_pair
  obtain ⟨hc_bv, hc_not_sbv⟩ := hc_pair
  have hdim0 : Module.finrank ℝ ℝ - 1 = 0 := by simp
  have hH0_half : μHE[Module.finrank ℝ ℝ - 1] ({(1 / 2 : ℝ)} : Set ℝ) = 1 := by
    rw [hdim0, Measure.euclideanHausdorffMeasure_zero, Measure.hausdorffMeasure_zero_singleton]
  have hMS_heav : sbvMumfordShahEnergy α β heavisideHalfStep unitIntervalOpens heavisideHalfStep =
      ENNReal.ofReal β := by
    rw [sbvMumfordShahEnergy_of_memSBV memSBV_heavisideHalfStep, hS_heav, hH0_half, mul_one]
    have hgrad0 : (∫⁻ x : unitIntervalOpens, ENNReal.ofReal
        (‖TauCeti.acDerivativeDensity volume unitIntervalOpens heavisideHalfStep
            (volume.comap ((↑) : unitIntervalOpens → ℝ)) x‖ ^ 2)
        ∂volume.comap ((↑) : unitIntervalOpens → ℝ)) = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [acDerivativeDensity_heavisideHalfStep_ae_zero] with x hx
      rw [hx]
      simp
    rw [hgrad0]
    simp
  have hS_cantor : bvApproxDiscontinuitySet unitIntervalOpens TauCeti.cantorFunction = ∅ :=
    bvApproxDiscontinuitySet_eq_empty_of_continuousOn TauCeti.continuous_cantorFunction.continuousOn
  have hJ_cantor : bvJumpSet unitIntervalOpens TauCeti.cantorFunction = ∅ :=
    Set.eq_empty_of_subset (bvJumpSet_subset_bvApproxDiscontinuitySet _ _) hS_cantor
  let ν : Measure unitIntervalOpens := volume.comap ((↑) : unitIntervalOpens → ℝ)
  let μc : Measure unitIntervalOpens :=
    TauCeti.variationMeasure volume unitIntervalOpens TauCeti.cantorFunction
  have : SigmaFinite ν := sigmaFinite_comap_opens_aux unitIntervalOpens
  have hfin_c : ∀ K, IsCompact K → K ⊆ (unitIntervalOpens : Set ℝ) →
      ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
        TauCeti.totalVariationOn volume U TauCeti.cantorFunction ≠ ∞ :=
    fun _ _ hKΩ ↦ ⟨unitIntervalOpens, hKΩ, hc_bv.totalVariationOn_lt_top.ne⟩
  have hμc_univ : μc Set.univ = 1 := by
    change TauCeti.variationMeasure volume unitIntervalOpens TauCeti.cantorFunction Set.univ = 1
    rw [TauCeti.variationMeasure_univ hc_bv.integrableOn.locallyIntegrableOn hfin_c]
    exact TauCeti.totalVariationOn_Ioo_cantorFunction
  have : IsFiniteMeasure μc := ⟨by rw [hμc_univ]; exact ENNReal.one_lt_top⟩
  have hsing_cantor : μc ⟂ₘ ν :=
    TauCeti.mutuallySingular_variationMeasure_cantorFunction unitIntervalOpens
  have hmass_cantor : μc.singularPart ν Set.univ = 1 := by
    rw [Measure.singularPart_eq_self.mpr hsing_cantor]
    exact hμc_univ
  have hac_cantor : TauCeti.acDerivativeDensity volume unitIntervalOpens TauCeti.cantorFunction ν
      =ᵐ[ν] 0 := by
    have hsplit := TauCeti.lintegral_enorm_acDerivativeDensity_add_singularPart
      hc_bv.integrableOn.locallyIntegrableOn hfin_c ν Set.univ
    rw [Measure.restrict_univ] at hsplit
    have hlint0 : (∫⁻ x : unitIntervalOpens,
        ‖TauCeti.acDerivativeDensity volume unitIntervalOpens TauCeti.cantorFunction ν x‖ₑ ∂ν) =
        0 := by
      have h1 : (∫⁻ x : unitIntervalOpens,
          ‖TauCeti.acDerivativeDensity volume unitIntervalOpens TauCeti.cantorFunction ν x‖ₑ ∂ν) +
          1 = 0 + 1 := by
        calc (∫⁻ x : unitIntervalOpens,
              ‖TauCeti.acDerivativeDensity volume unitIntervalOpens TauCeti.cantorFunction ν x‖ₑ
                ∂ν) + 1
            = (∫⁻ x : unitIntervalOpens,
                ‖TauCeti.acDerivativeDensity volume unitIntervalOpens TauCeti.cantorFunction ν x‖ₑ
                  ∂ν) + μc.singularPart ν Set.univ := by rw [hmass_cantor]
          _ = μc Set.univ := hsplit
          _ = 0 + 1 := by rw [hμc_univ, zero_add]
      exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp h1
    have hae0 := (lintegral_eq_zero_iff
      (TauCeti.measurable_acDerivativeDensity ν).eNorm).mp hlint0
    filter_upwards [hae0] with x hx using eNorm_eq_zero.mp hx
  exact ⟨memSBV_heavisideHalfStep, hS_heav, hMS_heav, hc_bv, hc_not_sbv, hS_cantor, hJ_cantor,
    hac_cantor, hmass_cantor⟩

/-- Dyadic `2^k`-step piecewise-constant approximation to `TauCeti.cantorFunction` on `(0, 1)`. -/
def cantorDyadicStep (k : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (2 ^ k),
    (Set.Ico ((m : ℝ) / (2 : ℝ) ^ k) (((m : ℝ) + 1) / (2 : ℝ) ^ k)).indicator
      (fun _ ↦ TauCeti.cantorFunction ((m : ℝ) / (2 : ℝ) ^ k)) x

/-- Definitional unfolding of `cantorDyadicStep`. -/
theorem cantorDyadicStep_def (k : ℕ) (x : ℝ) :
    cantorDyadicStep k x =
      ∑ m ∈ Finset.range (2 ^ k),
        (Set.Ico ((m : ℝ) / (2 : ℝ) ^ k) (((m : ℝ) + 1) / (2 : ℝ) ^ k)).indicator
          (fun _ ↦ TauCeti.cantorFunction ((m : ℝ) / (2 : ℝ) ^ k)) x := by
  rfl

private lemma memSBV_cantorDyadicStep (k : ℕ) :
    MemSBV unitIntervalOpens (cantorDyadicStep k) := by
  have hterm : ∀ m : ℕ, MemSBV unitIntervalOpens
      ((Set.Ico ((m : ℝ) / (2 : ℝ) ^ k) (((m : ℝ) + 1) / (2 : ℝ) ^ k)).indicator
        (fun _ ↦ TauCeti.cantorFunction ((m : ℝ) / (2 : ℝ) ^ k))) := by
    intro m
    let a : ℝ := (m : ℝ) / (2 : ℝ) ^ k
    let b : ℝ := ((m : ℝ) + 1) / (2 : ℝ) ^ k
    let c : ℝ := TauCeti.cantorFunction a
    have hab : a < b := by dsimp [a, b]; exact div_lt_div_of_pos_right (by linarith) (by positivity)
    have hper := hasFinitePerimeterOn_Ioo_real hab unitIntervalOpens
    have hfin : volume (Set.Ioo a b ∩ (unitIntervalOpens : Set ℝ)) < ∞ :=
      lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by
        change volume (Set.Ioo (0 : ℝ) 1) < ∞; rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    have h1 := (hper.memSBV_indicator hfin).smul c
    refine (memSBV_congr_ae ?_).mp h1
    have hsing_a : volume.restrict (unitIntervalOpens : Set ℝ) {a} = 0 := by
      refine nonpos_iff_eq_zero.mp ?_
      calc volume.restrict (unitIntervalOpens : Set ℝ) {a}
          ≤ volume {a} := Measure.restrict_apply_le _ _
        _ = 0 := measure_singleton a
    have hae_ne : ∀ᵐ x ∂volume.restrict (unitIntervalOpens : Set ℝ), x ≠ a := by
      rw [ae_iff]
      have hset : {x : ℝ | ¬ x ≠ a} = {a} := by ext x; simp
      rw [hset]
      exact hsing_a
    filter_upwards [hae_ne] with x hxa
    change c • (Set.Ioo a b).indicator (1 : ℝ → ℝ) x = (Set.Ico a b).indicator (fun _ ↦ c) x
    by_cases hmem : x ∈ Set.Ico a b
    · have hioo : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hmem.1 (Ne.symm hxa), hmem.2⟩
      rw [Set.indicator_of_mem hioo, Set.indicator_of_mem hmem]
      simp
    · have hnot : x ∉ Set.Ioo a b := fun hm ↦ hmem ⟨hm.1.le, hm.2⟩
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hmem]
      simp
  have hsum_mem : ∀ s : Finset ℕ, MemSBV unitIntervalOpens
      (fun x ↦ ∑ m ∈ s, (Set.Ico ((m : ℝ) / (2 : ℝ) ^ k) (((m : ℝ) + 1) / (2 : ℝ) ^ k)).indicator
        (fun _ ↦ TauCeti.cantorFunction ((m : ℝ) / (2 : ℝ) ^ k)) x) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have h0 := MemSBV.zero unitIntervalOpens
      exact (memSBV_congr_ae (.of_forall fun _ ↦ by simp)).mp h0
    | insert m s hm ih =>
      have hadd := (hterm m).add ih
      refine (memSBV_congr_ae (.of_forall fun x ↦ ?_)).mp hadd
      simp [Finset.sum_insert hm]
  exact hsum_mem (Finset.range (2 ^ k))

/-- **Sharpness of the Uniform `ℋ^{d-1}` Jump-Measure Bound in Ambrosio's `SBV` Compactness**:
the dyadic step sequence `cantorDyadicStep k` belongs to `SBV((0, 1))`, satisfies
`|cantorDyadicStep k x| ≤ 1`, and converges in `L¹((0, 1))` to `TauCeti.cantorFunction`, yet the
limit fails `MemSBV((0, 1))` when the jump count is allowed to grow without bound. -/
theorem not_memSBV_limit_cantorDyadicStep :
    (∀ k, MemSBV unitIntervalOpens (cantorDyadicStep k)) ∧
      (∀ k, ∀ x ∈ (unitIntervalOpens : Set ℝ), |cantorDyadicStep k x| ≤ 1) ∧
      Tendsto (fun k ↦ ∫⁻ x in (unitIntervalOpens : Set ℝ),
        ‖cantorDyadicStep k x - TauCeti.cantorFunction x‖ₑ ∂volume) atTop (𝓝 0) ∧
      ¬ MemSBV unitIntervalOpens TauCeti.cantorFunction := by
  have hpart : ∀ (k : ℕ) {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      ∃! m : ℕ, m < 2 ^ k ∧ x ∈ Set.Ico ((m : ℝ) / (2 : ℝ) ^ k) (((m : ℝ) + 1) / (2 : ℝ) ^ k) := by
    intro k x hx
    let m₀ : ℕ := ⌊x * (2 : ℝ) ^ k⌋₊
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hx_nonneg : 0 ≤ x * (2 : ℝ) ^ k := mul_nonneg hx.1.le hpos.le
    have hm₀_lt : m₀ < 2 ^ k := by
      have hlt : x * (2 : ℝ) ^ k < ((2 ^ k : ℕ) : ℝ) := by
        push_cast; nlinarith [hx.2]
      exact (Nat.floor_lt hx_nonneg).mpr hlt
    have hm₀_mem : x ∈ Set.Ico ((m₀ : ℝ) / (2 : ℝ) ^ k) (((m₀ : ℝ) + 1) / (2 : ℝ) ^ k) := by
      refine ⟨(div_le_iff₀ hpos).mpr (Nat.floor_le hx_nonneg),
        (lt_div_iff₀ hpos).mpr (Nat.lt_floor_add_one _)⟩
    refine ⟨m₀, ⟨hm₀_lt, hm₀_mem⟩, ?_⟩
    rintro m ⟨_, hm_mem⟩
    have h1 : (m : ℝ) ≤ x * (2 : ℝ) ^ k := (div_le_iff₀ hpos).mp hm_mem.1
    have h2 : x * (2 : ℝ) ^ k < (m : ℝ) + 1 := (lt_div_iff₀ hpos).mp hm_mem.2
    exact ((Nat.floor_eq_iff hx_nonneg).mpr ⟨h1, h2⟩).symm
  have heval : ∀ (k : ℕ) {x : ℝ}, x ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ m : ℕ, m < 2 ^ k ∧ x ∈ Set.Ico ((m : ℝ) / (2 : ℝ) ^ k) (((m : ℝ) + 1) / (2 : ℝ) ^ k) ∧
        cantorDyadicStep k x = TauCeti.cantorFunction ((m : ℝ) / (2 : ℝ) ^ k) := by
    intro k x hx
    obtain ⟨m, ⟨hm_lt, hm_mem⟩, hm_uniq⟩ := hpart k hx
    refine ⟨m, hm_lt, hm_mem, ?_⟩
    rw [cantorDyadicStep_def, Finset.sum_eq_single m]
    · exact Set.indicator_of_mem hm_mem _
    · intro n hn hnm
      refine Set.indicator_of_notMem (fun hn_mem ↦ hnm ?_) _
      exact hm_uniq n ⟨Finset.mem_range.mp hn, hn_mem⟩
    · intro hm_not
      exact absurd (Finset.mem_range.mpr hm_lt) hm_not
  have hc_pair := memBV_and_not_memSBV_cantorFunction_Ioo
  change TauCeti.MemBV volume unitIntervalOpens TauCeti.cantorFunction ∧
    ¬ MemSBV unitIntervalOpens TauCeti.cantorFunction at hc_pair
  refine ⟨memSBV_cantorDyadicStep, ?_, ?_, hc_pair.2⟩
  · intro k x hx
    obtain ⟨m, _, _, hval⟩ := heval k hx
    rw [hval, abs_of_nonneg (TauCeti.cantorFunction_nonneg _)]
    exact TauCeti.cantorFunction_le_one _
  · have huc : UniformContinuousOn TauCeti.cantorFunction (Set.Icc 0 1) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        TauCeti.continuous_cantorFunction.continuousOn
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hε_real : 0 < (min (ε / 2) 1).toReal :=
      ENNReal.toReal_pos (lt_min (ENNReal.half_pos hε.ne') zero_lt_one).ne'
        ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc _ hε_real
    obtain ⟨K, hK⟩ : ∃ K : ℕ, (1 : ℝ) / (2 : ℝ) ^ K < δ := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, ?_⟩
      have h2N : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hδ_pos).mp hN
      nlinarith
    filter_upwards [eventually_ge_atTop K] with k hk
    have hmesh : (1 : ℝ) / (2 : ℝ) ^ k < δ :=
      (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)).trans_lt hK
    have hpt : ∀ x ∈ (unitIntervalOpens : Set ℝ),
        ‖cantorDyadicStep k x - TauCeti.cantorFunction x‖ₑ ≤ min (ε / 2) 1 := by
      intro x hx
      obtain ⟨m, hm_lt, hm_mem, hval⟩ := heval k hx
      rw [hval]
      have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ k := by
        have : m ≤ 2 ^ k := hm_lt.le
        exact_mod_cast this
      have hm_icc : (m : ℝ) / (2 : ℝ) ^ k ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (Nat.cast_nonneg m) (by positivity),
          (div_le_one (by positivity)).mpr hm_le_pow⟩
      have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
      have hdist : dist ((m : ℝ) / (2 : ℝ) ^ k) x < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hm_mem.1), neg_sub]
        have hlen : ((m : ℝ) + 1) / (2 : ℝ) ^ k - (m : ℝ) / (2 : ℝ) ^ k =
            1 / (2 : ℝ) ^ k := by ring
        linarith [hm_mem.2]
      have hlt_val := hδ _ hm_icc x hx_icc hdist
      rw [Real.dist_eq, ← Real.norm_eq_abs] at hlt_val
      calc ‖TauCeti.cantorFunction ((m : ℝ) / (2 : ℝ) ^ k) - TauCeti.cantorFunction x‖ₑ
          = ENNReal.ofReal
              ‖TauCeti.cantorFunction ((m : ℝ) / (2 : ℝ) ^ k) - TauCeti.cantorFunction x‖ :=
            (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (min (ε / 2) 1).toReal := ENNReal.ofReal_le_ofReal hlt_val.le
        _ = min (ε / 2) 1 :=
            ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
    have hvol : volume (unitIntervalOpens : Set ℝ) = 1 := by
      change volume (Set.Ioo (0 : ℝ) 1) = 1
      rw [Real.volume_Ioo]; norm_num
    calc (∫⁻ x in (unitIntervalOpens : Set ℝ),
          ‖cantorDyadicStep k x - TauCeti.cantorFunction x‖ₑ ∂volume)
        ≤ ∫⁻ _ in (unitIntervalOpens : Set ℝ), min (ε / 2) 1 ∂volume :=
          setLIntegral_mono' unitIntervalOpens.isOpen.measurableSet hpt
      _ = min (ε / 2) 1 := by rw [setLIntegral_const, hvol, mul_one]
      _ ≤ ε := (min_le_left _ _).trans ENNReal.half_le_self

end WitnessesAndSharpness

/-! ### 4. Ambrosio SBV compactness, Mumford–Shah existence, and jump-set regularity -/

section PillarsAndMumfordShahExistence

/-- **Ambrosio's `SBV` Compactness and Lower Semicontinuity Theorem** (L. Ambrosio, *A compactness
theorem for a new class of functions of bounded variation*, Boll. Un. Mat. Ital. B (7) **3**
(1989), no. 4, 857–881, Theorem 2.1; L. Ambrosio, *Existence theory for a new class of variational
problems*, Arch. Ration. Mech. Anal. **111** (1990), no. 4, 291–322, §§2–3,
DOI: `10.1007/BF00376024`; L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation
and Free Discontinuity Problems*, Oxford Mathematical Monographs, Oxford University Press, 2000,
Ch. 4, Theorems 4.7 and 4.8, ISBN `978-0-19-850245-6`,
DOI: `10.1093/oso/9780198502456.001.0001`):
on a bounded open domain `Ω : Opens E` in a finite-dimensional real inner product space `E` of
dimension `1 ≤ finrank ℝ E`, for any convex nondecreasing superlinear integrand `θ : ℝ → ℝ` on
`[0, ∞)` with `θ 0 = 0` and any sequence `(u k)` in `SBV(Ω)` with uniformly bounded `L^∞` norm and
uniformly bounded bulk `θ(‖∇u_k‖)` plus `ℋ^{d-1}(S_{u_k})` energy, there exists a subsequence
converging strongly in `L¹(Ω)` to `u₀ ∈ SBV(Ω)` along which both the bulk convex gradient integral
and the `(d - 1)`-dimensional Hausdorff measure of `S_{u_k}` are lower semicontinuous. -/
megatheorem ambrosio_sbv_compactness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens E) (hΩb : Bornology.IsBounded (Ω : Set E))
    {θ : ℝ → ℝ} (hθ0 : θ 0 = 0) (hθ_conv : ConvexOn ℝ (Set.Ici 0) θ)
    (hθ_mono : MonotoneOn θ (Set.Ici 0))
    (hθ_superlin : Tendsto (fun t : ℝ ↦ θ t / t) atTop atTop)
    {u : ℕ → E → ℝ} (hu_sbv : ∀ k, MemSBV Ω (u k))
    {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hu_linf : ∀ k, ∀ᵐ x ∂volume.restrict (Ω : Set E), |u k x| ≤ M)
    (hu_energy : ∀ k,
      (∫⁻ x : Ω, ENNReal.ofReal
          (θ ‖TauCeti.acDerivativeDensity volume Ω (u k) (volume.comap ((↑) : Ω → E)) x‖)
          ∂volume.comap ((↑) : Ω → E)) +
        μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω (u k)) ≤
      ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (u₀ : E → ℝ),
      StrictMono φ ∧
      MemSBV Ω u₀ ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set E), |u₀ x| ≤ M) ∧
      Tendsto (fun j ↦ ∫⁻ x in (Ω : Set E), ‖u (φ j) x - u₀ x‖ₑ ∂volume) atTop (𝓝 0) ∧
      ((∫⁻ x : Ω, ENNReal.ofReal
          (θ ‖TauCeti.acDerivativeDensity volume Ω u₀ (volume.comap ((↑) : Ω → E)) x‖)
          ∂volume.comap ((↑) : Ω → E)) ≤
        liminf (fun j ↦ ∫⁻ x : Ω, ENNReal.ofReal
          (θ ‖TauCeti.acDerivativeDensity volume Ω (u (φ j)) (volume.comap ((↑) : Ω → E)) x‖)
          ∂volume.comap ((↑) : Ω → E)) atTop) ∧
      (μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω u₀) ≤
        liminf (fun j ↦
          μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω (u (φ j)))) atTop)

/-- **De Giorgi–Carriero–Leaci Jump-Set Closedness and Interior `C¹` Regularity for Mumford–Shah
Minimizers** (E. De Giorgi, M. Carriero, and A. Leaci, *Existence theorem for a minimum problem
with free discontinuity set*, Arch. Ration. Mech. Anal. **108** (1989), no. 3, 195–218, Thm. 1.1 &
§4, DOI `10.1007/BF01052971`; L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation
and Free Discontinuity Problems*, OUP, 2000, Ch. 7, §§7.1–7.2 & Thm. 7.21, ISBN `978-0-19-850245-6`,
DOI `10.1093/oso/9780198502456.001.0001`; interior `W^{2,q}_loc ↪ C¹` regularity: D. Gilbarg and
N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001, Ch. 9,
Thm. 9.11, DOI `10.1007/978-3-642-61798-0`): for bounded open `Ω : Opens E` (`1 ≤ finrank ℝ E`),
`0 < α, β`, `volume.restrict Ω`-a.e. measurable `g` (`|g| ≤ M` a.e., `0 ≤ M`), and a global
minimizer `u ∈ SBV(Ω)` of `sbvMumfordShahEnergy α β g Ω` with `|u| ≤ M` a.e.,
`(closure (bvApproxDiscontinuitySet Ω u) ∩ Ω) \ bvApproxDiscontinuitySet Ω u` is `ℋ^{d-1}`-null
and `u` admits an a.e. representative `C¹` on `Ω \ closure (bvApproxDiscontinuitySet Ω u)`. -/
megatheorem de_giorgi_carriero_leaci_mumford_shah_regularity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens E) (hΩb : Bornology.IsBounded (Ω : Set E))
    {α β M : ℝ} (hα : 0 < α) (hβ : 0 < β) (hM : 0 ≤ M)
    {g u : E → ℝ} (hg_meas : AEMeasurable g (volume.restrict (Ω : Set E)))
    (hg_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |g x| ≤ M)
    (hu_sbv : MemSBV Ω u)
    (hu_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |u x| ≤ M)
    (hmin : ∀ v : E → ℝ, sbvMumfordShahEnergy α β g Ω u ≤ sbvMumfordShahEnergy α β g Ω v) :
    μHE[Module.finrank ℝ E - 1]
        ((closure (bvApproxDiscontinuitySet Ω u) ∩ (Ω : Set E)) \
          bvApproxDiscontinuitySet Ω u) = 0 ∧
      ∃ u_reg : E → ℝ,
        (u_reg =ᵐ[volume.restrict (Ω : Set E)] u) ∧
        ContDiffOn ℝ 1 u_reg ((Ω : Set E) \ closure (bvApproxDiscontinuitySet Ω u))

private lemma const_mul_liminf_le {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : ℕ → ℝ≥0∞) :
    c * liminf f atTop ≤ liminf (fun n ↦ c * f n) atTop := by
  by_cases hc0 : c = 0
  · simp [hc0]
  · rw [le_liminf_iff]
    intro y hy
    have hy_div : y / c < liminf f atTop :=
      (ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hc)).mpr (by rwa [mul_comm])
    have hev : ∀ᶠ n in atTop, y / c < f n := eventually_lt_of_lt_liminf hy_div
    filter_upwards [hev] with n hn
    exact ((ENNReal.div_lt_iff (Or.inl hc0) (Or.inl hc)).mp hn).trans_eq (mul_comm _ _)

/-- **Direct-Method Global Minimizer Existence for the Mumford–Shah Functional via `SBV`**:
for every bounded open domain `Ω : Opens E` (`1 ≤ finrank ℝ E`), positive weights `0 < α, β`, and
`L^∞(Ω)` datum `g` (`|g| ≤ M` a.e., `0 ≤ M`), `sbvMumfordShahEnergy α β g Ω` attains its finite
global minimum at a function `u₀ ∈ SBV(Ω)` satisfying `|u₀| ≤ M` almost everywhere on `Ω`. -/
@[megatheorem_corollary]
theorem mumford_shah_existence_from_sbv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens E) (hΩb : Bornology.IsBounded (Ω : Set E))
    {α β M : ℝ} (hα : 0 < α) (hβ : 0 < β) (hM : 0 ≤ M)
    {g : E → ℝ} (hg_meas : AEMeasurable g (volume.restrict (Ω : Set E)))
    (hg_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |g x| ≤ M) :
    ∃ u₀ : E → ℝ,
      MemSBV Ω u₀ ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set E), |u₀ x| ≤ M) ∧
      sbvMumfordShahEnergy α β g Ω u₀ < ⊤ ∧
      ∀ v : E → ℝ, sbvMumfordShahEnergy α β g Ω u₀ ≤ sbvMumfordShahEnergy α β g Ω v := by
  let μΩ : Measure E := volume.restrict (Ω : Set E)
  have hΩ_fin : volume (Ω : Set E) < ∞ := hΩb.measure_lt_top
  have : IsFiniteMeasure μΩ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_fin⟩
  let I₀ : ℝ≥0∞ := ⨅ v : E → ℝ, sbvMumfordShahEnergy α β g Ω v
  have h0_lt_top : sbvMumfordShahEnergy α β g Ω 0 < ⊤ := by
    rw [sbvMumfordShahEnergy_of_memSBV (MemSBV.zero Ω)]
    have hdisc0 : bvApproxDiscontinuitySet Ω (0 : E → ℝ) = ∅ :=
      bvApproxDiscontinuitySet_const_eq_empty Ω 0
    have hvar0 : TauCeti.variationMeasure volume Ω (0 : E → ℝ) = 0 := by
      rw [← Measure.measure_univ_eq_zero,
        TauCeti.variationMeasure_univ TauCeti.MemBV.zero.integrableOn.locallyIntegrableOn
          (fun _ _ hKΩ ↦ ⟨Ω, hKΩ, TauCeti.MemBV.zero.totalVariationOn_lt_top.ne⟩)]
      exact TauCeti.totalVariationOn_const 0
    have hgrad0 : (∫⁻ x : Ω, ENNReal.ofReal
        (‖TauCeti.acDerivativeDensity volume Ω (0 : E → ℝ) (volume.comap ((↑) : Ω → E)) x‖ ^ 2)
        ∂volume.comap ((↑) : Ω → E)) = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [Measure.rnDeriv_zero (volume.comap ((↑) : Ω → E))] with x hx
      simp [TauCeti.acDerivativeDensity_def, hvar0, hx]
    have hfid_le : (∫⁻ x in (Ω : Set E), ENNReal.ofReal (((0 : E → ℝ) x - g x) ^ 2) ∂volume) ≤
        ENNReal.ofReal (M ^ 2) * volume (Ω : Set E) := by
      calc (∫⁻ x in (Ω : Set E), ENNReal.ofReal (((0 : E → ℝ) x - g x) ^ 2) ∂volume)
          ≤ ∫⁻ _ in (Ω : Set E), ENNReal.ofReal (M ^ 2) ∂volume := by
            refine lintegral_mono_ae ?_
            filter_upwards [hg_bdd] with x hx
            refine ENNReal.ofReal_le_ofReal ?_
            change (0 - g x) ^ 2 ≤ M ^ 2
            rw [zero_sub, neg_sq, ← sq_abs (g x)]
            exact pow_le_pow_left₀ (abs_nonneg _) hx 2
        _ = ENNReal.ofReal (M ^ 2) * volume (Ω : Set E) := setLIntegral_const _ _
    rw [hgrad0, zero_add, hdisc0, measure_empty, mul_zero, add_zero]
    calc ENNReal.ofReal α * ∫⁻ x in (Ω : Set E), ENNReal.ofReal (((0 : E → ℝ) x - g x) ^ 2) ∂volume
        ≤ ENNReal.ofReal α * (ENNReal.ofReal (M ^ 2) * volume (Ω : Set E)) :=
          mul_le_mul_of_nonneg_left hfid_le bot_le
      _ = ENNReal.ofReal (α * M ^ 2) * volume (Ω : Set E) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hα.le]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΩ_fin
  have hI₀_lt_top : I₀ < ⊤ := (iInf_le _ (0 : E → ℝ)).trans_lt h0_lt_top
  have hex_min : ∀ k : ℕ, ∃ w : E → ℝ,
      sbvMumfordShahEnergy α β g Ω w < I₀ + ((k : ℝ≥0∞) + 1)⁻¹ := fun k ↦
    iInf_lt_iff.mp (ENNReal.lt_add_right hI₀_lt_top.ne
      (ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k,
        ENNReal.one_ne_top⟩)))
  choose w hw using hex_min
  let u : ℕ → E → ℝ := fun k ↦ sbvClip M (w k)
  have hu_le : ∀ k : ℕ,
      sbvMumfordShahEnergy α β g Ω (u k) < I₀ + ((k : ℝ≥0∞) + 1)⁻¹ :=
    fun k ↦ (sbvMumfordShahEnergy_sbvClip_le hM hg_bdd (w k)).trans_lt (hw k)
  have hu_bdd_top : ∀ k : ℕ, sbvMumfordShahEnergy α β g Ω (u k) ≤ I₀ + 1 := fun k ↦ by
    refine (hu_le k).le.trans (add_le_add_right ?_ I₀ |> fun h ↦ by simpa [add_comm] using h)
    simp
  have hu_sbv : ∀ k : ℕ, MemSBV Ω (u k) := fun k ↦ by
    by_contra hnot
    have htop := sbvMumfordShahEnergy_of_not_memSBV (α := α) (β := β) (g := g) hnot
    exact (hu_le k).ne_top (htop ▸ rfl)
  have hu_linf : ∀ k : ℕ, ∀ᵐ x ∂μΩ, |u k x| ≤ M :=
    fun k ↦ .of_forall fun x ↦ abs_sbvClip_le hM (w k) x
  let K_top : ℝ≥0∞ := I₀ + 1
  have hK_fin : K_top ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hI₀_lt_top.ne, ENNReal.one_ne_top⟩
  let C : ℝ := K_top.toReal + K_top.toReal / β
  have hC_nonneg : 0 ≤ C := by positivity
  have hu_energy : ∀ k : ℕ,
      (∫⁻ x : Ω, ENNReal.ofReal
          (‖TauCeti.acDerivativeDensity volume Ω (u k) (volume.comap ((↑) : Ω → E)) x‖ ^ 2)
          ∂volume.comap ((↑) : Ω → E)) +
        μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω (u k)) ≤
      ENNReal.ofReal C := by
    intro k
    have h_ms := hu_bdd_top k
    rw [sbvMumfordShahEnergy_of_memSBV (hu_sbv k)] at h_ms
    have h1 : (∫⁻ x : Ω, ENNReal.ofReal
        (‖TauCeti.acDerivativeDensity volume Ω (u k) (volume.comap ((↑) : Ω → E)) x‖ ^ 2)
        ∂volume.comap ((↑) : Ω → E)) ≤ K_top :=
      (le_add_right le_rfl).trans ((le_add_right le_rfl).trans h_ms)
    have h3_mul : ENNReal.ofReal β *
        μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω (u k)) ≤ K_top :=
      le_add_self.trans h_ms
    have hβ_ne0 : ENNReal.ofReal β ≠ 0 := (ENNReal.ofReal_pos.mpr hβ).ne'
    have h3 : μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω (u k)) ≤
        K_top / ENNReal.ofReal β :=
      (ENNReal.le_div_iff_mul_le (Or.inl hβ_ne0) (Or.inl ENNReal.ofReal_ne_top)).mpr
        (by rwa [mul_comm])
    have hdiv_eq : K_top / ENNReal.ofReal β = ENNReal.ofReal (K_top.toReal / β) := by
      rw [ENNReal.ofReal_div_of_pos hβ, ENNReal.ofReal_toReal hK_fin]
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg hβ.le),
      ENNReal.ofReal_toReal hK_fin, ← hdiv_eq]
    exact add_le_add h1 h3
  have hθ_super : Tendsto (fun t : ℝ ↦ t ^ 2 / t) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (max b 1)] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right b 1 |>.trans ht)
    rw [sq, mul_div_cancel_right₀ t ht_pos.ne']
    exact (le_max_left b 1).trans ht
  obtain ⟨φ, u₀, hφ, hu₀_sbv, hu₀_linf, hL1, hgrad_lsc, hjump_lsc⟩ :=
    ambrosio_sbv_compactness hdim Ω hΩb (θ := fun t : ℝ ↦ t ^ 2) (by norm_num)
      ((even_two : Even 2).convexOn_pow.subset (Set.subset_univ _) (convex_Ici 0))
      (fun a ha b _ hab ↦ pow_le_pow_left₀ ha hab 2)
      hθ_super hu_sbv hM hC_nonneg hu_linf hu_energy
  have hu_meas : ∀ j : ℕ, AEStronglyMeasurable (u (φ j)) μΩ :=
    fun j ↦ (hu_sbv (φ j)).memBV.integrableOn.aestronglyMeasurable
  have hu₀_meas : AEStronglyMeasurable u₀ μΩ := hu₀_sbv.memBV.integrableOn.aestronglyMeasurable
  have h_in_meas : TendstoInMeasure μΩ (fun j ↦ u (φ j)) atTop u₀ := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hmarkov : ∀ j : ℕ,
        μΩ {x | ε ≤ ‖u (φ j) x - u₀ x‖} ≤
          (∫⁻ x, ‖u (φ j) x - u₀ x‖ₑ ∂μΩ) / ENNReal.ofReal ε := fun j ↦ by
      have hsub : {x | ε ≤ ‖u (φ j) x - u₀ x‖} ⊆
          {x | ENNReal.ofReal ε ≤ ‖u (φ j) x - u₀ x‖ₑ} := fun x hx ↦ by
        change ENNReal.ofReal ε ≤ ‖u (φ j) x - u₀ x‖ₑ
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hx
      exact (measure_mono hsub).trans (meas_ge_le_lintegral_div
        ((hu_meas j).sub hu₀_meas).eNorm (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top)
    have hdiv0 : Tendsto
        (fun j : ℕ ↦ (∫⁻ x, ‖u (φ j) x - u₀ x‖ₑ ∂μΩ) / ENNReal.ofReal ε) atTop (𝓝 0) := by
      simpa [ENNReal.zero_div] using ENNReal.Tendsto.div_const hL1
        (Or.inr (ENNReal.ofReal_pos.mpr hε).ne')
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv0
      (fun _ ↦ bot_le) hmarkov
  obtain ⟨ψ, hψ, hae_conv⟩ := h_in_meas.exists_seq_tendsto_ae
  have hfid_lsc : (∫⁻ x in (Ω : Set E), ENNReal.ofReal ((u₀ x - g x) ^ 2) ∂volume) ≤
      liminf (fun m ↦ ∫⁻ x in (Ω : Set E),
        ENNReal.ofReal ((u (φ (ψ m)) x - g x) ^ 2) ∂volume) atTop := by
    have hmeas_m : ∀ m : ℕ, AEMeasurable (fun x ↦ ENNReal.ofReal ((u (φ (ψ m)) x - g x) ^ 2)) μΩ :=
      fun m ↦ (((hu_meas (ψ m)).aemeasurable.sub hg_meas).pow_const 2).ennreal_ofReal
    have hae_lim : ∀ᵐ x ∂μΩ,
        ENNReal.ofReal ((u₀ x - g x) ^ 2) ≤
          liminf (fun m ↦ ENNReal.ofReal ((u (φ (ψ m)) x - g x) ^ 2)) atTop := by
      filter_upwards [hae_conv] with x hx
      have hcont : Continuous (fun r : ℝ ↦ ENNReal.ofReal ((r - g x) ^ 2)) :=
        ENNReal.continuous_ofReal.comp ((continuous_id.sub continuous_const).pow 2)
      exact ((hcont.tendsto (u₀ x)).comp hx).liminf_eq.ge
    exact (lintegral_mono_ae hae_lim).trans (lintegral_liminf_le' hmeas_m)
  have hsub_grad : liminf (fun j ↦ ∫⁻ x : Ω, ENNReal.ofReal
        (‖TauCeti.acDerivativeDensity volume Ω (u (φ j)) (volume.comap ((↑) : Ω → E)) x‖ ^ 2)
        ∂volume.comap ((↑) : Ω → E)) atTop ≤
      liminf (fun m ↦ ∫⁻ x : Ω, ENNReal.ofReal
        (‖TauCeti.acDerivativeDensity volume Ω (u (φ (ψ m))) (volume.comap ((↑) : Ω → E)) x‖ ^ 2)
        ∂volume.comap ((↑) : Ω → E)) atTop :=
    Filter.liminf_le_liminf_of_le hψ.tendsto_atTop
  have hsub_jump : liminf (fun j ↦
        μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω (u (φ j)))) atTop ≤
      liminf (fun m ↦
        μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω (u (φ (ψ m))))) atTop :=
    Filter.liminf_le_liminf_of_le hψ.tendsto_atTop
  have hlim_I₀ : Tendsto (fun m : ℕ ↦ I₀ + (((φ (ψ m) : ℕ) : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 I₀) := by
    have hinv : Tendsto (fun n : ℕ ↦ (((n : ℝ≥0∞) + 1)⁻¹)) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hε.ne'
      filter_upwards [eventually_ge_atTop N] with n hn
      calc ((n : ℝ≥0∞) + 1)⁻¹ ≤ (N : ℝ≥0∞)⁻¹ :=
            ENNReal.inv_le_inv.mpr ((Nat.cast_le.mpr hn).trans le_self_add)
        _ ≤ ε := hN.le
    simpa using tendsto_const_nhds.add (hinv.comp (hφ.comp hψ).tendsto_atTop)
  have hu₀_le_I₀ : sbvMumfordShahEnergy α β g Ω u₀ ≤ I₀ := by
    rw [sbvMumfordShahEnergy_of_memSBV hu₀_sbv]
    have hmul_fid : ENNReal.ofReal α *
          (∫⁻ x in (Ω : Set E), ENNReal.ofReal ((u₀ x - g x) ^ 2) ∂volume) ≤
        liminf (fun m ↦ ENNReal.ofReal α *
          ∫⁻ x in (Ω : Set E), ENNReal.ofReal ((u (φ (ψ m)) x - g x) ^ 2) ∂volume) atTop :=
      (mul_le_mul_of_nonneg_left hfid_lsc bot_le).trans
        (const_mul_liminf_le ENNReal.ofReal_ne_top _)
    have hmul_jump : ENNReal.ofReal β *
          μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω u₀) ≤
        liminf (fun m ↦ ENNReal.ofReal β *
          μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω (u (φ (ψ m))))) atTop :=
      (mul_le_mul_of_nonneg_left (hjump_lsc.trans hsub_jump) bot_le).trans
        (const_mul_liminf_le ENNReal.ofReal_ne_top _)
    let G_seq : ℕ → ℝ≥0∞ := fun m ↦ ∫⁻ x : Ω, ENNReal.ofReal
      (‖TauCeti.acDerivativeDensity volume Ω (u (φ (ψ m))) (volume.comap ((↑) : Ω → E)) x‖ ^ 2)
      ∂volume.comap ((↑) : Ω → E)
    let F_seq : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal α *
      ∫⁻ x in (Ω : Set E), ENNReal.ofReal ((u (φ (ψ m)) x - g x) ^ 2) ∂volume
    let J_seq : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal β *
      μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω (u (φ (ψ m))))
    calc (∫⁻ x : Ω, ENNReal.ofReal
            (‖TauCeti.acDerivativeDensity volume Ω u₀ (volume.comap ((↑) : Ω → E)) x‖ ^ 2)
            ∂volume.comap ((↑) : Ω → E)) +
          ENNReal.ofReal α *
            (∫⁻ x in (Ω : Set E), ENNReal.ofReal ((u₀ x - g x) ^ 2) ∂volume) +
          ENNReal.ofReal β *
            μHE[Module.finrank ℝ E - 1] (bvApproxDiscontinuitySet Ω u₀)
        ≤ liminf G_seq atTop + liminf F_seq atTop + liminf J_seq atTop :=
          add_le_add (add_le_add (hgrad_lsc.trans hsub_grad) hmul_fid) hmul_jump
      _ ≤ liminf (fun m ↦ G_seq m + F_seq m) atTop + liminf J_seq atTop :=
          add_le_add (ENNReal.le_liminf_add G_seq F_seq) le_rfl
      _ ≤ liminf (fun m ↦ G_seq m + F_seq m + J_seq m) atTop :=
          ENNReal.le_liminf_add (fun m ↦ G_seq m + F_seq m) J_seq
      _ = liminf (fun m ↦ sbvMumfordShahEnergy α β g Ω (u (φ (ψ m)))) atTop := by
          congr 1; funext m
          exact (sbvMumfordShahEnergy_of_memSBV (hu_sbv (φ (ψ m)))).symm
      _ ≤ liminf (fun m ↦ I₀ + (((φ (ψ m) : ℕ) : ℝ≥0∞) + 1)⁻¹) atTop :=
          liminf_le_liminf (.of_forall fun m ↦ (hu_le (φ (ψ m))).le)
      _ = I₀ := hlim_I₀.liminf_eq
  exact ⟨u₀, hu₀_sbv, hu₀_linf, hu₀_le_I₀.trans_lt hI₀_lt_top,
    fun v ↦ hu₀_le_I₀.trans (iInf_le _ v)⟩

/-- **Combined Mumford–Shah Global Existence, Essential Jump Closedness, and Classical Off-Jump
Regularity**: on any bounded open domain `Ω : Opens E` (`1 ≤ finrank ℝ E`), for `0 < α, β` and
`|g| ≤ M` a.e. (`0 ≤ M`), there exists a global minimizer `u₀ ∈ SBV(Ω)` of
`sbvMumfordShahEnergy α β g Ω` with `|u₀| ≤ M` a.e., `ℋ^{d-1}((closure S_{u₀} ∩ Ω) \ S_{u₀}) = 0`,
and a `C¹` representative on `Ω \ closure S_{u₀}`. -/
@[megatheorem_corollary]
theorem ambrosio_sbv_compactness_dcl
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hdim : 1 ≤ Module.finrank ℝ E)
    (Ω : Opens E) (hΩb : Bornology.IsBounded (Ω : Set E))
    {α β M : ℝ} (hα : 0 < α) (hβ : 0 < β) (hM : 0 ≤ M)
    {g : E → ℝ} (hg_meas : AEMeasurable g (volume.restrict (Ω : Set E)))
    (hg_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set E), |g x| ≤ M) :
    ∃ u₀ : E → ℝ,
      MemSBV Ω u₀ ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set E), |u₀ x| ≤ M) ∧
      sbvMumfordShahEnergy α β g Ω u₀ < ⊤ ∧
      (∀ v : E → ℝ, sbvMumfordShahEnergy α β g Ω u₀ ≤ sbvMumfordShahEnergy α β g Ω v) ∧
      μHE[Module.finrank ℝ E - 1]
        ((closure (bvApproxDiscontinuitySet Ω u₀) ∩ (Ω : Set E)) \
          bvApproxDiscontinuitySet Ω u₀) = 0 ∧
      ∃ u_reg : E → ℝ,
        (u_reg =ᵐ[volume.restrict (Ω : Set E)] u₀) ∧
        ContDiffOn ℝ 1 u_reg ((Ω : Set E) \ closure (bvApproxDiscontinuitySet Ω u₀)) := by
  obtain ⟨u₀, hu₀_sbv, hu₀_bdd, hu₀_fin, hu₀_min⟩ :=
    mumford_shah_existence_from_sbv hdim Ω hΩb hα hβ hM hg_meas hg_bdd
  obtain ⟨hclosed, u_reg, hreg_ae, hreg_c1⟩ :=
    de_giorgi_carriero_leaci_mumford_shah_regularity hdim Ω hΩb hα hβ hM hg_meas hg_bdd
      hu₀_sbv hu₀_bdd hu₀_min
  exact ⟨u₀, hu₀_sbv, hu₀_bdd, hu₀_fin, hu₀_min, hclosed, u_reg, hreg_ae, hreg_c1⟩

end PillarsAndMumfordShahExistence

end PaperLib.MeasureTheory

end
