/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.VariableSobolev.Lebesgue
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Variable-Exponent Sobolev Spaces and Extension-Domain Approximation

For an open set `Ω ⊆ ℝⁿ` and an exponent function `q : ℝⁿ → ℝ`, a measurable function
`u : ℝⁿ → ℝ` belongs to the variable-exponent Sobolev space `W^{1, q(·)}(Ω)`
(`PaperLib.MeasureTheory.MemVarSobolev q Ω u`) when `u ∈ L^{q(·)}(Ω)` and there exists a weak
gradient `g : ℝⁿ → ℝⁿ` on `Ω` whose coordinate functions `x ↦ g x i` lie in `L^{q(·)}(Ω)`.

We establish the core structural properties of `W^{1, q(·)}(Ω)` and the constant-exponent
Sobolev tools underlying variable-exponent approximation and fractional embedding theory:
* Equivalence between coordinatewise `L^{q(·)}(Ω)` membership of the weak gradient and
  `L^{q(·)}(Ω)` membership of its Euclidean norm `x ↦ ‖g x‖` under essential exponent bounds
  `1 ≤ qMin ≤ q(x) ≤ qMax` almost everywhere
  (`PaperLib.MeasureTheory.memVarSobolev_iff_norm_gradient`), together with vector-space closure
  (`PaperLib.MeasureTheory.memVarSobolev_zero`, `PaperLib.MeasureTheory.memVarSobolev_neg`,
  `PaperLib.MeasureTheory.memVarSobolev_add`, `PaperLib.MeasureTheory.memVarSobolev_sub`,
  `PaperLib.MeasureTheory.memVarSobolev_smul`).
* Identification of the constant-exponent case `q ≡ r ≥ 1` with
  `TauCeti.W1p volume Ω (ENNReal.ofReal r)`
  (`PaperLib.MeasureTheory.memVarSobolev_const_iff_exists_w1p`).
* Bounded linear extension domains `PaperLib.MeasureTheory.IsW1pExtensionDomain Ω p` from
  `W^{1,p}(Ω)` to `W^{1,p}(ℝⁿ)`, including `Ω = ⊤`
  (`PaperLib.MeasureTheory.isW1pExtensionDomain_top`).
* The quantitative constant-exponent fractional Gagliardo integral bound on `W^{1,r}(ℝⁿ)`
  (`PaperLib.MeasureTheory.lintegral_fracDiff_rpow_le_of_w1p`), obtained via translation change of
  variables, splitting `‖h‖ < 1` and `‖h‖ ≥ 1`, and polar integration over spheres.
* Simultaneous approximation in `W^{1, p_-}(Ω) ∩ W^{1, p_+}(Ω)` by restrictions of smooth
  compactly supported test functions on `ℝⁿ` whenever `Ω` is both a `W^{1, p_-}` and a
  `W^{1, p_+}` extension domain
  (`PaperLib.MeasureTheory.exists_tendsto_ofTestFunctionₗ_of_isW1pExtensionDomain`).

## Main declarations

* `PaperLib.MeasureTheory.MemVarSobolev`, `PaperLib.MeasureTheory.memVarSobolev_iff`,
  `PaperLib.MeasureTheory.MemVarSobolev.memVarLebesgue_value`,
  `PaperLib.MeasureTheory.MemVarSobolev.exists_weakGradient`: membership in the variable-exponent
  Sobolev space `W^{1, q(·)}(Ω)` and basic projections.
* `PaperLib.MeasureTheory.memVarSobolev_iff_norm_gradient`,
  `PaperLib.MeasureTheory.MemVarSobolev.congr_ae`, `PaperLib.MeasureTheory.memVarSobolev_zero`,
  `PaperLib.MeasureTheory.memVarSobolev_neg`, `PaperLib.MeasureTheory.memVarSobolev_add`,
  `PaperLib.MeasureTheory.memVarSobolev_sub`, `PaperLib.MeasureTheory.memVarSobolev_smul`:
  Euclidean gradient norm characterization, congruence invariance, and real vector-space
  structure.
* `PaperLib.MeasureTheory.memVarSobolev_const_iff_exists_w1p`: identification with `TauCeti.W1p`
  for a constant exponent `r ≥ 1`.
* `PaperLib.MeasureTheory.IsW1pExtensionDomain`, `PaperLib.MeasureTheory.isW1pExtensionDomain_iff`,
  `PaperLib.MeasureTheory.isW1pExtensionDomain_top`,
  `PaperLib.MeasureTheory.isW1pExtensionDomain_bot`: bounded linear `W^{1,p}` extension domains.
* `PaperLib.MeasureTheory.lintegral_fracDiff_rpow_le_of_w1p`: fractional Gagliardo double-integral
  inequality on `W^{1,r}(ℝⁿ)` for `1 < r` and `0 < s < 1`.
* `PaperLib.MeasureTheory.exists_tendsto_ofTestFunctionₗ_of_isW1pExtensionDomain`: simultaneous
  smooth approximation of functions in `W^{1, p_-}(Ω) ∩ W^{1, p_+}(Ω)` on extension domains.

## References

* L. Diening, P. Harjulehto, P. Hästö, M. Růžička, *Lebesgue and Sobolev Spaces with Variable
  Exponents*, Lecture Notes in Mathematics 2017, Springer, 2011.
* E. Di Nezza, G. Palatucci, E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*,
  Bulletin des Sciences Mathématiques 136 (2012), 521–573.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

namespace PaperLib.MeasureTheory

section VariableSobolevSpace

/-- Membership in the first-order variable-exponent Sobolev space `W^{1, q(·)}(Ω)` on an open
subset `Ω ⊆ ℝⁿ`: `u` belongs to `L^{q(·)}(Ω)` and possesses a weak gradient `g : ℝⁿ → ℝⁿ` on `Ω`
whose coordinate functions `x ↦ g x i` all belong to `L^{q(·)}(Ω)`. -/
def MemVarSobolev {n : ℕ} (q : EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemVarLebesgue q u (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x)) ∧
        ∀ i : Fin n,
          MemVarLebesgue q (fun x ↦ g x i)
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))

/-- Definitional characterization of `PaperLib.MeasureTheory.MemVarSobolev`. -/
@[grind =]
theorem memVarSobolev_iff {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemVarSobolev q Ω u ↔
      MemVarLebesgue q u (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
        ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x)) ∧
            ∀ i : Fin n,
              MemVarLebesgue q (fun x ↦ g x i)
                (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  rfl

/-- Every function in `W^{1, q(·)}(Ω)` belongs to `L^{q(·)}(Ω)`. -/
theorem MemVarSobolev.memVarLebesgue_value {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemVarSobolev q Ω u) :
    MemVarLebesgue q u (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  hu.1

/-- Every function in `W^{1, q(·)}(Ω)` admits a weak gradient with coordinates in `L^{q(·)}(Ω)`. -/
theorem MemVarSobolev.exists_weakGradient {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemVarSobolev q Ω u) :
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x)) ∧
        ∀ i : Fin n,
          MemVarLebesgue q (fun x ↦ g x i)
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  hu.2

private lemma aestronglyMeasurable_of_hasWeakFDerivOn_innerSL {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hweak : TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x))) :
    AEStronglyMeasurable g
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hloc := hweak.locallyIntegrableOn_deriv.aestronglyMeasurable
  have heq : g = fun x ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (innerSL ℝ (g x)) := by
    funext x
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm_apply_apply (g x)).symm
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous
    |>.comp_aestronglyMeasurable hloc

private lemma norm_euclideanSpace_le_sum_abs {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ ∑ i : Fin n, |v i| := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hv : v = ∑ i : Fin n, b.repr v i • b i := (b.sum_repr v).symm
  calc ‖v‖ = ‖∑ i : Fin n, b.repr v i • b i‖ := by rw [← hv]
    _ ≤ ∑ i : Fin n, ‖b.repr v i • b i‖ := norm_sum_le _ _
    _ = ∑ i : Fin n, |v i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, b.orthonormal.norm_eq_one i, mul_one,
          EuclideanSpace.basisFun_repr]

private lemma memVarLebesgue_sum_abs_of_coord {n : ℕ}
    {q : EuclideanSpace ℝ (Fin n) → ℝ} {qMin qMax : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hq : HasEssentialExponentBounds q qMin qMax μ)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ∀ i : Fin n, MemVarLebesgue q (fun x ↦ g x i) μ) :
    MemVarLebesgue q (fun x ↦ ∑ i : Fin n, |g x i|) μ := by
  have hcoord_abs : ∀ i : Fin n, MemVarLebesgue q (fun x ↦ |g x i|) μ := fun i ↦
    memVarLebesgue_of_norm_le_ae hq (hg i).aestronglyMeasurable.norm (hg i)
      (Eventually.of_forall fun _ ↦ by simp)
  suffices hfin : ∀ s : Finset (Fin n),
      MemVarLebesgue q (fun x ↦ ∑ i ∈ s, |g x i|) μ from hfin Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
      exact memVarLebesgue_zero hq
  | @insert a s ha ih =>
      have hsum : (fun x ↦ ∑ i ∈ insert a s, |g x i|) =
          (fun x ↦ |g x a|) + (fun x ↦ ∑ i ∈ s, |g x i|) := by
        ext x
        simp [Finset.sum_insert ha]
      rw [hsum]
      exact memVarLebesgue_add hq (hcoord_abs a) ih

/-- **Euclidean norm characterization of `W^{1, q(·)}(Ω)`**: under essential exponent bounds
`1 ≤ qMin ≤ q(x) ≤ qMax` almost everywhere on `Ω`, `u` lies in `W^{1, q(·)}(Ω)` if and only if
`u ∈ L^{q(·)}(Ω)` and `u` admits a weak gradient `g : ℝⁿ → ℝⁿ` whose Euclidean norm
`x ↦ ‖g x‖` belongs to `L^{q(·)}(Ω)`. -/
theorem memVarSobolev_iff_norm_gradient {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ}
    {qMin qMax : ℝ} {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hq : HasEssentialExponentBounds q qMin qMax
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemVarSobolev q Ω u ↔
      MemVarLebesgue q u (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
        ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          TauCeti.HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x)) ∧
            MemVarLebesgue q (fun x ↦ ‖g x‖)
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  refine ⟨fun ⟨hu, g, hweak, hg⟩ ↦ ⟨hu, g, hweak, ?_⟩,
    fun ⟨hu, g, hweak, hgnorm⟩ ↦ ⟨hu, g, hweak, fun i ↦ ?_⟩⟩
  · have hg_meas := aestronglyMeasurable_of_hasWeakFDerivOn_innerSL hweak
    exact memVarLebesgue_of_norm_le_ae hq hg_meas.norm (memVarLebesgue_sum_abs_of_coord hq hg)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
        exact norm_euclideanSpace_le_sum_abs (g x))
  · have hg_meas := aestronglyMeasurable_of_hasWeakFDerivOn_innerSL hweak
    have hi_meas : AEStronglyMeasurable (fun x ↦ g x i)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp_aestronglyMeasurable hg_meas
    refine memVarLebesgue_of_norm_le_ae hq hi_meas hgnorm (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact PiLp.norm_apply_le (g x) i

/-- Almost-everywhere congruence invariance of `PaperLib.MeasureTheory.MemVarSobolev` on `Ω`. -/
theorem MemVarSobolev.congr_ae {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemVarSobolev q Ω u)
    (huv : u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] v) :
    MemVarSobolev q Ω v := by
  obtain ⟨hu_leb, g, hweak, hg⟩ := hu
  exact ⟨hu_leb.congr_ae huv, g, hweak.congr_ae huv, hg⟩

/-- The zero function belongs to `W^{1, q(·)}(Ω)` under essential exponent bounds. -/
theorem memVarSobolev_zero {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ} {qMin qMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hq : HasEssentialExponentBounds q qMin qMax
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    MemVarSobolev q Ω 0 := by
  refine ⟨memVarLebesgue_zero hq, 0, ?_, fun _ ↦ memVarLebesgue_zero hq⟩
  have h0 : (fun x : EuclideanSpace ℝ (Fin n) ↦
      innerSL ℝ ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)) = 0 := by
    ext x v
    simp
  rw [h0]
  exact TauCeti.hasWeakFDerivOn_zero

/-- Closure of `W^{1, q(·)}(Ω)` under negation. -/
theorem memVarSobolev_neg {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemVarSobolev q Ω u) :
    MemVarSobolev q Ω (-u) := by
  obtain ⟨hu_leb, g, hweak, hg⟩ := hu
  refine ⟨memVarLebesgue_neg hu_leb, -g, ?_, fun i ↦ memVarLebesgue_neg (hg i)⟩
  have hneg : (fun x ↦ innerSL ℝ ((-g) x)) = -(fun x ↦ innerSL ℝ (g x)) := by
    ext x v
    simp
  rw [hneg]
  exact hweak.neg

/-- Closure of `W^{1, q(·)}(Ω)` under addition. -/
theorem memVarSobolev_add {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ} {qMin qMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hq : HasEssentialExponentBounds q qMin qMax
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemVarSobolev q Ω u) (hv : MemVarSobolev q Ω v) :
    MemVarSobolev q Ω (u + v) := by
  obtain ⟨hu_leb, g₁, hw₁, hg₁⟩ := hu
  obtain ⟨hv_leb, g₂, hw₂, hg₂⟩ := hv
  refine ⟨memVarLebesgue_add hq hu_leb hv_leb, g₁ + g₂, ?_,
    fun i ↦ memVarLebesgue_add hq (hg₁ i) (hg₂ i)⟩
  have hsum : (fun x ↦ innerSL ℝ ((g₁ + g₂) x)) =
      (fun x ↦ innerSL ℝ (g₁ x)) + (fun x ↦ innerSL ℝ (g₂ x)) := by
    ext x w
    simp
  rw [hsum]
  exact hw₁.add hw₂

/-- Closure of `W^{1, q(·)}(Ω)` under subtraction. -/
theorem memVarSobolev_sub {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ} {qMin qMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hq : HasEssentialExponentBounds q qMin qMax
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemVarSobolev q Ω u) (hv : MemVarSobolev q Ω v) :
    MemVarSobolev q Ω (u - v) := by
  simpa [sub_eq_add_neg] using memVarSobolev_add hq hu (memVarSobolev_neg hv)

/-- Closure of `W^{1, q(·)}(Ω)` under real scalar multiplication. -/
theorem memVarSobolev_smul {n : ℕ} {q : EuclideanSpace ℝ (Fin n) → ℝ} {qMin qMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hq : HasEssentialExponentBounds q qMin qMax
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemVarSobolev q Ω u) :
    MemVarSobolev q Ω (fun x ↦ c • u x) := by
  obtain ⟨hu_leb, g, hweak, hg⟩ := hu
  refine ⟨memVarLebesgue_smul hq c hu_leb, fun x ↦ c • g x, ?_,
    fun i ↦ memVarLebesgue_smul hq c (hg i)⟩
  have hsmul : (fun x ↦ innerSL ℝ (c • g x)) = c • (fun x ↦ innerSL ℝ (g x)) := by
    ext x w
    simp
  rw [hsmul]
  exact hweak.const_smul c

private lemma memVarLebesgue_const_iff_memLp {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure X} {r : ℝ} (hr : 1 ≤ r) {f : X → F} :
    MemVarLebesgue (fun _ ↦ r) f μ ↔ MemLp f (ENNReal.ofReal r) μ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hq := hasEssentialExponentBounds_const hr μ
  rw [memVarLebesgue_iff_modular_lt_top hq]
  constructor
  · rintro ⟨hf, hmod⟩
    rw [varLebesgueModular_const_eq_rpow_eLpNorm hr_pos hf] at hmod
    exact (ENNReal.rpow_lt_top_iff_of_pos hr_pos).1 hmod
  · intro hlp
    refine ⟨hlp.aestronglyMeasurable, ?_⟩
    rw [varLebesgueModular_const_eq_rpow_eLpNorm hr_pos hlp.aestronglyMeasurable]
    exact (ENNReal.rpow_lt_top_iff_of_pos hr_pos).2 hlp.eLpNorm_lt_top

/-- **Constant-exponent identification**: for `1 ≤ r`, a function `u : ℝⁿ → ℝ` lies in
`W^{1, q(·)}(Ω)` with constant exponent `q ≡ r` if and only if it agrees almost everywhere on `Ω`
with the underlying function of an element of `TauCeti.W1p volume Ω (ENNReal.ofReal r)`. -/
theorem memVarSobolev_const_iff_exists_w1p {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {r : ℝ} (hr : 1 ≤ r)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    have : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
    MemVarSobolev (fun _ ↦ r) Ω u ↔
      ∃ w : TauCeti.W1p volume Ω (ENNReal.ofReal r),
        TauCeti.W1p.value w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] u := by
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  have hq := hasEssentialExponentBounds_const hr
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
  rw [memVarSobolev_iff_norm_gradient hq]
  refine ⟨fun ⟨hu_var, g, hweak, hgnorm_var⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · have hu_lp : MemLp u (ENNReal.ofReal r)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      (memVarLebesgue_const_iff_memLp hr).1 hu_var
    have hD_meas := hweak.locallyIntegrableOn_deriv.aestronglyMeasurable
    have hD_var : MemVarLebesgue (fun _ ↦ r) (fun x ↦ innerSL ℝ (g x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      memVarLebesgue_of_norm_le_ae hq hD_meas hgnorm_var (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ by
          simpa using abs_real_inner_le_norm (g x) y)
    have hD_lp : MemLp (fun x ↦ innerSL ℝ (g x)) (ENNReal.ofReal r)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      (memVarLebesgue_const_iff_memLp hr).1 hD_var
    obtain ⟨w, hw_val, _⟩ :=
      TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu_lp hD_lp hweak
    exact ⟨w, hw_val⟩
  · have hu_lp : MemLp u (ENNReal.ofReal r)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      (Lp.memLp (TauCeti.W1p.value w)).ae_eq hw
    have hg_lp : MemLp (TauCeti.W1p.gradient w) (ENNReal.ofReal r)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      Lp.memLp (TauCeti.W1p.gradient w)
    have hgnorm_lp : MemLp (fun x ↦ ‖TauCeti.W1p.gradient w x‖) (ENNReal.ofReal r)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      hg_lp.norm
    exact ⟨(memVarLebesgue_const_iff_memLp hr).2 hu_lp, TauCeti.W1p.gradient w,
      (TauCeti.W1p.hasWeakFDerivOn w).congr_ae hw,
      (memVarLebesgue_const_iff_memLp hr).2 hgnorm_lp⟩

end VariableSobolevSpace

section ExtensionDomain

/-- An open set `Ω ⊆ ℝⁿ` is a `W^{1,p}`-extension domain if there exists a bounded linear
extension operator `T : W^{1,p}(Ω) →L[ℝ] W^{1,p}(ℝⁿ)` whose restriction back to `Ω` is the
identity. -/
def IsW1pExtensionDomain {n : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ T : TauCeti.W1p volume Ω p →L[ℝ] TauCeti.W1p volume ⊤ p,
    ∀ u : TauCeti.W1p volume Ω p, TauCeti.W1p.restrictL le_top (T u) = u

/-- Definitional characterization of `PaperLib.MeasureTheory.IsW1pExtensionDomain`. -/
@[grind =]
theorem isW1pExtensionDomain_iff {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    IsW1pExtensionDomain Ω p ↔
      ∃ T : TauCeti.W1p volume Ω p →L[ℝ] TauCeti.W1p volume ⊤ p,
        ∀ u : TauCeti.W1p volume Ω p, TauCeti.W1p.restrictL le_top (T u) = u := by
  rfl

/-- The whole space `ℝⁿ` (`⊤`) is a `W^{1,p}`-extension domain via the identity operator. -/
theorem isW1pExtensionDomain_top {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsW1pExtensionDomain (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) p :=
  ⟨ContinuousLinearMap.id ℝ _, fun u ↦ TauCeti.W1p.restrictL_self u⟩

/-- The empty open set `⊥` is a `W^{1,p}`-extension domain via the zero operator. -/
theorem isW1pExtensionDomain_bot {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsW1pExtensionDomain (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) p := by
  refine ⟨0, fun u ↦ TauCeti.W1p.ext_value (Lp.ext ?_)⟩
  filter_upwards [ae_iff.2 (by simp [TopologicalSpace.Opens.coe_bot])] with _ hfalse
  exact False.elim hfalse

end ExtensionDomain

section FractionalGagliardoBound

private lemma lintegral_ball_rpow_norm_eq {m : ℕ} {β : ℝ} (hβ : -1 < (m : ℝ) + β) :
    ∫⁻ h in Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        ENNReal.ofReal (‖h‖ ^ β) =
      ENNReal.ofReal (TauCeti.roundSphereVolume m / ((m : ℝ) + β + 1)) := by
  have hmeas : Measurable
      (fun h : EuclideanSpace ℝ (Fin (m + 1)) ↦ ENNReal.ofReal (‖h‖ ^ β)) :=
    ENNReal.measurable_ofReal.comp (measurable_norm.pow measurable_const)
  rw [TauCeti.setLIntegral_ball_eq_lintegral_Ioo_setLIntegral_sphere
    (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 hmeas]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
    finrank_euclideanSpace_fin
  have hdim_sub : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - 1 = m := by omega
  simp_rw [hdim_sub]
  have hsphere : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
        ENNReal.ofReal (‖y‖ ^ β) ∂μHE[m] =
      ENNReal.ofReal (TauCeti.roundSphereVolume m) * ENNReal.ofReal (ρ ^ ((m : ℝ) + β)) := by
    intro ρ ⟨hρ0, _⟩
    have hcongr : ∫⁻ y in Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
        ENNReal.ofReal (‖y‖ ^ β) ∂μHE[m] =
      ∫⁻ _ in Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
        ENNReal.ofReal (ρ ^ β) ∂μHE[m] :=
      setLIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
        rw [mem_sphere_zero_iff_norm.1 hy]
    rw [hcongr,
      TauCeti.setLIntegral_sphere_eq_mul_setLIntegral_sphere_zero_one m
        (0 : EuclideanSpace ℝ (Fin (m + 1))) hρ0,
      setLIntegral_const,
      TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume hdim,
      mul_left_comm,
      ← ENNReal.ofReal_pow hρ0.le,
      ← ENNReal.ofReal_mul (pow_nonneg hρ0.le _),
      ← ENNReal.ofReal_mul (TauCeti.roundSphereVolume_pos m).le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ0.le _)]
    congr 1
    rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hρ0]
    ring_nf
  rw [setLIntegral_congr_fun measurableSet_Ioo hsphere,
    lintegral_const_mul _ (by fun_prop),
    TauCeti.lintegral_ofReal_rpow_Ioo hβ zero_le_one,
    Real.one_rpow, ← ENNReal.ofReal_mul (TauCeti.roundSphereVolume_pos m).le]
  ring_nf

private lemma lintegral_compl_ball_rpow_norm_eq {m : ℕ} {β : ℝ} (hβ : (m : ℝ) + β < -1) :
    ∫⁻ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)ᶜ,
        ENNReal.ofReal (‖h‖ ^ β) =
      ENNReal.ofReal (TauCeti.roundSphereVolume m / (-((m : ℝ) + β + 1))) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let F : E → ℝ≥0∞ := (Metric.ball (0 : E) 1)ᶜ.indicator fun h ↦ ENNReal.ofReal (‖h‖ ^ β)
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp (measurable_norm.pow measurable_const)).indicator
      measurableSet_ball.compl
  have hdim : Module.finrank ℝ E = m + 1 := finrank_euclideanSpace_fin
  have hdim_sub : Module.finrank ℝ E - 1 = m := by omega
  rw [← lintegral_indicator measurableSet_ball.compl,
    TauCeti.lintegral_eq_lintegral_Ioi_setLIntegral_sphere (0 : E) hF_meas]
  simp_rw [hdim_sub]
  have hsplit : ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ y in Metric.sphere (0 : E) ρ, F y ∂μHE[m] =
      ∫⁻ ρ in Set.Ioi (1 : ℝ),
        ENNReal.ofReal (TauCeti.roundSphereVolume m) * ENNReal.ofReal (ρ ^ ((m : ℝ) + β)) := by
    have hIoi_eq : ∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ y in Metric.sphere (0 : E) ρ, F y ∂μHE[m] =
        ∫⁻ ρ in Set.Ioi (0 : ℝ),
          (Set.Ioi (1 : ℝ)).indicator
            (fun ρ ↦ ENNReal.ofReal (TauCeti.roundSphereVolume m) *
              ENNReal.ofReal (ρ ^ ((m : ℝ) + β))) ρ := by
      have hae : ∀ᵐ ρ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
          ∫⁻ y in Metric.sphere (0 : E) ρ, F y ∂μHE[m] =
            (Set.Ioi (1 : ℝ)).indicator
              (fun ρ ↦ ENNReal.ofReal (TauCeti.roundSphereVolume m) *
                ENNReal.ofReal (ρ ^ ((m : ℝ) + β))) ρ := by
        have hne1 : ∀ᵐ ρ : ℝ, ρ ≠ 1 := ae_iff.2 (by simp)
        filter_upwards [ae_restrict_mem measurableSet_Ioi,
          hne1.filter_mono (ae_mono Measure.restrict_le_self)] with ρ hρ0 hρ1
        rcases lt_trichotomy ρ 1 with hlt | rfl | hgt
        · rw [indicator_of_notMem (not_lt.2 hlt.le)]
          refine (setLIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_).trans
            lintegral_zero
          have hym : y ∈ Metric.ball (0 : E) 1 := by
            rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hy]
            exact hlt
          simp [F, hym]
        · exact absurd rfl hρ1
        · rw [indicator_of_mem hgt]
          have hcongr : ∫⁻ y in Metric.sphere (0 : E) ρ, F y ∂μHE[m] =
              ∫⁻ _ in Metric.sphere (0 : E) ρ, ENNReal.ofReal (ρ ^ β) ∂μHE[m] :=
            setLIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
              have hy_norm : ‖y‖ = ρ := mem_sphere_zero_iff_norm.1 hy
              have hy_not : y ∉ Metric.ball (0 : E) 1 := by
                rw [mem_ball_zero_iff, hy_norm]
                exact not_lt.2 hgt.le
              simp [F, hy_not, hy_norm]
          rw [hcongr,
            TauCeti.setLIntegral_sphere_eq_mul_setLIntegral_sphere_zero_one m (0 : E) hρ0,
            setLIntegral_const,
            TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume hdim,
            mul_left_comm,
            ← ENNReal.ofReal_pow hρ0.le,
            ← ENNReal.ofReal_mul (pow_nonneg hρ0.le _),
            ← ENNReal.ofReal_mul (TauCeti.roundSphereVolume_pos m).le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ0.le _)]
          congr 1
          rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hρ0]
          ring_nf
      exact setLIntegral_congr_fun_ae measurableSet_Ioi
        ((ae_restrict_iff' measurableSet_Ioi).1 hae)
    rw [hIoi_eq, lintegral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      Set.Ioi_inter_Ioi, max_eq_left zero_le_one]
  rw [hsplit,
    lintegral_const_mul _ (by fun_prop),
    TauCeti.lintegral_ofReal_rpow_Ioi_of_lt hβ zero_lt_one,
    Real.one_rpow, ← ENNReal.ofReal_mul (TauCeti.roundSphereVolume_pos m).le]
  have halg : TauCeti.roundSphereVolume m * (-1 / ((m : ℝ) + β + 1)) =
      TauCeti.roundSphereVolume m / (-((m : ℝ) + β + 1)) := by
    field_simp [(by linarith : (m : ℝ) + β + 1 ≠ 0)]
  rw [halg]

private lemma eLpNorm_value_comp_add_sub_rpow_le_ball {n : ℕ} {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)]
    (w : TauCeti.W1p volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
      (ENNReal.ofReal r))
    (h : EuclideanSpace ℝ (Fin n)) :
    eLpNorm (fun x ↦ TauCeti.W1p.value w (x + h) - TauCeti.W1p.value w x)
        (ENNReal.ofReal r) volume ^ r ≤
      ENNReal.ofReal (‖h‖ ^ r) * ENNReal.ofReal (‖TauCeti.W1p.gradient w‖ ^ r) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hstep1 := TauCeti.W1p.eLpNorm_value_comp_add_sub_le_of_top
    (ENNReal.ofReal_ne_top : ENNReal.ofReal r ≠ ∞) w h
    (K := Set.univ) (T := Set.univ) MeasurableSet.univ
    (fun _ _ _ _ ↦ mem_univ _)
  rw [Measure.restrict_univ] at hstep1
  have hg_meas : AEStronglyMeasurable (TauCeti.W1p.gradient w) volume := by
    simpa [TopologicalSpace.Opens.coe_top] using Lp.aestronglyMeasurable (TauCeti.W1p.gradient w)
  have hinner : eLpNorm (fun x ↦ ⟪h, TauCeti.W1p.gradient w x⟫_ℝ) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal ‖h‖ * eLpNorm (TauCeti.W1p.gradient w) (ENNReal.ofReal r) volume := by
    have hsmul : eLpNorm (fun x ↦ ‖h‖ * ‖TauCeti.W1p.gradient w x‖) (ENNReal.ofReal r) volume =
        ENNReal.ofReal ‖h‖ * eLpNorm (TauCeti.W1p.gradient w) (ENNReal.ofReal r) volume := by
      have h1 : (fun x ↦ ‖h‖ * ‖TauCeti.W1p.gradient w x‖) =
          ‖h‖ • (fun x ↦ ‖TauCeti.W1p.gradient w x‖) := rfl
      rw [h1, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _),
        eLpNorm_norm]
      exact hg_meas
    rw [← hsmul]
    have hmeas_inner : AEStronglyMeasurable
        (fun x ↦ ⟪h, TauCeti.W1p.gradient w x⟫_ℝ) volume :=
      (continuous_const.inner continuous_id).comp_aestronglyMeasurable hg_meas
    exact eLpNorm_mono_real hmeas_inner
      fun x ↦ abs_real_inner_le_norm h (TauCeti.W1p.gradient w x)
  have hcomb : eLpNorm (fun x ↦ TauCeti.W1p.value w (x + h) - TauCeti.W1p.value w x)
      (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal ‖h‖ * eLpNorm (TauCeti.W1p.gradient w) (ENNReal.ofReal r) volume :=
    hstep1.trans hinner
  have hgrad_norm : eLpNorm (TauCeti.W1p.gradient w) (ENNReal.ofReal r) volume =
      ENNReal.ofReal ‖TauCeti.W1p.gradient w‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne]
    simp
  calc eLpNorm (fun x ↦ TauCeti.W1p.value w (x + h) - TauCeti.W1p.value w x)
          (ENNReal.ofReal r) volume ^ r
      ≤ (ENNReal.ofReal ‖h‖ * ENNReal.ofReal ‖TauCeti.W1p.gradient w‖) ^ r := by
          rw [← hgrad_norm]
          exact ENNReal.rpow_le_rpow hcomb hr0.le
    _ = ENNReal.ofReal ‖h‖ ^ r * ENNReal.ofReal ‖TauCeti.W1p.gradient w‖ ^ r :=
          ENNReal.mul_rpow_of_nonneg _ _ hr0.le
    _ = ENNReal.ofReal (‖h‖ ^ r) * ENNReal.ofReal (‖TauCeti.W1p.gradient w‖ ^ r) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]

private lemma eLpNorm_value_comp_add_sub_rpow_le_compl {n : ℕ} {r : ℝ} (hr : 1 < r)
    [Fact (1 ≤ ENNReal.ofReal r)]
    (w : TauCeti.W1p volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
      (ENNReal.ofReal r))
    (h : EuclideanSpace ℝ (Fin n)) :
    eLpNorm (fun x ↦ TauCeti.W1p.value w (x + h) - TauCeti.W1p.value w x)
        (ENNReal.ofReal r) volume ^ r ≤
      ENNReal.ofReal (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h1 : 1 ≤ ENNReal.ofReal r := Fact.out
  have htop : (volume.restrict
      ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n)))) = volume := by
    simp
  have haesm : AEStronglyMeasurable (TauCeti.W1p.value w) volume := by
    simpa [htop] using Lp.aestronglyMeasurable (TauCeti.W1p.value w)
  have hshift : eLpNorm (fun x ↦ TauCeti.W1p.value w (x + h)) (ENNReal.ofReal r) volume =
      eLpNorm (TauCeti.W1p.value w) (ENNReal.ofReal r) volume :=
    MeasureTheory.eLpNorm_comp_measurePreserving haesm (measurePreserving_add_right volume h)
  have htri : eLpNorm (fun x ↦ TauCeti.W1p.value w (x + h) - TauCeti.W1p.value w x)
      (ENNReal.ofReal r) volume ≤
      2 * eLpNorm (TauCeti.W1p.value w) (ENNReal.ofReal r) volume := by
    have hsub_fn : (fun x ↦ TauCeti.W1p.value w (x + h) - TauCeti.W1p.value w x) =
        (fun x ↦ TauCeti.W1p.value w (x + h)) - (fun x ↦ TauCeti.W1p.value w x) := rfl
    rw [hsub_fn]
    calc eLpNorm ((fun x ↦ TauCeti.W1p.value w (x + h)) - (fun x ↦ TauCeti.W1p.value w x))
            (ENNReal.ofReal r) volume
        ≤ eLpNorm (fun x ↦ TauCeti.W1p.value w (x + h)) (ENNReal.ofReal r) volume +
            eLpNorm (fun x ↦ TauCeti.W1p.value w x) (ENNReal.ofReal r) volume :=
          eLpNorm_sub_le (hp := h1)
      _ = 2 * eLpNorm (TauCeti.W1p.value w) (ENNReal.ofReal r) volume := by
          rw [hshift, two_mul]
  have hval_norm : eLpNorm (TauCeti.W1p.value w) (ENNReal.ofReal r) volume =
      ENNReal.ofReal ‖TauCeti.W1p.value w‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne]
    simp
  have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat (n := 2)).symm
  calc eLpNorm (fun x ↦ TauCeti.W1p.value w (x + h) - TauCeti.W1p.value w x)
          (ENNReal.ofReal r) volume ^ r
      ≤ (2 * ENNReal.ofReal ‖TauCeti.W1p.value w‖) ^ r := by
          rw [← hval_norm]
          exact ENNReal.rpow_le_rpow htri hr0.le
    _ = (2 : ℝ≥0∞) ^ r * ENNReal.ofReal ‖TauCeti.W1p.value w‖ ^ r :=
          ENNReal.mul_rpow_of_nonneg _ _ hr0.le
    _ = ENNReal.ofReal (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r) := by
          simp only [htwo, ENNReal.ofReal_rpow_of_nonneg zero_le_two hr0.le,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]

/-- **Constant-exponent fractional Gagliardo integral bound on `W^{1,r}(ℝⁿ)`**: for `1 < r` and
`0 < s < 1`, every `w ∈ W^{1,r}(ℝⁿ)` satisfies
`s (1 - s) ∬_{ℝⁿ × ℝⁿ} |w(x) - w(y)|^r / ‖x - y‖^{n + s r} dx dy ≤`
`(|S^{n-1}| / r) (‖∇w‖_{L^r}^r + 2^r ‖w‖_{L^r}^r)`. -/
theorem lintegral_fracDiff_rpow_le_of_w1p {n : ℕ} {r s : ℝ}
    (hr : 1 < r) (hs₀ : 0 < s) (hs₁ : s < 1) [Fact (1 ≤ ENNReal.ofReal r)]
    (w : TauCeti.W1p volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
      (ENNReal.ofReal r)) :
    ENNReal.ofReal (s * (1 - s)) *
        ∫⁻ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal
            (|TauCeti.W1p.value w z.1 - TauCeti.W1p.value w z.2| ^ r /
              ‖z.1 - z.2‖ ^ ((n : ℝ) + s * r))
          ∂(volume.prod volume) ≤
      ENNReal.ofReal
        (TauCeti.roundSphereVolume (n - 1) / r *
          (‖TauCeti.W1p.gradient w‖ ^ r + 2 ^ r * ‖TauCeti.W1p.value w‖ ^ r)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs_sub : 0 < 1 - s := sub_pos.2 hs₁
  rcases n with _ | m
  · have hzero : ∀ z : EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0),
        ENNReal.ofReal (|TauCeti.W1p.value w z.1 - TauCeti.W1p.value w z.2| ^ r /
          ‖z.1 - z.2‖ ^ (((0 : ℕ) : ℝ) + s * r)) = 0 := fun z ↦ by
      rw [Subsingleton.elim z.1 z.2, sub_self, abs_zero, Real.zero_rpow hr0.ne', zero_div,
        ENNReal.ofReal_zero]
    simp_rw [hzero]
    rw [lintegral_zero, mul_zero]
    exact zero_le
  · let E := EuclideanSpace ℝ (Fin (m + 1))
    let u : E → ℝ := TauCeti.W1p.value w
    let α : ℝ := ((m + 1 : ℕ) : ℝ) + s * r
    have hu_meas : Measurable u := (Lp.stronglyMeasurable _).measurable
    have hprod :
        ∫⁻ z : E × E, ENNReal.ofReal (|u z.1 - u z.2| ^ r / ‖z.1 - z.2‖ ^ α)
          ∂(volume.prod volume) =
        ∫⁻ h : E,
          ENNReal.ofReal ((‖h‖ ^ α)⁻¹) *
            eLpNorm (fun x ↦ u (x + h) - u x) (ENNReal.ofReal r) volume ^ r := by
      have hmeas_xy : Measurable (fun p : E × E ↦
          ENNReal.ofReal (|u p.1 - u p.2| ^ r / ‖p.1 - p.2‖ ^ α)) := by
        fun_prop
      have hmeas_xh : Measurable (fun p : E × E ↦
          ENNReal.ofReal (|u (p.1 + p.2) - u p.1| ^ r / ‖p.2‖ ^ α)) := by
        fun_prop
      rw [lintegral_prod _ hmeas_xy.aemeasurable]
      have hshift_x : ∀ x : E,
          ∫⁻ y : E, ENNReal.ofReal (|u x - u y| ^ r / ‖x - y‖ ^ α) =
          ∫⁻ h : E, ENNReal.ofReal (|u (x + h) - u x| ^ r / ‖h‖ ^ α) := fun x ↦ by
        rw [← lintegral_add_left_eq_self
          (fun y ↦ ENNReal.ofReal (|u x - u y| ^ r / ‖x - y‖ ^ α)) x]
        refine lintegral_congr fun h ↦ ?_
        rw [abs_sub_comm, sub_add_cancel_left, norm_neg]
      simp_rw [hshift_x]
      rw [lintegral_lintegral_swap hmeas_xh.aemeasurable]
      refine lintegral_congr fun h ↦ ?_
      have hfactor : ∀ x : E,
          ENNReal.ofReal (|u (x + h) - u x| ^ r / ‖h‖ ^ α) =
          ENNReal.ofReal ((‖h‖ ^ α)⁻¹) * ENNReal.ofReal (|u (x + h) - u x| ^ r) := fun x ↦ by
        rw [div_eq_mul_inv, mul_comm,
          ENNReal.ofReal_mul (inv_nonneg.2 (Real.rpow_nonneg (norm_nonneg _) _))]
      simp_rw [hfactor]
      rw [lintegral_const_mul _ (by fun_prop)]
      congr 1
      have hsub_meas : AEStronglyMeasurable (fun x ↦ u (x + h) - u x) volume :=
        ((hu_meas.comp (measurable_id.add measurable_const)).sub hu_meas).aestronglyMeasurable
      rw [← varLebesgueModular_const_eq_rpow_eLpNorm hr0 hsub_meas, varLebesgueModular_def]
      refine lintegral_congr fun x ↦ ?_
      rw [Real.norm_eq_abs]
    have hsplit :
        ∫⁻ h : E,
          ENNReal.ofReal ((‖h‖ ^ α)⁻¹) *
            eLpNorm (fun x ↦ u (x + h) - u x) (ENNReal.ofReal r) volume ^ r =
        (∫⁻ h in Metric.ball (0 : E) 1,
          ENNReal.ofReal ((‖h‖ ^ α)⁻¹) *
            eLpNorm (fun x ↦ u (x + h) - u x) (ENNReal.ofReal r) volume ^ r) +
        (∫⁻ h in (Metric.ball (0 : E) 1)ᶜ,
          ENNReal.ofReal ((‖h‖ ^ α)⁻¹) *
            eLpNorm (fun x ↦ u (x + h) - u x) (ENNReal.ofReal r) volume ^ r) :=
      (lintegral_add_compl _ measurableSet_ball).symm
    have hball_le :
        ∫⁻ h in Metric.ball (0 : E) 1,
          ENNReal.ofReal ((‖h‖ ^ α)⁻¹) *
            eLpNorm (fun x ↦ u (x + h) - u x) (ENNReal.ofReal r) volume ^ r ≤
        ENNReal.ofReal (TauCeti.roundSphereVolume m / (r * (1 - s))) *
          ENNReal.ofReal (‖TauCeti.W1p.gradient w‖ ^ r) := by
      have hpt : ∀ h : E,
          ENNReal.ofReal ((‖h‖ ^ α)⁻¹) *
            eLpNorm (fun x ↦ u (x + h) - u x) (ENNReal.ofReal r) volume ^ r ≤
          ENNReal.ofReal (‖h‖ ^ (r - α)) * ENNReal.ofReal (‖TauCeti.W1p.gradient w‖ ^ r) := by
        intro h
        calc ENNReal.ofReal ((‖h‖ ^ α)⁻¹) *
                eLpNorm (fun x ↦ u (x + h) - u x) (ENNReal.ofReal r) volume ^ r
            ≤ ENNReal.ofReal ((‖h‖ ^ α)⁻¹) *
                (ENNReal.ofReal (‖h‖ ^ r) * ENNReal.ofReal (‖TauCeti.W1p.gradient w‖ ^ r)) :=
              mul_le_mul_of_nonneg_left (eLpNorm_value_comp_add_sub_rpow_le_ball hr w h) zero_le
          _ = (ENNReal.ofReal ((‖h‖ ^ α)⁻¹) * ENNReal.ofReal (‖h‖ ^ r)) *
                ENNReal.ofReal (‖TauCeti.W1p.gradient w‖ ^ r) := by rw [mul_assoc]
          _ ≤ ENNReal.ofReal (‖h‖ ^ (r - α)) * ENNReal.ofReal (‖TauCeti.W1p.gradient w‖ ^ r) := by
              refine mul_le_mul_of_nonneg_right ?_ zero_le
              rw [← ENNReal.ofReal_mul (inv_nonneg.2 (Real.rpow_nonneg (norm_nonneg _) _))]
              refine ENNReal.ofReal_le_ofReal ?_
              rcases eq_or_lt_of_le (norm_nonneg h) with h0 | hpos
              · rw [← h0, Real.zero_rpow hr0.ne', mul_zero]
                exact Real.rpow_nonneg le_rfl _
              · rw [← Real.rpow_neg hpos.le, ← Real.rpow_add hpos, neg_add_eq_sub]
      calc ∫⁻ h in Metric.ball (0 : E) 1,
              ENNReal.ofReal ((‖h‖ ^ α)⁻¹) *
                eLpNorm (fun x ↦ u (x + h) - u x) (ENNReal.ofReal r) volume ^ r
          ≤ ∫⁻ h in Metric.ball (0 : E) 1,
              ENNReal.ofReal (‖h‖ ^ (r - α)) * ENNReal.ofReal (‖TauCeti.W1p.gradient w‖ ^ r) :=
            setLIntegral_mono' measurableSet_ball fun h _ ↦ hpt h
        _ = (∫⁻ h in Metric.ball (0 : E) 1, ENNReal.ofReal (‖h‖ ^ (r - α))) *
              ENNReal.ofReal (‖TauCeti.W1p.gradient w‖ ^ r) :=
            lintegral_mul_const _
              (ENNReal.measurable_ofReal.comp (measurable_norm.pow measurable_const))
        _ = ENNReal.ofReal (TauCeti.roundSphereVolume m / (r * (1 - s))) *
              ENNReal.ofReal (‖TauCeti.W1p.gradient w‖ ^ r) := by
            have hβ1 : -1 < (m : ℝ) + (r - α) := by
              dsimp [α]
              push_cast
              nlinarith
            have hβ1_add : (m : ℝ) + (r - α) + 1 = r * (1 - s) := by
              dsimp [α]
              push_cast
              ring
            rw [lintegral_ball_rpow_norm_eq hβ1, hβ1_add]
    have hcompl_le :
        ∫⁻ h in (Metric.ball (0 : E) 1)ᶜ,
          ENNReal.ofReal ((‖h‖ ^ α)⁻¹) *
            eLpNorm (fun x ↦ u (x + h) - u x) (ENNReal.ofReal r) volume ^ r ≤
        ENNReal.ofReal (TauCeti.roundSphereVolume m / (s * r)) *
          ENNReal.ofReal (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r) := by
      have hpt : ∀ h : E,
          ENNReal.ofReal ((‖h‖ ^ α)⁻¹) *
            eLpNorm (fun x ↦ u (x + h) - u x) (ENNReal.ofReal r) volume ^ r ≤
          ENNReal.ofReal (‖h‖ ^ (-α)) * ENNReal.ofReal (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r) := by
        intro h
        calc ENNReal.ofReal ((‖h‖ ^ α)⁻¹) *
                eLpNorm (fun x ↦ u (x + h) - u x) (ENNReal.ofReal r) volume ^ r
            ≤ ENNReal.ofReal ((‖h‖ ^ α)⁻¹) *
                ENNReal.ofReal (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r) :=
              mul_le_mul_of_nonneg_left (eLpNorm_value_comp_add_sub_rpow_le_compl hr w h) zero_le
          _ = ENNReal.ofReal (‖h‖ ^ (-α)) * ENNReal.ofReal (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r) := by
              rw [Real.rpow_neg (norm_nonneg _)]
      calc ∫⁻ h in (Metric.ball (0 : E) 1)ᶜ,
              ENNReal.ofReal ((‖h‖ ^ α)⁻¹) *
                eLpNorm (fun x ↦ u (x + h) - u x) (ENNReal.ofReal r) volume ^ r
          ≤ ∫⁻ h in (Metric.ball (0 : E) 1)ᶜ,
              ENNReal.ofReal (‖h‖ ^ (-α)) * ENNReal.ofReal (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r) :=
            setLIntegral_mono' measurableSet_ball.compl fun h _ ↦ hpt h
        _ = (∫⁻ h in (Metric.ball (0 : E) 1)ᶜ, ENNReal.ofReal (‖h‖ ^ (-α))) *
              ENNReal.ofReal (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r) :=
            lintegral_mul_const _
              (ENNReal.measurable_ofReal.comp (measurable_norm.pow measurable_const))
        _ = ENNReal.ofReal (TauCeti.roundSphereVolume m / (s * r)) *
              ENNReal.ofReal (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r) := by
            have hβ2 : (m : ℝ) + -α < -1 := by
              dsimp [α]
              push_cast
              nlinarith
            have hβ2_add : -((m : ℝ) + -α + 1) = s * r := by
              dsimp [α]
              push_cast
              ring
            rw [lintegral_compl_ball_rpow_norm_eq hβ2, hβ2_add]
    have hsum_le :
        ∫⁻ z : E × E, ENNReal.ofReal (|u z.1 - u z.2| ^ r / ‖z.1 - z.2‖ ^ α)
          ∂(volume.prod volume) ≤
        ENNReal.ofReal
          (TauCeti.roundSphereVolume m / (r * (1 - s)) * ‖TauCeti.W1p.gradient w‖ ^ r +
            TauCeti.roundSphereVolume m / (s * r) * (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r)) := by
      rw [hprod, hsplit]
      calc (∫⁻ h in Metric.ball (0 : E) 1,
              ENNReal.ofReal ((‖h‖ ^ α)⁻¹) *
                eLpNorm (fun x ↦ u (x + h) - u x) (ENNReal.ofReal r) volume ^ r) +
            (∫⁻ h in (Metric.ball (0 : E) 1)ᶜ,
              ENNReal.ofReal ((‖h‖ ^ α)⁻¹) *
                eLpNorm (fun x ↦ u (x + h) - u x) (ENNReal.ofReal r) volume ^ r)
          ≤ ENNReal.ofReal (TauCeti.roundSphereVolume m / (r * (1 - s))) *
              ENNReal.ofReal (‖TauCeti.W1p.gradient w‖ ^ r) +
            ENNReal.ofReal (TauCeti.roundSphereVolume m / (s * r)) *
              ENNReal.ofReal (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r) :=
            add_le_add hball_le hcompl_le
        _ = ENNReal.ofReal
              (TauCeti.roundSphereVolume m / (r * (1 - s)) * ‖TauCeti.W1p.gradient w‖ ^ r +
                TauCeti.roundSphereVolume m / (s * r) * (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r)) := by
            rw [← ENNReal.ofReal_mul (div_nonneg (TauCeti.roundSphereVolume_pos m).le
                  (mul_nonneg hr0.le hs_sub.le)),
              ← ENNReal.ofReal_mul (div_nonneg (TauCeti.roundSphereVolume_pos m).le
                  (mul_nonneg hs₀.le hr0.le)),
              ← ENNReal.ofReal_add
                (mul_nonneg (div_nonneg (TauCeti.roundSphereVolume_pos m).le
                  (mul_nonneg hr0.le hs_sub.le)) (Real.rpow_nonneg (norm_nonneg _) _))
                (mul_nonneg (div_nonneg (TauCeti.roundSphereVolume_pos m).le
                  (mul_nonneg hs₀.le hr0.le))
                  (mul_nonneg (Real.rpow_nonneg zero_le_two _)
                    (Real.rpow_nonneg (norm_nonneg _) _)))]
    simp only [add_tsub_cancel_right]
    calc ENNReal.ofReal (s * (1 - s)) *
            ∫⁻ z : E × E, ENNReal.ofReal (|u z.1 - u z.2| ^ r / ‖z.1 - z.2‖ ^ α)
              ∂(volume.prod volume)
        ≤ ENNReal.ofReal (s * (1 - s)) *
            ENNReal.ofReal
              (TauCeti.roundSphereVolume m / (r * (1 - s)) * ‖TauCeti.W1p.gradient w‖ ^ r +
                TauCeti.roundSphereVolume m / (s * r) * (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r)) :=
          mul_le_mul_of_nonneg_left hsum_le zero_le
      _ = ENNReal.ofReal
            (s * (1 - s) *
              (TauCeti.roundSphereVolume m / (r * (1 - s)) * ‖TauCeti.W1p.gradient w‖ ^ r +
                TauCeti.roundSphereVolume m / (s * r) * (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r))) :=
          (ENNReal.ofReal_mul (mul_nonneg hs₀.le hs_sub.le)).symm
      _ ≤ ENNReal.ofReal
            (TauCeti.roundSphereVolume m / r *
              (‖TauCeti.W1p.gradient w‖ ^ r + 2 ^ r * ‖TauCeti.W1p.value w‖ ^ r)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hterm1 : s * (1 - s) * (TauCeti.roundSphereVolume m / (r * (1 - s))) =
              s * (TauCeti.roundSphereVolume m / r) := by
            field_simp [hr0.ne', hs_sub.ne']
          have hterm2 : s * (1 - s) * (TauCeti.roundSphereVolume m / (s * r)) =
              (1 - s) * (TauCeti.roundSphereVolume m / r) := by
            field_simp [hr0.ne', hs₀.ne']
          have hc_pos : 0 ≤ TauCeti.roundSphereVolume m / r :=
            div_nonneg (TauCeti.roundSphereVolume_pos m).le hr0.le
          have hg_nn : 0 ≤ ‖TauCeti.W1p.gradient w‖ ^ r := Real.rpow_nonneg (norm_nonneg _) _
          have hv_nn : 0 ≤ 2 ^ r * ‖TauCeti.W1p.value w‖ ^ r :=
            mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (norm_nonneg _) _)
          calc s * (1 - s) *
                  (TauCeti.roundSphereVolume m / (r * (1 - s)) * ‖TauCeti.W1p.gradient w‖ ^ r +
                    TauCeti.roundSphereVolume m / (s * r) * (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r))
              = s * (TauCeti.roundSphereVolume m / r) * ‖TauCeti.W1p.gradient w‖ ^ r +
                  (1 - s) * (TauCeti.roundSphereVolume m / r) *
                    (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r) := by
                rw [mul_add, ← mul_assoc, ← mul_assoc, hterm1, hterm2]
            _ ≤ 1 * (TauCeti.roundSphereVolume m / r) * ‖TauCeti.W1p.gradient w‖ ^ r +
                  1 * (TauCeti.roundSphereVolume m / r) *
                    (2 ^ r * ‖TauCeti.W1p.value w‖ ^ r) :=
                add_le_add
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hs₁.le hc_pos) hg_nn)
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (by linarith) hc_pos) hv_nn)
            _ = TauCeti.roundSphereVolume m / r *
                  (‖TauCeti.W1p.gradient w‖ ^ r + 2 ^ r * ‖TauCeti.W1p.value w‖ ^ r) := by
                ring

end FractionalGagliardoBound

section SimultaneousSmoothApproximation

open scoped Distributions

private noncomputable def unitBump {n : ℕ} : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
  ⟨1, 2, one_pos, one_lt_two⟩

private noncomputable def truncCutoff {n : ℕ} (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  unitBump (((m : ℝ) + 1)⁻¹ • x)

private lemma contDiff_truncCutoff {n : ℕ} (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (truncCutoff (n := n) m) :=
  unitBump.contDiff.comp (contDiff_const_smul _)

private lemma truncCutoff_mem_Icc {n : ℕ} (m : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    truncCutoff m x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨unitBump.nonneg, unitBump.le_one⟩

private lemma truncCutoff_eq_one_of_norm_le {n : ℕ} {m : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ (m : ℝ) + 1) :
    truncCutoff m x = 1 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine unitBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hm)]
  exact (inv_mul_le_one₀ hm).2 hx

private lemma truncCutoff_eq_zero_of_le_norm {n : ℕ} {m : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : 2 * ((m : ℝ) + 1) ≤ ‖x‖) :
    truncCutoff m x = 0 := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hrOut : (unitBump (n := n)).rOut = 2 := rfl
  refine unitBump.zero_of_le_dist ?_
  rw [hrOut, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm),
    le_inv_mul_iff₀ hm]
  linarith

private lemma exists_norm_gradient_truncCutoff_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m (x : EuclideanSpace ℝ (Fin n)), ‖∇ (truncCutoff m) x‖ ≤ C := by
  obtain ⟨C, hC, _, hgrad⟩ :=
    (unitBump (n := n)).contDiff.exists_abs_le_and_norm_gradient_le
      (unitBump (n := n)).hasCompactSupport
  refine ⟨C, hC, fun m x ↦ ?_⟩
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [_root_.gradient, LinearIsometryEquiv.norm_map]
  have hcomp : truncCutoff (n := n) m =
      (fun y : EuclideanSpace ℝ (Fin n) ↦ unitBump y) ∘
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ((m : ℝ) + 1)⁻¹ • y) := rfl
  have hf1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ unitBump y)
      (((m : ℝ) + 1)⁻¹ • x) :=
    (unitBump (n := n)).contDiff.differentiable one_ne_zero _
  have hf2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ((m : ℝ) + 1)⁻¹ • y) x :=
    (differentiable_id.const_smul (((m : ℝ) + 1)⁻¹)).differentiableAt
  rw [hcomp, fderiv_comp x hf1 hf2]
  have hsm : (fun y : EuclideanSpace ℝ (Fin n) ↦ ((m : ℝ) + 1)⁻¹ • y) =
      (((m : ℝ) + 1)⁻¹) • id := rfl
  change ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ unitBump y) (((m : ℝ) + 1)⁻¹ • x) ∘SL
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ ((m : ℝ) + 1)⁻¹ • y) x‖ ≤ C
  rw [hsm, fderiv_const_smul (differentiableAt_id (𝕜 := ℝ) (x := x)) (((m : ℝ) + 1)⁻¹),
    fderiv_id, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm)]
  have hg_norm : ‖fderiv ℝ (unitBump (n := n)) (((m : ℝ) + 1)⁻¹ • x)‖ ≤ C := by
    simpa [_root_.gradient, LinearIsometryEquiv.norm_map] using hgrad (((m : ℝ) + 1)⁻¹ • x)
  calc ((m : ℝ) + 1)⁻¹ * ‖fderiv ℝ (unitBump (n := n)) (((m : ℝ) + 1)⁻¹ • x)‖
      ≤ 1 * C :=
        mul_le_mul (inv_le_one_of_one_le₀ (by linarith)) hg_norm (norm_nonneg _) zero_le_one
    _ = C := one_mul C

private noncomputable def truncateW1pTop {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {C : ℝ} (hgrad : ∀ m (x : EuclideanSpace ℝ (Fin n)), ‖∇ (truncCutoff m) x‖ ≤ C)
    (m : ℕ) (w : TauCeti.W1p volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) p) :
    TauCeti.W1p volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) p :=
  TauCeti.W1p.contDiffSMul (truncCutoff m) (contDiff_truncCutoff m)
    (zero_le_one.trans (le_max_left 1 C))
    (fun x _ ↦ (abs_of_nonneg (truncCutoff_mem_Icc m x).1).le.trans
      ((truncCutoff_mem_Icc m x).2.trans (le_max_left 1 C)))
    (fun x _ ↦ (hgrad m x).trans (le_max_right 1 C)) w

private lemma truncateW1pTop_ae_eq_zero {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {C : ℝ} (hgrad : ∀ m (x : EuclideanSpace ℝ (Fin n)), ‖∇ (truncCutoff m) x‖ ≤ C)
    (m : ℕ) (w : TauCeti.W1p volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) p) :
    (∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ((m : ℝ) + 1)) →
      TauCeti.W1p.value (truncateW1pTop hgrad m w) x = 0) ∧
    (∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ((m : ℝ) + 1)) →
      TauCeti.W1p.gradient (truncateW1pTop hgrad m w) x = 0) := by
  have hval := (ae_restrict_iff' MeasurableSet.univ).1
    (TauCeti.W1p.value_contDiffSMul_ae (psi := truncCutoff m) (contDiff_truncCutoff m)
      (zero_le_one.trans (le_max_left 1 C))
      (fun x _ ↦ (abs_of_nonneg (truncCutoff_mem_Icc m x).1).le.trans
        ((truncCutoff_mem_Icc m x).2.trans (le_max_left 1 C)))
      (fun x _ ↦ (hgrad m x).trans (le_max_right 1 C)) w)
  have hgrd := (ae_restrict_iff' MeasurableSet.univ).1
    (TauCeti.W1p.gradient_contDiffSMul_ae (psi := truncCutoff m) (contDiff_truncCutoff m)
      (zero_le_one.trans (le_max_left 1 C))
      (fun x _ ↦ (abs_of_nonneg (truncCutoff_mem_Icc m x).1).le.trans
        ((truncCutoff_mem_Icc m x).2.trans (le_max_left 1 C)))
      (fun x _ ↦ (hgrad m x).trans (le_max_right 1 C)) w)
  refine ⟨?_, ?_⟩
  · filter_upwards [hval] with x hx hxB
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxB
    dsimp [truncateW1pTop]
    rw [hx (mem_univ x), truncCutoff_eq_zero_of_le_norm hxB.le, zero_smul]
  · filter_upwards [hgrd] with x hx hxB
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxB
    have hgrad_zero : ∇ (truncCutoff m) x = 0 := by
      have hev : truncCutoff m =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxB] with y hy
        exact truncCutoff_eq_zero_of_le_norm hy.le
      rw [_root_.gradient, hev.fderiv_eq]
      simp
    dsimp [truncateW1pTop]
    rw [hx (mem_univ x), truncCutoff_eq_zero_of_le_norm hxB.le, hgrad_zero, zero_smul,
      smul_zero, add_zero]

private lemma norm_sobolev1Jet_le {n : ℕ} (z : TauCeti.Sobolev1Jet (EuclideanSpace ℝ (Fin n))) :
    ‖z‖ ≤ ‖WithLp.fst z‖ + ‖WithLp.snd z‖ := by
  let z1 : TauCeti.Sobolev1Jet (EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 (WithLp.fst z, 0)
  let z2 : TauCeti.Sobolev1Jet (EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 (0, WithLp.snd z)
  have hdecomp : z = z1 + z2 :=
    (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin n))).injective
      (Prod.ext (by simp [z1, z2]) (by simp [z1, z2]))
  have htri : ‖z1 + z2‖ ≤ ‖z1‖ + ‖z2‖ := norm_add_le z1 z2
  rw [← hdecomp] at htri
  have hz1 : ‖z1‖ = ‖WithLp.fst z‖ := by simp [z1]
  have hz2 : ‖z2‖ = ‖WithLp.snd z‖ := by simp [z2]
  linarith

private lemma norm_fst_le_sobolev1Jet {n : ℕ}
    (z : TauCeti.Sobolev1Jet (EuclideanSpace ℝ (Fin n))) :
    ‖WithLp.fst z‖ ≤ ‖z‖ :=
  WithLp.norm_fst_le ℝ z

private lemma norm_snd_le_sobolev1Jet {n : ℕ}
    (z : TauCeti.Sobolev1Jet (EuclideanSpace ℝ (Fin n))) :
    ‖WithLp.snd z‖ ≤ ‖z‖ :=
  WithLp.norm_snd_le ℝ z

private lemma tendsto_truncateW1pTop {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {C : ℝ} (hgrad : ∀ m (x : EuclideanSpace ℝ (Fin n)), ‖∇ (truncCutoff m) x‖ ≤ C)
    (w : TauCeti.W1p volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) p) :
    Filter.Tendsto (fun m ↦ truncateW1pTop hgrad m w) Filter.atTop (nhds w) := by
  set E := EuclideanSpace ℝ (Fin n)
  set M : ℝ := max 1 C
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hgrad 0 0)
  have hM : 0 ≤ M := zero_le_one.trans (le_max_left 1 C)
  rw [tendsto_subtype_rng, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (C := (2 + C).toNNReal) hp
    (Eventually.of_forall fun m ↦ Lp.aestronglyMeasurable _)
    (Lp.memLp (w : TauCeti.Sobolev1JetLp volume (⊤ : TopologicalSpace.Opens E) p))
    (Eventually.of_forall fun m ↦ ?_) ?_
  · let J : TauCeti.Sobolev1JetLp volume (⊤ : TopologicalSpace.Opens E) p :=
      (truncateW1pTop hgrad m w : TauCeti.Sobolev1JetLp volume ⊤ p) -
        (w : TauCeti.Sobolev1JetLp volume ⊤ p)
    have hval := TauCeti.W1p.value_contDiffSMul_ae (psi := truncCutoff m)
      (contDiff_truncCutoff m) hM
      (fun x _ ↦ (abs_of_nonneg (truncCutoff_mem_Icc m x).1).le.trans
        ((truncCutoff_mem_Icc m x).2.trans (le_max_left 1 C)))
      (fun x _ ↦ (hgrad m x).trans (le_max_right 1 C)) w
    have hgrd := TauCeti.W1p.gradient_contDiffSMul_ae (psi := truncCutoff m)
      (contDiff_truncCutoff m) hM
      (fun x _ ↦ (abs_of_nonneg (truncCutoff_mem_Icc m x).1).le.trans
        ((truncCutoff_mem_Icc m x).2.trans (le_max_left 1 C)))
      (fun x _ ↦ (hgrad m x).trans (le_max_right 1 C)) w
    filter_upwards [TauCeti.Sobolev1JetLp.value_apply_ae J,
      TauCeti.Sobolev1JetLp.gradient_apply_ae J,
      Lp.coeFn_sub (truncateW1pTop hgrad m w : TauCeti.Sobolev1JetLp volume ⊤ p)
        (w : TauCeti.Sobolev1JetLp volume ⊤ p),
      Lp.coeFn_sub (TauCeti.W1p.value (truncateW1pTop hgrad m w)) (TauCeti.W1p.value w),
      Lp.coeFn_sub (TauCeti.W1p.gradient (truncateW1pTop hgrad m w)) (TauCeti.W1p.gradient w),
      TauCeti.W1p.gradient_apply_ae w,
      TauCeti.W1p.value_apply_ae w,
      hval, hgrd] with x hfv hfg hsJ hsv hsg hgw hvw hv0 hg0
    simp only [← ofReal_norm, ENNReal.ofNNReal_toNNReal]
    rw [← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ 2 + C)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub_val : WithLp.fst (J x) = (truncCutoff m x - 1) * TauCeti.W1p.value w x := by
      have h2 : TauCeti.Sobolev1JetLp.value J x = WithLp.fst (J x) := hfv
      rw [← TauCeti.Sobolev1JetLp.valueL_apply, map_sub,
        TauCeti.Sobolev1JetLp.valueL_apply, TauCeti.Sobolev1JetLp.valueL_apply,
        ← TauCeti.W1p.value_coe, ← TauCeti.W1p.value_coe,
        hsv, Pi.sub_apply] at h2
      dsimp only [truncateW1pTop] at h2
      rw [hv0] at h2
      simpa [sub_mul] using h2.symm
    have hsub_grd : WithLp.snd (J x) = (truncCutoff m x - 1) • TauCeti.W1p.gradient w x +
        TauCeti.W1p.value w x • ∇ (truncCutoff m) x := by
      have h2 : TauCeti.Sobolev1JetLp.gradient J x = WithLp.snd (J x) := hfg
      rw [← TauCeti.Sobolev1JetLp.gradientL_apply, map_sub,
        TauCeti.Sobolev1JetLp.gradientL_apply, TauCeti.Sobolev1JetLp.gradientL_apply,
        ← TauCeti.W1p.gradient_coe, ← TauCeti.W1p.gradient_coe,
        hsg, Pi.sub_apply] at h2
      dsimp only [truncateW1pTop] at h2
      rw [hg0] at h2
      simpa [sub_smul, add_sub_right_comm] using h2.symm
    have hχ1 : |truncCutoff m x - 1| ≤ 1 := by
      have := truncCutoff_mem_Icc m x
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]
    have hfst_le : ‖WithLp.fst (J x)‖ ≤ ‖TauCeti.W1p.value w x‖ := by
      rw [hsub_val, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hχ1
    have hsnd_le : ‖WithLp.snd (J x)‖ ≤
        ‖TauCeti.W1p.gradient w x‖ + ‖TauCeti.W1p.value w x‖ * C := by
      rw [hsub_grd]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) hχ1
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hgrad m x) (norm_nonneg _)
    have hv_le : ‖TauCeti.W1p.value w x‖ ≤ ‖(w : TauCeti.Sobolev1JetLp volume ⊤ p) x‖ := by
      rw [hvw]
      exact norm_fst_le_sobolev1Jet _
    have hg_le : ‖TauCeti.W1p.gradient w x‖ ≤ ‖(w : TauCeti.Sobolev1JetLp volume ⊤ p) x‖ := by
      rw [hgw]
      exact norm_snd_le_sobolev1Jet _
    have hC_mul : ‖TauCeti.W1p.value w x‖ * C ≤
        ‖(w : TauCeti.Sobolev1JetLp volume ⊤ p) x‖ * C :=
      mul_le_mul_of_nonneg_right hv_le hC0
    have hJx : (truncateW1pTop hgrad m w : TauCeti.Sobolev1JetLp volume ⊤ p) x -
        (w : TauCeti.Sobolev1JetLp volume ⊤ p) x = J x := by
      simpa [J] using (hsJ : J x = _).symm
    calc ‖(truncateW1pTop hgrad m w : TauCeti.Sobolev1JetLp volume ⊤ p) x -
            (w : TauCeti.Sobolev1JetLp volume ⊤ p) x‖
        = ‖J x‖ := by rw [hJx]
      _ ≤ ‖WithLp.fst (J x)‖ + ‖WithLp.snd (J x)‖ := norm_sobolev1Jet_le (J x)
      _ ≤ ‖TauCeti.W1p.value w x‖ +
            (‖TauCeti.W1p.gradient w x‖ + ‖TauCeti.W1p.value w x‖ * C) :=
          add_le_add hfst_le hsnd_le
      _ ≤ ‖(w : TauCeti.Sobolev1JetLp volume ⊤ p) x‖ +
            (‖(w : TauCeti.Sobolev1JetLp volume ⊤ p) x‖ +
              ‖(w : TauCeti.Sobolev1JetLp volume ⊤ p) x‖ * C) :=
          add_le_add hv_le (add_le_add hg_le hC_mul)
      _ = (2 + C) * ‖(w : TauCeti.Sobolev1JetLp volume ⊤ p) x‖ := by ring
  · let uTop : ℕ → TauCeti.Sobolev1JetLp volume (⊤ : TopologicalSpace.Opens E) p := fun m ↦
      (truncateW1pTop hgrad m w : TauCeti.Sobolev1JetLp volume ⊤ p)
    let wTop : TauCeti.Sobolev1JetLp volume (⊤ : TopologicalSpace.Opens E) p :=
      (w : TauCeti.Sobolev1JetLp volume ⊤ p)
    let J : ℕ → TauCeti.Sobolev1JetLp volume (⊤ : TopologicalSpace.Opens E) p := fun m ↦
      uTop m - wTop
    have hval := ae_all_iff.2 fun m ↦
      TauCeti.W1p.value_contDiffSMul_ae (psi := truncCutoff m) (contDiff_truncCutoff m) hM
        (fun x _ ↦ (abs_of_nonneg (truncCutoff_mem_Icc m x).1).le.trans
          ((truncCutoff_mem_Icc m x).2.trans (le_max_left 1 C)))
        (fun x _ ↦ (hgrad m x).trans (le_max_right 1 C)) w
    have hgrd := ae_all_iff.2 fun m ↦
      TauCeti.W1p.gradient_contDiffSMul_ae (psi := truncCutoff m) (contDiff_truncCutoff m) hM
        (fun x _ ↦ (abs_of_nonneg (truncCutoff_mem_Icc m x).1).le.trans
          ((truncCutoff_mem_Icc m x).2.trans (le_max_left 1 C)))
        (fun x _ ↦ (hgrad m x).trans (le_max_right 1 C)) w
    have hsub_J := ae_all_iff.2 fun m ↦ Lp.coeFn_sub (uTop m) wTop
    have hsub_v := ae_all_iff.2 fun m ↦
      Lp.coeFn_sub (TauCeti.W1p.value (truncateW1pTop hgrad m w)) (TauCeti.W1p.value w)
    have hsub_g := ae_all_iff.2 fun m ↦
      Lp.coeFn_sub (TauCeti.W1p.gradient (truncateW1pTop hgrad m w)) (TauCeti.W1p.gradient w)
    filter_upwards [ae_all_iff.2 fun m ↦ TauCeti.Sobolev1JetLp.value_apply_ae (J m),
      ae_all_iff.2 fun m ↦ TauCeti.Sobolev1JetLp.gradient_apply_ae (J m),
      hsub_J, hsub_v, hsub_g, hval, hgrd] with x hfv hfg hsJ hsv hsg hv0 hg0
    refine (tendsto_congr' ?_).mpr tendsto_const_nhds
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖] with m hm
    have hx_le : ‖x‖ ≤ (m : ℝ) + 1 := by linarith
    have hχ1 : truncCutoff m x = 1 := truncCutoff_eq_one_of_norm_le hx_le
    have hgrad0 : ∇ (truncCutoff m) x = 0 := by
      have hev : truncCutoff m =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hm] with y hy
        exact truncCutoff_eq_one_of_norm_le (by linarith : ‖y‖ ≤ (m : ℝ) + 1)
      rw [_root_.gradient, hev.fderiv_eq]
      simp
    have hsub_val : WithLp.fst (J m x) = 0 := by
      have h2 : TauCeti.Sobolev1JetLp.value (J m) x = WithLp.fst (J m x) := hfv m
      rw [← TauCeti.Sobolev1JetLp.valueL_apply, map_sub,
        TauCeti.Sobolev1JetLp.valueL_apply, TauCeti.Sobolev1JetLp.valueL_apply,
        ← TauCeti.W1p.value_coe, ← TauCeti.W1p.value_coe,
        hsv m, Pi.sub_apply] at h2
      dsimp only [truncateW1pTop] at h2
      rw [hv0 m, hχ1, one_smul, sub_self] at h2
      exact h2.symm
    have hsub_grd : WithLp.snd (J m x) = 0 := by
      have h2 : TauCeti.Sobolev1JetLp.gradient (J m) x = WithLp.snd (J m x) := hfg m
      rw [← TauCeti.Sobolev1JetLp.gradientL_apply, map_sub,
        TauCeti.Sobolev1JetLp.gradientL_apply, TauCeti.Sobolev1JetLp.gradientL_apply,
        ← TauCeti.W1p.gradient_coe, ← TauCeti.W1p.gradient_coe,
        hsg m, Pi.sub_apply] at h2
      dsimp only [truncateW1pTop] at h2
      rw [hg0 m, hχ1, one_smul, hgrad0, smul_zero, add_zero, sub_self] at h2
      exact h2.symm
    have heq0 : (truncateW1pTop hgrad m w : TauCeti.Sobolev1JetLp volume ⊤ p) x -
        (w : TauCeti.Sobolev1JetLp volume ⊤ p) x = 0 := by
      have hJmx : J m x = uTop m x - wTop x := hsJ m
      change uTop m x - wTop x = 0
      rw [← hJmx]
      exact (WithLp.equiv 2 (ℝ × E)).injective (Prod.ext hsub_val hsub_grd)
    exact sub_eq_zero.1 heq0

private lemma memLp_of_memLp_of_isCompact_ae_eq_zero {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] {pMin pMax : ℝ≥0∞} (hp : pMin ≤ pMax)
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : MemLp f pMax volume)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hfK : ∀ᵐ x ∂volume, x ∉ K → f x = 0) :
    MemLp f pMin volume := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hK_mem : MemLp f pMin (volume.restrict K) := (hf.restrict K).mono_exponent hp
  have h0 : (0 : EuclideanSpace ℝ (Fin n) → F) =ᵐ[volume.restrict Kᶜ] f := by
    filter_upwards [(ae_restrict_iff' (μ := volume) hK.measurableSet.compl).2 hfK] with x hx
    exact hx.symm
  have hKc_mem : MemLp f pMin (volume.restrict Kᶜ) := MemLp.zero.ae_eq h0
  rw [← Measure.restrict_add_restrict_compl (μ := volume) hK.measurableSet]
  exact hK_mem.add_measure hKc_mem

private lemma exists_w1pTop_of_isCompact_ae_eq_zero {n : ℕ} {pMin pMax : ℝ≥0∞}
    [Fact (1 ≤ pMin)] [Fact (1 ≤ pMax)] (hp : pMin ≤ pMax)
    (v : TauCeti.W1p volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) pMax)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hv_val : ∀ᵐ x ∂volume, x ∉ K → TauCeti.W1p.value v x = 0)
    (hv_grad : ∀ᵐ x ∂volume, x ∉ K → TauCeti.W1p.gradient v x = 0) :
    ∃ vMin : TauCeti.W1p volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) pMin,
      TauCeti.W1p.value vMin =ᵐ[volume] TauCeti.W1p.value v ∧
      TauCeti.W1p.gradient vMin =ᵐ[volume] TauCeti.W1p.gradient v := by
  have htop : (volume.restrict ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n)))) = volume := by
    simp [TopologicalSpace.Opens.coe_top]
  have hv_lp : MemLp (TauCeti.W1p.value v) pMax volume := by
    simpa [htop] using Lp.memLp (TauCeti.W1p.value v)
  have hg_lp : MemLp (TauCeti.W1p.gradient v) pMax volume := by
    simpa [htop] using Lp.memLp (TauCeti.W1p.gradient v)
  have hval_mem' : MemLp (TauCeti.W1p.value v) pMin
      (volume.restrict ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set _)) := by
    simpa [htop] using memLp_of_memLp_of_isCompact_ae_eq_zero hp hv_lp hK hv_val
  have hgrad_mem' : MemLp (TauCeti.W1p.gradient v) pMin
      (volume.restrict ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) : Set _)) := by
    simpa [htop] using memLp_of_memLp_of_isCompact_ae_eq_zero hp hg_lp hK hv_grad
  have hweak : TauCeti.HasWeakFDerivOn volume ⊤ (hval_mem'.toLp (TauCeti.W1p.value v))
      (fun x ↦ innerSL ℝ ((hgrad_mem'.toLp (TauCeti.W1p.gradient v)) x)) := by
    refine ((TauCeti.W1p.hasWeakFDerivOn v).congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hval_mem'.coeFn_toLp] with x hx; exact hx.symm
    · filter_upwards [hgrad_mem'.coeFn_toLp] with x hx; rw [hx]
  refine ⟨TauCeti.W1p.mk (hval_mem'.toLp _) (hgrad_mem'.toLp _) hweak, ?_, ?_⟩
  · rw [TauCeti.W1p.value_mk]
    simpa using hval_mem'.coeFn_toLp
  · rw [TauCeti.W1p.gradient_mk]
    simpa using hgrad_mem'.coeFn_toLp

private lemma exists_compatible_truncation {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {qMin qMax : ℝ≥0∞} [Fact (1 ≤ qMin)] [Fact (1 ≤ qMax)] (hq_le : qMin ≤ qMax)
    {C : ℝ} (hgrad : ∀ m (x : EuclideanSpace ℝ (Fin n)), ‖∇ (truncCutoff m) x‖ ≤ C)
    (wMin : TauCeti.W1p volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) qMin)
    (wMax : TauCeti.W1p volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) qMax)
    (hw : TauCeti.W1p.value wMin =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
      TauCeti.W1p.value wMax) (m : ℕ) :
    ∃ vMin : TauCeti.W1p volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) qMin,
      TauCeti.W1p.value vMin =ᵐ[volume] TauCeti.W1p.value (truncateW1pTop hgrad m wMax) ∧
      TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) vMin =
        TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (truncateW1pTop hgrad m wMin) := by
  obtain ⟨hv_val, hv_grad⟩ := truncateW1pTop_ae_eq_zero hgrad m wMax
  obtain ⟨vMin, hval_eq, _⟩ := exists_w1pTop_of_isCompact_ae_eq_zero hq_le
    (truncateW1pTop hgrad m wMax)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ((m : ℝ) + 1)))
    hv_val hv_grad
  refine ⟨vMin, hval_eq, TauCeti.W1p.ext_value (Lp.ext ?_)⟩
  have hvMax_Ω := (TauCeti.W1p.value_contDiffSMul_ae (psi := truncCutoff m)
    (contDiff_truncCutoff m)
    (zero_le_one.trans (le_max_left 1 C))
    (fun x _ ↦ (abs_of_nonneg (truncCutoff_mem_Icc m x).1).le.trans
      ((truncCutoff_mem_Icc m x).2.trans (le_max_left 1 C)))
    (fun x _ ↦ (hgrad m x).trans (le_max_right 1 C)) wMax).filter_mono
    (ae_mono (Measure.restrict_mono (subset_univ (Ω : Set (EuclideanSpace ℝ (Fin n)))) le_rfl))
  have hvMinO_Ω := (TauCeti.W1p.value_contDiffSMul_ae (psi := truncCutoff m)
    (contDiff_truncCutoff m)
    (zero_le_one.trans (le_max_left 1 C))
    (fun x _ ↦ (abs_of_nonneg (truncCutoff_mem_Icc m x).1).le.trans
      ((truncCutoff_mem_Icc m x).2.trans (le_max_left 1 C)))
    (fun x _ ↦ (hgrad m x).trans (le_max_right 1 C)) wMin).filter_mono
    (ae_mono (Measure.restrict_mono (subset_univ (Ω : Set (EuclideanSpace ℝ (Fin n)))) le_rfl))
  filter_upwards [TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) vMin,
    TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (truncateW1pTop hgrad m wMin),
    hval_eq.filter_mono (ae_mono Measure.restrict_le_self),
    hvMax_Ω, hvMinO_Ω, hw] with x h1 h2 h3 h4 h5 h6
  dsimp only [truncateW1pTop] at h2 h3 ⊢
  rw [h1, h2, h3, h4, h5, h6]

private lemma exists_testFunction_close_of_compatible {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {qMin qMax : ℝ≥0∞} [Fact (1 ≤ qMin)] [Fact (1 ≤ qMax)]
    (hqMin_ne : qMin ≠ ∞) (hqMax_ne : qMax ≠ ∞)
    {C : ℝ} (hgrad : ∀ m (x : EuclideanSpace ℝ (Fin n)), ‖∇ (truncCutoff m) x‖ ≤ C)
    (wMax : TauCeti.W1p volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) qMax)
    (m : ℕ)
    (vMin : TauCeti.W1p volume (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) qMin)
    (hvMin_val : TauCeti.W1p.value vMin =ᵐ[volume]
      TauCeti.W1p.value (truncateW1pTop hgrad m wMax)) :
    ∃ Φ : 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      dist (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ qMin Φ))
        (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) vMin) < 1 / ((m : ℝ) + 1) ∧
      dist (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ qMax Φ))
        (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (truncateW1pTop hgrad m wMax)) <
        1 / ((m : ℝ) + 1) := by
  let μTop : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.restrict ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n)))
  let ψ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun j ↦
    ⟨1 / ((j : ℝ) + 1) / 2, 1 / ((j : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hψ : Filter.Tendsto (fun j ↦ (ψ j).rOut) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have ht1 : Filter.Tendsto
      (fun j ↦ TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
        (TauCeti.W1p.normedBumpL hqMin_ne (ψ j) vMin))
      Filter.atTop (nhds (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) vMin)) :=
    ((TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)).continuous.tendsto _).comp
      (TauCeti.W1p.tendsto_normedBumpL hqMin_ne hψ vMin)
  have ht2 : Filter.Tendsto
      (fun j ↦ TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
        (TauCeti.W1p.normedBumpL hqMax_ne (ψ j) (truncateW1pTop hgrad m wMax)))
      Filter.atTop
      (nhds (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (truncateW1pTop hgrad m wMax))) :=
    ((TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)).continuous.tendsto _).comp
      (TauCeti.W1p.tendsto_normedBumpL hqMax_ne hψ (truncateW1pTop hgrad m wMax))
  obtain ⟨j, hj1, hj2⟩ :=
    ((Metric.tendsto_nhds.1 ht1 _ hε).and (Metric.tendsto_nhds.1 ht2 _ hε)).exists
  obtain ⟨hv_val, hv_grad⟩ := truncateW1pTop_ae_eq_zero hgrad m wMax
  have htop : μTop = volume := by
    simp [μTop, TopologicalSpace.Opens.coe_top]
  have hjet_zero : ∀ᵐ x ∂μTop,
      x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ((m : ℝ) + 1)) →
      (truncateW1pTop hgrad m wMax : TauCeti.Sobolev1JetLp volume
        (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) qMax) x = 0 := by
    have hv_val' : ∀ᵐ x ∂μTop,
        x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ((m : ℝ) + 1)) →
        TauCeti.W1p.value (truncateW1pTop hgrad m wMax) x = 0 := by
      simpa [htop] using hv_val
    have hv_grad' : ∀ᵐ x ∂μTop,
        x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ((m : ℝ) + 1)) →
        TauCeti.W1p.gradient (truncateW1pTop hgrad m wMax) x = 0 := by
      simpa [htop] using hv_grad
    filter_upwards [hv_val', hv_grad',
      TauCeti.W1p.value_apply_ae (truncateW1pTop hgrad m wMax),
      TauCeti.W1p.gradient_apply_ae (truncateW1pTop hgrad m wMax)] with x hv1 hg1 hvv hgg hxB
    have hfst : ((WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin n)))
        ((truncateW1pTop hgrad m wMax : TauCeti.Sobolev1JetLp volume
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) qMax) x)).1 = 0 :=
      hvv.symm.trans (hv1 hxB)
    have hsnd : ((WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin n)))
        ((truncateW1pTop hgrad m wMax : TauCeti.Sobolev1JetLp volume
          (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) qMax) x)).2 = 0 :=
      hgg.symm.trans (hg1 hxB)
    exact (WithLp.equiv 2 (ℝ × EuclideanSpace ℝ (Fin n))).injective (Prod.ext hfst hsnd)
  obtain ⟨Φ, hΦ⟩ := TauCeti.W1p.normedBumpL_mem_range_of_ae_eq_zero hqMax_ne (ψ j)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ((m : ℝ) + 1))) hjet_zero
  have hΦ_min : TauCeti.W1p.ofTestFunctionₗ volume ⊤ qMin Φ =
      TauCeti.W1p.normedBumpL hqMin_ne (ψ j) vMin := by
    refine TauCeti.W1p.ext_value (Lp.ext ?_)
    have hconv_ae :
        (TauCeti.normedBumpLp hqMin_ne (ψ j) μTop
          (TauCeti.W1p.value vMin) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μTop]
        (TauCeti.normedBumpLp hqMax_ne (ψ j) μTop
          (TauCeti.W1p.value (truncateW1pTop hgrad m wMax)) :
            EuclideanSpace ℝ (Fin n) → ℝ) := by
      have h1_ae := TauCeti.normedBumpLp_ae_eq_convolution hqMin_ne (ψ j)
        (Lp.memLp (TauCeti.W1p.value vMin))
      have h2_ae := TauCeti.normedBumpLp_ae_eq_convolution hqMax_ne (ψ j)
        (Lp.memLp (TauCeti.W1p.value (truncateW1pTop hgrad m wMax)))
      have hto1 : (Lp.memLp (TauCeti.W1p.value vMin)).toLp (TauCeti.W1p.value vMin) =
          TauCeti.W1p.value vMin := Lp.ext (MemLp.coeFn_toLp _)
      have hto2 : (Lp.memLp (TauCeti.W1p.value (truncateW1pTop hgrad m wMax))).toLp
          (TauCeti.W1p.value (truncateW1pTop hgrad m wMax)) =
          TauCeti.W1p.value (truncateW1pTop hgrad m wMax) := Lp.ext (MemLp.coeFn_toLp _)
      rw [hto1] at h1_ae
      rw [hto2] at h2_ae
      filter_upwards [h1_ae, h2_ae] with x h1 h2
      rw [h1, h2]
      refine integral_congr_ae ?_
      have hvMin_shift :
          (fun y ↦ TauCeti.W1p.value vMin (x - y)) =ᵐ[μTop]
          (fun y ↦ TauCeti.W1p.value (truncateW1pTop hgrad m wMax) (x - y)) := by
        rw [htop]
        exact (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hvMin_val
      filter_upwards [hvMin_shift] with y hy
      simp [hy]
    have hΦ_val : (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ qMax Φ) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μTop]
        (TauCeti.W1p.value (TauCeti.W1p.normedBumpL hqMax_ne (ψ j)
          (truncateW1pTop hgrad m wMax)) : EuclideanSpace ℝ (Fin n) → ℝ) :=
      Filter.EventuallyEq.of_eq
        (congrArg (fun z ↦ (TauCeti.W1p.value z : EuclideanSpace ℝ (Fin n) → ℝ)) hΦ)
    have h1_top : (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ qMin Φ) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μTop] Φ := by
      simpa [htop] using TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := qMin) Φ
    have h2_top : (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ qMax Φ) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μTop] Φ := by
      simpa [htop] using TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := qMax) Φ
    filter_upwards [h1_top, h2_top, hΦ_val, hconv_ae] with x h1 h2 h3 h4
    calc (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ qMin Φ)) x
        = Φ x := h1
      _ = (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ qMax Φ)) x := h2.symm
      _ = (TauCeti.W1p.value (TauCeti.W1p.normedBumpL hqMax_ne (ψ j)
            (truncateW1pTop hgrad m wMax))) x := h3
      _ = (TauCeti.normedBumpLp hqMax_ne (ψ j) μTop
            (TauCeti.W1p.value (truncateW1pTop hgrad m wMax))) x := by
          rw [TauCeti.W1p.value_normedBumpL]
      _ = (TauCeti.normedBumpLp hqMin_ne (ψ j) μTop (TauCeti.W1p.value vMin)) x := h4.symm
      _ = (TauCeti.W1p.value (TauCeti.W1p.normedBumpL hqMin_ne (ψ j) vMin)) x := by
          rw [TauCeti.W1p.value_normedBumpL]
  refine ⟨Φ, ?_, ?_⟩
  · calc dist (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
            (TauCeti.W1p.ofTestFunctionₗ volume ⊤ qMin Φ))
          (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) vMin)
        = dist (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
            (TauCeti.W1p.normedBumpL hqMin_ne (ψ j) vMin))
          (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) vMin) :=
          congrArg (fun z ↦ dist (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) z) _) hΦ_min
      _ < 1 / ((m : ℝ) + 1) := hj1
  · calc dist (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
            (TauCeti.W1p.ofTestFunctionₗ volume ⊤ qMax Φ))
          (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (truncateW1pTop hgrad m wMax))
        = dist (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
            (TauCeti.W1p.normedBumpL hqMax_ne (ψ j) (truncateW1pTop hgrad m wMax)))
          (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (truncateW1pTop hgrad m wMax)) :=
          congrArg (fun z ↦ dist (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) z) _) hΦ
      _ < 1 / ((m : ℝ) + 1) := hj2

/-- **Simultaneous smooth compactly supported approximation on `W^{1, p_-}(Ω) ∩ W^{1, p_+}(Ω)`**:
if `1 < pMin ≤ pMax` and `Ω ⊆ ℝⁿ` is both a `W^{1, p_-}`-extension domain and a
`W^{1, p_+}`-extension domain, then any function belonging simultaneously to `W^{1, p_-}(Ω)` and
`W^{1, p_+}(Ω)` is the simultaneous limit in both norms of restrictions of a single sequence of
smooth compactly supported test functions on `ℝⁿ`. -/
theorem exists_tendsto_ofTestFunctionₗ_of_isW1pExtensionDomain {n : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {pMin pMax : ℝ}
    (_hpMin : 1 < pMin) (hp : pMin ≤ pMax)
    [Fact (1 ≤ ENNReal.ofReal pMin)] [Fact (1 ≤ ENNReal.ofReal pMax)]
    (hExtMin : IsW1pExtensionDomain Ω (ENNReal.ofReal pMin))
    (hExtMax : IsW1pExtensionDomain Ω (ENNReal.ofReal pMax))
    (uMin : TauCeti.W1p volume Ω (ENNReal.ofReal pMin))
    (uMax : TauCeti.W1p volume Ω (ENNReal.ofReal pMax))
    (hu : TauCeti.W1p.value uMin =ᵐ[volume.restrict (Ω : Set _)] TauCeti.W1p.value uMax) :
    ∃ φ : ℕ → 𝓓((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      Filter.Tendsto
        (fun k ↦ TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal pMin) (φ k)))
        Filter.atTop (nhds uMin) ∧
      Filter.Tendsto
        (fun k ↦ TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal pMax) (φ k)))
        Filter.atTop (nhds uMax) := by
  set qMin : ℝ≥0∞ := ENNReal.ofReal pMin
  set qMax : ℝ≥0∞ := ENNReal.ofReal pMax
  have hqMin_ne : qMin ≠ ∞ := ENNReal.ofReal_ne_top
  have hqMax_ne : qMax ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_le : qMin ≤ qMax := ENNReal.ofReal_le_ofReal hp
  obtain ⟨TMin, hTMin⟩ := hExtMin
  obtain ⟨TMax, hTMax⟩ := hExtMax
  let wMin := TMin uMin
  let wMax := TMax uMax
  have hw : TauCeti.W1p.value wMin =ᵐ[volume.restrict (Ω : Set _)] TauCeti.W1p.value wMax := by
    have h1 := TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) wMin
    have h2 := TauCeti.W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) wMax
    rw [hTMin uMin] at h1
    rw [hTMax uMax] at h2
    filter_upwards [h1, h2, hu] with x hx1 hx2 hxu
    rw [← hx1, ← hx2, hxu]
  obtain ⟨C, _, hgrad⟩ := exists_norm_gradient_truncCutoff_le n
  choose vMin hvMin_val hvMin_rest using fun m ↦
    exists_compatible_truncation hq_le hgrad wMin wMax hw m
  choose φ hφMin hφMax using fun m ↦
    exists_testFunction_close_of_compatible hqMin_ne hqMax_ne hgrad wMax m (vMin m) (hvMin_val m)
  have ht_vMin : Filter.Tendsto
      (fun m ↦ TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (vMin m)) Filter.atTop (nhds uMin) := by
    simp_rw [hvMin_rest]
    rw [← hTMin uMin]
    exact ((TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)).continuous.tendsto _).comp
      (tendsto_truncateW1pTop hqMin_ne hgrad wMin)
  have ht_vMax : Filter.Tendsto
      (fun m ↦ TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (truncateW1pTop hgrad m wMax))
      Filter.atTop (nhds uMax) := by
    rw [← hTMax uMax]
    exact ((TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)).continuous.tendsto _).comp
      (tendsto_truncateW1pTop hqMax_ne hgrad wMax)
  have ht_inv : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨φ, Metric.tendsto_nhds.2 fun ε hε ↦ ?_, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  · filter_upwards [Metric.tendsto_nhds.1 ht_vMin (ε / 2) (half_pos hε),
      ht_inv.eventually (gt_mem_nhds (half_pos hε))] with m hm1 hm2
    calc dist (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
            (TauCeti.W1p.ofTestFunctionₗ volume ⊤ qMin (φ m))) uMin
        ≤ dist (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
              (TauCeti.W1p.ofTestFunctionₗ volume ⊤ qMin (φ m)))
            (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (vMin m)) +
          dist (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (vMin m)) uMin := dist_triangle _ _ _
      _ < 1 / ((m : ℝ) + 1) + ε / 2 := add_lt_add (hφMin m) hm1
      _ < ε / 2 + ε / 2 := add_lt_add_left hm2 (ε / 2)
      _ = ε := add_halves ε
  · filter_upwards [Metric.tendsto_nhds.1 ht_vMax (ε / 2) (half_pos hε),
      ht_inv.eventually (gt_mem_nhds (half_pos hε))] with m hm1 hm2
    calc dist (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
            (TauCeti.W1p.ofTestFunctionₗ volume ⊤ qMax (φ m))) uMax
        ≤ dist (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
              (TauCeti.W1p.ofTestFunctionₗ volume ⊤ qMax (φ m)))
            (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (truncateW1pTop hgrad m wMax)) +
          dist (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (truncateW1pTop hgrad m wMax)) uMax :=
          dist_triangle _ _ _
      _ < 1 / ((m : ℝ) + 1) + ε / 2 := add_lt_add (hφMax m) hm1
      _ < ε / 2 + ε / 2 := add_lt_add_left hm2 (ε / 2)
      _ = ε := add_halves ε

end SimultaneousSmoothApproximation

end PaperLib.MeasureTheory
