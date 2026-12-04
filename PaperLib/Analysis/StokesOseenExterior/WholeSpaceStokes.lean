/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SchwartzBridge
public import PaperLib.Analysis.StokesOseenExterior.HalfSpaceOps

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.Wkp.CompactSupport

/-!
# Whole-Space Stokes Solution Operators and Representation in $L^p$

This module defines the whole-space Stokes solution operators on an arbitrary nontrivial
finite-dimensional real inner product space `E` equipped with a finite orthonormal basis
`b : OrthonormalBasis ι ℝ E` for `1 < p < ∞`, and establishes exact `L^p` representation
identities for the inhomogeneous Stokes system `-Δ w + ∇ π = f`, `∇ (div w) = G` under
standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.StokesOseenExterior.stokesWholeGradP`: pressure-gradient solution operator
  `Dπ_a = ∑ j, ∂_{b a} ∂_{b j} Δ⁻¹ (f j + G j)` on `L^p(E; ℂ)`.
* `PaperLib.Analysis.StokesOseenExterior.stokesWholeHess`: velocity-Hessian solution operator
  `H_{i,a,c} = ∂_{b a} ∂_{b c} Δ⁻¹ (Dπ_i - f i)` on `L^p(E; ℂ)`.

## Main results

* `PaperLib.Analysis.StokesOseenExterior.stokesWholeGradP_def`,
  `PaperLib.Analysis.StokesOseenExterior.stokesWholeHess_def`:
  defining equations for `stokesWholeGradP` and `stokesWholeHess`.
* `PaperLib.Analysis.StokesOseenExterior.stokesWholeGradP_zero`,
  `PaperLib.Analysis.StokesOseenExterior.stokesWholeHess_zero`,
  `PaperLib.Analysis.StokesOseenExterior.stokesWholeGradP_add`,
  `PaperLib.Analysis.StokesOseenExterior.stokesWholeGradP_smul`,
  `PaperLib.Analysis.StokesOseenExterior.stokesWholeHess_add`,
  `PaperLib.Analysis.StokesOseenExterior.stokesWholeHess_smul`:
  `ℂ`-linearity and vanishing at zero.
* `PaperLib.Analysis.StokesOseenExterior.exists_norm_stokesWhole_le`:
  uniform `L^p` operator norm bound for `stokesWholeGradP` and `stokesWholeHess`.
* `PaperLib.Analysis.StokesOseenExterior.stokesWhole_consistent`: cross-exponent consistency across
  `1 < p₁, p₂ < ∞` on `L^{p₁} ∩ L^{p₂}`.
* `PaperLib.Analysis.StokesOseenExterior.stokesWhole_eq_of_schwartz`: exact `L^2` whole-space Stokes
  representation for Schwartz functions.
* `PaperLib.Analysis.StokesOseenExterior.stokesWhole_rep_real`,
  `PaperLib.Analysis.StokesOseenExterior.stokesWhole_rep_complex`:
  exact `L^p` representation for compactly supported real and complex
  `W^{2,p} × W^{1,p}` fields (`1 < p < ∞`).

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations*,
  Springer Tracts in Natural Philosophy, Springer, 1994, DOI `10.1007/978-1-4757-3866-7`.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, 2001, DOI `10.1007/978-3-642-61798-0`.
* G. P. Galdi and C. G. Simader, *Existence, uniqueness and Lq-estimates for the stokes problem in
  an exterior domain*, Arch. Ration. Mech. Anal. **112** (1990), 291–318,
  DOI `10.1007/bf02384076`.
* R. Farwig and H. Sohr, *Generalized resolvent estimates for the Stokes system in bounded and
  unbounded domains*, J. Math. Soc. Japan **46** (1994), 607–643,
  DOI `10.2969/jmsj/04640607`.
* S. Agmon, A. Douglis, and L. Nirenberg, *Estimates near the boundary for solutions of elliptic
  partial differential equations satisfying general boundary conditions. I*, Comm. Pure Appl. Math.
  **12** (1959), 623–727, DOI `10.1002/cpa.3160120405`.
-/

public section

noncomputable section

open Filter _root_.MeasureTheory Metric Module Set TauCeti TopologicalSpace
open PaperLib.Analysis.Sobolev TauCeti.PDE
open scoped Distributions ENNReal FourierTransform InnerProductSpace Laplacian LineDeriv
  NNReal Real SchwartzMap Topology

namespace PaperLib.Analysis.StokesOseenExterior

section WholeSpaceStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)

/-- Whole-space Stokes pressure gradient operator
`Dπ_a = ∑ j, ∂_{b a} ∂_{b j} Δ⁻¹ (f j + G j)` on `E` for `1 < p < ∞`. -/
def stokesWholeGradP {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : ι → Lp ℂ p (volume : Measure E)) (a : ι) : Lp ℂ p (volume : Measure E) :=
  ∑ j : ι, hessianMultLp hp hpt (b a) (b j) (f j + G j)

/-- Unfolding formula for `stokesWholeGradP`. -/
theorem stokesWholeGradP_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : ι → Lp ℂ p (volume : Measure E)) (a : ι) :
    stokesWholeGradP b hp hpt f G a =
      ∑ j : ι, hessianMultLp hp hpt (b a) (b j) (f j + G j) := by
  unfold stokesWholeGradP; rfl

/-- Whole-space Stokes velocity Hessian operator
`H_{i,a,c} = ∂_{b a} ∂_{b c} Δ⁻¹ (Dπ_i - f i)` on `E` for `1 < p < ∞`. -/
def stokesWholeHess {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : ι → Lp ℂ p (volume : Measure E)) (i a c : ι) : Lp ℂ p (volume : Measure E) :=
  hessianMultLp hp hpt (b a) (b c) (stokesWholeGradP b hp hpt f G i - f i)

/-- Unfolding formula for `stokesWholeHess`. -/
theorem stokesWholeHess_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : ι → Lp ℂ p (volume : Measure E)) (i a c : ι) :
    stokesWholeHess b hp hpt f G i a c =
      hessianMultLp hp hpt (b a) (b c) (stokesWholeGradP b hp hpt f G i - f i) := by
  unfold stokesWholeHess; rfl

/-- Vanishing of `stokesWholeGradP` at zero inputs. -/
@[simp]
theorem stokesWholeGradP_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (a : ι) : stokesWholeGradP b hp hpt 0 0 a = 0 := by
  simp [stokesWholeGradP]

/-- Vanishing of `stokesWholeHess` at zero inputs. -/
@[simp]
theorem stokesWholeHess_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (i a c : ι) : stokesWholeHess b hp hpt 0 0 i a c = 0 := by
  simp [stokesWholeHess]

/-- Additivity of `stokesWholeGradP` in `(f, G)`. -/
theorem stokesWholeGradP_add {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (f₁ f₂ G₁ G₂ : ι → Lp ℂ p (volume : Measure E)) (a : ι) :
    stokesWholeGradP b hp hpt (f₁ + f₂) (G₁ + G₂) a =
      stokesWholeGradP b hp hpt f₁ G₁ a + stokesWholeGradP b hp hpt f₂ G₂ a := by
  simp only [stokesWholeGradP, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show f₁ j + f₂ j + (G₁ j + G₂ j) = (f₁ j + G₁ j) + (f₂ j + G₂ j) by abel, map_add]

/-- Complex scalar homogeneity of `stokesWholeGradP` in `(f, G)`. -/
theorem stokesWholeGradP_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (c : ℂ) (f G : ι → Lp ℂ p (volume : Measure E)) (a : ι) :
    stokesWholeGradP b hp hpt (c • f) (c • G) a = c • stokesWholeGradP b hp hpt f G a := by
  simp only [stokesWholeGradP, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_add, map_smul]

/-- Additivity of `stokesWholeHess` in `(f, G)`. -/
theorem stokesWholeHess_add {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (f₁ f₂ G₁ G₂ : ι → Lp ℂ p (volume : Measure E)) (i a c : ι) :
    stokesWholeHess b hp hpt (f₁ + f₂) (G₁ + G₂) i a c =
      stokesWholeHess b hp hpt f₁ G₁ i a c + stokesWholeHess b hp hpt f₂ G₂ i a c := by
  simp only [stokesWholeHess, stokesWholeGradP_add, Pi.add_apply]
  rw [show stokesWholeGradP b hp hpt f₁ G₁ i + stokesWholeGradP b hp hpt f₂ G₂ i - (f₁ i + f₂ i) =
    (stokesWholeGradP b hp hpt f₁ G₁ i - f₁ i) +
      (stokesWholeGradP b hp hpt f₂ G₂ i - f₂ i) by abel,
    map_add]

/-- Complex scalar homogeneity of `stokesWholeHess` in `(f, G)`. -/
theorem stokesWholeHess_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (c : ℂ) (f G : ι → Lp ℂ p (volume : Measure E)) (i a d : ι) :
    stokesWholeHess b hp hpt (c • f) (c • G) i a d =
      c • stokesWholeHess b hp hpt f G i a d := by
  simp only [stokesWholeHess, stokesWholeGradP_smul, Pi.smul_apply, ← smul_sub, map_smul]

/-- Uniform `L^p` operator bound for `stokesWholeGradP` and `stokesWholeHess`. -/
theorem exists_norm_stokesWhole_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f G : ι → Lp ℂ p (volume : Measure E),
        (∀ a : ι,
          ‖stokesWholeGradP b hp hpt f G a‖ ≤ C * ∑ j : ι, (‖f j‖ + ‖G j‖)) ∧
        (∀ i a c : ι,
          ‖stokesWholeHess b hp hpt f G i a c‖ ≤ C * ∑ j : ι, (‖f j‖ + ‖G j‖)) := by
  let M : ℝ := ∑ a : ι, ∑ c : ι, ‖hessianMultLp (E := E) hp hpt (b a) (b c)‖
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hHM : ∀ a c : ι, ‖hessianMultLp (E := E) hp hpt (b a) (b c)‖ ≤ M := fun a c ↦ by
    have h1 : ‖hessianMultLp (E := E) hp hpt (b a) (b c)‖ ≤
        ∑ c' : ι, ‖hessianMultLp (E := E) hp hpt (b a) (b c')‖ :=
      Finset.single_le_sum
        (f := fun c' : ι ↦ ‖hessianMultLp (E := E) hp hpt (b a) (b c')‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ c)
    have h2 : (∑ c' : ι, ‖hessianMultLp (E := E) hp hpt (b a) (b c')‖) ≤ M :=
      Finset.single_le_sum
        (f := fun a' : ι ↦ ∑ c' : ι, ‖hessianMultLp (E := E) hp hpt (b a') (b c')‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
    exact h1.trans h2
  refine ⟨M + M * (M + 1), by positivity, fun f G ↦ ?_⟩
  have hS_nn : 0 ≤ ∑ j : ι, (‖f j‖ + ‖G j‖) :=
    Finset.sum_nonneg fun j _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hP : ∀ a : ι,
      ‖stokesWholeGradP b hp hpt f G a‖ ≤ M * ∑ j : ι, (‖f j‖ + ‖G j‖) := fun a ↦ by
    calc ‖stokesWholeGradP b hp hpt f G a‖
        ≤ ∑ j : ι, ‖hessianMultLp hp hpt (b a) (b j) (f j + G j)‖ := norm_sum_le _ _
      _ ≤ ∑ j : ι, M * (‖f j‖ + ‖G j‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          calc _ ≤ ‖hessianMultLp (E := E) hp hpt (b a) (b j)‖ * ‖f j + G j‖ :=
                  ContinuousLinearMap.le_opNorm _ _
            _ ≤ M * (‖f j‖ + ‖G j‖) :=
                mul_le_mul (hHM a j) (norm_add_le _ _) (norm_nonneg _) hM0
      _ = M * ∑ j : ι, (‖f j‖ + ‖G j‖) := (Finset.mul_sum _ _ _).symm
  have hM1 : 0 ≤ M * (M + 1) := by positivity
  refine ⟨fun a ↦ (hP a).trans (mul_le_mul_of_nonneg_right (by linarith) hS_nn), fun i a c ↦ ?_⟩
  have hfi : ‖f i‖ ≤ ∑ j : ι, (‖f j‖ + ‖G j‖) :=
    (le_add_of_nonneg_right (norm_nonneg (G i))).trans
      (Finset.single_le_sum (fun j _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ i))
  calc ‖stokesWholeHess b hp hpt f G i a c‖
      ≤ ‖hessianMultLp (E := E) hp hpt (b a) (b c)‖ *
          ‖stokesWholeGradP b hp hpt f G i - f i‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * (‖stokesWholeGradP b hp hpt f G i‖ + ‖f i‖) :=
        mul_le_mul (hHM a c) (norm_sub_le _ _) (norm_nonneg _) hM0
    _ ≤ M * (M * ∑ j : ι, (‖f j‖ + ‖G j‖) + ∑ j : ι, (‖f j‖ + ‖G j‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add (hP i) hfi) hM0
    _ = (M * (M + 1)) * ∑ j : ι, (‖f j‖ + ‖G j‖) := by ring
    _ ≤ (M + M * (M + 1)) * ∑ j : ι, (‖f j‖ + ‖G j‖) :=
        mul_le_mul_of_nonneg_right (by linarith) hS_nn

/-- Cross-exponent consistency of the whole-space Stokes operators across
`1 < p₁, p₂ < ∞`. -/
theorem stokesWhole_consistent {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁ : 1 < p₁) (hp₁t : p₁ ≠ ∞) (hp₂ : 1 < p₂) (hp₂t : p₂ ≠ ∞)
    {f G : ι → E → ℂ}
    (hf₁ : ∀ i, MemLp (f i) p₁ volume) (hf₂ : ∀ i, MemLp (f i) p₂ volume)
    (hG₁ : ∀ a, MemLp (G a) p₁ volume) (hG₂ : ∀ a, MemLp (G a) p₂ volume) :
    (∀ a : ι,
      (stokesWholeGradP b hp₁ hp₁t (fun i ↦ (hf₁ i).toLp (f i))
          (fun a ↦ (hG₁ a).toLp (G a)) a : E → ℂ) =ᵐ[volume]
        (stokesWholeGradP b hp₂ hp₂t (fun i ↦ (hf₂ i).toLp (f i))
          (fun a ↦ (hG₂ a).toLp (G a)) a : E → ℂ)) ∧
    (∀ i a c : ι,
      (stokesWholeHess b hp₁ hp₁t (fun i ↦ (hf₁ i).toLp (f i))
          (fun a ↦ (hG₁ a).toLp (G a)) i a c : E → ℂ) =ᵐ[volume]
        (stokesWholeHess b hp₂ hp₂t (fun i ↦ (hf₂ i).toLp (f i))
          (fun a ↦ (hG₂ a).toLp (G a)) i a c : E → ℂ)) := by
  let fLp₁ := fun i ↦ (hf₁ i).toLp (f i)
  let fLp₂ := fun i ↦ (hf₂ i).toLp (f i)
  let GLp₁ := fun a ↦ (hG₁ a).toLp (G a)
  let GLp₂ := fun a ↦ (hG₂ a).toLp (G a)
  have hP : ∀ a : ι,
      (stokesWholeGradP b hp₁ hp₁t fLp₁ GLp₁ a : E → ℂ) =ᵐ[volume]
        (stokesWholeGradP b hp₂ hp₂t fLp₂ GLp₂ a : E → ℂ) := fun a ↦ by
    have hterm : ∀ j : ι,
        (hessianMultLp hp₁ hp₁t (b a) (b j) (fLp₁ j + GLp₁ j) : E → ℂ) =ᵐ[volume]
          (hessianMultLp hp₂ hp₂t (b a) (b j) (fLp₂ j + GLp₂ j) : E → ℂ) := fun j ↦ by
      have h1 : fLp₁ j + GLp₁ j = ((hf₁ j).add (hG₁ j)).toLp (f j + G j) :=
        ((hf₁ j).toLp_add (hG₁ j)).symm
      have h2 : fLp₂ j + GLp₂ j = ((hf₂ j).add (hG₂ j)).toLp (f j + G j) :=
        ((hf₂ j).toLp_add (hG₂ j)).symm
      rw [h1, h2]
      exact hessianMultLp_consistent hp₁ hp₁t hp₂ hp₂t (b a) (b j)
        ((hf₁ j).add (hG₁ j)) ((hf₂ j).add (hG₂ j))
    have hall := ae_all_iff.2 hterm
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
        (fun j ↦ hessianMultLp hp₁ hp₁t (b a) (b j) (fLp₁ j + GLp₁ j)),
      Lp.coeFn_finsetSum Finset.univ
        (fun j ↦ hessianMultLp hp₂ hp₂t (b a) (b j) (fLp₂ j + GLp₂ j)),
      hall] with x h1 h2 h3
    dsimp only [stokesWholeGradP]
    rw [h1, h2, Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ h3 j
  refine ⟨hP, fun i a c ↦ ?_⟩
  let d₁ : Lp ℂ p₁ (volume : Measure E) := stokesWholeGradP b hp₁ hp₁t fLp₁ GLp₁ i - fLp₁ i
  let d₂ : Lp ℂ p₂ (volume : Measure E) := stokesWholeGradP b hp₂ hp₂t fLp₂ GLp₂ i - fLp₂ i
  let g : E → ℂ := (d₁ : E → ℂ)
  have hg_ae : g =ᵐ[volume] (d₂ : E → ℂ) := by
    filter_upwards [Lp.coeFn_sub (stokesWholeGradP b hp₁ hp₁t fLp₁ GLp₁ i) (fLp₁ i),
      Lp.coeFn_sub (stokesWholeGradP b hp₂ hp₂t fLp₂ GLp₂ i) (fLp₂ i),
      hP i, (hf₁ i).coeFn_toLp, (hf₂ i).coeFn_toLp] with x h1 h2 hp h3 h4
    change (d₁ : E → ℂ) x = (d₂ : E → ℂ) x
    dsimp only [d₁, d₂]
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, hp, h3, h4]
  have hg₁ : MemLp g p₁ volume := Lp.memLp d₁
  have hg₂ : MemLp g p₂ volume := (Lp.memLp d₂).ae_eq hg_ae.symm
  have heq₁ : d₁ = hg₁.toLp g := Lp.ext hg₁.coeFn_toLp.symm
  have heq₂ : d₂ = hg₂.toLp g := Lp.ext (hg_ae.symm.trans hg₂.coeFn_toLp.symm)
  change (hessianMultLp hp₁ hp₁t (b a) (b c) d₁ : E → ℂ) =ᵐ[volume]
    (hessianMultLp hp₂ hp₂t (b a) (b c) d₂ : E → ℂ)
  rw [heq₁, heq₂]
  exact hessianMultLp_consistent hp₁ hp₁t hp₂ hp₂t (b a) (b c) hg₁ hg₂

omit [Nontrivial E] in
private lemma schwartz_toLp_add (f g : 𝓢(E, ℂ)) :
    (f + g).toLp 2 (volume : Measure E) = f.toLp 2 volume + g.toLp 2 volume := by
  apply Lp.ext
  filter_upwards [(f + g).coeFn_toLp 2 volume, Lp.coeFn_add (f.toLp 2 volume) (g.toLp 2 volume),
    f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, add_apply]

omit [Nontrivial E] in
private lemma schwartz_toLp_neg (f : 𝓢(E, ℂ)) :
    (-f).toLp 2 (volume : Measure E) = -(f.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(-f).coeFn_toLp 2 volume, Lp.coeFn_neg (f.toLp 2 volume),
    f.coeFn_toLp 2 volume] with x h1 h2 h3
  rw [h1, h2, Pi.neg_apply, h3, neg_apply]

/-- Exact `L^2` whole-space Stokes representation for Schwartz functions on `E`. -/
theorem stokesWhole_eq_of_schwartz (w : ι → 𝓢(E, ℂ)) (pr : 𝓢(E, ℂ)) :
    let f : ι → Lp ℂ 2 (volume : Measure E) :=
      fun i ↦ (-Δ (w i) + ∂_{b i} pr).toLp 2
    let G : ι → Lp ℂ 2 (volume : Measure E) :=
      fun a ↦ (∑ j : ι, ∂_{b a} (∂_{b j} (w j))).toLp 2
    (∀ a : ι, (∂_{b a} pr).toLp 2 =
        stokesWholeGradP b (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top f G a) ∧
    (∀ i a c : ι, (∂_{b a} (∂_{b c} (w i))).toLp 2 =
        stokesWholeHess b (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top f G i a c) := by
  intro f G
  have h12 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hP : ∀ a : ι, (∂_{b a} pr).toLp 2 =
      stokesWholeGradP b h12 ENNReal.ofNat_ne_top f G a := fun a ↦ by
    apply (Lp.fourierTransformₗᵢ E ℂ).injective
    apply Lp.ext
    have hL : (Lp.fourierTransformₗᵢ E ℂ ((∂_{b a} pr).toLp 2) : E → ℂ) =ᵐ[volume]
        fun ξ ↦ (𝓕 (∂_{b a} pr) : 𝓢(E, ℂ)) ξ := by
      have h1 : Lp.fourierTransformₗᵢ E ℂ ((∂_{b a} pr).toLp 2 volume) =
          (𝓕 (∂_{b a} pr) : 𝓢(E, ℂ)).toLp 2 volume :=
        SchwartzMap.toLp_fourier_eq (∂_{b a} pr)
      exact (EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 volume ↦ (u : E → ℂ)) h1)).trans
        ((𝓕 (∂_{b a} pr) : 𝓢(E, ℂ)).coeFn_toLp 2 volume)
    have hR_term : ∀ j : ι,
        (Lp.fourierTransformₗᵢ E ℂ (hessianMultLp h12 ENNReal.ofNat_ne_top
          (b a) (b j) (f j + G j)) : E → ℂ) =ᵐ[volume]
          fun ξ ↦ hessianSymbol (b a) (b j) ξ *
            ((𝓕 (-Δ (w j) + ∂_{b j} pr +
              ∑ k : ι, ∂_{b j} (∂_{b k} (w k))) : 𝓢(E, ℂ)) ξ) := fun j ↦ by
      rw [hessianMultLp_two]
      let s_j : 𝓢(E, ℂ) := -Δ (w j) + ∂_{b j} pr +
        ∑ k : ι, ∂_{b j} (∂_{b k} (w k))
      have hfg : f j + G j = s_j.toLp 2 := (schwartz_toLp_add _ _).symm
      rw [hfg, hessianMultL2_eq]
      have hmult : Lp.fourierTransformₗᵢ E ℂ
          (Lp.fourierMultiplierCLM ℂ (hessianSymbolLp (b a) (b j))
            (s_j.toLp 2 volume)) =
          hessianSymbolLp (b a) (b j) •
            Lp.fourierTransformₗᵢ E ℂ (s_j.toLp 2 volume) :=
        Lp.fourier_fourierMultiplierCLM (hessianSymbolLp (b a) (b j)) (s_j.toLp 2 volume)
      have hF : (Lp.fourierTransformₗᵢ E ℂ
          (Lp.fourierMultiplierCLM ℂ (hessianSymbolLp (b a) (b j))
            (s_j.toLp 2 volume)) : E → ℂ) =ᵐ[volume]
          ((hessianSymbolLp (b a) (b j) •
            Lp.fourierTransformₗᵢ E ℂ (s_j.toLp 2 volume) :
              Lp ℂ 2 (volume : Measure E)) : E → ℂ) :=
        EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 volume ↦ (u : E → ℂ)) hmult)
      have hF2 : (Lp.fourierTransformₗᵢ E ℂ (s_j.toLp 2 volume) : E → ℂ) =ᵐ[volume]
          fun ξ ↦ (𝓕 s_j : 𝓢(E, ℂ)) ξ := by
        have h1 : Lp.fourierTransformₗᵢ E ℂ (s_j.toLp 2 volume) =
            (𝓕 s_j : 𝓢(E, ℂ)).toLp 2 volume := SchwartzMap.toLp_fourier_eq s_j
        exact (EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 volume ↦ (u : E → ℂ)) h1)).trans
          ((𝓕 s_j : 𝓢(E, ℂ)).coeFn_toLp 2 volume)
      filter_upwards [hF, Lp.coeFn_lpSMul (r := 2)
          (hessianSymbolLp (b a) (b j)) (Lp.fourierTransformₗᵢ E ℂ (s_j.toLp 2 volume)),
        coeFn_hessianSymbolLp (b a) (b j), hF2] with ξ h1 h2 h3 h4
      rw [h1, h2, Pi.smul_apply', h3, h4, smul_eq_mul]
    have hR : (Lp.fourierTransformₗᵢ E ℂ
        (stokesWholeGradP b h12 ENNReal.ofNat_ne_top f G a) : E → ℂ) =ᵐ[volume]
        fun ξ ↦ ∑ j : ι, hessianSymbol (b a) (b j) ξ *
          ((𝓕 (-Δ (w j) + ∂_{b j} pr +
            ∑ k : ι, ∂_{b j} (∂_{b k} (w k))) : 𝓢(E, ℂ)) ξ) := by
      dsimp only [stokesWholeGradP]
      rw [map_sum]
      filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j ↦
          Lp.fourierTransformₗᵢ E ℂ (hessianMultLp h12 ENNReal.ofNat_ne_top
            (b a) (b j) (f j + G j))),
        ae_all_iff.2 hR_term] with ξ h1 h2
      rw [h1, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ h2 j
    have hne0 : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := ae_iff.2 (by simp)
    filter_upwards [hL, hR, hne0] with ξ h1 h2 hξ0
    rw [h1, h2]
    have hnorm0 : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ0)
    have hsum_sq : (∑ j : ι, ((⟪ξ, b j⟫_ℝ : ℝ) : ℂ) ^ 2) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      have hsq : ∑ j : ι, (⟪ξ, b j⟫_ℝ) ^ 2 = ‖ξ‖ ^ 2 := by
        simpa only [real_inner_comm, Real.norm_eq_abs, sq_abs] using
          b.sum_sq_norm_inner_right ξ
      rw [← hsq]; push_cast; rfl
    have hFterm : ∀ j : ι,
        (𝓕 (-Δ (w j) + ∂_{b j} pr +
          ∑ k : ι, ∂_{b j} (∂_{b k} (w k))) : 𝓢(E, ℂ)) ξ =
        ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (𝓕 (w j) : 𝓢(E, ℂ)) ξ +
          (2 * Real.pi * Complex.I * (⟪ξ, b j⟫_ℝ : ℂ)) * (𝓕 pr : 𝓢(E, ℂ)) ξ -
          ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (⟪ξ, b j⟫_ℝ : ℂ) *
            ∑ k : ι, (⟪ξ, b k⟫_ℝ : ℂ) * (𝓕 (w k) : 𝓢(E, ℂ)) ξ := fun j ↦ by
      change (SchwartzMap.fourierTransformCLM ℂ
        (-Δ (w j) + ∂_{b j} pr + ∑ k : ι, ∂_{b j} (∂_{b k} (w k)))) ξ = _
      simp only [map_add, map_neg, map_sum, add_apply, neg_apply, sum_apply]
      change -(𝓕 (Δ (w j)) : 𝓢(E, ℂ)) ξ + (𝓕 (∂_{b j} pr) : 𝓢(E, ℂ)) ξ +
        ∑ k : ι, (𝓕 (∂_{b j} (∂_{b k} (w k))) : 𝓢(E, ℂ)) ξ = _
      simp only [SchwartzMap.fourier_laplacian_apply, SchwartzMap.fourier_lineDerivOp_apply,
        Complex.real_smul, smul_eq_mul]
      have hsum_eq : ∑ k : ι,
            -(4 * (Real.pi : ℂ) ^ 2 * ((⟪ξ, b j⟫_ℝ : ℂ) * (⟪ξ, b k⟫_ℝ : ℂ)) *
              (𝓕 (w k) : 𝓢(E, ℂ)) ξ) =
          -(4 * (Real.pi : ℂ) ^ 2 * (⟪ξ, b j⟫_ℝ : ℂ) *
            ∑ k : ι, (⟪ξ, b k⟫_ℝ : ℂ) * (𝓕 (w k) : 𝓢(E, ℂ)) ξ) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hterm_k : ∀ k : ι,
          (2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, b j⟫_ℝ : ℂ)) *
            ((2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, b k⟫_ℝ : ℂ)) * (𝓕 (w k) : 𝓢(E, ℂ)) ξ) =
          -(4 * (Real.pi : ℂ) ^ 2 * ((⟪ξ, b j⟫_ℝ : ℂ) * (⟪ξ, b k⟫_ℝ : ℂ)) *
            (𝓕 (w k) : 𝓢(E, ℂ)) ξ) := fun k ↦ by
        linear_combination (4 * (Real.pi : ℂ) ^ 2 * (⟪ξ, b j⟫_ℝ : ℂ) * (⟪ξ, b k⟫_ℝ : ℂ) *
          (𝓕 (w k) : 𝓢(E, ℂ)) ξ) * Complex.I_sq
      have hsum_rew : ∑ k : ι,
            (2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, b j⟫_ℝ : ℂ)) *
              ((2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, b k⟫_ℝ : ℂ)) * (𝓕 (w k) : 𝓢(E, ℂ)) ξ) =
          -(4 * (Real.pi : ℂ) ^ 2 * (⟪ξ, b j⟫_ℝ : ℂ) *
            ∑ k : ι, (⟪ξ, b k⟫_ℝ : ℂ) * (𝓕 (w k) : 𝓢(E, ℂ)) ξ) := by
        rw [← hsum_eq]
        exact Finset.sum_congr rfl fun k _ ↦ hterm_k k
      push_cast
      rw [hsum_rew]
      ring
    simp_rw [hFterm, hessianSymbol_apply]
    rw [SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul]
    have hsplit : ∀ j : ι,
        (((⟪ξ, b a⟫_ℝ * ⟪ξ, b j⟫_ℝ / ‖ξ‖ ^ 2 : ℝ) : ℂ)) *
          (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * (𝓕 (w j) : 𝓢(E, ℂ)) ξ +
            (2 * Real.pi * Complex.I * (⟪ξ, b j⟫_ℝ : ℂ)) * (𝓕 pr : 𝓢(E, ℂ)) ξ -
            ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (⟪ξ, b j⟫_ℝ : ℂ) *
              ∑ k : ι, (⟪ξ, b k⟫_ℝ : ℂ) * (𝓕 (w k) : 𝓢(E, ℂ)) ξ) =
        (((4 * Real.pi ^ 2 : ℝ) : ℂ) * (⟪ξ, b a⟫_ℝ : ℂ)) *
            ((⟪ξ, b j⟫_ℝ : ℂ) * (𝓕 (w j) : 𝓢(E, ℂ)) ξ) +
          ((2 * Real.pi * Complex.I * (⟪ξ, b a⟫_ℝ : ℂ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ)) *
            (𝓕 pr : 𝓢(E, ℂ)) ξ) * ((⟪ξ, b j⟫_ℝ : ℂ) ^ 2) -
          (((4 * Real.pi ^ 2 : ℝ) : ℂ) * (⟪ξ, b a⟫_ℝ : ℂ) / ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
            ∑ k : ι, (⟪ξ, b k⟫_ℝ : ℂ) * (𝓕 (w k) : 𝓢(E, ℂ)) ξ) *
            ((⟪ξ, b j⟫_ℝ : ℂ) ^ 2) := fun j ↦ by
      push_cast
      field_simp [hnorm0]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sq]
    push_cast
    field_simp [hnorm0]
    ring
  refine ⟨hP, fun i a c ↦ ?_⟩
  dsimp only [stokesWholeHess]
  rw [hessianMultLp_two, ← hP i]
  have hsub : (∂_{b i} pr).toLp 2 - f i = (Δ (w i)).toLp 2 := by
    simp only [f, schwartz_toLp_add, schwartz_toLp_neg]
    abel
  rw [hsub, hessianMultL2_eq]
  exact SchwartzMap.toLp_lineDerivOp_lineDerivOp_eq_fourierMultiplierCLM (w i) (b a) (b c)

private lemma stokesWhole_eq_of_testFunction {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (ψ : ι → 𝓓((⊤ : Opens E), ℝ)) (χ : 𝓓((⊤ : Opens E), ℝ)) :
    let Dpr : ι → Lp ℂ p (volume : Measure E) := fun a ↦
      (gradEntryC (b a)).compLpL p volume
        (lpOfTopL E E p (W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ p χ)))
    let D2w : ι → ι → ι → Lp ℂ p (volume : Measure E) := fun i a c ↦
      (hessEntryC (b a) (b c)).compLpL p volume
        (lpOfTopL E (E →L[ℝ] E) p
          (Wkp.iteratedGradient 1
            (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := p) 2 (ψ i))))
    let f := fun i ↦ -(∑ k : ι, D2w i k k) + Dpr i
    let G := fun a ↦ ∑ j : ι, D2w j a j
    (∀ a : ι, Dpr a = stokesWholeGradP b hp hpt f G a) ∧
    (∀ i a c : ι, D2w i a c = stokesWholeHess b hp hpt f G i a c) := by
  intro Dpr D2w f G
  let wS : ι → 𝓢(E, ℂ) := fun i ↦ testFunToSchwartzC (ψ i)
  let prS : 𝓢(E, ℂ) := testFunToSchwartzC χ
  let fFun : ι → E → ℂ := fun i x ↦ (-Δ (wS i) + ∂_{b i} prS) x
  let GFun : ι → E → ℂ := fun a x ↦ (∑ j : ι, ∂_{b a} (∂_{b j} (wS j))) x
  have hf_mem : ∀ q : ℝ≥0∞, ∀ i : ι, MemLp (fFun i) q volume :=
    fun q i ↦ SchwartzMap.memLp _ q volume
  have hG_mem : ∀ q : ℝ≥0∞, ∀ a : ι, MemLp (GFun a) q volume :=
    fun q a ↦ SchwartzMap.memLp _ q volume
  have hDpr_ae : ∀ a : ι,
      (Dpr a : E → ℂ) =ᵐ[volume] fun x ↦ (∂_{b a} prS) x := by
    intro a
    filter_upwards [(gradEntryC (b a)).coeFn_compLpL
        (lpOfTopL E E p (W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ p χ))),
      coeFn_lpOfTopL (W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ p χ)),
      W1p.gradient_ofTestFunctionₗ_top_ae (p := p) χ] with x h1 h2 h3
    rw [h1, h2, h3, lineDerivOp_testFunToSchwartzC, iteratedGradientTestFunction_zero]
  have hD2_ae : ∀ i a c : ι,
      (D2w i a c : E → ℂ) =ᵐ[volume] fun x ↦ (∂_{b a} (∂_{b c} (wS i))) x := by
    intro i a c
    have hgrad : (iteratedGradientTestFunctionLp (mu := volume) (Omega := ⊤) p 1 (ψ i) :
        E → (E →L[ℝ] E)) =ᵐ[volume] iteratedGradientTestFunction (ψ i) 1 :=
      (iteratedGradientTestFunctionLp_apply_ae (mu := volume) p 1 (ψ i)).filter_mono
        (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
    have hEq := Wkp.iteratedGradient_ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := p) 1 (ψ i)
    filter_upwards [(hessEntryC (b a) (b c)).coeFn_compLpL
        (lpOfTopL E (E →L[ℝ] E) p
          (Wkp.iteratedGradient 1
            (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := p) 2 (ψ i)))),
      coeFn_lpOfTopL (Wkp.iteratedGradient 1
        (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := p) 2 (ψ i))),
      (EventuallyEq.of_eq (congrArg
        (fun u : Lp (E →L[ℝ] E) p (volume.restrict ((⊤ : Opens E) : Set E)) ↦
          (u : E → (E →L[ℝ] E))) hEq)).trans hgrad] with x h1 h2 h3
    rw [h1, h2, h3, secondLineDerivOp_testFunToSchwartzC]
  have hfLp_eq : ∀ i, f i = (hf_mem p i).toLp (fFun i) := fun i ↦ by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (-(∑ k : ι, D2w i k k)) (Dpr i),
      Lp.coeFn_neg (∑ k : ι, D2w i k k),
      Lp.coeFn_finsetSum Finset.univ (fun k ↦ D2w i k k),
      ae_all_iff.2 (fun k ↦ hD2_ae i k k), hDpr_ae i, (hf_mem p i).coeFn_toLp]
      with x h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, Pi.neg_apply, h3, Finset.sum_apply, h5, h6]
    simp only [fFun, add_apply, neg_apply,
      SchwartzMap.laplacian_eq_sum b, sum_apply]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ h4 k
  have hGLp_eq : ∀ a, G a = (hG_mem p a).toLp (GFun a) := fun a ↦ by
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j ↦ D2w j a j),
      ae_all_iff.2 (fun j ↦ hD2_ae j a j), (hG_mem p a).coeFn_toLp] with x h1 h2 h3
    rw [h1, Finset.sum_apply, h3]
    simp only [GFun, sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ h2 j
  have hS := stokesWhole_eq_of_schwartz b wS prS
  have hC := stokesWhole_consistent b hp hpt (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top
    (hf_mem p) (hf_mem 2) (hG_mem p) (hG_mem 2)
  have hf2_eq : (fun i ↦ (hf_mem 2 i).toLp (fFun i)) =
      fun i ↦ (-Δ (wS i) + ∂_{b i} prS).toLp 2 := funext fun i ↦ rfl
  have hG2_eq : (fun a ↦ (hG_mem 2 a).toLp (GFun a)) =
      fun a ↦ (∑ j : ι, ∂_{b a} (∂_{b j} (wS j))).toLp 2 :=
    funext fun a ↦ rfl
  constructor
  · intro a
    apply Lp.ext
    have hfun : f = fun i ↦ (hf_mem p i).toLp (fFun i) := funext hfLp_eq
    have hGfun : G = fun a ↦ (hG_mem p a).toLp (GFun a) := funext hGLp_eq
    rw [hfun, hGfun]
    have h2 := hC.1 a
    rw [hf2_eq, hG2_eq, ← hS.1 a] at h2
    exact (hDpr_ae a).trans (((∂_{b a} prS).coeFn_toLp 2 volume).symm.trans h2.symm)
  · intro i a c
    apply Lp.ext
    have hfun : f = fun j ↦ (hf_mem p j).toLp (fFun j) := funext hfLp_eq
    have hGfun : G = fun d ↦ (hG_mem p d).toLp (GFun d) := funext hGLp_eq
    rw [hfun, hGfun]
    have h2 := hC.2 i a c
    rw [hf2_eq, hG2_eq, ← hS.2 i a c] at h2
    exact (hD2_ae i a c).trans
      (((∂_{b a} (∂_{b c} (wS i))).coeFn_toLp 2 volume).symm.trans h2.symm)

private lemma tendsto_finset_sum_zero {α G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    [ContinuousAdd G] (s : Finset α) (u : α → ℕ → G)
    (hu : ∀ j ∈ s, Tendsto (u j) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ j ∈ s, u j n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      simpa only [zero_add] using
        (hu x (Finset.mem_insert_self x s)).add (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum_apply {α G : Type*} [AddCommMonoid G] [TopologicalSpace G]
    [ContinuousAdd G] (s : Finset α) (u : α → ℕ → G) (L : α → G)
    (hu : ∀ j ∈ s, Tendsto (u j) atTop (𝓝 (L j))) :
    Tendsto (fun n ↦ ∑ j ∈ s, u j n) atTop (𝓝 (∑ j ∈ s, L j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert x s hx ih =>
      simp_rw [Finset.sum_insert hx]
      exact (hu x (Finset.mem_insert_self x s)).add
        (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))

/-- Exact whole-space Stokes representation for compactly supported real Sobolev fields
`w : ι → Wkp volume ⊤ p 2`, `pr : W1p volume ⊤ p` (`1 < p < ∞`) on `E`. -/
theorem stokesWhole_rep_real {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (w : ι → Wkp (volume : Measure E) ⊤ p 2)
    (pr : W1p (volume : Measure E) ⊤ p)
    {K : Set E} (hK : IsCompact K)
    (hw_supp : ∀ i, ∀ᵐ x ∂(volume : Measure E), x ∉ K → Wkp.value 2 (w i) x = 0)
    (hpr_supp : ∀ᵐ x ∂(volume : Measure E), x ∉ K → W1p.value pr x = 0) :
    let DprLp : ι → Lp ℂ p (volume : Measure E) := fun a ↦
      (gradEntryC (b a)).compLpL p volume (lpOfTopL E E p (W1p.gradient pr))
    let D2wLp : ι → ι → ι → Lp ℂ p (volume : Measure E) := fun i a c ↦
      (hessEntryC (b a) (b c)).compLpL p volume
        (lpOfTopL E (E →L[ℝ] E) p (Wkp.iteratedGradient 1 (w i)))
    let fLp : ι → Lp ℂ p (volume : Measure E) :=
      fun i ↦ -(∑ k : ι, D2wLp i k k) + DprLp i
    let GLp : ι → Lp ℂ p (volume : Measure E) :=
      fun a ↦ ∑ j : ι, D2wLp j a j
    (∀ a : ι, DprLp a = stokesWholeGradP b hp hpt fLp GLp a) ∧
    (∀ i a c : ι, D2wLp i a c = stokesWholeHess b hp hpt fLp GLp i a c) := by
  intro DprLp D2wLp fLp GLp
  let phi : ℕ → ContDiffBump (0 : E) := fun n ↦
    ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hphi : Tendsto (fun n ↦ (phi n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hw_supp' : ∀ i, ∀ᵐ x ∂(volume.restrict ((⊤ : Opens E) : Set E)),
      x ∉ K → Wkp.value 2 (w i) x = 0 := fun i ↦ ae_restrict_of_ae (hw_supp i)
  have hpr_jet := w1p_value_ae_eq_zero_to_jet pr hK hpr_supp
  choose ψ hψ using fun n i ↦
    Wkp.normedBumpL_mem_range_of_value_ae_eq_zero hpt (phi n) 1 (w i) hK (hw_supp' i)
  choose χ hχ using fun n ↦
    W1p.normedBumpL_mem_range_of_ae_eq_zero hpt (phi n) hK hpr_jet
  let Dprn : ℕ → ι → Lp ℂ p (volume : Measure E) := fun n a ↦
    (gradEntryC (b a)).compLpL p volume
      (lpOfTopL E E p (W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ p (χ n))))
  let D2n : ℕ → ι → ι → ι → Lp ℂ p (volume : Measure E) := fun n i a c ↦
    (hessEntryC (b a) (b c)).compLpL p volume
      (lpOfTopL E (E →L[ℝ] E) p
        (Wkp.iteratedGradient 1
          (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := p) 2 (ψ n i))))
  let fn : ℕ → ι → Lp ℂ p (volume : Measure E) :=
    fun n i ↦ -(∑ k : ι, D2n n i k k) + Dprn n i
  let Gn : ℕ → ι → Lp ℂ p (volume : Measure E) :=
    fun n a ↦ ∑ j : ι, D2n n j a j
  have hDpr_lim : ∀ a, Tendsto (fun n ↦ Dprn n a) atTop (𝓝 (DprLp a)) := fun a ↦ by
    have hgrad : Tendsto (fun n ↦ W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ p (χ n)))
        atTop (𝓝 (W1p.gradient pr)) := by
      have h1 := ((W1p.gradientL (mu := volume) (Omega := (⊤ : Opens E))
        (p := p)).continuous.tendsto pr).comp (W1p.tendsto_normedBumpL hpt hphi pr)
      rw [W1p.gradientL_apply] at h1
      refine h1.congr fun n ↦ ?_
      change W1p.gradientL (W1p.normedBumpL hpt (phi n) pr) =
        W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ p (χ n))
      rw [W1p.gradientL_apply, ← hχ n]
    have hL : Continuous (((gradEntryC (b a)).compLpL p
        (volume : Measure E)).comp (lpOfTopL E E p)) :=
      ContinuousLinearMap.continuous _
    exact (hL.tendsto _).comp hgrad
  have hD2_lim : ∀ i a c, Tendsto (fun n ↦ D2n n i a c) atTop (𝓝 (D2wLp i a c)) := fun i a c ↦ by
    have hhess : Tendsto (fun n ↦ Wkp.iteratedGradient 1
        (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := p) 2 (ψ n i)))
        atTop (𝓝 (Wkp.iteratedGradient 1 (w i))) := by
      have h1 := ((Wkp.iteratedGradientL (mu := volume) (Omega := (⊤ : Opens E))
        (p := p) 1).continuous.tendsto (w i)).comp (Wkp.tendsto_normedBumpL hpt hphi 2 (w i))
      rw [Wkp.iteratedGradientL_apply] at h1
      refine h1.congr fun n ↦ ?_
      change Wkp.iteratedGradientL 1 (Wkp.normedBumpL hpt (phi n) 2 (w i)) = _
      rw [Wkp.iteratedGradientL_apply, ← hψ n i]
    have hL : Continuous (((hessEntryC (b a) (b c)).compLpL p
        (volume : Measure E)).comp (lpOfTopL E (E →L[ℝ] E) p)) :=
      ContinuousLinearMap.continuous _
    exact (hL.tendsto _).comp hhess
  have hf_lim : ∀ i, Tendsto (fun n ↦ fn n i) atTop (𝓝 (fLp i)) := fun i ↦ by
    have hsum := tendsto_finset_sum_apply Finset.univ (fun k n ↦ D2n n i k k)
      (fun k ↦ D2wLp i k k) (fun k _ ↦ hD2_lim i k k)
    exact (hsum.neg).add (hDpr_lim i)
  have hG_lim : ∀ a, Tendsto (fun n ↦ Gn n a) atTop (𝓝 (GLp a)) := fun a ↦
    tendsto_finset_sum_apply Finset.univ (fun j n ↦ D2n n j a j)
      (fun j ↦ D2wLp j a j) (fun j _ ↦ hD2_lim j a j)
  obtain ⟨C, hC0, hC⟩ := exists_norm_stokesWhole_le b hp hpt
  have hsum_zero : Tendsto (fun n ↦ C * ∑ j : ι, (‖fn n j - fLp j‖ + ‖Gn n j - GLp j‖))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ∑ j : ι, (‖fn n j - fLp j‖ + ‖Gn n j - GLp j‖))
        atTop (𝓝 0) := by
      refine tendsto_finset_sum_zero Finset.univ
        (fun j n ↦ ‖fn n j - fLp j‖ + ‖Gn n j - GLp j‖) fun j _ ↦ ?_
      simpa only [add_zero] using (tendsto_iff_norm_sub_tendsto_zero.1 (hf_lim j)).add
        (tendsto_iff_norm_sub_tendsto_zero.1 (hG_lim j))
    simpa only [mul_zero] using h1.const_mul C
  constructor
  · intro a
    have hP_lim : Tendsto (fun n ↦ stokesWholeGradP b hp hpt (fn n) (Gn n) a) atTop
        (𝓝 (stokesWholeGradP b hp hpt fLp GLp a)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_zero
      have hsub : stokesWholeGradP b hp hpt (fn n) (Gn n) a -
            stokesWholeGradP b hp hpt fLp GLp a =
          stokesWholeGradP b hp hpt (fn n - fLp) (Gn n - GLp) a := by
        have h1 := stokesWholeGradP_add b hp hpt (fn n - fLp) fLp (Gn n - GLp) GLp a
        rw [sub_add_cancel, sub_add_cancel] at h1
        rw [h1, add_sub_cancel_right]
      rw [hsub]
      exact (hC (fn n - fLp) (Gn n - GLp)).1 a
    have hP_eq : (fun n ↦ Dprn n a) = fun n ↦ stokesWholeGradP b hp hpt (fn n) (Gn n) a :=
      funext fun n ↦ (stokesWhole_eq_of_testFunction b hp hpt (ψ n) (χ n)).1 a
    have hDpr_a := hDpr_lim a
    rw [hP_eq] at hDpr_a
    exact tendsto_nhds_unique hDpr_a hP_lim
  · intro i a c
    have hH_lim : Tendsto (fun n ↦ stokesWholeHess b hp hpt (fn n) (Gn n) i a c) atTop
        (𝓝 (stokesWholeHess b hp hpt fLp GLp i a c)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_zero
      have hsub : stokesWholeHess b hp hpt (fn n) (Gn n) i a c -
            stokesWholeHess b hp hpt fLp GLp i a c =
          stokesWholeHess b hp hpt (fn n - fLp) (Gn n - GLp) i a c := by
        have h1 := stokesWholeHess_add b hp hpt (fn n - fLp) fLp (Gn n - GLp) GLp i a c
        rw [sub_add_cancel, sub_add_cancel] at h1
        rw [h1, add_sub_cancel_right]
      rw [hsub]
      exact (hC (fn n - fLp) (Gn n - GLp)).2 i a c
    have hH_eq : (fun n ↦ D2n n i a c) = fun n ↦ stokesWholeHess b hp hpt (fn n) (Gn n) i a c :=
      funext fun n ↦ (stokesWhole_eq_of_testFunction b hp hpt (ψ n) (χ n)).2 i a c
    have hD2_iac := hD2_lim i a c
    rw [hH_eq] at hD2_iac
    exact tendsto_nhds_unique hD2_iac hH_lim

/-- Complexified whole-space Stokes representation for compactly supported
`W^{2,p} × W^{1,p}` fields (`1 < p < ∞`) on `E`, built by splitting real and imaginary parts. -/
theorem stokesWhole_rep_complex {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (wRe wIm : ι → Wkp (volume : Measure E) ⊤ p 2)
    (prRe prIm : W1p (volume : Measure E) ⊤ p)
    {K : Set E} (hK : IsCompact K)
    (hwRe_supp : ∀ i, ∀ᵐ x ∂(volume : Measure E), x ∉ K → Wkp.value 2 (wRe i) x = 0)
    (hwIm_supp : ∀ i, ∀ᵐ x ∂(volume : Measure E), x ∉ K → Wkp.value 2 (wIm i) x = 0)
    (hprRe_supp : ∀ᵐ x ∂(volume : Measure E), x ∉ K → W1p.value prRe x = 0)
    (hprIm_supp : ∀ᵐ x ∂(volume : Measure E), x ∉ K → W1p.value prIm x = 0) :
    let DprLp : ι → Lp ℂ p (volume : Measure E) := fun a ↦
      (gradEntryC (b a)).compLpL p volume (lpOfTopL E E p (W1p.gradient prRe)) +
        Complex.I • (gradEntryC (b a)).compLpL p volume (lpOfTopL E E p (W1p.gradient prIm))
    let D2wLp : ι → ι → ι → Lp ℂ p (volume : Measure E) := fun i a c ↦
      (hessEntryC (b a) (b c)).compLpL p volume
          (lpOfTopL E (E →L[ℝ] E) p (Wkp.iteratedGradient 1 (wRe i))) +
        Complex.I • (hessEntryC (b a) (b c)).compLpL p volume
          (lpOfTopL E (E →L[ℝ] E) p (Wkp.iteratedGradient 1 (wIm i)))
    let fLp : ι → Lp ℂ p (volume : Measure E) :=
      fun i ↦ -(∑ k : ι, D2wLp i k k) + DprLp i
    let GLp : ι → Lp ℂ p (volume : Measure E) :=
      fun a ↦ ∑ j : ι, D2wLp j a j
    (∀ a : ι, DprLp a = stokesWholeGradP b hp hpt fLp GLp a) ∧
    (∀ i a c : ι, D2wLp i a c = stokesWholeHess b hp hpt fLp GLp i a c) := by
  intro DprLp D2wLp fLp GLp
  have hRe := stokesWhole_rep_real b hp hpt wRe prRe hK hwRe_supp hprRe_supp
  have hIm := stokesWhole_rep_real b hp hpt wIm prIm hK hwIm_supp hprIm_supp
  let DprRe := fun a ↦ (gradEntryC (b a)).compLpL p volume (lpOfTopL E E p (W1p.gradient prRe))
  let DprIm := fun a ↦ (gradEntryC (b a)).compLpL p volume (lpOfTopL E E p (W1p.gradient prIm))
  let D2Re := fun i a c ↦
    (hessEntryC (b a) (b c)).compLpL p volume
      (lpOfTopL E (E →L[ℝ] E) p (Wkp.iteratedGradient 1 (wRe i)))
  let D2Im := fun i a c ↦
    (hessEntryC (b a) (b c)).compLpL p volume
      (lpOfTopL E (E →L[ℝ] E) p (Wkp.iteratedGradient 1 (wIm i)))
  let fRe := fun i ↦ -(∑ k : ι, D2Re i k k) + DprRe i
  let fIm := fun i ↦ -(∑ k : ι, D2Im i k k) + DprIm i
  let GRe := fun a ↦ ∑ j : ι, D2Re j a j
  let GIm := fun a ↦ ∑ j : ι, D2Im j a j
  have hf_eq : fLp = fRe + Complex.I • fIm := by
    ext1 i
    simp only [fLp, D2wLp, DprLp, fRe, fIm, D2Re, D2Im, DprRe, DprIm, Pi.add_apply, Pi.smul_apply,
      Finset.sum_add_distrib, ← Finset.smul_sum, neg_add, smul_add, smul_neg]
    abel
  have hG_eq : GLp = GRe + Complex.I • GIm := by
    ext1 a
    simp only [GLp, D2wLp, GRe, GIm, D2Re, D2Im, Pi.add_apply, Pi.smul_apply,
      Finset.sum_add_distrib, ← Finset.smul_sum]
  constructor
  · intro a
    rw [hf_eq, hG_eq, stokesWholeGradP_add, stokesWholeGradP_smul, ← hRe.1 a, ← hIm.1 a]
  · intro i a c
    rw [hf_eq, hG_eq, stokesWholeHess_add, stokesWholeHess_smul, ← hRe.2 i a c, ← hIm.2 i a c]

/-- Non-vacuity check on `EuclideanSpace ℝ (Fin 2)` with the standard orthonormal basis:
the `L^p` Stokes operators (`p = 3`) admit an explicit finite uniform norm bound and exact
Schwartz representation. -/
example :
    (∀ (_ : Fact ((1 : ℝ≥0∞) ≤ 3)),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ f G : Fin 2 → Lp ℂ 3 (volume : Measure (EuclideanSpace ℝ (Fin 2))),
          (∀ a : Fin 2,
            ‖stokesWholeGradP (EuclideanSpace.basisFun (Fin 2) ℝ)
                (by norm_num : (1 : ℝ≥0∞) < 3) ENNReal.ofNat_ne_top f G a‖ ≤
              C * ∑ j : Fin 2, (‖f j‖ + ‖G j‖)) ∧
          (∀ i a c : Fin 2,
            ‖stokesWholeHess (EuclideanSpace.basisFun (Fin 2) ℝ)
                (by norm_num : (1 : ℝ≥0∞) < 3) ENNReal.ofNat_ne_top f G i a c‖ ≤
              C * ∑ j : Fin 2, (‖f j‖ + ‖G j‖))) ∧
    (∀ (w : Fin 2 → 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (pr : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)),
      let b₂ := EuclideanSpace.basisFun (Fin 2) ℝ
      let f : Fin 2 → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
        fun i ↦ (-Δ (w i) + ∂_{b₂ i} pr).toLp 2
      let G : Fin 2 → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
        fun a ↦ (∑ j : Fin 2, ∂_{b₂ a} (∂_{b₂ j} (w j))).toLp 2
      (∀ a : Fin 2, (∂_{b₂ a} pr).toLp 2 =
          stokesWholeGradP b₂ (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top f G a) ∧
      (∀ i a c : Fin 2, (∂_{b₂ a} (∂_{b₂ c} (w i))).toLp 2 =
          stokesWholeHess b₂ (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top f G i a c)) :=
  ⟨fun _ ↦ exists_norm_stokesWhole_le (EuclideanSpace.basisFun (Fin 2) ℝ)
      (by norm_num : (1 : ℝ≥0∞) < 3) ENNReal.ofNat_ne_top,
    fun w pr ↦ stokesWhole_eq_of_schwartz (EuclideanSpace.basisFun (Fin 2) ℝ) w pr⟩

end WholeSpaceStokes

end PaperLib.Analysis.StokesOseenExterior
