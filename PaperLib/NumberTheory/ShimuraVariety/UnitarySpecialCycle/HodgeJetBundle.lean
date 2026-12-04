/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Arakelov.SlopeStability.AdelicBundle
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BruinierStirlingNorm
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CMCycleIntersection

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Height.Arakelov.Bounds
import TauCeti.NumberTheory.Height.Arakelov.Subspace.Bounds
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Non-Endomorphic Hodge-to-CM-Jet Arakelov Evaluation Bundles on Unitary Shimura Varieties

Constructs canonical non-endomorphic Arakelov vector-bundle evaluation homomorphisms
`Φ : V_src → V_tgt` between Hermitian-metrized arithmetic bundles over a number field `K` and
proves the exact non-endomorphic Bost–Arakelov slope inequality, connecting modular/Hodge section
bundles (`CMCycleIntersection`, `ColmezFaltingsHeight`, `FaltingsArakelovPair`) to truncated
CM-point Serre–Tate jet bundles carrying Bruinier–Green / Chowla–Selberg metrics
(`BruinierStirlingNorm`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Hermitian-Metrized Arakelov Vector Bundles (`HermitianArakelovBundle`)**: couples an adelic
   frame `g : (ι → K) ≃ₗ[K] (ι → K)` with a scalar archimedean Hermitian metric potential `μ ∈ ℝ`
   shifting the unimodular adelic Plücker degree by `μ * dim_K U`, proving `IsArakelovDegree`,
   slope semistability of `⊤`, `topSlope = maxSlope = μ`, metric rescaling, frame twists
   `(g ∘ h, μ)`, genuine contragredient duality `((g⁻¹)*, -μ)` with dot-product invariance, and
   real weight scaling.
2. **Non-Endomorphic Evaluation Homomorphisms (`ArakelovEvalHom`) & Bost Slope Inequality**:
   attaches to `Φ : V_src → V_tgt` its frame-conjugated matrix `frameMatrix`, intrinsic reference
   Arakelov log-height `refArakelovLogHeight`, finite-place valuation `finValuation`, reference
   archimedean Frobenius log-norm `refArchLogNorm`, and metrized log-operator norm
   `metrizedArchLogNorm = refArchLogNorm + μ_src - μ_tgt`. Proves the local-to-global splitting,
   Dedekind ideal-norm formula, composition submultiplicativity, rank-`1` and full-rank injective
   Bost–Arakelov slope inequalities `v_fin(Φ) - h_∞^met(Φ) ≤ μ̂(V_tgt) - μ̂(V_src)` (where analytic
   applications substitute an external Bergman or Petersson upper bound `h_∞^met(Φ) ≤ B_∞` to
   prevent scalar metric cancellation), and the explicit endomorphic cancellation contrast
   (`ofEndo`) where rescaling cancels identically.
3. **Hodge Section Source & CM-Point Serre–Tate Jet Target Bundles**: defines
   `hodgeSectionBundle`, `hodgeSectionBundleOfCMCycle`, `hodgeSpecIntPairing`,
   `hodgeRatPrincipalDiv`, `bruinierJetPotential`, `serreTateJetBundle`, and `hodgeToJetEvalHom`,
   proving unconditional `Spec ℤ` Artin–Whaples principal-divisor invariance via
   `rat_productFormula_log_sum_eq_zero`, conjugate-type invariance and averaged Colmez / genus-`1`
   Chowla–Selberg top-slope identities directly from `colmezFaltingsHeight`, and non-cancelling
   Bost–Arakelov covolume bounds against an external archimedean ceiling `h_∞^met(Φ) ≤ B_∞`,
   verified via non-degenerate closed `0`-binder `private example` realizations over `ℚ` and
   `QuadNeg3 ↪ CyclotomicField 12 ℚ`.

## Main definitions

* `HermitianArakelovBundle`, `HermitianArakelovBundle.degree`, `HermitianArakelovBundle.slope`,
  `HermitianArakelovBundle.topSlope`, `HermitianArakelovBundle.maxSlope`,
  `HermitianArakelovBundle.rescaleMetric`, `HermitianArakelovBundle.dual`.
* `ArakelovEvalHom`, `ArakelovEvalHom.frameMatrix`, `ArakelovEvalHom.refArakelovLogHeight`,
  `ArakelovEvalHom.finValuation`, `ArakelovEvalHom.refArchLogNorm`,
  `ArakelovEvalHom.metrizedArchLogNorm`, `ArakelovEvalHom.slopeDiff`, `ArakelovEvalHom.ofEndo`.
* `hodgeSectionBundle`, `hodgeSectionBundleOfCMCycle`, `hodgeSpecIntPairing`,
  `hodgeRatPrincipalDiv`, `bruinierJetPotential`, `serreTateJetBundle`, `hodgeToJetEvalHom`.

## Main results

* `HermitianArakelovBundle.dual_frame_dotProduct`, `HermitianArakelovBundle.instIsArakelovDegree`,
  `HermitianArakelovBundle.isSlopeSemistable_top`,
  `ArakelovEvalHom.refArakelovLogHeight_eq_refArchLogNorm_sub_finValuation`,
  `ArakelovEvalHom.finValuation_eq_log_absNorm_of_integral`,
  `ArakelovEvalHom.bost_line_slope_inequality`,
  `ArakelovEvalHom.bost_arakelov_slope_inequality_range`,
  `ArakelovEvalHom.bost_arakelov_slope_inequality`,
  `ArakelovEvalHom.ofEndo_rescaleMetric_cancel`,
  `ArakelovEvalHom.nonEndomorphic_rescaleMetrics_ne`.
* `hodgeSectionBundleOfCMCycle_principal_invariance`,
  `hodgeSectionBundle_colmez_avg_topSlope`, `hodgeSectionBundle_imagQuad_chowlaSelberg`,
  `bruinierJetPotential_chowlaSelberg_eq`,
  `normMain_eq_entropy_add_defect_add_bruinierJetPotential`,
  `hodgeToJetEvalHom_bost_chowlaSelberg_bound`, `hodgeToJetEvalHom_imagQuad_covolume_bound`.

## References

* J.-B. Bost, *Intrinsic heights of stable varieties and abelian varieties*, Duke Math. J. **82**
  (1996), no. 1, 21–70, §2.1. DOI: 10.1215/S0012-7094-96-08202-2.
* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS
  **93** (2001), 161–221, §§4.1–4.2. MR1863738.
* P. Colmez, *Périodes des variétés abéliennes à multiplication complexe*, Ann. of Math. (2)
  **138** (1993), no. 3, 625–683. DOI: 10.2307/2946559.
* J. H. Bruinier, *Borcherds Products on O(2, l) and Chern Classes of Heegner Divisors*, Lecture
  Notes in Math. **1780**, Springer, Berlin, 2002, Ch. 2–3. ISBN: 978-3-540-43320-0.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125, §§4–7.
  DOI: 10.24033/ast.1126.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, New Math. Monogr. **4**,
  Cambridge University Press, 2006. ISBN: 978-0-521-84615-8.

## Tags

Arakelov geometry, Hermitian vector bundle, Bost slope inequality, non-endomorphic evaluation,
Serre-Tate jets, Hodge bundle, Bruinier Green function, Chowla-Selberg period
-/

public section

open Finset NumberField Submodule
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.CmPeriodFormula
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.BruinierStirlingNorm
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CauchyDerivativeBound
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.CmReflexSubgroup
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CMCycleIntersection
open scoped BigOperators NumberField Real

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HodgeJetBundle

/-! ### 1. Hermitian-Metrized Adelic Arakelov Vector Bundles -/

/-- A Hermitian-metrized adelic Arakelov vector bundle over a number field `K` modeled on the
coordinate space `ι → K`, carrying a `K`-linear adelic frame trivialization `frame` and a scalar
archimedean Hermitian metric potential `metricPotential` shifting the unimodular Plücker degree
`Submodule.adelicTwistDegree frame U` by `metricPotential * finrank K U` (so every bundle is
slope-semistable with `topSlope = maxSlope = metricPotential`). -/
@[ext]
structure HermitianArakelovBundle (K ι : Type*) [Field K] where
  /-- Adelic `K`-linear frame trivialization of the underlying vector space `ι → K`. -/
  frame : (ι → K) ≃ₗ[K] (ι → K)
  /-- Scalar archimedean Hermitian metric potential `θ = μ̂(V̄)` twisting the unimodular frame. -/
  metricPotential : ℝ

namespace HermitianArakelovBundle

/-- The untwisted trivial Hermitian Arakelov bundle on `ι → K` with identity frame and zero metric
potential. -/
@[expose]
def trivial (K ι : Type*) [Field K] : HermitianArakelovBundle K ι where
  frame := LinearEquiv.refl K (ι → K)
  metricPotential := 0

/-- Canonical `Inhabited` instance for `HermitianArakelovBundle K ι`. -/
instance instInhabited (K ι : Type*) [Field K] : Inhabited (HermitianArakelovBundle K ι) :=
  ⟨trivial K ι⟩

section Algebra

variable {K ι : Type*} [Field K]

/-- Rescales the Hermitian metric of `V` by adding `δ` to its metric potential (corresponding to
multiplying the archimedean Hermitian norm by `e^(-δ)`). -/
@[expose]
def rescaleMetric (V : HermitianArakelovBundle K ι) (δ : ℝ) : HermitianArakelovBundle K ι where
  frame := V.frame
  metricPotential := V.metricPotential + δ

/-- Pre-composes the adelic frame of `V` by a `K`-linear automorphism `g`. -/
@[expose]
def twistFrame (V : HermitianArakelovBundle K ι) (g : (ι → K) ≃ₗ[K] (ι → K)) :
    HermitianArakelovBundle K ι where
  frame := g.trans V.frame
  metricPotential := V.metricPotential

private lemma pi_eq_sum_single [Fintype ι] [DecidableEq ι] (x : ι → K) :
    x = ∑ k : ι, x k • Pi.single k (1 : K) :=
  funext fun i ↦ by simp [Finset.sum_apply, Pi.single_apply]

private lemma linearEquiv_apply_eq_sum [Fintype ι] [DecidableEq ι]
    (h : (ι → K) ≃ₗ[K] (ι → K)) (x : ι → K) (j : ι) :
    h x j = ∑ k : ι, x k * h (Pi.single k 1) j := by
  conv_lhs => rw [pi_eq_sum_single x]
  simp [map_sum, map_smul, Finset.sum_apply]

/-- The Hermitian contragredient dual bundle `((g⁻¹)*, -V.metricPotential)` on a finite coordinate
index set `ι`, where `(g⁻¹)*` acts on dual coordinates `ξ` by
`((g⁻¹)* ξ) i = ∑ j, ξ j * (g⁻¹ (e_i)) j`. -/
noncomputable def dual [Finite ι] (V : HermitianArakelovBundle K ι) :
    HermitianArakelovBundle K ι where
  frame := by
    classical
    let _ := Fintype.ofFinite ι
    have hcancel : ∀ (u v : (ι → K) ≃ₗ[K] (ι → K)), (∀ y, v (u y) = y) →
        ∀ (ξ : ι → K) (i : ι),
          ∑ k : ι, (∑ j : ι, ξ j * v (Pi.single k 1) j) * u (Pi.single i 1) k = ξ i := by
      intro u v huv ξ i
      calc ∑ k : ι, (∑ j : ι, ξ j * v (Pi.single k 1) j) * u (Pi.single i 1) k
          = ∑ j : ι, ξ j * ∑ k : ι, u (Pi.single i 1) k * v (Pi.single k 1) j := by
            simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ j : ι, ξ j * (Pi.single i (1 : K) : ι → K) j := by
            refine Finset.sum_congr rfl fun j _ ↦ congrArg (ξ j * ·) ?_
            rw [← linearEquiv_apply_eq_sum v (u (Pi.single i 1)) j, huv]
        _ = ξ i := by simp [Pi.single_apply, mul_ite]
    exact
      { toFun := fun ξ i ↦ ∑ j : ι, ξ j * V.frame.symm (Pi.single i 1) j
        invFun := fun η i ↦ ∑ j : ι, η j * V.frame (Pi.single i 1) j
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp only [Pi.add_apply, add_mul, sum_add_distrib]
        map_smul' := fun _ _ ↦ funext fun _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]
        left_inv := fun ξ ↦ funext fun i ↦
          hcancel V.frame V.frame.symm V.frame.symm_apply_apply ξ i
        right_inv := fun η ↦ funext fun i ↦
          hcancel V.frame.symm V.frame V.frame.apply_symm_apply η i }
  metricPotential := -V.metricPotential

private lemma dual_frame_apply [Fintype ι] [DecidableEq ι]
    (V : HermitianArakelovBundle K ι) (ξ : ι → K) (i : ι) :
    V.dual.frame ξ i = ∑ j : ι, ξ j * V.frame.symm (Pi.single i 1) j := by
  change ∑ j ∈ (@Finset.univ ι (Fintype.ofFinite ι)),
      ξ j * V.frame.symm (@Pi.single ι (fun _ ↦ K) (fun _ ↦ inferInstance)
        (Classical.decEq ι) i 1) j = _
  rw [Subsingleton.elim (Fintype.ofFinite ι) ‹Fintype ι›]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun u ↦ ξ j * V.frame.symm u j)
    (funext fun k ↦ by simp [Pi.single_apply])

private lemma dual_frame_symm_apply [Fintype ι] [DecidableEq ι]
    (V : HermitianArakelovBundle K ι) (η : ι → K) (i : ι) :
    V.dual.frame.symm η i = ∑ j : ι, η j * V.frame (Pi.single i 1) j := by
  change ∑ j ∈ (@Finset.univ ι (Fintype.ofFinite ι)),
      η j * V.frame (@Pi.single ι (fun _ ↦ K) (fun _ ↦ inferInstance)
        (Classical.decEq ι) i 1) j = _
  rw [Subsingleton.elim (Fintype.ofFinite ι) ‹Fintype ι›]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun u ↦ η j * V.frame u j)
    (funext fun k ↦ by simp [Pi.single_apply])

/-- Weight-`w` Hermitian tensor-power scaling of `V` multiplying its metric potential by `w`. -/
@[expose]
def tensorWeight (V : HermitianArakelovBundle K ι) (w : ℝ) : HermitianArakelovBundle K ι where
  frame := V.frame
  metricPotential := w * V.metricPotential

/-- Rescaling by `0` leaves `V` unchanged. -/
@[simp]
theorem rescaleMetric_zero (V : HermitianArakelovBundle K ι) : V.rescaleMetric 0 = V := by
  ext <;> simp [rescaleMetric]

/-- Successive Hermitian metric rescalings add their potentials. -/
theorem rescaleMetric_add (V : HermitianArakelovBundle K ι) (δ₁ δ₂ : ℝ) :
    (V.rescaleMetric δ₁).rescaleMetric δ₂ = V.rescaleMetric (δ₁ + δ₂) := by
  ext <;> simp [rescaleMetric, add_assoc]

/-- Contragredient pairing invariance of `V.dual.frame`: `dotProduct (V.dual.frame ξ) (V.frame x)
= dotProduct ξ x` for all `ξ, x : ι → K`. -/
theorem dual_frame_dotProduct [Fintype ι] (V : HermitianArakelovBundle K ι) (ξ x : ι → K) :
    dotProduct (V.dual.frame ξ) (V.frame x) = dotProduct ξ x := by
  classical
  change ∑ i : ι, V.dual.frame ξ i * V.frame x i = ∑ j : ι, ξ j * x j
  simp_rw [dual_frame_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  have happ : ∑ i : ι, V.frame.symm (Pi.single i 1) j * V.frame x i = x j := by
    calc ∑ i : ι, V.frame.symm (Pi.single i 1) j * V.frame x i
        = ∑ i : ι, V.frame x i * V.frame.symm (Pi.single i 1) j :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = V.frame.symm (V.frame x) j := (linearEquiv_apply_eq_sum V.frame.symm (V.frame x) j).symm
      _ = x j := congrFun (V.frame.symm_apply_apply x) j
  rw [happ]

/-- Double Hermitian contragredient duality is involutive: `V.dual.dual = V`. -/
@[simp]
theorem dual_dual [Finite ι] (V : HermitianArakelovBundle K ι) : V.dual.dual = V := by
  classical
  let _ := Fintype.ofFinite ι
  ext x i
  · rw [dual_frame_apply V.dual x i, linearEquiv_apply_eq_sum V.frame x i]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (x j * ·) ?_
    rw [dual_frame_symm_apply]
    simp [Pi.single_apply, ite_mul]
  · simp [dual]

/-- Weight-`1` tensor scaling leaves `V` unchanged. -/
@[simp] theorem tensorWeight_one (V : HermitianArakelovBundle K ι) : V.tensorWeight 1 = V := by
  ext <;> simp [tensorWeight]

/-- Weight-`w` scaling multiplies `metricPotential` by `w`. -/
@[simp] theorem tensorWeight_metricPotential (V : HermitianArakelovBundle K ι) (w : ℝ) :
    (V.tensorWeight w).metricPotential = w * V.metricPotential := rfl

end Algebra

section DegreeAndSlope

variable {K ι : Type*} [Field K] [NumberField K] [LinearOrder ι] [Finite ι]

/-- Arakelov degree functional of `V : HermitianArakelovBundle K ι` on submodules `U ≤ (ι → K)`,
combining the Plücker adelic frame degree with the Hermitian metric potential shift. -/
@[expose] noncomputable def degree (V : HermitianArakelovBundle K ι)
    (U : Submodule K (ι → K)) : ℝ :=
  Submodule.adelicTwistDegree V.frame U + V.metricPotential * (Module.finrank K U : ℝ)

/-- Arakelov slope `μ̂_V(U) = deg_V(U) / finrank K U` of a submodule `U ≤ (ι → K)`. -/
@[expose] noncomputable def slope (V : HermitianArakelovBundle K ι)
    (U : Submodule K (ι → K)) : ℝ := Submodule.arakelovSlope V.degree U

/-- Ambient Arakelov slope `μ̂(V) = slope V ⊤` of `V`. -/
@[expose] noncomputable def topSlope (V : HermitianArakelovBundle K ι) : ℝ := V.slope ⊤

/-- Maximal Arakelov slope `μ̂_max(V) = maximalArakelovSlope V.degree ⊤` of `V`. -/
@[expose] noncomputable def maxSlope (V : HermitianArakelovBundle K ι) : ℝ :=
  Submodule.maximalArakelovSlope V.degree ⊤

/-- The Arakelov degree of the zero subspace vanishes. -/
@[simp] theorem degree_bot (V : HermitianArakelovBundle K ι) : V.degree ⊥ = 0 := by simp [degree]

/-- The Arakelov degree of the ambient space equals `V.metricPotential * finrank K (ι → K)`. -/
theorem degree_top (V : HermitianArakelovBundle K ι) :
    V.degree ⊤ = V.metricPotential * (Module.finrank K (ι → K) : ℝ) := by simp [degree, finrank_top]

/-- Every submodule `U ≤ (ι → K)` satisfies `V.degree U ≤ V.metricPotential * finrank K U`. -/
theorem degree_le_metricPotential_mul_finrank (V : HermitianArakelovBundle K ι)
    (U : Submodule K (ι → K)) : V.degree U ≤ V.metricPotential * (Module.finrank K U : ℝ) := by
  have hnp := Submodule.adelicTwistDegree_nonpos V.frame U; rw [degree]; linarith

/-- Every `HermitianArakelovBundle K ι` defines a supermodular, Northcott upper-finite
`Submodule.IsArakelovDegree` functional on `ι → K`. -/
instance instIsArakelovDegree (V : HermitianArakelovBundle K ι) :
    Submodule.IsArakelovDegree V.degree where
  map_bot := V.degree_bot
  supermodular U W := by
    have hsm := (Submodule.instIsArakelovDegreeAdelicTwist V.frame).supermodular U W
    have hrk : (Module.finrank K (U ⊔ W : Submodule K (ι → K)) : ℝ) +
        (Module.finrank K (U ⊓ W : Submodule K (ι → K)) : ℝ) =
        (Module.finrank K U : ℝ) + (Module.finrank K W : ℝ) := by
      exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U W
    have hmul := congrArg (V.metricPotential * ·) hrk
    rw [mul_add, mul_add] at hmul; simp only [degree]; linarith
  finite_ge c := by
    refine ((Submodule.instIsArakelovDegreeAdelicTwist V.frame).finite_ge
      (c - |V.metricPotential| * (Module.finrank K (ι → K) : ℝ))).subset fun U hU ↦ ?_
    simp only [Set.mem_ofPred_eq, degree] at hU ⊢
    have hrk_le : (Module.finrank K U : ℝ) ≤ (Module.finrank K (ι → K) : ℝ) := by
      exact_mod_cast U.finrank_le
    linarith [(mul_le_mul_of_nonneg_right (le_abs_self V.metricPotential) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hrk_le (abs_nonneg V.metricPotential))]

/-- For every nonzero submodule `U ≤ (ι → K)`, `V.slope U` equals the untwisted Plücker adelic
slope plus `V.metricPotential`. -/
theorem slope_eq_adelicSlope_add (V : HermitianArakelovBundle K ι) {U : Submodule K (ι → K)}
    (hU : U ≠ ⊥) :
    V.slope U = Submodule.arakelovSlope (Submodule.adelicTwistDegree V.frame) U +
      V.metricPotential := by
  have hpos : (0 : ℝ) < (Module.finrank K U : ℝ) := by
    exact_mod_cast Submodule.one_le_finrank_iff.mpr hU
  rw [slope, Submodule.arakelovSlope_def, Submodule.arakelovSlope_def, degree, add_div,
    mul_div_cancel_right₀ V.metricPotential hpos.ne']

/-- When `ι` is nonempty, the ambient Arakelov slope `V.topSlope` equals `V.metricPotential`. -/
@[simp] theorem topSlope_eq [Nonempty ι] (V : HermitianArakelovBundle K ι) :
    V.topSlope = V.metricPotential := by
  rw [topSlope, slope_eq_adelicSlope_add V (top_ne_bot : (⊤ : Submodule K (ι → K)) ≠ ⊥),
    Submodule.arakelovSlope_adelicTwistDegree_top, zero_add]

/-- Every nonempty Hermitian-metrized adelic bundle `V` is slope-semistable on `⊤`. -/
theorem isSlopeSemistable_top [Nonempty ι] (V : HermitianArakelovBundle K ι) :
    Submodule.IsSlopeSemistable V.degree ⊤ := by
  rw [Submodule.isSlopeSemistable_iff]
  refine ⟨top_ne_bot, fun U hU _ ↦ ?_⟩
  change V.slope U ≤ V.topSlope
  rw [V.slope_eq_adelicSlope_add hU, V.topSlope_eq, Submodule.arakelovSlope_def]
  linarith [div_nonpos_of_nonpos_of_nonneg (Submodule.adelicTwistDegree_nonpos V.frame U)
    (Nat.cast_nonneg (α := ℝ) (Module.finrank K U))]

/-- When `ι` is nonempty, every nonzero submodule `U ≤ (ι → K)` has slope at most `V.topSlope`. -/
theorem slope_le_topSlope [Nonempty ι] (V : HermitianArakelovBundle K ι)
    {U : Submodule K (ι → K)} (hU : U ≠ ⊥) : V.slope U ≤ V.topSlope :=
  (Submodule.isSlopeSemistable_iff.mp V.isSlopeSemistable_top).2 U hU le_top

/-- When `ι` is nonempty, `V.maxSlope` coincides with `V.metricPotential`. -/
@[simp] theorem maxSlope_eq [Nonempty ι] (V : HermitianArakelovBundle K ι) :
    V.maxSlope = V.metricPotential := by
  rw [maxSlope, (Submodule.isSlopeSemistable_iff_maximalArakelovSlope_eq
    (top_ne_bot : (⊤ : Submodule K (ι → K)) ≠ ⊥)).mp V.isSlopeSemistable_top]
  exact V.topSlope_eq

/-- Metric rescaling shifts submodule degrees by `δ * finrank K U`. -/
theorem rescaleMetric_degree (V : HermitianArakelovBundle K ι) (δ : ℝ) (U : Submodule K (ι → K)) :
    (V.rescaleMetric δ).degree U = V.degree U + δ * (Module.finrank K U : ℝ) := by
  simp only [degree, rescaleMetric]; ring

/-- Metric rescaling shifts the slope of every nonzero submodule by `+ δ`. -/
theorem rescaleMetric_slope (V : HermitianArakelovBundle K ι) (δ : ℝ)
    {U : Submodule K (ι → K)} (hU : U ≠ ⊥) : (V.rescaleMetric δ).slope U = V.slope U + δ := by
  rw [slope_eq_adelicSlope_add _ hU, slope_eq_adelicSlope_add _ hU]; simp only [rescaleMetric]; ring

/-- Metric rescaling shifts `topSlope` by `+ δ`. -/
theorem rescaleMetric_topSlope [Nonempty ι] (V : HermitianArakelovBundle K ι) (δ : ℝ) :
    (V.rescaleMetric δ).topSlope = V.topSlope + δ := by simp [rescaleMetric]

/-- Frame twisting preserves `topSlope`. -/
theorem twistFrame_topSlope [Nonempty ι] (V : HermitianArakelovBundle K ι)
    (g : (ι → K) ≃ₗ[K] (ι → K)) : (V.twistFrame g).topSlope = V.topSlope := by simp [twistFrame]

/-- Hermitian duality negates `topSlope`. -/
theorem dual_topSlope [Nonempty ι] (V : HermitianArakelovBundle K ι) :
    V.dual.topSlope = -V.topSlope := by simp [dual]

/-- Weight-`w` tensor scaling multiplies `topSlope` by `w`. -/
theorem tensorWeight_topSlope [Nonempty ι] (V : HermitianArakelovBundle K ι) (w : ℝ) :
    (V.tensorWeight w).topSlope = w * V.topSlope := by simp [tensorWeight]

end DegreeAndSlope

end HermitianArakelovBundle

/-! ### 2. Non-Endomorphic Arakelov Evaluation Homomorphisms and Bost's Slope Inequality -/

/-- A non-endomorphic Arakelov vector-bundle evaluation homomorphism `Φ : V_src → V_tgt` between
two Hermitian-metrized arithmetic bundles over a number field `K`. -/
@[ext]
structure ArakelovEvalHom (K ι_src ι_tgt : Type*) [Field K] where
  /-- Source Hermitian-metrized arithmetic bundle `V_src`. -/
  src : HermitianArakelovBundle K ι_src
  /-- Target Hermitian-metrized arithmetic bundle `V_tgt`. -/
  tgt : HermitianArakelovBundle K ι_tgt
  /-- Underlying `K`-linear evaluation homomorphism `V_src →ₗ[K] V_tgt`. -/
  toLinearMap : (ι_src → K) →ₗ[K] (ι_tgt → K)

namespace ArakelovEvalHom

section Constructors

variable {K ι ι_src ι_mid ι_tgt : Type*} [Field K]

/-- The identity Arakelov evaluation homomorphism on `V`. -/
@[expose] def id (V : HermitianArakelovBundle K ι) : ArakelovEvalHom K ι ι := ⟨V, V, LinearMap.id⟩

/-- Packages an endomorphism `f` on a single Hermitian bundle `V` as an `ArakelovEvalHom`. -/
@[expose] def ofEndo (V : HermitianArakelovBundle K ι) (f : (ι → K) →ₗ[K] (ι → K)) :
    ArakelovEvalHom K ι ι := ⟨V, V, f⟩

/-- Independently rescales the source metric by `δ_src` and the target metric by `δ_tgt`. -/
@[expose] def rescaleMetrics (Φ : ArakelovEvalHom K ι_src ι_tgt) (δ_src δ_tgt : ℝ) :
    ArakelovEvalHom K ι_src ι_tgt :=
  ⟨Φ.src.rescaleMetric δ_src, Φ.tgt.rescaleMetric δ_tgt, Φ.toLinearMap⟩

/-- Composes two composable Arakelov evaluation homomorphisms `Ψ : V_mid → V_tgt` and `Φ`. -/
@[expose] def comp (Ψ : ArakelovEvalHom K ι_mid ι_tgt) (Φ : ArakelovEvalHom K ι_src ι_mid) :
    ArakelovEvalHom K ι_src ι_tgt := ⟨Φ.src, Ψ.tgt, Ψ.toLinearMap.comp Φ.toLinearMap⟩

/-- Right-identity law for `ArakelovEvalHom.comp`. -/
@[simp] theorem comp_id (Φ : ArakelovEvalHom K ι_src ι_tgt) : Φ.comp (id Φ.src) = Φ := by
  ext <;> simp [comp, id]

/-- Left-identity law for `ArakelovEvalHom.comp`. -/
@[simp] theorem id_comp (Φ : ArakelovEvalHom K ι_src ι_tgt) : (id Φ.tgt).comp Φ = Φ := by
  ext <;> simp [comp, id]

end Constructors

section FrameMatrix

variable {K ι_src ι_tgt : Type*} [Field K]

/-- The frame-conjugated coordinate matrix `M_Φ = g_tgt ∘ Φ ∘ g_src⁻¹ : Matrix ι_tgt ι_src K`. -/
@[expose] noncomputable def frameMatrix [LinearOrder ι_src] (Φ : ArakelovEvalHom K ι_src ι_tgt) :
    Matrix ι_tgt ι_src K :=
  fun j i ↦ Φ.tgt.frame (Φ.toLinearMap (Φ.src.frame.symm (Pi.single i 1))) j

/-- Independent Hermitian metric rescalings leave `frameMatrix` unchanged. -/
@[simp] theorem rescaleMetrics_frameMatrix [LinearOrder ι_src] (Φ : ArakelovEvalHom K ι_src ι_tgt)
    (δ_src δ_tgt : ℝ) : (Φ.rescaleMetrics δ_src δ_tgt).frameMatrix = Φ.frameMatrix := rfl

/-- Matrix-vector multiplication by `Φ.frameMatrix` conjugates `Φ.toLinearMap` between frames. -/
theorem frameMatrix_mulVec [LinearOrder ι_src] [Fintype ι_src] (Φ : ArakelovEvalHom K ι_src ι_tgt)
    (x : ι_src → K) : Φ.frameMatrix.mulVec (Φ.src.frame x) = Φ.tgt.frame (Φ.toLinearMap x) := by
  have hsum : Φ.src.frame x = ∑ i : ι_src, (Φ.src.frame x i) • Pi.single i (1 : K) :=
    funext fun k ↦ by simp [Finset.sum_apply, Pi.single_apply]
  have hx : x = ∑ i : ι_src, (Φ.src.frame x i) • Φ.src.frame.symm (Pi.single i 1) := by
    calc x = Φ.src.frame.symm (Φ.src.frame x) := (Φ.src.frame.symm_apply_apply x).symm
      _ = Φ.src.frame.symm (∑ i : ι_src, (Φ.src.frame x i) • Pi.single i (1 : K)) :=
        congrArg Φ.src.frame.symm hsum
      _ = ∑ i : ι_src, (Φ.src.frame x i) • Φ.src.frame.symm (Pi.single i 1) := by
        simp [map_sum, map_smul]
  ext j; rw [Matrix.mulVec, dotProduct]; conv_rhs => rw [hx]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, frameMatrix]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Matrix multiplication law for `frameMatrix` under composition with compatible middle frames. -/
theorem comp_frameMatrix {ι_mid : Type*} [LinearOrder ι_src] [LinearOrder ι_mid] [Fintype ι_mid]
    (Ψ : ArakelovEvalHom K ι_mid ι_tgt) (Φ : ArakelovEvalHom K ι_src ι_mid)
    (hframe : Ψ.src.frame = Φ.tgt.frame) :
    (Ψ.comp Φ).frameMatrix = Ψ.frameMatrix * Φ.frameMatrix := by
  ext j i; rw [Matrix.mul_apply]
  have hval := congrFun (Ψ.frameMatrix_mulVec (Φ.toLinearMap (Φ.src.frame.symm (Pi.single i 1)))) j
  rw [hframe, Matrix.mulVec, dotProduct] at hval
  simpa only [comp, frameMatrix, LinearMap.comp_apply] using hval.symm

/-- Injectivity of `Φ.toLinearMap` on a nonempty source ensures `Φ.frameMatrix` is nonzero. -/
theorem frameMatrix_ne_zero_of_injective [LinearOrder ι_src] [Nonempty ι_src]
    (Φ : ArakelovEvalHom K ι_src ι_tgt) (hinj : Function.Injective Φ.toLinearMap) :
    (fun q : ι_tgt × ι_src ↦ Φ.frameMatrix q.1 q.2) ≠ 0 := by
  intro h0; obtain ⟨i₀⟩ := ‹Nonempty ι_src›
  have hvec : Φ.tgt.frame (Φ.toLinearMap (Φ.src.frame.symm (Pi.single i₀ 1))) = 0 :=
    funext fun j ↦ congrFun h0 (j, i₀)
  have h2 : Φ.src.frame.symm (Pi.single i₀ (1 : K)) = 0 :=
    hinj (by simpa using Φ.tgt.frame.injective (by simpa using hvec))
  have h4 := congrFun (Φ.src.frame.symm.injective (h2.trans (map_zero _).symm)) i₀
  simp at h4

end FrameMatrix

section MatrixHeights

variable {K ι_src ι_tgt : Type*} [Field K] [NumberField K] [LinearOrder ι_src]

/-- Finite-place logarithmic jet valuation `v_fin(Φ) = -log ∏'_v sup_{j,i} |M_Φ(j, i)|_v`. -/
@[expose] noncomputable def finValuation (Φ : ArakelovEvalHom K ι_src ι_tgt) : ℝ :=
  -Real.log (∏ᶠ v : NumberField.FinitePlace K, ⨆ q : ι_tgt × ι_src, v (Φ.frameMatrix q.1 q.2))

/-- Independent Hermitian metric rescalings leave `finValuation` unchanged. -/
@[simp] theorem rescaleMetrics_finValuation (Φ : ArakelovEvalHom K ι_src ι_tgt) (δ_src δ_tgt : ℝ) :
    (Φ.rescaleMetrics δ_src δ_tgt).finValuation = Φ.finValuation := rfl

variable [Finite ι_src] [Finite ι_tgt]

/-- Intrinsic reference-frame Arakelov logarithmic height of `Φ.frameMatrix`. -/
@[expose] noncomputable def refArakelovLogHeight (Φ : ArakelovEvalHom K ι_src ι_tgt) : ℝ :=
  TauCeti.arakelovLogHeight (fun q : ι_tgt × ι_src ↦ Φ.frameMatrix q.1 q.2)

/-- Reference-frame archimedean Frobenius logarithmic operator norm `h_∞^ref(Φ)`. -/
@[expose] noncomputable def refArchLogNorm (Φ : ArakelovEvalHom K ι_src ι_tgt) : ℝ :=
  let _ := Fintype.ofFinite (ι_tgt × ι_src)
  ∑ w : NumberField.InfinitePlace K,
    ((w.mult : ℝ) / 2) * Real.log (∑ q : ι_tgt × ι_src, ‖w.embedding (Φ.frameMatrix q.1 q.2)‖ ^ 2)

/-- Metrized archimedean logarithmic operator norm `h_∞^met(Φ) = h_∞^ref(Φ) + μ_src - μ_tgt`. -/
@[expose] noncomputable def metrizedArchLogNorm (Φ : ArakelovEvalHom K ι_src ι_tgt) : ℝ :=
  Φ.refArchLogNorm + Φ.src.metricPotential - Φ.tgt.metricPotential

/-- The reference Arakelov log-height of `Φ` is always nonnegative. -/
theorem refArakelovLogHeight_nonneg (Φ : ArakelovEvalHom K ι_src ι_tgt) :
    0 ≤ Φ.refArakelovLogHeight := TauCeti.arakelovLogHeight_nonneg _

/-- Independent Hermitian metric rescalings leave `refArchLogNorm` unchanged. -/
@[simp] theorem rescaleMetrics_refArchLogNorm (Φ : ArakelovEvalHom K ι_src ι_tgt)
    (δ_src δ_tgt : ℝ) : (Φ.rescaleMetrics δ_src δ_tgt).refArchLogNorm = Φ.refArchLogNorm := rfl

/-- Independent Hermitian metric rescalings leave `refArakelovLogHeight` unchanged. -/
@[simp] theorem rescaleMetrics_refArakelovLogHeight (Φ : ArakelovEvalHom K ι_src ι_tgt)
    (δ_src δ_tgt : ℝ) :
    (Φ.rescaleMetrics δ_src δ_tgt).refArakelovLogHeight = Φ.refArakelovLogHeight := rfl

/-- Independent Hermitian metric rescalings shift `metrizedArchLogNorm` by `δ_src - δ_tgt`. -/
theorem rescaleMetrics_metrizedArchLogNorm (Φ : ArakelovEvalHom K ι_src ι_tgt) (δ_src δ_tgt : ℝ) :
    (Φ.rescaleMetrics δ_src δ_tgt).metrizedArchLogNorm =
      Φ.metrizedArchLogNorm + δ_src - δ_tgt := by
  rw [metrizedArchLogNorm, metrizedArchLogNorm, rescaleMetrics_refArchLogNorm]
  simp only [rescaleMetrics, HermitianArakelovBundle.rescaleMetric]; ring

omit [NumberField K] in
private lemma sum_norm_sq_pos_of_ne_zero {α : Type*} [Fintype α] {y : α → K} (hy : y ≠ 0)
    (w : NumberField.InfinitePlace K) : 0 < ∑ q : α, ‖w.embedding (y q)‖ ^ 2 := by
  obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hy
  have hterm : 0 < ‖w.embedding (y q₀)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun hz ↦ hq₀ (w.embedding.injective (by simpa using hz)))
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun q ↦ ‖w.embedding (y q)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q₀))

private lemma finprod_iSup_pos_of_ne_zero {α : Type*} [Finite α] {y : α → K} (hy : y ≠ 0) :
    0 < ∏ᶠ v : NumberField.FinitePlace K, ⨆ q : α, v (y q) := by
  rw [finprod_eq_prod _ (NumberField.FinitePlace.hasFiniteMulSupport_iSup hy)]
  refine Finset.prod_pos fun v _ ↦ ?_
  obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hy
  exact lt_of_lt_of_le (v.val.pos hq₀) (Finite.le_ciSup_of_le q₀ le_rfl)

/-- **Exact Local-to-Global Splitting**: for every nonzero evaluation homomorphism `Φ`,
`h_Ar^ref(Φ) = h_∞^ref(Φ) - v_fin(Φ)`. -/
theorem refArakelovLogHeight_eq_refArchLogNorm_sub_finValuation (Φ : ArakelovEvalHom K ι_src ι_tgt)
    (hne : (fun q : ι_tgt × ι_src ↦ Φ.frameMatrix q.1 q.2) ≠ 0) :
    Φ.refArakelovLogHeight = Φ.refArchLogNorm - Φ.finValuation := by
  let _ := Fintype.ofFinite (ι_tgt × ι_src)
  set y : ι_tgt × ι_src → K := fun q ↦ Φ.frameMatrix q.1 q.2
  have hterm : ∀ w : NumberField.InfinitePlace K,
      0 < (∑ q : ι_tgt × ι_src, ‖w.embedding (y q)‖ ^ 2) ^ ((w.mult : ℝ) / 2) := fun w ↦
    Real.rpow_pos_of_pos (sum_norm_sq_pos_of_ne_zero hne w) _
  have harch_pos := Finset.prod_pos fun w (_ : w ∈ Finset.univ) ↦ hterm w
  have hfin_pos := finprod_iSup_pos_of_ne_zero hne
  rw [refArakelovLogHeight, TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight,
    TauCeti.arakelovMulHeight_eq hne, Real.log_mul harch_pos.ne' hfin_pos.ne',
    Real.log_prod fun w _ ↦ (hterm w).ne']
  have hsum : ∑ w : NumberField.InfinitePlace K,
      Real.log ((∑ q : ι_tgt × ι_src, ‖w.embedding (y q)‖ ^ 2) ^ ((w.mult : ℝ) / 2)) =
      Φ.refArchLogNorm :=
    Finset.sum_congr rfl fun w _ ↦ Real.log_rpow (sum_norm_sq_pos_of_ne_zero hne w) _
  rw [hsum, finValuation]; ring

/-- **Dedekind-Domain Ideal-Norm Valuation Identity**: if `Φ.frameMatrix` has algebraic integer
entries `A ≠ 0`, then `Φ.finValuation = log N((A))`. -/
theorem finValuation_eq_log_absNorm_of_integral (Φ : ArakelovEvalHom K ι_src ι_tgt)
    (A : ι_tgt × ι_src → 𝓞 K) (hA : A ≠ 0)
    (hmat : ∀ q : ι_tgt × ι_src, Φ.frameMatrix q.1 q.2 = (A q : K)) :
    Φ.finValuation = Real.log ((Ideal.span (Set.range A)).absNorm : ℝ) := by
  have hprod := NumberField.absNorm_mul_finprod_finitePlace_eq_one hA
  have hspan_ne : Ideal.span (Set.range A) ≠ ⊥ := fun hbot ↦ hA <| funext fun q ↦
    (Ideal.mem_bot (R := 𝓞 K)).mp (hbot ▸ Ideal.subset_span ⟨q, rfl⟩)
  have hnorm_pos : (0 : ℝ) < ((Ideal.span (Set.range A)).absNorm : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hspan_ne)
  have hA' : (fun q : ι_tgt × ι_src ↦ (A q : K)) ≠ 0 := fun hz ↦ hA <| funext fun q ↦
    FaithfulSMul.algebraMap_injective (𝓞 K) K (by simpa using congrFun hz q)
  have hfin_pos := finprod_iSup_pos_of_ne_zero hA'
  have hlog : Real.log ((Ideal.span (Set.range A)).absNorm : ℝ) +
      Real.log (∏ᶠ v : NumberField.FinitePlace K, ⨆ q : ι_tgt × ι_src, v (A q : K)) = 0 := by
    rw [← Real.log_mul hnorm_pos.ne' hfin_pos.ne', hprod, Real.log_one]
  rw [finValuation]; simp_rw [hmat]; linarith

/-- **Submultiplicativity of Reference Arakelov Log-Height under Composition**. -/
theorem comp_refArakelovLogHeight_le {ι_mid : Type*} [LinearOrder ι_mid] [Finite ι_mid]
    (Ψ : ArakelovEvalHom K ι_mid ι_tgt) (Φ : ArakelovEvalHom K ι_src ι_mid)
    (hframe : Ψ.src.frame = Φ.tgt.frame) :
    (Ψ.comp Φ).refArakelovLogHeight ≤ Ψ.refArakelovLogHeight + Φ.refArakelovLogHeight := by
  let _ := Fintype.ofFinite ι_mid
  rw [refArakelovLogHeight, refArakelovLogHeight, refArakelovLogHeight, comp_frameMatrix Ψ Φ hframe]
  exact Matrix.arakelovLogHeight_mul_le Ψ.frameMatrix Φ.frameMatrix

end MatrixHeights

section BostSlopeInequality

variable {K ι_src ι_tgt : Type*} [Field K] [NumberField K]
  [LinearOrder ι_src] [Finite ι_src] [LinearOrder ι_tgt] [Finite ι_tgt]

/-- Target-minus-source Arakelov slope difference `μ̂(V_tgt) - μ̂(V_src)` of `Φ`. -/
@[expose]
noncomputable def slopeDiff (Φ : ArakelovEvalHom K ι_src ι_tgt) : ℝ :=
  Φ.tgt.topSlope - Φ.src.topSlope

/-- **Exact Non-Endomorphic Covolume Decomposition**: for every nonzero evaluation homomorphism `Φ`
between nonempty bundles, `v_fin(Φ) - h_∞^met(Φ) = (μ̂(V_tgt) - μ̂(V_src)) - h_Ar^ref(Φ)`. Note
that because `metrizedArchLogNorm = refArchLogNorm + (μ̂(V_src) - μ̂(V_tgt))`, the scalar metric
potentials cancel algebraically across both sides, reducing the identity to the exact local-global
splitting `refArakelovLogHeight = refArchLogNorm - finValuation` of `frameMatrix`. -/
theorem finValuation_sub_metrizedArchLogNorm_eq [Nonempty ι_src] [Nonempty ι_tgt]
    (Φ : ArakelovEvalHom K ι_src ι_tgt)
    (hne : (fun q : ι_tgt × ι_src ↦ Φ.frameMatrix q.1 q.2) ≠ 0) :
    Φ.finValuation - Φ.metrizedArchLogNorm = Φ.slopeDiff - Φ.refArakelovLogHeight := by
  have hsplit := Φ.refArakelovLogHeight_eq_refArchLogNorm_sub_finValuation hne
  rw [metrizedArchLogNorm, slopeDiff, HermitianArakelovBundle.topSlope_eq,
    HermitianArakelovBundle.topSlope_eq]
  linarith

private lemma arakelovLogHeight_pi_single_one (i : ι_src) :
    TauCeti.arakelovLogHeight (Pi.single (M := fun _ ↦ K) i (1 : K)) = 0 := by
  classical
  let _ := Fintype.ofFinite ι_src
  let y : ι_src → 𝓞 K := fun j ↦ if j = i then 1 else 0
  have hcoe : (fun j ↦ (y j : K)) = Pi.single (M := fun _ ↦ K) i (1 : K) :=
    funext fun j ↦ by by_cases h : j = i <;> simp [y, h]
  have hspan : Ideal.span (Set.range y) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, by simp [y]⟩) isUnit_one
  have hmul := TauCeti.arakelovMulHeight_mul_absNorm_span_range y
  rw [hcoe, hspan, Ideal.absNorm_top, Nat.cast_one, mul_one] at hmul
  have harch : ∏ w : NumberField.InfinitePlace K,
      (∑ j : ι_src, ‖w.embedding (Pi.single (M := fun _ ↦ K) i (1 : K) j)‖ ^ 2) ^
        ((w.mult : ℝ) / 2) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by
      have hsum : ∑ j : ι_src, ‖w.embedding (Pi.single (M := fun _ ↦ K) i (1 : K) j)‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro _ _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum, Real.one_rpow]
  have hhm : TauCeti.arakelovMulHeight (Pi.single (M := fun _ ↦ K) i (1 : K)) = 1 := by
    rw [hmul, ← harch]
    exact Finset.prod_congr rfl fun _ _ ↦ congrArg (· ^ _)
      (Finset.sum_congr rfl fun j _ ↦ by rw [congrFun hcoe j])
  rw [TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight, hhm, Real.log_one]

/-- **Rank-`1` Line-Subbundle Bost–Arakelov Slope Inequality**: for any `x` with `Φ x ≠ 0`,
`μ̂(V_src, K x) + v_fin(Φ) ≤ μ̂(V_tgt, K Φ x) + h_∞^met(Φ)`. -/
theorem bost_line_slope_inequality (Φ : ArakelovEvalHom K ι_src ι_tgt)
    {x : ι_src → K} (hΦx : Φ.toLinearMap x ≠ 0) :
    Φ.src.slope (K ∙ x) + Φ.finValuation ≤
      Φ.tgt.slope (K ∙ Φ.toLinearMap x) + Φ.metrizedArchLogNorm := by
  let _ := Fintype.ofFinite ι_src
  have hx : x ≠ 0 := fun h0 ↦ hΦx (by rw [h0, map_zero])
  have hne : (fun q : ι_tgt × ι_src ↦ Φ.frameMatrix q.1 q.2) ≠ 0 := fun h0 ↦ by
    have hmv := Φ.frameMatrix_mulVec x
    have hzero : Φ.frameMatrix.mulVec (Φ.src.frame x) = 0 := funext fun j ↦ by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [show Φ.frameMatrix j i = 0 from congrFun h0 (j, i), zero_mul]
    rw [hzero] at hmv; exact hΦx (Φ.tgt.frame.injective (by simpa using hmv.symm))
  have hLsrc_ne : (K ∙ x : Submodule K (ι_src → K)) ≠ ⊥ := fun h ↦
    hx ((Submodule.mem_bot K).mp (h ▸ Submodule.mem_span_singleton_self x))
  have hLtgt_ne : (K ∙ Φ.toLinearMap x : Submodule K (ι_tgt → K)) ≠ ⊥ := fun h ↦
    hΦx ((Submodule.mem_bot K).mp (h ▸ Submodule.mem_span_singleton_self (Φ.toLinearMap x)))
  have hmap_src : (K ∙ x).map Φ.src.frame.toLinearMap = K ∙ (Φ.src.frame x) := by
    rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]
  have hmap_tgt : (K ∙ Φ.toLinearMap x).map Φ.tgt.frame.toLinearMap =
      K ∙ (Φ.tgt.frame (Φ.toLinearMap x)) := by
    rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]
  have hlin := TauCeti.arakelovLogHeight_linearMap_apply_le
    (fun q : ι_tgt × ι_src ↦ Φ.frameMatrix q.1 q.2) (Φ.src.frame x)
  rw [show (fun j : ι_tgt ↦ ∑ i : ι_src, Φ.frameMatrix j i * Φ.src.frame x i) =
    Φ.tgt.frame (Φ.toLinearMap x) from Φ.frameMatrix_mulVec x] at hlin
  have hsrc_slope : Φ.src.slope (K ∙ x) =
      -TauCeti.arakelovLogHeight (Φ.src.frame x) + Φ.src.metricPotential := by
    rw [Φ.src.slope_eq_adelicSlope_add hLsrc_ne, Submodule.arakelovSlope_def,
      finrank_span_singleton hx, Nat.cast_one, div_one, Submodule.adelicTwistDegree_def, hmap_src,
      Submodule.relativeSubspaceArakelovLogHeight_span_singleton]
  have htgt_slope : Φ.tgt.slope (K ∙ Φ.toLinearMap x) =
      -TauCeti.arakelovLogHeight (Φ.tgt.frame (Φ.toLinearMap x)) + Φ.tgt.metricPotential := by
    rw [Φ.tgt.slope_eq_adelicSlope_add hLtgt_ne, Submodule.arakelovSlope_def,
      finrank_span_singleton hΦx, Nat.cast_one, div_one, Submodule.adelicTwistDegree_def, hmap_tgt,
      Submodule.relativeSubspaceArakelovLogHeight_span_singleton]
  have hsplit := Φ.refArakelovLogHeight_eq_refArchLogNorm_sub_finValuation hne
  rw [hsrc_slope, htgt_slope, metrizedArchLogNorm]; change _ ≤ _ at hlin
  rw [← refArakelovLogHeight] at hlin; linarith

/-- **Non-Endomorphic Bost–Arakelov Slope Inequality (Image-Subbundle Form)**: for every injective
`Φ : V_src ↪ V_tgt` on nonempty `ι_src`, `μ̂(V_src) + v_fin(Φ) ≤ μ̂_{V_tgt}(range Φ) + h_∞^met(Φ)`.
-/
theorem bost_arakelov_slope_inequality_range [Nonempty ι_src]
    (Φ : ArakelovEvalHom K ι_src ι_tgt) (hinj : Function.Injective Φ.toLinearMap) :
    Φ.src.topSlope + Φ.finValuation ≤
      Φ.tgt.slope (LinearMap.range Φ.toLinearMap) + Φ.metrizedArchLogNorm := by
  classical
  let _ := Fintype.ofFinite ι_src
  set r : ℕ := Fintype.card ι_src
  have hr_pos : 0 < r := Fintype.card_pos
  have hr_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hne := Φ.frameMatrix_ne_zero_of_injective hinj
  let e : ι_src ≃ Fin r := Fintype.equivFin ι_src
  let bSrc : Module.Basis (Fin r) K (ι_src → K) :=
    (Pi.basisFun K ι_src).map Φ.src.frame.symm |>.reindex e
  let bRng := bSrc.map (LinearEquiv.ofInjective Φ.toLinearMap hinj)
  set W : Submodule K (ι_tgt → K) := (LinearMap.range Φ.toLinearMap).map Φ.tgt.frame.toLinearMap
  let bImg : Module.Basis (Fin r) K W :=
    bRng.map (Φ.tgt.frame.submoduleMap (LinearMap.range Φ.toLinearMap))
  have hcol : ∀ k : Fin r, (bImg k : ι_tgt → K) = fun j ↦ Φ.frameMatrix j (e.symm k) := fun k ↦
    funext fun j ↦ by
      simp only [bImg, bRng, bSrc, frameMatrix, Module.Basis.map_apply, Module.Basis.reindex_apply,
        Pi.basisFun_apply]; rfl
  have hlog_prod : W.relativeSubspaceArakelovLogHeight ≤
      ∑ k : Fin r, TauCeti.arakelovLogHeight (bImg k : ι_tgt → K) := by
    rw [Submodule.relativeSubspaceArakelovLogHeight_eq_log_relativeSubspaceArakelovHeight]
    calc Real.log W.relativeSubspaceArakelovHeight
        ≤ Real.log (∏ k : Fin r, TauCeti.arakelovMulHeight (bImg k : ι_tgt → K)) :=
          Real.log_le_log (Submodule.relativeSubspaceArakelovHeight_pos _)
            (Submodule.relativeSubspaceArakelovHeight_le_prod bImg)
      _ = ∑ k : Fin r, Real.log (TauCeti.arakelovMulHeight (bImg k : ι_tgt → K)) :=
          Real.log_prod fun k _ ↦ TauCeti.arakelovMulHeight_ne_zero _
      _ = ∑ k : Fin r, TauCeti.arakelovLogHeight (bImg k : ι_tgt → K) :=
          Finset.sum_congr rfl fun k _ ↦ (TauCeti.arakelovLogHeight_eq_log_arakelovMulHeight _).symm
  have hcol_bound : ∀ k : Fin r,
      TauCeti.arakelovLogHeight (bImg k : ι_tgt → K) ≤ Φ.refArakelovLogHeight := fun k ↦ by
    let δk : ι_src → K := Pi.single (M := fun _ ↦ K) (e.symm k) (1 : K)
    have happ : (fun j : ι_tgt ↦ ∑ i : ι_src, Φ.frameMatrix j i * δk i) = (bImg k : ι_tgt → K) := by
      rw [hcol k]; ext j
      rw [Finset.sum_eq_single (e.symm k)]
      · simp [δk]
      · intro _ _ hne_i; simp [δk, Pi.single_eq_of_ne hne_i]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hlin := TauCeti.arakelovLogHeight_linearMap_apply_le
      (fun q : ι_tgt × ι_src ↦ Φ.frameMatrix q.1 q.2) δk
    rw [happ, arakelovLogHeight_pi_single_one (e.symm k), add_zero] at hlin; exact hlin
  have hsum_le : W.relativeSubspaceArakelovLogHeight ≤ (r : ℝ) * Φ.refArakelovLogHeight :=
    hlog_prod.trans <| (Finset.sum_le_sum fun k _ ↦ hcol_bound k).trans_eq <| by
      simp [Finset.sum_const, nsmul_eq_mul]
  have hfinrank_rng : Module.finrank K (LinearMap.range Φ.toLinearMap) = r := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  have hrng_ne : LinearMap.range Φ.toLinearMap ≠ ⊥ :=
    Submodule.one_le_finrank_iff.mp (by rw [hfinrank_rng]; exact hr_pos)
  have hdiv : -Φ.refArakelovLogHeight ≤ Submodule.arakelovSlope
      (Submodule.adelicTwistDegree Φ.tgt.frame) (LinearMap.range Φ.toLinearMap) := by
    rw [Submodule.arakelovSlope_def, hfinrank_rng, Submodule.adelicTwistDegree_def,
      le_div_iff₀ hr_real]; linarith
  have hsplit := Φ.refArakelovLogHeight_eq_refArchLogNorm_sub_finValuation hne
  rw [Φ.src.topSlope_eq, Φ.tgt.slope_eq_adelicSlope_add hrng_ne, metrizedArchLogNorm]; linarith

/-- **Exact Non-Endomorphic Bost–Arakelov Slope Inequality**: for every injective `Φ : V_src ↪
V_tgt` between nonempty Hermitian-metrized bundles, `μ̂(V_src) + v_fin(Φ) ≤ μ̂(V_tgt) + h_∞^met(Φ)`
(in analytic applications, substituting an external bound `h_∞^met(Φ) ≤ B_∞` yields `v_fin(Φ) - B_∞
≤ μ̂(V_tgt) - μ̂(V_src)`). -/
theorem bost_arakelov_slope_inequality [Nonempty ι_src] [Nonempty ι_tgt]
    (Φ : ArakelovEvalHom K ι_src ι_tgt) (hinj : Function.Injective Φ.toLinearMap) :
    Φ.src.topSlope + Φ.finValuation ≤ Φ.tgt.topSlope + Φ.metrizedArchLogNorm ∧
      Φ.finValuation - Φ.metrizedArchLogNorm ≤ Φ.tgt.topSlope - Φ.src.topSlope ∧
      Φ.finValuation - Φ.metrizedArchLogNorm ≤ Φ.tgt.maxSlope - Φ.src.topSlope := by
  have hrng := Φ.bost_arakelov_slope_inequality_range hinj
  obtain ⟨i₀⟩ := ‹Nonempty ι_src›
  have hrng_ne : LinearMap.range Φ.toLinearMap ≠ ⊥ := fun hbot ↦ by
    have h0 : Φ.toLinearMap (Pi.single i₀ 1) = 0 := (Submodule.mem_bot K).mp (hbot ▸ ⟨_, rfl⟩)
    have h2 := congrFun (hinj (h0.trans (map_zero _).symm)) i₀; simp at h2
  have hss := Φ.tgt.slope_le_topSlope hrng_ne
  have hmax : Φ.tgt.maxSlope = Φ.tgt.topSlope := by rw [Φ.tgt.maxSlope_eq, Φ.tgt.topSlope_eq]
  exact ⟨by linarith, by linarith, by linarith⟩

/-! #### Metric-Rescaling Transformation Laws and Endomorphic Cancellation Contrast -/

/-- Independent Hermitian metric rescalings shift `slopeDiff = μ̂(V_tgt) - μ̂(V_src)` by
`δ_tgt - δ_src`. -/
theorem rescaleMetrics_slopeDiff [Nonempty ι_src] [Nonempty ι_tgt]
    (Φ : ArakelovEvalHom K ι_src ι_tgt) (δ_src δ_tgt : ℝ) :
    (Φ.rescaleMetrics δ_src δ_tgt).slopeDiff = Φ.slopeDiff + (δ_tgt - δ_src) := by
  simp only [slopeDiff, rescaleMetrics, HermitianArakelovBundle.rescaleMetric_topSlope]
  ring

/-- **Invariance of the Bost–Arakelov Defect under Independent Metric Rescalings**: for every
nonzero evaluation homomorphism `Φ`, the slack `slopeDiff - (finValuation - metrizedArchLogNorm)`
is invariant under all `(δ_src, δ_tgt)` and equals the intrinsic reference height
`Φ.refArakelovLogHeight`. -/
theorem rescaleMetrics_bostDefect_invariant [Nonempty ι_src] [Nonempty ι_tgt]
    (Φ : ArakelovEvalHom K ι_src ι_tgt)
    (hne : (fun q : ι_tgt × ι_src ↦ Φ.frameMatrix q.1 q.2) ≠ 0) (δ_src δ_tgt : ℝ) :
    (Φ.rescaleMetrics δ_src δ_tgt).slopeDiff -
        ((Φ.rescaleMetrics δ_src δ_tgt).finValuation -
          (Φ.rescaleMetrics δ_src δ_tgt).metrizedArchLogNorm) =
      Φ.slopeDiff - (Φ.finValuation - Φ.metrizedArchLogNorm) ∧
      Φ.slopeDiff - (Φ.finValuation - Φ.metrizedArchLogNorm) = Φ.refArakelovLogHeight := by
  have hdec := Φ.finValuation_sub_metrizedArchLogNorm_eq hne
  refine ⟨?_, by linarith⟩
  rw [rescaleMetrics_slopeDiff, rescaleMetrics_finValuation, rescaleMetrics_metrizedArchLogNorm]
  ring

/-- **Strict Non-Endomorphic Metric Sensitivity**: whenever `δ_src ≠ δ_tgt`, independent Hermitian
metric rescaling strictly changes both `slopeDiff` and `metrizedArchLogNorm`. -/
theorem nonEndomorphic_rescaleMetrics_ne [Nonempty ι_src] [Nonempty ι_tgt]
    (Φ : ArakelovEvalHom K ι_src ι_tgt) {δ_src δ_tgt : ℝ} (hne : δ_src ≠ δ_tgt) :
    (Φ.rescaleMetrics δ_src δ_tgt).slopeDiff ≠ Φ.slopeDiff ∧
      (Φ.rescaleMetrics δ_src δ_tgt).metrizedArchLogNorm ≠ Φ.metrizedArchLogNorm := by
  rw [rescaleMetrics_slopeDiff, rescaleMetrics_metrizedArchLogNorm]
  exact ⟨fun h ↦ hne (by linarith), fun h ↦ hne (by linarith)⟩

end BostSlopeInequality

section EndomorphicContrast

variable {K ι : Type*} [Field K] [NumberField K] [LinearOrder ι] [Finite ι] [Nonempty ι]

/-- **Endomorphic Metric Cancellation Contrast (`V_src = V_tgt`)**: for any endomorphism `f` on a
single Hermitian bundle `V`, any metric rescaling `V ↦ V.rescaleMetric δ` cancels identically in
`metrizedArchLogNorm`, `slopeDiff` vanishes identically, and when `f` is injective the Bost
inequality collapses to `v_fin(f) ≤ h_∞^ref(f)` with zero Hodge covolume term. -/
theorem ofEndo_rescaleMetric_cancel (V : HermitianArakelovBundle K ι)
    (f : (ι → K) →ₗ[K] (ι → K)) (δ : ℝ) :
    (ofEndo (V.rescaleMetric δ) f).metrizedArchLogNorm = (ofEndo V f).metrizedArchLogNorm ∧
      (ofEndo (V.rescaleMetric δ) f).metrizedArchLogNorm = (ofEndo V f).refArchLogNorm ∧
      (ofEndo (V.rescaleMetric δ) f).slopeDiff = 0 ∧
      (Function.Injective f → (ofEndo V f).finValuation ≤ (ofEndo V f).refArchLogNorm) := by
  have hmet : (ofEndo V f).metrizedArchLogNorm = (ofEndo V f).refArchLogNorm := by
    simp [ofEndo, metrizedArchLogNorm]
  have hmetδ : (ofEndo (V.rescaleMetric δ) f).metrizedArchLogNorm =
      (ofEndo V f).refArchLogNorm := by
    rw [show ofEndo (V.rescaleMetric δ) f = (ofEndo V f).rescaleMetrics δ δ from rfl,
      rescaleMetrics_metrizedArchLogNorm, hmet]
    ring
  have hsd : (ofEndo (V.rescaleMetric δ) f).slopeDiff = 0 := by
    simp [ofEndo, slopeDiff]
  refine ⟨hmetδ.trans hmet.symm, hmetδ, hsd, fun hinj ↦ ?_⟩
  have hbost := ((ofEndo V f).bost_arakelov_slope_inequality hinj).2.1
  have hsd0 : (ofEndo V f).tgt.topSlope - (ofEndo V f).src.topSlope = 0 := sub_self _
  rw [hmet, hsd0] at hbost
  linarith

end EndomorphicContrast

end ArakelovEvalHom

/-! ### 3. Modular/Hodge Section Source Bundle and CM-Point Serre–Tate Jet Target Bundle -/

section HodgeAndSerreTateBundles

/-- Hermitian-metrized weight-`w` modular/Hodge section source bundle carrying its Petersson/Hodge
metric potential `w * hodgeSlope + peterssonShift`. -/
@[expose]
def hodgeSectionBundle (K ι_src : Type*) [Field K]
    (g : (ι_src → K) ≃ₗ[K] (ι_src → K)) (w hodgeSlope peterssonShift : ℝ) :
    HermitianArakelovBundle K ι_src where
  frame := g
  metricPotential := w * hodgeSlope + peterssonShift

/-- Modular/Hodge section source bundle whose Hodge slope is supplied by the `m = 0` Arakelov
intersection constant term `cmCycleArithPairing P Z Y 0` of `CMCycleIntersection`. -/
@[expose]
noncomputable def hodgeSectionBundleOfCMCycle {D G : Type*} [AddCommGroup D] [AddCommGroup G]
    (K ι_src : Type*) [Field K] (g : (ι_src → K) ≃ₗ[K] (ι_src → K))
    (P : ArakelovPairing D G) (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G)
    (w peterssonShift : ℝ) : HermitianArakelovBundle K ι_src :=
  hodgeSectionBundle K ι_src g w (cmCycleArithPairing P Z Y 0) peterssonShift

/-- Top Arakelov slope of `hodgeSectionBundleOfCMCycle` equals
`w * cmCycleArithPairing P Z Y 0 + peterssonShift`. -/
theorem hodgeSectionBundleOfCMCycle_topSlope {D G K ι_src : Type*} [AddCommGroup D]
    [AddCommGroup G] [Field K] [NumberField K] [LinearOrder ι_src] [Finite ι_src] [Nonempty ι_src]
    (g : (ι_src → K) ≃ₗ[K] (ι_src → K)) (P : ArakelovPairing D G)
    (Z : ℕ → ArithmeticDivisor D G) (Y : ArithmeticDivisor D G) (w peterssonShift : ℝ) :
    (hodgeSectionBundleOfCMCycle K ι_src g P Z Y w peterssonShift).topSlope =
      w * cmCycleArithPairing P Z Y 0 + peterssonShift := by
  simp [hodgeSectionBundleOfCMCycle, hodgeSectionBundle]

/-- Canonical `Spec ℤ` Arakelov intersection pairing on `(ℤ × (ℕ →₀ ℤ))` (horizontal degree plus
vertical prime fibers) paired with admissible archimedean Green currents `CanonicalArchDiv X` via
an `ArakelovGreenKernel X`. -/
@[expose]
noncomputable def hodgeSpecIntPairing {X : Type*} [MetricSpace X]
    (K_green : ArakelovGreenKernel X) :
    ArakelovPairing (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv X) :=
  let logDeg : (ℕ →₀ ℤ) →+ ℝ :=
    { toFun := fun v ↦ v.sum fun p e ↦ (e : ℝ) * Real.log (p : ℝ)
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun _ _ ↦ Finsupp.sum_add_index' (by simp) fun _ _ _ ↦ by push_cast; ring }
  ArakelovPairing.ofGreenKernel
    { toFun := fun d₁ ↦
        { toFun := fun d₂ ↦ (d₁.1 : ℝ) * logDeg d₂.2 + (d₂.1 : ℝ) * logDeg d₁.2
          map_zero' := by simp
          map_add' := fun _ _ ↦ by
            simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, map_add]; ring }
      map_zero' := by ext b; simp
      map_add' := fun _ _ ↦ by
        ext c; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply,
          Prod.fst_add, Prod.snd_add, Int.cast_add, map_add]; ring }
    (fun _ _ ↦ by simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]; ring)
    { toFun := fun d ↦ (d.1 : ℝ), map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
    K_green

/-- Principal arithmetic divisor `div̂(q) = (∑_p v_p(q) [p], (0, -log |q|))` of a rational number
`q : ℚ` on `Spec ℤ` with admissible Green current component in `CanonicalArchDiv X`. -/
@[expose]
noncomputable def hodgeRatPrincipalDiv {X : Type*} (q : ℚ) :
    ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv X) where
  finDiv :=
    (0, q.num.natAbs.factorization.mapRange Int.ofNat rfl -
      q.den.factorization.mapRange Int.ofNat rfl)
  archGreen := (0, -Real.log |(q : ℝ)|)

private lemma finFiberLogDeg_ratPrincipal {X : Type*} {q : ℚ} (hq : q ≠ 0) :
    (hodgeRatPrincipalDiv (X := X) q).finDiv.2.sum (fun p e ↦ (e : ℝ) * Real.log (p : ℝ)) =
      Real.log |(q : ℝ)| := by
  classical
  set S : Finset ℕ := q.num.natAbs.factorization.support ∪ q.den.factorization.support
  set v : ℕ →₀ ℤ := (hodgeRatPrincipalDiv (X := X) q).finDiv.2
  have hsupp : v.support ⊆ S := fun p hp ↦ by
    rcases Finset.mem_union.mp (Finsupp.support_sub hp) with h1 | h2
    · exact Finset.mem_union_left _ (Finsupp.support_mapRange h1)
    · exact Finset.mem_union_right _ (Finsupp.support_mapRange h2)
  have hsum : v.sum (fun p e ↦ (e : ℝ) * Real.log (p : ℝ)) =
      ∑ p ∈ S, (ratPadicVal q p : ℝ) * Real.log (p : ℝ) := by
    rw [Finsupp.sum_of_support_subset v hsupp _ (by simp)]
    exact Finset.sum_congr rfl fun p _ ↦ by
      have hv : v p = ratPadicVal q p := by
        change (q.num.natAbs.factorization p : ℤ) - (q.den.factorization p : ℤ) = _; rfl
      rw [hv]
  have hpf := rat_productFormula_log_sum_eq_zero hq Finset.subset_union_left
    Finset.subset_union_right
  have hlog : ∑ p ∈ S, Real.log (ratPadicAbs q p) =
      ∑ p ∈ S, -((ratPadicVal q p : ℝ) * Real.log (p : ℝ)) :=
    Finset.sum_congr rfl fun p _ ↦ by
      change Real.log ((p : ℝ) ^ (-ratPadicVal q p)) = _
      rw [Real.log_zpow, Int.cast_neg]; ring
  rw [hlog, Finset.sum_neg_distrib] at hpf
  linarith

/-- **Unconditional Artin–Whaples Principal-Divisor Invariance of `hodgeSectionBundleOfCMCycle`**:
on `hodgeSpecIntPairing K_green`, for every nonzero `q : ℚ` and every divisor `Y` with compatible
generic and archimedean degree (`Y.finDiv.1 = divisorDegree Y.archGreen.1`), shifting `Z` by the
principal divisor `hodgeRatPrincipalDiv q` gives opposite finite/archimedean pairings
`±deg(Y) * log |q|` and leaves `hodgeSectionBundleOfCMCycle` identically unchanged. -/
theorem hodgeSectionBundleOfCMCycle_principal_invariance {X K ι_src : Type*} [MetricSpace X]
    [Field K] (g : (ι_src → K) ≃ₗ[K] (ι_src → K)) (K_green : ArakelovGreenKernel X)
    (Z : ℕ → ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv X))
    (Y : ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv X))
    (hdeg : Y.finDiv.1 = divisorDegree Y.archGreen.1)
    {q : ℚ} (hq : q ≠ 0) (w peterssonShift : ℝ) :
    let P := hodgeSpecIntPairing K_green
    let prinD : ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv X) := hodgeRatPrincipalDiv q
    P.finPair prinD.finDiv Y.finDiv = (Y.finDiv.1 : ℝ) * Real.log |(q : ℝ)| ∧
      P.archPair prinD.archGreen Y.archGreen = -(Y.finDiv.1 : ℝ) * Real.log |(q : ℝ)| ∧
      hodgeSectionBundleOfCMCycle K ι_src g P (fun n ↦ Z n + prinD) Y w peterssonShift =
        hodgeSectionBundleOfCMCycle K ι_src g P Z Y w peterssonShift := by
  dsimp only
  set P := hodgeSpecIntPairing K_green
  set prinD : ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv X) := hodgeRatPrincipalDiv q
  have hfin : P.finPair prinD.finDiv Y.finDiv = (Y.finDiv.1 : ℝ) * Real.log |(q : ℝ)| := by
    change ((0 : ℤ) : ℝ) * Y.finDiv.2.sum (fun p e ↦ (e : ℝ) * Real.log (p : ℝ)) +
        (Y.finDiv.1 : ℝ) * prinD.finDiv.2.sum (fun p e ↦ (e : ℝ) * Real.log (p : ℝ)) = _
    rw [finFiberLogDeg_ratPrincipal hq]; simp
  have harch : P.archPair prinD.archGreen Y.archGreen = -(Y.finDiv.1 : ℝ) * Real.log |(q : ℝ)| := by
    change K_green.divPairing 0 Y.archGreen.1 +
        (divisorDegree (0 : X →₀ ℤ) : ℝ) * Y.archGreen.2 +
        (divisorDegree Y.archGreen.1 : ℝ) * (-Real.log |(q : ℝ)|) = _
    rw [K_green.divPairing_zero_left, divisorDegree_zero, ← hdeg]; simp
  have hprin0 : P.pair prinD Y = 0 := by
    change P.finPair prinD.finDiv Y.finDiv + P.archPair prinD.archGreen Y.archGreen = 0
    rw [hfin, harch]; ring
  have hpair0 : cmCycleArithPairing P (fun n ↦ Z n + prinD) Y 0 =
      cmCycleArithPairing P Z Y 0 := by
    change P.pair (Z 0 + prinD) Y = P.pair (Z 0) Y
    rw [P.pair_add_left, hprin0, add_zero]
  exact ⟨hfin, harch, by simp only [hodgeSectionBundleOfCMCycle, hodgeSectionBundle, hpair0]⟩

/-- **Colmez Conjugate-Type Invariance and Averaged Colmez Top Slope** on `hodgeSectionBundle`:
calibrating the Hodge slope directly by `α * colmezFaltingsHeight A Φ L` (zero `hcolmez`
assumption) yields conjugate-type invariance under `Φ ↦ Φ.conjType` and, when every Artin
character has zero group sum, the exact averaged Colmez formula over all `2^g` CM types in terms
of `cmQuadInducedChar A`. -/
theorem hodgeSectionBundle_colmez_avg_topSlope {H Ω ι K ι_src : Type*} [Group H] [Fintype H]
    [Fintype Ω] [DecidableEq Ω] [Fintype ι] [Field K] [NumberField K]
    [LinearOrder ι_src] [Finite ι_src] [Nonempty ι_src] {S : CmInvolution Ω}
    (g : (ι_src → K) ≃ₗ[K] (ι_src → K)) (w peterssonShift α : ℝ)
    (A : GaloisCmAction H S) (Φ : CmType S) (L : ArtinCharacterSpectrum H ι)
    (hsum : ∀ i : ι, ∑ σ : H, L.char i σ = 0) :
    hodgeSectionBundle K ι_src g w (α * colmezFaltingsHeight A Φ.conjType L) peterssonShift =
        hodgeSectionBundle K ι_src g w (α * colmezFaltingsHeight A Φ L) peterssonShift ∧
      ((2 ^ S.genus : ℝ)⁻¹) * ∑ Ψ : CmType S,
          (hodgeSectionBundle K ι_src g w
            (α * colmezFaltingsHeight A Ψ L) peterssonShift).topSlope =
        w * α * avgColmezFaltingsHeight A L + peterssonShift ∧
      ((2 ^ S.genus : ℝ)⁻¹) * ∑ Ψ : CmType S,
          (hodgeSectionBundle K ι_src g w
            (α * colmezFaltingsHeight A Ψ L) peterssonShift).topSlope =
        w * α * (-(1 / 2 : ℝ) * (∑ i : ι,
            (((Fintype.card H : ℂ)⁻¹ *
              ∑ σ : H, cmQuadInducedChar A σ * star (L.char i σ)).re) *
              (L.logDerivZero i + (1 / 2 : ℝ) * Real.log (L.conductor i))) -
          ((S.genus : ℝ) / 2) * Real.log (2 * Real.pi)) + peterssonShift := by
  have h2g : (2 ^ S.genus : ℝ) ≠ 0 := pow_ne_zero S.genus (by norm_num)
  have havg : ((2 ^ S.genus : ℝ)⁻¹) * ∑ Ψ : CmType S,
        (hodgeSectionBundle K ι_src g w
          (α * colmezFaltingsHeight A Ψ L) peterssonShift).topSlope =
      w * α * avgColmezFaltingsHeight A L + peterssonShift := by
    simp_rw [HermitianArakelovBundle.topSlope_eq, hodgeSectionBundle]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_cmType_eq_two_pow_genus,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_add, inv_mul_cancel_left₀ h2g,
      show ∑ Ψ : CmType S, w * (α * colmezFaltingsHeight A Ψ L) =
          (w * α) * ∑ Ψ : CmType S, colmezFaltingsHeight A Ψ L by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    change _ = w * α * ((2 ^ S.genus : ℝ)⁻¹ * ∑ Ψ : CmType S, colmezFaltingsHeight A Ψ L) +
      peterssonShift
    ring
  exact ⟨by rw [colmezFaltingsHeight_conjType], havg,
    havg.trans (by rw [avg_colmezFaltingsHeight_eq A L hsum])⟩

/-- **Genus-`1` Chowla–Selberg Specialization of `hodgeSectionBundle`**: for an imaginary quadratic
fundamental discriminant `Δ` with `0 < L(0, χ_Δ)`, calibrating `hodgeSectionBundle` directly by
`α * colmezFaltingsHeight quadGaloisAction Φ (imagQuadSpectrum Δ hΔ.ne_zero)` yields exact top
slope `-w * α * log (2π Ω_Δ) + peterssonShift`. -/
theorem hodgeSectionBundle_imagQuad_chowlaSelberg {K ι_src : Type*} [Field K] [NumberField K]
    [LinearOrder ι_src] [Finite ι_src] [Nonempty ι_src]
    (g : (ι_src → K) ≃ₗ[K] (ι_src → K)) (w peterssonShift α : ℝ)
    {Δ : ℤ} (hΔ : IsFundamentalDiscriminant Δ) (hL0 : 0 < quadDirichletLZero Δ)
    (Φ : CmType quadCmInv) :
    (hodgeSectionBundle K ι_src g w
        (α * colmezFaltingsHeight quadGaloisAction Φ (imagQuadSpectrum Δ hΔ.ne_zero))
        peterssonShift).topSlope =
      -(w * α * Real.log (2 * Real.pi * chowlaSelbergPeriod Δ)) + peterssonShift := by
  simp only [HermitianArakelovBundle.topSlope_eq, hodgeSectionBundle,
    colmezFaltingsHeight_imagQuad_eq_neg_log_period hΔ hL0 Φ]
  ring

/-- **Bruinier–Green / Chowla–Selberg Archimedean Jet Metric Potential** on the truncated CM-point
Serre–Tate jet bundle `J^(< K_ord)` at tensor power `R_ten` and cutoff profile `ν`, defined via the
CM-averaged Bruinier singularity constant `bruinierRegConst` and `Re(L'/L(1, χ_{-D}))`. -/
@[expose]
noncomputable def bruinierJetPotential.{u} {K_quad E : Type u} [Field K_quad] [Field E]
    [NumberField E] [Algebra ℚ K_quad] (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (ιK : K_quad →ₐ[ℚ] E) (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) : ℝ :=
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  let A : ℝ := (K_ord : ℝ) / (R_ten : ℝ)
  A * (((cmSet ιK).card : ℝ)⁻¹ *
      ∑ σ ∈ cmSet ιK, bruinierRegConst ((ν σ : ℝ) / (R_ten : ℝ))) +
    A * (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re

/-- **Exact Bruinier–Green / Chowla–Selberg Covolume Formula for `bruinierJetPotential`**: for
`1 ≤ R_ten` and positive jet cutoffs `1 ≤ ν σ` on `cmInflatedSubgroup ιK`, `bruinierJetPotential`
equals `-A * chowlaSelbergLogPeriod D hD - A * avg_σ log((ν σ / R_ten) * √D / (2π))`. -/
theorem bruinierJetPotential_chowlaSelberg_eq.{u}
    {K_quad E : Type u} [Field K_quad] [Field E] [NumberField E] [Algebra ℚ K_quad]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K_quad →ₐ[ℚ] E)
    {R_ten : ℕ} (hR : 1 ≤ R_ten) (K_ord : ℕ)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    let A : ℝ := (K_ord : ℝ) / (R_ten : ℝ)
    bruinierJetPotential D hD ιK R_ten K_ord ν =
      -A * chowlaSelbergLogPeriod D hD -
        A * (((cmSet ιK).card : ℝ)⁻¹ *
          ∑ σ ∈ cmSet ιK,
            Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi)))) := by
  have _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  have hR_pos : (0 : ℝ) < (R_ten : ℝ) := Nat.cast_pos.mpr hR
  have hcard_ne : ((cmSet ιK).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (cmSet_pos ιK)).ne'
  set A : ℝ := (K_ord : ℝ) / (R_ten : ℝ)
  set Lre : ℝ := (logDeriv (_root_.UnitaryShimura.quadChar D hD).LFunction 1).re
  have hpt : ∀ σ ∈ cmSet ιK, bruinierRegConst ((ν σ : ℝ) / (R_ten : ℝ)) + Lre =
      -chowlaSelbergLogPeriod D hD -
        Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))) := fun σ hσ ↦
    bruinierRegConst_siegel_cancel D hD
      (div_pos (Nat.cast_pos.mpr (hν_pos σ ((mem_cmSet ιK σ).mp hσ))) hR_pos)
  have hsum : (∑ σ ∈ cmSet ιK, bruinierRegConst ((ν σ : ℝ) / (R_ten : ℝ))) +
        ((cmSet ιK).card : ℝ) * Lre =
      -((cmSet ιK).card : ℝ) * chowlaSelbergLogPeriod D hD -
        ∑ σ ∈ cmSet ιK,
          Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi))) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib, Finset.sum_congr rfl hpt]
    simp_rw [sub_eq_add_neg]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_neg_distrib]; ring
  rw [bruinierJetPotential]; dsimp only
  have havg := congrArg (((cmSet ιK).card : ℝ)⁻¹ * ·) hsum
  rw [mul_add, mul_sub, inv_mul_cancel_left₀ hcard_ne,
    show ((cmSet ιK).card : ℝ)⁻¹ * (-((cmSet ιK).card : ℝ) * chowlaSelbergLogPeriod D hD) =
      -chowlaSelbergLogPeriod D hD by rw [neg_mul, mul_neg, inv_mul_cancel_left₀ hcard_ne]] at havg
  have hscaled := congrArg (A * ·) havg; linarith

/-- **Exact Decomposition of `stirlingNormFunctional`**: under `1 ≤ R_ten` and `1 ≤ ν σ` on
`cmInflatedSubgroup ιK`, separates the Stirling entropy term from `bruinierJetPotential`. -/
theorem stirlingNormFunctional_eq_entropy_add_bruinierJetPotential.{u}
    {K_quad E : Type u} [Field K_quad] [Field E] [NumberField E] [Algebra ℚ K_quad]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K_quad →ₐ[ℚ] E)
    (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ)
    (hR : 1 ≤ R_ten := by assumption)
    (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ := by assumption) :
    stirlingNormFunctional D hD ιK R_ten K_ord ν =
      stirlingEntropy ((K_ord : ℝ) / (R_ten : ℝ)) +
        bruinierJetPotential D hD ιK R_ten K_ord ν := by
  have hnm := normMain_eq_stirling_add_defect D hD ιK hR K_ord hν_pos
  have hst := stirlingNormFunctional_bruinier_eq D hD ιK R_ten K_ord ν
  rw [bruinierJetPotential]
  linarith

/-- **Exact Decomposition of `normMain`** into Stirling entropy, Stirling–Binet tensor defect, and
`bruinierJetPotential`. -/
theorem normMain_eq_entropy_add_defect_add_bruinierJetPotential.{u}
    {K_quad E : Type u} [Field K_quad] [Field E] [NumberField E] [Algebra ℚ K_quad]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K_quad →ₐ[ℚ] E)
    {R_ten : ℕ} (hR : 1 ≤ R_ten) (K_ord : ℕ)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    normMain D hD ιK R_ten K_ord ν =
      stirlingEntropy ((K_ord : ℝ) / (R_ten : ℝ)) +
        tensorStirlingDefect R_ten K_ord +
        bruinierJetPotential D hD ιK R_ten K_ord ν := by
  rw [normMain_eq_stirling_add_defect D hD ιK hR K_ord hν_pos,
    stirlingNormFunctional_eq_entropy_add_bruinierJetPotential D hD ιK R_ten K_ord ν hR hν_pos]
  ring

/-- **Degree-Zero Homogeneity of `bruinierJetPotential`** under joint scaling
`(c * R_ten, c * K_ord, c • ν)` for `1 ≤ c`, `1 ≤ R_ten`, and `1 ≤ ν σ` on
`cmInflatedSubgroup ιK`. -/
theorem bruinierJetPotential_scale_inv.{u}
    {K_quad E : Type u} [Field K_quad] [Field E] [NumberField E] [Algebra ℚ K_quad]
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K_quad →ₐ[ℚ] E)
    {c R_ten : ℕ} (hc : 1 ≤ c) (hR : 1 ≤ R_ten) (K_ord : ℕ)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ) :
    bruinierJetPotential D hD ιK (c * R_ten) (c * K_ord) (fun σ ↦ c * ν σ) =
      bruinierJetPotential D hD ιK R_ten K_ord ν := by
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcR : 1 ≤ c * R_ten := Nat.mul_pos hc hR
  have hcν : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ c * ν σ :=
    fun σ hσ ↦ Nat.mul_pos hc (hν_pos σ hσ)
  rw [bruinierJetPotential_chowlaSelberg_eq D hD ιK hcR (c * K_ord) hcν,
    bruinierJetPotential_chowlaSelberg_eq D hD ιK hR K_ord hν_pos]
  have hA : ((c * K_ord : ℕ) : ℝ) / ((c * R_ten : ℕ) : ℝ) = (K_ord : ℝ) / (R_ten : ℝ) := by
    push_cast; exact mul_div_mul_left (K_ord : ℝ) (R_ten : ℝ) hc_ne
  have hratio : ∀ σ : E ≃ₐ[ℚ] E,
      ((c * ν σ : ℕ) : ℝ) / ((c * R_ten : ℕ) : ℝ) = (ν σ : ℝ) / (R_ten : ℝ) := fun σ ↦ by
    push_cast; exact mul_div_mul_left (ν σ : ℝ) (R_ten : ℝ) hc_ne
  simp_rw [hA, hratio]

/-- Truncated CM-point Serre–Tate jet target bundle `J^(< K_ord)` on `ι_tgt → K` equipped with the
Bruinier–Green / Chowla–Selberg Hermitian metric potential `bruinierJetPotential + baseShift`. -/
@[expose]
noncomputable def serreTateJetBundle.{u, v, w} {K_quad E : Type u} [Field K_quad] [Field E]
    [NumberField E] [Algebra ℚ K_quad] (K : Type v) (ι_tgt : Type w) [Field K]
    (g : (ι_tgt → K) ≃ₗ[K] (ι_tgt → K))
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K_quad →ₐ[ℚ] E)
    (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) (baseShift : ℝ) :
    HermitianArakelovBundle K ι_tgt where
  frame := g
  metricPotential := bruinierJetPotential D hD ιK R_ten K_ord ν + baseShift

/-- Top Arakelov slope of `serreTateJetBundle` equals `bruinierJetPotential + baseShift`. -/
theorem serreTateJetBundle_topSlope.{u, v, w} {K_quad E : Type u} [Field K_quad] [Field E]
    [NumberField E] [Algebra ℚ K_quad] {K : Type v} {ι_tgt : Type w} [Field K] [NumberField K]
    [LinearOrder ι_tgt] [Finite ι_tgt] [Nonempty ι_tgt]
    (g : (ι_tgt → K) ≃ₗ[K] (ι_tgt → K))
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K_quad →ₐ[ℚ] E)
    (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) (baseShift : ℝ) :
    (serreTateJetBundle K ι_tgt g D hD ιK R_ten K_ord ν baseShift).topSlope =
      bruinierJetPotential D hD ιK R_ten K_ord ν + baseShift := by
  simp [serreTateJetBundle]

/-- Canonical non-endomorphic Hodge-to-CM-jet Arakelov evaluation homomorphism from the weight-`w`
modular/Hodge section bundle `hodgeSectionBundle` to the truncated CM-point Serre–Tate jet target
bundle `serreTateJetBundle`. -/
@[expose]
noncomputable def hodgeToJetEvalHom.{u, v, w2, w3}
    {K_quad E : Type u} [Field K_quad] [Field E] [NumberField E] [Algebra ℚ K_quad]
    {K : Type v} {ι_src : Type w2} {ι_tgt : Type w3} [Field K]
    (g_src : (ι_src → K) ≃ₗ[K] (ι_src → K)) (g_tgt : (ι_tgt → K) ≃ₗ[K] (ι_tgt → K))
    (w hodgeSlope peterssonShift : ℝ)
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K_quad →ₐ[ℚ] E)
    (R_ten K_ord : ℕ) (ν : (E ≃ₐ[ℚ] E) → ℕ) (baseShift : ℝ)
    (Φ : (ι_src → K) →ₗ[K] (ι_tgt → K)) : ArakelovEvalHom K ι_src ι_tgt where
  src := hodgeSectionBundle K ι_src g_src w hodgeSlope peterssonShift
  tgt := serreTateJetBundle K ι_tgt g_tgt D hD ιK R_ten K_ord ν baseShift
  toLinearMap := Φ

/-- **Main Non-Endomorphic Hodge-to-CM-Jet Bost–Arakelov Slope Theorem**: for any injective
evaluation map `Φ` from `V_src = hodgeSectionBundle` to `V_tgt = serreTateJetBundle` obeying an
external archimedean operator-norm upper bound `h_∞^met(Φ) ≤ B_∞` under the open-polydisc and
tensor-scale guards (`1 ≤ R_ten ≤ K_ord`, `1 ≤ ν σ`, `0 ≤ rad σ < 1`, `htensor`):
1. `v_fin(Φ) - B_∞ ≤ -A * chowlaSelbergLogPeriod D hD - A * avg_σ log((ν σ / R_ten) √D / (2π))
   + baseShift - (w * hodgeSlope + peterssonShift)` (non-cancelling covolume inequality);
2. `μ̂(V_tgt) = normMain - stirlingEntropy A - tensorStirlingDefect + baseShift`;
3. `normMain - stirlingEntropy A - polydiscStirlingError + baseShift ≤ μ̂(V_tgt)`;
4. `0 < polydiscStirlingError ιK R_ten K_ord ν rad`. -/
theorem hodgeToJetEvalHom_bost_chowlaSelberg_bound.{u, v, w2, w3}
    {K_quad E : Type u} [Field K_quad] [Field E] [NumberField E] [Algebra ℚ K_quad]
    {K : Type v} {ι_src : Type w2} {ι_tgt : Type w3} [Field K] [NumberField K]
    [LinearOrder ι_src] [Finite ι_src] [Nonempty ι_src]
    [LinearOrder ι_tgt] [Finite ι_tgt] [Nonempty ι_tgt]
    (g_src : (ι_src → K) ≃ₗ[K] (ι_src → K)) (g_tgt : (ι_tgt → K) ≃ₗ[K] (ι_tgt → K))
    (w hodgeSlope peterssonShift : ℝ)
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K_quad →ₐ[ℚ] E)
    {R_ten K_ord : ℕ} (hR : 1 ≤ R_ten) (hRK : R_ten ≤ K_ord)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    {rad : (E ≃ₐ[ℚ] E) → ℝ}
    (hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ rad σ ∧ rad σ < 1)
    (htensor : (1 + Real.log (1 + (K_ord : ℝ))) / (R_ten : ℝ) ≤
      4 * cauchyTaylorRemainder ιK R_ten K_ord ν rad *
        (1 + Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ))))
    (baseShift : ℝ) (Φ : (ι_src → K) →ₗ[K] (ι_tgt → K)) (hinj : Function.Injective Φ)
    (B_inf : ℝ)
    (harch : (hodgeToJetEvalHom g_src g_tgt w hodgeSlope peterssonShift D hD ιK R_ten K_ord ν
      baseShift Φ).metrizedArchLogNorm ≤ B_inf) :
    let Ehom := hodgeToJetEvalHom g_src g_tgt w hodgeSlope peterssonShift D hD ιK R_ten K_ord ν
      baseShift Φ
    let A : ℝ := (K_ord : ℝ) / (R_ten : ℝ)
    Ehom.finValuation - B_inf ≤
        -A * chowlaSelbergLogPeriod D hD -
          A * (((cmSet ιK).card : ℝ)⁻¹ *
            ∑ σ ∈ cmSet ιK,
              Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi)))) +
          baseShift - (w * hodgeSlope + peterssonShift) ∧
      Ehom.tgt.topSlope =
        normMain D hD ιK R_ten K_ord ν - stirlingEntropy A -
          tensorStirlingDefect R_ten K_ord + baseShift ∧
      normMain D hD ιK R_ten K_ord ν - stirlingEntropy A -
          polydiscStirlingError ιK R_ten K_ord ν rad + baseShift ≤
        Ehom.tgt.topSlope ∧
      0 < polydiscStirlingError ιK R_ten K_ord ν rad := by
  dsimp only
  set Ehom := hodgeToJetEvalHom g_src g_tgt w hodgeSlope peterssonShift D hD ιK R_ten K_ord ν
    baseShift Φ
  have hbost := (Ehom.bost_arakelov_slope_inequality hinj).2.1
  have hcs := bruinierJetPotential_chowlaSelberg_eq D hD ιK hR K_ord hν_pos
  have hnm := normMain_eq_entropy_add_defect_add_bruinierJetPotential D hD ιK hR K_ord hν_pos
  have hsand := stirlingNormFunctional_le_normMain_and_le_add_error D hD ιK hR hRK hν_pos htensor
  have hst := stirlingNormFunctional_eq_entropy_add_bruinierJetPotential D hD ιK R_ten K_ord ν
    hR hν_pos
  have hsrc : Ehom.src.topSlope = w * hodgeSlope + peterssonShift := by
    simp [Ehom, hodgeToJetEvalHom, hodgeSectionBundle]
  have htgt : Ehom.tgt.topSlope = bruinierJetPotential D hD ιK R_ten K_ord ν + baseShift :=
    serreTateJetBundle_topSlope g_tgt D hD ιK R_ten K_ord ν baseShift
  have hrc_pos : 0 < cauchyTaylorRemainder ιK R_ten K_ord ν rad :=
    lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hR)) (inv_le_cauchy ιK hR hν_pos hrad)
  have herr_pos : 0 < polydiscStirlingError ιK R_ten K_ord ν rad := by
    rw [polydiscStirlingError_def]
    have hlog_nn : 0 ≤ Real.log (1 + (K_ord : ℝ) / (R_ten : ℝ)) := Real.log_nonneg (by
      linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) K_ord) (Nat.cast_nonneg (α := ℝ) R_ten)])
    exact mul_pos (mul_pos (by norm_num) hrc_pos) (by linarith)
  refine ⟨by rw [htgt, hsrc, hcs] at hbost; linarith, by rw [htgt, hnm]; ring,
    by rw [htgt, polydiscStirlingError_def]; linarith [hsand.2, hst], herr_pos⟩

/-- **Imaginary-Quadratic Dual Chowla–Selberg Covolume Specialization**: instantiating the source
Hodge bundle directly with `α * colmezFaltingsHeight quadGaloisAction Φ_cm (imagQuadSpectrum Δ)`
for a fundamental discriminant `Δ` (`0 < L(0, χ_Δ)`) and substituting an external archimedean
operator-norm ceiling `h_∞^met(Φ) ≤ B_∞` yields the non-cancelling dual Chowla–Selberg bound
displaying both the target Bruinier–Green period and the source `+ w * α * log (2π Ω_Δ)` term. -/
theorem hodgeToJetEvalHom_imagQuad_covolume_bound.{u, v, w2, w3}
    {K_quad E : Type u} [Field K_quad] [Field E] [NumberField E] [Algebra ℚ K_quad]
    {K : Type v} {ι_src : Type w2} {ι_tgt : Type w3} [Field K] [NumberField K]
    [LinearOrder ι_src] [Finite ι_src] [Nonempty ι_src]
    [LinearOrder ι_tgt] [Finite ι_tgt] [Nonempty ι_tgt]
    (g_src : (ι_src → K) ≃ₗ[K] (ι_src → K)) (g_tgt : (ι_tgt → K) ≃ₗ[K] (ι_tgt → K))
    (w peterssonShift α : ℝ)
    {Δ : ℤ} (hΔ : IsFundamentalDiscriminant Δ) (hL0 : 0 < quadDirichletLZero Δ)
    (Φ_cm : CmType quadCmInv)
    (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (ιK : K_quad →ₐ[ℚ] E)
    {R_ten : ℕ} (hR : 1 ≤ R_ten) (K_ord : ℕ)
    {ν : (E ≃ₐ[ℚ] E) → ℕ} (hν_pos : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 1 ≤ ν σ)
    (baseShift : ℝ) (Φ : (ι_src → K) →ₗ[K] (ι_tgt → K)) (hinj : Function.Injective Φ)
    (B_inf : ℝ)
    (harch : (hodgeToJetEvalHom g_src g_tgt w
      (α * colmezFaltingsHeight quadGaloisAction Φ_cm (imagQuadSpectrum Δ hΔ.ne_zero))
      peterssonShift D hD ιK R_ten K_ord ν baseShift Φ).metrizedArchLogNorm ≤ B_inf) :
    let h_cs := α * colmezFaltingsHeight quadGaloisAction Φ_cm (imagQuadSpectrum Δ hΔ.ne_zero)
    let Ehom := hodgeToJetEvalHom g_src g_tgt w h_cs peterssonShift D hD ιK R_ten K_ord ν
      baseShift Φ
    let A : ℝ := (K_ord : ℝ) / (R_ten : ℝ)
    Ehom.finValuation - B_inf ≤
      -A * chowlaSelbergLogPeriod D hD -
        A * (((cmSet ιK).card : ℝ)⁻¹ *
          ∑ σ ∈ cmSet ιK,
            Real.log (((ν σ : ℝ) / (R_ten : ℝ)) * (Real.sqrt (D : ℝ) / (2 * Real.pi)))) +
        w * α * Real.log (2 * Real.pi * chowlaSelbergPeriod Δ) +
        (baseShift - peterssonShift) := by
  dsimp only
  set h_cs := α * colmezFaltingsHeight quadGaloisAction Φ_cm (imagQuadSpectrum Δ hΔ.ne_zero)
  set Ehom := hodgeToJetEvalHom g_src g_tgt w h_cs peterssonShift D hD ιK R_ten K_ord ν
    baseShift Φ
  have hbost := (Ehom.bost_arakelov_slope_inequality hinj).2.1
  dsimp only [Ehom, h_cs, hodgeToJetEvalHom] at hbost harch ⊢
  rw [hodgeSectionBundle_imagQuad_chowlaSelberg g_src w peterssonShift α hΔ hL0 Φ_cm,
    serreTateJetBundle_topSlope g_tgt D hD ιK R_ten K_ord ν baseShift,
    bruinierJetPotential_chowlaSelberg_eq D hD ιK hR K_ord hν_pos] at hbost
  linarith

end HodgeAndSerreTateBundles

/-! ### 4. Closed `0`-Binder Realizations -/

section Realizations

private def scalarEvalRat (n : ℕ) : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) where
  toFun x := ![(n : ℚ) * x 0, (n : ℚ) * x 1, 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm]

private lemma scalarEvalRat_injective {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (scalarEvalRat n) := by
  intro x y hxy
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  ext i; fin_cases i
  · exact mul_left_cancel₀ hnQ (by simpa [scalarEvalRat] using congrFun hxy 0)
  · exact mul_left_cancel₀ hnQ (by simpa [scalarEvalRat] using congrFun hxy 1)

private def shearFrameRat : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x := ![x 0 + x 1, x 1]
  invFun y := ![y 0 - y 1, y 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp; ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp

private lemma finValuation_scalarEvalRat_eq_log {n : ℕ} (hn : 1 ≤ n) (μ_src μ_tgt : ℝ) :
    let Φ : ArakelovEvalHom ℚ (Fin 2) (Fin 3) :=
      ⟨⟨LinearEquiv.refl ℚ _, μ_src⟩, ⟨LinearEquiv.refl ℚ _, μ_tgt⟩, scalarEvalRat n⟩
    Φ.finValuation = Real.log (n : ℝ) := by
  dsimp only
  let Φ : ArakelovEvalHom ℚ (Fin 2) (Fin 3) :=
    ⟨⟨LinearEquiv.refl ℚ _, μ_src⟩, ⟨LinearEquiv.refl ℚ _, μ_tgt⟩, scalarEvalRat n⟩
  let A : Fin 3 × Fin 2 → 𝓞 ℚ := fun q ↦ if q = (0, 0) ∨ q = (1, 1) then (n : 𝓞 ℚ) else 0
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have hn0 : (n : 𝓞 ℚ) = 0 := by simpa [A] using congrFun h0 (0, 0)
    have hnQ : (n : ℚ) = 0 := by simpa using congrArg (algebraMap (𝓞 ℚ) ℚ) hn0
    exact (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)) hnQ
  have hmat : ∀ q : Fin 3 × Fin 2, Φ.frameMatrix q.1 q.2 = (A q : ℚ) := by
    rintro ⟨j, i⟩; fin_cases j <;> fin_cases i <;>
      simp [Φ, ArakelovEvalHom.frameMatrix, scalarEvalRat, A]
  have hspan : Ideal.span (Set.range A) = Ideal.span {(n : 𝓞 ℚ)} :=
    le_antisymm (Ideal.span_le.mpr <| by
        rintro _ ⟨⟨j, i⟩, rfl⟩; fin_cases j <;> fin_cases i <;> simp [A])
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span ⟨(0, 0), by simp [A]⟩)))
  have habs : (Ideal.span {(n : 𝓞 ℚ)}).absNorm = n := by
    rw [Ideal.absNorm_span_singleton,
      show (n : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) (n : ℤ) by simp, Algebra.norm_algebraMap,
      show Module.finrank ℤ (𝓞 ℚ) = 1 by
        simpa [Module.finrank_self] using NumberField.RingOfIntegers.rank ℚ,
      pow_one, Int.natAbs_natCast]
  rw [Φ.finValuation_eq_log_absNorm_of_integral A hA_ne hmat, hspan, habs]

/-- **Closed `0`-Binder Realization 1 (Non-Endomorphic Contrast & Contragredient Duality on
`Fin 2 → ℚ ↪ Fin 3 → ℚ`)**: constructs an injective non-endomorphic evaluation map `Φ` with
`finValuation = log 6`, `slopeDiff = 4`, and strict rescaling sensitivity under `(1, 3)`,
contrasted against `ofEndo V_src id` where rescaling cancels identically, and verifies
contragredient duality on the nontrivial shear frame `![x 0 + x 1, x 1]`. -/
private example :
    let V_sh : HermitianArakelovBundle ℚ (Fin 2) := ⟨shearFrameRat, 3⟩
    ∃ (Φ : ArakelovEvalHom ℚ (Fin 2) (Fin 3)) (V : HermitianArakelovBundle ℚ (Fin 2)),
      Function.Injective Φ.toLinearMap ∧ Φ.finValuation = Real.log 6 ∧ Φ.slopeDiff = 4 ∧
        Φ.finValuation - Φ.metrizedArchLogNorm ≤ Φ.tgt.topSlope - Φ.src.topSlope ∧
        (Φ.rescaleMetrics 1 3).slopeDiff = Φ.slopeDiff + 2 ∧
        (ArakelovEvalHom.ofEndo (V.rescaleMetric 5) LinearMap.id).metrizedArchLogNorm =
          (ArakelovEvalHom.ofEndo V LinearMap.id).metrizedArchLogNorm ∧
        (ArakelovEvalHom.ofEndo (V.rescaleMetric 5) LinearMap.id).slopeDiff = 0 ∧
        V_sh.dual.dual = V_sh ∧
        dotProduct (V_sh.dual.frame ![(2 : ℚ), 5]) (V_sh.frame ![(3 : ℚ), 7]) = 41 := by
  dsimp only
  let V_sh : HermitianArakelovBundle ℚ (Fin 2) := ⟨shearFrameRat, 3⟩
  let V_src : HermitianArakelovBundle ℚ (Fin 2) := ⟨LinearEquiv.refl ℚ _, 1⟩
  let V_tgt : HermitianArakelovBundle ℚ (Fin 3) := ⟨LinearEquiv.refl ℚ _, 5⟩
  let Φ : ArakelovEvalHom ℚ (Fin 2) (Fin 3) := ⟨V_src, V_tgt, scalarEvalRat 6⟩
  have hinj : Function.Injective Φ.toLinearMap := scalarEvalRat_injective (by decide)
  have hfin : Φ.finValuation = Real.log 6 := by
    simpa [Φ, V_src, V_tgt] using finValuation_scalarEvalRat_eq_log (by decide : 1 ≤ 6) 1 5
  have hsd : Φ.slopeDiff = 4 := by
    simp only [Φ, V_src, V_tgt, ArakelovEvalHom.slopeDiff, HermitianArakelovBundle.topSlope_eq]
    norm_num
  have hresc : (Φ.rescaleMetrics 1 3).slopeDiff = Φ.slopeDiff + 2 := by
    rw [Φ.rescaleMetrics_slopeDiff]; norm_num
  have hendo := ArakelovEvalHom.ofEndo_rescaleMetric_cancel V_src LinearMap.id 5
  have hdot : dotProduct (V_sh.dual.frame ![(2 : ℚ), 5]) (V_sh.frame ![(3 : ℚ), 7]) = 41 := by
    rw [V_sh.dual_frame_dotProduct]; simp [dotProduct, Fin.sum_univ_two]; norm_num
  exact ⟨Φ, V_src, hinj, hfin, hsd, (Φ.bost_arakelov_slope_inequality hinj).2.1, hresc,
    hendo.1, hendo.2.2.1, V_sh.dual_dual, hdot⟩

/-- **Closed `0`-Binder Realization 2 (Coupled `ℚ(i)` Hodge Bundle to `QuadNeg3 ↪ ℚ(ζ₁₂)`
Serre–Tate Jet Bundle & `Spec ℤ` Artin–Whaples Invariance)**: with non-degenerate parameters
`w = 3`, `peterssonShift = 1/2`, `α = 2`, `R_ten = 2`, `K_ord = 4`, `ν ≡ 2`, `rad ≡ 1/2`,
`baseShift = 2`, verifies unconditional `Spec ℤ` principal-divisor invariance on
`fourthRootGreenKernel` (`q = 2 / 3`, non-constant `Z n`) and both
`hodgeToJetEvalHom_bost_chowlaSelberg_bound` and `hodgeToJetEvalHom_imagQuad_covolume_bound`
against the external archimedean ceiling `B_inf = Ehom.metrizedArchLogNorm + 1`. -/
private example :
    let hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
    let ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ :=
      quadNeg3ToCyclotomicTwelve
    let P := hodgeSpecIntPairing fourthRootGreenKernel
    let Z : ℕ → ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv FourthRoot) :=
      fun n ↦ ⟨((n : ℤ) + 1, Finsupp.single 2 (n : ℤ)), (Finsupp.single (fourthRootEquiv 0) 1, 0)⟩
    let Y : ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv FourthRoot) :=
      ⟨(1, 0), (Finsupp.single (fourthRootEquiv 0) 1, 0)⟩
    let prinD : ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv FourthRoot) :=
      hodgeRatPrincipalDiv (2 / 3)
    let h_cs := (2 : ℝ) * colmezFaltingsHeight quadGaloisAction quadCmType
      (imagQuadSpectrum (-4) isImagQuadDisc_neg_four.1.ne_zero)
    let Ehom := hodgeToJetEvalHom (LinearEquiv.refl ℚ (Fin 2 → ℚ))
      (LinearEquiv.refl ℚ (Fin 3 → ℚ)) 3 h_cs (1 / 2) 3 hD3 ιK 2 4 (fun _ ↦ 2) 2 (scalarEvalRat 3)
    let B_inf : ℝ := Ehom.metrizedArchLogNorm + 1
    P.finPair prinD.finDiv Y.finDiv ≠ 0 ∧
      hodgeSectionBundleOfCMCycle ℚ (Fin 2) (LinearEquiv.refl ℚ _) P (fun n ↦ Z n + prinD) Y
          3 (1 / 2) =
        hodgeSectionBundleOfCMCycle ℚ (Fin 2) (LinearEquiv.refl ℚ _) P Z Y 3 (1 / 2) ∧
      Function.Injective Ehom.toLinearMap ∧ Ehom.finValuation = Real.log 3 ∧
      Ehom.src.topSlope = -(3 * 2 * Real.log (2 * Real.pi * chowlaSelbergPeriod (-4))) + 1 / 2 ∧
      Ehom.finValuation - B_inf ≤
        -(((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * chowlaSelbergLogPeriod 3 hD3 -
          (((4 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) * (((cmSet ιK).card : ℝ)⁻¹ *
            ∑ _σ ∈ cmSet ιK,
              Real.log (((((2 : ℕ) : ℝ)) / ((2 : ℕ) : ℝ)) *
                (Real.sqrt ((3 : ℕ) : ℝ) / (2 * Real.pi)))) +
          3 * 2 * Real.log (2 * Real.pi * chowlaSelbergPeriod (-4)) + (2 - 1 / 2) ∧
      0 < polydiscStirlingError ιK 2 4 (fun _ ↦ 2) (fun _ ↦ (1 / 2 : ℝ)) := by
  dsimp only
  set hD3 : Int.IsFundamentalDiscr (-(3 : ℤ)) := quadNeg3_discr_props.2.2.1
  set ιK : _root_.UnitaryShimura.QuadNeg3 →ₐ[ℚ] CyclotomicField 12 ℚ :=
    quadNeg3ToCyclotomicTwelve
  set P := hodgeSpecIntPairing fourthRootGreenKernel
  set Z : ℕ → ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv FourthRoot) :=
    fun n ↦ ⟨((n : ℤ) + 1, Finsupp.single 2 (n : ℤ)), (Finsupp.single (fourthRootEquiv 0) 1, 0)⟩
  set Y : ArithmeticDivisor (ℤ × (ℕ →₀ ℤ)) (CanonicalArchDiv FourthRoot) :=
    ⟨(1, 0), (Finsupp.single (fourthRootEquiv 0) 1, 0)⟩
  have hprin := hodgeSectionBundleOfCMCycle_principal_invariance
    (LinearEquiv.refl ℚ (Fin 2 → ℚ)) fourthRootGreenKernel Z Y (by simp [Y])
    (by norm_num : (2 / 3 : ℚ) ≠ 0) 3 (1 / 2)
  have hfin_ne :
      P.finPair (hodgeRatPrincipalDiv (X := FourthRoot) (2 / 3)).finDiv Y.finDiv ≠ 0 := by
    rw [hprin.1]
    have hlog : Real.log |(((2 / 3 : ℚ) : ℝ))| < 0 := by
      rw [show |(((2 / 3 : ℚ) : ℝ))| = 2 / 3 by norm_num]
      exact Real.log_neg (by norm_num) (by norm_num)
    simp only [Y, Int.cast_one, one_mul]; linarith
  have hL4 : 0 < quadDirichletLZero (-4) := by rw [quadDirichletLZero_neg_four]; norm_num
  set h_cs := (2 : ℝ) * colmezFaltingsHeight quadGaloisAction quadCmType
    (imagQuadSpectrum (-4) isImagQuadDisc_neg_four.1.ne_zero)
  set Ehom := hodgeToJetEvalHom (LinearEquiv.refl ℚ (Fin 2 → ℚ))
    (LinearEquiv.refl ℚ (Fin 3 → ℚ)) 3 h_cs (1 / 2) 3 hD3 ιK 2 4 (fun _ ↦ 2) 2 (scalarEvalRat 3)
  set B_inf : ℝ := Ehom.metrizedArchLogNorm + 1
  have hinj : Function.Injective Ehom.toLinearMap := scalarEvalRat_injective (by decide)
  have hfin : Ehom.finValuation = Real.log 3 := by
    simpa [Ehom, hodgeToJetEvalHom, hodgeSectionBundle, serreTateJetBundle] using
      finValuation_scalarEvalRat_eq_log (by decide : 1 ≤ 3) (3 * h_cs + 1 / 2)
        (bruinierJetPotential 3 hD3 ιK 2 4 (fun _ ↦ 2) + 2)
  have hsrc : Ehom.src.topSlope =
      -(3 * 2 * Real.log (2 * Real.pi * chowlaSelbergPeriod (-4))) + 1 / 2 :=
    hodgeSectionBundle_imagQuad_chowlaSelberg (LinearEquiv.refl ℚ (Fin 2 → ℚ))
      3 (1 / 2) 2 isImagQuadDisc_neg_four.1 hL4 quadCmType
  have hrad : ∀ σ, σ ∈ cmInflatedSubgroup ιK → 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 :=
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hten := (compact_polydisc_tensor_scale ιK (R_ten := 2) (K_ord := 4)
    (by norm_num) (by norm_num) (fun _ ↦ 2) (rad := fun _ ↦ (1 / 2 : ℝ))
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)).2
  have hmain := hodgeToJetEvalHom_bost_chowlaSelberg_bound
    (LinearEquiv.refl ℚ (Fin 2 → ℚ)) (LinearEquiv.refl ℚ (Fin 3 → ℚ)) 3 h_cs (1 / 2)
    3 hD3 ιK (by norm_num : 1 ≤ 2) (by norm_num : 2 ≤ 4) (fun _ _ ↦ by norm_num) hrad hten 2
    (scalarEvalRat 3) hinj B_inf (by dsimp [B_inf]; linarith)
  have hcov := hodgeToJetEvalHom_imagQuad_covolume_bound
    (LinearEquiv.refl ℚ (Fin 2 → ℚ)) (LinearEquiv.refl ℚ (Fin 3 → ℚ)) 3 (1 / 2) 2
    isImagQuadDisc_neg_four.1 hL4 quadCmType 3 hD3 ιK (by norm_num : 1 ≤ 2) 4
    (ν := fun _ ↦ 2) (fun _ _ ↦ by norm_num) 2 (scalarEvalRat 3) hinj B_inf
    (by dsimp [B_inf]; linarith)
  exact ⟨hfin_ne, hprin.2.2, hinj, hfin, hsrc, hcov, hmain.2.2.2⟩

end Realizations

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.HodgeJetBundle
