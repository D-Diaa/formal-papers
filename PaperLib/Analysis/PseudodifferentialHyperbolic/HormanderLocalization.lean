/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Microlocal.EllipticRegularity
public import PaperLib.Analysis.PseudodifferentialHyperbolic.HormanderBootstrap
public import Mathlib.Analysis.Calculus.VectorField

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TestFunction.FourierSeries
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp

/-!
# Local-to-Global Bridge for Hörmander's Hypoellipticity Theorem

This module bridges distributional sum-of-squares operators on an open set `Ω ⊆ ℝⁿ` to the global
regularized Sobolev bootstrap theorem `Hormander.bootstrap_smooth_rep`:

1. Extracting a spanning `n`-tuple of iterated Lie brackets near `x₀ ∈ Ω` with nonvanishing
   determinant on a ball `B(x₀, R₃) ⊆ Ω`, and cutting off `X₀`, `X_j`, `c` smoothly to compactly
   supported global vector fields and Schwartz functions preserving all brackets on `B(x₀, R₃)`.
2. Constructing the continuous cutoff-multiplication operator
   `mulCutoffCLM : 𝓢(ℝⁿ, ℂ) →L[ℂ] 𝓓(Ω, ℂ)` and proving that every localized distribution
   `w = u ∘ mulCutoffCLM φ₀` lies in `H^{s₀}(ℝⁿ, ℂ)` for some `s₀ : ℝ` via dual-lattice Fourier
   synthesis and polynomial growth of `localFourier`.
3. Matching the global operator `sumOfSquaresTD X̃₀ X̃ c̃ w` against `P u` on test functions
   supported in `B(x₀, R_mid)` by distributional integration by parts, invoking
   `bootstrap_smooth_rep`, and concluding `u.IsSmoothNear x₀`.

## Main declarations

* `Hormander.isSmoothNear_of_hormander_local`: local smoothness transfer from `P u` to `u` at any
  point `x₀ ∈ Ω` where the iterated Lie brackets of `X₀` and `X` span `ℝⁿ`.
-/

public section
noncomputable section

open scoped Distributions Topology FourierTransform ContDiff SchwartzMap
  RealInnerProductSpace LineDeriv BesselPotentialSpace
open Complex Filter Function MeasureTheory Set TopologicalSpace TestFunction
  TemperedDistribution

namespace Hormander

variable {n : ℕ} {κ : Type*}

/-! ### Section 1: Spanning Tuple Extraction and Local Cutoff of Vector Fields -/

private lemma exists_spanning_tuple {S : Set (Rn n → Rn n)} {x₀ : Rn n}
    (hspan : Submodule.span ℝ ((fun W : Rn n → Rn n ↦ W x₀) '' S) = ⊤) :
    ∃ W : Fin n → Rn n → Rn n,
      (∀ m : Fin n, W m ∈ S) ∧
      (Matrix.of fun m i : Fin n ↦ W m x₀ i).det ≠ 0 := by
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
    exists_linearIndependent ℝ ((fun W : Rn n → Rn n ↦ W x₀) '' S)
  let B : Module.Basis b ℝ (Rn n) :=
    Module.Basis.mk hb_li (by rw [Subtype.range_coe, hb_span, hspan])
  let B₀ : Module.Basis (Fin n) ℝ (Rn n) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let e : Fin n ≃ b := B₀.indexEquiv B
  have hW_ex : ∀ m : Fin n, ∃ W ∈ S, W x₀ = (e m : Rn n) := fun m ↦ hb_sub (e m).2
  choose W hW_mem hW_eq using hW_ex
  refine ⟨W, hW_mem, ?_⟩
  have hli : LinearIndependent ℝ (fun m : Fin n ↦ W m x₀) := by
    have hcomp : (fun m : Fin n ↦ W m x₀) = ((↑) : b → Rn n) ∘ e :=
      funext fun m ↦ hW_eq m
    rw [hcomp]
    exact hb_li.comp e e.injective
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun m i : Fin n ↦ W m x₀ i
  have hrow : A.row = (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) ∘ (fun m : Fin n ↦ W m x₀) := by
    ext m i
    rfl
  have hli_row : LinearIndependent ℝ A.row := by
    rw [hrow]
    exact hli.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).ker
  have hunit : IsUnit A := Matrix.linearIndependent_row_iff_isUnit.1 hli_row
  exact isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det A).1 hunit)

private lemma contDiffOn_lieBracket {Ω : Opens (Rn n)} {Y Z : Rn n → Rn n}
    (hY : ContDiffOn ℝ ∞ Y Ω) (hZ : ContDiffOn ℝ ∞ Z Ω) :
    ContDiffOn ℝ ∞ (VectorField.lieBracket ℝ Y Z) Ω := by
  have hfZ : ContDiffOn ℝ ∞ (fderivWithin ℝ Z Ω) Ω :=
    hZ.fderivWithin Ω.isOpen.uniqueDiffOn (by simp)
  have hfY : ContDiffOn ℝ ∞ (fderivWithin ℝ Y Ω) Ω :=
    hY.fderivWithin Ω.isOpen.uniqueDiffOn (by simp)
  have hmain : ContDiffOn ℝ ∞
      (fun x ↦ fderivWithin ℝ Z Ω x (Y x) - fderivWithin ℝ Y Ω x (Z x)) Ω :=
    (hfZ.clm_apply hY).sub (hfY.clm_apply hZ)
  refine hmain.congr fun x hx ↦ ?_
  change fderiv ℝ Z x (Y x) - fderiv ℝ Y x (Z x) = _
  rw [fderivWithin_of_isOpen Ω.isOpen hx, fderivWithin_of_isOpen Ω.isOpen hx]

private lemma contDiffOn_bracketSet {Ω : Opens (Rn n)}
    {X₀ : Rn n → Rn n} {X : κ → Rn n → Rn n}
    (hX₀ : ContDiffOn ℝ ∞ X₀ Ω) (hX : ∀ j : κ, ContDiffOn ℝ ∞ (X j) Ω)
    {S : ℕ → Set (Rn n → Rn n)}
    (hS0 : S 0 = {X₀} ∪ Set.range X)
    (hSsucc : ∀ r, S (r + 1) = S r ∪
      {W | ∃ Y ∈ ({X₀} ∪ Set.range X : Set (Rn n → Rn n)),
        ∃ Z ∈ S r, W = VectorField.lieBracket ℝ Y Z}) :
    ∀ (r : ℕ) (W : Rn n → Rn n), W ∈ S r → ContDiffOn ℝ ∞ W Ω := by
  intro r
  induction r with
  | zero =>
      intro W hW
      rw [hS0] at hW
      rcases hW with rfl | ⟨j, rfl⟩
      · exact hX₀
      · exact hX j
  | succ r ih =>
      intro W hW
      rw [hSsucc] at hW
      rcases hW with hW | ⟨Y, hY, Z, hZ, rfl⟩
      · exact ih W hW
      · have hYsm : ContDiffOn ℝ ∞ Y Ω := by
          rcases hY with rfl | ⟨j, rfl⟩
          · exact hX₀
          · exact hX j
        exact contDiffOn_lieBracket hYsm (ih Z hZ)

private def cutSmoothCompactVF {Ω : Opens (Rn n)} {χ : Rn n → ℝ}
    (hχ_sm : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ Ω) {Y : Rn n → Rn n} (hY : ContDiffOn ℝ ∞ Y Ω) :
    SmoothCompactVF n where
  toFun := fun x ↦ χ x • Y x
  smooth := hY.contDiff_smul_of_tsupport_subset Ω.isOpen hχ_sm.contDiffOn hχ_sub
  compactSupport := hχ_cpt.smul_right

private lemma cutSmoothCompactVF_eqOn {Ω : Opens (Rn n)} {χ : Rn n → ℝ}
    (hχ_sm : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ Ω) {Y : Rn n → Rn n} (hY : ContDiffOn ℝ ∞ Y Ω)
    {U : Set (Rn n)} (hχ1 : EqOn χ 1 U) :
    EqOn (cutSmoothCompactVF hχ_sm hχ_cpt hχ_sub hY).toFun Y U := fun x hx ↦ by
  change χ x • Y x = Y x
  rw [hχ1 hx, Pi.one_apply, one_smul]

private lemma exists_cutoff_vf_bracket_agree {Ω : Opens (Rn n)} {χ : Rn n → ℝ}
    (hχ_sm : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ Ω) {U : Set (Rn n)} (hU : IsOpen U) (hχ1 : EqOn χ 1 U)
    {X₀ : Rn n → Rn n} {X : κ → Rn n → Rn n}
    (hX₀ : ContDiffOn ℝ ∞ X₀ Ω) (hX : ∀ j : κ, ContDiffOn ℝ ∞ (X j) Ω)
    {S : ℕ → Set (Rn n → Rn n)}
    (hS0 : S 0 = {X₀} ∪ Set.range X)
    (hSsucc : ∀ r, S (r + 1) = S r ∪
      {W | ∃ Y ∈ ({X₀} ∪ Set.range X : Set (Rn n → Rn n)),
        ∃ Z ∈ S r, W = VectorField.lieBracket ℝ Y Z}) :
    ∀ (r : ℕ) (W : Rn n → Rn n), W ∈ S r →
      ∃ W' : SmoothCompactVF n,
        InVFBracketSet (cutSmoothCompactVF hχ_sm hχ_cpt hχ_sub hX₀)
          (fun j ↦ cutSmoothCompactVF hχ_sm hχ_cpt hχ_sub (hX j)) r W' ∧
        EqOn W'.toFun W U := by
  let X₀' := cutSmoothCompactVF hχ_sm hχ_cpt hχ_sub hX₀
  let X' : κ → SmoothCompactVF n := fun j ↦ cutSmoothCompactVF hχ_sm hχ_cpt hχ_sub (hX j)
  intro r
  induction r with
  | zero =>
      intro W hW
      rw [hS0] at hW
      rcases hW with rfl | ⟨j, rfl⟩
      · exact ⟨X₀', (inVFBracketSet_zero X₀' X' X₀').2 (Or.inl rfl),
          cutSmoothCompactVF_eqOn hχ_sm hχ_cpt hχ_sub hX₀ hχ1⟩
      · exact ⟨X' j, (inVFBracketSet_zero X₀' X' (X' j)).2 (Or.inr ⟨j, rfl⟩),
          cutSmoothCompactVF_eqOn hχ_sm hχ_cpt hχ_sub (hX j) hχ1⟩
  | succ r ih =>
      intro W hW
      rw [hSsucc] at hW
      rcases hW with hW | ⟨Y, hY, Z, hZ, rfl⟩
      · obtain ⟨W', hW'_in, hW'_eq⟩ := ih W hW
        exact ⟨W', (inVFBracketSet_succ X₀' X' r W').2 (Or.inl hW'_in), hW'_eq⟩
      · obtain ⟨Z', hZ'_in, hZ'_eq⟩ := ih Z hZ
        have hbr_eq {Y' : SmoothCompactVF n} (hY'_eq : EqOn Y'.toFun Y U) :
            EqOn (Y'.lieBracket Z').toFun (VectorField.lieBracket ℝ Y Z) U := fun x hx ↦ by
          rw [Y'.lieBracket_toFun Z']
          have hYev : Y'.toFun =ᶠ[𝓝 x] Y :=
            Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hY'_eq
          have hZev : Z'.toFun =ᶠ[𝓝 x] Z :=
            Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hZ'_eq
          exact hYev.lieBracket_vectorField_eq hZev
        rcases hY with rfl | ⟨j, rfl⟩
        · exact ⟨X₀'.lieBracket Z',
            (inVFBracketSet_succ X₀' X' r _).2 (Or.inr ⟨Z', hZ'_in, Or.inl rfl⟩),
            hbr_eq (cutSmoothCompactVF_eqOn hχ_sm hχ_cpt hχ_sub hX₀ hχ1)⟩
        · exact ⟨(X' j).lieBracket Z',
            (inVFBracketSet_succ X₀' X' r _).2 (Or.inr ⟨Z', hZ'_in, Or.inr ⟨j, rfl⟩⟩),
            hbr_eq (cutSmoothCompactVF_eqOn hχ_sm hχ_cpt hχ_sub (hX j) hχ1)⟩

private lemma continuousOn_matrix_det {Ω : Opens (Rn n)}
    {W : Fin n → Rn n → Rn n} (hW : ∀ m : Fin n, ContDiffOn ℝ ∞ (W m) Ω) :
    ContinuousOn (fun x ↦ (Matrix.of fun m i : Fin n ↦ W m x i).det) Ω := by
  have hcoord (m i : Fin n) : ContinuousOn (fun x ↦ W m x i) Ω :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (hW m)).continuousOn
  have hdet : (fun x ↦ (Matrix.of fun m i : Fin n ↦ W m x i).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, W (σ i) x i := by
    ext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  exact continuousOn_finsetSum _ fun σ _ ↦
    continuousOn_const.mul (continuousOn_finsetProd _ fun i _ ↦ hcoord (σ i) i)

/-! ### Section 2: Cutoff Multiplication `𝓢 →L 𝓓(Ω)` and Initial Sobolev Regularity -/

private def mulCutoffLM {Ω : Opens (Rn n)} (φ₀ : 𝓓(Ω, ℝ)) :
    𝓢(Rn n, ℂ) →ₗ[ℂ] 𝓓_{⟨tsupport φ₀, φ₀.hasCompactSupport⟩}(Rn n, ℂ) where
  toFun ψ :=
    ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (ψ.smooth ⊤)
      (ContDiffMapSupportedIn.of_support_subset (Complex.ofRealCLM.contDiff.comp φ₀.contDiff)
        (fun x hx ↦ subset_tsupport _ (by simpa using hx)))
  map_add' ψ₁ ψ₂ := by
    ext x
    change (φ₀ x : ℂ) * (ψ₁ x + ψ₂ x) = (φ₀ x : ℂ) * ψ₁ x + (φ₀ x : ℂ) * ψ₂ x
    ring
  map_smul' a ψ := by
    ext x
    change (φ₀ x : ℂ) * (a * ψ x) = a * ((φ₀ x : ℂ) * ψ x)
    ring

private lemma mulCutoffLM_apply {Ω : Opens (Rn n)} (φ₀ : 𝓓(Ω, ℝ)) (ψ : 𝓢(Rn n, ℂ))
    (x : Rn n) :
    mulCutoffLM φ₀ ψ x = (φ₀ x : ℂ) * ψ x :=
  rfl

private lemma continuous_mulCutoffLM {Ω : Opens (Rn n)} (φ₀ : 𝓓(Ω, ℝ)) :
    Continuous (mulCutoffLM φ₀) := by
  let K : Compacts (Rn n) := ⟨tsupport φ₀, φ₀.hasCompactSupport⟩
  let φ₀K : 𝓓_{K}(Rn n, ℂ) :=
    ContDiffMapSupportedIn.of_support_subset (Complex.ofRealCLM.contDiff.comp φ₀.contDiff)
      (fun x hx ↦ subset_tsupport _ (by simpa using hx))
  refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ (Rn n) ℂ)
    (ContDiffMapSupportedIn.withSeminorms ℂ (Rn n) ℂ ⊤ K) (mulCutoffLM φ₀) ?_
  refine Seminorm.IsBounded.of_real fun i ↦ ?_
  let s : Finset (ℕ × ℕ) := (Finset.range (i + 1)).image (fun j ↦ (0, j))
  refine ⟨s, 2 ^ i * ContDiffMapSupportedIn.supSeminorm ℂ (Rn n) ℂ ⊤ K i φ₀K, fun ψ ↦ ?_⟩
  have hM : ∀ j ≤ i, ∀ x : Rn n,
      ‖iteratedFDeriv ℝ j (ψ : Rn n → ℂ) x‖ ≤ (s.sup (schwartzSeminormFamily ℂ (Rn n) ℂ)) ψ := by
    intro j hj x
    refine (SchwartzMap.norm_iteratedFDeriv_le_seminorm (𝕜 := ℂ) ψ j x).trans ?_
    exact Seminorm.le_finset_sup_apply (s := s) (p := schwartzSeminormFamily ℂ (Rn n) ℂ)
      (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩)
  exact ContDiffMapSupportedIn.seminorm_bilinLeftCLM_mul_le φ₀K (ψ.smooth ⊤) hM le_rfl

private def mulCutoffCLM {Ω : Opens (Rn n)} (φ₀ : 𝓓(Ω, ℝ)) :
    𝓢(Rn n, ℂ) →L[ℂ] 𝓓(Ω, ℂ) :=
  (TestFunction.ofSupportedInCLM (n := ⊤) ℂ
      (K := ⟨tsupport φ₀, φ₀.hasCompactSupport⟩) φ₀.tsupport_subset).comp
    ⟨mulCutoffLM φ₀, continuous_mulCutoffLM φ₀⟩

private lemma mulCutoffCLM_apply {Ω : Opens (Rn n)} (φ₀ : 𝓓(Ω, ℝ)) (ψ : 𝓢(Rn n, ℂ))
    (x : Rn n) :
    mulCutoffCLM φ₀ ψ x = (φ₀ x : ℂ) * ψ x :=
  mulCutoffLM_apply φ₀ ψ x

private lemma exists_memSobolev_cutoff_dist {Ω : Opens (Rn n)}
    (u : 𝓓'(Ω, ℂ)) (φ₀ : 𝓓(Ω, ℝ)) :
    ∃ s₀ : ℝ, MemSobolev s₀ 2 (u.complexPairing.comp (mulCutoffCLM φ₀)) := by
  let w : 𝓢'(Rn n, ℂ) := u.complexPairing.comp (mulCutoffCLM φ₀)
  obtain ⟨K₁, hK₁, hφ₀K₁, hK₁Ω⟩ :=
    exists_compact_between φ₀.hasCompactSupport Ω.isOpen φ₀.tsupport_subset
  obtain ⟨K₂, hK₂, hK₁K₂, hK₂Ω⟩ := exists_compact_between hK₁ Ω.isOpen hK₁Ω
  obtain ⟨χ, hχ_sm, -, hχ1, -, hχ_supp⟩ := hK₁.exists_contDiff_cutoff isOpen_interior hK₁K₂
  let K : Compacts (Rn n) := ⟨K₂, hK₂⟩
  have hKΩ : (K : Set (Rn n)) ⊆ Ω := hK₂Ω
  have hχc : ContDiff ℝ ∞ fun y : Rn n ↦ (χ y : ℂ) := Complex.ofRealCLM.contDiff.comp hχ_sm
  have hχK_supp : support (fun y : Rn n ↦ (χ y : ℂ)) ⊆ K₂ := fun y hy ↦
    interior_subset (hχ_supp (subset_tsupport _ (by simpa using hy)))
  let χK : 𝓓_{K}(Rn n, ℂ) := ContDiffMapSupportedIn.of_support_subset hχc hχK_supp
  let χD : 𝓓(Ω, ℂ) := ofSupportedIn hKΩ χK
  obtain ⟨L, _, _, hL⟩ := ZLattice.exists_forall_add_mem_eq_zero_of_isBounded hK₂.isBounded
  let Ldual := ZLattice.dual L
  let vL : ℂ := (ZLattice.covolume L : ℂ)⁻¹
  let φ₀S : 𝓢(Rn n, ℂ) :=
    (φ₀.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp φ₀.contDiff)
  have hφ₀S_apply (y : Rn n) : φ₀S y = (φ₀ y : ℂ) := rfl
  obtain ⟨C₁_raw, k₁, hC₁_raw⟩ := u.exists_norm_localFourier_le χD
  let C₁ : ℝ := max C₁_raw 0
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  have hC₁ (ζ : Rn n) : ‖u.localFourier χD ζ‖ ≤ C₁ * (1 + ‖ζ‖) ^ k₁ :=
    (hC₁_raw ζ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  let rL : ℕ := Module.finrank ℤ Ldual + 1
  let Kdeg : ℕ := k₁ + rL
  have hFφ₀_decay : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ ζ : Rn n,
      (1 + ‖ζ‖) ^ Kdeg * ‖(𝓕 φ₀S : 𝓢(Rn n, ℂ)) ζ‖ ≤ C₂ := by
    let M₂ : ℝ := ∑ j ∈ Finset.range (Kdeg + 1),
      (Kdeg.choose j : ℝ) * SchwartzMap.seminorm ℂ j 0 (𝓕 φ₀S : 𝓢(Rn n, ℂ))
    refine ⟨M₂, Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _),
      fun ζ ↦ ?_⟩
    have hbin : (1 + ‖ζ‖) ^ Kdeg = ∑ j ∈ Finset.range (Kdeg + 1),
        (Kdeg.choose j : ℝ) * ‖ζ‖ ^ j := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]
    rw [hbin, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ j 0 (𝓕 φ₀S : 𝓢(Rn n, ℂ)) ζ
  obtain ⟨C₂, hC₂0, hC₂⟩ := hFφ₀_decay
  let a : Ldual → ℝ := fun m ↦ ((1 + ‖(m : Rn n)‖) ^ rL)⁻¹
  have ha_sum : Summable a :=
    ZLattice.summable_one_add_norm_pow_inv Ldual (r := rL) (by dsimp only [rL]; omega)
  have ha_nn (m : Ldual) : 0 ≤ a m := by dsimp only [a]; positivity
  let term : Rn n → Ldual → ℂ := fun η m ↦
    vL * (𝓕 φ₀S : 𝓢(Rn n, ℂ)) (η + (m : Rn n)) * u.localFourier χD (-(m : Rn n))
  let B : ℝ := ‖vL‖ * C₁ * C₂
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (norm_nonneg _) hC₁0) hC₂0
  have hterm_bd (η : Rn n) (m : Ldual) :
      ‖term η m‖ ≤ B * (1 + ‖η‖) ^ Kdeg * a m := by
    have hpeetre : 1 + ‖(m : Rn n)‖ ≤ (1 + ‖η‖) * (1 + ‖η + (m : Rn n)‖) := by
      have htri : ‖(m : Rn n)‖ ≤ ‖η + (m : Rn n)‖ + ‖η‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (η + (m : Rn n)) η
      have hprod : 0 ≤ ‖η‖ * ‖η + (m : Rn n)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith
    have hpow : (1 + ‖(m : Rn n)‖) ^ Kdeg * ‖(𝓕 φ₀S : 𝓢(Rn n, ℂ)) (η + (m : Rn n))‖ ≤
        (1 + ‖η‖) ^ Kdeg * C₂ := by
      calc (1 + ‖(m : Rn n)‖) ^ Kdeg * ‖(𝓕 φ₀S : 𝓢(Rn n, ℂ)) (η + (m : Rn n))‖
          ≤ ((1 + ‖η‖) * (1 + ‖η + (m : Rn n)‖)) ^ Kdeg *
              ‖(𝓕 φ₀S : 𝓢(Rn n, ℂ)) (η + (m : Rn n))‖ := by
            gcongr
        _ = (1 + ‖η‖) ^ Kdeg *
              ((1 + ‖η + (m : Rn n)‖) ^ Kdeg * ‖(𝓕 φ₀S : 𝓢(Rn n, ℂ)) (η + (m : Rn n))‖) := by
            rw [mul_pow, mul_assoc]
        _ ≤ (1 + ‖η‖) ^ Kdeg * C₂ := by
            gcongr; exact hC₂ (η + (m : Rn n))
    have hpos_m : (0 : ℝ) < (1 + ‖(m : Rn n)‖) ^ rL := by positivity
    have hF_le : ‖(𝓕 φ₀S : 𝓢(Rn n, ℂ)) (η + (m : Rn n))‖ * (1 + ‖(m : Rn n)‖) ^ k₁ ≤
        (1 + ‖η‖) ^ Kdeg * C₂ * a m := by
      rw [show a m = ((1 + ‖(m : Rn n)‖) ^ rL)⁻¹ from rfl, ← div_eq_mul_inv,
        le_div_iff₀ hpos_m]
      calc ‖(𝓕 φ₀S : 𝓢(Rn n, ℂ)) (η + (m : Rn n))‖ * (1 + ‖(m : Rn n)‖) ^ k₁ *
            (1 + ‖(m : Rn n)‖) ^ rL
          = (1 + ‖(m : Rn n)‖) ^ Kdeg * ‖(𝓕 φ₀S : 𝓢(Rn n, ℂ)) (η + (m : Rn n))‖ := by
            dsimp only [Kdeg]; rw [pow_add]; ring
        _ ≤ (1 + ‖η‖) ^ Kdeg * C₂ := hpow
    dsimp only [term]
    rw [norm_mul, norm_mul]
    have hloc : ‖u.localFourier χD (-(m : Rn n))‖ ≤ C₁ * (1 + ‖(m : Rn n)‖) ^ k₁ := by
      simpa [norm_neg] using hC₁ (-(m : Rn n))
    calc ‖vL‖ * ‖(𝓕 φ₀S : 𝓢(Rn n, ℂ)) (η + (m : Rn n))‖ * ‖u.localFourier χD (-(m : Rn n))‖
        ≤ ‖vL‖ * ‖(𝓕 φ₀S : 𝓢(Rn n, ℂ)) (η + (m : Rn n))‖ * (C₁ * (1 + ‖(m : Rn n)‖) ^ k₁) := by
          gcongr
      _ = ‖vL‖ * C₁ * (‖(𝓕 φ₀S : 𝓢(Rn n, ℂ)) (η + (m : Rn n))‖ * (1 + ‖(m : Rn n)‖) ^ k₁) := by
          ring
      _ ≤ ‖vL‖ * C₁ * ((1 + ‖η‖) ^ Kdeg * C₂ * a m) := by
          gcongr
      _ = B * (1 + ‖η‖) ^ Kdeg * a m := by dsimp only [B]; ring
  let F : Rn n → ℂ := fun η ↦ ∑' m : Ldual, term η m
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro η₀
    let R : ℝ := ‖η₀‖ + 1
    have hball_mem : Metric.ball (0 : Rn n) R ∈ 𝓝 η₀ :=
      Metric.isOpen_ball.mem_nhds (by simp [R])
    have hcont_on : ContinuousOn F (Metric.ball (0 : Rn n) R) := by
      have hterm_cont (m : Ldual) : Continuous (fun η : Metric.ball (0 : Rn n) R ↦ term η.1 m) :=
        (continuous_const.mul ((𝓕 φ₀S : 𝓢(Rn n, ℂ)).continuous.comp
          (continuous_subtype_val.add continuous_const))).mul continuous_const
      have hsub := continuous_tsum hterm_cont (ha_sum.mul_left (B * (1 + R) ^ Kdeg))
        fun m η ↦ (hterm_bd η.1 m).trans (by
          have hηR : ‖η.1‖ ≤ R := (mem_ball_zero_iff.1 η.2).le
          gcongr)
      exact continuousOn_iff_continuous_domRestrict.2 hsub
    exact hcont_on.continuousAt hball_mem
  have hF_bd (η : Rn n) : ‖F η‖ ≤ (B * ∑' m : Ldual, a m) * (1 + ‖η‖) ^ Kdeg := by
    have hsum_norm : Summable (fun m : Ldual ↦ ‖term η m‖) :=
      (ha_sum.mul_left (B * (1 + ‖η‖) ^ Kdeg)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ hterm_bd η m)
    calc ‖F η‖ ≤ ∑' m : Ldual, ‖term η m‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' m : Ldual, B * (1 + ‖η‖) ^ Kdeg * a m :=
          hsum_norm.tsum_le_tsum (fun m ↦ hterm_bd η m)
            (ha_sum.mul_left (B * (1 + ‖η‖) ^ Kdeg))
      _ = B * (1 + ‖η‖) ^ Kdeg * (∑' m : Ldual, a m) := tsum_mul_left
      _ = (B * ∑' m : Ldual, a m) * (1 + ‖η‖) ^ Kdeg := by ring
  have hFw_eq (ψ : 𝓢(Rn n, ℂ)) : (𝓕 w) ψ = ∫ η : Rn n, ψ η * F η := by
    have hFψ_sm : ContDiff ℝ ∞ (fun y : Rn n ↦ (φ₀ y : ℂ) * (𝓕 ψ : 𝓢(Rn n, ℂ)) y) :=
      (Complex.ofRealCLM.contDiff.comp φ₀.contDiff).mul ((𝓕 ψ : 𝓢(Rn n, ℂ)).smooth ⊤)
    have hFψ_K : support (fun y : Rn n ↦ (φ₀ y : ℂ) * (𝓕 ψ : 𝓢(Rn n, ℂ)) y) ⊆ K₂ := fun y hy ↦
      interior_subset (hK₁K₂ (interior_subset (hφ₀K₁ (subset_tsupport _
        (by simpa using left_ne_zero_of_mul hy)))))
    let fK : 𝓓_{K}(Rn n, ℂ) := ContDiffMapSupportedIn.of_support_subset hFψ_sm hFψ_K
    have hχ_one : EqOn χK 1 (support fK) := fun y hy ↦ by
      have hy0 : φ₀ y ≠ 0 := by
        simpa [fK, ContDiffMapSupportedIn.coe_of_support_subset] using left_ne_zero_of_mul hy
      change (χ y : ℂ) = 1
      rw [interior_subset (hχ1 (interior_subset (hφ₀K₁ (subset_tsupport _ hy0)))),
        Complex.ofReal_one]
    let Λ : 𝓓_{K}(Rn n, ℂ) →L[ℂ] ℂ := u.complexPairing ∘L ofSupportedInCLM ℂ hKΩ
    have hmap := (ContDiffMapSupportedIn.hasSum_fourier_smul_modulate L fK χK
      (fun z hz ℓ h ↦ Subtype.ext (hL z hz ℓ ℓ.2 h)) hχ_one).map Λ Λ.continuous
    have hΛf : Λ fK = (𝓕 w) ψ := by
      change u.complexPairing (ofSupportedIn hKΩ fK) = u.complexPairing (mulCutoffCLM φ₀ (𝓕 ψ))
      refine congrArg u.complexPairing ?_
      ext y
      rw [coe_ofSupportedIn, mulCutoffCLM_apply]
      rfl
    have hterm_int (m : Ldual) :
        Λ (((ZLattice.covolume L : ℂ)⁻¹ * 𝓕 (fK : Rn n → ℂ) m) • χK.modulate m) =
          ∫ η : Rn n, ψ η * term η m := by
      have hloc := u.localFourier_eq_complexPairing_modulate hKΩ (φ := χD) (f := χK)
        (fun _ ↦ rfl) (-(m : Rn n))
      rw [neg_neg] at hloc
      have hΛm : Λ (((ZLattice.covolume L : ℂ)⁻¹ * 𝓕 (fK : Rn n → ℂ) m) • χK.modulate m) =
          vL * 𝓕 (fK : Rn n → ℂ) m * u.localFourier χD (-(m : Rn n)) := by
        rw [map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply, coe_ofSupportedInCLM, ← hloc]
      have hFfK : 𝓕 (fK : Rn n → ℂ) m =
          ∫ η : Rn n, ψ η * (𝓕 φ₀S : 𝓢(Rn n, ℂ)) (η + (m : Rn n)) := by
        have hfK_coe : (fK : Rn n → ℂ) = fun y ↦ (φ₀ y : ℂ) * (𝓕 ψ : 𝓢(Rn n, ℂ)) y := by
          ext y; simp [fK, ContDiffMapSupportedIn.coe_of_support_subset]
        rw [hfK_coe, Real.fourier_eq]
        have hstep1 :
            (∫ y : Rn n, 𝐞 (-⟪y, (m : Rn n)⟫) • ((φ₀ y : ℂ) * (𝓕 ψ : 𝓢(Rn n, ℂ)) y)) =
              ∫ y : Rn n, ∫ η : Rn n,
                (φ₀ y : ℂ) * ψ η * (𝐞 (-⟪y, η + (m : Rn n)⟫) : ℂ) := by
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          have hFψy : (𝓕 ψ : 𝓢(Rn n, ℂ)) y = ∫ η : Rn n, 𝐞 (-⟪y, η⟫) • ψ η := by
            change 𝓕 (ψ : Rn n → ℂ) y = _
            rw [Real.fourier_eq]
            refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
            dsimp only
            rw [real_inner_comm]
          rw [hFψy, Circle.smul_def, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
          simp only [Circle.smul_def, smul_eq_mul, inner_add_right, neg_add,
            AddChar.map_add_eq_mul, Circle.coe_mul]
          ring
        have hprod_int : Integrable (Function.uncurry fun y η : Rn n ↦
            (φ₀ y : ℂ) * ψ η * (𝐞 (-⟪y, η + (m : Rn n)⟫) : ℂ))
            ((volume : Measure (Rn n)).prod volume) := by
          have h1 : Integrable (fun y : Rn n ↦ ‖(φ₀ y : ℂ)‖) volume :=
            (Complex.ofRealCLM.continuous.comp φ₀.continuous).norm.integrable_of_hasCompactSupport
              (φ₀.hasCompactSupport.comp_left Complex.ofReal_zero).norm
          have h2 : Integrable (fun η : Rn n ↦ ‖ψ η‖) volume := ψ.integrable.norm
          have hmeas : AEStronglyMeasurable (Function.uncurry fun y η : Rn n ↦
              (φ₀ y : ℂ) * ψ η * (𝐞 (-⟪y, η + (m : Rn n)⟫) : ℂ))
              ((volume : Measure (Rn n)).prod volume) := by
            have hcont : Continuous (fun p : Rn n × Rn n ↦
                (φ₀ p.1 : ℂ) * ψ p.2 * (𝐞 (-⟪p.1, p.2 + (m : Rn n)⟫) : ℂ)) := by
              refine ((Complex.ofRealCLM.continuous.comp (φ₀.continuous.comp continuous_fst)).mul
                (ψ.continuous.comp continuous_snd)).mul ?_
              exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp
                (continuous_neg.comp (continuous_fst.inner
                  (continuous_snd.add continuous_const))))
            exact hcont.aestronglyMeasurable
          refine (h1.mul_prod h2).mono' hmeas (Eventually.of_forall fun p ↦ ?_)
          change ‖(φ₀ p.1 : ℂ) * ψ p.2 * (𝐞 (-⟪p.1, p.2 + (m : Rn n)⟫) : ℂ)‖ ≤ _
          rw [norm_mul, norm_mul, Circle.norm_coe, mul_one]
        rw [hstep1, MeasureTheory.integral_integral_swap hprod_int]
        refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
        dsimp only
        have hFφ₀_eq : (𝓕 φ₀S : 𝓢(Rn n, ℂ)) (η + (m : Rn n)) =
            ∫ y : Rn n, (φ₀ y : ℂ) * (𝐞 (-⟪y, η + (m : Rn n)⟫) : ℂ) := by
          change 𝓕 (φ₀S : Rn n → ℂ) (η + (m : Rn n)) = _
          rw [Real.fourier_eq]
          refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          simp [Circle.smul_def, hφ₀S_apply, mul_comm]
        rw [hFφ₀_eq, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
      rw [hΛm, hFfK,
        show vL * (∫ η : Rn n, ψ η * (𝓕 φ₀S : 𝓢(Rn n, ℂ)) (η + (m : Rn n))) *
            u.localFourier χD (-(m : Rn n)) =
          (vL * u.localFourier χD (-(m : Rn n))) *
            ∫ η : Rn n, ψ η * (𝓕 φ₀S : 𝓢(Rn n, ℂ)) (η + (m : Rn n)) by ring,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
      dsimp only [term]; ring
    have hψ_weight_int : Integrable (fun η : Rn n ↦ ‖ψ η‖ * (B * (1 + ‖η‖) ^ Kdeg)) volume := by
      have hpow (η : Rn n) : (1 + ‖η‖) ^ Kdeg =
          ∑ j ∈ Finset.range (Kdeg + 1), (Kdeg.choose j : ℝ) * ‖η‖ ^ j := by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_comm]
      have hsum_int : Integrable (fun η : Rn n ↦
          ∑ j ∈ Finset.range (Kdeg + 1), (Kdeg.choose j : ℝ) * (‖η‖ ^ j * ‖ψ η‖)) volume :=
        integrable_finsetSum _ fun j _ ↦
          (ψ.integrable_pow_mul volume j).const_mul (Kdeg.choose j : ℝ)
      refine (hsum_int.const_mul B).congr (Eventually.of_forall fun η ↦ ?_)
      dsimp only
      rw [hpow η, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_m (m : Ldual) : Integrable (fun η : Rn n ↦ ψ η * term η m) volume := by
      have hcont : Continuous (fun η : Rn n ↦ ψ η * term η m) :=
        ψ.continuous.mul ((continuous_const.mul ((𝓕 φ₀S : 𝓢(Rn n, ℂ)).continuous.comp
          (continuous_id.add continuous_const))).mul continuous_const)
      refine (hψ_weight_int.mul_const (a m)).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun η ↦ ?_)
      rw [norm_mul]
      calc ‖ψ η‖ * ‖term η m‖ ≤ ‖ψ η‖ * (B * (1 + ‖η‖) ^ Kdeg * a m) :=
            mul_le_mul_of_nonneg_left (hterm_bd η m) (norm_nonneg _)
        _ = ‖ψ η‖ * (B * (1 + ‖η‖) ^ Kdeg) * a m := by ring
    have hsum_int_norm : Summable (fun m : Ldual ↦ ∫ η : Rn n, ‖ψ η * term η m‖) := by
      refine (ha_sum.mul_left (∫ η : Rn n, ‖ψ η‖ * (B * (1 + ‖η‖) ^ Kdeg))).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
      calc ∫ η : Rn n, ‖ψ η * term η m‖
          ≤ ∫ η : Rn n, ‖ψ η‖ * (B * (1 + ‖η‖) ^ Kdeg) * a m :=
            integral_mono (hint_m m).norm (hψ_weight_int.mul_const (a m)) fun η ↦ by
              rw [norm_mul]
              calc ‖ψ η‖ * ‖term η m‖ ≤ ‖ψ η‖ * (B * (1 + ‖η‖) ^ Kdeg * a m) :=
                    mul_le_mul_of_nonneg_left (hterm_bd η m) (norm_nonneg _)
                _ = ‖ψ η‖ * (B * (1 + ‖η‖) ^ Kdeg) * a m := by ring
        _ = (∫ η : Rn n, ‖ψ η‖ * (B * (1 + ‖η‖) ^ Kdeg)) * a m := integral_mul_const _ _
    have htsum_eq : (𝓕 w) ψ = ∑' m : Ldual, ∫ η : Rn n, ψ η * term η m := by
      rw [← hΛf, ← hmap.tsum_eq]
      exact tsum_congr hterm_int
    rw [htsum_eq, integral_tsum_of_summable_integral_norm hint_m hsum_int_norm]
    refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
    have hsum_η : Summable (fun m : Ldual ↦ term η m) :=
      ((ha_sum.mul_left (B * (1 + ‖η‖) ^ Kdeg)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ hterm_bd η m)).of_norm
    exact (tsum_mul_left (a := ψ η)).trans rfl
  let s₀ : ℝ := -((Kdeg : ℝ) + (n : ℝ) + 1)
  let G : Rn n → ℂ := fun η ↦ ((1 + ‖η‖ ^ 2) ^ (s₀ / 2) : ℝ) • F η
  have hG_lp : MemLp G 2 (volume : Measure (Rn n)) := by
    have hbase : MemLp (fun η : Rn n ↦ (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)) 2
        (volume : Measure (Rn n)) :=
      TauCeti.memLp_rpow_neg_one_add_norm_sq volume (s := (n : ℝ) + 1) (by
        rw [finrank_euclideanSpace_fin]; linarith)
    let C_G : ℝ := (B * ∑' m : Ldual, a m) * 2 ^ Kdeg
    have hC_G0 : 0 ≤ C_G :=
      mul_nonneg (mul_nonneg hB0 (tsum_nonneg ha_nn)) (by positivity)
    have hG_cont : Continuous G :=
      ((by fun_prop : Continuous fun η : Rn n ↦ 1 + ‖η‖ ^ 2).rpow_const
        fun η ↦ Or.inl (by positivity : (0 : ℝ) < 1 + ‖η‖ ^ 2).ne').smul hF_cont
    refine (hbase.const_mul C_G).mono' hG_cont.aestronglyMeasurable
      (Eventually.of_forall fun η ↦ ?_)
    have h1η : (1 + ‖η‖) ^ Kdeg ≤ 2 ^ Kdeg * (1 + ‖η‖ ^ 2) ^ ((Kdeg : ℝ) / 2) := by
      have hsq : 1 + ‖η‖ ≤ 2 * (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2) := by
        have h1 : 1 ≤ (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2) :=
          Real.one_le_rpow (by nlinarith [sq_nonneg ‖η‖]) (by norm_num)
        have h2 : ‖η‖ ≤ (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow]
          exact (Real.sqrt_sq (norm_nonneg η)).symm.le.trans
            (Real.sqrt_le_sqrt (by linarith))
        linarith
      calc (1 + ‖η‖) ^ Kdeg ≤ (2 * (1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ Kdeg := by gcongr
        _ = 2 ^ Kdeg * ((1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ Kdeg := mul_pow _ _ _
        _ = 2 ^ Kdeg * (1 + ‖η‖ ^ 2) ^ ((Kdeg : ℝ) / 2) := by
            rw [← Real.rpow_natCast ((1 + ‖η‖ ^ 2) ^ ((1 : ℝ) / 2)),
              ← Real.rpow_mul (by positivity)]
            congr 2; ring
    dsimp only [G]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (1 + ‖η‖ ^ 2) ^ (s₀ / 2) * ‖F η‖
        ≤ (1 + ‖η‖ ^ 2) ^ (s₀ / 2) * ((B * ∑' m : Ldual, a m) * (1 + ‖η‖) ^ Kdeg) :=
          mul_le_mul_of_nonneg_left (hF_bd η) (by positivity)
      _ ≤ (1 + ‖η‖ ^ 2) ^ (s₀ / 2) *
            ((B * ∑' m : Ldual, a m) * (2 ^ Kdeg * (1 + ‖η‖ ^ 2) ^ ((Kdeg : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1η (mul_nonneg hB0 (tsum_nonneg ha_nn))) (by positivity)
      _ = C_G * ((1 + ‖η‖ ^ 2) ^ (s₀ / 2) * (1 + ‖η‖ ^ 2) ^ ((Kdeg : ℝ) / 2)) := by
          dsimp only [C_G]; ring
      _ = C_G * (1 + ‖η‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := by
          rw [← Real.rpow_add (by positivity)]
          congr 2; dsimp only [s₀]; ring
  refine ⟨s₀, TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier.2 ⟨hG_lp.toLp G, ?_⟩⟩
  ext ψ
  rw [TemperedDistribution.smulLeftCLM_apply_apply, hFw_eq, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hG_lp.coeFn_toLp] with η hη
  have hg_temp : (fun x : Rn n ↦ (((1 + ‖x‖ ^ 2) ^ (s₀ / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
    convert besselRegWeight_hasTemperateGrowth (E := Rn n) s₀ 0 0 using 1
    ext x
    exact (besselRegWeight_zero_tau s₀ 0 x).symm
  rw [SchwartzMap.smulLeftCLM_apply_apply hg_temp, hη]
  simp only [G, Complex.real_smul, smul_eq_mul]
  ring

/-! ### Section 3: Distributional Integration-by-Parts Bridge -/

private def toTestOfSchwartz {Ω : Opens (Rn n)} (ψ : 𝓢(Rn n, ℂ))
    (hψ_cpt : HasCompactSupport (ψ : Rn n → ℂ))
    (hψ_sub : tsupport (ψ : Rn n → ℂ) ⊆ Ω) : 𝓓(Ω, ℂ) :=
  ⟨ψ, ψ.smooth ⊤, hψ_cpt, hψ_sub⟩

private lemma tsupport_schwartzMul_subset_right (f g : 𝓢(Rn n, ℂ)) :
    tsupport ((schwartzMul f g : 𝓢(Rn n, ℂ)) : Rn n → ℂ) ⊆ tsupport (g : Rn n → ℂ) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
  apply subset_tsupport
  intro h0
  exact hx (by rw [schwartzMul_apply, h0, mul_zero])

private lemma tsupport_vfAdjointSchwartz_subset (V : SmoothCompactVF n) (ψ : 𝓢(Rn n, ℂ)) :
    tsupport ((V.vfAdjointSchwartz ψ : 𝓢(Rn n, ℂ)) : Rn n → ℂ) ⊆ tsupport (ψ : Rn n → ℂ) := by
  have hfun : ((V.vfAdjointSchwartz ψ : 𝓢(Rn n, ℂ)) : Rn n → ℂ) =
      (-(V.vfOpSchwartz ψ : Rn n → ℂ)) -
        (SchwartzMap.smulLeftCLM ℂ (V.div : Rn n → ℂ) ψ : Rn n → ℂ) := by
    ext x
    rw [V.vfAdjointSchwartz_apply, sub_apply, neg_apply, Pi.sub_apply, Pi.neg_apply]
  rw [hfun]
  refine (tsupport_sub _ _).trans (union_subset ?_ ?_)
  · rw [tsupport_neg]
    exact tsupport_vfOpSchwartz_subset V ψ
  · refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
    apply subset_tsupport
    intro h0
    have hsm : (SchwartzMap.smulLeftCLM ℂ (V.div : Rn n → ℂ) ψ) x = 0 := by
      rw [SchwartzMap.smulLeftCLM_apply_apply V.div.hasTemperateGrowth, h0, smul_zero]
    exact hx hsm

private lemma complexPairing_finset_sum {Ω : Opens (Rn n)} {ι : Type*} (s : Finset ι)
    (T : ι → 𝓓'(Ω, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (∑ i ∈ s, T i).complexPairing φ = ∑ i ∈ s, (T i).complexPairing φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Distribution.complexPairing_apply]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Distribution.complexPairing_add, ih]

private lemma complexPairing_vfDist_eq_adjoint {Ω : Opens (Rn n)}
    {U₀ : Set (Rn n)} (hU₀Ω : U₀ ⊆ Ω)
    {Y : Rn n → Rn n} (hY : ContDiffOn ℝ ∞ Y Ω)
    (Y' : SmoothCompactVF n) (hY_eq : EqOn Y'.toFun Y U₀)
    (T : 𝓓'(Ω, ℂ)) (ψ : 𝓢(Rn n, ℂ))
    (hψ_cpt : HasCompactSupport (ψ : Rn n → ℂ))
    (hψ_sub : tsupport (ψ : Rn n → ℂ) ⊆ U₀) :
    (∑ i : Fin n, Distribution.smulLeftOnCLM
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((EuclideanSpace.proj i).contDiff.comp_contDiffOn hY))
      (∂_{EuclideanSpace.single i (1 : ℝ)} T)).complexPairing
        (toTestOfSchwartz ψ hψ_cpt (hψ_sub.trans hU₀Ω)) =
      T.complexPairing (toTestOfSchwartz (Y'.vfAdjointSchwartz ψ)
        (HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact
          ((subset_tsupport _).trans (tsupport_vfAdjointSchwartz_subset Y' ψ)))
        ((tsupport_vfAdjointSchwartz_subset Y' ψ).trans (hψ_sub.trans hU₀Ω))) := by
  rw [complexPairing_finset_sum]
  let termT : Fin n → 𝓓(Ω, ℂ) := fun i ↦
    -∂_{eVec n i} (toTestOfSchwartz (schwartzMul (Y'.coord i) ψ)
      (HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact
        ((subset_tsupport _).trans (tsupport_schwartzMul_subset_right (Y'.coord i) ψ)))
      ((tsupport_schwartzMul_subset_right (Y'.coord i) ψ).trans (hψ_sub.trans hU₀Ω)))
  have hterm (i : Fin n) :
      (Distribution.smulLeftOnCLM
        (Complex.ofRealCLM.contDiff.comp_contDiffOn
          ((EuclideanSpace.proj i).contDiff.comp_contDiffOn hY))
        (∂_{EuclideanSpace.single i (1 : ℝ)} T)).complexPairing
          (toTestOfSchwartz ψ hψ_cpt (hψ_sub.trans hU₀Ω)) =
        T.complexPairing (termT i) := by
    have hmul_eq (x : Rn n) :
        (toTestOfSchwartz (schwartzMul (Y'.coord i) ψ)
          (HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact
            ((subset_tsupport _).trans (tsupport_schwartzMul_subset_right (Y'.coord i) ψ)))
          ((tsupport_schwartzMul_subset_right (Y'.coord i) ψ).trans (hψ_sub.trans hU₀Ω))) x =
        (Complex.ofRealCLM ∘ EuclideanSpace.proj i ∘ Y) x *
          (toTestOfSchwartz ψ hψ_cpt (hψ_sub.trans hU₀Ω)) x := by
      change schwartzMul (Y'.coord i) ψ x = ((Y x i : ℝ) : ℂ) * ψ x
      rw [schwartzMul_apply]
      by_cases hx : ψ x = 0
      · simp [hx]
      · have hxU₀ : x ∈ U₀ := hψ_sub (subset_tsupport _ hx)
        rw [Y'.coord_apply, hY_eq hxU₀]
    rw [Distribution.complexPairing_smulLeftOnCLM _ (∂_{EuclideanSpace.single i (1 : ℝ)} T) _ _
        hmul_eq,
      Distribution.complexPairing_lineDerivOp, ← map_neg]
    dsimp only [termT]
    rw [eVec_eq]
  simp_rw [hterm, ← map_sum]
  congr 1
  ext x
  rw [FunLike.coe_sum, Finset.sum_apply]
  have hpt (i : Fin n) :
      termT i x =
        -((∂_{eVec n i} (Y'.coord i) : 𝓢(Rn n, ℂ)) x * ψ x +
          Y'.coord i x * (∂_{eVec n i} ψ : 𝓢(Rn n, ℂ)) x) := by
    dsimp only [termT]
    rw [neg_apply, TestFunction.lineDerivOp_apply_eq_fderiv]
    have hfun : ((toTestOfSchwartz (schwartzMul (Y'.coord i) ψ)
        (HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact
          ((subset_tsupport _).trans (tsupport_schwartzMul_subset_right (Y'.coord i) ψ)))
        ((tsupport_schwartzMul_subset_right (Y'.coord i) ψ).trans (hψ_sub.trans hU₀Ω))) :
        Rn n → ℂ) = (Y'.coord i : Rn n → ℂ) * (ψ : Rn n → ℂ) := by
      ext y; exact schwartzMul_apply (Y'.coord i) ψ y
    rw [hfun]
    have h1 : HasFDerivAt (Y'.coord i : Rn n → ℂ) (fderiv ℝ (Y'.coord i : Rn n → ℂ) x) x :=
      (((Y'.coord i).smooth ⊤).differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt (ψ : Rn n → ℂ) (fderiv ℝ (ψ : Rn n → ℂ) x) x :=
      ((ψ.smooth ⊤).differentiable (by simp) x).hasFDerivAt
    rw [(h1.mul h2).fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    ring
  simp_rw [hpt, neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  change -(∑ i : Fin n, (∂_{eVec n i} (Y'.coord i) : 𝓢(Rn n, ℂ)) x * ψ x) +
      -(∑ i : Fin n, Y'.coord i x * (∂_{eVec n i} ψ : 𝓢(Rn n, ℂ)) x) =
    Y'.vfAdjointSchwartz ψ x
  rw [Y'.vfAdjointSchwartz_apply, sub_apply, neg_apply,
    Y'.vfOpSchwartz_apply, FunLike.coe_sum, Finset.sum_apply,
    SchwartzMap.smulLeftCLM_apply_apply Y'.div.hasTemperateGrowth, smul_eq_mul, Y'.div_apply]
  have hvf (i : Fin n) :
      (SchwartzMap.smulLeftCLM ℂ (Y'.coord i : Rn n → ℂ) (∂_{eVec n i} ψ)) x =
        Y'.coord i x * (∂_{eVec n i} ψ : 𝓢(Rn n, ℂ)) x := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (Y'.coord i).hasTemperateGrowth, smul_eq_mul]
  simp_rw [hvf, Finset.sum_mul]
  ring

/-! ### Section 4: Local Smoothness Transfer under Hörmander's Bracket Condition -/

/-- **Local Hörmander hypoellipticity transfer**: if `P u` is smooth near `x₀ ∈ Ω` and the
iterated Lie brackets of `X₀` and `X` up to depth `r` span `ℝⁿ` at `x₀`, then `u` is smooth
near `x₀`. -/
theorem isSmoothNear_of_hormander_local [Fintype κ]
    {Ω : Opens (Rn n)}
    {X₀ : Rn n → Rn n} {X : κ → Rn n → Rn n} {c : Rn n → ℂ}
    (hX₀ : ContDiffOn ℝ ∞ X₀ Ω) (hX : ∀ j : κ, ContDiffOn ℝ ∞ (X j) Ω)
    (hc : ContDiffOn ℝ ∞ c Ω)
    {S : ℕ → Set (Rn n → Rn n)}
    (hS0 : S 0 = {X₀} ∪ Set.range X)
    (hSsucc : ∀ r, S (r + 1) = S r ∪
      {W | ∃ Y ∈ ({X₀} ∪ Set.range X : Set (Rn n → Rn n)),
        ∃ Z ∈ S r, W = VectorField.lieBracket ℝ Y Z})
    {x₀ : Rn n} (hx₀ : x₀ ∈ Ω) {r : ℕ}
    (hspan : Submodule.span ℝ ((fun W : Rn n → Rn n ↦ W x₀) '' S r) = ⊤)
    {u Pu : 𝓓'(Ω, ℂ)}
    (hPu_eq : Pu =
      (∑ i : Fin n, Distribution.smulLeftOnCLM
        (Complex.ofRealCLM.contDiff.comp_contDiffOn
          ((EuclideanSpace.proj i).contDiff.comp_contDiffOn hX₀))
        (∂_{EuclideanSpace.single i (1 : ℝ)} u)) +
      (∑ j : κ, ∑ i : Fin n, Distribution.smulLeftOnCLM
        (Complex.ofRealCLM.contDiff.comp_contDiffOn
          ((EuclideanSpace.proj i).contDiff.comp_contDiffOn (hX j)))
        (∂_{EuclideanSpace.single i (1 : ℝ)}
          (∑ k : Fin n, Distribution.smulLeftOnCLM
            (Complex.ofRealCLM.contDiff.comp_contDiffOn
              ((EuclideanSpace.proj k).contDiff.comp_contDiffOn (hX j)))
            (∂_{EuclideanSpace.single k (1 : ℝ)} u)))) +
      Distribution.smulLeftOnCLM hc u)
    (hPu_sm : Pu.IsSmoothNear x₀) :
    u.IsSmoothNear x₀ := by
  obtain ⟨U, hUo, hUΩ, hx₀U, hrep⟩ := hPu_sm
  obtain ⟨g_raw, hg_raw_sm, hg_raw_pair⟩ := hrep.exists_complexPairing_eq_integral hUo
  obtain ⟨W_raw, hW_raw_mem, hdet0⟩ := exists_spanning_tuple hspan
  have hW_raw_sm (m : Fin n) : ContDiffOn ℝ ∞ (W_raw m) Ω :=
    contDiffOn_bracketSet hX₀ hX hS0 hSsucc r (W_raw m) (hW_raw_mem m)
  have hdet_cont : ContinuousAt (fun x ↦ (Matrix.of fun m i : Fin n ↦ W_raw m x i).det) x₀ :=
    (continuousOn_matrix_det hW_raw_sm).continuousAt (Ω.isOpen.mem_nhds hx₀)
  have hdet_nhds : ∀ᶠ x in 𝓝 x₀, (Matrix.of fun m i : Fin n ↦ W_raw m x i).det ≠ 0 :=
    hdet_cont.eventually_ne hdet0
  have hnhds : (Ω : Set (Rn n)) ∩ U ∩
      {x | (Matrix.of fun m i : Fin n ↦ W_raw m x i).det ≠ 0} ∈ 𝓝 x₀ :=
    inter_mem (inter_mem (Ω.isOpen.mem_nhds hx₀) (hUo.mem_nhds hx₀U)) hdet_nhds
  obtain ⟨R₄, hR₄, hball₄⟩ := Metric.mem_nhds_iff.1 hnhds
  let R₃ : ℝ := R₄ / 2
  have hR₃ : 0 < R₃ := half_pos hR₄
  have hcl₃ : Metric.closedBall x₀ R₃ ⊆ (Ω : Set (Rn n)) ∩ U := fun x hx ↦
    (hball₄ (Metric.closedBall_subset_ball (by dsimp only [R₃]; linarith) hx)).1
  have hdet_ball₃ : ∀ x ∈ Metric.ball x₀ R₃,
      (Matrix.of fun m i : Fin n ↦ W_raw m x i).det ≠ 0 := fun x hx ↦
    (hball₄ (Metric.ball_subset_ball (by dsimp only [R₃]; linarith) hx)).2
  let R₁ : ℝ := R₃ / 4
  let R_mid : ℝ := R₃ / 2
  let R₂ : ℝ := 3 * R₃ / 4
  have hR₁ : 0 < R₁ := by dsimp only [R₁]; linarith
  have hR₁_mid : R₁ < R_mid := by dsimp only [R₁, R_mid]; linarith
  have hR_mid_2 : R_mid < R₂ := by dsimp only [R_mid, R₂]; linarith
  have hR₂_3 : R₂ < R₃ := by dsimp only [R₂]; linarith
  -- Global cutoff `χ_vf` equal to `1` on `closedBall x₀ R₃` and supported in `Ω ∩ U`.
  obtain ⟨χ_vf, hχvf_sm, -, hχvf_one, hχvf_cpt, hχvf_supp⟩ :=
    (isCompact_closedBall x₀ R₃).exists_contDiff_cutoff (Ω.isOpen.inter hUo) hcl₃
  have hχvf_Ω : tsupport χ_vf ⊆ Ω := hχvf_supp.trans inter_subset_left
  have hχvf_eq1 : EqOn χ_vf 1 (Metric.ball x₀ R₃) := fun x hx ↦
    interior_subset (hχvf_one (Metric.ball_subset_closedBall hx))
  let X₀' : SmoothCompactVF n := cutSmoothCompactVF hχvf_sm hχvf_cpt hχvf_Ω hX₀
  let X' : κ → SmoothCompactVF n := fun j ↦ cutSmoothCompactVF hχvf_sm hχvf_cpt hχvf_Ω (hX j)
  have hc'_sm : ContDiff ℝ ∞ (fun x ↦ (χ_vf x : ℂ) * c x) := by
    simpa [Complex.real_smul] using
      hc.contDiff_smul_of_tsupport_subset Ω.isOpen hχvf_sm.contDiffOn hχvf_Ω
  have hc'_cpt : HasCompactSupport (fun x ↦ (χ_vf x : ℂ) * c x) :=
    (hχvf_cpt.comp_left Complex.ofReal_zero).mul_right
  let c' : 𝓢(Rn n, ℂ) := hc'_cpt.toSchwartzMap hc'_sm
  have hc'_eqOn : EqOn (c' : Rn n → ℂ) c (Metric.ball x₀ R₃) := fun x hx ↦ by
    change (χ_vf x : ℂ) * c x = c x
    rw [hχvf_eq1 hx, Pi.one_apply, Complex.ofReal_one, one_mul]
  have hW'_ex (m : Fin n) : ∃ W' : SmoothCompactVF n,
      InVFBracketSet X₀' X' r W' ∧ EqOn W'.toFun (W_raw m) (Metric.ball x₀ R₃) :=
    exists_cutoff_vf_bracket_agree hχvf_sm hχvf_cpt hχvf_Ω Metric.isOpen_ball hχvf_eq1
      hX₀ hX hS0 hSsucc r (W_raw m) (hW_raw_mem m)
  choose W' hW'_in hW'_eq using hW'_ex
  have hdet_ball₁ : ∀ x ∈ Metric.ball x₀ R₁,
      (Matrix.of fun m i : Fin n ↦ (W' m).toFun x i).det ≠ 0 := fun x hx ↦ by
    have hx₃ : x ∈ Metric.ball x₀ R₃ := Metric.ball_subset_ball (by linarith) hx
    have hmat : (Matrix.of fun m i : Fin n ↦ (W' m).toFun x i) =
        Matrix.of fun m i : Fin n ↦ W_raw m x i := by
      ext m i; exact congrArg (fun v : Rn n ↦ v i) (hW'_eq m hx₃)
    rw [hmat]
    exact hdet_ball₃ x hx₃
  -- Spatial cutoff `φ₀ : 𝓓(Ω, ℝ)` with `closedBall x₀ R_mid ⊆ interior (φ₀⁻¹ {1})`
  -- and `tsupport φ₀ ⊆ ball x₀ R₂`.
  obtain ⟨φ₀_r, hφ₀_sm, -, hφ₀_one, hφ₀_cpt, hφ₀_supp⟩ :=
    (isCompact_closedBall x₀ R_mid).exists_contDiff_cutoff Metric.isOpen_ball
      (Metric.closedBall_subset_ball hR_mid_2)
  have hball₂_Ω : Metric.ball x₀ R₂ ⊆ Ω :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hR₂_3.le)).trans
      (hcl₃.trans inter_subset_left)
  let φ₀ : 𝓓(Ω, ℝ) := ⟨φ₀_r, hφ₀_sm, hφ₀_cpt, hφ₀_supp.trans hball₂_Ω⟩
  let w : 𝓢'(Rn n, ℂ) := u.complexPairing.comp (mulCutoffCLM φ₀)
  obtain ⟨s₀, hw₀⟩ := exists_memSobolev_cutoff_dist u φ₀
  -- Cutoff `φ₀' : 𝓢(Rn n, ℂ)` equal to `1` on `closedBall x₀ R₂` so `M_{φ₀'} w = w`.
  obtain ⟨φ₀', hφ₀'_cpt, hφ₀'_one, _⟩ := exists_schwartz_cutoff_ball x₀ hR₂_3
  have hw_supp : TemperedDistribution.smulLeftCLM ℂ (φ₀' : Rn n → ℂ) w = w := by
    ext ψ
    rw [TemperedDistribution.smulLeftCLM_apply_apply]
    change u.complexPairing (mulCutoffCLM φ₀ (SchwartzMap.smulLeftCLM ℂ (φ₀' : Rn n → ℂ) ψ)) =
      u.complexPairing (mulCutoffCLM φ₀ ψ)
    congr 1
    ext x
    rw [mulCutoffCLM_apply, mulCutoffCLM_apply,
      SchwartzMap.smulLeftCLM_apply_apply φ₀'.hasTemperateGrowth, smul_eq_mul]
    by_cases hx : φ₀ x = 0
    · simp [hx]
    · have hx₂ : x ∈ Metric.closedBall x₀ R₂ :=
        Metric.ball_subset_closedBall (hφ₀_supp (subset_tsupport _ hx))
      have h1 : φ₀' x = 1 := interior_subset (hφ₀'_one hx₂)
      rw [h1, one_mul]
  -- Cutoff `φ₁ : 𝓢(Rn n, ℂ)` equal to `1` on `closedBall x₀ R₁`, supported in `ball x₀ R_mid`.
  obtain ⟨φ₁, hφ₁_cpt, hφ₁_one_cl, hφ₁_supp⟩ := exists_schwartz_cutoff_ball x₀ hR₁_mid
  have hφ₁_one : Metric.ball x₀ R₁ ⊆ (φ₁ : Rn n → ℂ) ⁻¹' {1} :=
    Metric.ball_subset_closedBall.trans (hφ₁_one_cl.trans interior_subset)
  have hballmid_U : Metric.ball x₀ R_mid ⊆ U :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith))).trans (hcl₃.trans inter_subset_right)
  have hballmid_Ω : Metric.ball x₀ R_mid ⊆ Ω := hballmid_U.trans hUΩ
  have hgP_sm : ContDiff ℝ ∞ (fun x ↦ φ₁ x * g_raw x) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact (φ₁.smooth ⊤).contDiffAt.mul (hg_raw_sm.contDiffAt (hUo.mem_nhds hz))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      have hnot : z ∉ tsupport (φ₁ : Rn n → ℂ) := fun h ↦ hz (hballmid_U (hφ₁_supp h))
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  let g_P : 𝓢(Rn n, ℂ) := hφ₁_cpt.mul_right.toSchwartzMap hgP_sm
  -- Helper: `w ψ = u.complexPairing (toTest ψ)` whenever `tsupport ψ ⊆ ball x₀ R_mid`.
  have hw_eq_u (ψ : 𝓢(Rn n, ℂ)) (hψ_cpt : HasCompactSupport (ψ : Rn n → ℂ))
      (hψ_sub : tsupport (ψ : Rn n → ℂ) ⊆ Metric.ball x₀ R_mid) :
      w ψ = u.complexPairing (toTestOfSchwartz ψ hψ_cpt (hψ_sub.trans hballmid_Ω)) := by
    change u.complexPairing (mulCutoffCLM φ₀ ψ) = _
    congr 1
    ext x
    rw [mulCutoffCLM_apply]
    change (φ₀_r x : ℂ) * ψ x = ψ x
    by_cases hx : ψ x = 0
    · simp [hx]
    · have hxm : x ∈ Metric.closedBall x₀ R_mid :=
        Metric.ball_subset_closedBall (hψ_sub (subset_tsupport _ hx))
      rw [interior_subset (hφ₀_one hxm), Complex.ofReal_one, one_mul]
  -- Prove `M_{φ₁} (sumOfSquaresTD X₀' X' c' w) = (g_P : 𝓢')`.
  have hPw_sm : TemperedDistribution.smulLeftCLM ℂ (φ₁ : Rn n → ℂ)
      (sumOfSquaresTD X₀' X' c' w) = (g_P : 𝓢'(Rn n, ℂ)) := by
    ext φ
    let ψ : 𝓢(Rn n, ℂ) := schwartzMul φ₁ φ
    have hψ_supp : tsupport (ψ : Rn n → ℂ) ⊆ Metric.ball x₀ R_mid := by
      refine (closure_minimal (fun x hx ↦ ?_) isClosed_closure).trans hφ₁_supp
      apply subset_tsupport
      intro h0
      exact hx (by rw [schwartzMul_apply, h0, zero_mul])
    have hψ_cpt : HasCompactSupport (ψ : Rn n → ℂ) :=
      HasCompactSupport.of_support_subset_isCompact hφ₁_cpt.isCompact
        ((subset_tsupport _).trans (closure_minimal (fun x hx ↦ ?_) isClosed_closure))
    · have hLHS : TemperedDistribution.smulLeftCLM ℂ (φ₁ : Rn n → ℂ)
          (sumOfSquaresTD X₀' X' c' w) φ = (sumOfSquaresTD X₀' X' c' w) ψ := by
        rw [TemperedDistribution.smulLeftCLM_apply_apply]
        congr 1
        ext x
        rw [SchwartzMap.smulLeftCLM_apply_apply φ₁.hasTemperateGrowth, smul_eq_mul,
          schwartzMul_apply]
      rw [hLHS, sumOfSquaresTD_apply, add_apply, add_apply, FunLike.coe_sum, Finset.sum_apply]
      have hX₀_eq : EqOn X₀'.toFun X₀ (Metric.ball x₀ R_mid) :=
        (cutSmoothCompactVF_eqOn hχvf_sm hχvf_cpt hχvf_Ω hX₀ hχvf_eq1).mono
          (Metric.ball_subset_ball (by linarith))
      have hX_eq (j : κ) : EqOn (X' j).toFun (X j) (Metric.ball x₀ R_mid) :=
        (cutSmoothCompactVF_eqOn hχvf_sm hχvf_cpt hχvf_Ω (hX j) hχvf_eq1).mono
          (Metric.ball_subset_ball (by linarith))
      have hterm_X₀ : X₀'.vfOpTD w ψ =
          (∑ i : Fin n, Distribution.smulLeftOnCLM
            (Complex.ofRealCLM.contDiff.comp_contDiffOn
              ((EuclideanSpace.proj i).contDiff.comp_contDiffOn hX₀))
            (∂_{EuclideanSpace.single i (1 : ℝ)} u)).complexPairing
              (toTestOfSchwartz ψ hψ_cpt (hψ_supp.trans hballmid_Ω)) := by
        rw [X₀'.vfOpTD_apply_schwartz,
          hw_eq_u (X₀'.vfAdjointSchwartz ψ)
            (HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact
              ((subset_tsupport _).trans (tsupport_vfAdjointSchwartz_subset X₀' ψ)))
            ((tsupport_vfAdjointSchwartz_subset X₀' ψ).trans hψ_supp)]
        exact (complexPairing_vfDist_eq_adjoint hballmid_Ω hX₀ X₀' hX₀_eq u ψ
          hψ_cpt hψ_supp).symm
      have hterm_X (j : κ) : (X' j).vfOpTD ((X' j).vfOpTD w) ψ =
          (∑ i : Fin n, Distribution.smulLeftOnCLM
            (Complex.ofRealCLM.contDiff.comp_contDiffOn
              ((EuclideanSpace.proj i).contDiff.comp_contDiffOn (hX j)))
            (∂_{EuclideanSpace.single i (1 : ℝ)}
              (∑ k : Fin n, Distribution.smulLeftOnCLM
                (Complex.ofRealCLM.contDiff.comp_contDiffOn
                  ((EuclideanSpace.proj k).contDiff.comp_contDiffOn (hX j)))
                (∂_{EuclideanSpace.single k (1 : ℝ)} u)))).complexPairing
              (toTestOfSchwartz ψ hψ_cpt (hψ_supp.trans hballmid_Ω)) := by
        let ψ1 := (X' j).vfAdjointSchwartz ψ
        have hψ1_supp : tsupport (ψ1 : Rn n → ℂ) ⊆ Metric.ball x₀ R_mid :=
          (tsupport_vfAdjointSchwartz_subset (X' j) ψ).trans hψ_supp
        have hψ1_cpt : HasCompactSupport (ψ1 : Rn n → ℂ) :=
          HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact
            ((subset_tsupport _).trans (tsupport_vfAdjointSchwartz_subset (X' j) ψ))
        rw [(X' j).vfOpTD_apply_schwartz, (X' j).vfOpTD_apply_schwartz,
          hw_eq_u ((X' j).vfAdjointSchwartz ψ1)
            (HasCompactSupport.of_support_subset_isCompact hψ1_cpt.isCompact
              ((subset_tsupport _).trans (tsupport_vfAdjointSchwartz_subset (X' j) ψ1)))
            ((tsupport_vfAdjointSchwartz_subset (X' j) ψ1).trans hψ1_supp),
          ← complexPairing_vfDist_eq_adjoint hballmid_Ω (hX j) (X' j) (hX_eq j) u ψ1
            hψ1_cpt hψ1_supp]
        exact (complexPairing_vfDist_eq_adjoint hballmid_Ω (hX j) (X' j) (hX_eq j) _ ψ
          hψ_cpt hψ_supp).symm
      have hterm_c : TemperedDistribution.smulLeftCLM ℂ (c' : Rn n → ℂ) w ψ =
          (Distribution.smulLeftOnCLM hc u).complexPairing
            (toTestOfSchwartz ψ hψ_cpt (hψ_supp.trans hballmid_Ω)) := by
        rw [TemperedDistribution.smulLeftCLM_apply_apply]
        have hcψ_eq : SchwartzMap.smulLeftCLM ℂ (c' : Rn n → ℂ) ψ = schwartzMul c' ψ := by
          ext x
          rw [SchwartzMap.smulLeftCLM_apply_apply c'.hasTemperateGrowth, smul_eq_mul,
            schwartzMul_apply c' ψ]
        rw [hcψ_eq,
          hw_eq_u (schwartzMul c' ψ)
            (HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact
              ((subset_tsupport _).trans (tsupport_schwartzMul_subset_right c' ψ)))
            ((tsupport_schwartzMul_subset_right c' ψ).trans hψ_supp)]
        refine (Distribution.complexPairing_smulLeftOnCLM hc u _ _ fun x ↦ ?_).symm
        change schwartzMul c' ψ x = c x * ψ x
        rw [schwartzMul_apply]
        by_cases hx : ψ x = 0
        · simp [hx]
        · rw [hc'_eqOn (Metric.ball_subset_ball (by linarith) (hψ_supp (subset_tsupport _ hx)))]
      rw [hterm_X₀, Finset.sum_congr rfl fun j _ ↦ hterm_X j, hterm_c,
        ← complexPairing_finset_sum, ← Distribution.complexPairing_add,
        ← Distribution.complexPairing_add, ← hPu_eq,
        hg_raw_pair (toTestOfSchwartz ψ hψ_cpt (hψ_supp.trans hballmid_Ω))
          (hψ_supp.trans hballmid_U),
        SchwartzMap.coe_apply]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      change schwartzMul φ₁ φ y * g_raw y = φ y • (φ₁ y * g_raw y)
      rw [schwartzMul_apply, smul_eq_mul]
      ring
    · apply subset_tsupport
      intro h0
      exact hx (by rw [schwartzMul_apply, h0, zero_mul])
  -- Invoke the regularized Sobolev bootstrap + `C^∞` extraction!
  obtain ⟨ψ_inf, g, hψinf_one, _, hg_smooth, hrep_inf⟩ :=
    bootstrap_smooth_rep X₀' X' c' r W' hW'_in hR₁ hdet_ball₁ hw₀ hφ₀'_cpt hw_supp
      hφ₁_one hPw_sm
  -- Conclude `u.IsSmoothNear x₀` on `Metric.ball x₀ (R₁ / 4)`.
  have hball_sub_Ω : Metric.ball x₀ (R₁ / 4) ⊆ Ω :=
    (Metric.ball_subset_ball (by linarith)).trans hballmid_Ω
  refine ⟨Metric.ball x₀ (R₁ / 4), Metric.isOpen_ball, hball_sub_Ω,
    Metric.mem_ball_self (by positivity), g, hg_smooth.contDiffOn, fun η hη_supp ↦ ?_⟩
  let ηS : 𝓢(Rn n, ℂ) :=
    (η.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp η.contDiff)
  have huη : u η = TemperedDistribution.smulLeftCLM ℂ (ψ_inf : Rn n → ℂ) w ηS := by
    rw [TemperedDistribution.smulLeftCLM_apply_apply,
      ← Distribution.complexPairing_postcompCLM_ofRealCLM u η]
    change u.complexPairing (postcompCLM (𝕜 := ℝ) Complex.ofRealCLM η) =
      u.complexPairing (mulCutoffCLM φ₀ (SchwartzMap.smulLeftCLM ℂ (ψ_inf : Rn n → ℂ) ηS))
    congr 1
    ext x
    rw [mulCutoffCLM_apply, SchwartzMap.smulLeftCLM_apply_apply ψ_inf.hasTemperateGrowth,
      smul_eq_mul]
    change (η x : ℂ) = (φ₀_r x : ℂ) * (ψ_inf x * (η x : ℂ))
    by_cases hx : η x = 0
    · simp [hx]
    · have hxb : x ∈ Metric.ball x₀ (R₁ / 4) := hη_supp (subset_tsupport _ hx)
      have hψ1 : ψ_inf x = 1 :=
        interior_subset (hψinf_one (Metric.ball_subset_closedBall hxb))
      have hφ1 : φ₀_r x = 1 :=
        interior_subset (hφ₀_one (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith) hxb)))
      rw [hψ1, hφ1, Complex.ofReal_one, one_mul, one_mul]
  rw [huη, hrep_inf ηS]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change (η y : ℂ) * g y = η y • g y
  rw [Complex.real_smul]

end Hormander
