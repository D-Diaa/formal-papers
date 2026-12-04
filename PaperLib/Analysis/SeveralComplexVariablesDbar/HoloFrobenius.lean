/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.BumpingCalculus
public import TauCeti.Analysis.ODE.Frobenius
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Real-Analytic Frobenius, Cartan Involutivity, and Holomorphic Leaf Extraction

This module provides the differential-geometric integration engine for Diederich–Fornæss:

* `exists_analyticAt_hasFDerivAt_of_isFrobeniusIntegrableAt`: the **Real-Analytic Frobenius
  Theorem** via complexification (`AnalyticAt.exists_complexification_pi`), `TauCeti` Frobenius,
  multivariate Cauchy analyticity (`DifferentiableOn.analyticAt_of_finiteDimensional`), and
  conjugate-symmetry uniqueness (`TauCeti.eventuallyEq_of_eventually_hasFDerivAt`).
* `lieBracket`, `fderiv_comp_lieBracket_eq`, `cartan_fderiv_lieBracket`,
  `cartan_cdiff_lieBracket`, `cartan_cdiff_submanifold_bracket`, and `exterior_deriv_leviTwoForm`.
* `exists_holoCurve_of_involutive_2d`: extracts a nonconstant holomorphic curve from any `C¹`
  involutive `J`-invariant `2`-distribution on a `C²` submanifold by normalizing one coordinate
  derivative to `(1, I)` so the rescaled bracket vanishes identically.
* `rank1_null_bracket_mem_span`: proves Freeman / Diederich–Fornæss involutivity of the Levi-null
  distribution along a Rank-1 degeneracy locus using `d(d(d^c r)) = 0` and `IsLocalMin`.
-/

@[expose] public section

open Complex Filter Function Metric Real Set Topology
open scoped ComplexConjugate

namespace Complex

section RealAnalyticFrobenius

/-- Continuous linear equivalence `(ι → 𝕜) × (κ → 𝕜) ≃L[𝕜] (ι ⊕ κ → 𝕜)`. -/
private noncomputable def sumPiCLE (𝕜 : Type*) [RCLike 𝕜]
    (ι κ : Type*) [Fintype ι] [Fintype κ] :
    ((ι → 𝕜) × (κ → 𝕜)) ≃L[𝕜] (ι ⊕ κ → 𝕜) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ Sum.elim p.1 p.2
      invFun := fun z ↦ (fun i ↦ z (Sum.inl i), fun j ↦ z (Sum.inr j))
      map_add' := fun p q ↦ by ext x; cases x <;> rfl
      map_smul' := fun c p ↦ by ext x; cases x <;> rfl
      left_inv := fun p ↦ Prod.ext rfl rfl
      right_inv := fun z ↦ by ext x; cases x <;> rfl }

private lemma sumPiCLE_apply (𝕜 : Type*) [RCLike 𝕜]
    (ι κ : Type*) [Fintype ι] [Fintype κ] (p : (ι → 𝕜) × (κ → 𝕜)) :
    sumPiCLE 𝕜 ι κ p = Sum.elim p.1 p.2 := rfl

/-- Continuous linear equivalence `((ι → 𝕜) →L[𝕜] (κ → 𝕜)) ≃L[𝕜] (ι × κ → 𝕜)` by matrix entries. -/
private noncomputable def matPiCLE (𝕜 : Type*) [RCLike 𝕜]
    (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] :
    ((ι → 𝕜) →L[𝕜] (κ → 𝕜)) ≃L[𝕜] (ι × κ → 𝕜) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun A p ↦ A (Pi.single p.1 1) p.2
      invFun := fun M ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun v j ↦ ∑ i : ι, v i * M (i, j)
            map_add' := fun v w ↦ by
              ext j; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
            map_smul' := fun c v ↦ by
              ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
                Finset.mul_sum] }
      map_add' := fun A B ↦ by ext p; rfl
      map_smul' := fun c A ↦ by ext p; rfl
      left_inv := fun A ↦ by
        ext v j
        have hv : v = ∑ i : ι, v i • Pi.single i (1 : 𝕜) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hv]
        simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
      right_inv := fun M ↦ by
        ext ⟨i, j⟩
        change (∑ k : ι, (Pi.single i (1 : 𝕜) : ι → 𝕜) k * M (k, j)) = M (i, j)
        simp [Pi.single_apply] }

private lemma matPiCLE_symm_apply (𝕜 : Type*) [RCLike 𝕜]
    (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : ι × κ → 𝕜) (v : ι → 𝕜) (j : κ) :
    (matPiCLE 𝕜 ι κ).symm M v j = ∑ i : ι, v i * M (i, j) := rfl

/-- Continuous `ℝ`-linear map restricting `ℂ`-linear maps to `ℝ`-linear maps. -/
private noncomputable def restrictScalarsCLM (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] :
    (E →L[ℂ] F) →L[ℝ] (E →L[ℝ] F) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A.restrictScalars ℝ
      map_add' := fun A B ↦ by ext x; rfl
      map_smul' := fun c A ↦ by ext x; rfl }

universe u in
/-- **Real-Analytic Frobenius Theorem**: if `f : (ι → ℝ) × (κ → ℝ) → ((ι → ℝ) →L[ℝ] (κ → ℝ))` is
real-analytic at `(x₀, y₀)` and satisfies `TauCeti.IsFrobeniusIntegrableAt f` near `(x₀, y₀)`,
then `D u x = f (x, u x)`, `u x₀ = y₀` admits a local real-analytic solution `u` at `x₀`. -/
theorem exists_analyticAt_hasFDerivAt_of_isFrobeniusIntegrableAt
    {ι κ : Type u} [Fintype ι] [Fintype κ]
    {f : (ι → ℝ) × (κ → ℝ) → (ι → ℝ) →L[ℝ] (κ → ℝ)} {x₀ : ι → ℝ} {y₀ : κ → ℝ}
    (hf : AnalyticAt ℝ f (x₀, y₀))
    (hint : ∀ᶠ p in 𝓝 (x₀, y₀), TauCeti.IsFrobeniusIntegrableAt f p) :
    ∃ u : (ι → ℝ) → (κ → ℝ), u x₀ = y₀ ∧ AnalyticAt ℝ u x₀ ∧
      ∀ᶠ x in 𝓝 x₀, HasFDerivAt u (f (x, u x)) x := by
  classical
  let sR := sumPiCLE ℝ ι κ
  let sC := sumPiCLE ℂ ι κ
  let mR := matPiCLE ℝ ι κ
  let mC := matPiCLE ℂ ι κ
  let ofR_ι : (ι → ℝ) →L[ℝ] (ι → ℂ) := ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM
  let ofR_κ : (κ → ℝ) →L[ℝ] (κ → ℂ) := ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM
  let ofR_p : ((ι → ℝ) × (κ → ℝ)) →L[ℝ] ((ι → ℂ) × (κ → ℂ)) := ofR_ι.prodMap ofR_κ
  let ofR_s : (ι ⊕ κ → ℝ) →L[ℝ] (ι ⊕ κ → ℂ) := ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM
  let re_κ : (κ → ℂ) →L[ℝ] (κ → ℝ) := ContinuousLinearMap.piMap fun _ ↦ Complex.reCLM
  have hs_real : ∀ p : (ι → ℝ) × (κ → ℝ), sC (ofR_p p) = ofR_s (sR p) := fun p ↦ by
    ext x; rw [sumPiCLE_apply]; cases x <;> rfl
  let f_mat : (ι ⊕ κ → ℝ) → (ι × κ → ℝ) := fun z ↦ mR (f (sR.symm z))
  have hf_mat : AnalyticAt ℝ f_mat (sR (x₀, y₀)) :=
    (mR.toContinuousLinearMap.analyticAt _).comp
      (hf.comp_of_eq (sR.symm.toContinuousLinearMap.analyticAt _) (sR.symm_apply_apply _))
  obtain ⟨r, hr, F_mat, hF_mat_an, hF_mat_real, hF_mat_star⟩ := hf_mat.exists_complexification_pi
  let F : (ι → ℂ) × (κ → ℂ) → (ι → ℂ) →L[ℂ] (κ → ℂ) := fun q ↦ mC.symm (F_mat (sC q))
  have hF_an0 : AnalyticAt ℂ F (ofR_p (x₀, y₀)) :=
    (mC.symm.toContinuousLinearMap.analyticAt _).comp
      ((hF_mat_an (ofR_s (sR (x₀, y₀))) (mem_ball_self hr)).comp_of_eq
        (sC.toContinuousLinearMap.analyticAt _) (hs_real (x₀, y₀)))
  -- `F` agrees with `f` on real points near `(x₀, y₀)`.
  have hF_real : ∀ᶠ p in 𝓝 (x₀, y₀),
      ∀ v : ι → ℝ, F (ofR_p p) (ofR_ι v) = ofR_κ (f p v) := by
    have hpre := sR.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (sR (x₀, y₀)) hr)
    filter_upwards [hpre] with p hp v
    have hmat := hF_mat_real (sR p) hp
    ext j
    have h1 : F_mat (sC (ofR_p p)) = fun a ↦ (f_mat (sR p) a : ℂ) := by
      rw [hs_real p]; exact hmat
    dsimp only [F]
    rw [matPiCLE_symm_apply, h1]
    change (∑ i : ι, (v i : ℂ) * (f_mat (sR p) (i, j) : ℂ)) = (f p v j : ℂ)
    have hv : v = ∑ i : ι, v i • Pi.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
  -- `F` commutes with complex conjugation (`star`).
  have hF_star : ∀ (q : (ι → ℂ) × (κ → ℂ)) (v : ι → ℂ),
      F (star q) (star v) = star (F q v) := fun q v ↦ by
    have hs_st : sC (star q) = star (sC q) := by
      ext x; rw [sumPiCLE_apply, Pi.star_apply, sumPiCLE_apply]; cases x <;> rfl
    ext j
    dsimp only [F]
    rw [matPiCLE_symm_apply, Pi.star_apply, matPiCLE_symm_apply, hs_st, hF_mat_star, star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.star_apply, Pi.star_apply, star_mul']
  -- Complex Frobenius integrability of `F` near `ofR_p (x₀, y₀)` via the real identity theorem.
  have hF_int_basis : ∀ (i₁ i₂ : ι) (j : κ), ∀ᶠ q in 𝓝 (ofR_p (x₀, y₀)),
      fderiv ℂ F q (Pi.single i₁ 1, F q (Pi.single i₁ 1)) (Pi.single i₂ 1) j -
      fderiv ℂ F q (Pi.single i₂ 1, F q (Pi.single i₂ 1)) (Pi.single i₁ 1) j = 0 := by
    intro i₁ i₂ j
    let e₁ : ι → ℂ := Pi.single i₁ 1
    let e₂ : ι → ℂ := Pi.single i₂ 1
    let e₁R : ι → ℝ := Pi.single i₁ 1
    let e₂R : ι → ℝ := Pi.single i₂ 1
    have he₁ : ofR_ι e₁R = e₁ := by
      ext k; by_cases hk : k = i₁ <;> simp [ofR_ι, e₁R, e₁, hk]
    have he₂ : ofR_ι e₂R = e₂ := by
      ext k; by_cases hk : k = i₂ <;> simp [ofR_ι, e₂R, e₂, hk]
    let D : (ι ⊕ κ → ℂ) → ℂ := fun z ↦
      let q := sC.symm z
      fderiv ℂ F q (e₁, F q e₁) e₂ j - fderiv ℂ F q (e₂, F q e₂) e₁ j
    have hD_an : AnalyticAt ℂ D (ofR_s (sR (x₀, y₀))) := by
      have hq_an : AnalyticAt ℂ sC.symm (ofR_s (sR (x₀, y₀))) :=
        sC.symm.toContinuousLinearMap.analyticAt _
      have hq0 : sC.symm (ofR_s (sR (x₀, y₀))) = ofR_p (x₀, y₀) := by
        rw [← hs_real, sC.symm_apply_apply]
      have hF_c : AnalyticAt ℂ (fun z ↦ F (sC.symm z)) (ofR_s (sR (x₀, y₀))) :=
        hF_an0.comp_of_eq hq_an hq0
      have hdF_c : AnalyticAt ℂ (fun z ↦ fderiv ℂ F (sC.symm z)) (ofR_s (sR (x₀, y₀))) :=
        hF_an0.fderiv.comp_of_eq hq_an hq0
      have heval : ∀ (v : (ι → ℂ) × (κ → ℂ)) (b : ι → ℂ),
          AnalyticAt ℂ (fun z ↦ fderiv ℂ F (sC.symm z) v b j) (ofR_s (sR (x₀, y₀))) :=
        fun v b ↦
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ ↦ ℂ) j).analyticAt _).comp
            (((ContinuousLinearMap.apply ℂ (κ → ℂ) b).analyticAt _).comp
              (((ContinuousLinearMap.apply ℂ ((ι → ℂ) →L[ℂ] (κ → ℂ)) v).analyticAt _).comp hdF_c))
      have hterm : ∀ (a b : ι → ℂ),
          AnalyticAt ℂ (fun z ↦ fderiv ℂ F (sC.symm z) (a, F (sC.symm z) a) b j)
            (ofR_s (sR (x₀, y₀))) := fun a b ↦ by
        have hdecomp : (fun z ↦ fderiv ℂ F (sC.symm z) (a, F (sC.symm z) a) b j) =
            fun z ↦ fderiv ℂ F (sC.symm z) (a, 0) b j +
              ∑ k : κ, F (sC.symm z) a k *
                fderiv ℂ F (sC.symm z) (0, Pi.single k 1) b j := by
          funext z
          have hw : F (sC.symm z) a = ∑ k : κ, F (sC.symm z) a k • Pi.single k (1 : ℂ) := by
            ext l; simp [Finset.sum_apply, Pi.single_apply]
          have hpair : (a, F (sC.symm z) a) =
              (a, 0) + ∑ k : κ, F (sC.symm z) a k • ((0 : ι → ℂ), Pi.single k (1 : ℂ)) := by
            apply Prod.ext
            · simp [Prod.fst_sum]
            · conv_lhs => rw [hw]
              simp [Prod.snd_sum]
          rw [hpair, map_add, map_sum, add_apply, sum_apply, Pi.add_apply, Finset.sum_apply]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, smul_apply, Pi.smul_apply, smul_eq_mul]
        rw [hdecomp]
        refine (heval (a, 0) b).add (Finset.analyticAt_fun_sum _ fun k _ ↦ ?_)
        have hk : AnalyticAt ℂ (fun z ↦ F (sC.symm z) a k) (ofR_s (sR (x₀, y₀))) :=
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ ↦ ℂ) k).analyticAt _).comp
            (((ContinuousLinearMap.apply ℂ (κ → ℂ) a).analyticAt _).comp hF_c)
        exact hk.mul (heval (0, Pi.single k 1) b)
      exact (hterm e₁ e₂).sub (hterm e₂ e₁)
    have hD_real : ∀ᶠ z in 𝓝 (sR (x₀, y₀)), D (ofR_s z) = 0 := by
      have hpre_int := sR.symm.continuous.continuousAt.preimage_mem_nhds
        (by rw [sR.symm_apply_apply]; exact hint)
      have hpre_real := sR.symm.continuous.continuousAt.preimage_mem_nhds
        (by rw [sR.symm_apply_apply]; exact hF_real)
      have hpre_an := sR.symm.continuous.continuousAt.preimage_mem_nhds
        (by rw [sR.symm_apply_apply]; exact hf.eventually_analyticAt)
      have hpre_Fan := sR.symm.continuous.continuousAt.preimage_mem_nhds
        (by
          rw [sR.symm_apply_apply]
          exact ofR_p.continuous.continuousAt.preimage_mem_nhds hF_an0.eventually_analyticAt)
      have hpre_real_nhds := sR.symm.continuous.continuousAt.preimage_mem_nhds
        (by
          rw [sR.symm_apply_apply]
          exact eventually_nhds_iff.mpr
            ⟨_, fun _ hp ↦ hp, isOpen_interior, mem_interior_iff_mem_nhds.mpr hF_real⟩)
      filter_upwards [hpre_int, hpre_real, hpre_an, hpre_Fan, hpre_real_nhds]
        with z hz_int hz_real hz_an hz_Fan hz_real_nhds
      set p := sR.symm z
      have hq : sC.symm (ofR_s z) = ofR_p p := by
        have : z = sR p := (sR.apply_symm_apply z).symm
        rw [this, ← hs_real, sC.symm_apply_apply]
      have hmatch : ∀ (a b : ι → ℝ),
          fderiv ℂ F (ofR_p p) (ofR_ι a, F (ofR_p p) (ofR_ι a)) (ofR_ι b) j =
            ((fderiv ℝ f p (a, f p a) b j : ℝ) : ℂ) := fun a b ↦ by
        have hev : (fun p' ↦ F (ofR_p p') (ofR_ι b) j) =ᶠ[𝓝 p]
            (fun p' ↦ (f p' b j : ℂ)) := by
          filter_upwards [eventually_nhds_iff.mpr ⟨_, fun _ h ↦ h, isOpen_interior, hz_real_nhds⟩]
            with p' hp'
          exact congrFun (interior_subset hp' b) j
        have hF_d : HasFDerivAt (fun p' ↦ F (ofR_p p') (ofR_ι b) j)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℂ) j).comp
              (((ContinuousLinearMap.apply ℝ (κ → ℂ) (ofR_ι b)).comp
                ((restrictScalarsCLM (ι → ℂ) (κ → ℂ)).comp
                  ((fderiv ℂ F (ofR_p p)).restrictScalars ℝ))).comp ofR_p)) p := by
          have h1 : HasFDerivAt (fun p' ↦ F (ofR_p p'))
              (((fderiv ℂ F (ofR_p p)).restrictScalars ℝ).comp ofR_p) p :=
            (hz_Fan.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp p ofR_p.hasFDerivAt
          have h2 : HasFDerivAt (fun p' ↦ (F (ofR_p p')).restrictScalars ℝ)
              ((restrictScalarsCLM (ι → ℂ) (κ → ℂ)).comp
                (((fderiv ℂ F (ofR_p p)).restrictScalars ℝ).comp ofR_p)) p :=
            (restrictScalarsCLM (ι → ℂ) (κ → ℂ)).hasFDerivAt.comp p h1
          have h3 := (ContinuousLinearMap.apply ℝ (κ → ℂ) (ofR_ι b)).hasFDerivAt.comp p h2
          exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℂ) j).hasFDerivAt.comp p h3
        have hf_d : HasFDerivAt (fun p' ↦ (f p' b j : ℂ))
            (Complex.ofRealCLM.comp
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
                ((ContinuousLinearMap.apply ℝ (κ → ℝ) b).comp (fderiv ℝ f p)))) p := by
          have h1 := (ContinuousLinearMap.apply ℝ (κ → ℝ) b).hasFDerivAt.comp p
            hz_an.differentiableAt.hasFDerivAt
          have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).hasFDerivAt.comp
            p h1
          exact Complex.ofRealCLM.hasFDerivAt.comp p h2
        have huniq := (hF_d.congr_of_eventuallyEq hev.symm).unique hf_d
        have happ := congrArg (fun L ↦ L (a, f p a)) huniq
        have hFa : F (ofR_p p) (ofR_ι a) = ofR_κ (f p a) := hz_real a
        rw [hFa]
        simpa [ofR_p, restrictScalarsCLM] using happ
      change fderiv ℂ F (sC.symm (ofR_s z)) (e₁, F (sC.symm (ofR_s z)) e₁) e₂ j -
        fderiv ℂ F (sC.symm (ofR_s z)) (e₂, F (sC.symm (ofR_s z)) e₂) e₁ j = 0
      rw [hq, ← he₁, ← he₂, hmatch e₁R e₂R, hmatch e₂R e₁R,
        TauCeti.isFrobeniusIntegrableAt_iff.mp hz_int e₁R e₂R, sub_self]
    have hD_zero := hD_an.eventually_eq_zero_of_eventually_real hD_real
    filter_upwards [sC.continuous.continuousAt.preimage_mem_nhds
      (by rw [hs_real]; exact hD_zero)] with q hq
    simpa [D] using hq
  -- Assemble full `ℂ`-Frobenius integrability, then pass to `F_ℝ` over `ℝ`.
  have hF_int : ∀ᶠ q in 𝓝 (ofR_p (x₀, y₀)), TauCeti.IsFrobeniusIntegrableAt F q := by
    have hall : ∀ᶠ q in 𝓝 (ofR_p (x₀, y₀)), ∀ (i₁ i₂ : ι) (j : κ),
        fderiv ℂ F q (Pi.single i₁ 1, F q (Pi.single i₁ 1)) (Pi.single i₂ 1) j =
        fderiv ℂ F q (Pi.single i₂ 1, F q (Pi.single i₂ 1)) (Pi.single i₁ 1) j := by
      simp only [Filter.eventually_all]
      intro i₁ i₂ j
      filter_upwards [hF_int_basis i₁ i₂ j] with q hq using sub_eq_zero.mp hq
    filter_upwards [hall] with q hq
    rw [TauCeti.isFrobeniusIntegrableAt_iff]
    intro v w
    ext j
    have hbilin : ∀ (a b : ι → ℂ),
        fderiv ℂ F q (a, F q a) b j =
          ∑ i₁ : ι, ∑ i₂ : ι, a i₁ * b i₂ *
            fderiv ℂ F q (Pi.single i₁ 1, F q (Pi.single i₁ 1)) (Pi.single i₂ 1) j := by
      intro a b
      have ha : a = ∑ i₁ : ι, a i₁ • Pi.single i₁ (1 : ℂ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have hb : b = ∑ i₂ : ι, b i₂ • Pi.single i₂ (1 : ℂ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have hpair : (a, F q a) = ∑ i₁ : ι, a i₁ • (Pi.single i₁ (1 : ℂ), F q (Pi.single i₁ 1)) := by
        apply Prod.ext
        · conv_lhs => rw [ha]
          simp [Prod.fst_sum]
        · conv_lhs => rw [ha]
          simp [map_sum, map_smul, Prod.snd_sum]
      rw [hpair, map_sum, sum_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [map_smul, smul_apply, Pi.smul_apply, smul_eq_mul]
      conv_lhs => rw [hb]
      rw [map_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]; ring
    rw [hbilin v w, hbilin w v, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [hq i₁ i₂ j]; ring
  -- Apply `TauCeti` real Frobenius to `F_ℝ q := (F q).restrictScalars ℝ`.
  let F_ℝ : (ι → ℂ) × (κ → ℂ) → (ι → ℂ) →L[ℝ] (κ → ℂ) :=
    fun q ↦ restrictScalarsCLM (ι → ℂ) (κ → ℂ) (F q)
  have hF_ℝ_an0 : AnalyticAt ℝ F_ℝ (ofR_p (x₀, y₀)) :=
    (restrictScalarsCLM (ι → ℂ) (κ → ℂ)).analyticAt _ |>.comp hF_an0.restrictScalars
  obtain ⟨r₁, hr₁, hr₁_an⟩ := Metric.mem_nhds_iff.mp hF_ℝ_an0.eventually_analyticAt
  have hF_ℝ_cd : ContDiffOn ℝ ((0 : ℕ∞) + 1) F_ℝ (ball (ofR_p (x₀, y₀)) r₁) :=
    fun _ hq ↦ (hr₁_an hq).contDiffAt.contDiffWithinAt
  have hF_ℝ_int : ∀ᶠ q in 𝓝 (ofR_p (x₀, y₀)), TauCeti.IsFrobeniusIntegrableAt F_ℝ q := by
    filter_upwards [hF_int, hF_an0.eventually_analyticAt] with q hq hq_an
    rw [TauCeti.isFrobeniusIntegrableAt_iff]
    intro v w
    have hd : HasFDerivAt F_ℝ ((restrictScalarsCLM (ι → ℂ) (κ → ℂ)).comp
        ((fderiv ℂ F q).restrictScalars ℝ)) q :=
      (restrictScalarsCLM (ι → ℂ) (κ → ℂ)).hasFDerivAt.comp q
        (hq_an.differentiableAt.hasFDerivAt.restrictScalars ℝ)
    rw [hd.fderiv]
    exact TauCeti.isFrobeniusIntegrableAt_iff.mp hq v w
  obtain ⟨U, hU0, -, hU_sol⟩ :=
    TauCeti.exists_eventually_hasFDerivAt_of_isFrobeniusIntegrableAt (n := (0 : ℕ∞))
      hF_ℝ_cd (ball_mem_nhds _ hr₁) hF_ℝ_int
  -- `U` is `ℂ`-differentiable near `ofR_ι x₀`, hence complex analytic!
  have hU_cdiff : ∀ᶠ z in 𝓝 (ofR_ι x₀), HasFDerivAt U (F (z, U z)) z := by
    filter_upwards [hU_sol] with z hz
    rw [hasFDerivAt_iff_isLittleO] at hz ⊢
    exact hz
  have hU_an : AnalyticAt ℂ U (ofR_ι x₀) :=
    DifferentiableOn.analyticAt_of_finiteDimensional
      (s := {z | DifferentiableAt ℂ U z})
      (fun _ hz ↦ hz.differentiableWithinAt)
      (hU_cdiff.mono fun _ hz ↦ hz.differentiableAt)
  -- Uniqueness shows `U (star z) = star (U z)` near `ofR_ι x₀`.
  have hU0' : U (ofR_ι x₀) = ofR_κ y₀ := hU0
  let conjE : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
    ContinuousLinearMap.piMap fun _ ↦ Complex.conjCLE.toContinuousLinearMap
  let conjF : (κ → ℂ) →L[ℝ] (κ → ℂ) :=
    ContinuousLinearMap.piMap fun _ ↦ Complex.conjCLE.toContinuousLinearMap
  let U_conj : (ι → ℂ) → (κ → ℂ) := fun z ↦ conjF (U (conjE z))
  have hconjE_star : ∀ z, conjE z = star z := fun z ↦ by ext i; rfl
  have hconjF_star : ∀ w, conjF w = star w := fun w ↦ by ext j; rfl
  have hUc0 : U_conj (ofR_ι x₀) = ofR_κ y₀ := by
    have hx : conjE (ofR_ι x₀) = ofR_ι x₀ := by ext i; simp [conjE, ofR_ι]
    dsimp only [U_conj]
    rw [hx, hU0']
    ext j; simp [conjF, ofR_κ]
  have hUc_sol : ∀ᶠ z in 𝓝 (ofR_ι x₀), HasFDerivAt U_conj (F_ℝ (z, U_conj z)) z := by
    have hpre : ∀ᶠ z in 𝓝 (ofR_ι x₀), HasFDerivAt U (F_ℝ (conjE z, U (conjE z))) (conjE z) := by
      have hx : conjE (ofR_ι x₀) = ofR_ι x₀ := by ext i; simp [conjE, ofR_ι]
      exact conjE.continuous.continuousAt.preimage_mem_nhds (by rw [hx]; exact hU_sol)
    filter_upwards [hpre] with z hz
    have hd : HasFDerivAt U_conj (conjF.comp ((F_ℝ (conjE z, U (conjE z))).comp conjE)) z :=
      conjF.hasFDerivAt.comp z (hz.comp z conjE.hasFDerivAt)
    have hlin : conjF.comp ((F_ℝ (conjE z, U (conjE z))).comp conjE) = F_ℝ (z, U_conj z) := by
      ext v j
      have h1 := hF_star (conjE z, U (conjE z)) (conjE v)
      have hst : star (conjE z, U (conjE z)) = (z, U_conj z) :=
        Prod.ext (by simp [hconjE_star]) (by simp [U_conj, hconjF_star])
      have hstv : star (conjE v) = v := by rw [← hconjE_star]; ext i; simp [conjE]
      rw [hst, hstv] at h1
      change (conjF (F (conjE z, U (conjE z)) (conjE v))) j = F (z, U_conj z) v j
      rw [hconjF_star, ← h1]
    rwa [hlin] at hd
  obtain ⟨K, s_lip, hs_lip, hF_lip⟩ := (hF_ℝ_an0.contDiffAt (n := 1)).exists_lipschitzOnWith
  have hU_eq_conj : U =ᶠ[𝓝 (ofR_ι x₀)] U_conj :=
    TauCeti.eventuallyEq_of_eventually_hasFDerivAt (by rwa [hU0']) hF_lip hU_sol hUc_sol
      (hU0'.trans hUc0.symm)
  -- Restrict `U` to real inputs to obtain the real-analytic solution `u`.
  let u : (ι → ℝ) → (κ → ℝ) := fun x ↦ re_κ (U (ofR_ι x))
  have hu0 : u x₀ = y₀ := by
    dsimp only [u]; rw [hU0']; ext j; simp [re_κ, ofR_κ]
  have hu_an : AnalyticAt ℝ u x₀ :=
    (re_κ.analyticAt _).comp (hU_an.restrictScalars.comp (ofR_ι.analyticAt x₀))
  have hu_ofReal : ∀ᶠ x in 𝓝 x₀, ofR_κ (u x) = U (ofR_ι x) := by
    filter_upwards [ofR_ι.continuous.continuousAt.preimage_mem_nhds hU_eq_conj] with x hx
    have hconj : conjF (U (ofR_ι x)) = U (ofR_ι x) := by
      have hx0 : conjE (ofR_ι x) = ofR_ι x := by ext i; simp [conjE, ofR_ι]
      simpa [U_conj, hx0] using hx.symm
    ext j
    have hj := congrFun hconj j
    have him : (U (ofR_ι x) j).im = 0 := by
      have := congrArg Complex.im hj
      rw [hconjF_star, Pi.star_apply, RCLike.star_def, Complex.conj_im] at this
      linarith
    exact Complex.ext rfl (by simp [ofR_κ, him])
  refine ⟨u, hu0, hu_an, ?_⟩
  have hpair : ∀ᶠ x in 𝓝 x₀, (x, u x) ∈ {p | ∀ v, F (ofR_p p) (ofR_ι v) = ofR_κ (f p v)} :=
    (continuousAt_id.prodMk hu_an.continuousAt).preimage_mem_nhds (by rw [hu0]; exact hF_real)
  filter_upwards [ofR_ι.continuous.continuousAt.preimage_mem_nhds hU_sol, hu_ofReal, hpair]
    with x hx_sol hx_re hx_F
  have hd : HasFDerivAt u (re_κ.comp ((F_ℝ (ofR_ι x, U (ofR_ι x))).comp ofR_ι)) x :=
    re_κ.hasFDerivAt.comp x (hx_sol.comp x ofR_ι.hasFDerivAt)
  have hlin : re_κ.comp ((F_ℝ (ofR_ι x, U (ofR_ι x))).comp ofR_ι) = f (x, u x) := by
    ext v j
    change (F (ofR_ι x, U (ofR_ι x)) (ofR_ι v) j).re = f (x, u x) v j
    rw [← hx_re]
    have h1 := congrFun (hx_F v) j
    change (F (ofR_p (x, u x)) (ofR_ι v) j).re = f (x, u x) v j
    rw [h1]; rfl
  rwa [hlin] at hd

end RealAnalyticFrobenius

section CartanLieBracket

/-- Lie bracket `[X, Y](x) = D Y(x)(X x) - D X(x)(Y x)` of vector fields on a real normed space. -/
noncomputable def lieBracket {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Y : E → E) (x : E) : E :=
  fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)

@[simp] theorem lieBracket_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Y : E → E) (x : E) :
    lieBracket X Y x = fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) := rfl

theorem lieBracket_antisymm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Y : E → E) (x : E) : lieBracket Y X x = -lieBracket X Y x := by
  simp only [lieBracket_apply, neg_sub]

theorem lieBracket_add_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X₁ X₂ Y : E → E} {x : E} (hX₁ : DifferentiableAt ℝ X₁ x) (hX₂ : DifferentiableAt ℝ X₂ x) :
    lieBracket (fun y ↦ X₁ y + X₂ y) Y x = lieBracket X₁ Y x + lieBracket X₂ Y x := by
  simp only [lieBracket_apply]
  have hsum : fderiv ℝ (fun y ↦ X₁ y + X₂ y) x = fderiv ℝ X₁ x + fderiv ℝ X₂ x :=
    (hX₁.hasFDerivAt.add hX₂.hasFDerivAt).fderiv
  rw [hsum, map_add, add_apply]
  abel

theorem lieBracket_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y₁ Y₂ : E → E} {x : E} (hY₁ : DifferentiableAt ℝ Y₁ x) (hY₂ : DifferentiableAt ℝ Y₂ x) :
    lieBracket X (fun y ↦ Y₁ y + Y₂ y) x = lieBracket X Y₁ x + lieBracket X Y₂ x := by
  rw [← neg_inj, ← lieBracket_antisymm, lieBracket_add_left hY₁ hY₂,
    lieBracket_antisymm Y₁, lieBracket_antisymm Y₂, neg_add, neg_neg, neg_neg]

theorem lieBracket_smul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℝ} {X Y : E → E} {x : E}
    (ha : DifferentiableAt ℝ a x) (hX : DifferentiableAt ℝ X x) :
    lieBracket (fun y ↦ a y • X y) Y x =
      a x • lieBracket X Y x - fderiv ℝ a x (Y x) • X x := by
  simp only [lieBracket_apply]
  have hd : HasFDerivAt (fun y ↦ a y • X y)
      (a x • fderiv ℝ X x + (fderiv ℝ a x).smulRight (X x)) x :=
    ha.hasFDerivAt.fun_smul hX.hasFDerivAt
  rw [hd.fderiv, map_smul, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_sub]
  abel

theorem lieBracket_smul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : E → ℝ} {X Y : E → E} {x : E}
    (hb : DifferentiableAt ℝ b x) (hY : DifferentiableAt ℝ Y x) :
    lieBracket X (fun y ↦ b y • Y y) x =
      b x • lieBracket X Y x + fderiv ℝ b x (X x) • Y x := by
  rw [← neg_inj, ← lieBracket_antisymm, lieBracket_smul_left hb hY, lieBracket_antisymm X Y]
  simp only [smul_neg]
  abel

/-- Fundamental commutator identity `Dg(x)([X, Y](x)) = X(Dg(Y))(x) - Y(Dg(X))(x)` for `C²` `g`. -/
theorem fderiv_comp_lieBracket_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {X Y : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    fderiv ℝ g x (lieBracket X Y x) =
      fderiv ℝ (fun y ↦ fderiv ℝ g y (Y y)) x (X x) -
      fderiv ℝ (fun y ↦ fderiv ℝ g y (X y)) x (Y x) := by
  have hdg : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hdY : HasFDerivAt (fun y ↦ fderiv ℝ g y (Y y))
      ((fderiv ℝ g x).comp (fderiv ℝ Y x) + (fderiv ℝ (fderiv ℝ g) x).flip (Y x)) x :=
    hdg.hasFDerivAt.clm_apply hY.hasFDerivAt
  have hdX : HasFDerivAt (fun y ↦ fderiv ℝ g y (X y))
      ((fderiv ℝ g x).comp (fderiv ℝ X x) + (fderiv ℝ (fderiv ℝ g) x).flip (X x)) x :=
    hdg.hasFDerivAt.clm_apply hX.hasFDerivAt
  rw [hdY.fderiv, hdX.fderiv]
  simp only [add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, lieBracket_apply, map_sub]
  have hsymm : fderiv ℝ (fderiv ℝ g) x (X x) (Y x) = fderiv ℝ (fderiv ℝ g) x (Y x) (X x) :=
    hg.isSymmSndFDerivAt (by simp) (X x) (Y x)
  rw [hsymm]
  abel

/-- Naturality of the Lie bracket: if `D γ(X) = Xt ∘ γ` and `D γ(Y) = Yt ∘ γ` near `u`, then
`D γ([X, Y]) = [Xt, Yt] ∘ γ` at `u`. -/
theorem fderiv_map_lieBracket_eq {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {γ : E → V} {X Y : E → E} {Xt Yt : V → V} {u : E}
    (hγ : ContDiffAt ℝ 2 γ u) (hX : DifferentiableAt ℝ X u) (hY : DifferentiableAt ℝ Y u)
    (hXt : DifferentiableAt ℝ Xt (γ u)) (hYt : DifferentiableAt ℝ Yt (γ u))
    (h1 : ∀ᶠ v in 𝓝 u, fderiv ℝ γ v (X v) = Xt (γ v))
    (h2 : ∀ᶠ v in 𝓝 u, fderiv ℝ γ v (Y v) = Yt (γ v)) :
    fderiv ℝ γ u (lieBracket X Y u) = lieBracket Xt Yt (γ u) := by
  rw [fderiv_comp_lieBracket_eq hγ hX hY, Filter.EventuallyEq.fderiv_eq h2,
    Filter.EventuallyEq.fderiv_eq h1]
  have hγd : DifferentiableAt ℝ γ u := hγ.differentiableAt (by simp)
  have hYcomp : HasFDerivAt (fun x ↦ Yt (γ x)) ((fderiv ℝ Yt (γ u)).comp (fderiv ℝ γ u)) u :=
    hYt.hasFDerivAt.comp u hγd.hasFDerivAt
  have hXcomp : HasFDerivAt (fun x ↦ Xt (γ x)) ((fderiv ℝ Xt (γ u)).comp (fderiv ℝ γ u)) u :=
    hXt.hasFDerivAt.comp u hγd.hasFDerivAt
  rw [hYcomp.fderiv, hXcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, h1.self_of_nhds, h2.self_of_nhds, lieBracket_apply]

/-- Cartan involutivity for real `1`-forms: if `Dg(X) = Dg(Y) = 0` near `x`, then `Dg([X, Y]) = 0`.
-/
theorem cartan_fderiv_lieBracket {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {X Y : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hXg : ∀ᶠ y in 𝓝 x, fderiv ℝ g y (X y) = 0)
    (hYg : ∀ᶠ y in 𝓝 x, fderiv ℝ g y (Y y) = 0) :
    fderiv ℝ g x (lieBracket X Y x) = 0 := by
  rw [fderiv_comp_lieBracket_eq hg hX hY,
    (Filter.EventuallyEq.fderiv_eq hYg), (Filter.EventuallyEq.fderiv_eq hXg),
    fderiv_const_apply]
  simp

/-- Cartan–Levi formula: if `Dr(I • X) = Dr(I • Y) = 0` near `x`, then
`Dr(x)(I • [X, Y](x)) = 4 * (leviForm r x (X x) (Y x)).im`. -/
theorem cartan_cdiff_lieBracket {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {r : V → ℝ} {X Y : V → V} {x : V}
    (hr : ContDiffAt ℝ 2 r x) (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hXr : ∀ᶠ y in 𝓝 x, fderiv ℝ r y (I • X y) = 0)
    (hYr : ∀ᶠ y in 𝓝 x, fderiv ℝ r y (I • Y y) = 0) :
    fderiv ℝ r x (I • lieBracket X Y x) = 4 * (TauCeti.leviForm r x (X x) (Y x)).im := by
  let J : V →L[ℝ] V := (I : ℂ) • ContinuousLinearMap.id ℝ V
  have hdr : DifferentiableAt ℝ (fderiv ℝ r) x :=
    (hr.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hdY : HasFDerivAt (fun y ↦ fderiv ℝ r y (I • Y y))
      ((fderiv ℝ r x).comp (J.comp (fderiv ℝ Y x)) +
        (fderiv ℝ (fderiv ℝ r) x).flip (I • Y x)) x :=
    hdr.hasFDerivAt.clm_apply (J.hasFDerivAt.comp x hY.hasFDerivAt)
  have hdX : HasFDerivAt (fun y ↦ fderiv ℝ r y (I • X y))
      ((fderiv ℝ r x).comp (J.comp (fderiv ℝ X x)) +
        (fderiv ℝ (fderiv ℝ r) x).flip (I • X x)) x :=
    hdr.hasFDerivAt.clm_apply (J.hasFDerivAt.comp x hX.hasFDerivAt)
  have h0Y : fderiv ℝ (fun y ↦ fderiv ℝ r y (I • Y y)) x (X x) = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hYr, fderiv_const_apply]; simp
  have h0X : fderiv ℝ (fun y ↦ fderiv ℝ r y (I • X y)) x (Y x) = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hXr, fderiv_const_apply]; simp
  rw [hdY.fderiv] at h0Y
  rw [hdX.fderiv] at h0X
  simp only [add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, J, smul_apply, ContinuousLinearMap.id_apply] at h0Y h0X
  have hsymm : fderiv ℝ (fderiv ℝ r) x (Y x) (I • X x) =
      fderiv ℝ (fderiv ℝ r) x (I • X x) (Y x) := hr.isSymmSndFDerivAt (by simp) _ _
  rw [TauCeti.im_leviForm_apply, lieBracket_apply, smul_sub, map_sub]
  linarith

/-- Submanifold Cartan–Levi formula: for `γ : E → V` (`C²`) and `X, Y : E → E` (`C¹`), if
`Dr(γ v)(I • Dγ v (X v)) = Dr(γ v)(I • Dγ v (Y v)) = 0` near `u`, then
`Dr(γ u)(I • Dγ u ([X, Y] u)) = 4 * (leviForm r (γ u) (Dγ u (X u)) (Dγ u (Y u))).im`. -/
theorem cartan_cdiff_submanifold_bracket {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {γ : E → V} {r : V → ℝ} {X Y : E → E} {u : E}
    (hγ : ContDiffAt ℝ 2 γ u) (hr : ContDiffAt ℝ 2 r (γ u))
    (hX : DifferentiableAt ℝ X u) (hY : DifferentiableAt ℝ Y u)
    (hXr : ∀ᶠ v in 𝓝 u, fderiv ℝ r (γ v) (I • fderiv ℝ γ v (X v)) = 0)
    (hYr : ∀ᶠ v in 𝓝 u, fderiv ℝ r (γ v) (I • fderiv ℝ γ v (Y v)) = 0) :
    fderiv ℝ r (γ u) (I • fderiv ℝ γ u (lieBracket X Y u)) =
      4 * (TauCeti.leviForm r (γ u) (fderiv ℝ γ u (X u)) (fderiv ℝ γ u (Y u))).im := by
  let J : V →L[ℝ] V := (I : ℂ) • ContinuousLinearMap.id ℝ V
  have hγd : DifferentiableAt ℝ γ u := hγ.differentiableAt (by simp)
  have hdγ : DifferentiableAt ℝ (fderiv ℝ γ) u :=
    (hγ.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hdr : DifferentiableAt ℝ (fderiv ℝ r) (γ u) :=
    (hr.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have hdrγ : HasFDerivAt (fun v ↦ fderiv ℝ r (γ v))
      ((fderiv ℝ (fderiv ℝ r) (γ u)).comp (fderiv ℝ γ u)) u :=
    hdr.hasFDerivAt.comp u hγd.hasFDerivAt
  have hdY_vec : HasFDerivAt (fun v ↦ I • fderiv ℝ γ v (Y v))
      (J.comp ((fderiv ℝ γ u).comp (fderiv ℝ Y u) + (fderiv ℝ (fderiv ℝ γ) u).flip (Y u))) u :=
    J.hasFDerivAt.comp u (hdγ.hasFDerivAt.clm_apply hY.hasFDerivAt)
  have hdX_vec : HasFDerivAt (fun v ↦ I • fderiv ℝ γ v (X v))
      (J.comp ((fderiv ℝ γ u).comp (fderiv ℝ X u) + (fderiv ℝ (fderiv ℝ γ) u).flip (X u))) u :=
    J.hasFDerivAt.comp u (hdγ.hasFDerivAt.clm_apply hX.hasFDerivAt)
  have h0Y : fderiv ℝ (fun v ↦ fderiv ℝ r (γ v) (I • fderiv ℝ γ v (Y v))) u (X u) = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hYr, fderiv_const_apply]; simp
  have h0X : fderiv ℝ (fun v ↦ fderiv ℝ r (γ v) (I • fderiv ℝ γ v (X v))) u (Y u) = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hXr, fderiv_const_apply]; simp
  rw [(hdrγ.clm_apply hdY_vec).fderiv] at h0Y
  rw [(hdrγ.clm_apply hdX_vec).fderiv] at h0X
  simp only [add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, J, smul_apply, ContinuousLinearMap.id_apply,
    map_add] at h0Y h0X
  have hsymm_r : fderiv ℝ (fderiv ℝ r) (γ u) (fderiv ℝ γ u (Y u)) (I • fderiv ℝ γ u (X u)) =
      fderiv ℝ (fderiv ℝ r) (γ u) (I • fderiv ℝ γ u (X u)) (fderiv ℝ γ u (Y u)) :=
    hr.isSymmSndFDerivAt (by simp) _ _
  have hsymm_γ : fderiv ℝ (fderiv ℝ γ) u (X u) (Y u) = fderiv ℝ (fderiv ℝ γ) u (Y u) (X u) :=
    hγ.isSymmSndFDerivAt (by simp) _ _
  rw [TauCeti.im_leviForm_apply, lieBracket_apply, map_sub, smul_sub, map_sub]
  rw [hsymm_r, ← hsymm_γ] at h0X
  linarith

/-- The Levi `2`-form `Ω_r(x)(v, w) = D²r(x)(I • v, w) - D²r(x)(v, I • w)`. -/
noncomputable def leviTwoForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (r : V → ℝ) (x v w : V) : ℝ :=
  fderiv ℝ (fderiv ℝ r) x (I • v) w - fderiv ℝ (fderiv ℝ r) x v (I • w)

theorem leviTwoForm_eq_four_im_leviForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (r : V → ℝ) (x v w : V) :
    leviTwoForm r x v w = 4 * (TauCeti.leviForm r x v w).im := by
  rw [leviTwoForm, TauCeti.im_leviForm_apply]; ring

theorem leviTwoForm_I_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (r : V → ℝ) (x v w : V) :
    leviTwoForm r x v (I • w) = 4 * (TauCeti.leviForm r x v w).re := by
  rw [leviTwoForm, TauCeti.re_leviForm_apply, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  ring

/-- Closedness of the Levi `2`-form (`d Ω_r = 0` from symmetry of `D³ r`). -/
theorem exterior_deriv_leviTwoForm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {r : V → ℝ} {X Y Z : V → V} {x : V}
    (hr : ContDiffAt ℝ 3 r x)
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) :
    fderiv ℝ (fun y ↦ leviTwoForm r y (X y) (Y y)) x (Z x) +
      fderiv ℝ (fun y ↦ leviTwoForm r y (Y y) (Z y)) x (X x) +
      fderiv ℝ (fun y ↦ leviTwoForm r y (Z y) (X y)) x (Y x) =
    leviTwoForm r x (lieBracket X Y x) (Z x) +
      leviTwoForm r x (lieBracket Y Z x) (X x) +
      leviTwoForm r x (lieBracket Z X x) (Y x) := by
  let J : V →L[ℝ] V := (I : ℂ) • ContinuousLinearMap.id ℝ V
  have hr2 : ContDiffAt ℝ 2 r x := hr.of_le (by norm_num)
  have hdr2 : ContDiffAt ℝ 2 (fderiv ℝ r) x := hr.fderiv_right (m := 2) le_rfl
  have hd2r : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ r)) x :=
    (hdr2.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  -- Helper computing `D(y ↦ D²r(y)(A y, B y))(x)(C x)` via `clm_apply`.
  have hdB : ∀ {A B : V → V}, DifferentiableAt ℝ A x → DifferentiableAt ℝ B x →
      ∀ v : V, fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ r) y (A y) (B y)) x v =
        fderiv ℝ (fderiv ℝ (fderiv ℝ r)) x v (A x) (B x) +
        fderiv ℝ (fderiv ℝ r) x (fderiv ℝ A x v) (B x) +
        fderiv ℝ (fderiv ℝ r) x (A x) (fderiv ℝ B x v) := fun {A B} hA hB v ↦ by
    have h1 : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ r) y (A y))
        ((fderiv ℝ (fderiv ℝ r) x).comp (fderiv ℝ A x) +
          (fderiv ℝ (fderiv ℝ (fderiv ℝ r)) x).flip (A x)) x :=
      hd2r.hasFDerivAt.clm_apply hA.hasFDerivAt
    have h2 := h1.clm_apply hB.hasFDerivAt
    rw [h2.fderiv]
    simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]
    ring
  have hdΩ : ∀ {A B : V → V}, DifferentiableAt ℝ A x → DifferentiableAt ℝ B x →
      ∀ v : V, fderiv ℝ (fun y ↦ leviTwoForm r y (A y) (B y)) x v =
        (fderiv ℝ (fderiv ℝ (fderiv ℝ r)) x v (I • A x) (B x) -
          fderiv ℝ (fderiv ℝ (fderiv ℝ r)) x v (A x) (I • B x)) +
        leviTwoForm r x (fderiv ℝ A x v) (B x) +
        leviTwoForm r x (A x) (fderiv ℝ B x v) := fun {A B} hA hB v ↦ by
    have hJA_d : HasFDerivAt (fun y ↦ I • A y) (J.comp (fderiv ℝ A x)) x :=
      J.hasFDerivAt.comp x hA.hasFDerivAt
    have hJB_d : HasFDerivAt (fun y ↦ I • B y) (J.comp (fderiv ℝ B x)) x :=
      J.hasFDerivAt.comp x hB.hasFDerivAt
    have hJA : DifferentiableAt ℝ (fun y ↦ I • A y) x := hJA_d.differentiableAt
    have hJB : DifferentiableAt ℝ (fun y ↦ I • B y) x := hJB_d.differentiableAt
    have h1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ r) y (I • A y) (B y)) x :=
      (hd2r.clm_apply hJA).clm_apply hB
    have h2 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ r) y (A y) (I • B y)) x :=
      (hd2r.clm_apply hA).clm_apply hJB
    have hsub : fderiv ℝ (fun y ↦ leviTwoForm r y (A y) (B y)) x v =
        fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ r) y (I • A y) (B y)) x v -
        fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ r) y (A y) (I • B y)) x v := by
      have := (h1.hasFDerivAt.sub h2.hasFDerivAt).fderiv
      exact congrArg (fun L ↦ L v) this
    rw [hsub, hdB hJA hB v, hdB hA hJB v, hJA_d.fderiv, hJB_d.fderiv]
    simp only [ContinuousLinearMap.comp_apply, J, smul_apply,
      ContinuousLinearMap.id_apply, leviTwoForm]
    ring
  -- Total symmetry of `D³ r` at `x`: swap `(1, 2)` and swap `(2, 3)`.
  have hsym12 : ∀ a b c : V,
      fderiv ℝ (fderiv ℝ (fderiv ℝ r)) x a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ r)) x b a c :=
    fun a b c ↦ by
      have h := hdr2.isSymmSndFDerivAt (by simp) a b
      exact congrArg (fun L ↦ L c) h
  have hsym23 : ∀ a b c : V,
      fderiv ℝ (fderiv ℝ (fderiv ℝ r)) x a b c = fderiv ℝ (fderiv ℝ (fderiv ℝ r)) x a c b :=
    fun a b c ↦ by
      have hev : (fun y ↦ fderiv ℝ (fderiv ℝ r) y b c) =ᶠ[𝓝 x]
          (fun y ↦ fderiv ℝ (fderiv ℝ r) y c b) := by
        filter_upwards [hr2.eventually (by norm_num)] with y hy
        exact hy.isSymmSndFDerivAt (by simp) b c
      have h1 : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ r) y b c)
          ((ContinuousLinearMap.apply ℝ ℝ c).comp
            ((ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) b).comp (fderiv ℝ (fderiv ℝ (fderiv ℝ r)) x)))
          x := (ContinuousLinearMap.apply ℝ ℝ c).hasFDerivAt.comp x
            ((ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) b).hasFDerivAt.comp x hd2r.hasFDerivAt)
      have h2 : HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ r) y c b)
          ((ContinuousLinearMap.apply ℝ ℝ b).comp
            ((ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) c).comp (fderiv ℝ (fderiv ℝ (fderiv ℝ r)) x)))
          x := (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x
            ((ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) c).hasFDerivAt.comp x hd2r.hasFDerivAt)
      exact congrArg (fun L ↦ L a) ((h1.congr_of_eventuallyEq hev.symm).unique h2)
  have hsym2 : ∀ a b : V, fderiv ℝ (fderiv ℝ r) x a b = fderiv ℝ (fderiv ℝ r) x b a :=
    fun a b ↦ hr2.isSymmSndFDerivAt (by simp) a b
  have hΩ_skew : ∀ a b : V, leviTwoForm r x a b = -leviTwoForm r x b a := fun a b ↦ by
    simp only [leviTwoForm, hsym2 (I • a) b, hsym2 a (I • b)]; ring
  have hΩ_sub : ∀ a b c : V,
      leviTwoForm r x (a - b) c = leviTwoForm r x a c - leviTwoForm r x b c := fun a b c ↦ by
    simp only [leviTwoForm, smul_sub, map_sub, sub_apply]; ring
  rw [hdΩ hX hY (Z x), hdΩ hY hZ (X x), hdΩ hZ hX (Y x)]
  -- Cancel all six `D³ r` terms using total symmetry.
  have hd3_1 : fderiv ℝ (fderiv ℝ (fderiv ℝ r)) x (Z x) (I • X x) (Y x) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ r)) x (Y x) (Z x) (I • X x) := by
    rw [hsym23 (Z x) (I • X x) (Y x), hsym12 (Z x) (Y x) (I • X x)]
  have hd3_2 : fderiv ℝ (fderiv ℝ (fderiv ℝ r)) x (Z x) (X x) (I • Y x) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ r)) x (X x) (I • Y x) (Z x) := by
    rw [hsym12 (Z x) (X x) (I • Y x), hsym23 (X x) (Z x) (I • Y x)]
  have hd3_3 : fderiv ℝ (fderiv ℝ (fderiv ℝ r)) x (X x) (Y x) (I • Z x) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ r)) x (Y x) (I • Z x) (X x) := by
    rw [hsym12 (X x) (Y x) (I • Z x), hsym23 (Y x) (X x) (I • Z x)]
  rw [hd3_1, hd3_2, hd3_3]
  simp only [lieBracket_apply, hΩ_sub]
  rw [hΩ_skew (X x) (fderiv ℝ Y x (Z x)), hΩ_skew (Y x) (fderiv ℝ Z x (X x)),
    hΩ_skew (Z x) (fderiv ℝ X x (Y x))]
  ring

end CartanLieBracket

section HoloLeafExtraction

/-- **Holomorphic Curve Extraction**: if `X, Y` are `C¹` vector fields on a neighborhood of `u₀`
in a finite-dimensional real normed space `E`, `γ : E → ℂⁿ` is `C²`, `Dγ(Y) = I • Dγ(X)`,
`Dγ(u₀)(X u₀) ≠ 0`, and `[X, Y] ∈ span_ℝ(X, Y)` near `u₀`, then there is a nonconstant
holomorphic curve `σ : ball 0 ε → ℂⁿ` through `γ u₀` lying in `γ '' ball u₀ η`. -/
theorem exists_holoCurve_of_involutive_2d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {u₀ : E} {η : ℝ} (hη : 0 < η)
    {γ : E → EuclideanSpace ℂ (Fin n)} {X Y : E → E}
    (hγ : ContDiffOn ℝ 2 γ (ball u₀ η))
    (hX : ContDiffOn ℝ 1 X (ball u₀ η)) (hY : ContDiffOn ℝ 1 Y (ball u₀ η))
    (hJ : ∀ u ∈ ball u₀ η, fderiv ℝ γ u (Y u) = I • fderiv ℝ γ u (X u))
    (hX0 : fderiv ℝ γ u₀ (X u₀) ≠ 0)
    (hinv : ∀ u ∈ ball u₀ η, ∃ α β : ℝ, lieBracket X Y u = α • X u + β • Y u) :
    ∃ (ε : ℝ) (σ : ℂ → EuclideanSpace ℂ (Fin n)),
      0 < ε ∧ AnalyticOnNhd ℂ σ (ball 0 ε) ∧ σ 0 = γ u₀ ∧
      (∀ ζ ∈ ball (0 : ℂ) ε, ∃ u ∈ ball u₀ η, σ ζ = γ u) ∧
      ∃ ζ ∈ ball (0 : ℂ) ε, σ ζ ≠ σ 0 := by
  -- Pick coordinate `j₀` where `c(u) := (D γ u (X u)).ofLp j₀` is nonzero at `u₀`.
  have hex_j : ∃ j₀ : Fin n, (fderiv ℝ γ u₀ (X u₀)).ofLp j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hX0 (by ext j; exact h j)
  obtain ⟨j₀, hj₀⟩ := hex_j
  let proj : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ := EuclideanSpace.proj j₀
  let c : E → ℂ := fun u ↦ proj (fderiv ℝ γ u (X u))
  have hc_cd : ContDiffOn ℝ 1 c (ball u₀ η) := by
    intro u hu
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ γ) u :=
      (hγ.contDiffAt (isOpen_ball.mem_nhds hu)).fderiv_right (m := 1) le_rfl
    have h2 : ContDiffAt ℝ 1 X u := hX.contDiffAt (isOpen_ball.mem_nhds hu)
    exact ((proj.restrictScalars ℝ).contDiff.contDiffAt.comp u (h1.clm_apply h2)).contDiffWithinAt
  have hc_cont : ContinuousAt c u₀ :=
    (hc_cd.contDiffAt (ball_mem_nhds u₀ hη)).continuousAt
  obtain ⟨η₁, hη₁, hη₁_sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds u₀ hη) (hc_cont.eventually_ne hj₀))
  -- Rescale `X', Y'` so that `proj (D γ u (X' u)) = 1` and `proj (D γ u (Y' u)) = I`.
  let a : E → ℝ := fun u ↦ (c u)⁻¹.re
  let b : E → ℝ := fun u ↦ (c u)⁻¹.im
  let X' : E → E := fun u ↦ a u • X u + b u • Y u
  let Y' : E → E := fun u ↦ (-b u) • X u + a u • Y u
  have ha_cd : ContDiffOn ℝ 1 a (ball u₀ η₁) := fun u hu ↦ by
    have hcu := (hc_cd.contDiffAt (isOpen_ball.mem_nhds (hη₁_sub hu).1)).inv (hη₁_sub hu).2
    exact (Complex.reCLM.contDiff.contDiffAt.comp u hcu).contDiffWithinAt
  have hb_cd : ContDiffOn ℝ 1 b (ball u₀ η₁) := fun u hu ↦ by
    have hcu := (hc_cd.contDiffAt (isOpen_ball.mem_nhds (hη₁_sub hu).1)).inv (hη₁_sub hu).2
    exact (Complex.imCLM.contDiff.contDiffAt.comp u hcu).contDiffWithinAt
  have hX'_cd : ContDiffOn ℝ 1 X' (ball u₀ η₁) :=
    (ha_cd.smul (hX.mono fun _ hu ↦ (hη₁_sub hu).1)).add
      (hb_cd.smul (hY.mono fun _ hu ↦ (hη₁_sub hu).1))
  have hY'_cd : ContDiffOn ℝ 1 Y' (ball u₀ η₁) :=
    (hb_cd.neg.smul (hX.mono fun _ hu ↦ (hη₁_sub hu).1)).add
      (ha_cd.smul (hY.mono fun _ hu ↦ (hη₁_sub hu).1))
  have hJ' : ∀ u ∈ ball u₀ η₁, fderiv ℝ γ u (Y' u) = I • fderiv ℝ γ u (X' u) := by
    intro u hu
    have hJu := hJ u (hη₁_sub hu).1
    dsimp only [X', Y']
    simp only [map_add, map_smul, hJu, smul_add, ← Complex.coe_smul, smul_smul, Complex.ofReal_neg]
    have h1 : I * ((b u : ℂ) * I) = -(b u : ℂ) := by
      rw [mul_comm (b u : ℂ) I, ← mul_assoc, Complex.I_mul_I]; ring
    rw [h1, mul_comm I (a u : ℂ)]; abel
  have hproj_X' : ∀ u ∈ ball u₀ η₁, proj (fderiv ℝ γ u (X' u)) = 1 := by
    intro u hu
    have hJu := hJ u (hη₁_sub hu).1
    have hne : c u ≠ 0 := (hη₁_sub hu).2
    dsimp only [X']
    rw [map_add, map_smul, map_smul, hJu, ← Complex.coe_smul, ← Complex.coe_smul, map_add,
      map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hab : (a u : ℂ) + (b u : ℂ) * I = (c u)⁻¹ := Complex.re_add_im (c u)⁻¹
    change (a u : ℂ) * c u + (b u : ℂ) * (I * c u) = 1
    calc (a u : ℂ) * c u + (b u : ℂ) * (I * c u)
        = ((a u : ℂ) + (b u : ℂ) * I) * c u := by ring
      _ = (c u)⁻¹ * c u := by rw [hab]
      _ = 1 := inv_mul_cancel₀ hne
  have hproj_Y' : ∀ u ∈ ball u₀ η₁, proj (fderiv ℝ γ u (Y' u)) = I := fun u hu ↦ by
    rw [hJ' u hu, map_smul, hproj_X' u hu, smul_eq_mul, mul_one]
  -- `[X', Y']` vanishes identically on `ball u₀ η₁`!
  have hbr_zero : ∀ u ∈ ball u₀ η₁, lieBracket X' Y' u = 0 := by
    intro u hu
    have hmem := (hη₁_sub hu).1
    have hXd : DifferentiableAt ℝ X u :=
      (hX.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)
    have hYd : DifferentiableAt ℝ Y u :=
      (hY.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)
    have had : DifferentiableAt ℝ a u :=
      (ha_cd.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
    have hbd : DifferentiableAt ℝ b u :=
      (hb_cd.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
    have hnbd : DifferentiableAt ℝ (fun v ↦ -b v) u := hbd.neg
    have hX'd : DifferentiableAt ℝ X' u :=
      (hX'_cd.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
    have hY'd : DifferentiableAt ℝ Y' u :=
      (hY'_cd.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
    -- Step A: `[X', Y'] u ∈ span_ℝ(X u, Y u) = span_ℝ(X' u, Y' u)`.
    obtain ⟨α, β, hαβ⟩ := hinv u hmem
    have hspan_XY : ∃ p q : ℝ, lieBracket X' Y' u = p • X u + q • Y u := by
      have hexp : lieBracket X' Y' u =
          lieBracket (fun v ↦ a v • X v) (fun v ↦ (-b v) • X v) u +
          lieBracket (fun v ↦ a v • X v) (fun v ↦ a v • Y v) u +
          lieBracket (fun v ↦ b v • Y v) (fun v ↦ (-b v) • X v) u +
          lieBracket (fun v ↦ b v • Y v) (fun v ↦ a v • Y v) u := by
        dsimp only [X', Y']
        rw [lieBracket_add_left (had.fun_smul hXd) (hbd.fun_smul hYd),
          lieBracket_add_right (hnbd.fun_smul hXd) (had.fun_smul hYd),
          lieBracket_add_right (hnbd.fun_smul hXd) (had.fun_smul hYd)]
        abel
      rw [hexp]
      have hself : ∀ (f g : E → ℝ) (W : E → E), DifferentiableAt ℝ f u → DifferentiableAt ℝ g u →
          DifferentiableAt ℝ W u →
          lieBracket (fun v ↦ f v • W v) (fun v ↦ g v • W v) u =
            (f u * fderiv ℝ g u (W u) - g u * fderiv ℝ f u (W u)) • W u := fun f g W hf hg hW ↦ by
        rw [lieBracket_smul_left hf hW, lieBracket_smul_right hg hW]
        have hww : lieBracket W W u = 0 := sub_self _
        rw [hww, smul_zero, zero_add, smul_smul, map_smul, smul_eq_mul, sub_smul]
      have h1 := hself a (fun v ↦ -b v) X had hnbd hXd
      have h4 := hself b a Y hbd had hYd
      have h2 : lieBracket (fun v ↦ a v • X v) (fun v ↦ a v • Y v) u =
          a u • (a u • lieBracket X Y u + fderiv ℝ a u (X u) • Y u) -
          fderiv ℝ a u (a u • Y u) • X u := by
        rw [lieBracket_smul_left had hXd, lieBracket_smul_right had hYd]
      have h3 : lieBracket (fun v ↦ b v • Y v) (fun v ↦ (-b v) • X v) u =
          b u • ((-b u) • lieBracket Y X u + fderiv ℝ (fun v ↦ -b v) u (Y u) • X u) -
          fderiv ℝ b u ((-b u) • X u) • Y u := by
        rw [lieBracket_smul_left hbd hYd, lieBracket_smul_right hnbd hXd]
      rw [h1, h2, h3, h4, lieBracket_antisymm X Y u, hαβ]
      refine ⟨(a u * fderiv ℝ (fun v ↦ -b v) u (X u) - (-b u) * fderiv ℝ a u (X u)) +
          (a u * a u + b u * b u) * α - fderiv ℝ a u (a u • Y u) +
          b u * fderiv ℝ (fun v ↦ -b v) u (Y u),
        (b u * fderiv ℝ a u (Y u) - a u * fderiv ℝ b u (Y u)) +
          (a u * a u + b u * b u) * β + a u * fderiv ℝ a u (X u) -
          fderiv ℝ b u ((-b u) • X u), ?_⟩
      simp only [smul_add, smul_neg, smul_smul, add_smul, sub_smul, neg_smul]
      module
    obtain ⟨p, q, hpq⟩ := hspan_XY
    have hdet : a u ^ 2 + b u ^ 2 ≠ 0 := by
      have hne : (c u)⁻¹ ≠ 0 := inv_ne_zero (hη₁_sub hu).2
      intro h0
      have ha0 : a u = 0 := by nlinarith [sq_nonneg (a u), sq_nonneg (b u)]
      have hb0 : b u = 0 := by nlinarith [sq_nonneg (a u), sq_nonneg (b u)]
      exact hne (Complex.ext ha0 hb0)
    let α' : ℝ := (a u * p + b u * q) / (a u ^ 2 + b u ^ 2)
    let β' : ℝ := (-b u * p + a u * q) / (a u ^ 2 + b u ^ 2)
    have hspan' : lieBracket X' Y' u = α' • X' u + β' • Y' u := by
      rw [hpq]
      dsimp only [X', Y']
      have h1 : α' * a u + β' * (-b u) = p := by
        dsimp only [α', β']; field_simp; ring
      have h2 : α' * b u + β' * a u = q := by
        dsimp only [α', β']; field_simp; ring
      rw [← h1, ← h2]
      module
    -- Step B: apply `proj ∘ D γ u` to get `α' + β' * I = 0`, hence `α' = β' = 0`.
    have hγp : ContDiffAt ℝ 2 (fun v ↦ proj (γ v)) u :=
      (proj.restrictScalars ℝ).contDiff.contDiffAt.comp u
        (hγ.contDiffAt (isOpen_ball.mem_nhds hmem))
    have hfd_p : ∀ v ∈ ball u₀ η₁,
        fderiv ℝ (fun w ↦ proj (γ w)) v = (proj.restrictScalars ℝ).comp (fderiv ℝ γ v) := by
      intro v hv
      exact ((proj.restrictScalars ℝ).hasFDerivAt.comp v
        ((hγ.contDiffAt (isOpen_ball.mem_nhds (hη₁_sub hv).1)).differentiableAt
          (by simp)).hasFDerivAt).fderiv
    have h0 : fderiv ℝ (fun w ↦ proj (γ w)) u (lieBracket X' Y' u) = 0 := by
      rw [fderiv_comp_lieBracket_eq hγp hX'd hY'd]
      have hevY : (fun v ↦ fderiv ℝ (fun w ↦ proj (γ w)) v (Y' v)) =ᶠ[𝓝 u] fun _ ↦ I := by
        filter_upwards [isOpen_ball.mem_nhds hu] with v hv
        rw [hfd_p v hv, ContinuousLinearMap.comp_apply]
        exact hproj_Y' v hv
      have hevX : (fun v ↦ fderiv ℝ (fun w ↦ proj (γ w)) v (X' v)) =ᶠ[𝓝 u] fun _ ↦ 1 := by
        filter_upwards [isOpen_ball.mem_nhds hu] with v hv
        rw [hfd_p v hv, ContinuousLinearMap.comp_apply]
        exact hproj_X' v hv
      rw [hevY.fderiv_eq, hevX.fderiv_eq, fderiv_const_apply, fderiv_const_apply]; simp
    rw [hfd_p u hu, ContinuousLinearMap.comp_apply, hspan', map_add, map_smul, map_smul,
      map_add, map_smul, map_smul] at h0
    change (α' : ℂ) * proj (fderiv ℝ γ u (X' u)) + (β' : ℂ) * proj (fderiv ℝ γ u (Y' u)) = 0 at h0
    rw [hproj_X' u hu, hproj_Y' u hu, mul_one] at h0
    have hα0 : α' = 0 := by simpa using congrArg Complex.re h0
    have hβ0 : β' = 0 := by simpa using congrArg Complex.im h0
    rw [hspan', hα0, hβ0, zero_smul, zero_smul, add_zero]
  -- Apply Frobenius to `D u ζ (w) = w.re • X' (u ζ) + w.im • Y' (u ζ)`.
  let f_ode : ℂ × E → (ℂ →L[ℝ] E) :=
    fun p ↦ Complex.reCLM.smulRight (X' p.2) + Complex.imCLM.smulRight (Y' p.2)
  have hf_cd : ContDiffOn ℝ ((0 : ℕ∞) + 1) f_ode (univ ×ˢ ball u₀ η₁) := by
    have h1 : ContDiffOn ℝ 1 (fun p : ℂ × E ↦ X' p.2) (univ ×ˢ ball u₀ η₁) :=
      hX'_cd.comp contDiffOn_snd (fun _ hp ↦ hp.2)
    have h2 : ContDiffOn ℝ 1 (fun p : ℂ × E ↦ Y' p.2) (univ ×ˢ ball u₀ η₁) :=
      hY'_cd.comp contDiffOn_snd (fun _ hp ↦ hp.2)
    have hsm : ∀ (L : ℂ →L[ℝ] ℝ) (W : ℂ × E → E), ContDiffOn ℝ 1 W (univ ×ˢ ball u₀ η₁) →
        ContDiffOn ℝ 1 (fun p ↦ L.smulRight (W p)) (univ ×ˢ ball u₀ η₁) := fun L W hW ↦
      ((ContinuousLinearMap.smulRightL ℝ ℂ E L).contDiff.comp_contDiffOn hW)
    exact (hsm Complex.reCLM _ h1).add (hsm Complex.imCLM _ h2)
  have hf_int : ∀ᶠ p in 𝓝 ((0 : ℂ), u₀), TauCeti.IsFrobeniusIntegrableAt f_ode p := by
    filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ 0, mem_ball_self hη₁⟩]
      with p hp
    rw [TauCeti.isFrobeniusIntegrableAt_iff]
    intro v w
    have hX'd : DifferentiableAt ℝ X' p.2 :=
      (hX'_cd.contDiffAt (isOpen_ball.mem_nhds hp.2)).differentiableAt (by simp)
    have hY'd : DifferentiableAt ℝ Y' p.2 :=
      (hY'_cd.contDiffAt (isOpen_ball.mem_nhds hp.2)).differentiableAt (by simp)
    have hfd : HasFDerivAt f_ode
        ((ContinuousLinearMap.smulRightL ℝ ℂ E Complex.reCLM).comp
            ((fderiv ℝ X' p.2).comp (ContinuousLinearMap.snd ℝ ℂ E)) +
          (ContinuousLinearMap.smulRightL ℝ ℂ E Complex.imCLM).comp
            ((fderiv ℝ Y' p.2).comp (ContinuousLinearMap.snd ℝ ℂ E))) p :=
      ((ContinuousLinearMap.smulRightL ℝ ℂ E Complex.reCLM).hasFDerivAt.comp p
        (hX'd.hasFDerivAt.comp p hasFDerivAt_snd)).add
      ((ContinuousLinearMap.smulRightL ℝ ℂ E Complex.imCLM).hasFDerivAt.comp p
        (hY'd.hasFDerivAt.comp p hasFDerivAt_snd))
    rw [hfd.fderiv]
    have heval : ∀ (a b : ℂ),
        (((ContinuousLinearMap.smulRightL ℝ ℂ E Complex.reCLM).comp
            ((fderiv ℝ X' p.2).comp (ContinuousLinearMap.snd ℝ ℂ E)) +
          (ContinuousLinearMap.smulRightL ℝ ℂ E Complex.imCLM).comp
            ((fderiv ℝ Y' p.2).comp (ContinuousLinearMap.snd ℝ ℂ E)))
          (a, f_ode p a)) b =
          b.re • (a.re • fderiv ℝ X' p.2 (X' p.2) + a.im • fderiv ℝ X' p.2 (Y' p.2)) +
          b.im • (a.re • fderiv ℝ Y' p.2 (X' p.2) + a.im • fderiv ℝ Y' p.2 (Y' p.2)) := by
      intro a b
      change b.re • fderiv ℝ X' p.2 (a.re • X' p.2 + a.im • Y' p.2) +
          b.im • fderiv ℝ Y' p.2 (a.re • X' p.2 + a.im • Y' p.2) = _
      simp only [map_add, map_smul]
    rw [heval v w, heval w v]
    have hbr := hbr_zero p.2 hp.2
    rw [lieBracket_apply, sub_eq_zero] at hbr
    rw [hbr]
    module
  obtain ⟨u, hu0, hu_cd, hu_sol⟩ :=
    TauCeti.exists_eventually_hasFDerivAt_of_isFrobeniusIntegrableAt (n := (0 : ℕ∞)) hf_cd
      ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ 0, mem_ball_self hη₁⟩) hf_int
  have hu_ball : ∀ᶠ ζ in 𝓝 (0 : ℂ), u ζ ∈ ball u₀ η₁ :=
    hu_cd.continuousAt.eventually (by rw [hu0]; exact ball_mem_nhds u₀ hη₁)
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp (hu_sol.and hu_ball)
  let σ : ℂ → EuclideanSpace ℂ (Fin n) := fun ζ ↦ γ (u ζ)
  have hσ_deriv : ∀ ζ ∈ ball (0 : ℂ) ε, HasDerivAt σ (fderiv ℝ γ (u ζ) (X' (u ζ))) ζ := by
    intro ζ hζ
    have hsol := (hε_sub hζ).1
    have hmem₁ := (hε_sub hζ).2
    have hγd : DifferentiableAt ℝ γ (u ζ) :=
      (hγ.contDiffAt (isOpen_ball.mem_nhds (hη₁_sub hmem₁).1)).differentiableAt (by simp)
    have hcomp : HasFDerivAt σ ((fderiv ℝ γ (u ζ)).comp (f_ode (ζ, u ζ))) ζ :=
      hγd.hasFDerivAt.comp ζ hsol
    have hlin : (fderiv ℝ γ (u ζ)).comp (f_ode (ζ, u ζ)) =
        (((ContinuousLinearMap.id ℂ ℂ).smulRight (fderiv ℝ γ (u ζ) (X' (u ζ)))).restrictScalars ℝ)
        := by
      apply ContinuousLinearMap.ext
      intro w
      simp only [f_ode, ContinuousLinearMap.comp_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply, map_add,
        map_smul, hJ' (u ζ) hmem₁]
      change (w.re : ℂ) • fderiv ℝ γ (u ζ) (X' (u ζ)) +
          (w.im : ℂ) • (I • fderiv ℝ γ (u ζ) (X' (u ζ))) = w • fderiv ℝ γ (u ζ) (X' (u ζ))
      calc (w.re : ℂ) • fderiv ℝ γ (u ζ) (X' (u ζ)) +
            (w.im : ℂ) • (I • fderiv ℝ γ (u ζ) (X' (u ζ)))
          = ((w.re : ℂ) + (w.im : ℂ) * I) • fderiv ℝ γ (u ζ) (X' (u ζ)) := by
            rw [add_smul, smul_smul]
        _ = w • fderiv ℝ γ (u ζ) (X' (u ζ)) := by rw [Complex.re_add_im]
    rw [hlin] at hcomp
    rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO]
    rw [hasFDerivAt_iff_isLittleO] at hcomp
    exact hcomp
  have hσ_an : AnalyticOnNhd ℂ σ (ball 0 ε) :=
    DifferentiableOn.analyticOnNhd
      (fun ζ hζ ↦ (hσ_deriv ζ hζ).differentiableAt.differentiableWithinAt) isOpen_ball
  refine ⟨ε, σ, hε, hσ_an, by dsimp only [σ]; rw [hu0],
    fun ζ hζ ↦ ⟨u ζ, (hη₁_sub (hε_sub hζ).2).1, rfl⟩, ?_⟩
  by_contra hconst
  push Not at hconst
  have hev : σ =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ σ 0 :=
    Filter.eventually_of_mem (ball_mem_nhds 0 hε) fun ζ hζ ↦ hconst ζ hζ
  have hder0 : deriv σ 0 = 0 := by rw [hev.deriv_eq, deriv_const]
  have hder1 : deriv σ 0 = fderiv ℝ γ u₀ (X' u₀) := by
    have := (hσ_deriv 0 (mem_ball_self hε)).deriv
    rwa [hu0] at this
  have hp1 := hproj_X' u₀ (mem_ball_self hη₁)
  rw [← hder1, hder0, map_zero] at hp1
  exact zero_ne_one hp1

end HoloLeafExtraction

section Rank1Involutivity

/-- Graph lift `q = (y₀, z') ↦ (-φ q + i y₀, z')` into `{graphDefFn φ = 0}`. -/
noncomputable def graphLift {m : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) : EuclideanSpace ℂ (Fin (m + 2)) :=
  liftZeroCLM m q - (φ q : ℂ) • EuclideanSpace.single 0 1

theorem imTailCLM_graphLift {m : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) :
    imTailCLM m (graphLift φ q) = q := by
  dsimp only [graphLift]
  rw [map_sub, imTailCLM_liftZeroCLM, show imTailCLM m ((φ q : ℂ) • EuclideanSpace.single 0 1) = 0
    by
    apply Prod.ext
    · change (((φ q : ℂ) • EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)).ofLp 0).im = 0
      simp
    · change euclideanTail ((φ q : ℂ) • EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ)) = 0
      rw [euclideanTail_smul, euclideanTail_single_zero, smul_zero]]
  exact sub_zero q

theorem graphDefFn_graphLift {m : ℕ} (φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ)
    (q : ℝ × EuclideanSpace ℂ (Fin (m + 1))) :
    graphDefFn φ (graphLift φ q) = 0 := by
  rw [graphDefFn_apply]
  have him : imTailCLM m (graphLift φ q) = q := imTailCLM_graphLift φ q
  have h0 : ((graphLift φ q).ofLp 0).re = -φ q := by
    dsimp only [graphLift]
    simp
  have ht : ((((graphLift φ q).ofLp 0).im, euclideanTail (graphLift φ q))) = q := him
  rw [h0, ht, neg_add_cancel]

theorem fderiv_graphLift_tangLift {m : ℕ} {ρ : ℝ}
    {φ : ℝ × EuclideanSpace ℂ (Fin (m + 1)) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin (m + 1))) ρ))
    {q : ℝ × EuclideanSpace ℂ (Fin (m + 1))} (hq : q ∈ ball 0 (ρ / 2))
    (v' : EuclideanSpace ℂ (Fin (m + 1))) :
    fderiv ℝ (graphLift φ) q (imTailCLM m (tangLift φ q v')) = tangLift φ q v' := by
  have hρ : 0 < ρ := by
    have := mem_ball_zero_iff.mp hq; linarith [norm_nonneg q]
  have hq_ρ : q ∈ ball 0 ρ := ball_subset_ball (by linarith) hq
  have hφd : DifferentiableAt ℝ φ q := (hφ q hq_ρ).differentiableAt
  have hgl : HasFDerivAt (graphLift φ)
      ((liftZeroCLM m).toLinearMap.toContinuousLinearMap -
        (Complex.ofRealCLM.comp (fderiv ℝ φ q)).smulRight (EuclideanSpace.single 0 1)) q := by
    have h1 : HasFDerivAt (fun x ↦ (φ x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ φ q)) q :=
      Complex.ofRealCLM.hasFDerivAt.comp q hφd.hasFDerivAt
    exact (liftZeroCLM m).hasFDerivAt.sub (h1.smul_const (EuclideanSpace.single 0 1))
  have hcd := cdiff_graphDefFn_tangLift hφ (w := graphLift φ q)
    (by rw [imTailCLM_graphLift]; exact hq) v'
  rw [imTailCLM_graphLift] at hcd
  have hr0 : fderiv ℝ (graphDefFn φ) (graphLift φ q) (tangLift φ q v') = 0 := by
    have := congrArg Complex.re hcd
    simpa [StrongDual.extendRCLike_apply] using this
  have hdr : fderiv ℝ (graphDefFn φ) (graphLift φ q) (tangLift φ q v') =
      ((tangLift φ q v').ofLp 0).re + fderiv ℝ φ q (imTailCLM m (tangLift φ q v')) := by
    have hd : HasFDerivAt (graphDefFn φ)
        (Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 2))).restrictScalars ℝ) +
          (fderiv ℝ φ q).comp (imTailCLM m)) (graphLift φ q) := by
      have h1 : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin (m + 2)) ↦ (w.ofLp 0).re)
          (Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 2))).restrictScalars ℝ))
          (graphLift φ q) :=
        (Complex.reCLM.comp
          ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 2))).restrictScalars ℝ)).hasFDerivAt
      have hφd' : HasFDerivAt φ (fderiv ℝ φ q) (imTailCLM m (graphLift φ q)) := by
        rw [imTailCLM_graphLift]; exact hφd.hasFDerivAt
      have h2 : HasFDerivAt (fun w ↦ φ (imTailCLM m w)) ((fderiv ℝ φ q).comp (imTailCLM m))
          (graphLift φ q) := hφd'.comp (graphLift φ q) (imTailCLM m).hasFDerivAt
      exact h1.add h2
    rw [hd.fderiv]; rfl
  rw [hgl.fderiv]
  set w := tangLift φ q v'
  have hre : (w.ofLp 0).re = -fderiv ℝ φ q (imTailCLM m w) := by linarith
  have h1 : (liftZeroCLM m (imTailCLM m w)) -
      ((fderiv ℝ φ q (imTailCLM m w) : ℝ) : ℂ) • EuclideanSpace.single 0 1 = w := by
    have hsplit := eq_liftZero_add_re_single_zero w
    conv_rhs => rw [hsplit]
    rw [hre, Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
  simpa [w] using h1

private lemma fderiv_eq_zero_of_cdiff_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {r : V → ℝ} {w v : V} (h : cdiff r w v = 0) : fderiv ℝ r w v = 0 := by
  simpa [cdiff_apply] using congrArg Complex.re h

private lemma fderiv_I_smul_eq_zero_of_cdiff_eq_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {r : V → ℝ} {w v : V} (h : cdiff r w v = 0) :
    fderiv ℝ r w (I • v) = 0 := by
  have := congrArg Complex.im h
  simp only [cdiff_apply, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_add, zero_sub, neg_eq_zero, Complex.zero_im] at this
  exact this

private lemma cdiff_lieBracket_eq_zero_of_im_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {r : V → ℝ} {A B : V → V} {w₀ : V}
    (hr : ContDiffAt ℝ 2 r w₀) (hA : DifferentiableAt ℝ A w₀) (hB : DifferentiableAt ℝ B w₀)
    (hA0 : ∀ᶠ w in 𝓝 w₀, cdiff r w (A w) = 0) (hB0 : ∀ᶠ w in 𝓝 w₀, cdiff r w (B w) = 0)
    (him0 : (TauCeti.leviForm r w₀ (A w₀) (B w₀)).im = 0) :
    cdiff r w₀ (lieBracket A B w₀) = 0 := by
  have hre : fderiv ℝ r w₀ (lieBracket A B w₀) = 0 :=
    cartan_fderiv_lieBracket hr hA hB
      (hA0.mono fun _ hw ↦ fderiv_eq_zero_of_cdiff_eq_zero hw)
      (hB0.mono fun _ hw ↦ fderiv_eq_zero_of_cdiff_eq_zero hw)
  have him : fderiv ℝ r w₀ (I • lieBracket A B w₀) = 0 := by
    rw [cartan_cdiff_lieBracket hr hA hB
      (hA0.mono fun _ hw ↦ fderiv_I_smul_eq_zero_of_cdiff_eq_zero hw)
      (hB0.mono fun _ hw ↦ fderiv_I_smul_eq_zero_of_cdiff_eq_zero hw), him0, mul_zero]
  rw [cdiff_apply, hre, him]
  simp

/-- **Freeman / Diederich–Fornæss Rank-1 Kernel Involutivity**: along a `C²` submanifold `γ`
inside the Rank-1 Levi-degeneracy locus `{leviDet φ = 0} ∩ {leviTrace φ > 0}` in `ℂ³`, if the
`C¹` Levi-null vector field `v'` lifts to tangent vector fields `X, Y` on `γ`, then `[X, Y]` lies
in `span_ℝ(X, Y)` at every point where `D γ` is injective. -/
theorem rank1_null_bracket_mem_span {d : ℕ} {ρ η : ℝ} (hρ : 0 < ρ)
    {φ : ℝ × EuclideanSpace ℂ (Fin 2) → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) ρ))
    (hφ_levi : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2),
      ∀ v' : EuclideanSpace ℂ (Fin 2), 0 ≤ (redLevi φ q v' v').re)
    {γ : (Fin d → ℝ) → ℝ × EuclideanSpace ℂ (Fin 2)}
    (hγ : ContDiffOn ℝ 2 γ (ball 0 η))
    (hγ_ball : ∀ u ∈ ball (0 : Fin d → ℝ) η, γ u ∈ ball 0 (ρ / 2))
    (hγ_det : ∀ u ∈ ball (0 : Fin d → ℝ) η, leviDet φ (γ u) = 0)
    {v' : ℝ × EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hv' : ContDiffOn ℝ 1 v' (ball 0 (ρ / 2)))
    (hv'_ker : ∀ q ∈ ball 0 (ρ / 2), leviDet φ q = 0 →
      ∀ w' : EuclideanSpace ℂ (Fin 2), redLevi φ q (v' q) w' = 0)
    {X Y : (Fin d → ℝ) → (Fin d → ℝ)}
    (hX : ContDiffOn ℝ 1 X (ball 0 η)) (hY : ContDiffOn ℝ 1 Y (ball 0 η))
    (hγX : ∀ u ∈ ball (0 : Fin d → ℝ) η,
      fderiv ℝ γ u (X u) = imTailCLM 1 (tangLift φ (γ u) (v' (γ u))))
    (hγY : ∀ u ∈ ball (0 : Fin d → ℝ) η,
      fderiv ℝ γ u (Y u) = imTailCLM 1 (I • tangLift φ (γ u) (v' (γ u))))
    {u₀ : Fin d → ℝ} (hu₀ : u₀ ∈ ball (0 : Fin d → ℝ) η)
    (hv'0 : v' (γ u₀) ≠ 0) (htr0 : 0 < leviTrace φ (γ u₀))
    (hinj : Function.Injective (fderiv ℝ γ u₀)) :
    ∃ α β : ℝ, lieBracket X Y u₀ = α • X u₀ + β • Y u₀ := by
  let r : EuclideanSpace ℂ (Fin 3) → ℝ := graphDefFn φ
  let γ_M : (Fin d → ℝ) → EuclideanSpace ℂ (Fin 3) := fun u ↦ graphLift φ (γ u)
  let Xt : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3) :=
    fun w ↦ tangLift φ (imTailCLM 1 w) (v' (imTailCLM 1 w))
  let Yt : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3) := fun w ↦ I • Xt w
  let J : EuclideanSpace ℂ (Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 3) :=
    (I : ℂ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 3))
  let q₀ := γ u₀
  let w₀ := γ_M u₀
  have hq₀ : q₀ ∈ ball 0 (ρ / 2) := hγ_ball u₀ hu₀
  have hw₀_im : imTailCLM 1 w₀ = q₀ := imTailCLM_graphLift φ q₀
  have hU_open : IsOpen ((imTailCLM 1) ⁻¹' ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2)) :=
    isOpen_ball.preimage (imTailCLM 1).continuous
  have hw₀_U : w₀ ∈ (imTailCLM 1) ⁻¹' ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2) := by
    change imTailCLM 1 w₀ ∈ ball 0 (ρ / 2); rwa [hw₀_im]
  -- Regularity of `r`, `tangLift`, `Xt`, `Yt`, `γ_M`.
  have hr_an : ∀ w ∈ (imTailCLM 1) ⁻¹' ball 0 (ρ / 2), AnalyticAt ℝ r w := fun w hw ↦ by
    have hq_ρ : imTailCLM 1 w ∈ ball 0 ρ := ball_subset_ball (by linarith) hw
    exact ((Complex.reCLM.comp
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 3)).restrictScalars ℝ)).analyticAt w).add
      ((hφ _ hq_ρ).comp ((imTailCLM 1).analyticAt w))
  have htang_an : ∀ (w' : EuclideanSpace ℂ (Fin 2)),
      AnalyticOnNhd ℝ (fun q ↦ tangLift φ q w') (ball 0 (ρ / 2)) := fun w' q hq ↦ by
    have hcd_an : AnalyticAt ℝ (fun x ↦ cdiff r (liftZeroCLM 1 x) (tailEmb 1 w')) q :=
      (analyticAt_cdiff_apply (hr_an (liftZeroCLM 1 q)
        (by change imTailCLM 1 (liftZeroCLM 1 q) ∈ ball 0 (ρ / 2); rwa [imTailCLM_liftZeroCLM]))
        (tailEmb 1 w')).comp ((liftZeroCLM 1).analyticAt q)
    have hnc_an : AnalyticAt ℝ (normalCoeff φ) q :=
      (analyticAt_cdiff_apply (hr_an (liftZeroCLM 1 q)
        (by change imTailCLM 1 (liftZeroCLM 1 q) ∈ ball 0 (ρ / 2); rwa [imTailCLM_liftZeroCLM]))
        (EuclideanSpace.single 0 1)).comp ((liftZeroCLM 1).analyticAt q)
    have hnc_ne : normalCoeff φ q ≠ 0 := by
      intro h0; have := one_le_norm_normalCoeff hφ hq; rw [h0, norm_zero] at this; linarith
    have heq : (fun x ↦ tangLift φ x w') = fun x ↦ tailEmb 1 w' -
        ((normalCoeff φ x)⁻¹ * cdiff r (liftZeroCLM 1 x) (tailEmb 1 w')) •
          EuclideanSpace.single 0 1 := funext fun x ↦ tangLift_apply φ x w'
    rw [heq]
    exact analyticAt_const.sub (((hnc_an.inv hnc_ne).mul hcd_an).smul analyticAt_const)
  have hXt_cd : ContDiffAt ℝ 1 Xt w₀ := by
    have heq : Xt = fun w ↦
        ((v' (imTailCLM 1 w)).ofLp 0) • tangLift φ (imTailCLM 1 w) e11 +
        ((v' (imTailCLM 1 w)).ofLp 1) • tangLift φ (imTailCLM 1 w) e21 := by
      funext w
      dsimp only [Xt]
      conv_lhs => rw [eq_coord_e11_add_e21 (v' (imTailCLM 1 w))]
      rw [map_add, map_smul, map_smul]
    rw [heq]
    have hv'_w : ContDiffAt ℝ 1 (fun w ↦ v' (imTailCLM 1 w)) w₀ :=
      (hv'.contDiffAt (isOpen_ball.mem_nhds (by rwa [hw₀_im]))).comp w₀
        (imTailCLM 1).contDiff.contDiffAt
    have hc0 : ContDiffAt ℝ 1 (fun w ↦ (v' (imTailCLM 1 w)).ofLp 0) w₀ :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).restrictScalars ℝ).contDiff.contDiffAt.comp w₀
        hv'_w
    have hc1 : ContDiffAt ℝ 1 (fun w ↦ (v' (imTailCLM 1 w)).ofLp 1) w₀ :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).restrictScalars ℝ).contDiff.contDiffAt.comp w₀
        hv'_w
    have ht1 : ContDiffAt ℝ 1 (fun w ↦ tangLift φ (imTailCLM 1 w) e11) w₀ :=
      ((htang_an e11 q₀ hq₀).comp_of_eq ((imTailCLM 1).analyticAt w₀) hw₀_im).contDiffAt
    have ht2 : ContDiffAt ℝ 1 (fun w ↦ tangLift φ (imTailCLM 1 w) e21) w₀ :=
      ((htang_an e21 q₀ hq₀).comp_of_eq ((imTailCLM 1).analyticAt w₀) hw₀_im).contDiffAt
    exact (hc0.smul ht1).add (hc1.smul ht2)
  have hYt_cd : ContDiffAt ℝ 1 Yt w₀ := J.contDiff.contDiffAt.comp w₀ hXt_cd
  have hXt_d : DifferentiableAt ℝ Xt w₀ := hXt_cd.differentiableAt (by simp)
  have hYt_d : DifferentiableAt ℝ Yt w₀ := hYt_cd.differentiableAt (by simp)
  have hγM_cd : ContDiffOn ℝ 2 γ_M (ball 0 η) := by
    intro u hu
    have hq := hγ_ball u hu
    have hgl_an : AnalyticAt ℝ (graphLift φ) (γ u) :=
      ((liftZeroCLM 1).analyticAt (γ u)).sub
        ((Complex.ofRealCLM.analyticAt _).comp (hφ (γ u) (ball_subset_ball (by linarith) hq))
          |>.smul analyticAt_const)
    exact (hgl_an.contDiffAt.comp u (hγ.contDiffAt (isOpen_ball.mem_nhds hu))).contDiffWithinAt
  -- Match `D γ_M(X) = Xt ∘ γ_M` and `D γ_M(Y) = Yt ∘ γ_M` on `ball 0 η`.
  have hγMX : ∀ u ∈ ball (0 : Fin d → ℝ) η, fderiv ℝ γ_M u (X u) = Xt (γ_M u) := by
    intro u hu
    have hq := hγ_ball u hu
    have hgl_d : DifferentiableAt ℝ (graphLift φ) (γ u) :=
      (((liftZeroCLM 1).analyticAt (γ u)).sub
        ((Complex.ofRealCLM.analyticAt _).comp (hφ (γ u) (ball_subset_ball (by linarith) hq))
          |>.smul analyticAt_const)).differentiableAt
    have hγd : DifferentiableAt ℝ γ u :=
      (hγ.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
    have hcomp : HasFDerivAt γ_M ((fderiv ℝ (graphLift φ) (γ u)).comp (fderiv ℝ γ u)) u :=
      hgl_d.hasFDerivAt.comp u hγd.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
      hγX u hu, fderiv_graphLift_tangLift hφ hq]
    dsimp only [Xt, γ_M]
    rw [imTailCLM_graphLift]
  have hγMY : ∀ u ∈ ball (0 : Fin d → ℝ) η, fderiv ℝ γ_M u (Y u) = Yt (γ_M u) := by
    intro u hu
    have hq := hγ_ball u hu
    have hgl_d : DifferentiableAt ℝ (graphLift φ) (γ u) :=
      (((liftZeroCLM 1).analyticAt (γ u)).sub
        ((Complex.ofRealCLM.analyticAt _).comp (hφ (γ u) (ball_subset_ball (by linarith) hq))
          |>.smul analyticAt_const)).differentiableAt
    have hγd : DifferentiableAt ℝ γ u :=
      (hγ.contDiffAt (isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
    have hI : I • tangLift φ (γ u) (v' (γ u)) = tangLift φ (γ u) (I • v' (γ u)) :=
      (map_smul (tangLift φ (γ u)) I (v' (γ u))).symm
    have hcomp : HasFDerivAt γ_M ((fderiv ℝ (graphLift φ) (γ u)).comp (fderiv ℝ γ u)) u :=
      hgl_d.hasFDerivAt.comp u hγd.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
      hγY u hu, hI, fderiv_graphLift_tangLift hφ hq, ← hI]
    dsimp only [Yt, Xt, γ_M]
    rw [imTailCLM_graphLift]
  have hbr_M : fderiv ℝ γ_M u₀ (lieBracket X Y u₀) = lieBracket Xt Yt w₀ :=
    fderiv_map_lieBracket_eq (hγM_cd.contDiffAt (isOpen_ball.mem_nhds hu₀))
      ((hX.contDiffAt (isOpen_ball.mem_nhds hu₀)).differentiableAt (by simp))
      ((hY.contDiffAt (isOpen_ball.mem_nhds hu₀)).differentiableAt (by simp))
      hXt_d hYt_d
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu₀) hγMX)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu₀) hγMY)
  -- `[Xt, Yt](w₀)` is in `ker(cdiff r w₀)` by Cartan.
  have hXt_cd0 : ∀ᶠ w in 𝓝 w₀, cdiff r w (Xt w) = 0 :=
    Filter.eventually_of_mem (hU_open.mem_nhds hw₀_U) fun w hw ↦
      cdiff_graphDefFn_tangLift hφ hw (v' (imTailCLM 1 w))
  have hYt_cd0 : ∀ᶠ w in 𝓝 w₀, cdiff r w (Yt w) = 0 :=
    hXt_cd0.mono fun w hw ↦ by dsimp only [Yt]; rw [map_smul, hw, smul_zero]
  have hr2 : ContDiffAt ℝ 2 r w₀ := (hr_an w₀ hw₀_U).contDiffAt (n := 2)
  have hL_eq : ∀ w (a' b' : EuclideanSpace ℂ (Fin 2)),
      TauCeti.leviForm r w (tangLift φ (imTailCLM 1 w) a') (tangLift φ (imTailCLM 1 w) b') =
        redLevi φ (imTailCLM 1 w) a' b' := fun w a' b' ↦ by
    have hL : TauCeti.leviForm (graphDefFn φ) w =
        TauCeti.leviForm (graphDefFn φ) (liftZeroCLM 1 (imTailCLM 1 w)) := by
      conv_lhs => rw [eq_liftZero_add_re_single_zero w]
      exact leviForm_graphDefFn_add_real_single_zero _ _
    dsimp only [r]; rw [hL, redLevi_apply]
  have hbr_cd0 : cdiff r w₀ (lieBracket Xt Yt w₀) = 0 :=
    cdiff_lieBracket_eq_zero_of_im_zero hr2 hXt_d hYt_d hXt_cd0 hYt_cd0 (by
      dsimp only [Yt, Xt]
      rw [map_smul, smul_eq_mul, hL_eq, hw₀_im,
        hv'_ker q₀ hq₀ (hγ_det u₀ hu₀) (v' q₀), mul_zero, Complex.zero_im])
  have hbr_tang : lieBracket Xt Yt w₀ = tangLift φ q₀ (euclideanTail (lieBracket Xt Yt w₀)) := by
    have := eq_tangLift_of_cdiff_eq_zero hφ hw₀_U hbr_cd0
    rwa [hw₀_im] at this
  have hsymm_red : ∀ q ∈ ball (0 : ℝ × EuclideanSpace ℂ (Fin 2)) (ρ / 2),
      ∀ a' b' : EuclideanSpace ℂ (Fin 2), redLevi φ q a' b' = conj (redLevi φ q b' a') :=
    fun q hq a' b' ↦ by
      have hr2q : ContDiffAt ℝ 2 r (liftZeroCLM 1 q) :=
        (hr_an (liftZeroCLM 1 q)
          (by change imTailCLM 1 (liftZeroCLM 1 q) ∈ ball 0 (ρ / 2)
              rw [imTailCLM_liftZeroCLM]; exact hq)).contDiffAt (n := 2)
      have hsym := hr2q.isSymmSndFDerivAt (by simp)
      set A := tangLift φ q a'
      set B := tangLift φ q b'
      apply Complex.ext
      · rw [redLevi_apply, redLevi_apply, Complex.conj_re,
          TauCeti.re_leviForm_apply, TauCeti.re_leviForm_apply, hsym A B, hsym (I • A) (I • B)]
      · rw [redLevi_apply, redLevi_apply, Complex.conj_im,
          TauCeti.im_leviForm_apply, TauCeti.im_leviForm_apply, hsym A (I • B), hsym (I • A) B]
        ring
  -- Apply `d Ω_r = 0` with `Z w = tangLift φ (imTailCLM 1 w) w'` for every `w' ∈ ℂ²`.
  have hbr_ker : ∀ w' : EuclideanSpace ℂ (Fin 2),
      redLevi φ q₀ (euclideanTail (lieBracket Xt Yt w₀)) w' = 0 := by
    have hd2r : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ r)) w₀ :=
      ((((hr_an w₀ hw₀_U).contDiffAt (n := 3)).fderiv_right (m := 2) le_rfl).fderiv_right
        (m := 1) le_rfl).differentiableAt (by simp)
    have hγM_d : DifferentiableAt ℝ γ_M u₀ :=
      (hγM_cd.contDiffAt (isOpen_ball.mem_nhds hu₀)).differentiableAt (by simp)
    have hΩ_diff : ∀ {A B : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3)},
        DifferentiableAt ℝ A w₀ → DifferentiableAt ℝ B w₀ →
        DifferentiableAt ℝ (fun w ↦ leviTwoForm r w (A w) (B w)) w₀ := fun {A B} hA hB ↦
      ((hd2r.clm_apply (J.differentiableAt.comp w₀ hA)).clm_apply hB).sub
        ((hd2r.clm_apply hA).clm_apply (J.differentiableAt.comp w₀ hB))
    have him_all : ∀ w' : EuclideanSpace ℂ (Fin 2),
        (redLevi φ q₀ (euclideanTail (lieBracket Xt Yt w₀)) w').im = 0 := by
      intro w'
      let Z : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3) :=
        fun w ↦ tangLift φ (imTailCLM 1 w) w'
      have hZ_cd : ContDiffAt ℝ 1 Z w₀ :=
        ((htang_an w' q₀ hq₀).comp_of_eq ((imTailCLM 1).analyticAt w₀) hw₀_im).contDiffAt
      have hZ_d : DifferentiableAt ℝ Z w₀ := hZ_cd.differentiableAt (by simp)
      have hZ_cd0 : ∀ᶠ w in 𝓝 w₀, cdiff r w (Z w) = 0 :=
        Filter.eventually_of_mem (hU_open.mem_nhds hw₀_U) fun w hw ↦
          cdiff_graphDefFn_tangLift hφ hw w'
      have hex := exterior_deriv_leviTwoForm ((hr_an w₀ hw₀_U).contDiffAt (n := 3))
        hXt_d hYt_d hZ_d
      -- Term 1: `Z(Ω(Xt, Yt))(w₀) = 0` because `w ↦ Ω(Xt w, Yt w)` has a local min at `w₀`!
      have hT1 : fderiv ℝ (fun w ↦ leviTwoForm r w (Xt w) (Yt w)) w₀ (Z w₀) = 0 := by
        have hmin : IsLocalMin (fun w ↦ leviTwoForm r w (Xt w) (Yt w)) w₀ := by
          filter_upwards [hU_open.mem_nhds hw₀_U] with w hw
          dsimp only [Yt, Xt]
          rw [leviTwoForm_I_right, leviTwoForm_I_right, hL_eq, hL_eq, hw₀_im,
            hv'_ker q₀ hq₀ (hγ_det u₀ hu₀) (v' q₀), Complex.zero_re, mul_zero]
          exact mul_nonneg (by norm_num) (hφ_levi _ hw _)
        rw [hmin.fderiv_eq_zero]; simp
      -- Term 2: `Xt(Ω(Yt, Z))(w₀) = 0` because `Ω(Yt, Z)` vanishes along `γ_M`!
      have hT2 : fderiv ℝ (fun w ↦ leviTwoForm r w (Yt w) (Z w)) w₀ (Xt w₀) = 0 := by
        let g : EuclideanSpace ℂ (Fin 3) → ℝ := fun w ↦ leviTwoForm r w (Yt w) (Z w)
        have hcomp : fderiv ℝ (g ∘ γ_M) u₀ (X u₀) = fderiv ℝ g w₀ (Xt w₀) := by
          rw [((hΩ_diff hYt_d hZ_d).hasFDerivAt.comp u₀ hγM_d.hasFDerivAt).fderiv,
            ContinuousLinearMap.comp_apply, hγMX u₀ hu₀]
        rw [← hcomp]
        have hzero : (g ∘ γ_M) =ᶠ[𝓝 u₀] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds hu₀] with u hu
          change leviTwoForm r (γ_M u) (Yt (γ_M u)) (Z (γ_M u)) = 0
          have himu : imTailCLM 1 (γ_M u) = γ u := imTailCLM_graphLift φ (γ u)
          rw [leviTwoForm_eq_four_im_leviForm]
          dsimp only [Yt, Xt, Z]
          rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hL_eq, himu,
            hv'_ker (γ u) (hγ_ball u hu) (hγ_det u hu) w', mul_zero, Complex.zero_im, mul_zero]
        rw [hzero.fderiv_eq, fderiv_const_apply]; simp
      -- Term 3: `Yt(Ω(Z, Xt))(w₀) = 0` because `Ω(Z, Xt)` vanishes along `γ_M`!
      have hT3 : fderiv ℝ (fun w ↦ leviTwoForm r w (Z w) (Xt w)) w₀ (Yt w₀) = 0 := by
        let g : EuclideanSpace ℂ (Fin 3) → ℝ := fun w ↦ leviTwoForm r w (Z w) (Xt w)
        have hcomp : fderiv ℝ (g ∘ γ_M) u₀ (Y u₀) = fderiv ℝ g w₀ (Yt w₀) := by
          rw [((hΩ_diff hZ_d hXt_d).hasFDerivAt.comp u₀ hγM_d.hasFDerivAt).fderiv,
            ContinuousLinearMap.comp_apply, hγMY u₀ hu₀]
        rw [← hcomp]
        have hzero : (g ∘ γ_M) =ᶠ[𝓝 u₀] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds hu₀] with u hu
          change leviTwoForm r (γ_M u) (Z (γ_M u)) (Xt (γ_M u)) = 0
          have himu : imTailCLM 1 (γ_M u) = γ u := imTailCLM_graphLift φ (γ u)
          rw [leviTwoForm_eq_four_im_leviForm]
          dsimp only [Xt, Z]
          rw [hL_eq, himu, hsymm_red (γ u) (hγ_ball u hu),
            hv'_ker (γ u) (hγ_ball u hu) (hγ_det u hu) w', map_zero, Complex.zero_im, mul_zero]
        rw [hzero.fderiv_eq, fderiv_const_apply]; simp
      -- Terms 5 & 6: `[Yt, Z](w₀)` and `[Z, Xt](w₀)` lie in `ker(cdiff r w₀)`, killed by `v'`.
      have hT5 : leviTwoForm r w₀ (lieBracket Yt Z w₀) (Xt w₀) = 0 := by
        have hcd5 : cdiff r w₀ (lieBracket Yt Z w₀) = 0 :=
          cdiff_lieBracket_eq_zero_of_im_zero hr2 hYt_d hZ_d hYt_cd0 hZ_cd0 (by
            dsimp only [Yt, Xt, Z]
            rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hL_eq, hw₀_im,
              hv'_ker q₀ hq₀ (hγ_det u₀ hu₀) w', mul_zero, Complex.zero_im])
        have ht5 := eq_tangLift_of_cdiff_eq_zero hφ hw₀_U hcd5
        rw [leviTwoForm_eq_four_im_leviForm, ht5]
        dsimp only [Xt]
        rw [hL_eq, hw₀_im, hsymm_red q₀ hq₀,
          hv'_ker q₀ hq₀ (hγ_det u₀ hu₀), map_zero, Complex.zero_im, mul_zero]
      have hT6 : leviTwoForm r w₀ (lieBracket Z Xt w₀) (Yt w₀) = 0 := by
        have hcd6 : cdiff r w₀ (lieBracket Z Xt w₀) = 0 :=
          cdiff_lieBracket_eq_zero_of_im_zero hr2 hZ_d hXt_d hZ_cd0 hXt_cd0 (by
            dsimp only [Xt, Z]
            rw [hL_eq, hw₀_im, hsymm_red q₀ hq₀,
              hv'_ker q₀ hq₀ (hγ_det u₀ hu₀) w', map_zero, Complex.zero_im])
        have ht6 := eq_tangLift_of_cdiff_eq_zero hφ hw₀_U hcd6
        rw [leviTwoForm_eq_four_im_leviForm, ht6]
        dsimp only [Yt, Xt]
        rw [map_smul, smul_eq_mul, hL_eq, hw₀_im, hsymm_red q₀ hq₀,
          hv'_ker q₀ hq₀ (hγ_det u₀ hu₀), map_zero, mul_zero, Complex.zero_im, mul_zero]
      rw [hT1, hT2, hT3, hT5, hT6] at hex
      have hT4 : leviTwoForm r w₀ (lieBracket Xt Yt w₀) (Z w₀) = 0 := by linarith
      rw [leviTwoForm_eq_four_im_leviForm, hbr_tang] at hT4
      dsimp only [Z] at hT4
      rw [← hw₀_im, hL_eq, hw₀_im] at hT4
      linarith
    intro w'
    apply Complex.ext
    · have := him_all (I • w')
      rw [redLevi_apply, map_smul, map_smul, smul_eq_mul, Complex.mul_im,
        Complex.I_re, Complex.I_im, ← redLevi_apply] at this
      rw [Complex.zero_re]; linarith
    · rw [Complex.zero_im]; exact him_all w'
  -- Since `leviTrace φ q₀ > 0`, `ker(redLevi φ q₀)` is `1`-dimensional over `ℂ`, spanned by `v'`.
  set u' := euclideanTail (lieBracket Xt Yt w₀)
  have hex_c : ∃ c : ℂ, u' = c • v' q₀ := by
    set h00 := (redLevi φ q₀ e11 e11).re
    set h11 := (redLevi φ q₀ e21 e21).re
    set h01 := redLevi φ q₀ e11 e21
    have hdiag : ∀ w' : EuclideanSpace ℂ (Fin 2),
        redLevi φ q₀ w' w' = ((redLevi φ q₀ w' w').re : ℂ) := fun w' ↦ by
      have hs := hsymm_red q₀ hq₀ w' w'
      have him : (redLevi φ q₀ w' w').im = 0 := by
        have := congrArg Complex.im hs
        simp only [Complex.conj_im] at this
        linarith
      exact Complex.ext rfl (by rw [him, Complex.ofReal_im])
    have hrow : ∀ a' : EuclideanSpace ℂ (Fin 2), (∀ w', redLevi φ q₀ a' w' = 0) →
        (h00 : ℂ) * conj (a'.ofLp 0) + conj h01 * conj (a'.ofLp 1) = 0 ∧
        h01 * conj (a'.ofLp 0) + (h11 : ℂ) * conj (a'.ofLp 1) = 0 := fun a' ha' ↦ by
      have h10c : redLevi φ q₀ e21 e11 = conj h01 := hsymm_red q₀ hq₀ e21 e11
      set c0 : ℂ := a'.ofLp 0
      set c1 : ℂ := a'.ofLp 1
      have ha_split : a' = c0 • e11 + c1 • e21 := eq_coord_e11_add_e21 a'
      constructor
      · have h := ha' e11
        rw [redLevi_apply, ha_split, map_add, map_smul, map_smul, map_add,
          LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, ← redLevi_apply, ← redLevi_apply, smul_eq_mul, smul_eq_mul,
          hdiag e11, h10c] at h
        linear_combination h
      · have h := ha' e21
        rw [redLevi_apply, ha_split, map_add, map_smul, map_smul, map_add,
          LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, ← redLevi_apply, ← redLevi_apply, smul_eq_mul, smul_eq_mul,
          hdiag e21] at h
        linear_combination h
    obtain ⟨hv0, hv1⟩ := hrow (v' q₀) (hv'_ker q₀ hq₀ (hγ_det u₀ hu₀))
    obtain ⟨hu0', hu1'⟩ := hrow u' hbr_ker
    have htr : 0 < h00 + h11 := by simpa [leviTrace_eq, h00, h11] using htr0
    have hcases : h00 ≠ 0 ∨ h11 ≠ 0 := by
      by_contra h; push Not at h; linarith
    have hcross : u'.ofLp 0 * (v' q₀).ofLp 1 = u'.ofLp 1 * (v' q₀).ofLp 0 := by
      have hconj : conj (u'.ofLp 0 * (v' q₀).ofLp 1 - u'.ofLp 1 * (v' q₀).ofLp 0) = 0 := by
        rw [map_sub, map_mul, map_mul]
        rcases hcases with hh00 | hh11
        · have hne : (h00 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh00
          have hm : (h00 : ℂ) * (conj (u'.ofLp 0) * conj ((v' q₀).ofLp 1) -
              conj (u'.ofLp 1) * conj ((v' q₀).ofLp 0)) = 0 := by
            linear_combination conj ((v' q₀).ofLp 1) * hu0' - conj (u'.ofLp 1) * hv0
          exact (mul_eq_zero.mp hm).resolve_left hne
        · have hne : (h11 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh11
          have hm : (h11 : ℂ) * (conj (u'.ofLp 0) * conj ((v' q₀).ofLp 1) -
              conj (u'.ofLp 1) * conj ((v' q₀).ofLp 0)) = 0 := by
            linear_combination conj (u'.ofLp 0) * hv1 - conj ((v' q₀).ofLp 0) * hu1'
          exact (mul_eq_zero.mp hm).resolve_left hne
      exact sub_eq_zero.mp (by simpa using congrArg conj hconj)
    by_cases hv0_ne : (v' q₀).ofLp 0 ≠ 0
    · refine ⟨u'.ofLp 0 / (v' q₀).ofLp 0, ?_⟩
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ hv0_ne]
      · simp only [PiLp.smul_apply, smul_eq_mul]
        change u'.ofLp 1 = (u'.ofLp 0 / (v' q₀).ofLp 0) * (v' q₀).ofLp 1
        field_simp [hv0_ne]; linear_combination -hcross
    · push Not at hv0_ne
      have hv1_ne : (v' q₀).ofLp 1 ≠ 0 := fun h1 ↦ hv'0 (by
        ext i; fin_cases i <;> assumption)
      refine ⟨u'.ofLp 1 / (v' q₀).ofLp 1, ?_⟩
      ext i; fin_cases i
      · simp only [PiLp.smul_apply, smul_eq_mul]
        change u'.ofLp 0 = (u'.ofLp 1 / (v' q₀).ofLp 1) * (v' q₀).ofLp 0
        rw [hv0_ne, mul_zero] at hcross
        have hu00 : u'.ofLp 0 = 0 := (mul_eq_zero.mp hcross).resolve_right hv1_ne
        simp [hu00, hv0_ne]
      · simp [div_mul_cancel₀ _ hv1_ne]
  obtain ⟨c, hc⟩ := hex_c
  refine ⟨c.re, c.im, ?_⟩
  apply hinj
  have h1 : fderiv ℝ γ u₀ (lieBracket X Y u₀) =
      imTailCLM 1 (fderiv ℝ γ_M u₀ (lieBracket X Y u₀)) := by
    have hcomp : imTailCLM 1 ∘ γ_M = γ := funext fun u ↦ imTailCLM_graphLift φ (γ u)
    have hγM_d : DifferentiableAt ℝ γ_M u₀ :=
      (hγM_cd.contDiffAt (isOpen_ball.mem_nhds hu₀)).differentiableAt (by simp)
    have hd := ((imTailCLM 1).hasFDerivAt.comp u₀ hγM_d.hasFDerivAt).fderiv
    rw [hcomp] at hd
    rw [hd, ContinuousLinearMap.comp_apply]
  have hreim : c • tangLift φ q₀ (v' q₀) =
      c.re • tangLift φ q₀ (v' q₀) + c.im • (I • tangLift φ q₀ (v' q₀)) := by
    calc c • tangLift φ q₀ (v' q₀)
        = ((c.re : ℂ) + (c.im : ℂ) * I) • tangLift φ q₀ (v' q₀) := by rw [Complex.re_add_im]
      _ = (c.re : ℂ) • tangLift φ q₀ (v' q₀) + (c.im : ℂ) • (I • tangLift φ q₀ (v' q₀)) := by
          rw [add_smul, smul_smul]
      _ = c.re • tangLift φ q₀ (v' q₀) + c.im • (I • tangLift φ q₀ (v' q₀)) := rfl
  rw [h1, hbr_M, hbr_tang, hc, map_smul, hreim,
    (imTailCLM 1).map_add, (imTailCLM 1).map_smul, (imTailCLM 1).map_smul,
    (fderiv ℝ γ u₀).map_add, (fderiv ℝ γ u₀).map_smul, (fderiv ℝ γ u₀).map_smul,
    hγX u₀ hu₀, hγY u₀ hu₀]

end Rank1Involutivity

end Complex
