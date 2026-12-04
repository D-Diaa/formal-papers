/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.CRHypersurface.SegreLevi

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Normalization and Slope Relations for Affine-Linear Complexified Graphing Functions

This module establishes the first half of the projective rigidity theorem for hyperplane Segre
families in positive CR dimension (`1 ≤ n`):

1. **Complex-linear normalization** (`exists_normalized_affineLinearZ`): at `0 ∈ Γ_{n, Θ}(U₀)`,
   any complex-analytic graphing function `Θ(Z, t̲) = b₀(t̲) + ∑ j, b_j(t̲) Z_j` can be normalized
   by a complex-linear shear and unit-modulus normal scaling so that `b₁₀ 0 = 0`, `∀ j, b₁ j 0 = 0`,
   and `fderiv ℂ b₁₀ 0 (Pi.single (Fin.last n) 1) = 1`.
2. **Fundamental slope relation** (`exists_affineLinearZ_slope_relation`): inverting the dual
   coefficient map `(uz, uw) ↦ (b₁(uz, uw), b₁₀(uz, uw))` via Segre–Levi nondegeneracy and
   differentiating along directions orthogonal to `Mᵀ Z` yields the holomorphic relation
   `W * B k (Z, W) = B₀ (Z, W) * (d_vec k * W + (M_matᵀ.mulVec Z) k)` near `0`.

## Main definitions

* `PaperLib.Geometry.Complex.CRHypersurface.snocLinearEquivComplex`: the continuous `ℂ`-linear
  equivalence `((Fin n → ℂ) × ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ)` given by `Fin.snoc`.

## Main results

* `PaperLib.Geometry.Complex.CRHypersurface.exists_normalized_affineLinearZ`: complex-linear
  normalization at `0` of an affine-in-`Z` complexified graphing function.
* `PaperLib.Geometry.Complex.CRHypersurface.exists_affineLinearZ_slope_relation`: invertibility of
  the tangential Segre–Levi block and the local slope relation for `W * B k (Z, W)`.

## References

* É. Cartan, *Sur la géométrie pseudo-conforme des hypersurfaces de l'espace de deux variables
  complexes*, Ann. Mat. Pura Appl. (4) 11 (1932), 17–90.
* S. S. Chern and J. K. Moser, *Real hypersurfaces in complex manifolds*, Acta Math. 133 (1974),
  219–271.
-/

public section

open Complex Filter Function Matrix Metric Set Topology

namespace PaperLib.Geometry.Complex.CRHypersurface

/-- Continuous `ℂ`-linear equivalence `((Fin n → ℂ) × ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ)` via
`Fin.snoc`. -/
noncomputable def snocLinearEquivComplex (n : ℕ) :
    ((Fin n → ℂ) × ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      map_add' := fun p q ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
      map_smul' := fun c p ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
      invFun := fun z ↦ (fun j ↦ z (Fin.castSucc j), z (Fin.last n))
      left_inv := fun p ↦ Prod.ext (funext fun _ ↦ by simp) (by simp)
      right_inv := fun z ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i }

/-- Evaluation of `snocLinearEquivComplex` on `Fin.castSucc j`. -/
@[simp]
theorem snocLinearEquivComplex_apply_castSucc (n : ℕ) (p : (Fin n → ℂ) × ℂ) (j : Fin n) :
    snocLinearEquivComplex n p (Fin.castSucc j) = p.1 j := by
  simp [snocLinearEquivComplex]

/-- Evaluation of `snocLinearEquivComplex` on `Fin.last n`. -/
@[simp]
theorem snocLinearEquivComplex_apply_last (n : ℕ) (p : (Fin n → ℂ) × ℂ) :
    snocLinearEquivComplex n p (Fin.last n) = p.2 := by
  simp [snocLinearEquivComplex]

section AffineLinearGraphing

private lemma norm_star_prod_cn {n : ℕ} (p : (Fin n → ℂ) × ℂ) : ‖star p‖ = ‖p‖ := by
  rw [Prod.norm_def, Prod.norm_def, Prod.fst_star, Prod.snd_star, norm_star, norm_star]

/-- Continuity at a point of a finite sum of functions. -/
theorem continuousAt_finset_sum_aux {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} {x₀ : α}
    (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr (Eventually.of_forall fun x ↦ by simp [Finset.sum_insert ha])

/-- Continuity of a finite sum of continuous functions. -/
theorem continuous_finset_sum_aux {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    continuousAt_finset_sum_aux s fun i hi ↦ (hf i hi).continuousAt

/-- Complex-analyticity at `0` of `star ∘ g ∘ star` on `(Fin n → ℂ) × ℂ`. -/
theorem analyticAt_star_comp_star_cn {n : ℕ} {g : (Fin n → ℂ) × ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (star ∘ g ∘ star) 0 := by
  let conjProd : ((Fin n → ℂ) × ℂ) →L[ℝ] ((Fin n → ℂ) × ℂ) :=
    ((ContinuousLinearEquiv.piCongrRight fun _ : Fin n ↦ Complex.conjCLE).prodCongr
      Complex.conjCLE).toContinuousLinearMap
  obtain ⟨U, hU_nhds, hgU⟩ := hg.exists_mem_nhds_analyticOnNhd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hdiff : DifferentiableOn ℂ (star ∘ g ∘ star) (ball 0 r) := by
    intro x hx
    have hst : star x ∈ ball (0 : (Fin n → ℂ) × ℂ) r := by
      rw [mem_ball_zero_iff] at hx ⊢
      rwa [norm_star_prod_cn]
    let S := fderiv ℂ g (star x)
    let L : ((Fin n → ℂ) × ℂ) →L[ℂ] ℂ :=
      LinearMap.mkContinuous
        { toFun := fun v ↦ star (S (star v))
          map_add' := fun u v ↦ by rw [star_add, map_add, star_add]
          map_smul' := fun c v ↦ by
            have hcs : star (c • v) = star c • star v :=
              Prod.ext (funext fun j ↦ star_mul' c (v.1 j)) (star_mul' c v.2)
            rw [hcs, map_smul, smul_eq_mul, star_mul', star_star]; rfl }
        ‖S‖ fun v ↦ by
          change ‖star (S (star v))‖ ≤ ‖S‖ * ‖v‖
          rw [norm_star, ← norm_star_prod_cn v]
          exact S.le_opNorm (star v)
    have hdR : HasFDerivAt (fun y ↦ Complex.conjCLE (g (conjProd y)))
        (Complex.conjCLE.toContinuousLinearMap.comp ((S.restrictScalars ℝ).comp conjProd)) x :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
        (((hgU (star x) (hball hst)).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x
          conjProd.hasFDerivAt)
    have hdR' : HasFDerivAt (star ∘ g ∘ star) (L.restrictScalars ℝ) x :=
      (hdR.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ rfl)
    have hd : HasFDerivAt (star ∘ g ∘ star) L x := by
      rw [hasFDerivAt_iff_isLittleO] at hdR' ⊢
      exact hdR'
    exact hd.differentiableAt.differentiableWithinAt
  exact _root_.DifferentiableOn.analyticAt_of_finiteDimensional hdiff (Metric.ball_mem_nhds 0 hr)

/-- Complex-analyticity at `0` of `star ∘ g ∘ star` for `g : ℂ → ℂ`. -/
theorem analyticAt_star_comp_star_one {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (star ∘ g ∘ star) 0 := by
  have h1 : AnalyticAt ℂ (fun p : (Fin 0 → ℂ) × ℂ ↦ g p.2) 0 :=
    hg.comp_of_eq analyticAt_snd rfl
  have h2 := analyticAt_star_comp_star_cn h1
  exact h2.comp_of_eq ((analyticAt_const (v := (0 : Fin 0 → ℂ))).prod analyticAt_id) rfl

private lemma hasDerivAt_star_comp_star_zero {f : ℂ → ℂ} {a : ℂ} (hf : HasDerivAt f a 0) :
    HasDerivAt (star ∘ f ∘ star) (star a) 0 := by
  have h0 : Complex.conjCLE 0 = 0 := map_zero _
  have hmid : HasFDerivAt f (((ContinuousLinearMap.id ℂ ℂ).smulRight a).restrictScalars ℝ)
      (Complex.conjCLE 0) := by
    rw [h0]; exact hf.hasFDerivAt.restrictScalars ℝ
  have hdR := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp 0
    (hmid.comp 0 Complex.conjCLE.toContinuousLinearMap.hasFDerivAt)
  have hdR' : HasFDerivAt (star ∘ f ∘ star)
      (((ContinuousLinearMap.id ℂ ℂ).smulRight (star a)).restrictScalars ℝ) 0 :=
    (hdR.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
      (ContinuousLinearMap.ext fun z ↦ by dsimp [Complex.conjCLE]; simp)
  have hdC : HasFDerivAt (star ∘ f ∘ star) ((ContinuousLinearMap.id ℂ ℂ).smulRight (star a)) 0 := by
    rw [hasFDerivAt_iff_isLittleO] at hdR' ⊢
    exact hdR'
  simpa using hdC.hasDerivAt

/-- Linear normalization of an affine-in-`Z` graphing function at `0`: after a complex-linear
automorphism `(Z, W) ↦ (Z, c₀ * (W - ∑ j, b j 0 * Z j))`, we obtain `b'₀ 0 = 0`, `∀ j, b' j 0 = 0`,
and `fderiv ℂ b'₀ 0 (Pi.single (Fin.last n) 1) = 1`, while preserving openness,
`IsRealGraphingFunCn1At`,
`IsLeviNondegenerateCn1At`, and local pseudosphericity at `0`. -/
theorem exists_normalized_affineLinearZ {n : ℕ}
    {U₀ : Set ((Fin n → ℂ) × ℂ)} {Θ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {b₀ : (Fin (n + 1) → ℂ) → ℂ} {b : Fin n → (Fin (n + 1) → ℂ) → ℂ}
    (hU₀ : IsOpen U₀) (h0 : (0 : (Fin n → ℂ) × ℂ) ∈ TauCeti.graphedHypersurfaceTBar n Θ U₀)
    (hb₀ : AnalyticAt ℂ b₀ 0) (hb : ∀ j : Fin n, AnalyticAt ℂ (b j) 0)
    (hΘ_eq : ∀ x, Θ x = b₀ x.2 + ∑ j : Fin n, b j x.2 * x.1 j)
    (hreal : TauCeti.IsRealGraphingFunCn1At n Θ 0)
    (hlevi : TauCeti.IsLeviNondegenerateCn1At n Θ 0) :
    ∃ (U₁ : Set ((Fin n → ℂ) × ℂ)) (Θ₁ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ)
      (b₁₀ : (Fin (n + 1) → ℂ) → ℂ) (b₁ : Fin n → (Fin (n + 1) → ℂ) → ℂ),
      IsOpen U₁ ∧ (0 : (Fin n → ℂ) × ℂ) ∈ TauCeti.graphedHypersurfaceTBar n Θ₁ U₁ ∧
      AnalyticAt ℂ b₁₀ 0 ∧ (∀ j : Fin n, AnalyticAt ℂ (b₁ j) 0) ∧
      (∀ x, Θ₁ x = b₁₀ x.2 + ∑ j : Fin n, b₁ j x.2 * x.1 j) ∧
      b₁₀ 0 = 0 ∧ (∀ j : Fin n, b₁ j 0 = 0) ∧
      fderiv ℂ b₁₀ 0 (Pi.single (Fin.last n) 1) = 1 ∧
      TauCeti.IsRealGraphingFunCn1At n Θ₁ 0 ∧
      TauCeti.IsLeviNondegenerateCn1At n Θ₁ 0 ∧
      (TauCeti.IsSomePseudoSphericalAt n (TauCeti.graphedHypersurfaceTBar n Θ₁ U₁) 0 →
        TauCeti.IsSomePseudoSphericalAt n (TauCeti.graphedHypersurfaceTBar n Θ U₀) 0) := by
  have hΘ0 : Θ 0 = 0 := by
    have hp := (TauCeti.mem_graphedHypersurfaceTBar_iff.mp h0).2
    rwa [TauCeti.conjTBar_zero, eq_comm] at hp
  have hb₀0 : b₀ 0 = 0 := by simpa [hΘ_eq] using hΘ0
  have hΘ_an : AnalyticAt ℂ Θ 0 := by
    rw [funext hΘ_eq]
    refine (hb₀.comp_of_eq analyticAt_snd rfl).add
      (Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
        ((hb j).comp_of_eq analyticAt_snd rfl).mul ?_)
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).analyticAt 0).comp_of_eq
      analyticAt_fst rfl
  have hu_norm : ‖TauCeti.partialDerivTBarCn1 (Fin.last n) Θ 0‖ = 1 := by
    simpa [TauCeti.conjTBar_zero] using
      TauCeti.norm_partialDerivTBarCn1_last_eq_one h0
        (by simpa [TauCeti.conjTBar_zero] using hΘ_an)
        (by simpa [TauCeti.conjTBar_zero] using hreal)
  set u : ℂ := fderiv ℂ b₀ 0 (Pi.single (Fin.last n) 1)
  have hu_eq : TauCeti.partialDerivTBarCn1 (Fin.last n) Θ 0 = u := by
    have hd_b₀ : HasFDerivAt (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ b₀ x.2)
        ((fderiv ℂ b₀ 0).comp (ContinuousLinearMap.snd ℂ _ _)) 0 :=
      hb₀.differentiableAt.hasFDerivAt.comp 0 hasFDerivAt_snd
    have hd_sum : HasFDerivAt
        (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ ∑ j : Fin n, b j x.2 * x.1 j)
        (∑ j : Fin n, b j 0 • ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).comp
          (ContinuousLinearMap.fst ℂ _ _))) 0 := by
      have h1 := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
        ((hb j).differentiableAt.hasFDerivAt.comp (0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ))
          hasFDerivAt_snd).mul
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).comp
            (ContinuousLinearMap.fst ℂ _ _)).hasFDerivAt (x := 0))
      refine (h1.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [smul_eq_mul, mul_comm]
    have hd_Θ := (hd_b₀.add hd_sum).congr_of_eventuallyEq (Eventually.of_forall hΘ_eq)
    rw [TauCeti.partialDerivTBarCn1_def, TauCeti.dirDeriv_of_hasFDerivAt hd_Θ]
    simp [TauCeti.dirTBarCn1_def, u]
  have hu_unit : u * star u = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hu_eq, hu_norm]
    norm_num
  let c₀ : ℂ := @ite _ (u = 1) (Classical.propDecidable _) 1 (Complex.I * (1 - star u))
  have hc₀_ne : c₀ ≠ 0 := by
    dsimp [c₀]; split_ifs with h1
    · exact one_ne_zero
    · refine mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr fun hst ↦ h1 ?_)
      simpa using congr_arg star hst.symm
  have hc₀_mul : c₀ * u = star c₀ := by
    dsimp only [c₀]; split_ifs with h1
    · rw [h1]; simp
    · rw [mul_assoc, sub_mul, one_mul, mul_comm (star u) u, hu_unit, star_mul', star_sub,
        star_one, star_star, Complex.star_def, Complex.conj_I]
      ring
  let A : ((Fin n → ℂ) × ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p ↦ (p.1, c₀ * (p.2 - ∑ j : Fin n, b j 0 * p.1 j))
        map_add' := fun p q ↦ Prod.ext rfl (by
          simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]
          have hs : (∑ j : Fin n, b j 0 * (p.1 j + q.1 j)) =
              (∑ j : Fin n, b j 0 * p.1 j) + ∑ j : Fin n, b j 0 * q.1 j := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hs]; ring)
        map_smul' := fun r p ↦ Prod.ext rfl (by
          simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have hs : (∑ j : Fin n, b j 0 * (r * p.1 j)) = r * ∑ j : Fin n, b j 0 * p.1 j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hs]; ring)
        invFun := fun q ↦ (q.1, c₀⁻¹ * q.2 + ∑ j : Fin n, b j 0 * q.1 j)
        left_inv := fun p ↦ Prod.ext rfl (by field_simp [hc₀_ne]; ring)
        right_inv := fun q ↦ Prod.ext rfl (by field_simp [hc₀_ne]; ring) }
  let L_ut : (Fin (n + 1) → ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun ut ↦ Fin.snoc (fun j ↦ ut (Fin.castSucc j))
          (star c₀⁻¹ * ut (Fin.last n) + ∑ j : Fin n, star (b j 0) * ut (Fin.castSucc j))
        map_add' := fun x y ↦ funext fun μ ↦ Fin.lastCases
          (by
            simp only [Pi.add_apply, Fin.snoc_last]
            have hs : (∑ j : Fin n, star (b j 0) * (x (Fin.castSucc j) + y (Fin.castSucc j))) =
                (∑ j : Fin n, star (b j 0) * x (Fin.castSucc j)) +
                  ∑ j : Fin n, star (b j 0) * y (Fin.castSucc j) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hs]; ring)
          (fun _ ↦ by simp) μ
        map_smul' := fun r x ↦ funext fun μ ↦ Fin.lastCases
          (by
            simp only [Pi.smul_apply, Fin.snoc_last, smul_eq_mul, RingHom.id_apply]
            have hs : (∑ j : Fin n, star (b j 0) * (r * x (Fin.castSucc j))) =
                r * ∑ j : Fin n, star (b j 0) * x (Fin.castSucc j) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hs]; ring)
          (fun _ ↦ by simp) μ
        invFun := fun vt ↦ Fin.snoc (fun j ↦ vt (Fin.castSucc j))
          (star c₀ * (vt (Fin.last n) - ∑ j : Fin n, star (b j 0) * vt (Fin.castSucc j)))
        left_inv := fun ut ↦ funext fun μ ↦ Fin.lastCases
          (by
            have hsc : star c₀ ≠ 0 := star_ne_zero.mpr hc₀_ne
            simp only [Fin.snoc_last, Fin.snoc_castSucc, star_inv₀]
            field_simp [hsc]; ring)
          (fun _ ↦ by simp) μ
        right_inv := fun vt ↦ funext fun μ ↦ Fin.lastCases
          (by
            have hsc : star c₀ ≠ 0 := star_ne_zero.mpr hc₀_ne
            simp only [Fin.snoc_last, Fin.snoc_castSucc, star_inv₀]
            field_simp [hsc]; ring)
          (fun _ ↦ by simp) μ }
  let U₁ : Set ((Fin n → ℂ) × ℂ) := A.symm ⁻¹' U₀
  let b₁₀ : (Fin (n + 1) → ℂ) → ℂ := fun ut ↦ c₀ * b₀ (L_ut ut)
  let b₁ : Fin n → (Fin (n + 1) → ℂ) → ℂ := fun j ut ↦ c₀ * (b j (L_ut ut) - b j 0)
  let Θ₁ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ :=
    fun x ↦ b₁₀ x.2 + ∑ j : Fin n, b₁ j x.2 * x.1 j
  have hΘ₁_alt : ∀ x, Θ₁ x = c₀ * (Θ (x.1, L_ut x.2) - ∑ j : Fin n, b j 0 * x.1 j) := fun x ↦ by
    dsimp [Θ₁, b₁₀, b₁]
    rw [hΘ_eq]
    have hs : (∑ j : Fin n, c₀ * (b j (L_ut x.2) - b j 0) * x.1 j) =
        c₀ * (∑ j : Fin n, b j (L_ut x.2) * x.1 j) - c₀ * ∑ j : Fin n, b j 0 * x.1 j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hs]; ring
  have hLut_conj : ∀ q : (Fin n → ℂ) × ℂ,
      ((TauCeti.conjTBar n q).1, L_ut ((TauCeti.conjTBar n q).2)) =
        TauCeti.conjTBar n (A.symm q) := fun q ↦ by
    refine Prod.ext (by simp [A]) (funext fun μ ↦ Fin.lastCases ?_ (fun _ ↦ ?_) μ)
    · simp [L_ut, A, star_add, star_sum, star_mul']
    · simp [L_ut, A]
  have himg_gr : A '' TauCeti.graphedHypersurfaceTBar n Θ U₀ =
      TauCeti.graphedHypersurfaceTBar n Θ₁ U₁ := by
    ext q
    constructor
    · rintro ⟨p, ⟨hpU, hp_eq⟩, rfl⟩
      refine ⟨by simpa [U₁] using hpU, ?_⟩
      rw [hΘ₁_alt, hLut_conj, A.symm_apply_apply, ← hp_eq]
      dsimp [A]
    · rintro ⟨hqU, hq_eq⟩
      refine ⟨A.symm q, ⟨hqU, ?_⟩, A.apply_symm_apply q⟩
      rw [hΘ₁_alt, hLut_conj, TauCeti.conjTBar_fst] at hq_eq
      calc (A.symm q).2 = c₀⁻¹ * q.2 + ∑ j : Fin n, b j 0 * q.1 j := rfl
        _ = c₀⁻¹ * (c₀ * (Θ (TauCeti.conjTBar n (A.symm q)) -
              ∑ j : Fin n, b j 0 * q.1 j)) + ∑ j : Fin n, b j 0 * q.1 j := by rw [hq_eq]
        _ = Θ (TauCeti.conjTBar n (A.symm q)) := by
            rw [inv_mul_cancel_left₀ hc₀_ne, sub_add_cancel]
  have hU₁_open : IsOpen U₁ := hU₀.preimage A.symm.continuous
  have h0_gr₁ : (0 : (Fin n → ℂ) × ℂ) ∈ TauCeti.graphedHypersurfaceTBar n Θ₁ U₁ := by
    rw [← himg_gr]; exact ⟨0, h0, map_zero A⟩
  have hb₁₀_an : AnalyticAt ℂ b₁₀ 0 :=
    analyticAt_const.mul (hb₀.comp_of_eq (L_ut.analyticAt 0) (map_zero L_ut))
  have hb₁_an : ∀ j, AnalyticAt ℂ (b₁ j) 0 := fun j ↦
    analyticAt_const.mul (((hb j).comp_of_eq (L_ut.analyticAt 0) (map_zero L_ut)).sub
      analyticAt_const)
  have hb₁₀_0 : b₁₀ 0 = 0 := by simp [b₁₀, map_zero, hb₀0]
  have hb₁_0 : ∀ j, b₁ j 0 = 0 := fun j ↦ by simp [b₁, map_zero]
  have hfd_last : fderiv ℂ b₁₀ 0 (Pi.single (Fin.last n) 1) = 1 := by
    have hd : HasFDerivAt b₁₀ (c₀ • ((fderiv ℂ b₀ 0).comp L_ut.toContinuousLinearMap)) 0 := by
      have h1 : HasFDerivAt (fun ut ↦ b₀ (L_ut ut))
          ((fderiv ℂ b₀ 0).comp L_ut.toContinuousLinearMap) 0 := by
        have h0' : HasFDerivAt b₀ (fderiv ℂ b₀ 0) (L_ut 0) := by
          rw [map_zero]; exact hb₀.differentiableAt.hasFDerivAt
        exact h0'.comp 0 L_ut.hasFDerivAt
      exact h1.const_smul c₀
    rw [hd.fderiv]
    have hL_last : L_ut (Pi.single (Fin.last n) 1) = star c₀⁻¹ • Pi.single (Fin.last n) 1 := by
      ext μ
      refine Fin.lastCases ?_ (fun j ↦ ?_) μ
      · simp [L_ut]
      · simp [L_ut]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hL_last, map_smul, smul_eq_mul]
    change c₀ * (star c₀⁻¹ * u) = 1
    have hsc : star c₀ ≠ 0 := star_ne_zero.mpr hc₀_ne
    rw [star_inv₀]; field_simp [hsc]; linear_combination hc₀_mul
  have hreal₁ : TauCeti.IsRealGraphingFunCn1At n Θ₁ 0 := by
    let Φ_map : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → (Fin n → ℂ) × (Fin (n + 1) → ℂ) :=
      fun x ↦ (x.1, L_ut x.2)
    have hlim_Φ : Tendsto Φ_map (𝓝 0) (𝓝 0) := by
      have hΦ_cont : ContinuousAt Φ_map 0 :=
        continuousAt_fst.prodMk (L_ut.continuous.continuousAt.comp continuousAt_snd)
      have hΦ0 : Φ_map 0 = 0 := Prod.ext rfl (map_zero L_ut)
      have h := hΦ_cont.tendsto
      rwa [hΦ0] at h
    rw [TauCeti.isRealGraphingFunCn1At_iff]
    filter_upwards [hlim_Φ.eventually (TauCeti.isRealGraphingFunCn1At_iff.mp hreal)]
      with x hx
    change TauCeti.conjGraphingFunCn1 n Θ
        (fun j ↦ (L_ut x.2) (Fin.castSucc j), Fin.snoc x.1 (Θ (x.1, L_ut x.2))) =
      (L_ut x.2) (Fin.last n) at hx
    have hcs : (fun j : Fin n ↦ (L_ut x.2) (Fin.castSucc j)) = fun j ↦ x.2 (Fin.castSucc j) :=
      funext fun j ↦ by simp [L_ut]
    have harg_lut : L_ut (fun μ ↦ star (Fin.snoc (α := fun _ ↦ ℂ) x.1 (Θ₁ x) μ)) =
        fun μ ↦ star (Fin.snoc (α := fun _ ↦ ℂ) x.1 (Θ (x.1, L_ut x.2)) μ) := by
      ext μ
      refine Fin.lastCases ?_ (fun j ↦ ?_) μ
      · have hsc : star c₀ ≠ 0 := star_ne_zero.mpr hc₀_ne
        have hlhs : L_ut (fun μ ↦ star (Fin.snoc (α := fun _ ↦ ℂ) x.1 (Θ₁ x) μ)) (Fin.last n) =
            star c₀⁻¹ * star (Θ₁ x) + ∑ j : Fin n, star (b j 0) * star (x.1 j) := by
          simp [L_ut]
        have hrhs : star (Fin.snoc (α := fun _ ↦ ℂ) x.1 (Θ (x.1, L_ut x.2)) (Fin.last n)) =
            star (Θ (x.1, L_ut x.2)) := by
          rw [Fin.snoc_last]
        rw [hlhs, hrhs, hΘ₁_alt, star_mul', star_sub, star_sum, star_inv₀]
        have hs : (∑ a : Fin n, star (b a 0 * x.1 a)) =
            ∑ j : Fin n, star (b j 0) * star (x.1 j) :=
          Finset.sum_congr rfl fun _ _ ↦ star_mul' _ _
        rw [hs]
        field_simp [hsc]; ring
      · simp [L_ut]
    rw [TauCeti.conjGraphingFunCn1_def, hΘ₁_alt]
    dsimp only
    rw [harg_lut]
    have h1 : star (Θ (fun j ↦ star (x.2 (Fin.castSucc j)),
        fun μ ↦ star (Fin.snoc (α := fun _ ↦ ℂ) x.1 (Θ (x.1, L_ut x.2)) μ))) =
        (L_ut x.2) (Fin.last n) := by
      rw [TauCeti.conjGraphingFunCn1_def, hcs] at hx
      exact hx
    rw [star_mul', star_sub, h1, star_sum]
    have hs : (∑ a : Fin n, star (b a 0 * star (x.2 (Fin.castSucc a)))) =
        ∑ j : Fin n, star (b j 0) * x.2 (Fin.castSucc j) :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul', star_star]
    have hlast_lut : (L_ut x.2) (Fin.last n) =
        star c₀⁻¹ * x.2 (Fin.last n) + ∑ j : Fin n, star (b j 0) * x.2 (Fin.castSucc j) := by
      simp [L_ut]
    rw [hs, hlast_lut, star_inv₀]
    have hsc : star c₀ ≠ 0 := star_ne_zero.mpr hc₀_ne
    field_simp [hsc]; ring
  have hΘ₁_an : AnalyticAt ℂ Θ₁ 0 := by
    refine (hb₁₀_an.comp_of_eq analyticAt_snd rfl).add
      (Finset.analyticAt_fun_sum Finset.univ fun j _ ↦
        ((hb₁_an j).comp_of_eq analyticAt_snd rfl).mul ?_)
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).analyticAt 0).comp_of_eq
      analyticAt_fst rfl
  have hlevi₁ : TauCeti.IsLeviNondegenerateCn1At n Θ₁ 0 := by
    have hcr₀ : PaperLib.IsCRLeviNondegenerateAt (TauCeti.graphedHypersurfaceTBar n Θ U₀) 0 := by
      have hiff :=
        TauCeti.isCRLeviNondegenerateAt_graphedHypersurfaceTBar_iff_isLeviNondegenerateCn1At
        hU₀ h0 (by simpa [TauCeti.conjTBar_zero] using hΘ_an)
        (by simpa [TauCeti.conjTBar_zero] using hreal)
      rw [TauCeti.conjTBar_zero] at hiff
      exact hiff.mpr hlevi
    have hcr₁ : PaperLib.IsCRLeviNondegenerateAt (TauCeti.graphedHypersurfaceTBar n Θ₁ U₁) 0 := by
      have haff := PaperLib.isCRLeviNondegenerateAt_affine_image_iff A 0
        (M := TauCeti.graphedHypersurfaceTBar n Θ U₀) (p := 0)
      simp only [sub_zero, map_zero, himg_gr] at haff
      exact haff.mpr hcr₀
    have hiff₁ :=
      TauCeti.isCRLeviNondegenerateAt_graphedHypersurfaceTBar_iff_isLeviNondegenerateCn1At
      hU₁_open h0_gr₁ (by simpa [TauCeti.conjTBar_zero] using hΘ₁_an)
      (by simpa [TauCeti.conjTBar_zero] using hreal₁)
    rw [TauCeti.conjTBar_zero] at hiff₁
    exact hiff₁.mp hcr₁
  refine ⟨U₁, Θ₁, b₁₀, b₁, hU₁_open, h0_gr₁, hb₁₀_an, hb₁_an, fun _ ↦ rfl, hb₁₀_0, hb₁_0,
    hfd_last, hreal₁, hlevi₁, fun hps₁ ↦ ?_⟩
  have haff := TauCeti.isSomePseudoSphericalAt_affine_image_iff A 0
    (M := TauCeti.graphedHypersurfaceTBar n Θ U₀) (p := 0)
  simp only [sub_zero, map_zero, himg_gr] at haff
  exact haff.mp hps₁


/-- Helper deducing `W * B k (Z, W) = B₀ (Z, W) * (d_vec k * W + (M_matᵀ.mulVec Z) k)` near `0`
from the directional slice identity along `W = ∑ m, (M_matᵀ.mulVec Z) m * v m`. -/
private lemma slope_relation_of_orth_identity {n : ℕ} (hn : 1 ≤ n)
    {B₀ : (Fin n → ℂ) × ℂ → ℂ} {B : Fin n → (Fin n → ℂ) × ℂ → ℂ}
    {M_mat : Matrix (Fin n) (Fin n) ℂ} {d_vec : Fin n → ℂ}
    (hB₀_an : AnalyticAt ℂ B₀ 0) (hB_an : ∀ k : Fin n, AnalyticAt ℂ (B k) 0)
    (hM_det_ne : M_mat.det ≠ 0)
    (hZv_ev : ∀ᶠ q : (Fin n → ℂ) × (Fin n → ℂ) in 𝓝 0,
      (1 + ∑ m : Fin n, d_vec m * q.2 m) *
        B₀ (q.1, ∑ m : Fin n, (M_matᵀ.mulVec q.1) m * q.2 m) =
      ∑ m : Fin n, B m (q.1, ∑ r : Fin n, (M_matᵀ.mulVec q.1) r * q.2 r) * q.2 m) :
    ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 0, ∀ k : Fin n,
      p.2 * B k p = B₀ p * (d_vec k * p.2 + (M_matᵀ.mulVec p.1) k) := by
  obtain ⟨U_B, hU_B_nhds, hB0_on⟩ := hB₀_an.exists_mem_nhds_analyticOnNhd
  obtain ⟨U_Bk, hU_Bk_nhds, hBk_on⟩ : ∃ U_Bk ∈ 𝓝 (0 : (Fin n → ℂ) × ℂ),
      ∀ k : Fin n, AnalyticOnNhd ℂ (B k) U_Bk := by
    choose Uk hUk hUkan using fun k ↦ (hB_an k).exists_mem_nhds_analyticOnNhd
    exact ⟨⋂ k, Uk k, Filter.iInter_mem.mpr hUk, fun k ↦ (hUkan k).mono (Set.iInter_subset Uk k)⟩
  obtain ⟨r_p, hr_p, hball_B⟩ := Metric.mem_nhds_iff.mp (inter_mem hU_B_nhds hU_Bk_nhds)
  obtain ⟨r_q, hr_q, hball_Zv⟩ := Metric.mem_nhds_iff.mp hZv_ev
  let δ : ℝ := min (r_p / 2) (r_q / 2)
  have hδ : 0 < δ := lt_min (half_pos hr_p) (half_pos hr_q)
  have hon_Zv : ∀ Z ∈ ball (0 : Fin n → ℂ) δ, ∀ v ∈ ball (0 : Fin n → ℂ) δ, ∀ k : Fin n,
      (∑ r : Fin n, (M_matᵀ.mulVec Z) r * v r) * B k (Z, ∑ r : Fin n, (M_matᵀ.mulVec Z) r * v r) =
        B₀ (Z, ∑ r : Fin n, (M_matᵀ.mulVec Z) r * v r) *
          (d_vec k * (∑ r : Fin n, (M_matᵀ.mulVec Z) r * v r) + (M_matᵀ.mulVec Z) k) := by
    intro Z hZ v hv k
    set ξ := M_matᵀ.mulVec Z
    set W := ∑ r : Fin n, ξ r * v r
    have hZq : Z ∈ ball (0 : Fin n → ℂ) r_q :=
      ball_subset_ball ((min_le_right _ _).trans (half_le_self hr_q.le)) hZ
    have hvq : v ∈ ball (0 : Fin n → ℂ) r_q :=
      ball_subset_ball ((min_le_right _ _).trans (half_le_self hr_q.le)) hv
    have hker : ∀ m : Fin n,
        (d_vec k * ξ m - d_vec m * ξ k) * B₀ (Z, W) = B k (Z, W) * ξ m - B m (Z, W) * ξ k := by
      intro m
      let h : Fin n → ℂ := ξ m • Pi.single k 1 - ξ k • Pi.single m 1
      have h_orth : ∑ r : Fin n, ξ r * h r = 0 := by
        simp only [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          ← mul_assoc]
        rw [Finset.sum_eq_single k (fun r _ hrk ↦ by simp [Pi.single_eq_of_ne hrk])
            (fun hk ↦ False.elim (hk (Finset.mem_univ k))),
          Finset.sum_eq_single m (fun r _ hrm ↦ by simp [Pi.single_eq_of_ne hrm])
            (fun hm ↦ False.elim (hm (Finset.mem_univ m)))]
        simp; ring
      have hev_t : (fun t : ℂ ↦ (1 + ∑ r : Fin n, d_vec r * (v r + t * h r)) * B₀ (Z, W)) =ᶠ[𝓝 0]
          fun t : ℂ ↦ ∑ r : Fin n, B r (Z, W) * (v r + t * h r) := by
        have hc_t : ContinuousAt (fun t : ℂ ↦ (Z, v + t • h)) 0 :=
          continuousAt_const.prodMk
            (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
        have h0_t : (Z, v + (0 : ℂ) • h) ∈ ball (0 : (Fin n → ℂ) × (Fin n → ℂ)) r_q := by
          rw [zero_smul, add_zero, ← ball_prod_same]; exact ⟨hZq, hvq⟩
        filter_upwards [hc_t.tendsto.eventually (isOpen_ball.mem_nhds h0_t)] with t ht
        have hsub_t := hball_Zv ht
        have hW_const : (∑ r : Fin n, (M_matᵀ.mulVec Z) r * (v + t • h) r) = W := by
          change (∑ r : Fin n, ξ r * (v r + t * h r)) = W
          calc (∑ r : Fin n, ξ r * (v r + t * h r))
              = W + t * ∑ r : Fin n, ξ r * h r := by
                simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
                exact Finset.sum_congr rfl fun r _ ↦ by ring
            _ = W := by rw [h_orth, mul_zero, add_zero]
        change (1 + ∑ m : Fin n, d_vec m * (v + t • h) m) *
          B₀ (Z, ∑ r : Fin n, (M_matᵀ.mulVec Z) r * (v + t • h) r) =
          ∑ m : Fin n, B m (Z, ∑ r : Fin n, (M_matᵀ.mulVec Z) r * (v + t • h) r) *
            (v + t • h) m at hsub_t
        rw [hW_const] at hsub_t
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hsub_t
      have hd_lhs : HasDerivAt
          (fun t : ℂ ↦ (1 + ∑ r : Fin n, d_vec r * (v r + t * h r)) * B₀ (Z, W))
          ((∑ r : Fin n, d_vec r * h r) * B₀ (Z, W)) 0 := by
        have hsum_d : HasDerivAt (fun t : ℂ ↦ ∑ r : Fin n, d_vec r * (v r + t * h r))
            (∑ r : Fin n, d_vec r * (0 + 1 * h r)) 0 := by
          refine (HasDerivAt.sum fun r (_ : r ∈ Finset.univ) ↦
            ((hasDerivAt_const (0 : ℂ) (v r)).add
              ((hasDerivAt_id (0 : ℂ)).mul_const (h r))).const_mul
              (d_vec r)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_); simp
        have h1 : HasDerivAt (fun t : ℂ ↦ 1 + ∑ r : Fin n, d_vec r * (v r + t * h r))
            (∑ r : Fin n, d_vec r * h r) 0 := by
          refine ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).add hsum_d).congr_deriv ?_
          rw [zero_add]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        simpa using h1.mul_const (B₀ (Z, W))
      have hd_rhs : HasDerivAt (fun t : ℂ ↦ ∑ r : Fin n, B r (Z, W) * (v r + t * h r))
          (∑ r : Fin n, B r (Z, W) * h r) 0 := by
        have hsum_d : HasDerivAt (fun t : ℂ ↦ ∑ r : Fin n, B r (Z, W) * (v r + t * h r))
            (∑ r : Fin n, B r (Z, W) * (0 + 1 * h r)) 0 := by
          refine (HasDerivAt.sum fun r (_ : r ∈ Finset.univ) ↦
            ((hasDerivAt_const (0 : ℂ) (v r)).add
              ((hasDerivAt_id (0 : ℂ)).mul_const (h r))).const_mul
              (B r (Z, W))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ ?_); simp
        exact hsum_d.congr_deriv (Finset.sum_congr rfl fun _ _ ↦ by ring)
      have hu := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev_t)
      have hl : (∑ r : Fin n, d_vec r * h r) = d_vec k * ξ m - d_vec m * ξ k := by
        simp only [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          ← mul_assoc]
        rw [Finset.sum_eq_single k (fun r _ hrk ↦ by simp [Pi.single_eq_of_ne hrk])
            (fun hk ↦ False.elim (hk (Finset.mem_univ k))),
          Finset.sum_eq_single m (fun r _ hrm ↦ by simp [Pi.single_eq_of_ne hrm])
            (fun hm ↦ False.elim (hm (Finset.mem_univ m)))]
        simp
      have hr_sum : (∑ r : Fin n, B r (Z, W) * h r) = B k (Z, W) * ξ m - B m (Z, W) * ξ k := by
        simp only [h, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          ← mul_assoc]
        rw [Finset.sum_eq_single k (fun r _ hrk ↦ by simp [Pi.single_eq_of_ne hrk])
            (fun hk ↦ False.elim (hk (Finset.mem_univ k))),
          Finset.sum_eq_single m (fun r _ hrm ↦ by simp [Pi.single_eq_of_ne hrm])
            (fun hm ↦ False.elim (hm (Finset.mem_univ m)))]
        simp
      rwa [hl, hr_sum] at hu
    have hsum_m : (∑ m : Fin n, ((d_vec k * ξ m - d_vec m * ξ k) * B₀ (Z, W)) * v m) =
        ∑ m : Fin n, (B k (Z, W) * ξ m - B m (Z, W) * ξ k) * v m :=
      Finset.sum_congr rfl fun m _ ↦ by rw [hker m]
    have hZv_at : (1 + ∑ m : Fin n, d_vec m * v m) * B₀ (Z, W) =
        ∑ m : Fin n, B m (Z, W) * v m := by
      have hZv_mem : (Z, v) ∈ ball (0 : (Fin n → ℂ) × (Fin n → ℂ)) r_q :=
        mem_ball_zero_iff.mpr (max_lt (mem_ball_zero_iff.mp hZq) (mem_ball_zero_iff.mp hvq))
      exact hball_Zv hZv_mem
    have hl_exp : (∑ m : Fin n, ((d_vec k * ξ m - d_vec m * ξ k) * B₀ (Z, W)) * v m) =
        d_vec k * W * B₀ (Z, W) - (∑ m : Fin n, d_vec m * v m) * ξ k * B₀ (Z, W) := by
      simp only [W, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      exact congr_arg₂ (· - ·) (Finset.sum_congr rfl fun m _ ↦ by ring)
        (Finset.sum_congr rfl fun m _ ↦ by ring)
    have hr_exp : (∑ m : Fin n, (B k (Z, W) * ξ m - B m (Z, W) * ξ k) * v m) =
        B k (Z, W) * W - (∑ m : Fin n, B m (Z, W) * v m) * ξ k := by
      simp only [W, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      exact congr_arg₂ (· - ·) (Finset.sum_congr rfl fun m _ ↦ by ring)
        (Finset.sum_congr rfl fun m _ ↦ by ring)
    rw [hl_exp, hr_exp, ← hZv_at] at hsum_m
    linear_combination -hsum_m
  have hon_ball : ∀ Z ∈ ball (0 : Fin n → ℂ) δ, ∀ W ∈ ball (0 : ℂ) δ, ∀ k : Fin n,
      W * B k (Z, W) = B₀ (Z, W) * (d_vec k * W + (M_matᵀ.mulVec Z) k) := by
    have hZ_ne : ∀ Z ∈ ball (0 : Fin n → ℂ) δ, Z ≠ 0 → ∀ W ∈ ball (0 : ℂ) δ, ∀ k : Fin n,
        W * B k (Z, W) = B₀ (Z, W) * (d_vec k * W + (M_matᵀ.mulVec Z) k) := by
      intro Z hZ hZ0 W hW k
      have hMT_unit : IsUnit M_matᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr
        (by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.mpr hM_det_ne)
      have hξ_ne : M_matᵀ.mulVec Z ≠ 0 := fun h0 ↦ hZ0
        (Matrix.mulVec_injective_of_isUnit hMT_unit (h0.trans (Matrix.mulVec_zero _).symm))
      obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hξ_ne
      let gW : ℂ → ℂ := fun w ↦ w * B k (Z, w) - B₀ (Z, w) * (d_vec k * w + (M_matᵀ.mulVec Z) k)
      have hgW_an : AnalyticOnNhd ℂ gW (ball 0 δ) := by
        intro w hw
        have hZw : (Z, w) ∈ ball (0 : (Fin n → ℂ) × ℂ) r_p := by
          rw [← ball_prod_same]
          exact ⟨ball_subset_ball ((min_le_left _ _).trans (half_le_self hr_p.le)) hZ,
            ball_subset_ball ((min_le_left _ _).trans (half_le_self hr_p.le)) hw⟩
        have hemb : AnalyticAt ℂ (fun u : ℂ ↦ (Z, u)) w := analyticAt_const.prod analyticAt_id
        exact (analyticAt_id.mul ((hBk_on k (Z, w) (hball_B hZw).2).comp hemb)).sub
          (((hB0_on (Z, w) (hball_B hZw).1).comp hemb).mul
            ((analyticAt_const.mul analyticAt_id).add analyticAt_const))
      have hgW_ev0 : gW =ᶠ[𝓝 0] 0 := by
        have hrad : 0 < δ * ‖(M_matᵀ.mulVec Z) m₀‖ := mul_pos hδ (norm_pos_iff.mpr hm₀)
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hrad] with w hw
        let v : Fin n → ℂ := (w / (M_matᵀ.mulVec Z) m₀) • Pi.single m₀ 1
        have hv_ball : v ∈ ball (0 : Fin n → ℂ) δ := by
          rw [mem_ball_zero_iff] at hw ⊢
          rw [norm_smul, Pi.norm_single, norm_one, mul_one, norm_div]
          exact (div_lt_iff₀ (norm_pos_iff.mpr hm₀)).mpr hw
        have hw_eq : (∑ r : Fin n, (M_matᵀ.mulVec Z) r * v r) = w := by
          rw [Finset.sum_eq_single m₀
            (fun r _ hrm₀ ↦ by simp [v, Pi.single_eq_of_ne hrm₀])
            (fun hm ↦ False.elim (hm (Finset.mem_univ m₀)))]
          simp [v, mul_div_cancel₀ _ hm₀]
        have h1 := hon_Zv Z hZ v hv_ball k
        rw [hw_eq] at h1
        exact sub_eq_zero.mpr h1
      let _ : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
      exact sub_eq_zero.mp (hgW_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) δ).isPreconnected (mem_ball_self hδ) hgW_ev0 hW)
    intro Z hZ W hW k
    by_cases hZ0 : Z = 0
    · subst hZ0
      let a₀ : Fin n := ⟨0, hn⟩
      let φt : ℝ → ℂ := fun t ↦
        let Zt : Fin n → ℂ := (t : ℂ) • Pi.single a₀ 1
        W * B k (Zt, W) - B₀ (Zt, W) * (d_vec k * W + (M_matᵀ.mulVec Zt) k)
      have hφt_cont : ContinuousAt φt 0 := by
        have hZw0 : ((0 : Fin n → ℂ), W) ∈ ball (0 : (Fin n → ℂ) × ℂ) r_p := by
          rw [← ball_prod_same]
          exact ⟨mem_ball_self hr_p,
            ball_subset_ball ((min_le_left _ _).trans (half_le_self hr_p.le)) hW⟩
        have hc_Zt : ContinuousAt
            (fun t : ℝ ↦ ((t : ℂ) • Pi.single (M := fun _ : Fin n ↦ ℂ) a₀ 1, W)) 0 :=
          (Complex.continuous_ofReal.continuousAt.smul continuousAt_const).prodMk continuousAt_const
        have hpt0 : (((0 : ℝ) : ℂ) • Pi.single (M := fun _ : Fin n ↦ ℂ) a₀ 1, W) = (0, W) := by simp
        have hB0_c := (hB0_on (0, W) (hball_B hZw0).1).continuousAt.comp_of_eq hc_Zt hpt0
        have hBk_c := (hBk_on k (0, W) (hball_B hZw0).2).continuousAt.comp_of_eq hc_Zt hpt0
        have hlin_c : ContinuousAt (fun t : ℝ ↦ d_vec k * W +
            (M_matᵀ.mulVec ((t : ℂ) • Pi.single a₀ 1)) k) 0 := by
          simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
          exact continuousAt_const.add
            (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
        exact (continuousAt_const.mul hBk_c).sub (hB0_c.mul hlin_c)
      have hφt_freq : ∀ᶠ t : ℝ in 𝓝[≠] 0, φt t = 0 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
          self_mem_nhdsWithin] with t ht_ball ht_ne
        let Zt : Fin n → ℂ := (t : ℂ) • Pi.single a₀ 1
        have hZt_ball : Zt ∈ ball (0 : Fin n → ℂ) δ := by
          rw [mem_ball_zero_iff, norm_smul, Pi.norm_single, norm_one, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
          exact mem_ball_zero_iff.mp ht_ball
        have hZt_ne : Zt ≠ 0 := fun h0 ↦ ht_ne (Complex.ofReal_eq_zero.mp
          (by simpa [Zt] using congr_fun h0 a₀))
        exact sub_eq_zero.mpr (hZ_ne Zt hZt_ball hZt_ne W hW k)
      have hlim0 : Tendsto φt (𝓝[≠] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (hφt_freq.mono fun _ h ↦ h.symm)
      have h0_eq : φt 0 = 0 :=
        tendsto_nhds_unique (hφt_cont.tendsto.mono_left nhdsWithin_le_nhds) hlim0
      have hsimp0 : φt 0 = W * B k (0, W) - B₀ (0, W) * (d_vec k * W + (M_matᵀ.mulVec 0) k) := by
        simp [φt]
      rw [hsimp0] at h0_eq
      exact sub_eq_zero.mp h0_eq
    · exact hZ_ne Z hZ hZ0 W hW k
  filter_upwards [Metric.ball_mem_nhds (0 : (Fin n → ℂ) × ℂ) hδ] with p hp k
  rw [← ball_prod_same] at hp
  exact hon_ball p.1 hp.1 p.2 hp.2 k

/-- **Fundamental slope relation for normalized affine-linear graphing functions (`1 ≤ n`).**
For a normalized affine-in-`Z` complexified graphing function
`Θ₁(Z, t̲) = b₁₀(t̲) + ∑ j, b₁ j t̲ * Z j`
satisfying `b₁₀ 0 = 0`, `b₁ j 0 = 0`, `fderiv ℂ b₁₀ 0 (Pi.single (Fin.last n) 1) = 1`,
`IsRealGraphingFunCn1At`, and `IsLeviNondegenerateCn1At` at `0`, the tangential Jacobian matrices
`N_mat` and `M_mat = N_matᴴ` have nonzero determinants and the conjugate coefficient functions
satisfy `W * B k (Z, W) = B₀ (Z, W) * (d_vec k * W + (M_matᵀ.mulVec Z) k)` near `0`. -/
theorem exists_affineLinearZ_slope_relation {n : ℕ} (hn : 1 ≤ n)
    {Θ₁ : (Fin n → ℂ) × (Fin (n + 1) → ℂ) → ℂ}
    {b₁₀ : (Fin (n + 1) → ℂ) → ℂ} {b₁ : Fin n → (Fin (n + 1) → ℂ) → ℂ}
    (hb₁₀_an : AnalyticAt ℂ b₁₀ 0) (hb₁_an : ∀ j : Fin n, AnalyticAt ℂ (b₁ j) 0)
    (hΘ₁_eq : ∀ x, Θ₁ x = b₁₀ x.2 + ∑ j : Fin n, b₁ j x.2 * x.1 j)
    (hb₁₀_0 : b₁₀ 0 = 0) (hb₁_0 : ∀ j : Fin n, b₁ j 0 = 0)
    (hfd_last : fderiv ℂ b₁₀ 0 (Pi.single (Fin.last n) 1) = 1)
    (hreal₁ : TauCeti.IsRealGraphingFunCn1At n Θ₁ 0)
    (hlevi₁ : TauCeti.IsLeviNondegenerateCn1At n Θ₁ 0) :
    let snocE := snocLinearEquivComplex n
    let β₀ : (Fin n → ℂ) × ℂ → ℂ := fun p ↦ b₁₀ (snocE p)
    let β : Fin n → (Fin n → ℂ) × ℂ → ℂ := fun j p ↦ b₁ j (snocE p)
    let B₀ : (Fin n → ℂ) × ℂ → ℂ := star ∘ β₀ ∘ star
    let B : Fin n → (Fin n → ℂ) × ℂ → ℂ := fun k ↦ star ∘ β k ∘ star
    ∃ (N_mat M_mat : Matrix (Fin n) (Fin n) ℂ) (d_vec : Fin n → ℂ),
      N_mat.det ≠ 0 ∧ M_mat.det ≠ 0 ∧
      (∀ j k : Fin n, N_mat j k = fderiv ℂ (β j) 0 (Pi.single k 1, 0)) ∧
      (∀ v : Fin n → ℂ, fderiv ℂ β₀ 0 (v, 0) = 0) ∧
      (∀ v : Fin n → ℂ, fderiv ℂ B₀ 0 (v, 0) = 0) ∧
      fderiv ℂ B₀ 0 (0, 1) = 1 ∧
      (∀ᶠ Z : Fin n → ℂ in 𝓝 0, B₀ (Z, 0) = 0) ∧
      (∀ᶠ p : (Fin n → ℂ) × (Fin n → ℂ) × ℂ in 𝓝 0,
        B₀ (p.1, β₀ p.2 + ∑ j : Fin n, β j p.2 * p.1 j) +
          ∑ k : Fin n, B k (p.1, β₀ p.2 + ∑ j : Fin n, β j p.2 * p.1 j) * p.2.1 k = p.2.2) ∧
      (∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 0, ∀ k : Fin n,
        p.2 * B k p = B₀ p * (d_vec k * p.2 + (M_matᵀ.mulVec p.1) k)) := by
  intro snocE β₀ β B₀ B
  have hβ₀_an : AnalyticAt ℂ β₀ 0 := hb₁₀_an.comp_of_eq (snocE.analyticAt 0) (map_zero _)
  have hβ_an : ∀ j, AnalyticAt ℂ (β j) 0 := fun j ↦
    (hb₁_an j).comp_of_eq (snocE.analyticAt 0) (map_zero _)
  have hB₀_an : AnalyticAt ℂ B₀ 0 := analyticAt_star_comp_star_cn hβ₀_an
  have hB_an : ∀ k, AnalyticAt ℂ (B k) 0 := fun k ↦ analyticAt_star_comp_star_cn (hβ_an k)
  have hβ₀_0 : β₀ 0 = 0 := by simp [β₀, map_zero, hb₁₀_0]
  have hβ_0 : ∀ j, β j 0 = 0 := fun j ↦ by simp [β, map_zero, hb₁_0]
  have hB₀_0 : B₀ 0 = 0 := by simp [B₀, hβ₀_0]
  have hB_0 : ∀ k, B k 0 = 0 := fun k ↦ by simp [B, hβ_0 k]
  -- Dual reality identity in `(Z, uz, uw)` coordinates near `0`.
  have hdual_ev : ∀ᶠ p : (Fin n → ℂ) × (Fin n → ℂ) × ℂ in 𝓝 0,
      B₀ (p.1, β₀ p.2 + ∑ j : Fin n, β j p.2 * p.1 j) +
        ∑ k : Fin n, B k (p.1, β₀ p.2 + ∑ j : Fin n, β j p.2 * p.1 j) * p.2.1 k = p.2.2 := by
    let emb : ((Fin n → ℂ) × (Fin n → ℂ) × ℂ) →L[ℂ] ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) :=
      (ContinuousLinearMap.fst ℂ _ _).prod
        (snocE.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℂ _ _))
    have hlim_emb : Tendsto emb (𝓝 0) (𝓝 0) := by
      have hc := emb.continuous.tendsto 0
      rwa [map_zero emb] at hc
    filter_upwards [hlim_emb.eventually (TauCeti.isRealGraphingFunCn1At_iff.mp hreal₁)] with p hp
    change TauCeti.conjGraphingFunCn1 n Θ₁
        (fun j ↦ (snocE p.2) (Fin.castSucc j), Fin.snoc p.1 (Θ₁ (p.1, snocE p.2))) =
      (snocE p.2) (Fin.last n) at hp
    have hcs : (fun j : Fin n ↦ (snocE p.2) (Fin.castSucc j)) = p.2.1 :=
      funext fun j ↦ by simp [snocE]
    have hΘp : Θ₁ (p.1, snocE p.2) = β₀ p.2 + ∑ j : Fin n, β j p.2 * p.1 j := hΘ₁_eq _
    have hsnoc_star : (fun μ : Fin (n + 1) ↦
        star (Fin.snoc (α := fun _ ↦ ℂ) p.1 (Θ₁ (p.1, snocE p.2)) μ)) =
        snocE (star p.1, star (Θ₁ (p.1, snocE p.2))) :=
      funext fun μ ↦ Fin.lastCases (by simp [snocE]) (fun _ ↦ by simp [snocE]) μ
    rw [TauCeti.conjGraphingFunCn1_def, hcs, hΘ₁_eq, hsnoc_star] at hp
    dsimp only at hp
    rw [star_add, star_sum] at hp
    have hs : (∑ a : Fin n,
        star (b₁ a (snocE (star p.1, star (Θ₁ (p.1, snocE p.2)))) * star (p.2.1 a))) =
        ∑ k : Fin n,
          star (b₁ k (snocE (star p.1, star (Θ₁ (p.1, snocE p.2))))) * p.2.1 k :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul', star_star]
    have hlast_p : (snocE p.2) (Fin.last n) = p.2.2 := by simp [snocE]
    rw [hs, hlast_p, hΘp] at hp
    exact hp
  -- Step 2: `B₀ (Z, 0) = 0` and `β₀ (uz, 0) = 0` near `0`, plus derivative evaluations at `0`.
  have hB₀_zero_ev : ∀ᶠ Z : Fin n → ℂ in 𝓝 0, B₀ (Z, 0) = 0 := by
    have ht : Tendsto (fun Z : Fin n → ℂ ↦ (Z, ((0 : Fin n → ℂ), (0 : ℂ)))) (𝓝 0) (𝓝 0) :=
      (continuousAt_id.prodMk (continuousAt_const (y := ((0 : Fin n → ℂ), (0 : ℂ))))).tendsto
    filter_upwards [ht.eventually hdual_ev] with Z hZ
    simpa [Prod.mk_zero_zero, hβ₀_0, hβ_0] using hZ
  have hβ₀_zero_ev : ∀ᶠ uz : Fin n → ℂ in 𝓝 0, β₀ (uz, 0) = 0 := by
    have ht : Tendsto (star : (Fin n → ℂ) → (Fin n → ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_star (R := Fin n → ℂ)).tendsto 0
    filter_upwards [ht.eventually hB₀_zero_ev] with uz huz
    have h1 : star (β₀ (star (star uz), star (0 : ℂ))) = 0 := huz
    rw [star_star, star_zero] at h1
    exact star_eq_zero.mp h1
  have hfd_B₀_Z : ∀ v : Fin n → ℂ, fderiv ℂ B₀ 0 (v, 0) = 0 := fun v ↦ by
    let inl0 := ContinuousLinearMap.inl ℂ (Fin n → ℂ) ℂ
    have hev : (fun Z : Fin n → ℂ ↦ B₀ (Z, 0)) =ᶠ[𝓝 0] 0 := hB₀_zero_ev
    have hf0 : HasFDerivAt B₀ (fderiv ℂ B₀ 0) (inl0 0) := hB₀_an.differentiableAt.hasFDerivAt
    have hd : HasFDerivAt (fun Z : Fin n → ℂ ↦ B₀ (Z, 0)) ((fderiv ℂ B₀ 0).comp inl0) 0 :=
      (hf0.comp 0 (inl0.hasFDerivAt (x := 0))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hfd0 : fderiv ℂ (fun Z : Fin n → ℂ ↦ B₀ (Z, 0)) 0 = 0 := by rw [hev.fderiv_eq]; simp
    simpa [inl0] using ContinuousLinearMap.ext_iff.mp (hd.fderiv.symm.trans hfd0) v
  have hfd_β₀_uz : ∀ v : Fin n → ℂ, fderiv ℂ β₀ 0 (v, 0) = 0 := fun v ↦ by
    let inl0 := ContinuousLinearMap.inl ℂ (Fin n → ℂ) ℂ
    have hev : (fun uz : Fin n → ℂ ↦ β₀ (uz, 0)) =ᶠ[𝓝 0] 0 := hβ₀_zero_ev
    have hf0 : HasFDerivAt β₀ (fderiv ℂ β₀ 0) (inl0 0) := hβ₀_an.differentiableAt.hasFDerivAt
    have hd : HasFDerivAt (fun uz : Fin n → ℂ ↦ β₀ (uz, 0)) ((fderiv ℂ β₀ 0).comp inl0) 0 :=
      (hf0.comp 0 (inl0.hasFDerivAt (x := 0))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hfd0 : fderiv ℂ (fun uz : Fin n → ℂ ↦ β₀ (uz, 0)) 0 = 0 := by rw [hev.fderiv_eq]; simp
    simpa [inl0] using ContinuousLinearMap.ext_iff.mp (hd.fderiv.symm.trans hfd0) v
  have hfd_β₀_uw : fderiv ℂ β₀ 0 (0, 1) = 1 := by
    have hd : HasFDerivAt β₀ ((fderiv ℂ b₁₀ 0).comp snocE.toContinuousLinearMap) 0 := by
      have h0' : HasFDerivAt b₁₀ (fderiv ℂ b₁₀ 0) (snocE 0) := by
        rw [map_zero]; exact hb₁₀_an.differentiableAt.hasFDerivAt
      exact h0'.comp 0 snocE.hasFDerivAt
    have hsnoc01 : snocE (0, 1) = Pi.single (Fin.last n) 1 := by
      ext μ
      exact Fin.lastCases (by simp [snocE]) (fun j ↦ by simp [snocE]) μ
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hsnoc01, hfd_last]
  have hfd_B₀_W : fderiv ℂ B₀ 0 (0, 1) = 1 := by
    have ht : Tendsto (fun w : ℂ ↦ ((0 : Fin n → ℂ), ((0 : Fin n → ℂ), w))) (𝓝 0) (𝓝 0) :=
      ((continuousAt_const (y := (0 : Fin n → ℂ))).prodMk
        ((continuousAt_const (y := (0 : Fin n → ℂ))).prodMk continuousAt_id)).tendsto
    have hcomp_id : (fun w : ℂ ↦ B₀ (0, β₀ (0, w))) =ᶠ[𝓝 0] id := by
      filter_upwards [ht.eventually hdual_ev] with w hw
      simpa using hw
    let inr0 := ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ
    let gβ : ℂ → ℂ := fun w ↦ β₀ (0, w)
    have hf1 : HasFDerivAt β₀ (fderiv ℂ β₀ 0) (inr0 0) := hβ₀_an.differentiableAt.hasFDerivAt
    have hd1 : HasFDerivAt gβ ((fderiv ℂ β₀ 0).comp inr0) 0 :=
      (hf1.comp 0 (inr0.hasFDerivAt (x := 0))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hf2 : HasFDerivAt B₀ (fderiv ℂ B₀ 0) (inr0 (gβ 0)) := by
      simp only [inr0, gβ, ContinuousLinearMap.inr_apply, Prod.mk_zero_zero, hβ₀_0]
      exact hB₀_an.differentiableAt.hasFDerivAt
    have hd2 : HasFDerivAt (fun w : ℂ ↦ B₀ (0, w)) ((fderiv ℂ B₀ 0).comp inr0) (gβ 0) :=
      (hf2.comp (gβ 0) (inr0.hasFDerivAt (x := gβ 0))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hdc := (hd2.comp 0 hd1).unique ((hasFDerivAt_id 0).congr_of_eventuallyEq hcomp_id)
    simpa [inr0, hfd_β₀_uw] using ContinuousLinearMap.ext_iff.mp hdc 1
  -- Step 3: Invertibility of `N j k = ∂_{uz_k} (β j) (0)` and `M a k = ∂_{Z_a} (B k) (0)`.
  let N_mat : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun j k ↦ fderiv ℂ (β j) 0 (Pi.single k 1, 0)
  let M_mat : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun a k ↦ fderiv ℂ (B k) 0 (Pi.single a 1, 0)
  have hM_eq_conj : M_mat = N_matᴴ := by
    ext a k
    dsimp [M_mat, N_mat, Matrix.conjTranspose_apply]
    let lin_a : ℂ →L[ℂ] (Fin n → ℂ) × ℂ :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single a 1, (0 : ℂ))
    have hlin_apply : ∀ z : ℂ, lin_a z = (z • Pi.single a 1, 0) :=
      fun z ↦ Prod.ext (by simp [lin_a]) (by simp [lin_a])
    have hslice :
        (fun z : ℂ ↦ B k (z • Pi.single (M := fun _ : Fin n ↦ ℂ) a 1, 0)) =
        star ∘ (fun z : ℂ ↦ β k (z • Pi.single a 1, 0)) ∘ star := by
      ext z
      dsimp [B]
      congr 2
      exact Prod.ext (funext fun m ↦ by simp [Pi.single_apply, apply_ite star]) (by simp)
    let γa : ℂ → (Fin n → ℂ) × ℂ := fun z ↦ (z • Pi.single a 1, 0)
    have hlin_deriv : HasDerivAt γa (Pi.single a 1, 0) 0 := by
      have h1 : HasDerivAt lin_a (Pi.single a 1, 0) 0 := by
        simpa [lin_a] using lin_a.hasDerivAt (x := 0)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (hlin_apply z).symm)
    have hd_β : HasDerivAt (fun z : ℂ ↦ β k (z • Pi.single a 1, 0))
        (fderiv ℂ (β k) 0 (Pi.single a 1, 0)) 0 := by
      have hd0 : HasFDerivAt (β k) (fderiv ℂ (β k) 0) (γa 0) := by
        simp only [γa, zero_smul, Prod.mk_zero_zero]
        exact (hβ_an k).differentiableAt.hasFDerivAt
      exact hd0.comp_hasDerivAt 0 hlin_deriv
    have hd_B : HasDerivAt (fun z : ℂ ↦ B k (z • Pi.single a 1, 0))
        (fderiv ℂ (B k) 0 (Pi.single a 1, 0)) 0 := by
      have hd0 : HasFDerivAt (B k) (fderiv ℂ (B k) 0) (γa 0) := by
        simp only [γa, zero_smul, Prod.mk_zero_zero]
        exact (hB_an k).differentiableAt.hasFDerivAt
      exact hd0.comp_hasDerivAt 0 hlin_deriv
    have hd_star := hasDerivAt_star_comp_star_zero hd_β
    exact hd_B.unique (hslice ▸ hd_star)
  have hN_det_ne : N_mat.det ≠ 0 := by
    have hlevi_det : TauCeti.leviDetCn1 n Θ₁ 0 ≠ 0 := hlevi₁
    rw [TauCeti.leviDetCn1_def, Matrix.det_succ_row _ 0] at hlevi_det
    have hrow0_cast : ∀ k : Fin n, TauCeti.leviMatrixCn1 n Θ₁ 0 0 (Fin.castSucc k) = 0 := by
      intro k
      rw [TauCeti.leviMatrixCn1_zero]
      have hd_b₁₀ : HasFDerivAt (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ b₁₀ x.2)
          ((fderiv ℂ b₁₀ 0).comp (ContinuousLinearMap.snd ℂ _ _)) 0 :=
        hb₁₀_an.differentiableAt.hasFDerivAt.comp 0 hasFDerivAt_snd
      have hd_sum : HasFDerivAt
          (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ ∑ j : Fin n, b₁ j x.2 * x.1 j)
          (0 : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) →L[ℂ] ℂ) 0 := by
        have h1 := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
          ((hb₁_an j).differentiableAt.hasFDerivAt.comp (0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ))
            hasFDerivAt_snd).mul
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).comp
              (ContinuousLinearMap.fst ℂ _ _)).hasFDerivAt (x := 0))
        refine (h1.congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp)).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp [hb₁_0]
      have hd_Θ₁ := (hd_b₁₀.add hd_sum).congr_of_eventuallyEq (Eventually.of_forall hΘ₁_eq)
      rw [TauCeti.partialDerivTBarCn1_def, TauCeti.dirDeriv_of_hasFDerivAt hd_Θ₁]
      have hsnoc_k : Pi.single (Fin.castSucc k) (1 : ℂ) = snocE (Pi.single k 1, 0) := by
        ext μ; exact Fin.lastCases (by simp [snocE])
          (fun m ↦ by simp [snocE, Pi.single_apply, Fin.castSucc_inj]) μ
      have hd_β₀ : HasFDerivAt β₀ ((fderiv ℂ b₁₀ 0).comp snocE.toContinuousLinearMap) 0 := by
        have h0' : HasFDerivAt b₁₀ (fderiv ℂ b₁₀ 0) (snocE 0) := by
          rw [map_zero]; exact hb₁₀_an.differentiableAt.hasFDerivAt
        exact h0'.comp 0 snocE.hasFDerivAt
      rw [TauCeti.dirTBarCn1_def, add_apply, zero_apply, add_zero,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', hsnoc_k]
      exact (ContinuousLinearMap.ext_iff.mp hd_β₀.fderiv (Pi.single k 1, 0)).symm.trans
        (hfd_β₀_uz (Pi.single k 1))
    have hrow0_last : TauCeti.leviMatrixCn1 n Θ₁ 0 0 (Fin.last n) = 1 := by
      rw [TauCeti.leviMatrixCn1_zero]
      have hd_b₁₀ : HasFDerivAt (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ b₁₀ x.2)
          ((fderiv ℂ b₁₀ 0).comp (ContinuousLinearMap.snd ℂ _ _)) 0 :=
        hb₁₀_an.differentiableAt.hasFDerivAt.comp 0 hasFDerivAt_snd
      have hd_sum : HasFDerivAt
          (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ ∑ j : Fin n, b₁ j x.2 * x.1 j)
          (0 : ((Fin n → ℂ) × (Fin (n + 1) → ℂ)) →L[ℂ] ℂ) 0 := by
        have h1 := HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
          ((hb₁_an j).differentiableAt.hasFDerivAt.comp (0 : (Fin n → ℂ) × (Fin (n + 1) → ℂ))
            hasFDerivAt_snd).mul
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).comp
              (ContinuousLinearMap.fst ℂ _ _)).hasFDerivAt (x := 0))
        refine (h1.congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp)).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp [hb₁_0]
      have hd_Θ₁ := (hd_b₁₀.add hd_sum).congr_of_eventuallyEq (Eventually.of_forall hΘ₁_eq)
      rw [TauCeti.partialDerivTBarCn1_def, TauCeti.dirDeriv_of_hasFDerivAt hd_Θ₁]
      simpa [TauCeti.dirTBarCn1_def] using hfd_last
    rw [Fin.sum_univ_castSucc,
      Finset.sum_eq_zero (fun k _ ↦ by rw [hrow0_cast k]; ring),
      zero_add, hrow0_last] at hlevi_det
    have hsub_eq : (TauCeti.leviMatrixCn1 n Θ₁ 0).submatrix (Fin.succAbove 0)
        (Fin.succAbove (Fin.last n)) = N_mat := by
      ext j k
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last,
        TauCeti.leviMatrixCn1_succ, N_mat, Matrix.of_apply]
      have hΘ₁_an0 : AnalyticAt ℂ Θ₁ 0 := by
        rw [funext hΘ₁_eq]
        refine (hb₁₀_an.comp_of_eq analyticAt_snd rfl).add
          (Finset.analyticAt_fun_sum Finset.univ fun m _ ↦
            ((hb₁_an m).comp_of_eq analyticAt_snd rfl).mul ?_)
        exact ((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin n ↦ ℂ) m).analyticAt 0).comp_of_eq analyticAt_fst rfl
      rw [TauCeti.partialDerivZCn1_partialDerivTBarCn1_comm hΘ₁_an0 j (Fin.castSucc k)]
      have hpz_ev : TauCeti.partialDerivZCn1 j Θ₁ =ᶠ[𝓝 0] fun x ↦ b₁ j x.2 := by
        filter_upwards [continuousAt_snd.tendsto.eventually hb₁₀_an.eventually_analyticAt,
          Filter.eventually_all.mpr fun m ↦
            continuousAt_snd.tendsto.eventually (hb₁_an m).eventually_analyticAt]
          with x h0x hmx
        have hd0_d : DifferentiableAt ℂ
            (fun y : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ b₁₀ y.2) x :=
          h0x.differentiableAt.comp x differentiableAt_snd
        have hdm_d : ∀ m : Fin n, DifferentiableAt ℂ
            (fun y : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ b₁ m y.2) x := fun m ↦
          (hmx m).differentiableAt.comp x differentiableAt_snd
        have hterm : ∀ m : Fin n, DifferentiableAt ℂ
            (fun y : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ b₁ m y.2 * y.1 m) x := fun m ↦
          (hdm_d m).mul (TauCeti.differentiableAt_fst_apply_cn1 m x)
        have hsum_d : DifferentiableAt ℂ
            (fun y : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ ∑ m : Fin n, b₁ m y.2 * y.1 m) x :=
          DifferentiableAt.fun_sum fun m _ ↦ hterm m
        have hd_b₁₀_zero : TauCeti.dirDeriv ℂ (TauCeti.dirZCn1 j)
            (fun y : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ b₁₀ y.2) x = 0 := by
          have hc : HasFDerivAt (fun y : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ b₁₀ y.2)
              ((fderiv ℂ b₁₀ x.2).comp (ContinuousLinearMap.snd ℂ _ _)) x :=
            h0x.differentiableAt.hasFDerivAt.comp x hasFDerivAt_snd
          rw [TauCeti.dirDeriv_of_hasFDerivAt hc]
          simp [TauCeti.dirZCn1_def]
        have hd_bm_zero : ∀ m : Fin n, TauCeti.dirDeriv ℂ (TauCeti.dirZCn1 j)
            (fun y : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ b₁ m y.2) x = 0 := fun m ↦ by
          have hc : HasFDerivAt (fun y : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ b₁ m y.2)
              ((fderiv ℂ (b₁ m) x.2).comp (ContinuousLinearMap.snd ℂ _ _)) x :=
            (hmx m).differentiableAt.hasFDerivAt.comp x hasFDerivAt_snd
          rw [TauCeti.dirDeriv_of_hasFDerivAt hc]
          simp [TauCeti.dirZCn1_def]
        rw [TauCeti.partialDerivZCn1_def, funext hΘ₁_eq,
          TauCeti.dirDeriv_add (TauCeti.dirZCn1 j) hd0_d hsum_d,
          hd_b₁₀_zero, zero_add,
          TauCeti.dirDeriv_finset_sum (TauCeti.dirZCn1 j) Finset.univ (fun m _ ↦ hterm m)]
        have hstep : ∀ m : Fin n, TauCeti.dirDeriv ℂ (TauCeti.dirZCn1 j)
            (fun y : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ b₁ m y.2 * y.1 m) x =
            b₁ m x.2 * Pi.single (M := fun _ ↦ ℂ) j 1 m := fun m ↦ by
          rw [TauCeti.dirDeriv_mul (TauCeti.dirZCn1 j) (hdm_d m)
              (TauCeti.differentiableAt_fst_apply_cn1 m x),
            hd_bm_zero m, zero_mul, zero_add, TauCeti.dirDeriv_fst_apply_cn1,
            TauCeti.dirZCn1_fst]
        simp_rw [hstep]
        rw [Finset.sum_eq_single j (fun m _ hmj ↦ by simp [Pi.single_eq_of_ne hmj])
          (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]
        simp
      rw [TauCeti.partialDerivTBarCn1_def, TauCeti.dirDeriv_eventuallyEq_eq hpz_ev]
      have hd_bj : HasFDerivAt (fun x : (Fin n → ℂ) × (Fin (n + 1) → ℂ) ↦ b₁ j x.2)
          ((fderiv ℂ (b₁ j) 0).comp (ContinuousLinearMap.snd ℂ _ _)) 0 :=
        (hb₁_an j).differentiableAt.hasFDerivAt.comp 0 hasFDerivAt_snd
      have hd_βj : HasFDerivAt (β j) ((fderiv ℂ (b₁ j) 0).comp snocE.toContinuousLinearMap) 0 := by
        have h0' : HasFDerivAt (b₁ j) (fderiv ℂ (b₁ j) 0) (snocE 0) := by
          rw [map_zero]; exact (hb₁_an j).differentiableAt.hasFDerivAt
        exact h0'.comp 0 snocE.hasFDerivAt
      have hsnoc_k : Pi.single (Fin.castSucc k) (1 : ℂ) = snocE (Pi.single k 1, 0) := by
        ext μ; exact Fin.lastCases (by simp [snocE, snocLinearEquivComplex])
          (fun m ↦ by
            simp [snocE, snocLinearEquivComplex, Pi.single_apply, Fin.castSucc_inj]) μ
      rw [TauCeti.dirDeriv_of_hasFDerivAt hd_bj, hd_βj.fderiv]
      simp [TauCeti.dirTBarCn1_def, hsnoc_k]
    rw [hsub_eq] at hlevi_det
    intro h0_det
    rw [h0_det] at hlevi_det
    simp at hlevi_det
  have hN_unit : IsUnit N_mat :=
    (Matrix.isUnit_iff_isUnit_det N_mat).mpr (isUnit_iff_ne_zero.mpr hN_det_ne)
  have hM_det_ne : M_mat.det ≠ 0 := by
    rw [hM_eq_conj, Matrix.det_conjTranspose]
    exact star_ne_zero.mpr hN_det_ne
  have hM_unit : IsUnit M_mat :=
    (Matrix.isUnit_iff_isUnit_det M_mat).mpr (isUnit_iff_ne_zero.mpr hM_det_ne)
  -- Step 4: Invert `Φ_b (uz, uw) = (fun j ↦ β j (uz, uw), β₀ (uz, uw))` near `0`.
  let Φ_b : (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ := fun p ↦ (fun j ↦ β j p, β₀ p)
  have hΦ_b_an : AnalyticAt ℂ Φ_b 0 := (AnalyticAt.pi hβ_an).prod hβ₀_an
  let d_β : Fin n → ℂ := fun j ↦ fderiv ℂ (β j) 0 (0, 1)
  let L_Φ : ((Fin n → ℂ) × ℂ) ≃L[ℂ] ((Fin n → ℂ) × ℂ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p ↦ (N_mat.mulVec p.1 + p.2 • d_β, p.2)
        map_add' := fun p q ↦ Prod.ext
          (by simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, add_smul]; abel) rfl
        map_smul' := fun r p ↦ Prod.ext
          (by
            simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul,
              smul_add, smul_smul, smul_eq_mul]) rfl
        invFun := fun q ↦ (N_mat⁻¹.mulVec (q.1 - q.2 • d_β), q.2)
        left_inv := fun p ↦ Prod.ext
          (by
            dsimp only
            rw [add_sub_cancel_right, Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN_det_ne), Matrix.one_mulVec])
          rfl
        right_inv := fun q ↦ Prod.ext
          (by
            dsimp only
            rw [Matrix.mulVec_mulVec,
              Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN_det_ne), Matrix.one_mulVec,
              sub_add_cancel])
          rfl }
  have hfd_Φ_b : fderiv ℂ Φ_b 0 = (L_Φ : ((Fin n → ℂ) × ℂ) →L[ℂ] ((Fin n → ℂ) × ℂ)) := by
    have hd_fst : HasFDerivAt (fun p : (Fin n → ℂ) × ℂ ↦ fun j ↦ β j p)
        (ContinuousLinearMap.pi fun j ↦ fderiv ℂ (β j) 0) 0 :=
      hasFDerivAt_pi.mpr fun j ↦ (hβ_an j).differentiableAt.hasFDerivAt
    have hd_all := hd_fst.prodMk hβ₀_an.differentiableAt.hasFDerivAt
    rw [hd_all.fderiv]
    refine ContinuousLinearMap.ext fun p ↦ Prod.ext (funext fun j ↦ ?_) ?_
    · have hp_eq : p = (∑ k : Fin n, p.1 k • (Pi.single k (1 : ℂ), (0 : ℂ))) + p.2 • (0, 1) := by
        refine Prod.ext (funext fun m ↦ ?_) (by simp [Prod.snd_sum])
        rw [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
        simp [Pi.single_apply]
      change fderiv ℂ (β j) 0 p = (N_mat.mulVec p.1 + p.2 • d_β) j
      conv_lhs => rw [hp_eq]
      rw [map_add, map_sum, map_smul]
      simp only [N_mat, Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, smul_eq_mul,
        Pi.add_apply, Pi.smul_apply, d_β]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    · have hp_eq : p = (p.1, 0) + p.2 • (0, 1) := by ext <;> simp
      change fderiv ℂ β₀ 0 p = p.2
      conv_lhs => rw [hp_eq]
      rw [map_add, hfd_β₀_uz p.1, zero_add, map_smul, hfd_β₀_uw, smul_eq_mul, mul_one]
  obtain ⟨eΦ, heΦ_coe, h0_eΦ_src, _, _, heΦ_symm_an⟩ :=
    hΦ_b_an.exists_openPartialHomeomorph hfd_Φ_b univ_mem
  have heΦ_0 : eΦ 0 = 0 := by rw [heΦ_coe]; exact Prod.ext (funext hβ_0) hβ₀_0
  have h0_eΦ_tgt : (0 : (Fin n → ℂ) × ℂ) ∈ eΦ.target := heΦ_0 ▸ eΦ.map_source h0_eΦ_src
  have heΦ_symm_0 : eΦ.symm 0 = 0 :=
    calc eΦ.symm 0 = eΦ.symm (eΦ 0) := congr_arg _ heΦ_0.symm
      _ = 0 := eΦ.left_inv h0_eΦ_src
  let X : (Fin n → ℂ) × ℂ → Fin n → ℂ := fun y ↦ (eΦ.symm y).1
  let X_n : (Fin n → ℂ) × ℂ → ℂ := fun y ↦ (eΦ.symm y).2
  have hX_an : AnalyticAt ℂ X 0 := analyticAt_fst.comp (heΦ_symm_an 0 h0_eΦ_tgt)
  have hXn_an : AnalyticAt ℂ X_n 0 := analyticAt_snd.comp (heΦ_symm_an 0 h0_eΦ_tgt)
  have hX_0 : X 0 = 0 := by simp [X, heΦ_symm_0]
  have hXn_0 : X_n 0 = 0 := by simp [X_n, heΦ_symm_0]
  -- Slice `Y_n = 0` satisfies `X_n (Y', 0) = 0` near `Y' = 0`.
  have hXn_slice0 : ∀ᶠ Y' : Fin n → ℂ in 𝓝 0, X_n (Y', 0) = 0 := by
    let β_z0 : (Fin n → ℂ) → (Fin n → ℂ) := fun uz j ↦ β j (uz, 0)
    have hβz0_an : AnalyticAt ℂ β_z0 0 := AnalyticAt.pi fun j ↦
      (hβ_an j).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    let L_N : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := N_mat.mulVec
          map_add' := Matrix.mulVec_add N_mat
          map_smul' := fun r v ↦ by rw [Matrix.mulVec_smul]; rfl
          invFun := N_mat⁻¹.mulVec
          left_inv := fun v ↦ by
            rw [Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN_det_ne), Matrix.one_mulVec]
          right_inv := fun w ↦ by
            rw [Matrix.mulVec_mulVec,
              Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN_det_ne), Matrix.one_mulVec] }
    have hfd_βz0 : fderiv ℂ β_z0 0 = (L_N : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) := by
      let inl0 := ContinuousLinearMap.inl ℂ (Fin n → ℂ) ℂ
      have hf0 : HasFDerivAt (fun p : (Fin n → ℂ) × ℂ ↦ fun j ↦ β j p)
          (ContinuousLinearMap.pi fun j ↦ fderiv ℂ (β j) 0) (inl0 0) :=
        hasFDerivAt_pi.mpr fun j ↦ (hβ_an j).differentiableAt.hasFDerivAt
      have hd : HasFDerivAt β_z0
          ((ContinuousLinearMap.pi fun j ↦ fderiv ℂ (β j) 0).comp inl0) 0 :=
        (hf0.comp 0 (inl0.hasFDerivAt (x := 0))).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      rw [hd.fderiv]
      ext v j
      have hv_eq : v = ∑ k : Fin n, v k • Pi.single (M := fun _ ↦ ℂ) k 1 :=
        funext fun m ↦ by simp [Finset.sum_apply, Pi.single_apply]
      change fderiv ℂ (β j) 0 (v, 0) = (N_mat.mulVec v) j
      conv_lhs => rw [hv_eq]
      simp only [N_mat, Matrix.mulVec, dotProduct, Matrix.of_apply]
      have hlin : (∑ k : Fin n, v k • Pi.single (M := fun _ ↦ ℂ) k (1 : ℂ), (0 : ℂ)) =
          ∑ k : Fin n, v k • (Pi.single k (1 : ℂ), (0 : ℂ)) := by
        refine Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; simp)
      rw [hlin, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have hs_z0 :
        {uz : Fin n → ℂ | (uz, (0 : ℂ)) ∈ eΦ.source ∧ β₀ (uz, 0) = 0} ∈ 𝓝 (0 : Fin n → ℂ) :=
      inter_mem ((continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
        (eΦ.open_source.mem_nhds h0_eΦ_src)) hβ₀_zero_ev
    obtain ⟨eN, heN_coe, h0_eN_src, heN_sub, _, _⟩ :=
      hβz0_an.exists_openPartialHomeomorph hfd_βz0 hs_z0
    have heN_0 : eN 0 = 0 := by rw [heN_coe]; exact funext hβ_0
    have h0_eN_tgt : (0 : Fin n → ℂ) ∈ eN.target := heN_0 ▸ eN.map_source h0_eN_src
    filter_upwards [eN.open_target.mem_nhds h0_eN_tgt] with Y' hY'
    let uz := eN.symm Y'
    have huz_src : uz ∈ eN.source := eN.map_target hY'
    have huz_prop := heN_sub huz_src
    have heΦ_uz : eΦ (uz, 0) = (Y', 0) := by
      rw [heΦ_coe]
      refine Prod.ext ?_ huz_prop.2
      change β_z0 uz = Y'
      rw [← heN_coe, eN.right_inv hY']
    have hsymm_eq : eΦ.symm (Y', 0) = (uz, 0) := by
      rw [← heΦ_uz, eΦ.left_inv huz_prop.1]
    exact congr_arg Prod.snd hsymm_eq
  -- Step 5: Incidence identity in `(Z, Y', W)` near `0` and formula for `X (M_mat * v, 0)`.
  have hheart : ∀ᶠ q : (Fin n → ℂ) × (Fin n → ℂ) × ℂ in 𝓝 0,
      let y : (Fin n → ℂ) × ℂ := (q.2.1, q.2.2 - ∑ j : Fin n, q.2.1 j * q.1 j)
      X_n y = B₀ (q.1, q.2.2) + ∑ k : Fin n, B k (q.1, q.2.2) * X y k := by
    let shearY : (Fin n → ℂ) × (Fin n → ℂ) × ℂ → (Fin n → ℂ) × ℂ :=
      fun q ↦ (q.2.1, q.2.2 - ∑ j : Fin n, q.2.1 j * q.1 j)
    have hshear_cont : ContinuousAt shearY 0 := by
      refine (continuousAt_fst.comp continuousAt_snd).prodMk
        ((continuousAt_snd.comp continuousAt_snd).sub ?_)
      exact continuousAt_finset_sum_aux _ fun j _ ↦
        (((continuous_apply j).continuousAt.comp (continuousAt_fst.comp continuousAt_snd)).mul
          ((continuous_apply j).continuousAt.comp continuousAt_fst))
    have hshear0 : shearY 0 = 0 := by simp [shearY]
    have hlim_shear : Tendsto shearY (𝓝 0) (𝓝 0) := by
      have h := hshear_cont.tendsto; rwa [hshear0] at h
    have hlim_map : Tendsto (fun q : (Fin n → ℂ) × (Fin n → ℂ) × ℂ ↦
        (q.1, eΦ.symm (shearY q))) (𝓝 0) (𝓝 0) := by
      have hmap_cont : ContinuousAt (fun q : (Fin n → ℂ) × (Fin n → ℂ) × ℂ ↦
          (q.1, eΦ.symm (shearY q))) 0 :=
        continuousAt_fst.prodMk
          ((heΦ_symm_an 0 h0_eΦ_tgt).continuousAt.comp_of_eq hshear_cont hshear0)
      have hmap0 : ((0 : (Fin n → ℂ) × (Fin n → ℂ) × ℂ).1, eΦ.symm (shearY 0)) = 0 := by
        rw [hshear0, heΦ_symm_0]; rfl
      have h := hmap_cont.tendsto
      rwa [hmap0] at h
    filter_upwards [
      hlim_shear.eventually (eΦ.open_target.mem_nhds h0_eΦ_tgt),
      hlim_map.eventually hdual_ev] with q hq_tgt hq_dual
    have hright : Φ_b (eΦ.symm (shearY q)) = shearY q := by
      rw [← heΦ_coe]; exact eΦ.right_inv hq_tgt
    have hβ_eq : ∀ j, β j (eΦ.symm (shearY q)) = q.2.1 j := fun j ↦
      congr_fun (congr_arg Prod.fst hright) j
    have hβ₀_eq : β₀ (eΦ.symm (shearY q)) = q.2.2 - ∑ j : Fin n, q.2.1 j * q.1 j :=
      congr_arg Prod.snd hright
    have hW_eq :
        β₀ (eΦ.symm (shearY q)) + ∑ j : Fin n, β j (eΦ.symm (shearY q)) * q.1 j = q.2.2 := by
      simp_rw [hβ₀_eq, hβ_eq]; ring
    dsimp only at hq_dual ⊢
    rwa [hW_eq, eq_comm] at hq_dual
  let d_vec : Fin n → ℂ := fun k ↦ fderiv ℂ (B k) 0 (0, 1)
  have hX_slice0 : ∀ᶠ v : Fin n → ℂ in 𝓝 0,
      (1 + ∑ m : Fin n, d_vec m * v m) • X (M_mat.mulVec v, 0) = -v := by
    obtain ⟨O_h, hO_h_sub, hO_h_open, h0_Oh⟩ := _root_.mem_nhds_iff.mp hheart
    obtain ⟨O_B0, hO_B0_sub, hO_B0_open, h0_OB0⟩ := _root_.mem_nhds_iff.mp hB₀_zero_ev
    have hX_an_ev := hX_an.eventually_analyticAt
    have hXn_an_ev := hXn_an.eventually_analyticAt
    have hslice_nhds : ∀ᶠ Y' : Fin n → ℂ in 𝓝 0,
        AnalyticAt ℂ X (Y', 0) ∧ AnalyticAt ℂ X_n (Y', 0) ∧
        ((0 : Fin n → ℂ), (Y', (0 : ℂ))) ∈ O_h := by
      have hc1 : ContinuousAt (fun Y' : Fin n → ℂ ↦ (Y', (0 : ℂ))) 0 :=
        continuousAt_id.prodMk (continuousAt_const (y := (0 : ℂ)))
      have hc2 : ContinuousAt (fun Y' : Fin n → ℂ ↦ ((0 : Fin n → ℂ), (Y', (0 : ℂ)))) 0 :=
        (continuousAt_const (y := (0 : Fin n → ℂ))).prodMk hc1
      filter_upwards [hc1.tendsto.eventually hX_an_ev, hc1.tendsto.eventually hXn_an_ev,
        hc2.tendsto.eventually (hO_h_open.mem_nhds h0_Oh)] with Y' h1 h2 h3
      exact ⟨h1, h2, h3⟩
    have hY'_rel : ∀ᶠ Y' : Fin n → ℂ in 𝓝 0,
        M_mat.mulVec (X (Y', 0)) = -(1 + ∑ k : Fin n, d_vec k * X (Y', 0) k) • Y' := by
      filter_upwards [hslice_nhds] with Y' ⟨hX_Y, hXn_Y, hY_Oh⟩
      -- Derivative in `W` at `(0, Y', 0)` gives `∂_W X_n (Y', 0) = 1 + ∑ k, d_vec k * X (Y', 0) k`.
      have hev_W : (fun w : ℂ ↦ X_n (Y', w)) =ᶠ[𝓝 0]
          fun w : ℂ ↦ B₀ (0, w) + ∑ k : Fin n, B k (0, w) * X (Y', w) k := by
        have hcontW : ContinuousAt (fun w : ℂ ↦ ((0 : Fin n → ℂ), (Y', w))) 0 :=
          (continuousAt_const (y := (0 : Fin n → ℂ))).prodMk
            ((continuousAt_const (y := Y')).prodMk continuousAt_id)
        filter_upwards [hcontW.tendsto.eventually (hO_h_open.mem_nhds hY_Oh)] with w hw
        simpa using hO_h_sub hw
      have hcurve_Y : HasDerivAt (fun w : ℂ ↦ (Y', w)) (0, 1) 0 := by
        have h1 : HasDerivAt (fun w : ℂ ↦ (Y', (0 : ℂ)) +
            ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ w) (0, 1) 0 := by
          simpa using ((ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ).hasDerivAt (x := 0)).const_add
            (Y', (0 : ℂ))
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ Prod.ext (by simp) (by simp))
      let c0 : ℂ → (Fin n → ℂ) × ℂ := fun w ↦ (0, w)
      have hcurve_0 : HasDerivAt c0 (0, 1) 0 :=
        ((ContinuousLinearMap.inr ℂ (Fin n → ℂ) ℂ).hasDerivAt (x := 0)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hd_W_lhs : HasDerivAt (fun w : ℂ ↦ X_n (Y', w)) (fderiv ℂ X_n (Y', 0) (0, 1)) 0 :=
        (hXn_Y.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hcurve_Y).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hd_B0_w : HasDerivAt (fun w : ℂ ↦ B₀ (0, w)) 1 0 := by
        have hf0 : HasFDerivAt B₀ (fderiv ℂ B₀ 0) (c0 0) := hB₀_an.differentiableAt.hasFDerivAt
        exact (hf0.comp_hasDerivAt 0 hcurve_0).congr_deriv hfd_B₀_W
      have hd_Bk_w : ∀ k : Fin n, HasDerivAt (fun w : ℂ ↦ B k (0, w)) (d_vec k) 0 := fun k ↦ by
        have hf0 : HasFDerivAt (B k) (fderiv ℂ (B k) 0) (c0 0) :=
          (hB_an k).differentiableAt.hasFDerivAt
        exact hf0.comp_hasDerivAt 0 hcurve_0
      have hd_Xk_w : ∀ k : Fin n, HasDerivAt (fun w : ℂ ↦ X (Y', w) k)
          (fderiv ℂ X (Y', 0) (0, 1) k) 0 := fun k ↦ by
        have h1 := (((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin n ↦ ℂ) k).hasFDerivAt.comp
          (Y', 0) hX_Y.differentiableAt.hasFDerivAt)).comp_hasDerivAt 0 hcurve_Y
        simpa [Function.comp_def] using h1
      have hd_W_rhs : HasDerivAt (fun w : ℂ ↦ B₀ (0, w) + ∑ k : Fin n, B k (0, w) * X (Y', w) k)
          (1 + ∑ k : Fin n,
            (d_vec k * X (Y', 0) k + B k (0, 0) * fderiv ℂ X (Y', 0) (0, 1) k)) 0 :=
        hd_B0_w.add ((HasDerivAt.sum fun k _ ↦ (hd_Bk_w k).mul (hd_Xk_w k)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp))
      have hXn_W_val : fderiv ℂ X_n (Y', 0) (0, 1) = 1 + ∑ k : Fin n, d_vec k * X (Y', 0) k := by
        have hu := hd_W_lhs.unique (hd_W_rhs.congr_of_eventuallyEq hev_W)
        have hB00 : ∀ k, B k (0, 0) = 0 := hB_0
        simpa [hB00] using hu
      -- Derivative in `Z_a` at `(0, Y', 0)` relates `-Y' a * ∂_W X_n` to `M_mat.mulVec (X _)`.
      ext a
      have hev_Za : (fun z : ℂ ↦ X_n (Y', -(Y' a * z))) =ᶠ[𝓝 0]
          fun z : ℂ ↦ ∑ k : Fin n, B k (z • Pi.single a 1, 0) * X (Y', -(Y' a * z)) k := by
        have hlimZ : Tendsto (fun z : ℂ ↦ (z • Pi.single (M := fun _ : Fin n ↦ ℂ) a 1,
            (Y', (0 : ℂ)))) (𝓝 0) (𝓝 (0, (Y', 0))) := by
          have hcZ : ContinuousAt (fun z : ℂ ↦ (z • Pi.single (M := fun _ : Fin n ↦ ℂ) a 1,
              (Y', (0 : ℂ)))) 0 :=
            (continuousAt_id.smul continuousAt_const).prodMk
              (continuousAt_const (y := (Y', (0 : ℂ))))
          have h := hcZ.tendsto
          simpa using h
        have hlimB0 : Tendsto (fun z : ℂ ↦ z • Pi.single (M := fun _ : Fin n ↦ ℂ) a 1)
            (𝓝 0) (𝓝 0) := by
          have hcB0 : ContinuousAt (fun z : ℂ ↦ z • Pi.single (M := fun _ : Fin n ↦ ℂ) a 1) 0 :=
            continuousAt_id.smul continuousAt_const
          have h := hcB0.tendsto
          simpa using h
        filter_upwards [hlimZ.eventually (hO_h_open.mem_nhds hY_Oh),
          hlimB0.eventually (hO_B0_open.mem_nhds h0_OB0)] with z hzOh hzB0
        have hsub_z := hO_h_sub hzOh
        have hB0_z : B₀ (z • Pi.single a 1, 0) = 0 := hO_B0_sub hzB0
        have hsum_Y : (0 : ℂ) - (∑ j : Fin n, Y' j * (z • Pi.single (M := fun _ ↦ ℂ) a 1) j) =
            -(Y' a * z) := by
          rw [zero_sub, Finset.sum_eq_single a
            (fun j _ hja ↦ by simp [Pi.single_eq_of_ne hja])
            (fun ha ↦ False.elim (ha (Finset.mem_univ a)))]
          simp [mul_comm]
        change X_n (Y', (0 : ℂ) - ∑ j : Fin n, Y' j * (z • Pi.single a 1) j) =
          B₀ (z • Pi.single a 1, 0) + ∑ k : Fin n, B k (z • Pi.single a 1, 0) *
            X (Y', (0 : ℂ) - ∑ j : Fin n, Y' j * (z • Pi.single a 1) j) k at hsub_z
        rwa [hsum_Y, hB0_z, zero_add] at hsub_z
      let ca : ℂ → (Fin n → ℂ) × ℂ := fun z ↦ (Y', -(Y' a * z))
      have hcurve_a : HasDerivAt ca (0, -Y' a) 0 := by
        let la : ℂ →L[ℂ] (Fin n → ℂ) × ℂ :=
          (ContinuousLinearMap.id ℂ ℂ).smulRight ((0 : Fin n → ℂ), -Y' a)
        have h1 : HasDerivAt (fun z : ℂ ↦ (Y', (0 : ℂ)) + la z) (0, -Y' a) 0 := by
          simpa [la] using (la.hasDerivAt (x := 0)).const_add (Y', (0 : ℂ))
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
          Prod.ext (by simp [la, ca]) (by simp [la, ca, mul_comm]))
      have hd_Za_lhs : HasDerivAt (fun z : ℂ ↦ X_n (Y', -(Y' a * z)))
          (-Y' a * fderiv ℂ X_n (Y', 0) (0, 1)) 0 := by
        have hd0 : HasFDerivAt X_n (fderiv ℂ X_n (Y', 0)) (ca 0) := by
          simp only [ca, mul_zero, neg_zero]
          exact hXn_Y.differentiableAt.hasFDerivAt
        have h1 := hd0.comp_hasDerivAt 0 hcurve_a
        have hsm : ((0 : Fin n → ℂ), -Y' a) = (-Y' a) • ((0 : Fin n → ℂ), (1 : ℂ)) := by
          ext <;> simp
        refine h1.congr_deriv ?_
        rw [hsm, map_smul, smul_eq_mul]
      have hd_Bk_z : ∀ k : Fin n, HasDerivAt (fun z : ℂ ↦ B k (z • Pi.single a 1, 0))
          (M_mat a k) 0 := fun k ↦ by
        let lin_a : ℂ →L[ℂ] (Fin n → ℂ) × ℂ :=
          (ContinuousLinearMap.id ℂ ℂ).smulRight (Pi.single a 1, (0 : ℂ))
        let γa : ℂ → (Fin n → ℂ) × ℂ := fun z ↦ (z • Pi.single a 1, 0)
        have hlin : HasDerivAt γa (Pi.single a 1, 0) 0 := by
          have h1 : HasDerivAt lin_a (Pi.single a 1, 0) 0 := by
            simpa [lin_a] using lin_a.hasDerivAt (x := 0)
          exact h1.congr_of_eventuallyEq
            (Eventually.of_forall fun z ↦ Prod.ext (by simp [lin_a, γa]) (by simp [lin_a, γa]))
        have hd0 : HasFDerivAt (B k) (fderiv ℂ (B k) 0) (γa 0) := by
          simp only [γa, zero_smul, Prod.mk_zero_zero]
          exact (hB_an k).differentiableAt.hasFDerivAt
        exact hd0.comp_hasDerivAt 0 hlin
      have hd_Xk_z : ∀ k : Fin n, DifferentiableAt ℂ (fun z : ℂ ↦ X (Y', -(Y' a * z)) k) 0 :=
        fun k ↦ by
          have hd0 : DifferentiableAt ℂ X (ca 0) := by
            simp only [ca, mul_zero, neg_zero]
            exact hX_Y.differentiableAt
          have hc1 : DifferentiableAt ℂ (X ∘ ca) 0 := hd0.comp 0 hcurve_a.differentiableAt
          exact (ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : Fin n ↦ ℂ) k).differentiableAt.comp 0 hc1
      have hd_Za_rhs : HasDerivAt
          (fun z : ℂ ↦ ∑ k : Fin n, B k (z • Pi.single a 1, 0) * X (Y', -(Y' a * z)) k)
          (∑ k : Fin n, (M_mat a k * X (Y', -(Y' a * 0)) k +
            B k ((0 : ℂ) • Pi.single a 1, 0) * deriv (fun z ↦ X (Y', -(Y' a * z)) k) 0)) 0 :=
        (HasDerivAt.sum fun k _ ↦ (hd_Bk_z k).mul (hd_Xk_z k).hasDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by simp)
      have hu_a := hd_Za_lhs.unique (hd_Za_rhs.congr_of_eventuallyEq hev_Za)
      simp only [mul_zero, neg_zero, zero_smul, Prod.mk_zero_zero, hB_0, zero_mul, add_zero] at hu_a
      rw [hXn_W_val] at hu_a
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      linear_combination -hu_a
    have hMv_cont : Continuous (M_mat.mulVec) := by
      refine continuous_pi fun j ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finset_sum_aux _ fun k _ ↦ continuous_const.mul (continuous_apply k)
    have hlim_Mv : Tendsto M_mat.mulVec (𝓝 0) (𝓝 0) := by
      have hc := hMv_cont.tendsto 0
      rwa [Matrix.mulVec_zero] at hc
    filter_upwards [hlim_Mv.eventually hY'_rel] with v hv
    have hv_inv :
        X (M_mat.mulVec v, 0) = -(1 + ∑ k : Fin n, d_vec k * X (M_mat.mulVec v, 0) k) • v := by
      have h1 := congr_arg M_mat⁻¹.mulVec hv
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM_det_ne),
        Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM_det_ne), Matrix.one_mulVec] at h1
      exact h1
    have hdot : ∑ m : Fin n, d_vec m * X (M_mat.mulVec v, 0) m =
        -(1 + ∑ k : Fin n, d_vec k * X (M_mat.mulVec v, 0) k) * ∑ m : Fin n, d_vec m * v m := by
      conv_lhs => rw [hv_inv]
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hprod_one : (1 + ∑ m : Fin n, d_vec m * v m) *
        (1 + ∑ k : Fin n, d_vec k * X (M_mat.mulVec v, 0) k) = 1 := by
      linear_combination hdot
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    have hXk : X (M_mat.mulVec v, 0) k =
        -(1 + ∑ m : Fin n, d_vec m * X (M_mat.mulVec v, 0) m) * v k := by
      simpa [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hv_inv k
    rw [hXk]
    linear_combination -v k * hprod_one
  -- Step 6: Deduce `W * B k (Z, W) = B₀ (Z, W) * (d_vec k * W + (M_matᵀ.mulVec Z) k)` near `0`.
  have hWB_rel : ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 0, ∀ k : Fin n,
      p.2 * B k p = B₀ p * (d_vec k * p.2 + (M_matᵀ.mulVec p.1) k) := by
    have hZv_ev : ∀ᶠ q : (Fin n → ℂ) × (Fin n → ℂ) in 𝓝 0,
        (1 + ∑ m : Fin n, d_vec m * q.2 m) *
          B₀ (q.1, ∑ m : Fin n, (M_matᵀ.mulVec q.1) m * q.2 m) =
        ∑ m : Fin n, B m (q.1, ∑ r : Fin n, (M_matᵀ.mulVec q.1) r * q.2 r) * q.2 m := by
      let mapZv : (Fin n → ℂ) × (Fin n → ℂ) → (Fin n → ℂ) × (Fin n → ℂ) × ℂ :=
        fun q ↦ (q.1, (M_mat.mulVec q.2, ∑ j : Fin n, (M_mat.mulVec q.2) j * q.1 j))
      have hMv_cont : Continuous (M_mat.mulVec) := by
        refine continuous_pi fun j ↦ ?_
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_finset_sum_aux _ fun k _ ↦ continuous_const.mul (continuous_apply k)
      have hmapZv_cont : Continuous mapZv := by
        refine continuous_fst.prodMk ((hMv_cont.comp continuous_snd).prodMk ?_)
        exact continuous_finset_sum_aux _ fun j _ ↦
          (((continuous_apply j).comp (hMv_cont.comp continuous_snd)).mul
            ((continuous_apply j).comp continuous_fst))
      have hlim_mapZv : Tendsto mapZv (𝓝 0) (𝓝 0) := by
        have hc := hmapZv_cont.tendsto 0
        have hmapZv0 : mapZv 0 = 0 := by simp [mapZv, Matrix.mulVec_zero]
        rwa [hmapZv0] at hc
      have hlim_Mv2 : Tendsto (M_mat.mulVec ∘ Prod.snd)
          (𝓝 (0 : (Fin n → ℂ) × (Fin n → ℂ))) (𝓝 0) := by
        have hc := (hMv_cont.comp continuous_snd).tendsto (0 : (Fin n → ℂ) × (Fin n → ℂ))
        simpa [Matrix.mulVec_zero] using hc
      filter_upwards [hlim_mapZv.eventually hheart,
        hlim_Mv2.eventually hXn_slice0,
        continuousAt_snd.tendsto.eventually hX_slice0] with q hqh hqXn hqX
      have hW_tr : (∑ j : Fin n, (M_mat.mulVec q.2) j * q.1 j) =
          ∑ m : Fin n, (M_matᵀ.mulVec q.1) m * q.2 m := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      dsimp only [mapZv] at hqh
      dsimp only [Function.comp_apply] at hqXn
      rw [sub_self, hqXn, hW_tr] at hqh
      set S := 1 + ∑ m : Fin n, d_vec m * q.2 m
      have hmul := congr_arg (S * ·) hqh
      simp only [mul_zero, mul_add, Finset.mul_sum] at hmul
      have hterm : ∀ k : Fin n,
          S * (B k (q.1, ∑ m : Fin n, (M_matᵀ.mulVec q.1) m * q.2 m) *
            X (M_mat.mulVec q.2, 0) k) =
            -(B k (q.1, ∑ m : Fin n, (M_matᵀ.mulVec q.1) m * q.2 m) * q.2 k) := fun k ↦ by
        have hk := congr_fun hqX k
        simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hk
        calc S * (B k _ * X (M_mat.mulVec q.2, 0) k)
            = B k _ * (S * X (M_mat.mulVec q.2, 0) k) := by ring
          _ = B k _ * (-q.2 k) := by rw [hk]
          _ = -(B k _ * q.2 k) := by ring
      simp_rw [hterm, Finset.sum_neg_distrib] at hmul
      linear_combination -hmul
    exact slope_relation_of_orth_identity hn hB₀_an hB_an hM_det_ne hZv_ev
  exact ⟨N_mat, M_mat, d_vec, hN_det_ne, hM_det_ne, fun _ _ ↦ rfl,
    hfd_β₀_uz, hfd_B₀_Z, hfd_B₀_W, hB₀_zero_ev, hdual_ev, hWB_rel⟩

end AffineLinearGraphing

end PaperLib.Geometry.Complex.CRHypersurface
