/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset
public import TauCeti.Geometry.Manifold.Orientation.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.OpenSubset
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Fubini Theorem for Top-Degree Exterior Wedge Products

This module proves Fubini factorization of top-degree differential-form integrals for exterior
wedge products `π₁^* α ∧ π₂^* β` on products of finite-dimensional real normed spaces and their
open subsets, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Geometry.Manifold.integralTopForm_wedge_mpullback_normedSpace`: Fubini factorization
  `∫_{E₁ × E₂} (π₁^* α ∧ π₂^* β) = (∫_{E₁} α) * (∫_{E₂} β)` for integrable top rough forms on
  finite-dimensional real normed spaces `E₁`, `E₂`.
* `PaperLib.Geometry.Manifold.integralTopForm_wedge_mpullback_opens`: Fubini factorization
  `∫_{U × V} (π₁^* α ∧ π₂^* β) = (∫_U α) * (∫_V β)` for compactly supported smooth top forms
  on open subsets `U : Opens E₁` and `V : Opens E₂`.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics,
  vol. 82, Springer-Verlag, New York, 1982, `doi:10.1007/978-1-4757-3951-0`.
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics, vol. 94, Springer-Verlag, New York, 1983, `doi:10.1007/978-1-4757-1799-0`.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics,
  vol. 218, Springer, New York, 2012, `doi:10.1007/978-1-4419-9982-5`.

## Tags

differential forms, integration, Fubini theorem, exterior wedge product, product orientation
-/

open TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace PaperLib.Geometry.Manifold

open TauCeti

noncomputable section

section TopFormFubini

private theorem roughForm_wedge_prod_basis
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {m n : ℕ} (b₁ : Module.Basis (Fin m) ℝ E₁) (b₂ : Module.Basis (Fin n) ℝ E₂)
    (α : RoughForm 𝓘(ℝ, E₁) E₁ ℝ m) (β : RoughForm 𝓘(ℝ, E₂) E₂ ℝ n)
    (x : E₁) (y : E₂) :
    (RoughForm.wedge (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₁) Prod.fst α)
        (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) Prod.snd β)) (x, y)
        ((b₁.prod b₂).reindex finSumFinEquiv) =
      α x b₁ * β y b₂ := by
  classical
  let v : Fin (m + n) → TangentSpace (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (x, y) :=
    fun k ↦ (b₁.prod b₂).reindex finSumFinEquiv k
  have hvL (i : Fin m) : (v (Fin.castAdd n i) : E₁ × E₂) = (b₁ i, 0) := by
    simp [v, Module.Basis.prod_apply, finSumFinEquiv_symm_apply_castAdd]; rfl
  have hvR (j : Fin n) : (v (Fin.natAdd m j) : E₁ × E₂) = (0, b₂ j) := by
    simp [v, Module.Basis.prod_apply, finSumFinEquiv_symm_apply_natAdd]; rfl
  change (RoughForm.wedge (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₁) Prod.fst α)
      (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) Prod.snd β)) (x, y) v =
    α x b₁ * β y b₂
  rw [RoughForm.wedge_apply]
  let embed : Equiv.Perm (Fin m) × Equiv.Perm (Fin n) → Equiv.Perm (Fin (m + n)) :=
    fun τ ↦ Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr τ.1 τ.2)
  have hembed_inj : Function.Injective embed := by
    intro ⟨τ₁, τ₂⟩ ⟨σ₁, σ₂⟩ h
    have hs : Equiv.Perm.sumCongr τ₁ τ₂ = Equiv.Perm.sumCongr σ₁ σ₂ :=
      (Equiv.permCongr finSumFinEquiv).injective h
    refine Prod.ext (Equiv.ext fun i ↦ ?_) (Equiv.ext fun j ↦ ?_)
    · have := Equiv.congr_fun hs (Sum.inl i)
      simpa using this
    · have := Equiv.congr_fun hs (Sum.inr j)
      simpa using this
  let S : Finset (Equiv.Perm (Fin (m + n))) := Finset.univ.image embed
  have hzero_off : ∀ σ : Equiv.Perm (Fin (m + n)), σ ∉ S →
      Equiv.Perm.sign σ •
        ((TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₁) Prod.fst α) (x, y)
            (fun i ↦ v (σ (Fin.castAdd n i))) *
          (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) Prod.snd β) (x, y)
            (fun j ↦ v (σ (Fin.natAdd m j)))) = 0 := by
    intro σ hσ
    by_cases hpres : ∀ i : Fin m, (σ (Fin.castAdd n i)).1 < m
    · exfalso
      have hpresR : ∀ j : Fin n, m ≤ (σ (Fin.natAdd m j)).1 := by
        intro j
        by_contra hlt
        push Not at hlt
        let fL : Fin m → Fin m := fun i ↦ ⟨(σ (Fin.castAdd n i)).1, hpres i⟩
        have hfL_inj : Function.Injective fL := fun i₁ i₂ hi ↦ by
          have hv := congrArg Fin.val hi
          have : σ (Fin.castAdd n i₁) = σ (Fin.castAdd n i₂) := Fin.ext hv
          exact Fin.castAdd_injective m n (σ.injective this)
        have hfL_surj : Function.Surjective fL := Finite.injective_iff_surjective.mp hfL_inj
        obtain ⟨i, hi⟩ := hfL_surj ⟨(σ (Fin.natAdd m j)).1, hlt⟩
        have hv := congrArg Fin.val hi
        have hEq : σ (Fin.castAdd n i) = σ (Fin.natAdd m j) := Fin.ext hv
        have hne : Fin.castAdd n i ≠ Fin.natAdd m j := by
          intro h
          have := congrArg Fin.val h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
        exact hne (σ.injective hEq)
      let fL : Fin m → Fin m := fun i ↦ ⟨(σ (Fin.castAdd n i)).1, hpres i⟩
      have hfL_bij : Function.Bijective fL :=
        Finite.injective_iff_bijective.mp fun i₁ i₂ hi ↦ by
          have hv := congrArg Fin.val hi
          exact Fin.castAdd_injective m n (σ.injective (Fin.ext hv))
      let fR : Fin n → Fin n := fun j ↦ ⟨(σ (Fin.natAdd m j)).1 - m, by
        have := (σ (Fin.natAdd m j)).2; have := hpresR j; omega⟩
      have hfR_bij : Function.Bijective fR :=
        Finite.injective_iff_bijective.mp fun j₁ j₂ hj ↦ by
          have hv1 := congrArg Fin.val hj
          have hp1 := hpresR j₁; have hp2 := hpresR j₂
          have : σ (Fin.natAdd m j₁) = σ (Fin.natAdd m j₂) := Fin.ext (by dsimp [fR] at hv1; omega)
          exact Fin.natAdd_injective n m (σ.injective this)
      let τ₁ : Equiv.Perm (Fin m) := Equiv.ofBijective fL hfL_bij
      let τ₂ : Equiv.Perm (Fin n) := Equiv.ofBijective fR hfR_bij
      apply hσ
      refine Finset.mem_image.mpr ⟨(τ₁, τ₂), Finset.mem_univ _, Equiv.ext fun k ↦ ?_⟩
      rcases Fin.addCases (motive := fun k ↦ embed (τ₁, τ₂) k = σ k)
        (fun i ↦ by
          simp only [embed, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
            Equiv.Perm.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
          exact Fin.ext rfl)
        (fun j ↦ by
          simp only [embed, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
            Equiv.Perm.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
          exact Fin.ext (by dsimp [τ₂, fR]; have := hpresR j; omega)) k with h
      exact h
    · push Not at hpres
      obtain ⟨i₀, hi₀⟩ := hpres
      refine smul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
      rw [mpullback_apply]
      have hcoord : (mfderiv (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₁) Prod.fst (x, y)
          (v (σ (Fin.castAdd n i₀)))) = 0 := by
        rw [mfderiv_fst]
        have hidx : σ (Fin.castAdd n i₀) =
            Fin.natAdd m ⟨(σ (Fin.castAdd n i₀)).1 - m, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hidx, hvR]
        rfl
      exact (α x).map_coord_zero i₀ hcoord
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun σ _ hσ ↦ hzero_off σ hσ),
    Finset.sum_image (fun a _ b _ h ↦ hembed_inj h)]
  have hterm : ∀ τ : Equiv.Perm (Fin m) × Equiv.Perm (Fin n),
      Equiv.Perm.sign (embed τ) •
        ((TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₁) Prod.fst α) (x, y)
            (fun i ↦ v (embed τ (Fin.castAdd n i))) *
          (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) Prod.snd β) (x, y)
            (fun j ↦ v (embed τ (Fin.natAdd m j)))) =
        α x b₁ * β y b₂ := by
    intro ⟨τ₁, τ₂⟩
    have h1 : (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₁) Prod.fst α) (x, y)
        (fun i ↦ v (embed (τ₁, τ₂) (Fin.castAdd n i))) =
        Equiv.Perm.sign τ₁ • α x b₁ := by
      rw [mpullback_apply]
      have harg : (fun i ↦ mfderiv (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₁) Prod.fst (x, y)
          (v (embed (τ₁, τ₂) (Fin.castAdd n i)))) = b₁ ∘ τ₁ := by
        funext i
        simp [embed, hvL, mfderiv_fst, finSumFinEquiv_symm_apply_castAdd]; rfl
      rw [harg]
      exact (α x).toAlternatingMap.map_perm b₁ τ₁
    have h2 : (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) Prod.snd β) (x, y)
        (fun j ↦ v (embed (τ₁, τ₂) (Fin.natAdd m j))) =
        Equiv.Perm.sign τ₂ • β y b₂ := by
      rw [mpullback_apply]
      have harg : (fun j ↦ mfderiv (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) Prod.snd (x, y)
          (v (embed (τ₁, τ₂) (Fin.natAdd m j)))) = b₂ ∘ τ₂ := by
        funext j
        simp [embed, hvR, mfderiv_snd, finSumFinEquiv_symm_apply_natAdd]; rfl
      rw [harg]
      exact (β y).toAlternatingMap.map_perm b₂ τ₂
    have hsgn : Equiv.Perm.sign (embed (τ₁, τ₂)) = Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂ := by
      simp [embed, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
    rw [h1, h2, hsgn, Units.smul_def, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
      zsmul_eq_mul]
    have hsq1 : ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) * ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ₁) with h | h <;> rw [h] <;> norm_num
    have hsq2 : ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) * ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ₂) with h | h <;> rw [h] <;> norm_num
    push_cast
    calc ((Equiv.Perm.sign τ₁ : ℤ) : ℝ) * ((Equiv.Perm.sign τ₂ : ℤ) : ℝ) *
          (((Equiv.Perm.sign τ₁ : ℤ) : ℝ) * α x b₁ * (((Equiv.Perm.sign τ₂ : ℤ) : ℝ) * β y b₂))
        = (((Equiv.Perm.sign τ₁ : ℤ) : ℝ) * ((Equiv.Perm.sign τ₁ : ℤ) : ℝ)) *
          (((Equiv.Perm.sign τ₂ : ℤ) : ℝ) * ((Equiv.Perm.sign τ₂ : ℤ) : ℝ)) *
          (α x b₁ * β y b₂) := by ring
      _ = α x b₁ * β y b₂ := by rw [hsq1, hsq2, one_mul, one_mul]
  rw [Finset.sum_congr rfl (fun τ _ ↦ hterm τ), Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))), one_mul]

/-- **Fubini theorem for exterior wedge products on finite-dimensional normed spaces.**
For integrable top rough forms `α` on `E₁` and `β` on `E₂`, the top-form integral of
`π₁^* α ∧ π₂^* β` with respect to the product orientation equals `(∫_{E₁} α) * (∫_{E₂} β)`. -/
public theorem integralTopForm_wedge_mpullback_normedSpace
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {m n : ℕ}
    (o₁ : Manifold.Orientation 𝓘(ℝ, E₁) E₁ (Fin m))
    (o₂ : Manifold.Orientation 𝓘(ℝ, E₂) E₂ (Fin n))
    (α : RoughForm 𝓘(ℝ, E₁) E₁ ℝ m) (β : RoughForm 𝓘(ℝ, E₂) E₂ ℝ n)
    (hα : IntegrableTopForm α) (hβ : IntegrableTopForm β)
    (hαβ : IntegrableTopForm
      (RoughForm.wedge (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₁) Prod.fst α)
        (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) Prod.snd β))) :
    integralTopForm (o₁.prod o₂)
        (RoughForm.wedge (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₁) Prod.fst α)
          (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) Prod.snd β)) =
      integralTopForm o₁ α * integralTopForm o₂ β := by
  let : MeasurableSpace E₁ := borel E₁
  have : BorelSpace E₁ := ⟨rfl⟩
  let : MeasurableSpace E₂ := borel E₂
  have : BorelSpace E₂ := ⟨rfl⟩
  have hBProd : BorelSpace (E₁ × E₂) := Prod.borelSpace
  induction o₁ using Manifold.Orientation.inductionOn with | h l₁ =>
  induction o₂ using Manifold.Orientation.inductionOn with | h l₂ =>
  let b₁ : Module.Basis (Fin m) ℝ E₁ :=
    Module.finBasisOfFinrankEq ℝ E₁ (by simpa using l₁.card_eq.symm)
  let b₂ : Module.Basis (Fin n) ℝ E₂ :=
    Module.finBasisOfFinrankEq ℝ E₂ (by simpa using l₂.card_eq.symm)
  let b₁₂ : Module.Basis (Fin (m + n)) ℝ (E₁ × E₂) := (b₁.prod b₂).reindex finSumFinEquiv
  have hμ : b₁₂.addHaar = b₁.addHaar.prod b₂.addHaar := by
    rw [Module.Basis.addHaar_reindex, Module.Basis.prod_addHaar]
  rw [Manifold.Orientation.prod_mk,
    integralTopForm_eq_chartIntegral (l₁.prod l₂) _ hαβ (0, 0) (by simp),
    integralTopForm_eq_chartIntegral l₁ α hα 0 (by simp),
    integralTopForm_eq_chartIntegral l₂ β hβ 0 (by simp),
    Manifold.OrientationLift.chartIntegral_eq_integral_mpullback (l₁.prod l₂) _ b₁₂ (0, 0),
    Manifold.OrientationLift.chartIntegral_eq_integral_mpullback l₁ α b₁ 0,
    Manifold.OrientationLift.chartIntegral_eq_integral_mpullback l₂ β b₂ 0]
  have hsgn_basis :
      (_root_.Orientation.signBasis (l₁.prod l₂).modelOrientation b₁₂ : ℝ) =
      (_root_.Orientation.signBasis l₁.modelOrientation b₁ : ℝ) *
        (_root_.Orientation.signBasis l₂.modelOrientation b₂ : ℝ) := by
    rw [Manifold.OrientationLift.prod_modelOrientation,
      _root_.Orientation.signBasis_prod]
    simp
  have htarget₁ : (extChartAt 𝓘(ℝ, E₁) (0 : E₁)).target = Set.univ := by simp
  have htarget₂ : (extChartAt 𝓘(ℝ, E₂) (0 : E₂)).target = Set.univ := by simp
  have htarget₁₂ :
      (extChartAt (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) ((0 : E₁), (0 : E₂))).target = Set.univ := by
    simp
  rw [hsgn_basis, htarget₁, htarget₂, htarget₁₂, Measure.restrict_univ, Measure.restrict_univ,
    Measure.restrict_univ, hμ]
  have hsymm₁ : ∀ x : E₁,
      TauCeti.mpullback 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (extChartAt 𝓘(ℝ, E₁) (0 : E₁)).symm α x b₁ =
        α x b₁ := fun x ↦ by
    have hid : ((extChartAt 𝓘(ℝ, E₁) (0 : E₁)).symm : E₁ → E₁) = id := rfl
    rw [hid, mpullback_id]
  have hsymm₂ : ∀ y : E₂,
      TauCeti.mpullback 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) (extChartAt 𝓘(ℝ, E₂) (0 : E₂)).symm β y b₂ =
        β y b₂ := fun y ↦ by
    have hid : ((extChartAt 𝓘(ℝ, E₂) (0 : E₂)).symm : E₂ → E₂) = id := rfl
    rw [hid, mpullback_id]
  have hsymm₁₂ : ∀ p : E₁ × E₂,
      TauCeti.mpullback 𝓘(ℝ, E₁ × E₂) (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂))
        (extChartAt (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) ((0 : E₁), (0 : E₂))).symm
        (RoughForm.wedge (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₁) Prod.fst α)
          (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) Prod.snd β)) p b₁₂ =
        α p.1 b₁ * β p.2 b₂ := fun ⟨x, y⟩ ↦ by
    have hmf : mfderiv 𝓘(ℝ, E₁ × E₂) (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂))
        (extChartAt (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) ((0 : E₁), (0 : E₂))).symm (x, y) =
        ContinuousLinearMap.id ℝ (E₁ × E₂) := by
      have hfun : ((extChartAt (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) ((0 : E₁), (0 : E₂))).symm :
          E₁ × E₂ → E₁ × E₂) = fun p ↦ (p.1, p.2) :=
        funext fun ⟨_, _⟩ ↦ rfl
      have h1 : HasMFDerivAt 𝓘(ℝ, E₁ × E₂) (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂))
          (fun p : E₁ × E₂ ↦ (p.1, p.2)) (x, y)
          ((ContinuousLinearMap.fst ℝ E₁ E₂).prod (ContinuousLinearMap.snd ℝ E₁ E₂)) :=
        ((ContinuousLinearMap.fst ℝ E₁ E₂).hasFDerivAt (x := (x, y))).hasMFDerivAt.prodMk
          ((ContinuousLinearMap.snd ℝ E₁ E₂).hasFDerivAt (x := (x, y))).hasMFDerivAt
      have hid : ((ContinuousLinearMap.fst ℝ E₁ E₂).prod (ContinuousLinearMap.snd ℝ E₁ E₂)) =
          ContinuousLinearMap.id ℝ (E₁ × E₂) := by
        ext p <;> rfl
      rw [hfun, h1.mfderiv, hid]
    let v : Fin (m + n) → TangentSpace 𝓘(ℝ, E₁ × E₂) (x, y) := fun k ↦ b₁₂ k
    change (TauCeti.mpullback 𝓘(ℝ, E₁ × E₂) (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂))
        (extChartAt (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) ((0 : E₁), (0 : E₂))).symm
        (RoughForm.wedge (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₁) Prod.fst α)
          (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) Prod.snd β)) (x, y)) v =
      α x b₁ * β y b₂
    rw [mpullback_apply, hmf]
    exact roughForm_wedge_prod_basis b₁ b₂ α β x y
  have hsignAt : ∀ p : E₁ × E₂,
      ((l₁.prod l₂).signAt (0, 0)
        ((extChartAt (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) ((0 : E₁), (0 : E₂))).symm p) : ℝ) =
      (l₁.signAt 0 ((extChartAt 𝓘(ℝ, E₁) (0 : E₁)).symm p.1) : ℝ) *
        (l₂.signAt 0 ((extChartAt 𝓘(ℝ, E₂) (0 : E₂)).symm p.2) : ℝ) := fun ⟨x, y⟩ ↦ by
    change ((l₁.prod l₂).signAt (0, 0) (x, y) : ℝ) =
      (l₁.signAt 0 x : ℝ) * (l₂.signAt 0 y : ℝ)
    rw [Manifold.OrientationLift.signAt_of_mem _ (by simp),
      Manifold.OrientationLift.signAt_of_mem _ (by simp),
      Manifold.OrientationLift.signAt_of_mem _ (by simp)]
    have hprod := Manifold.OrientationLift.prod_sign l₁ l₂ (0, 0)
      ⟨x, Set.mem_univ _⟩ ⟨y, Set.mem_univ _⟩
    exact_mod_cast congrArg (fun u : ℤˣ ↦ (u : ℤ)) hprod
  have hfun : (fun p : E₁ × E₂ ↦
      ((l₁.prod l₂).signAt (0, 0)
        ((extChartAt (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) ((0 : E₁), (0 : E₂))).symm p) : ℝ) *
        TauCeti.mpullback 𝓘(ℝ, E₁ × E₂) (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂))
          (extChartAt (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) ((0 : E₁), (0 : E₂))).symm
          (RoughForm.wedge (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₁) Prod.fst α)
            (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) Prod.snd β)) p b₁₂) =
      fun p : E₁ × E₂ ↦
        ((l₁.signAt 0 ((extChartAt 𝓘(ℝ, E₁) (0 : E₁)).symm p.1) : ℝ) * α p.1 b₁) *
          ((l₂.signAt 0 ((extChartAt 𝓘(ℝ, E₂) (0 : E₂)).symm p.2) : ℝ) * β p.2 b₂) := by
    funext p
    rw [hsignAt p, hsymm₁₂ p]
    ring
  let f₁ : E₁ → ℝ := fun x ↦
    (l₁.signAt 0 ((extChartAt 𝓘(ℝ, E₁) (0 : E₁)).symm x) : ℝ) * α x b₁
  let f₂ : E₂ → ℝ := fun y ↦
    (l₂.signAt 0 ((extChartAt 𝓘(ℝ, E₂) (0 : E₂)).symm y) : ℝ) * β y b₂
  simp_rw [hsymm₁, hsymm₂]
  rw [hfun]
  change ((_root_.Orientation.signBasis l₁.modelOrientation b₁ : ℝ) *
        (_root_.Orientation.signBasis l₂.modelOrientation b₂ : ℝ)) *
      (∫ p : E₁ × E₂, f₁ p.1 * f₂ p.2 ∂(b₁.addHaar.prod b₂.addHaar)) =
    ((_root_.Orientation.signBasis l₁.modelOrientation b₁ : ℝ) * ∫ x : E₁, f₁ x ∂b₁.addHaar) *
      ((_root_.Orientation.signBasis l₂.modelOrientation b₂ : ℝ) * ∫ y : E₂, f₂ y ∂b₂.addHaar)
  rw [MeasureTheory.integral_prod_mul]
  ring

/-- **Fubini theorem for exterior wedge products on open subsets of finite-dimensional normed
spaces.** For any compactly supported smooth top forms `α` on `U : Opens E₁` and `β` on
`V : Opens E₂`, `∫_{U × V} (π₁^* α ∧ π₂^* β) = (∫_U α) * (∫_V β)`. -/
public theorem integralTopForm_wedge_mpullback_opens
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {m n : ℕ}
    (o₁ : Manifold.Orientation 𝓘(ℝ, E₁) E₁ (Fin m))
    (o₂ : Manifold.Orientation 𝓘(ℝ, E₂) E₂ (Fin n))
    (U : Opens E₁) (V : Opens E₂)
    (α : compactlySupportedForms 𝓘(ℝ, E₁) U m)
    (β : compactlySupportedForms 𝓘(ℝ, E₂) V n) :
    integralTopForm ((o₁.restrict U).prod (o₂.restrict V))
        (SmoothForm.wedge
          (SmoothForm.mpullback (I := 𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (I' := 𝓘(ℝ, E₁))
            Prod.fst contMDiff_fst α.1)
          (SmoothForm.mpullback (I := 𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (I' := 𝓘(ℝ, E₂))
            Prod.snd contMDiff_snd β.1)).1 =
      integralTopForm (o₁.restrict U) α.1.1 * integralTopForm (o₂.restrict V) β.1.1 := by
  classical
  let α' : RoughForm 𝓘(ℝ, E₁) E₁ ℝ m := fun x ↦ if hx : x ∈ U then α.1.1 ⟨x, hx⟩ else 0
  let β' : RoughForm 𝓘(ℝ, E₂) E₂ ℝ n := fun y ↦ if hy : y ∈ V then β.1.1 ⟨y, hy⟩ else 0
  have hα'_supp : _root_.tsupport (α := E₁ [⋀^Fin m]→L[ℝ] ℝ) α' ⊆ (U : Set E₁) := by
    have hK : IsCompact ((Subtype.val : U → E₁) ''
        _root_.tsupport (α := E₁ [⋀^Fin m]→L[ℝ] ℝ) α.1.1) :=
      ((mem_compactlySupportedForms 𝓘(ℝ, E₁)).mp α.2).image continuous_subtype_val
    refine (closure_minimal (fun x hx ↦ ?_) hK.isClosed).trans (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    have hx' : α' x ≠ 0 := hx
    by_cases hxU : x ∈ U
    · simp only [α', hxU, ↓reduceDIte] at hx'
      exact ⟨⟨x, hxU⟩, subset_tsupport _ hx', rfl⟩
    · simp only [α', hxU, ↓reduceDIte] at hx'
      exact False.elim (hx' rfl)
  have hβ'_supp : _root_.tsupport (α := E₂ [⋀^Fin n]→L[ℝ] ℝ) β' ⊆ (V : Set E₂) := by
    have hK : IsCompact ((Subtype.val : V → E₂) ''
        _root_.tsupport (α := E₂ [⋀^Fin n]→L[ℝ] ℝ) β.1.1) :=
      ((mem_compactlySupportedForms 𝓘(ℝ, E₂)).mp β.2).image continuous_subtype_val
    refine (closure_minimal (fun y hy ↦ ?_) hK.isClosed).trans (by rintro _ ⟨v, -, rfl⟩; exact v.2)
    have hy' : β' y ≠ 0 := hy
    by_cases hyV : y ∈ V
    · simp only [β', hyV, ↓reduceDIte] at hy'
      exact ⟨⟨y, hyV⟩, subset_tsupport _ hy', rfl⟩
    · simp only [β', hyV, ↓reduceDIte] at hy'
      exact False.elim (hy' rfl)
  have hα'_pull : TauCeti.mpullback 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (Subtype.val : U → E₁) α' = α.1.1 := by
    funext x; ext v
    rw [mpullback_apply]
    have hmf : mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (Subtype.val : U → E₁) x =
        ContinuousLinearMap.id ℝ E₁ := by
      ext w
      change mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (Subtype.val : U → E₁) x w = w
      rw [Manifold.mfderiv_subtype_val]
      exact Manifold.tangentSpaceOpenEquiv_apply _ _
    rw [hmf]
    change α' x.1 v = α.1.1 x v
    simp [α', x.2]; rfl
  have hβ'_pull : TauCeti.mpullback 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) (Subtype.val : V → E₂) β' = β.1.1 := by
    funext y; ext v
    rw [mpullback_apply]
    have hmf : mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) (Subtype.val : V → E₂) y =
        ContinuousLinearMap.id ℝ E₂ := by
      ext w
      change mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) (Subtype.val : V → E₂) y w = w
      rw [Manifold.mfderiv_subtype_val]
      exact Manifold.tangentSpaceOpenEquiv_apply _ _
    rw [hmf]
    change β' y.1 v = β.1.1 y v
    simp [β', y.2]; rfl
  have hα_int : IntegrableTopForm α.1.1 :=
    α.1.isSmoothForm.integrableTopForm ((mem_compactlySupportedForms 𝓘(ℝ, E₁)).mp α.2)
      (Module.finBasisOfFinrankEq ℝ E₁ (by simpa using o₁.card_eq.symm))
  have hβ_int : IntegrableTopForm β.1.1 :=
    β.1.isSmoothForm.integrableTopForm ((mem_compactlySupportedForms 𝓘(ℝ, E₂)).mp β.2)
      (Module.finBasisOfFinrankEq ℝ E₂ (by simpa using o₂.card_eq.symm))
  have hα'_int : IntegrableTopForm α' :=
    (U.integrableTopForm_mpullback_subtypeVal_iff hα'_supp).mp (hα'_pull ▸ hα_int)
  have hβ'_int : IntegrableTopForm β' :=
    (V.integrableTopForm_mpullback_subtypeVal_iff hβ'_supp).mp (hβ'_pull ▸ hβ_int)
  let ω' : RoughForm (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (E₁ × E₂) ℝ (m + n) :=
    RoughForm.wedge (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₁) Prod.fst α')
      (TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) Prod.snd β')
  let ι : U × V → E₁ × E₂ := Prod.map Subtype.val Subtype.val
  have hι_open : Topology.IsOpenEmbedding ι := U.isOpenEmbedding'.prodMap V.isOpenEmbedding'
  let ωProd := SmoothForm.wedge
    (SmoothForm.mpullback (I := 𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (I' := 𝓘(ℝ, E₁))
      Prod.fst contMDiff_fst α.1)
    (SmoothForm.mpullback (I := 𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (I' := 𝓘(ℝ, E₂))
      Prod.snd contMDiff_snd β.1)
  have hι_pull : TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) ι ω' =
      ωProd.1 := by
    rw [SmoothForm.coe_wedge, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
      TauCeti.mpullback_wedge,
      ← TauCeti.mpullback_comp
        (((contMDiff_subtype_val (n := ∞)).prodMap
          (contMDiff_subtype_val (n := ∞))).mdifferentiable (by simp))
        mdifferentiable_fst,
      ← TauCeti.mpullback_comp
        (((contMDiff_subtype_val (n := ∞)).prodMap
          (contMDiff_subtype_val (n := ∞))).mdifferentiable (by simp))
        mdifferentiable_snd]
    have hL : TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₁) (Prod.fst ∘ ι) α' =
        TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₁) Prod.fst α.1.1 := by
      rw [← hα'_pull,
        ← TauCeti.mpullback_comp mdifferentiable_fst
          ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))]
      rfl
    have hR : TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) (Prod.snd ∘ ι) β' =
        TauCeti.mpullback (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) Prod.snd β.1.1 := by
      rw [← hβ'_pull,
        ← TauCeti.mpullback_comp mdifferentiable_snd
          ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))]
      rfl
    rw [hL, hR]
  have hω'_supp : _root_.tsupport (α := (E₁ × E₂) [⋀^Fin (m + n)]→L[ℝ] ℝ) ω' ⊆ Set.range ι := by
    intro ⟨x, y⟩ hpt
    dsimp only [ω'] at hpt
    rw [RoughForm.wedge_def] at hpt
    have hL := RoughForm.tsupport_mpullback_subset_preimage continuous_fst α'
      (RoughForm.tsupport_wedgeWith_subset_left _ _ _ hpt)
    have hR := RoughForm.tsupport_mpullback_subset_preimage continuous_snd β'
      (RoughForm.tsupport_wedgeWith_subset_right _ _ _ hpt)
    exact ⟨(⟨x, hα'_supp hL⟩, ⟨y, hβ'_supp hR⟩), rfl⟩
  have hω_supp : IsCompact (_root_.tsupport (α := (E₁ × E₂) [⋀^Fin (m + n)]→L[ℝ] ℝ) ωProd.1) := by
    refine (((mem_compactlySupportedForms 𝓘(ℝ, E₁)).mp α.2).prod
      ((mem_compactlySupportedForms 𝓘(ℝ, E₂)).mp β.2)).of_isClosed_subset
      (isClosed_tsupport _) fun ⟨x, y⟩ hpt ↦ ?_
    rw [SmoothForm.coe_wedge, RoughForm.wedge_def] at hpt
    have hL := RoughForm.tsupport_wedgeWith_subset_left _ _ _ hpt
    have hR := RoughForm.tsupport_wedgeWith_subset_right _ _ _ hpt
    rw [SmoothForm.coe_mpullback] at hL hR
    exact ⟨RoughForm.tsupport_mpullback_subset_preimage continuous_fst α.1.1 hL,
      RoughForm.tsupport_mpullback_subset_preimage continuous_snd β.1.1 hR⟩
  have hω_int : IntegrableTopForm ωProd.1 :=
    ωProd.isSmoothForm.integrableTopForm hω_supp
      (((Module.finBasisOfFinrankEq ℝ E₁ (by simpa using o₁.card_eq.symm)).prod
        (Module.finBasisOfFinrankEq ℝ E₂ (by simpa using o₂.card_eq.symm))).reindex
        finSumFinEquiv)
  have hω'_int : IntegrableTopForm ω' := by
    refine (hι_open.integrableTopForm_mpullback_iff (fun p ↦ ?_) rfl hω'_supp).mp
      (hι_pull.symm ▸ hω_int)
    refine ⟨ContinuousLinearEquiv.refl ℝ (E₁ × E₂), ?_⟩
    rw [mfderiv_prodMap
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) p.1)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) p.2)]
    apply ContinuousLinearMap.ext
    intro v
    let v₁ : TangentSpace 𝓘(ℝ, E₁) p.1 := v.1
    let v₂ : TangentSpace 𝓘(ℝ, E₂) p.2 := v.2
    refine Prod.ext ?_ ?_
    · change v₁ = mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) (Subtype.val : U → E₁) p.1 v₁
      rw [Manifold.mfderiv_subtype_val]
      exact (Manifold.tangentSpaceOpenEquiv_apply _ _).symm
    · change v₂ = mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) (Subtype.val : V → E₂) p.2 v₂
      rw [Manifold.mfderiv_subtype_val]
      exact (Manifold.tangentSpaceOpenEquiv_apply _ _).symm
  have hι_op : ∀ p : U × V,
      Manifold.Orientation.IsOrientationPreservingAt
        ((o₁.restrict U).prod (o₂.restrict V)) (o₁.prod o₂) ι p := fun p ↦
    (o₁.isOrientationPreservingAt_restrict U p.1).prodMap
      (o₂.isOrientationPreservingAt_restrict V p.2)
  rw [← hι_pull, hι_open.integralTopForm_mpullback_of_isOrientationPreservingAt hι_op hω'_supp,
    ← hα'_pull, integralTopForm_mpullback_subtypeVal o₁ U hα'_supp,
    ← hβ'_pull, integralTopForm_mpullback_subtypeVal o₂ V hβ'_supp]
  exact integralTopForm_wedge_mpullback_normedSpace o₁ o₂ α' β' hα'_int hβ'_int hω'_int

end TopFormFubini

end

end PaperLib.Geometry.Manifold
