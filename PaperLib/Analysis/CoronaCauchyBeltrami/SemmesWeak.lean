module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesQuasisymm
public import PaperLib.Analysis.Complex.GehringReverseHolder
public import TauCeti.Analysis.Complex.Pompeiu.Weak
public import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.MeasureTheory.Function.Lp.Translation
import Mathlib.Analysis.Complex.Liouville

/-!
# Weak Derivatives of ACL Maps and Global Cauchy–Pompeiu Representation

This module connects the planar quasiconformal geometry of `SemmesArea` and `SemmesQuasisymm` to
TauCeti's distributional weak-derivative and Cauchy–Pompeiu infrastructure:

1. **ACL + `W^{1,1}_{loc}` implies weak Fréchet and weak `∂̄` differentiability**:
   any planar map `u : ℂ → ℂ` that is `IsACLOn Ω u`, a.e. `ℝ`-differentiable on `Ω`, and
   locally integrable together with `fderiv ℝ u` has `TauCeti.HasWeakFDerivOn volume Ω u
   (fderiv ℝ u)` and `TauCeti.HasWeakConjWirtingerDerivOn volume Ω u (planarWirtingerDerivBar u)`.
2. **Global Cauchy–Pompeiu representation**: for compactly supported `f ∈ L^p(ℂ)` (`2 < p < ∞`),
   `TauCeti.cauchyTransform f` is continuous on `ℂ`. Combining this with Weyl's lemma and
   Liouville's theorem yields `ρ z = z + TauCeti.cauchyTransform (planarWirtingerDerivBar ρ) z`
   for every compactly supported Beltrami solution `ρ` satisfying Gehring reverse Hölder.
-/

public section

open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal NNReal Topology Distributions

namespace Complex

open PaperLib.Complex

/-! ### 1. Weak Fréchet and `∂̄` Derivatives of ACL Functions -/

section WeakDerivOfACL

/-- Open axis-parallel rectangle `(a₁, b₁) + i (a₂, b₂)` as a bundled `Opens ℂ`. -/
def semmesOpenRect (a₁ b₁ a₂ b₂ : ℝ) : Opens ℂ :=
  ⟨{z : ℂ | a₁ < z.re ∧ z.re < b₁ ∧ a₂ < z.im ∧ z.im < b₂},
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))⟩

private lemma openComplexRect_subset_closedComplexRect (a₁ b₁ a₂ b₂ : ℝ) :
    (semmesOpenRect a₁ b₁ a₂ b₂ : Set ℂ) ⊆ closedComplexRect a₁ b₁ a₂ b₂ := by
  intro z ⟨h1, h2, h3, h4⟩
  exact ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩

private noncomputable def testFunction_slice_re {a₁ b₁ a₂ b₂ : ℝ}
    (φ : 𝓓(semmesOpenRect a₁ b₁ a₂ b₂, ℝ)) (y : ℝ) :
    TestFunction ⟨Ioo a₁ b₁, isOpen_Ioo⟩ ℝ ⊤ := by
  refine ⟨fun x : ℝ ↦ φ ((x : ℂ) + (y : ℂ) * I), ?_, ?_, ?_⟩
  · have haff : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I) :=
      (Complex.ofRealCLM.contDiff.of_le le_top).add contDiff_const
    exact φ.contDiff.comp haff
  · have hK : IsCompact (Complex.re '' tsupport (φ : ℂ → ℝ)) :=
      φ.hasCompactSupport.isCompact.image Complex.continuous_re
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_
    exact ⟨(x : ℂ) + (y : ℂ) * I, subset_tsupport _ hx, by simp⟩
  · have hK : IsCompact (Complex.re '' tsupport (φ : ℂ → ℝ)) :=
      φ.hasCompactSupport.isCompact.image Complex.continuous_re
    have hsub : Complex.re '' tsupport (φ : ℂ → ℝ) ⊆ Ioo a₁ b₁ := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' := φ.tsupport_subset hz
      exact ⟨hz'.1, hz'.2.1⟩
    have hsupp : Function.support (fun x : ℝ ↦ φ ((x : ℂ) + (y : ℂ) * I)) ⊆
        Complex.re '' tsupport (φ : ℂ → ℝ) := fun x hx ↦
      ⟨(x : ℂ) + (y : ℂ) * I, subset_tsupport _ hx, by simp⟩
    exact (closure_minimal hsupp hK.isClosed).trans hsub

private noncomputable def testFunction_slice_im {a₁ b₁ a₂ b₂ : ℝ}
    (φ : 𝓓(semmesOpenRect a₁ b₁ a₂ b₂, ℝ)) (x : ℝ) :
    TestFunction ⟨Ioo a₂ b₂, isOpen_Ioo⟩ ℝ ⊤ := by
  refine ⟨fun y : ℝ ↦ φ ((x : ℂ) + (y : ℂ) * I), ?_, ?_, ?_⟩
  · have haff : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ (x : ℂ) + (y : ℂ) * I) :=
      contDiff_const.add ((Complex.ofRealCLM.contDiff.of_le le_top).mul contDiff_const)
    exact φ.contDiff.comp haff
  · have hK : IsCompact (Complex.im '' tsupport (φ : ℂ → ℝ)) :=
      φ.hasCompactSupport.isCompact.image Complex.continuous_im
    refine HasCompactSupport.of_support_subset_isCompact hK fun y hy ↦ ?_
    exact ⟨(x : ℂ) + (y : ℂ) * I, subset_tsupport _ hy, by simp⟩
  · have hK : IsCompact (Complex.im '' tsupport (φ : ℂ → ℝ)) :=
      φ.hasCompactSupport.isCompact.image Complex.continuous_im
    have hsub : Complex.im '' tsupport (φ : ℂ → ℝ) ⊆ Ioo a₂ b₂ := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' := φ.tsupport_subset hz
      exact ⟨hz'.2.2.1, hz'.2.2.2⟩
    have hsupp : Function.support (fun y : ℝ ↦ φ ((x : ℂ) + (y : ℂ) * I)) ⊆
        Complex.im '' tsupport (φ : ℂ → ℝ) := fun y hy ↦
      ⟨(x : ℂ) + (y : ℂ) * I, subset_tsupport _ hy, by simp⟩
    exact (closure_minimal hsupp hK.isClosed).trans hsub

private lemma lineDeriv_slice_re {a₁ b₁ a₂ b₂ : ℝ}
    (φ : 𝓓(semmesOpenRect a₁ b₁ a₂ b₂, ℝ)) (x y : ℝ) :
    lineDeriv ℝ (testFunction_slice_re φ y : ℝ → ℝ) x 1 =
      lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) 1 x := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt).add_const ((y : ℂ) * I)
  have h2 : HasFDerivAt (φ : ℂ → ℝ) (fderiv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I))
      ((x : ℂ) + (y : ℂ) * I) :=
    (φ.contDiff.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ ((t : ℂ) + (y : ℂ) * I))
      (fderiv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1) x :=
    h2.comp_hasDerivAt x h1
  have hL1 : lineDeriv ℝ (testFunction_slice_re φ y : ℝ → ℝ) x 1 =
      fderiv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 := by
    have hfun : (testFunction_slice_re φ y : ℝ → ℝ) = fun t : ℝ ↦ φ ((t : ℂ) + (y : ℂ) * I) := rfl
    rw [hfun]
    simpa using (hcomp.hasFDerivAt.hasLineDerivAt 1).lineDeriv
  have hL2 : lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 =
      fderiv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 :=
    (h2.hasLineDerivAt 1).lineDeriv
  rw [hL1, hL2]

private lemma lineDeriv_slice_im {a₁ b₁ a₂ b₂ : ℝ}
    (φ : 𝓓(semmesOpenRect a₁ b₁ a₂ b₂, ℝ)) (x y : ℝ) :
    lineDeriv ℝ (testFunction_slice_im φ x : ℝ → ℝ) y 1 =
      lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
    simpa using (((Complex.ofRealCLM.hasFDerivAt (x := y)).hasDerivAt).mul_const I).const_add
      (x : ℂ)
  have h2 : HasFDerivAt (φ : ℂ → ℝ) (fderiv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I))
      ((x : ℂ) + (y : ℂ) * I) :=
    (φ.contDiff.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ ((x : ℂ) + (t : ℂ) * I))
      (fderiv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I) y :=
    h2.comp_hasDerivAt y h1
  have hL1 : lineDeriv ℝ (testFunction_slice_im φ x : ℝ → ℝ) y 1 =
      fderiv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I := by
    have hfun : (testFunction_slice_im φ x : ℝ → ℝ) = fun t : ℝ ↦ φ ((x : ℂ) + (t : ℂ) * I) := rfl
    rw [hfun]
    simpa using (hcomp.hasFDerivAt.hasLineDerivAt 1).lineDeriv
  have hL2 : lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I =
      fderiv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I :=
    (h2.hasLineDerivAt I).lineDeriv
  rw [hL1, hL2]

private lemma hasWeakLineDerivOn_one_openComplexRect {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂) {u : ℂ → ℂ}
    (hu_loc : LocallyIntegrableOn u (semmesOpenRect a₁ b₁ a₂ b₂) volume)
    (hu'_loc : LocallyIntegrableOn (fun z ↦ fderiv ℝ u z 1) (semmesOpenRect a₁ b₁ a₂ b₂) volume)
    (hu_acl : IsACLOn (closedComplexRect a₁ b₁ a₂ b₂) u)
    (hu_diff : ∀ᵐ z ∂volume.restrict (semmesOpenRect a₁ b₁ a₂ b₂), DifferentiableAt ℝ u z) :
    TauCeti.HasWeakLineDerivOn volume (semmesOpenRect a₁ b₁ a₂ b₂) u
      (fun z ↦ fderiv ℝ u z 1) 1 := by
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hu_loc, hu'_loc, ?_⟩
  intro φ
  have hcoe_xy : ∀ p : ℝ × ℝ, measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
    intro ⟨x, y⟩; apply Complex.ext <;> simp [measurableEquivRealProd_symm_apply]
  have hmp : MeasurePreserving measurableEquivRealProd.symm
      (volume.prod volume) (volume : Measure ℂ) := by
    simpa [Measure.volume_eq_prod] using volume_preserving_equiv_real_prod.symm
  have hL_int : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc φ 1
  have hR_int : Integrable (fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ u z 1) volume :=
    φ.integrable_smul hu'_loc
  have hL_prod : Integrable (fun p : ℝ × ℝ ↦
      lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) 1 • u ((p.1 : ℂ) + (p.2 : ℂ) * I))
      (volume.prod volume) := by
    have h := (hmp.integrable_comp_emb measurableEquivRealProd.symm.measurableEmbedding).mpr hL_int
    simpa [Function.comp_def, hcoe_xy] using h
  have hR_prod : Integrable (fun p : ℝ × ℝ ↦
      (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) • fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) 1)
      (volume.prod volume) := by
    have h := (hmp.integrable_comp_emb measurableEquivRealProd.symm.measurableEmbedding).mpr hR_int
    simpa [Function.comp_def, hcoe_xy] using h
  have hL_eq : ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z 1 • u z ∂volume =
      ∫ y : ℝ, ∫ x : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 •
        u ((x : ℂ) + (y : ℂ) * I) := by
    rw [← hmp.integral_comp measurableEquivRealProd.symm.measurableEmbedding]
    simp_rw [hcoe_xy]
    exact integral_prod_symm _ hL_prod
  have hR_eq : ∫ z, (φ : ℂ → ℝ) z • fderiv ℝ u z 1 ∂volume =
      ∫ y : ℝ, ∫ x : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
        fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) 1 := by
    rw [← hmp.integral_comp measurableEquivRealProd.symm.measurableEmbedding]
    simp_rw [hcoe_xy]
    exact integral_prod_symm _ hR_prod
  rw [hL_eq, hR_eq, ← integral_neg]
  have hac_y : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂),
      AbsolutelyContinuousOnInterval (fun x : ℝ ↦ u ((x : ℂ) + (y : ℂ) * I)) a₁ b₁ :=
    (hu_acl a₁ b₁ a₂ b₂ ha₁.le ha₂.le subset_rfl).1
  rw [ae_restrict_iff' measurableSet_Icc] at hac_y
  have hdiff_all : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      ((p.1 : ℂ) + (p.2 : ℂ) * I) ∈ (semmesOpenRect a₁ b₁ a₂ b₂ : Set ℂ) →
        DifferentiableAt ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    rw [ae_restrict_iff' (semmesOpenRect a₁ b₁ a₂ b₂).isOpen.measurableSet] at hu_diff
    have h := hmp.quasiMeasurePreserving.ae hu_diff
    simpa [hcoe_xy] using h
  have hdiff_y : ∀ᵐ y : ℝ ∂volume, ∀ᵐ x : ℝ ∂volume,
      ((x : ℂ) + (y : ℂ) * I) ∈ (semmesOpenRect a₁ b₁ a₂ b₂ : Set ℂ) →
        DifferentiableAt ℝ u ((x : ℂ) + (y : ℂ) * I) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hdiff_all)
  refine integral_congr_ae ?_
  filter_upwards [hac_y, hdiff_y] with y hy_ac hy_diff
  by_cases hy : y ∈ Ioo a₂ b₂
  · have hwk := (hy_ac (Ioo_subset_Icc_self hy)).hasWeakLineDerivOn
    have hid := hwk.integral_lineDeriv_smul_eq_neg_integral_smul (testFunction_slice_re φ y)
    have hlhs : ∫ x : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 •
        u ((x : ℂ) + (y : ℂ) * I) =
        ∫ x : ℝ, lineDeriv ℝ (testFunction_slice_re φ y : ℝ → ℝ) x 1 •
          u ((x : ℂ) + (y : ℂ) * I) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [lineDeriv_slice_re])
    have hrhs : ∫ x : ℝ, (testFunction_slice_re φ y : ℝ → ℝ) x •
        deriv (fun t : ℝ ↦ u ((t : ℂ) + (y : ℂ) * I)) x =
        ∫ x : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
          fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) 1 := by
      refine integral_congr_ae ?_
      filter_upwards [hy_diff] with x hxd
      by_cases hx : x ∈ Ioo a₁ b₁
      · have hmem : ((x : ℂ) + (y : ℂ) * I) ∈ (semmesOpenRect a₁ b₁ a₂ b₂ : Set ℂ) := by
          exact ⟨by simpa using hx.1, by simpa using hx.2,
            by simpa using hy.1, by simpa using hy.2⟩
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) 1 x := by
          simpa using ((Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt).add_const ((y : ℂ) * I)
        have hd : HasDerivAt (fun t : ℝ ↦ u ((t : ℂ) + (y : ℂ) * I))
            (fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) 1) x :=
          (hxd hmem).hasFDerivAt.comp_hasDerivAt x h1
        rw [hd.deriv]
        rfl
      · have hφ0 : (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ?_
          have hrect := φ.tsupport_subset hmem
          exact ⟨by simpa using hrect.1, by simpa using hrect.2.1⟩
        change (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) • _ = _
        simp [hφ0]
    rw [hlhs, hid, hrhs]
  · have hφ0 : ∀ x : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) = 0 := fun x ↦ by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hy ?_
      have hrect := φ.tsupport_subset hmem
      exact ⟨by simpa using hrect.2.2.1, by simpa using hrect.2.2.2⟩
    have hL0 : ∀ x : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) 1 = 0 := fun x ↦ by
      rw [← lineDeriv_slice_re]
      have hfun : (testFunction_slice_re φ y : ℝ → ℝ) = 0 := funext hφ0
      rw [hfun]
      simp
    simp [hφ0, hL0]

private lemma hasWeakLineDerivOn_I_openComplexRect {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ < b₁) (ha₂ : a₂ < b₂) {u : ℂ → ℂ}
    (hu_loc : LocallyIntegrableOn u (semmesOpenRect a₁ b₁ a₂ b₂) volume)
    (hu'_loc : LocallyIntegrableOn (fun z ↦ fderiv ℝ u z I) (semmesOpenRect a₁ b₁ a₂ b₂) volume)
    (hu_acl : IsACLOn (closedComplexRect a₁ b₁ a₂ b₂) u)
    (hu_diff : ∀ᵐ z ∂volume.restrict (semmesOpenRect a₁ b₁ a₂ b₂), DifferentiableAt ℝ u z) :
    TauCeti.HasWeakLineDerivOn volume (semmesOpenRect a₁ b₁ a₂ b₂) u
      (fun z ↦ fderiv ℝ u z I) I := by
  refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance, hu_loc, hu'_loc, ?_⟩
  intro φ
  have hcoe_xy : ∀ p : ℝ × ℝ, measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := by
    intro ⟨x, y⟩; apply Complex.ext <;> simp [measurableEquivRealProd_symm_apply]
  have hmp : MeasurePreserving measurableEquivRealProd.symm
      (volume.prod volume) (volume : Measure ℂ) := by
    simpa [Measure.volume_eq_prod] using volume_preserving_equiv_real_prod.symm
  have hL_int : Integrable (fun z ↦ lineDeriv ℝ (φ : ℂ → ℝ) z I • u z) volume :=
    TauCeti.integrable_lineDeriv_smul_of_locallyIntegrableOn hu_loc φ I
  have hR_int : Integrable (fun z ↦ (φ : ℂ → ℝ) z • fderiv ℝ u z I) volume :=
    φ.integrable_smul hu'_loc
  have hL_prod : Integrable (fun p : ℝ × ℝ ↦
      lineDeriv ℝ (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) I • u ((p.1 : ℂ) + (p.2 : ℂ) * I))
      (volume.prod volume) := by
    have h := (hmp.integrable_comp_emb measurableEquivRealProd.symm.measurableEmbedding).mpr hL_int
    simpa [Function.comp_def, hcoe_xy] using h
  have hR_prod : Integrable (fun p : ℝ × ℝ ↦
      (φ : ℂ → ℝ) ((p.1 : ℂ) + (p.2 : ℂ) * I) • fderiv ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) I)
      (volume.prod volume) := by
    have h := (hmp.integrable_comp_emb measurableEquivRealProd.symm.measurableEmbedding).mpr hR_int
    simpa [Function.comp_def, hcoe_xy] using h
  have hL_eq : ∫ z, lineDeriv ℝ (φ : ℂ → ℝ) z I • u z ∂volume =
      ∫ x : ℝ, ∫ y : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I •
        u ((x : ℂ) + (y : ℂ) * I) := by
    rw [← hmp.integral_comp measurableEquivRealProd.symm.measurableEmbedding]
    simp_rw [hcoe_xy]
    exact integral_prod _ hL_prod
  have hR_eq : ∫ z, (φ : ℂ → ℝ) z • fderiv ℝ u z I ∂volume =
      ∫ x : ℝ, ∫ y : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
        fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) I := by
    rw [← hmp.integral_comp measurableEquivRealProd.symm.measurableEmbedding]
    simp_rw [hcoe_xy]
    exact integral_prod _ hR_prod
  rw [hL_eq, hR_eq, ← integral_neg]
  have hac_x : ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁),
      AbsolutelyContinuousOnInterval (fun y : ℝ ↦ u ((x : ℂ) + (y : ℂ) * I)) a₂ b₂ :=
    (hu_acl a₁ b₁ a₂ b₂ ha₁.le ha₂.le subset_rfl).2
  rw [ae_restrict_iff' measurableSet_Icc] at hac_x
  have hdiff_all : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      ((p.1 : ℂ) + (p.2 : ℂ) * I) ∈ (semmesOpenRect a₁ b₁ a₂ b₂ : Set ℂ) →
        DifferentiableAt ℝ u ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
    rw [ae_restrict_iff' (semmesOpenRect a₁ b₁ a₂ b₂).isOpen.measurableSet] at hu_diff
    have h := hmp.quasiMeasurePreserving.ae hu_diff
    simpa [hcoe_xy] using h
  have hdiff_x : ∀ᵐ x : ℝ ∂volume, ∀ᵐ y : ℝ ∂volume,
      ((x : ℂ) + (y : ℂ) * I) ∈ (semmesOpenRect a₁ b₁ a₂ b₂ : Set ℂ) →
        DifferentiableAt ℝ u ((x : ℂ) + (y : ℂ) * I) :=
    Measure.ae_ae_of_ae_prod hdiff_all
  refine integral_congr_ae ?_
  filter_upwards [hac_x, hdiff_x] with x hx_ac hx_diff
  by_cases hx : x ∈ Ioo a₁ b₁
  · have hwk := (hx_ac (Ioo_subset_Icc_self hx)).hasWeakLineDerivOn
    have hid := hwk.integral_lineDeriv_smul_eq_neg_integral_smul (testFunction_slice_im φ x)
    have hlhs : ∫ y : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I •
        u ((x : ℂ) + (y : ℂ) * I) =
        ∫ y : ℝ, lineDeriv ℝ (testFunction_slice_im φ x : ℝ → ℝ) y 1 •
          u ((x : ℂ) + (y : ℂ) * I) :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [lineDeriv_slice_im])
    have hrhs : ∫ y : ℝ, (testFunction_slice_im φ x : ℝ → ℝ) y •
        deriv (fun t : ℝ ↦ u ((x : ℂ) + (t : ℂ) * I)) y =
        ∫ y : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) •
          fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) I := by
      refine integral_congr_ae ?_
      filter_upwards [hx_diff] with y hyd
      by_cases hy : y ∈ Ioo a₂ b₂
      · have hmem : ((x : ℂ) + (y : ℂ) * I) ∈ (semmesOpenRect a₁ b₁ a₂ b₂ : Set ℂ) := by
          exact ⟨by simpa using hx.1, by simpa using hx.2,
            by simpa using hy.1, by simpa using hy.2⟩
        have h1 : HasDerivAt (fun t : ℝ ↦ (x : ℂ) + (t : ℂ) * I) I y := by
          simpa using (((Complex.ofRealCLM.hasFDerivAt (x := y)).hasDerivAt).mul_const I).const_add
            (x : ℂ)
        have hd : HasDerivAt (fun t : ℝ ↦ u ((x : ℂ) + (t : ℂ) * I))
            (fderiv ℝ u ((x : ℂ) + (y : ℂ) * I) I) y :=
          (hyd hmem).hasFDerivAt.comp_hasDerivAt y h1
        rw [hd.deriv]
        rfl
      · have hφ0 : (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) = 0 := by
          refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hy ?_
          have hrect := φ.tsupport_subset hmem
          exact ⟨by simpa using hrect.2.2.1, by simpa using hrect.2.2.2⟩
        change (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) • _ = _
        simp [hφ0]
    rw [hlhs, hid, hrhs]
  · have hφ0 : ∀ y : ℝ, (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) = 0 := fun y ↦ by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ?_
      have hrect := φ.tsupport_subset hmem
      exact ⟨by simpa using hrect.1, by simpa using hrect.2.1⟩
    have hL0 : ∀ y : ℝ, lineDeriv ℝ (φ : ℂ → ℝ) ((x : ℂ) + (y : ℂ) * I) I = 0 := fun y ↦ by
      rw [← lineDeriv_slice_im]
      have hfun : (testFunction_slice_im φ x : ℝ → ℝ) = 0 := funext hφ0
      rw [hfun]
      simp
    simp [hφ0, hL0]

/-- Any `IsACLOn Ω u` map that is a.e. `ℝ`-differentiable on `Ω` and locally integrable together
with its Fréchet derivative has `fderiv ℝ u` as its weak Fréchet derivative on `Ω`. -/
theorem semmes_weakFDeriv_isACLOn {Ω : Opens ℂ} {u : ℂ → ℂ}
    (hu_loc : LocallyIntegrableOn u Ω volume)
    (hu'_loc : LocallyIntegrableOn (fun z ↦ fderiv ℝ u z) Ω volume)
    (hu_acl : IsACLOn Ω u)
    (hu_diff : ∀ᵐ z ∂volume.restrict Ω, DifferentiableAt ℝ u z) :
    TauCeti.HasWeakFDerivOn volume Ω u (fderiv ℝ u) := by
  have hu'_v : ∀ v : ℂ, LocallyIntegrableOn (fun z ↦ fderiv ℝ u z v) Ω volume := fun v ↦ by
    have heval : ContinuousLinearMap.apply ℝ ℂ v ∘ (fun z ↦ fderiv ℝ u z) =
        fun z ↦ fderiv ℝ u z v := rfl
    rw [← heval]
    exact (ContinuousLinearMap.apply ℝ ℂ v).locallyIntegrableOn_comp hu'_loc
  refine Complex.basisOneI.hasWeakFDerivOn_of_forall hu_loc fun i ↦ ?_
  fin_cases i
  · change TauCeti.HasWeakLineDerivOn volume Ω u
      (fun x ↦ fderiv ℝ u x (Complex.basisOneI 0)) (Complex.basisOneI 0)
    have hb0 : Complex.basisOneI 0 = 1 := by simp
    rw [hb0]
    rw [TauCeti.hasWeakLineDerivOn_iff_locally]
    intro z₀ hz₀
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen z₀ hz₀
    set d := δ / 2
    have hd : 0 < d := by positivity
    have hrect_sub : closedComplexRect (z₀.re - d) (z₀.re + d) (z₀.im - d) (z₀.im + d) ⊆ Ω := by
      intro z ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      refine hball ?_
      rw [mem_ball, dist_eq_norm]
      have hre : |z.re - z₀.re| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
      have him : |z.im - z₀.im| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq : ‖z - z₀‖ ^ 2 ≤ 2 * d ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im]
        have h1 : (z.re - z₀.re) * (z.re - z₀.re) ≤ d ^ 2 := by
          rw [← sq, ← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (z.re - z₀.re)]) hre
        have h2 : (z.im - z₀.im) * (z.im - z₀.im) ≤ d ^ 2 := by
          rw [← sq, ← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (z.im - z₀.im)]) him
        linarith
      have hlt : 2 * d ^ 2 < δ ^ 2 := by simp only [d]; nlinarith
      nlinarith [norm_nonneg (z - z₀)]
    let V := semmesOpenRect (z₀.re - d) (z₀.re + d) (z₀.im - d) (z₀.im + d)
    have hV_sub : (V : Set ℂ) ⊆ Ω :=
      (openComplexRect_subset_closedComplexRect _ _ _ _).trans hrect_sub
    refine ⟨V, ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
    exact hasWeakLineDerivOn_one_openComplexRect (by linarith) (by linarith)
      (hu_loc.mono_set hV_sub) ((hu'_v 1).mono_set hV_sub) (hu_acl.mono hrect_sub)
      (ae_restrict_of_ae_restrict_of_subset hV_sub hu_diff)
  · change TauCeti.HasWeakLineDerivOn volume Ω u
      (fun x ↦ fderiv ℝ u x (Complex.basisOneI 1)) (Complex.basisOneI 1)
    have hb1 : Complex.basisOneI 1 = I := by simp
    rw [hb1]
    rw [TauCeti.hasWeakLineDerivOn_iff_locally]
    intro z₀ hz₀
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen z₀ hz₀
    set d := δ / 2
    have hd : 0 < d := by positivity
    have hrect_sub : closedComplexRect (z₀.re - d) (z₀.re + d) (z₀.im - d) (z₀.im + d) ⊆ Ω := by
      intro z ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      refine hball ?_
      rw [mem_ball, dist_eq_norm]
      have hre : |z.re - z₀.re| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
      have him : |z.im - z₀.im| ≤ d := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq : ‖z - z₀‖ ^ 2 ≤ 2 * d ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im]
        have h1 : (z.re - z₀.re) * (z.re - z₀.re) ≤ d ^ 2 := by
          rw [← sq, ← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (z.re - z₀.re)]) hre
        have h2 : (z.im - z₀.im) * (z.im - z₀.im) ≤ d ^ 2 := by
          rw [← sq, ← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (z.im - z₀.im)]) him
        linarith
      have hlt : 2 * d ^ 2 < δ ^ 2 := by simp only [d]; nlinarith
      nlinarith [norm_nonneg (z - z₀)]
    let V := semmesOpenRect (z₀.re - d) (z₀.re + d) (z₀.im - d) (z₀.im + d)
    have hV_sub : (V : Set ℂ) ⊆ Ω :=
      (openComplexRect_subset_closedComplexRect _ _ _ _).trans hrect_sub
    refine ⟨V, ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
    exact hasWeakLineDerivOn_I_openComplexRect (by linarith) (by linarith)
      (hu_loc.mono_set hV_sub) ((hu'_v I).mono_set hV_sub) (hu_acl.mono hrect_sub)
      (ae_restrict_of_ae_restrict_of_subset hV_sub hu_diff)

/-- Any `IsACLOn Ω u` map that is a.e. `ℝ`-differentiable on `Ω` and locally integrable together
with `fderiv ℝ u` has `planarWirtingerDerivBar u` as its weak `∂̄` derivative on `Ω`. -/
theorem semmes_weakConjWirt_isACLOn {Ω : Opens ℂ} {u : ℂ → ℂ}
    (hu_loc : LocallyIntegrableOn u Ω volume)
    (hu'_loc : LocallyIntegrableOn (fun z ↦ fderiv ℝ u z) Ω volume)
    (hu_acl : IsACLOn Ω u)
    (hu_diff : ∀ᵐ z ∂volume.restrict Ω, DifferentiableAt ℝ u z) :
    TauCeti.HasWeakConjWirtingerDerivOn volume Ω u (planarWirtingerDerivBar u) := by
  have h := (semmes_weakFDeriv_isACLOn hu_loc hu'_loc hu_acl hu_diff).hasWeakConjWirtingerDerivOn
  refine h.congr_ae_deriv (Eventually.of_forall fun z ↦ ?_)
  rw [planarWirtingerDerivBar_eq_fderiv]
  simp [smul_eq_mul]

/-- Every global `K`-quasiconformal homeomorphism `ρ : ℂ ≃ₜ ℂ` has `fderiv ℝ ρ` as its global
weak Fréchet derivative on `ℂ`. -/
theorem hasWeakFDerivOn_of_isQuasiconformalHomeomorphOn {K : ℝ} {ρ : ℂ ≃ₜ ℂ}
    (hqc : IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ) :
    TauCeti.HasWeakFDerivOn volume ⊤ (ρ : ℂ → ℂ) (fderiv ℝ (ρ : ℂ → ℂ)) := by
  have hloc_ρ : LocallyIntegrableOn (ρ : ℂ → ℂ) (⊤ : Opens ℂ) volume :=
    ρ.continuous.locallyIntegrable.locallyIntegrableOn _
  have hloc_Dρ : LocallyIntegrableOn (fun z ↦ fderiv ℝ (ρ : ℂ → ℂ) z) (⊤ : Opens ℂ) volume := by
    rw [Opens.coe_top, locallyIntegrableOn_univ]
    refine locallyIntegrable_iff.mpr fun K₀ hK₀ ↦ ?_
    obtain ⟨r, hr⟩ := hK₀.isBounded.subset_closedBall (0 : ℂ)
    set R := max r 1
    have hsub : K₀ ⊆ axisSquare 0 (2 * R) := by
      intro z hz
      have hzr : ‖z‖ ≤ R := (mem_closedBall_zero_iff.mp (hr hz)).trans (le_max_left _ _)
      rw [mem_axisSquare_iff, sub_zero]
      exact ⟨(Complex.abs_re_le_norm z).trans (by linarith),
        (Complex.abs_im_le_norm z).trans (by linarith)⟩
    have hK_nn : 0 ≤ K := zero_le_one.trans hqc.one_le
    have hsq_int : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ 2)
        (axisSquare 0 (2 * R)) volume := by
      refine ⟨((measurable_fderiv ℝ (ρ : ℂ → ℂ)).norm.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hle : ∫⁻ z in axisSquare 0 (2 * R), ‖‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ 2‖ₑ ∂volume ≤
          ENNReal.ofReal K * volume (ρ '' axisSquare 0 (2 * R)) := by
        calc ∫⁻ z in axisSquare 0 (2 * R), ‖‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ 2‖ₑ ∂volume
            = ∫⁻ z in axisSquare 0 (2 * R), ENNReal.ofReal (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ 2) :=
              lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
          _ ≤ ∫⁻ z in axisSquare 0 (2 * R),
                ENNReal.ofReal K * ENNReal.ofReal (complexJacobian ρ z) := by
              refine lintegral_mono_ae ?_
              have hbel := hqc.2.2.2.2.2.2
              rw [Measure.restrict_univ] at hbel
              filter_upwards [ae_restrict_of_ae hbel] with z hdistz
              rw [← ENNReal.ofReal_mul hK_nn]
              exact ENNReal.ofReal_le_ofReal
                (semmes_norm_sq_le_mul_cJac hqc.one_le hdistz)
          _ = ENNReal.ofReal K * ∫⁻ z in axisSquare 0 (2 * R),
                ENNReal.ofReal (complexJacobian ρ z) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal K * volume (ρ '' axisSquare 0 (2 * R)) :=
              mul_le_mul_of_nonneg_left
                (semmes_lint_cJac_le_vol_img hqc (measurableSet_axisSquare 0 (2 * R)))
                zero_le
      have hcomp_img : IsCompact (ρ '' axisSquare 0 (2 * R)) :=
        (isCompact_axisSquare 0 (2 * R)).image ρ.continuous
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcomp_img.measure_lt_top)
    have hL1_Q : IntegrableOn (fun z ↦ fderiv ℝ (ρ : ℂ → ℂ) z) (axisSquare 0 (2 * R)) volume := by
      have h1 : IntegrableOn (fun z : ℂ ↦ (1 : ℝ) + ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ 2)
          (axisSquare 0 (2 * R)) volume :=
        (integrableOn_const (hs := ((volume_axisSquare 0 (2 * R)).trans_lt
          ENNReal.ofReal_lt_top).ne)).add hsq_int
      refine h1.mono' (measurable_fderiv ℝ (ρ : ℂ → ℂ)).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)
      nlinarith [sq_nonneg (‖fderiv ℝ (ρ : ℂ → ℂ) z‖ - 1)]
    exact hL1_Q.mono_set hsub
  exact semmes_weakFDeriv_isACLOn hloc_ρ hloc_Dρ hqc.isACLOn hqc.ae_differentiableAt

/-- Every global `K`-quasiconformal homeomorphism `ρ : ℂ ≃ₜ ℂ` has `planarWirtingerDerivBar ρ`
as its global weak `∂̄` derivative on `ℂ`. -/
theorem hasWeakConjWirtingerDerivOn_of_isQuasiconformalHomeomorphOn {K : ℝ} {ρ : ℂ ≃ₜ ℂ}
    (hqc : IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ) :
    TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ (ρ : ℂ → ℂ) (planarWirtingerDerivBar ρ) := by
  have h := (hasWeakFDerivOn_of_isQuasiconformalHomeomorphOn hqc).hasWeakConjWirtingerDerivOn
  refine h.congr_ae_deriv (Eventually.of_forall fun z ↦ ?_)
  rw [planarWirtingerDerivBar_eq_fderiv]
  simp [smul_eq_mul]

end WeakDerivOfACL

/-! ### 2. Global Cauchy–Pompeiu Representation for Compact Beltrami Solutions -/

section CauchyPompeiuRepresentation

/-- For compactly supported `f ∈ L^p(ℂ)` (`2 < p < ∞`), `TauCeti.cauchyTransform f` is continuous
on `ℂ`. -/
theorem semmes_cont_cauchyTrans_memLp {f : ℂ → ℂ} {c : ℂ} {r : ℝ} {p q : ℝ≥0∞}
    [p.HolderConjugate q] (hq : q < 2) (hp_top : p ≠ ∞) (hf : MemLp f p volume)
    (hs : Function.support f ⊆ closedBall c r) :
    Continuous (TauCeti.cauchyTransform f) := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := by
    have hinv : p⁻¹ ≤ 1⁻¹ := by
      simpa using
        le_self_add.trans (ENNReal.HolderConjugate.inv_add_inv_eq_one (p := p) (q := q)).le
    exact ENNReal.inv_le_inv.mp hinv
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  have hshift : ∀ h : ℂ, ‖h‖ ≤ 1 →
      TauCeti.cauchyTransform f (w₀ + h) - TauCeti.cauchyTransform f w₀ =
        TauCeti.cauchyTransform (fun z ↦ f (z + h) - f z) w₀ := by
    intro h hh
    have hf_tr : MemLp (fun z ↦ f (z + h)) p volume :=
      hf.comp_measurePreserving (measurePreserving_add_right volume h)
    have hs_tr : Function.support (fun z ↦ f (z + h)) ⊆ closedBall c (r + 1) := by
      intro z hz
      have hzh : z + h ∈ closedBall c r := hs hz
      rw [mem_closedBall, dist_eq_norm] at hzh ⊢
      have htri : ‖z - c‖ ≤ ‖z + h - c‖ + ‖h‖ := by
        calc ‖z - c‖ = ‖(z + h - c) - h‖ := by congr 1; ring
          _ ≤ ‖z + h - c‖ + ‖h‖ := norm_sub_le _ _
      linarith
    have hint1 : Integrable (fun z ↦ (w₀ - z)⁻¹ • f (z + h)) volume :=
      TauCeti.integrable_sub_inv_smul_of_memLp hq hf_tr hs_tr w₀
    have hint2 : Integrable (fun z ↦ (w₀ - z)⁻¹ • f z) volume :=
      TauCeti.integrable_sub_inv_smul_of_memLp hq hf hs w₀
    have hchange : TauCeti.cauchyTransform f (w₀ + h) =
        TauCeti.cauchyTransform (fun z ↦ f (z + h)) w₀ := by
      rw [TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply]
      congr 1
      have hsub := integral_add_right_eq_self (μ := volume) (fun z ↦ (w₀ + h - z)⁻¹ • f z) h
      rw [← hsub]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      have hsubz : w₀ + h - (z + h) = w₀ - z := by ring
      rw [hsubz]
    rw [hchange, TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply,
      TauCeti.cauchyTransform_apply, ← smul_sub, ← integral_sub hint1 hint2]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun z ↦ (smul_sub _ _ _).symm)
  set Ck : ℝ := Real.pi⁻¹ *
    (eLpNorm (TauCeti.truncatedCauchyKernel (r + 1 + dist w₀ c)) q volume).toReal
  have hCk_nn : 0 ≤ Ck := by positivity
  have hlim_eLp : Tendsto (fun h : ℂ ↦
      (eLpNorm (fun z ↦ f (z + h) - f z) p volume).toReal) (𝓝 0) (𝓝 0) := by
    have h0 := hf.tendsto_eLpNorm_comp_add_sub hp1 hp_top
    have h1 : Tendsto (fun h : ℂ ↦ (eLpNorm (fun z ↦ f (z + h) - f z) p volume).toReal)
        (𝓝 0) (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp h0
    rwa [ENNReal.toReal_zero] at h1
  have hlim_prod : Tendsto (fun h : ℂ ↦
      Ck * (eLpNorm (fun z ↦ f (z + h) - f z) p volume).toReal) (𝓝 0) (𝓝 0) := by
    simpa using hlim_eLp.const_mul Ck
  intro ε hε
  have hev1 : ∀ᶠ h : ℂ in 𝓝 0, ‖h‖ ≤ 1 :=
    Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one) fun h hh ↦ by
      simpa [mem_closedBall, dist_zero_right] using hh
  have hev : ∀ᶠ h : ℂ in 𝓝 0, ‖h‖ ≤ 1 ∧
      Ck * (eLpNorm (fun z ↦ f (z + h) - f z) p volume).toReal < ε :=
    hev1.and (hlim_prod.eventually (gt_mem_nhds hε))
  have hev_w : ∀ᶠ w : ℂ in 𝓝 w₀,
      ‖w - w₀‖ ≤ 1 ∧
      Ck * (eLpNorm (fun z ↦ f (z + (w - w₀)) - f z) p volume).toReal < ε := by
    have hsub_tend : Tendsto (fun w : ℂ ↦ w - w₀) (𝓝 w₀) (𝓝 (w₀ - w₀)) :=
      (tendsto_id (x := 𝓝 w₀)).sub (tendsto_const_nhds (x := w₀))
    rw [sub_self] at hsub_tend
    exact hsub_tend.eventually hev
  filter_upwards [hev_w] with w ⟨hw1, hwε⟩
  rw [dist_eq_norm]
  have hweq : w = w₀ + (w - w₀) := by ring
  rw [hweq, hshift (w - w₀) hw1]
  have hf_diff : MemLp (fun z ↦ f (z + (w - w₀)) - f z) p volume :=
    (hf.comp_measurePreserving (measurePreserving_add_right volume (w - w₀))).sub hf
  have hs_diff : Function.support (fun z ↦ f (z + (w - w₀)) - f z) ⊆ closedBall c (r + 1) := by
    intro z hz
    by_cases h1 : f (z + (w - w₀)) ≠ 0
    · have hzh : z + (w - w₀) ∈ closedBall c r := hs h1
      rw [mem_closedBall, dist_eq_norm] at hzh ⊢
      have htri : ‖z - c‖ ≤ ‖z + (w - w₀) - c‖ + ‖w - w₀‖ := by
        calc ‖z - c‖ = ‖(z + (w - w₀) - c) - (w - w₀)‖ := by congr 1; ring
          _ ≤ ‖z + (w - w₀) - c‖ + ‖w - w₀‖ := norm_sub_le _ _
      linarith
    · push Not at h1
      have h2 : f z ≠ 0 := by
        intro hz0; exact hz (by simp [h1, hz0])
      exact closedBall_subset_closedBall (by linarith) (hs h2)
  have hbd := TauCeti.norm_cauchyTransform_le hq hf_diff hs_diff
    (mem_closedBall.mpr le_rfl : w₀ ∈ closedBall c (dist w₀ c))
  exact hbd.trans_lt hwε

/-- **Global Cauchy–Pompeiu representation**: if `u : ℂ → ℂ` is continuous, vanishes at `∞`,
has compactly supported `L^p` (`2 < p < ∞`) weak `∂̄` derivative `f`, then
`u = TauCeti.cauchyTransform f` everywhere on `ℂ`. -/
theorem eq_cauchyTransform_of_hasWeakConjWirtingerDerivOn_compact {u f : ℂ → ℂ} {r : ℝ}
    {p q : ℝ≥0∞} [p.HolderConjugate q] (hq : q < 2) (hp_top : p ≠ ∞)
    (hu_cont : Continuous u) (hu_inf : Tendsto u (cocompact ℂ) (𝓝 0))
    (hwk : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ u f)
    (hf : MemLp f p volume) (hs : Function.support f ⊆ closedBall 0 r) :
    ∀ w : ℂ, u w = TauCeti.cauchyTransform f w := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := by
    have hinv : p⁻¹ ≤ 1⁻¹ := by
      simpa using
        le_self_add.trans (ENNReal.HolderConjugate.inv_add_inv_eq_one (p := p) (q := q)).le
    exact ENNReal.inv_le_inv.mp hinv
  have hfc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) hs
  have hf_int : Integrable f volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) r)) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    have hi : Integrable ((closedBall (0 : ℂ) r).indicator f) volume :=
      (integrable_indicator_iff measurableSet_closedBall).2
        ((hf.restrict (closedBall 0 r)).integrable hp1)
    rwa [indicator_eq_self.2 hs] at hi
  obtain ⟨v, hv_diff, huv_ae⟩ :=
    hwk.exists_differentiableOn_ae_eq_cauchyTransform_add hf_int
  have hv_ent : Differentiable ℂ v := differentiableOn_univ.mp hv_diff
  have hT_cont : Continuous (TauCeti.cauchyTransform f) :=
    semmes_cont_cauchyTrans_memLp hq hp_top hf hs
  have huv_eq : u = TauCeti.cauchyTransform f + v := by
    refine (Continuous.ae_eq_iff_eq volume hu_cont (hT_cont.add hv_ent.continuous)).mp ?_
    simpa only [Opens.coe_top, Measure.restrict_univ] using huv_ae
  have hv_eq : v = fun w ↦ u w - TauCeti.cauchyTransform f w := by
    ext w
    have := congrFun huv_eq w
    simp only [Pi.add_apply] at this
    linear_combination -this
  have hv_inf : Tendsto v (cocompact ℂ) (𝓝 0) := by
    rw [hv_eq]
    have hT_inf : Tendsto (TauCeti.cauchyTransform f) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact hfc.tendsto_cauchyTransform_cobounded hf_int
    simpa only [sub_self] using hu_inf.sub hT_inf
  have hv_bdd : Bornology.IsBounded (Set.range v) := by
    rw [Metric.tendsto_nhds] at hv_inf
    have hev : ∀ᶠ z in cocompact ℂ, ‖v z‖ < 1 := by
      simpa [dist_zero_right] using hv_inf 1 zero_lt_one
    obtain ⟨K, hK, hK_lt⟩ := Filter.hasBasis_cocompact.eventually_iff.mp hev
    have hbdd_K : Bornology.IsBounded (v '' K) := (hK.image hv_ent.continuous).isBounded
    obtain ⟨M, hM⟩ := hbdd_K.subset_closedBall (0 : ℂ)
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max M 1, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [mem_closedBall_zero_iff]
    by_cases hz : z ∈ K
    · exact (mem_closedBall_zero_iff.mp (hM ⟨z, hz, rfl⟩)).trans (le_max_left _ _)
    · exact (hK_lt hz).le.trans (le_max_right _ _)
  have hv_zero : ∀ w : ℂ, v w = 0 := fun w ↦ by
    have hconst : ∀ z : ℂ, v z = v w := fun z ↦ hv_ent.apply_eq_apply_of_bounded hv_bdd z w
    have hlim : Tendsto (fun _ : ℂ ↦ v w) (cocompact ℂ) (𝓝 0) :=
      hv_inf.congr fun z ↦ hconst z
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    have hev : ∀ᶠ _ : ℂ in cocompact ℂ, ‖v w‖ < ε := by
      simpa [dist_zero_right] using Metric.tendsto_nhds.mp hlim ε hε
    obtain ⟨K, hK, hK_lt⟩ := Filter.hasBasis_cocompact.eventually_iff.mp hev
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    let z₀ : ℂ := ((max R 0 + 1 : ℝ) : ℂ)
    have hz₀ : z₀ ∉ K := fun hm ↦ by
      have h1 := mem_closedBall_zero_iff.mp (hR hm)
      have h2 : ‖z₀‖ = max R 0 + 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [le_max_left R 0]
    linarith [hK_lt hz₀]
  intro w
  have := congrFun huv_eq w
  simpa [Pi.add_apply, hv_zero w] using this

/-- **Global Cauchy–Pompeiu representation of a compact Beltrami solution**:
`ρ z = z + TauCeti.cauchyTransform (planarWirtingerDerivBar ρ) z` for every `z ∈ ℂ`. -/
theorem beltrami_eq_id_add_cauchyTransform {k p C_G : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ)
    (hG : SatisfiesGehringReverseHolder p C_G ρ Set.univ) (z : ℂ) :
    ρ z = z + TauCeti.cauchyTransform (planarWirtingerDerivBar ρ) z := by
  have hp : 1 < p := hG.1
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h2p_gt : 2 < 2 * p := by linarith
  have h2p_pos : 0 < 2 * p := by linarith
  set r_conj : ℝ := 2 * p / (2 * p - 1)
  have hr_pos : 0 < r_conj := div_pos h2p_pos (by linarith)
  have hr_lt2 : r_conj < 2 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * p - 1)]
    linarith
  set P : ℝ≥0∞ := ENNReal.ofReal (2 * p)
  set Q : ℝ≥0∞ := ENNReal.ofReal r_conj
  have hPQ : P.HolderConjugate Q := by
    rw [ENNReal.holderConjugate_iff]
    rw [← ENNReal.ofReal_inv_of_pos h2p_pos, ← ENNReal.ofReal_inv_of_pos hr_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr h2p_pos.le) (inv_nonneg.mpr hr_pos.le)]
    have hsum : (2 * p)⁻¹ + r_conj⁻¹ = 1 := by
      simp only [r_conj]; field_simp [h2p_pos.ne', (by linarith : 2 * p - 1 ≠ 0)]; ring
    rw [hsum, ENNReal.ofReal_one]
  have hQ_lt : Q < 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr hr_lt2
  have hP_ne_top : P ≠ ∞ := ENNReal.ofReal_ne_top
  have hP_ne_zero : P ≠ 0 := (ENNReal.ofReal_pos.mpr h2p_pos).ne'
  obtain ⟨R, hR⟩ :=
    hρ.isCompactBeltramiCoeff.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  set R' := max R 1
  have hsupp : Function.support (planarWirtingerDerivBar ρ) ⊆ closedBall 0 R' := by
    intro w hw
    by_contra hnot
    have hnot_tsupp : w ∉ tsupport μ := fun hmem ↦
      hnot (closedBall_subset_closedBall (le_max_left R 1) (hR hmem))
    have hdiffC : DifferentiableAt ℂ (ρ : ℂ → ℂ) w :=
      hρ.differentiableOn_compl_tsupport.differentiableAt
        ((isClosed_tsupport μ).isOpen_compl.mem_nhds hnot_tsupp)
    exact hw (planarWirtingerDerivBar_of_differentiableAt hdiffC)
  have hmemLp : MemLp (planarWirtingerDerivBar ρ) P volume := by
    have hsq_sub : closedBall (0 : ℂ) R' ⊆ axisSquare 0 (2 * R') := by
      intro w hw
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_axisSquare_iff, sub_zero]
      exact ⟨(Complex.abs_re_le_norm w).trans (by linarith),
        (Complex.abs_im_le_norm w).trans (by linarith)⟩
    have hw_int : IntegrableOn (fun w : ℂ ↦ ‖planarWirtingerDeriv ρ w‖ ^ (2 * p))
        (axisSquare 0 (2 * R')) volume :=
      integrableOn_rpow_planarWirtingerDeriv_of_satisfiesGehringReverseHolder hρ hG 0 (2 * R')
    have hk : IsBeltramiCoeff k := hρ.isCompactBeltramiCoeff.isBeltramiCoeff
    have hbar_int : Integrable (fun w : ℂ ↦ ‖planarWirtingerDerivBar ρ w‖ ^ (2 * p)) volume := by
      have hmeas : Measurable (fun w : ℂ ↦ ‖planarWirtingerDerivBar ρ w‖ ^ (2 * p)) :=
        (continuous_norm.measurable.comp (measurable_planarWirtingerDerivBar ρ)).pow_const (2 * p)
      have hind : Integrable ((axisSquare 0 (2 * R')).indicator
          (fun w : ℂ ↦ ‖planarWirtingerDeriv ρ w‖ ^ (2 * p))) volume :=
        (integrable_indicator_iff (measurableSet_axisSquare 0 (2 * R'))).mpr hw_int
      refine hind.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [hρ.ae_planarWirtingerDerivBar_eq,
        hρ.isCompactBeltramiCoeff.ae_norm_le] with w hbel hμ
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      by_cases hw : w ∈ axisSquare 0 (2 * R')
      · rw [indicator_of_mem hw, hbel, norm_mul]
        have h1 : ‖μ w‖ * ‖planarWirtingerDeriv ρ w‖ ≤ ‖planarWirtingerDeriv ρ w‖ := by
          calc ‖μ w‖ * ‖planarWirtingerDeriv ρ w‖
              ≤ k * ‖planarWirtingerDeriv ρ w‖ :=
                mul_le_mul_of_nonneg_right hμ (norm_nonneg _)
            _ ≤ 1 * ‖planarWirtingerDeriv ρ w‖ :=
                mul_le_mul_of_nonneg_right hk.lt_one.le (norm_nonneg _)
            _ = ‖planarWirtingerDeriv ρ w‖ := one_mul _
        exact Real.rpow_le_rpow (by positivity) h1 h2p_pos.le
      · rw [indicator_of_notMem hw]
        have h0 : planarWirtingerDerivBar ρ w = 0 := by
          by_contra hne
          exact hw (hsq_sub (hsupp hne))
        rw [h0, norm_zero, Real.zero_rpow h2p_pos.ne']
    have hmeas_bar : AEStronglyMeasurable (planarWirtingerDerivBar ρ) volume :=
      (measurable_planarWirtingerDerivBar ρ).aestronglyMeasurable
    rw [← integrable_norm_rpow_iff hmeas_bar hP_ne_zero hP_ne_top]
    simpa [P, ENNReal.toReal_ofReal h2p_pos.le, ENNReal.toReal_ofReal hp_pos.le] using hbar_int
  have hwk_id : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ (fun w : ℂ ↦ w) (0 : ℂ → ℂ) := by
    have h := TauCeti.hasWeakConjWirtingerDerivOn_of_contDiffOn (μ := volume) (Ω := ⊤)
      (contDiff_id.contDiffOn : ContDiffOn ℝ 1 (fun w : ℂ ↦ w) (⊤ : Opens ℂ))
    refine h.congr_ae_deriv (Eventually.of_forall fun w ↦ ?_)
    have h0 : planarWirtingerDerivBar (fun w : ℂ ↦ w) w = 0 :=
      planarWirtingerDerivBar_of_differentiableAt differentiableAt_id
    simp [planarWirtingerDerivBar_apply] at h0 ⊢
  have hwk_sub : TauCeti.HasWeakConjWirtingerDerivOn volume ⊤ (fun w : ℂ ↦ ρ w - w)
      (planarWirtingerDerivBar ρ) := by
    have h := (hasWeakConjWirtingerDerivOn_of_isQuasiconformalHomeomorphOn
      hρ.isQuasiconformalHomeomorphOn).sub hwk_id
    exact (h.congr_ae (Eventually.of_forall fun _ ↦ rfl)).congr_ae_deriv
      (Eventually.of_forall fun _ ↦ sub_zero _)
  have hrep := eq_cauchyTransform_of_hasWeakConjWirtingerDerivOn_compact (p := P) (q := Q)
    hQ_lt hP_ne_top (ρ.continuous.sub continuous_id) hρ.tendsto_sub_cocompact hwk_sub hmemLp hsupp z
  simp only [Pi.sub_apply, id_eq] at hrep
  linear_combination hrep

end CauchyPompeiuRepresentation

end Complex
