/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import PaperLib.Analysis.UnboundedOperator.SpectralCalculus
public import Mathlib.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Position, Momentum, and Weyl Canonical Commutation Relations on $L^2(\mathbb{R}^d)$

This module formalizes the unbounded position operators $Q_j$ and momentum operators $P_j$
($j \in \{0, \dots, d - 1\}$) on $\mathcal{H}_d = L^2(\mathbb{R}^d; \mathbb{C})$, their
Schwartz-space differential action and Heisenberg canonical commutation relation
$[Q_j, P_k] = i \delta_{jk}$, the strongly continuous unitary Weyl groups $U_j(t) = \exp(i t Q_j)$
and $V_j(t) = \exp(i t P_j)$, the identification of $V_j(t)$ with spatial translation by $t e_j$,
the Weyl canonical commutation relations $U_j(s) V_j(t) = e^{-i s t} V_j(t) U_j(s)$ (including
$\pi$-anticommutation), the bounded cosine observables $A_j = \cos(a Q_j)$ and
$B_j = \cos((\pi / a) P_j)$ forming a Clifton--Myrvold algebra, and non-vacuity witnesses on
$L^2(\mathbb{R})$ and $L^2(\mathbb{R}^2)$.

## Main declarations

- **Configuration space, position, and momentum operators**: `WeylCCR.ConfigL2`,
  `WeylCCR.ConfigL2_def`, `WeylCCR.positionOp`, `WeylCCR.positionOp_def`,
  `WeylCCR.mem_positionOp_domain_iff`, `WeylCCR.coeFn_positionOp_apply`,
  `WeylCCR.isSelfAdjoint_positionOp`, `WeylCCR.positionOp_isClosed`,
  `WeylCCR.positionOp_denseDomain`, `WeylCCR.spectrum_positionOp`,
  `WeylCCR.isPurelyAbsolutelyContinuousOn_positionOp`,
  `WeylCCR.purePointSubspace_positionOp_eq_bot`, `WeylCCR.no_eigenvalue_positionOp`,
  `WeylCCR.momentumOp`, `WeylCCR.momentumOp_def`, `WeylCCR.mem_momentumOp_domain_iff`,
  `WeylCCR.fourier_momentumOp_apply_ae`, `WeylCCR.isSelfAdjoint_momentumOp`,
  `WeylCCR.momentumOp_isClosed`, `WeylCCR.momentumOp_denseDomain`,
  `WeylCCR.spectrum_momentumOp`, `WeylCCR.isPurelyAbsolutelyContinuousOn_momentumOp`,
  `WeylCCR.purePointSubspace_momentumOp_eq_bot`.
- **Schwartz domain and differential action**: `WeylCCR.schwartz_mem_positionOp_domain`,
  `WeylCCR.coeFn_positionOp_schwartz`, `WeylCCR.schwartz_mem_momentumOp_domain`,
  `WeylCCR.coeFn_momentumOp_schwartz`, `WeylCCR.positionOp_momentumOp_commutator_schwartz`.
- **Weyl unitary groups**: `WeylCCR.weylPosition`, `WeylCCR.weylPosition_def`,
  `WeylCCR.weylPosition_apply_ae`, `WeylCCR.weylPosition_zero`, `WeylCCR.weylPosition_add`,
  `WeylCCR.adjoint_weylPosition`, `WeylCCR.weylPosition_mem_unitary`,
  `WeylCCR.norm_weylPosition_apply`, `WeylCCR.inner_weylPosition_apply`,
  `WeylCCR.commute_weylPosition`, `WeylCCR.weylMomentum`, `WeylCCR.weylMomentum_def`,
  `WeylCCR.weylMomentum_zero`, `WeylCCR.weylMomentum_add`, `WeylCCR.adjoint_weylMomentum`,
  `WeylCCR.weylMomentum_mem_unitary`, `WeylCCR.norm_weylMomentum_apply`,
  `WeylCCR.inner_weylMomentum_apply`, `WeylCCR.commute_weylMomentum`,
  `WeylCCR.complexGenerator_pvmUnitaryGroup_positionOp`,
  `WeylCCR.complexGenerator_pvmUnitaryGroup_momentumOp`.
- **Spatial translations and Weyl CCR**: `WeylCCR.translateConfig`, `WeylCCR.translateConfig_def`,
  `WeylCCR.coeFn_translateConfig_ae`, `WeylCCR.translateConfig_zero`,
  `WeylCCR.translateConfig_add`, `WeylCCR.translateConfig_symm`,
  `WeylCCR.weylMomentum_eq_translateConfig`, `WeylCCR.weylMomentum_apply_ae`,
  `WeylCCR.weylPosition_mul_weylMomentum`, `WeylCCR.weylMomentum_mul_weylPosition`,
  `WeylCCR.weylPosition_mul_weylMomentum_pi`, `WeylCCR.commute_weylPosition_weylMomentum_of_ne`.
- **Cosine observables (Clifton--Myrvold algebra) & witnesses**: `WeylCCR.cosPositionOp`,
  `WeylCCR.cosPositionOp_def`, `WeylCCR.cosPositionOp_apply_ae`,
  `WeylCCR.isSelfAdjoint_cosPositionOp`, `WeylCCR.cosPositionOp_eq_borelFunc`,
  `WeylCCR.cosMomentumOp`, `WeylCCR.cosMomentumOp_def`, `WeylCCR.cosMomentumOp_apply_ae`,
  `WeylCCR.isSelfAdjoint_cosMomentumOp`, `WeylCCR.cosMomentumOp_eq_borelFunc`,
  `WeylCCR.commute_cosPositionOp`, `WeylCCR.commute_cosMomentumOp`,
  `WeylCCR.commute_cosPositionOp_cosMomentumOp_of_ne`,
  `WeylCCR.cosPositionOp_mul_cosMomentumOp_pi_div`, `WeylCCR.cliftonMyrvold_commute_and_neg`,
  `WeylCCR.nontrivial_configL2`, `WeylCCR.exists_weylCCR_witness`,
  `WeylCCR.exists_cliftonMyrvold_witness`.

## References

- M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Section VIII.5.
- K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer GTM 265 (2012),
  Chapters 4--5 and 13.
- R. K. Clifton and W. C. Myrvold, *Nonlocality in quantum mechanics*, in *Handbook of
  Philosophy of Science: Philosophy of Physics* (2007).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal FourierTransform InnerProductSpace LinearPMap
open scoped RealInnerProductSpace SchwartzMap

namespace WeylCCR

/-! ### 1. Configuration Space, Position, and Momentum Operators -/

section ConfigAndOperators

/-- The configuration Hilbert space $L^2(\mathbb{R}^d; \mathbb{C})$ with respect to Lebesgue
measure on `EuclideanSpace ℝ (Fin d)`. -/
abbrev ConfigL2 (d : ℕ) : Type := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- Definitional expansion of `ConfigL2`. -/
theorem ConfigL2_def (d : ℕ) :
    ConfigL2 d = Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := (rfl)

private lemma map_coordProj_absolutelyContinuous (d : ℕ) (j : Fin d) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).map (fun x ↦ x j) ≪ volume := by
  rcases d with _ | n
  · exact j.elim0
  · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
    have hcomp : (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x j) =
        Prod.fst ∘ (fun y : Fin (n + 1) → ℝ ↦ e y) ∘ WithLp.ofLp := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop),
      (PiLp.volume_preserving_ofLp (Fin (n + 1))).map_eq,
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).map_eq,
      Measure.volume_eq_prod ℝ (Fin n → ℝ), Measure.map_fst_prod]
    exact Measure.smul_absolutelyContinuous

private lemma map_scaleCoord_absolutelyContinuous (d : ℕ) (j : Fin d) {c : ℝ} (hc : c ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).map (fun x ↦ c * x j) ≪ volume := by
  have hcomp : (fun x : EuclideanSpace ℝ (Fin d) ↦ c * x j) =
      (fun y : ℝ ↦ c * y) ∘ (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_mul c) (by fun_prop)]
  refine ((map_coordProj_absolutelyContinuous d j).map (measurable_const_mul c)).trans
    (Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_)
  rw [Measure.map_apply (measurable_const_mul c) hB]
  let g : ℝ → ℝ := fun y ↦ c⁻¹ * y
  have hsub : (fun y : ℝ ↦ c * y) ⁻¹' B ⊆ g '' B := fun y hy ↦
    ⟨c * y, hy, by simp [g, inv_mul_cancel_left₀ hc]⟩
  exact measure_mono_null hsub (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume (by fun_prop : Differentiable ℝ g).differentiableOn hB0)

private lemma essentialRange_scaleCoord (d : ℕ) (j : Fin d) {c : ℝ} (hc : c ≠ 0) :
    MeasureTheory.essentialRange volume (fun x : EuclideanSpace ℝ (Fin d) ↦ c * x j) =
      Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun r ↦ ?_
  rw [MeasureTheory.mem_essentialRange_iff]
  intro ε hε
  exact ((isOpen_lt (by fun_prop) continuous_const).measure_pos volume
    ⟨(r / c) • EuclideanSpace.single j (1 : ℝ), by
      simp [PiLp.smul_apply, mul_div_cancel₀ r hc, hε]⟩).ne'

private lemma realSpectralPVM_mulRealLp_eq (d : ℕ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) :
    (MeasureTheory.mulRealLp volume f).realSpectralPVM
        (MeasureTheory.isSelfAdjoint_mulRealLp volume f hf.aemeasurable) =
      MeasureTheory.mulRealLpPVM volume f hf := by
  symm
  refine LinearPMap.eq_realSpectralPVM_of_integral_resolvent
    (MeasureTheory.isSelfAdjoint_mulRealLp volume f hf.aemeasurable)
    (hz := show (-Complex.I).im ≠ 0 by simp) ?_
  exact (MeasureTheory.resolvent_mulRealLp_eq_integral_mulRealLpPVM volume f hf (by simp)).symm

private lemma resolventSet_subset_unitaryConj {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (U : H ≃ₗᵢ[ℂ] H') (A : H →ₗ.[ℂ] H) :
    A.resolventSet ⊆ (LinearPMap.unitaryConj U A).resolventSet := by
  intro z hz
  have hmem : ∀ y : H', U.symm (U.conjStarAlgEquiv (A.resolvent z) y) ∈ A.domain := fun y ↦ by
    simpa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply] using
      LinearPMap.resolvent_mem_domain hz (U.symm y)
  refine LinearPMap.IsResolventAt.mem_resolventSet ⟨fun y ↦
    (LinearPMap.mem_unitaryConj_domain_iff).2 (hmem y), fun y ↦ ?_, fun x ↦ ?_⟩
  · have hsub_dom :
        (⟨U.symm (U.conjStarAlgEquiv (A.resolvent z) y), hmem y⟩ : A.domain) =
          ⟨A.resolvent z (U.symm y), LinearPMap.resolvent_mem_domain hz (U.symm y)⟩ :=
      Subtype.ext (by simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply])
    rw [LinearPMap.unitaryConj_apply, hsub_dom]
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    rw [← U.map_smul, ← U.map_sub, LinearPMap.smul_sub_apply_resolvent hz, U.apply_symm_apply]
  · simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearPMap.unitaryConj_apply]
    rw [U.symm.map_sub, U.symm.map_smul, U.symm_apply_apply]
    set w : A.domain :=
      ⟨U.symm (x : H'), (LinearPMap.mem_unitaryConj_domain_iff (U := U) (A := A)).1 x.2⟩
    change U (A.resolvent z (z • (w : H) - A w)) = (x : H')
    rw [LinearPMap.resolvent_smul_sub_apply hz w, U.apply_symm_apply]

private lemma spectrum_unitaryConj {H H' : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (U : H ≃ₗᵢ[ℂ] H') (A : H →ₗ.[ℂ] H) :
    (LinearPMap.unitaryConj U A).spectrum = A.spectrum := by
  have hres : (LinearPMap.unitaryConj U A).resolventSet = A.resolventSet := by
    refine subset_antisymm (fun z hz ↦ ?_) (resolventSet_subset_unitaryConj U A)
    have hz' := resolventSet_subset_unitaryConj U.symm (LinearPMap.unitaryConj U A) hz
    rwa [LinearPMap.unitaryConj_symm_unitaryConj] at hz'
  ext z; simp only [LinearPMap.mem_spectrum_iff, hres]

/-- The $j$-th coordinate multiplication **position operator** $Q_j$ on
$L^2(\mathbb{R}^d; \mathbb{C})$. -/
def positionOp (d : ℕ) (j : Fin d) : ConfigL2 d →ₗ.[ℂ] ConfigL2 d :=
  MeasureTheory.mulRealLp volume (fun x : EuclideanSpace ℝ (Fin d) ↦ x j)

/-- Definitional expansion of `positionOp`. -/
theorem positionOp_def (d : ℕ) (j : Fin d) :
    positionOp d j = MeasureTheory.mulRealLp volume (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) :=
  (rfl)

/-- Membership in `(positionOp d j).domain` is square-integrability of $x \mapsto x_j \psi(x)$. -/
@[simp, grind =]
theorem mem_positionOp_domain_iff (d : ℕ) (j : Fin d) (ψ : ConfigL2 d) :
    ψ ∈ (positionOp d j).domain ↔
      MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j : ℂ) * ψ x) 2 volume :=
  MeasureTheory.mem_mulRealLp_domain_iff volume _ ψ

/-- Pointwise almost-everywhere action of `positionOp d j`. -/
theorem coeFn_positionOp_apply (d : ℕ) (j : Fin d) (ψ : (positionOp d j).domain) :
    ⇑(positionOp d j ψ) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin d) ↦ (x j : ℂ) * (ψ : ConfigL2 d) x :=
  MeasureTheory.coeFn_mulRealLp_apply volume _ ψ

/-- Each position operator `positionOp d j` is self-adjoint on `ConfigL2 d`. -/
theorem isSelfAdjoint_positionOp (d : ℕ) (j : Fin d) : IsSelfAdjoint (positionOp d j) :=
  MeasureTheory.isSelfAdjoint_mulRealLp volume _ (by fun_prop)

/-- Each position operator `positionOp d j` is a closed operator. -/
theorem positionOp_isClosed (d : ℕ) (j : Fin d) : (positionOp d j).IsClosed :=
  (isSelfAdjoint_positionOp d j).isClosed

/-- Each position operator `positionOp d j` has dense domain in `ConfigL2 d`. -/
theorem positionOp_denseDomain (d : ℕ) (j : Fin d) :
    Dense ((positionOp d j).domain : Set (ConfigL2 d)) :=
  (isSelfAdjoint_positionOp d j).dense_domain

private lemma positionOp_realSpectralPVM_eq (d : ℕ) (j : Fin d) :
    (positionOp d j).realSpectralPVM (isSelfAdjoint_positionOp d j) =
      MeasureTheory.mulRealLpPVM volume (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) (by fun_prop) :=
  realSpectralPVM_mulRealLp_eq d (by fun_prop)

/-- The spectrum of `positionOp d j` equals the real line embedded in `ℂ`. -/
theorem spectrum_positionOp (d : ℕ) (j : Fin d) :
    (positionOp d j).spectrum = Complex.ofReal '' Set.univ := by
  rw [positionOp_def,
    MeasureTheory.spectrum_mulRealLp_eq_ofReal_essentialRange volume _ (by fun_prop),
    show (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) * x j from by ext x; ring,
    essentialRange_scaleCoord d j one_ne_zero]

/-- The spectral projection-valued measure of `positionOp d j` is purely absolutely continuous
on every Borel subset of `ℝ`. -/
theorem isPurelyAbsolutelyContinuousOn_positionOp (d : ℕ) (j : Fin d) (U : Set ℝ) :
    ((positionOp d j).realSpectralPVM (isSelfAdjoint_positionOp d j)).IsPurelyAbsolutelyContinuousOn
      U := by
  rw [positionOp_realSpectralPVM_eq]
  exact MeasureTheory.isPurelyAbsolutelyContinuousOn_mulRealLpPVM volume _ (by fun_prop)
    (map_coordProj_absolutelyContinuous d j) U

/-- The pure-point spectral subspace of `positionOp d j` is trivial (`⊥`). -/
theorem purePointSubspace_positionOp_eq_bot (d : ℕ) (j : Fin d) :
    ((positionOp d j).realSpectralPVM (isSelfAdjoint_positionOp d j)).purePointSubspace = ⊥ := by
  rw [positionOp_realSpectralPVM_eq]
  exact MeasureTheory.purePointSubspace_mulRealLpPVM_eq_bot volume _ (by fun_prop)
    (map_coordProj_absolutelyContinuous d j)

/-- `positionOp d j` has no eigenvalues in `ℝ`. -/
theorem no_eigenvalue_positionOp (d : ℕ) (j : Fin d) (r : ℝ) (ψ : (positionOp d j).domain)
    (hψ : positionOp d j ψ = (r : ℂ) • (ψ : ConfigL2 d)) : (ψ : ConfigL2 d) = 0 := by
  have hpre : (volume : Measure (EuclideanSpace ℝ (Fin d)))
      ((fun x : EuclideanSpace ℝ (Fin d) ↦ x j) ⁻¹' {r}) = 0 := by
    rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton r)]
    exact map_coordProj_absolutelyContinuous d j Real.volume_singleton
  exact MeasureTheory.no_eigenvalue_of_measure_preimage_eq_zero volume _ hpre ψ hψ

/-- The $j$-th **momentum operator** $P_j = -i \partial_j$ on $L^2(\mathbb{R}^d; \mathbb{C})$,
defined as the unitary conjugate of multiplication by $2\pi \xi_j$ under the inverse $L^2$
Fourier transform. -/
def momentumOp (d : ℕ) (j : Fin d) : ConfigL2 d →ₗ.[ℂ] ConfigL2 d :=
  LinearPMap.unitaryConj
    (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
    (MeasureTheory.mulRealLp volume (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 2 * Real.pi * ξ j))

/-- Definitional expansion of `momentumOp`. -/
theorem momentumOp_def (d : ℕ) (j : Fin d) :
    momentumOp d j =
      LinearPMap.unitaryConj
        (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
        (MeasureTheory.mulRealLp volume (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 2 * Real.pi * ξ j)) :=
  (rfl)

/-- Membership in `(momentumOp d j).domain` is square-integrability of
$\xi \mapsto 2\pi \xi_j (\mathcal{F}\psi)(\xi)$. -/
@[simp, grind =]
theorem mem_momentumOp_domain_iff (d : ℕ) (j : Fin d) (ψ : ConfigL2 d) :
    ψ ∈ (momentumOp d j).domain ↔
      MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ((2 * Real.pi * ξ j : ℝ) : ℂ) *
          (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ ψ :
            EuclideanSpace ℝ (Fin d) → ℂ) ξ) 2 volume := by
  rw [momentumOp_def, LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    MeasureTheory.mem_mulRealLp_domain_iff]

/-- Almost-everywhere action of `momentumOp d j` on the Fourier side. -/
theorem fourier_momentumOp_apply_ae (d : ℕ) (j : Fin d) (ψ : (momentumOp d j).domain) :
    ⇑(MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (momentumOp d j ψ))
      =ᵐ[volume]
      fun ξ : EuclideanSpace ℝ (Fin d) ↦
        ((2 * Real.pi * ξ j : ℝ) : ℂ) *
          (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
            (ψ : ConfigL2 d) : EuclideanSpace ℝ (Fin d) → ℂ) ξ := by
  let F := MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ 2 * Real.pi * ξ j
  have hdom : F (ψ : ConfigL2 d) ∈ (MeasureTheory.mulRealLp volume f).domain :=
    (MeasureTheory.mem_mulRealLp_domain_iff volume f (F (ψ : ConfigL2 d))).mpr
      ((mem_momentumOp_domain_iff d j ψ).mp ψ.2)
  have h1 : momentumOp d j ψ =
      F.symm (MeasureTheory.mulRealLp volume f ⟨F (ψ : ConfigL2 d), hdom⟩) :=
    LinearPMap.unitaryConj_apply F.symm (MeasureTheory.mulRealLp volume f) ψ
  rw [h1, LinearIsometryEquiv.apply_symm_apply]
  exact MeasureTheory.coeFn_mulRealLp_apply volume f ⟨F (ψ : ConfigL2 d), hdom⟩

/-- Each momentum operator `momentumOp d j` is self-adjoint on `ConfigL2 d`. -/
theorem isSelfAdjoint_momentumOp (d : ℕ) (j : Fin d) : IsSelfAdjoint (momentumOp d j) :=
  LinearPMap.isSelfAdjoint_unitaryConj
    (MeasureTheory.isSelfAdjoint_mulRealLp volume _ (by fun_prop))

/-- Each momentum operator `momentumOp d j` is a closed operator. -/
theorem momentumOp_isClosed (d : ℕ) (j : Fin d) : (momentumOp d j).IsClosed :=
  (isSelfAdjoint_momentumOp d j).isClosed

/-- Each momentum operator `momentumOp d j` has dense domain in `ConfigL2 d`. -/
theorem momentumOp_denseDomain (d : ℕ) (j : Fin d) :
    Dense ((momentumOp d j).domain : Set (ConfigL2 d)) :=
  (isSelfAdjoint_momentumOp d j).dense_domain

private lemma momentumOp_realSpectralPVM_eq (d : ℕ) (j : Fin d) :
    (momentumOp d j).realSpectralPVM (isSelfAdjoint_momentumOp d j) =
      (MeasureTheory.mulRealLpPVM volume
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 2 * Real.pi * ξ j) (by fun_prop)).unitaryConj
        (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ 2 * Real.pi * ξ j
  rw [← realSpectralPVM_mulRealLp_eq d (by fun_prop)]
  exact LinearPMap.realSpectralPVM_unitaryConj
    (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm
    (MeasureTheory.isSelfAdjoint_mulRealLp volume f (by fun_prop))

/-- The spectrum of `momentumOp d j` equals the real line embedded in `ℂ`. -/
theorem spectrum_momentumOp (d : ℕ) (j : Fin d) :
    (momentumOp d j).spectrum = Complex.ofReal '' Set.univ := by
  rw [momentumOp_def, spectrum_unitaryConj,
    MeasureTheory.spectrum_mulRealLp_eq_ofReal_essentialRange volume _ (by fun_prop),
    essentialRange_scaleCoord d j (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

/-- The spectral projection-valued measure of `momentumOp d j` is purely absolutely continuous
on every Borel subset of `ℝ`. -/
theorem isPurelyAbsolutelyContinuousOn_momentumOp (d : ℕ) (j : Fin d) (U : Set ℝ) :
    ((momentumOp d j).realSpectralPVM (isSelfAdjoint_momentumOp d j)).IsPurelyAbsolutelyContinuousOn
      U := by
  rw [momentumOp_realSpectralPVM_eq,
    TauCeti.ProjValMeasure.isPurelyAbsolutelyContinuousOn_unitaryConj_iff]
  exact MeasureTheory.isPurelyAbsolutelyContinuousOn_mulRealLpPVM volume _ (by fun_prop)
    (map_scaleCoord_absolutelyContinuous d j (mul_ne_zero two_ne_zero Real.pi_ne_zero)) U

/-- The pure-point spectral subspace of `momentumOp d j` is trivial (`⊥`). -/
theorem purePointSubspace_momentumOp_eq_bot (d : ℕ) (j : Fin d) :
    ((momentumOp d j).realSpectralPVM (isSelfAdjoint_momentumOp d j)).purePointSubspace = ⊥ := by
  rw [momentumOp_realSpectralPVM_eq,
    TauCeti.ProjValMeasure.purePointSubspace_unitaryConj_eq_bot_iff]
  exact MeasureTheory.purePointSubspace_mulRealLpPVM_eq_bot volume _ (by fun_prop)
    (map_scaleCoord_absolutelyContinuous d j (mul_ne_zero two_ne_zero Real.pi_ne_zero))

end ConfigAndOperators

/-! ### 2. Schwartz Domain and Differential Action -/

section SchwartzAction

private def coordMulSchwartz (d : ℕ) (j : Fin d) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j : ℂ)) ψ

private lemma coordMulSchwartz_apply (d : ℕ) (j : Fin d) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) : coordMulSchwartz d j ψ x = (x j : ℂ) * ψ x := by
  have hg : (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j : ℂ)).HasTemperateGrowth :=
    (Complex.ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) j).hasTemperateGrowth
  simp [coordMulSchwartz, hg]

private def partialMomSchwartz (d : ℕ) (j : Fin d) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (-Complex.I) • LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)) ψ

private lemma partialMomSchwartz_apply (d : ℕ) (j : Fin d) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    partialMomSchwartz d j ψ x =
      -Complex.I * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℂ) x (EuclideanSpace.single j 1) := by
  simp [partialMomSchwartz, SchwartzMap.lineDerivOp_apply_eq_fderiv]

private lemma fourier_partialMomSchwartz_apply (d : ℕ) (j : Fin d)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    (𝓕 (partialMomSchwartz d j ψ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ =
      ((2 * Real.pi * ξ j : ℝ) : ℂ) * (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ := by
  have hg : (inner ℝ · (EuclideanSpace.single j (1 : ℝ))).HasTemperateGrowth := by fun_prop
  have hinner : inner ℝ ξ (EuclideanSpace.single j (1 : ℝ)) = ξ j := by
    simp [EuclideanSpace.inner_single_right]
  rw [partialMomSchwartz, FourierSMul.fourier_smul, SchwartzMap.fourier_lineDerivOp_eq]
  simp only [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply hg,
    Complex.real_smul, hinner]
  push_cast
  have hI : (-Complex.I) * (2 * (Real.pi : ℂ) * Complex.I) = 2 * (Real.pi : ℂ) := by
    linear_combination (-2 * (Real.pi : ℂ)) * Complex.I_sq
  calc (-Complex.I) * (2 * (Real.pi : ℂ) * Complex.I *
        ((ξ j : ℂ) * (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ))
      = ((-Complex.I) * (2 * (Real.pi : ℂ) * Complex.I)) *
          ((ξ j : ℂ) * (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ) := by ring
    _ = 2 * (Real.pi : ℂ) * (ξ j : ℂ) * (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ := by
        rw [hI]; ring

private lemma fourier_schwartz_toLp_ae (d : ℕ) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
      (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      ⇑(𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) := by
  have h1 : MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
      (ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) =
      (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)).toLp 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := SchwartzMap.toLp_fourier_eq ψ
  rw [h1]
  exact (𝓕 ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)).coeFn_toLp 2
    (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- Every Schwartz function `ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)` belongs to the domain of
`positionOp d j`. -/
theorem schwartz_mem_positionOp_domain (d : ℕ) (j : Fin d)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ∈ (positionOp d j).domain := by
  rw [mem_positionOp_domain_iff]
  refine ((coordMulSchwartz d j ψ).memLp 2
    (volume : Measure (EuclideanSpace ℝ (Fin d)))).ae_eq ?_
  filter_upwards [ψ.coeFn_toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x hx
  rw [hx, coordMulSchwartz_apply]

/-- On Schwartz functions, `positionOp d j` acts by pointwise multiplication with $x_j$. -/
theorem coeFn_positionOp_schwartz (d : ℕ) (j : Fin d) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ⇑(positionOp d j ⟨ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      schwartz_mem_positionOp_domain d j ψ⟩) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin d) ↦ (x j : ℂ) * ψ x := by
  filter_upwards [coeFn_positionOp_apply d j ⟨_, schwartz_mem_positionOp_domain d j ψ⟩,
    ψ.coeFn_toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x h1 h2
  rw [h1, h2]

private lemma positionOp_schwartz_eq_toLp (d : ℕ) (j : Fin d)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    positionOp d j ⟨ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      schwartz_mem_positionOp_domain d j ψ⟩ =
      (coordMulSchwartz d j ψ).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_positionOp_schwartz d j ψ,
    (coordMulSchwartz d j ψ).coeFn_toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))]
    with x h1 h2
  rw [h1, h2, coordMulSchwartz_apply]

/-- Every Schwartz function `ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)` belongs to the domain of
`momentumOp d j`. -/
theorem schwartz_mem_momentumOp_domain (d : ℕ) (j : Fin d)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) ∈ (momentumOp d j).domain := by
  rw [mem_momentumOp_domain_iff]
  refine ((𝓕 (partialMomSchwartz d j ψ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)).memLp 2
    (volume : Measure (EuclideanSpace ℝ (Fin d)))).ae_eq ?_
  filter_upwards [fourier_schwartz_toLp_ae d ψ] with ξ hξ
  rw [hξ, fourier_partialMomSchwartz_apply]

private lemma momentumOp_schwartz_eq_toLp (d : ℕ) (j : Fin d)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    momentumOp d j ⟨ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      schwartz_mem_momentumOp_domain d j ψ⟩ =
      (partialMomSchwartz d j ψ).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let F := MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
  apply F.injective
  refine Lp.ext ?_
  filter_upwards [fourier_momentumOp_apply_ae d j ⟨_, schwartz_mem_momentumOp_domain d j ψ⟩,
    fourier_schwartz_toLp_ae d ψ,
    fourier_schwartz_toLp_ae d (partialMomSchwartz d j ψ)] with ξ h1 h2 h3
  rw [h1, h2, h3, fourier_partialMomSchwartz_apply]

/-- On Schwartz functions, `momentumOp d j` acts as the differential operator $-i \partial_j$. -/
theorem coeFn_momentumOp_schwartz (d : ℕ) (j : Fin d) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ⇑(momentumOp d j ⟨ψ.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      schwartz_mem_momentumOp_domain d j ψ⟩) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin d) ↦
        -Complex.I * fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℂ) x (EuclideanSpace.single j 1) := by
  rw [momentumOp_schwartz_eq_toLp]
  filter_upwards [(partialMomSchwartz d j ψ).coeFn_toLp 2
    (volume : Measure (EuclideanSpace ℝ (Fin d)))] with x hx
  rw [hx, partialMomSchwartz_apply]

/-- **Heisenberg canonical commutation relation on Schwartz space**: for every Schwartz function
`ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)`, $Q_j P_k \psi - P_k Q_j \psi = i \delta_{jk} \psi$. -/
theorem positionOp_momentumOp_commutator_schwartz (d : ℕ) (j k : Fin d)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
    let qψ := positionOp d j ⟨ψ.toLp 2 μ, schwartz_mem_positionOp_domain d j ψ⟩
    let pψ := momentumOp d k ⟨ψ.toLp 2 μ, schwartz_mem_momentumOp_domain d k ψ⟩
    have hpq : qψ ∈ (momentumOp d k).domain := by
      dsimp only [qψ]; rw [positionOp_schwartz_eq_toLp]
      exact schwartz_mem_momentumOp_domain d k (coordMulSchwartz d j ψ)
    have hqp : pψ ∈ (positionOp d j).domain := by
      dsimp only [pψ]; rw [momentumOp_schwartz_eq_toLp]
      exact schwartz_mem_positionOp_domain d j (partialMomSchwartz d k ψ)
    positionOp d j ⟨pψ, hqp⟩ - momentumOp d k ⟨qψ, hpq⟩ =
      (if j = k then Complex.I else 0) • ψ.toLp 2 μ := by
  intro μ qψ pψ hpq hqp
  have h1 : positionOp d j ⟨pψ, hqp⟩ =
      positionOp d j ⟨(partialMomSchwartz d k ψ).toLp 2 μ,
        schwartz_mem_positionOp_domain d j (partialMomSchwartz d k ψ)⟩ :=
    congrArg (positionOp d j) (Subtype.ext (momentumOp_schwartz_eq_toLp d k ψ))
  have h2 : momentumOp d k ⟨qψ, hpq⟩ =
      momentumOp d k ⟨(coordMulSchwartz d j ψ).toLp 2 μ,
        schwartz_mem_momentumOp_domain d k (coordMulSchwartz d j ψ)⟩ :=
    congrArg (momentumOp d k) (Subtype.ext (positionOp_schwartz_eq_toLp d j ψ))
  rw [h1, positionOp_schwartz_eq_toLp, h2, momentumOp_schwartz_eq_toLp]
  refine Lp.ext ?_
  filter_upwards [(coordMulSchwartz d j (partialMomSchwartz d k ψ)).coeFn_toLp 2 μ,
    (partialMomSchwartz d k (coordMulSchwartz d j ψ)).coeFn_toLp 2 μ,
    Lp.coeFn_sub ((coordMulSchwartz d j (partialMomSchwartz d k ψ)).toLp 2 μ)
      ((partialMomSchwartz d k (coordMulSchwartz d j ψ)).toLp 2 μ),
    Lp.coeFn_smul (if j = k then Complex.I else 0) (ψ.toLp 2 μ),
    ψ.coeFn_toLp 2 μ] with x hA hB hsub hsmul hψ
  rw [hsub, Pi.sub_apply, hA, hB, hsmul, Pi.smul_apply, smul_eq_mul, hψ,
    coordMulSchwartz_apply, partialMomSchwartz_apply, partialMomSchwartz_apply]
  have hmul_eq : (coordMulSchwartz d j ψ : EuclideanSpace ℝ (Fin d) → ℂ) =
      fun y : EuclideanSpace ℝ (Fin d) ↦ (y j : ℂ) * ψ y :=
    funext (coordMulSchwartz_apply d j ψ)
  have hprod : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y j : ℂ) * ψ y)
      ((x j : ℂ) • fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℂ) x +
        ψ x • (Complex.ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) j)) x :=
    (Complex.ofRealCLM ∘L EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.mul
      ψ.differentiableAt.hasFDerivAt
  rw [hmul_eq, hprod.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    EuclideanSpace.coe_proj, PiLp.single_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte, Complex.ofReal_one, mul_one]; ring
  · simp only [hjk, ↓reduceIte, Complex.ofReal_zero, mul_zero, add_zero, zero_mul]; ring

end SchwartzAction

/-! ### 3. Weyl Unitary Groups -/

section WeylGroups

private lemma pvm_expISymbol_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : TauCeti.ProjValMeasure ℝ H) :
    P.integral (TauCeti.ProjValMeasure.expISymbol 0) = 1 := by
  rw [TauCeti.ProjValMeasure.expISymbol_zero, map_one]

private lemma pvm_expISymbol_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : TauCeti.ProjValMeasure ℝ H) (s t : ℝ) :
    P.integral (TauCeti.ProjValMeasure.expISymbol (s + t)) =
      P.integral (TauCeti.ProjValMeasure.expISymbol s) *
        P.integral (TauCeti.ProjValMeasure.expISymbol t) := by
  rw [TauCeti.ProjValMeasure.expISymbol_add, map_mul]

private lemma pvm_expISymbol_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P : TauCeti.ProjValMeasure ℝ H) (t : ℝ) :
    (P.integral (TauCeti.ProjValMeasure.expISymbol t)).adjoint =
      P.integral (TauCeti.ProjValMeasure.expISymbol (-t)) := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, TauCeti.ProjValMeasure.star_expISymbol]

private lemma pvm_expISymbol_mem_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (P : TauCeti.ProjValMeasure ℝ H) (t : ℝ) :
    P.integral (TauCeti.ProjValMeasure.expISymbol t) ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, pvm_expISymbol_adjoint,
    ← pvm_expISymbol_add, ← pvm_expISymbol_add, neg_add_cancel, add_neg_cancel,
    pvm_expISymbol_zero]
  exact ⟨rfl, rfl⟩

/-- The **position Weyl unitary group** $U_j(t) = \exp(i t Q_j)$ on `ConfigL2 d`. -/
def weylPosition (d : ℕ) (j : Fin d) (t : ℝ) : ConfigL2 d →L[ℂ] ConfigL2 d :=
  ((positionOp d j).realSpectralPVM (isSelfAdjoint_positionOp d j)).integral
    (TauCeti.ProjValMeasure.expISymbol t)

/-- Definitional expansion of `weylPosition`. -/
theorem weylPosition_def (d : ℕ) (j : Fin d) (t : ℝ) :
    weylPosition d j t =
      ((positionOp d j).realSpectralPVM (isSelfAdjoint_positionOp d j)).integral
        (TauCeti.ProjValMeasure.expISymbol t) := (rfl)

/-- Almost-everywhere multiplication action of `weylPosition d j t`. -/
theorem weylPosition_apply_ae (d : ℕ) (j : Fin d) (t : ℝ) (ψ : ConfigL2 d) :
    (weylPosition d j t ψ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (Complex.I * (t : ℂ) * (x j : ℂ)) * ψ x := by
  rw [weylPosition_def, positionOp_realSpectralPVM_eq]
  simpa only [TauCeti.ProjValMeasure.expISymbol_apply] using
    MeasureTheory.coeFn_mulRealLpPVM_integral volume
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) (by fun_prop)
      (TauCeti.ProjValMeasure.expISymbol t) ψ

/-- Identity law at $t = 0$ for `weylPosition`. -/
@[simp, grind =]
theorem weylPosition_zero (d : ℕ) (j : Fin d) : weylPosition d j 0 = 1 := pvm_expISymbol_zero _

/-- One-parameter group composition law for `weylPosition`. -/
theorem weylPosition_add (d : ℕ) (j : Fin d) (s t : ℝ) :
    weylPosition d j (s + t) = weylPosition d j s * weylPosition d j t :=
  pvm_expISymbol_add _ s t

/-- Adjoint identity for `weylPosition`. -/
@[simp, grind =]
theorem adjoint_weylPosition (d : ℕ) (j : Fin d) (t : ℝ) :
    (weylPosition d j t).adjoint = weylPosition d j (-t) := pvm_expISymbol_adjoint _ t

/-- Every `weylPosition d j t` is a unitary operator on `ConfigL2 d`. -/
theorem weylPosition_mem_unitary (d : ℕ) (j : Fin d) (t : ℝ) :
    weylPosition d j t ∈ unitary (ConfigL2 d →L[ℂ] ConfigL2 d) :=
  pvm_expISymbol_mem_unitary _ t

/-- `weylPosition d j t` preserves the $L^2$ norm. -/
@[simp, grind =]
theorem norm_weylPosition_apply (d : ℕ) (j : Fin d) (t : ℝ) (ψ : ConfigL2 d) :
    ‖weylPosition d j t ψ‖ = ‖ψ‖ :=
  Unitary.norm_map ⟨weylPosition d j t, weylPosition_mem_unitary d j t⟩ ψ

/-- `weylPosition d j t` preserves the $L^2$ inner product. -/
@[simp, grind =]
theorem inner_weylPosition_apply (d : ℕ) (j : Fin d) (t : ℝ) (φ ψ : ConfigL2 d) :
    ⟪weylPosition d j t φ, weylPosition d j t ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  Unitary.inner_map_map ⟨weylPosition d j t, weylPosition_mem_unitary d j t⟩ φ ψ

/-- Position Weyl unitaries commute for all coordinates $j, k$ and parameters $s, t$. -/
theorem commute_weylPosition (d : ℕ) (j k : Fin d) (s t : ℝ) :
    Commute (weylPosition d j s) (weylPosition d k t) := by
  ext1 ψ; refine Lp.ext ?_
  filter_upwards [weylPosition_apply_ae d j s (weylPosition d k t ψ),
    weylPosition_apply_ae d k t (weylPosition d j s ψ),
    weylPosition_apply_ae d k t ψ, weylPosition_apply_ae d j s ψ] with x h1 h2 h3 h4
  simp only [mul_apply_eq_comp, h1, h2, h3, h4]; ring

/-- The **momentum Weyl unitary group** $V_j(t) = \exp(i t P_j)$ on `ConfigL2 d`. -/
def weylMomentum (d : ℕ) (j : Fin d) (t : ℝ) : ConfigL2 d →L[ℂ] ConfigL2 d :=
  ((momentumOp d j).realSpectralPVM (isSelfAdjoint_momentumOp d j)).integral
    (TauCeti.ProjValMeasure.expISymbol t)

/-- Definitional expansion of `weylMomentum`. -/
theorem weylMomentum_def (d : ℕ) (j : Fin d) (t : ℝ) :
    weylMomentum d j t =
      ((momentumOp d j).realSpectralPVM (isSelfAdjoint_momentumOp d j)).integral
        (TauCeti.ProjValMeasure.expISymbol t) := (rfl)

/-- Identity law at $t = 0$ for `weylMomentum`. -/
@[simp, grind =]
theorem weylMomentum_zero (d : ℕ) (j : Fin d) : weylMomentum d j 0 = 1 := pvm_expISymbol_zero _

/-- One-parameter group composition law for `weylMomentum`. -/
theorem weylMomentum_add (d : ℕ) (j : Fin d) (s t : ℝ) :
    weylMomentum d j (s + t) = weylMomentum d j s * weylMomentum d j t :=
  pvm_expISymbol_add _ s t

/-- Adjoint identity for `weylMomentum`. -/
@[simp, grind =]
theorem adjoint_weylMomentum (d : ℕ) (j : Fin d) (t : ℝ) :
    (weylMomentum d j t).adjoint = weylMomentum d j (-t) := pvm_expISymbol_adjoint _ t

/-- Every `weylMomentum d j t` is a unitary operator on `ConfigL2 d`. -/
theorem weylMomentum_mem_unitary (d : ℕ) (j : Fin d) (t : ℝ) :
    weylMomentum d j t ∈ unitary (ConfigL2 d →L[ℂ] ConfigL2 d) :=
  pvm_expISymbol_mem_unitary _ t

/-- `weylMomentum d j t` preserves the $L^2$ norm. -/
@[simp, grind =]
theorem norm_weylMomentum_apply (d : ℕ) (j : Fin d) (t : ℝ) (ψ : ConfigL2 d) :
    ‖weylMomentum d j t ψ‖ = ‖ψ‖ :=
  Unitary.norm_map ⟨weylMomentum d j t, weylMomentum_mem_unitary d j t⟩ ψ

/-- `weylMomentum d j t` preserves the $L^2$ inner product. -/
@[simp, grind =]
theorem inner_weylMomentum_apply (d : ℕ) (j : Fin d) (t : ℝ) (φ ψ : ConfigL2 d) :
    ⟪weylMomentum d j t φ, weylMomentum d j t ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  Unitary.inner_map_map ⟨weylMomentum d j t, weylMomentum_mem_unitary d j t⟩ φ ψ

private lemma fourier_weylMomentum_apply_ae (d : ℕ) (j : Fin d) (t : ℝ) (ψ : ConfigL2 d) :
    ⇑(MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ (weylMomentum d j t ψ))
      =ᵐ[volume]
      fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (Complex.I * (t : ℂ) * ((2 * Real.pi * ξ j : ℝ) : ℂ)) *
          (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ ψ :
            EuclideanSpace ℝ (Fin d) → ℂ) ξ := by
  let F := MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
  rw [weylMomentum_def, momentumOp_realSpectralPVM_eq, TauCeti.ProjValMeasure.integral_unitaryConj,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, F.apply_symm_apply,
    LinearIsometryEquiv.symm_symm]
  simpa only [TauCeti.ProjValMeasure.expISymbol_apply] using
    MeasureTheory.coeFn_mulRealLpPVM_integral volume
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ 2 * Real.pi * ξ j) (by fun_prop)
      (TauCeti.ProjValMeasure.expISymbol t) (F ψ)

/-- Momentum Weyl unitaries commute for all coordinates $j, k$ and parameters $s, t$. -/
theorem commute_weylMomentum (d : ℕ) (j k : Fin d) (s t : ℝ) :
    Commute (weylMomentum d j s) (weylMomentum d k t) := by
  ext1 ψ
  apply (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).injective
  refine Lp.ext ?_
  filter_upwards [fourier_weylMomentum_apply_ae d j s (weylMomentum d k t ψ),
    fourier_weylMomentum_apply_ae d k t (weylMomentum d j s ψ),
    fourier_weylMomentum_apply_ae d k t ψ,
    fourier_weylMomentum_apply_ae d j s ψ] with ξ h1 h2 h3 h4
  simp only [mul_apply_eq_comp, h1, h2, h3, h4]; ring

/-- **Stone generator identity for position**: the complex generator of the unitary group
generated by `positionOp d j` is `Complex.I • positionOp d j`. -/
theorem complexGenerator_pvmUnitaryGroup_positionOp (d : ℕ) (j : Fin d) :
    (TauCeti.ProjValMeasure.pvmUnitaryGroup
      ((positionOp d j).realSpectralPVM (isSelfAdjoint_positionOp d j))).complexGenerator
      (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _) = Complex.I • positionOp d j :=
  LinearPMap.complexGenerator_pvmUnitaryGroup_realSpectralPVM (isSelfAdjoint_positionOp d j)

/-- **Stone generator identity for momentum**: the complex generator of the unitary group
generated by `momentumOp d j` is `Complex.I • momentumOp d j`. -/
theorem complexGenerator_pvmUnitaryGroup_momentumOp (d : ℕ) (j : Fin d) :
    (TauCeti.ProjValMeasure.pvmUnitaryGroup
      ((momentumOp d j).realSpectralPVM (isSelfAdjoint_momentumOp d j))).complexGenerator
      (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _) = Complex.I • momentumOp d j :=
  LinearPMap.complexGenerator_pvmUnitaryGroup_realSpectralPVM (isSelfAdjoint_momentumOp d j)

end WeylGroups

/-! ### 4. Spatial Translations and Weyl Canonical Commutation Relations -/

section WeylCCRRelations

/-- Unitary spatial translation on `ConfigL2 d` sending $\psi$ to $x \mapsto \psi(x + v)$. -/
def translateConfig (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) : ConfigL2 d ≃ₗᵢ[ℂ] ConfigL2 d :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_add_right volume v)
    (measurePreserving_add_right volume (-v))
    (Eventually.of_forall fun x ↦ neg_add_cancel_right x v)

/-- Definitional expansion of `translateConfig`. -/
theorem translateConfig_def (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    translateConfig d v =
      Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_add_right volume v)
        (measurePreserving_add_right volume (-v))
        (Eventually.of_forall fun x ↦ neg_add_cancel_right x v) := (rfl)

/-- Pointwise almost-everywhere action of `translateConfig d v`. -/
theorem coeFn_translateConfig_ae (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) (ψ : ConfigL2 d) :
    (translateConfig d v ψ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin d) ↦ ψ (x + v) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_add_right volume v)
    (measurePreserving_add_right volume (-v)) _ ψ

/-- Translation by $0$ is the identity equivalence. -/
@[simp, grind =]
theorem translateConfig_zero (d : ℕ) :
    translateConfig d 0 = LinearIsometryEquiv.refl ℂ (ConfigL2 d) := by
  refine LinearIsometryEquiv.ext fun ψ ↦ Lp.ext ?_
  filter_upwards [coeFn_translateConfig_ae d 0 ψ] with x hx
  simpa using hx

/-- Composition of spatial translations adds the shift vectors. -/
@[simp, grind =]
theorem translateConfig_add (d : ℕ) (u v : EuclideanSpace ℝ (Fin d)) (ψ : ConfigL2 d) :
    translateConfig d (u + v) ψ = translateConfig d u (translateConfig d v ψ) := by
  refine Lp.ext ?_
  have hcomp := (measurePreserving_add_right
    (volume : Measure (EuclideanSpace ℝ (Fin d))) u).quasiMeasurePreserving.ae_eq_comp
    (coeFn_translateConfig_ae d v ψ)
  filter_upwards [coeFn_translateConfig_ae d (u + v) ψ, coeFn_translateConfig_ae d u
    (translateConfig d v ψ), hcomp] with x h1 h2 h3
  change (translateConfig d v ψ : EuclideanSpace ℝ (Fin d) → ℂ) (x + u) =
    (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (x + u + v) at h3
  rw [h1, h2, h3, add_assoc]

/-- The inverse of `translateConfig d v` is `translateConfig d (-v)`. -/
@[simp, grind =]
theorem translateConfig_symm (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    (translateConfig d v).symm = translateConfig d (-v) := by
  refine LinearIsometryEquiv.ext fun ψ ↦ Lp.ext ?_
  exact (Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ
    (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) v)
    (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) (-v))
    (Eventually.of_forall fun x ↦ neg_add_cancel_right x v) ψ).trans
    (coeFn_translateConfig_ae d (-v) ψ).symm

private lemma coeFn_fourier_eq_of_integrable (d : ℕ) (f : ConfigL2 d)
    (hf : Integrable (f : EuclideanSpace ℝ (Fin d) → ℂ) volume) :
    (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) := by
  have hf1 : MemLp (f : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume :=
    memLp_one_iff_integrable.mpr hf
  have hF_cont : Continuous (𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ)) := by
    rw [← Real.fourierTransform_toLp hf1]
    exact (Real.Lp.fourierTransform hf1.toLp).continuous
  let Lf : ConfigL2 d := MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ f
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp Lf).locallyIntegrable (by norm_num))
    hF_cont.locallyIntegrable fun g hg_smooth hg_supp ↦ ?_
  have hg₁ : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) ↦ (g x : ℂ)) :=
    hg_supp.comp_left Complex.ofReal_zero
  have hg₂ : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ (g x : ℂ)) :=
    (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp hg_smooth
  let u : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := hg₁.toSchwartzMap hg₂
  have hu_eq (x : EuclideanSpace ℝ (Fin d)) : u x = (g x : ℂ) := rfl
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (L := innerₗ (EuclideanSpace ℝ (Fin d)))
    Real.continuous_fourierChar continuous_inner u.integrable hf
  rw [show (innerₗ (EuclideanSpace ℝ (Fin d))).flip = innerₗ (EuclideanSpace ℝ (Fin d)) from
    LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ real_inner_comm a b] at hflip
  have hflip' : ∫ y : EuclideanSpace ℝ (Fin d),
      (𝓕 (u : EuclideanSpace ℝ (Fin d) → ℂ) y) • (f : EuclideanSpace ℝ (Fin d) → ℂ) y =
      ∫ x : EuclideanSpace ℝ (Fin d), u x • 𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) x :=
    hflip
  calc ∫ x : EuclideanSpace ℝ (Fin d), g x • (Lf : EuclideanSpace ℝ (Fin d) → ℂ) x
      = ∫ x : EuclideanSpace ℝ (Fin d), u x • (Lf : EuclideanSpace ℝ (Fin d) → ℂ) x := by
          simp_rw [hu_eq, Complex.real_smul, smul_eq_mul]
    _ = (Lf : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) u :=
          (MeasureTheory.Lp.toTemperedDistribution_apply Lf u).symm
    _ = (𝓕 (f : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ)) u := by
          change ((𝓕 f : ConfigL2 d) : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) u = _
          rw [← MeasureTheory.Lp.fourier_toTemperedDistribution_eq f]
    _ = (f : TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) (𝓕 u) :=
          TemperedDistribution.fourier_apply _ u
    _ = ∫ y : EuclideanSpace ℝ (Fin d),
          (𝓕 (u : EuclideanSpace ℝ (Fin d) → ℂ) y) • (f : EuclideanSpace ℝ (Fin d) → ℂ) y := by
          rw [MeasureTheory.Lp.toTemperedDistribution_apply, SchwartzMap.fourier_coe]
    _ = ∫ x : EuclideanSpace ℝ (Fin d), (u x) • 𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) x := hflip'
    _ = ∫ x : EuclideanSpace ℝ (Fin d), g x • 𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) x := by
          simp_rw [hu_eq, Complex.real_smul, smul_eq_mul]

/-- **Weyl momentum as spatial translation**: $V_j(t) = \exp(i t P_j)$ acts on $L^2(\mathbb{R}^d)$
as spatial translation by $t e_j$. -/
theorem weylMomentum_eq_translateConfig (d : ℕ) (j : Fin d) (t : ℝ) :
    (weylMomentum d j t : ConfigL2 d →L[ℂ] ConfigL2 d) =
      translateConfig d (t • EuclideanSpace.single j 1) := by
  let v : EuclideanSpace ℝ (Fin d) := t • EuclideanSpace.single j 1
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  set p := fun ψ : ConfigL2 d ↦
    weylMomentum d j t ψ = (translateConfig d v : ConfigL2 d →L[ℂ] ConfigL2 d) ψ
  apply DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) ψ
  · exact isClosed_eq (weylMomentum d j t).continuous (translateConfig d v).continuous
  intro φ
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume
  change weylMomentum d j t (φ.toLp 2 μ) = translateConfig d v (φ.toLp 2 μ)
  let F := MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
  apply F.injective; refine Lp.ext ?_
  have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (x + v)) μ :=
    (measurePreserving_add_right μ v).integrable_comp_emb
      (Homeomorph.addRight v).measurableEmbedding |>.mpr φ.integrable
  have hae_tr : (translateConfig d v (φ.toLp 2 μ) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ]
      fun x : EuclideanSpace ℝ (Fin d) ↦ φ (x + v) := by
    filter_upwards [coeFn_translateConfig_ae d v (φ.toLp 2 μ),
      (measurePreserving_add_right μ v).quasiMeasurePreserving.ae_eq_comp
        (φ.coeFn_toLp 2 μ)] with x h1 h2
    exact h1.trans h2
  have hfour_tr : (F (translateConfig d v (φ.toLp 2 μ)) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ]
      𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (x + v)) :=
    (coeFn_fourier_eq_of_integrable d _ (hg_int.congr hae_tr.symm)).trans
      (Eventually.of_forall (Real.fourier_congr_ae hae_tr))
  have hfour_shift (ξ : EuclideanSpace ℝ (Fin d)) :
      𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (x + v)) ξ =
        Complex.exp (Complex.I * (t : ℂ) * ((2 * Real.pi * ξ j : ℝ) : ℂ)) *
          (𝓕 φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ := by
    have hcomp := VectorFourier.fourierIntegral_comp_add_right
      Real.fourierChar μ (innerₗ (EuclideanSpace ℝ (Fin d))) (φ : EuclideanSpace ℝ (Fin d) → ℂ) v
    have h1 : 𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ φ (x + v)) ξ =
        Real.fourierChar (innerₗ (EuclideanSpace ℝ (Fin d)) v ξ) •
          𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ) ξ := congrFun hcomp ξ
    rw [h1, Circle.smul_def, Real.fourierChar_apply, innerₗ_apply_apply,
      show ⟪v, ξ⟫ = t * ξ j by
        simp [v, inner_smul_left, EuclideanSpace.inner_single_left],
      smul_eq_mul, ← SchwartzMap.fourier_coe]
    congr 1; congr 1; push_cast; ring
  filter_upwards [fourier_weylMomentum_apply_ae d j t (φ.toLp 2 μ),
    fourier_schwartz_toLp_ae d φ, hfour_tr] with ξ h1 h2 h3
  rw [h1, h2, h3, hfour_shift]

/-- Pointwise almost-everywhere translation action of `weylMomentum d j t`:
$(V_j(t)\psi)(x) = \psi(x + t e_j)$. -/
theorem weylMomentum_apply_ae (d : ℕ) (j : Fin d) (t : ℝ) (ψ : ConfigL2 d) :
    (weylMomentum d j t ψ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin d) ↦ ψ (x + t • EuclideanSpace.single j 1) := by
  have h : weylMomentum d j t ψ = translateConfig d (t • EuclideanSpace.single j 1) ψ :=
    congrArg (fun T : ConfigL2 d →L[ℂ] ConfigL2 d ↦ T ψ) (weylMomentum_eq_translateConfig d j t)
  rw [h]; exact coeFn_translateConfig_ae d (t • EuclideanSpace.single j 1) ψ

private lemma weylPosition_mul_weylMomentum_apply_ae (d : ℕ) (j k : Fin d) (s t : ℝ)
    (ψ : ConfigL2 d) :
    ((weylPosition d j s * weylMomentum d k t) ψ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (Complex.I * (s : ℂ) * (x j : ℂ)) *
          ψ (x + t • EuclideanSpace.single k (1 : ℝ)) := by
  filter_upwards [weylPosition_apply_ae d j s (weylMomentum d k t ψ),
    weylMomentum_apply_ae d k t ψ] with x h1 h2
  change (weylPosition d j s (weylMomentum d k t ψ) : EuclideanSpace ℝ (Fin d) → ℂ) x = _
  rw [h1, h2]

private lemma weylMomentum_mul_weylPosition_apply_ae (d : ℕ) (j k : Fin d) (s t : ℝ)
    (ψ : ConfigL2 d) :
    ((weylMomentum d k t * weylPosition d j s) ψ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (Complex.I * (s : ℂ) * ((x + t • EuclideanSpace.single k (1 : ℝ)) j : ℂ)) *
          ψ (x + t • EuclideanSpace.single k (1 : ℝ)) := by
  let v : EuclideanSpace ℝ (Fin d) := t • EuclideanSpace.single k (1 : ℝ)
  have hcomp := (measurePreserving_add_right
    (volume : Measure (EuclideanSpace ℝ (Fin d))) v).quasiMeasurePreserving.ae_eq_comp
    (weylPosition_apply_ae d j s ψ)
  filter_upwards [weylMomentum_apply_ae d k t (weylPosition d j s ψ), hcomp] with x h1 h2
  change (weylMomentum d k t (weylPosition d j s ψ) : EuclideanSpace ℝ (Fin d) → ℂ) x = _
  exact h1.trans h2

/-- **Weyl canonical commutation relation (same coordinate)**:
$U_j(s) V_j(t) = e^{-i s t} V_j(t) U_j(s)$. -/
theorem weylPosition_mul_weylMomentum (d : ℕ) (j : Fin d) (s t : ℝ) :
    weylPosition d j s * weylMomentum d j t =
      Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) •
        (weylMomentum d j t * weylPosition d j s) := by
  ext1 ψ; refine Lp.ext ?_
  filter_upwards [weylPosition_mul_weylMomentum_apply_ae d j j s t ψ,
    Lp.coeFn_smul (Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)))
      ((weylMomentum d j t * weylPosition d j s) ψ),
    weylMomentum_mul_weylPosition_apply_ae d j j s t ψ] with x hUV hsmul hVU
  rw [smul_apply, hUV, hsmul, Pi.smul_apply, smul_eq_mul, hVU,
    show (x + t • EuclideanSpace.single j (1 : ℝ)) j = x j + t by simp]
  push_cast; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring

/-- Swapped form of the **Weyl canonical commutation relation (same coordinate)**:
$V_j(t) U_j(s) = e^{i s t} U_j(s) V_j(t)$. -/
theorem weylMomentum_mul_weylPosition (d : ℕ) (j : Fin d) (s t : ℝ) :
    weylMomentum d j t * weylPosition d j s =
      Complex.exp (Complex.I * (s : ℂ) * (t : ℂ)) •
        (weylPosition d j s * weylMomentum d j t) := by
  rw [weylPosition_mul_weylMomentum, smul_smul, ← Complex.exp_add]
  have hexp : Complex.I * (s : ℂ) * (t : ℂ) + -Complex.I * (s : ℂ) * (t : ℂ) = 0 := by ring
  rw [hexp, Complex.exp_zero, one_smul]

/-- **$\pi$-anticommutation law**: whenever $s t = \pm \pi$, $U_j(s)$ and $V_j(t)$ anticommute:
$U_j(s) V_j(t) = - V_j(t) U_j(s)$. -/
theorem weylPosition_mul_weylMomentum_pi (d : ℕ) (j : Fin d) {s t : ℝ}
    (hst : s * t = Real.pi ∨ s * t = -Real.pi) :
    weylPosition d j s * weylMomentum d j t = -(weylMomentum d j t * weylPosition d j s) := by
  rw [weylPosition_mul_weylMomentum]
  have hexp : Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ)) = -1 := by
    have hmul : (s : ℂ) * (t : ℂ) = ((s * t : ℝ) : ℂ) := by push_cast; rfl
    rw [mul_assoc, hmul]
    rcases hst with h | h <;> rw [h]
    · rw [show -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) by ring]
      exact Complex.exp_neg_pi_mul_I
    · rw [Complex.ofReal_neg,
        show -Complex.I * -(Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring]
      exact Complex.exp_pi_mul_I
  rw [hexp, neg_one_smul]

/-- **Weyl canonical commutation relation (distinct coordinates)**: for $j \neq k$,
$U_j(s)$ and $V_k(t)$ commute. -/
theorem commute_weylPosition_weylMomentum_of_ne (d : ℕ) {j k : Fin d} (hjk : j ≠ k) (s t : ℝ) :
    Commute (weylPosition d j s) (weylMomentum d k t) := by
  ext1 ψ; refine Lp.ext ?_
  filter_upwards [weylPosition_mul_weylMomentum_apply_ae d j k s t ψ,
    weylMomentum_mul_weylPosition_apply_ae d j k s t ψ] with x hUV hVU
  rw [hUV, hVU, show (x + t • EuclideanSpace.single k (1 : ℝ)) j = x j by simp [hjk]]

end WeylCCRRelations

/-! ### 5. Cosine Observables (Clifton--Myrvold Bounded CCR Algebra) & Non-Vacuity Witnesses -/

section CosineAndWitnesses

/-- Bounded cosine position observable $A_j = \cos(a Q_j) = \frac{1}{2}(U_j(-a) + U_j(a))$
on `ConfigL2 d`. -/
def cosPositionOp (d : ℕ) (j : Fin d) (a : ℝ) : ConfigL2 d →L[ℂ] ConfigL2 d :=
  (2 : ℂ)⁻¹ • (weylPosition d j (-a) + weylPosition d j a)

/-- Definitional expansion of `cosPositionOp`. -/
theorem cosPositionOp_def (d : ℕ) (j : Fin d) (a : ℝ) :
    cosPositionOp d j a = (2 : ℂ)⁻¹ • (weylPosition d j (-a) + weylPosition d j a) := (rfl)

/-- Pointwise almost-everywhere action of `cosPositionOp d j a`. -/
theorem cosPositionOp_apply_ae (d : ℕ) (j : Fin d) (a : ℝ) (ψ : ConfigL2 d) :
    (cosPositionOp d j a ψ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin d) ↦ (Real.cos (a * x j) : ℂ) * ψ x := by
  rw [cosPositionOp_def]
  filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹ (weylPosition d j (-a) ψ + weylPosition d j a ψ),
    Lp.coeFn_add (weylPosition d j (-a) ψ) (weylPosition d j a ψ),
    weylPosition_apply_ae d j (-a) ψ, weylPosition_apply_ae d j a ψ]
    with x hsmul hadd hneg hpos
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    at hsmul hadd ⊢
  rw [hsmul, hadd, hneg, hpos, Complex.ofReal_cos, Complex.cos]
  push_cast
  have h1 : Complex.exp ((a : ℂ) * (x j : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) := by congr 1; ring
  have h2 : Complex.exp (-((a : ℂ) * (x j : ℂ)) * Complex.I) =
      Complex.exp (Complex.I * (-a : ℂ) * (x j : ℂ)) := by congr 1; ring
  rw [h1, h2]; ring

private lemma isSelfAdjoint_half_add_expISymbol {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (P : TauCeti.ProjValMeasure ℝ H) (a : ℝ) :
    IsSelfAdjoint ((2 : ℂ)⁻¹ • (P.integral (TauCeti.ProjValMeasure.expISymbol (-a)) +
      P.integral (TauCeti.ProjValMeasure.expISymbol a))) := by
  rw [IsSelfAdjoint, star_smul, star_add, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, pvm_expISymbol_adjoint, pvm_expISymbol_adjoint, neg_neg,
    add_comm]
  congr 1; simp

/-- `cosPositionOp d j a` is a bounded self-adjoint operator on `ConfigL2 d`. -/
theorem isSelfAdjoint_cosPositionOp (d : ℕ) (j : Fin d) (a : ℝ) :
    IsSelfAdjoint (cosPositionOp d j a) := isSelfAdjoint_half_add_expISymbol _ a

/-- Bounded cosine momentum observable $B_j = \cos(b P_j) = \frac{1}{2}(V_j(-b) + V_j(b))$
on `ConfigL2 d`. -/
def cosMomentumOp (d : ℕ) (j : Fin d) (b : ℝ) : ConfigL2 d →L[ℂ] ConfigL2 d :=
  (2 : ℂ)⁻¹ • (weylMomentum d j (-b) + weylMomentum d j b)

/-- Definitional expansion of `cosMomentumOp`. -/
theorem cosMomentumOp_def (d : ℕ) (j : Fin d) (b : ℝ) :
    cosMomentumOp d j b = (2 : ℂ)⁻¹ • (weylMomentum d j (-b) + weylMomentum d j b) := (rfl)

/-- Pointwise almost-everywhere action of `cosMomentumOp d j b`. -/
theorem cosMomentumOp_apply_ae (d : ℕ) (j : Fin d) (b : ℝ) (ψ : ConfigL2 d) :
    (cosMomentumOp d j b ψ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin d) ↦
        (2 : ℂ)⁻¹ * (ψ (x + (-b) • EuclideanSpace.single j 1) +
          ψ (x + b • EuclideanSpace.single j 1)) := by
  rw [cosMomentumOp_def]
  filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹ (weylMomentum d j (-b) ψ + weylMomentum d j b ψ),
    Lp.coeFn_add (weylMomentum d j (-b) ψ) (weylMomentum d j b ψ),
    weylMomentum_apply_ae d j (-b) ψ, weylMomentum_apply_ae d j b ψ]
    with x hsmul hadd hneg hpos
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    at hsmul hadd ⊢
  rw [hsmul, hadd, hneg, hpos]

/-- `cosMomentumOp d j b` is a bounded self-adjoint operator on `ConfigL2 d`. -/
theorem isSelfAdjoint_cosMomentumOp (d : ℕ) (j : Fin d) (b : ℝ) :
    IsSelfAdjoint (cosMomentumOp d j b) := isSelfAdjoint_half_add_expISymbol _ b

private lemma spectralPVM_eq_realSpectralPVM {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    A.spectralPVM hA = A.realSpectralPVM hA := by
  have hz : (-Complex.I).im ≠ 0 := by simp
  refine LinearPMap.eq_realSpectralPVM_of_integral_resolvent hA (hz := hz) ?_
  rw [← LinearPMap.spectralPVM_resolvent hA hz]; congr 1; ext r; simp

private lemma half_add_expISymbol_integral_eq_borelFunc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (a : ℝ) :
    ((2 : ℂ)⁻¹ • ((A.realSpectralPVM hA).integral (TauCeti.ProjValMeasure.expISymbol (-a)) +
      (A.realSpectralPVM hA).integral (TauCeti.ProjValMeasure.expISymbol a))).toLinearMap.toPMap
        ⊤ =
      A.borelFunc hA (fun x ↦ Real.cos (a * x)) (by fun_prop) := by
  let sym : TauCeti.BoundedBorelFunction ℝ :=
    TauCeti.BoundedBorelFunction.ofFunction (fun r : ℝ ↦ (Real.cos (a * r) : ℂ))
      (Complex.continuous_ofReal.measurable.comp (by fun_prop))
      ⟨1, zero_le_one, fun r ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one (a * r)⟩
  have hsym : (2 : ℂ)⁻¹ • (TauCeti.ProjValMeasure.expISymbol (-a) +
      TauCeti.ProjValMeasure.expISymbol a) = sym := by
    refine TauCeti.BoundedBorelFunction.ext fun r ↦ ?_
    simp only [sym, TauCeti.BoundedBorelFunction.smul_apply, TauCeti.BoundedBorelFunction.add_apply,
      TauCeti.ProjValMeasure.expISymbol_apply, TauCeti.BoundedBorelFunction.ofFunction_apply,
      Complex.ofReal_cos, Complex.cos]
    push_cast
    have h1 : Complex.exp ((a : ℂ) * (r : ℂ) * Complex.I) =
        Complex.exp (Complex.I * (a : ℂ) * (r : ℂ)) := by congr 1; ring
    have h2 : Complex.exp (-((a : ℂ) * (r : ℂ)) * Complex.I) =
        Complex.exp (Complex.I * (-a : ℂ) * (r : ℂ)) := by congr 1; ring
    rw [h1, h2]; ring
  have hint : (2 : ℂ)⁻¹ •
      ((A.realSpectralPVM hA).integral (TauCeti.ProjValMeasure.expISymbol (-a)) +
        (A.realSpectralPVM hA).integral (TauCeti.ProjValMeasure.expISymbol a)) =
      (A.spectralPVM hA).integral sym := by
    rw [← map_add, ← map_smul, hsym, spectralPVM_eq_realSpectralPVM hA]
  rw [hint, LinearPMap.borelFunc_eq_integral_of_bdd hA (by fun_prop) zero_le_one
    (fun r ↦ Real.abs_cos_le_one (a * r))]

/-- `cosPositionOp d j a` agrees with the unbounded Borel functional calculus of `positionOp d j`
applied to $x \mapsto \cos(a x)$. -/
theorem cosPositionOp_eq_borelFunc (d : ℕ) (j : Fin d) (a : ℝ) :
    (cosPositionOp d j a : ConfigL2 d →L[ℂ] ConfigL2 d).toLinearMap.toPMap ⊤ =
      (positionOp d j).borelFunc (isSelfAdjoint_positionOp d j)
        (fun x ↦ Real.cos (a * x)) (by fun_prop) :=
  half_add_expISymbol_integral_eq_borelFunc (isSelfAdjoint_positionOp d j) a

/-- `cosMomentumOp d j b` agrees with the unbounded Borel functional calculus of `momentumOp d j`
applied to $p \mapsto \cos(b p)$. -/
theorem cosMomentumOp_eq_borelFunc (d : ℕ) (j : Fin d) (b : ℝ) :
    (cosMomentumOp d j b : ConfigL2 d →L[ℂ] ConfigL2 d).toLinearMap.toPMap ⊤ =
      (momentumOp d j).borelFunc (isSelfAdjoint_momentumOp d j)
        (fun p ↦ Real.cos (b * p)) (by fun_prop) :=
  half_add_expISymbol_integral_eq_borelFunc (isSelfAdjoint_momentumOp d j) b

private lemma commute_half_add {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] {x₁ x₂ y₁ y₂ : R} (h11 : Commute x₁ y₁) (h21 : Commute x₂ y₁)
    (h12 : Commute x₁ y₂) (h22 : Commute x₂ y₂) :
    Commute ((2 : ℂ)⁻¹ • (x₁ + x₂)) ((2 : ℂ)⁻¹ • (y₁ + y₂)) :=
  ((h11.add_left h21).add_right (h12.add_left h22)).smul_left _ |>.smul_right _

/-- Position cosine observables commute for all coordinates $j, k$ and parameters $a, b$. -/
theorem commute_cosPositionOp (d : ℕ) (j k : Fin d) (a b : ℝ) :
    Commute (cosPositionOp d j a) (cosPositionOp d k b) :=
  commute_half_add (commute_weylPosition d j k (-a) (-b)) (commute_weylPosition d j k a (-b))
    (commute_weylPosition d j k (-a) b) (commute_weylPosition d j k a b)

/-- Momentum cosine observables commute for all coordinates $j, k$ and parameters $a, b$. -/
theorem commute_cosMomentumOp (d : ℕ) (j k : Fin d) (a b : ℝ) :
    Commute (cosMomentumOp d j a) (cosMomentumOp d k b) :=
  commute_half_add (commute_weylMomentum d j k (-a) (-b)) (commute_weylMomentum d j k a (-b))
    (commute_weylMomentum d j k (-a) b) (commute_weylMomentum d j k a b)

/-- Position and momentum cosine observables on distinct coordinates $j \neq k$ commute. -/
theorem commute_cosPositionOp_cosMomentumOp_of_ne (d : ℕ) {j k : Fin d} (hjk : j ≠ k)
    (a b : ℝ) :
    Commute (cosPositionOp d j a) (cosMomentumOp d k b) :=
  commute_half_add (commute_weylPosition_weylMomentum_of_ne d hjk (-a) (-b))
    (commute_weylPosition_weylMomentum_of_ne d hjk a (-b))
    (commute_weylPosition_weylMomentum_of_ne d hjk (-a) b)
    (commute_weylPosition_weylMomentum_of_ne d hjk a b)

/-- **Same-coordinate cosine anticommutation**: for $a \neq 0$,
$\cos(a Q_j) \cos\bigl(\frac{\pi}{a} P_j\bigr) = -\cos\bigl(\frac{\pi}{a} P_j\bigr) \cos(a Q_j)$. -/
theorem cosPositionOp_mul_cosMomentumOp_pi_div (d : ℕ) (j : Fin d) {a : ℝ} (ha : a ≠ 0) :
    cosPositionOp d j a * cosMomentumOp d j (Real.pi / a) =
      -(cosMomentumOp d j (Real.pi / a) * cosPositionOp d j a) := by
  let b : ℝ := Real.pi / a
  have hab : a * b = Real.pi := mul_div_cancel₀ Real.pi ha
  have h1 := weylPosition_mul_weylMomentum_pi d j (Or.inl (by rw [neg_mul_neg, hab]))
  have h2 := weylPosition_mul_weylMomentum_pi d j (Or.inr (by rw [neg_mul, hab]))
  have h3 := weylPosition_mul_weylMomentum_pi d j (Or.inr (by rw [mul_neg, hab]))
  have h4 := weylPosition_mul_weylMomentum_pi d j (Or.inl hab)
  rw [cosPositionOp_def, cosMomentumOp_def]
  change ((2 : ℂ)⁻¹ • (weylPosition d j (-a) + weylPosition d j a)) *
      ((2 : ℂ)⁻¹ • (weylMomentum d j (-b) + weylMomentum d j b)) =
    -(((2 : ℂ)⁻¹ • (weylMomentum d j (-b) + weylMomentum d j b)) *
      ((2 : ℂ)⁻¹ • (weylPosition d j (-a) + weylPosition d j a)))
  simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul, h1, h2, h3, h4]
  module

private lemma isSelfAdjoint_mul_of_commute {R : Type*} [Monoid R] [StarMul R] {x y : R}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) (hxy : Commute x y) :
    IsSelfAdjoint (x * y) := by
  rw [IsSelfAdjoint, star_mul, hx.star_eq, hy.star_eq, hxy.eq]

/-- **Clifton--Myrvold 2-mode sign-flip identity**: for distinct coordinates $j \neq k$ and
$a \neq 0$, setting $A_j = \cos(a Q_j)$, $A_k = \cos(a Q_k)$,
$B_j = \cos\bigl(\frac{\pi}{a} P_j\bigr)$, and $B_k = \cos\bigl(\frac{\pi}{a} P_k\bigr)$, the pairs
$(A_j A_k, B_k B_j)$ and $(A_j B_k, A_k B_j)$ each commute (yielding self-adjoint products) and
satisfy $(A_j A_k)(B_k B_j) = -(A_j B_k)(A_k B_j)$. -/
theorem cliftonMyrvold_commute_and_neg (d : ℕ) {j k : Fin d} (hjk : j ≠ k)
    {a : ℝ} (ha : a ≠ 0) :
    let A_j := cosPositionOp d j a
    let A_k := cosPositionOp d k a
    let B_j := cosMomentumOp d j (Real.pi / a)
    let B_k := cosMomentumOp d k (Real.pi / a)
    Commute (A_j * A_k) (B_k * B_j) ∧
    IsSelfAdjoint ((A_j * A_k) * (B_k * B_j)) ∧
    Commute (A_j * B_k) (A_k * B_j) ∧
    IsSelfAdjoint ((A_j * B_k) * (A_k * B_j)) ∧
    (A_j * A_k) * (B_k * B_j) = -((A_j * B_k) * (A_k * B_j)) := by
  intro A_j A_k B_j B_k
  have hAA : A_j * A_k = A_k * A_j := commute_cosPositionOp d j k a a
  have hBB : B_j * B_k = B_k * B_j := commute_cosMomentumOp d j k (Real.pi / a) (Real.pi / a)
  have hAB_jk : A_j * B_k = B_k * A_j :=
    commute_cosPositionOp_cosMomentumOp_of_ne d hjk a (Real.pi / a)
  have hAB_kj : A_k * B_j = B_j * A_k :=
    commute_cosPositionOp_cosMomentumOp_of_ne d hjk.symm a (Real.pi / a)
  have hanti_j : A_j * B_j = -(B_j * A_j) := cosPositionOp_mul_cosMomentumOp_pi_div d j ha
  have hanti_k : A_k * B_k = -(B_k * A_k) := cosPositionOp_mul_cosMomentumOp_pi_div d k ha
  have hsign : (A_j * A_k) * (B_k * B_j) = -((A_j * B_k) * (A_k * B_j)) := by
    calc (A_j * A_k) * (B_k * B_j) = A_j * (A_k * B_k) * B_j := by simp only [mul_assoc]
      _ = A_j * (-(B_k * A_k)) * B_j := by rw [hanti_k]
      _ = -((A_j * B_k) * (A_k * B_j)) := by simp only [neg_mul, mul_neg, mul_assoc]
  have hcomm1 : Commute (A_j * A_k) (B_k * B_j) := by
    rw [Commute, SemiconjBy, hsign]
    calc -((A_j * B_k) * (A_k * B_j)) = -((B_k * A_j) * (B_j * A_k)) := by rw [hAB_jk, hAB_kj]
      _ = -(B_k * (A_j * B_j) * A_k) := by simp only [mul_assoc]
      _ = -(B_k * (-(B_j * A_j)) * A_k) := by rw [hanti_j]
      _ = (B_k * B_j) * (A_j * A_k) := by
          simp only [neg_mul, mul_neg, neg_neg, mul_assoc, hAA]
  have hcomm2 : Commute (A_j * B_k) (A_k * B_j) := by
    rw [Commute, SemiconjBy]
    calc (A_j * B_k) * (A_k * B_j) = -((A_j * A_k) * (B_k * B_j)) := by rw [hsign, neg_neg]
      _ = -((A_k * A_j) * (B_j * B_k)) := by rw [hAA, hBB]
      _ = -(A_k * (A_j * B_j) * B_k) := by simp only [mul_assoc]
      _ = -(A_k * (-(B_j * A_j)) * B_k) := by rw [hanti_j]
      _ = (A_k * B_j) * (A_j * B_k) := by
          simp only [neg_mul, mul_neg, neg_neg, mul_assoc, hAB_jk]
  have hsa1 := isSelfAdjoint_mul_of_commute
    (isSelfAdjoint_mul_of_commute (isSelfAdjoint_cosPositionOp d j a)
      (isSelfAdjoint_cosPositionOp d k a) hAA)
    (isSelfAdjoint_mul_of_commute (isSelfAdjoint_cosMomentumOp d k (Real.pi / a))
      (isSelfAdjoint_cosMomentumOp d j (Real.pi / a)) hBB.symm)
    hcomm1
  have hsa2 := isSelfAdjoint_mul_of_commute
    (isSelfAdjoint_mul_of_commute (isSelfAdjoint_cosPositionOp d j a)
      (isSelfAdjoint_cosMomentumOp d k (Real.pi / a)) hAB_jk)
    (isSelfAdjoint_mul_of_commute (isSelfAdjoint_cosPositionOp d k a)
      (isSelfAdjoint_cosMomentumOp d j (Real.pi / a)) hAB_kj)
    hcomm2
  exact ⟨hcomm1, hsa1, hcomm2, hsa2, hsign⟩

private def unitCubeSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1)

private lemma measurableSet_unitCubeSet (d : ℕ) : MeasurableSet (unitCubeSet d) :=
  (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable

private lemma volume_unitCubeSet (d : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (unitCubeSet d) = 1 := by
  rw [unitCubeSet, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
  simp

private def unitCubeLp (d : ℕ) : ConfigL2 d :=
  indicatorConstLp 2 (measurableSet_unitCubeSet d) (by simp [volume_unitCubeSet]) (1 : ℂ)

private lemma norm_unitCubeLp (d : ℕ) : ‖unitCubeLp d‖ = 1 := by
  rw [unitCubeLp, norm_indicatorConstLp (by norm_num) (by simp)]
  simp [measureReal_def, volume_unitCubeSet]

/-- For every dimension `d : ℕ`, `ConfigL2 d` is a nontrivial Hilbert space. -/
theorem nontrivial_configL2 (d : ℕ) : Nontrivial (ConfigL2 d) := by
  refine ⟨⟨unitCubeLp d, 0, fun h0 ↦ ?_⟩⟩
  have h := norm_unitCubeLp d; rw [h0, norm_zero] at h; norm_num at h

/-- **Non-vacuity witness for the Weyl CCR**: on the nontrivial Hilbert space `ConfigL2 1`,
`weylPosition 1 0 1` and `weylMomentum 1 0 Real.pi` anticommute and do not commute. -/
theorem exists_weylCCR_witness :
    Nontrivial (ConfigL2 1) ∧
      weylPosition 1 0 1 * weylMomentum 1 0 Real.pi =
        -(weylMomentum 1 0 Real.pi * weylPosition 1 0 1) ∧
      weylPosition 1 0 1 * weylMomentum 1 0 Real.pi ≠
        weylMomentum 1 0 Real.pi * weylPosition 1 0 1 := by
  have hanti := weylPosition_mul_weylMomentum_pi 1 0 (Or.inl (one_mul Real.pi))
  refine ⟨nontrivial_configL2 1, hanti, fun hcomm ↦ ?_⟩
  have h1 : (weylPosition 1 0 1 * weylMomentum 1 0 Real.pi) (unitCubeLp 1) =
      -(weylPosition 1 0 1 * weylMomentum 1 0 Real.pi) (unitCubeLp 1) := by
    nth_rw 1 [hanti]; rw [hcomm]; rfl
  have h2 : (weylPosition 1 0 1 * weylMomentum 1 0 Real.pi) (unitCubeLp 1) = 0 := by
    have hadd := eq_neg_iff_add_eq_zero.mp h1
    rw [← two_smul ℂ] at hadd
    exact (smul_eq_zero.mp hadd).resolve_left two_ne_zero
  have hnorm : ‖(weylPosition 1 0 1 * weylMomentum 1 0 Real.pi) (unitCubeLp 1)‖ = 1 := by
    change ‖weylPosition 1 0 1 (weylMomentum 1 0 Real.pi (unitCubeLp 1))‖ = 1
    rw [norm_weylPosition_apply, norm_weylMomentum_apply, norm_unitCubeLp]
  rw [h2, norm_zero] at hnorm; norm_num at hnorm

private lemma mem_unitCubeSet_two_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ unitCubeSet 2 ↔ (x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1) := by
  simp only [unitCubeSet, Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Ioo,
    forall_true_left, Fin.forall_fin_two]

private lemma cos_neg_of_mem_Ioo_pi {y : ℝ} (hy : y ∈ Set.Ioo Real.pi (Real.pi + 1)) :
    Real.cos y < 0 := by
  have h1 : (1 : ℝ) < Real.pi / 2 := by
    simpa using div_lt_div_of_pos_right (by linarith [Real.pi_gt_three] : (2 : ℝ) < Real.pi)
      zero_lt_two
  have hlt : y - Real.pi < Real.pi / 2 := lt_trans (sub_lt_iff_lt_add'.mpr hy.2) h1
  have hgt : -(Real.pi / 2) < y - Real.pi :=
    lt_trans (neg_lt_zero.mpr (by positivity)) (sub_pos.mpr hy.1)
  rw [show y = (y - Real.pi) + Real.pi by ring, Real.cos_add_pi]
  exact neg_neg_iff_pos.mpr (Real.cos_pos_of_mem_Ioo ⟨hgt, hlt⟩)

/-- **Non-vacuity witness for the Clifton--Myrvold cosine algebra**: on the nontrivial Hilbert
space `ConfigL2 2`, the 2-mode operators $A_0 A_1$, $B_1 B_0$, $A_0 B_1$, $A_1 B_0$ satisfy the
commutation, self-adjointness, and sign-flip identities with nonzero, non-equal products. -/
theorem exists_cliftonMyrvold_witness :
    let A₀ := cosPositionOp 2 0 1
    let A₁ := cosPositionOp 2 1 1
    let B₀ := cosMomentumOp 2 0 Real.pi
    let B₁ := cosMomentumOp 2 1 Real.pi
    Nontrivial (ConfigL2 2) ∧
      Commute (A₀ * A₁) (B₁ * B₀) ∧
      IsSelfAdjoint ((A₀ * A₁) * (B₁ * B₀)) ∧
      Commute (A₀ * B₁) (A₁ * B₀) ∧
      IsSelfAdjoint ((A₀ * B₁) * (A₁ * B₀)) ∧
      (A₀ * A₁) * (B₁ * B₀) = -((A₀ * B₁) * (A₁ * B₀)) ∧
      (A₀ * A₁) * (B₁ * B₀) ≠ 0 ∧
      (A₀ * A₁) * (B₁ * B₀) ≠ (A₀ * B₁) * (A₁ * B₀) := by
  intro A₀ A₁ B₀ B₁
  have hcm := cliftonMyrvold_commute_and_neg 2 (by decide : (0 : Fin 2) ≠ 1) one_ne_zero
  rw [div_one] at hcm
  rcases hcm with ⟨hcomm1, hsa1, hcomm2, hsa2, hsign⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let shift : EuclideanSpace ℝ (Fin 2) := Real.pi • e₀ + Real.pi • e₁
  let S : Set (EuclideanSpace ℝ (Fin 2)) := (fun x ↦ x + (-shift)) ⁻¹' unitCubeSet 2
  have hS_vol : (volume : Measure (EuclideanSpace ℝ (Fin 2))) S = 1 := by
    rw [(measurePreserving_add_right volume (-shift)).measure_preimage
      (measurableSet_unitCubeSet 2).nullMeasurableSet, volume_unitCubeSet]
  have hcube_ae : (unitCubeLp 2 : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      (unitCubeSet 2).indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn (p := 2) (hs := measurableSet_unitCubeSet 2)
      (hμs := by simp [volume_unitCubeSet]) (c := (1 : ℂ))
  have hB₀_ae : (B₀ (unitCubeLp 2) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      fun x ↦ (2 : ℂ)⁻¹ *
        ((unitCubeSet 2).indicator (fun _ ↦ (1 : ℂ)) (x + (-Real.pi) • e₀) +
          (unitCubeSet 2).indicator (fun _ ↦ (1 : ℂ)) (x + Real.pi • e₀)) := by
    have hm := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      ((-Real.pi) • e₀)).quasiMeasurePreserving.ae_eq_comp hcube_ae
    have hp := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (Real.pi • e₀)).quasiMeasurePreserving.ae_eq_comp hcube_ae
    filter_upwards [cosMomentumOp_apply_ae 2 0 Real.pi (unitCubeLp 2), hm, hp] with x hB h1 h2
    rw [hB]; exact congrArg (fun z ↦ (2 : ℂ)⁻¹ * z) (congrArg₂ (· + ·) h1 h2)
  have hprod_ae : (((A₀ * A₁) * (B₁ * B₀)) (unitCubeLp 2) :
      EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      fun x ↦ (Real.cos (x 0) : ℂ) * ((Real.cos (x 1) : ℂ) *
        ((B₁ * B₀) (unitCubeLp 2) : EuclideanSpace ℝ (Fin 2) → ℂ) x) := by
    filter_upwards [cosPositionOp_apply_ae 2 0 1 ((A₁ * (B₁ * B₀)) (unitCubeLp 2)),
      cosPositionOp_apply_ae 2 1 1 ((B₁ * B₀) (unitCubeLp 2))] with x hA₀ hA₁
    simp only [mul_apply_eq_comp, one_mul] at hA₀ hA₁ ⊢
    rw [hA₀, hA₁]
  have hm1 := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    ((-Real.pi) • e₁)).quasiMeasurePreserving.ae_eq_comp hB₀_ae
  have hp1 := (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    (Real.pi • e₁)).quasiMeasurePreserving.ae_eq_comp hB₀_ae
  have hne_zero : (A₀ * A₁) * (B₁ * B₀) ≠ 0 := by
    intro h0
    have hpsi0 : (((A₀ * A₁) * (B₁ * B₀)) (unitCubeLp 2) :
        EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume] 0 := by
      rw [h0]; exact Lp.coeFn_zero ℂ 2 volume
    have hcontra : ∀ᵐ x ∂volume, x ∈ S → False := by
      filter_upwards [hprod_ae, cosMomentumOp_apply_ae 2 1 Real.pi (B₀ (unitCubeLp 2)),
        hm1, hp1, hpsi0] with x hp hB1 hB0m hB0p hzero hxS
      dsimp only [Function.comp_apply] at hB0m hB0p
      have hmem : x + (-shift) ∈ unitCubeSet 2 := hxS
      rw [mem_unitCubeSet_two_iff] at hmem
      have he00 : e₀ 0 = 1 := by simp [e₀]
      have he01 : e₀ 1 = 0 := by simp [e₀]
      have he10 : e₁ 0 = 0 := by simp [e₁]
      have he11 : e₁ 1 = 1 := by simp [e₁]
      have hx0 : x 0 ∈ Set.Ioo Real.pi (Real.pi + 1) := by
        have h := hmem.1
        simp only [shift, WithLp.ofLp_add, WithLp.ofLp_neg, Pi.add_apply, Pi.neg_apply,
          PiLp.smul_apply, smul_eq_mul, he00, he10, mul_one, mul_zero, add_zero] at h
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      have hx1 : x 1 ∈ Set.Ioo Real.pi (Real.pi + 1) := by
        have h := hmem.2
        simp only [shift, WithLp.ofLp_add, WithLp.ofLp_neg, Pi.add_apply, Pi.neg_apply,
          PiLp.smul_apply, smul_eq_mul, he01, he11, mul_one, mul_zero, zero_add] at h
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h_mm : x + (-Real.pi) • e₁ + (-Real.pi) • e₀ ∈ unitCubeSet 2 := by
        rw [mem_unitCubeSet_two_iff]
        simp only [WithLp.ofLp_add, Pi.add_apply, PiLp.smul_apply, smul_eq_mul,
          he00, he01, he10, he11, mul_one, mul_zero, add_zero]
        exact ⟨⟨by linarith [hx0.1], by linarith [hx0.2]⟩,
          ⟨by linarith [hx1.1], by linarith [hx1.2]⟩⟩
      have h_mp : x + (-Real.pi) • e₁ + Real.pi • e₀ ∉ unitCubeSet 2 := by
        rw [mem_unitCubeSet_two_iff, not_and]; intro h1 _
        simp only [WithLp.ofLp_add, Pi.add_apply, PiLp.smul_apply, smul_eq_mul,
          he00, he10, mul_one, mul_zero, add_zero] at h1
        linarith [h1.2, hx0.1, hpi3]
      have h_pm : x + Real.pi • e₁ + (-Real.pi) • e₀ ∉ unitCubeSet 2 := by
        rw [mem_unitCubeSet_two_iff, not_and]; intro _ h2
        simp only [WithLp.ofLp_add, Pi.add_apply, PiLp.smul_apply, smul_eq_mul,
          he01, he11, mul_one, mul_zero, add_zero] at h2
        linarith [h2.2, hx1.1, hpi3]
      have h_pp : x + Real.pi • e₁ + Real.pi • e₀ ∉ unitCubeSet 2 := by
        rw [mem_unitCubeSet_two_iff, not_and]; intro h1 _
        simp only [WithLp.ofLp_add, Pi.add_apply, PiLp.smul_apply, smul_eq_mul,
          he00, he10, mul_one, mul_zero, add_zero] at h1
        linarith [h1.2, hx0.1, hpi3]
      have hB1' : ((B₁ * B₀) (unitCubeLp 2) : EuclideanSpace ℝ (Fin 2) → ℂ) x =
          (2 : ℂ)⁻¹ * ((B₀ (unitCubeLp 2) : EuclideanSpace ℝ (Fin 2) → ℂ) (x + (-Real.pi) • e₁) +
            (B₀ (unitCubeLp 2) : EuclideanSpace ℝ (Fin 2) → ℂ) (x + Real.pi • e₁)) := hB1
      have hval : (((A₀ * A₁) * (B₁ * B₀)) (unitCubeLp 2) :
          EuclideanSpace ℝ (Fin 2) → ℂ) x =
          ((Real.cos (x 0) * Real.cos (x 1) * (1 / 4 : ℝ) : ℝ) : ℂ) := by
        rw [hp, hB1', hB0m, hB0p, Set.indicator_of_mem h_mm, Set.indicator_of_notMem h_mp,
          Set.indicator_of_notMem h_pm, Set.indicator_of_notMem h_pp]
        push_cast; ring
      rw [hzero, Pi.zero_apply] at hval
      have hreal0 := Complex.ofReal_eq_zero.mp hval.symm
      exact (mul_pos (mul_pos_of_neg_of_neg (cos_neg_of_mem_Ioo_pi hx0)
        (cos_neg_of_mem_Ioo_pi hx1)) (by norm_num)).ne' hreal0
    have hS0 : (volume : Measure (EuclideanSpace ℝ (Fin 2))) S = 0 := by
      simpa [ae_iff] using hcontra
    rw [hS_vol] at hS0; exact one_ne_zero hS0
  refine ⟨nontrivial_configL2 2, hcomm1, hsa1, hcomm2, hsa2, hsign, hne_zero, fun heq ↦ ?_⟩
  have hneg_eq : (A₀ * A₁) * (B₁ * B₀) = -((A₀ * A₁) * (B₁ * B₀)) := by
    nth_rw 1 [hsign, ← heq]
  have h2 : (2 : ℂ) • ((A₀ * A₁) * (B₁ * B₀)) = 0 := by
    rw [two_smul ℂ]; exact eq_neg_iff_add_eq_zero.mp hneg_eq
  exact hne_zero ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

end CosineAndWitnesses

end WeylCCR

end
