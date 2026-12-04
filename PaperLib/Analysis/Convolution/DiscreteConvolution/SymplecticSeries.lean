/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Quotient

import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Symplectic Fourier Series and Discrete Convolution on $\ell^2(\Lambda)$

Let `E` be a finite-dimensional real inner product space, `J : E ≃ₗᵢ[ℝ] E` a skew-adjoint
isometry (`∀ x y, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ`), and `Λ : Submodule ℤ E` a full lattice. This file
constructs the symplectic annihilator lattice `annihilatorLattice Λ J`, the compact dual torus
`LatticeDualTorus Λ J` equipped with its canonical Haar probability measure `dualTorusMeasure Λ J`,
the unitary symplectic Fourier series `sympFourierSeries Λ J hJ`, and the discrete convolution
theory on $\ell^2(\Lambda)$.

## Main declarations

* `PaperLib.DiscreteConvolution.annihilatorLattice`: symplectic annihilator lattice `Λ^∘`.
* `PaperLib.DiscreteConvolution.LatticeDualTorus`: compact dual torus `E ⧸ Λ^∘`.
* `PaperLib.DiscreteConvolution.dualTorusMeasure`: canonical Haar probability measure on
  `LatticeDualTorus`.
* `PaperLib.DiscreteConvolution.measurePreserving_quotientMk_fundamentalDomainMeasure`: measure
  preservation from any fundamental domain of `Λ^∘` to `LatticeDualTorus Λ J`.
* `PaperLib.DiscreteConvolution.latticeDualChar`,
  `PaperLib.DiscreteConvolution.latticeDualCharBasis`: symplectic characters and orthonormal
  Hilbert basis of `L²(dualTorusMeasure Λ J)`.
* `PaperLib.DiscreteConvolution.sympFourierSeries`: unitary symplectic Fourier series
  `ℓ²(Λ) ≃ₗᵢ[ℂ] L²(dualTorusMeasure Λ J)`.
* `PaperLib.DiscreteConvolution.ae_eq_zero_of_forall_integral_mul_latticeDualChar_eq_zero`: `L¹`
  uniqueness for symplectic Fourier coefficients.
* `PaperLib.DiscreteConvolution.seqTranslate`, `PaperLib.DiscreteConvolution.seqStar`,
  `PaperLib.DiscreteConvolution.seqConvPointwise`: translation, involution, and discrete
  convolution on `ℓ²(ι)`.
* `PaperLib.DiscreteConvolution.sympFourierSeries_seqConv_of_memℓp`,
  `PaperLib.DiscreteConvolution.memℓp_seqConv_of_memLp_mul`,
  `PaperLib.DiscreteConvolution.memℓp_seqConv_of_memLp_top`: Fourier convolution multiplicativity.
* `PaperLib.DiscreteConvolution.sympRot2`, `PaperLib.DiscreteConvolution.stdLattice2`,
  `PaperLib.DiscreteConvolution.covolume_annihilatorLattice_stdLattice2`: standard 2D symplectic
  lattice example on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set Module
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Pointwise

namespace PaperLib.DiscreteConvolution

section Annihilator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The symplectic annihilator lattice `Λ^∘` associated with a skew-adjoint linear isometry `J`,
defined as the pullback of `ZLattice.dual Λ` along `J`. -/
@[expose] def annihilatorLattice (Λ : Submodule ℤ E) (J : E ≃ₗᵢ[ℝ] E) : Submodule ℤ E :=
  ZLattice.comap ℝ (ZLattice.dual Λ) J.toLinearEquiv.toLinearMap

theorem annihilatorLattice_def (Λ : Submodule ℤ E) (J : E ≃ₗᵢ[ℝ] E) :
    annihilatorLattice Λ J = ZLattice.comap ℝ (ZLattice.dual Λ) J.toLinearEquiv.toLinearMap :=
  rfl

/-- A vector `z` lies in `annihilatorLattice Λ J` iff `⟪J z, y⟫_ℝ` is an integer for every
`y ∈ Λ`. -/
theorem mem_annihilatorLattice_iff (Λ : Submodule ℤ E) (J : E ≃ₗᵢ[ℝ] E) {z : E} :
    z ∈ annihilatorLattice Λ J ↔ ∀ y ∈ Λ, ∃ m : ℤ, ⟪J z, y⟫_ℝ = m := by
  simp [annihilatorLattice_def]

/-- When `J` is skew-adjoint (`∀ x y, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ`), a vector `z` belongs to
`annihilatorLattice Λ J` iff `exp (2πi ⟪J v, z⟫) = 1` for every `v ∈ Λ`. -/
theorem mem_annihilatorLattice_iff_exp_eq_one (Λ : Submodule ℤ E) (J : E ≃ₗᵢ[ℝ] E)
    (hJ : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ) {z : E} :
    z ∈ annihilatorLattice Λ J ↔
      ∀ v ∈ Λ, Complex.exp (2 * Real.pi * Complex.I * (⟪J v, z⟫_ℝ : ℂ)) = 1 := by
  rw [mem_annihilatorLattice_iff]
  refine forall₂_congr fun y _ ↦ ?_
  have hinner : ⟪J y, z⟫_ℝ = -⟪J z, y⟫_ℝ := by
    rw [hJ, real_inner_comm y (J z)]
  rw [hinner, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    rw [hm]
    push_cast
    ring
  · rintro ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    have hnz : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hceq : ((-⟪J z, y⟫_ℝ : ℝ) : ℂ) = (m : ℂ) :=
      mul_left_cancel₀ hnz (by rw [hm]; ring)
    have hreq : (-⟪J z, y⟫_ℝ : ℝ) = (m : ℝ) := by exact_mod_cast hceq
    push_cast
    linarith

/-- The compact dual torus `E ⧸ (annihilatorLattice Λ J)`. -/
abbrev LatticeDualTorus (Λ : Submodule ℤ E) (J : E ≃ₗᵢ[ℝ] E) : Type _ :=
  E ⧸ (annihilatorLattice Λ J).toAddSubgroup

section FiniteDim

variable [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  (J : E ≃ₗᵢ[ℝ] E)

/-- `annihilatorLattice Λ J` is discrete as the pullback of the dual lattice along an isometry.
-/
instance instDiscreteTopologyAnnihilatorLattice : DiscreteTopology (annihilatorLattice Λ J) :=
  inferInstanceAs
    (DiscreteTopology (ZLattice.comap ℝ (ZLattice.dual Λ) J.toLinearEquiv.toLinearMap))

/-- The additive subgroup underlying `annihilatorLattice Λ J` is discrete. -/
instance instDiscreteTopologyToAddSubgroupAnnihilatorLattice :
    DiscreteTopology (annihilatorLattice Λ J).toAddSubgroup :=
  inferInstanceAs (DiscreteTopology (annihilatorLattice Λ J))

/-- `annihilatorLattice Λ J` is a full `ℤ`-lattice in `E`. -/
instance instIsZLatticeAnnihilatorLattice : IsZLattice ℝ (annihilatorLattice Λ J) :=
  inferInstanceAs
    (IsZLattice ℝ (ZLattice.comap ℝ (ZLattice.dual Λ) J.toLinearEquiv.toLinearMap))

/-- The `ℤ`-submodule of `(annihilatorLattice Λ J).toAddSubgroup` is discrete. -/
instance instDiscreteTopologyToIntSubmoduleAnnihilatorLattice :
    DiscreteTopology (annihilatorLattice Λ J).toAddSubgroup.toIntSubmodule :=
  instDiscreteTopologyAnnihilatorLattice Λ J

/-- The `ℤ`-submodule of `(annihilatorLattice Λ J).toAddSubgroup` is a full `ℤ`-lattice. -/
instance instIsZLatticeToIntSubmoduleAnnihilatorLattice :
    IsZLattice ℝ (annihilatorLattice Λ J).toAddSubgroup.toIntSubmodule :=
  instIsZLatticeAnnihilatorLattice Λ J

omit [IsZLattice ℝ Λ] in
/-- Taking the symplectic annihilator lattice twice recovers `Λ` when `J` is skew-adjoint. -/
@[simp]
theorem annihilatorLattice_annihilatorLattice (hJ : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ) :
    annihilatorLattice (annihilatorLattice Λ J) J = Λ := by
  have hJJ : ∀ x : E, J (J x) = -x := fun x ↦ ext_inner_right ℝ fun y ↦ by
    rw [hJ, J.inner_map_map, inner_neg_left]
  ext z
  simp only [annihilatorLattice_def, ZLattice.mem_comap, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, ZLattice.dual_comap, ZLattice.dual_dual, hJJ]
  rw [Submodule.neg_mem_iff]

private theorem secondCountableTopology_latticeDualTorus :
    SecondCountableTopology (LatticeDualTorus Λ J) := by
  let L := annihilatorLattice Λ J
  let b : Basis (Free.ChooseBasisIndex ℤ L) ℤ L.toAddSubgroup.toIntSubmodule :=
    Free.chooseBasis ℤ L
  let e := b.quotientLatticeEquiv (L := L.toAddSubgroup)
  exact e.toHomeomorph.isInducing.secondCountableTopology

section Measure

variable [MeasurableSpace E] [BorelSpace E]

/-- The covolume of `annihilatorLattice Λ J` equals `(ZLattice.covolume Λ volume)⁻¹`. -/
@[simp]
theorem covolume_annihilatorLattice :
    ZLattice.covolume (annihilatorLattice Λ J) volume = (ZLattice.covolume Λ volume)⁻¹ := by
  rw [annihilatorLattice_def, ← ZLattice.covolume_dual Λ]
  exact ZLattice.covolume_comap (ZLattice.dual Λ) volume volume (e := J.toContinuousLinearEquiv)
    J.measurePreserving

/-- The canonical Haar probability measure on `LatticeDualTorus Λ J`. -/
@[expose] def dualTorusMeasure : Measure (LatticeDualTorus Λ J) :=
  Measure.addHaarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp [Set.univ_nonempty]⟩

theorem dualTorusMeasure_def :
    dualTorusMeasure Λ J =
      Measure.addHaarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp [Set.univ_nonempty]⟩ :=
  rfl

/-- `dualTorusMeasure Λ J` is an additive Haar measure on `LatticeDualTorus Λ J`. -/
instance instIsAddHaarMeasureDualTorusMeasure :
    Measure.IsAddHaarMeasure (dualTorusMeasure Λ J) :=
  Measure.isAddHaarMeasure_addHaarMeasure _

/-- `dualTorusMeasure Λ J` is normalized as a probability measure on `LatticeDualTorus Λ J`. -/
instance instIsProbabilityMeasureDualTorusMeasure :
    IsProbabilityMeasure (dualTorusMeasure Λ J) :=
  ⟨Measure.addHaarMeasure_self⟩

/-- The canonical quotient map `E → LatticeDualTorus Λ J` is measure-preserving from the
normalized measure `(volume Ω)⁻¹ • volume.restrict Ω` on any fundamental domain `Ω` of
`annihilatorLattice Λ J` to `dualTorusMeasure Λ J`. -/
theorem measurePreserving_quotientMk_fundamentalDomainMeasure {Ω : Set E}
    (hΩ : IsAddFundamentalDomain (annihilatorLattice Λ J) Ω volume) :
    MeasurePreserving (QuotientAddGroup.mk : E → LatticeDualTorus Λ J)
      ((volume Ω)⁻¹ • volume.restrict Ω) (dualTorusMeasure Λ J) := by
  let L := annihilatorLattice Λ J
  let μ₀ : Measure E := (volume Ω)⁻¹ • volume.restrict Ω
  let π : E → LatticeDualTorus Λ J := QuotientAddGroup.mk
  have hmeas_π : Measurable π := QuotientAddGroup.continuous_mk.measurable
  have hvol_eq_cov : volume Ω = ENNReal.ofReal (ZLattice.covolume L volume) := by
    have : Countable L := (Free.chooseBasis ℤ L).repr.toEquiv.countable_iff.mpr inferInstance
    have : MeasurableVAdd L E := (inferInstance : MeasurableVAdd L.toAddSubgroup E)
    have : VAddInvariantMeasure L E volume :=
      (inferInstance : VAddInvariantMeasure L.toAddSubgroup E volume)
    let b := Free.chooseBasis ℤ L
    have hfin : volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) < ⊤ :=
      (ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ L)).measure_lt_top
    have heq : volume Ω = volume (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) :=
      hΩ.measure_eq (ZLattice.isAddFundamentalDomain b volume)
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hΩ, measureReal_def,
      ENNReal.ofReal_toReal (heq ▸ hfin.ne)]
  have hvol_pos : 0 < volume Ω := by
    rw [hvol_eq_cov]
    exact ENNReal.ofReal_pos.mpr (ZLattice.covolume_pos L volume)
  have hvol_lt_top : volume Ω < ⊤ := by
    rw [hvol_eq_cov]
    exact ENNReal.ofReal_lt_top
  have : IsProbabilityMeasure μ₀ :=
    ⟨by simp [μ₀, ENNReal.inv_mul_cancel hvol_pos.ne' hvol_lt_top.ne]⟩
  let μ : Measure (LatticeDualTorus Λ J) := μ₀.map π
  have hinv_μ : μ.IsAddLeftInvariant := by
    rw [← MeasureTheory.forall_measure_preimage_add_iff]
    intro q A hA
    obtain ⟨h, rfl⟩ := QuotientAddGroup.mk_surjective q
    let S : Set E := π ⁻¹' A
    have hS_meas : MeasurableSet S := hA.preimage hmeas_π
    have hS_inv : ∀ g : L, (fun x : E ↦ g +ᵥ x) ⁻¹' S = S := fun g ↦ by
      ext x
      have hmk : π (g +ᵥ x) = π x := by
        change QuotientAddGroup.mk ((g : E) + x) = QuotientAddGroup.mk x
        rw [QuotientAddGroup.eq]
        have hneg : -(g : E) ∈ (annihilatorLattice Λ J).toAddSubgroup := neg_mem g.2
        convert hneg using 1
        abel
      simp [S, hmk]
    have hpre_eq : π ⁻¹' ((fun y : LatticeDualTorus Λ J ↦ π h + y) ⁻¹' A) =
        (fun x : E ↦ h + x) ⁻¹' S := by
      ext x
      simp [S, π, QuotientAddGroup.mk_add]
    have : Countable L := (Free.chooseBasis ℤ L).repr.toEquiv.countable_iff.mpr inferInstance
    have : MeasurableVAdd L E := (inferInstance : MeasurableVAdd L.toAddSubgroup E)
    have : VAddInvariantMeasure L E volume :=
      (inferInstance : VAddInvariantMeasure L.toAddSubgroup E volume)
    have hΩh : IsAddFundamentalDomain L (h +ᵥ Ω) volume := hΩ.vadd_of_comm h
    have hpre_vadd : (fun x : E ↦ h + x) ⁻¹' (S ∩ (h +ᵥ Ω)) =
        ((fun x : E ↦ h + x) ⁻¹' S) ∩ Ω := by
      ext x
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    have hmp := measurePreserving_add_left (volume : Measure E) h
    have hvol_eq : volume (((fun x : E ↦ h + x) ⁻¹' S) ∩ Ω) = volume (S ∩ Ω) := by
      rw [← hpre_vadd, hmp.measure_preimage (hS_meas.nullMeasurableSet.inter hΩh.nullMeasurableSet)]
      exact hΩh.measure_set_eq hΩ hS_meas hS_inv
    rw [Measure.map_apply hmeas_π (hA.preimage (measurable_const_add _)), hpre_eq,
      Measure.map_apply hmeas_π hA]
    change μ₀ ((fun x : E ↦ h + x) ⁻¹' S) = μ₀ S
    simp only [μ₀, smul_apply, Measure.restrict_apply (hS_meas.preimage (measurable_const_add _)),
      Measure.restrict_apply hS_meas, smul_eq_mul, hvol_eq]
  have : SecondCountableTopology (LatticeDualTorus Λ J) :=
    secondCountableTopology_latticeDualTorus Λ J
  refine ⟨hmeas_π, ?_⟩
  change μ = dualTorusMeasure Λ J
  rw [Measure.addHaarMeasure_unique μ ⟨⟨Set.univ, isCompact_univ⟩, by simp [Set.univ_nonempty]⟩]
  simp [dualTorusMeasure_def]

end Measure

end FiniteDim

end Annihilator

section Characters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The symplectic character on `LatticeDualTorus Λ J` associated with `v : Λ`, sending
`QuotientAddGroup.mk z` to `exp (2πi ⟪J v, z⟫)`. -/
@[expose] def latticeDualChar (Λ : Submodule ℤ E) (J : E ≃ₗᵢ[ℝ] E)
    (hJ : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ) (v : Λ) : C(LatticeDualTorus Λ J, ℂ) where
  toFun := Quotient.lift
    (fun z : E ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪J (v : E), z⟫_ℝ : ℂ)))
    fun z₁ z₂ h ↦ by
      have hmem : z₂ - z₁ ∈ annihilatorLattice Λ J := by
        have h' : -z₁ + z₂ ∈ (annihilatorLattice Λ J).toAddSubgroup :=
          QuotientAddGroup.leftRel_apply.mp h
        simpa [sub_eq_neg_add] using h'
      have hexp := (mem_annihilatorLattice_iff_exp_eq_one Λ J hJ).mp hmem v v.2
      have hsum : ⟪J (v : E), z₂⟫_ℝ = ⟪J (v : E), z₁⟫_ℝ + ⟪J (v : E), z₂ - z₁⟫_ℝ := by
        rw [← inner_add_right, add_sub_cancel]
      rw [hsum, Complex.ofReal_add, mul_add, Complex.exp_add, hexp, mul_one]
  continuous_toFun := by
    refine (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr ?_
    have hcont : Continuous
        (fun z : E ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪J (v : E), z⟫_ℝ : ℂ))) := by
      fun_prop
    exact hcont

@[simp]
theorem latticeDualChar_mk (Λ : Submodule ℤ E) (J : E ≃ₗᵢ[ℝ] E)
    (hJ : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ) (v : Λ) (z : E) :
    latticeDualChar Λ J hJ v (QuotientAddGroup.mk z) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪J (v : E), z⟫_ℝ : ℂ)) :=
  rfl

@[simp]
theorem latticeDualChar_zero (Λ : Submodule ℤ E) (J : E ≃ₗᵢ[ℝ] E)
    (hJ : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ) :
    latticeDualChar Λ J hJ 0 = 1 := by
  ext ξ
  induction ξ using QuotientAddGroup.induction_on with | H z =>
  simp

@[simp]
theorem latticeDualChar_add (Λ : Submodule ℤ E) (J : E ≃ₗᵢ[ℝ] E)
    (hJ : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ) (v₁ v₂ : Λ) :
    latticeDualChar Λ J hJ (v₁ + v₂) =
      latticeDualChar Λ J hJ v₁ * latticeDualChar Λ J hJ v₂ := by
  ext ξ
  induction ξ using QuotientAddGroup.induction_on with | H z =>
  simp [inner_add_left, mul_add, Complex.exp_add]

@[simp]
theorem latticeDualChar_neg (Λ : Submodule ℤ E) (J : E ≃ₗᵢ[ℝ] E)
    (hJ : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ) (v : Λ) :
    latticeDualChar Λ J hJ (-v) = star (latticeDualChar Λ J hJ v) := by
  ext ξ
  induction ξ using QuotientAddGroup.induction_on with | H z =>
  simp only [ContinuousMap.star_apply, Complex.star_def, latticeDualChar_mk, Submodule.coe_neg,
    map_neg, inner_neg_left, Complex.ofReal_neg, mul_neg, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

@[simp]
theorem norm_latticeDualChar (Λ : Submodule ℤ E) (J : E ≃ₗᵢ[ℝ] E)
    (hJ : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ) (v : Λ) (ξ : LatticeDualTorus Λ J) :
    ‖latticeDualChar Λ J hJ v ξ‖ = 1 := by
  induction ξ using QuotientAddGroup.induction_on with | H z =>
  rw [latticeDualChar_mk]
  have harg : 2 * Real.pi * Complex.I * (⟪J (v : E), z⟫_ℝ : ℂ) =
      ↑(2 * Real.pi * ⟪J (v : E), z⟫_ℝ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

end Characters

section FourierBasisAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ)

private theorem exists_symp_dual_basis :
    ∃ (bΛ : Basis (Free.ChooseBasisIndex ℤ Λ) ℤ Λ)
      (bAnn : Basis (Free.ChooseBasisIndex ℤ Λ) ℤ
        (annihilatorLattice Λ J).toAddSubgroup.toIntSubmodule),
      ∀ v : Λ, ∀ ξ : LatticeDualTorus Λ J,
        UnitAddTorus.mFourier (bΛ.equivFun v) (bAnn.quotientLatticeEquiv ξ) =
          latticeDualChar Λ J hJ v ξ := by
  classical
  let ι := Free.ChooseBasisIndex ℤ Λ
  let bΛ : Basis ι ℤ Λ := Free.chooseBasis ℤ Λ
  let B : Basis ι ℝ E := bΛ.ofZLatticeBasis ℝ Λ
  let D : Basis ι ℝ E :=
    LinearMap.BilinForm.dualBasis (innerₗ E) TauCeti.nondegenerate_inner B
  let negJsymm : E ≃ₗ[ℝ] E :=
    { toFun := fun x ↦ -J.symm x
      invFun := fun x ↦ -J x
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_add' := fun x y ↦ by simp [add_comm]
      map_smul' := fun r x ↦ by simp }
  let BAnn : Basis ι ℝ E := D.map negJsymm
  have hspan_ann : Submodule.span ℤ (Set.range BAnn) =
      (annihilatorLattice Λ J).toAddSubgroup.toIntSubmodule := by
    have hdual : Submodule.span ℤ (Set.range D) = ZLattice.dual Λ := by
      conv_rhs => rw [← bΛ.ofZLatticeBasis_span ℝ Λ]
      exact (ZLattice.dual_span_basis B).symm
    ext z
    let fZ : E →ₗ[ℤ] E := (negJsymm.restrictScalars ℤ : E ≃ₗ[ℤ] E).toLinearMap
    have hrange : Set.range BAnn = fZ '' Set.range D := Set.range_comp fZ D
    have heq_map : Submodule.span ℤ (fZ '' Set.range D) =
        (Submodule.span ℤ (Set.range D)).map fZ :=
      (Submodule.map_span fZ (Set.range D)).symm
    change z ∈ Submodule.span ℤ (Set.range BAnn) ↔ z ∈ annihilatorLattice Λ J
    rw [hrange, heq_map, hdual, Submodule.mem_map]
    simp only [annihilatorLattice_def, ZLattice.mem_comap, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [fZ, negJsymm] using Submodule.neg_mem _ hw
    · intro hz
      refine ⟨-J z, Submodule.neg_mem _ hz, ?_⟩
      simp [fZ, negJsymm]
  let bAnn : Basis ι ℤ (annihilatorLattice Λ J).toAddSubgroup.toIntSubmodule :=
    (Basis.span (BAnn.linearIndependent.restrict_scalars' ℤ)).map
      (LinearEquiv.ofEq _ _ hspan_ann)
  have hBAnn_eq : bAnn.ofZLatticeBasis ℝ (annihilatorLattice Λ J).toAddSubgroup.toIntSubmodule =
      BAnn := by
    ext j
    rw [bAnn.ofZLatticeBasis_apply ℝ _]
    change ((bAnn j : (annihilatorLattice Λ J).toAddSubgroup.toIntSubmodule) : E) = BAnn j
    dsimp only [bAnn]
    rw [Basis.map_apply, LinearEquiv.coe_ofEq_apply]
    exact congrArg Subtype.val (Basis.span_apply _ j)
  have hrepr : ∀ i z, ⟪J (B i), z⟫_ℝ =
      (bAnn.ofZLatticeBasis ℝ (annihilatorLattice Λ J).toAddSubgroup.toIntSubmodule).repr z i := by
    intro i z
    rw [hBAnn_eq]
    conv_lhs => rw [← BAnn.sum_repr z]
    rw [inner_sum]
    simp only [real_inner_smul_right, BAnn, Basis.map_apply]
    rw [Finset.sum_eq_single i]
    · have h1 : ⟪J (B i), negJsymm (D i)⟫_ℝ = 1 := by
        change ⟪J (B i), -J.symm (D i)⟫_ℝ = 1
        rw [inner_neg_right, hJ, J.apply_symm_apply, neg_neg, real_inner_comm]
        simpa using LinearMap.BilinForm.apply_dualBasis_left TauCeti.nondegenerate_inner B i i
      rw [h1, mul_one]
    · intro j _ hji
      have h0 : ⟪J (B i), negJsymm (D j)⟫_ℝ = 0 := by
        change ⟪J (B i), -J.symm (D j)⟫_ℝ = 0
        rw [inner_neg_right, hJ, J.apply_symm_apply, neg_neg, real_inner_comm]
        have hdb : ⟪D j, B i⟫_ℝ = if i = j then 1 else 0 := by
          simpa using LinearMap.BilinForm.apply_dualBasis_left TauCeti.nondegenerate_inner B j i
        simp [hdb, hji.symm]
      rw [h0, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  refine ⟨bΛ, bAnn, fun v ξ ↦ ?_⟩
  induction ξ using QuotientAddGroup.induction_on with | H z =>
  have hv : (v : E) = ∑ i, (bΛ.equivFun v i : ℝ) • B i := by
    have hs : v = ∑ i, bΛ.repr v i • bΛ i := (bΛ.sum_repr v).symm
    have hcoe := congrArg (Subtype.val : Λ → E) hs
    rw [Submodule.coe_sum] at hcoe
    simp only [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ] at hcoe
    simpa [B, Basis.equivFun_apply] using hcoe
  have hinner : ⟪J (v : E), z⟫_ℝ =
      ∑ i, (bΛ.equivFun v i : ℝ) *
        (bAnn.ofZLatticeBasis ℝ
          (annihilatorLattice Λ J).toAddSubgroup.toIntSubmodule).repr z i := by
    conv_lhs => rw [hv, map_sum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, real_inner_smul_left, hrepr i z]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk,
    Module.Basis.quotientLatticeEquiv_apply_mk, latticeDualChar_mk, hinner, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_intCast, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

private theorem span_latticeDualChar_closure_eq_top :
    (Submodule.span ℂ (Set.range (latticeDualChar Λ J hJ))).topologicalClosure = ⊤ := by
  classical
  obtain ⟨bΛ, bAnn, hchar⟩ := exists_symp_dual_basis Λ J hJ
  let ι := Free.ChooseBasisIndex ℤ Λ
  let eMap : C(LatticeDualTorus Λ J, UnitAddTorus ι) :=
    ⟨bAnn.quotientLatticeEquiv, bAnn.quotientLatticeEquiv.continuous⟩
  let eSymmMap : C(UnitAddTorus ι, LatticeDualTorus Λ J) :=
    ⟨bAnn.quotientLatticeEquiv.symm, bAnn.quotientLatticeEquiv.symm.continuous⟩
  let compE : C(UnitAddTorus ι, ℂ) →L[ℂ] C(LatticeDualTorus Λ J, ℂ) :=
    ContinuousMap.compCLM ℂ ℂ eMap
  let compInv : C(LatticeDualTorus Λ J, ℂ) →L[ℂ] C(UnitAddTorus ι, ℂ) :=
    ContinuousMap.compCLM ℂ ℂ eSymmMap
  have hright : ∀ f : C(LatticeDualTorus Λ J, ℂ), compE (compInv f) = f := fun f ↦ by
    ext ξ
    simp [compE, compInv, eMap, eSymmMap]
  have hrange : Set.range (latticeDualChar Λ J hJ) =
      compE '' Set.range (UnitAddTorus.mFourier (d := ι)) := by
    ext f
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨UnitAddTorus.mFourier (bΛ.equivFun v), ⟨bΛ.equivFun v, rfl⟩, ?_⟩
      ext ξ
      exact hchar v ξ
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      refine ⟨bΛ.equivFun.symm n, ?_⟩
      ext ξ
      have hn : bΛ.equivFun (bΛ.equivFun.symm n) = n := bΛ.equivFun.apply_symm_apply n
      rw [← hchar (bΛ.equivFun.symm n) ξ, hn]
      rfl
  have hspanC : Submodule.span ℂ (Set.range (latticeDualChar Λ J hJ)) =
      (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι)))).map compE.toLinearMap := by
    rw [hrange]
    simpa using (Submodule.map_span compE.toLinearMap
      (Set.range (UnitAddTorus.mFourier (d := ι)))).symm
  rw [eq_top_iff, hspanC]
  intro f _
  let S := Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := ι)))
  have htop := UnitAddTorus.span_mFourier_closure_eq_top (d := ι)
  have hinv : compInv f ∈ closure (S : Set C(UnitAddTorus ι, ℂ)) := by
    change compInv f ∈ S.topologicalClosure
    rw [htop]
    trivial
  have himg := image_closure_subset_closure_image compE.continuous ⟨compInv f, hinv, rfl⟩
  rw [hright f] at himg
  exact himg

end FourierBasisAux

section FourierSeries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ)

private theorem measurePreserving_quotientLatticeEquiv
    {ι : Type*} [Fintype ι]
    (bAnn : Basis ι ℤ (annihilatorLattice Λ J).toAddSubgroup.toIntSubmodule) :
    MeasurePreserving bAnn.quotientLatticeEquiv (dualTorusMeasure Λ J)
      (volume : Measure (UnitAddTorus ι)) := by
  let e := bAnn.quotientLatticeEquiv
  let μ : Measure (UnitAddTorus ι) := (dualTorusMeasure Λ J).map e
  have hmeas : Measurable e := e.continuous.measurable
  have : Measure.IsAddHaarMeasure (volume : Measure (UnitAddTorus ι)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    infer_instance
  have hvol1 : (volume : Measure (UnitAddTorus ι)) Set.univ = 1 := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    simp
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hinv : μ.IsAddLeftInvariant := by
    rw [← MeasureTheory.forall_measure_preimage_add_iff]
    intro y A hA
    obtain ⟨x, rfl⟩ := e.surjective y
    have hpre : e ⁻¹' ((fun z ↦ e x + z) ⁻¹' A) = (fun w ↦ x + w) ⁻¹' (e ⁻¹' A) := by
      ext w
      simp [map_add]
    rw [Measure.map_apply hmeas (hA.preimage (measurable_const_add _)), hpre,
      Measure.map_apply hmeas hA, MeasureTheory.measure_preimage_add]
  let K₀ : TopologicalSpace.PositiveCompacts (UnitAddTorus ι) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp [Set.univ_nonempty]⟩
  have hK : (K₀ : Set (UnitAddTorus ι)) = Set.univ := rfl
  have h1 : μ = Measure.addHaarMeasure K₀ := by
    rw [Measure.addHaarMeasure_unique μ K₀, hK, measure_univ, one_smul]
  have h2 : (volume : Measure (UnitAddTorus ι)) = Measure.addHaarMeasure K₀ := by
    rw [Measure.addHaarMeasure_unique (volume : Measure (UnitAddTorus ι)) K₀, hK, hvol1, one_smul]
  exact ⟨hmeas, h1.trans h2.symm⟩

/-- The symplectic characters viewed in `Lp ℂ 2 (dualTorusMeasure Λ J)`. -/
private def latticeDualCharLp (v : Λ) : Lp ℂ 2 (dualTorusMeasure Λ J) :=
  ContinuousMap.toLp 2 (dualTorusMeasure Λ J) ℂ (latticeDualChar Λ J hJ v)

private theorem coeFn_latticeDualCharLp (v : Λ) :
    (latticeDualCharLp Λ J hJ v : LatticeDualTorus Λ J → ℂ) =ᵐ[dualTorusMeasure Λ J]
      latticeDualChar Λ J hJ v :=
  ContinuousMap.coeFn_toLp (dualTorusMeasure Λ J) (latticeDualChar Λ J hJ v)

private theorem orthonormal_latticeDualCharLp :
    Orthonormal ℂ (latticeDualCharLp Λ J hJ) := by
  classical
  obtain ⟨bΛ, bAnn, hchar⟩ := exists_symp_dual_basis Λ J hJ
  have hmp := measurePreserving_quotientLatticeEquiv Λ J bAnn
  rw [orthonormal_iff_ite]
  intro v₁ v₂
  rw [MeasureTheory.L2.inner_def]
  have h1 : (fun ξ ↦ ⟪(latticeDualCharLp Λ J hJ v₁ : LatticeDualTorus Λ J → ℂ) ξ,
      (latticeDualCharLp Λ J hJ v₂ : LatticeDualTorus Λ J → ℂ) ξ⟫_ℂ) =ᵐ[dualTorusMeasure Λ J]
      fun ξ ↦ ⟪UnitAddTorus.mFourier (bΛ.equivFun v₁) (bAnn.quotientLatticeEquiv ξ),
        UnitAddTorus.mFourier (bΛ.equivFun v₂) (bAnn.quotientLatticeEquiv ξ)⟫_ℂ := by
    filter_upwards [coeFn_latticeDualCharLp Λ J hJ v₁, coeFn_latticeDualCharLp Λ J hJ v₂]
      with ξ hx₁ hx₂
    rw [hx₁, hx₂, hchar v₁ ξ, hchar v₂ ξ]
  rw [integral_congr_ae h1,
    hmp.integral_comp bAnn.quotientLatticeEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      fun u ↦ ⟪UnitAddTorus.mFourier (bΛ.equivFun v₁) u,
        UnitAddTorus.mFourier (bΛ.equivFun v₂) u⟫_ℂ]
  have horth : ⟪UnitAddTorus.mFourierLp (d := Free.ChooseBasisIndex ℤ Λ) 2 (bΛ.equivFun v₁),
      UnitAddTorus.mFourierLp 2 (bΛ.equivFun v₂)⟫_ℂ =
      if bΛ.equivFun v₁ = bΛ.equivFun v₂ then 1 else 0 :=
    orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier (bΛ.equivFun v₁) (bΛ.equivFun v₂)
  have hinner : ⟪UnitAddTorus.mFourierLp (d := Free.ChooseBasisIndex ℤ Λ) 2 (bΛ.equivFun v₁),
      UnitAddTorus.mFourierLp 2 (bΛ.equivFun v₂)⟫_ℂ =
      ∫ u, ⟪UnitAddTorus.mFourier (bΛ.equivFun v₁) u,
        UnitAddTorus.mFourier (bΛ.equivFun v₂) u⟫_ℂ := by
    let μ₀ : Measure (UnitAddTorus (Free.ChooseBasisIndex ℤ Λ)) :=
      Measure.pi fun _ ↦ AddCircle.haarAddCircle
    have hL2 : ⟪UnitAddTorus.mFourierLp (d := Free.ChooseBasisIndex ℤ Λ) 2 (bΛ.equivFun v₁),
        UnitAddTorus.mFourierLp 2 (bΛ.equivFun v₂)⟫_ℂ =
        ∫ u, ⟪UnitAddTorus.mFourier (bΛ.equivFun v₁) u,
          UnitAddTorus.mFourier (bΛ.equivFun v₂) u⟫_ℂ ∂μ₀ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 (bΛ.equivFun v₁),
        UnitAddTorus.coeFn_mFourierLp 2 (bΛ.equivFun v₂)] with u hu₁ hu₂
      rw [hu₁, hu₂]
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact hL2
  have hiff : bΛ.equivFun v₁ = bΛ.equivFun v₂ ↔ v₁ = v₂ := bΛ.equivFun.injective.eq_iff
  rw [← hinner, horth]
  simp only [hiff]

/-- The orthonormal Hilbert basis of `Lp ℂ 2 (dualTorusMeasure Λ J)` formed by the symplectic
characters `latticeDualChar Λ J hJ v` (`v ∈ Λ`). -/
def latticeDualCharBasis : HilbertBasis Λ ℂ (Lp ℂ 2 (dualTorusMeasure Λ J)) := by
  refine HilbertBasis.mk (orthonormal_latticeDualCharLp Λ J hJ) ?_
  have hdenseC : (Submodule.span ℂ (Set.range (latticeDualChar Λ J hJ))).topologicalClosure = ⊤ :=
    span_latticeDualChar_closure_eq_top Λ J hJ
  have hdenseLp := (ContinuousMap.toLp_denseRange (p := 2) ℂ (dualTorusMeasure Λ J) ℂ
    ENNReal.ofNat_ne_top).topologicalClosure_map_submodule hdenseC
  have hmap : (Submodule.span ℂ (Set.range (latticeDualChar Λ J hJ))).map
      (ContinuousMap.toLp 2 (dualTorusMeasure Λ J) ℂ).toLinearMap =
      Submodule.span ℂ (Set.range (latticeDualCharLp Λ J hJ)) := by
    rw [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp]
    rfl
  rw [← hmap]
  exact hdenseLp.ge

private theorem coe_latticeDualCharBasis_eq (v : Λ) :
    latticeDualCharBasis Λ J hJ v = latticeDualCharLp Λ J hJ v := by
  change (HilbertBasis.mk (orthonormal_latticeDualCharLp Λ J hJ) _) v = _
  rw [HilbertBasis.coe_mk]

/-- The `v`-th basis vector of `latticeDualCharBasis Λ J hJ` agrees a.e. with
`latticeDualChar Λ J hJ v`. -/
theorem coeFn_latticeDualCharBasis (v : Λ) :
    (latticeDualCharBasis Λ J hJ v : LatticeDualTorus Λ J → ℂ) =ᵐ[dualTorusMeasure Λ J]
      latticeDualChar Λ J hJ v := by
  rw [coe_latticeDualCharBasis_eq]
  exact coeFn_latticeDualCharLp Λ J hJ v

/-- The unitary symplectic Fourier series `ℓ²(Λ) ≃ₗᵢ[ℂ] L²(dualTorusMeasure Λ J)`. -/
def sympFourierSeries :
    lp (fun _ : Λ ↦ ℂ) 2 ≃ₗᵢ[ℂ] Lp ℂ 2 (dualTorusMeasure Λ J) :=
  (latticeDualCharBasis Λ J hJ).repr.symm

/-- The unitary symplectic Fourier series maps a point mass `lp.single 2 v a` to
`a • latticeDualCharBasis Λ J hJ v`. -/
@[simp]
theorem sympFourierSeries_single [DecidableEq Λ] (v : Λ) (a : ℂ) :
    sympFourierSeries Λ J hJ (lp.single 2 v a) = a • latticeDualCharBasis Λ J hJ v := by
  rw [← mul_one a, ← smul_eq_mul, lp.single_smul, map_smul]
  simp [sympFourierSeries]

/-- Unconditional `L²` convergence of the symplectic Fourier series. -/
theorem hasSum_sympFourierSeries (c : lp (fun _ : Λ ↦ ℂ) 2) :
    HasSum (fun v : Λ ↦ c v • latticeDualCharBasis Λ J hJ v) (sympFourierSeries Λ J hJ c) :=
  (latticeDualCharBasis Λ J hJ).hasSum_repr_symm c

/-- The inverse symplectic Fourier transform computes the Fourier coefficients against `star χ_v`.
-/
theorem sympFourierSeries_symm_apply (f : Lp ℂ 2 (dualTorusMeasure Λ J)) (v : Λ) :
    (sympFourierSeries Λ J hJ).symm f v =
      ∫ ξ, star (latticeDualChar Λ J hJ v ξ) * f ξ ∂(dualTorusMeasure Λ J) := by
  change (latticeDualCharBasis Λ J hJ).repr f v = _
  rw [HilbertBasis.repr_apply_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_latticeDualCharBasis Λ J hJ v] with ξ hx
  rw [hx, RCLike.inner_apply, mul_comm, Complex.star_def]

/-- For `c ∈ ℓ¹(Λ)` (`Summable fun v ↦ ‖c v‖`), `sympFourierSeries Λ J hJ c` agrees almost
everywhere with the uniformly convergent continuous series `ξ ↦ ∑' v : Λ, c v * χ_v ξ`. -/
theorem coeFn_sympFourierSeries_of_summable {c : lp (fun _ : Λ ↦ ℂ) 2}
    (hc : Summable fun v : Λ ↦ ‖c v‖) :
    (sympFourierSeries Λ J hJ c : LatticeDualTorus Λ J → ℂ) =ᵐ[dualTorusMeasure Λ J]
      fun ξ ↦ ∑' v : Λ, c v * latticeDualChar Λ J hJ v ξ := by
  let g : Λ → C(LatticeDualTorus Λ J, ℂ) := fun v ↦ c v • latticeDualChar Λ J hJ v
  have hg_summ : Summable g := by
    refine Summable.of_norm ?_
    refine hc.congr fun v ↦ ?_
    have hnorm : ‖latticeDualChar Λ J hJ v‖ = 1 := by
      rw [ContinuousMap.norm_eq_iSup_norm]
      have : ∀ ξ, ‖latticeDualChar Λ J hJ v ξ‖ = 1 := norm_latticeDualChar Λ J hJ v
      simp_rw [this]
      exact ciSup_const
    rw [norm_smul, hnorm, mul_one]
  let F : C(LatticeDualTorus Λ J, ℂ) := ∑' v : Λ, g v
  have hF_Lp : (ContinuousMap.toLp 2 (dualTorusMeasure Λ J) ℂ) F =
      sympFourierSeries Λ J hJ c := by
    have h1 := (ContinuousMap.toLp 2 (dualTorusMeasure Λ J) ℂ).hasSum hg_summ.hasSum
    have h2 : (fun v : Λ ↦ (ContinuousMap.toLp 2 (dualTorusMeasure Λ J) ℂ) (g v)) =
        fun v : Λ ↦ c v • latticeDualCharBasis Λ J hJ v := funext fun v ↦ by
      simp [g, coe_latticeDualCharBasis_eq, latticeDualCharLp, map_smul]
    rw [h2] at h1
    exact ((hasSum_sympFourierSeries Λ J hJ c).unique h1).symm
  filter_upwards [hF_Lp ▸ ContinuousMap.coeFn_toLp (dualTorusMeasure Λ J) F] with ξ hξ
  rw [hξ]
  have heval := (ContinuousMap.evalCLM ℂ ξ).hasSum hg_summ.hasSum
  simpa [g, F, smul_eq_mul] using heval.tsum_eq.symm

/-- **`L¹` uniqueness of symplectic Fourier coefficients**: if `f` is integrable on
`LatticeDualTorus Λ J` and `∫ ξ, f ξ * χ_v ξ ∂(dualTorusMeasure Λ J) = 0` for every `v ∈ Λ`,
then `f = 0` almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_mul_latticeDualChar_eq_zero
    {f : LatticeDualTorus Λ J → ℂ} (hf : Integrable f (dualTorusMeasure Λ J))
    (h : ∀ v : Λ, ∫ ξ, f ξ * latticeDualChar Λ J hJ v ξ ∂(dualTorusMeasure Λ J) = 0) :
    f =ᵐ[dualTorusMeasure Λ J] 0 := by
  have : SecondCountableTopology (LatticeDualTorus Λ J) :=
    secondCountableTopology_latticeDualTorus Λ J
  let I : C(LatticeDualTorus Λ J, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ ξ, g ξ * f ξ ∂(dualTorusMeasure Λ J)
        map_add' := fun g₁ g₂ ↦ by
          have hg : ∀ g : C(LatticeDualTorus Λ J, ℂ),
              Integrable (fun ξ ↦ g ξ * f ξ) (dualTorusMeasure Λ J) := fun g ↦
            hf.bdd_mul g.continuous.aestronglyMeasurable
              (ae_of_all _ fun ξ ↦ g.norm_coe_le_norm ξ)
          simp_rw [ContinuousMap.add_apply, add_mul]
          exact integral_add (hg g₁) (hg g₂)
        map_smul' := fun c g ↦ by
          simp_rw [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
          rfl }
      (∫ ξ, ‖f ξ‖ ∂(dualTorusMeasure Λ J))
      (fun g ↦ by
        calc
          ‖∫ ξ, g ξ * f ξ ∂(dualTorusMeasure Λ J)‖
            ≤ ∫ ξ, ‖g ξ * f ξ‖ ∂(dualTorusMeasure Λ J) := norm_integral_le_integral_norm _
          _ ≤ ∫ ξ, ‖g‖ * ‖f ξ‖ ∂(dualTorusMeasure Λ J) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                (hf.norm.const_mul ‖g‖) (ae_of_all _ fun ξ ↦ ?_)
              dsimp only
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm ξ) (norm_nonneg _)
          _ = (∫ ξ, ‖f ξ‖ ∂(dualTorusMeasure Λ J)) * ‖g‖ := by
              rw [integral_const_mul, mul_comm])
  have hker : ∀ g : C(LatticeDualTorus Λ J, ℂ), I g = 0 := by
    have hle : Submodule.span ℂ (Set.range (latticeDualChar Λ J hJ)) ≤
        LinearMap.ker I.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      change I (latticeDualChar Λ J hJ v) = 0
      simpa [I, mul_comm] using h v
    have hclosed : IsClosed (LinearMap.ker I.toLinearMap : Set C(LatticeDualTorus Λ J, ℂ)) :=
      isClosed_singleton.preimage I.continuous
    have hcl_le : (Submodule.span ℂ (Set.range (latticeDualChar Λ J hJ))).topologicalClosure ≤
        LinearMap.ker I.toLinearMap :=
      Submodule.topologicalClosure_minimal _ hle hclosed
    rw [span_latticeDualChar_closure_eq_top Λ J hJ, top_le_iff] at hcl_le
    intro g
    have hg : g ∈ LinearMap.ker I.toLinearMap := hcl_le ▸ Submodule.mem_top
    exact LinearMap.mem_ker.mp hg
  refine hf.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero fun φ hφ _ ↦ ?_
  let g : C(LatticeDualTorus Λ J, ℂ) := ⟨fun ξ ↦ (φ ξ : ℂ), Complex.continuous_ofReal.comp hφ⟩
  simpa [I, g, Complex.real_smul] using hker g

end FourierSeries

section SequenceOperations

variable {ι : Type*} [AddCommGroup ι]

/-- Sequence translation `seqTranslate k c μ = c (μ - k)` as a unitary operator on `ℓ²(ι)`. -/
@[expose] def seqTranslate (k : ι) :
    lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  toFun c := ⟨fun μ ↦ c (μ - k), by
    change Memℓp (fun μ ↦ c (μ - k)) 2
    rw [memℓp_gen_iff (by norm_num)]
    exact (Equiv.subRight k).summable_iff.mpr (c.2.summable (by norm_num))⟩
  invFun c := ⟨fun μ ↦ c (μ - (-k)), by
    change Memℓp (fun μ ↦ c (μ - (-k))) 2
    rw [memℓp_gen_iff (by norm_num)]
    exact (Equiv.subRight (-k)).summable_iff.mpr (c.2.summable (by norm_num))⟩
  left_inv c := by ext μ; simp
  right_inv c := by ext μ; simp
  map_add' c₁ c₂ := by ext μ; rfl
  map_smul' a c := by ext μ; rfl
  norm_map' c := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    exact (Equiv.subRight k).tsum_eq fun μ ↦ ‖c μ‖ ^ (2 : ℝ≥0∞).toReal

@[simp]
theorem seqTranslate_apply (k : ι) (c : lp (fun _ : ι ↦ ℂ) 2) (μ : ι) :
    seqTranslate k c μ = c (μ - k) :=
  rfl

@[simp]
theorem seqTranslate_symm (k : ι) :
    (seqTranslate k).symm = seqTranslate (-k) := by
  ext c μ
  rfl

@[simp]
theorem seqTranslate_zero :
    seqTranslate (0 : ι) = LinearIsometryEquiv.refl ℂ (lp (fun _ : ι ↦ ℂ) 2) := by
  ext c μ
  simp

theorem seqTranslate_add (k₁ k₂ : ι) (c : lp (fun _ : ι ↦ ℂ) 2) :
    seqTranslate (k₁ + k₂) c = seqTranslate k₁ (seqTranslate k₂ c) := by
  ext μ
  simp [sub_sub]

@[simp]
theorem seqTranslate_single [DecidableEq ι] (k j : ι) (a : ℂ) :
    seqTranslate k (lp.single 2 j a) = lp.single 2 (j + k) a := by
  ext μ
  simp [lp.single_apply, Pi.single_apply, sub_eq_iff_eq_add]

/-- Sequence involution `seqStar c μ = star (c (-μ))` on `ℓ²(ι)`. -/
@[expose] def seqStar (c : lp (fun _ : ι ↦ ℂ) 2) : lp (fun _ : ι ↦ ℂ) 2 :=
  ⟨fun μ ↦ star (c (-μ)), by
    change Memℓp (fun μ ↦ star (c (-μ))) 2
    rw [memℓp_gen_iff (by norm_num)]
    have hs : Summable fun μ : ι ↦ ‖c (-μ)‖ ^ (2 : ℝ≥0∞).toReal :=
      (Equiv.neg ι).summable_iff.mpr (c.2.summable (by norm_num))
    simpa [norm_star] using hs⟩

@[simp]
theorem seqStar_apply (c : lp (fun _ : ι ↦ ℂ) 2) (μ : ι) :
    seqStar c μ = star (c (-μ)) :=
  rfl

@[simp]
theorem seqStar_seqStar (c : lp (fun _ : ι ↦ ℂ) 2) : seqStar (seqStar c) = c := by
  ext μ
  simp

@[simp]
theorem seqStar_zero : seqStar (0 : lp (fun _ : ι ↦ ℂ) 2) = 0 := by
  ext μ
  simp

@[simp]
theorem seqStar_add (c d : lp (fun _ : ι ↦ ℂ) 2) : seqStar (c + d) = seqStar c + seqStar d := by
  ext μ
  simp

@[simp]
theorem seqStar_neg (c : lp (fun _ : ι ↦ ℂ) 2) : seqStar (-c) = -seqStar c := by
  ext μ
  simp

@[simp]
theorem seqStar_smul (a : ℂ) (c : lp (fun _ : ι ↦ ℂ) 2) :
    seqStar (a • c) = star a • seqStar c := by
  ext μ
  simp

@[simp]
theorem norm_seqStar (c : lp (fun _ : ι ↦ ℂ) 2) : ‖seqStar c‖ = ‖c‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  congr 1
  simpa [norm_star] using (Equiv.neg ι).tsum_eq fun μ ↦ ‖c μ‖ ^ (2 : ℝ≥0∞).toReal

@[simp]
theorem seqStar_single [DecidableEq ι] (j : ι) (a : ℂ) :
    seqStar (lp.single 2 j a) = lp.single 2 (-j) (star a) := by
  ext μ
  simp only [seqStar_apply, lp.single_apply, Pi.single_apply, neg_eq_iff_eq_neg]
  split_ifs <;> simp

/-- Pointwise discrete convolution `(a * b)(k) = ∑' j, a j * b (k - j)` on an abelian group `ι`. -/
@[expose] def seqConvPointwise (a b : ι → ℂ) (k : ι) : ℂ :=
  ∑' j : ι, a j * b (k - j)

theorem seqConvPointwise_def (a b : ι → ℂ) (k : ι) :
    seqConvPointwise a b k = ∑' j : ι, a j * b (k - j) :=
  rfl

/-- For `a, b ∈ ℓ²(ι)`, the convolution series `j ↦ a j * b (k - j)` is summable at every
`k : ι`. -/
theorem summable_seqConvPointwise (a b : lp (fun _ : ι ↦ ℂ) 2) (k : ι) :
    Summable fun j : ι ↦ a j * b (k - j) := by
  have hmul : Summable fun j : ι ↦ ‖a j‖ * ‖seqTranslate k (seqStar b) j‖ :=
    lp.summable_mul (by rw [Real.holderConjugate_iff]; norm_num) a (seqTranslate k (seqStar b))
  refine Summable.of_norm ?_
  refine hmul.congr fun j ↦ ?_
  simp [neg_sub]

/-- Discrete convolution is commutative on any abelian group `ι`. -/
theorem seqConvPointwise_comm (a b : ι → ℂ) (k : ι) :
    seqConvPointwise a b k = seqConvPointwise b a k := by
  rw [seqConvPointwise_def, seqConvPointwise_def,
    ← (Equiv.subLeft k).tsum_eq fun j ↦ b j * a (k - j)]
  refine tsum_congr fun j ↦ ?_
  simp [mul_comm]

/-- Discrete convolution expressed as an `ℓ²` inner product:
`seqConvPointwise c q k = ⟪seqTranslate k (seqStar q), c⟫_ℂ`. -/
theorem seqConvPointwise_eq_inner (c q : lp (fun _ : ι ↦ ℂ) 2) (k : ι) :
    seqConvPointwise c q k = ⟪seqTranslate k (seqStar q), c⟫_ℂ := by
  rw [lp.inner_eq_tsum, seqConvPointwise_def]
  refine tsum_congr fun j ↦ ?_
  simp [RCLike.inner_apply, neg_sub]

end SequenceOperations

section ConvolutionMultiplicativity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
  (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x y : E, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ)

/-- Translating a sequence by `v₀ ∈ Λ` multiplies its symplectic Fourier series by `χ_{v₀}`. -/
theorem coeFn_sympFourierSeries_seqTranslate (v₀ : Λ) (c : lp (fun _ : Λ ↦ ℂ) 2) :
    (sympFourierSeries Λ J hJ (seqTranslate v₀ c) : LatticeDualTorus Λ J → ℂ) =ᵐ[
      dualTorusMeasure Λ J]
      fun ξ ↦ latticeDualChar Λ J hJ v₀ ξ * sympFourierSeries Λ J hJ c ξ := by
  let gfn : LatticeDualTorus Λ J → ℂ :=
    fun ξ ↦ latticeDualChar Λ J hJ v₀ ξ * sympFourierSeries Λ J hJ c ξ
  have hg_mem : MemLp gfn 2 (dualTorusMeasure Λ J) := by
    refine (Lp.memLp (sympFourierSeries Λ J hJ c)).of_le_mul (c := 1) ?_ ?_
    · exact (latticeDualChar Λ J hJ v₀).continuous.aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)
    · exact ae_of_all _ fun ξ ↦ by simp [gfn]
  let g : Lp ℂ 2 (dualTorusMeasure Λ J) := hg_mem.toLp gfn
  have heq : sympFourierSeries Λ J hJ (seqTranslate v₀ c) = g := by
    apply (sympFourierSeries Λ J hJ).symm.injective
    ext v
    rw [LinearIsometryEquiv.symm_apply_apply, sympFourierSeries_symm_apply]
    have hcoeff : ∫ ξ, star (latticeDualChar Λ J hJ v ξ) * g ξ ∂(dualTorusMeasure Λ J) =
        ∫ ξ, star (latticeDualChar Λ J hJ (v - v₀) ξ) *
          sympFourierSeries Λ J hJ c ξ ∂(dualTorusMeasure Λ J) := by
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with ξ hξ
      rw [hξ]
      dsimp only [gfn]
      have hchar : star (latticeDualChar Λ J hJ v ξ) * latticeDualChar Λ J hJ v₀ ξ =
          star (latticeDualChar Λ J hJ (v - v₀) ξ) := by
        rw [← ContinuousMap.star_apply, ← latticeDualChar_neg,
          ← ContinuousMap.star_apply, ← latticeDualChar_neg, sub_eq_add_neg, neg_add_rev,
          latticeDualChar_add, ContinuousMap.mul_apply, neg_neg, mul_comm]
      rw [← mul_assoc, hchar]
    rw [hcoeff, ← sympFourierSeries_symm_apply, LinearIsometryEquiv.symm_apply_apply,
      seqTranslate_apply]
  filter_upwards [hg_mem.coeFn_toLp] with ξ hξ
  rw [heq, hξ]

/-- Sequence involution `seqStar` corresponds to pointwise complex conjugation under
`sympFourierSeries`. -/
theorem coeFn_sympFourierSeries_seqStar (c : lp (fun _ : Λ ↦ ℂ) 2) :
    (sympFourierSeries Λ J hJ (seqStar c) : LatticeDualTorus Λ J → ℂ) =ᵐ[dualTorusMeasure Λ J]
      fun ξ ↦ star (sympFourierSeries Λ J hJ c ξ) := by
  let gfn : LatticeDualTorus Λ J → ℂ := fun ξ ↦ star (sympFourierSeries Λ J hJ c ξ)
  have hg_mem : MemLp gfn 2 (dualTorusMeasure Λ J) :=
    (Lp.memLp (sympFourierSeries Λ J hJ c)).star
  let g : Lp ℂ 2 (dualTorusMeasure Λ J) := hg_mem.toLp gfn
  have heq : sympFourierSeries Λ J hJ (seqStar c) = g := by
    apply (sympFourierSeries Λ J hJ).symm.injective
    ext v
    rw [LinearIsometryEquiv.symm_apply_apply, sympFourierSeries_symm_apply]
    have hcoeff : ∫ ξ, star (latticeDualChar Λ J hJ v ξ) * g ξ ∂(dualTorusMeasure Λ J) =
        star (∫ ξ, star (latticeDualChar Λ J hJ (-v) ξ) *
          sympFourierSeries Λ J hJ c ξ ∂(dualTorusMeasure Λ J)) := by
      have hint : ∫ ξ, star (latticeDualChar Λ J hJ v ξ) * g ξ ∂(dualTorusMeasure Λ J) =
          ∫ ξ, conj (star (latticeDualChar Λ J hJ (-v) ξ) *
            sympFourierSeries Λ J hJ c ξ) ∂(dualTorusMeasure Λ J) := by
        refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp] with ξ hξ
        rw [hξ]
        dsimp only [gfn]
        rw [latticeDualChar_neg, ContinuousMap.star_apply, star_involutive]
        simp only [Complex.star_def, map_mul]
      rw [hint, integral_conj, Complex.star_def]
    rw [hcoeff, ← sympFourierSeries_symm_apply, LinearIsometryEquiv.symm_apply_apply,
      seqStar_apply]
  filter_upwards [hg_mem.coeFn_toLp] with ξ hξ
  rw [heq, hξ]

private theorem integral_star_latticeDualChar_mul_sympFourierSeries_mul
    (c q : lp (fun _ : Λ ↦ ℂ) 2) (v : Λ) :
    ∫ ξ, star (latticeDualChar Λ J hJ v ξ) *
        (sympFourierSeries Λ J hJ c ξ * sympFourierSeries Λ J hJ q ξ) ∂(dualTorusMeasure Λ J) =
      seqConvPointwise c q v := by
  rw [seqConvPointwise_eq_inner]
  rw [← (sympFourierSeries Λ J hJ).inner_map_map (seqTranslate v (seqStar q)) c,
    MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_sympFourierSeries_seqTranslate Λ J hJ v (seqStar q),
    coeFn_sympFourierSeries_seqStar Λ J hJ q] with ξ h1 h2
  rw [h1, h2, RCLike.inner_apply]
  simp only [Complex.star_def, map_mul, Complex.conj_conj]
  ring

/-- **Convolution multiplicativity (`ℓ²` assumption)**: if `c, q ∈ ℓ²(Λ)` and `c * q ∈ ℓ²(Λ)`,
then `sympFourierSeries (c * q) = sympFourierSeries c * sympFourierSeries q` almost everywhere. -/
theorem sympFourierSeries_seqConv_of_memℓp {c q : lp (fun _ : Λ ↦ ℂ) 2}
    (hq : Memℓp (seqConvPointwise c q) 2) :
    (sympFourierSeries Λ J hJ ⟨seqConvPointwise c q, hq⟩ : LatticeDualTorus Λ J → ℂ) =ᵐ[
      dualTorusMeasure Λ J]
      fun ξ ↦ sympFourierSeries Λ J hJ c ξ * sympFourierSeries Λ J hJ q ξ := by
  let Glp : Lp ℂ 2 (dualTorusMeasure Λ J) :=
    sympFourierSeries Λ J hJ ⟨seqConvPointwise c q, hq⟩
  let P : LatticeDualTorus Λ J → ℂ :=
    fun ξ ↦ sympFourierSeries Λ J hJ c ξ * sympFourierSeries Λ J hJ q ξ
  have hG_int : Integrable (Glp : LatticeDualTorus Λ J → ℂ) (dualTorusMeasure Λ J) :=
    (Lp.memLp Glp).integrable one_le_two
  have hP_int : Integrable P (dualTorusMeasure Λ J) :=
    (Lp.memLp (sympFourierSeries Λ J hJ c)).integrable_mul (Lp.memLp (sympFourierSeries Λ J hJ q))
  have hdiff_zero : (Glp : LatticeDualTorus Λ J → ℂ) - P =ᵐ[dualTorusMeasure Λ J] 0 := by
    refine ae_eq_zero_of_forall_integral_mul_latticeDualChar_eq_zero Λ J hJ (hG_int.sub hP_int)
      fun v ↦ ?_
    have hchar : ∀ (u : LatticeDualTorus Λ J → ℂ) (ξ : LatticeDualTorus Λ J),
        u ξ * latticeDualChar Λ J hJ v ξ =
          star (latticeDualChar Λ J hJ (-v) ξ) * u ξ := fun u ξ ↦ by
      rw [latticeDualChar_neg, ContinuousMap.star_apply, star_involutive, mul_comm]
    have hG_coeff : ∫ ξ, Glp ξ * latticeDualChar Λ J hJ v ξ ∂(dualTorusMeasure Λ J) =
        seqConvPointwise c q (-v) := by
      simp_rw [hchar (Glp : LatticeDualTorus Λ J → ℂ)]
      rw [← sympFourierSeries_symm_apply Λ J hJ Glp (-v)]
      simp [Glp]
    have hP_coeff : ∫ ξ, P ξ * latticeDualChar Λ J hJ v ξ ∂(dualTorusMeasure Λ J) =
        seqConvPointwise c q (-v) := by
      simp_rw [hchar P]
      exact integral_star_latticeDualChar_mul_sympFourierSeries_mul Λ J hJ c q (-v)
    have hmul_int : ∀ {u : LatticeDualTorus Λ J → ℂ}, Integrable u (dualTorusMeasure Λ J) →
        Integrable (fun ξ ↦ u ξ * latticeDualChar Λ J hJ v ξ) (dualTorusMeasure Λ J) :=
      fun hu ↦ (hu.bdd_mul (c := 1) (latticeDualChar Λ J hJ v).continuous.aestronglyMeasurable
        (ae_of_all _ fun ξ ↦ by simp)).congr (ae_of_all _ fun ξ ↦ mul_comm _ _)
    have hsub_eq : (fun ξ ↦ ((Glp : LatticeDualTorus Λ J → ℂ) - P) ξ *
        latticeDualChar Λ J hJ v ξ) =
        fun ξ ↦ Glp ξ * latticeDualChar Λ J hJ v ξ - P ξ * latticeDualChar Λ J hJ v ξ :=
      funext fun ξ ↦ sub_mul _ _ _
    rw [hsub_eq, integral_sub (hmul_int hG_int) (hmul_int hP_int), hG_coeff, hP_coeff, sub_self]
  filter_upwards [hdiff_zero] with ξ hξ
  exact sub_eq_zero.mp hξ

/-- **Converse convolution multiplicativity**: if `c, q ∈ ℓ²(Λ)` and the pointwise product
`sympFourierSeries c * sympFourierSeries q` lies in `L²(dualTorusMeasure Λ J)`, then
`c * q ∈ ℓ²(Λ)`. -/
theorem memℓp_seqConv_of_memLp_mul {c q : lp (fun _ : Λ ↦ ℂ) 2}
    (hmem : MemLp (fun ξ ↦ sympFourierSeries Λ J hJ c ξ * sympFourierSeries Λ J hJ q ξ) 2
      (dualTorusMeasure Λ J)) :
    Memℓp (seqConvPointwise c q) 2 := by
  let P : LatticeDualTorus Λ J → ℂ :=
    fun ξ ↦ sympFourierSeries Λ J hJ c ξ * sympFourierSeries Λ J hJ q ξ
  let f : Lp ℂ 2 (dualTorusMeasure Λ J) := hmem.toLp P
  have hcoeff : seqConvPointwise c q = ⇑((sympFourierSeries Λ J hJ).symm f) := by
    ext v
    rw [sympFourierSeries_symm_apply]
    have hint : ∫ ξ, star (latticeDualChar Λ J hJ v ξ) * f ξ ∂(dualTorusMeasure Λ J) =
        ∫ ξ, star (latticeDualChar Λ J hJ v ξ) * P ξ ∂(dualTorusMeasure Λ J) := by
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with ξ hξ
      rw [hξ]
    rw [hint, integral_star_latticeDualChar_mul_sympFourierSeries_mul]
  rw [hcoeff]
  exact lp.memℓp _

/-- When `c, q ∈ ℓ²(Λ)` and `sympFourierSeries c * sympFourierSeries q ∈ L²`, the symplectic
Fourier series of `c * q` agrees a.e. with the product `sympFourierSeries c * sympFourierSeries q`.
-/
theorem coeFn_sympFourierSeries_seqConv_of_memLp_mul {c q : lp (fun _ : Λ ↦ ℂ) 2}
    (hmem : MemLp (fun ξ ↦ sympFourierSeries Λ J hJ c ξ * sympFourierSeries Λ J hJ q ξ) 2
      (dualTorusMeasure Λ J)) :
    (sympFourierSeries Λ J hJ
        ⟨seqConvPointwise c q, memℓp_seqConv_of_memLp_mul Λ J hJ hmem⟩ :
        LatticeDualTorus Λ J → ℂ) =ᵐ[dualTorusMeasure Λ J]
      fun ξ ↦ sympFourierSeries Λ J hJ c ξ * sympFourierSeries Λ J hJ q ξ :=
  sympFourierSeries_seqConv_of_memℓp Λ J hJ (memℓp_seqConv_of_memLp_mul Λ J hJ hmem)

/-- If `c, q ∈ ℓ²(Λ)` and `sympFourierSeries q ∈ L^∞(dualTorusMeasure Λ J)`, then `c * q ∈ ℓ²(Λ)`
and `sympFourierSeries (c * q) = sympFourierSeries c * sympFourierSeries q` a.e. -/
theorem memℓp_seqConv_of_memLp_top {c q : lp (fun _ : Λ ↦ ℂ) 2}
    (hq : MemLp (sympFourierSeries Λ J hJ q) ⊤ (dualTorusMeasure Λ J)) :
    Memℓp (seqConvPointwise c q) 2 :=
  memℓp_seqConv_of_memLp_mul Λ J hJ ((Lp.memLp (sympFourierSeries Λ J hJ c)).mul hq)

end ConvolutionMultiplicativity

section Witness

/-- The standard symplectic rotation `(x, ω) ↦ (ω, -x)` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def sympRot2 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun v ↦ WithLp.toLp 2 ![v 1, -v 0]
    invFun := fun v ↦ WithLp.toLp 2 ![-v 1, v 0]
    left_inv := fun v ↦ by
      ext i
      fin_cases i <;> simp
    right_inv := fun v ↦ by
      ext i
      fin_cases i <;> simp
    map_add' := fun u v ↦ by
      ext i
      fin_cases i <;> simp [add_comm]
    map_smul' := fun r v ↦ by
      ext i
      fin_cases i <;> simp
    norm_map' := fun v ↦ by
      change ‖WithLp.toLp 2 ![v 1, -v 0]‖ = ‖v‖
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg]
      ring }

@[simp]
theorem sympRot2_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : sympRot2 v 0 = v 1 :=
  rfl

@[simp]
theorem sympRot2_apply_one (v : EuclideanSpace ℝ (Fin 2)) : sympRot2 v 1 = -v 0 :=
  rfl

/-- `sympRot2` is skew-adjoint with respect to the Euclidean inner product. -/
theorem sympRot2_skew (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪sympRot2 u, v⟫_ℝ = -⟪u, sympRot2 v⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, sympRot2_apply_zero, sympRot2_apply_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- The standard integer lattice `ℤ²` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def stdLattice2 : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2) ℝ))

/-- The standard integer lattice `ℤ² ⊆ EuclideanSpace ℝ (Fin 2)` has discrete topology. -/
instance instDiscreteTopologyStdLattice2 : DiscreteTopology stdLattice2 :=
  ZLattice.instDiscreteTopologySpanOrthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- The standard integer lattice `ℤ² ⊆ EuclideanSpace ℝ (Fin 2)` is a full `ℤ`-lattice. -/
instance instIsZLatticeStdLattice2 : IsZLattice ℝ stdLattice2 :=
  ZLattice.instIsZLatticeSpanOrthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ)

/-- The symplectic annihilator lattice of `ℤ²` under `sympRot2` equals `ℤ²`. -/
@[simp]
theorem annihilatorLattice_stdLattice2 :
    annihilatorLattice stdLattice2 sympRot2 = stdLattice2 := by
  ext z
  rw [annihilatorLattice_def, ZLattice.mem_comap, LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, stdLattice2, ZLattice.dual_span_orthonormalBasis]
  simp_rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).coe_toBasis,
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.mem_span_iff_repr_mem ℤ]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    Fin.forall_fin_two, sympRot2_apply_zero, sympRot2_apply_one]
  constructor
  · rintro ⟨⟨m₁, hm₁⟩, ⟨m₀, hm₀⟩⟩
    rw [eq_intCast] at hm₀ hm₁
    exact ⟨⟨-m₀, by rw [eq_intCast, Int.cast_neg, hm₀, neg_neg]⟩, ⟨m₁, by simpa using hm₁⟩⟩
  · rintro ⟨⟨m₀, hm₀⟩, ⟨m₁, hm₁⟩⟩
    rw [eq_intCast] at hm₀ hm₁
    exact ⟨⟨m₁, by simpa using hm₁⟩, ⟨-m₀, by rw [eq_intCast, Int.cast_neg, hm₀]⟩⟩

/-- The covolume of `annihilatorLattice stdLattice2 sympRot2` is `1`. -/
theorem covolume_annihilatorLattice_stdLattice2 :
    ZLattice.covolume (annihilatorLattice stdLattice2 sympRot2) volume = 1 := by
  let hb := ZLattice.basisSpanOrthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ)
  have hfd : IsAddFundamentalDomain stdLattice2
      (ZSpan.fundamentalDomain (hb.ofZLatticeBasis ℝ stdLattice2)) volume :=
    ZLattice.isAddFundamentalDomain hb volume
  have hof : hb.ofZLatticeBasis ℝ stdLattice2 = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
    refine DFunLike.ext _ _ fun i ↦ ?_
    rw [hb.ofZLatticeBasis_apply ℝ stdLattice2]
    exact ZLattice.coe_basisSpanOrthonormalBasis_apply (EuclideanSpace.basisFun (Fin 2) ℝ) i
  have hcov : ZLattice.covolume stdLattice2 volume = 1 := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain stdLattice2 volume hfd, hof]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).volume_real_fundamentalDomain
  rw [covolume_annihilatorLattice, hcov, inv_one]

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: explicit convolution on
`ℓ²(ℤ²)` and agreement of its symplectic Fourier series with the product of Fourier series. -/
private theorem witness_stdLattice2_convolution :
    let e₀ : stdLattice2 :=
      ⟨EuclideanSpace.basisFun (Fin 2) ℝ 0, Submodule.subset_span ⟨0, rfl⟩⟩
    let e₁ : stdLattice2 :=
      ⟨EuclideanSpace.basisFun (Fin 2) ℝ 1, Submodule.subset_span ⟨1, rfl⟩⟩
    let c : lp (fun _ : stdLattice2 ↦ ℂ) 2 :=
      lp.single 2 0 1 + (2 : ℂ) • lp.single 2 e₀ 1
    let q : lp (fun _ : stdLattice2 ↦ ℂ) 2 :=
      (3 : ℂ) • lp.single 2 0 1 - lp.single 2 e₁ 1
    ∃ hq : Memℓp (seqConvPointwise c q) 2,
      seqConvPointwise c q (e₀ + e₁) = -2 ∧
      (sympFourierSeries stdLattice2 sympRot2 sympRot2_skew ⟨seqConvPointwise c q, hq⟩ :
        LatticeDualTorus stdLattice2 sympRot2 → ℂ) =ᵐ[dualTorusMeasure stdLattice2 sympRot2]
        fun ξ ↦ sympFourierSeries stdLattice2 sympRot2 sympRot2_skew c ξ *
          sympFourierSeries stdLattice2 sympRot2 sympRot2_skew q ξ := by
  classical
  intro e₀ e₁ c q
  have he₀0 : e₀ ≠ 0 := by
    intro h
    have h0 : (e₀ : EuclideanSpace ℝ (Fin 2)) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
      congrArg (fun x : stdLattice2 ↦ (x : EuclideanSpace ℝ (Fin 2)) 0) h
    simp [e₀, EuclideanSpace.basisFun_apply] at h0
  have he₁0 : e₁ ≠ 0 := by
    intro h
    have h1 : (e₁ : EuclideanSpace ℝ (Fin 2)) 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      congrArg (fun x : stdLattice2 ↦ (x : EuclideanSpace ℝ (Fin 2)) 1) h
    simp [e₁, EuclideanSpace.basisFun_apply] at h1
  have hq_top : MemLp (sympFourierSeries stdLattice2 sympRot2 sympRot2_skew q) ⊤
      (dualTorusMeasure stdLattice2 sympRot2) := by
    have hq_eq : sympFourierSeries stdLattice2 sympRot2 sympRot2_skew q =
        (3 : ℂ) • latticeDualCharBasis stdLattice2 sympRot2 sympRot2_skew 0 -
          latticeDualCharBasis stdLattice2 sympRot2 sympRot2_skew e₁ := by
      simp [q, map_sub, map_smul, sympFourierSeries_single]
    have hq_ae : (sympFourierSeries stdLattice2 sympRot2 sympRot2_skew q :
        LatticeDualTorus stdLattice2 sympRot2 → ℂ) =ᵐ[dualTorusMeasure stdLattice2 sympRot2]
        fun ξ ↦ (3 : ℂ) * latticeDualChar stdLattice2 sympRot2 sympRot2_skew 0 ξ -
          latticeDualChar stdLattice2 sympRot2 sympRot2_skew e₁ ξ := by
      rw [hq_eq]
      filter_upwards [Lp.coeFn_sub
          ((3 : ℂ) • latticeDualCharBasis stdLattice2 sympRot2 sympRot2_skew 0)
          (latticeDualCharBasis stdLattice2 sympRot2 sympRot2_skew e₁),
        Lp.coeFn_smul (3 : ℂ) (latticeDualCharBasis stdLattice2 sympRot2 sympRot2_skew 0),
        coeFn_latticeDualCharBasis stdLattice2 sympRot2 sympRot2_skew 0,
        coeFn_latticeDualCharBasis stdLattice2 sympRot2 sympRot2_skew e₁]
        with ξ hsub hsmul h0 h1
      rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, h0, h1]
    have hcont : Continuous fun ξ : LatticeDualTorus stdLattice2 sympRot2 ↦
        (3 : ℂ) * latticeDualChar stdLattice2 sympRot2 sympRot2_skew 0 ξ -
          latticeDualChar stdLattice2 sympRot2 sympRot2_skew e₁ ξ := by
      fun_prop
    refine (MemLp.of_bound hcont.aestronglyMeasurable 4 (ae_of_all _ fun ξ ↦ ?_)).ae_eq hq_ae.symm
    calc
      ‖(3 : ℂ) * latticeDualChar stdLattice2 sympRot2 sympRot2_skew 0 ξ -
          latticeDualChar stdLattice2 sympRot2 sympRot2_skew e₁ ξ‖
        ≤ ‖(3 : ℂ) * latticeDualChar stdLattice2 sympRot2 sympRot2_skew 0 ξ‖ +
            ‖latticeDualChar stdLattice2 sympRot2 sympRot2_skew e₁ ξ‖ := norm_sub_le _ _
      _ = 4 := by simp; norm_num
  have hmem : Memℓp (seqConvPointwise c q) 2 :=
    memℓp_seqConv_of_memLp_top stdLattice2 sympRot2 sympRot2_skew hq_top
  refine ⟨hmem, ?_, sympFourierSeries_seqConv_of_memℓp stdLattice2 sympRot2 sympRot2_skew hmem⟩
  rw [seqConvPointwise_def]
  have hc_at : ∀ j : stdLattice2,
      c j = (if j = 0 then (1 : ℂ) else 0) + 2 * (if j = e₀ then 1 else 0) := fun j ↦ by
    have hs1 : (lp.single (E := fun _ : stdLattice2 ↦ ℂ) 2 (0 : stdLattice2) (1 : ℂ)) j =
        if j = 0 then 1 else 0 := by
      simp [lp.single_apply, Pi.single_apply]
    have hs2 : (lp.single (E := fun _ : stdLattice2 ↦ ℂ) 2 e₀ (1 : ℂ)) j =
        if j = e₀ then 1 else 0 := by
      simp [lp.single_apply, Pi.single_apply]
    change (lp.single (E := fun _ : stdLattice2 ↦ ℂ) 2 0 (1 : ℂ)) j +
      (2 : ℂ) * (lp.single (E := fun _ : stdLattice2 ↦ ℂ) 2 e₀ (1 : ℂ)) j = _
    rw [hs1, hs2]
  have hq_at : ∀ j : stdLattice2,
      q j = (3 : ℂ) * (if j = 0 then 1 else 0) - (if j = e₁ then 1 else 0) := fun j ↦ by
    have hs1 : (lp.single (E := fun _ : stdLattice2 ↦ ℂ) 2 (0 : stdLattice2) (1 : ℂ)) j =
        if j = 0 then 1 else 0 := by
      simp [lp.single_apply, Pi.single_apply]
    have hs2 : (lp.single (E := fun _ : stdLattice2 ↦ ℂ) 2 e₁ (1 : ℂ)) j =
        if j = e₁ then 1 else 0 := by
      simp [lp.single_apply, Pi.single_apply]
    change (3 : ℂ) * (lp.single (E := fun _ : stdLattice2 ↦ ℂ) 2 0 (1 : ℂ)) j -
      (lp.single (E := fun _ : stdLattice2 ↦ ℂ) 2 e₁ (1 : ℂ)) j = _
    rw [hs1, hs2]
  have hfin : ∀ j : stdLattice2, j ∉ ({0, e₀} : Finset stdLattice2) →
      c j * q (e₀ + e₁ - j) = 0 := fun j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [hc_at j, hj.1, hj.2]
  rw [tsum_eq_sum hfin, Finset.sum_pair he₀0.symm]
  have h0 : c 0 * q (e₀ + e₁ - 0) = 0 := by
    have h1 : e₀ + e₁ ≠ 0 := fun h ↦ by
      have hx : (e₀ + e₁ : stdLattice2).1 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
        congrArg (fun x : stdLattice2 ↦ (x : EuclideanSpace ℝ (Fin 2)) 0) h
      simp [e₀, e₁, EuclideanSpace.basisFun_apply] at hx
    have h2 : e₀ + e₁ ≠ e₁ := by simpa using he₀0
    simp [hc_at 0, hq_at (e₀ + e₁ - 0), h1, h2]
  have he0 : c e₀ * q (e₀ + e₁ - e₀) = -2 := by
    have hsub : e₀ + e₁ - e₀ = e₁ := by abel
    rw [hsub]
    simp [hc_at e₀, hq_at e₁, he₀0, he₁0]
  rw [h0, he0, zero_add]

end Witness

end PaperLib.DiscreteConvolution
