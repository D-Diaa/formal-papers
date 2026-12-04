/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.UnitaryHeckeWeight
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.SpecialFunctions.Complex.ArchimedeanCharacter
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

/-!
# Quasi-characters of the idele class group and descent to S-ideles

This file develops basic structural results for Hecke quasi-characters `c : HeckeCharacter K`
of a number field `K`:

* **Unitarity**: `HeckeCharacter.IsUnitary` and its equivalence with `c.shift = 0`.
* **Local-to-global product decomposition**: expressing `c (QuotientGroup.mk x)` as the product
  of archimedean local components and the finite-support product of non-archimedean components.
* **Connected components and norm-power twists**: injectivity of `HeckeCharacter.normPow K` and
  characterization of pairs of quasi-characters agreeing on the norm-one idele class group
  `IdeleClassGroup.normOne K` via unique norm-power twists `c' = c * ‖·‖ ^ s`.
* **Conductor invariance and ramified places**: local norm/twist formulas and the finite set
  `HeckeCharacter.ramifiedPlaces c` of finite places at which `c` is ramified.
* **Holomorphy on positive-shift charts**: `positiveQuasiCharacters K`, `IsHolomorphicOnPositive`,
  equivalence with `AnalyticOnNhd`, and analyticity on shifted charts `{s | -c.shift < s.re}`.
* **S-ideles and unique descent**: the finite-product group `SIdelesGroup K S`, its continuous
  embedding `SIdelesGroup.toIdele`, projection `SIdelesGroup.proj`, unit kernel `outsideSUnits`,
  norm `SIdelesGroup.norm`, and the unique continuous descent `HeckeCharacter.sComponent` of `c`
  whenever `c.ramifiedPlaces ⊆ S`.

## Main declarations

* `TauCeti.GlobalNumberFields.HeckeCharacter.IsUnitary`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.isUnitary_iff_shift_eq_zero`
* `TauCeti.GlobalNumberFields.HeckeCharacter.finite_mulSupport_finiteComponent`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.apply_quotientMk_eq_prod`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.coe_apply_quotientMk_eq_prod`
* `TauCeti.GlobalNumberFields.HeckeCharacter.normPow_injective`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.existsUnique_eq_mul_normPow_of_eqOn_normOne`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.existsUnique_eq_mul_normPow_I_of_eqOn_normOne`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.eqOn_normOne_iff_exists_normPow`
* `TauCeti.GlobalNumberFields.HeckeCharacter.norm_finiteComponent_apply`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.finiteComponent_normPow_apply`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.conductorExponent_mul_normPow`
* `TauCeti.GlobalNumberFields.HeckeCharacter.ramifiedPlaces`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.mem_ramifiedPlaces_iff`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.notMem_ramifiedPlaces_iff`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.ramifiedPlaces_mul_normPow`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.ramifiedPlaces_one`
* `TauCeti.GlobalNumberFields.positiveQuasiCharacters`,
  `TauCeti.GlobalNumberFields.IsHolomorphicOnPositive`,
  `TauCeti.GlobalNumberFields.isHolomorphicOnPositive_iff_analyticOnNhd`,
  `TauCeti.GlobalNumberFields.IsHolomorphicOnPositive.analyticOnNhd_chart`
* `TauCeti.GlobalNumberFields.SIdelesGroup`,
  `TauCeti.GlobalNumberFields.SIdelesGroup.toIdele`,
  `TauCeti.GlobalNumberFields.SIdelesGroup.proj`,
  `TauCeti.GlobalNumberFields.outsideSUnits`,
  `TauCeti.GlobalNumberFields.SIdelesGroup.norm`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.sComponent`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.sComponent_proj_eq`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.existsUnique_sComponent_descent`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.sComponent_apply`,
  `TauCeti.GlobalNumberFields.HeckeCharacter.coe_sComponent_mul_normPow`
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.InfinitePlace
  Filter Topology
open scoped NumberField NNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Unitary quasi-characters -/

namespace HeckeCharacter

/-- A Hecke quasi-character is **unitary** if all of its values on the idele class group have
complex modulus `1`. -/
def IsUnitary (c : HeckeCharacter K) : Prop :=
  ∀ x, ‖(c x : ℂ)‖ = 1

/-- A Hecke quasi-character is unitary if and only if its shift vanishes. -/
@[simp]
theorem isUnitary_iff_shift_eq_zero (c : HeckeCharacter K) : c.IsUnitary ↔ c.shift = 0 :=
  (c.shift_eq_zero_iff).symm

/-! ### 2. Local-to-global product decomposition -/

/-- For a fixed idele `x`, the local finite components `c_v(x_v)` of a Hecke quasi-character `c`
differ from `1` at only finitely many finite places `v`. -/
theorem finite_mulSupport_finiteComponent (c : HeckeCharacter K) (x : IdeleGroup (𝓞 K) K) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      c.finiteComponent v (v.ideleFiniteCoord x)).Finite := by
  have hunit : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      Valued.v (v.ideleFiniteCoord x : v.adicCompletion K) = 1 := by
    have hx : IsUnit (x : AdeleRing (𝓞 K) K).2 :=
      x.isUnit.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
    filter_upwards [(FiniteAdeleRing.isUnit_iff.mp hx).2] with v hv
    simpa only [HeightOneSpectrum.coe_ideleFiniteCoord] using hv
  have hev : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      c.finiteComponent v (v.ideleFiniteCoord x) = 1 := by
    filter_upwards [c.eventually_conductorExponent_eq_zero, hunit] with v hcond hval
    have hmem : v.ideleFiniteCoord x ∈ TauCeti.unitFiltration (v.adicCompletion K) 0 := by
      rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
      refine ⟨hval, ?_⟩
      simpa using (Valuation.map_sub Valued.v _ _).trans (max_le hval.le (Valuation.map_one _).le)
    exact (c.conductorExponent_eq_zero_iff v).mp hcond _ hmem
  exact eventually_cofinite.mp hev

/-- Global-to-local product decomposition of a Hecke quasi-character `c` evaluated on the idele
class of an idele `x` into archimedean and non-archimedean local components. -/
theorem apply_quotientMk_eq_prod (c : HeckeCharacter K) (x : IdeleGroup (𝓞 K) K) :
    c (QuotientGroup.mk x) =
      (∏ w : InfinitePlace K, c.infiniteComponent w (w.ideleInfiniteCoord x)) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), c.finiteComponent v (v.ideleFiniteCoord x) := by
  classical
  have hunit_fin : {v : HeightOneSpectrum (𝓞 K) |
      Valued.v (v.ideleFiniteCoord x : v.adicCompletion K) ≠ 1}.Finite := by
    have hx : IsUnit (x : AdeleRing (𝓞 K) K).2 :=
      x.isUnit.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
    refine eventually_cofinite.mp ?_
    filter_upwards [(FiniteAdeleRing.isUnit_iff.mp hx).2] with v hv
    simpa only [HeightOneSpectrum.coe_ideleFiniteCoord] using hv
  let T : Finset (HeightOneSpectrum (𝓞 K)) :=
    (TauCeti.LFunctions.finiteConductorModulus c).support ∪ hunit_fin.toFinset
  have hsupp : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      c.finiteComponent v (v.ideleFiniteCoord x)) ⊆ (T : Set (HeightOneSpectrum (𝓞 K))) := by
    intro v hv
    by_contra hnot
    have hcond0 : c.conductorExponent v = 0 := by
      have hnotS : v ∉ (TauCeti.LFunctions.finiteConductorModulus c).support :=
        fun h ↦ hnot (Finset.mem_coe.mpr (Finset.mem_union_left _ h))
      have hndvd : ¬ v.asIdeal ∣ c.finiteConductor :=
        fun h ↦ hnotS ((TauCeti.LFunctions.mem_support_finiteConductorModulus_iff c v).mpr h)
      exact not_not.mp ((c.dvd_finiteConductor_iff v).not.mp hndvd)
    have hval1 : Valued.v (v.ideleFiniteCoord x : v.adicCompletion K) = 1 := by
      have hnotU : v ∉ hunit_fin.toFinset :=
        fun h ↦ hnot (Finset.mem_coe.mpr (Finset.mem_union_right _ h))
      by_contra hne
      exact hnotU (hunit_fin.mem_toFinset.mpr hne)
    have hmem : v.ideleFiniteCoord x ∈ TauCeti.unitFiltration (v.adicCompletion K) 0 := by
      rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
      refine ⟨hval1, ?_⟩
      simpa using (Valuation.map_sub Valued.v _ _).trans (max_le hval1.le (Valuation.map_one _).le)
    exact hv ((c.conductorExponent_eq_zero_iff v).mp hcond0 _ hmem)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
  let z : IdeleGroup (𝓞 K) K :=
    ∏ v ∈ T, IdeleGroup.ofAdicCompletion (𝓞 K) K v (v.ideleFiniteCoord x)
  let xfin : IdeleGroup (𝓞 K) K :=
    IdeleGroup.ofFiniteIdele (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K x)
  let y : IdeleGroup (𝓞 K) K := xfin * z⁻¹
  have hfin_coord (v : HeightOneSpectrum (𝓞 K)) : v.ideleFiniteCoord xfin = v.ideleFiniteCoord x :=
    Units.ext <| by
      simp only [xfin, HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele,
        IdeleGroup.coe_toFiniteIdele]
  have hy_coord (v : HeightOneSpectrum (𝓞 K)) :
      v.ideleFiniteCoord y = if v ∈ T then 1 else v.ideleFiniteCoord x := by
    rw [map_mul, map_inv, hfin_coord,
      HeightOneSpectrum.ideleFiniteCoord_prod_ofAdicCompletion v T (fun w ↦ w.ideleFiniteCoord x)]
    split_ifs <;> simp
  have hy_filt : ∀ v : HeightOneSpectrum (𝓞 K),
      v.ideleFiniteCoord y ∈
        TauCeti.unitFiltration (v.adicCompletion K) (c.conductorExponent v) := by
    intro v
    rw [hy_coord]
    split_ifs with hv
    · exact (TauCeti.unitFiltration (v.adicCompletion K) _).one_mem
    · have hcond0 : c.conductorExponent v = 0 := by
        have hnotS : v ∉ (TauCeti.LFunctions.finiteConductorModulus c).support :=
          fun h ↦ hv (Finset.mem_union_left _ h)
        have hndvd : ¬ v.asIdeal ∣ c.finiteConductor :=
          fun h ↦ hnotS ((TauCeti.LFunctions.mem_support_finiteConductorModulus_iff c v).mpr h)
        exact not_not.mp ((c.dvd_finiteConductor_iff v).not.mp hndvd)
      have hval1 : Valued.v (v.ideleFiniteCoord x : v.adicCompletion K) = 1 := by
        have hnotU : v ∉ hunit_fin.toFinset := fun h ↦ hv (Finset.mem_union_right _ h)
        by_contra hne
        exact hnotU (hunit_fin.mem_toFinset.mpr hne)
      rw [hcond0, HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
      refine ⟨hval1, ?_⟩
      simpa using (Valuation.map_sub Valued.v _ _).trans (max_le hval1.le (Valuation.map_one _).le)
  have hy_fin : IdeleGroup.ofFiniteIdele (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K y) = y := by
    refine IdeleGroup.ext (fun w ↦ ?_) (fun v ↦ ?_)
    · simp [y, xfin, z]
    · exact Units.ext <| by
        simp only [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele,
          IdeleGroup.coe_toFiniteIdele]
  have hcy : c (QuotientGroup.mk y) = 1 := by
    have h := c.finitePart_eq_one_of_forall_mem_unitFiltration y hy_filt
    rwa [hy_fin] at h
  have hcxfin : c (QuotientGroup.mk xfin) =
      ∏ v ∈ T, c.finiteComponent v (v.ideleFiniteCoord x) := by
    have hxfin_eq : xfin = y * z := by simp [y]
    rw [hxfin_eq, QuotientGroup.mk_mul, map_mul, hcy, one_mul]
    simp only [z, QuotientGroup.mk_prod, map_prod, finiteComponent_apply,
      IdeleClassGroup.ofAdicCompletion_apply]
  conv_lhs => rw [← IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele x]
  rw [QuotientGroup.mk_mul, map_mul, QuotientGroup.mk_prod, map_prod]
  simp only [infiniteComponent_apply, IdeleClassGroup.ofCompletion_apply]
  exact congrArg _ hcxfin

/-- Complex-valued local-to-global product decomposition of a Hecke quasi-character `c` evaluated
on the idele class of an idele `x`. -/
theorem coe_apply_quotientMk_eq_prod (c : HeckeCharacter K) (x : IdeleGroup (𝓞 K) K) :
    (c (QuotientGroup.mk x) : ℂ) =
      (∏ w : InfinitePlace K, (c.infiniteComponent w (w.ideleInfiniteCoord x) : ℂ)) *
        ∏ᶠ v : HeightOneSpectrum (𝓞 K), (c.finiteComponent v (v.ideleFiniteCoord x) : ℂ) := by
  have hfin : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 K) ↦
      c.finiteComponent v (v.ideleFiniteCoord x)).Finite :=
    c.finite_mulSupport_finiteComponent x
  rw [c.apply_quotientMk_eq_prod x, Units.val_mul, Units.coe_prod,
    finprod_eq_prod_of_mulSupport_subset _ hfin.coe_toFinset.symm.subset,
    finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset)
      (fun v hv ↦ hfin.mem_toFinset.mpr fun h1 ↦ hv (by simp [h1])),
    Units.coe_prod]

/-! ### 3. Connected components and norm-power twists -/

/-- The norm-power homomorphism `s ↦ ‖·‖ ^ s` from `ℂ` to `HeckeCharacter K` is injective. -/
theorem normPow_injective : Function.Injective (HeckeCharacter.normPow K) := by
  intro s t h
  have hinf := congrArg HeckeCharacter.infinityType h
  rw [HeckeCharacter.infinityType_normPow, HeckeCharacter.infinityType_normPow] at hinf
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rcases w.isReal_or_isComplex with hw | hw
  · simpa using congrArg (fun τ : ContinuousInfinityType K ↦ τ.realExponent ⟨w, hw⟩) hinf
  · have h2 : 2 * s = 2 * t := by
      simpa using congrArg (fun τ : ContinuousInfinityType K ↦ τ.complexExponent ⟨w, hw⟩) hinf
    exact mul_left_cancel₀ two_ne_zero h2

/-- A continuous homomorphism `φ : ℝ≥0ˣ →ₜ* ℂˣ` is of the form `t ↦ (t : ℂ) ^ s` for a unique
complex exponent `s : ℂ`. -/
private theorem existsUnique_eq_cpow_of_nnrealUnits (φ : ℝ≥0ˣ →ₜ* ℂˣ) :
    ∃! s : ℂ, ∀ t : ℝ≥0ˣ, (φ t : ℂ) = (((t : ℝ≥0) : ℝ) : ℂ) ^ s := by
  let eHom : Multiplicative ℝ →* ℝ≥0ˣ :=
    { toFun u := Units.mk0 (Real.exp (Multiplicative.toAdd u)).toNNReal (by positivity)
      map_one' := Units.ext <| NNReal.eq <| by simp
      map_mul' u v := Units.ext <| NNReal.eq <| by
        simp [Real.exp_add, Real.toNNReal_mul (Real.exp_pos _).le] }
  have he_cont : Continuous fun u : Multiplicative ℝ ↦ (eHom u : ℝ≥0) :=
    continuous_real_toNNReal.comp (Real.continuous_exp.comp continuous_id)
  let e : Multiplicative ℝ →ₜ* ℝ≥0ˣ :=
    { toMonoidHom := eHom
      continuous_toFun := Units.continuous_iff.mpr
        ⟨he_cont, (he_cont.comp continuous_inv).congr fun u ↦ by simp⟩ }
  obtain ⟨s, hs, hs_uniq⟩ := TauCeti.existsUnique_eq_expUnitHom_complex (φ.comp e)
  refine ⟨s, fun t ↦ ?_, fun s' hs' ↦ ?_⟩
  · have ht_pos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t.ne_zero.bot_lt
    have he_log : e (Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ))) = t := by
      apply Units.ext
      apply NNReal.eq
      simp [e, eHom, Real.exp_log ht_pos]
    have hval := congrArg Units.val (DFunLike.congr_fun hs
      (Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ))))
    rw [ContinuousMonoidHom.comp_toFun, he_log, TauCeti.coe_expUnitHom_complex] at hval
    rw [hval, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
      ← Complex.ofReal_log ht_pos.le]
  · refine hs_uniq s' (ContinuousMonoidHom.ext fun u ↦ Units.ext ?_)
    obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective u
    rw [ContinuousMonoidHom.comp_toFun, hs', TauCeti.coe_expUnitHom_complex]
    have he_val : (((e (Multiplicative.ofAdd r) : ℝ≥0) : ℝ) : ℂ) =
        ((Real.exp r : ℝ) : ℂ) := by
      simp [e, eHom, (Real.exp_pos r).le]
    rw [he_val, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos r).ne'),
      ← Complex.ofReal_log (Real.exp_pos r).le, Real.log_exp, mul_comm]

/-- Two Hecke quasi-characters agreeing on the norm-one idele class group differ by a unique
complex norm-power twist `‖·‖ ^ s`. -/
theorem existsUnique_eq_mul_normPow_of_eqOn_normOne {c c' : HeckeCharacter K}
    (h : ∀ x ∈ IdeleClassGroup.normOne K, c' x = c x) :
    ∃! s : ℂ, c' = c * HeckeCharacter.normPow K s := by
  let ψ : HeckeCharacter K := c' * c⁻¹
  have hψ_one : ∀ x ∈ IdeleClassGroup.normOne K, ψ x = 1 := by
    intro x hx
    change c' x * (c x)⁻¹ = 1
    rw [h x hx, mul_inv_cancel]
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let φ : ℝ≥0ˣ →ₜ* ℂˣ := ψ.comp (ideleClassNormSection K w)
  obtain ⟨s, hs, -⟩ := existsUnique_eq_cpow_of_nnrealUnits φ
  have hψ_eq : ψ = HeckeCharacter.normPow K s := by
    refine ContinuousMonoidHom.ext fun x ↦ Units.ext ?_
    have hx_mem : x * (ideleClassNormSection K w (ideleClassNorm x))⁻¹ ∈
        IdeleClassGroup.normOne K := by
      simp [IdeleClassGroup.mem_normOne_iff]
    have hx_eq : ψ x = ψ (ideleClassNormSection K w (ideleClassNorm x)) := by
      have h1 := hψ_one _ hx_mem
      rw [map_mul, map_inv, mul_inv_eq_one] at h1
      exact h1
    rw [hx_eq, normPow_apply]
    exact hs (ideleClassNorm x)
  have hc' : c' = c * HeckeCharacter.normPow K s := by
    rw [← hψ_eq, show c * ψ = c * c' * c⁻¹ from (mul_assoc c c' c⁻¹).symm,
      mul_inv_cancel_comm]
  refine ⟨s, hc', fun s' hs' ↦ normPow_injective (mul_left_cancel (hs'.symm.trans hc'))⟩

/-- Two unitary Hecke quasi-characters agreeing on the norm-one idele class group differ by a
unique purely imaginary norm-power twist `‖·‖ ^ (I * x₀)`. -/
theorem existsUnique_eq_mul_normPow_I_of_eqOn_normOne {c c' : HeckeCharacter K}
    (hc : c.shift = 0) (hc' : c'.shift = 0)
    (h : ∀ x ∈ IdeleClassGroup.normOne K, c' x = c x) :
    ∃! x₀ : ℝ, c' = c * HeckeCharacter.normPow K (Complex.I * x₀) := by
  obtain ⟨s, hs, hs_uniq⟩ := existsUnique_eq_mul_normPow_of_eqOn_normOne h
  have hre : s.re = 0 := by
    have hsh := congrArg HeckeCharacter.shift hs
    rw [HeckeCharacter.shift_mul, HeckeCharacter.shift_normPow, hc, hc', zero_add] at hsh
    exact hsh.symm
  have hs_eq : s = Complex.I * s.im := by
    apply Complex.ext
    · simp [hre]
    · simp
  refine ⟨s.im, ?_, fun x₀ hx₀ ↦ ?_⟩
  · dsimp only
    rwa [← hs_eq]
  · have heq : Complex.I * (x₀ : ℂ) = s := hs_uniq (Complex.I * x₀) hx₀
    have him := congrArg Complex.im heq
    simpa using him

/-- Two Hecke quasi-characters agree on the norm-one idele class group if and only if one is a
complex norm-power twist of the other. -/
theorem eqOn_normOne_iff_exists_normPow (c c' : HeckeCharacter K) :
    (∀ x ∈ IdeleClassGroup.normOne K, c' x = c x) ↔
      ∃ s : ℂ, c' = c * HeckeCharacter.normPow K s := by
  constructor
  · intro h
    obtain ⟨s, hs, -⟩ := existsUnique_eq_mul_normPow_of_eqOn_normOne h
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩ x hx
    rw [ContinuousMonoidHom.mul_apply]
    have hnorm1 : HeckeCharacter.normPow K s x = 1 := by
      apply Units.ext
      rw [HeckeCharacter.normPow_apply, IdeleClassGroup.mem_normOne_iff.mp hx]
      simp
    rw [hnorm1, mul_one]

/-! ### 4. Local norm and conductor invariance under norm twists -/

/-- The complex modulus of a finite local component `c_v(u)` equals `‖u‖_v ^ c.shift`. -/
theorem norm_finiteComponent_apply (c : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
    (u : (v.adicCompletion K)ˣ) :
    ‖(c.finiteComponent v u : ℂ)‖ = ‖(u : v.adicCompletion K)‖ ^ c.shift := by
  rw [finiteComponent_apply, norm_apply_eq_rpow_shift, IdeleClassGroup.ofAdicCompletion_apply,
    ideleClassNorm_mk, coe_ideleNorm_ofAdicCompletion]

/-- The finite local component of the norm-power character `‖·‖ ^ s` at `v` is `u ↦ ‖u‖_v ^ s`. -/
theorem finiteComponent_normPow_apply (s : ℂ) (v : HeightOneSpectrum (𝓞 K))
    (u : (v.adicCompletion K)ˣ) :
    ((HeckeCharacter.normPow K s).finiteComponent v u : ℂ) =
      (‖(u : v.adicCompletion K)‖ : ℂ) ^ s := by
  rw [finiteComponent_apply, normPow_apply, IdeleClassGroup.ofAdicCompletion_apply,
    ideleClassNorm_mk, coe_ideleNorm_ofAdicCompletion]

/-- Twisting a Hecke quasi-character by a complex norm power preserves every local conductor
exponent. -/
@[simp]
theorem conductorExponent_mul_normPow (c : HeckeCharacter K) (s : ℂ)
    (v : HeightOneSpectrum (𝓞 K)) :
    (c * HeckeCharacter.normPow K s).conductorExponent v = c.conductorExponent v := by
  have hnorm0 (t : ℂ) : (HeckeCharacter.normPow K t).conductorExponent v = 0 := by
    rw [conductorExponent_eq_zero_iff]
    intro u hu
    rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff] at hu
    apply Units.ext
    rw [finiteComponent_normPow_apply, FinitePlace.norm_def, hu.1]
    simp
  refine le_antisymm ?_ ?_
  · calc (c * HeckeCharacter.normPow K s).conductorExponent v
        ≤ max (c.conductorExponent v) ((HeckeCharacter.normPow K s).conductorExponent v) :=
          conductorExponent_mul_le _ _ v
      _ = c.conductorExponent v := by simp [hnorm0 s]
  · have hinv : c = (c * HeckeCharacter.normPow K s) * HeckeCharacter.normPow K (-s) := by
      rw [mul_assoc, ← normPow_add, add_neg_cancel, normPow_zero, mul_one]
    conv_lhs => rw [hinv]
    calc ((c * HeckeCharacter.normPow K s) * HeckeCharacter.normPow K (-s)).conductorExponent v
        ≤ max ((c * HeckeCharacter.normPow K s).conductorExponent v)
            ((HeckeCharacter.normPow K (-s)).conductorExponent v) :=
          conductorExponent_mul_le _ _ v
      _ = (c * HeckeCharacter.normPow K s).conductorExponent v := by simp [hnorm0 (-s)]

/-! ### 5. Ramified finite places -/

/-- The finite set of finite places of `K` at which the Hecke quasi-character `c` is ramified. -/
def ramifiedPlaces (c : HeckeCharacter K) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (TauCeti.LFunctions.finiteConductorModulus c).support

/-- `c.ramifiedPlaces` equals the support of `TauCeti.LFunctions.finiteConductorModulus c`. -/
theorem ramifiedPlaces_eq_support_finiteConductorModulus (c : HeckeCharacter K) :
    c.ramifiedPlaces = (TauCeti.LFunctions.finiteConductorModulus c).support := by
  rfl

/-- A finite place `v` lies in `c.ramifiedPlaces` if and only if `c` has nonzero conductor
exponent at `v`. -/
@[simp]
theorem mem_ramifiedPlaces_iff (c : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ c.ramifiedPlaces ↔ c.conductorExponent v ≠ 0 := by
  rw [ramifiedPlaces, TauCeti.LFunctions.mem_support_finiteConductorModulus_iff,
    c.dvd_finiteConductor_iff]

/-- A finite place `v` lies outside `c.ramifiedPlaces` if and only if `c_v` is trivial on the
local integral units `U(K_v, 0)`. -/
theorem notMem_ramifiedPlaces_iff (c : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) :
    v ∉ c.ramifiedPlaces ↔
      ∀ u ∈ TauCeti.unitFiltration (v.adicCompletion K) 0, c.finiteComponent v u = 1 := by
  rw [mem_ramifiedPlaces_iff, not_not, conductorExponent_eq_zero_iff]

/-- Twisting a Hecke quasi-character by a complex norm power does not change its set of ramified
finite places. -/
@[simp]
theorem ramifiedPlaces_mul_normPow (c : HeckeCharacter K) (s : ℂ) :
    (c * HeckeCharacter.normPow K s).ramifiedPlaces = c.ramifiedPlaces := by
  ext v
  simp

/-- The trivial Hecke quasi-character is unramified at every finite place. -/
@[simp]
theorem ramifiedPlaces_one : (1 : HeckeCharacter K).ramifiedPlaces = ∅ := by
  ext v
  simp

end HeckeCharacter

/-! ### 6. Positive-shift locus and holomorphy on charts -/

variable (K) in
/-- The locus of Hecke quasi-characters of `K` with strictly positive real shift. -/
def positiveQuasiCharacters : Set (HeckeCharacter K) :=
  {c | 0 < c.shift}

/-- A complex-valued function `F` on `HeckeCharacter K` is **holomorphic on the positive-shift
locus** if for every unitary character `χ`, the chart `s ↦ F (χ * ‖·‖ ^ s)` is complex
differentiable on the open right half-plane `{s : ℂ | 0 < s.re}`. -/
def IsHolomorphicOnPositive (F : HeckeCharacter K → ℂ) : Prop :=
  ∀ χ : HeckeCharacter K, χ.shift = 0 →
    DifferentiableOn ℂ (fun s : ℂ ↦ F (χ * HeckeCharacter.normPow K s)) {s : ℂ | 0 < s.re}

/-- Unfolding characterization of `IsHolomorphicOnPositive`. -/
theorem isHolomorphicOnPositive_iff (F : HeckeCharacter K → ℂ) :
    IsHolomorphicOnPositive F ↔
      ∀ χ : HeckeCharacter K, χ.shift = 0 →
        DifferentiableOn ℂ (fun s : ℂ ↦ F (χ * HeckeCharacter.normPow K s)) {s : ℂ | 0 < s.re} :=
  Iff.rfl

/-- Holomorphy of `F` on the positive-shift locus is equivalent to `AnalyticOnNhd ℂ` on every
unitary chart `{s : ℂ | 0 < s.re}`. -/
theorem isHolomorphicOnPositive_iff_analyticOnNhd (F : HeckeCharacter K → ℂ) :
    IsHolomorphicOnPositive F ↔
      ∀ χ : HeckeCharacter K, χ.shift = 0 →
        AnalyticOnNhd ℂ (fun s : ℂ ↦ F (χ * HeckeCharacter.normPow K s)) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  constructor <;> intro h χ hχ
  · exact (Complex.analyticOnNhd_iff_differentiableOn hopen).mpr (h χ hχ)
  · exact (Complex.analyticOnNhd_iff_differentiableOn hopen).mp (h χ hχ)

/-- A function holomorphic on the positive-shift locus is analytic on the shifted chart
`{s : ℂ | -c.shift < s.re}` centered at any Hecke quasi-character `c`. -/
theorem IsHolomorphicOnPositive.analyticOnNhd_chart {F : HeckeCharacter K → ℂ}
    (hF : IsHolomorphicOnPositive F) (c : HeckeCharacter K) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ F (c * HeckeCharacter.normPow K s))
      {s : ℂ | -c.shift < s.re} := by
  have hunit : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ F (c.unitaryPart * HeckeCharacter.normPow K w)) {w : ℂ | 0 < w.re} :=
    (isHolomorphicOnPositive_iff_analyticOnNhd F).mp hF c.unitaryPart c.shift_unitaryPart
  have hshift : AnalyticOnNhd ℂ (fun s : ℂ ↦ (c.shift : ℂ) + s) {s : ℂ | -c.shift < s.re} :=
    analyticOnNhd_const.add analyticOnNhd_id
  have hcomp : AnalyticOnNhd ℂ
      (fun s : ℂ ↦ F (c.unitaryPart * HeckeCharacter.normPow K ((c.shift : ℂ) + s)))
      {s : ℂ | -c.shift < s.re} := by
    refine hunit.comp hshift fun s hs ↦ ?_
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re] at hs ⊢
    linarith
  have hopen : IsOpen {s : ℂ | -c.shift < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine hcomp.congr hopen fun s _ ↦ ?_
  rw [HeckeCharacter.normPow_add, ← mul_assoc, HeckeCharacter.unitaryPart_mul_normPow_shift]

/-! ### 7. S-ideles and unique descent of Hecke quasi-characters -/

variable (K) in
/-- The finite product `K_∞ˣ × ∏_{v ∈ S} K_vˣ` of archimedean ideles and local unit groups at a
finite set `S` of finite places of `K`. -/
abbrev SIdelesGroup (S : Finset (HeightOneSpectrum (𝓞 K))) : Type _ :=
  (NumberField.InfiniteAdeleRing K)ˣ × ∀ v : S, (v.1.adicCompletion K)ˣ

namespace SIdelesGroup

/-- The continuous group homomorphism embedding `SIdelesGroup K S` into the idele group of `K`,
inserting `g.1` at the infinite places, `g.2 ⟨v, hv⟩` for `v ∈ S`, and `1` for `v ∉ S`. -/
def toIdele (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SIdelesGroup K S →ₜ* NumberField.IdeleGroup (𝓞 K) K where
  toFun g :=
    IdeleGroup.ofInfiniteIdele (𝓞 K) K g.1 *
      ∏ v : S, IdeleGroup.ofAdicCompletion (𝓞 K) K v.1 (g.2 v)
  map_one' := by simp
  map_mul' g h := by
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _
  continuous_toFun := by
    have hinf_val : Continuous fun a : (InfiniteAdeleRing K)ˣ ↦
        (IdeleGroup.ofInfiniteIdele (𝓞 K) K a : AdeleRing (𝓞 K) K) :=
      ((Units.continuous_val (M := InfiniteAdeleRing K)).prodMk
        (continuous_const (y := (1 : FiniteAdeleRing (𝓞 K) K)))).congr fun a ↦
        (IdeleGroup.coe_ofInfiniteIdele (𝓞 K) K a).symm
    have hinf : Continuous (IdeleGroup.ofInfiniteIdele (𝓞 K) K) :=
      Units.continuous_iff.mpr
        ⟨hinf_val, (hinf_val.comp continuous_inv).congr fun a ↦ by
          rw [Function.comp_apply, map_inv]⟩
    exact (hinf.comp continuous_fst).mul <|
      continuous_finsetProd Finset.univ fun v _ ↦
        (IdeleGroup.continuous_ofAdicCompletion (𝓞 K) K v.1).comp
          ((continuous_apply v).comp continuous_snd)

/-- The infinite coordinate of `toIdele S g` at `w` is the `w`-coordinate of `g.1`. -/
@[simp]
theorem ideleInfiniteCoord_toIdele (S : Finset (HeightOneSpectrum (𝓞 K)))
    (g : SIdelesGroup K S) (w : InfinitePlace K) :
    w.ideleInfiniteCoord (toIdele S g) =
      Units.map (Pi.evalMonoidHom (fun w : InfinitePlace K ↦ w.Completion) w) g.1 := by
  apply Units.ext
  simp [toIdele, InfinitePlace.coe_ideleInfiniteCoord, IdeleGroup.coe_ofInfiniteIdele]

/-- At a finite place `v ∈ S`, the finite coordinate of `toIdele S g` is `g.2 ⟨v, hv⟩`. -/
@[simp]
theorem ideleFiniteCoord_toIdele_of_mem (S : Finset (HeightOneSpectrum (𝓞 K)))
    (g : SIdelesGroup K S) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∈ S) :
    v.ideleFiniteCoord (toIdele S g) = g.2 ⟨v, hv⟩ := by
  simp only [toIdele, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    map_mul, map_prod]
  have hinf : v.ideleFiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 K) K g.1) = 1 :=
    Units.ext (by simp [HeightOneSpectrum.coe_ideleFiniteCoord])
  rw [hinf, one_mul, Finset.prod_eq_single ⟨v, hv⟩]
  · exact HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_self v (g.2 ⟨v, hv⟩)
  · intro u _ huv
    have hne : v ≠ u.1 := fun h ↦ huv (Subtype.ext h.symm)
    exact HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v hne (g.2 u)
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- At a finite place `v ∉ S`, the finite coordinate of `toIdele S g` is `1`. -/
@[simp]
theorem ideleFiniteCoord_toIdele_of_notMem (S : Finset (HeightOneSpectrum (𝓞 K)))
    (g : SIdelesGroup K S) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    v.ideleFiniteCoord (toIdele S g) = 1 := by
  simp only [toIdele, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    map_mul, map_prod]
  have hinf : v.ideleFiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 K) K g.1) = 1 :=
    Units.ext (by simp [HeightOneSpectrum.coe_ideleFiniteCoord])
  rw [hinf, one_mul]
  exact Finset.prod_eq_one fun u _ ↦
    HeightOneSpectrum.ideleFiniteCoord_ofAdicCompletion_of_ne v
      (fun h ↦ hv (h ▸ u.2)) (g.2 u)

/-- The image of `toIdele S` lies inside the subgroup `sIdeles K S` of `S`-ideles. -/
theorem toIdele_mem_sIdeles (S : Finset (HeightOneSpectrum (𝓞 K))) (g : SIdelesGroup K S) :
    toIdele S g ∈ sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) := by
  rw [mem_sIdeles_iff]
  intro w hw
  have hw' : w ∉ S := by
    intro hmem
    apply hw
    convert Finset.mem_coe.mpr hmem using 1
    ext x
    change algebraMap (𝓞 K) (𝓞 K) x ∈ w.asIdeal ↔ x ∈ w.asIdeal
    have hmap : ∀ a : 𝓞 K, algebraMap (𝓞 K) (𝓞 K) a = a := fun a ↦
      Subtype.ext (by simp)
    rw [hmap]
  rw [ideleFiniteCoord_toIdele_of_notMem S g hw', Units.val_one, map_one]

/-- The continuous projection from the `S`-ideles `sIdeles K S` to `SIdelesGroup K S`, keeping
the infinite component and the finite coordinates at places in `S`. -/
def proj (S : Finset (HeightOneSpectrum (𝓞 K))) :
    sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) →ₜ* SIdelesGroup K S where
  toFun x :=
    (Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) x.1,
      fun v : S ↦ v.1.ideleFiniteCoord x.1)
  map_one' := Prod.ext (map_one _) (funext fun _ ↦ map_one _)
  map_mul' x y := Prod.ext (map_mul _ _ _) (funext fun _ ↦ map_mul _ _ _)
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · refine Units.continuous_iff.mpr ⟨?_, ?_⟩
      · exact continuous_fst.comp (Units.continuous_val.comp continuous_subtype_val)
      · have hinv : (fun x : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) ↦
            (((Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K))
              x.1)⁻¹ : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K)) =
            fun x ↦ ((x.1⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K).1 := by
          funext x
          rw [← map_inv]
          rfl
        rw [hinv]
        exact continuous_fst.comp (Units.continuous_coe_inv.comp continuous_subtype_val)
    · refine continuous_pi fun v ↦ ?_
      have hcoord : (fun x : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))) ↦
          v.1.ideleFiniteCoord x.1) =
          fun x ↦ (IdeleGroup.localUnitsEquiv (𝓞 K) K x.1).2 v.1 := by
        funext x
        exact (IdeleGroup.localUnitsEquiv_apply_snd x.1 v.1).symm
      rw [hcoord]
      exact (RestrictedProduct.continuous_eval v.1).comp
        (continuous_snd.comp ((IdeleGroup.localUnitsEquiv (𝓞 K) K).continuous.comp
          continuous_subtype_val))

/-- The infinite component of `proj S x` is the infinite component of the idele `x`. -/
@[simp]
theorem proj_fst (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :
    (proj S x).1 =
      Units.map (MonoidHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing (𝓞 K) K)) x.1 := by
  rfl

/-- The coordinate of `proj S x` at a place `v ∈ S` is `v.1.ideleFiniteCoord x.1`. -/
@[simp]
theorem proj_snd (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) (v : S) :
    (proj S x).2 v = v.1.ideleFiniteCoord x.1 := by
  rfl

/-- Applying `proj S` to the image of `g` under `toIdele S` recovers `g`. -/
@[simp]
theorem proj_toIdele (S : Finset (HeightOneSpectrum (𝓞 K))) (g : SIdelesGroup K S) :
    proj S ⟨toIdele S g, toIdele_mem_sIdeles S g⟩ = g := by
  refine Prod.ext ?_ (funext fun v ↦ ideleFiniteCoord_toIdele_of_mem S g v.2)
  refine Units.ext (funext fun w ↦ ?_)
  have h := congrArg Units.val (ideleInfiniteCoord_toIdele S g w)
  rw [InfinitePlace.coe_ideleInfiniteCoord] at h
  simpa [proj] using h

/-- The projection `proj S : sIdeles K S →ₜ* SIdelesGroup K S` is surjective. -/
theorem proj_surjective (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Surjective (proj S) :=
  fun g ↦ ⟨⟨toIdele S g, toIdele_mem_sIdeles S g⟩, proj_toIdele S g⟩

/-- The norm homomorphism `SIdelesGroup K S →ₜ* ℝ≥0ˣ`, obtained by restricting the idele norm
along `toIdele S`. -/
def norm (S : Finset (HeightOneSpectrum (𝓞 K))) : SIdelesGroup K S →ₜ* ℝ≥0ˣ :=
  ⟨ideleNorm.comp (toIdele S).toMonoidHom, continuous_ideleNorm.comp (toIdele S).continuous⟩

/-- The norm of `g : SIdelesGroup K S` is the idele norm of `toIdele S g`. -/
@[simp]
theorem coe_norm_apply (S : Finset (HeightOneSpectrum (𝓞 K))) (g : SIdelesGroup K S) :
    ((norm S g : ℝ≥0) : ℝ) = ((ideleNorm (toIdele S g) : ℝ≥0) : ℝ) := by
  simp [norm]

end SIdelesGroup

variable (K) in
/-- The subgroup of `S`-ideles whose infinite component and all coordinates at places in `S`
are `1`, i.e., the kernel of `SIdelesGroup.proj S`. -/
def outsideSUnits (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Subgroup (sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :=
  (SIdelesGroup.proj S).ker

/-- Membership in `outsideSUnits K S` is equivalent to lying in the kernel of
`SIdelesGroup.proj S`. -/
@[simp]
theorem mem_outsideSUnits_iff (S : Finset (HeightOneSpectrum (𝓞 K)))
    (x : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :
    x ∈ outsideSUnits K S ↔ SIdelesGroup.proj S x = 1 :=
  Iff.rfl

namespace HeckeCharacter

/-- The continuous character on `SIdelesGroup K S` obtained by pulling back a Hecke
quasi-character `c` along `SIdelesGroup.toIdele S` and the quotient to the idele class group. -/
def sComponent (c : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SIdelesGroup K S →ₜ* ℂˣ :=
  c.comp ((Subgroup.quotientMkContinuousMonoidHom _).comp (SIdelesGroup.toIdele S))

/-- When `c` is unramified outside `S`, `c.sComponent S` composed with `SIdelesGroup.proj S`
agrees with `c` on every `S`-idele. -/
theorem sComponent_proj_eq (c : HeckeCharacter K) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : c.ramifiedPlaces ⊆ S) (x : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K)))) :
    c.sComponent S (SIdelesGroup.proj S x) =
      c (QuotientGroup.mk (x : NumberField.IdeleGroup (𝓞 K) K)) := by
  let y : IdeleGroup (𝓞 K) K := SIdelesGroup.toIdele S (SIdelesGroup.proj S x)
  let z : IdeleGroup (𝓞 K) K := x.1 * y⁻¹
  have hz_inf (w : InfinitePlace K) : w.ideleInfiniteCoord z = 1 := by
    rw [map_mul, map_inv, SIdelesGroup.ideleInfiniteCoord_toIdele]
    have hEq : Units.map (Pi.evalMonoidHom (fun w : InfinitePlace K ↦ w.Completion) w)
        (SIdelesGroup.proj S x).1 = w.ideleInfiniteCoord x.1 :=
      Units.ext (by simp [SIdelesGroup.proj, InfinitePlace.coe_ideleInfiniteCoord])
    rw [hEq, mul_inv_cancel]
  have hz_fin (v : HeightOneSpectrum (𝓞 K)) :
      v.ideleFiniteCoord z ∈
        TauCeti.unitFiltration (v.adicCompletion K) (c.conductorExponent v) := by
    by_cases hv : v ∈ S
    · have h1 : v.ideleFiniteCoord z = 1 := by
        rw [map_mul, map_inv, SIdelesGroup.ideleFiniteCoord_toIdele_of_mem S _ hv]
        exact mul_inv_cancel _
      rw [h1]
      exact (TauCeti.unitFiltration (v.adicCompletion K) _).one_mem
    · have hcond0 : c.conductorExponent v = 0 := by
        by_contra hne
        exact hv (hS ((c.mem_ramifiedPlaces_iff v).mpr hne))
      have hz_eq : v.ideleFiniteCoord z = v.ideleFiniteCoord x.1 := by
        rw [map_mul, map_inv, SIdelesGroup.ideleFiniteCoord_toIdele_of_notMem S _ hv,
          inv_one, mul_one]
      have hval1 : Valued.v (v.ideleFiniteCoord x.1 : v.adicCompletion K) = 1 := by
        refine (mem_sIdeles_iff.mp x.2) v fun hmem ↦ hv ?_
        rw [← Finset.mem_coe]
        convert hmem using 1
        symm
        ext a
        change algebraMap (𝓞 K) (𝓞 K) a ∈ v.asIdeal ↔ a ∈ v.asIdeal
        have hmap : algebraMap (𝓞 K) (𝓞 K) a = a := Subtype.ext (by simp)
        rw [hmap]
      rw [hcond0, hz_eq, HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]
      refine ⟨hval1, ?_⟩
      simpa using (Valuation.map_sub Valued.v _ _).trans (max_le hval1.le (Valuation.map_one _).le)
  have hz_fin_eq : IdeleGroup.ofFiniteIdele (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K z) = z := by
    refine IdeleGroup.ext (fun w ↦ ?_) (fun v ↦ ?_)
    · rw [InfinitePlace.ideleInfiniteCoord_ofFiniteIdele, hz_inf w]
    · exact Units.ext <| by
        simp only [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele,
          IdeleGroup.coe_toFiniteIdele]
  have hcz : c (QuotientGroup.mk z) = 1 := by
    have h := c.finitePart_eq_one_of_forall_mem_unitFiltration z hz_fin
    rwa [hz_fin_eq] at h
  have hx_eq : x.1 = z * y := by simp [z]
  simp only [sComponent, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    Subgroup.quotientMkContinuousMonoidHom_apply]
  rw [show SIdelesGroup.toIdele S (SIdelesGroup.proj S x) = y from rfl,
    show (x : IdeleGroup (𝓞 K) K) = z * y from hx_eq, QuotientGroup.mk_mul, map_mul, hcz, one_mul]

/-- When `c` is unramified outside `S`, there is a unique continuous homomorphism
`ψ : SIdelesGroup K S →ₜ* ℂˣ` whose pullback along `SIdelesGroup.proj S` equals `c` on
`sIdeles K S`. -/
theorem existsUnique_sComponent_descent (c : HeckeCharacter K)
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : c.ramifiedPlaces ⊆ S) :
    ∃! ψ : SIdelesGroup K S →ₜ* ℂˣ, ∀ x : sIdeles K (S : Set (HeightOneSpectrum (𝓞 K))),
      ψ (SIdelesGroup.proj S x) = c (QuotientGroup.mk (x : NumberField.IdeleGroup (𝓞 K) K)) := by
  refine ⟨c.sComponent S, c.sComponent_proj_eq hS, fun ψ hψ ↦ ContinuousMonoidHom.ext fun g ↦ ?_⟩
  obtain ⟨x, rfl⟩ := SIdelesGroup.proj_surjective S g
  rw [hψ x, c.sComponent_proj_eq hS x]

/-- Explicit product formula for `c.sComponent S` into the infinite-idele factor and the finite
local components at places in `S`. -/
theorem sComponent_apply (c : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (g : SIdelesGroup K S) :
    c.sComponent S g =
      c (QuotientGroup.mk (NumberField.IdeleGroup.ofInfiniteIdele (𝓞 K) K g.1)) *
        ∏ v : S, c.finiteComponent v.1 (g.2 v) := by
  simp only [sComponent, SIdelesGroup.toIdele, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    Subgroup.quotientMkContinuousMonoidHom_apply, ContinuousMonoidHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  rw [QuotientGroup.mk_mul, map_mul, QuotientGroup.mk_prod, map_prod]
  simp only [finiteComponent_apply, IdeleClassGroup.ofAdicCompletion_apply]

/-- Twisting a Hecke quasi-character `χ` by `‖·‖ ^ s` multiplies its `S`-idele descent
`χ.sComponent S` by `SIdelesGroup.norm S ^ s`. -/
theorem coe_sComponent_mul_normPow (χ : HeckeCharacter K) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (s : ℂ) (g : SIdelesGroup K S) :
    ((χ * HeckeCharacter.normPow K s).sComponent S g : ℂ) =
      (χ.sComponent S g : ℂ) * (((SIdelesGroup.norm S g : ℝ≥0) : ℝ) : ℂ) ^ s := by
  simp only [sComponent, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    Subgroup.quotientMkContinuousMonoidHom_apply, ContinuousMonoidHom.mul_apply, Units.val_mul,
    HeckeCharacter.normPow_apply, ideleClassNorm_mk, SIdelesGroup.coe_norm_apply]

end HeckeCharacter

end TauCeti.GlobalNumberFields
