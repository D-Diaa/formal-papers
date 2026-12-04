module

public import PaperLib.NumberTheory.IdelicZeta.Sec3_1_1.ModulatedGroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.SpecialFunctions.Complex.CpowCharacter

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.Algebra.Group.ZPow
import TauCeti.Geometry.Lie.Exponential.Units.Complex
import TauCeti.Topology.Separation.TypeTags

/-!
# Classification of Quasi-Characters and the Canonical Abscissa

This module classifies continuous quasi-characters on the positive real line `ℝ≥0ˣ` and discrete
cyclic groups `γ^ℤ` (`1 < γ`), constructs the canonical norm character `IdelicZeta.normChar`,
and establishes the canonical abscissa homomorphism and unitary decomposition on any modulated
topological group `(G, m)`. All declarations in this module are proved under standard Lean axioms.

## Main declarations

* `IdelicZeta.nnrealUnitsCpow`, `IdelicZeta.nnrealUnitsCpowHom`,
  `IdelicZeta.existsUnique_eq_nnrealUnitsCpow`, `IdelicZeta.quasiCharacterNNRealUnitsEquiv`,
  `IdelicZeta.quasiCharacterNNRealUnitsHomeomorph`: topological and algebraic identification
  `QuasiCharacter ℝ≥0ˣ ≃ₜ* Multiplicative ℂ` and `QuasiCharacter ℝ≥0ˣ ≃ₜ ℂ`.
* `IdelicZeta.discreteTopology_zpowers`, `IdelicZeta.zpowersEquivInt`,
  `IdelicZeta.quasiCharacterZPowersEquiv`, `IdelicZeta.periodSubgroup`,
  `IdelicZeta.quotientPeriodSubgroupEquivUnits`, `IdelicZeta.quasiCharacterZPowersEquivQuotient`:
  identification
  `QuasiCharacter (Subgroup.zpowers γ) ≃ₜ* Multiplicative (ℂ ⧸ periodSubgroup hγ)`.
* `IdelicZeta.normChar`, `IdelicZeta.normCharHom`,
  `IdelicZeta.normChar_injective_of_isRealModulated`,
  `IdelicZeta.normChar_eq_normChar_iff_of_isDiscreteModulated`: the complex-power norm characters
  `g ↦ (m g) ^ s` and their kernel/periodicity characterization.
* `IdelicZeta.existsUnique_norm_apply_eq_rpow`, `IdelicZeta.abscissa`,
  `IdelicZeta.continuous_abscissa`, `IdelicZeta.abscissaHom`, `IdelicZeta.unitaryPart`,
  `IdelicZeta.unitaryPartDual`, `IdelicZeta.quasiCharacterEquivPontryaginDualProdReal`:
  the continuous surjective abscissa homomorphism `QuasiCharacter G →ₜ* Multiplicative ℝ` and
  canonical unitary-part decomposition `QuasiCharacter G ≃ₜ* PontryaginDual G × Multiplicative ℝ`.

## Source correspondence

* Companion blueprint `Abscissa`: `thm:idelic-zeta-abscissa-classification`,
  `def:idelic-zeta-abscissa-norm-char`, `prop:idelic-zeta-abscissa-norm-char`,
  `thm:idelic-zeta-abscissa`, and `thm:idelic-zeta-abscissa-unitary-splitting`.
* Literature: J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Academic Press
  (1967), Ch. XV, §4.4; D. Ramakrishnan and R. J. Valenza, *Fourier Analysis on Number Fields*,
  Springer (1999), Ch. 7, §7.3.
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace IdelicZeta

section NNRealUnitsClassification

private theorem coe_nnrealUnits_pos (t : ℝ≥0ˣ) : (0 : ℝ) < ((t : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr t.ne_zero.bot_lt

/-- The continuous quasi-character `t ↦ (t : ℂ) ^ s` on `ℝ≥0ˣ` for a complex exponent `s`. -/
def nnrealUnitsCpow (s : ℂ) : QuasiCharacter ℝ≥0ˣ :=
  (ContinuousMonoidHom.id ℝ≥0ˣ : ℝ≥0ˣ →* ℝ≥0ˣ).cpowCharacter continuous_id s

/-- Definitional characterization of `IdelicZeta.nnrealUnitsCpow`. -/
theorem nnrealUnitsCpow_def (s : ℂ) :
    nnrealUnitsCpow s =
      (ContinuousMonoidHom.id ℝ≥0ˣ : ℝ≥0ˣ →* ℝ≥0ˣ).cpowCharacter continuous_id s := by
  unfold nnrealUnitsCpow
  rfl

/-- Complex value of `IdelicZeta.nnrealUnitsCpow s` at `t : ℝ≥0ˣ`. -/
@[simp]
theorem coe_nnrealUnitsCpow_apply (s : ℂ) (t : ℝ≥0ˣ) :
    (nnrealUnitsCpow s t : ℂ) = (((t : ℝ≥0) : ℝ) : ℂ) ^ s := by
  rw [nnrealUnitsCpow_def]
  exact MonoidHom.coe_cpowCharacter_apply _ _ s t

/-- Norm of `IdelicZeta.nnrealUnitsCpow s t` equals `t ^ Re s`. -/
theorem norm_coe_nnrealUnitsCpow_apply (s : ℂ) (t : ℝ≥0ˣ) :
    ‖(nnrealUnitsCpow s t : ℂ)‖ = ((t : ℝ≥0) : ℝ) ^ s.re := by
  rw [nnrealUnitsCpow_def]
  exact MonoidHom.norm_coe_cpowCharacter_apply _ _ s t

/-- The exponent `0` yields the trivial quasi-character on `ℝ≥0ˣ`. -/
@[simp]
theorem nnrealUnitsCpow_zero : nnrealUnitsCpow 0 = 1 := by
  rw [nnrealUnitsCpow_def]
  exact MonoidHom.cpowCharacter_zero _ _

/-- Adding exponents multiplies the corresponding quasi-characters on `ℝ≥0ˣ`. -/
@[simp]
theorem nnrealUnitsCpow_add (s t : ℂ) :
    nnrealUnitsCpow (s + t) = nnrealUnitsCpow s * nnrealUnitsCpow t := by
  rw [nnrealUnitsCpow_def, nnrealUnitsCpow_def, nnrealUnitsCpow_def]
  exact MonoidHom.cpowCharacter_add _ _ s t

/-- Negating the exponent inverts the quasi-character on `ℝ≥0ˣ`. -/
@[simp]
theorem nnrealUnitsCpow_neg (s : ℂ) : nnrealUnitsCpow (-s) = (nnrealUnitsCpow s)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← nnrealUnitsCpow_add, neg_add_cancel, nnrealUnitsCpow_zero]

private theorem nnrealUnitsCpow_comp_equiv_symm (s : ℂ) :
    (nnrealUnitsCpow s).comp (nnrealUnitsEquivMultReal.symm : Multiplicative ℝ →ₜ* ℝ≥0ˣ) =
      TauCeti.expUnitHom s := by
  ext y
  rw [ContinuousMonoidHom.coe_comp, Function.comp_apply]
  change (nnrealUnitsCpow s (nnrealUnitsEquivMultReal.symm y) : ℂ) =
    (TauCeti.expUnitHom s y : ℂ)
  rw [coe_nnrealUnitsCpow_apply, coe_nnrealUnitsEquivMultReal_symm_apply]
  have hy : Multiplicative.ofAdd y.toAdd = y := ofAdd_toAdd y
  conv_rhs => rw [← hy, TauCeti.coe_expUnitHom_complex]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos y.toAdd).ne'),
    ← Complex.ofReal_log (Real.exp_pos y.toAdd).le, Real.log_exp]

/-- Injectivity of `s ↦ nnrealUnitsCpow s` on `ℂ`. -/
theorem nnrealUnitsCpow_injective : Function.Injective nnrealUnitsCpow := by
  intro s t hst
  apply TauCeti.expUnitHom_injective
  rw [← nnrealUnitsCpow_comp_equiv_symm s, ← nnrealUnitsCpow_comp_equiv_symm t, hst]

/-- Equality of `nnrealUnitsCpow` characters holds if and only if their exponents agree. -/
@[simp]
theorem nnrealUnitsCpow_eq_iff {s t : ℂ} : nnrealUnitsCpow s = nnrealUnitsCpow t ↔ s = t :=
  nnrealUnitsCpow_injective.eq_iff

/-- The continuous group homomorphism `Multiplicative ℂ →ₜ* QuasiCharacter ℝ≥0ˣ` sending
`Multiplicative.ofAdd s` to `t ↦ (t : ℂ) ^ s`. -/
def nnrealUnitsCpowHom : Multiplicative ℂ →ₜ* QuasiCharacter ℝ≥0ˣ where
  toFun s := nnrealUnitsCpow s.toAdd
  map_one' := by simp
  map_mul' s t := by simp [toAdd_mul]
  continuous_toFun := by
    refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
    have hval : Continuous fun p : Multiplicative ℂ × ℝ≥0ˣ ↦
        ((nnrealUnitsCpow p.1.toAdd p.2 : ℂˣ) : ℂ) := by
      have hsub : (fun p : Multiplicative ℂ × ℝ≥0ˣ ↦
          ((nnrealUnitsCpow p.1.toAdd p.2 : ℂˣ) : ℂ)) =
          fun p ↦ (((p.2 : ℝ≥0) : ℝ) : ℂ) ^ p.1.toAdd := by
        funext p
        exact coe_nnrealUnitsCpow_apply p.1.toAdd p.2
      rw [hsub]
      refine Continuous.cpow ?_ (continuous_toAdd.comp continuous_fst) fun p ↦ ?_
      · exact Complex.continuous_ofReal.comp
          (NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_snd))
      · exact Complex.ofReal_mem_slitPlane.mpr (coe_nnrealUnits_pos p.2)
    exact Units.isEmbedding_val₀.continuous_iff.mpr hval

/-- Evaluation of `IdelicZeta.nnrealUnitsCpowHom`. -/
@[simp]
theorem nnrealUnitsCpowHom_apply (s : Multiplicative ℂ) :
    nnrealUnitsCpowHom s = nnrealUnitsCpow s.toAdd := by
  unfold nnrealUnitsCpowHom
  rfl

/-- Every continuous quasi-character of `ℝ≥0ˣ` is `t ↦ (t : ℂ) ^ s` for a unique `s : ℂ`. -/
theorem existsUnique_eq_nnrealUnitsCpow (φ : QuasiCharacter ℝ≥0ˣ) :
    ∃! s : ℂ, φ = nnrealUnitsCpow s := by
  let ψ : Multiplicative ℝ →ₜ* ℂˣ :=
    φ.comp (nnrealUnitsEquivMultReal.symm : Multiplicative ℝ →ₜ* ℝ≥0ˣ)
  obtain ⟨s, hs, hs_uniq⟩ := TauCeti.existsUnique_eq_expUnitHom_complex ψ
  refine ⟨s, ?_, fun t ht ↦ ?_⟩
  · refine ContinuousMonoidHom.ext fun x ↦ ?_
    have hcomp : φ = ψ.comp (nnrealUnitsEquivMultReal : ℝ≥0ˣ →ₜ* Multiplicative ℝ) := by
      refine ContinuousMonoidHom.ext fun y ↦ ?_
      change φ y = φ (nnrealUnitsEquivMultReal.symm (nnrealUnitsEquivMultReal y))
      rw [ContinuousMulEquiv.symm_apply_apply]
    rw [hcomp, hs, ContinuousMonoidHom.coe_comp, Function.comp_apply,
      ← nnrealUnitsCpow_comp_equiv_symm s, ContinuousMonoidHom.coe_comp, Function.comp_apply]
    change nnrealUnitsCpow s (nnrealUnitsEquivMultReal.symm (nnrealUnitsEquivMultReal x)) = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  · refine hs_uniq t ?_
    change ψ = TauCeti.expUnitHom t
    rw [← nnrealUnitsCpow_comp_equiv_symm t, ← ht]

private noncomputable def nnrealUnitsParam (φ : QuasiCharacter ℝ≥0ˣ) : ℂ :=
  (existsUnique_eq_nnrealUnitsCpow φ).exists.choose

private theorem nnrealUnitsCpow_param (φ : QuasiCharacter ℝ≥0ˣ) :
    φ = nnrealUnitsCpow (nnrealUnitsParam φ) :=
  (existsUnique_eq_nnrealUnitsCpow φ).exists.choose_spec

private theorem nnrealUnitsParam_eq_of_eq {φ : QuasiCharacter ℝ≥0ˣ} {s : ℂ}
    (h : φ = nnrealUnitsCpow s) : nnrealUnitsParam φ = s :=
  nnrealUnitsCpow_injective ((nnrealUnitsCpow_param φ).symm.trans h)

private theorem exp_param_eq_apply (φ : QuasiCharacter ℝ≥0ˣ) (u : ℝ) :
    Complex.exp ((u : ℂ) * nnrealUnitsParam φ) =
      (φ (nnrealUnitsHomeomorphReal.symm u) : ℂ) := by
  conv_rhs => rw [nnrealUnitsCpow_param φ]
  rw [coe_nnrealUnitsCpow_apply, coe_nnrealUnitsHomeomorphReal_symm_apply,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]

private theorem abs_im_lt_pi_of_norm_exp_sub_one_lt {s : ℂ}
    (h : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖Complex.exp ((u : ℂ) * s) - 1‖ < 1) :
    |s.im| < Real.pi := by
  by_contra hpi
  rw [not_lt] at hpi
  have him_pos : 0 < |s.im| := lt_of_lt_of_le Real.pi_pos hpi
  let u₀ : ℝ := Real.pi / |s.im|
  have hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg Real.pi_pos.le him_pos.le,
    (div_le_one him_pos).mpr hpi⟩
  have hlt := h u₀ hu₀
  have him_ne : s.im ≠ 0 := abs_pos.mp him_pos
  have hexp : Complex.exp ((u₀ : ℂ) * s) = -((Real.exp (u₀ * s.re) : ℝ) : ℂ) := by
    have hdecomp : (u₀ : ℂ) * s = (u₀ * s.re : ℝ) + (u₀ * s.im : ℝ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hdecomp, Complex.exp_add, Complex.ofReal_exp]
    have him_eq : Complex.exp ((u₀ * s.im : ℝ) * Complex.I) = -1 := by
      rcases lt_or_gt_of_ne him_ne with hneg | hpos
      · have hu_im : u₀ * s.im = -Real.pi := by
          simp only [u₀, abs_of_neg hneg]
          field_simp [hneg.ne]
        rw [hu_im, Complex.ofReal_neg, neg_mul, Complex.exp_neg_pi_mul_I]
      · have hu_im : u₀ * s.im = Real.pi := by
          simp only [u₀, abs_of_pos hpos]
          field_simp [hpos.ne']
        rw [hu_im, Complex.exp_pi_mul_I]
    rw [him_eq, mul_neg_one]
  rw [hexp] at hlt
  have hnorm : ‖-((Real.exp (u₀ * s.re) : ℝ) : ℂ) - 1‖ = Real.exp (u₀ * s.re) + 1 := by
    have heq : -((Real.exp (u₀ * s.re) : ℝ) : ℂ) - 1 =
        -((Real.exp (u₀ * s.re) + 1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hnorm] at hlt
  linarith [Real.exp_pos (u₀ * s.re)]

private theorem continuousAt_nnrealUnitsParam_one :
    ContinuousAt nnrealUnitsParam (1 : QuasiCharacter ℝ≥0ˣ) := by
  let x₁ : ℝ≥0ˣ := nnrealUnitsHomeomorphReal.symm 1
  let logEval : QuasiCharacter ℝ≥0ˣ → ℂ := fun φ ↦ Complex.log (φ x₁ : ℂ)
  have hcont_eval : ContinuousAt logEval 1 := by
    have hx₁ : ((1 : QuasiCharacter ℝ≥0ˣ) x₁ : ℂ) ∈ Complex.slitPlane := by
      simp [Complex.one_mem_slitPlane]
    exact ContinuousAt.clog
      (Units.continuous_val.comp (continuous_eval_const x₁)).continuousAt hx₁
  have hK₀ : IsCompact (nnrealUnitsHomeomorphReal.symm '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image nnrealUnitsHomeomorphReal.symm.continuous
  let U : Set ℂˣ := {u : ℂˣ | ‖(u : ℂ) - 1‖ < 1}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_norm.comp (Units.continuous_val.sub continuous_const)) continuous_const
  have hmaps : Set.MapsTo ((1 : QuasiCharacter ℝ≥0ˣ) : ℝ≥0ˣ → ℂˣ)
      (nnrealUnitsHomeomorphReal.symm '' Set.Icc (0 : ℝ) 1) U := by
    intro _ _
    simp [U]
  have htend : Filter.Tendsto
      (ContinuousMonoidHom.toContinuousMap : QuasiCharacter ℝ≥0ˣ → C(ℝ≥0ˣ, ℂˣ))
      (nhds 1) (nhds 1) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap ℝ≥0ˣ ℂˣ).continuous.tendsto 1
  have hnear := (ContinuousMap.tendsto_nhds_compactOpen.mp htend) _ hK₀ U hU_open hmaps
  refine hcont_eval.congr ?_
  filter_upwards [hnear] with φ hφ
  have hbound : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖Complex.exp ((u : ℂ) * nnrealUnitsParam φ) - 1‖ < 1 := by
    intro u hu
    rw [exp_param_eq_apply]
    exact hφ ⟨u, hu, rfl⟩
  have him : |(nnrealUnitsParam φ).im| < Real.pi := abs_im_lt_pi_of_norm_exp_sub_one_lt hbound
  have hlog : Complex.log (Complex.exp (nnrealUnitsParam φ)) = nnrealUnitsParam φ := by
    have h_abs := abs_lt.mp him
    exact Complex.log_exp h_abs.1 h_abs.2.le
  rw [← one_mul (nnrealUnitsParam φ), ← Complex.ofReal_one, exp_param_eq_apply φ 1,
    Complex.ofReal_one, one_mul] at hlog
  exact hlog

/-- Topological group isomorphism `QuasiCharacter ℝ≥0ˣ ≃ₜ* Multiplicative ℂ`, matching
`nnrealUnitsCpow s` with `Multiplicative.ofAdd s`. -/
def quasiCharacterNNRealUnitsEquiv : QuasiCharacter ℝ≥0ˣ ≃ₜ* Multiplicative ℂ :=
  let e : QuasiCharacter ℝ≥0ˣ ≃* Multiplicative ℂ :=
    { toFun := fun φ ↦ Multiplicative.ofAdd (nnrealUnitsParam φ)
      invFun := nnrealUnitsCpowHom
      left_inv := fun φ ↦ by
        change nnrealUnitsCpow (nnrealUnitsParam φ) = φ
        exact (nnrealUnitsCpow_param φ).symm
      right_inv := fun s ↦ by
        apply Multiplicative.toAdd.injective
        change nnrealUnitsParam (nnrealUnitsCpow s.toAdd) = s.toAdd
        exact nnrealUnitsParam_eq_of_eq rfl
      map_mul' := fun φ ψ ↦ by
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
        refine nnrealUnitsParam_eq_of_eq ?_
        rw [nnrealUnitsCpow_add, ← nnrealUnitsCpow_param φ, ← nnrealUnitsCpow_param ψ] }
  { toMulEquiv := e
    continuous_toFun := continuous_of_continuousAt_one e
      (continuous_ofAdd.continuousAt.comp continuousAt_nnrealUnitsParam_one)
    continuous_invFun := nnrealUnitsCpowHom.continuous }

/-- Inverse evaluation of `IdelicZeta.quasiCharacterNNRealUnitsEquiv`. -/
@[simp]
theorem quasiCharacterNNRealUnitsEquiv_symm_apply (s : Multiplicative ℂ) :
    quasiCharacterNNRealUnitsEquiv.symm s = nnrealUnitsCpow s.toAdd := by
  unfold quasiCharacterNNRealUnitsEquiv
  rfl

/-- Forward evaluation of `IdelicZeta.quasiCharacterNNRealUnitsEquiv` on `nnrealUnitsCpow s`. -/
@[simp]
theorem quasiCharacterNNRealUnitsEquiv_nnrealUnitsCpow (s : ℂ) :
    quasiCharacterNNRealUnitsEquiv (nnrealUnitsCpow s) = Multiplicative.ofAdd s := by
  apply Multiplicative.toAdd.injective
  unfold quasiCharacterNNRealUnitsEquiv
  exact nnrealUnitsParam_eq_of_eq rfl

/-- Homeomorphism `QuasiCharacter ℝ≥0ˣ ≃ₜ ℂ` identifying `nnrealUnitsCpow s` with `s : ℂ`. -/
def quasiCharacterNNRealUnitsHomeomorph : QuasiCharacter ℝ≥0ˣ ≃ₜ ℂ :=
  quasiCharacterNNRealUnitsEquiv.toHomeomorph.trans Homeomorph.ofAdd.symm

/-- Inverse evaluation of `IdelicZeta.quasiCharacterNNRealUnitsHomeomorph`. -/
@[simp]
theorem quasiCharacterNNRealUnitsHomeomorph_symm_apply (s : ℂ) :
    quasiCharacterNNRealUnitsHomeomorph.symm s = nnrealUnitsCpow s := by
  unfold quasiCharacterNNRealUnitsHomeomorph
  change quasiCharacterNNRealUnitsEquiv.symm (Multiplicative.ofAdd s) = nnrealUnitsCpow s
  simp

/-- Applying `nnrealUnitsCpow` to `quasiCharacterNNRealUnitsHomeomorph φ` recovers `φ`. -/
@[simp]
theorem apply_quasiCharacterNNRealUnitsHomeomorph (φ : QuasiCharacter ℝ≥0ˣ) :
    nnrealUnitsCpow (quasiCharacterNNRealUnitsHomeomorph φ) = φ := by
  rw [← quasiCharacterNNRealUnitsHomeomorph_symm_apply,
    Homeomorph.symm_apply_apply]

/-- Forward evaluation of `IdelicZeta.quasiCharacterNNRealUnitsHomeomorph` on
`nnrealUnitsCpow s`. -/
@[simp]
theorem quasiCharacterNNRealUnitsHomeomorph_nnrealUnitsCpow (s : ℂ) :
    quasiCharacterNNRealUnitsHomeomorph (nnrealUnitsCpow s) = s := by
  unfold quasiCharacterNNRealUnitsHomeomorph
  simp

/-- `IdelicZeta.quasiCharacterNNRealUnitsHomeomorph` carries multiplication to addition. -/
@[simp]
theorem quasiCharacterNNRealUnitsHomeomorph_mul (φ ψ : QuasiCharacter ℝ≥0ˣ) :
    quasiCharacterNNRealUnitsHomeomorph (φ * ψ) =
      quasiCharacterNNRealUnitsHomeomorph φ + quasiCharacterNNRealUnitsHomeomorph ψ := by
  unfold quasiCharacterNNRealUnitsHomeomorph
  simp

/-- `IdelicZeta.quasiCharacterNNRealUnitsHomeomorph` carries `1` to `0`. -/
@[simp]
theorem quasiCharacterNNRealUnitsHomeomorph_one :
    quasiCharacterNNRealUnitsHomeomorph 1 = 0 := by
  unfold quasiCharacterNNRealUnitsHomeomorph
  simp

/-- `IdelicZeta.quasiCharacterNNRealUnitsHomeomorph` carries `φ⁻¹` to
`-quasiCharacterNNRealUnitsHomeomorph φ`. -/
@[simp]
theorem quasiCharacterNNRealUnitsHomeomorph_inv (φ : QuasiCharacter ℝ≥0ˣ) :
    quasiCharacterNNRealUnitsHomeomorph φ⁻¹ = -quasiCharacterNNRealUnitsHomeomorph φ := by
  unfold quasiCharacterNNRealUnitsHomeomorph
  simp

end NNRealUnitsClassification

section ZPowersClassification

private lemma zpow_inj_of_one_lt {γ : ℝ≥0ˣ} (hγ : 1 < γ) {a b : ℤ}
    (h : γ ^ a = γ ^ b) : a = b := by
  have hlog : (a : ℝ) * nnrealUnitsHomeomorphReal γ = (b : ℝ) * nnrealUnitsHomeomorphReal γ := by
    simpa [nnrealUnitsHomeomorphReal_zpow] using congrArg nnrealUnitsHomeomorphReal h
  have hpos : 0 < nnrealUnitsHomeomorphReal γ := nnrealUnitsHomeomorphReal_pos_iff.mpr hγ
  exact Int.cast_injective (mul_right_cancel₀ hpos.ne' hlog)

/-- For `1 < γ` in `ℝ≥0ˣ`, the cyclic subgroup `Subgroup.zpowers γ` has the discrete topology. -/
theorem discreteTopology_zpowers {γ : ℝ≥0ˣ} (hγ : 1 < γ) :
    DiscreteTopology (Subgroup.zpowers γ) := by
  rw [discreteTopology_iff_isOpen_singleton_one]
  let toReal : ℝ≥0ˣ → ℝ := fun x ↦ ((x : ℝ≥0) : ℝ)
  have hcont : Continuous fun x : Subgroup.zpowers γ ↦ toReal x.1 :=
    (NNReal.continuous_coe.comp Units.continuous_val).comp continuous_subtype_val
  have hopen : IsOpen ((fun x : Subgroup.zpowers γ ↦ toReal x.1) ⁻¹'
      Set.Ioo (toReal γ⁻¹) (toReal γ)) :=
    isOpen_Ioo.preimage hcont
  have heq : (fun x : Subgroup.zpowers γ ↦ toReal x.1) ⁻¹' Set.Ioo (toReal γ⁻¹) (toReal γ) =
      {1} := by
    ext ⟨y, hy⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
    simp only [Set.mem_preimage, Set.mem_Ioo, Set.mem_singleton_iff, Subtype.ext_iff,
      OneMemClass.coe_one]
    have hlt_iff : ∀ u v : ℝ≥0ˣ, toReal u < toReal v ↔ u < v := fun _ _ ↦ Iff.rfl
    rw [hlt_iff γ⁻¹ y, hlt_iff y γ]
    constructor
    · rintro ⟨hk1, hk2⟩
      have h1 := nnrealUnitsHomeomorphReal_lt_iff.mpr hk1
      have h2 := nnrealUnitsHomeomorphReal_lt_iff.mpr hk2
      rw [← hk, nnrealUnitsHomeomorphReal_inv, nnrealUnitsHomeomorphReal_zpow] at h1
      rw [← hk, nnrealUnitsHomeomorphReal_zpow] at h2
      have hγ_pos : 0 < nnrealUnitsHomeomorphReal γ := nnrealUnitsHomeomorphReal_pos_iff.mpr hγ
      have hk_gt : (-1 : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_right (by simpa using h1) hγ_pos.le
      have hk_lt : (k : ℝ) < (1 : ℝ) := lt_of_mul_lt_mul_right (by simpa using h2) hγ_pos.le
      have hk0 : k = 0 := by
        have hki1 : (-1 : ℤ) < k := (Int.cast_lt (R := ℝ)).mp (by simpa using hk_gt)
        have hki2 : k < (1 : ℤ) := (Int.cast_lt (R := ℝ)).mp (by simpa using hk_lt)
        omega
      rw [← hk, hk0, zpow_zero]
    · intro hy1
      subst hy1
      refine ⟨?_, hγ⟩
      change toReal γ⁻¹ < toReal 1
      simp only [toReal, Units.val_inv_eq_inv_val, NNReal.coe_inv, Units.val_one, NNReal.coe_one]
      exact inv_lt_one_of_one_lt₀ (NNReal.coe_lt_coe.mpr hγ)
  rwa [heq] at hopen

/-- Topological group isomorphism `Subgroup.zpowers γ ≃ₜ* Multiplicative ℤ` for `1 < γ`. -/
def zpowersEquivInt {γ : ℝ≥0ˣ} (hγ : 1 < γ) : Subgroup.zpowers γ ≃ₜ* Multiplicative ℤ :=
  let _ := discreteTopology_zpowers hγ
  let invHom : Multiplicative ℤ →* Subgroup.zpowers γ :=
    { toFun := fun n ↦ ⟨γ ^ n.toAdd, Subgroup.mem_zpowers_iff.mpr ⟨n.toAdd, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp [zpow_add]) }
  have hbij : Function.Bijective invHom := by
    constructor
    · intro a b hab
      apply Multiplicative.toAdd.injective
      exact zpow_inj_of_one_lt hγ (congrArg Subtype.val hab)
    · rintro ⟨x, hx⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact ⟨Multiplicative.ofAdd k, Subtype.ext hk⟩
  let iso : Subgroup.zpowers γ ≃* Multiplicative ℤ := (MulEquiv.ofBijective invHom hbij).symm
  { toMulEquiv := iso
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

/-- Coercion of `(zpowersEquivInt hγ).symm n` to `ℝ≥0ˣ` equals `γ ^ n.toAdd`. -/
@[simp]
theorem coe_zpowersEquivInt_symm_apply {γ : ℝ≥0ˣ} (hγ : 1 < γ) (n : Multiplicative ℤ) :
    ((zpowersEquivInt hγ).symm n : ℝ≥0ˣ) = γ ^ n.toAdd := by
  unfold zpowersEquivInt
  rfl

/-- `IdelicZeta.zpowersEquivInt hγ` maps the generator `γ` to `Multiplicative.ofAdd 1`. -/
@[simp]
theorem zpowersEquivInt_gen {γ : ℝ≥0ˣ} (hγ : 1 < γ) :
    zpowersEquivInt hγ ⟨γ, Subgroup.mem_zpowers γ⟩ = Multiplicative.ofAdd 1 := by
  apply (zpowersEquivInt hγ).symm.injective
  ext1
  simp

/-- `IdelicZeta.zpowersEquivInt hγ` maps `γ ^ k` to `Multiplicative.ofAdd k`. -/
@[simp]
theorem zpowersEquivInt_zpow {γ : ℝ≥0ˣ} (hγ : 1 < γ) (k : ℤ) :
    zpowersEquivInt hγ ⟨γ ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩ =
      Multiplicative.ofAdd k := by
  apply (zpowersEquivInt hγ).symm.injective
  ext1
  simp

/-- Evaluation at the generator `γ` identifies `QuasiCharacter (Subgroup.zpowers γ)` with `ℂˣ`. -/
def quasiCharacterZPowersEquiv {γ : ℝ≥0ˣ} (hγ : 1 < γ) :
    QuasiCharacter (Subgroup.zpowers γ) ≃ₜ* ℂˣ :=
  let _ := discreteTopology_zpowers hγ
  let gen : Subgroup.zpowers γ := ⟨γ, Subgroup.mem_zpowers γ⟩
  let toFunHom : QuasiCharacter (Subgroup.zpowers γ) →* ℂˣ :=
    { toFun := fun φ ↦ φ gen
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let invFunMap : ℂˣ → QuasiCharacter (Subgroup.zpowers γ) := fun z ↦
    { toMonoidHom := (zpowersHom ℂˣ z).comp (zpowersEquivInt hγ).toMulEquiv.toMonoidHom
      continuous_toFun := continuous_of_discreteTopology }
  { toFun := toFunHom
    invFun := invFunMap
    left_inv := fun φ ↦ by
      refine ContinuousMonoidHom.ext fun x ↦ ?_
      have hx : x = gen ^ (zpowersEquivInt hγ x).toAdd := by
        apply Subtype.ext
        have hcoe := coe_zpowersEquivInt_symm_apply hγ (zpowersEquivInt hγ x)
        rw [ContinuousMulEquiv.symm_apply_apply] at hcoe
        simpa [gen] using hcoe
      calc invFunMap (toFunHom φ) x = φ gen ^ (zpowersEquivInt hγ x).toAdd := rfl
        _ = φ (gen ^ (zpowersEquivInt hγ x).toAdd) := (map_zpow φ gen _).symm
        _ = φ x := by rw [← hx]
    right_inv := fun z ↦ by
      change zpowersHom ℂˣ z (zpowersEquivInt hγ gen) = z
      simp [gen]
    map_mul' := toFunHom.map_mul'
    continuous_toFun :=
      continuous_eval_const (F := QuasiCharacter (Subgroup.zpowers γ)) gen
    continuous_invFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _ <|
      continuous_prod_of_discrete_right.mpr fun x ↦
        continuous_zpow (zpowersEquivInt hγ x).toAdd }

/-- Forward evaluation of `IdelicZeta.quasiCharacterZPowersEquiv`. -/
@[simp]
theorem quasiCharacterZPowersEquiv_apply {γ : ℝ≥0ˣ} (hγ : 1 < γ)
    (φ : QuasiCharacter (Subgroup.zpowers γ)) :
    quasiCharacterZPowersEquiv hγ φ = φ ⟨γ, Subgroup.mem_zpowers γ⟩ := by
  unfold quasiCharacterZPowersEquiv
  rfl

/-- Inverse evaluation of `IdelicZeta.quasiCharacterZPowersEquiv`. -/
@[simp]
theorem quasiCharacterZPowersEquiv_symm_apply_apply {γ : ℝ≥0ˣ} (hγ : 1 < γ)
    (z : ℂˣ) (x : Subgroup.zpowers γ) :
    (quasiCharacterZPowersEquiv hγ).symm z x = z ^ (zpowersEquivInt hγ x).toAdd := by
  unfold quasiCharacterZPowersEquiv
  rfl

/-- The period lattice `(2πi / log γ)ℤ ⊆ ℂ` for the exponential parameterization of characters of
`γ^ℤ` when `1 < γ`. -/
def periodSubgroup {γ : ℝ≥0ˣ} (_hγ : 1 < γ) : AddSubgroup ℂ :=
  AddSubgroup.zmultiples ((2 * Real.pi * Complex.I) / (Real.log ((γ : ℝ≥0) : ℝ) : ℂ))

/-- Definitional characterization of `IdelicZeta.periodSubgroup`. -/
theorem periodSubgroup_def {γ : ℝ≥0ˣ} (hγ : 1 < γ) :
    periodSubgroup hγ =
      AddSubgroup.zmultiples ((2 * Real.pi * Complex.I) / (Real.log ((γ : ℝ≥0) : ℝ) : ℂ)) := by
  unfold periodSubgroup
  rfl

/-- Membership in `IdelicZeta.periodSubgroup`. -/
theorem mem_periodSubgroup_iff {γ : ℝ≥0ˣ} (hγ : 1 < γ) (z : ℂ) :
    z ∈ periodSubgroup hγ ↔
      ∃ n : ℤ, z = (n : ℂ) * ((2 * Real.pi * Complex.I) / (Real.log ((γ : ℝ≥0) : ℝ) : ℂ)) := by
  rw [periodSubgroup_def, AddSubgroup.mem_zmultiples_iff]
  simp [zsmul_eq_mul, eq_comm]

private def quotientMultiplicativeEquiv {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    (N : AddSubgroup A) :
    Multiplicative (A ⧸ N) ≃ₜ* (Multiplicative A ⧸ N.toSubgroup) :=
  let toAddHom : A →+ Additive (Multiplicative A ⧸ N.toSubgroup) :=
    { toFun := fun a ↦
        Additive.ofMul (QuotientGroup.mk' N.toSubgroup (Multiplicative.ofAdd a))
      map_zero' := rfl
      map_add' := fun a b ↦ by
        apply Additive.toMul.injective
        change QuotientGroup.mk' N.toSubgroup (Multiplicative.ofAdd (a + b)) =
          QuotientGroup.mk' N.toSubgroup (Multiplicative.ofAdd a) *
            QuotientGroup.mk' N.toSubgroup (Multiplicative.ofAdd b)
        rw [ofAdd_add, map_mul] }
  let toHom : Multiplicative (A ⧸ N) →* (Multiplicative A ⧸ N.toSubgroup) :=
    AddMonoidHom.toMultiplicativeLeft
      (QuotientAddGroup.lift N toAddHom fun a ha ↦ by
        apply Additive.toMul.injective
        change QuotientGroup.mk' N.toSubgroup (Multiplicative.ofAdd a) = 1
        exact (QuotientGroup.eq_one_iff _).mpr ha)
  let invBase : Multiplicative A →* Multiplicative (A ⧸ N) :=
    (QuotientAddGroup.mk' N).toMultiplicative
  let invHom : (Multiplicative A ⧸ N.toSubgroup) →* Multiplicative (A ⧸ N) :=
    QuotientGroup.lift N.toSubgroup invBase fun x hx ↦ by
      apply Multiplicative.toAdd.injective
      change (x.toAdd : A ⧸ N) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr hx
  { toFun := toHom
    invFun := invHom
    left_inv := fun x ↦ by
      obtain ⟨q, rfl⟩ := Multiplicative.ofAdd.surjective x
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective N q
      change invHom (toHom (Multiplicative.ofAdd (QuotientAddGroup.mk a))) = _
      rfl
    right_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup q
      change toHom (invHom (QuotientGroup.mk x)) = _
      rfl
    map_mul' := toHom.map_mul'
    continuous_toFun := by
      have hcomp : Continuous (toHom ∘ Multiplicative.ofAdd) := by
        refine (QuotientAddGroup.isQuotientMap_mk N).continuous_iff.mpr ?_
        have heq : (toHom ∘ Multiplicative.ofAdd) ∘ QuotientAddGroup.mk =
            QuotientGroup.mk ∘ Multiplicative.ofAdd := rfl
        rw [heq]
        exact QuotientGroup.continuous_mk.comp continuous_ofAdd
      exact hcomp.comp continuous_toAdd
    continuous_invFun :=
      (QuotientGroup.isQuotientMap_mk N.toSubgroup).continuous_iff.mpr
        (continuous_ofAdd.comp (QuotientAddGroup.continuous_mk.comp continuous_toAdd)) }

private theorem quotientMultiplicativeEquiv_ofAdd_mk {A : Type*} [AddCommGroup A]
    [TopologicalSpace A] (N : AddSubgroup A) (a : A) :
    quotientMultiplicativeEquiv N (Multiplicative.ofAdd (a : A ⧸ N)) =
      ((Multiplicative.ofAdd a : Multiplicative A) : Multiplicative A ⧸ N.toSubgroup) := by
  unfold quotientMultiplicativeEquiv
  rfl

private def periodExpHom {γ : ℝ≥0ˣ} : Multiplicative ℂ →ₜ* ℂˣ where
  toFun x := Units.mk0 (Complex.exp (x.toAdd * (Real.log ((γ : ℝ≥0) : ℝ) : ℂ)))
    (Complex.exp_ne_zero _)
  map_one' := Units.ext (by simp)
  map_mul' x y := Units.ext (by simp [toAdd_mul, add_mul, Complex.exp_add])
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    Complex.continuous_exp.comp (continuous_toAdd.mul continuous_const)

@[simp]
private theorem coe_periodExpHom_apply {γ : ℝ≥0ˣ} (x : Multiplicative ℂ) :
    (periodExpHom (γ := γ) x : ℂ) =
      Complex.exp (x.toAdd * (Real.log ((γ : ℝ≥0) : ℝ) : ℂ)) := by
  unfold periodExpHom
  rfl

/-- The complex exponential `s ↦ exp (s * log γ)` induces a topological group isomorphism
`Multiplicative (ℂ ⧸ periodSubgroup hγ) ≃ₜ* ℂˣ` whenever `1 < γ`. -/
def quotientPeriodSubgroupEquivUnits {γ : ℝ≥0ˣ} (hγ : 1 < γ) :
    Multiplicative (ℂ ⧸ periodSubgroup hγ) ≃ₜ* ℂˣ :=
  let ℓ : ℝ := Real.log ((γ : ℝ≥0) : ℝ)
  have hℓ_pos : 0 < ℓ := Real.log_pos (NNReal.coe_lt_coe.mpr hγ)
  have hℓc_ne : (ℓ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ_pos.ne'
  have hf_surj : Function.Surjective (periodExpHom (γ := γ)) := by
    intro z
    refine ⟨Multiplicative.ofAdd (Complex.log (z : ℂ) / (ℓ : ℂ)), Units.ext ?_⟩
    rw [coe_periodExpHom_apply, toAdd_ofAdd, div_mul_cancel₀ _ hℓc_ne, Complex.exp_log z.ne_zero]
  have hf_open : IsOpenMap (periodExpHom (γ := γ)) := by
    intro U hU
    have hU' : IsOpen (Multiplicative.toAdd '' U) := isOpenMap_toAdd U hU
    have hU'' : IsOpen ((Homeomorph.mulRight₀ (ℓ : ℂ) hℓc_ne) ''
        (Multiplicative.toAdd '' U)) :=
      (Homeomorph.mulRight₀ (ℓ : ℂ) hℓc_ne).isOpenMap _ hU'
    have hU''' : IsOpen (Complex.exp '' ((Homeomorph.mulRight₀ (ℓ : ℂ) hℓc_ne) ''
        (Multiplicative.toAdd '' U))) :=
      Complex.isOpenMap_exp _ hU''
    have him : periodExpHom (γ := γ) '' U = Units.val ⁻¹'
        (Complex.exp '' ((Homeomorph.mulRight₀ (ℓ : ℂ) hℓc_ne) ''
          (Multiplicative.toAdd '' U))) := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage, Homeomorph.coe_mulRight₀]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.toAdd * (ℓ : ℂ), ⟨x.toAdd, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hz⟩
        exact ⟨x, hx, Units.ext hz⟩
    rw [him]
    exact hU'''.preimage Units.continuous_val
  have hker : (periodSubgroup hγ).toSubgroup =
      (periodExpHom (γ := γ) : Multiplicative ℂ →* ℂˣ).ker := by
    ext x
    change x.toAdd ∈ periodSubgroup hγ ↔ periodExpHom (γ := γ) x = 1
    rw [mem_periodSubgroup_iff, Units.ext_iff, coe_periodExpHom_apply, Units.val_one,
      Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hn, mul_assoc, div_mul_cancel₀ _ hℓc_ne]
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      calc x.toAdd = (x.toAdd * (ℓ : ℂ)) / (ℓ : ℂ) := (mul_div_cancel_right₀ _ hℓc_ne).symm
        _ = ((n : ℂ) * (2 * Real.pi * Complex.I)) / (ℓ : ℂ) := by rw [hn]
        _ = (n : ℂ) * ((2 * Real.pi * Complex.I) / (ℓ : ℂ)) := mul_div_assoc _ _ _
  have hmap : (periodSubgroup hγ).toSubgroup.map
      (ContinuousMulEquiv.refl (Multiplicative ℂ)).toMulEquiv.toMonoidHom =
      (periodExpHom (γ := γ) : Multiplicative ℂ →* ℂˣ).ker := by
    ext x
    change x ∈ (periodSubgroup hγ).toSubgroup.map (MonoidHom.id _) ↔ _
    rw [Subgroup.map_id, hker]
  let qEquiv : Multiplicative (ℂ ⧸ periodSubgroup hγ) ≃ₜ*
      (Multiplicative ℂ ⧸ (periodExpHom (γ := γ) : Multiplicative ℂ →* ℂˣ).ker) :=
    (quotientMultiplicativeEquiv (periodSubgroup hγ)).trans
      ((ContinuousMulEquiv.refl (Multiplicative ℂ)).quotientCongr
        (periodSubgroup hγ).toSubgroup
        (periodExpHom (γ := γ) : Multiplicative ℂ →* ℂˣ).ker hmap)
  qEquiv.trans (ContinuousMulEquiv.quotientKerEquivOfSurjective
    (periodExpHom (γ := γ) : Multiplicative ℂ →* ℂˣ)
    (hf_open.isStrictMap (periodExpHom (γ := γ)).continuous) hf_surj)

/-- Complex value of `IdelicZeta.quotientPeriodSubgroupEquivUnits` on `[s]`. -/
@[simp]
theorem coe_quotientPeriodSubgroupEquivUnits_ofAdd_mk {γ : ℝ≥0ˣ} (hγ : 1 < γ) (s : ℂ) :
    (quotientPeriodSubgroupEquivUnits hγ
      (Multiplicative.ofAdd (s : ℂ ⧸ periodSubgroup hγ)) : ℂ) =
      Complex.exp (s * (Real.log ((γ : ℝ≥0) : ℝ) : ℂ)) := by
  have h :
      quotientPeriodSubgroupEquivUnits hγ
        (Multiplicative.ofAdd (s : ℂ ⧸ periodSubgroup hγ)) =
      periodExpHom (γ := γ) (Multiplicative.ofAdd s) := by
    unfold quotientPeriodSubgroupEquivUnits
    rw [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.trans_apply,
      quotientMultiplicativeEquiv_ofAdd_mk, ContinuousMulEquiv.quotientCongr_mk,
      ContinuousMulEquiv.refl_apply]
    exact ContinuousMulEquiv.quotientKerEquivOfSurjective_apply_mk _ _ _ (Multiplicative.ofAdd s)
  rw [h, coe_periodExpHom_apply, toAdd_ofAdd]

/-- Topological group isomorphism
`QuasiCharacter (Subgroup.zpowers γ) ≃ₜ* Multiplicative (ℂ ⧸ periodSubgroup hγ)` for `1 < γ`. -/
def quasiCharacterZPowersEquivQuotient {γ : ℝ≥0ˣ} (hγ : 1 < γ) :
    QuasiCharacter (Subgroup.zpowers γ) ≃ₜ* Multiplicative (ℂ ⧸ periodSubgroup hγ) :=
  (quasiCharacterZPowersEquiv hγ).trans (quotientPeriodSubgroupEquivUnits hγ).symm

/-- Inverse evaluation of `IdelicZeta.quasiCharacterZPowersEquivQuotient` on `[s]` agrees with the
complex-power character of `Subgroup.zpowers γ ↪ ℝ≥0ˣ`. -/
@[simp]
theorem quasiCharacterZPowersEquivQuotient_symm_ofAdd_mk {γ : ℝ≥0ˣ} (hγ : 1 < γ) (s : ℂ) :
    (quasiCharacterZPowersEquivQuotient hγ).symm
        (Multiplicative.ofAdd (s : ℂ ⧸ periodSubgroup hγ)) =
      (Subgroup.zpowers γ).subtype.cpowCharacter (continuous_subtype_val.congr fun _ ↦ rfl) s := by
  refine ContinuousMonoidHom.ext fun x ↦ Units.ext ?_
  unfold quasiCharacterZPowersEquivQuotient
  rw [ContinuousMulEquiv.symm_trans_apply]
  change ((quasiCharacterZPowersEquiv hγ).symm
    (quotientPeriodSubgroupEquivUnits hγ
      (Multiplicative.ofAdd (s : ℂ ⧸ periodSubgroup hγ))) x : ℂ) = _
  rw [quasiCharacterZPowersEquiv_symm_apply_apply, Units.val_zpow_eq_zpow_val,
    coe_quotientPeriodSubgroupEquivUnits_ofAdd_mk, ← Complex.exp_int_mul,
    MonoidHom.coe_cpowCharacter_apply]
  simp only [Subgroup.coe_subtype]
  set k : ℤ := (zpowersEquivInt hγ x).toAdd
  have hx : (x : ℝ≥0ˣ) = γ ^ k := by
    have hcoe := coe_zpowersEquivInt_symm_apply hγ (zpowersEquivInt hγ x)
    rwa [ContinuousMulEquiv.symm_apply_apply] at hcoe
  rw [hx]
  have hcoe_pow : (((γ ^ k : ℝ≥0ˣ) : ℝ≥0) : ℝ) = ((γ : ℝ≥0) : ℝ) ^ k := by
    simp [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow]
  rw [hcoe_pow, ← Real.rpow_intCast,
    Real.rpow_def_of_pos (coe_nnrealUnits_pos γ),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  congr 1
  push_cast
  ring

/-- Forward evaluation of `IdelicZeta.quasiCharacterZPowersEquivQuotient` on the complex-power
character of `Subgroup.zpowers γ`. -/
@[simp]
theorem quasiCharacterZPowersEquivQuotient_cpowCharacter {γ : ℝ≥0ˣ} (hγ : 1 < γ)
    (hf : Continuous ((Subgroup.zpowers γ).subtype : Subgroup.zpowers γ → ℝ≥0ˣ)) (s : ℂ) :
    quasiCharacterZPowersEquivQuotient hγ
      ((Subgroup.zpowers γ).subtype.cpowCharacter hf s) =
      Multiplicative.ofAdd (s : ℂ ⧸ periodSubgroup hγ) := by
  rw [← quasiCharacterZPowersEquivQuotient_symm_ofAdd_mk hγ s,
    ContinuousMulEquiv.apply_symm_apply]

/-- Explicit power formula for `IdelicZeta.quasiCharacterZPowersEquivQuotient.symm` on `γ ^ k`. -/
theorem coe_quasiCharacterZPowersEquivQuotient_symm_apply_zpow {γ : ℝ≥0ˣ} (hγ : 1 < γ)
    (s : ℂ) (k : ℤ) :
    ((quasiCharacterZPowersEquivQuotient hγ).symm
      (Multiplicative.ofAdd (s : ℂ ⧸ periodSubgroup hγ))
      ⟨γ ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩ : ℂ) =
      (((γ : ℝ≥0) : ℝ) : ℂ) ^ ((k : ℂ) * s) := by
  rw [quasiCharacterZPowersEquivQuotient_symm_ofAdd_mk, MonoidHom.coe_cpowCharacter_apply]
  simp only [Subgroup.coe_subtype]
  have hcoe_pow : (((γ ^ k : ℝ≥0ˣ) : ℝ≥0) : ℝ) = ((γ : ℝ≥0) : ℝ) ^ k := by
    simp [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow]
  rw [hcoe_pow, ← Real.rpow_intCast,
    Real.rpow_def_of_pos (coe_nnrealUnits_pos γ),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (coe_nnrealUnits_pos γ).ne'),
    ← Complex.ofReal_log (coe_nnrealUnits_pos γ).le]
  congr 1
  push_cast
  ring

end ZPowersClassification

section NormCharacter

section Monoid

variable {G : Type*} [Monoid G] [TopologicalSpace G]

/-- The canonical norm quasi-character `g ↦ (m g) ^ s` associated to `m : G →ₜ* ℝ≥0ˣ` and
`s : ℂ`. -/
def normChar (m : G →ₜ* ℝ≥0ˣ) (s : ℂ) : QuasiCharacter G :=
  (m : G →* ℝ≥0ˣ).cpowCharacter m.continuous s

/-- Definitional characterization of `IdelicZeta.normChar`. -/
theorem normChar_def (m : G →ₜ* ℝ≥0ˣ) (s : ℂ) :
    normChar m s = (m : G →* ℝ≥0ˣ).cpowCharacter m.continuous s := by
  unfold normChar
  rfl

/-- Evaluation of `IdelicZeta.normChar m s` factors through `IdelicZeta.nnrealUnitsCpow s`. -/
@[simp]
theorem normChar_apply (m : G →ₜ* ℝ≥0ˣ) (s : ℂ) (g : G) :
    normChar m s g = nnrealUnitsCpow s (m g) := by
  apply Units.ext
  rw [normChar_def, MonoidHom.coe_cpowCharacter_apply, coe_nnrealUnitsCpow_apply]
  rfl

/-- Complex value of `IdelicZeta.normChar m s` at `g : G`. -/
theorem coe_normChar_apply (m : G →ₜ* ℝ≥0ˣ) (s : ℂ) (g : G) :
    (normChar m s g : ℂ) = (((m g : ℝ≥0) : ℝ) : ℂ) ^ s := by
  rw [normChar_def]
  exact MonoidHom.coe_cpowCharacter_apply _ _ s g

/-- Absolute value of `IdelicZeta.normChar m s` at `g : G` is `(m g) ^ Re s`. -/
theorem norm_coe_normChar_apply (m : G →ₜ* ℝ≥0ˣ) (s : ℂ) (g : G) :
    ‖(normChar m s g : ℂ)‖ = ((m g : ℝ≥0) : ℝ) ^ s.re := by
  rw [normChar_def]
  exact MonoidHom.norm_coe_cpowCharacter_apply _ _ s g

/-- `IdelicZeta.normChar m 0` is the trivial quasi-character. -/
@[simp]
theorem normChar_zero (m : G →ₜ* ℝ≥0ˣ) : normChar m 0 = 1 := by
  rw [normChar_def]
  exact MonoidHom.cpowCharacter_zero _ _

/-- Adding complex exponents multiplies the corresponding norm characters. -/
@[simp]
theorem normChar_add (m : G →ₜ* ℝ≥0ˣ) (s t : ℂ) :
    normChar m (s + t) = normChar m s * normChar m t := by
  rw [normChar_def, normChar_def, normChar_def]
  exact MonoidHom.cpowCharacter_add _ _ s t

/-- Negating the complex exponent inverts the norm character. -/
@[simp]
theorem normChar_neg (m : G →ₜ* ℝ≥0ˣ) (s : ℂ) : normChar m (-s) = (normChar m s)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← normChar_add, neg_add_cancel, normChar_zero]

/-- Subtracting complex exponents divides the corresponding norm characters. -/
theorem normChar_sub (m : G →ₜ* ℝ≥0ˣ) (s t : ℂ) :
    normChar m (s - t) = normChar m s / normChar m t := by
  rw [sub_eq_add_neg, normChar_add, normChar_neg, div_eq_mul_inv]

/-- Complex value of `IdelicZeta.normChar m 1` at `g : G` recovers `(m g : ℂ)`. -/
theorem coe_normChar_one_apply (m : G →ₜ* ℝ≥0ˣ) (g : G) :
    (normChar m 1 g : ℂ) = (((m g : ℝ≥0) : ℝ) : ℂ) := by
  rw [coe_normChar_apply, Complex.cpow_one]

/-- Evaluation of `IdelicZeta.normChar m 1` at `g : G` equals `m g` embedded in `ℂˣ`. -/
theorem normChar_one_apply (m : G →ₜ* ℝ≥0ˣ) (g : G) :
    normChar m 1 g =
      Units.map (Complex.ofRealHom.comp NNReal.toRealHom).toMonoidHom (m g) := by
  apply Units.ext
  rw [coe_normChar_one_apply, Units.coe_map]
  rfl

/-- The continuous group homomorphism `Multiplicative ℂ →ₜ* QuasiCharacter G` sending
`Multiplicative.ofAdd s` to `normChar m s`. -/
def normCharHom (m : G →ₜ* ℝ≥0ˣ) : Multiplicative ℂ →ₜ* QuasiCharacter G where
  toFun s := normChar m s.toAdd
  map_one' := by simp
  map_mul' s t := by simp [toAdd_mul]
  continuous_toFun := by
    have hfun : (fun s : Multiplicative ℂ ↦ normChar m s.toAdd) =
        (ContinuousMonoidHom.compLeft ℂˣ m).comp nnrealUnitsCpowHom := by
      funext s
      refine ContinuousMonoidHom.ext fun g ↦ Units.ext ?_
      rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, ContinuousMonoidHom.compLeft]
      change (normChar m s.toAdd g : ℂ) = (nnrealUnitsCpowHom s (m g) : ℂ)
      rw [coe_normChar_apply, nnrealUnitsCpowHom_apply, coe_nnrealUnitsCpow_apply]
    rw [hfun]
    exact ((ContinuousMonoidHom.compLeft ℂˣ m).comp nnrealUnitsCpowHom).continuous

/-- Evaluation of `IdelicZeta.normCharHom m`. -/
@[simp]
theorem normCharHom_apply (m : G →ₜ* ℝ≥0ˣ) (s : Multiplicative ℂ) :
    normCharHom m s = normChar m s.toAdd := by
  unfold normCharHom
  rfl

end Monoid

section Group

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Every norm character `IdelicZeta.normChar m s` is trivial on `IdelicZeta.moduleKernel m`. -/
@[simp]
theorem normChar_comp_subgroupSubtype_moduleKernel (m : G →ₜ* ℝ≥0ˣ) (s : ℂ) :
    (normChar m s).comp (TauCeti.ContinuousMonoidHom.subgroupSubtype (moduleKernel m)) = 1 := by
  refine ContinuousMonoidHom.ext fun ⟨g, hg⟩ ↦ ?_
  rw [ContinuousMonoidHom.coe_comp, Function.comp_apply,
    TauCeti.ContinuousMonoidHom.subgroupSubtype_apply, normChar_apply,
    (mem_moduleKernel_iff m g).mp hg, map_one, ContinuousMonoidHom.coe_one, Pi.one_apply]

/-- Evaluating `IdelicZeta.normChar m s` on an element of `IdelicZeta.moduleKernel m` gives `1`. -/
theorem normChar_eq_one_of_mem_moduleKernel (m : G →ₜ* ℝ≥0ˣ) (s : ℂ) {g : G}
    (hg : g ∈ moduleKernel m) : normChar m s g = 1 := by
  have h := DFunLike.congr_fun (normChar_comp_subgroupSubtype_moduleKernel m s) ⟨g, hg⟩
  rw [ContinuousMonoidHom.coe_comp, Function.comp_apply,
    TauCeti.ContinuousMonoidHom.subgroupSubtype_apply, ContinuousMonoidHom.coe_one,
    Pi.one_apply] at h
  exact h

/-- In the `ℝ>0`-modulated case, `s ↦ normChar m s` is injective on `ℂ`. -/
theorem normChar_injective_of_isRealModulated {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m) :
    Function.Injective (normChar m) := by
  intro s t hst
  apply nnrealUnitsCpow_injective
  refine ContinuousMonoidHom.ext fun y ↦ ?_
  obtain ⟨g, rfl⟩ := hr.surjective y
  have hg := DFunLike.congr_fun hst g
  rwa [normChar_apply, normChar_apply] at hg

/-- In the `ℝ>0`-modulated case, `normChar m s = normChar m t ↔ s = t`. -/
theorem normChar_eq_normChar_iff_of_isRealModulated {m : G →ₜ* ℝ≥0ˣ} (hr : IsRealModulated m)
    {s t : ℂ} : normChar m s = normChar m t ↔ s = t :=
  (normChar_injective_of_isRealModulated hr).eq_iff

/-- In the discretely modulated case, `normChar m s = 1` iff `s` lies in the period lattice of
`discreteBase hd`. -/
theorem normChar_eq_one_iff_of_isDiscreteModulated {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) {s : ℂ} :
    normChar m s = 1 ↔ s ∈ periodSubgroup (one_lt_discreteBase hd) := by
  set γ := discreteBase hd
  have hγ_pos : 0 < ((γ : ℝ≥0) : ℝ) := coe_nnrealUnits_pos γ
  have hℓ_pos : 0 < Real.log ((γ : ℝ≥0) : ℝ) := log_coe_discreteBase_pos hd
  have hℓc_ne : (Real.log ((γ : ℝ≥0) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ_pos.ne'
  rw [mem_periodSubgroup_iff]
  constructor
  · intro hs
    have hmem : γ ∈ (m : G →* ℝ≥0ˣ).range := by
      rw [range_eq_zpowers_discreteBase hd]
      exact Subgroup.mem_zpowers γ
    obtain ⟨g₀, hg₀⟩ := hmem
    change m g₀ = γ at hg₀
    have hg₀' : (normChar m s g₀ : ℂ) = 1 := by
      simpa using congrArg (fun u : ℂˣ ↦ (u : ℂ)) (DFunLike.congr_fun hs g₀)
    rw [coe_normChar_apply, hg₀,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hγ_pos.ne'),
      ← Complex.ofReal_log hγ_pos.le, Complex.exp_eq_one_iff] at hg₀'
    obtain ⟨n, hn⟩ := hg₀'
    refine ⟨n, ?_⟩
    calc s = ((Real.log ((γ : ℝ≥0) : ℝ) : ℂ) * s) / (Real.log ((γ : ℝ≥0) : ℝ) : ℂ) :=
          (mul_div_cancel_left₀ s hℓc_ne).symm
      _ = ((n : ℂ) * (2 * Real.pi * Complex.I)) / (Real.log ((γ : ℝ≥0) : ℝ) : ℂ) := by rw [hn]
      _ = (n : ℂ) * ((2 * Real.pi * Complex.I) / (Real.log ((γ : ℝ≥0) : ℝ) : ℂ)) :=
          mul_div_assoc _ _ _
  · rintro ⟨n, rfl⟩
    refine ContinuousMonoidHom.ext fun g ↦ Units.ext ?_
    rw [coe_normChar_apply, ContinuousMonoidHom.coe_one, Pi.one_apply, Units.val_one]
    set k : ℤ := (discreteValuationHom hd g).toAdd
    have hmg : m g = γ ^ k := (discreteBase_zpow_discreteValuationHom hd g).symm
    have hcoe_pow : (((γ ^ k : ℝ≥0ˣ) : ℝ≥0) : ℝ) = ((γ : ℝ≥0) : ℝ) ^ k := by
      simp [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow]
    rw [hmg, hcoe_pow, ← Real.rpow_intCast, Real.rpow_def_of_pos hγ_pos,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
      ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    have hexp_arg : ((Real.log ((γ : ℝ≥0) : ℝ) * (k : ℝ) : ℝ) : ℂ) *
        ((n : ℂ) * ((2 * Real.pi * Complex.I) / (Real.log ((γ : ℝ≥0) : ℝ) : ℂ))) =
        ((k * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hℓc_ne]
    rw [hexp_arg]
    exact Complex.exp_int_mul_two_pi_mul_I (k * n)

/-- In the discretely modulated case, `normChar m s = normChar m t` holds if and only if
`s - t` lies in the period lattice of `discreteBase hd`. -/
theorem normChar_eq_normChar_iff_of_isDiscreteModulated {m : G →ₜ* ℝ≥0ˣ}
    (hd : IsDiscreteModulated m) {s t : ℂ} :
    normChar m s = normChar m t ↔ s - t ∈ periodSubgroup (one_lt_discreteBase hd) := by
  rw [← normChar_eq_one_iff_of_isDiscreteModulated hd, normChar_sub, div_eq_one]

end Group

end NormCharacter

section AbscissaAndUnitaryPart

variable {G : Type*} [Group G] [TopologicalSpace G]

private def absHom (c : QuasiCharacter G) : G →ₜ* ℝ≥0ˣ where
  toFun g := Units.mk0 ‖(c g : ℂ)‖₊ (nnNorm_ne_zero_iff.mpr (c g).ne_zero)
  map_one' := Units.ext <| NNReal.eq <| by simp
  map_mul' x y := Units.ext <| NNReal.eq <| by simp
  continuous_toFun := by
    have hcont : Continuous fun g : G ↦ ‖(c g : ℂ)‖₊ :=
      (Units.continuous_val.comp c.continuous).nnNorm
    exact Units.continuous_iff.mpr
      ⟨hcont, (hcont.inv₀ fun g ↦ nnNorm_ne_zero_iff.mpr (c g).ne_zero).congr fun g ↦ by
        simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
        rfl⟩

@[simp]
private theorem coe_absHom_apply (c : QuasiCharacter G) (g : G) :
    ((absHom c g : ℝ≥0ˣ) : ℝ≥0) = ‖(c g : ℂ)‖₊ := by
  unfold absHom
  rfl

/-- **Existence and uniqueness of the abscissa**: for every continuous quasi-character `c` of a
modulated group `(G, m)`, there is a unique real number `σ` with `‖c g‖ = (m g) ^ σ` for all
`g : G`. -/
theorem existsUnique_norm_apply_eq_rpow {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) :
    ∃! σ : ℝ, ∀ g : G, ‖(c g : ℂ)‖ = ((m g : ℝ≥0) : ℝ) ^ σ := by
  have _ : CompactSpace (moduleKernel m) := compactSpace_moduleKernel hm
  have hker_triv :
      (absHom c).comp (TauCeti.ContinuousMonoidHom.subgroupSubtype (moduleKernel m)) = 1 :=
    eq_one_of_compact_to_nnrealUnits _
  have hker : moduleKernel m ≤ (absHom c : G →* ℝ≥0ˣ).ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    exact DFunLike.congr_fun hker_triv ⟨g, hg⟩
  have hex : ∃ σ : ℝ, ∀ g : G, ‖(c g : ℂ)‖ = ((m g : ℝ≥0) : ℝ) ^ σ := by
    rcases (modulated_dichotomy hm).or with hr | hd
    · let qHom : (G ⧸ moduleKernel m) →ₜ* ℝ≥0ˣ :=
        (absHom c).quotientLift (moduleKernel m) hker
      let f : ℝ≥0ˣ →ₜ* ℝ≥0ˣ :=
        qHom.comp ((quotientModuleKernelEquivReal hr).symm : ℝ≥0ˣ →ₜ* (G ⧸ moduleKernel m))
      let φ : QuasiCharacter ℝ≥0ˣ := (nnrealUnitsCpow 1).comp f
      obtain ⟨s, hs, -⟩ := existsUnique_eq_nnrealUnitsCpow φ
      refine ⟨s.re, fun g ↦ ?_⟩
      have hfg : f (m g) = absHom c g := by
        simp only [f, qHom, ContinuousMonoidHom.coe_comp, Function.comp_apply,
          ContinuousMonoidHom.coe_coe, quotientModuleKernelEquivReal_symm_apply_coe,
          ContinuousMonoidHom.quotientLift_mk]
      have hnorm_φ : ‖(φ (m g) : ℂ)‖ = ‖(c g : ℂ)‖ := by
        change ‖(nnrealUnitsCpow 1 (f (m g)) : ℂ)‖ = ‖(c g : ℂ)‖
        rw [hfg, norm_coe_nnrealUnitsCpow_apply, Complex.one_re, Real.rpow_one,
          coe_absHom_apply, coe_nnNorm]
      have hnorm_s : ‖(φ (m g) : ℂ)‖ = ((m g : ℝ≥0) : ℝ) ^ s.re := by
        rw [hs, norm_coe_nnrealUnitsCpow_apply]
      exact hnorm_φ.symm.trans hnorm_s
    · set γ := discreteBase hd
      have hmem : γ ∈ (m : G →* ℝ≥0ˣ).range := by
        rw [range_eq_zpowers_discreteBase hd]
        exact Subgroup.mem_zpowers γ
      obtain ⟨g₀, hg₀⟩ := hmem
      change m g₀ = γ at hg₀
      have hℓ_pos : 0 < Real.log ((γ : ℝ≥0) : ℝ) := log_coe_discreteBase_pos hd
      have hγ_pos : 0 < ((γ : ℝ≥0) : ℝ) := coe_nnrealUnits_pos γ
      let σ : ℝ := Real.log ‖(c g₀ : ℂ)‖ / Real.log ((γ : ℝ≥0) : ℝ)
      refine ⟨σ, fun g ↦ ?_⟩
      set k : ℤ := (discreteValuationHom hd g).toAdd
      have hmg : m g = γ ^ k := (discreteBase_zpow_discreteValuationHom hd g).symm
      have hg_ker : g * (g₀ ^ k)⁻¹ ∈ moduleKernel m := by
        rw [mem_moduleKernel_iff, map_mul, map_inv, map_zpow, hg₀, hmg, mul_inv_cancel]
      have habs_eq : absHom c g = (absHom c g₀) ^ k := by
        have h1 : absHom c (g * (g₀ ^ k)⁻¹) = 1 := hker hg_ker
        rw [map_mul, map_inv, map_zpow, mul_inv_eq_one] at h1
        exact h1
      have hnorm_eq : ‖(c g : ℂ)‖ = ‖(c g₀ : ℂ)‖ ^ k := by
        have := congrArg (fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) habs_eq
        simpa [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow] using this
      have hbase_rpow : ((γ : ℝ≥0) : ℝ) ^ σ = ‖(c g₀ : ℂ)‖ := by
        rw [Real.rpow_def_of_pos hγ_pos]
        simp only [σ, mul_div_cancel₀ _ hℓ_pos.ne']
        exact Real.exp_log (norm_pos_iff.mpr (c g₀).ne_zero)
      have hmg_coe : ((m g : ℝ≥0) : ℝ) = ((γ : ℝ≥0) : ℝ) ^ k := by
        rw [hmg]
        simp [Units.val_zpow_eq_zpow_val, NNReal.coe_zpow]
      rw [hnorm_eq, ← hbase_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hγ_pos.le,
        mul_comm, Real.rpow_mul hγ_pos.le, Real.rpow_intCast, hmg_coe]
  obtain ⟨σ, hσ⟩ := hex
  refine ⟨σ, hσ, fun τ hτ ↦ ?_⟩
  obtain ⟨g₁, hg₁⟩ := hm.exists_one_lt
  have h1 : 1 < ((m g₁ : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.mpr hg₁
  have hpow : ((m g₁ : ℝ≥0) : ℝ) ^ τ = ((m g₁ : ℝ≥0) : ℝ) ^ σ := (hτ g₁).symm.trans (hσ g₁)
  exact (Real.rpow_right_inj (zero_lt_one.trans h1) h1.ne').mp hpow

/-- The canonical abscissa `σ(c) : ℝ` of a continuous quasi-character `c : QuasiCharacter G` with
respect to a module homomorphism `m : G →ₜ* ℝ≥0ˣ`, uniquely characterized by
`‖c g‖ = (m g) ^ (abscissa hm c)`. -/
def abscissa {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) : ℝ :=
  (existsUnique_norm_apply_eq_rpow hm c).exists.choose

/-- The absolute value of `c g` equals `(m g) ^ abscissa hm c`. -/
theorem norm_apply_eq_rpow_abscissa {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) (g : G) :
    ‖(c g : ℂ)‖ = ((m g : ℝ≥0) : ℝ) ^ abscissa hm c := by
  unfold abscissa
  exact (existsUnique_norm_apply_eq_rpow hm c).exists.choose_spec g

/-- Uniqueness of the abscissa: if `‖c g‖ = (m g) ^ σ` for all `g`, then `abscissa hm c = σ`. -/
theorem abscissa_eq_of_norm_apply_eq_rpow {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    {c : QuasiCharacter G} {σ : ℝ} (h : ∀ g : G, ‖(c g : ℂ)‖ = ((m g : ℝ≥0) : ℝ) ^ σ) :
    abscissa hm c = σ := by
  obtain ⟨g₁, hg₁⟩ := hm.exists_one_lt
  have h1 : 1 < ((m g₁ : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.mpr hg₁
  have hpow : ((m g₁ : ℝ≥0) : ℝ) ^ abscissa hm c = ((m g₁ : ℝ≥0) : ℝ) ^ σ :=
    (norm_apply_eq_rpow_abscissa hm c g₁).symm.trans (h g₁)
  exact (Real.rpow_right_inj (zero_lt_one.trans h1) h1.ne').mp hpow

/-- The abscissa of `IdelicZeta.normChar m s` is `s.re`. -/
@[simp]
theorem abscissa_normChar {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (s : ℂ) :
    abscissa hm (normChar m s) = s.re :=
  abscissa_eq_of_norm_apply_eq_rpow hm (norm_coe_normChar_apply m s)

/-- The trivial quasi-character has abscissa `0`. -/
@[simp]
theorem abscissa_one {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) : abscissa hm 1 = 0 :=
  abscissa_eq_of_norm_apply_eq_rpow hm fun g ↦ by simp

/-- Abscissas add under multiplication of quasi-characters. -/
@[simp]
theorem abscissa_mul {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c₁ c₂ : QuasiCharacter G) :
    abscissa hm (c₁ * c₂) = abscissa hm c₁ + abscissa hm c₂ :=
  abscissa_eq_of_norm_apply_eq_rpow hm fun g ↦ by
    rw [ContinuousMonoidHom.mul_apply, Units.val_mul, norm_mul,
      norm_apply_eq_rpow_abscissa hm c₁ g, norm_apply_eq_rpow_abscissa hm c₂ g,
      ← Real.rpow_add (coe_nnrealUnits_pos (m g))]

/-- Multiplying a quasi-character by `normChar m s` shifts its abscissa by `s.re`. -/
theorem abscissa_mul_normChar {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G)
    (s : ℂ) : abscissa hm (c * normChar m s) = abscissa hm c + s.re := by
  rw [abscissa_mul, abscissa_normChar]

/-- Inverting a quasi-character negates its abscissa. -/
@[simp]
theorem abscissa_inv {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) :
    abscissa hm c⁻¹ = -abscissa hm c := by
  rw [eq_neg_iff_add_eq_zero, ← abscissa_mul, inv_mul_cancel, abscissa_one]

/-- Integer powers of a quasi-character scale its abscissa by the exponent. -/
@[simp]
theorem abscissa_zpow {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) (n : ℤ) :
    abscissa hm (c ^ n) = (n : ℝ) * abscissa hm c :=
  abscissa_eq_of_norm_apply_eq_rpow hm fun g ↦ by
    rw [ContinuousMonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, norm_zpow,
      norm_apply_eq_rpow_abscissa hm c g, ← Real.rpow_intCast,
      ← Real.rpow_mul (coe_nnrealUnits_pos (m g)).le, mul_comm]

/-- A quasi-character has abscissa `0` if and only if it is unitary. -/
theorem abscissa_eq_zero_iff {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) :
    abscissa hm c = 0 ↔ ∀ g : G, ‖(c g : ℂ)‖ = 1 := by
  refine ⟨fun h g ↦ ?_, fun h ↦ abscissa_eq_of_norm_apply_eq_rpow hm fun g ↦ by simp [h g]⟩
  rw [norm_apply_eq_rpow_abscissa hm c g, h, Real.rpow_zero]

/-- Unitary characters embedded from `PontryaginDual G` have abscissa `0`. -/
@[simp]
theorem abscissa_toQuasiCharacter {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (χ : PontryaginDual G) : abscissa hm χ.toQuasiCharacter = 0 :=
  (abscissa_eq_zero_iff hm _).mpr fun g ↦ by
    rw [PontryaginDual.coe_toQuasiCharacter_apply, Circle.norm_coe]

/-- The abscissa map `QuasiCharacter G → ℝ` is surjective. -/
theorem abscissa_surjective {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    Function.Surjective (abscissa hm) :=
  fun σ ↦ ⟨normChar m σ, by simp⟩

/-- The abscissa of `ψ * normChar m s` for a unitary character `ψ` is `s.re`. -/
theorem abscissa_eq_of_unitary_mul_normChar {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    {ψ : QuasiCharacter G} (hψ : ∀ g : G, ‖(ψ g : ℂ)‖ = 1) (s : ℂ) :
    abscissa hm (ψ * normChar m s) = s.re := by
  rw [abscissa_mul, (abscissa_eq_zero_iff hm ψ).mpr hψ, zero_add, abscissa_normChar]

/-- Explicit logarithm-ratio formula for `IdelicZeta.abscissa hm c` at any element `g₀` with
`1 < m g₀`. -/
theorem abscissa_eq_div_log_of_one_lt {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) {g₀ : G} (hg₀ : 1 < m g₀) :
    abscissa hm c = Real.log ‖(c g₀ : ℂ)‖ / Real.log ((m g₀ : ℝ≥0) : ℝ) := by
  have h1 : (1 : ℝ) < ((m g₀ : ℝ≥0) : ℝ) := NNReal.coe_lt_coe.mpr hg₀
  have hℓ : Real.log ((m g₀ : ℝ≥0) : ℝ) ≠ 0 := (Real.log_pos h1).ne'
  rw [norm_apply_eq_rpow_abscissa hm c g₀, Real.log_rpow (zero_lt_one.trans h1),
    mul_div_cancel_right₀ _ hℓ]

/-- The abscissa map `IdelicZeta.abscissa hm : QuasiCharacter G → ℝ` is continuous for the
compact-open topology on `QuasiCharacter G`. -/
theorem continuous_abscissa {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    Continuous (abscissa hm) := by
  obtain ⟨g₀, hg₀⟩ := hm.exists_one_lt
  have hfun : abscissa hm =
      fun c : QuasiCharacter G ↦ Real.log ‖(c g₀ : ℂ)‖ / Real.log ((m g₀ : ℝ≥0) : ℝ) :=
    funext fun c ↦ abscissa_eq_div_log_of_one_lt hm c hg₀
  rw [hfun]
  refine Continuous.div_const (Real.continuousOn_log.comp_continuous ?_ fun c ↦ ?_) _
  · exact continuous_norm.comp (Units.continuous_val.comp (continuous_eval_const g₀))
  · exact norm_ne_zero_iff.mpr (c g₀).ne_zero

/-- The canonical continuous surjective homomorphism `QuasiCharacter G →ₜ* Multiplicative ℝ`
sending `c` to `Multiplicative.ofAdd (abscissa hm c)`. -/
def abscissaHom {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    QuasiCharacter G →ₜ* Multiplicative ℝ where
  toFun c := Multiplicative.ofAdd (abscissa hm c)
  map_one' := by simp
  map_mul' c₁ c₂ := by simp [← ofAdd_add]
  continuous_toFun := continuous_ofAdd.comp (continuous_abscissa hm)

/-- Evaluation of `IdelicZeta.abscissaHom`. -/
@[simp]
theorem abscissaHom_apply {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) :
    abscissaHom hm c = Multiplicative.ofAdd (abscissa hm c) := by
  unfold abscissaHom
  rfl

/-- `IdelicZeta.abscissaHom hm` is surjective onto `Multiplicative ℝ`. -/
theorem abscissaHom_surjective {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    Function.Surjective (abscissaHom hm) :=
  fun y ↦ ⟨normChar m y.toAdd, by simp⟩

/-- The unitary part `c * normChar m (-abscissa hm c)` of a continuous quasi-character `c`. -/
def unitaryPart {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) :
    QuasiCharacter G :=
  c * normChar m (-(abscissa hm c : ℂ))

/-- Definitional characterization of `IdelicZeta.unitaryPart`. -/
theorem unitaryPart_def {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) :
    unitaryPart hm c = c * normChar m (-(abscissa hm c : ℂ)) := by
  unfold unitaryPart
  rfl

/-- Pointwise evaluation of `IdelicZeta.unitaryPart`. -/
@[simp]
theorem unitaryPart_apply {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G)
    (g : G) : unitaryPart hm c g = c g * normChar m (-(abscissa hm c : ℂ)) g := by
  rw [unitaryPart_def]
  rfl

/-- Complex value of `IdelicZeta.unitaryPart hm c` at `g : G`. -/
theorem coe_unitaryPart_apply {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G)
    (g : G) :
    (unitaryPart hm c g : ℂ) = (c g : ℂ) * (((m g : ℝ≥0) : ℝ) : ℂ) ^ (-(abscissa hm c : ℂ)) := by
  rw [unitaryPart_apply, Units.val_mul, coe_normChar_apply]

/-- The unitary part of every continuous quasi-character has abscissa `0`. -/
@[simp]
theorem abscissa_unitaryPart {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) :
    abscissa hm (unitaryPart hm c) = 0 := by
  rw [unitaryPart_def, abscissa_mul, abscissa_normChar, Complex.neg_re, Complex.ofReal_re,
    add_neg_cancel]

/-- Every value of `IdelicZeta.unitaryPart hm c` has complex norm `1`. -/
theorem norm_unitaryPart {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G)
    (g : G) : ‖(unitaryPart hm c g : ℂ)‖ = 1 :=
  (abscissa_eq_zero_iff hm _).mp (abscissa_unitaryPart hm c) g

/-- Canonical factorization `unitaryPart hm c * normChar m (abscissa hm c) = c`. -/
@[simp]
theorem unitaryPart_mul_normChar_abscissa {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) : unitaryPart hm c * normChar m (abscissa hm c) = c := by
  rw [unitaryPart_def, mul_assoc, ← normChar_add, neg_add_cancel, normChar_zero, mul_one]

/-- The unitary part preserves products of quasi-characters. -/
@[simp]
theorem unitaryPart_mul {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c₁ c₂ : QuasiCharacter G) :
    unitaryPart hm (c₁ * c₂) = unitaryPart hm c₁ * unitaryPart hm c₂ := by
  simp only [unitaryPart_def, abscissa_mul, Complex.ofReal_add, neg_add_rev, normChar_add]
  rw [mul_comm (normChar m (-(abscissa hm c₂ : ℂ))) (normChar m (-(abscissa hm c₁ : ℂ)))]
  exact mul_mul_mul_comm c₁ c₂ _ _

/-- The unitary part of the trivial quasi-character is trivial. -/
@[simp]
theorem unitaryPart_one {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    unitaryPart hm 1 = 1 := by
  rw [unitaryPart_def, abscissa_one, Complex.ofReal_zero, neg_zero, normChar_zero, mul_one]

/-- The unitary part of an inverse is the inverse of the unitary part. -/
@[simp]
theorem unitaryPart_inv {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) :
    unitaryPart hm c⁻¹ = (unitaryPart hm c)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← unitaryPart_mul, inv_mul_cancel, unitaryPart_one]

/-- Taking the unitary part is idempotent. -/
@[simp]
theorem unitaryPart_unitaryPart {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) :
    unitaryPart hm (unitaryPart hm c) = unitaryPart hm c := by
  rw [unitaryPart_def, abscissa_unitaryPart, Complex.ofReal_zero, neg_zero, normChar_zero,
    mul_one]

/-- Uniqueness of the unitary factorization: twisting a character of abscissa `0` by
`normChar m σ` (`σ : ℝ`) has unitary part `ψ`. -/
theorem unitaryPart_mul_normChar {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    {ψ : QuasiCharacter G} (hψ : abscissa hm ψ = 0) (σ : ℝ) :
    unitaryPart hm (ψ * normChar m σ) = ψ := by
  rw [unitaryPart_def, abscissa_mul, hψ, zero_add, abscissa_normChar, Complex.ofReal_re,
    mul_assoc, ← normChar_add, add_neg_cancel, normChar_zero, mul_one]

/-- A quasi-character equals its unitary part if and only if its abscissa is `0`. -/
theorem unitaryPart_eq_self_iff {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) : unitaryPart hm c = c ↔ abscissa hm c = 0 := by
  refine ⟨fun h ↦ h ▸ abscissa_unitaryPart hm c, fun h ↦ ?_⟩
  have := unitaryPart_mul_normChar hm h 0
  rwa [Complex.ofReal_zero, normChar_zero, mul_one] at this

/-- Restricting `IdelicZeta.unitaryPart hm c` to `IdelicZeta.moduleKernel m` agrees with `c`. -/
@[simp]
theorem unitaryPart_comp_subgroupSubtype {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) :
    (unitaryPart hm c).comp (TauCeti.ContinuousMonoidHom.subgroupSubtype (moduleKernel m)) =
      c.comp (TauCeti.ContinuousMonoidHom.subgroupSubtype (moduleKernel m)) := by
  refine ContinuousMonoidHom.ext fun ⟨g, hg⟩ ↦ ?_
  rw [ContinuousMonoidHom.coe_comp, Function.comp_apply,
    ContinuousMonoidHom.coe_comp, Function.comp_apply,
    TauCeti.ContinuousMonoidHom.subgroupSubtype_apply, unitaryPart_apply,
    normChar_eq_one_of_mem_moduleKernel m _ hg, mul_one]

/-- The map `unitaryPart hm : QuasiCharacter G → QuasiCharacter G` is continuous. -/
theorem continuous_unitaryPart {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    Continuous (unitaryPart hm) := by
  have hfun : unitaryPart hm = fun c : QuasiCharacter G ↦
      c * normCharHom m (Multiplicative.ofAdd (-(abscissa hm c : ℂ))) := by
    funext c
    rw [unitaryPart_def, normCharHom_apply, toAdd_ofAdd]
  rw [hfun]
  refine continuous_id.mul ((normCharHom m).continuous.comp ?_)
  exact continuous_ofAdd.comp (Complex.continuous_ofReal.comp (continuous_abscissa hm)).neg

/-- The unitary part of `c`, viewed as an element of `PontryaginDual G`. -/
def unitaryPartDual {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) :
    PontryaginDual G where
  toFun g := ⟨(unitaryPart hm c g : ℂ), mem_sphere_zero_iff_norm.mpr (norm_unitaryPart hm c g)⟩
  map_one' := Circle.ext (congrArg Units.val (_root_.map_one (unitaryPart hm c)))
  map_mul' x y := Circle.ext <| by
    change ((unitaryPart hm c (x * y) : ℂˣ) : ℂ) =
      ((unitaryPart hm c x : ℂˣ) : ℂ) * ((unitaryPart hm c y : ℂˣ) : ℂ)
    rw [map_mul, Units.val_mul]
  continuous_toFun := (Units.continuous_val.comp (unitaryPart hm c).continuous).subtype_mk _

/-- Embedding `IdelicZeta.unitaryPartDual hm c` into `QuasiCharacter G` recovers
`IdelicZeta.unitaryPart hm c`. -/
@[simp]
theorem toQuasiCharacter_unitaryPartDual {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) : (unitaryPartDual hm c).toQuasiCharacter = unitaryPart hm c := by
  refine ContinuousMonoidHom.ext fun g ↦ Units.ext ?_
  rw [PontryaginDual.coe_toQuasiCharacter_apply]
  unfold unitaryPartDual
  rfl

/-- Complex value of `IdelicZeta.unitaryPartDual hm c` at `g : G`. -/
theorem coe_unitaryPartDual_apply {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) (g : G) :
    ((unitaryPartDual hm c g : Circle) : ℂ) = (unitaryPart hm c g : ℂ) := by
  unfold unitaryPartDual
  rfl

/-- `IdelicZeta.unitaryPartDual` preserves multiplication. -/
@[simp]
theorem unitaryPartDual_mul {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c₁ c₂ : QuasiCharacter G) :
    unitaryPartDual hm (c₁ * c₂) = unitaryPartDual hm c₁ * unitaryPartDual hm c₂ :=
  PontryaginDual.toQuasiCharacter_injective (by simp)

/-- `IdelicZeta.unitaryPartDual` preserves `1`. -/
@[simp]
theorem unitaryPartDual_one {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    unitaryPartDual hm 1 = 1 :=
  PontryaginDual.toQuasiCharacter_injective (by simp)

/-- `IdelicZeta.unitaryPartDual` preserves inverses. -/
@[simp]
theorem unitaryPartDual_inv {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) (c : QuasiCharacter G) :
    unitaryPartDual hm c⁻¹ = (unitaryPartDual hm c)⁻¹ :=
  PontryaginDual.toQuasiCharacter_injective (by simp)

/-- `IdelicZeta.unitaryPartDual` is left inverse to `PontryaginDual.toQuasiCharacter`. -/
@[simp]
theorem unitaryPartDual_toQuasiCharacter {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (χ : PontryaginDual G) : unitaryPartDual hm χ.toQuasiCharacter = χ :=
  PontryaginDual.toQuasiCharacter_injective <| by
    rw [toQuasiCharacter_unitaryPartDual, (unitaryPart_eq_self_iff hm _).mpr (by simp)]

/-- Continuity of `unitaryPartDual hm : QuasiCharacter G → PontryaginDual G`. -/
theorem continuous_unitaryPartDual {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    Continuous (unitaryPartDual hm) := by
  rw [PontryaginDual.isClosedEmbedding_toQuasiCharacter.isInducing.continuous_iff]
  have hcomp :
      (PontryaginDual.toQuasiCharacter ∘ unitaryPartDual hm : QuasiCharacter G → QuasiCharacter G) =
        unitaryPart hm := by
    funext c
    exact toQuasiCharacter_unitaryPartDual hm c
  rw [hcomp]
  exact continuous_unitaryPart hm

/-- Topological group splitting `QuasiCharacter G ≃ₜ* PontryaginDual G × Multiplicative ℝ`
for any modulated group `(G, m)`, decomposing `c` into `(unitaryPartDual hm c, abscissaHom hm c)`.
-/
def quasiCharacterEquivPontryaginDualProdReal {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m) :
    QuasiCharacter G ≃ₜ* PontryaginDual G × Multiplicative ℝ where
  toFun c := (unitaryPartDual hm c, abscissaHom hm c)
  invFun p := p.1.toQuasiCharacter * normChar m (p.2.toAdd : ℂ)
  left_inv c := by
    change (unitaryPartDual hm c).toQuasiCharacter *
      normChar m ((abscissaHom hm c).toAdd : ℂ) = c
    rw [toQuasiCharacter_unitaryPartDual, abscissaHom_apply, toAdd_ofAdd,
      unitaryPart_mul_normChar_abscissa]
  right_inv p := by
    ext1
    · apply PontryaginDual.toQuasiCharacter_injective
      rw [toQuasiCharacter_unitaryPartDual]
      exact unitaryPart_mul_normChar hm (abscissa_toQuasiCharacter hm p.1) p.2.toAdd
    · simp
  map_mul' c₁ c₂ := by simp
  continuous_toFun := (continuous_unitaryPartDual hm).prodMk (abscissaHom hm).continuous
  continuous_invFun := by
    refine (PontryaginDual.toQuasiCharacter.continuous.comp continuous_fst).mul ?_
    have hnorm :
        (fun p : PontryaginDual G × Multiplicative ℝ ↦ normChar m (p.2.toAdd : ℂ)) =
          fun p ↦ normCharHom m (Multiplicative.ofAdd (p.2.toAdd : ℂ)) := by
      funext p
      rw [normCharHom_apply, toAdd_ofAdd]
    rw [hnorm]
    exact (normCharHom m).continuous.comp
      (continuous_ofAdd.comp
        (Complex.continuous_ofReal.comp (continuous_toAdd.comp continuous_snd)))

/-- Forward evaluation of `IdelicZeta.quasiCharacterEquivPontryaginDualProdReal`. -/
@[simp]
theorem quasiCharacterEquivPontryaginDualProdReal_apply {m : G →ₜ* ℝ≥0ˣ} (hm : IsModuleHom m)
    (c : QuasiCharacter G) :
    quasiCharacterEquivPontryaginDualProdReal hm c = (unitaryPartDual hm c, abscissaHom hm c) := by
  unfold quasiCharacterEquivPontryaginDualProdReal
  rfl

/-- Inverse evaluation of `IdelicZeta.quasiCharacterEquivPontryaginDualProdReal`. -/
@[simp]
theorem quasiCharacterEquivPontryaginDualProdReal_symm_apply {m : G →ₜ* ℝ≥0ˣ}
    (hm : IsModuleHom m) (p : PontryaginDual G × Multiplicative ℝ) :
    (quasiCharacterEquivPontryaginDualProdReal hm).symm p =
      p.1.toQuasiCharacter * normChar m (p.2.toAdd : ℂ) := by
  unfold quasiCharacterEquivPontryaginDualProdReal
  rfl

end AbscissaAndUnitaryPart

end IdelicZeta
