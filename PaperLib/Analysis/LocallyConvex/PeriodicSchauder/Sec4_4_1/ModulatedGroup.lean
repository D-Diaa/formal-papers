/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# $\mathbb{R}_{>0}$-Modulated Groups, Product Haar Measures, and Continuous Quasi-Characters

This module develops the foundational structure of $\mathbb{R}_{>0}$-modulated locally compact
abelian groups, their canonical splitting along a continuous homomorphic section, the associated
pushforward product Haar measure $\frac{\mathrm{d}t}{t} \otimes \mu_1$, and their group of
continuous quasi-characters $\Omega(G) = \mathrm{Hom}_{\mathrm{cont}}(G, \mathbb{C}^\times)$.

## Main declarations

* `MeasureTheory.posRealExpHomeomorph`: the homeomorphism `ℝ ≃ₜ ℝ≥0ˣ` given by `u ↦ exp u`.
* `MeasureTheory.posRealHaar`: the canonical multiplicative Haar measure $\mathrm{d}t/t$ on
  `ℝ≥0ˣ`, pushed forward from Lebesgue measure on `ℝ` via `posRealExp`.
* `MeasureTheory.ModulatedGroup`: a locally compact Hausdorff second-countable abelian group `G`
  equipped with a continuous proper surjective module `norm : G →ₜ* ℝ≥0ˣ` and a continuous
  homomorphic section `sectionHom : ℝ≥0ˣ →ₜ* G`.
* `MeasureTheory.ModulatedGroup.normOne`: the compact Hausdorff kernel `G₁ = ker(|·|_G)`.
* `MeasureTheory.ModulatedGroup.splitEquiv`: the topological group isomorphism
  `G ≃ₜ* ℝ≥0ˣ × G₁` induced by `sectionHom`.
* `MeasureTheory.ModulatedGroup.productHaar`: the Haar measure on `G` obtained as the pushforward
  of `posRealHaar.prod μ₁` under `splitEquiv.symm`.
* `MeasureTheory.QuasiCharacter`: continuous homomorphisms `G →ₜ* ℂˣ`, with norm-power characters
  `ModulatedGroup.normPow`, unitary characters `QuasiCharacter.ofPontryagin`, and section
  factorization `ModulatedGroup.coe_unitary_eq_normPow_mul_restrict`.
* `MeasureTheory.ModulatedGroup.unitary_mul_cpow_shift_eq`: the key identity
  `χ(π) · q^{-s + i x₀} = ω(u) · q^{-s}` for `|π|_G = q⁻¹` and `u = τ(q) · π ∈ G₁`.
* `MeasureTheory.ModulatedGroup.ofPosReal`, `MeasureTheory.ModulatedGroup.ofProdCompact`,
  `MeasureTheory.ModulatedGroup.ofIdeleClassGroup`: concrete non-vacuity instances on `ℝ≥0ˣ`,
  `ℝ≥0ˣ × K`, and `IdeleClassGroup (𝓞 K) K`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Multiplicative positive reals `ℝ≥0ˣ` and the Haar measure `dt / t` -/

section PosReal

/-- Positive real value of an element of `ℝ≥0ˣ`. -/
def posRealVal (t : ℝ≥0ˣ) : ℝ := ((t : ℝ≥0) : ℝ)

/-- Definitional unfolding of `posRealVal`. -/
theorem posRealVal_def (t : ℝ≥0ˣ) : posRealVal t = ((t : ℝ≥0) : ℝ) := rfl

@[simp, grind =]
theorem posRealVal_one : posRealVal 1 = 1 := rfl

@[simp, grind =]
theorem posRealVal_mul (t₁ t₂ : ℝ≥0ˣ) : posRealVal (t₁ * t₂) = posRealVal t₁ * posRealVal t₂ :=
  rfl

@[simp, grind =]
theorem posRealVal_inv (t : ℝ≥0ˣ) : posRealVal t⁻¹ = (posRealVal t)⁻¹ := by
  simp [posRealVal]

theorem posRealVal_pos (t : ℝ≥0ˣ) : 0 < posRealVal t :=
  NNReal.coe_pos.mpr t.ne_zero.bot_lt

theorem posRealVal_ne_zero (t : ℝ≥0ˣ) : posRealVal t ≠ 0 :=
  (posRealVal_pos t).ne'

theorem continuous_posRealVal : Continuous posRealVal :=
  NNReal.continuous_coe.comp Units.continuous_val

/-- Constructor of `ℝ≥0ˣ` from a strictly positive real number. -/
def posRealMk (t : ℝ) (ht : 0 < t) : ℝ≥0ˣ :=
  Units.mk0 ⟨t, ht.le⟩ (NNReal.coe_ne_zero.mp ht.ne')

@[simp, grind =]
theorem posRealVal_posRealMk (t : ℝ) (ht : 0 < t) : posRealVal (posRealMk t ht) = t := rfl

@[simp, grind =]
theorem posRealMk_posRealVal (t : ℝ≥0ˣ) : posRealMk (posRealVal t) (posRealVal_pos t) = t := by
  apply Units.ext
  apply NNReal.eq
  rfl

/-- Exponential map `ℝ → ℝ≥0ˣ` sending `u` to `exp u`. -/
def posRealExp (u : ℝ) : ℝ≥0ˣ :=
  posRealMk (Real.exp u) (Real.exp_pos u)

@[simp, grind =]
theorem posRealVal_posRealExp (u : ℝ) : posRealVal (posRealExp u) = Real.exp u := rfl

@[simp, grind =]
theorem posRealExp_zero : posRealExp 0 = 1 := by
  apply Units.ext
  apply NNReal.eq
  exact Real.exp_zero

@[simp, grind =]
theorem posRealExp_add (u v : ℝ) : posRealExp (u + v) = posRealExp u * posRealExp v := by
  apply Units.ext
  apply NNReal.eq
  exact Real.exp_add u v

@[simp, grind =]
theorem posRealExp_neg (u : ℝ) : posRealExp (-u) = (posRealExp u)⁻¹ := by
  apply Units.ext
  apply NNReal.eq
  change Real.exp (-u) = (Real.exp u)⁻¹
  exact Real.exp_neg u

theorem continuous_posRealExp : Continuous posRealExp := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact Continuous.subtype_mk Real.continuous_exp _
  · have h : (fun u : ℝ ↦ ((posRealExp u)⁻¹ : ℝ≥0)) =
        fun u ↦ ⟨Real.exp (-u), (Real.exp_pos _).le⟩ := by
      ext u
      change (Real.exp u)⁻¹ = Real.exp (-u)
      exact (Real.exp_neg u).symm
    change Continuous (fun u : ℝ ↦ ((posRealExp u)⁻¹ : ℝ≥0))
    rw [h]
    exact Continuous.subtype_mk (Real.continuous_exp.comp continuous_neg) _

/-- Logarithm map `ℝ≥0ˣ → ℝ` sending `t` to `Real.log (posRealVal t)`. -/
def posRealLog (t : ℝ≥0ˣ) : ℝ :=
  Real.log (posRealVal t)

theorem posRealLog_def (t : ℝ≥0ˣ) : posRealLog t = Real.log (posRealVal t) := rfl

@[simp, grind =]
theorem posRealLog_posRealExp (u : ℝ) : posRealLog (posRealExp u) = u := by
  simp [posRealLog, posRealVal_posRealExp]

@[simp, grind =]
theorem posRealExp_posRealLog (t : ℝ≥0ˣ) : posRealExp (posRealLog t) = t := by
  apply Units.ext
  apply NNReal.eq
  change Real.exp (Real.log (posRealVal t)) = posRealVal t
  exact Real.exp_log (posRealVal_pos t)

@[simp, grind =]
theorem posRealLog_one : posRealLog 1 = 0 := by
  simp [posRealLog]

@[simp, grind =]
theorem posRealLog_mul (t₁ t₂ : ℝ≥0ˣ) :
    posRealLog (t₁ * t₂) = posRealLog t₁ + posRealLog t₂ := by
  simp [posRealLog, Real.log_mul (posRealVal_ne_zero t₁) (posRealVal_ne_zero t₂)]

@[simp, grind =]
theorem posRealLog_inv (t : ℝ≥0ˣ) : posRealLog t⁻¹ = -posRealLog t := by
  simp [posRealLog]

theorem continuous_posRealLog : Continuous posRealLog :=
  continuous_iff_continuousAt.mpr fun t ↦
    (Real.continuousAt_log (posRealVal_ne_zero t)).comp continuous_posRealVal.continuousAt

/-- Homeomorphism `ℝ ≃ₜ ℝ≥0ˣ` given by `u ↦ exp u` and `t ↦ log t`. -/
def posRealExpHomeomorph : ℝ ≃ₜ ℝ≥0ˣ where
  toFun := posRealExp
  invFun := posRealLog
  left_inv := posRealLog_posRealExp
  right_inv := posRealExp_posRealLog
  continuous_toFun := continuous_posRealExp
  continuous_invFun := continuous_posRealLog

@[simp, grind =]
theorem posRealExpHomeomorph_apply (u : ℝ) : posRealExpHomeomorph u = posRealExp u := rfl

@[simp, grind =]
theorem posRealExpHomeomorph_symm_apply (t : ℝ≥0ˣ) :
    posRealExpHomeomorph.symm t = posRealLog t := rfl

/-- Complex power homomorphism `ℝ≥0ˣ →ₜ* ℂˣ` sending `t` to `(t : ℂ) ^ s`. -/
def posRealCpowHom (s : ℂ) : ℝ≥0ˣ →ₜ* ℂˣ where
  toFun t := Units.mk0 ((posRealVal t : ℂ) ^ s)
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (posRealVal_ne_zero t))))
  map_one' := by
    apply Units.ext
    change ((1 : ℝ) : ℂ) ^ s = 1
    simp
  map_mul' t₁ t₂ := by
    apply Units.ext
    change (posRealVal (t₁ * t₂) : ℂ) ^ s = (posRealVal t₁ : ℂ) ^ s * (posRealVal t₂ : ℂ) ^ s
    rw [posRealVal_mul, Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (posRealVal_pos t₁).le (posRealVal_pos t₂).le s
  continuous_toFun := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · have h : (fun t : ℝ≥0ˣ ↦ ((posRealVal t : ℂ) ^ s)) =
          fun t ↦ Complex.exp (s * (posRealLog t : ℂ)) := by
        ext t
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (posRealVal_ne_zero t)),
          ← Complex.ofReal_log (posRealVal_pos t).le, mul_comm]
        rfl
      change Continuous (fun t : ℝ≥0ˣ ↦ (posRealVal t : ℂ) ^ s)
      rw [h]
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_posRealLog))
    · have h : (fun t : ℝ≥0ˣ ↦ (((posRealVal t : ℂ) ^ s)⁻¹)) =
          fun t ↦ Complex.exp ((-s) * (posRealLog t : ℂ)) := by
        ext t
        rw [← Complex.cpow_neg,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (posRealVal_ne_zero t)),
          ← Complex.ofReal_log (posRealVal_pos t).le, mul_comm]
        rfl
      change Continuous (fun t : ℝ≥0ˣ ↦ ((posRealVal t : ℂ) ^ s)⁻¹)
      rw [h]
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_posRealLog))

@[simp, grind =]
theorem coe_posRealCpowHom_apply (s : ℂ) (t : ℝ≥0ˣ) :
    ((posRealCpowHom s t : ℂˣ) : ℂ) = (posRealVal t : ℂ) ^ s := rfl

/-- Unitary power character `ℝ≥0ˣ →ₜ* Circle` sending `t` to `exp (i x₀ log t)`. -/
def posRealUnitaryChar (x₀ : ℝ) : ℝ≥0ˣ →ₜ* Circle where
  toFun t := Circle.exp (x₀ * posRealLog t)
  map_one' := by simp
  map_mul' t₁ t₂ := by
    simp only [posRealLog_mul, mul_add]
    exact Circle.exp_add (x₀ * posRealLog t₁) (x₀ * posRealLog t₂)
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_posRealLog)

@[simp, grind =]
theorem coe_posRealUnitaryChar_apply (x₀ : ℝ) (t : ℝ≥0ˣ) :
    ((posRealUnitaryChar x₀ t : Circle) : ℂ) = (posRealVal t : ℂ) ^ ((x₀ : ℂ) * Complex.I) := by
  change Complex.exp (((x₀ * posRealLog t : ℝ) : ℂ) * Complex.I) = _
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (posRealVal_ne_zero t)),
    ← Complex.ofReal_log (posRealVal_pos t).le]
  push_cast [posRealLog]
  ring_nf

/-- Borel measurable structure on `ℝ≥0ˣ` inherited from its topology. -/
instance instMeasurableSpacePosReal : MeasurableSpace ℝ≥0ˣ := borel ℝ≥0ˣ

instance instBorelSpacePosReal : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

/-- `ℝ≥0ˣ` is second-countable, via its homeomorphism with `ℝ`. -/
instance instSecondCountableTopologyPosReal : SecondCountableTopology ℝ≥0ˣ :=
  posRealExpHomeomorph.symm.isEmbedding.secondCountableTopology

/-- `ℝ≥0ˣ` is locally compact, via its homeomorphism with `ℝ`. -/
instance instLocallyCompactSpacePosReal : LocallyCompactSpace ℝ≥0ˣ :=
  IsClosedEmbedding.locallyCompactSpace posRealExpHomeomorph.symm.isClosedEmbedding

/-- The canonical multiplicative Haar measure `dt / t` on `ℝ≥0ˣ`, defined as the pushforward of
Lebesgue measure on `ℝ` under `posRealExp`. -/
def posRealHaar : Measure ℝ≥0ˣ :=
  Measure.map posRealExp (volume : Measure ℝ)

theorem posRealHaar_def : posRealHaar = Measure.map posRealExp (volume : Measure ℝ) := rfl

theorem measurable_posRealExp : Measurable posRealExp :=
  continuous_posRealExp.measurable

theorem measurable_posRealLog : Measurable posRealLog :=
  continuous_posRealLog.measurable

theorem measurable_posRealVal : Measurable posRealVal :=
  continuous_posRealVal.measurable

theorem measurableEmbedding_posRealExp : MeasurableEmbedding posRealExp :=
  posRealExpHomeomorph.measurableEmbedding

/-- Integration against `posRealHaar` reduces to Lebesgue integration on `ℝ` via `exp`. -/
theorem integral_posRealHaar_eq_integral_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0ˣ → E) :
    ∫ t, f t ∂posRealHaar = ∫ u : ℝ, f (posRealExp u) :=
  measurableEmbedding_posRealExp.integral_map f

/-- Integrability against `posRealHaar` reduces to Lebesgue integrability on `ℝ` via `exp`. -/
theorem integrable_posRealHaar_iff_exp {E : Type*} [NormedAddCommGroup E] {f : ℝ≥0ˣ → E} :
    Integrable f posRealHaar ↔ Integrable (fun u : ℝ ↦ f (posRealExp u)) :=
  measurableEmbedding_posRealExp.integrable_map_iff

/-- `posRealHaar` pushes forward under `posRealVal` to `TauCeti.multHaar`. -/
theorem map_posRealHaar_posRealVal : posRealHaar.map posRealVal = TauCeti.multHaar := by
  rw [posRealHaar_def, Measure.map_map measurable_posRealVal measurable_posRealExp]
  have hcomp : posRealVal ∘ posRealExp = Real.exp := by
    ext u
    rfl
  rw [hcomp, TauCeti.map_volume_exp]

/-- `posRealHaar` is left-invariant under multiplication in `ℝ≥0ˣ`. -/
instance isMulLeftInvariant_posRealHaar : posRealHaar.IsMulLeftInvariant := by
  refine ⟨fun a ↦ ?_⟩
  rw [posRealHaar_def, Measure.map_map (measurable_const_mul a) measurable_posRealExp]
  have hcomp : (a * ·) ∘ posRealExp = posRealExp ∘ (posRealLog a + ·) := by
    ext u
    simp [posRealExp_add, posRealExp_posRealLog]
  rw [hcomp, ← Measure.map_map measurable_posRealExp (measurable_const_add (posRealLog a)),
    map_add_left_eq_self]

/-- `posRealHaar` is sigma-finite. -/
instance sigmaFinite_posRealHaar : SigmaFinite posRealHaar :=
  measurableEmbedding_posRealExp.sigmaFinite_map

/-- Integral against `posRealHaar` coincides with `TauCeti.multHaar` for functions on `ℝ` pulled
back along `posRealVal`. -/
theorem integral_posRealHaar_comp_posRealVal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) :
    ∫ t, f (posRealVal t) ∂posRealHaar = ∫ t, f t ∂TauCeti.multHaar := by
  rw [integral_posRealHaar_eq_integral_exp, ← TauCeti.map_volume_exp]
  have hme : MeasurableEmbedding Real.exp :=
    (isOpen_Ioi.isOpenEmbedding_subtypeVal.comp
      Real.expOrderIso.toHomeomorph.isOpenEmbedding).measurableEmbedding
  exact (hme.integral_map f).symm

/-- Pullback Mellin integral on `ℝ≥0ˣ` agrees with Mathlib's `mellin`. -/
theorem integral_posRealHaar_cpow_mul {f : ℝ → ℂ} (s : ℂ) :
    ∫ t, f (posRealVal t) * (posRealVal t : ℂ) ^ s ∂posRealHaar = mellin f s := by
  rw [← TauCeti.integral_multHaar_cpow_smul]
  simpa [mul_comm, smul_eq_mul] using
    integral_posRealHaar_comp_posRealVal (fun x : ℝ ↦ f x * (x : ℂ) ^ s)

end PosReal

/-! ### Continuous quasi-characters and $\mathbb{R}_{>0}$-modulated abelian groups -/

section ModulatedGroups

/-- A **continuous quasi-character** of a topological group `G` is a continuous group homomorphism
`G →ₜ* ℂˣ`. -/
abbrev QuasiCharacter (G : Type*) [Group G] [TopologicalSpace G] := G →ₜ* ℂˣ

namespace QuasiCharacter

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Evaluation of a quasi-character as a complex number. -/
def eval (c : QuasiCharacter G) (g : G) : ℂ := ((c g : ℂˣ) : ℂ)

@[simp, grind =]
theorem eval_one (c : QuasiCharacter G) : c.eval 1 = 1 := by
  simp [eval]

@[simp, grind =]
theorem eval_mul (c : QuasiCharacter G) (g₁ g₂ : G) :
    c.eval (g₁ * g₂) = c.eval g₁ * c.eval g₂ := by
  simp [eval]

@[simp, grind =]
theorem eval_inv (c : QuasiCharacter G) (g : G) :
    c.eval g⁻¹ = (c.eval g)⁻¹ := by
  simp [eval]

theorem eval_ne_zero (c : QuasiCharacter G) (g : G) : c.eval g ≠ 0 :=
  Units.ne_zero (c g)

theorem continuous_eval (c : QuasiCharacter G) : Continuous c.eval :=
  Units.continuous_val.comp c.continuous

/-- Embed a unitary character `ω : PontryaginDual G` as a continuous quasi-character `G →ₜ* ℂˣ`. -/
def ofPontryagin [IsTopologicalGroup G] (ω : PontryaginDual G) : QuasiCharacter G where
  toFun g := Units.mk0 (ω g : ℂ) (Circle.coe_ne_zero (ω g))
  map_one' := by
    apply Units.ext
    change ((ω 1 : Circle) : ℂ) = 1
    simp
  map_mul' g₁ g₂ := by
    apply Units.ext
    change ((ω (g₁ * g₂) : Circle) : ℂ) = (ω g₁ : ℂ) * (ω g₂ : ℂ)
    simp
  continuous_toFun := by
    refine Units.continuous_iff.mpr ⟨continuous_subtype_val.comp ω.continuous, ?_⟩
    have h : (fun g : G ↦ ((ω g : ℂ)⁻¹)) = fun g ↦ (ω g⁻¹ : ℂ) := by
      ext g
      simp
    change Continuous (fun g : G ↦ ((ω g : ℂ)⁻¹))
    rw [h]
    exact continuous_subtype_val.comp (ω.continuous.comp continuous_inv)

@[simp, grind =]
theorem eval_ofPontryagin [IsTopologicalGroup G] (ω : PontryaginDual G) (g : G) :
    (ofPontryagin ω).eval g = (ω g : ℂ) := rfl

/-- Pointwise multiplication of continuous quasi-characters. -/
def mul (c₁ c₂ : QuasiCharacter G) : QuasiCharacter G where
  toFun g := c₁ g * c₂ g
  map_one' := by simp
  map_mul' g₁ g₂ := by
    simp only [map_mul]
    exact mul_mul_mul_comm _ _ _ _
  continuous_toFun := c₁.continuous.mul c₂.continuous

@[simp, grind =]
theorem eval_mul_apply (c₁ c₂ : QuasiCharacter G) (g : G) :
    (c₁.mul c₂).eval g = c₁.eval g * c₂.eval g := rfl

end QuasiCharacter

/-- An **$\mathbb{R}_{>0}$-modulated locally compact abelian group**: a Hausdorff locally compact
second-countable abelian group `G` equipped with a continuous, proper, surjective module
`norm : G →ₜ* ℝ≥0ˣ` and a continuous homomorphic section `sectionHom : ℝ≥0ˣ →ₜ* G`. -/
structure ModulatedGroup (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] where
  /-- The module `|·|_G : G →ₜ* ℝ≥0ˣ`. -/
  norm : G →ₜ* ℝ≥0ˣ
  /-- The module is a proper map (in particular its kernel `G₁` is compact). -/
  isProper_norm : IsProperMap norm
  /-- The module is surjective onto `ℝ≥0ˣ`. -/
  surjective_norm : Function.Surjective norm
  /-- A chosen continuous homomorphic section `τ : ℝ≥0ˣ →ₜ* G` of `norm`. -/
  sectionHom : ℝ≥0ˣ →ₜ* G
  /-- Right-inverse identity `|τ(t)|_G = t`. -/
  norm_sectionHom : ∀ t : ℝ≥0ˣ, norm (sectionHom t) = t

namespace ModulatedGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

/-- Positive real value of the module `|g|_G`. -/
def normVal (M : ModulatedGroup G) (g : G) : ℝ := posRealVal (M.norm g)

theorem normVal_def (M : ModulatedGroup G) (g : G) :
    M.normVal g = posRealVal (M.norm g) := rfl

@[simp, grind =]
theorem normVal_one (M : ModulatedGroup G) : M.normVal 1 = 1 := by
  simp [normVal]

@[simp, grind =]
theorem normVal_mul (M : ModulatedGroup G) (g₁ g₂ : G) :
    M.normVal (g₁ * g₂) = M.normVal g₁ * M.normVal g₂ := by
  simp [normVal]

@[simp, grind =]
theorem normVal_inv (M : ModulatedGroup G) (g : G) :
    M.normVal g⁻¹ = (M.normVal g)⁻¹ := by
  simp [normVal]

theorem normVal_pos (M : ModulatedGroup G) (g : G) : 0 < M.normVal g :=
  posRealVal_pos (M.norm g)

theorem normVal_ne_zero (M : ModulatedGroup G) (g : G) : M.normVal g ≠ 0 :=
  (M.normVal_pos g).ne'

theorem continuous_normVal (M : ModulatedGroup G) : Continuous M.normVal :=
  continuous_posRealVal.comp M.norm.continuous

@[simp, grind =]
theorem normVal_sectionHom (M : ModulatedGroup G) (t : ℝ≥0ˣ) :
    M.normVal (M.sectionHom t) = posRealVal t := by
  simp [normVal, M.norm_sectionHom]

/-- The norm-one kernel subgroup `G₁ := ker(|·|_G)`. -/
def normOne (M : ModulatedGroup G) : Subgroup G := M.norm.toMonoidHom.ker

@[simp, grind =]
theorem mem_normOne_iff (M : ModulatedGroup G) {g : G} :
    g ∈ M.normOne ↔ M.norm g = 1 := Iff.rfl

/-- `G₁` is a closed subgroup of `G`. -/
theorem isClosed_normOne (M : ModulatedGroup G) : IsClosed (M.normOne : Set G) :=
  isClosed_singleton.preimage M.norm.continuous

/-- `G₁` is compact, since `|·|_G` is proper and `{1}` is compact. -/
theorem isCompact_normOne (M : ModulatedGroup G) : IsCompact (M.normOne : Set G) :=
  M.isProper_norm.isCompact_preimage isCompact_singleton

/-- `CompactSpace` instance on `M.normOne`. -/
instance compactSpace_normOne (M : ModulatedGroup G) : CompactSpace M.normOne :=
  isCompact_iff_compactSpace.mp M.isCompact_normOne

/-- The `G₁`-component of `g` relative to the section `τ`, namely `g * (τ |g|_G)⁻¹`. -/
def normOnePart (M : ModulatedGroup G) (g : G) : M.normOne :=
  ⟨g * (M.sectionHom (M.norm g))⁻¹, by
    rw [mem_normOne_iff, map_mul, map_inv, M.norm_sectionHom, mul_inv_cancel]⟩

@[simp, grind =]
theorem coe_normOnePart (M : ModulatedGroup G) (g : G) :
    (M.normOnePart g : G) = g * (M.sectionHom (M.norm g))⁻¹ := rfl

/-- Decomposition identity `g = τ(|g|_G) * normOnePart g`. -/
theorem sectionHom_mul_normOnePart (M : ModulatedGroup G) (g : G) :
    M.sectionHom (M.norm g) * (M.normOnePart g : G) = g := by
  simp [mul_left_comm, mul_inv_cancel]

/-- Topological group isomorphism `G ≃ₜ* ℝ≥0ˣ × G₁` induced by the section `τ`, sending
`g ↦ (|g|_G, g · τ(|g|_G)⁻¹)` with inverse `(t, u) ↦ τ(t) · u`. -/
def splitEquiv (M : ModulatedGroup G) : G ≃ₜ* ℝ≥0ˣ × M.normOne where
  toFun g := (M.norm g, M.normOnePart g)
  invFun p := M.sectionHom p.1 * (p.2 : G)
  left_inv g := M.sectionHom_mul_normOnePart g
  right_inv p := by
    have hp : M.norm (p.2 : G) = 1 := p.2.2
    ext
    · simp [M.norm_sectionHom, hp]
    · simp [coe_normOnePart, M.norm_sectionHom, hp]
  map_mul' g₁ g₂ := by
    refine Prod.ext (map_mul M.norm g₁ g₂) ?_
    ext
    simp only [Prod.snd_mul, Subgroup.coe_mul, coe_normOnePart, map_mul, mul_inv]
    exact mul_mul_mul_comm g₁ g₂ _ _
  continuous_toFun :=
    M.norm.continuous.prodMk
      ((continuous_id.mul (M.sectionHom.continuous.comp M.norm.continuous).inv).subtype_mk _)
  continuous_invFun :=
    (M.sectionHom.continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)

@[simp, grind =]
theorem splitEquiv_apply_fst (M : ModulatedGroup G) (g : G) :
    (M.splitEquiv g).1 = M.norm g := rfl

@[simp, grind =]
theorem coe_splitEquiv_apply_snd (M : ModulatedGroup G) (g : G) :
    ((M.splitEquiv g).2 : G) = g * (M.sectionHom (M.norm g))⁻¹ := rfl

@[simp, grind =]
theorem splitEquiv_symm_apply (M : ModulatedGroup G) (p : ℝ≥0ˣ × M.normOne) :
    M.splitEquiv.symm p = M.sectionHom p.1 * (p.2 : G) := rfl

/-- Left translation by `γ ∈ G` corresponds under `splitEquiv` to coordinatewise multiplication by
`(|γ|_G, γ · τ(|γ|_G)⁻¹)`. -/
theorem splitEquiv_mul_left (M : ModulatedGroup G) (γ g : G) :
    M.splitEquiv (γ * g) = (M.norm γ * M.norm g, M.normOnePart γ * M.normOnePart g) := by
  ext
  · simp
  · simp [coe_normOnePart, mul_mul_mul_comm]

/-- Decomposition of an element `π` with `|π|_G = q⁻¹` into `(q⁻¹, u) ∈ ℝ≥0ˣ × G₁`, where
`u = τ(q) * π ∈ G₁`. -/
theorem normOnePart_of_norm_eq_inv (M : ModulatedGroup G) {π : G} {q : ℝ≥0ˣ}
    (hπ : M.norm π = q⁻¹) :
    (M.normOnePart π : G) = M.sectionHom q * π := by
  rw [coe_normOnePart, hπ, map_inv, inv_inv, mul_comm]

/-- Complex power quasi-character `|·|_G^s : G →ₜ* ℂˣ`. -/
def normPow (M : ModulatedGroup G) (s : ℂ) : QuasiCharacter G :=
  (posRealCpowHom s).comp M.norm

@[simp, grind =]
theorem eval_normPow (M : ModulatedGroup G) (s : ℂ) (g : G) :
    (M.normPow s).eval g = (M.normVal g : ℂ) ^ s := rfl

/-- Complex shift action on `QuasiCharacter G`: `s ↦ (g ↦ |g|_G^s * c(g))`. -/
def shiftQuasiChar (M : ModulatedGroup G) (s : ℂ) (c : QuasiCharacter G) : QuasiCharacter G :=
  (M.normPow s).mul c

@[simp, grind =]
theorem eval_shiftQuasiChar (M : ModulatedGroup G) (s : ℂ) (c : QuasiCharacter G) (g : G) :
    (M.shiftQuasiChar s c).eval g = (M.normVal g : ℂ) ^ s * c.eval g := rfl

/-- Every continuous quasi-character of `G` has unit modulus on the compact subgroup `G₁`. -/
theorem norm_eval_normOne_eq_one (M : ModulatedGroup G) (c : QuasiCharacter G) (u : M.normOne) :
    ‖c.eval u‖ = 1 := by
  have hbdd : ∃ C : ℝ, ∀ n : ℤ, ‖c.eval (u ^ n : M.normOne)‖ ≤ C := by
    have hcomp : IsCompact (Set.range fun v : M.normOne ↦ ‖c.eval v‖) :=
      isCompact_range (continuous_norm.comp (c.continuous_eval.comp continuous_subtype_val))
    obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall 0
    refine ⟨C, fun n ↦ ?_⟩
    have hmem := hC ⟨u ^ n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      at hmem
    exact hmem
  obtain ⟨C, hC⟩ := hbdd
  have hpow : ∀ n : ℤ, ‖c.eval u‖ ^ n ≤ C := fun n ↦ by
    have h1 : (c.eval (u ^ n : M.normOne)) = (c.eval u) ^ n := by
      simp [QuasiCharacter.eval]
    rw [← norm_zpow, ← h1]
    exact hC n
  have hpos : 0 < ‖c.eval u‖ := norm_pos_iff.mpr (c.eval_ne_zero u)
  have hbernoulli : ∀ {r : ℝ}, 1 < r → ∃ n : ℕ, C < r ^ n := fun {r} hr ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (C / (r - 1))
    refine ⟨n, ?_⟩
    have h1 : (1 : ℝ) + (n : ℝ) * (r - 1) ≤ r ^ n :=
      one_add_mul_sub_le_pow (by linarith) n
    have h2 : C < (n : ℝ) * (r - 1) := (div_lt_iff₀ (sub_pos.mpr hr)).mp hn
    linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hgt1 : 1 < ‖c.eval u‖⁻¹ := (one_lt_inv₀ hpos).mpr hlt
    obtain ⟨n, hn⟩ := hbernoulli hgt1
    have hle := hpow (-(n : ℤ))
    rw [zpow_neg, zpow_natCast, ← inv_pow] at hle
    linarith
  · obtain ⟨n, hn⟩ := hbernoulli hgt
    have hle := hpow (n : ℤ)
    rw [zpow_natCast] at hle
    linarith

/-- Restrict a continuous quasi-character of `G` to a unitary character of the compact subgroup
`G₁` (every continuous homomorphism from a compact group to `ℂˣ` lands in the unit circle). -/
def restrictNormOne (M : ModulatedGroup G) (c : QuasiCharacter G) : PontryaginDual M.normOne :=
  { toFun := fun u ↦ ⟨c.eval u, (mem_sphere_zero_iff_norm).mpr (M.norm_eval_normOne_eq_one c u)⟩
    map_one' := by
      ext
      exact c.eval_one
    map_mul' := fun u₁ u₂ ↦ by
      ext
      exact c.eval_mul u₁ u₂
    continuous_toFun :=
      (c.continuous_eval.comp continuous_subtype_val).subtype_mk _ }

@[simp, grind =]
theorem coe_restrictNormOne_apply (M : ModulatedGroup G) (c : QuasiCharacter G) (u : M.normOne) :
    ((M.restrictNormOne c u : Circle) : ℂ) = c.eval u := rfl

/-- Canonical quasi-character of `G` built from `(s, ω) ∈ ℂ × PontryaginDual G₁`:
`g ↦ |g|_G^s * ω(g · τ(|g|_G)⁻¹)`. -/
def mkQuasiChar (M : ModulatedGroup G) (s : ℂ) (ω : PontryaginDual M.normOne) :
    QuasiCharacter G where
  toFun g := M.normPow s g * QuasiCharacter.ofPontryagin ω (M.normOnePart g)
  map_one' := by
    apply Units.ext
    change ((M.normPow s 1 : ℂˣ) : ℂ) *
      ((QuasiCharacter.ofPontryagin ω (M.normOnePart 1) : ℂˣ) : ℂ) = 1
    have h1 : M.normOnePart 1 = 1 := by ext; simp [coe_normOnePart]
    rw [h1]
    simp
  map_mul' g₁ g₂ := by
    have hpart : M.normOnePart (g₁ * g₂) = M.normOnePart g₁ * M.normOnePart g₂ := by
      ext
      simp only [Subgroup.coe_mul, coe_normOnePart, map_mul, mul_inv]
      exact mul_mul_mul_comm g₁ g₂ _ _
    rw [map_mul, hpart, map_mul]
    exact mul_mul_mul_comm _ _ _ _
  continuous_toFun :=
    (M.normPow s).continuous.mul
      ((QuasiCharacter.ofPontryagin ω).continuous.comp
        ((continuous_id.mul (M.sectionHom.continuous.comp M.norm.continuous).inv).subtype_mk _))

@[simp, grind =]
theorem eval_mkQuasiChar (M : ModulatedGroup G) (s : ℂ) (ω : PontryaginDual M.normOne) (g : G) :
    (M.mkQuasiChar s ω).eval g = (M.normVal g : ℂ) ^ s * (ω (M.normOnePart g) : ℂ) := rfl

theorem eval_mkQuasiChar_sectionHom (M : ModulatedGroup G) (s : ℂ)
    (ω : PontryaginDual M.normOne) (t : ℝ≥0ˣ) :
    (M.mkQuasiChar s ω).eval (M.sectionHom t) = (posRealVal t : ℂ) ^ s := by
  have h1 : M.normOnePart (M.sectionHom t) = 1 := by
    ext
    simp [coe_normOnePart, M.norm_sectionHom]
  simp [eval_mkQuasiChar, h1]

theorem eval_mkQuasiChar_normOne (M : ModulatedGroup G) (s : ℂ)
    (ω : PontryaginDual M.normOne) (u : M.normOne) :
    (M.mkQuasiChar s ω).eval u = (ω u : ℂ) := by
  have hn : M.norm (u : G) = 1 := u.2
  have hnv : M.normVal (u : G) = 1 := by simp [normVal, hn]
  have h1 : M.normOnePart (u : G) = u := by
    ext
    simp [coe_normOnePart, hn]
  rw [eval_mkQuasiChar, hnv, h1]
  simp

@[simp, grind =]
theorem restrictNormOne_mkQuasiChar (M : ModulatedGroup G) (s : ℂ)
    (ω : PontryaginDual M.normOne) :
    M.restrictNormOne (M.mkQuasiChar s ω) = ω := by
  ext u
  exact M.eval_mkQuasiChar_normOne s ω u

/-- Shifting `mkQuasiChar s₀ ω` by `s` adds `s` to the complex coordinate:
`|·|_G^s · mkQuasiChar s₀ ω = mkQuasiChar (s + s₀) ω`. -/
theorem shiftQuasiChar_mkQuasiChar (M : ModulatedGroup G) (s s₀ : ℂ)
    (ω : PontryaginDual M.normOne) :
    M.shiftQuasiChar s (M.mkQuasiChar s₀ ω) = M.mkQuasiChar (s + s₀) ω := by
  apply ContinuousMonoidHom.ext
  intro g
  apply Units.ext
  change (M.shiftQuasiChar s (M.mkQuasiChar s₀ ω)).eval g = (M.mkQuasiChar (s + s₀) ω).eval g
  simp only [eval_shiftQuasiChar, eval_mkQuasiChar, ← mul_assoc]
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (M.normVal_ne_zero g))]

/-- Every unitary character `χ : PontryaginDual G` determines a unique real frequency `x₀ : ℝ` on
the section `τ` such that `χ(τ(t)) = t^{i x₀}` for all `t ∈ ℝ≥0ˣ`. -/
theorem exists_real_unitary_section_exponent (M : ModulatedGroup G) (χ : PontryaginDual G) :
    ∃! x₀ : ℝ, ∀ t : ℝ≥0ˣ,
      (χ (M.sectionHom t) : ℂ) = (posRealVal t : ℂ) ^ ((x₀ : ℂ) * Complex.I) := by
  let ψ : ℝ → Circle := fun u ↦ χ (M.sectionHom (posRealExp u))
  have hψ_cont : Continuous ψ :=
    χ.continuous.comp (M.sectionHom.continuous.comp continuous_posRealExp)
  have hψ_zero : ψ 0 = 1 := by simp [ψ]
  have hψ_add : ∀ u v : ℝ, ψ (u + v) = ψ u * ψ v := fun u v ↦ by
    simp [ψ, posRealExp_add, map_mul]
  have hcont0 : Tendsto (fun u : ℝ ↦ (ψ u : ℂ)) (𝓝 0) (𝓝 1) := by
    have h0 : Tendsto (fun u : ℝ ↦ (ψ u : ℂ)) (𝓝 0) (𝓝 (ψ 0 : ℂ)) :=
      (continuous_subtype_val.comp hψ_cont).tendsto (0 : ℝ)
    rwa [hψ_zero, Circle.coe_one] at h0
  have hball : ∀ᶠ u in 𝓝 (0 : ℝ), ‖(ψ u : ℂ) - 1‖ < 1 := by
    have := hcont0.eventually (Metric.ball_mem_nhds (1 : ℂ) zero_lt_one)
    filter_upwards [this] with u hu
    simpa [Metric.mem_ball, dist_eq_norm] using hu
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hball
  have hre_pos : ∀ u : ℝ, |u| < δ → 0 < (ψ u : ℂ).re := fun u hu ↦ by
    have hnorm := hδ (by simpa [Real.dist_eq] using hu)
    have hunit : ‖(ψ u : ℂ)‖ = 1 := Circle.norm_coe (ψ u)
    have hsq : ‖(ψ u : ℂ) - 1‖ ^ 2 = 2 - 2 * (ψ u : ℂ).re := by
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one]
      have h1 : Complex.normSq (ψ u : ℂ) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hunit, one_pow]
      rw [h1]
      simp
      ring
    have hlt1 : ‖(ψ u : ℂ) - 1‖ ^ 2 < 1 := by nlinarith [norm_nonneg ((ψ u : ℂ) - 1)]
    linarith
  have harg_half : ∀ u : ℝ, |u| < δ → |Complex.arg (ψ u : ℂ)| < Real.pi / 2 := fun u hu ↦
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hre_pos u hu))
  have hexp_arg : ∀ u : ℝ,
      Complex.exp ((Complex.arg (ψ u : ℂ) : ℂ) * Complex.I) = (ψ u : ℂ) := by
    intro u
    have h := Complex.norm_mul_exp_arg_mul_I (ψ u : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    exact h
  have harg_add : ∀ u v : ℝ, |u| < δ / 2 → |v| < δ / 2 →
      Complex.arg (ψ (u + v) : ℂ) = Complex.arg (ψ u : ℂ) + Complex.arg (ψ v : ℂ) := by
    intro u v hu hv
    have hu' : |u| < δ := by linarith
    have hv' : |v| < δ := by linarith
    have hsum_mem : Complex.arg (ψ u : ℂ) + Complex.arg (ψ v : ℂ) ∈ Set.Ioc (-Real.pi) Real.pi := by
      have ha := abs_lt.mp (harg_half u hu')
      have hb := abs_lt.mp (harg_half v hv')
      exact ⟨by linarith, by linarith⟩
    have hcexp : Complex.exp
        (((Complex.arg (ψ u : ℂ) + Complex.arg (ψ v : ℂ) : ℝ) : ℂ) * Complex.I) =
        (ψ (u + v) : ℂ) := by
      push_cast
      rw [add_mul, Complex.exp_add, hexp_arg, hexp_arg, hψ_add, Circle.coe_mul]
    rw [← hcexp, Complex.arg_exp_mul_I]
    exact Real.Angle.toReal_coe_eq_self_iff.mpr hsum_mem
  let r : ℝ := δ / 4
  have hr_pos : 0 < r := by positivity
  have hr_lt_half : r < δ / 2 := by dsimp [r]; linarith
  let x₀ : ℝ := Complex.arg (ψ r) / r
  have hdyad_pos : ∀ n : ℕ, Complex.arg (ψ (r / 2 ^ n) : ℂ) = x₀ * (r / 2 ^ n) := by
    intro n
    induction n with
    | zero =>
      simp [x₀, div_mul_cancel₀ _ hr_pos.ne']
    | succ k ih =>
      have hhalf : r / 2 ^ (k + 1) + r / 2 ^ (k + 1) = r / 2 ^ k := by
        rw [pow_succ]
        ring
      have hlt : |r / 2 ^ (k + 1)| < δ / 2 := by
        rw [abs_of_pos (by positivity)]
        have hpow : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
        have hle : r / 2 ^ (k + 1) ≤ r := div_le_self hr_pos.le hpow
        exact hle.trans_lt hr_lt_half
      have hadd := harg_add (r / 2 ^ (k + 1)) (r / 2 ^ (k + 1)) hlt hlt
      rw [hhalf, ih] at hadd
      have : x₀ * (r / 2 ^ (k + 1)) = x₀ * (r / 2 ^ k) / 2 := by
        rw [pow_succ]; ring
      linarith
  have hdyad : ∀ (n : ℕ) (k : ℤ),
      (ψ ((k : ℝ) * (r / 2 ^ n)) : ℂ) =
        Complex.exp (((x₀ * ((k : ℝ) * (r / 2 ^ n)) : ℝ) : ℂ) * Complex.I) := by
    intro n k
    have hmul_nat : ∀ (u : ℝ) (m : ℕ), (ψ ((m : ℝ) * u) : ℂ) = (ψ u : ℂ) ^ m := by
      intro u m
      induction m with
      | zero => simp [hψ_zero]
      | succ m ih =>
        rw [Nat.cast_succ, add_mul, one_mul, hψ_add, Circle.coe_mul, ih, pow_succ]
    have hmul_neg : ∀ u : ℝ, (ψ (-u) : ℂ) = (ψ u : ℂ)⁻¹ := by
      intro u
      have h0 : ψ (-u) * ψ u = 1 := by rw [← hψ_add, neg_add_cancel, hψ_zero]
      have h0c : (ψ (-u) : ℂ) * (ψ u : ℂ) = 1 := by
        rw [← Circle.coe_mul, h0, Circle.coe_one]
      exact eq_inv_of_mul_eq_one_left h0c
    have hmul_z : ∀ (u : ℝ) (m : ℤ), (ψ ((m : ℝ) * u) : ℂ) = (ψ u : ℂ) ^ m := by
      intro u m
      cases m with
      | ofNat m =>
        simpa using hmul_nat u m
      | negSucc m =>
        have heq : ((Int.negSucc m : ℤ) : ℝ) * u = -(((m + 1 : ℕ) : ℝ) * u) := by
          push_cast; ring
        rw [heq, hmul_neg, hmul_nat u (m + 1), zpow_negSucc]
    rw [hmul_z, ← hexp_arg, hdyad_pos n, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hall : ∀ u : ℝ, (ψ u : ℂ) = Complex.exp (((x₀ * u : ℝ) : ℂ) * Complex.I) := by
    intro u
    let seq : ℕ → ℝ := fun n ↦ ((⌊u / (r / 2 ^ n)⌋ : ℤ) : ℝ) * (r / 2 ^ n)
    have hseq_tendsto : Tendsto seq atTop (𝓝 u) := by
      refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (r / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have hstep_pos : 0 < r / 2 ^ n := by positivity
      have hfl := Int.floor_le (u / (r / 2 ^ n))
      have hfl2 := Int.lt_floor_add_one (u / (r / 2 ^ n))
      have hdiff_nonpos : seq n - u ≤ 0 := by
        dsimp [seq]
        have hle := mul_le_mul_of_nonneg_right hfl hstep_pos.le
        rw [div_mul_cancel₀ _ hstep_pos.ne'] at hle
        linarith
      have hdiff_gt : -(r / 2 ^ n) < seq n - u := by
        dsimp [seq]
        have := mul_lt_mul_of_pos_right hfl2 hstep_pos
        rw [div_mul_cancel₀ _ hstep_pos.ne', add_mul, one_mul] at this
        linarith
      rw [abs_of_nonpos hdiff_nonpos]
      have hpow_gt : (N : ℝ) < (2 : ℝ) ^ n := by
        calc (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          _ < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have hr_lt : r / 2 ^ n < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hε).mp hN
        nlinarith
      linarith
    have hlhs : Tendsto (fun n ↦ (ψ (seq n) : ℂ)) atTop (𝓝 (ψ u : ℂ)) :=
      ((continuous_subtype_val.comp hψ_cont).tendsto u).comp hseq_tendsto
    have hrhs : Tendsto (fun n ↦ Complex.exp (((x₀ * seq n : ℝ) : ℂ) * Complex.I)) atTop
        (𝓝 (Complex.exp (((x₀ * u : ℝ) : ℂ) * Complex.I))) := by
      have hcont : Continuous (fun v : ℝ ↦ Complex.exp (((x₀ * v : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const)
      exact (hcont.tendsto u).comp hseq_tendsto
    have heq : ∀ n, (ψ (seq n) : ℂ) = Complex.exp (((x₀ * seq n : ℝ) : ℂ) * Complex.I) :=
      fun n ↦ hdyad n ⌊u / (r / 2 ^ n)⌋
    exact tendsto_nhds_unique hlhs (hrhs.congr (fun n ↦ (heq n).symm))
  refine ⟨x₀, fun t ↦ ?_, fun x₁ hx₁ ↦ ?_⟩
  · have h := hall (posRealLog t)
    dsimp [ψ] at h
    rw [posRealExp_posRealLog] at h
    rw [h, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (posRealVal_ne_zero t)),
      ← Complex.ofReal_log (posRealVal_pos t).le]
    push_cast [posRealLog]
    ring_nf
  · have hdiff : ∀ u : ℝ, Complex.exp (((x₁ - x₀ : ℝ) : ℂ) * (u : ℂ) * Complex.I) = 1 := by
      intro u
      have h1 := hx₁ (posRealExp u)
      have h0 := hall u
      dsimp [ψ] at h0
      rw [posRealVal_posRealExp] at h1
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
        ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp] at h1
      have heq : Complex.exp (((x₁ * u : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((x₀ * u : ℝ) : ℂ) * Complex.I) := by
        rw [← h0, h1]
        congr 1
        push_cast
        ring
      rw [show ((x₁ - x₀ : ℝ) : ℂ) * (u : ℂ) * Complex.I =
          ((x₁ * u : ℝ) : ℂ) * Complex.I - ((x₀ * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
    by_contra hne
    have hpi := hdiff (Real.pi / (x₁ - x₀))
    have hsimp : ((x₁ - x₀ : ℝ) : ℂ) * ((Real.pi / (x₁ - x₀) : ℝ) : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I := by
      have hne' : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hne
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hne']
    rw [hsimp, Complex.exp_pi_mul_I] at hpi
    norm_num at hpi

/-- The unique real frequency `x₀ : ℝ` associated to a unitary character `χ : PontryaginDual G`
along the section `τ`, satisfying `χ(τ(t)) = t^{i x₀}` for all `t ∈ ℝ≥0ˣ`. -/
def unitarySectionFreq (M : ModulatedGroup G) (χ : PontryaginDual G) : ℝ :=
  (M.exists_real_unitary_section_exponent χ).choose

/-- Fundamental identity `χ(τ(t)) = t^{i x₀}` for `x₀ = M.unitarySectionFreq χ`. -/
theorem coe_unitary_sectionHom_eq_cpow (M : ModulatedGroup G) (χ : PontryaginDual G)
    (t : ℝ≥0ˣ) :
    (χ (M.sectionHom t) : ℂ) = (posRealVal t : ℂ) ^ ((M.unitarySectionFreq χ : ℂ) * Complex.I) :=
  (M.exists_real_unitary_section_exponent χ).choose_spec.1 t

/-- Factorization of a unitary character `χ : PontryaginDual G` along the splitting `G ≃ ℝ≥0ˣ × G₁`:
`χ(g) = |g|_G^{i x₀} · χ(g · τ(|g|_G)⁻¹)`. -/
theorem coe_unitary_eq_normPow_mul_restrict (M : ModulatedGroup G) (χ : PontryaginDual G) (g : G) :
    (χ g : ℂ) = (M.normVal g : ℂ) ^ ((M.unitarySectionFreq χ : ℂ) * Complex.I) *
      (χ (M.normOnePart g : G) : ℂ) := by
  have hg := M.sectionHom_mul_normOnePart g
  conv_lhs => rw [← hg, map_mul, Circle.coe_mul]
  rw [M.coe_unitary_sectionHom_eq_cpow]
  rfl

/-- Key algebraic identity from Section 4.4.1 (item (5)): for any unitary character
`χ : PontryaginDual G` with restriction `ω = χ|_{G₁}` and section frequency `x₀`, and any `π ∈ G`
with `|π|_G = q⁻¹` and `G₁`-component `u = τ(q) · π ∈ G₁`,
`χ(π) · q^{-s + i x₀} = ω(u) · q^{-s}`. -/
theorem unitary_mul_cpow_shift_eq (M : ModulatedGroup G) (χ : PontryaginDual G)
    {π : G} {q : ℝ≥0ˣ} (hπ : M.norm π = q⁻¹) (s : ℂ) :
    (χ π : ℂ) * (posRealVal q : ℂ) ^ (-s + (M.unitarySectionFreq χ : ℂ) * Complex.I) =
      (χ (M.normOnePart π : G) : ℂ) * (posRealVal q : ℂ) ^ (-s) := by
  have hq0 : (posRealVal q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (posRealVal_ne_zero q)
  have hχπ := M.coe_unitary_eq_normPow_mul_restrict χ π
  rw [hχπ, normVal, hπ, posRealVal_inv, Complex.ofReal_inv,
    Complex.inv_cpow_eq_ite, ite_eq_right (by
      rw [Complex.arg_ofReal_of_nonneg (posRealVal_pos q).le]
      exact Real.pi_ne_zero.symm)]
  rw [Complex.cpow_add _ _ hq0]
  have hpow_ne : (posRealVal q : ℂ) ^ ((M.unitarySectionFreq χ : ℂ) * Complex.I) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hcancel :
      ((posRealVal q : ℂ) ^ ((M.unitarySectionFreq χ : ℂ) * Complex.I))⁻¹ *
        (posRealVal q : ℂ) ^ ((M.unitarySectionFreq χ : ℂ) * Complex.I) = 1 :=
    inv_mul_cancel₀ hpow_ne
  calc ((posRealVal q : ℂ) ^ ((M.unitarySectionFreq χ : ℂ) * Complex.I))⁻¹ *
        (χ (M.normOnePart π : G) : ℂ) *
        ((posRealVal q : ℂ) ^ (-s) *
          (posRealVal q : ℂ) ^ ((M.unitarySectionFreq χ : ℂ) * Complex.I))
      = (χ (M.normOnePart π : G) : ℂ) * (posRealVal q : ℂ) ^ (-s) *
          (((posRealVal q : ℂ) ^ ((M.unitarySectionFreq χ : ℂ) * Complex.I))⁻¹ *
            (posRealVal q : ℂ) ^ ((M.unitarySectionFreq χ : ℂ) * Complex.I)) := by ring
    _ = (χ (M.normOnePart π : G) : ℂ) * (posRealVal q : ℂ) ^ (-s) := by rw [hcancel, mul_one]

/-- In quasi-character form,
`ofPontryagin χ = mkQuasiChar (i x₀) (restrictNormOne (ofPontryagin χ))`. -/
theorem ofPontryagin_eq_mkQuasiChar (M : ModulatedGroup G) (χ : PontryaginDual G) :
    QuasiCharacter.ofPontryagin χ =
      M.mkQuasiChar ((M.unitarySectionFreq χ : ℂ) * Complex.I)
        (M.restrictNormOne (QuasiCharacter.ofPontryagin χ)) := by
  apply ContinuousMonoidHom.ext
  intro g
  apply Units.ext
  change (QuasiCharacter.ofPontryagin χ).eval g =
    (M.mkQuasiChar ((M.unitarySectionFreq χ : ℂ) * Complex.I)
      (M.restrictNormOne (QuasiCharacter.ofPontryagin χ))).eval g
  simpa only [QuasiCharacter.eval_ofPontryagin, eval_mkQuasiChar, coe_restrictNormOne_apply] using
    M.coe_unitary_eq_normPow_mul_restrict χ g

/-! ### Pushforward product Haar measure on `G` -/

section ProductHaar

variable [MeasurableSpace G]

/-- The pushforward product Haar measure `μ = (splitEquiv.symm)_* (dt/t ⊗ μ₁)` on `G` associated
to a finite Borel Haar measure `μ₁` on the compact group `G₁` (allowing arbitrary positive volume
`μ₁(G₁) > 0`, not necessarily `1`). -/
def productHaar (M : ModulatedGroup G) (μ₁ : Measure M.normOne) : Measure G :=
  (posRealHaar.prod μ₁).map M.splitEquiv.symm

theorem productHaar_def (M : ModulatedGroup G) (μ₁ : Measure M.normOne) :
    M.productHaar μ₁ = (posRealHaar.prod μ₁).map M.splitEquiv.symm := rfl

variable [BorelSpace G]

/-- Measurable embedding of `M.splitEquiv.symm : ℝ≥0ˣ × G₁ → G`. -/
theorem measurableEmbedding_splitEquiv_symm (M : ModulatedGroup G) :
    MeasurableEmbedding M.splitEquiv.symm :=
  M.splitEquiv.symm.toHomeomorph.measurableEmbedding

/-- Integration against `M.productHaar μ₁` reduces to iterated integration over `ℝ≥0ˣ` (with `dt/t`)
and `G₁` (with `μ₁`). -/
theorem integral_productHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ModulatedGroup G) (μ₁ : Measure M.normOne) [SFinite μ₁]
    {f : G → E} (hf : Integrable f (M.productHaar μ₁)) :
    ∫ g, f g ∂(M.productHaar μ₁) =
      ∫ t, ∫ u, f (M.sectionHom t * (u : G)) ∂μ₁ ∂posRealHaar := by
  rw [productHaar_def, M.measurableEmbedding_splitEquiv_symm.integral_map]
  have hf' : Integrable (fun p : ℝ≥0ˣ × M.normOne ↦ f (M.splitEquiv.symm p))
      (posRealHaar.prod μ₁) :=
    (M.measurableEmbedding_splitEquiv_symm.integrable_map_iff).mp hf
  rw [MeasureTheory.integral_prod _ hf']
  rfl

/-- `M.productHaar μ₁` is left-invariant whenever `μ₁` is left-invariant on `G₁`. -/
theorem isMulLeftInvariant_productHaar (M : ModulatedGroup G) (μ₁ : Measure M.normOne)
    [SFinite μ₁] [μ₁.IsMulLeftInvariant] :
    (M.productHaar μ₁).IsMulLeftInvariant := by
  refine ⟨fun γ ↦ ?_⟩
  have hmeas_symm : Measurable (⇑M.splitEquiv.symm) :=
    M.measurableEmbedding_splitEquiv_symm.measurable
  rw [productHaar_def, Measure.map_map (measurable_const_mul γ) hmeas_symm]
  have hcomp : (γ * ·) ∘ (⇑M.splitEquiv.symm) =
      (⇑M.splitEquiv.symm) ∘ Prod.map (M.norm γ * ·) (M.normOnePart γ * ·) := by
    ext ⟨t, u⟩
    simp only [Function.comp_apply, Prod.map_apply, splitEquiv_symm_apply, Subgroup.coe_mul,
      coe_normOnePart, map_mul]
    calc γ * (M.sectionHom t * (u : G))
        = (M.sectionHom (M.norm γ) * (M.sectionHom (M.norm γ))⁻¹) *
            (γ * (M.sectionHom t * (u : G))) := by rw [mul_inv_cancel, one_mul]
      _ = M.sectionHom (M.norm γ) * M.sectionHom t *
            (γ * (M.sectionHom (M.norm γ))⁻¹ * (u : G)) := by ac_rfl
  rw [hcomp, ← Measure.map_map hmeas_symm
    ((measurable_const_mul (M.norm γ)).prodMap (measurable_const_mul (M.normOnePart γ))),
    ← Measure.map_prod_map _ _ (measurable_const_mul (M.norm γ))
      (measurable_const_mul (M.normOnePart γ)),
    map_mul_left_eq_self, map_mul_left_eq_self]

/-- Volume of the compact subgroup `G₁` under `μ₁`, as a real number. -/
def normOneVolume (M : ModulatedGroup G) (μ₁ : Measure M.normOne) : ℝ :=
  μ₁.real Set.univ

omit [BorelSpace G] in
theorem normOneVolume_def (M : ModulatedGroup G) (μ₁ : Measure M.normOne) :
    M.normOneVolume μ₁ = μ₁.real Set.univ := rfl

/-- On a `G₁`-equivariant function `ϕ(τ(t) u) = ω(u)⁻¹ · ϕ(τ(t))` integrated against a
quasi-character `|·|_G^s · ω`, the `G₁` integral factors out as `μ₁(G₁) · ∫ ϕ(τ(t)) t^s dt/t`. -/
theorem integral_productHaar_isotypic_eq (M : ModulatedGroup G) (μ₁ : Measure M.normOne)
    [IsFiniteMeasure μ₁] {ϕ : G → ℂ} {ω : PontryaginDual M.normOne} {s : ℂ}
    (hiso : ∀ (t : ℝ≥0ˣ) (u : M.normOne),
      ϕ (M.sectionHom t * (u : G)) = (ω u⁻¹ : ℂ) * ϕ (M.sectionHom t))
    (hint : Integrable (fun g ↦ ϕ g * (M.mkQuasiChar s ω).eval g) (M.productHaar μ₁)) :
    ∫ g, ϕ g * (M.mkQuasiChar s ω).eval g ∂(M.productHaar μ₁) =
      (M.normOneVolume μ₁ : ℂ) *
        ∫ t, ϕ (M.sectionHom t) * (posRealVal t : ℂ) ^ s ∂posRealHaar := by
  rw [M.integral_productHaar μ₁ hint]
  have hinner : ∀ t : ℝ≥0ˣ,
      (∫ u, ϕ (M.sectionHom t * (u : G)) *
          (M.mkQuasiChar s ω).eval (M.sectionHom t * (u : G)) ∂μ₁) =
        (M.normOneVolume μ₁ : ℂ) * (ϕ (M.sectionHom t) * (posRealVal t : ℂ) ^ s) := by
    intro t
    have hfun : (fun u : M.normOne ↦
        ϕ (M.sectionHom t * (u : G)) *
          (M.mkQuasiChar s ω).eval (M.sectionHom t * (u : G))) =
        fun _ ↦ ϕ (M.sectionHom t) * (posRealVal t : ℂ) ^ s := by
      ext u
      rw [hiso t u, QuasiCharacter.eval_mul, M.eval_mkQuasiChar_sectionHom,
        M.eval_mkQuasiChar_normOne]
      have hcancel : (ω u⁻¹ : ℂ) * (ω u : ℂ) = 1 := by
        rw [← Circle.coe_mul, ← map_mul, inv_mul_cancel, map_one, Circle.coe_one]
      calc (ω u⁻¹ : ℂ) * ϕ (M.sectionHom t) * ((posRealVal t : ℂ) ^ s * (ω u : ℂ))
          = ((ω u⁻¹ : ℂ) * (ω u : ℂ)) * (ϕ (M.sectionHom t) * (posRealVal t : ℂ) ^ s) := by ring
        _ = ϕ (M.sectionHom t) * (posRealVal t : ℂ) ^ s := by rw [hcancel, one_mul]
    rw [hfun, integral_const, normOneVolume, Complex.real_smul]
  simp_rw [hinner, integral_const_mul]

/-- Orthogonality vanishing: if `ϕ` transforms by `ω₁⁻¹` under `G₁` and `ω₂ ≠ ω₁`, then the Mellin
integral of `ϕ` against `M.mkQuasiChar s ω₂` vanishes identically (when `μ₁` is a finite Haar
measure on `G₁`). -/
theorem integral_productHaar_isotypic_eq_zero_of_ne (M : ModulatedGroup G) (μ₁ : Measure M.normOne)
    [IsFiniteMeasure μ₁] [μ₁.IsMulLeftInvariant]
    {ϕ : G → ℂ} {ω₁ ω₂ : PontryaginDual M.normOne} {s : ℂ} (hne : ω₁ ≠ ω₂)
    (hiso : ∀ (t : ℝ≥0ˣ) (u : M.normOne),
      ϕ (M.sectionHom t * (u : G)) = (ω₁ u⁻¹ : ℂ) * ϕ (M.sectionHom t))
    (hint : Integrable (fun g ↦ ϕ g * (M.mkQuasiChar s ω₂).eval g) (M.productHaar μ₁)) :
    ∫ g, ϕ g * (M.mkQuasiChar s ω₂).eval g ∂(M.productHaar μ₁) = 0 := by
  rw [M.integral_productHaar μ₁ hint]
  have hchar_zero : ∫ u : M.normOne, (ω₁ u⁻¹ : ℂ) * (ω₂ u : ℂ) ∂μ₁ = 0 := by
    have hex : ∃ u₀ : M.normOne, (ω₁ u₀⁻¹ : ℂ) * (ω₂ u₀ : ℂ) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hne
      ext u
      have hu := hall u
      have h1 : (ω₁ u⁻¹ : ℂ) * (ω₁ u : ℂ) = 1 := by
        rw [← Circle.coe_mul, ← map_mul, inv_mul_cancel, map_one, Circle.coe_one]
      have hne0 : (ω₁ u⁻¹ : ℂ) ≠ 0 := Circle.coe_ne_zero _
      exact mul_left_cancel₀ hne0 (h1.trans hu.symm)
    obtain ⟨u₀, hu₀⟩ := hex
    have hshift : ∫ u : M.normOne, (ω₁ (u₀ * u)⁻¹ : ℂ) * (ω₂ (u₀ * u) : ℂ) ∂μ₁ =
        ∫ u : M.normOne, (ω₁ u⁻¹ : ℂ) * (ω₂ u : ℂ) ∂μ₁ :=
      MeasureTheory.integral_mul_left_eq_self (fun u ↦ (ω₁ u⁻¹ : ℂ) * (ω₂ u : ℂ)) u₀
    have hfactor : (fun u : M.normOne ↦ (ω₁ (u₀ * u)⁻¹ : ℂ) * (ω₂ (u₀ * u) : ℂ)) =
        fun u ↦ ((ω₁ u₀⁻¹ : ℂ) * (ω₂ u₀ : ℂ)) * ((ω₁ u⁻¹ : ℂ) * (ω₂ u : ℂ)) := by
      ext u
      simp only [mul_inv, map_mul, Circle.coe_mul]
      ring
    rw [hfactor, integral_const_mul] at hshift
    have hsub : ((ω₁ u₀⁻¹ : ℂ) * (ω₂ u₀ : ℂ) - 1) *
        (∫ u : M.normOne, (ω₁ u⁻¹ : ℂ) * (ω₂ u : ℂ) ∂μ₁) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu₀)
  have hinner : ∀ t : ℝ≥0ˣ,
      (∫ u, ϕ (M.sectionHom t * (u : G)) *
          (M.mkQuasiChar s ω₂).eval (M.sectionHom t * (u : G)) ∂μ₁) = 0 := by
    intro t
    have hfun : (fun u : M.normOne ↦
        ϕ (M.sectionHom t * (u : G)) *
          (M.mkQuasiChar s ω₂).eval (M.sectionHom t * (u : G))) =
        fun u ↦ (ϕ (M.sectionHom t) * (posRealVal t : ℂ) ^ s) *
          ((ω₁ u⁻¹ : ℂ) * (ω₂ u : ℂ)) := by
      ext u
      rw [hiso t u, QuasiCharacter.eval_mul, M.eval_mkQuasiChar_sectionHom,
        M.eval_mkQuasiChar_normOne]
      ring
    rw [hfun, integral_const_mul, hchar_zero, mul_zero]
  simp_rw [hinner, integral_zero]

end ProductHaar

/-! ### Concrete non-vacuity instances -/

/-- The positive reals `ℝ≥0ˣ` form an `ℝ_{>0}`-modulated group with `norm = id` and
`sectionHom = id`. -/
def ofPosReal : ModulatedGroup ℝ≥0ˣ where
  norm := ContinuousMonoidHom.id ℝ≥0ˣ
  isProper_norm := isProperMap_id
  surjective_norm := Function.surjective_id
  sectionHom := ContinuousMonoidHom.id ℝ≥0ˣ
  norm_sectionHom _ := rfl

@[simp, grind =]
theorem ofPosReal_norm (t : ℝ≥0ˣ) : ofPosReal.norm t = t := rfl

@[simp, grind =]
theorem ofPosReal_sectionHom (t : ℝ≥0ˣ) : ofPosReal.sectionHom t = t := rfl

/-- Any product `ℝ≥0ˣ × K` with a compact Hausdorff second-countable abelian group `K` forms a
canonical `ℝ_{>0}`-modulated group with `norm = fst` and `sectionHom = (·, 1)`. -/
def ofProdCompact (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K] :
    ModulatedGroup (ℝ≥0ˣ × K) where
  norm := ContinuousMonoidHom.fst ℝ≥0ˣ K
  isProper_norm := isProperMap_fst_of_compactSpace
  surjective_norm t := ⟨(t, 1), rfl⟩
  sectionHom := ContinuousMonoidHom.inl ℝ≥0ˣ K
  norm_sectionHom _ := rfl

@[simp, grind =]
theorem ofProdCompact_norm {K : Type*} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K] (p : ℝ≥0ˣ × K) :
    (ofProdCompact K).norm p = p.1 := rfl

@[simp, grind =]
theorem ofProdCompact_sectionHom {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K] (t : ℝ≥0ˣ) :
    (ofProdCompact K).sectionHom t = (t, 1) := rfl

/-- Non-vacuity witness on the nontrivial product `ℝ≥0ˣ × Circle` (with nontrivial compact kernel
`Circle`). -/
def posRealProdCircle : ModulatedGroup (ℝ≥0ˣ × Circle) := ofProdCompact Circle

@[simp, grind =]
theorem posRealProdCircle_norm (p : ℝ≥0ˣ × Circle) :
    posRealProdCircle.norm p = p.1 := rfl

@[simp, grind =]
theorem posRealProdCircle_sectionHom (t : ℝ≥0ˣ) :
    posRealProdCircle.sectionHom t = (t, 1) := rfl

/-- The idele class group `IdeleClassGroup (𝓞 K) K` of a number field `K` (given
`SecondCountableTopology`) is an `ℝ_{>0}`-modulated group with module `ideleClassNorm` and
section `ideleClassNormSection K w` at any infinite place `w`. -/
def ofIdeleClassGroup (K : Type*) [Field K] [NumberField K]
    [SecondCountableTopology (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K)]
    (w : NumberField.InfinitePlace K) :
    ModulatedGroup (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K) where
  norm := ⟨TauCeti.GlobalNumberFields.ideleClassNorm,
    TauCeti.GlobalNumberFields.continuous_ideleClassNorm⟩
  isProper_norm := by
    have hcomp :
        (⇑(TauCeti.GlobalNumberFields.ideleClassNorm (K := K))) =
        Prod.snd ∘ (TauCeti.GlobalNumberFields.normOneProdEquiv w).toHomeomorph := by
      ext c
      simp
    change IsProperMap (⇑(TauCeti.GlobalNumberFields.ideleClassNorm (K := K)))
    rw [hcomp]
    exact isProperMap_snd_of_compactSpace.comp
      (TauCeti.GlobalNumberFields.normOneProdEquiv w).toHomeomorph.isProperMap
  surjective_norm := TauCeti.GlobalNumberFields.ideleClassNorm_surjective
  sectionHom := TauCeti.GlobalNumberFields.ideleClassNormSection K w
  norm_sectionHom := TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection w

end ModulatedGroup

end ModulatedGroups

end MeasureTheory
