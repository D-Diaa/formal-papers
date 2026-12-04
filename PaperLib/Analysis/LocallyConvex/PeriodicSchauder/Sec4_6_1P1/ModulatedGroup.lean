/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.IdempotentMeasure.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv
public import TauCeti.Topology.Algebra.PontryaginDual

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Lie.Exponential.Units.Complex

/-!
# Modulated Locally Compact Abelian Groups, Character Parametrization, and Annihilator Containment

Foundational theory for $\mathbb{R}_{>0}$-modulated locally compact abelian groups
$(G, |\cdot|_G)$ with a continuous homomorphic section $\tau : \mathbb{R}_{>0} \to G$,
product Haar measure $\mu = \tau_*(dt/t) \otimes \mu_1$, continuous character parametrization
$\chi(g) = \chi_1(g_1)\,|g|_G^{i x_0(\chi)}$, discrete-countable compact-subgroup duality
and compact-subgroup annihilator containment $(\gamma^{\mathbb{Z}})^\perp_\chi \subseteq
(\gamma^{\mathbb{Z}} \cdot k)^\perp$, together with the concrete non-vacuity instance on
$\mathbb{R}_{>0} \times \mathbb{T}$ (`NNRealˣ × Circle`).

## Main declarations

- `ModulatedGroup.posRealExpEquiv`: canonical topological group isomorphism
  `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ` (`t ↦ exp t`, inverse `r ↦ log r`).
- `ModulatedGroup.posRealMultHaar`: canonical multiplicative Haar measure `dt/t` on `ℝ≥0ˣ`,
  obtained as the pushforward of Lebesgue measure under `posRealExp`.
- `ModulatedGroup.Modulated`: structure of an $\mathbb{R}_{>0}$-modulated LCA group
  with continuous proper surjective modulus `modNorm : G →ₜ* ℝ≥0ˣ` and continuous homomorphic
  section `sectionHom : ℝ≥0ˣ →ₜ* G`.
- `ModulatedGroup.Modulated.unitSubgroup`: the compact norm-one subgroup `G¹ = ker(|·|_G)`.
- `ModulatedGroup.Modulated.splitEquiv`: topological group isomorphism `G ≃ₜ* G¹ × ℝ≥0ˣ`
  induced by `τ`.
- `ModulatedGroup.Modulated.splitHaarMeasure`: product Haar measure on `G` pushing forward
  `μ₁ ⊗ (dt/t)`.
- `ModulatedGroup.existsUnique_posReal_character`: every continuous character `ℝ≥0ˣ →ₜ* Circle`
  has the unique form `t ↦ exp (i x₀ log t)` for `x₀ : ℝ`.
- `ModulatedGroup.Modulated.charLogFreq`, `ModulatedGroup.Modulated.charGammaPhase`: the unique
  real parameters `x₀(χ)` and `t₀(χ, γ)` satisfying `χ(τ t) = t^{i x₀}` and
  `χ(γ) = |γ|^{i t₀}`.
- `ModulatedGroup.Modulated.zpowersOrth`, `ModulatedGroup.Modulated.orthFiber`: the orthogonal
  annihilator `(γ^ℤ)^⊥` and its fiber `(γ^ℤ)^⊥_χ = {ξ ∈ Ĝ : ξ(γ) = 1 ∧ ξ|_{G¹} = χ|_{G¹}}`.
- `ModulatedGroup.Modulated.orthFiberParam`, `ModulatedGroup.Modulated.orthFiberParam_bijOn`:
  explicit bijective parametrization `ℤ ≃ (γ^ℤ)^⊥_χ` via
  `m ↦ χ · |·|^{i (2π m / log |γ| - t₀(χ, γ))}`.
- `ModulatedGroup.Modulated.countable_pontryaginDual_unitSubgroup`,
  `ModulatedGroup.Modulated.exists_compactSubgroup_orthFiber_subset`: countability of `Ĝ¹`,
  and existence of a compact subgroup `k ≤ G¹` with finitely generated annihilator `k^⊥` such that
  `χ(k) = 1` and `(γ^ℤ)^⊥_χ ⊆ (γ^ℤ · k)^⊥`.
- `ModulatedGroup.posRealCircleModulated`: concrete non-vacuity instance on `ℝ≥0ˣ × Circle`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace ModulatedGroup

/-! ### 1. Topological group isomorphism `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ` and Haar measure `dt/t` -/

section PosReal

/-- Canonical real exponential into positive real units `ℝ≥0ˣ`. -/
def posRealExp (x : ℝ) : ℝ≥0ˣ :=
  Units.mk0 ⟨Real.exp x, (Real.exp_pos x).le⟩ (by
    intro h
    exact Real.exp_ne_zero x (congrArg NNReal.toReal h))

@[simp]
theorem coe_posRealExp (x : ℝ) : ((posRealExp x : ℝ≥0) : ℝ) = Real.exp x :=
  rfl

@[simp]
theorem posRealExp_zero : posRealExp 0 = 1 := by
  apply Units.ext
  apply NNReal.eq
  change Real.exp 0 = 1
  exact Real.exp_zero

theorem posRealExp_add (x y : ℝ) : posRealExp (x + y) = posRealExp x * posRealExp y := by
  apply Units.ext
  apply NNReal.eq
  change Real.exp (x + y) = Real.exp x * Real.exp y
  exact Real.exp_add x y

theorem posRealExp_neg (x : ℝ) : posRealExp (-x) = (posRealExp x)⁻¹ := by
  apply Units.ext
  apply NNReal.eq
  change Real.exp (-x) = (Real.exp x)⁻¹
  exact Real.exp_neg x

/-- Real logarithm of a positive real unit `t : ℝ≥0ˣ`. -/
def posRealLog (t : ℝ≥0ˣ) : ℝ :=
  Real.log ((t : ℝ≥0) : ℝ)

theorem posRealLog_def (t : ℝ≥0ˣ) : posRealLog t = Real.log ((t : ℝ≥0) : ℝ) :=
  rfl

private theorem coe_pos_of_posReal (t : ℝ≥0ˣ) : (0 : ℝ) < ((t : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr t.ne_zero.bot_lt

@[simp]
theorem posRealLog_one : posRealLog 1 = 0 := by
  simp [posRealLog]

@[simp]
theorem posRealLog_mul (s t : ℝ≥0ˣ) : posRealLog (s * t) = posRealLog s + posRealLog t := by
  simp [posRealLog, Real.log_mul (coe_pos_of_posReal s).ne' (coe_pos_of_posReal t).ne']

@[simp]
theorem posRealLog_inv (t : ℝ≥0ˣ) : posRealLog t⁻¹ = -posRealLog t := by
  simp [posRealLog]

@[simp]
theorem posRealLog_zpow (t : ℝ≥0ˣ) (n : ℤ) : posRealLog (t ^ n) = n * posRealLog t := by
  simp [posRealLog, Real.log_zpow]

@[simp]
theorem posRealLog_posRealExp (x : ℝ) : posRealLog (posRealExp x) = x := by
  simp [posRealLog, coe_posRealExp]

@[simp]
theorem posRealExp_posRealLog (t : ℝ≥0ˣ) : posRealExp (posRealLog t) = t := by
  apply Units.ext
  apply NNReal.eq
  change Real.exp (Real.log ((t : ℝ≥0) : ℝ)) = ((t : ℝ≥0) : ℝ)
  exact Real.exp_log (coe_pos_of_posReal t)

theorem continuous_posRealExp : Continuous posRealExp := by
  rw [Units.isEmbedding_val₀.continuous_iff]
  exact Continuous.subtype_mk Real.continuous_exp _

theorem continuous_posRealLog : Continuous posRealLog := by
  refine Real.continuousOn_log.comp_continuous
    (NNReal.continuous_coe.comp Units.continuous_val) fun t ↦ ?_
  exact (coe_pos_of_posReal t).ne'

/-- Topological group isomorphism `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ` given by `Real.exp` and
`Real.log`. -/
def posRealExpEquiv : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ where
  toFun x := posRealExp (Multiplicative.toAdd x)
  invFun t := Multiplicative.ofAdd (posRealLog t)
  left_inv x := by simp
  right_inv t := by simp
  map_mul' x y := posRealExp_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)
  continuous_toFun := continuous_posRealExp.comp continuous_toAdd
  continuous_invFun := continuous_ofAdd.comp continuous_posRealLog

@[simp]
theorem posRealExpEquiv_apply (x : Multiplicative ℝ) :
    posRealExpEquiv x = posRealExp (Multiplicative.toAdd x) :=
  rfl

@[simp]
theorem posRealExpEquiv_symm_apply (t : ℝ≥0ˣ) :
    posRealExpEquiv.symm t = Multiplicative.ofAdd (posRealLog t) :=
  rfl

/-- `posRealExp` and `posRealLog` form a measurable equivalence `ℝ ≃ᵐ ℝ≥0ˣ`. -/
def posRealExpMeasurableEquiv : ℝ ≃ᵐ ℝ≥0ˣ where
  toFun := posRealExp
  invFun := posRealLog
  left_inv := posRealLog_posRealExp
  right_inv := posRealExp_posRealLog
  measurable_toFun := by
    have hcomp : Measurable (fun x : ℝ ↦ (posRealExp x : ℝ≥0)) :=
      Real.measurable_exp.subtype_mk
    exact measurable_iff_comap_le.mpr <| by
      change MeasurableSpace.comap posRealExp (MeasurableSpace.comap Units.val inferInstance) ≤ _
      rw [MeasurableSpace.comap_comp]
      exact hcomp.comap_le
  measurable_invFun := by
    have hval : Measurable (Units.val : ℝ≥0ˣ → ℝ≥0) := comap_measurable Units.val
    have hcoe : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
    exact Real.measurable_log.comp (hcoe.comp hval)

@[simp]
theorem posRealExpMeasurableEquiv_apply (x : ℝ) :
    posRealExpMeasurableEquiv x = posRealExp x :=
  rfl

@[simp]
theorem posRealExpMeasurableEquiv_symm_apply (t : ℝ≥0ˣ) :
    posRealExpMeasurableEquiv.symm t = posRealLog t :=
  rfl

theorem measurable_posRealExp : Measurable posRealExp :=
  posRealExpMeasurableEquiv.measurable

theorem measurable_posRealLog : Measurable posRealLog :=
  posRealExpMeasurableEquiv.symm.measurable

theorem borelSpace_posReal : BorelSpace ℝ≥0ˣ := by
  constructor
  change MeasurableSpace.comap (Units.val : ℝ≥0ˣ → ℝ≥0) inferInstance = borel ℝ≥0ˣ
  rw [BorelSpace.measurable_eq (α := ℝ≥0), ← borel_comap, ← Units.isEmbedding_val₀.eq_induced]

/-- Continuous character `t ↦ t^{i x} = exp(i x log t)` of `ℝ≥0ˣ`. -/
def posRealChar (x : ℝ) : PontryaginDual ℝ≥0ˣ where
  toFun t := Circle.exp (x * posRealLog t)
  map_one' := by simp
  map_mul' s t := by simp [mul_add, Circle.exp_add]
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_posRealLog)

@[simp]
theorem posRealChar_apply (x : ℝ) (t : ℝ≥0ˣ) :
    posRealChar x t = Circle.exp (x * posRealLog t) :=
  rfl

theorem coe_posRealChar_apply (x : ℝ) (t : ℝ≥0ˣ) :
    (posRealChar x t : ℂ) = Complex.exp (Complex.I * (x : ℂ) * (posRealLog t : ℂ)) := by
  rw [posRealChar_apply, Circle.coe_exp]
  congr 1
  push_cast
  ring

theorem posRealChar_zero : posRealChar 0 = 1 := by
  ext t
  simp

theorem posRealChar_add (x y : ℝ) : posRealChar (x + y) = posRealChar x * posRealChar y := by
  ext t
  simp [add_mul, Circle.exp_add]

theorem posRealChar_neg (x : ℝ) : posRealChar (-x) = (posRealChar x)⁻¹ := by
  ext t
  simp [Circle.exp_neg]

theorem posRealChar_injective : Function.Injective posRealChar := by
  intro x y hxy
  by_contra hne
  have h1 : ∀ u : ℝ, Circle.exp (x * u) = Circle.exp (y * u) := fun u ↦ by
    have := DFunLike.congr_fun hxy (posRealExp u)
    simpa [posRealChar_apply] using this
  have hsub : ∀ u : ℝ, Circle.exp ((x - y) * u) = 1 := fun u ↦ by
    rw [sub_mul, Circle.exp_sub, h1 u, div_self']
  have hpi := hsub (Real.pi / (x - y))
  rw [mul_div_cancel₀ Real.pi (sub_ne_zero.mpr hne)] at hpi
  have hval := congrArg (fun z : Circle ↦ (z : ℂ)) hpi
  rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at hval
  norm_num at hval

/-- Every continuous character `φ : ℝ≥0ˣ →ₜ* Circle` is of the unique form `t ↦ t^{i x}` for a
real number `x : ℝ`. -/
theorem existsUnique_posReal_character (φ : PontryaginDual ℝ≥0ˣ) :
    ∃! x : ℝ, φ = posRealChar x := by
  refine existsUnique_of_exists_of_unique ?_ fun x y hx hy ↦ posRealChar_injective (hx ▸ hy)
  let ψ : Multiplicative ℝ →ₜ* ℂˣ :=
    { toFun := fun u ↦ Units.mk0 ((φ (posRealExpEquiv u) : Circle) : ℂ) (Circle.coe_ne_zero _)
      map_one' := Units.ext (by simp)
      map_mul' := fun u v ↦ Units.ext (by
        change ((φ (posRealExpEquiv (u * v)) : Circle) : ℂ) =
          ((φ (posRealExpEquiv u) : Circle) : ℂ) * ((φ (posRealExpEquiv v) : Circle) : ℂ)
        rw [map_mul, map_mul, Circle.coe_mul])
      continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
        continuous_subtype_val.comp (φ.continuous.comp posRealExpEquiv.continuous) }
  obtain ⟨s, hs, -⟩ := TauCeti.existsUnique_eq_expUnitHom_complex ψ
  have hnorm_one : ∀ u : ℝ, ‖Complex.exp ((u : ℂ) * s)‖ = 1 := fun u ↦ by
    have hu := congrArg Units.val (DFunLike.congr_fun hs (Multiplicative.ofAdd u))
    have h1 : (ψ (Multiplicative.ofAdd u) : ℂ) = (φ (posRealExp u) : ℂ) := rfl
    have h2 : (TauCeti.expUnitHom s (Multiplicative.ofAdd u) : ℂ) = Complex.exp ((u : ℂ) * s) :=
      TauCeti.coe_expUnitHom_complex s u
    rw [h1, h2] at hu
    rw [← hu]
    exact Circle.norm_coe _
  have hs_re : s.re = 0 := by
    have h1 := hnorm_one 1
    rw [Complex.ofReal_one, one_mul, Complex.norm_exp] at h1
    exact Real.exp_injective (by simpa using h1)
  refine ⟨s.im, PontryaginDual.ext fun t ↦ Circle.ext ?_⟩
  have ht := congrArg Units.val (DFunLike.congr_fun hs (posRealExpEquiv.symm t))
  have h1 : (ψ (posRealExpEquiv.symm t) : ℂ) = (φ t : ℂ) := by
    change (φ (posRealExpEquiv (posRealExpEquiv.symm t)) : ℂ) = (φ t : ℂ)
    rw [posRealExpEquiv.apply_symm_apply]
  have h2 : (TauCeti.expUnitHom s (posRealExpEquiv.symm t) : ℂ) =
      Complex.exp ((posRealLog t : ℂ) * s) :=
    TauCeti.coe_expUnitHom_complex s (posRealLog t)
  rw [h1, h2] at ht
  rw [ht, coe_posRealChar_apply]
  congr 1
  have hs_eq : s = Complex.I * (s.im : ℂ) := by
    apply Complex.ext <;> simp [hs_re]
  conv_lhs => rw [hs_eq]
  ring

/-- The canonical multiplicative Haar measure `dt/t` on `ℝ≥0ˣ`, obtained by pushing forward Lebesgue
measure on `ℝ` along `posRealExp`. -/
def posRealMultHaar : Measure ℝ≥0ˣ :=
  Measure.map posRealExp volume

theorem posRealMultHaar_def : posRealMultHaar = Measure.map posRealExp volume :=
  rfl

instance instIsMulLeftInvariant_posRealMultHaar :
    Measure.IsMulLeftInvariant posRealMultHaar := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_posReal
  constructor
  intro t
  have hmul : Measurable (fun x : ℝ≥0ˣ ↦ t * x) :=
    (continuous_const.mul continuous_id).measurable
  rw [posRealMultHaar_def, Measure.map_map hmul measurable_posRealExp]
  have hcomp : (fun x : ℝ≥0ˣ ↦ t * x) ∘ posRealExp = posRealExp ∘ (posRealLog t + ·) := by
    ext x
    simp [posRealExp_add]
  rw [hcomp, ← Measure.map_map measurable_posRealExp (measurable_const_add _),
    map_add_left_eq_self]

instance instSigmaFinite_posRealMultHaar : SigmaFinite posRealMultHaar := by
  have h := posRealExpMeasurableEquiv.sigmaFinite_map (μ := volume)
  exact h

theorem integral_posRealMultHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0ˣ → E) :
    ∫ t : ℝ≥0ˣ, f t ∂posRealMultHaar = ∫ x : ℝ, f (posRealExp x) :=
  posRealExpMeasurableEquiv.measurableEmbedding.integral_map f

theorem integrable_posRealMultHaar_iff {E : Type*} [NormedAddCommGroup E] (f : ℝ≥0ˣ → E) :
    Integrable f posRealMultHaar ↔ Integrable (fun x : ℝ ↦ f (posRealExp x)) volume :=
  posRealExpMeasurableEquiv.measurableEmbedding.integrable_map_iff

end PosReal

/-! ### 2. `ℝ>0`-modulated locally compact abelian groups -/

section ModulatedGroupDef

/-- An **$\mathbb{R}_{>0}$-modulated locally compact abelian group** consists of a second-countable
locally compact Hausdorff commutative topological group `G`, a continuous proper surjective
homomorphism `modNorm : G →ₜ* ℝ≥0ˣ`, and a chosen continuous homomorphic section
`sectionHom : ℝ≥0ˣ →ₜ* G` right-inverse to `modNorm`. -/
structure Modulated (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] where
  /-- The continuous modulus homomorphism `|·|_G : G → ℝ>0`. -/
  modNorm : G →ₜ* ℝ≥0ˣ
  /-- Properness of the modulus homomorphism (so in particular `ker |·|_G` is compact). -/
  isProper_modNorm : IsProperMap modNorm
  /-- Chosen continuous homomorphic section `τ : ℝ>0 → G` of `|·|_G`. -/
  sectionHom : ℝ≥0ˣ →ₜ* G
  /-- Right-inverse identity `|τ(t)|_G = t`. -/
  modNorm_sectionHom : ∀ t : ℝ≥0ˣ, modNorm (sectionHom t) = t

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

namespace Modulated

variable (M : Modulated G)

/-- Real value `|g|_G ∈ (0, ∞)` of the modulus homomorphism. -/
def normReal (g : G) : ℝ :=
  ((M.modNorm g : ℝ≥0) : ℝ)

theorem normReal_pos (g : G) : 0 < M.normReal g :=
  coe_pos_of_posReal (M.modNorm g)

@[simp]
theorem normReal_one : M.normReal 1 = 1 := by
  simp [normReal]

@[simp]
theorem normReal_mul (g h : G) : M.normReal (g * h) = M.normReal g * M.normReal h := by
  simp [normReal]

@[simp]
theorem normReal_inv (g : G) : M.normReal g⁻¹ = (M.normReal g)⁻¹ := by
  simp [normReal]

theorem continuous_normReal : Continuous M.normReal :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp M.modNorm.continuous)

/-- Logarithmic modulus `log |g|_G : G → ℝ`. -/
def logNorm (g : G) : ℝ :=
  posRealLog (M.modNorm g)

theorem logNorm_def (g : G) : M.logNorm g = posRealLog (M.modNorm g) :=
  rfl

theorem logNorm_eq (g : G) : M.logNorm g = Real.log (M.normReal g) :=
  rfl

@[simp]
theorem logNorm_one : M.logNorm 1 = 0 := by
  simp [logNorm]

@[simp]
theorem logNorm_mul (g h : G) : M.logNorm (g * h) = M.logNorm g + M.logNorm h := by
  simp [logNorm]

@[simp]
theorem logNorm_inv (g : G) : M.logNorm g⁻¹ = -M.logNorm g := by
  simp [logNorm]

@[simp]
theorem logNorm_zpow (g : G) (n : ℤ) : M.logNorm (g ^ n) = n * M.logNorm g := by
  simp [logNorm]

@[simp]
theorem logNorm_sectionHom (t : ℝ≥0ˣ) : M.logNorm (M.sectionHom t) = posRealLog t := by
  simp [logNorm, M.modNorm_sectionHom]

theorem continuous_logNorm : Continuous M.logNorm :=
  continuous_posRealLog.comp M.modNorm.continuous

theorem modNorm_surjective : Function.Surjective M.modNorm :=
  fun t ↦ ⟨M.sectionHom t, M.modNorm_sectionHom t⟩

/-- The norm-one subgroup `G¹ = ker(|·|_G) ≤ G`. -/
def unitSubgroup : Subgroup G :=
  M.modNorm.toMonoidHom.ker

@[simp]
theorem mem_unitSubgroup_iff {g : G} : g ∈ M.unitSubgroup ↔ M.modNorm g = 1 :=
  Iff.rfl

@[simp]
theorem logNorm_unitSubgroup (u : M.unitSubgroup) : M.logNorm u = 0 := by
  have hu : M.modNorm u = 1 := u.2
  rw [logNorm_def, hu, posRealLog_one]

theorem isClosed_unitSubgroup : IsClosed (M.unitSubgroup : Set G) :=
  isClosed_singleton.preimage M.modNorm.continuous

theorem isCompact_unitSubgroup : IsCompact (M.unitSubgroup : Set G) := by
  have heq : (M.unitSubgroup : Set G) = M.modNorm ⁻¹' {1} := rfl
  rw [heq]
  exact M.isProper_modNorm.isCompact_preimage isCompact_singleton

instance instCompactSpace_unitSubgroup : CompactSpace M.unitSubgroup :=
  isCompact_iff_compactSpace.mp M.isCompact_unitSubgroup

/-- The topological group splitting `G ≃ₜ* G¹ × ℝ≥0ˣ` induced by `τ = M.sectionHom`. -/
def splitEquiv : G ≃ₜ* M.unitSubgroup × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.modNorm M.sectionHom
    M.modNorm_sectionHom fun _ ↦ Iff.rfl

@[simp]
theorem coe_splitEquiv_fst (g : G) :
    ((M.splitEquiv g).1 : G) = g * (M.sectionHom (M.modNorm g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst _ _ _ _ g

@[simp]
theorem splitEquiv_snd (g : G) : (M.splitEquiv g).2 = M.modNorm g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd _ _ _ _ g

@[simp]
theorem splitEquiv_symm_apply (p : M.unitSubgroup × ℝ≥0ˣ) :
    M.splitEquiv.symm p = (p.1 : G) * M.sectionHom p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply _ _ _ _ p

/-- Pullback of a continuous character of `ℝ≥0ˣ` to `G` via `|·|_G`: `g ↦ |g|_G^{i x}`. -/
def normChar (x : ℝ) : PontryaginDual G :=
  (posRealChar x).comp M.modNorm

@[simp]
theorem normChar_apply (x : ℝ) (g : G) :
    M.normChar x g = Circle.exp (x * M.logNorm g) :=
  rfl

theorem coe_normChar_apply (x : ℝ) (g : G) :
    (M.normChar x g : ℂ) = Complex.exp (Complex.I * (x : ℂ) * (M.logNorm g : ℂ)) := by
  rw [normChar_apply, Circle.coe_exp]
  congr 1
  push_cast
  ring

@[simp]
theorem normChar_zero : M.normChar 0 = 1 := by
  ext g
  simp

theorem normChar_add (x y : ℝ) : M.normChar (x + y) = M.normChar x * M.normChar y := by
  ext g
  simp [add_mul, Circle.exp_add]

theorem normChar_neg (x : ℝ) : M.normChar (-x) = (M.normChar x)⁻¹ := by
  ext g
  simp [Circle.exp_neg]

theorem normChar_apply_unitSubgroup (x : ℝ) (g : M.unitSubgroup) :
    M.normChar x g = 1 := by
  have hg : M.modNorm g = 1 := g.2
  simp [normChar_apply, logNorm, hg]

/-- Restriction of a continuous character of `G` to `G¹`. -/
def restrictUnit (χ : PontryaginDual G) : PontryaginDual M.unitSubgroup where
  toMonoidHom := χ.toMonoidHom.comp M.unitSubgroup.subtype
  continuous_toFun := χ.continuous.comp continuous_subtype_val

@[simp]
theorem restrictUnit_apply (χ : PontryaginDual G) (u : M.unitSubgroup) :
    M.restrictUnit χ u = χ u :=
  rfl

@[simp]
theorem restrictUnit_mul (χ ψ : PontryaginDual G) :
    M.restrictUnit (χ * ψ) = M.restrictUnit χ * M.restrictUnit ψ :=
  rfl

@[simp]
theorem restrictUnit_one : M.restrictUnit 1 = 1 :=
  rfl

@[simp]
theorem restrictUnit_normChar (x : ℝ) : M.restrictUnit (M.normChar x) = 1 := by
  apply PontryaginDual.ext
  intro u
  exact M.normChar_apply_unitSubgroup x u

/-- Canonical extension of a character `ω ∈ Ĝ¹` to `G` trivial on `τ(ℝ>0)`. -/
def extendUnitChar (ω : PontryaginDual M.unitSubgroup) : PontryaginDual G where
  toFun g := ω (M.splitEquiv g).1
  map_one' := by simp
  map_mul' g h := by simp [map_mul]
  continuous_toFun := ω.continuous.comp (continuous_fst.comp M.splitEquiv.continuous)

@[simp]
theorem extendUnitChar_apply (ω : PontryaginDual M.unitSubgroup) (g : G) :
    M.extendUnitChar ω g = ω (M.splitEquiv g).1 :=
  rfl

@[simp]
theorem restrictUnit_extendUnitChar (ω : PontryaginDual M.unitSubgroup) :
    M.restrictUnit (M.extendUnitChar ω) = ω := by
  apply PontryaginDual.ext
  intro u
  have hu : M.modNorm u = 1 := u.2
  have hfst : (M.splitEquiv u).1 = u := by
    apply Subtype.ext
    simp [hu]
  change ω (M.splitEquiv u).1 = ω u
  rw [hfst]

theorem extendUnitChar_sectionHom (ω : PontryaginDual M.unitSubgroup) (t : ℝ≥0ˣ) :
    M.extendUnitChar ω (M.sectionHom t) = 1 := by
  have hfst : (M.splitEquiv (M.sectionHom t)).1 = 1 := by
    apply Subtype.ext
    simp [M.modNorm_sectionHom]
  change ω (M.splitEquiv (M.sectionHom t)).1 = 1
  rw [hfst, map_one]

/-- The unique real frequency `x₀(χ) ∈ ℝ` such that `χ(τ(t)) = t^{i x₀(χ)}` for all `t ∈ ℝ>0`. -/
def charLogFreq (χ : PontryaginDual G) : ℝ :=
  (existsUnique_posReal_character (χ.comp M.sectionHom)).choose

theorem charLogFreq_spec (χ : PontryaginDual G) :
    χ.comp M.sectionHom = posRealChar (M.charLogFreq χ) :=
  (existsUnique_posReal_character (χ.comp M.sectionHom)).choose_spec.1

theorem charLogFreq_unique (χ : PontryaginDual G) {x : ℝ}
    (hx : χ.comp M.sectionHom = posRealChar x) : x = M.charLogFreq χ :=
  (existsUnique_posReal_character (χ.comp M.sectionHom)).choose_spec.2 x hx

theorem apply_sectionHom_eq (χ : PontryaginDual G) (t : ℝ≥0ˣ) :
    χ (M.sectionHom t) = Circle.exp (M.charLogFreq χ * posRealLog t) :=
  DFunLike.congr_fun (M.charLogFreq_spec χ) t

/-- Every continuous character `χ ∈ Ĝ` factors uniquely as
`χ = extendUnitChar (χ|_{G¹}) * |·|_G^{i x₀(χ)}`. -/
theorem char_eq_extendUnitChar_mul_normChar (χ : PontryaginDual G) :
    χ = M.extendUnitChar (M.restrictUnit χ) * M.normChar (M.charLogFreq χ) := by
  apply PontryaginDual.ext
  intro g
  have hsplit : g = ((M.splitEquiv g).1 : G) * M.sectionHom (M.modNorm g) := by
    have := M.splitEquiv.symm_apply_apply g
    simpa only [splitEquiv_symm_apply, splitEquiv_snd] using this.symm
  conv_lhs => rw [hsplit]
  rw [map_mul, PontryaginDual.mul_apply, extendUnitChar_apply, restrictUnit_apply,
    normChar_apply, M.apply_sectionHom_eq χ (M.modNorm g), logNorm]

/-- Two characters `ξ, χ ∈ Ĝ` have the same restriction to `G¹` if and only if
`ξ = χ * |·|_G^{i s}` for a unique real `s : ℝ`. -/
theorem restrictUnit_eq_iff_existsUnique_normChar (χ ξ : PontryaginDual G) :
    M.restrictUnit ξ = M.restrictUnit χ ↔ ∃! s : ℝ, ξ = χ * M.normChar s := by
  constructor
  · intro hres
    refine ⟨M.charLogFreq ξ - M.charLogFreq χ, ?_, ?_⟩
    · calc
        ξ = M.extendUnitChar (M.restrictUnit ξ) * M.normChar (M.charLogFreq ξ) :=
            M.char_eq_extendUnitChar_mul_normChar ξ
        _ = M.extendUnitChar (M.restrictUnit χ) *
              M.normChar (M.charLogFreq χ + (M.charLogFreq ξ - M.charLogFreq χ)) := by
            rw [hres, add_sub_cancel]
        _ = M.extendUnitChar (M.restrictUnit χ) * M.normChar (M.charLogFreq χ) *
              M.normChar (M.charLogFreq ξ - M.charLogFreq χ) := by
            rw [M.normChar_add, mul_assoc]
        _ = χ * M.normChar (M.charLogFreq ξ - M.charLogFreq χ) := by
            rw [← M.char_eq_extendUnitChar_mul_normChar χ]
    · intro s hs
      have hsec : ξ.comp M.sectionHom = posRealChar (M.charLogFreq χ + s) := by
        apply PontryaginDual.ext
        intro t
        have ht : ξ (M.sectionHom t) = χ (M.sectionHom t) * M.normChar s (M.sectionHom t) :=
          DFunLike.congr_fun hs (M.sectionHom t)
        change ξ (M.sectionHom t) = Circle.exp ((M.charLogFreq χ + s) * posRealLog t)
        rw [ht, M.apply_sectionHom_eq, normChar_apply, logNorm_sectionHom, add_mul, Circle.exp_add]
      have huniq := M.charLogFreq_unique ξ hsec
      linarith
  · rintro ⟨s, rfl, -⟩
    simp

/-- Given `γ ∈ G` with `|γ|_G > 1`, the real phase `t₀(χ, γ) ∈ (-π / log |γ|_G, π / log |γ|_G]`
satisfying `χ(γ) = |γ|_G^{i t₀(χ, γ)}`. -/
def charGammaPhase (γ : G) (χ : PontryaginDual G) : ℝ :=
  Complex.arg (χ γ : ℂ) / M.logNorm γ

theorem logNorm_pos_of_one_lt {γ : G} (hγ : 1 < M.normReal γ) : 0 < M.logNorm γ :=
  Real.log_pos hγ

theorem apply_gamma_eq_exp_charGammaPhase {γ : G} (hγ : 1 < M.normReal γ)
    (χ : PontryaginDual G) :
    χ γ = Circle.exp (M.charGammaPhase γ χ * M.logNorm γ) := by
  have hlog : M.logNorm γ ≠ 0 := (M.logNorm_pos_of_one_lt hγ).ne'
  rw [charGammaPhase, div_mul_cancel₀ _ hlog, Circle.exp_arg]

/-- The orthogonal annihilator `(γ^ℤ)^⊥ = {ξ ∈ Ĝ : ξ(γ) = 1}`. -/
def zpowersOrth (γ : G) : Subgroup (PontryaginDual G) where
  carrier := {ξ | ξ γ = 1}
  mul_mem' {a b} ha hb := by
    change a γ * b γ = 1
    rw [Set.mem_ofPred_eq] at ha hb
    rw [ha, hb, mul_one]
  one_mem' := by simp
  inv_mem' {a} ha := by
    change (a γ)⁻¹ = 1
    rw [Set.mem_ofPred_eq] at ha
    rw [ha, inv_one]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
@[simp]
theorem mem_zpowersOrth_iff {γ : G} {ξ : PontryaginDual G} :
    ξ ∈ zpowersOrth (G := G) γ ↔ ξ γ = 1 :=
  Iff.rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem mem_zpowersOrth_iff_zpow {γ : G} {ξ : PontryaginDual G} :
    ξ ∈ zpowersOrth (G := G) γ ↔ ∀ n : ℤ, ξ (γ ^ n) = 1 := by
  constructor
  · intro h n
    rw [map_zpow, h, one_zpow]
  · intro h
    simpa using h 1

/-- The fiber `(γ^ℤ)^⊥_χ = {ξ ∈ Ĝ : ξ(γ) = 1 ∧ ξ|_{G¹} = χ|_{G¹}}` from Notation 4.6.1.1
(equation (4.6.1.1)). -/
def orthFiber (γ : G) (χ : PontryaginDual G) : Set (PontryaginDual G) :=
  {ξ | ξ γ = 1 ∧ M.restrictUnit ξ = M.restrictUnit χ}

@[simp]
theorem mem_orthFiber_iff {γ : G} {χ ξ : PontryaginDual G} :
    ξ ∈ M.orthFiber γ χ ↔ ξ γ = 1 ∧ M.restrictUnit ξ = M.restrictUnit χ :=
  Iff.rfl

/-- Explicit `ℤ`-parametrization of `(γ^ℤ)^⊥_χ` from Situation 4.6.1.1(5):
`m ↦ χ · |·|_G^{i (2π m / log |γ|_G - t₀(χ, γ))}`. -/
def orthFiberParam (γ : G) (χ : PontryaginDual G) (m : ℤ) : PontryaginDual G :=
  χ * M.normChar (2 * Real.pi * (m : ℝ) / M.logNorm γ - M.charGammaPhase γ χ)

theorem orthFiberParam_mem {γ : G} (hγ : 1 < M.normReal γ) (χ : PontryaginDual G) (m : ℤ) :
    M.orthFiberParam γ χ m ∈ M.orthFiber γ χ := by
  have hlog : M.logNorm γ ≠ 0 := (M.logNorm_pos_of_one_lt hγ).ne'
  refine ⟨?_, ?_⟩
  · simp only [orthFiberParam, PontryaginDual.mul_apply, normChar_apply]
    rw [M.apply_gamma_eq_exp_charGammaPhase hγ χ, ← Circle.exp_add]
    have harg : M.charGammaPhase γ χ * M.logNorm γ +
        (2 * Real.pi * (m : ℝ) / M.logNorm γ - M.charGammaPhase γ χ) * M.logNorm γ =
        2 * Real.pi * (m : ℝ) := by
      field_simp [hlog]
      ring
    rw [harg]
    exact Circle.exp_two_pi_mul_int m
  · simp [orthFiberParam]

/-- **Bijective parametrization of `(γ^ℤ)^⊥_χ` by `ℤ`** (Situation 4.6.1.1(5)):
for `|γ|_G > 1`, `m ↦ χ · |·|_G^{i(2π m / log |γ|_G - t₀(χ, γ))}` maps `ℤ` bijectively onto
`(γ^ℤ)^⊥_χ`. -/
theorem orthFiberParam_bijOn {γ : G} (hγ : 1 < M.normReal γ) (χ : PontryaginDual G) :
    Set.BijOn (M.orthFiberParam γ χ) Set.univ (M.orthFiber γ χ) := by
  have hlog_pos : 0 < M.logNorm γ := M.logNorm_pos_of_one_lt hγ
  have hlog : M.logNorm γ ≠ 0 := hlog_pos.ne'
  refine ⟨fun m _ ↦ M.orthFiberParam_mem hγ χ m, ?_, ?_⟩
  · intro m₁ _ m₂ _ hEq
    have hnormEq :
        M.normChar (2 * Real.pi * (m₁ : ℝ) / M.logNorm γ - M.charGammaPhase γ χ) =
        M.normChar (2 * Real.pi * (m₂ : ℝ) / M.logNorm γ - M.charGammaPhase γ χ) :=
      mul_left_cancel hEq
    have hposEq :
        posRealChar (2 * Real.pi * (m₁ : ℝ) / M.logNorm γ - M.charGammaPhase γ χ) =
        posRealChar (2 * Real.pi * (m₂ : ℝ) / M.logNorm γ - M.charGammaPhase γ χ) := by
      apply PontryaginDual.ext
      intro t
      have ht := DFunLike.congr_fun hnormEq (M.sectionHom t)
      change Circle.exp ((2 * Real.pi * (m₁ : ℝ) / M.logNorm γ - M.charGammaPhase γ χ) *
          posRealLog t) =
        Circle.exp ((2 * Real.pi * (m₂ : ℝ) / M.logNorm γ - M.charGammaPhase γ χ) *
          posRealLog t)
      simpa only [normChar_apply, logNorm_sectionHom] using ht
    have hreal := posRealChar_injective hposEq
    have hmul : 2 * Real.pi * (m₁ : ℝ) = 2 * Real.pi * (m₂ : ℝ) := by
      have hdiv : 2 * Real.pi * (m₁ : ℝ) / M.logNorm γ =
          2 * Real.pi * (m₂ : ℝ) / M.logNorm γ := by linarith
      exact (div_left_inj₀ hlog).mp hdiv
    have hcast : (m₁ : ℝ) = (m₂ : ℝ) :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) hmul
    exact Int.cast_injective hcast
  · intro ξ hξ
    obtain ⟨hξγ, hξres⟩ := hξ
    obtain ⟨s, rfl, -⟩ := (M.restrictUnit_eq_iff_existsUnique_normChar χ ξ).mp hξres
    have hexp1 : Circle.exp ((M.charGammaPhase γ χ + s) * M.logNorm γ) = 1 := by
      rw [add_mul, Circle.exp_add, ← M.apply_gamma_eq_exp_charGammaPhase hγ χ]
      simpa [PontryaginDual.mul_apply, normChar_apply] using hξγ
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp hexp1
    refine ⟨m, trivial, ?_⟩
    have hs : s = 2 * Real.pi * (m : ℝ) / M.logNorm γ - M.charGammaPhase γ χ := by
      have hm' : (M.charGammaPhase γ χ + s) * M.logNorm γ = 2 * Real.pi * (m : ℝ) := by
        linarith [hm]
      have hdiv : M.charGammaPhase γ χ + s = 2 * Real.pi * (m : ℝ) / M.logNorm γ :=
        (eq_div_iff hlog).mpr hm'
      linarith
    simp [orthFiberParam, hs]

/-- **Countability of the Pontryagin dual `Ĝ¹`** (Remark 4.6.1.2):
since `G¹` is compact and second-countable, `PontryaginDual M.unitSubgroup` is discrete and
countable. -/
theorem countable_pontryaginDual_unitSubgroup :
    Countable (PontryaginDual M.unitSubgroup) := by
  have : DiscreteTopology (PontryaginDual M.unitSubgroup) := inferInstance
  have : LocallyCompactSpace M.unitSubgroup := inferInstance
  have : SecondCountableTopology M.unitSubgroup :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have : PolishSpace (PontryaginDual M.unitSubgroup) := TauCeti.instPolishSpacePontryaginDual
  have : TopologicalSpace.SeparableSpace (PontryaginDual M.unitSubgroup) := inferInstance
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

/-- **Compact subgroup annihilator containment** (Remark 4.6.1.2, equation (4.6.1.2)):
for every character `χ ∈ Ĝ`, there exists a closed (hence compact) subgroup `k ≤ G¹` whose dual
annihilator `k^⊥ ≤ Ĝ¹` is finitely generated, such that `χ|_{G¹} ∈ k^⊥` (equivalently `χ(k) = 1`),
and for every `γ ∈ G`, `(γ^ℤ)^⊥_χ ⊆ (γ^ℤ · k)^⊥` in `Ĝ`. -/
theorem exists_compactSubgroup_orthFiber_subset (χ : PontryaginDual G) :
    ∃ k : Subgroup M.unitSubgroup,
      IsCompact (k : Set M.unitSubgroup) ∧
      (PontryaginDual.dualAnnihilator k).FG ∧
      M.restrictUnit χ ∈ PontryaginDual.dualAnnihilator k ∧
      ∀ (γ : G) (ξ : PontryaginDual G), ξ ∈ M.orthFiber γ χ →
        ξ ∈ PontryaginDual.dualAnnihilator
          (Subgroup.zpowers γ ⊔ k.map M.unitSubgroup.subtype) := by
  let Γ : Subgroup (PontryaginDual M.unitSubgroup) := Subgroup.closure {M.restrictUnit χ}
  let k : Subgroup M.unitSubgroup := PontryaginDual.annihilator Γ
  have hk_closed : IsClosed (k : Set M.unitSubgroup) := PontryaginDual.isClosed_annihilator Γ
  have hk_compact : IsCompact (k : Set M.unitSubgroup) := hk_closed.isCompact
  have hk_perp : PontryaginDual.dualAnnihilator k = Γ :=
    PontryaginDual.dualAnnihilator_annihilator Γ
  have hΓ_fg : Γ.FG :=
    Subgroup.isMulFG_iff_finite.mpr ⟨{M.restrictUnit χ}, Set.finite_singleton _, rfl⟩
  have hχ_mem : M.restrictUnit χ ∈ PontryaginDual.dualAnnihilator k := by
    rw [hk_perp]
    exact Subgroup.subset_closure (Set.mem_singleton _)
  refine ⟨k, hk_compact, hk_perp ▸ hΓ_fg, hχ_mem, fun γ ξ hξ ↦ ?_⟩
  rw [PontryaginDual.mem_dualAnnihilator_iff]
  intro g hg
  have hsup : Subgroup.zpowers γ ⊔ k.map M.unitSubgroup.subtype ≤ ξ.toMonoidHom.ker := by
    refine sup_le ?_ ?_
    · rw [Subgroup.zpowers_le]
      exact hξ.1
    · rw [Subgroup.map_le_iff_le_comap]
      intro u hu
      change ξ (u : G) = 1
      have hres : M.restrictUnit ξ u = 1 := by
        rw [hξ.2]
        exact (PontryaginDual.mem_dualAnnihilator_iff.mp hχ_mem) u hu
      exact hres
  exact hsup hg

/-- Product Haar measure `μ = (M.splitEquiv.symm)_*(μ₁ ⊗ dt/t)` on `G` induced by a Haar measure
`μ₁` on `G¹` and the section `τ` (Situation 4.6.1.1(2)). -/
def splitHaarMeasure [MeasurableSpace G]
    (μ₁ : Measure M.unitSubgroup) : Measure G :=
  Measure.map M.splitEquiv.symm (μ₁.prod posRealMultHaar)

theorem splitHaarMeasure_def [MeasurableSpace G]
    (μ₁ : Measure M.unitSubgroup) :
    M.splitHaarMeasure μ₁ = Measure.map M.splitEquiv.symm (μ₁.prod posRealMultHaar) :=
  rfl

private theorem borelSpace_unitSubgroup_prod_posReal [MeasurableSpace G] [BorelSpace G] :
    BorelSpace (M.unitSubgroup × ℝ≥0ˣ) := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_posReal
  have : SecondCountableTopology M.unitSubgroup :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ℝ≥0ˣ := posRealExpEquiv.toHomeomorph.symm.secondCountableTopology
  infer_instance

/-- `splitHaarMeasure μ₁` is left-invariant whenever `μ₁` is a left-invariant measure on `G¹`
(in particular any Haar measure on the compact group `G¹`). -/
instance instIsMulLeftInvariant_splitHaarMeasure [MeasurableSpace G] [BorelSpace G]
    (μ₁ : Measure M.unitSubgroup) [Measure.IsMulLeftInvariant μ₁] :
    Measure.IsMulLeftInvariant (M.splitHaarMeasure μ₁) := by
  have : BorelSpace ℝ≥0ˣ := borelSpace_posReal
  have : BorelSpace (M.unitSubgroup × ℝ≥0ˣ) := M.borelSpace_unitSubgroup_prod_posReal
  have : SecondCountableTopology M.unitSubgroup :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ℝ≥0ˣ := posRealExpEquiv.toHomeomorph.symm.secondCountableTopology
  have : MeasurableMul₂ M.unitSubgroup := ⟨continuous_mul.measurable⟩
  have : IsTopologicalGroup ℝ≥0ˣ :=
    { continuous_mul := by
        have hmul : (fun p : ℝ≥0ˣ × ℝ≥0ˣ ↦ p.1 * p.2) =
            fun p ↦ posRealExpEquiv (posRealExpEquiv.symm p.1 * posRealExpEquiv.symm p.2) := by
          ext p
          simp [posRealExp_add]
        rw [hmul]
        exact posRealExpEquiv.continuous.comp
          ((posRealExpEquiv.symm.continuous.comp continuous_fst).mul
            (posRealExpEquiv.symm.continuous.comp continuous_snd))
      continuous_inv := by
        have hinv : (fun t : ℝ≥0ˣ ↦ t⁻¹) =
            fun t ↦ posRealExpEquiv (posRealExpEquiv.symm t)⁻¹ := by
          ext t
          simp [posRealExp_neg]
        rw [hinv]
        exact posRealExpEquiv.continuous.comp (posRealExpEquiv.symm.continuous.inv) }
  have : MeasurableMul₂ ℝ≥0ˣ := ⟨continuous_mul.measurable⟩
  constructor
  intro g
  have hmul : Measurable (fun x : G ↦ g * x) := (continuous_const.mul continuous_id).measurable
  have hsymm : Measurable (M.splitEquiv.symm : M.unitSubgroup × ℝ≥0ˣ → G) :=
    M.splitEquiv.symm.continuous.measurable
  have hprodmul : Measurable (fun p : M.unitSubgroup × ℝ≥0ˣ ↦ M.splitEquiv g * p) :=
    (continuous_const.mul continuous_id).measurable
  rw [splitHaarMeasure_def, Measure.map_map hmul hsymm]
  have hcomp : (fun x : G ↦ g * x) ∘ (M.splitEquiv.symm : M.unitSubgroup × ℝ≥0ˣ → G) =
      (M.splitEquiv.symm : M.unitSubgroup × ℝ≥0ˣ → G) ∘ (fun p ↦ M.splitEquiv g * p) := by
    ext p
    simp [map_mul]
  rw [hcomp, ← Measure.map_map hsymm hprodmul, map_mul_left_eq_self]

/-- **Product Fubini integration formula** for `splitHaarMeasure μ₁`:
`∫ g, f g ∂μ = ∫ u : G¹, (∫ x : ℝ, f (u * τ(e^x))) ∂μ₁`. -/
theorem integral_splitHaarMeasure [MeasurableSpace G] [BorelSpace G]
    (μ₁ : Measure M.unitSubgroup) [IsFiniteMeasure μ₁]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G → E} (hf : Integrable f (M.splitHaarMeasure μ₁)) :
    ∫ g, f g ∂(M.splitHaarMeasure μ₁) =
      ∫ u : M.unitSubgroup, (∫ x : ℝ, f ((u : G) * M.sectionHom (posRealExp x))) ∂μ₁ := by
  have : BorelSpace (M.unitSubgroup × ℝ≥0ˣ) := M.borelSpace_unitSubgroup_prod_posReal
  have hmeas : MeasurableEmbedding (M.splitEquiv.symm : M.unitSubgroup × ℝ≥0ˣ → G) :=
    M.splitEquiv.symm.toHomeomorph.measurableEmbedding
  rw [splitHaarMeasure_def, hmeas.integral_map]
  have hprod : Integrable (fun p : M.unitSubgroup × ℝ≥0ˣ ↦ f (M.splitEquiv.symm p))
      (μ₁.prod posRealMultHaar) :=
    hmeas.integrable_map_iff.mp (by simpa [splitHaarMeasure_def] using hf)
  rw [integral_prod _ hprod]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simpa [splitEquiv_symm_apply] using integral_posRealMultHaar fun t ↦ f ((u : G) * M.sectionHom t)

end Modulated

end ModulatedGroupDef

/-! ### 3. Concrete non-vacuity instance: `G = ℝ≥0ˣ × Circle` -/

section ConcreteWitness

/-- `ℝ≥0ˣ` is a topological group (transported from `Multiplicative ℝ` via `posRealExpEquiv`). -/
instance instIsTopologicalGroupPosReal : IsTopologicalGroup ℝ≥0ˣ where
  continuous_mul := by
    have hmul : (fun p : ℝ≥0ˣ × ℝ≥0ˣ ↦ p.1 * p.2) =
        fun p ↦ posRealExpEquiv (posRealExpEquiv.symm p.1 * posRealExpEquiv.symm p.2) := by
      ext p
      simp [posRealExp_add]
    rw [hmul]
    exact posRealExpEquiv.continuous.comp
      ((posRealExpEquiv.symm.continuous.comp continuous_fst).mul
        (posRealExpEquiv.symm.continuous.comp continuous_snd))
  continuous_inv := by
    have hinv : (fun t : ℝ≥0ˣ ↦ t⁻¹) =
        fun t ↦ posRealExpEquiv (posRealExpEquiv.symm t)⁻¹ := by
      ext t
      simp [posRealExp_neg]
    rw [hinv]
    exact posRealExpEquiv.continuous.comp (posRealExpEquiv.symm.continuous.inv)

/-- `ℝ≥0ˣ` is locally compact (transported from `Multiplicative ℝ` via `posRealExpEquiv`). -/
instance instLocallyCompactSpacePosReal : LocallyCompactSpace ℝ≥0ˣ :=
  posRealExpEquiv.toHomeomorph.symm.isClosedEmbedding.locallyCompactSpace

/-- `ℝ≥0ˣ` is second-countable (transported from `Multiplicative ℝ` via `posRealExpEquiv`). -/
instance instSecondCountableTopologyPosReal : SecondCountableTopology ℝ≥0ˣ :=
  posRealExpEquiv.toHomeomorph.symm.secondCountableTopology

/-- Canonical `ℝ>0`-modulated group structure on `ℝ≥0ˣ × Circle` with modulus `Prod.fst` and
section `t ↦ (t, 1)`. -/
def posRealCircleModulated : Modulated (ℝ≥0ˣ × Circle) where
  modNorm :=
    { toFun := Prod.fst
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_fst }
  isProper_modNorm := isProperMap_fst_of_compactSpace
  sectionHom :=
    { toFun := fun t ↦ (t, 1)
      map_one' := rfl
      map_mul' := fun _ _ ↦ by ext <;> simp
      continuous_toFun := continuous_id.prodMk continuous_const }
  modNorm_sectionHom := fun _ ↦ rfl

@[simp]
theorem posRealCircleModulated_normReal (p : ℝ≥0ˣ × Circle) :
    posRealCircleModulated.normReal p = ((p.1 : ℝ≥0) : ℝ) :=
  rfl

/-- Concrete element `γ = (2, 1) ∈ ℝ≥0ˣ × Circle` with `|γ| = 2 > 1`. -/
def twoCircleElement : ℝ≥0ˣ × Circle :=
  (Units.mk0 (2 : ℝ≥0) two_ne_zero, 1)

theorem one_lt_normReal_twoCircleElement :
    1 < posRealCircleModulated.normReal twoCircleElement := by
  norm_num [twoCircleElement, posRealCircleModulated_normReal]

end ConcreteWitness

end ModulatedGroup
