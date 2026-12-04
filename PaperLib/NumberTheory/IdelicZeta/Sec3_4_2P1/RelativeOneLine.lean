/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift

import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Geometry.Lie.Exponential.Units.Complex
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Dirichlet
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

/-!
# Norm-One Restriction, Connected Components, and the Relative One-Line of Hecke Characters

This module develops the structure of Hecke characters of a number field `K` relative to the
norm-one idele class group `C_K¹`, the parametrization of connected components by complex norm-power
twists, and the relative one-line obtained by excising an open vertical segment around the
principal norm character `‖·‖`.

Every continuous homomorphism `χ : C_K → ℂˣ` that restricts trivially to `C_K¹` factors through
the idele class norm `‖·‖ : C_K → ℝ>0` via the splitting `C_K ≃ C_K¹ × ℝ>0`, and is therefore a
complex power `‖·‖ ^ s` for a unique `s : ℂ`. Translating a character `χ` by `s ↦ χ · ‖·‖ ^ s`
injectively parametrizes its connected component in the dual group of `C_K`. On the locus of
characters with shift `1`, excising `{‖·‖ ^ (1 + i x) | -A < x < A}` yields the relative one-line
`relativeOneLine K A`, which retains the entire vertical line `Re s = 1` on every nontrivial
component and the complement of `(-A, A)` in the imaginary direction on the principal component.

## Main declarations

* `IdelicZeta.restrictsTriviallyOnNormOne`: predicate that a Hecke
  character is trivial on the norm-one idele class group `C_K¹`.
* `IdelicZeta.normPow_injective`: injectivity of `s ↦ ‖·‖ ^ s`.
* `IdelicZeta.eq_normPow_iff_restrictsTriviallyOnNormOne`: a Hecke
  character is a complex norm power iff it restricts trivially to `C_K¹`.
* `IdelicZeta.unitary_eq_normPow_I_iff_restrictsTriviallyOnNormOne`,
  `IdelicZeta.not_restrictsTriviallyOnNormOne_iff_forall_ne_normPow_I`,
  `IdelicZeta.eq_normPow_one_add_I_iff`: characterizations of unitary and
  shift-one norm powers.
* `IdelicZeta.restrictsTriviallyOnNormOne_iff_eq_one_of_isFiniteOrder`:
  the only finite-order Hecke character trivial on `C_K¹` is the trivial character.
* `IdelicZeta.componentParam`,
  `IdelicZeta.componentParam_injective`,
  `IdelicZeta.sameComponent_iff`,
  `IdelicZeta.unitaryPart_componentParam`: parametrization of connected
  components of Hecke characters by complex norm-power shifts.
* `IdelicZeta.relativeOneLine`,
  `IdelicZeta.shift_eq_one_of_mem_relativeOneLine`,
  `IdelicZeta.normPow_one_notMem_relativeOneLine`,
  `IdelicZeta.relativeOneLine_antitone`,
  `IdelicZeta.componentParam_mem_relativeOneLine_iff_of_not_restrictsTrivially`,
  `IdelicZeta.componentParam_normPow_I_mem_relativeOneLine_iff`,
  `IdelicZeta.eq_componentParam_unitaryPart_one`: the relative one-line
  and its componentwise description.
* `IdelicZeta.normPow_one_add_I_mul_two_mem_relativeOneLine_rat`,
  `IdelicZeta.normPow_one_notMem_relativeOneLine_rat`,
  `IdelicZeta.exists_finiteOrder_componentParam_one_mem_relativeOneLine_rat`:
  concrete witnesses over `ℚ`.
-/

public section
noncomputable section

open NumberField TauCeti.GlobalNumberFields
open scoped NumberField NNReal

namespace IdelicZeta

section NormOneRestriction

variable {K : Type*} [Field K] [NumberField K]

/-- A Hecke character **restricts trivially on the norm-one idele class group** when it takes the
value `1` on every element of `IdeleClassGroup.normOne K`. -/
def restrictsTriviallyOnNormOne (χ : HeckeCharacter K) : Prop :=
  ∀ c ∈ IdeleClassGroup.normOne K, χ c = 1

/-- Definitional characterization of `restrictsTriviallyOnNormOne`. -/
theorem restrictsTriviallyOnNormOne_def (χ : HeckeCharacter K) :
    restrictsTriviallyOnNormOne χ ↔ ∀ c ∈ IdeleClassGroup.normOne K, χ c = 1 :=
  Iff.rfl

/-- The trivial Hecke character restricts trivially on the norm-one idele class group. -/
@[simp]
theorem restrictsTriviallyOnNormOne_one :
    restrictsTriviallyOnNormOne (1 : HeckeCharacter K) :=
  fun _ _ ↦ rfl

/-- Every complex norm-power Hecke character restricts trivially on the norm-one idele class
group. -/
@[simp]
theorem restrictsTriviallyOnNormOne_normPow (s : ℂ) :
    restrictsTriviallyOnNormOne (HeckeCharacter.normPow K s) := by
  intro c hc
  apply Units.ext
  rw [HeckeCharacter.normPow_apply, IdeleClassGroup.mem_normOne_iff.mp hc]
  simp

/-- The product of two Hecke characters trivial on `C_K¹` is trivial on `C_K¹`. -/
theorem restrictsTriviallyOnNormOne.mul {χ ψ : HeckeCharacter K}
    (hχ : restrictsTriviallyOnNormOne χ) (hψ : restrictsTriviallyOnNormOne ψ) :
    restrictsTriviallyOnNormOne (χ * ψ) := by
  intro c hc
  rw [ContinuousMonoidHom.mul_apply, hχ c hc, hψ c hc, mul_one]

/-- The inverse of a Hecke character trivial on `C_K¹` is trivial on `C_K¹`. -/
theorem restrictsTriviallyOnNormOne.inv {χ : HeckeCharacter K}
    (hχ : restrictsTriviallyOnNormOne χ) :
    restrictsTriviallyOnNormOne χ⁻¹ := by
  intro c hc
  change (χ c)⁻¹ = 1
  rw [hχ c hc, inv_one]

/-- Inversion preserves triviality on the norm-one idele class group. -/
@[simp]
theorem restrictsTriviallyOnNormOne_inv_iff (χ : HeckeCharacter K) :
    restrictsTriviallyOnNormOne χ⁻¹ ↔ restrictsTriviallyOnNormOne χ :=
  ⟨fun h ↦ inv_inv χ ▸ h.inv, restrictsTriviallyOnNormOne.inv⟩

/-- The continuous exponential isomorphism `t ↦ exp t` from `Multiplicative ℝ` to `ℝ≥0ˣ`. -/
private def expNNRealHom : Multiplicative ℝ →ₜ* ℝ≥0ˣ where
  toFun t := Units.mk0 ⟨Real.exp (Multiplicative.toAdd t), (Real.exp_pos _).le⟩ <|
    NNReal.coe_ne_zero.mp (Real.exp_pos _).ne'
  map_one' := Units.ext <| NNReal.eq <| by
    change Real.exp 0 = 1
    exact Real.exp_zero
  map_mul' x y := Units.ext <| NNReal.eq <| by
    change Real.exp (Multiplicative.toAdd x + Multiplicative.toAdd y) =
      Real.exp (Multiplicative.toAdd x) * Real.exp (Multiplicative.toAdd y)
    exact Real.exp_add _ _
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    Continuous.subtype_mk (Real.continuous_exp.comp continuous_toAdd) _

private lemma coe_expNNRealHom_apply (t : ℝ) :
    ((expNNRealHom (Multiplicative.ofAdd t) : ℝ≥0) : ℝ) = Real.exp t :=
  rfl

private lemma expNNRealHom_log_eq (r : ℝ≥0ˣ) :
    expNNRealHom (Multiplicative.ofAdd (Real.log ((r : ℝ≥0) : ℝ))) = r := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_expNNRealHom_apply, Real.exp_log (NNReal.coe_pos.mpr r.ne_zero.bot_lt)]

private lemma normPow_comp_ideleClassNormSection_comp_expNNRealHom
    (w : InfinitePlace K) (s : ℂ) :
    (HeckeCharacter.normPow K s).comp ((ideleClassNormSection K w).comp expNNRealHom) =
      TauCeti.expUnitHom s := by
  refine ContinuousMonoidHom.ext fun t ↦ Units.ext ?_
  obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective t
  rw [ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.comp_toFun,
    HeckeCharacter.normPow_apply, ideleClassNorm_ideleClassNormSection,
    coe_expNNRealHom_apply, TauCeti.ofReal_exp_cpow, TauCeti.coe_expUnitHom_complex]

/-- The complex norm-power map `s ↦ ‖·‖ ^ s` on Hecke characters is injective. -/
theorem normPow_injective : Function.Injective (HeckeCharacter.normPow K) := by
  intro s s' h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  apply TauCeti.expUnitHom_injective
  rw [← normPow_comp_ideleClassNormSection_comp_expNNRealHom w s, h,
    normPow_comp_ideleClassNormSection_comp_expNNRealHom w s']

/-- Two complex norm-power Hecke characters are equal iff their exponents agree. -/
@[simp]
theorem normPow_inj {s t : ℂ} :
    HeckeCharacter.normPow K s = HeckeCharacter.normPow K t ↔ s = t :=
  normPow_injective.eq_iff

/-- A Hecke character is a complex power `‖·‖ ^ s` of the idele class norm iff it restricts
trivially on the norm-one idele class group `C_K¹`. -/
theorem eq_normPow_iff_restrictsTriviallyOnNormOne (χ : HeckeCharacter K) :
    (∃ s : ℂ, χ = HeckeCharacter.normPow K s) ↔ restrictsTriviallyOnNormOne χ := by
  constructor
  · rintro ⟨s, rfl⟩
    exact restrictsTriviallyOnNormOne_normPow s
  · intro hχ
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    let φ : Multiplicative ℝ →ₜ* ℂˣ :=
      χ.comp ((ideleClassNormSection K w).comp expNNRealHom)
    obtain ⟨s, hs, -⟩ := TauCeti.existsUnique_eq_expUnitHom_complex φ
    refine ⟨s, ContinuousMonoidHom.ext fun c ↦ ?_⟩
    have hsplit : c = ((normOneProdEquiv w c).1 : IdeleClassGroup (𝓞 K) K) *
        ideleClassNormSection K w (ideleClassNorm c) := by
      have h := (normOneProdEquiv w).symm_apply_apply c
      rw [normOneProdEquiv_symm_apply, normOneProdEquiv_snd] at h
      exact h.symm
    have h1 : χ ((normOneProdEquiv w c).1 : IdeleClassGroup (𝓞 K) K) = 1 :=
      hχ _ (normOneProdEquiv w c).1.2
    have h2 : HeckeCharacter.normPow K s ((normOneProdEquiv w c).1 : IdeleClassGroup (𝓞 K) K) = 1 :=
      restrictsTriviallyOnNormOne_normPow s _ (normOneProdEquiv w c).1.2
    rw [hsplit, map_mul, map_mul, h1, h2, one_mul, one_mul,
      ← expNNRealHom_log_eq (ideleClassNorm c)]
    have hφ := DFunLike.congr_fun
      (hs.trans (normPow_comp_ideleClassNormSection_comp_expNNRealHom w s).symm)
      (Multiplicative.ofAdd (Real.log ((ideleClassNorm c : ℝ≥0) : ℝ)))
    simpa [φ] using hφ

/-- A unitary Hecke character (one with shift `0`) is a purely imaginary norm power `‖·‖ ^ (i x)`
iff it restricts trivially on `C_K¹`. -/
theorem unitary_eq_normPow_I_iff_restrictsTriviallyOnNormOne {χ : HeckeCharacter K}
    (hχ : χ.shift = 0) :
    (∃ x : ℝ, χ = HeckeCharacter.normPow K (Complex.I * x)) ↔
      restrictsTriviallyOnNormOne χ := by
  constructor
  · rintro ⟨x, rfl⟩
    exact restrictsTriviallyOnNormOne_normPow _
  · intro htriv
    obtain ⟨s, rfl⟩ := (eq_normPow_iff_restrictsTriviallyOnNormOne χ).mpr htriv
    have hre : s.re = 0 := by simpa using hχ
    refine ⟨s.im, congrArg (HeckeCharacter.normPow K) ?_⟩
    apply Complex.ext <;> simp [hre]

/-- A unitary Hecke character restricts nontrivially to `C_K¹` iff it is not equal to any purely
imaginary norm power `‖·‖ ^ (i x)`. -/
theorem not_restrictsTriviallyOnNormOne_iff_forall_ne_normPow_I {χ : HeckeCharacter K}
    (hχ : χ.shift = 0) :
    ¬ restrictsTriviallyOnNormOne χ ↔
      ∀ x : ℝ, χ ≠ HeckeCharacter.normPow K (Complex.I * x) := by
  rw [← unitary_eq_normPow_I_iff_restrictsTriviallyOnNormOne hχ, not_exists]

/-- A Hecke character has the form `‖·‖ ^ (1 + i x)` for some `x : ℝ` iff it has shift `1` and
restricts trivially on `C_K¹`. -/
theorem eq_normPow_one_add_I_iff (c : HeckeCharacter K) :
    (∃ x : ℝ, c = HeckeCharacter.normPow K (1 + Complex.I * x)) ↔
      c.shift = 1 ∧ restrictsTriviallyOnNormOne c := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨by simp, restrictsTriviallyOnNormOne_normPow _⟩
  · rintro ⟨hshift, htriv⟩
    obtain ⟨s, rfl⟩ := (eq_normPow_iff_restrictsTriviallyOnNormOne c).mpr htriv
    have hre : s.re = 1 := by simpa using hshift
    refine ⟨s.im, congrArg (HeckeCharacter.normPow K) ?_⟩
    apply Complex.ext <;> simp [hre]

/-- A finite-order Hecke character restricts trivially on `C_K¹` iff it is the trivial character. -/
theorem restrictsTriviallyOnNormOne_iff_eq_one_of_isFiniteOrder {χ : HeckeCharacter K}
    (hχ : χ.IsFiniteOrder) :
    restrictsTriviallyOnNormOne χ ↔ χ = 1 := by
  constructor
  · intro htriv
    obtain ⟨s, rfl⟩ := (eq_normPow_iff_restrictsTriviallyOnNormOne χ).mpr htriv
    have hs : s = 0 := HeckeCharacter.isFiniteOrder_normPow_iff.mp hχ
    rw [hs, HeckeCharacter.normPow_zero]
  · rintro rfl
    exact restrictsTriviallyOnNormOne_one

end NormOneRestriction

section ComponentParam

variable {K : Type*} [Field K] [NumberField K]

/-- The connected-component parametrization `s ↦ χ · ‖·‖ ^ s` of Hecke characters based at `χ`. -/
def componentParam (χ : HeckeCharacter K) (s : ℂ) : HeckeCharacter K :=
  χ * HeckeCharacter.normPow K s

/-- Definitional formula for `componentParam`. -/
theorem componentParam_def (χ : HeckeCharacter K) (s : ℂ) :
    componentParam χ s = χ * HeckeCharacter.normPow K s :=
  (rfl)

/-- Evaluating `componentParam χ s` at an idele class `c`. -/
@[simp]
theorem componentParam_apply (χ : HeckeCharacter K) (s : ℂ)
    (c : IdeleClassGroup (𝓞 K) K) :
    componentParam χ s c = χ c * HeckeCharacter.normPow K s c :=
  (rfl)

/-- At `s = 0`, `componentParam χ` recovers `χ`. -/
@[simp]
theorem componentParam_zero (χ : HeckeCharacter K) :
    componentParam χ 0 = χ := by
  rw [componentParam_def, HeckeCharacter.normPow_zero]
  exact mul_one χ

/-- Repeated norm-power shifts add their complex parameters. -/
theorem componentParam_add (χ : HeckeCharacter K) (s t : ℂ) :
    componentParam (componentParam χ s) t = componentParam χ (s + t) := by
  rw [componentParam_def, componentParam_def, componentParam_def, HeckeCharacter.normPow_add,
    mul_assoc χ]

/-- The shift of `componentParam χ s` is `χ.shift + s.re`. -/
@[simp]
theorem shift_componentParam (χ : HeckeCharacter K) (s : ℂ) :
    (componentParam χ s).shift = χ.shift + s.re := by
  simp [componentParam_def]

/-- The component parametrization `s ↦ χ · ‖·‖ ^ s` is injective for every `χ`. -/
theorem componentParam_injective (χ : HeckeCharacter K) :
    Function.Injective (componentParam χ) := by
  intro s t h
  apply normPow_injective (K := K)
  have h' := congrArg (χ⁻¹ * ·) h
  rw [componentParam_def, componentParam_def, inv_mul_cancel_left χ, inv_mul_cancel_left χ] at h'
  exact h'

/-- Two points `componentParam χ s` and `componentParam χ t` coincide iff `s = t`. -/
@[simp]
theorem componentParam_inj (χ : HeckeCharacter K) {s t : ℂ} :
    componentParam χ s = componentParam χ t ↔ s = t :=
  (componentParam_injective χ).eq_iff

/-- Shifting a Hecke character by a complex norm power preserves triviality on `C_K¹`. -/
@[simp]
theorem restrictsTriviallyOnNormOne_componentParam_iff (χ : HeckeCharacter K) (s : ℂ) :
    restrictsTriviallyOnNormOne (componentParam χ s) ↔ restrictsTriviallyOnNormOne χ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul (restrictsTriviallyOnNormOne_normPow s)⟩
  have hχ : χ = componentParam (componentParam χ s) (-s) := by
    rw [componentParam_add, add_neg_cancel, componentParam_zero]
  rw [hχ]
  exact h.mul (restrictsTriviallyOnNormOne_normPow (-s))

/-- Two Hecke characters lie in the same connected component (differ by a complex norm power) iff
they agree on the norm-one idele class group `C_K¹`. -/
theorem sameComponent_iff (c₁ c₂ : HeckeCharacter K) :
    (∃ s : ℂ, c₂ = componentParam c₁ s) ↔
      ∀ u ∈ IdeleClassGroup.normOne K, c₁ u = c₂ u := by
  constructor
  · rintro ⟨s, rfl⟩ u hu
    rw [componentParam_apply, restrictsTriviallyOnNormOne_normPow s u hu, mul_one]
  · intro h
    have htriv : restrictsTriviallyOnNormOne (c₁⁻¹ * c₂) := by
      intro u hu
      change (c₁ u)⁻¹ * c₂ u = 1
      rw [h u hu, inv_mul_cancel]
    obtain ⟨s, hs⟩ := (eq_normPow_iff_restrictsTriviallyOnNormOne (c₁⁻¹ * c₂)).mpr htriv
    refine ⟨s, ?_⟩
    rw [componentParam_def, ← hs, mul_inv_cancel_left]

/-- For a unitary base character `χ`, the unitary part of `componentParam χ s` is
`χ · ‖·‖ ^ (i · Im s)`. -/
theorem unitaryPart_componentParam {χ : HeckeCharacter K} (hχ : χ.shift = 0) (s : ℂ) :
    (componentParam χ s).unitaryPart = χ * HeckeCharacter.normPow K (Complex.I * s.im) := by
  rw [HeckeCharacter.unitaryPart_def, componentParam_def, HeckeCharacter.shift_mul, hχ, zero_add,
    HeckeCharacter.shift_normPow, mul_assoc χ, ← HeckeCharacter.normPow_add]
  congr 2
  apply Complex.ext <;> simp

end ComponentParam

section RelativeOneLine

/-- The **relative one-line** of Hecke characters of `K` with cutoff `A : ℝ`: all characters of
shift `1` except the norm-power characters `‖·‖ ^ (1 + i x)` with `x ∈ (-A, A)`. -/
def relativeOneLine (K : Type*) [Field K] [NumberField K] (A : ℝ) : Set (HeckeCharacter K) :=
  {c : HeckeCharacter K | c.shift = 1 ∧ ¬ restrictsTriviallyOnNormOne c} ∪
    {c : HeckeCharacter K |
      ∃ x : ℝ, x ∉ Set.Ioo (-A) A ∧ c = HeckeCharacter.normPow K (1 + Complex.I * x)}

variable {K : Type*} [Field K] [NumberField K]

/-- Membership characterization for `relativeOneLine K A`. -/
theorem mem_relativeOneLine_iff (A : ℝ) (c : HeckeCharacter K) :
    c ∈ relativeOneLine K A ↔
      (c.shift = 1 ∧ ¬ restrictsTriviallyOnNormOne c) ∨
        ∃ x : ℝ, x ∉ Set.Ioo (-A) A ∧ c = HeckeCharacter.normPow K (1 + Complex.I * x) :=
  Iff.rfl

/-- Every Hecke character on the relative one-line has shift `1`. -/
theorem shift_eq_one_of_mem_relativeOneLine {A : ℝ} {c : HeckeCharacter K}
    (hc : c ∈ relativeOneLine K A) :
    c.shift = 1 := by
  rcases hc with ⟨hshift, -⟩ | ⟨x, -, rfl⟩
  · exact hshift
  · simp

/-- For `A > 0`, the principal norm character `‖·‖ = ‖·‖ ^ 1` is excluded from
`relativeOneLine K A`. -/
theorem normPow_one_notMem_relativeOneLine {A : ℝ} (hA : 0 < A) :
    HeckeCharacter.normPow K 1 ∉ relativeOneLine K A := by
  rintro (⟨-, hnt⟩ | ⟨x, hx, heq⟩)
  · exact hnt (restrictsTriviallyOnNormOne_normPow 1)
  · have h1 : (1 : ℂ) = 1 + Complex.I * x := normPow_injective heq
    have hx0 : x = 0 := by
      have him := congrArg Complex.im h1
      simpa using him.symm
    exact hx ⟨by linarith, by linarith⟩

/-- Increasing the cutoff parameter `A` shrinks the relative one-line `relativeOneLine K A`. -/
theorem relativeOneLine_antitone {A B : ℝ} (hAB : A ≤ B) :
    relativeOneLine K B ⊆ relativeOneLine K A := by
  intro c hc
  rcases hc with h | ⟨x, hx, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, fun hmem ↦ hx ⟨by linarith [hmem.1], by linarith [hmem.2]⟩, rfl⟩

/-- On the component of a unitary Hecke character `χ` nontrivial on `C_K¹`, `componentParam χ s`
lies on `relativeOneLine K A` iff `Re s = 1`. -/
theorem componentParam_mem_relativeOneLine_iff_of_not_restrictsTrivially
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (hnt : ¬ restrictsTriviallyOnNormOne χ)
    (A : ℝ) (s : ℂ) :
    componentParam χ s ∈ relativeOneLine K A ↔ s.re = 1 := by
  constructor
  · intro h
    have hs := shift_eq_one_of_mem_relativeOneLine h
    simpa [hχ] using hs
  · intro hs
    refine Or.inl ⟨by simp [hχ, hs], ?_⟩
    rwa [restrictsTriviallyOnNormOne_componentParam_iff]

/-- On the principal component parametrized from `‖·‖ ^ (i x₀)`, `componentParam` lands in
`relativeOneLine K A` iff `Re s = 1` and `Im s ∉ (-A - x₀, A - x₀)`. -/
theorem componentParam_normPow_I_mem_relativeOneLine_iff (x₀ A : ℝ) (s : ℂ) :
    componentParam (HeckeCharacter.normPow K (Complex.I * x₀)) s ∈ relativeOneLine K A ↔
      s.re = 1 ∧ s.im ∉ Set.Ioo (-A - x₀) (A - x₀) := by
  have hcomp : componentParam (HeckeCharacter.normPow K (Complex.I * x₀)) s =
      HeckeCharacter.normPow K (Complex.I * x₀ + s) := by
    rw [componentParam_def, HeckeCharacter.normPow_add]
  constructor
  · intro hc
    rcases hc with ⟨-, hnt⟩ | ⟨x, hx, heq⟩
    · exact (hnt (by simp)).elim
    · rw [hcomp] at heq
      have harg : Complex.I * x₀ + s = 1 + Complex.I * x := normPow_injective heq
      have hre : s.re = 1 := by
        have h := congrArg Complex.re harg
        simpa using h
      have him : x₀ + s.im = x := by
        have h := congrArg Complex.im harg
        simpa using h
      refine ⟨hre, fun hmem ↦ hx ⟨by linarith [hmem.1], by linarith [hmem.2]⟩⟩
  · rintro ⟨hre, him⟩
    refine Or.inr ⟨x₀ + s.im, fun hmem ↦ him ⟨by linarith [hmem.1], by linarith [hmem.2]⟩, ?_⟩
    rw [hcomp]
    congr 1
    apply Complex.ext <;> simp [hre]

/-- Every Hecke character of shift `1` equals `componentParam c.unitaryPart 1`. -/
theorem eq_componentParam_unitaryPart_one (c : HeckeCharacter K) (hc : c.shift = 1) :
    c = componentParam c.unitaryPart 1 := by
  rw [componentParam_def, ← Complex.ofReal_one, ← hc,
    HeckeCharacter.unitaryPart_mul_normPow_shift]

end RelativeOneLine

section RatWitnesses

/-- On `ℚ` with cutoff `A = 1`, the norm character `‖·‖ ^ (1 + 2i)` lies in
`relativeOneLine ℚ 1`. -/
theorem normPow_one_add_I_mul_two_mem_relativeOneLine_rat :
    HeckeCharacter.normPow ℚ (1 + Complex.I * 2) ∈ relativeOneLine ℚ 1 := by
  refine Or.inr ⟨2, fun h ↦ by linarith [h.2], ?_⟩
  norm_num

/-- On `ℚ` with cutoff `A = 1`, the principal norm character `‖·‖` does not lie in
`relativeOneLine ℚ 1`. -/
theorem normPow_one_notMem_relativeOneLine_rat :
    HeckeCharacter.normPow ℚ 1 ∉ relativeOneLine ℚ 1 :=
  normPow_one_notMem_relativeOneLine zero_lt_one

/-- On `ℚ`, the odd quadratic Dirichlet character modulo `4` yields a finite-order Hecke
character `χ` with shift `0`, nontrivial restriction to `C_ℚ¹`, and
`componentParam χ 1 ∈ relativeOneLine ℚ 1`. -/
theorem exists_finiteOrder_componentParam_one_mem_relativeOneLine_rat :
    ∃ χ : HeckeCharacter ℚ,
      χ.IsFiniteOrder ∧
      χ.shift = 0 ∧
      ¬ restrictsTriviallyOnNormOne χ ∧
      componentParam χ 1 ∈ relativeOneLine ℚ 1 := by
  let ψ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  let χ : HeckeCharacter ℚ := HeckeCharacter.ofDirichletCharacter 4 (by norm_num) ψ
  have hfin : χ.IsFiniteOrder := HeckeCharacter.isFiniteOrder_ofDirichletCharacter ψ
  have hshift : χ.shift = 0 := HeckeCharacter.shift_eq_zero_of_isOfFinOrder hfin
  have hne : χ ≠ 1 := by
    intro h1
    have hval := congrArg
      (fun η : HeckeCharacter ℚ ↦ ((η.infiniteComponent Rat.infinitePlace (-1) : ℂˣ) : ℂ)) h1
    rw [HeckeCharacter.coe_infiniteComponent_ofDirichletCharacter_neg_one] at hval
    have hχ4 : ZMod.χ₄ ((-1 : ℤ) : ZMod 4) = -1 := ZMod.χ₄_int_three_mod_four (by decide)
    rw [Int.cast_neg, Int.cast_one] at hχ4
    simp [ψ, hχ4] at hval
    norm_num at hval
  have hnt : ¬ restrictsTriviallyOnNormOne χ :=
    fun htriv ↦ hne ((restrictsTriviallyOnNormOne_iff_eq_one_of_isFiniteOrder hfin).mp htriv)
  refine ⟨χ, hfin, hshift, hnt, ?_⟩
  exact (componentParam_mem_relativeOneLine_iff_of_not_restrictsTrivially hshift hnt 1 1).mpr
    Complex.one_re

end RatWitnesses

end IdelicZeta
