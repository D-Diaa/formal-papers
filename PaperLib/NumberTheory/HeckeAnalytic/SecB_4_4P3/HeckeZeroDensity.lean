module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P3.ModulatedGroup
public import PaperLib.NumberTheory.RiemannHypothesis.Dedekind
public import PaperLib.NumberTheory.RiemannHypothesis.Generalized

import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
import PaperLib.NumberTheory.ClassFieldHecke.DirichletHeckeBridge
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassAnalytic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Dirichlet

/-!
# Ray-Class Zero-Density Bridge and Convergence of Mellin Sums Over Hecke Zeros

This module bridges the modulated idele-class character theory of
`PaperLib.NumberTheory.HeckeAnalytic.SecB_4_4P3.ModulatedGroup` with the global analytic
zero-counting bounds for primitive ray-class Hecke `L`-functions from
`PaperLib.NumberTheory.ClassFieldHecke.HeckeZeroExplicit`, establishing **Lemma B.4.4.9**
(absolute convergence of sums of Mellin transforms with rapid vertical decay over arbitrary subsets
of finite-order Hecke `L`-function zeros) together with GRH / Dedekind RH bridges.

## Main declarations

* Ray-class idele characters and classification:
  `rayClassCompactSubgroup`, `rayClassShiftChar`, `rayClassShiftChar_apply_eq_one_of_mem`,
  `rayClassShiftChar_charExponent`, `rayClassShiftChar_shift`, `rayClassShiftChar_injective`,
  `existsUnique_rayClassShiftChar_eq_of_trivial`, `exists_rayClassShiftChar_eq_of_trivial`.
* Hecke zero sets in the character group `HeckeCharacter K`:
  `rayClassHeckeZeroSet`, `finiteOrderHeckeZeroSet`, `mem_rayClassHeckeZeroSet_of_trivial`.
* Unconditional zero-density summability (Lemma B.4.4.9):
  `summable_rayClassHecke_zero_weighted_inv_pow`, `summable_rayClassHecke_zero_inv_pow`,
  `summable_norm_of_rapidDecay_on_rayClassHeckeZeroSet`,
  `summable_norm_of_trivial_and_rapidDecay_on_finiteOrderHeckeZeroSet`,
  `summable_norm_shift_of_trivial_and_rapidDecay_on_finiteOrderHeckeZeroSet`.
* Conditional Riemann hypothesis bridges:
  `shift_eq_half_of_dedekindRH`, `shift_eq_half_of_GRH_rat`.
* Non-degenerate intended-domain witness over `ℚ`:
  `witness_rat_heckeZeroDensityBridge`.
-/

public noncomputable section

namespace NumberTheory.HeckeAnalytic

open Complex Filter IsDedekindDomain NumberField Real Set TauCeti TauCeti.GlobalNumberFields
  TauCeti.LFunctions
open scoped BigOperators NNReal NumberField Topology

/-! ### 1. Ray-Class Characters with Complex Norm Shifts -/

/-- The compact open-in-`C_K¹` subgroup `U_𝔪 ∩ C_K¹` attached to a modulus `𝔪` of `K`. -/
@[expose] def rayClassCompactSubgroup (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) :
    Subgroup (IdeleClassGroup (𝓞 K) K) :=
  raySubgroup 𝔪 ⊓ IdeleClassGroup.normOne K

/-- The subgroup `rayClassCompactSubgroup K 𝔪` is compact in `C_K`. -/
theorem isCompact_rayClassCompactSubgroup (K : Type*) [Field K] [NumberField K] (𝔪 : Modulus K) :
    IsCompact ((rayClassCompactSubgroup K 𝔪 : Subgroup (IdeleClassGroup (𝓞 K) K)) :
      Set (IdeleClassGroup (𝓞 K) K)) :=
  isCompact_raySubgroup_inf_normOne K 𝔪

section RayClassShiftCharacters

variable {K : Type*} [Field K] [NumberField K]

/-- Membership characterization for `rayClassCompactSubgroup K 𝔪`. -/
@[simp] theorem mem_rayClassCompactSubgroup_iff (𝔪 : Modulus K) {x : IdeleClassGroup (𝓞 K) K} :
    x ∈ rayClassCompactSubgroup K 𝔪 ↔ x ∈ raySubgroup 𝔪 ∧ ideleClassNorm x = 1 := by
  simp [rayClassCompactSubgroup, IdeleClassGroup.mem_normOne_iff]

/-- The idele-class character `χ · ‖·‖ ^ s` built from a ray class character `χ` mod `𝔪` and a
complex shift `s : ℂ`. -/
@[expose] def rayClassShiftChar (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪) (s : ℂ) :
    HeckeCharacter K :=
  HeckeCharacter.ofRayClassCharacter 𝔪 χ * HeckeCharacter.normPow K s

/-- Evaluating `rayClassShiftChar 𝔪 χ s` at an idele class `x`. -/
@[simp] theorem rayClassShiftChar_apply (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪) (s : ℂ)
    (x : IdeleClassGroup (𝓞 K) K) :
    (rayClassShiftChar 𝔪 χ s x : ℂ) =
      (χ (rayClassQuotient 𝔪 x) : ℂ) * (((ideleClassNorm x : ℝ≥0) : ℝ) : ℂ) ^ s := by
  simp [rayClassShiftChar]

/-- Multiplying `rayClassShiftChar 𝔪 χ s` by `‖·‖ ^ t` adds `t` to the complex shift. -/
@[simp] theorem rayClassShiftChar_mul_normPow (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪)
    (s t : ℂ) :
    rayClassShiftChar 𝔪 χ s * HeckeCharacter.normPow K t = rayClassShiftChar 𝔪 χ (s + t) := by
  rw [rayClassShiftChar, rayClassShiftChar, mul_assoc (HeckeCharacter.ofRayClassCharacter 𝔪 χ),
    ← HeckeCharacter.normPow_add]

/-- Every `rayClassShiftChar 𝔪 χ s` is trivial on `rayClassCompactSubgroup K 𝔪`. -/
theorem rayClassShiftChar_apply_eq_one_of_mem (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪) (s : ℂ)
    {x : IdeleClassGroup (𝓞 K) K} (hx : x ∈ rayClassCompactSubgroup K 𝔪) :
    rayClassShiftChar 𝔪 χ s x = 1 := by
  obtain ⟨hray, hnorm⟩ := (mem_rayClassCompactSubgroup_iff 𝔪).mp hx
  have h1 : HeckeCharacter.ofRayClassCharacter 𝔪 χ x = 1 :=
    HeckeCharacter.ofRayClassCharacter_apply_eq_one_of_mem_raySubgroup χ hray
  have h2 : HeckeCharacter.normPow K s x = 1 := Units.ext <| by
    rw [HeckeCharacter.normPow_apply, hnorm]; simp
  rw [rayClassShiftChar, ContinuousMonoidHom.mul_apply, h1, h2, mul_one]

/-- The real shift of `rayClassShiftChar 𝔪 χ s` is `s.re`. -/
@[simp] theorem rayClassShiftChar_shift (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪) (s : ℂ) :
    (rayClassShiftChar 𝔪 χ s).shift = s.re := by
  simp [rayClassShiftChar]

/-- For every infinite place `w` of `K`, the modulated character exponent of
`rayClassShiftChar 𝔪 χ s` along `ideleClassNormSection K w` is `s`. -/
@[simp] theorem rayClassShiftChar_charExponent (𝔪 : Modulus K) (χ : RayClassCharacter 𝔪) (s : ℂ)
    (w : InfinitePlace K) :
    (ModulatedLCAGroup.ideleClassGroup K w).charExponent (rayClassShiftChar 𝔪 χ s) = s := by
  have hcomp :
      (rayClassShiftChar 𝔪 χ s).comp (ModulatedLCAGroup.ideleClassGroup K w).sectionHom =
        posRealCharacter s := ContinuousMonoidHom.ext fun t ↦ Units.ext <| by
    have hray : ideleClassNormSection K w t ∈ raySubgroup 𝔪 :=
      ideleClassNormSection_mem_raySubgroup K 𝔪 w t
    have h1 : HeckeCharacter.ofRayClassCharacter 𝔪 χ (ideleClassNormSection K w t) = 1 :=
      HeckeCharacter.ofRayClassCharacter_apply_eq_one_of_mem_raySubgroup χ hray
    rw [ContinuousMonoidHom.comp_toFun, ModulatedLCAGroup.ideleClassGroup_sectionHom,
      rayClassShiftChar, ContinuousMonoidHom.mul_apply, h1, one_mul,
      HeckeCharacter.normPow_apply, ideleClassNorm_ideleClassNormSection,
      coe_posRealCharacter_apply]
  have hcomp' : (rayClassShiftChar 𝔪 χ s).comp (ModulatedLCAGroup.ideleClassGroup K w).sectionHom =
      posRealCharacter ((ModulatedLCAGroup.ideleClassGroup K w).charExponent
        (rayClassShiftChar 𝔪 χ s)) :=
    (ModulatedLCAGroup.ideleClassGroup K w).comp_sectionHom_eq_posRealCharacter
      (rayClassShiftChar 𝔪 χ s)
  exact posRealCharacter_injective (hcomp'.symm.trans hcomp)

/-- Inducing a ray class character to a larger modulus preserves `rayClassShiftChar`. -/
@[simp] theorem rayClassShiftChar_induced {𝔪 𝔫 : Modulus K} (h : 𝔪 ∣ 𝔫)
    (χ : RayClassCharacter 𝔪) (s : ℂ) :
    rayClassShiftChar 𝔫 (χ.induced h) s = rayClassShiftChar 𝔪 χ s := by
  simp [rayClassShiftChar]

private lemma ofRayClassCharacter_eq_of_rayClassShiftChar_eq {𝔪 𝔫 : Modulus K}
    {χ₁ : RayClassCharacter 𝔪} {χ₂ : RayClassCharacter 𝔫} {s : ℂ}
    (h : rayClassShiftChar 𝔪 χ₁ s = rayClassShiftChar 𝔫 χ₂ s) :
    HeckeCharacter.ofRayClassCharacter 𝔪 χ₁ = HeckeCharacter.ofRayClassCharacter 𝔫 χ₂ :=
  ContinuousMonoidHom.ext fun x ↦ by
    have hx := DFunLike.congr_fun h x
    exact mul_right_cancel hx

/-- The map `(χ, s) ↦ rayClassShiftChar 𝔪 χ s` is injective. -/
theorem rayClassShiftChar_injective (𝔪 : Modulus K) :
    Function.Injective (fun p : RayClassCharacter 𝔪 × ℂ ↦ rayClassShiftChar 𝔪 p.1 p.2) := by
  rintro ⟨χ₁, s₁⟩ ⟨χ₂, s₂⟩ h
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hs : s₁ = s₂ := by
    have h' := congrArg (ModulatedLCAGroup.ideleClassGroup K w).charExponent h
    simpa [rayClassShiftChar_charExponent] using h'
  subst hs
  exact Prod.ext
    (HeckeCharacter.ofRayClassCharacter_injective 𝔪
      (ofRayClassCharacter_eq_of_rayClassShiftChar_eq h))
    rfl

/-- Every Hecke character trivial on `rayClassCompactSubgroup K 𝔪` has the form
`rayClassShiftChar 𝔪 χ s` for a unique pair `(χ, s) : RayClassCharacter 𝔪 × ℂ`. -/
theorem existsUnique_rayClassShiftChar_eq_of_trivial (𝔪 : Modulus K) (c : HeckeCharacter K)
    (hc : ∀ x ∈ rayClassCompactSubgroup K 𝔪, c x = 1) :
    ∃! p : RayClassCharacter 𝔪 × ℂ, c = rayClassShiftChar 𝔪 p.1 p.2 := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  set s : ℂ := (ModulatedLCAGroup.ideleClassGroup K w).charExponent c
  set ψ : HeckeCharacter K := c * HeckeCharacter.normPow K (-s)
  have hψ_ray : raySubgroup 𝔪 ≤ (ψ : IdeleClassGroup (𝓞 K) K →* ℂˣ).ker := by
    intro x hx
    set t : ℝ≥0ˣ := ideleClassNorm x
    set y : IdeleClassGroup (𝓞 K) K := x * (ideleClassNormSection K w t)⁻¹
    have hy_mem : y ∈ rayClassCompactSubgroup K 𝔪 := by
      rw [mem_rayClassCompactSubgroup_iff]
      refine ⟨mul_mem hx (inv_mem (ideleClassNormSection_mem_raySubgroup K 𝔪 w t)), ?_⟩
      simp [y, t]
    have hcy : c y = 1 := hc y hy_mem
    have hcx : c x = c (ideleClassNormSection K w t) := by
      have hmul : c x * (c (ideleClassNormSection K w t))⁻¹ = 1 := by
        simpa [y, map_mul, map_inv] using hcy
      exact eq_of_mul_inv_eq_one hmul
    have hc_sec : (c (ideleClassNormSection K w t) : ℂ) = (((t : ℝ≥0) : ℝ) : ℂ) ^ s := by
      simpa [ModulatedLCAGroup.ideleClassGroup_sectionHom, s] using
        (ModulatedLCAGroup.ideleClassGroup K w).coe_char_sectionHom c t
    change ψ x = 1
    refine Units.ext ?_
    rw [ContinuousMonoidHom.mul_apply, Units.val_mul, hcx, hc_sec,
      HeckeCharacter.normPow_apply, Units.val_one, ← Complex.cpow_add _ _
        (Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr t.ne_zero)).ne'),
      add_neg_cancel, Complex.cpow_zero]
  obtain ⟨χ, hχ⟩ := HeckeCharacter.mem_range_ofRayClassCharacter_iff.mpr hψ_ray
  have hceq : c = rayClassShiftChar 𝔪 χ s := ContinuousMonoidHom.ext fun x ↦ by
    have hx : (ψ * HeckeCharacter.normPow K s) x = c x := by
      rw [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.mul_apply, mul_assoc]
      have h1 : HeckeCharacter.normPow K (-s) x * HeckeCharacter.normPow K s x = 1 := by
        rw [← ContinuousMonoidHom.mul_apply, ← HeckeCharacter.normPow_add, neg_add_cancel,
          HeckeCharacter.normPow_zero]
        rfl
      rw [h1, mul_one]
    have hx' : (HeckeCharacter.ofRayClassCharacter 𝔪 χ * HeckeCharacter.normPow K s) x =
        (ψ * HeckeCharacter.normPow K s) x := by
      rw [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.mul_apply, hχ]
    exact hx.symm.trans hx'.symm
  refine ⟨(χ, s), hceq, fun ⟨χ', s'⟩ h' ↦ ?_⟩
  have heq : (fun p : RayClassCharacter 𝔪 × ℂ ↦ rayClassShiftChar 𝔪 p.1 p.2) (χ', s') =
      (fun p : RayClassCharacter 𝔪 × ℂ ↦ rayClassShiftChar 𝔪 p.1 p.2) (χ, s) :=
    h'.symm.trans hceq
  exact rayClassShiftChar_injective 𝔪 heq

/-- Existence form of `existsUnique_rayClassShiftChar_eq_of_trivial`. -/
theorem exists_rayClassShiftChar_eq_of_trivial (𝔪 : Modulus K) (c : HeckeCharacter K)
    (hc : ∀ x ∈ rayClassCompactSubgroup K 𝔪, c x = 1) :
    ∃ (χ : RayClassCharacter 𝔪) (s : ℂ), c = rayClassShiftChar 𝔪 χ s := by
  obtain ⟨⟨χ, s⟩, h, -⟩ := existsUnique_rayClassShiftChar_eq_of_trivial 𝔪 c hc
  exact ⟨χ, s, h⟩

end RayClassShiftCharacters

/-! ### 2. Zero Sets of Finite-Order Hecke `L`-Functions in `Ω(C_K)` -/

section HeckeZeroSets

/-- The set of idele-class characters `χ · ‖·‖ ^ ρ` attached to critical-strip zeros `ρ` of
primitive ray-class Hecke `L`-functions `rayClassHeckeL χ` for `χ : RayClassCharacter 𝔪`. -/
@[expose] def rayClassHeckeZeroSet (K : Type) [Field K] [NumberField K] (𝔪 : Modulus K) :
    Set (HeckeCharacter K) :=
  {c | ∃ (χ : RayClassCharacter 𝔪) (ρ : ℂ),
    ρ ∈ criticalStrip ∧ rayClassHeckeL χ ρ = 0 ∧ c = rayClassShiftChar 𝔪 χ ρ}

/-- Membership characterization for `rayClassHeckeZeroSet K 𝔪`. -/
@[simp] theorem mem_rayClassHeckeZeroSet_iff {K : Type} [Field K] [NumberField K]
    (𝔪 : Modulus K) {c : HeckeCharacter K} :
    c ∈ rayClassHeckeZeroSet K 𝔪 ↔
      ∃ (χ : RayClassCharacter 𝔪) (ρ : ℂ),
        ρ ∈ criticalStrip ∧ rayClassHeckeL χ ρ = 0 ∧ c = rayClassShiftChar 𝔪 χ ρ := Iff.rfl

/-- The union over all moduli `𝔪` of critical-strip zero characters of finite-order Hecke
`L`-functions of `K`. -/
@[expose] def finiteOrderHeckeZeroSet (K : Type) [Field K] [NumberField K] :
    Set (HeckeCharacter K) :=
  ⋃ 𝔪 : Modulus K, rayClassHeckeZeroSet K 𝔪

/-- Membership characterization for `finiteOrderHeckeZeroSet K`. -/
@[simp] theorem mem_finiteOrderHeckeZeroSet_iff {K : Type} [Field K] [NumberField K]
    {c : HeckeCharacter K} :
    c ∈ finiteOrderHeckeZeroSet K ↔ ∃ 𝔪 : Modulus K, c ∈ rayClassHeckeZeroSet K 𝔪 :=
  Set.mem_iUnion

/-- Every zero character of modulus `𝔪` lies in `finiteOrderHeckeZeroSet K`. -/
theorem rayClassHeckeZeroSet_subset_finiteOrder {K : Type} [Field K] [NumberField K]
    (𝔪 : Modulus K) : rayClassHeckeZeroSet K 𝔪 ⊆ finiteOrderHeckeZeroSet K :=
  Set.subset_iUnion _ 𝔪

/-- Every `c ∈ finiteOrderHeckeZeroSet K` that is trivial on `rayClassCompactSubgroup K 𝔪` already
belongs to `rayClassHeckeZeroSet K 𝔪`. -/
theorem mem_rayClassHeckeZeroSet_of_trivial {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} {c : HeckeCharacter K} (hc : c ∈ finiteOrderHeckeZeroSet K)
    (htriv : ∀ x ∈ rayClassCompactSubgroup K 𝔪, c x = 1) :
    c ∈ rayClassHeckeZeroSet K 𝔪 := by
  obtain ⟨𝔫, χₙ, ρ, hρ, hL, hc_eq⟩ := (mem_finiteOrderHeckeZeroSet_iff.mp hc)
  obtain ⟨χₘ, s, hc_eq'⟩ := exists_rayClassShiftChar_eq_of_trivial 𝔪 c htriv
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hsρ : s = ρ := by
    have h1 := congrArg (ModulatedLCAGroup.ideleClassGroup K w).charExponent
      (hc_eq'.symm.trans hc_eq)
    simpa [rayClassShiftChar_charExponent] using h1
  subst hsρ
  have hof : HeckeCharacter.ofRayClassCharacter 𝔪 χₘ =
      HeckeCharacter.ofRayClassCharacter 𝔫 χₙ :=
    ofRayClassCharacter_eq_of_rayClassShiftChar_eq (hc_eq'.symm.trans hc_eq)
  have hprim : PrimitiveRayClassCharacter.of χₘ = PrimitiveRayClassCharacter.of χₙ := by
    refine PrimitiveRayClassCharacter.eq_of_ofRayClassCharacter_eq ?_
    have hm_dvd := PrimitiveRayClassCharacter.conductor_of_dvd χₘ
    have hn_dvd := PrimitiveRayClassCharacter.conductor_of_dvd χₙ
    rw [← HeckeCharacter.ofRayClassCharacter_induced hm_dvd,
      PrimitiveRayClassCharacter.induced_character_of,
      ← HeckeCharacter.ofRayClassCharacter_induced hn_dvd,
      PrimitiveRayClassCharacter.induced_character_of, hof]
  have hLₘ : rayClassHeckeL χₘ s = 0 := by
    rw [rayClassHeckeL_def, hprim, ← rayClassHeckeL_def]
    exact hL
  exact ⟨χₘ, s, hρ, hLₘ, hc_eq'⟩

end HeckeZeroSets

/-! ### 3. Analyticity, Positive Zero Multiplicity, and Band Counting -/

section ZeroMultiplicityAndSummability

private lemma analyticOnNhd_rayClassHeckeL_compl_one_aux {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) :
    AnalyticOnNhd ℂ (rayClassHeckeL χ) {(1 : ℂ)}ᶜ := by
  intro s hs
  rw [rayClassHeckeL_def, ← rayClassLFunctionData_lFunction_eq_heckeLFunctionC]
  by_cases h1 : (PrimitiveRayClassCharacter.of χ).character = 1
  · have hprim1 : PrimitiveRayClassCharacter.of χ = 1 :=
      (primitive_character_eq_one_iff _).mp h1
    rw [hprim1]
    exact analyticAt_rayClassLFunctionData_lFunction_one hs
  · exact (differentiable_rayClassLFunctionData_lFunction h1).analyticAt s

private lemma rayClassHeckeL_ne_zero_of_one_lt_re {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) {s : ℂ} (hs : 1 < s.re) :
    rayClassHeckeL χ s ≠ 0 := by
  rw [rayClassHeckeL_def, heckeLFunctionC_eq_LSeries _ hs]
  have hsum : Summable (idealTerm K
      ((PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight :
        MultiplicativeIdealWeight K).toIdealArithmeticFunction s) := by
    simpa only [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using
      summable_idealTerm_of_unitary_of_one_lt_re
        (PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight hs
  simpa only [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using
    ((PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight :
      MultiplicativeIdealWeight K).LSeries_ne_zero_of_summable_idealTerm hsum

/-- Every zero of `rayClassHeckeL χ` in the open critical strip has analytic multiplicity at least
`1` (because `rayClassHeckeL χ` is analytic on `ℂ \ {1}` and nonvanishing on `Re s > 1`). -/
theorem one_le_analyticOrderNatAt_rayClassHeckeL {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) {ρ : ℂ} (hρ : ρ ∈ criticalStrip)
    (hL : rayClassHeckeL χ ρ = 0) :
    1 ≤ analyticOrderNatAt (rayClassHeckeL χ) ρ := by
  have hρ1 : ρ ≠ 1 := fun h ↦ by
    have hlt := ((mem_criticalStrip_iff ρ).mp hρ).2
    rw [h] at hlt; norm_num at hlt
  have hana_on : AnalyticOnNhd ℂ (rayClassHeckeL χ) {(1 : ℂ)}ᶜ :=
    analyticOnNhd_rayClassHeckeL_compl_one_aux χ
  have hana : AnalyticAt ℂ (rayClassHeckeL χ) ρ := hana_on ρ hρ1
  have hne_top : analyticOrderAt (rayClassHeckeL χ) ρ ≠ ⊤ := by
    intro htop
    have hpre : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank
        (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num) 1).isPreconnected
    have hev : rayClassHeckeL χ =ᶠ[𝓝 ρ] (0 : ℂ → ℂ) := analyticOrderAt_eq_top.mp htop
    have heq := hana_on.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hpre hρ1 hev
    have h2 : (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by norm_num
    exact rayClassHeckeL_ne_zero_of_one_lt_re χ (by norm_num : (1 : ℝ) < (2 : ℂ).re) (heq h2)
  have hne_zero : analyticOrderAt (rayClassHeckeL χ) ρ ≠ 0 := by
    rw [hana.analyticOrderAt_ne_zero]
    exact hL
  have hnat_ne : analyticOrderNatAt (rayClassHeckeL χ) ρ ≠ 0 := by
    intro h0
    have hcast :
        analyticOrderAt (rayClassHeckeL χ) ρ = (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℕ∞) :=
      (ENat.natCast_toNat hne_top).symm
    rw [h0, Nat.cast_zero] at hcast
    exact hne_zero hcast
  omega

private lemma finset_sum_analyticOrderNatAt_le_bandZeroCount {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) {t : ℝ} {S : Finset ℂ}
    (hS : ∀ ρ ∈ S, ρ ∈ criticalHorizontalBand t 1) :
    (∑ ρ ∈ S, (analyticOrderNatAt (rayClassHeckeL χ) ρ : ℝ)) ≤
      (rayClassBandZeroCount χ t 1 : ℝ) := by
  classical
  norm_cast
  rw [rayClassBandZeroCount_def]
  have hfm : MeromorphicOn (rayClassHeckeL χ) Set.univ := by
    rw [rayClassHeckeL_def]; exact (meromorphicNFOn_heckeLFunctionC _).meromorphicOn
  have hbd : Bornology.IsBounded (criticalHorizontalBand t 1) :=
    (isBounded_zeroBox 0 (|t| + 1)).subset fun ρ hρ ↦ by
      obtain ⟨h0, h1, him⟩ := (mem_criticalHorizontalBand_iff t 1 ρ).mp hρ
      refine (mem_zeroBox_iff 0 (|t| + 1) ρ).mpr ⟨h0.le, h1.le, ?_⟩
      linarith [abs_sub_abs_le_abs_sub ρ.im t]
  have hfin := TauCeti.zeroCount_support_finite
    (MeromorphicOn.divisor_finite_inter_support (f := rayClassHeckeL χ) hbd (subset_univ _))
  rw [TauCeti.zeroCount_def, finsum_mem_eq_sum _ hfin]
  have hdiv : ∀ ρ ∈ S, (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat =
      analyticOrderNatAt (rayClassHeckeL χ) ρ := fun ρ hρ ↦ by
    have hρ1 : ρ ≠ 1 := fun h ↦ by
      have hlt := ((mem_criticalHorizontalBand_iff t 1 ρ).mp (hS ρ hρ)).2.1
      rw [h] at hlt; norm_num at hlt
    rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hfm
      (analyticOnNhd_rayClassHeckeL_compl_one_aux χ ρ hρ1) (Set.mem_univ ρ), Int.toNat_natCast]
  set S' := S.filter fun ρ ↦ analyticOrderNatAt (rayClassHeckeL χ) ρ ≠ 0
  have heq : ∑ ρ ∈ S, analyticOrderNatAt (rayClassHeckeL χ) ρ =
      ∑ ρ ∈ S', (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat := by
    rw [← Finset.sum_filter_of_ne (p := fun ρ ↦ analyticOrderNatAt (rayClassHeckeL χ) ρ ≠ 0)
      fun _ _ h ↦ h]
    exact Finset.sum_congr rfl fun ρ hρ ↦ (hdiv ρ (Finset.mem_filter.mp hρ).1).symm
  rw [heq]
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ hfin.mem_toFinset.mpr ?_
  obtain ⟨hρS, hne⟩ := Finset.mem_filter.mp hρ
  exact ⟨hS ρ hρS, by rw [Function.mem_support, hdiv ρ hρS]; exact hne⟩

private lemma summable_log_add_mul_rpow {p : ℝ} (hp : 1 < p) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Summable fun n : ℕ ↦ (A + B * Real.log ((n : ℝ) + 4)) * ((n : ℝ) + 1) ^ (-p) := by
  set ε : ℝ := (p - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hq : -(p - ε) < -1 := by dsimp [ε]; linarith
  have hsum_base : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(p - ε)) := by
    have h0 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(p - ε)) := Real.summable_nat_rpow.mpr hq
    have h1 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(p - ε)) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-(p - ε))) 1).2 h0
    exact h1.congr fun n ↦ by rw [Nat.cast_add, Nat.cast_one]
  have hlog_le : ∀ n : ℕ, Real.log ((n : ℝ) + 4) ≤ (4 ^ ε / ε) * ((n : ℝ) + 1) ^ ε := fun n ↦ by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h4 : (n : ℝ) + 4 ≤ 4 * ((n : ℝ) + 1) := by linarith
    have hpow_pos : 0 < (4 * ((n : ℝ) + 1)) ^ ε := Real.rpow_pos_of_pos (by positivity) ε
    have hle1 : Real.log ((4 * ((n : ℝ) + 1)) ^ ε) ≤ (4 * ((n : ℝ) + 1)) ^ ε :=
      (Real.log_le_sub_one_of_pos hpow_pos).trans (by linarith)
    rw [Real.log_rpow (by positivity)] at hle1
    have hle2 : Real.log ((n : ℝ) + 4) ≤ Real.log (4 * ((n : ℝ) + 1)) :=
      Real.log_le_log (by positivity) h4
    have hle3 : Real.log (4 * ((n : ℝ) + 1)) ≤ (4 * ((n : ℝ) + 1)) ^ ε / ε :=
      (le_div_iff₀ hε).mpr (by linarith)
    refine hle2.trans (hle3.trans_eq ?_)
    rw [Real.mul_rpow (by norm_num) hn1.le, mul_div_right_comm]
  have hC : 0 ≤ A + B * (4 ^ ε / ε) := by positivity
  refine (hsum_base.mul_left (A + B * (4 ^ ε / ε))).of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 4) := Real.log_nonneg (by linarith)
    positivity
  · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1le : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ε :=
      Real.one_le_rpow (by linarith) hε.le
    have hbound : A + B * Real.log ((n : ℝ) + 4) ≤
        (A + B * (4 ^ ε / ε)) * ((n : ℝ) + 1) ^ ε := by
      have h1 : A ≤ A * ((n : ℝ) + 1) ^ ε := le_mul_of_one_le_right hA h1le
      have h2 : B * Real.log ((n : ℝ) + 4) ≤ B * (4 ^ ε / ε) * ((n : ℝ) + 1) ^ ε := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hlog_le n) hB
      linarith
    calc (A + B * Real.log ((n : ℝ) + 4)) * ((n : ℝ) + 1) ^ (-p)
        ≤ ((A + B * (4 ^ ε / ε)) * ((n : ℝ) + 1) ^ ε) * ((n : ℝ) + 1) ^ (-p) :=
          mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hn1.le _)
      _ = (A + B * (4 ^ ε / ε)) * (((n : ℝ) + 1) ^ ε * ((n : ℝ) + 1) ^ (-p)) := by ring
      _ = (A + B * (4 ^ ε / ε)) * ((n : ℝ) + 1) ^ (-(p - ε)) := by
          rw [← Real.rpow_add hn1]; congr 2; ring

/-- **Unconditional multiplicity-weighted inverse-power summability over Hecke zeros**:
for every number field `K`, modulus `𝔪`, ray class character `χ : RayClassCharacter 𝔪`, and
exponent `p > 1`, the sum `∑_ρ m(ρ) · (1 + |Im ρ|)^{-p}` over critical-strip zeros `ρ` of
`rayClassHeckeL χ` converges. -/
theorem summable_rayClassHecke_zero_weighted_inv_pow {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) {p : ℝ} (hp : 1 < p) :
    Summable fun ρ : {ρ : ℂ // ρ ∈ criticalStrip ∧ rayClassHeckeL χ ρ = 0} ↦
      (analyticOrderNatAt (rayClassHeckeL χ) ρ.1 : ℝ) * (1 + |ρ.1.im|) ^ (-p) := by
  classical
  obtain ⟨_, _, C_LO, hC_LO, hLO⟩ :=
    heckeTate_analyticZeros_explicitFormula_and_primeIdeal.{0, 0}.2.2.1
  have hband := (hLO K 𝔪).1 χ
  set Q : ℝ := ((NumberField.discr K).natAbs *
    Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ)
  have hQ1 : 1 ≤ Q := by
    have h1 : 1 ≤ (NumberField.discr K).natAbs :=
      Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
    have h2 : 1 ≤ Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart :=
      Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp
        (PrimitiveRayClassCharacter.of χ).conductor.finitePart_ne_zero)
    have hprod : (1 : ℝ) ≤ ((NumberField.discr K).natAbs *
        Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℕ) := by
      exact_mod_cast Nat.mul_le_mul h1 h2
    simpa [Q] using hprod
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  set A : ℝ := 2 * C_LO * Real.log Q
  set B : ℝ := 2 * C_LO * (Module.finrank ℚ K : ℝ)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hsum_nat := summable_log_add_mul_rpow hp A B hA hB
  refine summable_of_sum_le
    (c := ∑' n : ℕ, (A + B * Real.log ((n : ℝ) + 4)) * ((n : ℝ) + 1) ^ (-p))
    (fun ρ ↦ by positivity) fun F ↦ ?_
  set N : ℕ := F.sup (fun ρ ↦ Nat.floor |ρ.1.im|) + 1
  have hF_part : ∀ ρ ∈ F, Nat.floor |ρ.1.im| ∈ Finset.range N := fun ρ hρ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun ρ ↦ Nat.floor |ρ.1.im|) hρ))
  rw [← Finset.sum_fiberwise_of_maps_to hF_part]
  have hslice_le : ∀ n ∈ Finset.range N,
      ∑ ρ ∈ F.filter (fun ρ ↦ Nat.floor |ρ.1.im| = n),
          (analyticOrderNatAt (rayClassHeckeL χ) ρ.1 : ℝ) * (1 + |ρ.1.im|) ^ (-p) ≤
        (A + B * Real.log ((n : ℝ) + 4)) * ((n : ℝ) + 1) ^ (-p) := fun n _ ↦ by
    set Fn := F.filter (fun ρ ↦ Nat.floor |ρ.1.im| = n)
    set Sn : Finset ℂ := Fn.image Subtype.val
    set Sn_pos : Finset ℂ := Sn.filter (fun z : ℂ ↦ 0 ≤ z.im)
    set Sn_neg : Finset ℂ := Sn.filter (fun z : ℂ ↦ ¬ 0 ≤ z.im)
    have hpow_le : ∀ ρ ∈ Fn, (1 + |ρ.1.im|) ^ (-p) ≤ ((n : ℝ) + 1) ^ (-p) := fun ρ hρ ↦ by
      have hfl : Nat.floor |ρ.1.im| = n := (Finset.mem_filter.mp hρ).2
      have hge : (n : ℝ) ≤ |ρ.1.im| := hfl ▸ Nat.floor_le (abs_nonneg _)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hstep1 : ∑ ρ ∈ Fn,
          (analyticOrderNatAt (rayClassHeckeL χ) ρ.1 : ℝ) * (1 + |ρ.1.im|) ^ (-p) ≤
        (∑ z ∈ Sn, (analyticOrderNatAt (rayClassHeckeL χ) z : ℝ)) * ((n : ℝ) + 1) ^ (-p) := by
      have hsum_img : ∑ z ∈ Sn, (analyticOrderNatAt (rayClassHeckeL χ) z : ℝ) =
          ∑ ρ ∈ Fn, (analyticOrderNatAt (rayClassHeckeL χ) ρ.1 : ℝ) :=
        Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h
      rw [hsum_img, Finset.sum_mul]
      exact Finset.sum_le_sum fun ρ hρ ↦
        mul_le_mul_of_nonneg_left (hpow_le ρ hρ) (Nat.cast_nonneg _)
    have hSn_mem : ∀ z ∈ Sn, z ∈ criticalStrip ∧ (n : ℝ) ≤ |z.im| ∧ |z.im| < (n : ℝ) + 1 := by
      intro z hz
      obtain ⟨ρ, hρFn, rfl⟩ := Finset.mem_image.mp hz
      have hfl : Nat.floor |ρ.1.im| = n := (Finset.mem_filter.mp hρFn).2
      exact ⟨ρ.2.1, hfl ▸ Nat.floor_le (abs_nonneg _), hfl ▸ Nat.lt_floor_add_one _⟩
    have hpos_band : ∀ z ∈ Sn_pos, z ∈ criticalHorizontalBand ((n : ℝ) + 1) 1 := fun z hz ↦ by
      obtain ⟨hzSn, him0⟩ := Finset.mem_filter.mp hz
      obtain ⟨hcs, hlo, hhi⟩ := hSn_mem z hzSn
      rw [mem_criticalStrip_iff] at hcs
      rw [abs_of_nonneg him0] at hlo hhi
      exact (mem_criticalHorizontalBand_iff _ _ _).mpr
        ⟨hcs.1, hcs.2, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hneg_band : ∀ z ∈ Sn_neg, z ∈ criticalHorizontalBand (-((n : ℝ) + 1)) 1 := fun z hz ↦ by
      obtain ⟨hzSn, him0⟩ := Finset.mem_filter.mp hz
      push Not at him0
      obtain ⟨hcs, hlo, hhi⟩ := hSn_mem z hzSn
      rw [mem_criticalStrip_iff] at hcs
      rw [abs_of_neg him0] at hlo hhi
      exact (mem_criticalHorizontalBand_iff _ _ _).mpr
        ⟨hcs.1, hcs.2, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hcnt_pos := finset_sum_analyticOrderNatAt_le_bandZeroCount χ hpos_band
    have hcnt_neg := finset_sum_analyticOrderNatAt_le_bandZeroCount χ hneg_band
    have hcnt_tot : ∑ z ∈ Sn, (analyticOrderNatAt (rayClassHeckeL χ) z : ℝ) ≤
        A + B * Real.log ((n : ℝ) + 4) := by
      rw [← Finset.sum_filter_add_sum_filter_not Sn (fun z : ℂ ↦ 0 ≤ z.im)]
      have hb1 := hband ((n : ℝ) + 1)
      have hb2 := hband (-((n : ℝ) + 1))
      rw [abs_neg] at hb2
      have habs : |((n : ℝ) + 1)| = (n : ℝ) + 1 := abs_of_pos (by positivity)
      rw [habs] at hb1 hb2
      have hsum_le : (rayClassBandZeroCount χ ((n : ℝ) + 1) 1 : ℝ) +
          (rayClassBandZeroCount χ (-((n : ℝ) + 1)) 1 : ℝ) ≤ A + B * Real.log ((n : ℝ) + 4) := by
        have h34 : (n : ℝ) + 1 + 3 = (n : ℝ) + 4 := by ring
        rw [h34] at hb1 hb2
        dsimp only [A, B, Q] at hb1 hb2 ⊢
        linarith
      exact (add_le_add hcnt_pos hcnt_neg).trans hsum_le
    exact hstep1.trans (mul_le_mul_of_nonneg_right hcnt_tot (Real.rpow_nonneg (by positivity) _))
  exact (Finset.sum_le_sum hslice_le).trans (hsum_nat.sum_le_tsum (Finset.range N) fun n _ ↦ by
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 4) := Real.log_nonneg (by linarith)
    positivity)

/-- **Unconditional unweighted inverse-power summability over Hecke zeros**:
for every number field `K`, modulus `𝔪`, ray class character `χ : RayClassCharacter 𝔪`, and
exponent `p > 1`, `∑_ρ (1 + |Im ρ|)^{-p}` over critical-strip zeros `ρ` of `rayClassHeckeL χ`
converges. -/
theorem summable_rayClassHecke_zero_inv_pow {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) {p : ℝ} (hp : 1 < p) :
    Summable fun ρ : {ρ : ℂ // ρ ∈ criticalStrip ∧ rayClassHeckeL χ ρ = 0} ↦
      (1 + |ρ.1.im|) ^ (-p) := by
  refine (summable_rayClassHecke_zero_weighted_inv_pow χ hp).of_nonneg_of_le
    (fun _ ↦ by positivity) fun ρ ↦ ?_
  have h1 : (1 : ℝ) ≤ (analyticOrderNatAt (rayClassHeckeL χ) ρ.1 : ℝ) := by
    exact_mod_cast one_le_analyticOrderNatAt_rayClassHeckeL χ ρ.2.1 ρ.2.2
  have hrp : 0 ≤ (1 + |ρ.1.im|) ^ (-p) := Real.rpow_nonneg (by positivity) _
  simpa using mul_le_mul_of_nonneg_right h1 hrp

/-- **Lemma B.4.4.9 (fixed-modulus version)**: if `Φ : HeckeCharacter K → ℂ` decays as
`O((1 + |Im s|)^{-2})` uniformly on the critical strip `0 < Re s < 1` along `rayClassShiftChar 𝔪`,
then `∑_{c ∈ Z} ‖Φ c‖` converges for every subset `Z ⊆ rayClassHeckeZeroSet K 𝔪`. -/
theorem summable_norm_of_rapidDecay_on_rayClassHeckeZeroSet {K : Type} [Field K] [NumberField K]
    (𝔪 : Modulus K) {Φ : HeckeCharacter K → ℂ}
    (hdecay : ∃ C ≥ (0 : ℝ), ∀ (χ : RayClassCharacter 𝔪) (s : ℂ),
      0 < s.re → s.re < 1 → (1 + |s.im|) ^ 2 * ‖Φ (rayClassShiftChar 𝔪 χ s)‖ ≤ C)
    (Z : Set (HeckeCharacter K)) (hZ : Z ⊆ rayClassHeckeZeroSet K 𝔪) :
    Summable fun c : Z ↦ ‖Φ c.1‖ := by
  classical
  obtain ⟨C, hC, hbd⟩ := hdecay
  let _ : Fintype (RayClassGroup 𝔪) := Fintype.ofFinite (RayClassGroup 𝔪)
  let _ : Fintype (RayClassCharacter 𝔪) := Fintype.ofFinite (RayClassCharacter 𝔪)
  let idx := Σ χ : RayClassCharacter 𝔪,
    {ρ : ℂ // ρ ∈ criticalStrip ∧ rayClassHeckeL χ ρ = 0}
  have hsum_idx : Summable fun x : idx ↦ C * (1 + |x.2.1.im|) ^ (-(2 : ℝ)) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ by positivity)]
    exact ⟨fun χ ↦ (summable_rayClassHecke_zero_inv_pow χ one_lt_two).mul_left C,
      Summable.of_finite⟩
  let toIdx : Z → idx := fun c ↦
    let h := (mem_rayClassHeckeZeroSet_iff 𝔪).mp (hZ c.2)
    ⟨h.choose, ⟨h.choose_spec.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1⟩⟩
  have htoIdx_eq : ∀ c : Z, c.1 = rayClassShiftChar 𝔪 (toIdx c).1 (toIdx c).2.1 := fun c ↦
    ((mem_rayClassHeckeZeroSet_iff 𝔪).mp (hZ c.2)).choose_spec.choose_spec.2.2
  have htoIdx_inj : Function.Injective toIdx := fun c₁ c₂ h ↦ Subtype.ext <| by
    rw [htoIdx_eq c₁, htoIdx_eq c₂]
    exact congrArg (fun x : idx ↦ rayClassShiftChar 𝔪 x.1 x.2.1) h
  have hsum_comp : Summable fun c : Z ↦ C * (1 + |(toIdx c).2.1.im|) ^ (-(2 : ℝ)) :=
    hsum_idx.comp_injective htoIdx_inj
  refine hsum_comp.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun c ↦ ?_
  have hcs := (mem_criticalStrip_iff _).mp (toIdx c).2.2.1
  have hle := hbd (toIdx c).1 (toIdx c).2.1 hcs.1 hcs.2
  have hpos : 0 < (1 + |(toIdx c).2.1.im|) ^ 2 := by positivity
  rw [htoIdx_eq c]
  have hpow : (1 + |(toIdx c).2.1.im|) ^ (-(2 : ℝ)) = ((1 + |(toIdx c).2.1.im|) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast]
  rw [hpow, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact hle

/-- **Lemma B.4.4.9 (full finite-order Hecke zero set)**: if `Φ : HeckeCharacter K → ℂ` vanishes
outside characters trivial on `rayClassCompactSubgroup K 𝔪` and satisfies an `O((1 + |Im s|)^{-2})`
bound on `0 < Re s < 1` along `rayClassShiftChar 𝔪`, then `∑_{c ∈ Z} ‖Φ c‖` converges for every
subset `Z ⊆ finiteOrderHeckeZeroSet K`. -/
theorem summable_norm_of_trivial_and_rapidDecay_on_finiteOrderHeckeZeroSet
    {K : Type} [Field K] [NumberField K] (𝔪 : Modulus K) {Φ : HeckeCharacter K → ℂ}
    (hsupp : ∀ c : HeckeCharacter K, (∃ x ∈ rayClassCompactSubgroup K 𝔪, c x ≠ 1) → Φ c = 0)
    (hdecay : ∃ C ≥ (0 : ℝ), ∀ (χ : RayClassCharacter 𝔪) (s : ℂ),
      0 < s.re → s.re < 1 → (1 + |s.im|) ^ 2 * ‖Φ (rayClassShiftChar 𝔪 χ s)‖ ≤ C)
    (Z : Set (HeckeCharacter K)) (hZ : Z ⊆ finiteOrderHeckeZeroSet K) :
    Summable fun c : Z ↦ ‖Φ c.1‖ := by
  classical
  let Z' : Set (HeckeCharacter K) := Z ∩ rayClassHeckeZeroSet K 𝔪
  have hsum_Z' : Summable fun c : Z' ↦ ‖Φ c.1‖ :=
    summable_norm_of_rapidDecay_on_rayClassHeckeZeroSet 𝔪 hdecay Z' Set.inter_subset_right
  have hzero_out : ∀ c : Z, c.1 ∉ rayClassHeckeZeroSet K 𝔪 → ‖Φ c.1‖ = 0 := fun c hc ↦ by
    have hnot : ¬ ∀ x ∈ rayClassCompactSubgroup K 𝔪, c.1 x = 1 :=
      fun htriv ↦ hc (mem_rayClassHeckeZeroSet_of_trivial (hZ c.2) htriv)
    push Not at hnot
    rw [hsupp c.1 hnot, norm_zero]
  let f : Z → ℝ := fun c ↦ ‖Φ c.1‖
  let S : Set Z := {c : Z | c.1 ∈ rayClassHeckeZeroSet K 𝔪}
  have heq_ind : f = S.indicator f := funext fun c ↦ by
    by_cases hc : c ∈ S
    · simp [Set.indicator_of_mem hc]
    · simp [Set.indicator_of_notMem hc, f, hzero_out c hc]
  change Summable f
  rw [heq_ind, ← summable_subtype_iff_indicator]
  let e : S ≃ Z' :=
    { toFun := fun ⟨⟨c, hcZ⟩, hcM⟩ ↦ ⟨c, hcZ, hcM⟩
      invFun := fun ⟨c, hcZ, hcM⟩ ↦ ⟨⟨c, hcZ⟩, hcM⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact hsum_Z'.comp_injective e.injective

/-- **Lemma B.4.4.9 with arbitrary real shift `a : ℝ`**: if `Φ : HeckeCharacter K → ℂ` vanishes
outside characters trivial on `rayClassCompactSubgroup K 𝔪` and satisfies an `O((1 + |Im s|)^{-2})`
bound on the shifted strip `a < Re s < a + 1`, then `∑_{c ∈ Z} ‖Φ (c * ‖·‖ ^ a)‖` converges for
every subset `Z ⊆ finiteOrderHeckeZeroSet K`. -/
theorem summable_norm_shift_of_trivial_and_rapidDecay_on_finiteOrderHeckeZeroSet
    {K : Type} [Field K] [NumberField K] (𝔪 : Modulus K) (a : ℝ) {Φ : HeckeCharacter K → ℂ}
    (hsupp : ∀ c : HeckeCharacter K, (∃ x ∈ rayClassCompactSubgroup K 𝔪, c x ≠ 1) → Φ c = 0)
    (hdecay : ∃ C ≥ (0 : ℝ), ∀ (χ : RayClassCharacter 𝔪) (s : ℂ),
      a < s.re → s.re < a + 1 → (1 + |s.im|) ^ 2 * ‖Φ (rayClassShiftChar 𝔪 χ s)‖ ≤ C)
    (Z : Set (HeckeCharacter K)) (hZ : Z ⊆ finiteOrderHeckeZeroSet K) :
    Summable fun c : Z ↦ ‖Φ (c.1 * HeckeCharacter.normPow K (a : ℂ))‖ := by
  let Φa : HeckeCharacter K → ℂ := fun c ↦ Φ (c * HeckeCharacter.normPow K (a : ℂ))
  have hsupp_a : ∀ c : HeckeCharacter K,
      (∃ x ∈ rayClassCompactSubgroup K 𝔪, c x ≠ 1) → Φa c = 0 := fun c ⟨x, hx, hne⟩ ↦ by
    apply hsupp (c * HeckeCharacter.normPow K (a : ℂ))
    refine ⟨x, hx, ?_⟩
    have hnorm1 : ideleClassNorm x = 1 := ((mem_rayClassCompactSubgroup_iff 𝔪).mp hx).2
    have hnp : HeckeCharacter.normPow K (a : ℂ) x = 1 := Units.ext <| by
      rw [HeckeCharacter.normPow_apply, hnorm1]; simp
    rw [ContinuousMonoidHom.mul_apply, hnp, mul_one]
    exact hne
  obtain ⟨C, hC, hbd⟩ := hdecay
  have hdecay_a : ∃ C ≥ (0 : ℝ), ∀ (χ : RayClassCharacter 𝔪) (s : ℂ),
      0 < s.re → s.re < 1 → (1 + |s.im|) ^ 2 * ‖Φa (rayClassShiftChar 𝔪 χ s)‖ ≤ C := by
    refine ⟨C, hC, fun χ s h0 h1 ↦ ?_⟩
    dsimp only [Φa]
    rw [rayClassShiftChar_mul_normPow]
    have hre0 : a < (s + (a : ℂ)).re := by simp; linarith
    have hre1 : (s + (a : ℂ)).re < a + 1 := by simp; linarith
    have him : (s + (a : ℂ)).im = s.im := by simp
    simpa [him] using hbd χ (s + (a : ℂ)) hre0 hre1
  exact summable_norm_of_trivial_and_rapidDecay_on_finiteOrderHeckeZeroSet
    𝔪 hsupp_a hdecay_a Z hZ

end ZeroMultiplicityAndSummability

/-! ### 4. Conditional Riemann Hypothesis Bridges -/

section RiemannHypothesisBridges

/-- Under `NumberField.RiemannHypothesis K`, every zero character `rayClassShiftChar 1 1 ρ` of the
Dedekind zeta function of `K` in the critical strip has real shift `1 / 2`. -/
theorem shift_eq_half_of_dedekindRH {K : Type} [Field K] [NumberField K]
    (hRH : NumberField.RiemannHypothesis K) {c : HeckeCharacter K}
    (hc : ∃ ρ : ℂ, ρ ∈ criticalStrip ∧
      rayClassHeckeL (1 : RayClassCharacter (Modulus.one K)) ρ = 0 ∧
      c = rayClassShiftChar (Modulus.one K) 1 ρ) :
    c.shift = 1 / 2 := by
  obtain ⟨ρ, hρ, hL, rfl⟩ := hc
  rw [mem_criticalStrip_iff] at hρ
  rw [rayClassHeckeL_one] at hL
  rw [rayClassShiftChar_shift]
  exact hRH ρ hρ.1 hρ.2 hL

private lemma rayClassHeckeL_rat_eq_dirichlet {𝔪 : Modulus ℚ} (χ : RayClassCharacter 𝔪)
    {s : ℂ} (hs : s ≠ 1) :
    let ψ := PrimitiveRayClassCharacter.of χ
    let q : ℕ := Ideal.absNorm ψ.conductor.finitePart
    have hq : q ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot
    have : NeZero q := ⟨hq⟩
    ∃ η : DirichletCharacter ℂ q, rayClassHeckeL χ s = η.LFunction s := by
  dsimp only
  set ψ := PrimitiveRayClassCharacter.of χ
  set q : ℕ := Ideal.absNorm ψ.conductor.finitePart
  have hq : q ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot
  have : NeZero q := ⟨hq⟩
  by_cases h1 : ψ = 1
  · have hq1 : q = 1 := by
      dsimp only [q]
      rw [h1, PrimitiveRayClassCharacter.conductor_one, Modulus.one_finitePart, Ideal.absNorm_top]
    have hL1 : rayClassHeckeL χ s = (1 : DirichletCharacter ℂ 1).LFunction s := by
      have hL_eq : heckeLFunctionC ψ.character s =
          heckeLFunctionC (1 : PrimitiveRayClassCharacter ℚ).character s :=
        congrArg (fun p : PrimitiveRayClassCharacter ℚ ↦ heckeLFunctionC p.character s) h1
      rw [rayClassHeckeL_def, hL_eq, ← PrimitiveRayClassCharacter.of_one (𝔪 := Modulus.one ℚ),
        ← rayClassHeckeL_def, rayClassHeckeL_one,
        dedekindZetaC_rat_eq_riemannZeta hs, DirichletCharacter.LFunction_modOne_eq]
    have hex : ∀ m : ℕ, [NeZero m] → m = 1 →
        ∃ η : DirichletCharacter ℂ m, rayClassHeckeL χ s = η.LFunction s := by
      rintro _ _ rfl
      exact ⟨1, hL1⟩
    exact hex q hq1
  · have hq_ge2 : 2 ≤ q := by
      by_contra hlt
      have hq_le1 : q ≤ 1 := by omega
      have hq1 : q = 1 := by omega
      have hmod_dvd : ψ.conductor ∣ ratModulus 1 one_ne_zero := by
        rw [dvd_ratModulus_iff]; exact hq1 ▸ dvd_rfl
      have htriv_group : ∀ x : RayClassGroup (ratModulus 1 one_ne_zero), x = 1 := fun x ↦ by
        apply (ratModulusEquivZMod 1 one_ne_zero).injective
        exact Subsingleton.elim _ _
      have hψ_ind1 : ψ.character.induced hmod_dvd = 1 :=
        MonoidHom.ext fun x ↦ by rw [htriv_group x, map_one, map_one]
      have hψ_eq1 : ψ = 1 :=
        PrimitiveRayClassCharacter.eq_of_induced_eq hmod_dvd (Modulus.one_dvd _) (by
          rw [hψ_ind1, PrimitiveRayClassCharacter.character_one, map_one])
      exact h1 hψ_eq1
    have hdvd : ψ.conductor ∣ ratModulus q hq := dvd_ratModulus_absNorm ψ.conductor
    set χ_q : RayClassCharacter (ratModulus q hq) := ψ.character.induced hdvd
    set η : DirichletCharacter ℂ q := ratDirichletEquiv q hq χ_q
    have hprim_η : η.IsPrimitive := by
      rw [DirichletCharacter.isPrimitive_def]
      have hcond := RayClassCharacter.absNorm_conductor_finitePart χ_q
      have hof : PrimitiveRayClassCharacter.of χ_q = ψ := by
        rw [PrimitiveRayClassCharacter.of_induced, PrimitiveRayClassCharacter.of_character]
      have hcond_eq : χ_q.conductor = ψ.conductor := by
        simpa [PrimitiveRayClassCharacter.conductor_of] using
          congrArg PrimitiveRayClassCharacter.conductor hof
      rw [← hcond, hcond_eq]
    have htoPrim : η.toPrimitiveRayClassRat = ψ := by
      rw [DirichletCharacter.toPrimitiveRayClassRat_def]
      simp [η, χ_q]
    have htoPrim_L :
        heckeLFunctionC η.toPrimitiveRayClassRat.character s = heckeLFunctionC ψ.character s := by
      rw [htoPrim]
    refine ⟨η, ?_⟩
    rw [rayClassHeckeL_def, ← htoPrim_L]
    exact DirichletCharacter.heckeLFunctionC_toPrimitiveRayClassRat hq_ge2 hprim_η s

/-- Over `ℚ`, under `GeneralizedRiemannHypothesis`, every character in `finiteOrderHeckeZeroSet ℚ`
has real shift `1 / 2`. -/
theorem shift_eq_half_of_GRH_rat (hGRH : GeneralizedRiemannHypothesis) {c : HeckeCharacter ℚ}
    (hc : c ∈ finiteOrderHeckeZeroSet ℚ) : c.shift = 1 / 2 := by
  obtain ⟨𝔪, χ, ρ, hρ, hL, rfl⟩ := mem_finiteOrderHeckeZeroSet_iff.mp hc
  rw [mem_criticalStrip_iff] at hρ
  have hρ1 : ρ ≠ 1 := fun h ↦ by
    have hlt := hρ.2; rw [h] at hlt; norm_num at hlt
  obtain ⟨η, hη⟩ := rayClassHeckeL_rat_eq_dirichlet χ hρ1
  rw [rayClassShiftChar_shift]
  have : NeZero (Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart) :=
    ⟨Ideal.absNorm_eq_zero_iff.not.mpr
      (PrimitiveRayClassCharacter.of χ).conductor.finitePart_ne_bot⟩
  exact hGRH _ η ρ hρ.1 hρ.2 (hη.symm.trans hL)

end RiemannHypothesisBridges

/-! ### 5. Concrete Intended-Domain Witness over `ℚ` -/

section Witness

private lemma summable_riemannZeta_zero_inv_sq :
    Summable fun ρ : {ρ : ℂ // ρ ∈ criticalStrip ∧ riemannZeta ρ = 0} ↦
      (1 + |ρ.1.im|) ^ (-(2 : ℝ)) := by
  have hsum1 := summable_rayClassHecke_zero_inv_pow (K := ℚ) (𝔪 := Modulus.one ℚ) 1 one_lt_two
  let g : {ρ : ℂ // ρ ∈ criticalStrip ∧ riemannZeta ρ = 0} →
      {ρ : ℂ // ρ ∈ criticalStrip ∧
        rayClassHeckeL (1 : RayClassCharacter (Modulus.one ℚ)) ρ = 0} :=
    fun x ↦ ⟨x.1, x.2.1, by
      have hlt := ((mem_criticalStrip_iff x.1).mp x.2.1).2
      rw [rayClassHeckeL_one, dedekindZetaC_rat_eq_riemannZeta (fun h ↦ by
        rw [h] at hlt; norm_num at hlt)]
      exact x.2.2⟩
  have hg_inj : Function.Injective g := fun a b h ↦ by
    apply Subtype.ext
    have hval := congrArg Subtype.val h
    exact hval
  have hcomp :
      (fun ρ : {ρ : ℂ // ρ ∈ criticalStrip ∧ riemannZeta ρ = 0} ↦
        (1 + |ρ.1.im|) ^ (-(2 : ℝ))) =
      (fun ρ : {ρ : ℂ // ρ ∈ criticalStrip ∧
        rayClassHeckeL (1 : RayClassCharacter (Modulus.one ℚ)) ρ = 0} ↦
        (1 + |ρ.1.im|) ^ (-(2 : ℝ))) ∘ g := rfl
  rw [hcomp]
  exact hsum1.comp_injective hg_inj

/-- Non-degenerate intended-domain witness over `ℚ` with trivial modulus `Modulus.one ℚ` and
trivial character `1`: verifies triviality of `rayClassShiftChar` on `rayClassCompactSubgroup`,
the exact modulated character exponent, and unconditional inverse-square height summability over
the critical-strip zeros of the Riemann zeta function. -/
theorem witness_rat_heckeZeroDensityBridge :
    (∀ x ∈ rayClassCompactSubgroup ℚ (Modulus.one ℚ),
      rayClassShiftChar (Modulus.one ℚ) (1 : RayClassCharacter (Modulus.one ℚ))
        ((1 / 2 : ℂ) + 14 * Complex.I) x = 1) ∧
    (ModulatedLCAGroup.ideleClassGroup ℚ Rat.infinitePlace).charExponent
      (rayClassShiftChar (Modulus.one ℚ) (1 : RayClassCharacter (Modulus.one ℚ))
        ((1 / 2 : ℂ) + 14 * Complex.I)) = (1 / 2 : ℂ) + 14 * Complex.I ∧
    (rayClassShiftChar (Modulus.one ℚ) (1 : RayClassCharacter (Modulus.one ℚ))
      ((1 / 2 : ℂ) + 14 * Complex.I)).shift = 1 / 2 ∧
    Summable fun ρ : {ρ : ℂ // ρ ∈ criticalStrip ∧ riemannZeta ρ = 0} ↦
      (1 + |ρ.1.im|) ^ (-(2 : ℝ)) := by
  refine ⟨fun x hx ↦ rayClassShiftChar_apply_eq_one_of_mem _ _ _ hx,
    rayClassShiftChar_charExponent _ _ _ _,
    ?_,
    summable_riemannZeta_zero_inv_sq⟩
  simp [rayClassShiftChar_shift]

end Witness

end NumberTheory.HeckeAnalytic
