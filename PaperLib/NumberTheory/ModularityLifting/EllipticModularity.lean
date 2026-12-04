module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.ModularityLifting.EllipticModularity.Basic
public import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation

import PaperLib.NumberTheory.ModularityLifting.EllipticModularityCorollaries
import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct

/-!
# Modularity of Elliptic Curves over $\mathbb{Q}$

This module re-exports the canonical modularity predicate, uniqueness and coefficient-field
bridges, smooth curve witnesses, and hypothesis-sharpness counterexamples from
`PaperLib.NumberTheory.ModularityLifting.EllipticModularity.Basic` (under standard Lean axioms),
and derives the Modularity Theorem `WeierstrassCurve.isModular` for elliptic curves over
$\mathbb{Q}$ (Wiles 1995; Taylor–Wiles 1995; Breuil–Conrad–Diamond–Taylor 2001) as a
`@[megatheorem_corollary]` of the conductor-level modularity pillar
`WeierstrassCurve.isModular_at_conductor`, together with its analytic and arithmetic consequences.

## Main declarations

- **Modularity predicate, bridges, base cases, and sharpness (re-exported from `Basic`)**:
  `WeierstrassCurve.IsModular`, `WeierstrassCurve.isModular_iff`,
  `WeierstrassCurve.newform_level_eq_and_coe_eq_of_qExpansion_coeff_eq_LFunction`,
  `WeierstrassCurve.coefficientField_eq_bot_of_qExpansion_coeff_eq_LFunction`,
  `HeckeRing.GL2.isEmpty_newform_one_two`, `HeckeRing.GL2.nonempty_eigenform_one_twelve`,
  `HeckeRing.GL2.ne_one_char_of_odd_weight`, `WeierstrassCurve.LFunction_one`,
  `WeierstrassCurve.isElliptic_ofJ0_rat`, `WeierstrassCurve.isElliptic_ofJ1728_rat`,
  `WeierstrassCurve.conductor11`, `WeierstrassCurve.isElliptic_conductor11`,
  `WeierstrassCurve.cuspidalCubic`, `WeierstrassCurve.not_isElliptic_cuspidalCubic`,
  `WeierstrassCurve.LFunction_cuspidalCubic`, `WeierstrassCurve.not_isModular_cuspidalCubic`,
  `WeierstrassCurve.not_exists_newform_level_one_weight_two`.
- **Modularity theorem and corollaries (`WeierstrassCurve`, `@[megatheorem_corollary]`)**:
  `WeierstrassCurve.isModular`,
  `WeierstrassCurve.exists_modular_level_ge_two_and_unique_newform`,
  `WeierstrassCurve.exists_newform_LSeries_eq`,
  `WeierstrassCurve.lSeriesSummable_LFunction`,
  `WeierstrassCurve.hasEntireExtension_LFunction`,
  `WeierstrassCurve.exists_completedL_functional_equation`,
  `WeierstrassCurve.LSeries_ne_zero_of_lt_re`,
  `WeierstrassCurve.exists_newform_coefficientField_eq_bot`.
-/

public section

open UpperHalfPlane

namespace WeierstrassCurve

/-! ### Modularity Theorem and Analytic / Arithmetic Corollaries -/

/-- **Modularity theorem for elliptic curves over `ℚ`** (Wiles 1995; Taylor–Wiles 1995;
Breuil–Conrad–Diamond–Taylor 2001): every elliptic curve `E` over `ℚ` is modular, i.e., there
exist a positive level `N` and a weight-`2` newform `f` of level `N` with trivial nebentypus
whose `q`-expansion coefficients agree with `E.LFunction`. -/
@[megatheorem_corollary]
theorem isModular (E : WeierstrassCurve ℚ) [E.IsElliptic] : E.IsModular := by
  obtain ⟨hN, f, hfχ, hf⟩ := E.isModular_at_conductor
  exact (isModular_iff E).mpr ⟨Ideal.absNorm (E.algorithmicConductor ℤ), hN, f, hfχ, hf⟩

/-- Every elliptic curve `E` over `ℚ` has a unique associated weight-`2` trivial-nebentypus
newform `f`, and its level `N` satisfies `2 ≤ N`. -/
@[megatheorem_corollary]
theorem exists_modular_level_ge_two_and_unique_newform (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ) (_ : NeZero N) (f : HeckeRing.GL2.Newform N 2),
      2 ≤ N ∧ f.χ = 1 ∧
      (∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ)) ∧
      ∀ (M : ℕ) [NeZero M] (g : HeckeRing.GL2.Newform M 2),
        g.χ = 1 →
        (∀ n : ℕ, (qExpansion 1 g.toCuspForm).coeff n = (E.LFunction n : ℂ)) →
        M = N ∧ (g.toCuspForm : ℍ → ℂ) = f.toCuspForm := by
  obtain ⟨N, hN, f, hfχ, hf⟩ := (isModular_iff E).mp E.isModular
  have hN0 : N ≠ 0 := NeZero.ne N
  have hN1 : N ≠ 1 := by
    rintro rfl
    exact HeckeRing.GL2.isEmpty_newform_one_two.false f
  refine ⟨N, hN, f, by omega, hfχ, hf, fun M _ g hgχ hg ↦
    newform_level_eq_and_coe_eq_of_qExpansion_coeff_eq_LFunction hgχ hfχ hg hf⟩

/-- The `L`-series of an elliptic curve `E` over `ℚ` coincides with the modular `L`-function
`ModularForm.L` of its associated weight-`2` newform on the half-plane `2 < s.re`. -/
@[megatheorem_corollary]
theorem exists_newform_LSeries_eq (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ) (_ : NeZero N) (f : HeckeRing.GL2.Newform N 2),
      f.χ = 1 ∧
      ∀ {s : ℂ}, 2 < s.re →
        E.LSeries s = ModularForm.L (two_pos : (0 : ℤ) < 2) f.toCuspForm s := by
  obtain ⟨N, hN, f, hfχ, hf⟩ := (isModular_iff E).mp E.isModular
  refine ⟨N, hN, f, hfχ, fun {s} hs ↦ ?_⟩
  have hcoeff : ((↑) ∘ E.LFunction : ℕ → ℂ) = fun n ↦ (qExpansion 1 f.toCuspForm).coeff n :=
    funext fun n ↦ (hf n).symm
  rw [WeierstrassCurve.LSeries, hcoeff]
  have hs' : ((2 : ℤ) : ℝ) / 2 + 1 < s.re := by norm_num; exact hs
  simpa using CuspForm.LSeries_qExpansion_coeff_eq (two_pos : (0 : ℤ) < 2) f.toCuspForm hs'

/-- The `L`-series of an elliptic curve `E` over `ℚ` converges absolutely on the half-plane
`3 / 2 < s.re`. -/
@[megatheorem_corollary]
theorem lSeriesSummable_LFunction (E : WeierstrassCurve ℚ) [E.IsElliptic] {s : ℂ}
    (hs : (3 : ℝ) / 2 < s.re) : LSeriesSummable ((↑) ∘ E.LFunction) s := by
  obtain ⟨N, hN, f, -, hf⟩ := (isModular_iff E).mp E.isModular
  have hcoeff : ((↑) ∘ E.LFunction : ℕ → ℂ) = fun n ↦ (qExpansion 1 f.toCuspForm).coeff n :=
    funext fun n ↦ (hf n).symm
  rw [hcoeff]
  have hs' : (((2 : ℤ) : ℝ) + 1) / 2 < s.re := by norm_num; exact hs
  simpa using CuspForm.LSeriesSummable_qExpansion_coeff f.toCuspForm hs'

/-- The `L`-function of every elliptic curve `E` over `ℚ` admits an entire analytic
continuation. -/
@[megatheorem_corollary]
theorem hasEntireExtension_LFunction (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    LSeries.HasEntireExtension ((↑) ∘ E.LFunction) := by
  obtain ⟨N, hN, f, -, hf⟩ := (isModular_iff E).mp E.isModular
  have hcoeff : (fun n ↦ (qExpansion 1 f.toCuspForm).coeff n) = ((↑) ∘ E.LFunction) :=
    funext hf
  have h := CuspForm.hasEntireExtension_qExpansion_coeff f.toCuspForm
  simpa [hcoeff] using h

/-- Every elliptic curve `E` over `ℚ` admits a level `N ≥ 2`, matching trivial-nebentypus
weight-`2` newform `f`, entire level-`N` completed `L`-function `Λ`, and root number
`w ∈ {1, -1}` satisfying the functional equation `Λ (2 - s) = w * Λ s` for all `s : ℂ` and
central vanishing `Λ 1 = 0` and `L 1 = 0` whenever `w = -1`. -/
@[megatheorem_corollary]
theorem exists_completedL_functional_equation (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ) (_ : NeZero N) (f : HeckeRing.GL2.Newform N 2) (w : ℂ),
      2 ≤ N ∧ f.χ = 1 ∧
      (∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ)) ∧
      Differentiable ℂ (CuspForm.frickeCompletedL f.toCuspForm (N.toPNat (NeZero.pos N))) ∧
      (w = 1 ∨ w = -1) ∧
      (∀ s : ℂ,
        CuspForm.frickeCompletedL f.toCuspForm (N.toPNat (NeZero.pos N)) (2 - s) =
          w * CuspForm.frickeCompletedL f.toCuspForm (N.toPNat (NeZero.pos N)) s) ∧
      (w = -1 →
        CuspForm.frickeCompletedL f.toCuspForm (N.toPNat (NeZero.pos N)) 1 = 0 ∧
        ModularForm.L (two_pos : (0 : ℤ) < 2) f.toCuspForm 1 = 0) := by
  obtain ⟨N, hN, f, hN2, hfχ, hf, -⟩ := E.exists_modular_level_ge_two_and_unique_newform
  refine ⟨N, hN, f, Complex.I ^ (2 : ℤ) * f.frickeSign hfχ, hN2, hfχ, hf, ?_, ?_, ?_, ?_⟩
  · exact CuspForm.differentiable_frickeCompletedL f.toCuspForm (N.toPNat (NeZero.pos N))
  · exact f.I_zpow_mul_frickeSign_eq_one_or_neg_one hfχ
  · intro s
    simpa using f.frickeCompletedL_sub_eq hfχ s
  · intro hw
    constructor
    · have h1 := f.frickeCompletedL_sub_eq hfχ 1
      rw [hw, Int.cast_ofNat, show (2 : ℂ) - 1 = 1 by norm_num] at h1
      linear_combination h1 / 2
    · have hsign : Complex.I ^ (2 : ℤ) * f.frickePseudoEigenvalue ≠ 1 := by
        rw [f.frickePseudoEigenvalue_eq_frickeSign hfχ, hw]
        norm_num
      have hL := CuspForm.L_eq_zero_of_normalizedFrickeOperatorCusp_eq_smul f.toCuspForm
        (two_pos : (0 : ℤ) < 2)
        (f.isSelfDual_of_χ_eq_one hfχ).normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul
        hsign
      simpa using hL

/-- The `L`-series of an elliptic curve `E` over `ℚ` does not vanish on the half-plane
`3 / 2 < s.re`. -/
@[megatheorem_corollary]
theorem LSeries_ne_zero_of_lt_re (E : WeierstrassCurve ℚ) [E.IsElliptic] {s : ℂ}
    (hs : (3 : ℝ) / 2 < s.re) : E.LSeries s ≠ 0 := by
  obtain ⟨N, hN, f, -, hf⟩ := (isModular_iff E).mp E.isModular
  have hcoeff : ((↑) ∘ E.LFunction : ℕ → ℂ) = fun n ↦ (qExpansion 1 f.toCuspForm).coeff n :=
    funext fun n ↦ (hf n).symm
  rw [WeierstrassCurve.LSeries, hcoeff]
  have hs' : (((2 : ℤ) : ℝ) + 1) / 2 < s.re := by norm_num; exact hs
  exact f.LSeries_ne_zero_of_lt_re hs'

/-- Every elliptic curve `E` over `ℚ` corresponds to a weight-`2` trivial-nebentypus newform
whose coefficient field is `ℚ` (`⊥`). -/
@[megatheorem_corollary]
theorem exists_newform_coefficientField_eq_bot (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (N : ℕ) (_ : NeZero N) (f : HeckeRing.GL2.Newform N 2),
      f.χ = 1 ∧
      (∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ)) ∧
      TauCeti.CoefficientField f = ⊥ := by
  obtain ⟨N, hN, f, hfχ, hf⟩ := (isModular_iff E).mp E.isModular
  exact ⟨N, hN, f, hfχ, hf, coefficientField_eq_bot_of_qExpansion_coeff_eq_LFunction hf⟩

end WeierstrassCurve
