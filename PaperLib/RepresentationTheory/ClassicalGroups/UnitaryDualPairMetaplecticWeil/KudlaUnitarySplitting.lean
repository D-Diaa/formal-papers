/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryDualPairMetaplecticWeil.UnitaryDualPair
public import PaperLib.RepresentationTheory.ClassicalGroups.UnitaryDualPairMetaplecticWeil.RaoPerrinCocycle
public import PaperLib.RepresentationTheory.ClassicalGroups.HermitianWeilRoot
public import PaperLib.Algebra.Star.Sesquilinear
public import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.DoubledSpace
public import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.DiagonalLagrangian
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.HilbertSymbol.Henselian
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic

/-!
# Kudla's Canonical Metaplectic Splitting for Unitary Dual Pairs

Hilbert-90 Cayley descent, unitary Rao 2-cocycles, Kudla's canonical splitting homomorphisms for
unitary reductive dual pairs $(U(V, h_V), U(W, h_W))$, character twisting, parity obstructions,
Siegel parabolic Levi--Weyl refinements on doubled spaces, and concrete finite-field
($\mathbb{F}_9 / \mathbb{F}_3$) and $3$-adic ($\mathbb{Q}_3(\sqrt{-1}) / \mathbb{Q}_3$)
verifications, proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.UnitaryDualPairWeil.hilbert90Section`, `hilbert90BaseUnit`,
  `hilbert90SectionRatioBaseUnit`, `IsBaseTrivialChar`, `IsSplittingChar`,
  `descendBaseTrivialChar`: Hilbert-90 Cayley section, `Fˣ`-valued 2-cocycle, splitting characters
  `χ|_{Fˣ} = ω_{E/F}^m`, and Hilbert-90 character descent to `unitary E`.
* `PaperLib.UnitaryDualPairWeil.unitaryDetHom`, `hilbertQuadChar`, `hilbert90TorusCocycle`,
  `unitaryRaoCocycle`, `kudlaSplitFactor`, `kudlaSplittingHom`, `siegelLeviDetHom`,
  `dualPairRaoCocycle`, `dualPairKudlaSplittingHom`: unitary determinant, Rao 2-cocycle, Kudla
  splitting homomorphism, Siegel parabolic Levi lift, and joint dual-pair metaplectic splitting.
* `PaperLib.UnitaryDualPairWeil.fin3QuadChar`, `fin9SplittingChar`, `padic3QuadChar`,
  `padic3SplittingChar`: explicit finite-field and $3$-adic quadratic and splitting characters.

## Main results

* `PaperLib.UnitaryDualPairWeil.starRatio_hilbert90Section`, `algebraMap_hilbert90BaseUnit`,
  `hilbert90BaseUnit_cocycle`, `hilbert90BaseUnit_neg_one_starRatio_add_mul_delta`,
  `descendBaseTrivialChar_starRatio`: Hilbert-90 surjectivity, cocycle laws, and character descent.
* `PaperLib.UnitaryDualPairWeil.unitaryRaoCocycle_eq_coboundary_kudla`, `kudlaSplitFactor_mul`,
  `kudlaSplittingHom_mul`, `kudlaSplitFactor_mul_twist`, `kudlaSplittingHom_mul_twist`,
  `kudlaSplitFactor_mul_ne_of_not_splitting`: Rao cocycle trivialization, splitting homomorphism,
  functorial character twisting, and parity obstruction.
* `PaperLib.UnitaryDualPairWeil.unitaryDetHom_siegelParabolic`, `kudlaSplitFactor_siegelParabolic`,
  `commute_dualPairKudlaSplittingHom_inl_inr`: Siegel parabolic refinement and lifted commutativity.
* `PaperLib.UnitaryDualPairWeil.not_isSquare_neg_one_zmod3`, `not_isSquare_neg_one_padic3`,
  `kudlaSplit_finField_u1_u1_mul`, `kudlaSplit_finField_u2_u1_mul`, `kudlaSplit_padic3_u1_u1_mul`,
  `kudlaSplit_padic3_u2_u1_mul`: explicit nontrivial finite-field and $3$-adic verifications for
  $U(1) \times U(1)$ and $U(2) \times U(1)$.

## References

* S. S. Kudla, *Splitting metaplectic covers of dual reductive pairs*, Israel J. Math. 87 (1994),
  361–401.
* M. Harris, S. S. Kudla, W. J. Sweet, *Theta dichotomy for unitary groups*, J. Amer. Math. Soc.
  9 (1996), 941–1004.
* S. Gelbart, I. Piatetski-Shapiro, S. Rallis, *Explicit Constructions of Automorphic
  $L$-Functions*, Lecture Notes in Math. 1254, Springer, 1987.
* A. Ichino, *A regularized Siegel–Weil formula for unitary groups*, Math. Z. 247 (2004),
  241–277.
-/

public section

namespace PaperLib

open PaperLib
open RepresentationTheory.ClassicalGroups.HermitianWeilRoot
open scoped Matrix BigOperators

namespace UnitaryDualPairWeil

/-! ### 1. Norm-One Torus, Hilbert-90 Cayley Section, and Character Descent -/

section Hilbert90Descent

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]

omit [StarRing E] in
private lemma two_ne_zero_E (h2 : (2 : F) ≠ 0) : (2 : E) ≠ 0 := fun h0 ↦
  h2 ((algebraMap F E).injective (by rw [map_ofNat, map_zero, h0]))

/-- In a quadratic star-extension `E / F` with `2 ≠ 0`, an element `x : E` is self-adjoint if and
only if it lies in the image of `algebraMap F E`. -/
theorem isSelfAdjoint_iff_exists_algebraMap (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    {x : E} : IsSelfAdjoint x ↔ ∃ a : F, algebraMap F E a = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ Q.star_algebraMap a⟩
  obtain ⟨a, b, rfl⟩ := Q.exists_decomp x
  have hstar : star (algebraMap F E a + algebraMap F E b * Q.delta) =
      algebraMap F E a - algebraMap F E b * Q.delta := by
    rw [star_add, star_mul, Q.star_algebraMap, Q.star_algebraMap, Q.star_delta]; ring
  have hzero : (2 : E) * (algebraMap F E b * Q.delta) = 0 := by
    linear_combination -(hstar.symm.trans hx.star_eq)
  have hb0 : algebraMap F E b = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (two_ne_zero_E h2))).resolve_right
      Q.delta_ne_zero
  exact ⟨a, by rw [hb0, zero_mul, add_zero]⟩

/-- For a self-adjoint element `x : E`, `algebraMap F E (Q.tr x / 2) = x`. -/
theorem algebraMap_half_tr_of_isSelfAdjoint (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    {x : E} (hx : IsSelfAdjoint x) : algebraMap F E (Q.tr x / 2) = x := by
  have h2E : (2 : E) ≠ 0 := two_ne_zero_E h2
  rw [map_div₀, Q.algebraMap_tr, hx.star_eq, map_ofNat]; field_simp [h2E]; ring

/-- When `2 ≠ 0` in `F` and `b ≠ 0`, `algebraMap F E a + algebraMap F E b * Q.delta ≠ 0`. -/
theorem add_mul_delta_ne_zero (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (a : F) {b : F} (hb : b ≠ 0) : algebraMap F E a + algebraMap F E b * Q.delta ≠ 0 := fun h0 ↦ by
  have h2E : (2 : E) ≠ 0 := two_ne_zero_E h2
  have hbE : algebraMap F E b ≠ 0 := fun h ↦ hb ((algebraMap F E).injective (by simpa using h))
  have hstar0 : algebraMap F E a - algebraMap F E b * Q.delta = 0 := by
    have hs := congrArg star h0
    rw [star_add, star_mul, Q.star_algebraMap, Q.star_algebraMap, Q.star_delta, star_zero] at hs
    linear_combination hs
  have h2bd : (2 : E) * (algebraMap F E b * Q.delta) = 0 := by linear_combination h0 - hstar0
  exact Q.delta_ne_zero ((mul_eq_zero.mp ((mul_eq_zero.mp h2bd).resolve_left h2E)).resolve_left hbE)

/-- When `2 ≠ 0` in `F` and `b ≠ 0`, `Units.starRatio (a + b · δ) ≠ 1`. -/
theorem starRatio_add_mul_delta_ne_one (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (a : F) {b : F} (hb : b ≠ 0) :
    (Units.starRatio (Units.mk0 (algebraMap F E a + algebraMap F E b * Q.delta)
      (add_mul_delta_ne_zero Q h2 a hb)) : E) ≠ 1 := fun h1 ↦ by
  have h2E : (2 : E) ≠ 0 := two_ne_zero_E h2
  have hbE : algebraMap F E b ≠ 0 := fun h ↦ hb ((algebraMap F E).injective (by simpa using h))
  have hself : IsSelfAdjoint (algebraMap F E a + algebraMap F E b * Q.delta) :=
    Units.starRatio_eq_one_iff.mp (Subtype.ext h1)
  have hstar : star (algebraMap F E a + algebraMap F E b * Q.delta) =
      algebraMap F E a - algebraMap F E b * Q.delta := by
    rw [star_add, star_mul, Q.star_algebraMap, Q.star_algebraMap, Q.star_delta]; ring
  have h2b : (2 : E) * (algebraMap F E b * Q.delta) = 0 := by
    linear_combination -(hstar.symm.trans hself.star_eq)
  exact Q.delta_ne_zero ((mul_eq_zero.mp ((mul_eq_zero.mp h2b).resolve_left h2E)).resolve_left hbE)

private lemma one_add_star_ne_zero_of_ne_neg_one {u : unitary E} (hneg : (u : E) ≠ -1) :
    (1 : E) + star (u : E) ≠ 0 := fun h0 ↦ hneg <| by
  have hs : star (u : E) = -1 := eq_neg_of_add_eq_zero_right h0
  calc (u : E) = star (star (u : E)) := (star_star _).symm
    _ = -1 := by rw [hs, star_neg, star_one]

/-- Normalized **Hilbert-90 Cayley section** `unitary E → Eˣ`: sends `1 ↦ 1`, `-1 ↦ δ`, and every
other `u ∈ unitary E` to `1 + star u`. -/
noncomputable def hilbert90Section (Q : QuadraticStarExtension F E) (u : unitary E) : Eˣ :=
  @ite _ ((u : E) = 1) (Classical.propDecidable _) 1
    (@dite _ ((u : E) = -1) (Classical.propDecidable _)
      (fun _ ↦ Units.mk0 Q.delta Q.delta_ne_zero)
      (fun hneg ↦ Units.mk0 (1 + star (u : E)) (one_add_star_ne_zero_of_ne_neg_one hneg)))

/-- `hilbert90Section Q 1 = 1`. -/
@[simp]
theorem hilbert90Section_one (Q : QuadraticStarExtension F E) : hilbert90Section Q 1 = 1 := by
  classical
  simp [hilbert90Section]

/-- When `2 ≠ 0` in `F`, `hilbert90Section Q (-1) = δ`. -/
theorem hilbert90Section_neg_one (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0) :
    (hilbert90Section Q ⟨-1, by simp [StarAlgebra.mem_unitary_iff_starNorm_eq_one]⟩ : E) =
      Q.delta := by
  classical
  have hne : (-1 : E) ≠ 1 := fun h ↦ two_ne_zero_E h2 (by linear_combination -h)
  simp [hilbert90Section, hne]

/-- For `u ∈ unitary E` with `u ≠ 1` and `u ≠ -1`, `hilbert90Section Q u = 1 + star u`. -/
theorem hilbert90Section_of_ne (Q : QuadraticStarExtension F E) {u : unitary E}
    (h1 : (u : E) ≠ 1) (hneg : (u : E) ≠ -1) : (hilbert90Section Q u : E) = 1 + star (u : E) := by
  classical
  simp [hilbert90Section, h1, hneg]

/-- **Hilbert-90 section identity**: `Units.starRatio (hilbert90Section Q u) = u`. -/
@[simp]
theorem starRatio_hilbert90Section (Q : QuadraticStarExtension F E) (u : unitary E) :
    Units.starRatio (hilbert90Section Q u) = u := by
  classical
  ext
  by_cases h1 : (u : E) = 1
  · simp [hilbert90Section, h1]
  · by_cases hneg : (u : E) = -1
    · have hval : (hilbert90Section Q u : E) = Q.delta := by
        simp only [hilbert90Section, h1, ↓reduceIte]; simp [hneg]
      rw [Units.coe_starRatio_apply, Units.val_inv_eq_inv_val, hval, Q.star_delta, hneg]
      field_simp [Q.delta_ne_zero]
    · have hne : (1 : E) + star (u : E) ≠ 0 := one_add_star_ne_zero_of_ne_neg_one hneg
      have hun : (u : E) * star (u : E) = 1 := StarAlgebra.mem_unitary_iff_starNorm_eq_one.mp u.2
      rw [Units.coe_starRatio_apply, Units.val_inv_eq_inv_val, hilbert90Section_of_ne Q h1 hneg,
        star_add, star_one, star_star, mul_inv_eq_iff_eq_mul₀ hne]
      calc (1 : E) + (u : E) = (u : E) * star (u : E) + (u : E) := by rw [hun]
        _ = (u : E) * (1 + star (u : E)) := by ring

/-- Surjectivity of `Units.starRatio : Eˣ →* unitary E` (Hilbert's Theorem 90). -/
theorem starRatio_surjective (Q : QuadraticStarExtension F E) :
    Function.Surjective (Units.starRatio (E := E)) := fun u ↦
  ⟨hilbert90Section Q u, starRatio_hilbert90Section Q u⟩

private lemma isSelfAdjoint_hilbert90_coboundary (Q : QuadraticStarExtension F E)
    (u₁ u₂ : unitary E) :
    IsSelfAdjoint ((hilbert90Section Q u₁ * hilbert90Section Q u₂ *
      (hilbert90Section Q (u₁ * u₂))⁻¹ : Eˣ) : E) := by
  rw [← Units.starRatio_eq_one_iff, map_mul, map_mul, map_inv,
    starRatio_hilbert90Section, starRatio_hilbert90Section, starRatio_hilbert90Section,
    mul_inv_cancel]

private lemma half_tr_ne_zero_of_isSelfAdjoint (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    {w : Eˣ} (hw : IsSelfAdjoint (w : E)) : Q.tr (w : E) / 2 ≠ 0 := fun h0 ↦
  w.ne_zero (by rw [← algebraMap_half_tr_of_isSelfAdjoint Q h2 hw, h0, map_zero])

/-- The **Hilbert-90 base-field 2-cocycle** `hilbert90BaseUnit Q h2 u₁ u₂ : Fˣ` measuring
`z(u₁) * z(u₂) * z(u₁ * u₂)⁻¹ ∈ algebraMap Fˣ Eˣ`. -/
noncomputable def hilbert90BaseUnit (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (u₁ u₂ : unitary E) : Fˣ :=
  Units.mk0
    (Q.tr ((hilbert90Section Q u₁ * hilbert90Section Q u₂ *
      (hilbert90Section Q (u₁ * u₂))⁻¹ : Eˣ) : E) / 2)
    (half_tr_ne_zero_of_isSelfAdjoint Q h2 (isSelfAdjoint_hilbert90_coboundary Q u₁ u₂))

/-- Characteristic identity of `hilbert90BaseUnit` inside `Eˣ`. -/
theorem algebraMap_hilbert90BaseUnit (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (u₁ u₂ : unitary E) :
    Units.map (algebraMap F E).toMonoidHom (hilbert90BaseUnit Q h2 u₁ u₂) =
      hilbert90Section Q u₁ * hilbert90Section Q u₂ * (hilbert90Section Q (u₁ * u₂))⁻¹ :=
  Units.ext (algebraMap_half_tr_of_isSelfAdjoint Q h2 (isSelfAdjoint_hilbert90_coboundary Q u₁ u₂))

/-- Value-level identity of `hilbert90BaseUnit` inside `E`. -/
theorem algebraMap_val_hilbert90BaseUnit (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (u₁ u₂ : unitary E) :
    algebraMap F E (hilbert90BaseUnit Q h2 u₁ u₂ : F) =
      (hilbert90Section Q u₁ : E) * (hilbert90Section Q u₂ : E) *
        ((hilbert90Section Q (u₁ * u₂) : E))⁻¹ := by
  simpa [Units.val_inv_eq_inv_val] using
    congrArg Units.val (algebraMap_hilbert90BaseUnit Q h2 u₁ u₂)

omit [StarRing E] in
private lemma units_map_algebraMap_injective :
    Function.Injective (Units.map (algebraMap F E).toMonoidHom) := fun _ _ h ↦
  Units.ext ((algebraMap F E).injective (congrArg Units.val h))

/-- Left normalization `hilbert90BaseUnit Q h2 1 u = 1`. -/
@[simp]
theorem hilbert90BaseUnit_one_left (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (u : unitary E) : hilbert90BaseUnit Q h2 1 u = 1 :=
  units_map_algebraMap_injective (E := E) (by rw [algebraMap_hilbert90BaseUnit]; simp)

/-- Right normalization `hilbert90BaseUnit Q h2 u 1 = 1`. -/
@[simp]
theorem hilbert90BaseUnit_one_right (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (u : unitary E) : hilbert90BaseUnit Q h2 u 1 = 1 :=
  units_map_algebraMap_injective (E := E) (by rw [algebraMap_hilbert90BaseUnit]; simp)

/-- 2-cocycle identity for `hilbert90BaseUnit` in `Fˣ`. -/
theorem hilbert90BaseUnit_cocycle (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (u₁ u₂ u₃ : unitary E) :
    hilbert90BaseUnit Q h2 u₁ u₂ * hilbert90BaseUnit Q h2 (u₁ * u₂) u₃ =
      hilbert90BaseUnit Q h2 u₁ (u₂ * u₃) * hilbert90BaseUnit Q h2 u₂ u₃ := by
  apply units_map_algebraMap_injective (E := E)
  simp only [map_mul, algebraMap_hilbert90BaseUnit, mul_assoc]
  set z₁ := hilbert90Section Q u₁; set z₂ := hilbert90Section Q u₂; set z₃ := hilbert90Section Q u₃
  set z₁₂ := hilbert90Section Q (u₁ * u₂); set z₂₃ := hilbert90Section Q (u₂ * u₃)
  set z₁₂₃ := hilbert90Section Q (u₁ * (u₂ * u₃))
  calc z₁ * (z₂ * (z₁₂⁻¹ * (z₁₂ * (z₃ * z₁₂₃⁻¹))))
      = z₁ * z₂ * z₃ * z₁₂₃⁻¹ * (z₁₂⁻¹ * z₁₂) := by ac_rfl
    _ = z₁ * z₂ * z₃ * z₁₂₃⁻¹ * (z₂₃⁻¹ * z₂₃) := by simp
    _ = z₁ * (z₂₃ * (z₁₂₃⁻¹ * (z₂ * (z₃ * z₂₃⁻¹)))) := by ac_rfl

/-- Explicit formula: for `a, b ∈ Fˣ` and `z = a + b · δ ∈ Eˣ`,
`hilbert90BaseUnit Q h2 (-1) (Units.starRatio z) = -a / b`. -/
theorem hilbert90BaseUnit_neg_one_starRatio_add_mul_delta (Q : QuadraticStarExtension F E)
    (h2 : (2 : F) ≠ 0) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hz : algebraMap F E a + algebraMap F E b * Q.delta ≠ 0) :
    (hilbert90BaseUnit Q h2 ⟨-1, by simp [StarAlgebra.mem_unitary_iff_starNorm_eq_one]⟩
        (Units.starRatio (Units.mk0 (algebraMap F E a + algebraMap F E b * Q.delta) hz)) : F) =
      -a / b := by
  let z : Eˣ := Units.mk0 (algebraMap F E a + algebraMap F E b * Q.delta) hz
  let u : unitary E := Units.starRatio z
  let neg1 : unitary E := ⟨-1, by simp [StarAlgebra.mem_unitary_iff_starNorm_eq_one]⟩
  have h2E : (2 : E) ≠ 0 := two_ne_zero_E h2
  have haE : algebraMap F E a ≠ 0 := fun h0 ↦ ha ((algebraMap F E).injective (by simpa using h0))
  have hbE : algebraMap F E b ≠ 0 := fun h0 ↦ hb ((algebraMap F E).injective (by simpa using h0))
  have hstarz : star (z : E) = algebraMap F E a - algebraMap F E b * Q.delta := by
    simp only [z, Units.val_mk0, star_add, star_mul, Q.star_algebraMap, Q.star_delta]; ring
  have hstarz_ne : star (z : E) ≠ 0 := fun h0 ↦ z.ne_zero (by simpa using congrArg star h0)
  have hu_val : (u : E) = star (z : E) * (z : E)⁻¹ := Units.coe_starRatio_apply z
  have hstaru_val : star (u : E) = (z : E) * (star (z : E))⁻¹ := by
    rw [hu_val, star_mul, star_star, star_inv₀, mul_comm]
  have hu_ne_one : (u : E) ≠ 1 := starRatio_add_mul_delta_ne_one Q h2 a hb
  have hu_ne_neg_one : (u : E) ≠ -1 := fun hneg ↦ by
    have heq : star (z : E) = -(z : E) := by
      calc star (z : E) = (star (z : E) * (z : E)⁻¹) * (z : E) := by
            rw [mul_assoc, inv_mul_cancel₀ z.ne_zero, mul_one]
        _ = -(z : E) := by rw [← hu_val, hneg, neg_one_mul]
    have h2a : (2 : E) * algebraMap F E a = 0 := by
      rw [hstarz] at heq; simp only [z, Units.val_mk0] at heq; linear_combination heq
    exact haE ((mul_eq_zero.mp h2a).resolve_left h2E)
  have hnegu_val : ((neg1 * u : unitary E) : E) = -(u : E) := by
    change (-1 : E) * (u : E) = -(u : E); ring
  have hnegu_ne_one : ((neg1 * u : unitary E) : E) ≠ 1 := fun h1 ↦
    hu_ne_neg_one (by rw [hnegu_val] at h1; linear_combination -h1)
  have hnegu_ne_neg_one : ((neg1 * u : unitary E) : E) ≠ -1 := fun hneg ↦
    hu_ne_one (by rw [hnegu_val] at hneg; linear_combination -hneg)
  have hsec_u : (hilbert90Section Q u : E) = (2 : E) * algebraMap F E a * (star (z : E))⁻¹ := by
    rw [hilbert90Section_of_ne Q hu_ne_one hu_ne_neg_one, hstaru_val]
    have hz_add : star (z : E) + (z : E) = (2 : E) * algebraMap F E a := by
      rw [hstarz]; simp only [z, Units.val_mk0]; ring
    field_simp [hstarz_ne]; linear_combination hz_add
  have hsec_negu : (hilbert90Section Q (neg1 * u) : E) =
      -((2 : E) * algebraMap F E b * Q.delta) * (star (z : E))⁻¹ := by
    rw [hilbert90Section_of_ne Q hnegu_ne_one hnegu_ne_neg_one, hnegu_val, star_neg, hstaru_val]
    have hz_sub : star (z : E) - (z : E) = -((2 : E) * algebraMap F E b * Q.delta) := by
      rw [hstarz]; simp only [z, Units.val_mk0]; ring
    field_simp [hstarz_ne]; linear_combination hz_sub
  apply (algebraMap F E).injective
  rw [algebraMap_val_hilbert90BaseUnit Q h2 neg1 u, hilbert90Section_neg_one Q h2, hsec_u,
    hsec_negu, map_div₀, map_neg]
  field_simp [h2E, hbE, Q.delta_ne_zero, hstarz_ne]

private lemma isSelfAdjoint_hilbert90_section_ratio (Q : QuadraticStarExtension F E) (z : Eˣ) :
    IsSelfAdjoint ((hilbert90Section Q (Units.starRatio z) * z⁻¹ : Eˣ) : E) := by
  rw [← Units.starRatio_eq_one_iff, map_mul, map_inv, starRatio_hilbert90Section, mul_inv_cancel]

/-- Base-field discrepancy `hilbert90Section Q (Units.starRatio z) * z⁻¹ ∈ Fˣ`. -/
noncomputable def hilbert90SectionRatioBaseUnit (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (z : Eˣ) : Fˣ :=
  Units.mk0 (Q.tr ((hilbert90Section Q (Units.starRatio z) * z⁻¹ : Eˣ) : E) / 2)
    (half_tr_ne_zero_of_isSelfAdjoint Q h2 (isSelfAdjoint_hilbert90_section_ratio Q z))

/-- Characteristic identity of `hilbert90SectionRatioBaseUnit` inside `Eˣ`. -/
theorem algebraMap_hilbert90SectionRatioBaseUnit (Q : QuadraticStarExtension F E)
    (h2 : (2 : F) ≠ 0) (z : Eˣ) :
    Units.map (algebraMap F E).toMonoidHom (hilbert90SectionRatioBaseUnit Q h2 z) =
      hilbert90Section Q (Units.starRatio z) * z⁻¹ :=
  Units.ext (algebraMap_half_tr_of_isSelfAdjoint Q h2 (isSelfAdjoint_hilbert90_section_ratio Q z))

end Hilbert90Descent

section SplittingChars

/-- Predicate asserting that a character `μ : Eˣ →* ℂˣ` is trivial on `Fˣ`. -/
@[expose] def IsBaseTrivialChar (F : Type*) {E : Type*} [CommRing F] [CommRing E] [Algebra F E]
    (μ : Eˣ →* ℂˣ) : Prop := ∀ a : Fˣ, μ (Units.map (algebraMap F E).toMonoidHom a) = 1

variable {F E : Type*} [CommRing F] [CommRing E] [Algebra F E]

/-- Predicate asserting that `χ : Eˣ →* ℂˣ` is a **Kudla splitting character** of parity `m`
for `ωEF : Fˣ →* ℂˣ`, i.e., `χ|_{Fˣ} = ωEF ^ m`. -/
@[expose] def IsSplittingChar (ωEF : Fˣ →* ℂˣ) (m : ℕ) (χ : Eˣ →* ℂˣ) : Prop :=
  ∀ a : Fˣ, χ (Units.map (algebraMap F E).toMonoidHom a) = (ωEF a) ^ m

/-- Twisting a splitting character by a base-trivial character preserves parity. -/
theorem isSplittingChar_mul_of_baseTrivial {ωEF : Fˣ →* ℂˣ} {m : ℕ} {χ μ : Eˣ →* ℂˣ}
    (hχ : IsSplittingChar ωEF m χ) (hμ : IsBaseTrivialChar F μ) :
    IsSplittingChar ωEF m (χ * μ) := fun a ↦ by simp only [MonoidHom.mul_apply, hχ a, hμ a, mul_one]

/-- The ratio of two splitting characters of the same parity is base-trivial. -/
theorem isBaseTrivialChar_mul_inv_of_isSplittingChar {ωEF : Fˣ →* ℂˣ} {m : ℕ} {χ₁ χ₂ : Eˣ →* ℂˣ}
    (h₁ : IsSplittingChar ωEF m χ₁) (h₂ : IsSplittingChar ωEF m χ₂) :
    IsBaseTrivialChar F (χ₁ * χ₂⁻¹) := fun a ↦ by
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, h₁ a, h₂ a, mul_inv_cancel]

/-- For a quadratic character `ωEF`, any parity-`1` splitting character works for every odd `m`. -/
theorem isSplittingChar_of_odd_of_sq_eq_one {ωEF : Fˣ →* ℂˣ} (hsq : ∀ a : Fˣ, (ωEF a) ^ 2 = 1)
    {χ : Eˣ →* ℂˣ} (hχ : IsSplittingChar ωEF 1 χ) {m : ℕ} (hm : Odd m) :
    IsSplittingChar ωEF m χ := fun a ↦ by
  obtain ⟨k, rfl⟩ := hm; rw [hχ a, pow_one, pow_add, pow_mul, hsq a, one_pow, one_mul, pow_one]

end SplittingChars

section CharacterDescent

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]

/-- **Hilbert-90 character descent**: a base-trivial character `μ : Eˣ →* ℂˣ` descends to
`unitary E →* ℂˣ`. -/
noncomputable def descendBaseTrivialChar (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (μ : Eˣ →* ℂˣ) (hμ : IsBaseTrivialChar F μ) : unitary E →* ℂˣ where
  toFun u := μ (hilbert90Section Q u)
  map_one' := by rw [hilbert90Section_one, map_one]
  map_mul' u₁ u₂ := by
    have h1 : μ (hilbert90Section Q u₁ * hilbert90Section Q u₂ *
        (hilbert90Section Q (u₁ * u₂))⁻¹) = 1 := by
      rw [← algebraMap_hilbert90BaseUnit Q h2 u₁ u₂]; exact hμ _
    rw [map_mul, map_mul, map_inv] at h1; exact (mul_inv_eq_one.mp h1).symm

/-- Descent compatibility: `descendBaseTrivialChar Q h2 μ hμ (Units.starRatio z) = μ z`. -/
@[simp]
theorem descendBaseTrivialChar_starRatio (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (μ : Eˣ →* ℂˣ) (hμ : IsBaseTrivialChar F μ) (z : Eˣ) :
    descendBaseTrivialChar Q h2 μ hμ (Units.starRatio z) = μ z := by
  change μ (hilbert90Section Q (Units.starRatio z)) = μ z
  have h1 : μ (hilbert90Section Q (Units.starRatio z) * z⁻¹) = 1 := by
    rw [← algebraMap_hilbert90SectionRatioBaseUnit Q h2 z]; exact hμ _
  rw [map_mul, map_inv] at h1; exact mul_inv_eq_one.mp h1

/-- Uniqueness of Hilbert-90 character descent. -/
theorem descendBaseTrivialChar_unique (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (μ : Eˣ →* ℂˣ) (hμ : IsBaseTrivialChar F μ) (φ : unitary E →* ℂˣ)
    (hφ : ∀ z : Eˣ, φ (Units.starRatio z) = μ z) : φ = descendBaseTrivialChar Q h2 μ hμ := by
  ext u; rw [← starRatio_hilbert90Section Q u, hφ, descendBaseTrivialChar_starRatio]

end CharacterDescent

/-! ### 2. Unitary Determinant, Unitary Rao Cocycle, and Kudla's Canonical Splitting -/

section UnitaryDet

variable {E W : Type*} [Field E] [StarRing E] [AddCommGroup W] [Module E W]

private lemma toMatrix₂_mul_isometry {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n E W) {hW : W →ₗ⋆[E] W →ₗ[E] E} {g : W ≃ₗ[E] W}
    (hg : g ∈ hW.unitaryIsometrySubgroup) :
    (LinearMap.toMatrix b b g.toLinearMap)ᴴ * LinearMap.toMatrix₂ b b hW *
      LinearMap.toMatrix b b g.toLinearMap = LinearMap.toMatrix₂ b b hW := by
  ext i j; let M := LinearMap.toMatrix b b g.toLinearMap
  have hgi : g (b i) = ∑ k : n, M k i • b k := by
    rw [← b.sum_repr (g (b i))]; simp [M, LinearMap.toMatrix_apply]
  have hgj : g (b j) = ∑ l : n, M l j • b l := by
    rw [← b.sum_repr (g (b j))]; simp [M, LinearMap.toMatrix_apply]
  have hpres : hW (g (b i)) (g (b j)) = hW (b i) (b j) := hg (b i) (b j)
  rw [hgi, hgj] at hpres
  simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    starRingEnd_apply, map_smul, smul_eq_mul, Finset.mul_sum] at hpres
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix₂_apply,
    Finset.sum_mul]
  rw [← hpres]; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    dsimp only [M]; ring

private lemma det_toMatrix₂_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n E W) {hW : W →ₗ⋆[E] W →ₗ[E] E} (hndW : hW.Nondegenerate) :
    (LinearMap.toMatrix₂ b b hW).det ≠ 0 := by
  let G := LinearMap.toMatrix₂ b b hW
  have hinj : Function.Injective (Matrix.toLin' G) := by
    rw [injective_iff_map_eq_zero]; intro v hv
    let y : W := ∑ j : n, v j • b j
    have hy0 : y = 0 := hndW.2 y fun x ↦ by
      rw [← b.sum_repr x]
      simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
        starRingEnd_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hbi : hW (b i) y = (G *ᵥ v) i := by
        simp only [y, G, Matrix.mulVec, dotProduct, map_sum, map_smul, smul_eq_mul,
          LinearMap.toMatrix₂_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hbi, show (G *ᵥ v) i = 0 from congrFun hv i, mul_zero]
    ext j; have hj := congrArg (b.coord j) hy0
    simp only [y, map_sum, map_smul, map_zero, Module.Basis.coord_apply, Module.Basis.repr_self,
      smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hj
    exact hj
  let eG : (n → E) ≃ₗ[E] (n → E) :=
    LinearEquiv.ofBijective (Matrix.toLin' G) ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hdet_ne : (Matrix.toLin' G).det ≠ 0 := by
    change eG.toLinearMap.det ≠ 0; rw [← LinearEquiv.coe_det]; exact eG.det.ne_zero
  rwa [LinearMap.det_toLin'] at hdet_ne

/-- Every isometry of a finite-dimensional nondegenerate sesquilinear space has determinant in
`unitary E`. -/
theorem det_mem_unitary_of_unitaryIsometry [FiniteDimensional E W] {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (hndW : hW.Nondegenerate) (g : hW.unitaryIsometrySubgroup) :
    g.1.toLinearMap.det ∈ unitary E := by
  let b := Module.finBasis E W; let G := LinearMap.toMatrix₂ b b hW
  let M := LinearMap.toMatrix b b g.1.toLinearMap
  have hdet := congrArg Matrix.det (toMatrix₂_mul_isometry b g.2)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hdet
  have hnorm : M.det * star M.det = 1 := mul_right_cancel₀ (det_toMatrix₂_ne_zero b hndW) <| by
    calc (M.det * star M.det) * G.det = star M.det * G.det * M.det := by ring
      _ = 1 * G.det := hdet.trans (one_mul _).symm
  rw [StarAlgebra.mem_unitary_iff_starNorm_eq_one, StarAlgebra.starNorm_apply,
    ← LinearMap.det_toMatrix b]; exact hnorm

/-- The **unitary determinant homomorphism** `U(W, hW) →* unitary E`. -/
noncomputable def unitaryDetHom [FiniteDimensional E W] {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (hndW : hW.Nondegenerate) : hW.unitaryIsometrySubgroup →* unitary E where
  toFun g := ⟨g.1.toLinearMap.det, det_mem_unitary_of_unitaryIsometry hndW g⟩
  map_one' := Subtype.ext LinearMap.det_id
  map_mul' g₁ g₂ := Subtype.ext (LinearMap.det_comp g₁.1.toLinearMap g₂.1.toLinearMap)

/-- Coercion of `unitaryDetHom` to `E`. -/
@[simp]
theorem coe_unitaryDetHom [FiniteDimensional E W] {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (hndW : hW.Nondegenerate) (g : hW.unitaryIsometrySubgroup) :
    (unitaryDetHom hndW g : E) = g.1.toLinearMap.det := by rfl

/-- Compatibility of `unitaryDetHom` with `DoubledUnitary.matrixSesqIsometryGroupEquiv`. -/
theorem unitaryDetHom_matrixSesqForm {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n E)
    (hnd : LinearMap.Nondegenerate (DoubledUnitary.matrixSesqForm (starRingEnd E) H))
    (g : LinearMap.unitaryIsometrySubgroup (DoubledUnitary.matrixSesqForm (starRingEnd E) H)) :
    (unitaryDetHom hnd g : E) =
      ((DoubledUnitary.matrixSesqIsometryGroupEquiv H g : GL n E) : Matrix n n E).det := by
  let M : Matrix n n E := (DoubledUnitary.matrixSesqIsometryGroupEquiv H g : GL n E)
  have hlin : g.1.toLinearMap = Matrix.toLin' M := LinearMap.ext fun u ↦
    (DoubledUnitary.matrixSesqIsometryGroupEquiv_apply H g u).symm
  rw [coe_unitaryDetHom, hlin, LinearMap.det_toLin']

end UnitaryDet

section KudlaSplitting

variable {F E W : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]
  [AddCommGroup W] [Module E W]

/-- The **Hilbert-90 torus 2-cocycle** on `unitary E` attached to `ωEF : Fˣ →* ℂˣ` and dimension
`m`: `c(u₁, u₂) = (ωEF (hilbert90BaseUnit Q h2 u₁ u₂)) ^ m`. -/
noncomputable def hilbert90TorusCocycle (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (ωEF : Fˣ →* ℂˣ) (m : ℕ) : TwoCocycle (unitary E) where
  toFun u₁ u₂ := (ωEF (hilbert90BaseUnit Q h2 u₁ u₂)) ^ m
  one_left' _ := by simp
  one_right' _ := by simp
  cocycle' _ _ _ := by rw [← mul_pow, ← mul_pow, ← map_mul, ← map_mul, hilbert90BaseUnit_cocycle]

/-- Evaluation of `hilbert90TorusCocycle`. -/
theorem hilbert90TorusCocycle_apply (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (ωEF : Fˣ →* ℂˣ) (m : ℕ) (u₁ u₂ : unitary E) :
    hilbert90TorusCocycle Q h2 ωEF m u₁ u₂ = (ωEF (hilbert90BaseUnit Q h2 u₁ u₂)) ^ m := by rfl

/-- The quadratic character `a ↦ (a, d)_F : Fˣ →* ℂˣ` associated to a `LocalWeilFactor` satisfying
`IsQuadraticNormCharacter`. -/
noncomputable def hilbertQuadChar (Wf : LocalWeilFactor F) (hQ : IsQuadraticNormCharacter Wf)
    (d : F) (hd : d ≠ 0) : Fˣ →* ℂˣ where
  toFun a := hilbertSymbolUnit Wf hQ a (Units.mk0 d hd)
  map_one' := by
    have hmul := hilbertSymbolUnit_mul_left Wf hQ 1 1 (Units.mk0 d hd)
    rw [mul_one] at hmul; exact mul_left_cancel (hmul.symm.trans (mul_one _).symm)
  map_mul' a₁ a₂ := hilbertSymbolUnit_mul_left Wf hQ a₁ a₂ (Units.mk0 d hd)

/-- Evaluation of `hilbertQuadChar`. -/
theorem hilbertQuadChar_apply (Wf : LocalWeilFactor F) (hQ : IsQuadraticNormCharacter Wf)
    (d : F) (hd : d ≠ 0) (a : Fˣ) :
    hilbertQuadChar Wf hQ d hd a = hilbertSymbolUnit Wf hQ a (Units.mk0 d hd) := by rfl

/-- Every `hilbertQuadChar` has order dividing `2`. -/
theorem hilbertQuadChar_sq_eq_one (Wf : LocalWeilFactor F) (hQ : IsQuadraticNormCharacter Wf)
    (d : F) (hd : d ≠ 0) (a : Fˣ) : (hilbertQuadChar Wf hQ d hd a) ^ 2 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, hilbertQuadChar_apply, coe_hilbertSymbolUnit]
  rcases hQ.1 a d a.ne_zero hd with h | h <;> simp [h]

variable [FiniteDimensional E W] (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
  {hW : W →ₗ⋆[E] W →ₗ[E] E}

/-- The **unitary Rao 2-cocycle** on `U(W, hW)` attached to `Q`, `ωEF`, and dimension `m`. -/
noncomputable def unitaryRaoCocycle (ωEF : Fˣ →* ℂˣ) (m : ℕ) (hndW : hW.Nondegenerate) :
    TwoCocycle hW.unitaryIsometrySubgroup :=
  (hilbert90TorusCocycle Q h2 ωEF m).comap (unitaryDetHom hndW)

/-- Evaluation of `unitaryRaoCocycle`. -/
theorem unitaryRaoCocycle_apply (ωEF : Fˣ →* ℂˣ) (m : ℕ) (hndW : hW.Nondegenerate)
    (g₁ g₂ : hW.unitaryIsometrySubgroup) :
    unitaryRaoCocycle Q h2 ωEF m hndW g₁ g₂ =
      (ωEF (hilbert90BaseUnit Q h2 (unitaryDetHom hndW g₁) (unitaryDetHom hndW g₂))) ^ m := by
  rw [unitaryRaoCocycle, TwoCocycle.comap_apply, hilbert90TorusCocycle_apply]

/-- Hilbert-symbol evaluation of `unitaryRaoCocycle` when `ωEF = hilbertQuadChar Wf hQ Q.d`. -/
theorem unitaryRaoCocycle_hilbertQuadChar_apply (Wf : LocalWeilFactor F)
    (hQ : IsQuadraticNormCharacter Wf) (m : ℕ) (hndW : hW.Nondegenerate)
    (g₁ g₂ : hW.unitaryIsometrySubgroup) :
    unitaryRaoCocycle Q h2 (hilbertQuadChar Wf hQ Q.d Q.d_ne_zero) m hndW g₁ g₂ =
      (hilbertSymbolUnit Wf hQ
        (hilbert90BaseUnit Q h2 (unitaryDetHom hndW g₁) (unitaryDetHom hndW g₂))
        (Units.mk0 Q.d Q.d_ne_zero)) ^ m := by
  rw [unitaryRaoCocycle_apply, hilbertQuadChar_apply]

/-- When `ωEF` is quadratic and `m` is even, `unitaryRaoCocycle` is identically trivial. -/
theorem unitaryRaoCocycle_eq_one_of_even {ωEF : Fˣ →* ℂˣ} (hsq : ∀ a : Fˣ, (ωEF a) ^ 2 = 1)
    {m : ℕ} (hm : Even m) (hndW : hW.Nondegenerate) :
    unitaryRaoCocycle Q h2 ωEF m hndW = 1 := by
  ext g₁ g₂; obtain ⟨k, rfl⟩ := hm
  rw [unitaryRaoCocycle_apply, TwoCocycle.one_apply, ← two_mul, pow_mul, hsq, one_pow]

omit h2 in
/-- **Kudla's canonical splitting factor** `g ↦ χV (hilbert90Section Q (det g))` on `U(W, hW)`. -/
noncomputable def kudlaSplitFactor (χV : Eˣ →* ℂˣ) (hndW : hW.Nondegenerate)
    (g : hW.unitaryIsometrySubgroup) : ℂˣ :=
  χV (hilbert90Section Q (unitaryDetHom hndW g))

omit h2 in
/-- Normalization `kudlaSplitFactor Q χV hndW 1 = 1`. -/
@[simp]
theorem kudlaSplitFactor_one (χV : Eˣ →* ℂˣ) (hndW : hW.Nondegenerate) :
    kudlaSplitFactor Q χV hndW 1 = 1 := by simp [kudlaSplitFactor]

/-- **Rao cocycle trivialization (Kudla 1994, Thm. 3.1)**: under `IsSplittingChar ωEF m χV`,
`unitaryRaoCocycle` equals the coboundary of `kudlaSplitFactor Q χV hndW`. -/
theorem unitaryRaoCocycle_eq_coboundary_kudla {ωEF : Fˣ →* ℂˣ} {m : ℕ} {χV : Eˣ →* ℂˣ}
    (hχ : IsSplittingChar ωEF m χV) (hndW : hW.Nondegenerate) :
    unitaryRaoCocycle Q h2 ωEF m hndW =
      TwoCocycle.coboundary (kudlaSplitFactor Q χV hndW) (kudlaSplitFactor_one Q χV hndW) := by
  apply TwoCocycle.ext; funext g₁ g₂
  rw [unitaryRaoCocycle_apply, TwoCocycle.coboundary_apply, ← hχ,
    algebraMap_hilbert90BaseUnit Q h2, ← map_mul (unitaryDetHom hndW), map_mul, map_mul, map_inv]
  rfl

/-- Multiplicative coboundary identity: `s(g₁ * g₂) = s(g₁) * s(g₂) * c(g₁, g₂)⁻¹`. -/
theorem kudlaSplitFactor_mul {ωEF : Fˣ →* ℂˣ} {m : ℕ} {χV : Eˣ →* ℂˣ}
    (hχ : IsSplittingChar ωEF m χV) (hndW : hW.Nondegenerate)
    (g₁ g₂ : hW.unitaryIsometrySubgroup) :
    kudlaSplitFactor Q χV hndW (g₁ * g₂) =
      kudlaSplitFactor Q χV hndW g₁ * kudlaSplitFactor Q χV hndW g₂ *
        (unitaryRaoCocycle Q h2 ωEF m hndW g₁ g₂)⁻¹ := by
  have hcob : unitaryRaoCocycle Q h2 ωEF m hndW g₁ g₂ =
      kudlaSplitFactor Q χV hndW g₁ * kudlaSplitFactor Q χV hndW g₂ *
        (kudlaSplitFactor Q χV hndW (g₁ * g₂))⁻¹ :=
    (congrFun (congrFun (congrArg TwoCocycle.toFun
      (unitaryRaoCocycle_eq_coboundary_kudla Q h2 hχ hndW)) g₁) g₂).trans
        (TwoCocycle.coboundary_apply _ _ g₁ g₂)
  rw [hcob]; simp only [mul_inv_rev, inv_inv]
  calc kudlaSplitFactor Q χV hndW (g₁ * g₂)
      = kudlaSplitFactor Q χV hndW (g₁ * g₂) *
          ((kudlaSplitFactor Q χV hndW g₁ * (kudlaSplitFactor Q χV hndW g₁)⁻¹) *
            (kudlaSplitFactor Q χV hndW g₂ * (kudlaSplitFactor Q χV hndW g₂)⁻¹)) := by simp
    _ = _ := by ac_rfl

/-- **Kudla's canonical splitting homomorphism**
`U(W, hW) →* MetaplecticExt (unitaryRaoCocycle Q h2 ωEF m hndW)`. -/
noncomputable def kudlaSplittingHom {ωEF : Fˣ →* ℂˣ} {m : ℕ} {χV : Eˣ →* ℂˣ}
    (hχ : IsSplittingChar ωEF m χV) (hndW : hW.Nondegenerate) :
    hW.unitaryIsometrySubgroup →* MetaplecticExt (unitaryRaoCocycle Q h2 ωEF m hndW) where
  toFun g := ⟨g, (kudlaSplitFactor Q χV hndW g)⁻¹⟩
  map_one' := MetaplecticExt.ext rfl (by simp)
  map_mul' g₁ g₂ := MetaplecticExt.ext rfl <| by
    simp only [metaplecticExt_mul_phase, kudlaSplitFactor_mul Q h2 hχ hndW g₁ g₂, mul_inv_rev,
      inv_inv]
    ac_rfl

/-- Explicit coordinates of `kudlaSplittingHom`. -/
theorem kudlaSplittingHom_apply {ωEF : Fˣ →* ℂˣ} {m : ℕ} {χV : Eˣ →* ℂˣ}
    (hχ : IsSplittingChar ωEF m χV) (hndW : hW.Nondegenerate) (g : hW.unitaryIsometrySubgroup) :
    kudlaSplittingHom Q h2 hχ hndW g = ⟨g, (kudlaSplitFactor Q χV hndW g)⁻¹⟩ := by rfl

/-- Homomorphism law `s(g₁ * g₂) = s(g₁) * s(g₂)` for `kudlaSplittingHom`. -/
theorem kudlaSplittingHom_mul {ωEF : Fˣ →* ℂˣ} {m : ℕ} {χV : Eˣ →* ℂˣ}
    (hχ : IsSplittingChar ωEF m χV) (hndW : hW.Nondegenerate)
    (g₁ g₂ : hW.unitaryIsometrySubgroup) :
    kudlaSplittingHom Q h2 hχ hndW (g₁ * g₂) =
      kudlaSplittingHom Q h2 hχ hndW g₁ * kudlaSplittingHom Q h2 hχ hndW g₂ :=
  map_mul _ g₁ g₂

/-- `kudlaSplittingHom` is a section of `mpProj`. -/
theorem mpProj_comp_kudlaSplittingHom {ωEF : Fˣ →* ℂˣ} {m : ℕ} {χV : Eˣ →* ℂˣ}
    (hχ : IsSplittingChar ωEF m χV) (hndW : hW.Nondegenerate) :
    (mpProj _).comp (kudlaSplittingHom Q h2 hχ hndW) = MonoidHom.id _ :=
  MonoidHom.ext fun _ ↦ mpProj_apply _ _

/-- **Functorial character twist theorem (splitting factor)**. -/
theorem kudlaSplitFactor_mul_twist (χV μ : Eˣ →* ℂˣ) (hμ : IsBaseTrivialChar F μ)
    (hndW : hW.Nondegenerate) (g : hW.unitaryIsometrySubgroup) :
    kudlaSplitFactor Q (χV * μ) hndW g =
      descendBaseTrivialChar Q h2 μ hμ (unitaryDetHom hndW g) * kudlaSplitFactor Q χV hndW g := by
  change χV _ * μ _ = μ _ * χV _; exact mul_comm _ _

/-- **Functorial character twist theorem (splitting homomorphism)**. -/
theorem kudlaSplittingHom_mul_twist {ωEF : Fˣ →* ℂˣ} {m : ℕ} {χV μ : Eˣ →* ℂˣ}
    (hχ : IsSplittingChar ωEF m χV) (hμ : IsBaseTrivialChar F μ) (hndW : hW.Nondegenerate)
    (g : hW.unitaryIsometrySubgroup) :
    kudlaSplittingHom Q h2 (isSplittingChar_mul_of_baseTrivial hχ hμ) hndW g =
      mpPhaseIncl _ ((descendBaseTrivialChar Q h2 μ hμ (unitaryDetHom hndW g))⁻¹) *
        kudlaSplittingHom Q h2 hχ hndW g := by
  apply MetaplecticExt.ext
  · simp [kudlaSplittingHom_apply]
  · simp only [kudlaSplittingHom_apply, metaplecticExt_mul_phase, mpPhaseIncl_apply,
      TwoCocycle.one_left, mul_one, kudlaSplitFactor_mul_twist Q h2 χV μ hμ hndW g, mul_inv_rev]
    exact mul_comm _ _

/-- **Parity obstruction / necessity of the restriction law**: failure of `χ(a) = ωEF(a)^m` at a
Hilbert-90 cocycle value breaks the Kudla splitting cocycle relation. -/
theorem kudlaSplitFactor_mul_ne_of_not_splitting (ωEF : Fˣ →* ℂˣ) (m : ℕ) (χ : Eˣ →* ℂˣ)
    (hndW : hW.Nondegenerate) {g₁ g₂ : hW.unitaryIsometrySubgroup}
    (hfail : χ (Units.map (algebraMap F E).toMonoidHom
        (hilbert90BaseUnit Q h2 (unitaryDetHom hndW g₁) (unitaryDetHom hndW g₂))) ≠
      (ωEF (hilbert90BaseUnit Q h2 (unitaryDetHom hndW g₁) (unitaryDetHom hndW g₂))) ^ m) :
    kudlaSplitFactor Q χ hndW (g₁ * g₂) ≠
      kudlaSplitFactor Q χ hndW g₁ * kudlaSplitFactor Q χ hndW g₂ *
        (unitaryRaoCocycle Q h2 ωEF m hndW g₁ g₂)⁻¹ := fun heq ↦ hfail <| by
  rw [algebraMap_hilbert90BaseUnit Q h2, ← map_mul (unitaryDetHom hndW), map_mul, map_mul, map_inv,
    ← unitaryRaoCocycle_apply Q h2 ωEF m hndW g₁ g₂]
  change kudlaSplitFactor Q χ hndW g₁ * kudlaSplitFactor Q χ hndW g₂ *
      (kudlaSplitFactor Q χ hndW (g₁ * g₂))⁻¹ = unitaryRaoCocycle Q h2 ωEF m hndW g₁ g₂
  rw [heq]; simp only [mul_inv_rev, inv_inv]
  calc kudlaSplitFactor Q χ hndW g₁ * kudlaSplitFactor Q χ hndW g₂ *
        (unitaryRaoCocycle Q h2 ωEF m hndW g₁ g₂ *
          ((kudlaSplitFactor Q χ hndW g₂)⁻¹ * (kudlaSplitFactor Q χ hndW g₁)⁻¹))
      = unitaryRaoCocycle Q h2 ωEF m hndW g₁ g₂ *
          ((kudlaSplitFactor Q χ hndW g₁ * (kudlaSplitFactor Q χ hndW g₁)⁻¹) *
            (kudlaSplitFactor Q χ hndW g₂ * (kudlaSplitFactor Q χ hndW g₂)⁻¹)) := by ac_rfl
    _ = unitaryRaoCocycle Q h2 ωEF m hndW g₁ g₂ := by simp

/-- No section homomorphism `g ↦ ⟨g, (kudlaSplitFactor Q χ hndW g)⁻¹⟩` exists when `χ` fails the
splitting-character condition on a Hilbert-90 cocycle value. -/
theorem not_exists_kudlaSplittingHom_of_not_splitting (ωEF : Fˣ →* ℂˣ) (m : ℕ) (χ : Eˣ →* ℂˣ)
    (hndW : hW.Nondegenerate) {g₁ g₂ : hW.unitaryIsometrySubgroup}
    (hfail : χ (Units.map (algebraMap F E).toMonoidHom
        (hilbert90BaseUnit Q h2 (unitaryDetHom hndW g₁) (unitaryDetHom hndW g₂))) ≠
      (ωEF (hilbert90BaseUnit Q h2 (unitaryDetHom hndW g₁) (unitaryDetHom hndW g₂))) ^ m) :
    ¬ ∃ s : hW.unitaryIsometrySubgroup →* MetaplecticExt (unitaryRaoCocycle Q h2 ωEF m hndW),
        ∀ g, s g = ⟨g, (kudlaSplitFactor Q χ hndW g)⁻¹⟩ := by
  rw [mpSplitting_iff]; intro hβ
  apply kudlaSplitFactor_mul_ne_of_not_splitting Q h2 ωEF m χ hndW hfail
  have hinv := congrArg Inv.inv (hβ g₁ g₂)
  simp only [inv_inv, mul_inv_rev] at hinv; rw [hinv]; ac_rfl

end KudlaSplitting

/-! ### 3. Doubled-Space Siegel Parabolic Refinement and Joint Dual Pair Splitting -/

section DoubledAndDualPair

variable {F E V W : Type*} [Field F] [Field E] [Algebra F E] [StarRing E]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]

omit [StarRing E] in
private lemma det_prodCongr [FiniteDimensional E W] (g₁ g₂ : W ≃ₗ[E] W) :
    (g₁.prodCongr g₂).toLinearMap.det = g₁.toLinearMap.det * g₂.toLinearMap.det := by
  let b := Module.finBasis E W; let b2 := b.prod b
  have hmat : LinearMap.toMatrix b2 b2 (g₁.prodCongr g₂).toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix b b g₁.toLinearMap) 0 0
        (LinearMap.toMatrix b b g₂.toLinearMap) := by
    ext (i | i) (j | j) <;> simp [b2, LinearMap.toMatrix_apply]
  rw [← LinearMap.det_toMatrix b2, hmat, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix b, LinearMap.det_toMatrix b]

/-- Determinant of `DoubledUnitary.doubledIsometryEmbed`: `det (g₁, g₂) = det g₁ * det g₂`. -/
theorem unitaryDetHom_doubledIsometryEmbed [FiniteDimensional E W] {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (hndW : hW.Nondegenerate) (p : hW.unitaryIsometrySubgroup × hW.unitaryIsometrySubgroup) :
    unitaryDetHom (DoubledUnitary.nondegenerate_doubledForm hndW)
        (DoubledUnitary.doubledIsometryEmbed hW p) =
      unitaryDetHom hndW p.1 * unitaryDetHom hndW p.2 := by
  ext; rw [coe_unitaryDetHom, DoubledUnitary.doubledIsometryEmbed_def, det_prodCongr]; rfl

/-- Determinant of `DoubledUnitary.diagUnitaryEmbed`: `det (g, g) = (det g) ^ 2`. -/
theorem unitaryDetHom_diagUnitaryEmbed [FiniteDimensional E W] {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (hndW : hW.Nondegenerate) (g : hW.unitaryIsometrySubgroup) :
    unitaryDetHom (DoubledUnitary.nondegenerate_doubledForm hndW)
        (DoubledUnitary.diagUnitaryEmbed hW g) = (unitaryDetHom hndW g) ^ 2 := by
  rw [sq]; exact unitaryDetHom_doubledIsometryEmbed hndW (g, g)

private lemma det_hyperbolic_lower_block [FiniteDimensional E W] {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (hndW : hW.Nondegenerate)
    (h : (DoubledUnitary.doubledHyperbolicForm hW).unitaryIsometrySubgroup)
    (m : W ≃ₗ[E] W) (hright : ∀ y : W, (h : (W × W) ≃ₗ[E] (W × W)) (0, y) = (0, m y)) :
    (h : (W × W) ≃ₗ[E] (W × W)).toLinearMap.det =
      (Units.starRatio (LinearEquiv.det m)⁻¹ : E) := by
  let b := Module.finBasis E W; let b2 := b.prod b
  let G := LinearMap.toMatrix₂ b b hW; let M := LinearMap.toMatrix b b m.toLinearMap
  let fA : Module.End E W := (LinearMap.fst E W W).comp
    ((h : (W × W) ≃ₗ[E] (W × W)).toLinearMap.comp (LinearMap.inl E W W))
  let fC : Module.End E W := (LinearMap.snd E W W).comp
    ((h : (W × W) ≃ₗ[E] (W × W)).toLinearMap.comp (LinearMap.inl E W W))
  let A := LinearMap.toMatrix b b fA; let C := LinearMap.toMatrix b b fC
  have hmat : LinearMap.toMatrix b2 b2 (h : (W × W) ≃ₗ[E] (W × W)).toLinearMap =
      Matrix.fromBlocks A 0 C M := by
    ext (i | i) (j | j)
    · simp [b2, A, fA, LinearMap.toMatrix_apply]
    · simp [b2, LinearMap.toMatrix_apply, hright]
    · simp [b2, C, fC, LinearMap.toMatrix_apply]
    · simp [b2, M, LinearMap.toMatrix_apply, hright]
  have hpair : ∀ x y : W, hW (fA x) (m y) = hW x y := fun x y ↦ by
    have hpres := h.2 (x, 0) (0, y); rw [hright y] at hpres
    simpa [DoubledUnitary.doubledHyperbolicForm_apply, fA] using hpres
  have hGmul : Aᴴ * G * M = G := by
    ext i j
    have hAi : fA (b i) = ∑ k, A k i • b k := by
      rw [← b.sum_repr (fA (b i))]; simp [A, LinearMap.toMatrix_apply]
    have hMj : m (b j) = ∑ l, M l j • b l := by
      rw [← b.sum_repr (m (b j))]; simp [M, LinearMap.toMatrix_apply]
    have hpres := hpair (b i) (b j); rw [hAi, hMj] at hpres
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
      starRingEnd_apply, map_smul, smul_eq_mul, Finset.mul_sum] at hpres
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix₂_apply,
      Finset.sum_mul, G]
    rw [← hpres]; refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hdet := congrArg Matrix.det hGmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at hdet
  have hAM : star A.det * M.det = 1 := mul_right_cancel₀ (det_toMatrix₂_ne_zero b hndW) <| by
    calc (star A.det * M.det) * G.det = star A.det * G.det * M.det := by ring
      _ = 1 * G.det := hdet.trans (one_mul _).symm
  have hAdet : A.det = (star M.det)⁻¹ := by
    have hstarAM := congrArg star hAM
    rw [star_mul, star_star, star_one] at hstarAM
    exact eq_inv_of_mul_eq_one_right hstarAM
  rw [← LinearMap.det_toMatrix b2, hmat, Matrix.det_fromBlocks_zero₁₂, hAdet,
    LinearMap.det_toMatrix b, Units.coe_starRatio_apply, inv_inv, Units.val_inv_eq_inv_val,
    star_inv₀, LinearEquiv.coe_det]

/-- Determinant of the hyperbolic-model Siegel Levi embedding `hypLeviHom`:
`det (hypLeviHom m) = Units.starRatio (LinearEquiv.det m)⁻¹`. -/
theorem unitaryDetHom_hypLeviHom [FiniteDimensional E W] {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (hndW : hW.Nondegenerate) (hsep : hW.SeparatingRight) {ε : E}
    (hB : ∀ x y : W, star (hW x y) = ε * hW y x) (hε : star ε * ε = 1) (m : W ≃ₗ[E] W) :
    unitaryDetHom (DoubledUnitary.nondegenerate_doubledHyperbolicForm hndW)
        (DoubledUnitary.hypLeviHom hsep hB hε m) =
      Units.starRatio (LinearEquiv.det m)⁻¹ := by
  ext; rw [coe_unitaryDetHom]
  refine det_hyperbolic_lower_block hndW (DoubledUnitary.hypLeviHom hsep hB hε m) m fun y ↦ ?_
  refine Prod.ext ?_ (DoubledUnitary.hypLeviHom_apply_snd hsep hB hε m (0, y))
  exact hndW.1 _ fun z ↦ by
    simpa using DoubledUnitary.apply_hypLeviHom_fst hsep hB hε m (0, y) (m.symm z)

/-- Determinant of the hyperbolic-model Siegel unipotent embedding `hypUnipotentHom` is `1`. -/
theorem unitaryDetHom_hypUnipotentHom [FiniteDimensional E W] {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (hndW : hW.Nondegenerate) (T : Multiplicative (DoubledUnitary.skewAdjointEnd hW)) :
    unitaryDetHom (DoubledUnitary.nondegenerate_doubledHyperbolicForm hndW)
        (DoubledUnitary.hypUnipotentHom T) = 1 := by
  ext; rw [coe_unitaryDetHom]
  simpa using det_hyperbolic_lower_block hndW (DoubledUnitary.hypUnipotentHom T) 1 fun y ↦ by
    simp [DoubledUnitary.hypUnipotentHom_apply]

/-- Canonical Levi determinant lift `siegelParabolic hW hsep →* Eˣ` sending
`p ↦ (LinearEquiv.det (siegelLeviProj hW hsep p))⁻¹`. -/
noncomputable def siegelLeviDetHom (hW : W →ₗ⋆[E] W →ₗ[E] E)
    (hsep : hW.SeparatingRight) : DoubledUnitary.siegelParabolic hW hsep →* Eˣ where
  toFun p := (LinearEquiv.det (DoubledUnitary.siegelLeviProj hW hsep p))⁻¹
  map_one' := by simp
  map_mul' _ _ := by simp [mul_comm]

omit [StarRing E] in
private lemma det_conj_linearEquiv (e f : (W × W) ≃ₗ[E] (W × W)) :
    (e.toLinearMap.comp (f.toLinearMap.comp e.symm.toLinearMap)).det = f.toLinearMap.det := by
  rw [LinearMap.det_comp, LinearMap.det_comp, mul_comm e.toLinearMap.det, mul_assoc,
    ← LinearMap.det_comp, show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from
      LinearMap.ext fun x ↦ e.symm_apply_apply x, LinearMap.det_id, mul_one]

/-- **Siegel parabolic determinant formula**: on the doubled space `W × W`, the unitary determinant
of every `p ∈ siegelParabolic hW hsep` equals `Units.starRatio (siegelLeviDetHom hW hsep p)`. -/
theorem unitaryDetHom_siegelParabolic [FiniteDimensional E W] [Invertible (2 : E)]
    {hW : W →ₗ⋆[E] W →ₗ[E] E} (hndW : hW.Nondegenerate) (hsep : hW.SeparatingRight)
    (p : DoubledUnitary.siegelParabolic hW hsep) :
    unitaryDetHom (DoubledUnitary.nondegenerate_doubledForm hndW) p.1 =
      Units.starRatio (siegelLeviDetHom hW hsep p) := by
  let φ := DoubledUnitary.doubledPolarizationEquiv E W
  let hφ := DoubledUnitary.doubledForm_doubledPolarizationEquiv hW
  let h : (DoubledUnitary.doubledHyperbolicForm hW).unitaryIsometrySubgroup :=
    (DoubledUnitary.unitaryIsometrySubgroupCongr φ hφ).symm p.1
  let m : W ≃ₗ[E] W := DoubledUnitary.siegelLeviProj hW hsep p
  have hright : ∀ y : W, (h : (W × W) ≃ₗ[E] (W × W)) (0, y) = (0, m y) := fun y ↦ by
    have hmem : (p.1 : (W × W) ≃ₗ[E] (W × W)) (φ (0, y)) ∈
        DoubledUnitary.antiDiagLagr hW hsep := by
      rw [← (DoubledUnitary.mem_siegelParabolic_iff hW hsep).mp p.2,
        DoubledUnitary.LagrSubmodule.mem_smul_iff, LinearEquiv.symm_apply_apply]
      exact DoubledUnitary.mem_antiDiagSubmodule_iff.mpr (by simp [φ])
    have hfst : ((p.1 : (W × W) ≃ₗ[E] (W × W)) (φ (0, y))).1 = m (⅟(2 : E) • y) := by
      rw [show φ (0, y) = (⅟(2 : E) • y, -(⅟(2 : E) • y)) by simp [φ]]
      exact (DoubledUnitary.siegelLeviProj_apply hW hsep p _).symm
    have hsnd : ((p.1 : (W × W) ≃ₗ[E] (W × W)) (φ (0, y))).2 = -m (⅟(2 : E) • y) := by
      rw [← hfst, DoubledUnitary.mem_antiDiagSubmodule_iff.mp hmem, neg_neg]
    have happly : (h : (W × W) ≃ₗ[E] (W × W)) (0, y) =
        φ.symm ((p.1 : (W × W) ≃ₗ[E] (W × W)) (φ (0, y))) := by
      have heq := congrArg
        (fun g : (DoubledUnitary.doubledForm hW).unitaryIsometrySubgroup ↦
          (g : (W × W) ≃ₗ[E] (W × W)) (φ (0, y)))
        ((DoubledUnitary.unitaryIsometrySubgroupCongr φ hφ).apply_symm_apply p.1)
      have hcongr : (DoubledUnitary.unitaryIsometrySubgroupCongr φ hφ h :
          (W × W) ≃ₗ[E] (W × W)) (φ (0, y)) = φ ((h : (W × W) ≃ₗ[E] (W × W)) (0, y)) := by
        simp [DoubledUnitary.unitaryIsometrySubgroupCongr_apply]
      rw [hcongr] at heq; exact (φ.symm_apply_eq.mpr heq.symm).symm
    rw [happly, DoubledUnitary.doubledPolarizationEquiv_symm_apply, hfst, hsnd]
    refine Prod.ext (by simp) ?_
    rw [sub_neg_eq_add, ← map_add, ← two_smul E (⅟(2 : E) • y), smul_smul,
      mul_invOf_self, one_smul]
  have hp_eq : (p.1 : (W × W) ≃ₗ[E] (W × W)).toLinearMap =
      φ.toLinearMap.comp ((h : (W × W) ≃ₗ[E] (W × W)).toLinearMap.comp φ.symm.toLinearMap) := by
    have heq := (DoubledUnitary.unitaryIsometrySubgroupCongr φ hφ).apply_symm_apply p.1
    refine LinearMap.ext fun u ↦ ?_
    have hu := congrArg (fun g : (DoubledUnitary.doubledForm hW).unitaryIsometrySubgroup ↦
      (g : (W × W) ≃ₗ[E] (W × W)) u) heq.symm
    rw [DoubledUnitary.unitaryIsometrySubgroupCongr_apply] at hu
    exact hu
  ext; rw [coe_unitaryDetHom, hp_eq, det_conj_linearEquiv]
  exact det_hyperbolic_lower_block hndW h m hright

/-- On the Siegel unipotent radical, the unitary determinant is identically `1`. -/
theorem unitaryDetHom_siegelUnipotentHom [FiniteDimensional E W] [Invertible (2 : E)]
    {hW : W →ₗ⋆[E] W →ₗ[E] E} (hndW : hW.Nondegenerate) (hsep : hW.SeparatingRight)
    (T : Multiplicative (DoubledUnitary.skewAdjointEnd hW)) :
    unitaryDetHom (DoubledUnitary.nondegenerate_doubledForm hndW)
        (DoubledUnitary.siegelUnipotentHom hsep T).1 = 1 := by
  rw [unitaryDetHom_siegelParabolic hndW hsep]; simp [siegelLeviDetHom]

/-- **Siegel parabolic Levi--Weyl refinement of `kudlaSplitFactor`**: on the Siegel parabolic
`siegelParabolic hW hsep`, Kudla's splitting factor equals the Levi determinant character
`χV (siegelLeviDetHom p)` times the base-field quadratic discrepancy. -/
theorem kudlaSplitFactor_siegelParabolic [FiniteDimensional E W] [Invertible (2 : E)]
    (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0) {ωEF : Fˣ →* ℂˣ} {m : ℕ}
    {χV : Eˣ →* ℂˣ} (hχ : IsSplittingChar ωEF m χV) {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (hndW : hW.Nondegenerate) (hsep : hW.SeparatingRight)
    (p : DoubledUnitary.siegelParabolic hW hsep) :
    kudlaSplitFactor Q χV (DoubledUnitary.nondegenerate_doubledForm hndW) p.1 =
      χV (siegelLeviDetHom hW hsep p) *
        (ωEF (hilbert90SectionRatioBaseUnit Q h2 (siegelLeviDetHom hW hsep p))) ^ m := by
  rw [kudlaSplitFactor, unitaryDetHom_siegelParabolic hndW hsep p, ← hχ,
    algebraMap_hilbert90SectionRatioBaseUnit Q h2, ← map_mul]
  congr 1; set a := siegelLeviDetHom hW hsep p; set b := hilbert90Section Q (Units.starRatio a)
  calc b = b * (a * a⁻¹) := by simp
    _ = a * (b * a⁻¹) := by ac_rfl

/-- On the Siegel unipotent radical, `kudlaSplitFactor` is identically `1`. -/
theorem kudlaSplitFactor_siegelUnipotent [FiniteDimensional E W] [Invertible (2 : E)]
    (Q : QuadraticStarExtension F E) (χV : Eˣ →* ℂˣ) {hW : W →ₗ⋆[E] W →ₗ[E] E}
    (hndW : hW.Nondegenerate) (hsep : hW.SeparatingRight)
    (T : Multiplicative (DoubledUnitary.skewAdjointEnd hW)) :
    kudlaSplitFactor Q χV (DoubledUnitary.nondegenerate_doubledForm hndW)
        (DoubledUnitary.siegelUnipotentHom hsep T).1 = 1 := by
  rw [kudlaSplitFactor, unitaryDetHom_siegelUnipotentHom hndW hsep T,
    hilbert90Section_one, map_one]

variable [FiniteDimensional E V] [FiniteDimensional E W] (Q : QuadraticStarExtension F E)
  (h2 : (2 : F) ≠ 0) {hV : V →ₗ⋆[E] V →ₗ[E] E} {hW : W →ₗ⋆[E] W →ₗ[E] E}

/-- The **joint dual pair Rao 2-cocycle** on `U(V, hV) × U(W, hW)`. -/
noncomputable def dualPairRaoCocycle (ωEF : Fˣ →* ℂˣ)
    (hndV : hV.Nondegenerate) (hndW : hW.Nondegenerate) :
    TwoCocycle (hV.unitaryIsometrySubgroup × hW.unitaryIsometrySubgroup) :=
  (unitaryRaoCocycle Q h2 ωEF (Module.finrank E W) hndV).comap (MonoidHom.fst _ _) *
    (unitaryRaoCocycle Q h2 ωEF (Module.finrank E V) hndW).comap (MonoidHom.snd _ _)

/-- Evaluation of `dualPairRaoCocycle`. -/
theorem dualPairRaoCocycle_apply (ωEF : Fˣ →* ℂˣ)
    (hndV : hV.Nondegenerate) (hndW : hW.Nondegenerate)
    (p₁ p₂ : hV.unitaryIsometrySubgroup × hW.unitaryIsometrySubgroup) :
    dualPairRaoCocycle Q h2 ωEF hndV hndW p₁ p₂ =
      unitaryRaoCocycle Q h2 ωEF (Module.finrank E W) hndV p₁.1 p₂.1 *
        unitaryRaoCocycle Q h2 ωEF (Module.finrank E V) hndW p₁.2 p₂.2 := by
  rw [dualPairRaoCocycle, TwoCocycle.mul_apply, TwoCocycle.comap_apply, TwoCocycle.comap_apply]
  rfl

/-- **Joint Dual Pair Kudla Splitting Homomorphism**
`U(V, hV) × U(W, hW) →* MetaplecticExt (dualPairRaoCocycle ...)`. -/
noncomputable def dualPairKudlaSplittingHom {ωEF : Fˣ →* ℂˣ} {χV χW : Eˣ →* ℂˣ}
    (hχV : IsSplittingChar ωEF (Module.finrank E V) χV)
    (hχW : IsSplittingChar ωEF (Module.finrank E W) χW)
    (hndV : hV.Nondegenerate) (hndW : hW.Nondegenerate) :
    hV.unitaryIsometrySubgroup × hW.unitaryIsometrySubgroup →*
      MetaplecticExt (dualPairRaoCocycle Q h2 ωEF hndV hndW) where
  toFun p := ⟨p, (kudlaSplitFactor Q χW hndV p.1)⁻¹ * (kudlaSplitFactor Q χV hndW p.2)⁻¹⟩
  map_one' := MetaplecticExt.ext rfl (by simp)
  map_mul' p₁ p₂ := MetaplecticExt.ext rfl <| by
    simp only [metaplecticExt_mul_phase, dualPairRaoCocycle_apply, Prod.fst_mul, Prod.snd_mul,
      kudlaSplitFactor_mul Q h2 hχW hndV p₁.1 p₂.1,
      kudlaSplitFactor_mul Q h2 hχV hndW p₁.2 p₂.2, mul_inv_rev, inv_inv]
    ac_rfl

/-- Explicit coordinates of `dualPairKudlaSplittingHom`. -/
theorem dualPairKudlaSplittingHom_apply {ωEF : Fˣ →* ℂˣ} {χV χW : Eˣ →* ℂˣ}
    (hχV : IsSplittingChar ωEF (Module.finrank E V) χV)
    (hχW : IsSplittingChar ωEF (Module.finrank E W) χW)
    (hndV : hV.Nondegenerate) (hndW : hW.Nondegenerate)
    (g : hV.unitaryIsometrySubgroup) (h : hW.unitaryIsometrySubgroup) :
    dualPairKudlaSplittingHom Q h2 hχV hχW hndV hndW (g, h) =
      ⟨(g, h), (kudlaSplitFactor Q χW hndV g)⁻¹ * (kudlaSplitFactor Q χV hndW h)⁻¹⟩ := by rfl

/-- `dualPairKudlaSplittingHom` is a section of `mpProj`. -/
theorem mpProj_comp_dualPairKudlaSplittingHom {ωEF : Fˣ →* ℂˣ} {χV χW : Eˣ →* ℂˣ}
    (hχV : IsSplittingChar ωEF (Module.finrank E V) χV)
    (hχW : IsSplittingChar ωEF (Module.finrank E W) χW)
    (hndV : hV.Nondegenerate) (hndW : hW.Nondegenerate) :
    (mpProj _).comp (dualPairKudlaSplittingHom Q h2 hχV hχW hndV hndW) = MonoidHom.id _ :=
  MonoidHom.ext fun _ ↦ mpProj_apply _ _

/-- **Commutativity of lifted dual pair images inside the metaplectic cover**. -/
theorem commute_dualPairKudlaSplittingHom_inl_inr {ωEF : Fˣ →* ℂˣ} {χV χW : Eˣ →* ℂˣ}
    (hχV : IsSplittingChar ωEF (Module.finrank E V) χV)
    (hχW : IsSplittingChar ωEF (Module.finrank E W) χW)
    (hndV : hV.Nondegenerate) (hndW : hW.Nondegenerate)
    (g : hV.unitaryIsometrySubgroup) (h : hW.unitaryIsometrySubgroup) :
    Commute (dualPairKudlaSplittingHom Q h2 hχV hχW hndV hndW (g, 1))
      (dualPairKudlaSplittingHom Q h2 hχV hχW hndV hndW (1, h)) := by
  change dualPairKudlaSplittingHom Q h2 hχV hχW hndV hndW (g, 1) *
      dualPairKudlaSplittingHom Q h2 hχV hχW hndV hndW (1, h) =
    dualPairKudlaSplittingHom Q h2 hχV hχW hndV hndW (1, h) *
      dualPairKudlaSplittingHom Q h2 hχV hχW hndV hndW (g, 1)
  rw [← map_mul, ← map_mul]; simp

/-- Functorial character twist theorem for `dualPairKudlaSplittingHom`. -/
theorem dualPairKudlaSplittingHom_mul_twist {ωEF : Fˣ →* ℂˣ} {χV χW μV μW : Eˣ →* ℂˣ}
    (hχV : IsSplittingChar ωEF (Module.finrank E V) χV)
    (hχW : IsSplittingChar ωEF (Module.finrank E W) χW)
    (hμV : IsBaseTrivialChar F μV) (hμW : IsBaseTrivialChar F μW)
    (hndV : hV.Nondegenerate) (hndW : hW.Nondegenerate)
    (g : hV.unitaryIsometrySubgroup) (h : hW.unitaryIsometrySubgroup) :
    dualPairKudlaSplittingHom Q h2
        (isSplittingChar_mul_of_baseTrivial hχV hμV)
        (isSplittingChar_mul_of_baseTrivial hχW hμW) hndV hndW (g, h) =
      mpPhaseIncl _
        ((descendBaseTrivialChar Q h2 μW hμW (unitaryDetHom hndV g))⁻¹ *
          (descendBaseTrivialChar Q h2 μV hμV (unitaryDetHom hndW h))⁻¹) *
        dualPairKudlaSplittingHom Q h2 hχV hχW hndV hndW (g, h) := by
  apply MetaplecticExt.ext
  · simp [dualPairKudlaSplittingHom_apply]
  · simp only [dualPairKudlaSplittingHom_apply, metaplecticExt_mul_phase, mpPhaseIncl_apply,
      TwoCocycle.one_left, mul_one, kudlaSplitFactor_mul_twist Q h2 χW μW hμW hndV g,
      kudlaSplitFactor_mul_twist Q h2 χV μV hμV hndW h, mul_inv_rev]
    ac_rfl

end DoubledAndDualPair

/-! ### 4. Finite-Field ($\mathbb{F}_9 / \mathbb{F}_3$) Verification -/

section ConcreteMatrixHelpers

private noncomputable def scalarUnitary1 {E : Type*} [CommRing E] [StarRing E] (u : unitary E) :
    LinearMap.unitaryIsometrySubgroup
      (DoubledUnitary.matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 1) (Fin 1) E)) :=
  (DoubledUnitary.matrixSesqIsometryGroupEquiv (1 : Matrix (Fin 1) (Fin 1) E)).symm
    ⟨⟨Matrix.diagonal (fun _ ↦ (u : E)), Matrix.diagonal (fun _ ↦ star (u : E)),
      by ext i j; fin_cases i; fin_cases j; simp [Unitary.mul_star_self_of_mem u.2],
      by ext i j; fin_cases i; fin_cases j; simp [Unitary.star_mul_self_of_mem u.2]⟩, by
      rw [DoubledUnitary.mem_matrixUnitSubgroup_iff]
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Unitary.star_mul_self_of_mem u.2]⟩

private lemma unitaryDetHom_scalarUnitary1 {E : Type*} [Field E] [StarRing E]
    (hnd : LinearMap.Nondegenerate
      (DoubledUnitary.matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 1) (Fin 1) E)))
    (u : unitary E) : unitaryDetHom hnd (scalarUnitary1 u) = u := by
  ext; rw [unitaryDetHom_matrixSesqForm]; simp [scalarUnitary1]

private noncomputable def swapUnitary2 {E : Type*} [CommRing E] [StarRing E] :
    LinearMap.unitaryIsometrySubgroup
      (DoubledUnitary.matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 2) (Fin 2) E)) :=
  let S : Matrix (Fin 2) (Fin 2) E := ![![0, 1], ![1, 0]]
  have hSS : S * S = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [S]
  have hSH : Sᴴ = S := by
    ext i j; rw [Matrix.conjTranspose_apply]; fin_cases i <;> fin_cases j <;> simp [S]
  (DoubledUnitary.matrixSesqIsometryGroupEquiv (1 : Matrix (Fin 2) (Fin 2) E)).symm
    ⟨⟨S, S, hSS, hSS⟩, by rw [DoubledUnitary.mem_matrixUnitSubgroup_iff, hSH, Matrix.mul_one, hSS]⟩

private noncomputable def diagUnitary2 {E : Type*} [CommRing E] [StarRing E] (u : unitary E) :
    LinearMap.unitaryIsometrySubgroup
      (DoubledUnitary.matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 2) (Fin 2) E)) :=
  let D : Matrix (Fin 2) (Fin 2) E := Matrix.diagonal ![(u : E), 1]
  let Dinv : Matrix (Fin 2) (Fin 2) E := Matrix.diagonal ![star (u : E), 1]
  (DoubledUnitary.matrixSesqIsometryGroupEquiv (1 : Matrix (Fin 2) (Fin 2) E)).symm
    ⟨⟨D, Dinv,
      by ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, Unitary.mul_star_self_of_mem u.2],
      by ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, Dinv, Matrix.mul_apply, Fin.sum_univ_two, Unitary.star_mul_self_of_mem u.2]⟩, by
      rw [DoubledUnitary.mem_matrixUnitSubgroup_iff]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, Matrix.mul_apply, Fin.sum_univ_two, Unitary.star_mul_self_of_mem u.2]⟩

private lemma unitaryDetHom_swapUnitary2 {E : Type*} [Field E] [StarRing E]
    (hnd : LinearMap.Nondegenerate
      (DoubledUnitary.matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 2) (Fin 2) E))) :
    unitaryDetHom hnd (swapUnitary2 (E := E)) =
      ⟨-1, by simp [StarAlgebra.mem_unitary_iff_starNorm_eq_one]⟩ := by
  ext; rw [unitaryDetHom_matrixSesqForm]
  dsimp only [swapUnitary2]; rw [MulEquiv.apply_symm_apply]
  let S : Matrix (Fin 2) (Fin 2) E := ![![0, 1], ![1, 0]]
  change S.det = -1; rw [Matrix.det_fin_two]; simp [S]

private lemma unitaryDetHom_diagUnitary2 {E : Type*} [Field E] [StarRing E]
    (hnd : LinearMap.Nondegenerate
      (DoubledUnitary.matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 2) (Fin 2) E)))
    (u : unitary E) : unitaryDetHom hnd (diagUnitary2 u) = u := by
  ext; rw [unitaryDetHom_matrixSesqForm]; simp [diagUnitary2]

private lemma swapUnitary2_mul_diagUnitary2_ne {E : Type*} [CommRing E] [StarRing E]
    {u : unitary E} (hu : (u : E) ≠ 1) :
    swapUnitary2 * diagUnitary2 u ≠ diagUnitary2 u * swapUnitary2 := fun h ↦ by
  have hmat := congrArg (fun g ↦
    ((DoubledUnitary.matrixSesqIsometryGroupEquiv (1 : Matrix (Fin 2) (Fin 2) E) g :
      GL (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) 0 1) h
  rw [map_mul, map_mul] at hmat
  dsimp only [swapUnitary2, diagUnitary2] at hmat
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at hmat
  let S : Matrix (Fin 2) (Fin 2) E := ![![0, 1], ![1, 0]]
  let D : Matrix (Fin 2) (Fin 2) E := Matrix.diagonal ![(u : E), 1]
  change (S * D) 0 1 = (D * S) 0 1 at hmat
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at hmat
  simp [S, D] at hmat; exact hu hmat.symm

private lemma exists_u1_kudla_nontrivial {F E : Type*} [Field F] [Field E] [Algebra F E]
    [StarRing E] (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (ωEF : Fˣ →* ℂˣ) (χ : Eˣ →* ℂˣ) (hχ : IsSplittingChar ωEF 1 χ)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hω : ωEF (Units.mk0 (-a / b) (div_ne_zero (neg_ne_zero.mpr ha) hb)) = -1) :
    let hW₁ := DoubledUnitary.matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 1) (Fin 1) E)
    ∃ (hnd₁ : hW₁.Nondegenerate) (g₁ g₂ : hW₁.unitaryIsometrySubgroup),
      g₁ ≠ 1 ∧ g₂ ≠ 1 ∧ unitaryRaoCocycle Q h2 ωEF 1 hnd₁ g₁ g₂ = -1 ∧
      unitaryRaoCocycle Q h2 ωEF 1 hnd₁ g₁ g₂ ≠ 1 ∧
      kudlaSplitFactor Q χ hnd₁ (g₁ * g₂) = kudlaSplitFactor Q χ hnd₁ g₁ *
        kudlaSplitFactor Q χ hnd₁ g₂ * (unitaryRaoCocycle Q h2 ωEF 1 hnd₁ g₁ g₂)⁻¹ ∧
      kudlaSplittingHom Q h2 hχ hnd₁ (g₁ * g₂) =
        kudlaSplittingHom Q h2 hχ hnd₁ g₁ * kudlaSplittingHom Q h2 hχ hnd₁ g₂ := by
  let hW₁ := DoubledUnitary.matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 1) (Fin 1) E)
  have hnd₁ : hW₁.Nondegenerate :=
    (DoubledUnitary.nondegenerate_matrixSesqForm_iff (1 : Matrix (Fin 1) (Fin 1) E)).mpr isUnit_one
  have hz := add_mul_delta_ne_zero Q h2 a hb
  let u₁ : unitary E := ⟨-1, by simp [StarAlgebra.mem_unitary_iff_starNorm_eq_one]⟩
  let u₂ : unitary E :=
    Units.starRatio (Units.mk0 (algebraMap F E a + algebraMap F E b * Q.delta) hz)
  let g₁ : hW₁.unitaryIsometrySubgroup := scalarUnitary1 u₁
  let g₂ : hW₁.unitaryIsometrySubgroup := scalarUnitary1 u₂
  have hbase : hilbert90BaseUnit Q h2 (unitaryDetHom hnd₁ g₁) (unitaryDetHom hnd₁ g₂) =
      Units.mk0 (-a / b) (div_ne_zero (neg_ne_zero.mpr ha) hb) := Units.ext <| by
    rw [unitaryDetHom_scalarUnitary1 hnd₁ u₁, unitaryDetHom_scalarUnitary1 hnd₁ u₂]
    exact hilbert90BaseUnit_neg_one_starRatio_add_mul_delta Q h2 ha hb hz
  have hcoc : unitaryRaoCocycle Q h2 ωEF 1 hnd₁ g₁ g₂ = -1 := by
    rw [unitaryRaoCocycle_apply, hbase, pow_one, hω]
  have hne1 : g₁ ≠ 1 := fun h ↦ by
    have hd := congrArg (fun g ↦ (unitaryDetHom hnd₁ g : E)) h
    rw [unitaryDetHom_scalarUnitary1 hnd₁ u₁, map_one] at hd; change (-1 : E) = 1 at hd
    exact two_ne_zero_E (F := F) (E := E) h2 (by linear_combination -hd)
  have hne2 : g₂ ≠ 1 := fun h ↦ by
    have hd := congrArg (fun g ↦ (unitaryDetHom hnd₁ g : E)) h
    rw [unitaryDetHom_scalarUnitary1 hnd₁ u₂, map_one] at hd
    exact starRatio_add_mul_delta_ne_one Q h2 a hb hd
  refine ⟨hnd₁, g₁, g₂, hne1, hne2, hcoc, ?_,
    kudlaSplitFactor_mul Q h2 hχ hnd₁ g₁ g₂, kudlaSplittingHom_mul Q h2 hχ hnd₁ g₁ g₂⟩
  rw [hcoc]; intro hneg1; have hval : (-1 : ℂ) = 1 := congrArg Units.val hneg1; norm_num at hval

private lemma exists_u2_kudla_nontrivial {F E : Type*} [Field F] [Field E] [Algebra F E]
    [StarRing E] (Q : QuadraticStarExtension F E) (h2 : (2 : F) ≠ 0)
    (ωEF : Fˣ →* ℂˣ) (χ : Eˣ →* ℂˣ) (hχ : IsSplittingChar ωEF 1 χ)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hω : ωEF (Units.mk0 (-a / b) (div_ne_zero (neg_ne_zero.mpr ha) hb)) = -1) :
    let hW₂ := DoubledUnitary.matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 2) (Fin 2) E)
    ∃ (hnd₂ : hW₂.Nondegenerate) (g₁ g₂ : hW₂.unitaryIsometrySubgroup),
      g₁ * g₂ ≠ g₂ * g₁ ∧ unitaryRaoCocycle Q h2 ωEF 1 hnd₂ g₁ g₂ = -1 ∧
      unitaryRaoCocycle Q h2 ωEF 1 hnd₂ g₁ g₂ ≠ 1 ∧
      kudlaSplitFactor Q χ hnd₂ (g₁ * g₂) = kudlaSplitFactor Q χ hnd₂ g₁ *
        kudlaSplitFactor Q χ hnd₂ g₂ * (unitaryRaoCocycle Q h2 ωEF 1 hnd₂ g₁ g₂)⁻¹ ∧
      kudlaSplittingHom Q h2 hχ hnd₂ (g₁ * g₂) =
        kudlaSplittingHom Q h2 hχ hnd₂ g₁ * kudlaSplittingHom Q h2 hχ hnd₂ g₂ := by
  let hW₂ := DoubledUnitary.matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 2) (Fin 2) E)
  have hnd₂ : hW₂.Nondegenerate :=
    (DoubledUnitary.nondegenerate_matrixSesqForm_iff (1 : Matrix (Fin 2) (Fin 2) E)).mpr isUnit_one
  have hz := add_mul_delta_ne_zero Q h2 a hb
  let u₂ : unitary E :=
    Units.starRatio (Units.mk0 (algebraMap F E a + algebraMap F E b * Q.delta) hz)
  let g₁ : hW₂.unitaryIsometrySubgroup := swapUnitary2
  let g₂ : hW₂.unitaryIsometrySubgroup := diagUnitary2 u₂
  have hbase : hilbert90BaseUnit Q h2 (unitaryDetHom hnd₂ g₁) (unitaryDetHom hnd₂ g₂) =
      Units.mk0 (-a / b) (div_ne_zero (neg_ne_zero.mpr ha) hb) := Units.ext <| by
    rw [unitaryDetHom_swapUnitary2 hnd₂, unitaryDetHom_diagUnitary2 hnd₂ u₂]
    exact hilbert90BaseUnit_neg_one_starRatio_add_mul_delta Q h2 ha hb hz
  have hcoc : unitaryRaoCocycle Q h2 ωEF 1 hnd₂ g₁ g₂ = -1 := by
    rw [unitaryRaoCocycle_apply, hbase, pow_one, hω]
  refine ⟨hnd₂, g₁, g₂, swapUnitary2_mul_diagUnitary2_ne (starRatio_add_mul_delta_ne_one Q h2 a hb),
    hcoc, ?_, kudlaSplitFactor_mul Q h2 hχ hnd₂ g₁ g₂, kudlaSplittingHom_mul Q h2 hχ hnd₂ g₁ g₂⟩
  rw [hcoc]; intro hneg1; have hval : (-1 : ℂ) = 1 := congrArg Units.val hneg1; norm_num at hval

end ConcreteMatrixHelpers

section FinFieldVerification

/-- `-1` is not a square in `ZMod 3`. -/
theorem not_isSquare_neg_one_zmod3 : ¬ IsSquare (-1 : ZMod 3) := by decide

private lemma zmod3_units_eq_one_or_neg_one (a : (ZMod 3)ˣ) : a = 1 ∨ a = -1 := by
  have hall : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = -1 := by decide
  exact (hall (a : ZMod 3) a.ne_zero).elim (fun h ↦ Or.inl (Units.ext h))
    (fun h ↦ Or.inr (Units.ext h))

/-- The nontrivial quadratic character `ω_{𝔽_9/𝔽_3} : (ZMod 3)ˣ →* ℂˣ` (`1 ↦ 1`, `-1 ↦ -1`). -/
def fin3QuadChar : (ZMod 3)ˣ →* ℂˣ where
  toFun a := if a = 1 then 1 else -1
  map_one' := rfl
  map_mul' a b := by
    rcases zmod3_units_eq_one_or_neg_one a with rfl | rfl <;>
      rcases zmod3_units_eq_one_or_neg_one b with rfl | rfl <;>
      simp [show (-1 : (ZMod 3)ˣ) ≠ 1 by decide]

/-- `fin3QuadChar (-1) = -1`. -/
@[simp]
theorem fin3QuadChar_neg_one : fin3QuadChar (-1) = -1 := by
  change (if (-1 : (ZMod 3)ˣ) = 1 then (1 : ℂˣ) else -1) = -1
  simp [show (-1 : (ZMod 3)ˣ) ≠ 1 by decide]

private def fin9LogAux (a b : ZMod 3) : ZMod 8 :=
  match a.val, b.val with
  | 1, 0 => 0 | 1, 1 => 1 | 0, 2 => 2 | 1, 2 => 3 | 2, 0 => 4 | 2, 2 => 5 | 0, 1 => 6 | _, _ => 7

private lemma fin9LogAux_mul (a b c d : ZMod 3)
    (h1 : ¬ (a = 0 ∧ b = 0)) (h2 : ¬ (c = 0 ∧ d = 0)) :
    fin9LogAux (a * c + (-1) * (b * d)) (a * d + b * c) = fin9LogAux a b + fin9LogAux c d := by
  revert a b c d h1 h2; decide

/-- Explicit order-`8` splitting character `(QuadraticAlgebra (ZMod 3) (-1) 0)ˣ →* ℂˣ` sending
`1 + ω ↦ ζ_8`. -/
noncomputable def fin9SplittingChar : (QuadraticAlgebra (ZMod 3) (-1) 0)ˣ →* ℂˣ where
  toFun z := weilEighthRoot (Multiplicative.ofAdd (fin9LogAux z.val.re z.val.im))
  map_one' := by
    change weilEighthRoot (Multiplicative.ofAdd (fin9LogAux 1 0)) = 1
    have h0 : fin9LogAux 1 0 = 0 := by decide
    rw [h0]; rfl
  map_mul' z₁ z₂ := by
    have h1 : ¬ (z₁.val.re = 0 ∧ z₁.val.im = 0) := fun ⟨hr, hi⟩ ↦
      z₁.ne_zero (QuadraticAlgebra.ext hr hi)
    have h2 : ¬ (z₂.val.re = 0 ∧ z₂.val.im = 0) := fun ⟨hr, hi⟩ ↦
      z₂.ne_zero (QuadraticAlgebra.ext hr hi)
    have hre : (z₁.val * z₂.val).re = z₁.val.re * z₂.val.re + (-1) * (z₁.val.im * z₂.val.im) := by
      simp [QuadraticAlgebra.re_mul]
    have him : (z₁.val * z₂.val).im = z₁.val.re * z₂.val.im + z₁.val.im * z₂.val.re := by
      simp [QuadraticAlgebra.im_mul]
    change weilEighthRoot (Multiplicative.ofAdd (fin9LogAux (z₁.val * z₂.val).re
      (z₁.val * z₂.val).im)) = _
    rw [hre, him, fin9LogAux_mul z₁.val.re z₁.val.im z₂.val.re z₂.val.im h1 h2, ofAdd_add, map_mul]

/-- `fin9SplittingChar` restricts to `fin3QuadChar` on `(ZMod 3)ˣ`. -/
theorem isSplittingChar_fin9 : IsSplittingChar fin3QuadChar 1 fin9SplittingChar := fun a ↦ by
  rcases zmod3_units_eq_one_or_neg_one a with rfl | rfl
  · simp
  · rw [pow_one, fin3QuadChar_neg_one]; apply Units.ext
    change (weilEighthRoot (Multiplicative.ofAdd (fin9LogAux (-1 : ZMod 3) 0)) : ℂ) = -1
    have h4 : fin9LogAux (-1 : ZMod 3) 0 = 4 := by decide
    rw [h4, coe_weilEighthRoot]; exact weilEighthRootMod_four

/-- **Finite-field `U(1) × U(1)` verification over `𝔽_9 / 𝔽_3`** with nontrivial cocycle `-1`. -/
theorem kudlaSplit_finField_u1_u1_mul :
    let _ : Fact (¬ IsSquare (-1 : ZMod 3)) := ⟨not_isSquare_neg_one_zmod3⟩
    let E₉ := QuadraticAlgebra (ZMod 3) (-1) 0
    let Q₉ := quadraticStarExtensionQuadraticAlgebra (ZMod 3) (-1) (by decide)
    let h2 : (2 : ZMod 3) ≠ 0 := by decide
    let hW₁ := DoubledUnitary.matrixSesqForm (starRingEnd E₉) (1 : Matrix (Fin 1) (Fin 1) E₉)
    ∃ (hnd₁ : hW₁.Nondegenerate) (g₁ g₂ : hW₁.unitaryIsometrySubgroup),
      g₁ ≠ 1 ∧ g₂ ≠ 1 ∧ unitaryRaoCocycle Q₉ h2 fin3QuadChar 1 hnd₁ g₁ g₂ = -1 ∧
      unitaryRaoCocycle Q₉ h2 fin3QuadChar 1 hnd₁ g₁ g₂ ≠ 1 ∧
      kudlaSplitFactor Q₉ fin9SplittingChar hnd₁ (g₁ * g₂) = kudlaSplitFactor Q₉ fin9SplittingChar
        hnd₁ g₁ * kudlaSplitFactor Q₉ fin9SplittingChar hnd₁ g₂ *
          (unitaryRaoCocycle Q₉ h2 fin3QuadChar 1 hnd₁ g₁ g₂)⁻¹ ∧
      kudlaSplittingHom Q₉ h2 isSplittingChar_fin9 hnd₁ (g₁ * g₂) =
        kudlaSplittingHom Q₉ h2 isSplittingChar_fin9 hnd₁ g₁ *
          kudlaSplittingHom Q₉ h2 isSplittingChar_fin9 hnd₁ g₂ := by
  let _ : Fact (¬ IsSquare (-1 : ZMod 3)) := ⟨not_isSquare_neg_one_zmod3⟩
  refine exists_u1_kudla_nontrivial
    (quadraticStarExtensionQuadraticAlgebra (ZMod 3) (-1) (by decide)) (by decide)
    fin3QuadChar fin9SplittingChar isSplittingChar_fin9 (a := (1 : ZMod 3)) (b := 1)
    (by decide) (by decide) ?_
  rw [show Units.mk0 (-(1 : ZMod 3) / 1) (div_ne_zero (neg_ne_zero.mpr (by decide)) (by decide)) =
      -1 from Units.ext (by simp)]; exact fin3QuadChar_neg_one

/-- **Finite-field `U(2) × U(1)` verification over `𝔽_9 / 𝔽_3`** with non-commuting elements and
nontrivial cocycle `-1`. -/
theorem kudlaSplit_finField_u2_u1_mul :
    let _ : Fact (¬ IsSquare (-1 : ZMod 3)) := ⟨not_isSquare_neg_one_zmod3⟩
    let E₉ := QuadraticAlgebra (ZMod 3) (-1) 0
    let Q₉ := quadraticStarExtensionQuadraticAlgebra (ZMod 3) (-1) (by decide)
    let h2 : (2 : ZMod 3) ≠ 0 := by decide
    let hW₂ := DoubledUnitary.matrixSesqForm (starRingEnd E₉) (1 : Matrix (Fin 2) (Fin 2) E₉)
    ∃ (hnd₂ : hW₂.Nondegenerate) (g₁ g₂ : hW₂.unitaryIsometrySubgroup),
      g₁ * g₂ ≠ g₂ * g₁ ∧ unitaryRaoCocycle Q₉ h2 fin3QuadChar 1 hnd₂ g₁ g₂ = -1 ∧
      unitaryRaoCocycle Q₉ h2 fin3QuadChar 1 hnd₂ g₁ g₂ ≠ 1 ∧
      kudlaSplitFactor Q₉ fin9SplittingChar hnd₂ (g₁ * g₂) = kudlaSplitFactor Q₉ fin9SplittingChar
        hnd₂ g₁ * kudlaSplitFactor Q₉ fin9SplittingChar hnd₂ g₂ *
          (unitaryRaoCocycle Q₉ h2 fin3QuadChar 1 hnd₂ g₁ g₂)⁻¹ ∧
      kudlaSplittingHom Q₉ h2 isSplittingChar_fin9 hnd₂ (g₁ * g₂) =
        kudlaSplittingHom Q₉ h2 isSplittingChar_fin9 hnd₂ g₁ *
          kudlaSplittingHom Q₉ h2 isSplittingChar_fin9 hnd₂ g₂ := by
  let _ : Fact (¬ IsSquare (-1 : ZMod 3)) := ⟨not_isSquare_neg_one_zmod3⟩
  refine exists_u2_kudla_nontrivial
    (quadraticStarExtensionQuadraticAlgebra (ZMod 3) (-1) (by decide)) (by decide)
    fin3QuadChar fin9SplittingChar isSplittingChar_fin9 (a := (1 : ZMod 3)) (b := 1)
    (by decide) (by decide) ?_
  rw [show Units.mk0 (-(1 : ZMod 3) / 1) (div_ne_zero (neg_ne_zero.mpr (by decide)) (by decide)) =
      -1 from Units.ext (by simp)]; exact fin3QuadChar_neg_one

end FinFieldVerification

/-! ### 5. Concrete Local $3$-adic ($\mathbb{Q}_3(\sqrt{-1}) / \mathbb{Q}_3$) Verification -/

section Padic3Verification

private lemma padic3_valuation_neg (x : ℚ_[3]) : (-x).valuation = x.valuation := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hnorm : ((3 : ℕ) : ℝ) ^ (-(-x).valuation) = ((3 : ℕ) : ℝ) ^ (-x.valuation) := by
      rw [← Padic.norm_eq_zpow_neg_valuation (neg_ne_zero.mpr hx), norm_neg,
        Padic.norm_eq_zpow_neg_valuation hx]
    have hinj := (zpow_right_inj₀ (by norm_num : (0 : ℝ) < ((3 : ℕ) : ℝ))
      (by norm_num : ((3 : ℕ) : ℝ) ≠ 1)).mp hnorm
    omega

private lemma padic3_hilbertSymbol_eq_one_of_even_val {u v : ℚ_[3]ˣ}
    (hu : Even (u : ℚ_[3]).valuation) (hv : Even (v : ℚ_[3]).valuation) :
    TauCeti.hilbertSymbol u v = 1 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨k, hk⟩ := hu; obtain ⟨m, hm⟩ := hv
  obtain ⟨u₀, hu₀⟩ := Padic.exists_eq_zpow_valuation_mul u.ne_zero
  obtain ⟨v₀, hv₀⟩ := Padic.exists_eq_zpow_valuation_mul v.ne_zero
  have h30 : (3 : ℚ_[3]) ≠ 0 := by norm_num
  let π : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) h30
  let emb : ℤ_[3]ˣ → ℚ_[3]ˣ := fun w ↦
    Units.map (Subring.subtype (ValuativeRel.valuation ℚ_[3]).integer).toMonoidHom
      (Units.map (_root_.Padic.integerRingEquiv 3).symm.toRingHom.toMonoidHom w)
  have hfac : ∀ (w : ℚ_[3]ˣ) (w₀ : ℤ_[3]ˣ) (n : ℤ),
      (w : ℚ_[3]) = (3 : ℚ_[3]) ^ (w : ℚ_[3]).valuation * w₀ →
      (w : ℚ_[3]).valuation = n + n → w = emb w₀ * (π ^ n) ^ 2 := fun w w₀ n hw hn ↦
    Units.ext (by rw [hw, hn, zpow_add₀ h30]; simp [emb, π, sq]; ring)
  rw [hfac u u₀ k hu₀ hk, hfac v v₀ m hv₀ hm, TauCeti.hilbertSymbol_mul_sq_left,
    TauCeti.hilbertSymbol_mul_sq_right]
  exact TauCeti.hilbertSymbol_units_map_eq_one (_root_.Padic.isUnit_two_integerRing (by decide)) _ _

/-- `-1` is not a square in `ℚ_[3]`. -/
theorem not_isSquare_neg_one_padic3 : ¬ IsSquare (-1 : ℚ_[3]) := fun ⟨x, hx⟩ ↦ by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hx0 : x ≠ 0 := fun h0 ↦ by norm_num [h0] at hx
  let π3 : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
  have h1 : TauCeti.hilbertSymbol (-1 : ℚ_[3]ˣ) π3 = 1 := by
    rw [show (-1 : ℚ_[3]ˣ) = 1 * (Units.mk0 x hx0) ^ 2 from Units.ext (by simp [sq, hx]),
      TauCeti.hilbertSymbol_mul_sq_left, TauCeti.hilbertSymbol_one_left]
  have hcontra : (1 : ℤ) = -1 := congrArg Units.val (h1.symm.trans
    (_root_.Padic.hilbertSymbol_neg_one_eq_neg_one_of_mod_four_eq_three 3 rfl))
  norm_num at hcontra

/-- The unramified quadratic character `ω_{ℚ_3(√-1)/ℚ_3} : ℚ_[3]ˣ →* ℂˣ`, `a ↦ (-1)^v_3(a)`. -/
noncomputable def padic3QuadChar : ℚ_[3]ˣ →* ℂˣ where
  toFun a := (-1 : ℂˣ) ^ (a : ℚ_[3]).valuation
  map_one' := by have _ : Fact (Nat.Prime 3) := ⟨by decide⟩; simp [Padic.valuation_one]
  map_mul' a b := by
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [Units.val_mul, Padic.valuation_mul a.ne_zero b.ne_zero, zpow_add]

/-- Evaluation of `padic3QuadChar`. -/
theorem padic3QuadChar_apply (a : ℚ_[3]ˣ) :
    padic3QuadChar a = (-1 : ℂˣ) ^ (a : ℚ_[3]).valuation := by rfl

/-- Exact identification of `padic3QuadChar` with the local Hilbert symbol `(·, -1)_{ℚ_3}`. -/
theorem padic3QuadChar_eq_hilbertQuadChar :
    padic3QuadChar = hilbertQuadChar (padicTameWeilFactor 3)
      (isLocalWeilFactor_padicTame (p := 3) (by decide)).1 (-1) (neg_ne_zero.mpr one_ne_zero) := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let π3 : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
  have hv_neg1 : Even ((-1 : ℚ_[3]ˣ) : ℚ_[3]).valuation := by
    simp [padic3_valuation_neg, Padic.valuation_one]
  have hv_pi_inv : ((π3⁻¹ : ℚ_[3]ˣ) : ℚ_[3]).valuation = -1 := by
    have hmul := Padic.valuation_mul π3.ne_zero (π3⁻¹).ne_zero
    rw [show (π3 : ℚ_[3]) * (π3⁻¹ : ℚ_[3]ˣ) = 1 from π3.val_inv, Padic.valuation_one,
      show (π3 : ℚ_[3]).valuation = 1 from Padic.valuation_p] at hmul; omega
  ext a
  rw [padic3QuadChar_apply, hilbertQuadChar_apply, coe_hilbertSymbolUnit,
    Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one, Units.val_mk0]
  have hhs : (padicTameWeilFactor 3).hilbertSymbol (a : ℚ_[3]) (-1) =
      (((TauCeti.hilbertSymbol a (-1 : ℚ_[3]ˣ) : ℤˣ) : ℤ) : ℂ) := by
    change (@dite _ ((a : ℚ_[3]) = 0) (Classical.propDecidable _) (fun _ ↦ (1 : ℂ)) fun ha ↦
      @dite _ ((-1 : ℚ_[3]) = 0) (Classical.propDecidable _) (fun _ ↦ 1) fun hb ↦
        (((TauCeti.hilbertSymbol (Units.mk0 (a : ℚ_[3]) ha) (Units.mk0 (-1 : ℚ_[3]) hb) : ℤˣ) :
          ℤ) : ℂ)) = _
    simp only [a.ne_zero, neg_ne_zero.mpr one_ne_zero, ↓reduceDIte]
    simp [show Units.mk0 (a : ℚ_[3]) a.ne_zero = a from Units.ext rfl,
      show Units.mk0 (-1 : ℚ_[3]) (neg_ne_zero.mpr one_ne_zero) = (-1 : ℚ_[3]ˣ) from
        Units.ext rfl]
  rw [hhs]
  rcases Int.even_or_odd (a : ℚ_[3]).valuation with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [padic3_hilbertSymbol_eq_one_of_even_val ⟨k, hk⟩ hv_neg1, Units.val_one, Int.cast_one, hk,
      ← two_mul, zpow_mul]; norm_num
  · let a₀ : ℚ_[3]ˣ := a * π3⁻¹
    have ha₀_ev : Even (a₀ : ℚ_[3]).valuation := ⟨k, by
      rw [Units.val_mul, Padic.valuation_mul a.ne_zero (π3⁻¹).ne_zero, hv_pi_inv, hk]; omega⟩
    have hsymb : TauCeti.hilbertSymbol a (-1 : ℚ_[3]ˣ) = -1 := by
      rw [show a = a₀ * π3 by simp [a₀], TauCeti.hilbertSymbol_mul_left two_ne_zero,
        padic3_hilbertSymbol_eq_one_of_even_val ha₀_ev hv_neg1, one_mul,
        TauCeti.hilbertSymbol_comm]
      exact _root_.Padic.hilbertSymbol_neg_one_eq_neg_one_of_mod_four_eq_three 3 rfl
    rw [hsymb, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, hk,
      zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num

/-- `padic3QuadChar (-3) = -1`. -/
theorem padic3QuadChar_neg_three :
    padic3QuadChar (Units.mk0 (-3 : ℚ_[3]) (by norm_num)) = -1 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [padic3QuadChar_apply, Units.val_mk0, padic3_valuation_neg,
    show (3 : ℚ_[3]).valuation = 1 from Padic.valuation_p, zpow_one]

/-- Every nonzero element of `ℚ_[3](√-1)` has norm with even $3$-adic valuation. -/
theorem even_valuation_norm_padic3 {z : QuadraticAlgebra ℚ_[3] (-1) 0} (hz : z ≠ 0) :
    Even z.norm.valuation := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have _ : Fact (¬ IsSquare (-1 : ℚ_[3])) := ⟨not_isSquare_neg_one_padic3⟩
  have hnz : z.norm ≠ 0 := fun h0 ↦ hz <| by
    have hm : z * star z = 0 := by rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h0, map_zero]
    exact (mul_eq_zero.mp hm).elim id fun hs ↦ by simpa using congrArg star hs
  have h2 : padic3QuadChar (Units.mk0 z.norm hnz) = 1 := by
    rw [padic3QuadChar_eq_hilbertQuadChar]; apply Units.ext
    simpa [hilbertQuadChar_apply, coe_hilbertSymbolUnit] using
      (isLocalWeilFactor_padicTame (p := 3) (by decide)).1.2.2.2 (-1)
        (neg_ne_zero.mpr one_ne_zero) z hnz
  rcases Int.even_or_odd z.norm.valuation with hev | ⟨k, hk⟩
  · exact hev
  · have hpos : ((-1 : ℂ) ^ z.norm.valuation) = 1 := by
      simpa [padic3QuadChar_apply, Units.val_zpow_eq_zpow_val] using congrArg Units.val h2
    have hneg : ((-1 : ℂ) ^ z.norm.valuation) = -1 := by
      rw [hk, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
    have hcontra : (-1 : ℂ) = 1 := hneg.symm.trans hpos; norm_num at hcontra

/-- Explicit unramified splitting character `z ↦ (-1)^(v_3(N(z)) / 2)` on `ℚ_[3](√-1)ˣ`. -/
noncomputable def padic3SplittingChar : (QuadraticAlgebra ℚ_[3] (-1) 0)ˣ →* ℂˣ where
  toFun z := (-1 : ℂˣ) ^ (z.val.norm.valuation / 2)
  map_one' := by
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    simp [QuadraticAlgebra.norm_one, Padic.valuation_one]
  map_mul' z₁ z₂ := by
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have _ : Fact (¬ IsSquare (-1 : ℚ_[3])) := ⟨not_isSquare_neg_one_padic3⟩
    have hnz : ∀ w : (QuadraticAlgebra ℚ_[3] (-1) 0)ˣ, w.val.norm ≠ 0 := fun w h0 ↦ w.ne_zero <| by
      have hm : w.val * star w.val = 0 := by
        rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, h0, map_zero]
      exact (mul_eq_zero.mp hm).elim id fun hs ↦ by simpa using congrArg star hs
    obtain ⟨k₁, hk₁⟩ := even_valuation_norm_padic3 z₁.ne_zero
    obtain ⟨k₂, hk₂⟩ := even_valuation_norm_padic3 z₂.ne_zero
    change (-1 : ℂˣ) ^ ((z₁.val * z₂.val).norm.valuation / 2) =
      (-1 : ℂˣ) ^ (z₁.val.norm.valuation / 2) * (-1 : ℂˣ) ^ (z₂.val.norm.valuation / 2)
    rw [map_mul, Padic.valuation_mul (hnz z₁) (hnz z₂), hk₁, hk₂,
      show (k₁ + k₁ + (k₂ + k₂)) / 2 = k₁ + k₂ by omega,
      show (k₁ + k₁) / 2 = k₁ by omega, show (k₂ + k₂) / 2 = k₂ by omega, zpow_add]

/-- `padic3SplittingChar` restricts to `padic3QuadChar` on `ℚ_[3]ˣ`. -/
theorem isSplittingChar_padic3 : IsSplittingChar padic3QuadChar 1 padic3SplittingChar := fun a ↦ by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  change (-1 : ℂˣ) ^ ((algebraMap ℚ_[3] (QuadraticAlgebra ℚ_[3] (-1) 0) a).norm.valuation / 2) =
    ((-1 : ℂˣ) ^ (a : ℚ_[3]).valuation) ^ 1
  rw [QuadraticAlgebra.norm_algebraMap, sq, Padic.valuation_mul a.ne_zero a.ne_zero,
    show ((a : ℚ_[3]).valuation + (a : ℚ_[3]).valuation) / 2 = (a : ℚ_[3]).valuation by omega,
    pow_one]

/-- **$3$-adic `U(1) × U(1)` verification over `ℚ_3(√-1) / ℚ_3`** with nontrivial cocycle `-1`. -/
theorem kudlaSplit_padic3_u1_u1_mul :
    let _ : Fact (¬ IsSquare (-1 : ℚ_[3])) := ⟨not_isSquare_neg_one_padic3⟩
    let Ep₃ := QuadraticAlgebra ℚ_[3] (-1) 0
    let Qp₃ := quadraticStarExtensionQuadraticAlgebra ℚ_[3] (-1) (neg_ne_zero.mpr one_ne_zero)
    let h2 : (2 : ℚ_[3]) ≠ 0 := by norm_num
    let hW₁ := DoubledUnitary.matrixSesqForm (starRingEnd Ep₃) (1 : Matrix (Fin 1) (Fin 1) Ep₃)
    ∃ (hnd₁ : hW₁.Nondegenerate) (g₁ g₂ : hW₁.unitaryIsometrySubgroup),
      g₁ ≠ 1 ∧ g₂ ≠ 1 ∧ unitaryRaoCocycle Qp₃ h2 padic3QuadChar 1 hnd₁ g₁ g₂ = -1 ∧
      unitaryRaoCocycle Qp₃ h2 padic3QuadChar 1 hnd₁ g₁ g₂ ≠ 1 ∧
      kudlaSplitFactor Qp₃ padic3SplittingChar hnd₁ (g₁ * g₂) = kudlaSplitFactor Qp₃
        padic3SplittingChar hnd₁ g₁ * kudlaSplitFactor Qp₃ padic3SplittingChar hnd₁ g₂ *
          (unitaryRaoCocycle Qp₃ h2 padic3QuadChar 1 hnd₁ g₁ g₂)⁻¹ ∧
      kudlaSplittingHom Qp₃ h2 isSplittingChar_padic3 hnd₁ (g₁ * g₂) =
        kudlaSplittingHom Qp₃ h2 isSplittingChar_padic3 hnd₁ g₁ *
          kudlaSplittingHom Qp₃ h2 isSplittingChar_padic3 hnd₁ g₂ := by
  let _ : Fact (¬ IsSquare (-1 : ℚ_[3])) := ⟨not_isSquare_neg_one_padic3⟩
  refine exists_u1_kudla_nontrivial
    (quadraticStarExtensionQuadraticAlgebra ℚ_[3] (-1) (neg_ne_zero.mpr one_ne_zero))
    (by norm_num) padic3QuadChar padic3SplittingChar isSplittingChar_padic3
    (a := (3 : ℚ_[3])) (b := 1) (by norm_num) one_ne_zero ?_
  rw [show Units.mk0 (-(3 : ℚ_[3]) / 1) (div_ne_zero (neg_ne_zero.mpr (by norm_num)) one_ne_zero) =
      Units.mk0 (-3 : ℚ_[3]) (by norm_num) from Units.ext (by simp)]
  exact padic3QuadChar_neg_three

/-- **$3$-adic `U(2) × U(1)` verification over `ℚ_3(√-1) / ℚ_3`** with non-commuting elements and
nontrivial cocycle `-1`. -/
theorem kudlaSplit_padic3_u2_u1_mul :
    let _ : Fact (¬ IsSquare (-1 : ℚ_[3])) := ⟨not_isSquare_neg_one_padic3⟩
    let Ep₃ := QuadraticAlgebra ℚ_[3] (-1) 0
    let Qp₃ := quadraticStarExtensionQuadraticAlgebra ℚ_[3] (-1) (neg_ne_zero.mpr one_ne_zero)
    let h2 : (2 : ℚ_[3]) ≠ 0 := by norm_num
    let hW₂ := DoubledUnitary.matrixSesqForm (starRingEnd Ep₃) (1 : Matrix (Fin 2) (Fin 2) Ep₃)
    ∃ (hnd₂ : hW₂.Nondegenerate) (g₁ g₂ : hW₂.unitaryIsometrySubgroup),
      g₁ * g₂ ≠ g₂ * g₁ ∧ unitaryRaoCocycle Qp₃ h2 padic3QuadChar 1 hnd₂ g₁ g₂ = -1 ∧
      unitaryRaoCocycle Qp₃ h2 padic3QuadChar 1 hnd₂ g₁ g₂ ≠ 1 ∧
      kudlaSplitFactor Qp₃ padic3SplittingChar hnd₂ (g₁ * g₂) = kudlaSplitFactor Qp₃
        padic3SplittingChar hnd₂ g₁ * kudlaSplitFactor Qp₃ padic3SplittingChar hnd₂ g₂ *
          (unitaryRaoCocycle Qp₃ h2 padic3QuadChar 1 hnd₂ g₁ g₂)⁻¹ ∧
      kudlaSplittingHom Qp₃ h2 isSplittingChar_padic3 hnd₂ (g₁ * g₂) =
        kudlaSplittingHom Qp₃ h2 isSplittingChar_padic3 hnd₂ g₁ *
          kudlaSplittingHom Qp₃ h2 isSplittingChar_padic3 hnd₂ g₂ := by
  let _ : Fact (¬ IsSquare (-1 : ℚ_[3])) := ⟨not_isSquare_neg_one_padic3⟩
  refine exists_u2_kudla_nontrivial
    (quadraticStarExtensionQuadraticAlgebra ℚ_[3] (-1) (neg_ne_zero.mpr one_ne_zero))
    (by norm_num) padic3QuadChar padic3SplittingChar isSplittingChar_padic3
    (a := (3 : ℚ_[3])) (b := 1) (by norm_num) one_ne_zero ?_
  rw [show Units.mk0 (-(3 : ℚ_[3]) / 1) (div_ne_zero (neg_ne_zero.mpr (by norm_num)) one_ne_zero) =
      Units.mk0 (-3 : ℚ_[3]) (by norm_num) from Units.ext (by simp)]
  exact padic3QuadChar_neg_three

end Padic3Verification

end UnitaryDualPairWeil

end PaperLib
