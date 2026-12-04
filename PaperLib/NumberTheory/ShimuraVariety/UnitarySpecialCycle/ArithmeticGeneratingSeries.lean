/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity.KudlaDegreeSeries
public import PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArithmeticBhkryTheorem
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Dimension
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Bernoulli
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Dimension
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Dimension

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge.DeconvolvedHeightBound
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

/-!
# Arithmetic Special-Divisor Generating Series and Canonical Modular Decomposition on `Γ₀(D)`

Formalizes the Bruinier–Howard–Kudla–Rapoport–Yang (BHKRY, *Astérisque* **421**, Theorem A)
arithmetic special-divisor generating series `Ẑ(τ)` paired against a concrete CM zero-cycle `Y`
in the classical nebentypus modular-form space `M_k(Γ₀(D), χ)` (with quadratic nebentypus `χ_E^k`
for `E = ℚ(√(-D))`), and proves its canonical modular decomposition into a classical `GL₂`
incoherent Eisenstein derivative part plus a classical cuspidal part in `S_k(Γ₀(D), χ)`:

1. **Classical `M_k(Γ₀(D), χ_E^k)` and unified cusp–Eisenstein decomposition (`k ≥ 1`)**:
   Defines `quadNebentypus D hD k = (quadChar D hD ^ k)` and the unified classical Eisenstein
   subspace `eisensteinCharSubspace k hk χ ≤ M_k(Γ₀(D), χ)` for all `k ≥ 1`, proves `IsCompl`
   against `S_k(Γ₀(D), χ)` and unique splitting `f = E + S` (`a₀(S) = 0`), and constructs
   `quadWeightOneEisenstein D hD ∈ M₁(Γ₀(D), χ_E)` (`a₀ = -(1/2) B_{1, χ_E}`, `a_n = normRepCount`)
   and `quadOddWeightEisenstein D hD hk hodd ∈ M_k(Γ₀(D), χ_E)` (`k ≥ 3` odd).
2. **Nebentypus-`χ` arithmetic generating series on `Γ₀(D)`**:
   Reuses `BhkryDivisorBridge.NonHolomorphicBhkryForm`, `TauCeti.functionCharSpace`, and
   `ArithmeticBhkryTheorem.cmArithGenSeries`; bridges `cmArithGenSeries` to
   `BhkryKudlaIdentity.krArithGeneratingSeries`; defines `IsNebentypusBhkryForm` and
   `IsNebentypusBhkrySeries`; proves uniqueness, `M_k(Γ₀(D), χ)`-torsor shifts, and modular
   promotion `subToModFormCharSpace`.
3. **BHKRY Theorem A canonical decomposition (`Ẑ = E_inc + E_hol + S`) & Petersson/Hecke bounds**:
   Decomposes `cmArithGenSeries` uniquely into `E_tot = E_inc + E_hol` plus `S ∈ S_k(Γ₀(D), χ)`,
   proving `⟨Z(0), Y⟩_Ar = a₀(E_tot.holPart)`, `⟨Z(m), Y⟩_fin = a_m(E_tot.holPart) + a_m(S)`,
   horizontal Fourier extraction, `¬ MDiff`, uniform Petersson/Bessel/Hecke bounds, twisted Möbius
   deconvolution isolation, CM-cycle additivity, and Artin–Whaples principal-divisor invariance.

## Main definitions

* `quadNebentypus`, `eisensteinCharSubspace`, `quadCharIndex`, `quadWeightOneEisenstein`,
  `quadOddWeightEisenstein`, `IsNebentypusBhkryForm`, `IsNebentypusBhkrySeries`,
  `subToModFormCharSpace`.

## Main results

* `isCompl_eisensteinCharSubspace_cuspFormCharSpace`,
  `existsUnique_eisenstein_add_cusp_modFormCharSpace`, `quadWeightOneEisenstein_props`,
  `quadWeightOneEisenstein_coeff_zero`, `quadOddWeightEisenstein_props`,
  `cmArithGenSeries_eq_const_add_krArithGeneratingSeries`,
  `cmArithGenSeries_canonical_modular_decomposition`,
  `cmArithGenSeries_decomposed_mobius_isolation`,
  `cmArithGenSeries_modular_add_cycle_and_principal_invariance`,
  `nebentypus_generatingSeries_canonical_decomp`.

## References

* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125, Theorem A.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM **228**, Springer (2005),
  §§4.5–4.8, §5.2.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* R. E. Borcherds, *The Gross–Kohnen–Zagier theorem in higher dimensions*, Duke Math. J. **97**
  (1999), 219–233.

## Tags

BHKRY, Theorem A, arithmetic generating series, modular form, nebentypus, Eisenstein series,
cusp form, CM cycle, Arakelov height, unitary Shimura variety
-/

public noncomputable section

open CongruenceSubgroup Filter Finset Matrix Matrix.SpecialLinearGroup ModularForm
open TauCeti TauCeti.EisensteinSeries UpperHalfPlane
open PaperLib.NumberTheory.ShimuraVariety.ArakelovHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryDivisorBridge
open PaperLib.NumberTheory.ShimuraVariety.BhkryGreenHeight
open PaperLib.NumberTheory.ShimuraVariety.BhkryKudlaIdentity
open PaperLib.NumberTheory.ShimuraVariety.UnitaryShimura.QuadraticPrimeSplit
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArithmeticBhkryTheorem
open PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.CMCycleIntersection
open scoped ArithmeticFunction.Moebius BigOperators Manifold MatrixGroups ModularForm Real Topology

namespace PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArithmeticGeneratingSeries

/-! ### Section 1: Classical `M_k(Γ₀(D), χ_E^k)` and Unified Cusp–Eisenstein Decomposition -/

section ClassicalNebentypusDecomposition

/-- The alternating quadratic nebentypus `χ_E^k : (ZMod D)ˣ →* ℂˣ` for `E = ℚ(√(-D))`. -/
@[expose] def quadNebentypus (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (k : ℕ) :
    (ZMod D)ˣ →* ℂˣ :=
  ((_root_.UnitaryShimura.quadChar D hD) ^ k).toUnitHom

private lemma quadChar_sq_eq_one_aux (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    (_root_.UnitaryShimura.quadChar D hD) ^ 2 = 1 := by
  ext x; rw [sq, MulChar.mul_apply, ← sq, MulChar.one_apply x.isUnit]
  rcases quadChar_unit_eq_one_or_neg_one hD x with h1 | h1 <;> rw [h1] <;> norm_num

/-- In odd weight `k`, `quadNebentypus D hD k = (quadChar D hD).toUnitHom`. -/
theorem quadNebentypus_odd (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {k : ℕ} (hk : Odd k) :
    quadNebentypus D hD k = (_root_.UnitaryShimura.quadChar D hD).toUnitHom := by
  obtain ⟨m, rfl⟩ := hk
  unfold quadNebentypus; rw [pow_succ, pow_mul, quadChar_sq_eq_one_aux D hD, one_pow, one_mul]

/-- In even weight `k`, `quadNebentypus D hD k = 1`. -/
theorem quadNebentypus_even (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {k : ℕ}
    (hk : Even k) : quadNebentypus D hD k = 1 := by
  obtain ⟨m, rfl⟩ := hk
  unfold quadNebentypus; rw [← two_mul, pow_mul, quadChar_sq_eq_one_aux D hD, one_pow]
  ext u; simp

/-- Automatic weight-parity compatibility `(quadNebentypus D hD k (-1) : ℂ) = (-1)^k`. -/
theorem quadNebentypus_neg_one (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (k : ℕ) :
    (quadNebentypus D hD k (-1) : ℂ) = (-1 : ℂ) ^ (k : ℤ) := by
  rcases Nat.even_or_odd k with he | ho
  · rw [quadNebentypus_even D hD he, MonoidHom.one_apply, Units.val_one,
      (he.natCast (α := ℤ)).neg_one_zpow]
  · rw [quadNebentypus_odd D hD ho, (ho.natCast (R := ℤ)).neg_one_zpow]
    change _root_.UnitaryShimura.quadChar D hD ((-1 : (ZMod D)ˣ) : ZMod D) = -1
    rw [Units.val_neg, Units.val_one]; exact _root_.UnitaryShimura.quadChar_odd D hD

/-- In odd weight `k`, `quadNebentypus D hD k ≠ 1`. -/
theorem quadNebentypus_odd_ne_one (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {k : ℕ}
    (hk : Odd k) : quadNebentypus D hD k ≠ 1 := fun h1 ↦ by
  have hneg := quadNebentypus_neg_one D hD k
  rw [h1, MonoidHom.one_apply, Units.val_one, (hk.natCast (R := ℤ)).neg_one_zpow] at hneg
  norm_num at hneg

/-- Unified classical Eisenstein subspace `E_k(Γ₀(D), χ) ≤ M_k(Γ₀(D), χ)` for `k ≥ 1`. -/
@[expose] def eisensteinCharSubspace {D : ℕ} [NeZero D] :
    (k : ℕ) → 1 ≤ k → (χ : (ZMod D)ˣ →* ℂˣ) → Submodule ℂ (modFormCharSpace (k : ℤ) χ)
  | 0, hk, _ => absurd hk (by decide)
  | 1, _, χ => weightOneEisensteinSubspace χ
  | 2, _, χ => weightTwoEisensteinSubspace χ
  | k + 3, _, χ => eisensteinSubspace (k := k + 3) χ (by omega)

/-- In weight `1`, `eisensteinCharSubspace` equals `TauCeti.weightOneEisensteinSubspace`. -/
@[simp] theorem eisensteinCharSubspace_one {D : ℕ} [NeZero D] (χ : (ZMod D)ˣ →* ℂˣ) :
    eisensteinCharSubspace 1 le_rfl χ = weightOneEisensteinSubspace χ := rfl

/-- In weight `2`, `eisensteinCharSubspace` equals `TauCeti.weightTwoEisensteinSubspace`. -/
@[simp] theorem eisensteinCharSubspace_two {D : ℕ} [NeZero D] (χ : (ZMod D)ˣ →* ℂˣ) :
    eisensteinCharSubspace 2 (by decide) χ = weightTwoEisensteinSubspace χ := rfl

/-- In weight `k ≥ 3`, `eisensteinCharSubspace` equals `TauCeti.eisensteinSubspace`. -/
theorem eisensteinCharSubspace_of_three_le {D k : ℕ} [NeZero D] (hk : 3 ≤ k)
    (χ : (ZMod D)ˣ →* ℂˣ) :
    eisensteinCharSubspace k (by omega) χ = eisensteinSubspace χ (by omega) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- **Unified Classical Cusp–Eisenstein Complementarity**: for every level `D ≠ 0`, every weight
`k ≥ 1`, and every nebentypus `χ : (ZMod D)ˣ →* ℂˣ`, the classical Eisenstein subspace and the
cusp-form subspace `S_k(Γ₀(D), χ)` are complementary in `M_k(Γ₀(D), χ)`. -/
theorem isCompl_eisensteinCharSubspace_cuspFormCharSpace {D : ℕ} [NeZero D]
    (k : ℕ) (hk : 1 ≤ k) (χ : (ZMod D)ˣ →* ℂˣ) :
    IsCompl (eisensteinCharSubspace k hk χ)
      (LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ)) := by
  match k, hk with
  | 0, hk => exact absurd hk (by decide)
  | 1, _ => exact isCompl_weightOneEisensteinSubspace_range_cuspToModFormCharSpace χ
  | 2, _ => exact isCompl_weightTwoEisensteinSubspace_range_cuspToModFormCharSpace χ
  | k + 3, _ => exact isCompl_eisensteinSubspace_range_cuspToModFormCharSpace χ (by omega)

/-- **Canonical Unique Decomposition `M_k(Γ₀(D), χ) = E_k(Γ₀(D), χ) ⊕ S_k(Γ₀(D), χ)`**: every
`f ∈ M_k(Γ₀(D), χ)` (`k ≥ 1`) decomposes uniquely as `f = E + S` with `E ∈ E_k(Γ₀(D), χ)` and
`S ∈ S_k(Γ₀(D), χ)`. -/
theorem existsUnique_eisenstein_add_cusp_modFormCharSpace {D : ℕ} [NeZero D]
    {k : ℕ} (hk : 1 ≤ k) {χ : (ZMod D)ˣ →* ℂˣ} (f : modFormCharSpace (k : ℤ) χ) :
    ∃! p : eisensteinCharSubspace k hk χ × cuspFormCharSpace (k : ℤ) χ,
      f = (p.1 : modFormCharSpace (k : ℤ) χ) + cuspToModFormCharSpace (k : ℤ) χ p.2 := by
  have hc := isCompl_eisensteinCharSubspace_cuspFormCharSpace k hk χ
  obtain ⟨E, hE, s, hs, hEq⟩ :=
    Submodule.mem_sup.mp (hc.sup_eq_top.symm ▸ Submodule.mem_top : f ∈ _)
  obtain ⟨S, rfl⟩ := LinearMap.mem_range.mp hs
  refine ⟨(⟨E, hE⟩, S), hEq.symm, ?_⟩
  rintro ⟨⟨E', hE'⟩, S'⟩ hEq'
  have hdiff : E - E' = cuspToModFormCharSpace (k : ℤ) χ (S' - S) := by
    rw [map_sub]
    have h1 := hEq.trans hEq'
    exact eq_sub_of_add_eq (by
      calc E - E' + cuspToModFormCharSpace (k : ℤ) χ S
          = E + cuspToModFormCharSpace (k : ℤ) χ S - E' := by abel
        _ = E' + cuspToModFormCharSpace (k : ℤ) χ S' - E' := by rw [h1]
        _ = cuspToModFormCharSpace (k : ℤ) χ S' := by abel)
  have hbot : E - E' ∈ eisensteinCharSubspace k hk χ ⊓
      LinearMap.range (cuspToModFormCharSpace (k : ℤ) χ) :=
    ⟨Submodule.sub_mem _ hE hE', hdiff ▸ LinearMap.mem_range_self _ (S' - S)⟩
  rw [hc.inf_eq_bot, Submodule.mem_bot] at hbot
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp hbot).symm)
    (sub_eq_zero.mp (cuspToModFormCharSpace_injective (k : ℤ) χ (by rw [← hdiff, hbot, map_zero])))

/-- Exact `q`-expansion splitting for any `f = E + S` in `M_k(Γ₀(D), χ)` with `S ∈ S_k(Γ₀(D), χ)`:
`a₀(S) = 0`, `a₀(f) = a₀(E)`, and `a_m(f) = a_m(E) + a_m(S)` for every `m : ℕ`. -/
theorem qExpansion_coeff_modFormCharSpace_decomp {D : ℕ} {k : ℤ}
    {χ : (ZMod D)ˣ →* ℂˣ} (f E : modFormCharSpace k χ) (S : cuspFormCharSpace k χ)
    (hdecomp : f = E + cuspToModFormCharSpace k χ S) :
    (UpperHalfPlane.qExpansion 1 (S : CuspForm ((Gamma1 D).map (mapGL ℝ)) k)).coeff 0 = 0 ∧
      (UpperHalfPlane.qExpansion 1 (f : ModularForm ((Gamma1 D).map (mapGL ℝ)) k)).coeff 0 =
        (UpperHalfPlane.qExpansion 1 (E : ModularForm ((Gamma1 D).map (mapGL ℝ)) k)).coeff 0 ∧
      ∀ m : ℕ,
        (UpperHalfPlane.qExpansion 1 (f : ModularForm ((Gamma1 D).map (mapGL ℝ)) k)).coeff m =
          (UpperHalfPlane.qExpansion 1 (E : ModularForm ((Gamma1 D).map (mapGL ℝ)) k)).coeff m +
            (UpperHalfPlane.qExpansion 1
              (S : CuspForm ((Gamma1 D).map (mapGL ℝ)) k)).coeff m := by
  have h1 := one_mem_strictPeriods_Gamma1_map D
  have hS0 : (UpperHalfPlane.qExpansion 1
      (S : CuspForm ((Gamma1 D).map (mapGL ℝ)) k)).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero (S : CuspForm ((Gamma1 D).map (mapGL ℝ)) k) one_pos h1
  have hm : ∀ m : ℕ,
      (UpperHalfPlane.qExpansion 1 (f : ModularForm ((Gamma1 D).map (mapGL ℝ)) k)).coeff m =
        (UpperHalfPlane.qExpansion 1 (E : ModularForm ((Gamma1 D).map (mapGL ℝ)) k)).coeff m +
          (UpperHalfPlane.qExpansion 1 (S : CuspForm ((Gamma1 D).map (mapGL ℝ)) k)).coeff m := by
    have hcoe : (f : ModularForm ((Gamma1 D).map (mapGL ℝ)) k) =
        (E : ModularForm ((Gamma1 D).map (mapGL ℝ)) k) +
          ((S : CuspForm ((Gamma1 D).map (mapGL ℝ)) k) :
            ModularForm ((Gamma1 D).map (mapGL ℝ)) k) := by
      simpa only [Submodule.coe_add, coe_cuspToModFormCharSpace] using congrArg Subtype.val hdecomp
    intro m; rw [hcoe, FunLike.coe_add, ModularForm.qExpansion_add one_pos h1, map_add]; rfl
  exact ⟨hS0, by rw [hm 0, hS0, add_zero], hm⟩

/-- A nonzero modular form in `M_k(Γ₁(D))` uniquely determines its nebentypus character. -/
theorem eq_of_mem_modFormCharSpace_of_ne_zero {D : ℕ} {k : ℤ} {χ χ' : (ZMod D)ˣ →* ℂˣ}
    {f : ModularForm ((Gamma1 D).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ)
    (hf' : f ∈ modFormCharSpace k χ') (h0 : f ≠ 0) : χ = χ' :=
  MonoidHom.ext fun d ↦ Units.ext <| smul_left_injective ℂ h0 <|
    (diamondOp_apply_of_mem_modFormCharSpace k χ d hf).symm.trans
      (diamondOp_apply_of_mem_modFormCharSpace k χ' d hf')

/-- Canonical odd-weight Eisenstein character index `(1, quadChar D hD, 1)` at level `D` for an
imaginary quadratic fundamental discriminant `-D < 0`. -/
@[expose]
def quadCharIndex (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (k : ℕ) (hodd : Odd k) :
    CharIndex D k where
  u := 1
  v := D
  t := 1
  psi := 1
  phi := _root_.UnitaryShimura.quadChar D hD
  psi_primitive := DirichletCharacter.isPrimitive_one_level_one
  phi_primitive := _root_.UnitaryShimura.quadChar_isPrimitive D hD
  parity := by
    rw [show (-1 : ZMod 1) = 1 from Subsingleton.elim _ _, MulChar.map_one, one_mul,
      _root_.UnitaryShimura.quadChar_odd D hD, (hodd.natCast (R := ℤ)).neg_one_zpow]
  level_dvd := by simp

/-- The induced nebentypus of `quadCharIndex D hD k hodd` equals `quadNebentypus D hD k`. -/
theorem nebentypus_quadCharIndex (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (k : ℕ)
    (hodd : Odd k) :
    (quadCharIndex D hD k hodd).nebentypus = quadNebentypus D hD k := by
  rw [CharIndex.nebentypus_def, quadNebentypus_odd D hD hodd]
  refine congrArg MulChar.toUnitHom ?_
  change DirichletCharacter.changeLevel (one_dvd D) (1 : DirichletCharacter ℂ 1) *
      DirichletCharacter.changeLevel (dvd_refl D) (_root_.UnitaryShimura.quadChar D hD) =
    _root_.UnitaryShimura.quadChar D hD
  rw [DirichletCharacter.changeLevel_one, one_mul, DirichletCharacter.changeLevel_self]

/-- The classical weight-`1` quadratic Eisenstein series `E₁^{1, χ_E} ∈ M₁(Γ₀(D), χ_E)` attached
to `E = ℚ(√(-D))`, normalized so that `a_n(E₁^{1, χ_E}) = r_E(n) = normRepCount D hD n` for
all `n ≥ 1`. -/
def quadWeightOneEisenstein (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    modFormCharSpace (N := D) 1 (quadNebentypus D hD 1) :=
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  (quadCharIndex D hD 1 odd_one).weightOneInCharSpace (nebentypus_quadCharIndex D hD 1 odd_one)

/-- **Exact `q`-Expansion, Non-Vanishing, and Non-Cuspidality of `quadWeightOneEisenstein`**:
1. `quadWeightOneEisenstein D hD ∈ E₁(Γ₀(D), χ_E)`;
2. it is nonzero and does NOT lie in `S₁(Γ₀(D), χ_E)`;
3. for every `n ≥ 1`, its `n`-th Fourier coefficient equals `(normRepCount D hD n : ℂ)`. -/
theorem quadWeightOneEisenstein_props (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    quadWeightOneEisenstein D hD ∈ eisensteinCharSubspace 1 le_rfl (quadNebentypus D hD 1) ∧
      (quadWeightOneEisenstein D hD : ModularForm ((Gamma1 D).map (mapGL ℝ)) 1) ≠ 0 ∧
      quadWeightOneEisenstein D hD ∉
        LinearMap.range (cuspToModFormCharSpace 1 (quadNebentypus D hD 1)) ∧
      ∀ n ≥ 1,
        (UpperHalfPlane.qExpansion 1
          (quadWeightOneEisenstein D hD : ModularForm ((Gamma1 D).map (mapGL ℝ)) 1)).coeff n =
          (normRepCount D hD n : ℂ) := by
  intro _instNZ
  have hcoe : (quadWeightOneEisenstein D hD : ModularForm ((Gamma1 D).map (mapGL ℝ)) 1) =
      (quadCharIndex D hD 1 odd_one).weightOneForm :=
    CharIndex.coe_weightOneInCharSpace _ (nebentypus_quadCharIndex D hD 1 odd_one)
  have hmem : quadWeightOneEisenstein D hD ∈
      eisensteinCharSubspace 1 le_rfl (quadNebentypus D hD 1) :=
    mem_weightOneEisensteinSubspace _ _ (nebentypus_quadCharIndex D hD 1 odd_one)
  have hne : (quadWeightOneEisenstein D hD : ModularForm ((Gamma1 D).map (mapGL ℝ)) 1) ≠ 0 :=
    hcoe ▸ (quadCharIndex D hD 1 odd_one).weightOneForm_ne_zero
  refine ⟨hmem, hne, fun hcusp ↦ ?_, fun n hn ↦ ?_⟩
  · have hbot : quadWeightOneEisenstein D hD ∈
        eisensteinCharSubspace 1 le_rfl (quadNebentypus D hD 1) ⊓
          LinearMap.range (cuspToModFormCharSpace ((1 : ℕ) : ℤ) (quadNebentypus D hD 1)) :=
      ⟨hmem, hcusp⟩
    rw [(isCompl_eisensteinCharSubspace_cuspFormCharSpace 1 le_rfl
      (quadNebentypus D hD 1)).inf_eq_bot, Submodule.mem_bot] at hbot
    exact hne (congrArg Subtype.val hbot)
  · rw [hcoe, (quadCharIndex D hD 1 odd_one).qExpansion_weightOneForm_coeff (Nat.ne_of_gt hn)]
    simp only [quadCharIndex, one_dvd, ↓reduceIte, Nat.div_one,
      DirichletCharacter.twistedDivisorSum_apply, normRepCount_def D hD n, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [DirichletCharacter.modOne_eq_one', one_mul, pow_zero, mul_one]
    exact quadChar_eq_ofReal_re hD d

/-- **Exact Bernoulli Constant Term of `quadWeightOneEisenstein D hD`**:
`a₀(E₁^{1, χ_E}) = -(1 / 2) * B_{1, χ_E}`, where `B_{1, χ_E}` is the first generalized Bernoulli
number of `quadChar D hD`. -/
theorem quadWeightOneEisenstein_coeff_zero (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    (UpperHalfPlane.qExpansion 1
      (quadWeightOneEisenstein D hD : ModularForm ((Gamma1 D).map (mapGL ℝ)) 1)).coeff 0 =
      -(1 / 2 : ℂ) * (_root_.UnitaryShimura.quadChar D hD).generalizedBernoulli 1 := by
  intro _instNZ
  have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have hDnot1 : D ≠ 1 := fun h1 ↦
    _root_.UnitaryShimura.quadChar_ne_one D hD ((_root_.UnitaryShimura.quadChar D hD).level_one' h1)
  have hprim := _root_.UnitaryShimura.quadChar_isPrimitive D hD
  have hinv : (_root_.UnitaryShimura.quadChar D hD)⁻¹ = _root_.UnitaryShimura.quadChar D hD :=
    inv_eq_of_mul_eq_one_right (by simpa [sq] using quadChar_sq_eq_one_aux D hD)
  have hgauss : gaussSum (_root_.UnitaryShimura.quadChar D hD)⁻¹ ZMod.stdAddChar ≠ 0 := by
    rw [hinv, _root_.UnitaryShimura.quadChar_gaussSum D hD]
    exact mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos D))).ne')
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpar : (1 : DirichletCharacter ℂ 1) (-1) *
      (_root_.UnitaryShimura.quadChar D hD) (-1) = -1 := by
    rw [show (-1 : ZMod 1) = 1 from Subsingleton.elim _ _, MulChar.map_one, one_mul]
    exact _root_.UnitaryShimura.quadChar_odd D hD
  have hcoe : (quadWeightOneEisenstein D hD : ModularForm ((Gamma1 D).map (mapGL ℝ)) 1) =
      normalizedCharE1MFRaise (N := D) (1 : DirichletCharacter ℂ 1)
        (_root_.UnitaryShimura.quadChar D hD) 1 (by simp) := by
    rw [quadWeightOneEisenstein, CharIndex.coe_weightOneInCharSpace, CharIndex.weightOneForm_def]
    rfl
  rw [hcoe, normalizedCharE1MFRaise_eq_smul, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map D),
    PowerSeries.coeff_smul, smul_eq_mul,
    qExpansion_charE1MFRaise_coeff_zero (N := D) (1 : DirichletCharacter ℂ 1)
      (_root_.UnitaryShimura.quadChar D hD) (by simp) hpar hprim]
  simp only [hDnot1, ↓reduceIte, zero_add]
  field_simp [hDne, hgauss, hpi, Complex.I_ne_zero]

/-- Higher odd-weight (`k ≥ 3` odd) classical quadratic Eisenstein series
`E_k^{1, χ_E} ∈ M_k(Γ₀(D), χ_E)` attached to `E = ℚ(√(-D))`. -/
def quadOddWeightEisenstein (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {k : ℕ}
    (hk : 3 ≤ k) (hodd : Odd k) :
    modFormCharSpace (N := D) (k : ℤ) (quadNebentypus D hD k) :=
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  (quadCharIndex D hD k hodd).inCharSpace (by omega) (nebentypus_quadCharIndex D hD k hodd)

/-- Non-vanishing, Eisenstein membership, non-cuspidality, and exact `q`-expansion of
`quadOddWeightEisenstein D hD hk hodd` for odd `k ≥ 3`. -/
theorem quadOddWeightEisenstein_props (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) {k : ℕ}
    (hk : 3 ≤ k) (hodd : Odd k) :
    let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
    quadOddWeightEisenstein D hD hk hodd ∈
        eisensteinCharSubspace k (by omega) (quadNebentypus D hD k) ∧
      (quadOddWeightEisenstein D hD hk hodd :
        ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ)) ≠ 0 ∧
      quadOddWeightEisenstein D hD hk hodd ∉
        LinearMap.range (cuspToModFormCharSpace (k : ℤ) (quadNebentypus D hD k)) ∧
      ∀ n ≥ 1,
        (UpperHalfPlane.qExpansion 1 (quadOddWeightEisenstein D hD hk hodd :
          ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ))).coeff n =
          ∑ d ∈ n.divisors, _root_.UnitaryShimura.quadChar D hD (d : ZMod D) *
            (d : ℂ) ^ (k - 1) := by
  intro _instNZ
  have hcoe : (quadOddWeightEisenstein D hD hk hodd :
      ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ)) =
      (quadCharIndex D hD k hodd).form (by omega) :=
    CharIndex.coe_inCharSpace _ (by omega) (nebentypus_quadCharIndex D hD k hodd)
  have hmem : quadOddWeightEisenstein D hD hk hodd ∈
      eisensteinCharSubspace k (by omega) (quadNebentypus D hD k) := by
    rw [eisensteinCharSubspace_of_three_le hk]
    exact mem_eisensteinSubspace _ (by omega) _ (nebentypus_quadCharIndex D hD k hodd)
  have hne : (quadOddWeightEisenstein D hD hk hodd :
      ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ)) ≠ 0 :=
    hcoe ▸ (quadCharIndex D hD k hodd).form_ne_zero (by omega)
  refine ⟨hmem, hne, fun hcusp ↦ ?_, fun n hn ↦ ?_⟩
  · have hbot : quadOddWeightEisenstein D hD hk hodd ∈
        eisensteinCharSubspace k (by omega) (quadNebentypus D hD k) ⊓
          LinearMap.range (cuspToModFormCharSpace (k : ℤ) (quadNebentypus D hD k)) := ⟨hmem, hcusp⟩
    rw [(isCompl_eisensteinCharSubspace_cuspFormCharSpace k (by omega)
      (quadNebentypus D hD k)).inf_eq_bot, Submodule.mem_bot] at hbot
    exact hne (congrArg Subtype.val hbot)
  · rw [hcoe, (quadCharIndex D hD k hodd).qExpansion_form_coeff (by omega) (Nat.ne_of_gt hn)]
    simp only [quadCharIndex, one_dvd, ↓reduceIte, Nat.div_one,
      DirichletCharacter.twistedDivisorSum_apply]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [DirichletCharacter.modOne_eq_one', one_mul]

end ClassicalNebentypusDecomposition

/-! ### Section 2: Level-`D` Nebentypus-`χ` Arithmetic Generating Series on `Γ₀(D)` -/

section NebentypusBhkrySeries

private lemma qSeriesHol_analytic_ags {a : ℕ → ℂ} {C : ℝ} {r : ℕ}
    (ha : ∀ m ≥ 1, ‖a m‖ ≤ C * (m : ℝ) ^ r) :
    (∀ τ : ℍ, Summable (fun m : ℕ ↦ a m * Function.Periodic.qParam 1 τ ^ m)) ∧
      Function.Periodic (qSeriesHol a ∘ UpperHalfPlane.ofComplex) 1 ∧
      MDiff (qSeriesHol a) ∧
      UpperHalfPlane.IsBoundedAtImInfty (qSeriesHol a) ∧
      ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 (qSeriesHol a)).coeff m = a m := by
  have hO : a =O[atTop] (fun n : ℕ ↦ ((n : ℝ) ^ r)) :=
    Asymptotics.isBigO_iff.mpr ⟨max C 0, eventually_atTop.mpr ⟨1, fun m hm ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (ha m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩⟩
  have hsumm : ∀ τ : ℍ, Summable (fun m : ℕ ↦ a m * Function.Periodic.qParam 1 τ ^ m) := fun τ ↦
    ((summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp 0 r one_pos hO).summable
      τ.2).congr fun m ↦ by
        simp [iteratedDerivWithin_zero, Function.Periodic.qParam, smul_eq_mul]
  have hsum : ∀ τ : ℍ,
      HasSum (fun m : ℕ ↦ a m • Function.Periodic.qParam 1 τ ^ m) (qSeriesHol a τ) := fun τ ↦ by
    change HasSum _ (∑' m : ℕ, a m * Function.Periodic.qParam 1 τ ^ m)
    simpa only [smul_eq_mul] using (hsumm τ).hasSum
  have hper : Function.Periodic (qSeriesHol a ∘ UpperHalfPlane.ofComplex) 1 := fun z ↦ by
    change qSeriesHol a (ofComplex (z + 1)) = qSeriesHol a (ofComplex z)
    by_cases hz : 0 < z.im
    · rw [ofComplex_apply_of_im_pos hz,
        ofComplex_apply_of_im_pos (show 0 < (z + 1).im by simpa using hz)]
      exact tsum_congr fun m ↦ by
        rw [show Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z by
          simp [Function.Periodic.qParam, mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]]
    · rw [ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos (show (z + 1).im ≤ 0 by simpa using not_lt.mp hz)]
  have hmd : MDiff (qSeriesHol a) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine ((summableLocallyUniformlyOn_iteratedDerivWithin_smul_cexp 0 r one_pos
      hO).differentiableOn isOpen_upperHalfPlaneSet fun m _ _ ↦ by
        rw [show (a m • iteratedDerivWithin 0 (fun s ↦
          Complex.exp (2 * Real.pi * Complex.I * s / (1 : ℝ)) ^ m) upperHalfPlaneSet) =
          fun w : ℂ ↦ a m * Complex.exp (2 * Real.pi * Complex.I * w) ^ m from
          funext fun w ↦ by simp [iteratedDerivWithin_zero, smul_eq_mul]]
        fun_prop).congr fun z hz ↦ ?_
    rw [Function.comp_apply, ofComplex_apply_of_im_pos hz]
    exact tsum_congr fun m ↦ by
      simp [iteratedDerivWithin_zero, Function.Periodic.qParam, smul_eq_mul]
  have hbdd := isBoundedAtImInfty_of_hasSum_qExpansion one_pos hsum
  have han := analyticAt_cuspFunction_zero one_pos hper hmd hbdd
  have h1 := (hasFPowerSeriesOnBall_cuspFunction one_pos han hsum).hasFPowerSeriesAt
  have h2 := (hasFPowerSeriesOnBall_cuspFunction one_pos han
    (hasSum_qExpansion one_pos hper hmd hbdd)).hasFPowerSeriesAt
  exact ⟨hsumm, hper, hmd, hbdd, fun m ↦ by
    simpa [FormalMultilinearSeries.coeff_ofScalars] using
      congrArg (fun p ↦ FormalMultilinearSeries.coeff p m) (h2.eq_formalMultilinearSeries h1)⟩

/-- **Bridge Between `cmArithGenSeries` and `krArithGeneratingSeries`**: whenever the finite
CM-cycle intersections `⟨Z(m), Y⟩_fin` match `krFiniteDegree localMult m` for all `m ≥ 1` under
polynomial growth, `cmArithGenSeries P Z Y archCoeff τ` splits identically into the constant
Arakelov pairing `⟨Z(0), Y⟩_Ar` plus `krArithGeneratingSeries localMult archCoeff τ`. -/
theorem cmArithGenSeries_eq_const_add_krArithGeneratingSeries
    {D_div G_gr : Type*} [AddCommGroup D_div] [AddCommGroup G_gr]
    (P : ArakelovPairing D_div G_gr) (Z : ℕ → ArithmeticDivisor D_div G_gr)
    (Y : ArithmeticDivisor D_div G_gr) (localMult : ℕ → ℕ → ℝ) (archCoeff : ℕ → ℝ)
    {C : ℝ} {r : ℕ}
    (hpoly : ∀ m ≥ 1, |krFiniteDegree localMult m| ≤ C * (m : ℝ) ^ r)
    (hmatch : ∀ m ≥ 1, cmCycleFinPairing P Z Y m = krFiniteDegree localMult m) (τ : ℍ) :
    cmArithGenSeries P Z Y archCoeff τ =
      (cmCycleArithPairing P Z Y 0 : ℂ) + krArithGeneratingSeries localMult archCoeff τ := by
  have ha_kr : ∀ m ≥ 1, ‖(krFiniteDegree localMult m : ℂ)‖ ≤ C * (m : ℝ) ^ r := fun m hm ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hpoly m hm
  have ha_cm : ∀ m ≥ 1,
      ‖if m = 0 then (cmCycleArithPairing P Z Y 0 : ℂ) else (cmCycleFinPairing P Z Y m : ℂ)‖ ≤
        C * (m : ℝ) ^ r := fun m hm ↦ by
    simp only [Nat.ne_of_gt hm, ↓reduceIte, hmatch m hm]; exact ha_kr m hm
  have hhol : cmHolGenSeries P Z Y τ =
      (cmCycleArithPairing P Z Y 0 : ℂ) + krHolGeneratingSeries localMult τ := by
    rw [cmHolGenSeries_eq_tsum]
    change (∑' m : ℕ, _) = (cmCycleArithPairing P Z Y 0 : ℂ) + ∑' m : ℕ, _
    rw [((qSeriesHol_analytic_ags ha_cm).1 τ).tsum_eq_zero_add,
      ((qSeriesHol_analytic_ags ha_kr).1 τ).tsum_eq_zero_add]
    simp only [↓reduceIte, pow_zero, mul_one, krFiniteDegree_zero, Complex.ofReal_zero, zero_add]
    congr 1
    exact tsum_congr fun m ↦ by
      simp only [Nat.succ_ne_zero, ↓reduceIte, hmatch (m + 1) (Nat.succ_pos m)]
  rw [cmArithGenSeries_eq_add, hhol]
  change (cmCycleArithPairing P Z Y 0 : ℂ) + krHolGeneratingSeries localMult τ + _ =
    (cmCycleArithPairing P Z Y 0 : ℂ) + (krHolGeneratingSeries localMult τ + _)
  ring

/-- A `NonHolomorphicBhkryForm` on `Γ₁(D)` has classical `Γ₀(D)` nebentypus `χ` iff its underlying
modular function lies in `TauCeti.functionCharSpace k χ`. -/
@[expose]
def IsNebentypusBhkryForm (D : ℕ) (k : ℤ) (χ : (ZMod D)ˣ →* ℂˣ)
    (Φ : NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) k 1) : Prop :=
  (Φ.toSlashInvariantForm : ℍ → ℂ) ∈ functionCharSpace k χ

/-- **Fixed-Archimedean-Fiber `Γ₀(D)` Nebentypus-`χ` BHKRY Generating-Series Modularity**:
upgrades `BhkryDivisorBridge.IsNonHolomorphicBhkryGeneratingSeries` from `Γ₁(D)` to the classical
nebentypus character space `(Γ₀(D), χ)` via `TauCeti.functionCharSpace`. -/
@[expose]
def IsNebentypusBhkrySeries (D : ℕ) (k : ℤ) (χ : (ZMod D)ˣ →* ℂˣ)
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH]
    (A : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)) (Z : ℕ → CH) : Prop :=
  ∀ ℓ : CH →ₗ[ℂ] ℂ, ∃ Φ : NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) k 1,
    IsNebentypusBhkryForm D k χ Φ ∧ Φ.archPart = A ℓ ∧
      ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 Φ.holPart).coeff m = ℓ (Z m)

/-- Forgetting the `Γ₀(D)` nebentypus recovers `IsNonHolomorphicBhkryGeneratingSeries` on `Γ₁(D)`.
-/
theorem IsNebentypusBhkrySeries.toGamma1 {D : ℕ} {k : ℤ} {χ : (ZMod D)ˣ →* ℂˣ}
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH]
    {A : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z : ℕ → CH}
    (hZ : IsNebentypusBhkrySeries D k χ A Z) :
    IsNonHolomorphicBhkryGeneratingSeries ((Gamma1 D).map (mapGL ℝ)) k 1 A Z := fun ℓ ↦ by
  obtain ⟨Φ, _, harch, hcoeff⟩ := hZ ℓ; exact ⟨Φ, harch, hcoeff⟩

/-- Uniqueness of the nebentypus-`χ` `NonHolomorphicBhkryForm` realizing `ℓ ∘ Z` in fixed
archimedean fiber `A`. -/
theorem existsUnique_nebentypusBhkryForm {D : ℕ} {k : ℤ} {χ : (ZMod D)ˣ →* ℂˣ}
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH]
    {A : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z : ℕ → CH}
    (hZ : IsNebentypusBhkrySeries D k χ A Z) (ℓ : CH →ₗ[ℂ] ℂ) :
    ∃! Φ : NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) k 1,
      IsNebentypusBhkryForm D k χ Φ ∧ Φ.archPart = A ℓ ∧
        ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 Φ.holPart).coeff m = ℓ (Z m) := by
  obtain ⟨Φ, hneb, harch, hcoeff⟩ := hZ ℓ
  refine ⟨Φ, ⟨hneb, harch, hcoeff⟩, fun Ψ ⟨_, harchΨ, hcoeffΨ⟩ ↦ ?_⟩
  exact (existsUnique_nonHolomorphicBhkryForm_of_fixed_arch one_pos hZ.toGamma1 ℓ).unique
    ⟨harchΨ, hcoeffΨ⟩ ⟨harch, hcoeff⟩

/-- Embedding a classical modular form `f ∈ M_k(Γ₀(D), χ)` as a `NonHolomorphicBhkryForm` with
`archPart = 0` preserves `IsNebentypusBhkryForm D k χ`. -/
theorem isNebentypusBhkryForm_ofModFormCharSpace {D : ℕ} {k : ℤ} {χ : (ZMod D)ˣ →* ℂˣ}
    (f : modFormCharSpace k χ) :
    IsNebentypusBhkryForm D k χ
      (NonHolomorphicBhkryForm.ofModularForm one_pos (one_mem_strictPeriods_Gamma1_map D)
        (f : ModularForm ((Gamma1 D).map (mapGL ℝ)) k)) :=
  (coe_mem_functionCharSpace_iff k χ (f : ModularForm ((Gamma1 D).map (mapGL ℝ)) k)).mpr f.2

/-- Adding a classical modular form `f ∈ M_k(Γ₀(D), χ)` to a nebentypus-`χ`
`NonHolomorphicBhkryForm` preserves `IsNebentypusBhkryForm D k χ` and `archPart` while shifting
`holPart` by `+ f`. -/
theorem isNebentypusBhkryForm_addModFormCharSpace {D : ℕ} {k : ℤ} {χ : (ZMod D)ˣ →* ℂˣ}
    (Φ : NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) k 1)
    (hΦ : IsNebentypusBhkryForm D k χ Φ) (f : modFormCharSpace k χ) :
    IsNebentypusBhkryForm D k χ
      (Φ.addModularForm one_pos (one_mem_strictPeriods_Gamma1_map D)
        (f : ModularForm ((Gamma1 D).map (mapGL ℝ)) k)) :=
  (functionCharSpace k χ).add_mem hΦ ((coe_mem_functionCharSpace_iff k χ _).mpr f.2)

/-- Adding a nebentypus-`χ` `NonHolomorphicBhkryForm` to another preserves `IsNebentypusBhkryForm`.
-/
theorem isNebentypusBhkryForm_add {D : ℕ} {k : ℤ} {χ : (ZMod D)ˣ →* ℂˣ}
    {Φ₁ Φ₂ : NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) k 1}
    (h₁ : IsNebentypusBhkryForm D k χ Φ₁) (h₂ : IsNebentypusBhkryForm D k χ Φ₂) :
    IsNebentypusBhkryForm D k χ (Φ₁.add Φ₂) :=
  (functionCharSpace k χ).add_mem h₁ h₂

/-- Scalar multiplication preserves `IsNebentypusBhkryForm`. -/
theorem isNebentypusBhkryForm_smul {D : ℕ} {k : ℤ} {χ : (ZMod D)ˣ →* ℂˣ}
    (c : ℂ) {Φ : NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) k 1}
    (hΦ : IsNebentypusBhkryForm D k χ Φ) :
    IsNebentypusBhkryForm D k χ (Φ.smul c) :=
  (functionCharSpace k χ).smul_mem c hΦ

/-- **Exact Level-`D` Nebentypus Modular Promotion**: for two `NonHolomorphicBhkryForm`s `Φ₁, Φ₂`
of nebentypus `χ` on `Γ₀(D)` with identical archimedean Green tail `Φ₁.archPart = Φ₂.archPart`
whose holomorphic difference `Φ₁.holPart - Φ₂.holPart` is bounded at every cusp of `Γ₁(D)`, the
difference `Φ₁ - Φ₂` promotes canonically to a classical modular form in
`TauCeti.modFormCharSpace k χ = M_k(Γ₀(D), χ)`. -/
def subToModFormCharSpace {D : ℕ} {k : ℤ} {χ : (ZMod D)ˣ →* ℂˣ}
    (Φ₁ Φ₂ : NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) k 1)
    (h₁ : IsNebentypusBhkryForm D k χ Φ₁) (h₂ : IsNebentypusBhkryForm D k χ Φ₂)
    (harch : Φ₁.archPart = Φ₂.archPart)
    (hcusps : ∀ {c : OnePoint ℝ}, IsCusp c ((Gamma1 D).map (mapGL ℝ)) →
      c.IsBoundedAt (Φ₁.holPart - Φ₂.holPart) k) :
    modFormCharSpace k χ := by
  have hfun : ((Φ₁.toSlashInvariantForm - Φ₂.toSlashInvariantForm :
      SlashInvariantForm ((Gamma1 D).map (mapGL ℝ)) k) : ℍ → ℂ) = Φ₁.holPart - Φ₂.holPart := by
    ext τ
    change Φ₁.toSlashInvariantForm τ - Φ₂.toSlashInvariantForm τ = Φ₁.holPart τ - Φ₂.holPart τ
    rw [Φ₁.decomp τ, Φ₂.decomp τ, congrFun harch τ]; ring
  let M : ModularForm ((Gamma1 D).map (mapGL ℝ)) k :=
    { toSlashInvariantForm := Φ₁.toSlashInvariantForm - Φ₂.toSlashInvariantForm
      holo' := hfun.symm ▸ Φ₁.holPart_mdiff.sub Φ₂.holPart_mdiff
      bdd_at_cusps' := fun {c} hc ↦ by
        change c.IsBoundedAt ((Φ₁.toSlashInvariantForm - Φ₂.toSlashInvariantForm :
          SlashInvariantForm ((Gamma1 D).map (mapGL ℝ)) k) : ℍ → ℂ) k
        exact hfun.symm ▸ hcusps hc }
  exact ⟨M, (coe_mem_functionCharSpace_iff k χ M).mp ((functionCharSpace k χ).sub_mem h₁ h₂)⟩

/-- Underlying function and `q`-expansion coefficients of `subToModFormCharSpace`. -/
theorem subToModFormCharSpace_coe_and_coeff {D : ℕ} {k : ℤ} {χ : (ZMod D)ˣ →* ℂˣ}
    (Φ₁ Φ₂ : NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) k 1)
    (h₁ : IsNebentypusBhkryForm D k χ Φ₁) (h₂ : IsNebentypusBhkryForm D k χ Φ₂)
    (harch : Φ₁.archPart = Φ₂.archPart)
    (hcusps : ∀ {c : OnePoint ℝ}, IsCusp c ((Gamma1 D).map (mapGL ℝ)) →
      c.IsBoundedAt (Φ₁.holPart - Φ₂.holPart) k) :
    ((subToModFormCharSpace Φ₁ Φ₂ h₁ h₂ harch hcusps :
        ModularForm ((Gamma1 D).map (mapGL ℝ)) k) : ℍ → ℂ) = Φ₁.holPart - Φ₂.holPart ∧
      ((subToModFormCharSpace Φ₁ Φ₂ h₁ h₂ harch hcusps :
        ModularForm ((Gamma1 D).map (mapGL ℝ)) k) : ℍ → ℂ) =
        (Φ₁.toSlashInvariantForm : ℍ → ℂ) - Φ₂.toSlashInvariantForm ∧
      ∀ m : ℕ,
        (UpperHalfPlane.qExpansion 1 (subToModFormCharSpace Φ₁ Φ₂ h₁ h₂ harch hcusps :
          ModularForm ((Gamma1 D).map (mapGL ℝ)) k)).coeff m =
          (UpperHalfPlane.qExpansion 1 Φ₁.holPart).coeff m -
            (UpperHalfPlane.qExpansion 1 Φ₂.holPart).coeff m := by
  have htot : ((subToModFormCharSpace Φ₁ Φ₂ h₁ h₂ harch hcusps :
      ModularForm ((Gamma1 D).map (mapGL ℝ)) k) : ℍ → ℂ) =
      (Φ₁.toSlashInvariantForm : ℍ → ℂ) - Φ₂.toSlashInvariantForm := rfl
  have hhol : ((subToModFormCharSpace Φ₁ Φ₂ h₁ h₂ harch hcusps :
      ModularForm ((Gamma1 D).map (mapGL ℝ)) k) : ℍ → ℂ) = Φ₁.holPart - Φ₂.holPart := by
    ext τ
    change Φ₁.toSlashInvariantForm τ - Φ₂.toSlashInvariantForm τ = Φ₁.holPart τ - Φ₂.holPart τ
    rw [Φ₁.decomp τ, Φ₂.decomp τ, congrFun harch τ]; ring
  refine ⟨hhol, htot, fun m ↦ ?_⟩
  rw [hhol, UpperHalfPlane.qExpansion_sub
    ((UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos Φ₁.holPart_periodic
      Φ₁.holPart_mdiff Φ₁.holPart_bdd).analyticAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)))
    ((UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos Φ₂.holPart_periodic
      Φ₂.holPart_mdiff Φ₂.holPart_bdd).analyticAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))), map_sub]

end NebentypusBhkrySeries

/-! ### Section 3: BHKRY Theorem A Canonical Modular Decomposition & Petersson/Hecke Control -/

section CanonicalModularDecomposition

private lemma cuspForm_petersson_bessel_hecke_ags {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℕ}
    [Γ.IsArithmetic] {h : ℝ} {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ (k : ℤ)]
    (S : F) (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    ∃ B_pet C_cusp : ℝ, 0 ≤ B_pet ∧ 0 ≤ C_cusp ∧
      (∀ τ : ℍ, ‖UpperHalfPlane.petersson (k : ℤ) S S τ‖ ≤ B_pet) ∧
      (∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, ‖(UpperHalfPlane.qExpansion h S).coeff m‖ ^ 2 ≤
        C_cusp * (M : ℝ) ^ k) ∧
      (∀ m ≥ 1, ‖(UpperHalfPlane.qExpansion h S).coeff m‖ ≤
        Real.sqrt C_cusp * (m : ℝ) ^ ((k : ℝ) / 2)) := by
  obtain ⟨B₀, hB₀⟩ := CuspFormClass.petersson_bounded_left (k : ℤ) Γ S S
  obtain ⟨C₀, hC₀⟩ :=
    CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods S hh hΓ
  set C_cusp : ℝ := max C₀ 0 * (2 : ℝ) ^ k
  have hC_nn : 0 ≤ C_cusp := by positivity
  have hbessel : ∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M, ‖(qExpansion h S).coeff m‖ ^ 2 ≤
      C_cusp * (M : ℝ) ^ k := fun M ↦ by
    rcases eq_or_ne M 0 with rfl | hM0
    · simp only [Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.sum_empty]; positivity
    · have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hM0)
      exact (((Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)) fun _ _ _ ↦ sq_nonneg _).trans
        ((hC₀ (M + 1)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (show ((M + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) by push_cast; linarith) k)
          (le_max_right _ _))).trans_eq (by dsimp [C_cusp]; ring)
  refine ⟨max B₀ 0, C_cusp, le_max_right _ _, hC_nn, fun τ ↦ (hB₀ τ).trans (le_max_left _ _),
    hbessel, fun m hm ↦ (abs_le_of_sq_le_sq' ?_ (by positivity)).2⟩
  rw [mul_pow, Real.sq_sqrt hC_nn, ← Real.rpow_mul_natCast (Nat.cast_pos.mpr hm).le,
    show (k : ℝ) / 2 * (2 : ℕ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
  exact (Finset.single_le_sum (f := fun n ↦ ‖(qExpansion h S).coeff n‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩)).trans (hbessel m)

private lemma cmHolGenSeries_analytic_pkg {D_div G_gr : Type*}
    [AddCommGroup D_div] [AddCommGroup G_gr]
    (P : ArakelovPairing D_div G_gr) (Z : ℕ → ArithmeticDivisor D_div G_gr)
    (Y : ArithmeticDivisor D_div G_gr) {C : ℝ} {r : ℕ}
    (hfin : ∀ m ≥ 1, |cmCycleFinPairing P Z Y m| ≤ C * (m : ℝ) ^ r) :
    Function.Periodic (cmHolGenSeries P Z Y ∘ UpperHalfPlane.ofComplex) 1 ∧
      MDiff (cmHolGenSeries P Z Y) ∧
      UpperHalfPlane.IsBoundedAtImInfty (cmHolGenSeries P Z Y) ∧
      (UpperHalfPlane.qExpansion 1 (cmHolGenSeries P Z Y)).coeff 0 =
        (cmCycleArithPairing P Z Y 0 : ℂ) ∧
      (∀ m ≥ 1, (UpperHalfPlane.qExpansion 1 (cmHolGenSeries P Z Y)).coeff m =
        (cmCycleFinPairing P Z Y m : ℂ)) := by
  let a : ℕ → ℂ := fun m ↦
    if m = 0 then (cmCycleArithPairing P Z Y 0 : ℂ) else (cmCycleFinPairing P Z Y m : ℂ)
  have hpkg := qSeriesHol_analytic_ags (a := a) (C := C) (r := r) fun m hm ↦ by
    simp only [a, Nat.ne_of_gt hm, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]; exact hfin m hm
  rw [show cmHolGenSeries P Z Y = qSeriesHol a from funext (cmHolGenSeries_eq_tsum P Z Y)]
  exact ⟨hpkg.2.1, hpkg.2.2.1, hpkg.2.2.2.1, by simpa only [a, ↓reduceIte] using hpkg.2.2.2.2 0,
    fun m hm ↦ by simpa only [a, Nat.ne_of_gt hm, ↓reduceIte] using hpkg.2.2.2.2 m⟩

private lemma cmArithGenSeries_to_bhkry_parts {D : ℕ} {k : ℤ}
    {D_div G_gr : Type*} [AddCommGroup D_div] [AddCommGroup G_gr]
    (P : ArakelovPairing D_div G_gr) (Z : ℕ → ArithmeticDivisor D_div G_gr)
    (Y : ArithmeticDivisor D_div G_gr) (archCoeff : ℕ → ℝ) {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (hfin : ∀ m ≥ 1, |cmCycleFinPairing P Z Y m| ≤ C₁ * (m : ℝ) ^ r₁)
    (harch : ∀ m ≥ 1, |archCoeff m| ≤ C₂ * (m : ℝ) ^ r₂)
    (Φ : NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) k 1)
    (hΦ_eq : (Φ.toSlashInvariantForm : ℍ → ℂ) = cmArithGenSeries P Z Y archCoeff) :
    Φ.holPart = cmHolGenSeries P Z Y ∧
      Φ.archPart = kudlaGreenFourierSeries (fun m ↦ (archCoeff m : ℂ)) := by
  have hhol := cmHolGenSeries_analytic_pkg P Z Y hfin
  have harchC : ∀ m ≥ 1, ‖(archCoeff m : ℂ)‖ ≤ C₂ * (m : ℝ) ^ r₂ := fun m hm ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact harch m hm
  let Ψ : NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) k 1 :=
    ⟨Φ.toSlashInvariantForm, Φ.continuous_toFun, cmHolGenSeries P Z Y,
      kudlaGreenFourierSeries (fun m ↦ (archCoeff m : ℂ)),
      fun τ ↦ by rw [congrFun hΦ_eq τ, cmArithGenSeries_eq_add],
      hhol.1, hhol.2.1, hhol.2.2.1, isZeroAtImInfty_kudlaGreenFourierSeries harchC,
      fun m hm ↦ tendsto_horizFourierCoeff_kudlaGreenFourierSeries_zero harchC hm⟩
  exact NonHolomorphicBhkryForm.holPart_and_archPart_eq_of_toFun_eq one_pos
    (show (Φ.toSlashInvariantForm : ℍ → ℂ) = Ψ.toSlashInvariantForm from rfl)

private lemma nebentypus_bhkry_unique_decomp {D : ℕ} [NeZero D] {k : ℕ} (hk : 1 ≤ k)
    {χ : (ZMod D)ˣ →* ℂˣ}
    (Φ E_inc : NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ) 1)
    (hΦ_neb : IsNebentypusBhkryForm D (k : ℤ) χ Φ)
    (hE_neb : IsNebentypusBhkryForm D (k : ℤ) χ E_inc)
    (harch : Φ.archPart = E_inc.archPart)
    (hcusps : ∀ {c : OnePoint ℝ}, IsCusp c ((Gamma1 D).map (mapGL ℝ)) →
      c.IsBoundedAt (Φ.holPart - E_inc.holPart) (k : ℤ)) :
    ∃! p : eisensteinCharSubspace k hk χ × cuspFormCharSpace (k : ℤ) χ,
      let E_tot := E_inc.addModularForm one_pos (one_mem_strictPeriods_Gamma1_map D)
        ((p.1 : modFormCharSpace (k : ℤ) χ) : ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ))
      let S_cf : CuspForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ) := p.2
      IsNebentypusBhkryForm D (k : ℤ) χ E_tot ∧
        (∀ τ : ℍ, Φ.toSlashInvariantForm τ = E_tot.toSlashInvariantForm τ + S_cf τ) ∧
        Φ.holPart = E_tot.holPart + (S_cf : ℍ → ℂ) ∧
        (UpperHalfPlane.qExpansion 1 S_cf).coeff 0 = 0 ∧
        ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 Φ.holPart).coeff m =
          (UpperHalfPlane.qExpansion 1 E_tot.holPart).coeff m +
            (UpperHalfPlane.qExpansion 1 S_cf).coeff m := by
  have h1 := one_mem_strictPeriods_Gamma1_map D
  let diffMF := subToModFormCharSpace Φ E_inc hΦ_neb hE_neb harch hcusps
  have hdiff_coe := subToModFormCharSpace_coe_and_coeff Φ E_inc hΦ_neb hE_neb harch hcusps
  obtain ⟨⟨E_hol, S_char⟩, hdecomp, huniq⟩ :=
    existsUnique_eisenstein_add_cusp_modFormCharSpace hk diffMF
  refine ⟨(E_hol, S_char), ?_, ?_⟩
  · dsimp only
    let E_tot := E_inc.addModularForm one_pos h1
      ((E_hol : modFormCharSpace (k : ℤ) χ) : ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ))
    let S_cf : CuspForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ) := S_char
    have hdiff_fun : ∀ τ : ℍ,
        (diffMF : ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ)) τ =
          ((E_hol : modFormCharSpace (k : ℤ) χ) :
            ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ)) τ + S_cf τ := fun τ ↦ by
      have hc := congrArg (fun g : modFormCharSpace (k : ℤ) χ ↦
        (g : ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ)) τ) hdecomp
      simp only [Submodule.coe_add, coe_cuspToModFormCharSpace, add_apply] at hc; exact hc
    have htot : ∀ τ : ℍ, Φ.toSlashInvariantForm τ = E_tot.toSlashInvariantForm τ + S_cf τ :=
      fun τ ↦ by
        have h1τ := (hdiff_fun τ).symm.trans (congrFun hdiff_coe.2.1 τ)
        simp only [Pi.sub_apply] at h1τ
        change _ = (E_inc.toSlashInvariantForm τ + ((E_hol : modFormCharSpace (k : ℤ) χ) :
          ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ)) τ) + S_cf τ
        linear_combination -h1τ
    have hhol : Φ.holPart = E_tot.holPart + (S_cf : ℍ → ℂ) := by
      ext τ; have h1τ := (hdiff_fun τ).symm.trans (congrFun hdiff_coe.1 τ)
      simp only [Pi.sub_apply] at h1τ
      change Φ.holPart τ = (E_inc.holPart τ + ((E_hol : modFormCharSpace (k : ℤ) χ) :
        ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ)) τ) + S_cf τ
      linear_combination -h1τ
    have hq : ∀ m : ℕ, (UpperHalfPlane.qExpansion 1 Φ.holPart).coeff m =
        (UpperHalfPlane.qExpansion 1 E_tot.holPart).coeff m +
          (UpperHalfPlane.qExpansion 1 S_cf).coeff m := fun m ↦ by
      rw [hhol, UpperHalfPlane.qExpansion_add
        ((UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos E_tot.holPart_periodic
          E_tot.holPart_mdiff E_tot.holPart_bdd).analyticAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)))
        (ModularFormClass.analyticAt_cuspFunction_zero S_cf one_pos h1), map_add]
    exact ⟨isNebentypusBhkryForm_addModFormCharSpace E_inc hE_neb
      (E_hol : modFormCharSpace (k : ℤ) χ), htot, hhol,
      CuspFormClass.qExpansion_coeff_zero S_cf one_pos h1, hq⟩
  · rintro ⟨E', S'⟩ ⟨_, htot', _⟩
    refine huniq (E', S') (Subtype.ext (ModularForm.ext fun τ ↦ ?_))
    have h1τ := congrFun hdiff_coe.2.1 τ; simp only [Pi.sub_apply] at h1τ
    have h3τ := htot' τ
    change Φ.toSlashInvariantForm τ = (E_inc.toSlashInvariantForm τ +
      ((E' : modFormCharSpace (k : ℤ) χ) : ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ)) τ) +
      (S' : CuspForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ)) τ at h3τ
    simp only [Submodule.coe_add, coe_cuspToModFormCharSpace, add_apply]
    change (diffMF : ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ)) τ =
      ((E' : modFormCharSpace (k : ℤ) χ) : ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ)) τ +
      (S' : CuspForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ)) τ
    linear_combination h1τ + h3τ

/-- **BHKRY Theorem A Canonical Modular Decomposition on `M_k(Γ₀(D), χ)`**:
decomposes any nebentypus-`χ` (`k ≥ 1`) realization `Φ` of `cmArithGenSeries P Z Y archCoeff`
against an incoherent Eisenstein reference `E_inc` matching `kudlaGreenFourierSeries archCoeff`
(with cusp-bounded holomorphic difference) uniquely into `E_tot = E_inc + E_hol`
(`E_hol ∈ E_k(Γ₀(D), χ)`) plus `S ∈ S_k(Γ₀(D), χ)`, certifying `⟨Z(0), Y⟩_Ar = a₀(E_tot.holPart)`,
`⟨Z(m), Y⟩_fin = a_m(E_tot.holPart) + a_m(S)`, horizontal Fourier limits, `¬ MDiff`, and uniform
Petersson, Bessel `L²`, and Hecke coefficient bounds on `S`. -/
theorem cmArithGenSeries_canonical_modular_decomposition
    {D : ℕ} [NeZero D] {k : ℕ} (hk : 1 ≤ k) {χ : (ZMod D)ˣ →* ℂˣ}
    {D_div G_gr : Type*} [AddCommGroup D_div] [AddCommGroup G_gr]
    (P : ArakelovPairing D_div G_gr) (Z : ℕ → ArithmeticDivisor D_div G_gr)
    (Y : ArithmeticDivisor D_div G_gr) (archCoeff : ℕ → ℝ)
    {C₁ C₂ : ℝ} {r₁ r₂ : ℕ}
    (hfin : ∀ m ≥ 1, |cmCycleFinPairing P Z Y m| ≤ C₁ * (m : ℝ) ^ r₁)
    (harch : ∀ m ≥ 1, |archCoeff m| ≤ C₂ * (m : ℝ) ^ r₂)
    (Φ E_inc : NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ) 1)
    (hΦ_eq : (Φ.toSlashInvariantForm : ℍ → ℂ) = cmArithGenSeries P Z Y archCoeff)
    (hΦ_neb : IsNebentypusBhkryForm D (k : ℤ) χ Φ)
    (hE_neb : IsNebentypusBhkryForm D (k : ℤ) χ E_inc)
    (hE_arch : E_inc.archPart = kudlaGreenFourierSeries (fun m ↦ (archCoeff m : ℂ)))
    (hcusps : ∀ {c : OnePoint ℝ}, IsCusp c ((Gamma1 D).map (mapGL ℝ)) →
      c.IsBoundedAt (cmHolGenSeries P Z Y - E_inc.holPart) (k : ℤ)) :
    ∃! p : eisensteinCharSubspace k hk χ × cuspFormCharSpace (k : ℤ) χ,
      let E_tot := E_inc.addModularForm one_pos (one_mem_strictPeriods_Gamma1_map D)
        ((p.1 : modFormCharSpace (k : ℤ) χ) : ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ))
      let S_cf : CuspForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ) := p.2
      IsNebentypusBhkryForm D (k : ℤ) χ E_tot ∧
        E_tot.archPart = kudlaGreenFourierSeries (fun m ↦ (archCoeff m : ℂ)) ∧
        (∀ τ : ℍ, cmArithGenSeries P Z Y archCoeff τ = E_tot.toSlashInvariantForm τ + S_cf τ) ∧
        cmHolGenSeries P Z Y = E_tot.holPart + (S_cf : ℍ → ℂ) ∧
        (UpperHalfPlane.qExpansion 1 S_cf).coeff 0 = 0 ∧
        (cmCycleArithPairing P Z Y 0 : ℂ) = (UpperHalfPlane.qExpansion 1 E_tot.holPart).coeff 0 ∧
        (∀ m ≥ 1, (cmCycleFinPairing P Z Y m : ℂ) =
          (UpperHalfPlane.qExpansion 1 E_tot.holPart).coeff m +
            (UpperHalfPlane.qExpansion 1 S_cf).coeff m) ∧
        Tendsto (cmArithGenSeries P Z Y archCoeff) UpperHalfPlane.atImInfty
          (𝓝 ((UpperHalfPlane.qExpansion 1 E_tot.holPart).coeff 0)) ∧
        (∀ m ≥ 1, ∀ y > 0,
          horizFourierCoeff 1 (cmArithGenSeries P Z Y archCoeff) m y =
            (UpperHalfPlane.qExpansion 1 E_tot.holPart).coeff m +
              (UpperHalfPlane.qExpansion 1 S_cf).coeff m +
              (archCoeff m : ℂ) * ((Real.exp (2 * Real.pi * (m : ℝ) * y) *
                expIntegralOne (4 * Real.pi * (m : ℝ) * y) : ℝ) : ℂ)) ∧
        (∀ m ≥ 1, Tendsto
          (fun y : ℝ ↦ horizFourierCoeff 1 (cmArithGenSeries P Z Y archCoeff) m y)
          atTop (𝓝 ((UpperHalfPlane.qExpansion 1 E_tot.holPart).coeff m +
            (UpperHalfPlane.qExpansion 1 S_cf).coeff m))) ∧
        ((∃ m ≥ 1, archCoeff m ≠ 0) → ¬ MDiff (cmArithGenSeries P Z Y archCoeff)) ∧
        ∃ B_pet C_cusp : ℝ, 0 ≤ B_pet ∧ 0 ≤ C_cusp ∧
          (∀ τ : ℍ, ‖UpperHalfPlane.petersson (k : ℤ) (S_cf : ℍ → ℂ) (S_cf : ℍ → ℂ) τ‖ ≤ B_pet) ∧
          (∀ M : ℕ, ∑ m ∈ Finset.Icc 1 M,
            ‖(cmCycleFinPairing P Z Y m : ℂ) -
              (UpperHalfPlane.qExpansion 1 E_tot.holPart).coeff m‖ ^ 2 ≤ C_cusp * (M : ℝ) ^ k) ∧
          (∀ m ≥ 1, ‖(cmCycleFinPairing P Z Y m : ℂ) -
            (UpperHalfPlane.qExpansion 1 E_tot.holPart).coeff m‖ ≤
              Real.sqrt C_cusp * (m : ℝ) ^ ((k : ℝ) / 2)) := by
  have h1 := one_mem_strictPeriods_Gamma1_map D
  have hhol_pkg := cmHolGenSeries_analytic_pkg P Z Y hfin
  have harchC : ∀ m ≥ 1, ‖(archCoeff m : ℂ)‖ ≤ C₂ * (m : ℝ) ^ r₂ := fun m hm ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact harch m hm
  obtain ⟨hΦ_hol, hΦ_arch⟩ := cmArithGenSeries_to_bhkry_parts P Z Y archCoeff hfin harch Φ hΦ_eq
  obtain ⟨⟨E_hol, S_char⟩, ⟨hE_neb', htot', hhol', hS0, hq'⟩, huniq⟩ :=
    nebentypus_bhkry_unique_decomp hk Φ E_inc hΦ_neb hE_neb (hΦ_arch.trans hE_arch.symm)
      (fun hc ↦ hΦ_hol.symm ▸ hcusps hc)
  refine ⟨(E_hol, S_char), ?_, ?_⟩
  · dsimp only
    let E_tot := E_inc.addModularForm one_pos h1
      ((E_hol : modFormCharSpace (k : ℤ) χ) : ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ))
    let S_cf : CuspForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ) := S_char
    have hc0 : (cmCycleArithPairing P Z Y 0 : ℂ) =
        (UpperHalfPlane.qExpansion 1 E_tot.holPart).coeff 0 := by
      rw [← hhol_pkg.2.2.2.1, ← hΦ_hol, hq' 0, hS0, add_zero]
    have hcm : ∀ m ≥ 1, (cmCycleFinPairing P Z Y m : ℂ) =
        (UpperHalfPlane.qExpansion 1 E_tot.holPart).coeff m +
          (UpperHalfPlane.qExpansion 1 S_cf).coeff m := fun m hm ↦ by
      rw [← hhol_pkg.2.2.2.2 m hm, ← hΦ_hol, hq' m]
    obtain ⟨B_pet, C_cusp, hB0, hC0, hpet, hbessel, hhecke⟩ :=
      cuspForm_petersson_bessel_hecke_ags S_cf one_pos h1
    refine ⟨hE_neb', hE_arch, fun τ ↦ (congrFun hΦ_eq τ).symm.trans (htot' τ),
      hΦ_hol.symm.trans hhol', hS0, hc0, hcm,
      by have ht := tendsto_atImInfty_add_kudlaGreenFourierSeries hhol_pkg.1 hhol_pkg.2.1
           hhol_pkg.2.2.1 harchC; rwa [hhol_pkg.2.2.2.1, hc0] at ht,
      fun m hm y hy ↦ by
        have h := horizFourierCoeff_add_kudlaGreenFourierSeries hhol_pkg.1 hhol_pkg.2.1
          hhol_pkg.2.2.1 harchC hm hy; rwa [hhol_pkg.2.2.2.2 m hm, hcm m hm] at h,
      fun m hm ↦ by
        have h := tendsto_horizFourierCoeff_add_kudlaGreenFourierSeries hhol_pkg.1 hhol_pkg.2.1
          hhol_pkg.2.2.1 harchC hm; rwa [hhol_pkg.2.2.2.2 m hm, hcm m hm] at h,
      fun ⟨m, hm, hne⟩ ↦ not_mdiff_add_kudlaGreenFourierSeries hhol_pkg.2.1 harchC
        ⟨m, hm, Complex.ofReal_ne_zero.mpr hne⟩,
      B_pet, C_cusp, hB0, hC0, hpet,
      fun M ↦ (Finset.sum_congr rfl fun m hm' ↦ by
        rw [hcm m (Finset.mem_Icc.mp hm').1, add_sub_cancel_left]).trans_le (hbessel M),
      fun m hm ↦ by rw [hcm m hm, add_sub_cancel_left]; exact hhecke m hm⟩
  · rintro ⟨E', S'⟩ ⟨hE'n, _, htot', hhol', hS'0, _, _, _⟩
    refine huniq (E', S') ⟨hE'n, fun τ ↦ (congrFun hΦ_eq τ).trans (htot' τ), hΦ_hol.trans hhol',
      hS'0, fun m ↦ ?_⟩
    let E_tot' := E_inc.addModularForm one_pos h1
      ((E' : modFormCharSpace (k : ℤ) χ) : ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ))
    let S_cf' : CuspForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ) := S'
    rw [hΦ_hol.trans hhol', UpperHalfPlane.qExpansion_add
      ((UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos E_tot'.holPart_periodic
        E_tot'.holPart_mdiff E_tot'.holPart_bdd).analyticAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)))
      (ModularFormClass.analyticAt_cuspFunction_zero S_cf' one_pos h1), map_add]

/-- **Decomposed Möbius Isolation and Petersson `L²` Control on `Γ₀(D)`**: whenever the total
Eisenstein part `E_tot` of `cmArithGenSeries P Z Y archCoeff` has positive Fourier coefficients
`eisensteinLogDerivSeriesCoeff ψ c₀ c₁ r`, twisted Möbius deconvolution isolates
`m^r (c₀ + c₁ Λ(m)) + mobiusCycleDeconv ψ a_S m` with explicit Petersson `L²` remainder bound
for any weight sequence `w : ℕ → ℂ` and `1 ≤ M`. -/
theorem cmArithGenSeries_decomposed_mobius_isolation
    {D : ℕ} [NeZero D] {k : ℕ} {χ : (ZMod D)ˣ →* ℂˣ}
    {D_div G_gr : Type*} [AddCommGroup D_div] [AddCommGroup G_gr]
    (P : ArakelovPairing D_div G_gr) (Z : ℕ → ArithmeticDivisor D_div G_gr)
    (Y : ArithmeticDivisor D_div G_gr) (E_tot : NonHolomorphicBhkryForm
      ((Gamma1 D).map (mapGL ℝ)) (k : ℤ) 1)
    (S : cuspFormCharSpace (k : ℤ) χ)
    (hsplit : ∀ m ≥ 1, (cmCycleFinPairing P Z Y m : ℂ) =
      (UpperHalfPlane.qExpansion 1 E_tot.holPart).coeff m +
        (UpperHalfPlane.qExpansion 1
          (S : CuspForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ))).coeff m)
    (ψ : ℕ →* ℂ) (c₀ c₁ : ℂ) (r : ℕ)
    (hE : ∀ m ≥ 1, (UpperHalfPlane.qExpansion 1 E_tot.holPart).coeff m =
      eisensteinLogDerivSeriesCoeff ψ c₀ c₁ r m) :
    (∀ m ≥ 1, mobiusCycleDeconv ψ (fun n ↦ (cmCycleFinPairing P Z Y n : ℂ)) m =
      (m : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt m : ℂ)) +
        mobiusCycleDeconv ψ (fun n ↦ (UpperHalfPlane.qExpansion 1
          (S : CuspForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ))).coeff n) m) ∧
      ∃ B_pet : ℝ, 0 ≤ B_pet ∧
        ∀ (w : ℕ → ℂ) {M : ℕ}, 1 ≤ M →
          ‖∑ m ∈ Finset.Icc 1 M, w m *
            (mobiusCycleDeconv ψ (fun n ↦ (cmCycleFinPairing P Z Y n : ℂ)) m -
              (m : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt m : ℂ)))‖ ^ 2 ≤
            Real.exp 2 * B_pet * (2 * Real.pi * (M : ℝ)) ^ k *
              ∑ n ∈ Finset.Icc 1 M, ‖dualMobiusWeight ψ w M n‖ ^ 2 := by
  have h1 := one_mem_strictPeriods_Gamma1_map D
  let S_cf : CuspForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ) := S
  have hdeconv : ∀ m ≥ 1, mobiusCycleDeconv ψ (fun n ↦ (cmCycleFinPairing P Z Y n : ℂ)) m =
      (m : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt m : ℂ)) +
        mobiusCycleDeconv ψ (fun n ↦ (UpperHalfPlane.qExpansion 1 S_cf).coeff n) m := by
    intro m hm
    have hcongr : ∀ n ≥ 1, (cmCycleFinPairing P Z Y n : ℂ) =
        (eisensteinLogDerivSeriesCoeff ψ c₀ c₁ r +
          fun j ↦ (UpperHalfPlane.qExpansion 1 S_cf).coeff j) n := fun n hn ↦ by
      rw [Pi.add_apply, hsplit n hn, hE n hn]
    rw [mobiusCycleDeconv_congr_pos ψ hcongr m, mobiusCycleDeconv_add,
      mobiusCycleDeconv_eisensteinLogDerivSeriesCoeff ψ c₀ c₁ r hm]
  obtain ⟨B_pet, _, hB0, _, hpet, _, _⟩ := cuspForm_petersson_bessel_hecke_ags S_cf one_pos h1
  refine ⟨hdeconv, B_pet, hB0, fun w {M} hM ↦ ?_⟩
  have hrew : ∑ m ∈ Finset.Icc 1 M, w m *
      (mobiusCycleDeconv ψ (fun n ↦ (cmCycleFinPairing P Z Y n : ℂ)) m -
        (m : ℂ) ^ r * (c₀ + c₁ * (ArithmeticFunction.vonMangoldt m : ℂ))) =
      deconvLinearFunctional w
        (mobiusCycleDeconv ψ (fun n ↦ (UpperHalfPlane.qExpansion 1 S_cf).coeff n)) M :=
    Finset.sum_congr rfl fun m hm ↦ by rw [hdeconv m (Finset.mem_Icc.mp hm).1, add_sub_cancel_left]
  rw [hrew]
  have hsub0 : (S_cf : ℍ → ℂ) - (fun _ : ℍ ↦ (0 : ℂ)) = (S_cf : ℍ → ℂ) := by ext τ; simp
  have hsub := norm_sq_deconvLinearFunctional_sub_le_petersson ψ w one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex S_cf h1) (ModularFormClass.holo S_cf)
    (have _ : Fact (IsCusp OnePoint.infty ((Gamma1 D).map (mapGL ℝ))) :=
      ⟨((Gamma1 D).map (mapGL ℝ)).isCusp_of_mem_strictPeriods one_pos h1⟩
     ModularFormClass.bdd_at_infty S_cf)
    (fun _ ↦ rfl) mdifferentiable_const (Asymptotics.isBigO_zero _ _) k
    (fun τ ↦ by rw [hsub0]; exact hpet τ) hM
  have h0_eq : deconvLinearFunctional w (mobiusCycleDeconv ψ fun n ↦
      (UpperHalfPlane.qExpansion 1 (fun _ : ℍ ↦ (0 : ℂ))).coeff n) M = 0 := by
    have hq0 : UpperHalfPlane.qExpansion 1 (fun _ : ℍ ↦ (0 : ℂ)) = 0 :=
      UpperHalfPlane.qExpansion_zero 1
    rw [deconvLinearFunctional_eq_dual_sum, hq0]; simp
  rw [h0_eq, sub_zero, div_one] at hsub; exact hsub

/-- **CM-Cycle Additivity and Artin–Whaples Principal-Divisor Invariance of the Decomposed
Generating Series**:
1. Summing two CM cycles `Y₁ + Y₂` adds both the total Eisenstein parts and the cuspidal parts
   in `S_k(Γ₀(D), χ)`.
2. Shifting `Z` by a principal arithmetic divisor `prinD` satisfying the Artin–Whaples product
   formula (with vanishing finite intersection against `Y`) leaves `cmArithGenSeries` and its
   canonical `(E_tot, S)` decomposition completely invariant. -/
theorem cmArithGenSeries_modular_add_cycle_and_principal_invariance
    {D : ℕ} {k : ℤ} {χ : (ZMod D)ˣ →* ℂˣ}
    {D_div G_gr V_fin V_arch : Type*} [AddCommGroup D_div] [AddCommGroup G_gr]
    (P : ArakelovPairing D_div G_gr) (Z : ℕ → ArithmeticDivisor D_div G_gr)
    (Y₁ Y₂ prinD : ArithmeticDivisor D_div G_gr) (arch₁ arch₂ : ℕ → ℝ)
    {C₁ C₂ C₃ C₄ : ℝ} {r₁ r₂ r₃ r₄ : ℕ}
    (hfin₁ : ∀ m ≥ 1, |cmCycleFinPairing P Z Y₁ m| ≤ C₁ * (m : ℝ) ^ r₁)
    (hfin₂ : ∀ m ≥ 1, |cmCycleFinPairing P Z Y₂ m| ≤ C₂ * (m : ℝ) ^ r₂)
    (harch₁ : ∀ m ≥ 1, |arch₁ m| ≤ C₃ * (m : ℝ) ^ r₃)
    (harch₂ : ∀ m ≥ 1, |arch₂ m| ≤ C₄ * (m : ℝ) ^ r₄)
    (E₁ E₂ : NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) k 1)
    (S₁ S₂ : cuspFormCharSpace k χ)
    (h₁ : ∀ τ : ℍ, cmArithGenSeries P Z Y₁ arch₁ τ =
      E₁.toSlashInvariantForm τ + (S₁ : CuspForm ((Gamma1 D).map (mapGL ℝ)) k) τ)
    (h₂ : ∀ τ : ℍ, cmArithGenSeries P Z Y₂ arch₂ τ =
      E₂.toSlashInvariantForm τ + (S₂ : CuspForm ((Gamma1 D).map (mapGL ℝ)) k) τ)
    (S_fin : Finset V_fin) (S_arch : Finset V_arch) (absFin : V_fin → ℝ) (absArch : V_arch → ℝ)
    (hpos_fin : ∀ v ∈ S_fin, 0 < absFin v) (hpos_arch : ∀ v ∈ S_arch, 0 < absArch v)
    (hprin_fin : P.finPair prinD.finDiv Y₁.finDiv = ∑ v ∈ S_fin, -Real.log (absFin v))
    (hprin_arch : P.archPair prinD.archGreen Y₁.archGreen = ∑ v ∈ S_arch, -Real.log (absArch v))
    (hprod : (∏ v ∈ S_fin, absFin v) * (∏ v ∈ S_arch, absArch v) = 1)
    (hprin_fin_zero : P.finPair prinD.finDiv Y₁.finDiv = 0) :
    (∀ τ : ℍ, cmArithGenSeries P Z (Y₁ + Y₂) (fun m ↦ arch₁ m + arch₂ m) τ =
      (E₁.add E₂).toSlashInvariantForm τ +
        ((S₁ + S₂ : cuspFormCharSpace k χ) : CuspForm ((Gamma1 D).map (mapGL ℝ)) k) τ) ∧
      (∀ τ : ℍ, cmArithGenSeries P (fun n ↦ Z n + prinD) Y₁ arch₁ τ =
        E₁.toSlashInvariantForm τ + (S₁ : CuspForm ((Gamma1 D).map (mapGL ℝ)) k) τ) := by
  have ha₁C : ∀ m ≥ 1, ‖(arch₁ m : ℂ)‖ ≤ C₃ * (m : ℝ) ^ r₃ := fun m hm ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact harch₁ m hm
  have ha₂C : ∀ m ≥ 1, ‖(arch₂ m : ℂ)‖ ≤ C₄ * (m : ℝ) ^ r₄ := fun m hm ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact harch₂ m hm
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_⟩
  · have hgreen : kudlaGreenFourierSeries (fun m ↦ ((arch₁ m + arch₂ m : ℝ) : ℂ)) τ =
        kudlaGreenFourierSeries (fun m ↦ (arch₁ m : ℂ)) τ +
          kudlaGreenFourierSeries (fun m ↦ (arch₂ m : ℂ)) τ := by
      change (∑' m : ℕ, _) = (∑' m : ℕ, _) + (∑' m : ℕ, _)
      rw [← (summable_kudlaGreenFourierSeries ha₁C τ).tsum_add
        (summable_kudlaGreenFourierSeries ha₂C τ)]
      exact tsum_congr fun m ↦ by push_cast; ring
    rw [cmArithGenSeries_eq_add, cmHolGenSeries_add_right P Z Y₁ Y₂ hfin₁ hfin₂ τ, hgreen]
    have hsum : cmArithGenSeries P Z Y₁ arch₁ τ + cmArithGenSeries P Z Y₂ arch₂ τ =
        (E₁.add E₂).toSlashInvariantForm τ +
          ((S₁ + S₂ : cuspFormCharSpace k χ) : CuspForm ((Gamma1 D).map (mapGL ℝ)) k) τ := by
      rw [h₁ τ, h₂ τ]; simp only [Submodule.coe_add, add_apply]
      change ((_ : ℂ) + _) + (_ + _) = (_ + _) + (_ + _); ring
    rw [← hsum, cmArithGenSeries_eq_add, cmArithGenSeries_eq_add]; ring
  · rw [cmArithGenSeries_principal_invariance P Z Y₁ prinD arch₁ S_fin S_arch absFin absArch
      hpos_fin hpos_arch hprin_fin hprin_arch hprod hprin_fin_zero τ, h₁ τ]

/-- **General `CH`-Valued Nebentypus-`χ` Canonical Decomposition**: for any fixed-archimedean-fiber
`IsNebentypusBhkrySeries D (k : ℤ) χ A Z` (`k ≥ 1`) and any functional `ℓ : CH →ₗ[ℂ] ℂ`, given a
nebentypus-`χ` incoherent Eisenstein reference `E_inc` with `E_inc.archPart = A ℓ` and cusp-bounded
difference, `ℓ ∘ Z` splits uniquely into `E_tot = E_inc + E_hol` (`E_hol ∈ E_k(Γ₀(D), χ)`) plus
a classical cusp form `S_ℓ ∈ S_k(Γ₀(D), χ)`. -/
theorem nebentypus_generatingSeries_canonical_decomp
    {D : ℕ} [NeZero D] {k : ℕ} (hk : 1 ≤ k) {χ : (ZMod D)ˣ →* ℂˣ}
    {CH : Type*} [AddCommGroup CH] [Module ℂ CH]
    {A : (CH →ₗ[ℂ] ℂ) →ₗ[ℂ] (ℍ → ℂ)} {Z : ℕ → CH}
    (hZ : IsNebentypusBhkrySeries D (k : ℤ) χ A Z) (ℓ : CH →ₗ[ℂ] ℂ)
    (E_inc : NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ) 1)
    (hE_neb : IsNebentypusBhkryForm D (k : ℤ) χ E_inc) (hE_arch : E_inc.archPart = A ℓ)
    (hcusps : ∀ Φ : NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ) 1,
      Φ.archPart = A ℓ → (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 Φ.holPart).coeff m = ℓ (Z m)) →
        ∀ {c : OnePoint ℝ}, IsCusp c ((Gamma1 D).map (mapGL ℝ)) →
          c.IsBoundedAt (Φ.holPart - E_inc.holPart) (k : ℤ)) :
    ∃ (Φ_ℓ : NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ) 1)
      (E_hol : eisensteinCharSubspace k hk χ) (S_ℓ : cuspFormCharSpace (k : ℤ) χ),
      let E_tot := E_inc.addModularForm one_pos (one_mem_strictPeriods_Gamma1_map D)
        ((E_hol : modFormCharSpace (k : ℤ) χ) : ModularForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ))
      IsNebentypusBhkryForm D (k : ℤ) χ Φ_ℓ ∧ IsNebentypusBhkryForm D (k : ℤ) χ E_tot ∧
        Φ_ℓ.archPart = A ℓ ∧ E_tot.archPart = A ℓ ∧
        (Φ_ℓ.toSlashInvariantForm : ℍ → ℂ) =
          (E_tot.toSlashInvariantForm : ℍ → ℂ) +
            ((S_ℓ : CuspForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ)) : ℍ → ℂ) ∧
        ℓ (Z 0) = (UpperHalfPlane.qExpansion 1 E_tot.holPart).coeff 0 ∧
        ∀ m ≥ 1, ℓ (Z m) = (UpperHalfPlane.qExpansion 1 E_tot.holPart).coeff m +
          (UpperHalfPlane.qExpansion 1
            (S_ℓ : CuspForm ((Gamma1 D).map (mapGL ℝ)) (k : ℤ))).coeff m := by
  obtain ⟨Φ_ℓ, hΦ_neb, hΦ_arch, hΦ_coeff⟩ := hZ ℓ
  obtain ⟨⟨E_hol, S_ℓ⟩, ⟨hE_neb', htot, _, hS0, hq⟩, _⟩ :=
    nebentypus_bhkry_unique_decomp hk Φ_ℓ E_inc hΦ_neb hE_neb (hΦ_arch.trans hE_arch.symm)
      (hcusps Φ_ℓ hΦ_arch hΦ_coeff)
  refine ⟨Φ_ℓ, E_hol, S_ℓ, hΦ_neb, hE_neb', hΦ_arch, hE_arch, funext htot,
    by rw [← hΦ_coeff 0, hq 0, hS0, add_zero], fun m _ ↦ by rw [← hΦ_coeff m, hq m]⟩

end CanonicalModularDecomposition

/-! ### Section 4: Closed `0`-Binder Witnesses and Drop-One-Hypothesis Sharpness Tests -/

section WitnessesAndSharpness

private lemma isFundamentalDiscr_neg_three : Int.IsFundamentalDiscr (-(3 : ℤ)) :=
  quadNeg3_discr_props.2.2.1

private lemma normRepCount_le_self (D : ℕ) (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (m : ℕ) :
    |normRepCount D hD m| ≤ (m : ℝ) := by
  let _instNZ : NeZero D := _root_.UnitaryShimura.neZero_of_isFundamentalDiscr_neg hD
  rw [normRepCount_def]
  calc |∑ d ∈ m.divisors, (_root_.UnitaryShimura.quadChar D hD (d : ZMod D)).re|
      ≤ ∑ d ∈ m.divisors, |(_root_.UnitaryShimura.quadChar D hD (d : ZMod D)).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ m.divisors, (1 : ℝ) := Finset.sum_le_sum fun d _ ↦
        (Complex.abs_re_le_norm _).trans ((_root_.UnitaryShimura.quadChar D hD).norm_le_one _)
    _ = (m.divisors.card : ℝ) := by simp
    _ ≤ (m : ℝ) := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · exact_mod_cast (Finset.card_le_card (fun d hd ↦ Finset.mem_Icc.mpr
            ⟨Nat.pos_of_mem_divisors hd,
              Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hd)⟩)).trans (by simp)

private lemma generalizedBernoulli_one_quadChar_three :
    (_root_.UnitaryShimura.quadChar 3 isFundamentalDiscr_neg_three).generalizedBernoulli 1 =
      -(1 / 3 : ℂ) := by
  have hU : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h0 : _root_.UnitaryShimura.quadChar 3 isFundamentalDiscr_neg_three 0 = 0 :=
    (_root_.UnitaryShimura.quadChar 3 isFundamentalDiscr_neg_three).map_zero' (by decide)
  have h1 : _root_.UnitaryShimura.quadChar 3 isFundamentalDiscr_neg_three 1 = 1 := MulChar.map_one _
  have h2 : _root_.UnitaryShimura.quadChar 3 isFundamentalDiscr_neg_three 2 = -1 := by
    rw [show (2 : ZMod 3) = (-1 : ZMod 3) by decide]
    exact _root_.UnitaryShimura.quadChar_odd 3 isFundamentalDiscr_neg_three
  rw [DirichletCharacter.generalizedBernoulli_one_of_ne_one
    (_root_.UnitaryShimura.quadChar_ne_one 3 isFundamentalDiscr_neg_three), hU]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
    show (1 : ZMod 3) ≠ 2 by decide, or_self, not_false_eq_true, h0, h1, h2,
    show (1 : ZMod 3).val = 1 by decide, show (2 : ZMod 3).val = 2 by decide]
  norm_num

private def realArakelovPairing : ArakelovPairing ℝ ℝ :=
  let mulHom : ℝ →+ ℝ →+ ℝ :=
    { toFun := fun a ↦ { toFun := (a * ·), map_zero' := mul_zero a, map_add' := mul_add a }
      map_zero' := by ext b; exact zero_mul b
      map_add' := fun a₁ a₂ ↦ by ext b; exact add_mul a₁ a₂ b }
  ⟨mulHom, mul_comm, mulHom, mul_comm, AddMonoidHom.id ℝ⟩

private lemma gamma1_map_le_sl (D : ℕ) : (Gamma1 D).map (mapGL ℝ) ≤ 𝒮ℒ := by
  rintro _ ⟨g, _, rfl⟩; exact MonoidHom.mem_range.mpr ⟨g, rfl⟩

private def restrictNonHolomorphicBhkryForm {D : ℕ} {k : ℤ}
    (Φ : NonHolomorphicBhkryForm 𝒮ℒ k 1) :
    NonHolomorphicBhkryForm ((Gamma1 D).map (mapGL ℝ)) k 1 :=
  ⟨⟨Φ.toSlashInvariantForm,
      fun γ hγ ↦ Φ.toSlashInvariantForm.slash_action_eq' γ (gamma1_map_le_sl D hγ)⟩,
    Φ.continuous_toFun, Φ.holPart, Φ.archPart, Φ.decomp, Φ.holPart_periodic, Φ.holPart_mdiff,
    Φ.holPart_bdd, Φ.archPart_isZeroAtImInfty, Φ.archPart_horizFourier_tendsto_zero⟩

private lemma isNebentypus_one_restrict {D : ℕ} {k : ℤ} (Φ : NonHolomorphicBhkryForm 𝒮ℒ k 1) :
    IsNebentypusBhkryForm D k (1 : (ZMod D)ˣ →* ℂˣ)
      (restrictNonHolomorphicBhkryForm (D := D) Φ) := by
  rw [IsNebentypusBhkryForm, mem_functionCharSpace_iff]
  intro g; simp only [MonoidHom.one_apply, Units.val_one, one_smul]
  exact Φ.toSlashInvariantForm.slash_action_eq' (mapGL ℝ (g : SL(2, ℤ)))
    (MonoidHom.mem_range.mpr ⟨(g : SL(2, ℤ)), rfl⟩)

private def deltaLevel3 : cuspFormCharSpace (N := 3) 12 (1 : (ZMod 3)ˣ →* ℂˣ) :=
  ⟨CuspForm.restrict (gamma1_map_le_sl 3) CuspForm.discriminant, by
    rw [mem_cuspFormCharSpace_one_iff]
    rintro γ ⟨g, _, rfl⟩
    exact CuspForm.discriminant.slash_action_eq' (mapGL ℝ g) (MonoidHom.mem_range.mpr ⟨g, rfl⟩)⟩

/-- Closed `0`-binder witness 1 (`D = 3`, `ℚ(√-3)`, weight `1`, nontrivial nebentypus `χ₃`):
constructs a concrete CM-cycle generating series equal to `quadWeightOneEisenstein 3` with
constant term `1 / 6`, non-constant `q`-expansion (`a₁ = 1, a₂ = 0, a₃ = 1, a₇ = 2`), nontrivial
nebentypus `χ₃ ≠ 1`, and non-cuspidality. -/
private example :
    let hD3 := isFundamentalDiscr_neg_three
    let E₁ := quadWeightOneEisenstein 3 hD3
    quadNebentypus 3 hD3 1 ≠ 1 ∧
      (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1) ≠ 0 ∧
      E₁ ∈ eisensteinCharSubspace 1 le_rfl (quadNebentypus 3 hD3 1) ∧
      E₁ ∉ LinearMap.range (cuspToModFormCharSpace 1 (quadNebentypus 3 hD3 1)) ∧
      (UpperHalfPlane.qExpansion 1 (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1)).coeff 0 =
        (1 / 6 : ℂ) ∧
      (UpperHalfPlane.qExpansion 1 (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1)).coeff 1 = 1 ∧
      (UpperHalfPlane.qExpansion 1 (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1)).coeff 2 = 0 ∧
      (UpperHalfPlane.qExpansion 1 (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1)).coeff 3 = 1 ∧
      (UpperHalfPlane.qExpansion 1 (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1)).coeff 7 = 2 ∧
      ∃ (Z : ℕ → ArithmeticDivisor ℝ ℝ) (Y : ArithmeticDivisor ℝ ℝ),
        (∀ τ : ℍ, cmArithGenSeries realArakelovPairing Z Y 0 τ =
          (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1) τ) ∧
        cmCycleArithPairing realArakelovPairing Z Y 0 = 1 / 6 ∧
        ∀ m ≥ 1, cmCycleFinPairing realArakelovPairing Z Y m = normRepCount 3 hD3 m := by
  let hD3 := isFundamentalDiscr_neg_three
  let E₁ := quadWeightOneEisenstein 3 hD3
  have hprops := quadWeightOneEisenstein_props 3 hD3
  have hc0 : (UpperHalfPlane.qExpansion 1
      (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1)).coeff 0 = (1 / 6 : ℂ) := by
    rw [quadWeightOneEisenstein_coeff_zero 3 hD3, generalizedBernoulli_one_quadChar_three]; norm_num
  have h1c : _root_.UnitaryShimura.quadChar 3 hD3 (1 : ZMod 3) = 1 := by simp
  let Y : ArithmeticDivisor ℝ ℝ := ⟨1, 0⟩
  let Z : ℕ → ArithmeticDivisor ℝ ℝ := fun m ↦
    if m = 0 then ⟨1 / 6, 0⟩ else ⟨normRepCount 3 hD3 m, 0⟩
  have hY0 : cmCycleArithPairing realArakelovPairing Z Y 0 = 1 / 6 := by
    change realArakelovPairing.finPair (Z 0).finDiv Y.finDiv +
      realArakelovPairing.archPair (Z 0).archGreen Y.archGreen = 1 / 6
    simp [realArakelovPairing, Z, Y]
  have hYm : ∀ m ≥ 1, cmCycleFinPairing realArakelovPairing Z Y m = normRepCount 3 hD3 m :=
    fun m hm ↦ by
      change realArakelovPairing.finPair (Z m).finDiv Y.finDiv = normRepCount 3 hD3 m
      simp [realArakelovPairing, Z, Y, Nat.ne_of_gt hm]
  have hpkg := cmHolGenSeries_analytic_pkg realArakelovPairing Z Y (C := 1) (r := 1)
    fun m hm ↦ by rw [hYm m hm, one_mul, pow_one]; exact normRepCount_le_self 3 hD3 m
  have h1 := one_mem_strictPeriods_Gamma1_map 3
  have hser_eq : ∀ τ : ℍ, cmArithGenSeries realArakelovPairing Z Y 0 τ =
      (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1) τ := by
    have hq_eq : UpperHalfPlane.qExpansion 1 (cmHolGenSeries realArakelovPairing Z Y) =
        UpperHalfPlane.qExpansion 1 ((E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1) : ℍ → ℂ) := by
      ext m; rcases m with _ | m
      · rw [hpkg.2.2.2.1, hY0, hc0]; norm_num
      · rw [hpkg.2.2.2.2 (m + 1) (Nat.succ_pos m), hYm (m + 1) (Nat.succ_pos m),
          hprops.2.2.2 (m + 1) (Nat.succ_pos m)]
    have hfun_eq : cmHolGenSeries realArakelovPairing Z Y =
        ((E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1) : ℍ → ℂ) := by
      have _ : Fact (IsCusp OnePoint.infty ((Gamma1 3).map (mapGL ℝ))) :=
        ⟨((Gamma1 3).map (mapGL ℝ)).isCusp_of_mem_strictPeriods one_pos h1⟩
      refine sub_eq_zero.mp ((UpperHalfPlane.qExpansion_eq_zero_iff one_pos
        (fun z ↦ congrArg₂ (· - ·) (hpkg.1 z) (SlashInvariantFormClass.periodic_comp_ofComplex
          (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1) h1 z))
        (hpkg.2.1.sub (ModularFormClass.holo (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1)))
        (hpkg.2.2.1.sub (ModularFormClass.bdd_at_infty
          (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1)))).mp ?_)
      rw [UpperHalfPlane.qExpansion_sub
        ((UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos hpkg.1 hpkg.2.1
          hpkg.2.2.1).analyticAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)))
        (ModularFormClass.analyticAt_cuspFunction_zero
          (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1) one_pos h1), hq_eq, sub_self]
    intro τ; rw [cmArithGenSeries_eq_add]
    have hkz : kudlaGreenFourierSeries (fun m ↦ (((0 : ℕ → ℝ) m : ℝ) : ℂ)) τ = 0 := by
      change kudlaGreenFourierSeries (0 : ℕ → ℂ) τ = 0; exact kudlaGreenFourierSeries_zero τ
    rw [hkz, add_zero, hfun_eq]
  refine ⟨quadNebentypus_odd_ne_one 3 hD3 odd_one, hprops.2.1, hprops.1, hprops.2.2.1, hc0,
    by rw [hprops.2.2.2 1 le_rfl, normRepCount_def, show (1 : ℕ).divisors = {1} by decide,
      Finset.sum_singleton]; simp [h1c],
    by rw [hprops.2.2.2 2 (by decide), normRepCount_def, show (2 : ℕ).divisors = {1, 2} by decide,
      Finset.sum_pair (by decide)]; simp [h1c, quadChar_three_inert_at_two.2],
    by rw [hprops.2.2.2 3 (by decide), normRepCount_def, show (3 : ℕ).divisors = {1, 3} by decide,
      Finset.sum_pair (by decide)]; simp [h1c, quadChar_three_ramified_at_three.2],
    by rw [hprops.2.2.2 7 (by decide), normRepCount_def, show (7 : ℕ).divisors = {1, 7} by decide,
      Finset.sum_pair (by decide)]; simp [h1c, quadChar_three_split_at_seven.2]; norm_num,
    Z, Y, hser_eq, hY0, hYm⟩

/-- Closed `0`-binder witness 2 (`D = 3`, weight `12`, non-holomorphic `Ẑ = E'₁₂ + Δ|_{Γ₁(3)}`):
certifies genuine non-holomorphicity (`¬ MDiff Φ₁₂`, `archPart ≠ 0`), nontrivial cuspidal part
`S₁₂ = Δ|_{Γ₁(3)} ∈ S₁₂(Γ₀(3), 1)` (`a₀ = 0`, `a₁ = 1`), `IsNebentypusBhkrySeries`, exact Möbius
deconvolution, and uniform Petersson/Hecke bounds. -/
private example :
    let hD3 := isFundamentalDiscr_neg_three
    let χ₁₂ := quadNebentypus 3 hD3 12
    χ₁₂ = 1 ∧
      ∃ (Z₁₂ : ℕ → ℂ)
        (Φ₁₂ E'₁₂ : NonHolomorphicBhkryForm ((Gamma1 3).map (mapGL ℝ)) 12 1)
        (S₁₂ : cuspFormCharSpace (N := 3) 12 χ₁₂),
        IsNebentypusBhkryForm 3 12 χ₁₂ Φ₁₂ ∧ IsNebentypusBhkryForm 3 12 χ₁₂ E'₁₂ ∧
          IsNebentypusBhkrySeries 3 12 χ₁₂ (scalarArchFamily E'₁₂.archPart) Z₁₂ ∧
          ¬ MDiff (Φ₁₂.toSlashInvariantForm : ℍ → ℂ) ∧ E'₁₂.archPart ≠ 0 ∧
          Φ₁₂.archPart = E'₁₂.archPart ∧
          (Φ₁₂.toSlashInvariantForm : ℍ → ℂ) = (E'₁₂.toSlashInvariantForm : ℍ → ℂ) +
            ((S₁₂ : CuspForm ((Gamma1 3).map (mapGL ℝ)) 12) : ℍ → ℂ) ∧
          (UpperHalfPlane.qExpansion 1
            (S₁₂ : CuspForm ((Gamma1 3).map (mapGL ℝ)) 12)).coeff 0 = 0 ∧
          (UpperHalfPlane.qExpansion 1
            (S₁₂ : CuspForm ((Gamma1 3).map (mapGL ℝ)) 12)).coeff 1 = 1 ∧
          (∀ m ≥ 1, mobiusCycleDeconv (1 : ℕ →* ℂ) Z₁₂ m = (ArithmeticFunction.vonMangoldt m : ℂ) +
            mobiusCycleDeconv (1 : ℕ →* ℂ) (fun n ↦ (UpperHalfPlane.qExpansion 1
              (S₁₂ : CuspForm ((Gamma1 3).map (mapGL ℝ)) 12)).coeff n) m) ∧
          ∃ B_pet C_cusp : ℝ, 0 ≤ B_pet ∧ 0 ≤ C_cusp ∧
            (∀ τ : ℍ, ‖UpperHalfPlane.petersson (12 : ℤ)
              ((S₁₂ : CuspForm ((Gamma1 3).map (mapGL ℝ)) 12) : ℍ → ℂ)
              ((S₁₂ : CuspForm ((Gamma1 3).map (mapGL ℝ)) 12) : ℍ → ℂ) τ‖ ≤ B_pet) ∧
            ∀ m ≥ 1, ‖Z₁₂ m - eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 m‖ ≤
              Real.sqrt C_cusp * (m : ℝ) ^ ((12 : ℝ) / 2) := by
  let hD3 := isFundamentalDiscr_neg_three
  have hχ12 : quadNebentypus 3 hD3 12 = 1 := quadNebentypus_even 3 hD3 ⟨6, rfl⟩
  have h1 := one_mem_strictPeriods_Gamma1_map 3
  obtain ⟨E_sl, hE_sl, _⟩ := exists_eisensteinLogDerivBhkryForm 12 (by decide) ⟨6, rfl⟩
    (fun _ _ ↦ by simp : ∀ d ≥ 1, ‖(1 : ℕ →* ℂ) d‖ ≤ 1) 0 1 0
  have hnot_sl := not_mdiff_of_eisensteinLogDeriv_weight_twelve E_sl hE_sl
  let E'₁₂ := restrictNonHolomorphicBhkryForm (D := 3) E_sl
  have hE_neb : IsNebentypusBhkryForm 3 12 (quadNebentypus 3 hD3 12) E'₁₂ :=
    hχ12.symm ▸ isNebentypus_one_restrict E_sl
  let S₁₂ : cuspFormCharSpace (N := 3) 12 (quadNebentypus 3 hD3 12) :=
    ⟨(deltaLevel3 : CuspForm ((Gamma1 3).map (mapGL ℝ)) 12), hχ12.symm ▸ deltaLevel3.2⟩
  let Δ₃ : CuspForm ((Gamma1 3).map (mapGL ℝ)) 12 := S₁₂
  let Φ₁₂ := E'₁₂.addModularForm one_pos h1 (CuspForm.toModularFormₗ Δ₃)
  have hΦ_neb : IsNebentypusBhkryForm 3 12 (quadNebentypus 3 hD3 12) Φ₁₂ := by
    have h := isNebentypusBhkryForm_addModFormCharSpace E'₁₂ hE_neb
      (cuspToModFormCharSpace 12 (quadNebentypus 3 hD3 12) S₁₂)
    rwa [coe_cuspToModFormCharSpace] at h
  have hnot_Φ : ¬ MDiff (Φ₁₂.toSlashInvariantForm : ℍ → ℂ) := fun hmd ↦
    hnot_sl.1 (by
      have heq : (E_sl.toSlashInvariantForm : ℍ → ℂ) =
          (Φ₁₂.toSlashInvariantForm : ℍ → ℂ) - (Δ₃ : ℍ → ℂ) := by
        ext τ; change E_sl.toSlashInvariantForm τ = (E_sl.toSlashInvariantForm τ + Δ₃ τ) - Δ₃ τ
        ring
      exact heq ▸ hmd.sub (ModularFormClass.holo Δ₃))
  let Z₁₂ : ℕ → ℂ := fun m ↦ (UpperHalfPlane.qExpansion 1 Φ₁₂.holPart).coeff m
  have hZ₁₂ : IsNebentypusBhkrySeries 3 12 (quadNebentypus 3 hD3 12)
      (scalarArchFamily E'₁₂.archPart) Z₁₂ := fun ℓ ↦
    ⟨Φ₁₂.smul (ℓ 1), isNebentypusBhkryForm_smul (ℓ 1) hΦ_neb, rfl, fun m ↦ by
      dsimp only [Z₁₂]
      rw [NonHolomorphicBhkryForm.holPart_smul, UpperHalfPlane.qExpansion_smul
        ((UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos Φ₁₂.holPart_periodic
          Φ₁₂.holPart_mdiff Φ₁₂.holPart_bdd).analyticAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))),
        PowerSeries.coeff_smul, smul_eq_mul,
        show ℓ ((UpperHalfPlane.qExpansion 1 Φ₁₂.holPart).coeff m) =
          (UpperHalfPlane.qExpansion 1 Φ₁₂.holPart).coeff m * ℓ 1 by
          simpa [smul_eq_mul] using ℓ.map_smul _ (1 : ℂ), mul_comm]⟩
  have hZm : ∀ m ≥ 1, Z₁₂ m = eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 m +
      (UpperHalfPlane.qExpansion 1 Δ₃).coeff m := fun m _ ↦ by
    change (UpperHalfPlane.qExpansion 1 (E'₁₂.holPart + (Δ₃ : ℍ → ℂ))).coeff m = _
    rw [UpperHalfPlane.qExpansion_add
      ((UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos E'₁₂.holPart_periodic
        E'₁₂.holPart_mdiff E'₁₂.holPart_bdd).analyticAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)))
      (ModularFormClass.analyticAt_cuspFunction_zero Δ₃ one_pos h1), map_add]
    exact congrArg (· + (UpperHalfPlane.qExpansion 1 Δ₃).coeff m) (hE_sl m)
  have hdec : ∀ m ≥ 1, mobiusCycleDeconv (1 : ℕ →* ℂ) Z₁₂ m =
      (ArithmeticFunction.vonMangoldt m : ℂ) +
        mobiusCycleDeconv (1 : ℕ →* ℂ) (fun n ↦ (UpperHalfPlane.qExpansion 1 Δ₃).coeff n) m := by
    intro m hm
    have hcongr : ∀ n ≥ 1, Z₁₂ n =
        (eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 +
          fun j ↦ (UpperHalfPlane.qExpansion 1 Δ₃).coeff j) n := fun n hn ↦ hZm n hn
    rw [mobiusCycleDeconv_congr_pos (1 : ℕ →* ℂ) hcongr m, mobiusCycleDeconv_add,
      mobiusCycleDeconv_eisensteinLogDerivSeriesCoeff (1 : ℕ →* ℂ) 0 1 0 hm]; simp
  obtain ⟨B_pet, C_cusp, hB0, hC0, hpet, _, hhecke⟩ :=
    cuspForm_petersson_bessel_hecke_ags (k := 12) Δ₃ one_pos h1
  refine ⟨hχ12, Z₁₂, Φ₁₂, E'₁₂, S₁₂, hΦ_neb, hE_neb, hZ₁₂, hnot_Φ, hnot_sl.2.2, rfl, rfl,
    CuspFormClass.qExpansion_coeff_zero Δ₃ one_pos h1,
    ModularForm.discriminant_qExpansion_coeff_one, hdec, B_pet, C_cusp, hB0, hC0, hpet,
    fun m hm ↦ by rw [hZm m hm, add_sub_cancel_left]; exact hhecke m hm⟩

/-! #### Drop-One-Hypothesis Sharpness Tests -/

/-- Sharpness Test 1: dropping nebentypus matching (`1` vs `χ₃` in odd weight `1`) fails. -/
private example :
    (quadWeightOneEisenstein 3 isFundamentalDiscr_neg_three :
      ModularForm ((Gamma1 3).map (mapGL ℝ)) 1) ∉ modFormCharSpace (N := 3) 1 1 := fun h1 ↦
  quadNebentypus_odd_ne_one 3 isFundamentalDiscr_neg_three odd_one
    (eq_of_mem_modFormCharSpace_of_ne_zero (quadWeightOneEisenstein 3 _).2 h1
      (quadWeightOneEisenstein_props 3 isFundamentalDiscr_neg_three).2.1)

/-- Sharpness Test 2: dropping archimedean-tail cancellation breaks holomorphicity (`¬ MDiff`). -/
private example :
    ¬ MDiff ((quadWeightOneEisenstein 3 isFundamentalDiscr_neg_three :
        ModularForm ((Gamma1 3).map (mapGL ℝ)) 1) +
      kudlaGreenFourierSeries (fun _ ↦ (1 : ℂ))) :=
  not_mdiff_add_kudlaGreenFourierSeries
    (ModularFormClass.holo (quadWeightOneEisenstein 3 isFundamentalDiscr_neg_three :
      ModularForm ((Gamma1 3).map (mapGL ℝ)) 1))
    (C := 1) (r := 0) (fun _ _ ↦ by simp) ⟨1, le_rfl, one_ne_zero⟩

/-- Sharpness Test 3: dropping the Eisenstein part fails in `M₁(Γ₀(3), χ₃)`. -/
private example :
    quadWeightOneEisenstein 3 isFundamentalDiscr_neg_three ∉
      LinearMap.range (cuspToModFormCharSpace 1
        (quadNebentypus 3 isFundamentalDiscr_neg_three 1)) :=
  (quadWeightOneEisenstein_props 3 isFundamentalDiscr_neg_three).2.2.1

/-- Sharpness Test 4: dropping the cuspidal part fails in `M₁₂(Γ₀(3), 1)`. -/
private example :
    cuspToModFormCharSpace 12 (1 : (ZMod 3)ˣ →* ℂˣ) deltaLevel3 ∉
      eisensteinCharSubspace 12 (by decide) (1 : (ZMod 3)ˣ →* ℂˣ) := fun hE ↦ by
  have hbot : cuspToModFormCharSpace ((12 : ℕ) : ℤ) (1 : (ZMod 3)ˣ →* ℂˣ) deltaLevel3 ∈
      eisensteinCharSubspace 12 (by decide) (1 : (ZMod 3)ˣ →* ℂˣ) ⊓
        LinearMap.range (cuspToModFormCharSpace ((12 : ℕ) : ℤ) (1 : (ZMod 3)ˣ →* ℂˣ)) :=
    ⟨hE, LinearMap.mem_range_self _ _⟩
  rw [(isCompl_eisensteinCharSubspace_cuspFormCharSpace 12 (by decide)
    (1 : (ZMod 3)ˣ →* ℂˣ)).inf_eq_bot, Submodule.mem_bot] at hbot
  have hzero : ((deltaLevel3 : CuspForm ((Gamma1 3).map (mapGL ℝ)) 12) : ℍ → ℂ) = 0 := by
    have h := congrArg (fun f : modFormCharSpace 12 _ ↦
      ((f : ModularForm ((Gamma1 3).map (mapGL ℝ)) 12) : ℍ → ℂ)) hbot
    rw [coe_cuspToModFormCharSpace] at h
    ext τ; exact congrFun h τ
  have hc1 : (UpperHalfPlane.qExpansion 1
      ((deltaLevel3 : CuspForm ((Gamma1 3).map (mapGL ℝ)) 12) : ℍ → ℂ)).coeff 1 = 1 :=
    ModularForm.discriminant_qExpansion_coeff_one
  rw [hzero, UpperHalfPlane.qExpansion_zero, map_zero] at hc1
  exact zero_ne_one hc1

end WitnessesAndSharpness

end PaperLib.NumberTheory.ShimuraVariety.UnitarySpecialCycle.ArithmeticGeneratingSeries
