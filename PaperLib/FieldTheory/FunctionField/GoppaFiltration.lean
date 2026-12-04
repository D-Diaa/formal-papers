/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.FunctionField.MumfordSurjectivity
public import PaperLib.InformationTheory.Coding.SchurProductExt
public import PaperLib.InformationTheory.Coding.SpherePacking

import TauCeti.FieldTheory.FunctionField.Differential.LocalNonvanishing

/-!
# Goppa Code Filtration, Differential Scaling, Schur Conductors, and Error-Correcting Pairs

This module develops the Couvreur–Márquez-Corbella–Pellikaan (2017) algebraic-geometry code
filtration calculus over arbitrary algebraic function fields `F / k`, together with Pellikaan's
(1992) error-correcting pairs, proved unconditionally under standard Lean axioms:

1. **Differential-to-evaluation scaling**: for any finite injective family of rational places
   `P : ι → Place k F`, there exists a nonzero Weil differential `ω` whose canonical divisor `W`
   satisfies `W.coeff (P i) = -1` for all `i : ι` with nonzero local unit `u i := ω_{P i}(1)`.
   Consequently `C_Ω(P, G) = C_L(P, G)^⊥ = C_L(P, W + D_P - G).unitDiagScale u` with the same
   scaling `u` for every divisor `G` avoiding `P`.
2. **Schur products, Schur squares, and Schur conductors of Goppa codes**: over a perfect exact
   constant field (`MumfordSurjectivity`), `C_L(P, A) ★ C_L(P, B) = C_L(P, A + B)` when
   `2g ≤ deg A` and `2g + 1 ≤ deg B`, and `schurConductor C_L(P, A) C_L(P, B) = C_L(P, B - A)` when
   `2g ≤ deg A` and `deg B + 3 ≤ |ι|` (or `2g + 1 ≤ deg A` and `deg B + 2 ≤ |ι|`).
3. **Puncturing, shortening, and `P`-filtration recurrences**: exact identifications of `punctureAt`
   and `shortenAt` on Goppa evaluation and differential codes, together with the negative/positive
   `V_m` and `U_m` Schur-conductor filtration formulas of Couvreur–Márquez-Corbella–Pellikaan
   (2017), Propositions 20 and 23.
4. **Error-correcting pairs (`Submodule.IsErrorCorrectingPair`)**: Pellikaan's error-locator kernel
   unique decoding theorem and the explicit `t`-error-correcting pair `(A, B)` for `C_Ω(P, G)`.
5. **Concrete `[Nontrivial]` witnesses** on `RatFunc ℚ` (`ι = Fin 5`, `m = 1, 2`, `t = 1`).

## Main definitions

* `TauCeti.Divisor.weilDifferentialLocalUnit`: nonzero local unit vector `u i = ω_{P i}(1)`
  attached to a Weil differential `ω` with `W(P_i) = -1`.
* `Submodule.errorLocatorSubmodule`: error-locating kernel `{a ∈ A | a * y ∈ B^⊥}`.
* `Submodule.IsErrorCorrectingPair`: Pellikaan's `t`-error-correcting pair predicate on
  linear codes `(C, A, B)`.
* `TauCeti.Divisor.ratReedSolomonPointsFin5`: concrete five-point evaluation tuple on `ℚ`.

## Main results

* `TauCeti.Divisor.exists_weilDifferentialDivisor_coeff_neg_one`,
  `TauCeti.Divisor.goppaDiffCode_eq_unitDiagScale_goppaEvalCode`,
  `TauCeti.Divisor.euclideanDual_goppaEvalCode_eq_unitDiagScale`,
  `TauCeti.Divisor.exists_canonical_unit_euclideanDual_goppaEvalCode`.
* `TauCeti.Divisor.goppaEvalCode_congr`,
  `TauCeti.Divisor.schurProduct_goppaEvalCode_eq`, `TauCeti.Divisor.schurSquare_goppaEvalCode_eq`,
  `TauCeti.Divisor.schurConductor_goppaEvalCode_eq`,
  `TauCeti.Divisor.schurConductor_goppaEvalCode_eq'`.
* `TauCeti.Divisor.punctureAt_goppaEvalCode`, `TauCeti.Divisor.shortenAt_goppaEvalCode`,
  `TauCeti.Divisor.shortenAt_euclideanDual_goppaEvalCode`,
  `TauCeti.Divisor.punctureAt_euclideanDual_goppaEvalCode`,
  `TauCeti.Divisor.schurConductor_goppaEvalCode_filtration_neg`,
  `TauCeti.Divisor.schurConductor_goppaEvalCode_filtration_pos`,
  `TauCeti.Divisor.schurConductor_goppaEvalCode_filtration_U`,
  `TauCeti.Divisor.schurConductor_goppaEvalCode_filtration_V`.
* `Submodule.IsErrorCorrectingPair.exists_ne_zero_mem_errorLocatorSubmodule`,
  `Submodule.IsErrorCorrectingPair.mul_sub_eq_zero_of_mem_errorLocatorSubmodule`,
  `Submodule.IsErrorCorrectingPair.eq_of_mul_sub_eq_zero`,
  `Submodule.IsErrorCorrectingPair.eq_of_sub_mem_of_hammingNorm_le`,
  `TauCeti.Divisor.isErrorCorrectingPair_goppaDiffCode`.
* `TauCeti.Divisor.nontrivial_goppaFiltration_ratFunc`.

## References

* A. Couvreur, I. Márquez-Corbella, and R. Pellikaan, *Cryptanalysis of McEliece cryptosystem
  based on algebraic geometry codes and their subcodes*, IEEE Transactions on Information Theory
  **63** (2017), 5404–5418.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer-Verlag, Berlin, 2009.
* D. Mumford, *Varieties defined by quadratic equations*, in *Questions on Algebraic Varieties*
  (C.I.M.E., Varenna, 1969), Edizioni Cremonese, Rome, 1970, pp. 29–100.
* [M. Rosen, *Number Theory in Function Fields*][rosen2002] (2002), Graduate Texts in
  Mathematics, Springer-Verlag New York, Chs. 5 & 7, ISBN 978-0-387-95335-9.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics **52**,
  Springer-Verlag, New York–Heidelberg, Ch. IV, ISBN 0-387-90244-9, MR463157.

## Tags

algebraic geometry codes, goppa codes, schur product, schur conductor, error-correcting pairs
-/

public section

noncomputable section

open scoped IntermediateField TensorProduct

open TauCeti.AlgebraicGeometry

namespace TauCeti.Divisor

/-! ### 1. Differential scaling of Goppa codes -/

section DifferentialScaling

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

private lemma degree_zsmul_ofPoint_eq_one {Q₀ : Place k F} (hQ₀ : Q₀.degree = 1) (m : ℤ) :
    Divisor.degree (m • WeilDivisor.ofPoint Q₀) = m := by
  rw [degree_zsmul, degree_ofPoint, hQ₀, Nat.cast_one, mul_one]

private lemma degree_add_zsmul_ofPoint_eq_one (G : Divisor k F) {Q₀ : Place k F}
    (hQ₀ : Q₀.degree = 1) (m : ℤ) :
    Divisor.degree (G + m • WeilDivisor.ofPoint Q₀) = Divisor.degree G + m := by
  rw [degree_add, degree_zsmul_ofPoint_eq_one hQ₀]

private lemma valuation_le_exp_neg_one_of_lt_one {Q : Place k F} {x : F}
    (hlt : Q.valuation x < 1) : Q.valuation x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos := (Q.valuation_lt_one_iff_ord_pos hx).mp hlt
    rw [Q.valuation_eq_exp_neg_ord hx, WithZero.exp_le_exp]
    omega

private lemma repartitionDualComponent_apply_eq_evalAtRational_mul
    {D : Divisor k F} {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hω : ω ∈ weilDifferentialFiltration D) {Q : Place k F} (hQ : Q.degree = 1)
    (hDQ : D.coeff Q = -1) (z : Q.integers) :
    repartitionDualComponent ω Q (z : F) =
      Q.evalAtRational hQ z * repartitionDualComponent ω Q 1 := by
  set c : k := Q.evalAtRational hQ z
  have hle : Q.valuation ((z : F) - algebraMap k F c) ≤ WithZero.exp (D.coeff Q) :=
    hDQ ▸ valuation_le_exp_neg_one_of_lt_one (Q.valuation_sub_evalAtRational_lt_one hQ z)
  have hkill := repartitionDualComponent_apply_eq_zero_of_le hω Q hle
  have hsmul : algebraMap k F c = c • (1 : F) := by rw [Algebra.smul_def, mul_one]
  rw [map_sub, hsmul, map_smul, smul_eq_mul, sub_eq_zero] at hkill
  exact hkill

/-- Congruence for `goppaEvalCode` when two divisors are equal. -/
theorem goppaEvalCode_congr {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {A B : Divisor k F} (hAB : A = B) (hA : ∀ i, A.coeff (P i) = 0)
    (hB : ∀ i, B.coeff (P i) = 0) :
    goppaEvalCode hP hA = goppaEvalCode hP hB := by
  subst hAB
  rfl

/-- For any finite injective family of places `P : ι → Place k F`, there exists a nonzero Weil
differential whose canonical divisor has coefficient `-1` at every `P i`. -/
theorem exists_weilDifferentialDivisor_coeff_neg_one [Finite ι]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) :
    ∃ (ω : Module.Dual k ↥(repartitionSpace k F)) (hmem : ω ∈ weilDifferentialSpace k F)
      (hω0 : ω ≠ 0), ∀ i : ι, (weilDifferentialDivisor hF hex hmem hω0).coeff (P i) = -1 := by
  obtain ⟨ω₀, hω₀mem, hω₀⟩ := (Submodule.ne_bot_iff _).mp (weilDifferentialSpace_ne_bot hF)
  set W₀ := weilDifferentialDivisor hF hex hω₀mem hω₀
  obtain ⟨z, hz0, hzord⟩ := Place.exists_ne_zero_forall_ord_eq hPinj fun i ↦ -1 - W₀.coeff (P i)
  refine ⟨repartitionDualMul hF z ω₀,
    repartitionDualMul_mem_weilDifferentialSpace hF z hω₀mem,
    repartitionDualMul_ne_zero hF hz0 hω₀, fun i ↦ ?_⟩
  have heq := weilDifferentialDivisor_repartitionDualMul hF hex hω₀mem hω₀ (Units.mk0 z hz0)
  have hcoeff := congrArg (fun D : Divisor k F ↦ D.coeff (P i)) heq
  simp only [WeilDivisor.coeff_add, coeff_principal, Units.val_mk0] at hcoeff
  rw [hcoeff, hzord i]
  change -1 - W₀.coeff (P i) + W₀.coeff (P i) = -1
  ring

/-- If a nonzero Weil differential `ω` has order `-1` at a rational place `Q`,
then `ω_Q(1) ≠ 0`. -/
theorem repartitionDualComponent_one_ne_zero_of_coeff_eq_neg_one
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {Q : Place k F} (hQ : Q.degree = 1)
    {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω0 : ω ≠ 0)
    (hW : (weilDifferentialDivisor hF hex hmem hω0).coeff Q = -1) :
    repartitionDualComponent ω Q 1 ≠ 0 := by
  classical
  intro hzero
  set W := weilDifferentialDivisor hF hex hmem hω0
  have hωW : ω ∈ weilDifferentialFiltration W :=
    (isGreatest_weilDifferentialDivisor hF hex hmem hω0).1
  have hωQ : ω ∈ weilDifferentialFiltration (W + WeilDivisor.ofPoint Q) := by
    rw [mem_weilDifferentialFiltration_iff_repartitionDualComponent_eq_zero hmem]
    intro R x hx
    by_cases hRQ : R = Q
    · subst hRQ
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_self, hW, neg_add_cancel,
        WithZero.exp_zero, ← Place.mem_integers_iff] at hx
      rw [repartitionDualComponent_apply_eq_evalAtRational_mul hωW hQ hW ⟨x, hx⟩, hzero, mul_zero]
    · rw [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_of_ne hRQ, add_zero] at hx
      exact repartitionDualComponent_apply_eq_zero_of_le hωW R hx
  have hle : W + WeilDivisor.ofPoint Q ≤ W :=
    (isGreatest_weilDifferentialDivisor hF hex hmem hω0).2 hωQ
  have hcoeff := hle Q
  change (W + WeilDivisor.ofPoint Q).coeff Q ≤ W.coeff Q at hcoeff
  rw [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_self] at hcoeff
  omega

/-- Auxiliary unit vector `u i = ω_{P i}(1)` attached to a differential `ω` with `W(P_i) = -1`. -/
@[expose] def weilDifferentialLocalUnit (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hmem : ω ∈ weilDifferentialSpace k F)
    (hω0 : ω ≠ 0) (hW : ∀ i, (weilDifferentialDivisor hF hex hmem hω0).coeff (P i) = -1)
    (i : ι) : kˣ :=
  Units.mk0 (repartitionDualComponent ω (P i) 1)
    (repartitionDualComponent_one_ne_zero_of_coeff_eq_neg_one hF hex (hP i) hmem hω0 (hW i))

/-- Coercion of `weilDifferentialLocalUnit` to `k`. -/
@[simp]
theorem coe_weilDifferentialLocalUnit (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {ω : Module.Dual k ↥(repartitionSpace k F)} (hmem : ω ∈ weilDifferentialSpace k F)
    (hω0 : ω ≠ 0) (hW : ∀ i, (weilDifferentialDivisor hF hex hmem hω0).coeff (P i) = -1)
    (i : ι) :
    (weilDifferentialLocalUnit hF hex hP hmem hω0 hW i : k) =
      repartitionDualComponent ω (P i) 1 := by
  rw [weilDifferentialLocalUnit, Units.val_mk0]

/-- The dual-divisor `W + D_P - G` vanishes at every `P i` whenever `W(P_i) = -1` and
`G(P_i) = 0`. -/
theorem coeff_canonicalDivisor_add_goppaEvalDivisor_sub [Fintype ι]
    {P : ι → Place k F} (hPinj : Function.Injective P)
    {W G : Divisor k F} (hW : ∀ i, W.coeff (P i) = -1) (hG : ∀ i, G.coeff (P i) = 0)
    (i : ι) :
    (W + goppaEvalDivisor P - G).coeff (P i) = 0 := by
  rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_add, hW i, coeff_goppaEvalDivisor_apply hPinj i,
    hG i]
  ring

variable [Fintype ι]

/-- **Differential-to-evaluation scaling**: if `ω` is a nonzero Weil differential with divisor `W`
satisfying `W.coeff (P i) = -1` for all `i`, then
`C_Ω(P, G) = C_L(P, W + D_P - G).unitDiagScale u`, where `u i = ω_{P i}(1)`. -/
theorem goppaDiffCode_eq_unitDiagScale_goppaEvalCode (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω0 : ω ≠ 0)
    (hW : ∀ i, (weilDifferentialDivisor hF hex hmem hω0).coeff (P i) = -1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    goppaDiffCode P G =
      (goppaEvalCode hP (coeff_canonicalDivisor_add_goppaEvalDivisor_sub hPinj hW hG)).unitDiagScale
        (weilDifferentialLocalUnit hF hex hP hmem hω0 hW) := by
  set W := weilDifferentialDivisor hF hex hmem hω0
  set H := W + goppaEvalDivisor P - G
  set u := weilDifferentialLocalUnit hF hex hP hmem hω0 hW
  set hH := coeff_canonicalDivisor_add_goppaEvalDivisor_sub hPinj hW hG
  have hHeq : W - (G - goppaEvalDivisor P) = H := by simp only [H]; abel
  have hωW : ω ∈ weilDifferentialFiltration W :=
    (isGreatest_weilDifferentialDivisor hF hex hmem hω0).1
  have hmul_eval (x : riemannRochSpace H) :
      goppaDiffLinearMap P G
        ⟨repartitionDualMul hF x.1 ω,
          (repartitionDualMul_mem_weilDifferentialFiltration_iff_mem_riemannRochSpace hF
            (isGreatest_weilDifferentialDivisor hF hex hmem hω0) (G - goppaEvalDivisor P) x.1).mpr
            (hHeq.symm ▸ x.2)⟩ =
        fun i ↦ (u i : k) * goppaEvalLinearMap hP hH x i := by
    ext i
    rw [goppaDiffLinearMap_apply, repartitionDualComponent_repartitionDualMul, mul_one,
      goppaEvalLinearMap_apply, coe_weilDifferentialLocalUnit]
    rw [repartitionDualComponent_apply_eq_evalAtRational_mul hωW (hP i) (hW i)
      ⟨x.1, mem_integers_of_mem_riemannRochSpace (hH i) x.2⟩, mul_comm]
  ext y
  rw [mem_goppaDiffCode_iff, Submodule.mem_unitDiagScale]
  constructor
  · rintro ⟨⟨η, hη⟩, rfl⟩
    have him := map_riemannRochSpace_repartitionDualMulRight hF hex
      (isGreatest_weilDifferentialDivisor hF hex hmem hω0) (G - goppaEvalDivisor P)
    have hη' : η ∈ Submodule.map (repartitionDualMulRight hF ω)
        (riemannRochSpace (W - (G - goppaEvalDivisor P))) := him ▸ hη
    obtain ⟨x, hxW, hxeq⟩ := hη'
    have hxH : x ∈ riemannRochSpace H := hHeq ▸ hxW
    refine ⟨goppaEvalLinearMap hP hH ⟨x, hxH⟩, mem_goppaEvalCode_iff.mpr ⟨_, rfl⟩, ?_⟩
    rw [← hmul_eval ⟨x, hxH⟩]
    congr 1
    rw [repartitionDualMulRight_apply] at hxeq
    exact Subtype.ext hxeq
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨x, rfl⟩ := mem_goppaEvalCode_iff.mp hc
    exact ⟨_, hmul_eval x⟩

/-- **Euclidean dual of a Goppa evaluation code as a scaled Goppa code**:
`C_L(P, G)^⊥ = C_L(P, W + D_P - G).unitDiagScale u`. -/
theorem euclideanDual_goppaEvalCode_eq_unitDiagScale (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω0 : ω ≠ 0)
    (hW : ∀ i, (weilDifferentialDivisor hF hex hmem hω0).coeff (P i) = -1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) :
    (goppaEvalCode hP hG).euclideanDual =
      (goppaEvalCode hP (coeff_canonicalDivisor_add_goppaEvalDivisor_sub hPinj hW hG)).unitDiagScale
        (weilDifferentialLocalUnit hF hex hP hmem hω0 hW) := by
  rw [← goppaDiffCode_eq_euclideanDual_goppaEvalCode hF hex hPinj hP hG]
  exact goppaDiffCode_eq_unitDiagScale_goppaEvalCode hF hex hPinj hP hmem hω0 hW hG

/-- Uniform version: for any `P : ι → Place k F`, there exist a single canonical divisor `W`
(with `deg W = 2g - 2`) and unit vector `u : ι → kˣ` independent of `G` such that
`C_L(P, G)^⊥ = C_L(P, W + D_P - G).unitDiagScale u` for every divisor `G` avoiding `P`. -/
theorem exists_canonical_unit_euclideanDual_goppaEvalCode (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) :
    ∃ (W : Divisor k F) (u : ι → kˣ),
      W.IsRiemannRochDivisor (genus k F) ∧
      ∃ (hW : ∀ i, W.coeff (P i) = -1),
        ∀ (G : Divisor k F) (hG : ∀ i, G.coeff (P i) = 0),
          (goppaEvalCode hP hG).euclideanDual =
            (goppaEvalCode hP
              (coeff_canonicalDivisor_add_goppaEvalDivisor_sub hPinj hW hG)).unitDiagScale u := by
  obtain ⟨ω, hmem, hω0, hW⟩ := exists_weilDifferentialDivisor_coeff_neg_one hF hex hPinj
  exact ⟨weilDifferentialDivisor hF hex hmem hω0,
    weilDifferentialLocalUnit hF hex hP hmem hω0 hW,
    isRiemannRochDivisor_weilDifferentialDivisor hF hex hmem hω0, hW,
    fun G hG ↦ euclideanDual_goppaEvalCode_eq_unitDiagScale hF hex hPinj hP hmem hω0 hW hG⟩

end DifferentialScaling

/-! ### 2. Schur products, Schur squares, and Schur conductors of Goppa codes -/

section SchurProductAndConductor

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

private lemma coeff_add_eq_zero {P : ι → Place k F} {A B : Divisor k F}
    (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0) (i : ι) :
    (A + B).coeff (P i) = 0 := by
  rw [WeilDivisor.coeff_add, hA i, hB i, add_zero]

private lemma goppaEvalLinearMap_riemannRochMulBilin {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) {A B : Divisor k F}
    (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (hAB : ∀ i, (A + B).coeff (P i) = 0)
    (f : riemannRochSpace A) (g : riemannRochSpace B) :
    goppaEvalLinearMap hP hAB (riemannRochMulBilin A B f g) =
      goppaEvalLinearMap hP hA f * goppaEvalLinearMap hP hB g := by
  ext i
  rw [Pi.mul_apply, goppaEvalLinearMap_apply, goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]
  have hmul : (⟨(riemannRochMulBilin A B f g : F),
      mem_integers_of_mem_riemannRochSpace (hAB i) (riemannRochMulBilin A B f g).2⟩ :
        (P i).integers) =
      ⟨f.1, mem_integers_of_mem_riemannRochSpace (hA i) f.2⟩ *
        ⟨g.1, mem_integers_of_mem_riemannRochSpace (hB i) g.2⟩ :=
    Subtype.ext rfl
  rw [hmul, map_mul]

/-- The Schur product `C_L(P, A) ★ C_L(P, B)` is always contained in `C_L(P, A + B)`. -/
theorem schurProduct_goppaEvalCode_le {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {A B : Divisor k F} (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (hAB : ∀ i, (A + B).coeff (P i) = 0 := fun i ↦ by rw [WeilDivisor.coeff_add, hA i, hB i,
      add_zero]) :
    Submodule.schurProduct (goppaEvalCode hP hA) (goppaEvalCode hP hB) ≤ goppaEvalCode hP hAB := by
  rw [Submodule.schurProduct_le_iff]
  intro _ hc _ hd
  obtain ⟨f, rfl⟩ := mem_goppaEvalCode_iff.mp hc
  obtain ⟨g, rfl⟩ := mem_goppaEvalCode_iff.mp hd
  rw [mem_goppaEvalCode_iff]
  exact ⟨riemannRochMulBilin A B f g,
    goppaEvalLinearMap_riemannRochMulBilin hP hA hB hAB f g⟩

/-- Whenever `riemannRochMulLinearMap A B` is surjective,
`C_L(P, A) ★ C_L(P, B) = C_L(P, A + B)`. -/
theorem schurProduct_goppaEvalCode_eq_of_surjective {P : ι → Place k F}
    (hP : ∀ i, (P i).degree = 1) {A B : Divisor k F}
    (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (hsurj : Function.Surjective (riemannRochMulLinearMap A B))
    (hAB : ∀ i, (A + B).coeff (P i) = 0 := fun i ↦ by rw [WeilDivisor.coeff_add, hA i, hB i,
      add_zero]) :
    Submodule.schurProduct (goppaEvalCode hP hA) (goppaEvalCode hP hB) = goppaEvalCode hP hAB := by
  refine le_antisymm (schurProduct_goppaEvalCode_le hP hA hB hAB) ?_
  intro y hy
  obtain ⟨h, rfl⟩ := mem_goppaEvalCode_iff.mp hy
  clear hy
  obtain ⟨z, rfl⟩ := hsurj h
  induction z using TensorProduct.inductionOn with
  | tmul f g =>
    change goppaEvalLinearMap hP hAB (riemannRochMulBilin A B f g) ∈ _
    rw [goppaEvalLinearMap_riemannRochMulBilin hP hA hB hAB f g]
    exact Submodule.mul_mem_schurProduct
      (mem_goppaEvalCode_iff.mpr ⟨f, rfl⟩) (mem_goppaEvalCode_iff.mpr ⟨g, rfl⟩)
  | add x y hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy

/-- **Schur product of Goppa evaluation codes**: over a perfect exact constant field,
`C_L(P, A) ★ C_L(P, B) = C_L(P, A + B)` whenever `2g ≤ deg A` and `2g + 1 ≤ deg B`. -/
theorem schurProduct_goppaEvalCode_eq [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1) {A B : Divisor k F}
    (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (hAdeg : 2 * (genus k F : ℤ) ≤ Divisor.degree A)
    (hBdeg : 2 * (genus k F : ℤ) + 1 ≤ Divisor.degree B)
    (hAB : ∀ i, (A + B).coeff (P i) = 0 := fun i ↦ by rw [WeilDivisor.coeff_add, hA i, hB i,
      add_zero]) :
    Submodule.schurProduct (goppaEvalCode hP hA) (goppaEvalCode hP hB) = goppaEvalCode hP hAB :=
  schurProduct_goppaEvalCode_eq_of_surjective hP hA hB
    (surjective_riemannRochMulLinearMap hF hex hAdeg hBdeg) hAB

/-- Symmetric form of `schurProduct_goppaEvalCode_eq` with `2g + 1 ≤ deg A` and `2g ≤ deg B`. -/
theorem schurProduct_goppaEvalCode_eq' [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1) {A B : Divisor k F}
    (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (hAdeg : 2 * (genus k F : ℤ) + 1 ≤ Divisor.degree A)
    (hBdeg : 2 * (genus k F : ℤ) ≤ Divisor.degree B)
    (hAB : ∀ i, (A + B).coeff (P i) = 0 := fun i ↦ by rw [WeilDivisor.coeff_add, hA i, hB i,
      add_zero]) :
    Submodule.schurProduct (goppaEvalCode hP hA) (goppaEvalCode hP hB) = goppaEvalCode hP hAB := by
  have heq := schurProduct_goppaEvalCode_eq hF hex hP hB hA hBdeg hAdeg (coeff_add_eq_zero hB hA)
  rw [Submodule.schurProduct_comm] at heq
  exact heq.trans (goppaEvalCode_congr hP (add_comm B A) _ _)

/-- **Schur square of a Goppa evaluation code**: over a perfect exact constant field,
`C_L(P, A)^(2) = C_L(P, 2A)` whenever `2g + 1 ≤ deg A`. -/
theorem schurSquare_goppaEvalCode_eq [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1) {A : Divisor k F}
    (hA : ∀ i, A.coeff (P i) = 0) (hAdeg : 2 * (genus k F : ℤ) + 1 ≤ Divisor.degree A)
    (hAA : ∀ i, (A + A).coeff (P i) = 0 := fun i ↦ by rw [WeilDivisor.coeff_add, hA i,
      add_zero]) :
    Submodule.schurSquare (goppaEvalCode hP hA) = goppaEvalCode hP hAA := by
  rw [Submodule.schurSquare_def]
  exact schurProduct_goppaEvalCode_eq hF hex hP hA hA (by omega) hAdeg hAA

/-- Always `C_L(P, B - A) ≤ schurConductor C_L(P, A) C_L(P, B)`. -/
theorem goppaEvalCode_sub_le_schurConductor {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {A B : Divisor k F} (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (hBA : ∀ i, (B - A).coeff (P i) = 0 := fun i ↦ by rw [WeilDivisor.coeff_sub, hB i, hA i,
      sub_zero]) :
    goppaEvalCode hP hBA ≤
      Submodule.schurConductor (goppaEvalCode hP hA) (goppaEvalCode hP hB) := by
  rw [← Submodule.schurProduct_le_iff_le_schurConductor]
  exact (schurProduct_goppaEvalCode_le hP hBA hA (coeff_add_eq_zero hBA hA)).trans_eq
    (goppaEvalCode_congr hP (sub_add_cancel B A) _ _)

variable [Fintype ι]

/-- **Schur conductor formula from Mumford surjectivity**: if `ω` is a nonzero Weil differential
with divisor `W` satisfying `W.coeff (P i) = -1` and `riemannRochMulLinearMap A (W + D_P - B)`
is surjective, then `schurConductor C_L(P, A) C_L(P, B) = C_L(P, B - A)`. -/
theorem schurConductor_goppaEvalCode_eq_of_surjective (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {ω : Module.Dual k ↥(repartitionSpace k F)}
    (hmem : ω ∈ weilDifferentialSpace k F) (hω0 : ω ≠ 0)
    (hW : ∀ i, (weilDifferentialDivisor hF hex hmem hω0).coeff (P i) = -1)
    {A B : Divisor k F} (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (hsurj : Function.Surjective
      (riemannRochMulLinearMap A
        (weilDifferentialDivisor hF hex hmem hω0 + goppaEvalDivisor P - B)))
    (hBA : ∀ i, (B - A).coeff (P i) = 0 := fun i ↦ by rw [WeilDivisor.coeff_sub, hB i, hA i,
      sub_zero]) :
    Submodule.schurConductor (goppaEvalCode hP hA) (goppaEvalCode hP hB) =
      goppaEvalCode hP hBA := by
  set W := weilDifferentialDivisor hF hex hmem hω0
  set u := weilDifferentialLocalUnit hF hex hP hmem hω0 hW
  set H_B := W + goppaEvalDivisor P - B
  have hHB : ∀ i, H_B.coeff (P i) = 0 :=
    coeff_canonicalDivisor_add_goppaEvalDivisor_sub hPinj hW hB
  set C := A + H_B
  have hC : ∀ i, C.coeff (P i) = 0 := coeff_add_eq_zero hA hHB
  have hHC : W + goppaEvalDivisor P - C = B - A := by
    simp only [C, H_B]
    abel
  rw [Submodule.schurConductor_eq_dual_schurProduct_dual,
    euclideanDual_goppaEvalCode_eq_unitDiagScale hF hex hPinj hP hmem hω0 hW hB,
    ← Submodule.unitDiagScale_schurProduct_right,
    schurProduct_goppaEvalCode_eq_of_surjective hP hA hHB hsurj hC,
    Submodule.euclideanDual_unitDiagScale,
    euclideanDual_goppaEvalCode_eq_unitDiagScale hF hex hPinj hP hmem hω0 hW hC,
    Submodule.unitDiagScale_mul, mul_inv_cancel, Submodule.unitDiagScale_one]
  exact goppaEvalCode_congr hP hHC _ _

/-- **Schur conductor of Goppa evaluation codes (version 1)**: over a perfect exact constant field,
`schurConductor C_L(P, A) C_L(P, B) = C_L(P, B - A)` whenever `2g ≤ deg A` and
`deg B + 3 ≤ |ι|`. -/
theorem schurConductor_goppaEvalCode_eq [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {A B : Divisor k F} (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (hAdeg : 2 * (genus k F : ℤ) ≤ Divisor.degree A)
    (hBdeg : Divisor.degree B + 3 ≤ Fintype.card ι)
    (hBA : ∀ i, (B - A).coeff (P i) = 0 := fun i ↦ by rw [WeilDivisor.coeff_sub, hB i, hA i,
      sub_zero]) :
    Submodule.schurConductor (goppaEvalCode hP hA) (goppaEvalCode hP hB) =
      goppaEvalCode hP hBA := by
  obtain ⟨ω, hmem, hω0, hW⟩ := exists_weilDifferentialDivisor_coeff_neg_one hF hex hPinj
  refine schurConductor_goppaEvalCode_eq_of_surjective hF hex hPinj hP hmem hω0 hW hA hB
    (surjective_riemannRochMulLinearMap hF hex hAdeg ?_) hBA
  rw [degree_sub, degree_add, degree_weilDifferentialDivisor hF hex hmem hω0,
    degree_goppaEvalDivisor hP]
  omega

/-- **Schur conductor of Goppa evaluation codes (version 2)**: over a perfect exact constant field,
`schurConductor C_L(P, A) C_L(P, B) = C_L(P, B - A)` whenever `2g + 1 ≤ deg A` and
`deg B + 2 ≤ |ι|`. -/
theorem schurConductor_goppaEvalCode_eq' [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {A B : Divisor k F} (hA : ∀ i, A.coeff (P i) = 0) (hB : ∀ i, B.coeff (P i) = 0)
    (hAdeg : 2 * (genus k F : ℤ) + 1 ≤ Divisor.degree A)
    (hBdeg : Divisor.degree B + 2 ≤ Fintype.card ι)
    (hBA : ∀ i, (B - A).coeff (P i) = 0 := fun i ↦ by rw [WeilDivisor.coeff_sub, hB i, hA i,
      sub_zero]) :
    Submodule.schurConductor (goppaEvalCode hP hA) (goppaEvalCode hP hB) =
      goppaEvalCode hP hBA := by
  obtain ⟨ω, hmem, hω0, hW⟩ := exists_weilDifferentialDivisor_coeff_neg_one hF hex hPinj
  refine schurConductor_goppaEvalCode_eq_of_surjective hF hex hPinj hP hmem hω0 hW hA hB ?_ hBA
  have hsurj := surjective_riemannRochMulLinearMap hF hex
    (A := weilDifferentialDivisor hF hex hmem hω0 + goppaEvalDivisor P - B) (B := A) ?_ hAdeg
  · intro z
    have hz : (z : F) ∈ riemannRochSpace
        (weilDifferentialDivisor hF hex hmem hω0 + goppaEvalDivisor P - B + A) := by
      rw [add_comm]
      exact z.2
    obtain ⟨w, hw⟩ := hsurj ⟨z, hz⟩
    refine ⟨TensorProduct.comm k _ _ w, ?_⟩
    have hcomm : ∀ t : riemannRochSpace
          (weilDifferentialDivisor hF hex hmem hω0 + goppaEvalDivisor P - B) ⊗[k]
          riemannRochSpace A,
        (riemannRochMulLinearMap A _ (TensorProduct.comm k _ _ t) : F) =
          (riemannRochMulLinearMap _ A t : F) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul g f => simp [mul_comm]
      | add u v hu hv =>
        simp only [map_add, Submodule.coe_add] at hu hv ⊢
        rw [hu, hv]
    exact Subtype.ext ((hcomm w).trans (congrArg Subtype.val hw))
  · rw [degree_sub, degree_add, degree_weilDifferentialDivisor hF hex hmem hω0,
      degree_goppaEvalDivisor hP]
    omega

end SchurProductAndConductor

/-! ### 3. Puncturing, shortening, and `[CMP17]` `P`-filtration recurrences -/

section PunctureShortenAndFiltration

variable {k F ι κ : Type*} [Field k] [Field F] [Algebra k F]

private lemma coeff_zsmul_ofPoint_of_ne {P : κ → Place k F} {Q₀ : Place k F}
    (hQ₀ : ∀ j, P j ≠ Q₀) (m : ℤ) (j : κ) :
    (m • WeilDivisor.ofPoint Q₀).coeff (P j) = 0 := by
  rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ₀ j), mul_zero]

/-- **Puncturing a Goppa evaluation code**: removing coordinate `i₀` from `C_L(P, G)` yields
`C_L(P|_{{i₀}ᶜ}, G)`. -/
theorem punctureAt_goppaEvalCode {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (i₀ : ι) :
    TauCeti.punctureAt (goppaEvalCode hP hG) i₀ =
      goppaEvalCode (P := P ∘ Subtype.val) (fun j ↦ hP j.1) (fun j ↦ hG j.1) := by
  apply SetLike.ext
  intro y
  simp only [TauCeti.mem_punctureAt, mem_goppaEvalCode_iff]
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, hxy⟩
    refine ⟨f, funext fun j ↦ ?_⟩
    rw [← hxy j, goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]
  · rintro ⟨f, rfl⟩
    refine ⟨goppaEvalLinearMap hP hG f, ⟨f, rfl⟩, fun j ↦ ?_⟩
    rw [goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]

/-- **Shortening a Goppa evaluation code**: shortening `C_L(P, G)` at `i₀` yields
`C_L(P|_{{i₀}ᶜ}, G - P_{i₀})`. -/
theorem shortenAt_goppaEvalCode {P : ι → Place k F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (i₀ : ι)
    (hGsub : ∀ j : ({i₀}ᶜ : Set ι), (G - WeilDivisor.ofPoint (P i₀)).coeff (P j.1) = 0 :=
      fun j ↦ by
        rw [WeilDivisor.coeff_sub, hG j.1, WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne j.2),
          sub_zero]) :
    TauCeti.shortenAt (goppaEvalCode hP hG) i₀ =
      goppaEvalCode (P := P ∘ Subtype.val) (fun j ↦ hP j.1) hGsub := by
  apply SetLike.ext
  intro y
  simp only [TauCeti.mem_shortenAt, mem_goppaEvalCode_iff]
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, hfi₀, hxy⟩
    have hfsub : f.1 ∈ riemannRochSpace (G - WeilDivisor.ofPoint (P i₀)) := by
      rw [mem_riemannRochSpace_iff]
      intro Q
      by_cases hQ : Q = P i₀
      · subst hQ
        rw [WeilDivisor.coeff_sub, hG i₀, WeilDivisor.coeff_ofPoint_self, zero_sub]
        rw [goppaEvalLinearMap_apply,
          (P i₀).evalAtRational_eq_zero_iff_valuation_lt_one (hP i₀)] at hfi₀
        exact valuation_le_exp_neg_one_of_lt_one hfi₀
      · rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQ, sub_zero]
        exact mem_riemannRochSpace_iff.mp f.2 Q
    refine ⟨⟨f.1, hfsub⟩, funext fun j ↦ ?_⟩
    rw [← hxy j, goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]
  · rintro ⟨f, rfl⟩
    have hfG : f.1 ∈ riemannRochSpace G :=
      riemannRochSpace_mono (sub_le_self G (WeilDivisor.ofPoint_nonneg _)) f.2
    refine ⟨goppaEvalLinearMap hP hG ⟨f.1, hfG⟩, ⟨⟨f.1, hfG⟩, rfl⟩, ?_, fun j ↦ ?_⟩
    · rw [goppaEvalLinearMap_apply, (P i₀).evalAtRational_eq_zero_iff_valuation_lt_one (hP i₀)]
      have hval := mem_riemannRochSpace_iff.mp f.2 (P i₀)
      rw [WeilDivisor.coeff_sub, hG i₀, WeilDivisor.coeff_ofPoint_self, zero_sub] at hval
      exact hval.trans_lt (WithZero.exp_lt_exp.mpr (by omega))
    · rw [goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]

/-- **Shortening the dual Goppa code**: shortening `C_L(P, G)^⊥` at `i₀` equals
`C_L(P|_{{i₀}ᶜ}, G)^⊥`. -/
theorem shortenAt_euclideanDual_goppaEvalCode [Fintype ι] [DecidableEq ι]
    {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (i₀ : ι) :
    TauCeti.shortenAt (goppaEvalCode hP hG).euclideanDual i₀ =
      (goppaEvalCode (P := P ∘ Subtype.val) (fun j ↦ hP j.1) (fun j ↦ hG j.1)).euclideanDual := by
  rw [← TauCeti.euclideanDual_punctureAt, punctureAt_goppaEvalCode hP hG i₀]

/-- **Puncturing the dual Goppa code**: puncturing `C_L(P, G)^⊥` at `i₀` equals
`C_L(P|_{{i₀}ᶜ}, G - P_{i₀})^⊥`. -/
theorem punctureAt_euclideanDual_goppaEvalCode [Fintype ι] [DecidableEq ι]
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (i₀ : ι)
    (hGsub : ∀ j : ({i₀}ᶜ : Set ι), (G - WeilDivisor.ofPoint (P i₀)).coeff (P j.1) = 0 :=
      fun j ↦ by
        rw [WeilDivisor.coeff_sub, hG j.1, WeilDivisor.coeff_ofPoint_of_ne (hPinj.ne j.2),
          sub_zero]) :
    TauCeti.punctureAt (goppaEvalCode hP hG).euclideanDual i₀ =
      (goppaEvalCode (P := P ∘ Subtype.val) (fun j ↦ hP j.1) hGsub).euclideanDual := by
  rw [← TauCeti.euclideanDual_shortenAt, shortenAt_goppaEvalCode hPinj hP hG i₀ hGsub]

variable [PerfectField k] [Fintype κ]

/-- **Couvreur–Márquez-Corbella–Pellikaan (2017), Proposition 20 (negative side)**: for
`P : κ → Place k F` disjoint from a rational place `Q₀`, if `2g + 1 ≤ deg G - i` and
`2(deg G - i) ≤ |κ| - 2`, then
`schurConductor C_L(P, G + (-i + 1) Q₀) (C_L(P, G - i Q₀)^(2)) = C_L(P, G - (i + 1) Q₀)`,
which also agrees with intersecting the conductor with `C_L(P, G - i Q₀)`. -/
theorem schurConductor_goppaEvalCode_filtration_neg
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : κ → Place k F} (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1)
    {Q₀ : Place k F} (hQ₀deg : Q₀.degree = 1) (hQ₀ : ∀ j, P j ≠ Q₀)
    {G : Divisor k F} (hG : ∀ j, G.coeff (P j) = 0) {i : ℤ}
    (hlow : 2 * (genus k F : ℤ) + 1 ≤ Divisor.degree G - i)
    (hhigh : 2 * (Divisor.degree G - i) + 2 ≤ Fintype.card κ)
    (hV1 : ∀ j, (G + (-i + 1) • WeilDivisor.ofPoint Q₀).coeff (P j) = 0 := fun j ↦ by
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ₀ j),
        hG j, mul_zero, add_zero])
    (hV0 : ∀ j, (G + (-i) • WeilDivisor.ofPoint Q₀).coeff (P j) = 0 := fun j ↦ by
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ₀ j),
        hG j, mul_zero, add_zero])
    (hVm1 : ∀ j, (G + (-i - 1) • WeilDivisor.ofPoint Q₀).coeff (P j) = 0 := fun j ↦ by
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ₀ j),
        hG j, mul_zero, add_zero]) :
    Submodule.schurConductor
        (goppaEvalCode hP hV1)
        (Submodule.schurSquare (goppaEvalCode hP hV0)) =
      goppaEvalCode hP hVm1 ∧
      goppaEvalCode hP hV0 ⊓
        Submodule.schurConductor
          (goppaEvalCode hP hV1)
          (Submodule.schurSquare (goppaEvalCode hP hV0)) =
        goppaEvalCode hP hVm1 := by
  have hsq_deg : 2 * (genus k F : ℤ) + 1 ≤
      Divisor.degree (G + (-i) • WeilDivisor.ofPoint Q₀) := by
    rw [degree_add_zsmul_ofPoint_eq_one G hQ₀deg]
    omega
  have hsq := schurSquare_goppaEvalCode_eq hF hex hP hV0 hsq_deg (coeff_add_eq_zero hV0 hV0)
  have hAdeg : 2 * (genus k F : ℤ) + 1 ≤
      Divisor.degree (G + (-i + 1) • WeilDivisor.ofPoint Q₀) := by
    rw [degree_add_zsmul_ofPoint_eq_one G hQ₀deg]
    omega
  have hBdeg : Divisor.degree (G + (-i) • WeilDivisor.ofPoint Q₀ +
      (G + (-i) • WeilDivisor.ofPoint Q₀)) + 2 ≤ Fintype.card κ := by
    rw [degree_add, degree_add_zsmul_ofPoint_eq_one G hQ₀deg]
    omega
  have hcond := schurConductor_goppaEvalCode_eq' hF hex hPinj hP hV1 (coeff_add_eq_zero hV0 hV0)
    hAdeg hBdeg
  have hdiv_eq : G + (-i) • WeilDivisor.ofPoint Q₀ + (G + (-i) • WeilDivisor.ofPoint Q₀) -
      (G + (-i + 1) • WeilDivisor.ofPoint Q₀) = G + (-i - 1) • WeilDivisor.ofPoint Q₀ := by
    rw [add_smul, one_smul, sub_smul, one_smul]
    abel
  have hcond' : Submodule.schurConductor (goppaEvalCode hP hV1)
      (Submodule.schurSquare (goppaEvalCode hP hV0)) = goppaEvalCode hP hVm1 := by
    rw [hsq, hcond]
    exact goppaEvalCode_congr hP hdiv_eq _ _
  refine ⟨hcond', ?_⟩
  rw [hcond', inf_eq_right]
  intro y hy
  obtain ⟨f, rfl⟩ := mem_goppaEvalCode_iff.mp hy
  have hle : G + (-i - 1) • WeilDivisor.ofPoint Q₀ ≤ G + (-i) • WeilDivisor.ofPoint Q₀ :=
    add_le_add le_rfl (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg _) (by omega))
  exact mem_goppaEvalCode_iff.mpr ⟨⟨f.1, riemannRochSpace_mono hle f.2⟩,
    funext fun j ↦ by rw [goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]⟩

/-- **Couvreur–Márquez-Corbella–Pellikaan (2017), Proposition 20 (positive side)**: for
`P : κ → Place k F` disjoint from `Q₀`, if `2g + 1 ≤ deg G + i` and `2(deg G + i) ≤ |κ| - 3`,
then `schurConductor C_L(P, G + (i - 1) Q₀) (C_L(P, G + i Q₀)^(2)) = C_L(P, G + (i + 1) Q₀)`. -/
theorem schurConductor_goppaEvalCode_filtration_pos
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : κ → Place k F} (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1)
    {Q₀ : Place k F} (hQ₀deg : Q₀.degree = 1) (hQ₀ : ∀ j, P j ≠ Q₀)
    {G : Divisor k F} (hG : ∀ j, G.coeff (P j) = 0) {i : ℤ}
    (hlow : 2 * (genus k F : ℤ) + 1 ≤ Divisor.degree G + i)
    (hhigh : 2 * (Divisor.degree G + i) + 3 ≤ Fintype.card κ)
    (hVm1 : ∀ j, (G + (i - 1) • WeilDivisor.ofPoint Q₀).coeff (P j) = 0 := fun j ↦ by
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ₀ j),
        hG j, mul_zero, add_zero])
    (hV0 : ∀ j, (G + i • WeilDivisor.ofPoint Q₀).coeff (P j) = 0 := fun j ↦ by
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ₀ j),
        hG j, mul_zero, add_zero])
    (hVp1 : ∀ j, (G + (i + 1) • WeilDivisor.ofPoint Q₀).coeff (P j) = 0 := fun j ↦ by
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ₀ j),
        hG j, mul_zero, add_zero]) :
    Submodule.schurConductor
        (goppaEvalCode hP hVm1)
        (Submodule.schurSquare (goppaEvalCode hP hV0)) =
      goppaEvalCode hP hVp1 := by
  have hsq_deg : 2 * (genus k F : ℤ) + 1 ≤
      Divisor.degree (G + i • WeilDivisor.ofPoint Q₀) := by
    rw [degree_add_zsmul_ofPoint_eq_one G hQ₀deg]
    omega
  have hsq := schurSquare_goppaEvalCode_eq hF hex hP hV0 hsq_deg (coeff_add_eq_zero hV0 hV0)
  have hAdeg : 2 * (genus k F : ℤ) ≤
      Divisor.degree (G + (i - 1) • WeilDivisor.ofPoint Q₀) := by
    rw [degree_add_zsmul_ofPoint_eq_one G hQ₀deg]
    omega
  have hBdeg : Divisor.degree (G + i • WeilDivisor.ofPoint Q₀ +
      (G + i • WeilDivisor.ofPoint Q₀)) + 3 ≤ Fintype.card κ := by
    rw [degree_add, degree_add_zsmul_ofPoint_eq_one G hQ₀deg]
    omega
  have hcond := schurConductor_goppaEvalCode_eq hF hex hPinj hP hVm1 (coeff_add_eq_zero hV0 hV0)
    hAdeg hBdeg
  have hdiv_eq : G + i • WeilDivisor.ofPoint Q₀ + (G + i • WeilDivisor.ofPoint Q₀) -
      (G + (i - 1) • WeilDivisor.ofPoint Q₀) = G + (i + 1) • WeilDivisor.ofPoint Q₀ := by
    rw [sub_smul, add_smul, one_smul]
    abel
  rw [hsq, hcond]
  exact goppaEvalCode_congr hP hdiv_eq _ _

/-- **Couvreur–Márquez-Corbella–Pellikaan (2017), Proposition 23 (part 1, `U_i`)**: for
`i + j = ℓ`, `2g + 1 ≤ deg G + j`, and `deg G + ℓ ≤ |κ| - 2`,
`schurConductor C_L(P, G + j Q₀) C_L(P, G + ℓ Q₀) = C_L(P, i Q₀)`. -/
theorem schurConductor_goppaEvalCode_filtration_U
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : κ → Place k F} (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1)
    {Q₀ : Place k F} (hQ₀deg : Q₀.degree = 1) (hQ₀ : ∀ j, P j ≠ Q₀)
    {G : Divisor k F} (hG : ∀ j, G.coeff (P j) = 0) {i j l : ℤ} (hsum : i + j = l)
    (hlow : 2 * (genus k F : ℤ) + 1 ≤ Divisor.degree G + j)
    (hhigh : Divisor.degree G + l + 2 ≤ Fintype.card κ)
    (hVj : ∀ m, (G + j • WeilDivisor.ofPoint Q₀).coeff (P m) = 0 := fun m ↦ by
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ₀ m),
        hG m, mul_zero, add_zero])
    (hVl : ∀ m, (G + l • WeilDivisor.ofPoint Q₀).coeff (P m) = 0 := fun m ↦ by
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ₀ m),
        hG m, mul_zero, add_zero])
    (hUi : ∀ m, (i • WeilDivisor.ofPoint Q₀).coeff (P m) = 0 := fun m ↦ by
      rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ₀ m), mul_zero]) :
    Submodule.schurConductor (goppaEvalCode hP hVj) (goppaEvalCode hP hVl) =
      goppaEvalCode hP hUi := by
  have hAdeg : 2 * (genus k F : ℤ) + 1 ≤
      Divisor.degree (G + j • WeilDivisor.ofPoint Q₀) := by
    rw [degree_add_zsmul_ofPoint_eq_one G hQ₀deg]
    omega
  have hBdeg : Divisor.degree (G + l • WeilDivisor.ofPoint Q₀) + 2 ≤ Fintype.card κ := by
    rw [degree_add_zsmul_ofPoint_eq_one G hQ₀deg]
    omega
  have hcond := schurConductor_goppaEvalCode_eq' hF hex hPinj hP hVj hVl hAdeg hBdeg
  have hdiv_eq : G + l • WeilDivisor.ofPoint Q₀ - (G + j • WeilDivisor.ofPoint Q₀) =
      i • WeilDivisor.ofPoint Q₀ := by
    rw [← hsum, add_smul]
    abel
  rw [hcond]
  exact goppaEvalCode_congr hP hdiv_eq _ _

/-- **Couvreur–Márquez-Corbella–Pellikaan (2017), Proposition 23 (part 2, `V_i`)**: for
`i + j = ℓ`, `2g + 1 ≤ j`, and `deg G + ℓ ≤ |κ| - 2`,
`schurConductor C_L(P, j Q₀) C_L(P, G + ℓ Q₀) = C_L(P, G + i Q₀)`. -/
theorem schurConductor_goppaEvalCode_filtration_V
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : κ → Place k F} (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1)
    {Q₀ : Place k F} (hQ₀deg : Q₀.degree = 1) (hQ₀ : ∀ j, P j ≠ Q₀)
    {G : Divisor k F} (hG : ∀ j, G.coeff (P j) = 0) {i j l : ℤ} (hsum : i + j = l)
    (hlow : 2 * (genus k F : ℤ) + 1 ≤ j)
    (hhigh : Divisor.degree G + l + 2 ≤ Fintype.card κ)
    (hUj : ∀ m, (j • WeilDivisor.ofPoint Q₀).coeff (P m) = 0 := fun m ↦ by
      rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ₀ m), mul_zero])
    (hVl : ∀ m, (G + l • WeilDivisor.ofPoint Q₀).coeff (P m) = 0 := fun m ↦ by
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ₀ m),
        hG m, mul_zero, add_zero])
    (hVi : ∀ m, (G + i • WeilDivisor.ofPoint Q₀).coeff (P m) = 0 := fun m ↦ by
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne (hQ₀ m),
        hG m, mul_zero, add_zero]) :
    Submodule.schurConductor (goppaEvalCode hP hUj) (goppaEvalCode hP hVl) =
      goppaEvalCode hP hVi := by
  have hAdeg : 2 * (genus k F : ℤ) + 1 ≤ Divisor.degree (j • WeilDivisor.ofPoint Q₀) := by
    rw [degree_zsmul_ofPoint_eq_one hQ₀deg]
    omega
  have hBdeg : Divisor.degree (G + l • WeilDivisor.ofPoint Q₀) + 2 ≤ Fintype.card κ := by
    rw [degree_add_zsmul_ofPoint_eq_one G hQ₀deg]
    omega
  have hcond := schurConductor_goppaEvalCode_eq' hF hex hPinj hP hUj hVl hAdeg hBdeg
  have hdiv_eq : G + l • WeilDivisor.ofPoint Q₀ - j • WeilDivisor.ofPoint Q₀ =
      G + i • WeilDivisor.ofPoint Q₀ := by
    rw [← hsum, add_smul]
    abel
  rw [hcond]
  exact goppaEvalCode_congr hP hdiv_eq _ _

end PunctureShortenAndFiltration

end TauCeti.Divisor

/-! ### 4. Error-correcting pairs and Goppa decoding -/

namespace Submodule

section ErrorCorrectingPair

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The **error-locating kernel** `{a ∈ A | a * y ∈ B^⊥}` attached to a received vector `y`. -/
def errorLocatorSubmodule (A B : Submodule F (ι → F)) (y : ι → F) :
    Submodule F (ι → F) where
  carrier := {a ∈ A | a * y ∈ B.euclideanDual}
  add_mem' ha hb := ⟨A.add_mem ha.1 hb.1, by rw [add_mul]; exact B.euclideanDual.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨A.zero_mem, by rw [zero_mul]; exact B.euclideanDual.zero_mem⟩
  smul_mem' r a ha :=
    ⟨A.smul_mem r ha.1, by rw [smul_mul_assoc]; exact B.euclideanDual.smul_mem r ha.2⟩

/-- Membership characterization for `Submodule.errorLocatorSubmodule`. -/
@[simp, grind =]
theorem mem_errorLocatorSubmodule {A B : Submodule F (ι → F)} {y a : ι → F} :
    a ∈ errorLocatorSubmodule A B y ↔ a ∈ A ∧ a * y ∈ B.euclideanDual := Iff.rfl

private lemma mul_mem_euclideanDual_of_schurProduct_le
    {C A B : Submodule F (ι → F)} (hle : schurProduct A B ≤ C.euclideanDual)
    {a c : ι → F} (ha : a ∈ A) (hc : c ∈ C) :
    a * c ∈ B.euclideanDual := by
  rw [mem_euclideanDual]
  intro b hb
  have hdot : (a * c) ⬝ᵥ b = (a * b) ⬝ᵥ c := by
    simp only [dotProduct, Pi.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [dotProduct_comm, hdot, dotProduct_comm]
  exact (mem_euclideanDual.mp (hle (mul_mem_schurProduct ha hb))) c hc

variable [DecidableEq F]

/-- A pair `(A, B)` of linear codes in `ι → F` is a **`t`-error-correcting pair** for `C`
(Pellikaan 1992) if `A ★ B ≤ C^⊥`, `t < dim A`, `d(B^⊥) > t`, and `wt(a) + wt(c) > |ι|` for all
nonzero `a ∈ A` and `c ∈ C`. -/
structure IsErrorCorrectingPair (C A B : Submodule F (ι → F)) (t : ℕ) : Prop where
  /-- Componentwise Schur product inclusion `A ★ B ≤ C^⊥`. -/
  schurProduct_le : schurProduct A B ≤ C.euclideanDual
  /-- Dimension bound `t < dim A`. -/
  lt_finrank_left : t < Module.finrank F A
  /-- Dual minimum-weight bound `t < wt(b)` for nonzero `b ∈ B^⊥`. -/
  lt_dual_hammingNorm_right : ∀ b ∈ B.euclideanDual, b ≠ 0 → t < _root_.hammingNorm b
  /-- Weight-sum separation `|ι| < wt(a) + wt(c)` for nonzero `a ∈ A`, `c ∈ C`. -/
  card_lt_hammingNorm_add :
    ∀ a ∈ A, a ≠ 0 → ∀ c ∈ C, c ≠ 0 → Fintype.card ι < _root_.hammingNorm a + _root_.hammingNorm c

/-- Characterization of `IsErrorCorrectingPair`. -/
theorem isErrorCorrectingPair_iff (C A B : Submodule F (ι → F)) (t : ℕ) :
    IsErrorCorrectingPair C A B t ↔
      schurProduct A B ≤ C.euclideanDual ∧
      t < Module.finrank F A ∧
      (∀ b ∈ B.euclideanDual, b ≠ 0 → t < _root_.hammingNorm b) ∧
      (∀ a ∈ A, a ≠ 0 → ∀ c ∈ C, c ≠ 0 →
        Fintype.card ι < _root_.hammingNorm a + _root_.hammingNorm c) :=
  ⟨fun h ↦ ⟨h.schurProduct_le, h.lt_finrank_left, h.lt_dual_hammingNorm_right,
      h.card_lt_hammingNorm_add⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

private lemma hammingNorm_mul_le_right (a e : ι → F) :
    _root_.hammingNorm (a * e) ≤ _root_.hammingNorm e := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.mul_apply] at hi ⊢
  exact right_ne_zero_of_mul hi

/-- Whenever `y = c + e` with `c ∈ C` and `wt(e) ≤ t`, `errorLocatorSubmodule A B y` contains a
nonzero error-locating vector `a ∈ A`. -/
theorem IsErrorCorrectingPair.exists_ne_zero_mem_errorLocatorSubmodule
    {C A B : Submodule F (ι → F)} {t : ℕ} (hecp : IsErrorCorrectingPair C A B t)
    {y c e : ι → F} (hc : c ∈ C) (hy : y = c + e) (he : _root_.hammingNorm e ≤ t) :
    ∃ a ∈ errorLocatorSubmodule A B y, a ≠ 0 := by
  let E : Finset ι := Finset.univ.filter fun i ↦ e i ≠ 0
  let res : ↥A →ₗ[F] (↥E → F) :=
    { toFun := fun a i ↦ a.1 i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcardE : Fintype.card ↥E = _root_.hammingNorm e := by
    rw [Fintype.card_coe]
    rfl
  have hrk := LinearMap.finrank_range_add_finrank_ker res
  have hle_img : Module.finrank F (LinearMap.range res) ≤ t := by
    calc Module.finrank F (LinearMap.range res)
        ≤ Module.finrank F (↥E → F) := Submodule.finrank_le _
      _ = Fintype.card ↥E := Module.finrank_fintype_fun_eq_card F
      _ = _root_.hammingNorm e := hcardE
      _ ≤ t := he
  have hker_pos : 0 < Module.finrank F (LinearMap.ker res) := by
    have := hecp.lt_finrank_left
    omega
  have hker_ne : LinearMap.ker res ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨a, ha_ker, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have ha_zero : ∀ i : ι, e i ≠ 0 → a.1 i = 0 := fun i hi ↦ by
    have := congrFun ha_ker ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    simpa [res] using this
  have hae : a.1 * e = 0 := by
    ext i
    by_cases hei : e i = 0
    · simp only [Pi.mul_apply, Pi.zero_apply, hei, mul_zero]
    · simp only [Pi.mul_apply, Pi.zero_apply, ha_zero i hei, zero_mul]
  have hay : a.1 * y ∈ B.euclideanDual := by
    rw [hy, mul_add, hae, add_zero]
    exact mul_mem_euclideanDual_of_schurProduct_le hecp.schurProduct_le a.2 hc
  exact ⟨a.1, ⟨a.2, hay⟩, fun h0 ↦ ha0 (Subtype.ext h0)⟩

/-- Every `a ∈ errorLocatorSubmodule A B y` annihilates the error `e = y - c` when `wt(e) ≤ t`. -/
theorem IsErrorCorrectingPair.mul_sub_eq_zero_of_mem_errorLocatorSubmodule
    {C A B : Submodule F (ι → F)} {t : ℕ} (hecp : IsErrorCorrectingPair C A B t)
    {y c e a : ι → F} (hc : c ∈ C) (hy : y = c + e) (he : _root_.hammingNorm e ≤ t)
    (ha : a ∈ errorLocatorSubmodule A B y) :
    a * e = 0 := by
  have hac := mul_mem_euclideanDual_of_schurProduct_le hecp.schurProduct_le ha.1 hc
  have hae_dual : a * e ∈ B.euclideanDual := by
    have heq : a * e = a * y - a * c := by rw [hy, mul_add, add_sub_cancel_left]
    rw [heq]
    exact B.euclideanDual.sub_mem ha.2 hac
  by_contra hne
  have hlt := hecp.lt_dual_hammingNorm_right (a * e) hae_dual hne
  have hle := hammingNorm_mul_le_right a e
  omega

/-- For any nonzero `a ∈ A` and any word `y`, there is at most one codeword `c ∈ C` such that
`a * (y - c) = 0`. -/
theorem IsErrorCorrectingPair.eq_of_mul_sub_eq_zero
    {C A B : Submodule F (ι → F)} {t : ℕ} (hecp : IsErrorCorrectingPair C A B t)
    {y a c₁ c₂ : ι → F} (ha : a ∈ A) (ha0 : a ≠ 0)
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (h₁ : a * (y - c₁) = 0) (h₂ : a * (y - c₂) = 0) :
    c₁ = c₂ := by
  classical
  by_contra hne
  have hdiff0 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
  have hmul0 : a * (c₁ - c₂) = 0 := by
    calc a * (c₁ - c₂) = a * (y - c₂) - a * (y - c₁) := by ring
      _ = 0 := by rw [h₂, h₁, sub_zero]
  have hdisj : Disjoint (Finset.univ.filter fun i ↦ a i ≠ 0)
      (Finset.univ.filter fun i ↦ (c₁ - c₂) i ≠ 0) := by
    rw [Finset.disjoint_left]
    intro i hai hci
    rw [Finset.mem_filter] at hai hci
    have hi := congrFun hmul0 i
    rw [Pi.mul_apply, Pi.zero_apply] at hi
    exact hci.2 ((mul_eq_zero.mp hi).resolve_left hai.2)
  have hsum : _root_.hammingNorm a + _root_.hammingNorm (c₁ - c₂) ≤ Fintype.card ι := by
    change (Finset.univ.filter fun i ↦ a i ≠ 0).card +
      (Finset.univ.filter fun i ↦ (c₁ - c₂) i ≠ 0).card ≤ Fintype.card ι
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hlt := hecp.card_lt_hammingNorm_add a ha ha0 (c₁ - c₂) (C.sub_mem hc₁ hc₂) hdiff0
  omega

/-- **Unique `≤ t`-error decoding via an error-correcting pair**: if `y = c₁ + e₁ = c₂ + e₂`
with `c₁, c₂ ∈ C` and `wt(e₁), wt(e₂) ≤ t`, then `c₁ = c₂`. -/
theorem IsErrorCorrectingPair.eq_of_sub_mem_of_hammingNorm_le
    {C A B : Submodule F (ι → F)} {t : ℕ} (hecp : IsErrorCorrectingPair C A B t)
    {y c₁ c₂ : ι → F} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (he₁ : _root_.hammingNorm (y - c₁) ≤ t) (he₂ : _root_.hammingNorm (y - c₂) ≤ t) :
    c₁ = c₂ := by
  obtain ⟨a, ha, ha0⟩ := hecp.exists_ne_zero_mem_errorLocatorSubmodule hc₁
    (by abel : y = c₁ + (y - c₁)) he₁
  have h₁ := hecp.mul_sub_eq_zero_of_mem_errorLocatorSubmodule hc₁ (by abel : y = c₁ + (y - c₁))
    he₁ ha
  have h₂ := hecp.mul_sub_eq_zero_of_mem_errorLocatorSubmodule hc₂ (by abel : y = c₂ + (y - c₂))
    he₂ ha
  exact hecp.eq_of_mul_sub_eq_zero ha.1 ha0 hc₁ hc₂ h₁ h₂

end ErrorCorrectingPair

end Submodule

namespace TauCeti.Divisor

section GoppaECP

variable {k F κ ι : Type*} [Field k] [Field F] [Algebra k F]

/-- **Couvreur–Márquez-Corbella–Pellikaan (2017) error-correcting pair for differential Goppa
codes**: for `C = C_Ω(P, G)`, setting `B = C_L(P, G - (t + g) Q₀)` and `A = (B ★ C)^⊥` yields a
`t`-error-correcting pair for `C`, whenever `2t ≤ d* - g - 1` (`d* = deg G - (2g - 2)`),
`2g ≤ deg(G - (t + g) Q₀)`, and `deg G ≤ |κ| - 3`. -/
theorem isErrorCorrectingPair_goppaDiffCode [PerfectField k] [Fintype κ] [DecidableEq k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : κ → Place k F} (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1)
    {Q₀ : Place k F} (hQ₀deg : Q₀.degree = 1) (hQ₀ : ∀ j, P j ≠ Q₀)
    {G : Divisor k F} (hG : ∀ j, G.coeff (P j) = 0) (t : ℕ)
    (ht_bound : 2 * (t : ℤ) ≤ Divisor.degree G - 3 * (genus k F : ℤ) + 1)
    (h_sub_deg : 2 * (genus k F : ℤ) ≤ Divisor.degree G - ((t : ℤ) + genus k F))
    (h_G_upper : Divisor.degree G + 3 ≤ Fintype.card κ)
    (hB_coeff : ∀ j, (G - ((t : ℤ) + genus k F) • WeilDivisor.ofPoint Q₀).coeff (P j) = 0 :=
      fun j ↦ by
        rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_of_ne (hQ₀ j), hG j, mul_zero, sub_zero]) :
    let B := goppaEvalCode hP hB_coeff
    let C := goppaDiffCode P G
    let A := (Submodule.schurProduct B C).euclideanDual
    Submodule.IsErrorCorrectingPair C A B t := by
  intro B C A
  let m : ℤ := (t : ℤ) + genus k F
  have hQ₀m : ∀ j, (m • WeilDivisor.ofPoint Q₀).coeff (P j) = 0 :=
    coeff_zsmul_ofPoint_of_ne hQ₀ m
  have hA_eq : A = goppaEvalCode hP hQ₀m := by
    dsimp only [A, C, B]
    rw [goppaDiffCode_eq_euclideanDual_goppaEvalCode hF hex hPinj hP hG,
      ← Submodule.schurConductor_euclideanDual, Submodule.euclideanDual_euclideanDual]
    have hcond := schurConductor_goppaEvalCode_eq hF hex hPinj hP hB_coeff hG
      (by
        rw [degree_sub, degree_zsmul_ofPoint_eq_one hQ₀deg]
        exact h_sub_deg)
      h_G_upper
    exact hcond.trans (goppaEvalCode_congr hP (by abel) _ _)
  have hm_lt_card : Divisor.degree (m • WeilDivisor.ofPoint Q₀) < Fintype.card κ := by
    rw [degree_zsmul_ofPoint_eq_one hQ₀deg]
    have hg0 : (0 : ℤ) ≤ genus k F := Int.natCast_nonneg _
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [A]
    rw [← Submodule.schurConductor_euclideanDual]
    exact (Submodule.schurProduct_le_iff_le_schurConductor).mpr le_rfl
  · rw [hA_eq, finrank_goppaEvalCode_of_degree_lt hF hPinj hP _ hm_lt_card]
    have hrr := degree_add_one_sub_genus_le_dim hF (m • WeilDivisor.ofPoint Q₀)
    rw [degree_zsmul_ofPoint_eq_one hQ₀deg] at hrr
    dsimp only [m] at hrr ⊢
    omega
  · intro b hb hb0
    have hbd := degree_sub_two_mul_genus_sub_two_le_hammingNorm_of_mem_goppaDiffCode hF hex hPinj hP
      hB_coeff (by rwa [goppaDiffCode_eq_euclideanDual_goppaEvalCode hF hex hPinj hP hB_coeff]) hb0
    rw [degree_sub, degree_zsmul_ofPoint_eq_one hQ₀deg] at hbd
    omega
  · intro a ha ha0 c hc hc0
    have ha_wt := sub_degree_le_hammingNorm_of_mem_goppaEvalCode hF hPinj hP hQ₀m (hA_eq ▸ ha) ha0
    have hc_wt := degree_sub_two_mul_genus_sub_two_le_hammingNorm_of_mem_goppaDiffCode hF hex hPinj
      hP hG hc hc0
    rw [degree_zsmul_ofPoint_eq_one hQ₀deg] at ha_wt
    dsimp only [m] at ha_wt
    omega

/-- Convenient specialization of `isErrorCorrectingPair_goppaDiffCode` for `1 ≤ t`, where
`2g ≤ deg(G - (t + g) Q₀)` holds automatically from `2t ≤ d* - g - 1`. -/
theorem isErrorCorrectingPair_goppaDiffCode_of_pos [PerfectField k] [Fintype κ] [DecidableEq k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : κ → Place k F} (hPinj : Function.Injective P) (hP : ∀ j, (P j).degree = 1)
    {Q₀ : Place k F} (hQ₀deg : Q₀.degree = 1) (hQ₀ : ∀ j, P j ≠ Q₀)
    {G : Divisor k F} (hG : ∀ j, G.coeff (P j) = 0) {t : ℕ} (ht : 1 ≤ t)
    (ht_bound : 2 * (t : ℤ) ≤ Divisor.degree G - 3 * (genus k F : ℤ) + 1)
    (h_G_upper : Divisor.degree G + 3 ≤ Fintype.card κ)
    (hB_coeff : ∀ j, (G - ((t : ℤ) + genus k F) • WeilDivisor.ofPoint Q₀).coeff (P j) = 0 :=
      fun j ↦ by
        rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_of_ne (hQ₀ j), hG j, mul_zero, sub_zero]) :
    let B := goppaEvalCode hP hB_coeff
    let C := goppaDiffCode P G
    let A := (Submodule.schurProduct B C).euclideanDual
    Submodule.IsErrorCorrectingPair C A B t :=
  isErrorCorrectingPair_goppaDiffCode hF hex hPinj hP hQ₀deg hQ₀ hG t ht_bound (by omega)
    h_G_upper hB_coeff

/-- Unique recovery of a punctured/shortened coordinate: when `2g < deg G`, two words in
`C_L(P, G)^⊥` agreeing outside `i₀` are equal, and if `0 ≤ G` then `c i₀ = -∑ j, c j`. -/
theorem eq_of_restrict_compl_eq_of_two_mul_genus_lt_degree [Fintype ι]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {P : ι → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0)
    (hdeg : 2 * (genus k F : ℤ) < Divisor.degree G)
    {c₁ c₂ : ι → k} (hc₁ : c₁ ∈ (goppaEvalCode hP hG).euclideanDual)
    (hc₂ : c₂ ∈ (goppaEvalCode hP hG).euclideanDual) (i₀ : ι)
    (hagree : ∀ j : ({i₀}ᶜ : Set ι), c₁ j.1 = c₂ j.1) :
    c₁ = c₂ := by
  classical
  by_contra hne
  have hdiff : c₁ - c₂ ∈ goppaDiffCode P G := by
    rw [goppaDiffCode_eq_euclideanDual_goppaEvalCode hF hex hPinj hP hG]
    exact (goppaEvalCode hP hG).euclideanDual.sub_mem hc₁ hc₂
  have hwt := degree_sub_two_mul_genus_sub_two_le_hammingNorm_of_mem_goppaDiffCode hF hex hPinj hP
    hG hdiff (sub_ne_zero.mpr hne)
  have hle1 : _root_.hammingNorm (c₁ - c₂) ≤ 1 := by
    change (Finset.univ.filter fun i ↦ (c₁ - c₂) i ≠ 0).card ≤ 1
    have hsub : (Finset.univ.filter fun i ↦ (c₁ - c₂) i ≠ 0) ⊆ {i₀} := fun i hi ↦ by
      rw [Finset.mem_singleton]
      by_contra hne0
      have hi_val := (Finset.mem_filter.mp hi).2
      exact hi_val (sub_eq_zero.mpr (hagree ⟨i, hne0⟩))
    exact (Finset.card_le_card hsub).trans (by simp)
  omega

/-- When `0 ≤ G`, every word `c ∈ C_L(P, G)^⊥` satisfies `c i₀ = -∑ j : {i₀}ᶜ, c j`. -/
theorem apply_eq_neg_sum_compl_of_mem_euclideanDual [Fintype ι] [DecidableEq ι]
    {P : ι → Place k F} (hP : ∀ i, (P i).degree = 1)
    {G : Divisor k F} (hG : ∀ i, G.coeff (P i) = 0) (hGeff : 0 ≤ G)
    {c : ι → k} (hc : c ∈ (goppaEvalCode hP hG).euclideanDual) (i₀ : ι) :
    c i₀ = -∑ j : ({i₀}ᶜ : Set ι), c j.1 := by
  have h1 : (1 : ι → k) ∈ goppaEvalCode hP hG := by
    rw [mem_goppaEvalCode_iff]
    refine ⟨⟨(1 : F), one_mem_riemannRochSpace_iff.mpr hGeff⟩, funext fun i ↦ ?_⟩
    rw [goppaEvalLinearMap_apply]
    have h1int : (⟨(1 : F), mem_integers_of_mem_riemannRochSpace (hG i)
        (one_mem_riemannRochSpace_iff.mpr hGeff)⟩ : (P i).integers) = 1 := rfl
    rw [h1int, map_one]
    rfl
  have hdot : (1 : ι → k) ⬝ᵥ c = 0 := (Submodule.mem_euclideanDual.mp hc) 1 h1
  simp only [dotProduct, Pi.one_apply, one_mul] at hdot
  rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ i₀)] at hdot
  have herase : ∑ j ∈ Finset.univ.erase i₀, c j = ∑ j : ({i₀}ᶜ : Set ι), c j.1 :=
    Finset.sum_subtype (Finset.univ.erase i₀) (fun x ↦ by simp) c
  rw [herase] at hdot
  exact eq_neg_of_add_eq_zero_left hdot

end GoppaECP

/-! ### 5. Concrete `[Nontrivial]` witness on `RatFunc ℚ` -/

section ConcreteWitness

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

/-- Concrete injective evaluation points `i ↦ (i : ℚ)` on `Fin 5`. -/
@[expose] def ratReedSolomonPointsFin5 (i : Fin 5) : ℚ := (i : ℕ)

/-- Injectivity of `ratReedSolomonPointsFin5`. -/
theorem ratReedSolomonPointsFin5_injective : Function.Injective ratReedSolomonPointsFin5 :=
  fun _ _ hij ↦ Fin.ext (Nat.cast_injective (R := ℚ) hij)

/-- Concrete `[Nontrivial]` witness of Schur square, Schur conductor, and
Couvreur–Márquez-Corbella–Pellikaan (2017) `1`-ECP on `RatFunc ℚ` (`ι = Fin 5`, `m = 1, 2`). -/
theorem nontrivial_goppaFiltration_ratFunc :
    let C₁ := ratFuncReedSolomonCode ratReedSolomonPointsFin5 1
    let C₂ := ratFuncReedSolomonCode ratReedSolomonPointsFin5 2
    Nontrivial C₁ ∧ Nontrivial C₂ ∧
      Submodule.schurSquare C₁ = C₂ ∧
      Submodule.schurConductor C₁ C₂ = C₁ ∧
      Submodule.IsErrorCorrectingPair C₂.euclideanDual
        (Submodule.schurProduct C₁ C₂.euclideanDual).euclideanDual C₁ 1 := by
  intro C₁ C₂
  let P := ratFuncReedSolomonPlace ratReedSolomonPointsFin5
  have hF := IsFunctionField.ratFunc ℚ
  have hex := isIntegrallyClosedIn_ratFunc (k := ℚ)
  have hPinj := ratFuncReedSolomonPlace_injective ratReedSolomonPointsFin5_injective
  have hP := degree_ratFuncReedSolomonPlace ratReedSolomonPointsFin5
  have hQ₀ : ∀ j, P j ≠ Place.infty ℚ := fun j ↦ by
    dsimp only [P]
    rw [ratFuncReedSolomonPlace_def]
    exact Place.adicOfIrreducible_ne_infty _
  have hne1 : C₁ ≠ ⊥ := ratFuncReedSolomonCode_ne_bot ratReedSolomonPointsFin5_injective (by decide)
  have hne2 : C₂ ≠ ⊥ := ratFuncReedSolomonCode_ne_bot ratReedSolomonPointsFin5_injective (by decide)
  have hnt1 : Nontrivial C₁ := Submodule.nontrivial_iff_ne_bot.mpr hne1
  have hnt2 : Nontrivial C₂ := Submodule.nontrivial_iff_ne_bot.mpr hne2
  have hC1 : C₁ = goppaEvalCode hP
      (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace ratReedSolomonPointsFin5 1) := by
    rw [show C₁ = ratFuncReedSolomonCode ratReedSolomonPointsFin5 1 from rfl,
      ratFuncReedSolomonCode_def]
  have hC2 : C₂ = goppaEvalCode hP
      (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace ratReedSolomonPointsFin5 2) := by
    rw [show C₂ = ratFuncReedSolomonCode ratReedSolomonPointsFin5 2 from rfl,
      ratFuncReedSolomonCode_def]
  have hsq : Submodule.schurSquare C₁ = C₂ := by
    have h := schurSquare_goppaEvalCode_eq hF hex hP
      (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace ratReedSolomonPointsFin5 1)
      (by rw [genus_ratFunc, degree_zsmul_ofPoint_eq_one (Place.degree_infty ℚ)]; norm_num)
    rw [hC1, hC2, h]
    exact goppaEvalCode_congr hP (by rw [← add_smul]; norm_num) _ _
  have hcond : Submodule.schurConductor C₁ C₂ = C₁ := by
    have h := schurConductor_goppaEvalCode_eq hF hex hPinj hP
      (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace ratReedSolomonPointsFin5 1)
      (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace ratReedSolomonPointsFin5 2)
      (by rw [genus_ratFunc, degree_zsmul_ofPoint_eq_one (Place.degree_infty ℚ)]; norm_num)
      (by rw [degree_zsmul_ofPoint_eq_one (Place.degree_infty ℚ), Fintype.card_fin]; norm_num)
    rw [hC1, hC2, h]
    exact goppaEvalCode_congr hP (by rw [← sub_smul]; norm_num) _ _
  have hecp : Submodule.IsErrorCorrectingPair C₂.euclideanDual
      (Submodule.schurProduct C₁ C₂.euclideanDual).euclideanDual C₁ 1 := by
    have h := isErrorCorrectingPair_goppaDiffCode hF hex hPinj hP (Place.degree_infty ℚ) hQ₀
      (coeff_zsmul_ofPoint_infty_ratFuncReedSolomonPlace ratReedSolomonPointsFin5 2) 1
      (by rw [genus_ratFunc, degree_zsmul_ofPoint_eq_one (Place.degree_infty ℚ)]; norm_num)
      (by rw [genus_ratFunc, degree_zsmul_ofPoint_eq_one (Place.degree_infty ℚ)]; norm_num)
      (by rw [degree_zsmul_ofPoint_eq_one (Place.degree_infty ℚ), Fintype.card_fin]; norm_num)
    have hB : goppaEvalCode hP (G := (2 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ) -
        ((1 : ℤ) + genus ℚ (RatFunc ℚ)) • WeilDivisor.ofPoint (Place.infty ℚ)) (fun j ↦ by
          rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul,
            WeilDivisor.coeff_ofPoint_of_ne (hQ₀ j), mul_zero, mul_zero, sub_zero]) = C₁ := by
      rw [hC1]
      exact goppaEvalCode_congr hP
        (by rw [genus_ratFunc, Nat.cast_zero, add_zero, ← sub_smul]; norm_num) _ _
    have hC : goppaDiffCode P ((2 : ℤ) • WeilDivisor.ofPoint (Place.infty ℚ)) =
        C₂.euclideanDual := by
      rw [hC2]
      exact goppaDiffCode_eq_euclideanDual_goppaEvalCode hF hex hPinj hP _
    dsimp only at h
    rw [hB, hC] at h
    exact h
  exact ⟨hnt1, hnt2, hsq, hcond, hecp⟩

end ConcreteWitness

end TauCeti.Divisor

end
