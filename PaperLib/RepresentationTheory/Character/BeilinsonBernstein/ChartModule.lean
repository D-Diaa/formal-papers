/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Character.BeilinsonBernstein.RankOne.GlobalSections

/-!
# Rank-One Localized Chart Module Dichotomy and Dominant Annihilator

For `𝔤 = 𝔰𝔩₂(R) = LieAlgebra.SpecialLinear.sl (Fin 2) R`, this module equips the localized
affine chart `R[X]` with its `λ`-twisted `𝔰𝔩₂(R)`-module structure
`PaperLib.RepresentationTheory.Character.BeilinsonBernstein.Sl2ChartModule R lam` via
`sl2ChartLieHom lam` (and its compatible `U_{χ_λ}(𝔰𝔩₂(K))`-module structure over characteristic-zero
fields `K` via `sl2BBGlobalSectionHom lam`), and proves the complete submodule dichotomy and
dominant-integral annihilator theorem under standard Lean axioms:

1. **Localized chart module and bounded-degree submodule (`Sl2ChartModule`,
   `sl2ChartDegreeLeSubmodule`)**: over any commutative ring `R`, `Sl2ChartModule R lam` carries
   compatible `R`-module and `𝔰𝔩₂(R)`-Lie module structures; at `lam = (n : R)`, polynomials of
   degree `≤ n` form an `𝔰𝔩₂(R)`-submodule `sl2ChartDegreeLeSubmodule R n` of free rank `n + 1`
   isomorphic as an `𝔰𝔩₂(R)`-module to `TauCeti.Sl2Std R n`.
2. **Submodule dichotomy over characteristic-zero fields**: over a characteristic-zero field `K`,
   every `𝔰𝔩₂(K)`-submodule of `Sl2ChartModule K lam` is monomial-spanned; `Sl2ChartModule K lam`
   is irreducible if and only if `∀ n : ℕ, lam ≠ (n : K)`, whereas at `lam = (n : K)` its submodule
   lattice has the exact three-element chain `⊥ < sl2ChartDegreeLeSubmodule K n < ⊤`, with both
   `sl2ChartDegreeLeSubmodule K n` and the infinite-dimensional quotient
   `Sl2ChartModule K (n : K) ⧸ sl2ChartDegreeLeSubmodule K n` irreducible over `𝔰𝔩₂(K)`.
3. **Dominant integral annihilator and strict Weyl inclusion**: at `lam = (n : K)`, the two-sided
   annihilator `sl2BBFiniteAnnihilator K n` of `sl2ChartDegreeLeSubmodule K n` inside
   `U_{χ_n}(𝔰𝔩₂(K))` satisfies `⊥ < sl2BBFiniteAnnihilator K n < ⊤`, showing that
   `U_{χ_n}(𝔰𝔩₂(K))` is not a simple ring and `(sl2BBGlobalSectionHom (n : K)).range <
   PaperLib.Polynomial.weylAlgebra K`.

## Main definitions

* `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.Sl2ChartModule`,
  `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.Sl2ChartModule.equivPolynomial`:
  type synonym for `R[X]` carrying the `λ`-twisted `𝔰𝔩₂(R)`-action and its canonical
  `R`-linear identification with `R[X]`.
* `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.sl2ChartDegreeLeSubmodule`,
  `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.sl2StdSignEquiv`,
  `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.sl2ChartDegreeLeLinearEquiv`,
  `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.sl2ChartDegreeLeEquivSl2Std`:
  bounded-degree `𝔰𝔩₂(R)`-submodule at `lam = (n : R)` and its alternating-sign Lie module
  isomorphism onto `TauCeti.Sl2Std R n`.
* `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.sl2BBFiniteActionHom`,
  `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.sl2BBFiniteAnnihilator`:
  global-section action homomorphism on `Polynomial.degreeLE K n` and its two-sided annihilator
  ideal in `U_{χ_n}(𝔰𝔩₂(K))`.

## Main results

* `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.Sl2ChartModule.lie_def`,
  `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.Sl2ChartModule.equivPolynomial_lie`,
  `Sl2ChartModule.centralReduction_smul_def`,
  `Sl2ChartModule.equivPolynomial_centralReduction_smul`,
  `Sl2ChartModule.ιCentralReduction_smul`:
  compatibility of the Lie action and `U_{χ_λ}(𝔰𝔩₂(K))`-action on `Sl2ChartModule`.
* `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.sl2ChartLieHom_mem_degreeLE`,
  `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.finrank_sl2ChartDegreeLeSubmodule`:
  invariance and free rank `n + 1` of `sl2ChartDegreeLeSubmodule R n`.
* `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.monomial_mem_of_mem_support`,
  `isIrreducible_sl2ChartModule_of_forall_ne_natCast`,
  `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.bot_lt_sl2ChartDegreeLeSubmodule`,
  `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.sl2ChartDegreeLeSubmodule_lt_top`,
  `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.isIrreducible_sl2ChartModule_iff`,
  `exists_isIrreducible_and_not_isIrreducible_sl2ChartModule_rat`:
  monomial-support extraction, irreducibility criterion, and rational witnesses.
* `eq_bot_or_eq_sl2ChartDegreeLeSubmodule_or_eq_top`,
  `instIsIrreducibleSl2ChartDegreeLeSubmodule`,
  `instIsIrreducibleQuotientSl2ChartDegreeLeSubmodule`,
  `not_finite_quotient_sl2ChartDegreeLeSubmodule`:
  three-element submodule lattice at dominant integral weights, irreducibility of the
  finite-dimensional submodule and infinite-dimensional quotient, and infinite dimensionality of the
  quotient.
* `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.bot_lt_sl2BBFiniteAnnihilator`,
  `PaperLib.RepresentationTheory.Character.BeilinsonBernstein.sl2BBFiniteAnnihilator_lt_top`,
  `not_isSimpleRing_centralReduction_slTwoWeight_natCast`,
  `range_sl2BBGlobalSectionHom_lt_weylAlgebra`:
  non-simplicity of `U_{χ_n}(𝔰𝔩₂(K))` and strict inclusion in `PaperLib.Polynomial.weylAlgebra K`.

## References

* A. A. Beilinson and J. Bernstein, *Localisation de $\mathfrak{g}$-modules*, C. R. Acad. Sci.
  Paris Sér. I Math. **292** (1981), no. 1, 15–18.
* [J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972] (1972),
  Graduate Texts in Mathematics, Vol. 9, Springer-Verlag, New York-Berlin, §7.2 and §23,
  MR323842.
* K. R. Goodearl and R. B. Warfield, *An Introduction to Noncommutative Noetherian Rings* (2004),
  2nd ed., London Mathematical Society Student Texts, Vol. 61, Cambridge University Press,
  ISBN 0-521-54537-4.
* [N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 1–3*][bourbaki1975] (1998), Elements of
  Mathematics, Springer-Verlag, Berlin, Ch. I–II, ISBN 3-540-64242-0, MR1728312.
* R. Hotta, K. Takeuchi, and T. Tanisaki, *D-Modules, Perverse Sheaves, and Representation Theory*
  (2008), Progress in Mathematics, Vol. 236, Birkhäuser Boston, Chapter 11.

## Tags

Beilinson-Bernstein localization, sl2, polynomial representation, submodule dichotomy,
central reduction, Weyl algebra
-/

public section

namespace PaperLib.RepresentationTheory.Character.BeilinsonBernstein

open _root_.Polynomial _root_.Algebra _root_.UniversalEnvelopingAlgebra _root_.LieAlgebra
  _root_.LieAlgebra.SpecialLinear PaperLib.LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Localized rank-one chart module `R[X]` equipped with the `λ`-twisted `𝔰𝔩₂(R)`-action via
`sl2ChartLieHom lam` as a type synonym. -/
@[expose]
def Sl2ChartModule (R : Type*) [CommRing R] (lam : R) : Type _ := Function.const R R[X] lam

section Sl2ChartModuleCommRing

variable (R : Type*) [CommRing R] (lam : R)

/-- Additive commutative group structure on `Sl2ChartModule R lam` inherited from `R[X]`. -/
noncomputable instance instAddCommGroupSl2ChartModule : AddCommGroup (Sl2ChartModule R lam) :=
  inferInstanceAs (AddCommGroup R[X])

/-- `R`-module structure on `Sl2ChartModule R lam` inherited from `R[X]`. -/
noncomputable instance instModuleSl2ChartModule : Module R (Sl2ChartModule R lam) :=
  inferInstanceAs (Module R R[X])

/-- Over a nontrivial ring `R`, `Sl2ChartModule R lam` is nontrivial. -/
instance instNontrivialSl2ChartModule [Nontrivial R] : Nontrivial (Sl2ChartModule R lam) :=
  inferInstanceAs (Nontrivial R[X])

/-- Canonical `R`-linear identification `Sl2ChartModule R lam ≃ₗ[R] R[X]`. -/
noncomputable def Sl2ChartModule.equivPolynomial : Sl2ChartModule R lam ≃ₗ[R] R[X] :=
  LinearEquiv.refl R R[X]

/-- `LieRingModule` structure on `Sl2ChartModule R lam` via `sl2ChartLieHom lam`. -/
noncomputable instance instLieRingModuleSl2ChartModule :
    LieRingModule (SpecialLinear.sl (Fin 2) R) (Sl2ChartModule R lam) :=
  LieRingModule.compLieHom R[X] (sl2ChartLieHom lam)

/-- `LieModule` structure on `Sl2ChartModule R lam` via `sl2ChartLieHom lam`. -/
instance instLieModuleSl2ChartModule :
    LieModule R (SpecialLinear.sl (Fin 2) R) (Sl2ChartModule R lam) :=
  LieModule.compLieHom R[X] (sl2ChartLieHom lam)

variable {R lam} in
/-- Explicit formula for the `𝔰𝔩₂(R)`-Lie bracket on `Sl2ChartModule R lam`. -/
theorem Sl2ChartModule.lie_def (x : SpecialLinear.sl (Fin 2) R) (p : R[X]) :
    ⁅x, (Sl2ChartModule.equivPolynomial R lam).symm p⁆ =
      (Sl2ChartModule.equivPolynomial R lam).symm (sl2ChartLieHom lam x p) :=
  LieRingModule.compLieHom_apply R[X] (sl2ChartLieHom lam) x p

variable {R lam} in
/-- Action of `Sl2ChartModule.equivPolynomial` on the `𝔰𝔩₂(R)`-Lie bracket. -/
theorem Sl2ChartModule.equivPolynomial_lie (x : SpecialLinear.sl (Fin 2) R)
    (v : Sl2ChartModule R lam) :
    Sl2ChartModule.equivPolynomial R lam ⁅x, v⁆ =
      sl2ChartLieHom lam x (Sl2ChartModule.equivPolynomial R lam v) :=
  LieRingModule.compLieHom_apply R[X] (sl2ChartLieHom lam) x
    (Sl2ChartModule.equivPolynomial R lam v)

end Sl2ChartModuleCommRing

section CentralReductionModuleInstance

variable {K : Type} [Field K] [CharZero K] (lam : K)

/-- Canonical `U_{χ_λ}(𝔰𝔩₂(K))`-module structure on `Sl2ChartModule K lam`. -/
noncomputable instance instCentralReductionModuleSl2ChartModule :
    Module (PaperLib.Algebra.CentralReduction
      (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight lam)))
      (Sl2ChartModule K lam) :=
  Module.compHom K[X] (sl2BBGlobalSectionHom lam).toRingHom

/-- Scalar-tower compatibility between `K` and `U_{χ_λ}(𝔰𝔩₂(K))` on `Sl2ChartModule K lam`. -/
instance instIsScalarTowerCentralReductionSl2ChartModule :
    IsScalarTower K (PaperLib.Algebra.CentralReduction
      (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight lam)))
      (Sl2ChartModule K lam) where
  smul_assoc r c p := by
    let p' : K[X] := p
    change sl2BBGlobalSectionHom lam (r • c) p' = r • sl2BBGlobalSectionHom lam c p'
    rw [map_smul, LinearMap.smul_apply]

variable {lam} in
/-- Explicit `U_{χ_λ}(𝔰𝔩₂(K))`-scalar multiplication formula on `Sl2ChartModule K lam` via
`sl2BBGlobalSectionHom lam`. -/
theorem Sl2ChartModule.centralReduction_smul_def
    (c : PaperLib.Algebra.CentralReduction
      (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight lam)))
    (p : K[X]) :
    c • (Sl2ChartModule.equivPolynomial K lam).symm p =
      (Sl2ChartModule.equivPolynomial K lam).symm (sl2BBGlobalSectionHom lam c p) := by rfl

variable {lam} in
/-- Action of `Sl2ChartModule.equivPolynomial` on `U_{χ_λ}(𝔰𝔩₂(K))`-scalar multiplication. -/
theorem Sl2ChartModule.equivPolynomial_centralReduction_smul
    (c : PaperLib.Algebra.CentralReduction
      (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight lam)))
    (v : Sl2ChartModule K lam) :
    Sl2ChartModule.equivPolynomial K lam (c • v) =
      sl2BBGlobalSectionHom lam c (Sl2ChartModule.equivPolynomial K lam v) := by rfl

variable {lam} in
/-- Compatibility of the `U_{χ_λ}(𝔰𝔩₂(K))`-action on `Sl2ChartModule K lam` with its `𝔰𝔩₂(K)`-Lie
bracket on canonical generators `ιCentralReduction`. -/
@[simp, grind =]
theorem Sl2ChartModule.ιCentralReduction_smul (x : SpecialLinear.sl (Fin 2) K)
    (v : Sl2ChartModule K lam) :
    PaperLib.UniversalEnvelopingAlgebra.ιCentralReduction
        (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight lam)) x •
        v = ⁅x, v⁆ := by
  set p : K[X] := Sl2ChartModule.equivPolynomial K lam v
  have hv : v = (Sl2ChartModule.equivPolynomial K lam).symm p := rfl
  rw [hv, Sl2ChartModule.centralReduction_smul_def, sl2BBGlobalSectionHom_ιCentralReduction,
    Sl2ChartModule.lie_def]

end CentralReductionModuleInstance

section DegreeLeSubmodule

private theorem mem_degreeLE_iff_coeff_zero_of_lt {R : Type*} [CommRing R] (n : ℕ) (q : R[X]) :
    (∀ m : ℕ, n < m → q.coeff m = 0) ↔ q ∈ Polynomial.degreeLE R n := by
  rw [Polynomial.mem_degreeLE, Polynomial.degree_le_iff_coeff_zero]
  exact forall_congr' fun _ ↦ ⟨fun h hm ↦ h (WithBot.coe_lt_coe.mp hm),
    fun h hm ↦ h (WithBot.coe_lt_coe.mpr hm)⟩

variable (R : Type*) [CommRing R] (n : ℕ)

/-- At `lam = (n : R)`, `Polynomial.degreeLE R n` is invariant under `sl2ChartLieHom (n : R)`. -/
theorem sl2ChartLieHom_mem_degreeLE (x : SpecialLinear.sl (Fin 2) R) {p : R[X]}
    (hp : p ∈ Polynomial.degreeLE R n) : sl2ChartLieHom (n : R) x p ∈ Polynomial.degreeLE R n := by
  have hp' := (mem_degreeLE_iff_coeff_zero_of_lt n p).mpr hp
  have hE := (mem_degreeLE_iff_coeff_zero_of_lt n (sl2ChartE p)).mp fun m hm ↦ by
    rw [coeff_sl2ChartE, hp' (m + 1) (by omega), mul_zero, neg_zero]
  have hH := (mem_degreeLE_iff_coeff_zero_of_lt n (sl2ChartH (n : R) p)).mp fun m hm ↦ by
    rw [coeff_sl2ChartH, hp' m hm, mul_zero]
  have hF := (mem_degreeLE_iff_coeff_zero_of_lt n (sl2ChartF (n : R) p)).mp fun m hm ↦ by
    rcases m with _ | m'
    · omega
    · rw [coeff_sl2ChartF_succ]
      rcases eq_or_ne m' n with rfl | hne
      · simp
      · rw [hp' m' (by omega), mul_zero]
  rw [TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle x (zero_ne_one' (Fin 2)),
    map_add, map_add, map_smul, map_smul, map_smul, sl2ChartLieHom_single_zero_one,
    sl2ChartLieHom_single_one_zero, sl2ChartLieHom_singleSubSingle_zero_one]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hE)
    (Submodule.smul_mem _ _ hF)) (Submodule.smul_mem _ _ hH)

/-- At `lam = (n : R)`, polynomials of degree `≤ n` form an `𝔰𝔩₂(R)`-Lie submodule `R[X]_{≤ n}`. -/
noncomputable def sl2ChartDegreeLeSubmodule :
    LieSubmodule R (SpecialLinear.sl (Fin 2) R) (Sl2ChartModule R (n : R)) where
  __ := Polynomial.degreeLE R n
  lie_mem {x _} hp := sl2ChartLieHom_mem_degreeLE R n x hp

variable {R n} in
/-- Membership characterization for `sl2ChartDegreeLeSubmodule R n` via
`Polynomial.degreeLE R n`. -/
@[simp, grind =] theorem mem_sl2ChartDegreeLeSubmodule_iff {p : Sl2ChartModule R (n : R)} :
    p ∈ sl2ChartDegreeLeSubmodule R n ↔
      Sl2ChartModule.equivPolynomial R (n : R) p ∈ Polynomial.degreeLE R n := Iff.rfl

/-- Alternating-sign coordinate equivalence `(Fin (n + 1) → R) ≃ₗ[R] TauCeti.Sl2Std R n`. -/
def sl2StdSignEquiv : (Fin (n + 1) → R) ≃ₗ[R] TauCeti.Sl2Std R n where
  toFun v i := (-1 : R) ^ (i : ℕ) * v i
  invFun v i := (-1 : R) ^ (i : ℕ) * v i
  map_add' v w := by
    funext i
    change (-1 : R) ^ (i : ℕ) * (v i + w i) = (-1 : R) ^ (i : ℕ) * v i + (-1 : R) ^ (i : ℕ) * w i
    ring
  map_smul' c v := by
    funext i; change (-1 : R) ^ (i : ℕ) * (c * v i) = c * ((-1 : R) ^ (i : ℕ) * v i); ring
  left_inv v := by
    funext i; change (-1 : R) ^ (i : ℕ) * ((-1 : R) ^ (i : ℕ) * v i) = v i
    rw [← mul_assoc, ← mul_pow, show (-1 : R) * -1 = 1 by ring, one_pow, one_mul]
  right_inv v := by
    funext i; change (-1 : R) ^ (i : ℕ) * ((-1 : R) ^ (i : ℕ) * v i) = v i
    rw [← mul_assoc, ← mul_pow, show (-1 : R) * -1 = 1 by ring, one_pow, one_mul]

/-- Coordinate formula for `sl2StdSignEquiv R n`. -/
@[simp, grind =] theorem sl2StdSignEquiv_apply (v : Fin (n + 1) → R) (i : Fin (n + 1)) :
    sl2StdSignEquiv R n v i = (-1 : R) ^ (i : ℕ) * v i := by rfl

/-- Coordinate formula for `(sl2StdSignEquiv R n).symm`. -/
@[simp, grind =] theorem sl2StdSignEquiv_symm_apply (v : TauCeti.Sl2Std R n) (i : Fin (n + 1)) :
    (sl2StdSignEquiv R n).symm v i = (-1 : R) ^ (i : ℕ) * v i := by rfl

/-- Underlying `R`-linear isomorphism `sl2ChartDegreeLeSubmodule R n ≃ₗ[R] TauCeti.Sl2Std R n`. -/
noncomputable def sl2ChartDegreeLeLinearEquiv :
    sl2ChartDegreeLeSubmodule R n ≃ₗ[R] TauCeti.Sl2Std R n :=
  ((LinearEquiv.ofEq (Polynomial.degreeLE R n) (Polynomial.degreeLT R (n + 1))
    (Polynomial.degreeLT_succ_eq_degreeLE (R := R) (n := n)).symm).trans
    (Polynomial.degreeLTEquiv R (n + 1))).trans (sl2StdSignEquiv R n)

/-- Explicit `R`-Lie module isomorphism
`sl2ChartDegreeLeSubmodule R n ≃ₗ⁅R,SpecialLinear.sl (Fin 2) R⁆ TauCeti.Sl2Std R n`. -/
noncomputable def sl2ChartDegreeLeEquivSl2Std :
    sl2ChartDegreeLeSubmodule R n ≃ₗ⁅R,SpecialLinear.sl (Fin 2) R⁆ TauCeti.Sl2Std R n :=
  { sl2ChartDegreeLeLinearEquiv R n with
    map_lie' := fun {x v} ↦ by
      let φ := sl2ChartDegreeLeLinearEquiv R n
      let pv : R[X] := Sl2ChartModule.equivPolynomial R (n : R) v.1
      have happly : ∀ (w : sl2ChartDegreeLeSubmodule R n) (i : Fin (n + 1)),
          φ w i = (-1 : R) ^ (i : ℕ) *
            (Sl2ChartModule.equivPolynomial R (n : R) w.1).coeff (i : ℕ) := fun _ _ ↦ rfl
      have hbr : ∀ z : SpecialLinear.sl (Fin 2) R,
          Sl2ChartModule.equivPolynomial R (n : R) (⁅z, v⁆ : sl2ChartDegreeLeSubmodule R n).1 =
            sl2ChartLieHom (n : R) z pv := fun z ↦
        Sl2ChartModule.equivPolynomial_lie z v.1
      have hcheck : ∀ y : SpecialLinear.sl (Fin 2) R,
          (y = TauCeti.slFinTwoBasis R 0 ∨ y = TauCeti.slFinTwoBasis R 1 ∨
            y = TauCeti.slFinTwoBasis R 2) → φ ⁅y, v⁆ = ⁅y, φ v⁆ := by
        rintro y (rfl | rfl | rfl)
        · funext i
          have hi : pv.coeff (n + 1) = 0 := Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_le_of_lt (Polynomial.mem_degreeLE.mp v.2)
              (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))
          rw [happly, hbr, sl2ChartLieHom_slFinTwoBasis_zero,
            TauCeti.Sl2Std.lie_slFinTwoBasis_zero, coeff_sl2ChartE]
          by_cases hlt : (i : ℕ) < n
          · simp only [TauCeti.Sl2Std.raise_apply, hlt, ↓reduceDIte, happly, pv,
              pow_succ (-1 : R) (i : ℕ)]; ring
          · have hin : (i : ℕ) = n := by omega
            simp [TauCeti.Sl2Std.raise_apply, hin, hi]
        · funext i
          rw [happly, hbr, sl2ChartLieHom_slFinTwoBasis_one, TauCeti.Sl2Std.lie_slFinTwoBasis_one]
          rcases i with ⟨_ | k, hk⟩
          · simp [TauCeti.Sl2Std.lower_apply]
          · simp only [TauCeti.Sl2Std.lower_apply, Nat.succ_pos', ↓reduceDIte, happly, pv,
              Nat.add_sub_cancel, coeff_sl2ChartF_succ, pow_succ (-1 : R) k, Nat.cast_add,
              Nat.cast_one]; ring
        · funext i
          rw [happly, hbr, sl2ChartLieHom_slFinTwoBasis_two, TauCeti.Sl2Std.lie_slFinTwoBasis_two,
            TauCeti.Sl2Std.diag_apply, happly, coeff_sl2ChartH]
          change _ = ((n : R) - 2 * (i : R)) * ((-1 : R) ^ (i : ℕ) * pv.coeff (i : ℕ)); ring
      change φ ⁅x, v⁆ = ⁅x, φ v⁆
      rw [TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle x (zero_ne_one' (Fin 2)),
        ← TauCeti.slFinTwoBasis_zero R, ← TauCeti.slFinTwoBasis_one R,
        ← TauCeti.slFinTwoBasis_two R]
      simp only [add_lie, smul_lie, map_add, map_smul, hcheck _ (.inl rfl),
        hcheck _ (.inr (.inl rfl)), hcheck _ (.inr (.inr rfl))] }

/-- Coordinate formula for `sl2ChartDegreeLeLinearEquiv R n`. -/
@[simp, grind =] theorem sl2ChartDegreeLeLinearEquiv_apply
    (w : sl2ChartDegreeLeSubmodule R n) (i : Fin (n + 1)) :
    sl2ChartDegreeLeLinearEquiv R n w i =
      (-1 : R) ^ (i : ℕ) * (Sl2ChartModule.equivPolynomial R (n : R) w.1).coeff (i : ℕ) := by rfl

/-- Coordinate formula for `sl2ChartDegreeLeEquivSl2Std R n`. -/
@[simp, grind =] theorem sl2ChartDegreeLeEquivSl2Std_apply
    (w : sl2ChartDegreeLeSubmodule R n) (i : Fin (n + 1)) :
    sl2ChartDegreeLeEquivSl2Std R n w i =
      (-1 : R) ^ (i : ℕ) * (Sl2ChartModule.equivPolynomial R (n : R) w.1).coeff (i : ℕ) := by rfl

/-- The underlying `R`-linear equivalence of `sl2ChartDegreeLeEquivSl2Std R n` is
`sl2ChartDegreeLeLinearEquiv R n`. -/
@[simp] theorem coe_sl2ChartDegreeLeEquivSl2Std_toLinearEquiv :
    (sl2ChartDegreeLeEquivSl2Std R n).toLinearEquiv = sl2ChartDegreeLeLinearEquiv R n := by rfl

/-- `sl2ChartDegreeLeSubmodule R n` is a free `R`-module. -/
instance instModuleFreeSl2ChartDegreeLeSubmodule :
    Module.Free R (sl2ChartDegreeLeSubmodule R n) :=
  Module.Free.of_equiv (sl2ChartDegreeLeEquivSl2Std R n).toLinearEquiv.symm

/-- `sl2ChartDegreeLeSubmodule R n` is a finite `R`-module. -/
instance instModuleFiniteSl2ChartDegreeLeSubmodule :
    Module.Finite R (sl2ChartDegreeLeSubmodule R n) :=
  Module.Finite.equiv (sl2ChartDegreeLeEquivSl2Std R n).toLinearEquiv.symm

variable {R} in
/-- `sl2ChartDegreeLeSubmodule R n` has free rank `n + 1` under `[StrongRankCondition R]`. -/
theorem finrank_sl2ChartDegreeLeSubmodule [StrongRankCondition R] :
    Module.finrank R (sl2ChartDegreeLeSubmodule R n) = n + 1 := by
  rw [(sl2ChartDegreeLeEquivSl2Std R n).toLinearEquiv.finrank_eq]; exact Module.finrank_fin_fun R

end DegreeLeSubmodule

section SubmoduleDichotomy

section FieldBase

variable {K : Type*} [Field K]

private theorem monomial_succ_mem_of_ne {lam : K}
    {W : LieSubmodule K (SpecialLinear.sl (Fin 2) K) (Sl2ChartModule K lam)} {k : ℕ}
    (hk : (Sl2ChartModule.equivPolynomial K lam).symm (Polynomial.X ^ k) ∈ W)
    (hne : (k : K) ≠ lam) :
    (Sl2ChartModule.equivPolynomial K lam).symm (Polynomial.X ^ (k + 1)) ∈ W := by
  have hlie := W.lie_mem (x := TauCeti.slFinTwoBasis K 1) hk
  rw [Sl2ChartModule.lie_def, sl2ChartLieHom_slFinTwoBasis_one, sl2ChartF_X_pow, map_smul] at hlie
  have hsmul := W.smul_mem ((k : K) - lam)⁻¹ hlie
  rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hsmul

private theorem eq_top_of_forall_monomial_mem {lam : K}
    {W : LieSubmodule K (SpecialLinear.sl (Fin 2) K) (Sl2ChartModule K lam)}
    (h : ∀ k : ℕ, (Sl2ChartModule.equivPolynomial K lam).symm (Polynomial.X ^ k) ∈ W) : W = ⊤ := by
  rw [_root_.eq_top_iff]; intro v _
  set p : K[X] := Sl2ChartModule.equivPolynomial K lam v
  change (Sl2ChartModule.equivPolynomial K lam).symm p ∈ W
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact W.add_mem hf hg
  | monomial k r => rw [← C_mul_X_pow_eq_monomial, C_mul', map_smul]; exact W.smul_mem r (h k)

/-- `sl2ChartDegreeLeSubmodule K n` is strictly larger than `⊥`. -/
theorem bot_lt_sl2ChartDegreeLeSubmodule (n : ℕ) : ⊥ < sl2ChartDegreeLeSubmodule K n := by
  rw [bot_lt_iff_ne_bot]; intro hbot
  have h1 : (Sl2ChartModule.equivPolynomial K (n : K)).symm 1 ∈ sl2ChartDegreeLeSubmodule K n :=
    Polynomial.mem_degreeLE.mpr
      (le_trans Polynomial.degree_one_le (WithBot.coe_le_coe.mpr (Nat.zero_le n)))
  rw [hbot, LieSubmodule.mem_bot] at h1
  exact one_ne_zero ((Sl2ChartModule.equivPolynomial K (n : K)).symm.map_eq_zero_iff.mp h1)

/-- `sl2ChartDegreeLeSubmodule K n` is strictly smaller than `⊤`. -/
theorem sl2ChartDegreeLeSubmodule_lt_top (n : ℕ) : sl2ChartDegreeLeSubmodule K n < ⊤ := by
  rw [lt_top_iff_ne_top]; intro htop
  have hmem : (Sl2ChartModule.equivPolynomial K (n : K)).symm (Polynomial.X ^ (n + 1)) ∈
      sl2ChartDegreeLeSubmodule K n := htop ▸ LieSubmodule.mem_top _
  rw [mem_sl2ChartDegreeLeSubmodule_iff, LinearEquiv.apply_symm_apply, Polynomial.mem_degreeLE,
    Polynomial.degree_X_pow] at hmem
  exact Nat.not_succ_le_self n (WithBot.coe_le_coe.mp hmem)

/-- The quotient `Sl2ChartModule K (n : K) ⧸ sl2ChartDegreeLeSubmodule K n` is not module-finite. -/
theorem not_finite_quotient_sl2ChartDegreeLeSubmodule (n : ℕ) :
    ¬ Module.Finite K (Sl2ChartModule K (n : K) ⧸ sl2ChartDegreeLeSubmodule K n) := fun hfin ↦ by
  have : Module.Finite K (sl2ChartDegreeLeSubmodule K n).toSubmodule :=
    instModuleFiniteSl2ChartDegreeLeSubmodule K n
  have : Module.Finite K
      (Sl2ChartModule K (n : K) ⧸ (sl2ChartDegreeLeSubmodule K n).toSubmodule) := hfin
  have : Module.Finite K (Sl2ChartModule K (n : K)) :=
    Module.Finite.of_submodule_quotient (sl2ChartDegreeLeSubmodule K n).toSubmodule
  exact Polynomial.not_finite (Module.Finite.equiv (Sl2ChartModule.equivPolynomial K (n : K)))

end FieldBase

section CharZeroDichotomy

variable {K : Type*} [Field K] [CharZero K]

/-- Every `𝔰𝔩₂(K)`-submodule `W` of `Sl2ChartModule K lam` contains each monomial `X^k` in the
support of any `p ∈ W`. -/
theorem monomial_mem_of_mem_support {lam : K}
    {W : LieSubmodule K (SpecialLinear.sl (Fin 2) K) (Sl2ChartModule K lam)} {p : K[X]}
    (hp : (Sl2ChartModule.equivPolynomial K lam).symm p ∈ W) {k : ℕ} (hk : k ∈ p.support) :
    (Sl2ChartModule.equivPolynomial K lam).symm (Polynomial.X ^ k) ∈ W := by
  classical
  suffices ∀ c : ℕ, ∀ q : K[X], q.support.card = c →
      (Sl2ChartModule.equivPolynomial K lam).symm q ∈ W → ∀ j ∈ q.support,
        (Sl2ChartModule.equivPolynomial K lam).symm (Polynomial.X ^ j) ∈ W from
    this p.support.card p rfl hp k hk
  intro c; induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro q hcard hq j hj; by_cases hsub : q.support ⊆ {j}
    · -- Step 1: single-monomial support reduces by scalar inversion.
      have heq : q = q.coeff j • Polynomial.X ^ j := by
        ext m; rw [AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow, smul_eq_mul]
        split_ifs with hmj
        · subst hmj; rw [mul_one]
        · rw [mul_zero]; by_contra hne
          exact hmj (Finset.mem_singleton.mp (hsub (mem_support_iff.mpr hne)))
      set c₀ : K := q.coeff j
      have hmem := W.smul_mem c₀⁻¹ hq
      have hq' : c₀⁻¹ • q = Polynomial.X ^ j := by
        rw [heq, smul_smul, inv_mul_cancel₀ (mem_support_iff.mp hj), one_smul]
      rwa [← map_smul, hq'] at hmem
    · -- Step 2: eliminate another support monomial via `H_λ - (λ - 2m) id`.
      obtain ⟨m, hm, hmj⟩ := Finset.not_subset.mp hsub; rw [Finset.mem_singleton] at hmj
      let q' : K[X] := sl2ChartH lam q - (lam - 2 * (m : K)) • q
      have hq'_mem : (Sl2ChartModule.equivPolynomial K lam).symm q' ∈ W := by
        have hH : (Sl2ChartModule.equivPolynomial K lam).symm (sl2ChartH lam q) ∈ W := by
          rw [← sl2ChartLieHom_slFinTwoBasis_two, ← Sl2ChartModule.lie_def]; exact W.lie_mem hq
        rw [map_sub, map_smul]; exact W.sub_mem hH (W.smul_mem _ hq)
      have hcoeff : ∀ r : ℕ, q'.coeff r = 2 * ((m : K) - (r : K)) * q.coeff r := fun r ↦ by
        simp only [q', coeff_sub, coeff_sl2ChartH, AddMonoidAlgebra.coeff_smul_apply,
          smul_eq_mul]
        ring
      have hsupp : q'.support ⊆ q.support.erase m := fun r hr ↦ by
        rw [mem_support_iff, hcoeff] at hr
        exact Finset.mem_erase.mpr ⟨fun hrm ↦ hr (by subst hrm; simp),
          mem_support_iff.mpr (right_ne_zero_of_mul hr)⟩
      have hlt : q'.support.card < c :=
        (Finset.card_le_card hsupp).trans_lt (hcard ▸ Finset.card_erase_lt_of_mem hm)
      have hj' : j ∈ q'.support := mem_support_iff.mpr <| (hcoeff j).symm ▸ mul_ne_zero
        (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hmj)))
        (mem_support_iff.mp hj)
      exact ih q'.support.card hlt q' rfl hq'_mem j hj'

private theorem monomial_le_mem_of_monomial_mem {lam : K}
    {W : LieSubmodule K (SpecialLinear.sl (Fin 2) K) (Sl2ChartModule K lam)} {k : ℕ}
    (hk : (Sl2ChartModule.equivPolynomial K lam).symm (Polynomial.X ^ k) ∈ W) :
    ∀ j ≤ k, (Sl2ChartModule.equivPolynomial K lam).symm (Polynomial.X ^ j) ∈ W := by
  induction k with
  | zero => intro j hj; rw [Nat.le_zero.mp hj]; exact hk
  | succ k ih =>
    have hlie := W.lie_mem (x := TauCeti.slFinTwoBasis K 0) hk
    rw [Sl2ChartModule.lie_def, sl2ChartLieHom_slFinTwoBasis_zero, sl2ChartE_X_pow,
      Nat.add_sub_cancel, map_smul] at hlie
    have hc : (-((k + 1 : ℕ) : K)) ≠ 0 :=
      neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    have hsmul := W.smul_mem (-((k + 1 : ℕ) : K))⁻¹ hlie
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsmul
    exact fun j hj ↦ (Nat.of_le_succ hj).elim (ih hsmul j) (· ▸ hk)

/-- If `∀ n : ℕ, lam ≠ (n : K)`, then `Sl2ChartModule K lam` is irreducible over `𝔰𝔩₂(K)`. -/
theorem isIrreducible_sl2ChartModule_of_forall_ne_natCast {lam : K}
    (hlam : ∀ n : ℕ, lam ≠ (n : K)) :
    LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K) (Sl2ChartModule K lam) := by
  refine LieModule.IsIrreducible.mk fun W hW ↦ ?_
  obtain ⟨v, hvW, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((LieSubmodule.toSubmodule_eq_bot W).not.mpr hW)
  obtain ⟨k₀, hk₀⟩ := Polynomial.support_nonempty.mpr
    ((Sl2ChartModule.equivPolynomial K lam).map_ne_zero_iff.mpr hv0)
  have h1 := monomial_le_mem_of_monomial_mem (monomial_mem_of_mem_support hvW hk₀) 0 (Nat.zero_le _)
  refine eq_top_of_forall_monomial_mem fun m ↦ ?_
  induction m with
  | zero => exact h1
  | succ m ih => exact monomial_succ_mem_of_ne ih (hlam m).symm

/-- `Sl2ChartModule K lam` is irreducible over `𝔰𝔩₂(K)` iff `∀ n : ℕ, lam ≠ (n : K)`. -/
theorem isIrreducible_sl2ChartModule_iff {lam : K} :
    LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K) (Sl2ChartModule K lam) ↔
      ∀ n : ℕ, lam ≠ (n : K) := by
  refine ⟨fun hirr n hn ↦ ?_, isIrreducible_sl2ChartModule_of_forall_ne_natCast⟩
  subst hn; exact (sl2ChartDegreeLeSubmodule_lt_top (K := K) n).ne
    ((hirr.eq_bot_or_eq_top (sl2ChartDegreeLeSubmodule K n)).resolve_left
      (bot_lt_sl2ChartDegreeLeSubmodule (K := K) n).ne')

/-- Nontrivial irreducibility (`lam = -1`) and reducibility (`lam = 0`) witnesses over `ℚ`. -/
theorem exists_isIrreducible_and_not_isIrreducible_sl2ChartModule_rat :
    (∃ lam : ℚ, LieModule.IsIrreducible ℚ (SpecialLinear.sl (Fin 2) ℚ) (Sl2ChartModule ℚ lam)) ∧
      ∃ lam : ℚ,
        ¬ LieModule.IsIrreducible ℚ (SpecialLinear.sl (Fin 2) ℚ) (Sl2ChartModule ℚ lam) :=
  ⟨⟨-1, isIrreducible_sl2ChartModule_iff.mpr
      fun n ↦ ne_of_lt (lt_of_lt_of_le (by norm_num : (-1 : ℚ) < 0) (Nat.cast_nonneg n))⟩,
    ⟨0, fun h ↦ isIrreducible_sl2ChartModule_iff.mp h 0 (by simp)⟩⟩

private theorem eq_top_of_exists_gt_monomial_mem {n : ℕ}
    {W : LieSubmodule K (SpecialLinear.sl (Fin 2) K) (Sl2ChartModule K (n : K))}
    (hgt : ∃ k : ℕ, n < k ∧
      (Sl2ChartModule.equivPolynomial K (n : K)).symm (Polynomial.X ^ k) ∈ W) : W = ⊤ := by
  obtain ⟨k, hnk, hkW⟩ := hgt
  have hsucc := monomial_le_mem_of_monomial_mem hkW (n + 1) hnk
  have hge : ∀ d : ℕ,
      (Sl2ChartModule.equivPolynomial K (n : K)).symm (Polynomial.X ^ (n + 1 + d)) ∈ W :=
    fun d ↦ by
      induction d with
      | zero => simpa using hsucc
      | succ m' ih =>
        exact monomial_succ_mem_of_ne ih
          (Nat.cast_injective.ne (show n + 1 + m' ≠ n by omega))
  refine eq_top_of_forall_monomial_mem fun m ↦ ?_
  by_cases hle : m ≤ n + 1
  · exact monomial_le_mem_of_monomial_mem hsucc m hle
  · rw [show m = n + 1 + (m - (n + 1)) by omega]; exact hge _

private theorem eq_degreeLE_of_forall_gt_notMem {n : ℕ}
    {W : LieSubmodule K (SpecialLinear.sl (Fin 2) K) (Sl2ChartModule K (n : K))}
    (hW : W ≠ ⊥)
    (hngt : ∀ k : ℕ, n < k →
      (Sl2ChartModule.equivPolynomial K (n : K)).symm (Polynomial.X ^ k) ∉ W) :
    W = sl2ChartDegreeLeSubmodule K n := by
  apply le_antisymm
  · intro v hv
    rw [mem_sl2ChartDegreeLeSubmodule_iff, ← mem_degreeLE_iff_coeff_zero_of_lt]
    intro m hm; by_contra hne
    exact hngt m hm (monomial_mem_of_mem_support hv (mem_support_iff.mpr hne))
  · obtain ⟨v, hvW, hv0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot ((LieSubmodule.toSubmodule_eq_bot W).not.mpr hW)
    obtain ⟨k₀, hk₀⟩ := Polynomial.support_nonempty.mpr
      ((Sl2ChartModule.equivPolynomial K (n : K)).map_ne_zero_iff.mpr hv0)
    have h0 := monomial_le_mem_of_monomial_mem
      (monomial_mem_of_mem_support hvW hk₀) 0 (Nat.zero_le _)
    have hle_mem : ∀ m ≤ n,
        (Sl2ChartModule.equivPolynomial K (n : K)).symm (Polynomial.X ^ m) ∈ W :=
      fun m hm ↦ by
        induction m with
        | zero => exact h0
        | succ m ih =>
          exact monomial_succ_mem_of_ne (ih (by omega)) (Nat.cast_injective.ne (by omega))
    intro w hw; set q : K[X] := Sl2ChartModule.equivPolynomial K (n : K) w
    have hq_deg : q.degree ≤ n := Polynomial.mem_degreeLE.mp hw
    change (Sl2ChartModule.equivPolynomial K (n : K)).symm q ∈ W
    rw [← Polynomial.sum_monomial_eq q, Polynomial.sum, map_sum]
    refine W.toSubmodule.sum_mem fun m hm ↦ ?_
    rw [← C_mul_X_pow_eq_monomial, C_mul', map_smul]
    exact W.smul_mem _ (hle_mem m
      (WithBot.coe_le_coe.mp (le_trans (Polynomial.le_degree_of_mem_supp m hm) hq_deg)))

/-- **Three-element submodule lattice at `lam = (n : K)`**: every `𝔰𝔩₂(K)`-submodule of
`Sl2ChartModule K (n : K)` is `⊥`, `sl2ChartDegreeLeSubmodule K n`, or `⊤`. -/
theorem eq_bot_or_eq_sl2ChartDegreeLeSubmodule_or_eq_top (n : ℕ)
    (W : LieSubmodule K (SpecialLinear.sl (Fin 2) K) (Sl2ChartModule K (n : K))) :
    W = ⊥ ∨ W = sl2ChartDegreeLeSubmodule K n ∨ W = ⊤ := by
  by_cases hW : W = ⊥
  · exact .inl hW
  · right
    by_cases hgt : ∃ k : ℕ, n < k ∧
        (Sl2ChartModule.equivPolynomial K (n : K)).symm (Polynomial.X ^ k) ∈ W
    · exact .inr (eq_top_of_exists_gt_monomial_mem hgt)
    · push Not at hgt
      exact .inl (eq_degreeLE_of_forall_gt_notMem hW hgt)

/-- `sl2ChartDegreeLeSubmodule K n` is an irreducible `(n + 1)`-dimensional `𝔰𝔩₂(K)`-module. -/
instance instIsIrreducibleSl2ChartDegreeLeSubmodule (n : ℕ) :
    LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K) (sl2ChartDegreeLeSubmodule K n) := by
  have : Nontrivial (sl2ChartDegreeLeSubmodule K n) :=
    (sl2ChartDegreeLeEquivSl2Std K n).toEquiv.nontrivial
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  let M₀ := sl2ChartDegreeLeSubmodule K n; let W := N.map M₀.incl
  have hle : W ≤ M₀ := fun _ ⟨v, _, hv⟩ ↦ hv ▸ v.2
  have hW_ne_bot : W ≠ ⊥ := by
    obtain ⟨v, hvN, hv0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot ((LieSubmodule.toSubmodule_eq_bot N).not.mpr hN)
    intro hbot
    have hmem : M₀.incl v ∈ (⊥ : LieSubmodule K (SpecialLinear.sl (Fin 2) K) _) :=
      hbot ▸ (LieSubmodule.mem_map (M₀.incl v)).mpr ⟨v, hvN, rfl⟩
    rw [LieSubmodule.mem_bot] at hmem
    exact hv0 (Subtype.ext hmem)
  have hW_eq : W = M₀ := ((eq_bot_or_eq_sl2ChartDegreeLeSubmodule_or_eq_top n W).resolve_left
    hW_ne_bot).resolve_right fun h ↦ not_le_of_gt (sl2ChartDegreeLeSubmodule_lt_top n) (h ▸ hle)
  rw [_root_.eq_top_iff]; intro v _
  obtain ⟨w, hwN, hwv⟩ := (LieSubmodule.mem_map v.1).mp (hW_eq ▸ v.2 : v.1 ∈ W)
  exact Subtype.ext hwv ▸ hwN

/-- The quotient `Sl2ChartModule K (n : K) ⧸ sl2ChartDegreeLeSubmodule K n` is irreducible. -/
instance instIsIrreducibleQuotientSl2ChartDegreeLeSubmodule (n : ℕ) :
    LieModule.IsIrreducible K (SpecialLinear.sl (Fin 2) K)
      (Sl2ChartModule K (n : K) ⧸ sl2ChartDegreeLeSubmodule K n) := by
  let M₀ := sl2ChartDegreeLeSubmodule K n
  have hnot : (Sl2ChartModule.equivPolynomial K (n : K)).symm (Polynomial.X ^ (n + 1)) ∉ M₀ := by
    rw [mem_sl2ChartDegreeLeSubmodule_iff, LinearEquiv.apply_symm_apply, Polynomial.mem_degreeLE,
      Polynomial.degree_X_pow]
    exact fun h ↦ Nat.not_succ_le_self n (WithBot.coe_le_coe.mp h)
  have : Nontrivial (Sl2ChartModule K (n : K) ⧸ M₀) :=
    ⟨⟨LieSubmodule.Quotient.mk' M₀
        ((Sl2ChartModule.equivPolynomial K (n : K)).symm (Polynomial.X ^ (n + 1))),
      0, fun h0 ↦ hnot ((LieSubmodule.Quotient.mk_eq_zero (N := M₀)).mp h0)⟩⟩
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  let W := N.comap (LieSubmodule.Quotient.mk' M₀)
  have hlt : M₀ < W := lt_of_le_of_ne
    (fun x hx ↦ by
      rw [LieSubmodule.mem_comap, (LieSubmodule.Quotient.mk_eq_zero (N := M₀)).mpr hx]
      exact N.zero_mem)
    fun heq ↦ hN <| eq_bot_iff.mpr fun q hq ↦ by
      obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' M₀ q
      exact (LieSubmodule.mem_bot _).mpr
        ((LieSubmodule.Quotient.mk_eq_zero (N := M₀)).mpr (heq ▸ hq))
  have hW_top : W = ⊤ := ((eq_bot_or_eq_sl2ChartDegreeLeSubmodule_or_eq_top n W).resolve_left
    fun h ↦ not_lt_bot (h ▸ hlt)).resolve_left hlt.ne'
  rw [_root_.eq_top_iff]; intro q _; obtain ⟨x, rfl⟩ := LieSubmodule.Quotient.surjective_mk' M₀ q
  exact (show x ∈ W from hW_top ▸ LieSubmodule.mem_top x)

end CharZeroDichotomy

end SubmoduleDichotomy

section DominantIntegralAnnihilator

private theorem sl2ChartEnvelopingHom_mem_degreeLE {R : Type*} [CommRing R] (n : ℕ)
    (u : UniversalEnvelopingAlgebra R (SpecialLinear.sl (Fin 2) R)) {p : R[X]}
    (hp : p ∈ Polynomial.degreeLE R n) :
    sl2ChartEnvelopingHom (n : R) u p ∈ Polynomial.degreeLE R n := by
  let S : Subalgebra R (UniversalEnvelopingAlgebra R (SpecialLinear.sl (Fin 2) R)) :=
    { carrier := {w | ∀ q ∈ Polynomial.degreeLE R n,
        sl2ChartEnvelopingHom (n : R) w q ∈ Polynomial.degreeLE R n}
      mul_mem' := fun ha hb q hq ↦ by rw [map_mul, mul_apply_eq_comp]; exact ha _ (hb q hq)
      one_mem' := fun q hq ↦ by simpa using hq
      add_mem' := fun ha hb q hq ↦ by
        rw [map_add, LinearMap.add_apply]; exact add_mem (ha q hq) (hb q hq)
      zero_mem' := fun _ _ ↦ by simp
      algebraMap_mem' := fun r q hq ↦ by
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
          one_apply_eq_self]
        exact Submodule.smul_mem _ r hq }
  have htop : S = ⊤ := by
    rw [_root_.eq_top_iff, ← TauCeti.UniversalEnvelopingAlgebra.adjoin_range_ι R _,
      Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩ q hq; rw [sl2ChartEnvelopingHom_ι]; exact sl2ChartLieHom_mem_degreeLE R n x hq
  exact (htop ▸ Algebra.mem_top : u ∈ S) p hp

variable (K : Type) [Field K] [CharZero K] (n : ℕ)

/-- Action homomorphism of `CentralReduction χ_n` on `Polynomial.degreeLE K n` (`K[X]_{≤ n}`). -/
noncomputable def sl2BBFiniteActionHom :
    PaperLib.Algebra.CentralReduction
        (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
          (TauCeti.slTwoWeight (n : K))) →ₐ[K]
      Module.End K (Polynomial.degreeLE K n) where
  toFun c := (sl2BBGlobalSectionHom (n : K) c).restrict fun p hp ↦ by
    obtain ⟨u, rfl⟩ := PaperLib.Algebra.centralReductionMk_surjective _ c
    rw [sl2BBGlobalSectionHom_mk]; exact sl2ChartEnvelopingHom_mem_degreeLE n u hp
  map_one' := by apply LinearMap.ext; intro v; apply Subtype.ext; simp
  map_mul' a b := by apply LinearMap.ext; intro v; apply Subtype.ext; simp
  map_zero' := by apply LinearMap.ext; intro v; apply Subtype.ext; simp
  map_add' a b := by apply LinearMap.ext; intro v; apply Subtype.ext; simp
  commutes' r := by
    apply LinearMap.ext; intro v; apply Subtype.ext; simp [Algebra.algebraMap_eq_smul_one]

/-- Coercion of `sl2BBFiniteActionHom K n c v` to `K[X]` agrees with
`sl2BBGlobalSectionHom (n : K) c v.1`. -/
@[simp, grind =]
theorem coe_sl2BBFiniteActionHom_apply
    (c : PaperLib.Algebra.CentralReduction
      (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight (n : K))))
    (v : Polynomial.degreeLE K n) :
    ((sl2BBFiniteActionHom K n c v : Polynomial.degreeLE K n) : K[X]) =
      sl2BBGlobalSectionHom (n : K) c v.1 := by rfl

/-- Two-sided annihilator ideal of `sl2ChartDegreeLeSubmodule K n` inside `U_{χ_n}(𝔰𝔩₂(K))`. -/
noncomputable def sl2BBFiniteAnnihilator :
    TwoSidedIdeal (PaperLib.Algebra.CentralReduction
      (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight (n : K)))) :=
  TwoSidedIdeal.ker (sl2BBFiniteActionHom K n)

/-- Definitional unfolding of `sl2BBFiniteAnnihilator K n` as the kernel of
`sl2BBFiniteActionHom K n`. -/
theorem sl2BBFiniteAnnihilator_def :
    sl2BBFiniteAnnihilator K n = TwoSidedIdeal.ker (sl2BBFiniteActionHom K n) := by rfl

/-- Membership in `sl2BBFiniteAnnihilator K n`: `c` belongs to the annihilator iff
`sl2BBGlobalSectionHom (n : K) c` vanishes on `Polynomial.degreeLE K n`. -/
theorem mem_sl2BBFiniteAnnihilator_iff
    {c : PaperLib.Algebra.CentralReduction
      (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight (n : K)))} :
    c ∈ sl2BBFiniteAnnihilator K n ↔
      ∀ p ∈ Polynomial.degreeLE K n, sl2BBGlobalSectionHom (n : K) c p = 0 := by
  rw [sl2BBFiniteAnnihilator, TwoSidedIdeal.mem_ker]
  refine ⟨fun h p hp ↦ ?_, fun h ↦ LinearMap.ext fun ⟨p, hp⟩ ↦ Subtype.ext (h p hp)⟩
  simpa [sl2BBFiniteActionHom] using congrArg Subtype.val (LinearMap.congr_fun h ⟨p, hp⟩)

/-- At `lam = (n : K)`, `sl2BBFiniteAnnihilator K n` is nonzero (witnessed by `e^{n + 1}`). -/
theorem bot_lt_sl2BBFiniteAnnihilator : ⊥ < sl2BBFiniteAnnihilator K n := by
  rw [bot_lt_iff_ne_bot]
  let χ := TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight (n : K))
  let en :=
    PaperLib.UniversalEnvelopingAlgebra.ιCentralReduction χ (TauCeti.slFinTwoBasis K 0) ^ (n + 1)
  have hen_hom : sl2BBGlobalSectionHom (n : K) en = sl2ChartE ^ (n + 1) := by
    rw [map_pow, sl2BBGlobalSectionHom_ιCentralReduction, sl2ChartLieHom_slFinTwoBasis_zero]
  have hen_mem : en ∈ sl2BBFiniteAnnihilator K n :=
    (mem_sl2BBFiniteAnnihilator_iff K n).mpr fun p hp ↦ by
      rw [hen_hom, ← Polynomial.sum_monomial_eq p, Polynomial.sum, map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k ≤ n := WithBot.coe_le_coe.mp
        (le_trans (Polynomial.le_degree_of_mem_supp k hk) (Polynomial.mem_degreeLE.mp hp))
      have hprod0 : (∏ j ∈ Finset.range (n + 1), -((k - j : ℕ) : K)) = 0 :=
        Finset.prod_eq_zero
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn) : k ∈ Finset.range (n + 1)) (by simp)
      rw [← C_mul_X_pow_eq_monomial, C_mul', map_smul, sl2ChartE_pow_X_pow, hprod0, zero_smul,
        smul_zero]
  have hen_ne : en ≠ 0 := fun h0 ↦ by
    have hmap := LinearMap.congr_fun (congrArg (sl2BBGlobalSectionHom (n : K)) h0)
      (Polynomial.X ^ (n + 1))
    rw [hen_hom, sl2ChartE_pow_X_pow, Nat.sub_self, pow_zero, map_zero,
      LinearMap.zero_apply] at hmap
    have hc := congrArg (fun q : K[X] ↦ q.coeff 0) hmap
    rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_one_zero, smul_eq_mul, mul_one,
      coeff_zero] at hc
    exact Finset.prod_ne_zero_iff.mpr (fun j hj ↦ neg_ne_zero.mpr <| Nat.cast_ne_zero.mpr
      (by rw [Finset.mem_range] at hj; omega)) hc
  intro hbot
  have hmem0 : en ∈ (⊥ : TwoSidedIdeal _) := hbot ▸ hen_mem
  rw [TwoSidedIdeal.mem_bot] at hmem0
  exact hen_ne hmem0

/-- At `lam = (n : K)`, `sl2BBFiniteAnnihilator K n` is a proper two-sided ideal. -/
theorem sl2BBFiniteAnnihilator_lt_top : sl2BBFiniteAnnihilator K n < ⊤ := by
  rw [lt_top_iff_ne_top]; intro htop
  have htop_mem : (1 : PaperLib.Algebra.CentralReduction
      (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K) (TauCeti.slTwoWeight (n : K)))) ∈
      sl2BBFiniteAnnihilator K n := by
    rw [htop]; exact TwoSidedIdeal.mem_top _
  have h1 := (mem_sl2BBFiniteAnnihilator_iff K n).mp htop_mem
  have h0 := h1 1 (Polynomial.mem_degreeLE.mpr
    (le_trans Polynomial.degree_one_le (WithBot.coe_le_coe.mpr (Nat.zero_le n))))
  simp only [map_one, one_apply_eq_self] at h0; exact one_ne_zero h0

/-- At dominant integral weight `lam = (n : K)`, `U_{χ_n}(𝔰𝔩₂(K))` is not a simple ring. -/
theorem not_isSimpleRing_centralReduction_slTwoWeight_natCast :
    ¬ IsSimpleRing (PaperLib.Algebra.CentralReduction
      (TauCeti.vermaCentralCharacter (TauCeti.slTwoPositiveBase K)
        (TauCeti.slTwoWeight (n : K)))) :=
  fun _ ↦ (sl2BBFiniteAnnihilator_lt_top K n).ne <| (sl2BBFiniteAnnihilator K n).one_mem_iff.mp <|
    IsSimpleRing.one_mem_of_ne_bot _ (bot_lt_sl2BBFiniteAnnihilator K n).ne'

/-- At `lam = (n : K)`,
`(sl2BBGlobalSectionHom (n : K)).range < PaperLib.Polynomial.weylAlgebra K`. -/
theorem range_sl2BBGlobalSectionHom_lt_weylAlgebra :
    (sl2BBGlobalSectionHom (n : K)).range < PaperLib.Polynomial.weylAlgebra K := by
  refine lt_of_le_of_ne (fun T ⟨c, hc⟩ ↦ ?_) fun heq ↦ ?_
  · obtain ⟨u, rfl⟩ := PaperLib.Algebra.centralReductionMk_surjective _ c
    change sl2BBGlobalSectionHom (n : K) _ = T at hc
    exact hc ▸ sl2BBGlobalSectionHom_mk (n : K) u ▸
      range_sl2ChartEnvelopingHom_le_weylAlgebra (n : K) ⟨u, rfl⟩
  · obtain ⟨c, hc⟩ : LinearMap.mulLeft K Polynomial.X ∈ (sl2BBGlobalSectionHom (n : K)).range :=
      heq ▸ PaperLib.Polynomial.mulLeft_X_mem_weylAlgebra K
    obtain ⟨u, rfl⟩ := PaperLib.Algebra.centralReductionMk_surjective _ c
    change sl2BBGlobalSectionHom (n : K) _ = LinearMap.mulLeft K Polynomial.X at hc
    rw [sl2BBGlobalSectionHom_mk] at hc
    have hpres := sl2ChartEnvelopingHom_mem_degreeLE n u
      (by rw [Polynomial.mem_degreeLE, Polynomial.degree_X_pow] : (Polynomial.X ^ n : K[X]) ∈ _)
    rw [hc, LinearMap.mulLeft_apply, ← pow_succ', Polynomial.mem_degreeLE,
      Polynomial.degree_X_pow] at hpres
    exact Nat.not_succ_le_self n (WithBot.coe_le_coe.mp hpres)

end DominantIntegralAnnihilator

end PaperLib.RepresentationTheory.Character.BeilinsonBernstein
