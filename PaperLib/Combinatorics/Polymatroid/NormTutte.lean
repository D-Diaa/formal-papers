module

public import PaperLib.Combinatorics.Polymatroid.DeletionContraction
public import PaperLib.Combinatorics.Polymatroid.Equiv

import PaperLib.Combinatorics.Polymatroid.ExtremalCoeff
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Normalized Polymatroid Tutte Invariant as Bivariate Laurent Polynomial and Rational Function

This module develops the Bernardi–Kálmán–Postnikov / Guan–Jin–Kálmán normalized (matroid-style)
polymatroid Tutte invariant
`T_P(x, y) = (x + y - x y) ^ |E| / (x ^ (|E| - rk(E)) y ^ rk(E)) * 𝒯_P(x / w, y / w)`
(`w = x + y - x * y`) across both the integral bivariate Laurent polynomial algebra
`AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ)` and field / rational-function evaluations in
`FractionRing (MvPolynomial (Fin 2) ℤ)`. Clearing the denominator `w ^ |E|` via
`BasePolymatroid.homogenizeTutte` lifts `T_P(x, y)` to the bivariate Laurent polynomial
`BasePolymatroid.normTutteLaurent`, which injects into `FractionRing (MvPolynomial (Fin 2) ℤ)`,
satisfies slice deletion–contraction, translation, and negation-duality laws, and recovers the
classical matroid Tutte polynomial `M.tuttePoly` on `M.toBasePolymatroid`.

## Main declarations
* **Bivariate Laurent infrastructure**:
  `BasePolymatroid.bivExpInt`, `BasePolymatroid.toBivLaurent`, `BasePolymatroid.swapBivLaurent`,
  `BasePolymatroid.bivLaurentEval`, `BasePolymatroid.bivLaurentEval_fractionRing_injective`.
* **Homogenization and normalized Tutte invariants**:
  `BasePolymatroid.homogenizeTutte`, `BasePolymatroid.normTutteLaurent`,
  `BasePolymatroid.coeff_normTutteLaurent_bivExpInt`, `BasePolymatroid.normTutteEval`,
  `BasePolymatroid.normTuttePoly`, `BasePolymatroid.normTuttePoly_eq_bivLaurentEval`,
  `BasePolymatroid.normTuttePoly_eq_iff_normTutteLaurent_eq`.
* **Symmetries, recurrences, matroid bridge, and witnesses**:
  `BasePolymatroid.normTutteLaurent_eq_mul_delete_of_maxCoord_eq_minCoord`,
  `BasePolymatroid.normTutteLaurent_eq_of_minCoord_lt_maxCoord`,
  `BasePolymatroid.translate_normTutteLaurent`, `BasePolymatroid.translate_normTuttePoly`,
  `BasePolymatroid.neg_normTutteLaurent`, `BasePolymatroid.neg_normTuttePoly`,
  `Matroid.toBasePolymatroid_normTuttePoly`, `Matroid.toBasePolymatroid_normTutteLaurent`,
  `BasePolymatroid.uniformTop_pair_normTutteLaurent`,
  `BasePolymatroid.exists_normTutteLaurent_of_card_lt_rk`,
  `BasePolymatroid.exists_normTutteLaurent_neg_x_exp`.
-/

@[expose] public section

open scoped BigOperators

namespace BasePolymatroid

/-! ### 1. Bivariate Integer Exponents and Canonical Laurent Algebra Maps -/

section BivLaurentInfra

/-- Integer bivariate exponent pair `(i, j) : Fin 2 →₀ ℤ` indexing the Laurent monomial `x^i y^j`
in `AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ)`. -/
noncomputable def bivExpInt (i j : ℤ) : Fin 2 →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm ![i, j]

/-- Definitional unfolding of `bivExpInt`. -/
theorem bivExpInt_def (i j : ℤ) :
    bivExpInt i j = Finsupp.equivFunOnFinite.symm ![i, j] := rfl

@[simp, grind =] theorem bivExpInt_apply_zero (i j : ℤ) : bivExpInt i j 0 = i :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply ![i, j]) 0

@[simp, grind =] theorem bivExpInt_apply_one (i j : ℤ) : bivExpInt i j 1 = j :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply ![i, j]) 1

/-- Every `m : Fin 2 →₀ ℤ` is recovered from its two coordinates via `bivExpInt`. -/
theorem bivExpInt_apply_eq (m : Fin 2 →₀ ℤ) : bivExpInt (m 0) (m 1) = m := by
  ext k; fin_cases k
  · exact bivExpInt_apply_zero (m 0) (m 1)
  · exact bivExpInt_apply_one (m 0) (m 1)

@[simp, grind =] theorem bivExpInt_zero_zero : bivExpInt 0 0 = 0 := by
  ext k; fin_cases k <;> simp

@[simp] theorem bivExpInt_add (i₁ j₁ i₂ j₂ : ℤ) :
    bivExpInt i₁ j₁ + bivExpInt i₂ j₂ = bivExpInt (i₁ + i₂) (j₁ + j₂) := by
  ext k; fin_cases k <;> simp

@[simp] theorem bivExpInt_neg (i j : ℤ) : -bivExpInt i j = bivExpInt (-i) (-j) := by
  ext k; fin_cases k <;> simp

@[simp] theorem bivExpInt_sub (i₁ j₁ i₂ j₂ : ℤ) :
    bivExpInt i₁ j₁ - bivExpInt i₂ j₂ = bivExpInt (i₁ - i₂) (j₁ - j₂) := by
  ext k; fin_cases k <;> simp

@[simp] theorem bivExpInt_inj {i₁ j₁ i₂ j₂ : ℤ} :
    bivExpInt i₁ j₁ = bivExpInt i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hi, hj⟩ ↦ by rw [hi, hj]⟩
  · simpa using congrArg (fun m : Fin 2 →₀ ℤ ↦ m 0) h
  · simpa using congrArg (fun m : Fin 2 →₀ ℤ ↦ m 1) h

private noncomputable abbrev bivExpNat (r s : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![r, s]

private lemma bivExpNat_apply_zero (r s : ℕ) : bivExpNat r s 0 = r :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply ![r, s]) 0

private lemma bivExpNat_apply_one (r s : ℕ) : bivExpNat r s 1 = s :=
  congrFun (Finsupp.equivFunOnFinite.apply_symm_apply ![r, s]) 1

private lemma bivExpNat_apply_eq (m : Fin 2 →₀ ℕ) : bivExpNat (m 0) (m 1) = m := by
  ext k; fin_cases k
  · exact bivExpNat_apply_zero (m 0) (m 1)
  · exact bivExpNat_apply_one (m 0) (m 1)

/-- Canonical `ℤ`-algebra embedding of bivariate polynomials `MvPolynomial (Fin 2) ℤ` into the
bivariate Laurent polynomial algebra `AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ)`, sending `X 0` to
`single (bivExpInt 1 0) 1` and `X 1` to `single (bivExpInt 0 1) 1`. -/
noncomputable def toBivLaurent :
    MvPolynomial (Fin 2) ℤ →ₐ[ℤ] AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ) :=
  MvPolynomial.aeval
    ![AddMonoidAlgebra.single (bivExpInt 1 0) 1, AddMonoidAlgebra.single (bivExpInt 0 1) 1]

/-- Definitional unfolding of `toBivLaurent`. -/
theorem toBivLaurent_def :
    toBivLaurent = MvPolynomial.aeval
      ![AddMonoidAlgebra.single (bivExpInt 1 0) 1, AddMonoidAlgebra.single (bivExpInt 0 1) 1] :=
  rfl

@[simp] theorem toBivLaurent_X_zero :
    toBivLaurent (MvPolynomial.X 0) = AddMonoidAlgebra.single (bivExpInt 1 0) 1 := by
  simp [toBivLaurent]

@[simp] theorem toBivLaurent_X_one :
    toBivLaurent (MvPolynomial.X 1) = AddMonoidAlgebra.single (bivExpInt 0 1) 1 := by
  simp [toBivLaurent]

/-- `toBivLaurent` maps a constant polynomial `MvPolynomial.C c` to `single 0 c`. -/
theorem toBivLaurent_C (c : ℤ) :
    toBivLaurent (MvPolynomial.C c) = AddMonoidAlgebra.single 0 c := by
  rw [toBivLaurent_def, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

@[simp] theorem toBivLaurent_monomial (m : Fin 2 →₀ ℕ) (c : ℤ) :
    toBivLaurent (MvPolynomial.monomial m c) =
      AddMonoidAlgebra.single (bivExpInt (m 0) (m 1)) c := by
  have hp0 : (AddMonoidAlgebra.single (bivExpInt 1 0) (1 : ℤ)) ^ m 0 =
      AddMonoidAlgebra.single (bivExpInt (m 0) 0) 1 := by
    rw [AddMonoidAlgebra.single_pow, one_pow]; congr 1; ext k; fin_cases k <;> simp
  have hp1 : (AddMonoidAlgebra.single (bivExpInt 0 1) (1 : ℤ)) ^ m 1 =
      AddMonoidAlgebra.single (bivExpInt 0 (m 1)) 1 := by
    rw [AddMonoidAlgebra.single_pow, one_pow]; congr 1; ext k; fin_cases k <;> simp
  rw [toBivLaurent_def, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
    AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
    Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    hp0, hp1, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single]
  simp

@[simp, grind =] theorem coeff_toBivLaurent_bivExpInt (p : MvPolynomial (Fin 2) ℤ) (i j : ℤ) :
    (toBivLaurent p).coeff (bivExpInt i j) =
      if 0 ≤ i ∧ 0 ≤ j then
        p.coeff (Finsupp.equivFunOnFinite.symm ![i.toNat, j.toNat])
      else 0 := by
  have hsum_coeff : ∀ (s : Finset (Fin 2 →₀ ℕ))
      (g : (Fin 2 →₀ ℕ) → AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ)),
      (∑ x ∈ s, g x).coeff (bivExpInt i j) = ∑ x ∈ s, (g x).coeff (bivExpInt i j) := by
    intro s g; classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert _ _ ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
        Finsupp.coe_add, Pi.add_apply, ih]
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  rw [hsum_coeff]
  split_ifs with hij
  · let d : Fin 2 →₀ ℕ := bivExpNat i.toNat j.toNat
    have hmd_iff : ∀ m : Fin 2 →₀ ℕ, bivExpInt (m 0) (m 1) = bivExpInt i j → m = d := by
      intro m heq; obtain ⟨h0, h1⟩ := bivExpInt_inj.mp heq
      ext k; fin_cases k
      · change m 0 = (bivExpNat i.toNat j.toNat) 0; rw [bivExpNat_apply_zero]; omega
      · change m 1 = (bivExpNat i.toNat j.toNat) 1; rw [bivExpNat_apply_one]; omega
    by_cases hd : d ∈ p.support
    · rw [Finset.sum_eq_single d (fun m _ hmd ↦ ?_) (fun h ↦ (h hd).elim)]
      · rw [toBivLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          ite_eq_left_iff.mpr fun hne ↦ (hne (by
            rw [bivExpNat_apply_zero, bivExpNat_apply_one, Int.toNat_of_nonneg hij.1,
              Int.toNat_of_nonneg hij.2])).elim]
      · rw [toBivLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          ite_eq_right_iff]
        exact fun heq ↦ (hmd (hmd_iff m heq)).elim
    · rw [Finset.sum_eq_zero fun m hm ↦ ?_, (MvPolynomial.notMem_support_iff.mp hd).symm]
      rw [toBivLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right_iff]
      exact fun heq ↦ (hd (hmd_iff m heq ▸ hm)).elim
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [toBivLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right_iff]
    rintro heq; obtain ⟨rfl, rfl⟩ := bivExpInt_inj.mp heq
    exact (hij ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩).elim

/-- On nonnegative integer exponents `(r, s : ℕ)`, `toBivLaurent` preserves coefficients. -/
theorem coeff_toBivLaurent_natCast (p : MvPolynomial (Fin 2) ℤ) (r s : ℕ) :
    (toBivLaurent p).coeff (bivExpInt r s) =
      p.coeff (Finsupp.equivFunOnFinite.symm ![r, s]) := by
  simp

/-- The canonical embedding `toBivLaurent` is injective. -/
theorem toBivLaurent_injective : Function.Injective toBivLaurent := fun p q h ↦ by
  ext m
  have hm := congrArg (fun f : AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ) ↦
    f.coeff (bivExpInt (m 0) (m 1))) h
  simpa only [coeff_toBivLaurent_natCast, bivExpNat_apply_eq m] using hm

/-- Coordinate-swap `ℤ`-algebra equivalence `(x, y) ↦ (y, x)` on bivariate Laurent polynomials
`AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ)`. -/
noncomputable def swapBivLaurent :
    AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ) ≃ₐ[ℤ] AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ) :=
  AddMonoidAlgebra.domCongr ℤ ℤ (Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1))

/-- Definitional unfolding of `swapBivLaurent`. -/
theorem swapBivLaurent_def :
    swapBivLaurent =
      AddMonoidAlgebra.domCongr ℤ ℤ (Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1)) := rfl

private lemma domCongr_swap_bivExpInt (i j : ℤ) :
    Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1) (bivExpInt i j) = bivExpInt j i := by
  ext k; fin_cases k <;>
    simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
      Finsupp.mapDomain_equiv_apply]

@[simp] theorem swapBivLaurent_single_bivExpInt (i j : ℤ) (c : ℤ) :
    swapBivLaurent (AddMonoidAlgebra.single (bivExpInt i j) c) =
      AddMonoidAlgebra.single (bivExpInt j i) c := by
  rw [swapBivLaurent_def, AddMonoidAlgebra.domCongr_single, domCongr_swap_bivExpInt]

@[simp] theorem coeff_swapBivLaurent_bivExpInt (f : AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ)) (i j : ℤ) :
    (swapBivLaurent f).coeff (bivExpInt i j) = f.coeff (bivExpInt j i) := by
  have hsw : (Equiv.swap (0 : Fin 2) 1).symm = Equiv.swap 0 1 := by ext k; fin_cases k <;> rfl
  rw [swapBivLaurent_def, AddMonoidAlgebra.coeff_domCongr, Finsupp.domCongr_symm, hsw,
    domCongr_swap_bivExpInt]

@[simp] theorem swapBivLaurent_symm : swapBivLaurent.symm = swapBivLaurent := by
  have hsw : (Equiv.swap (0 : Fin 2) 1).symm = Equiv.swap 0 1 := by ext k; fin_cases k <;> rfl
  rw [swapBivLaurent_def, AddMonoidAlgebra.domCongr_symm, Finsupp.domCongr_symm, hsw]

@[simp] theorem swapBivLaurent_swapBivLaurent (f : AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ)) :
    swapBivLaurent (swapBivLaurent f) = f := by
  simpa using swapBivLaurent.symm_apply_apply f

/-- `swapBivLaurent` intertwines `toBivLaurent` with `MvPolynomial.rename (Equiv.swap 0 1)`. -/
theorem swapBivLaurent_toBivLaurent (p : MvPolynomial (Fin 2) ℤ) :
    swapBivLaurent (toBivLaurent p) =
      toBivLaurent (MvPolynomial.rename (Equiv.swap 0 1) p) := by
  change (swapBivLaurent.toAlgHom.comp toBivLaurent) p =
    (toBivLaurent.comp (MvPolynomial.rename (Equiv.swap 0 1))) p
  congr 1
  apply MvPolynomial.algHom_ext
  intro k; fin_cases k <;> simp

end BivLaurentInfra

/-! ### 2. Polynomial Homogenization and Integral Normalized Tutte Laurent Invariant -/

section HomogenizeAndLaurent

variable {α : Type*}

private noncomputable abbrev homFactor : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1

private noncomputable def homogenizeBiv (n : ℕ) :
    MvPolynomial (Fin 2) ℤ →ₗ[ℤ] MvPolynomial (Fin 2) ℤ where
  toFun p := ∑ m ∈ p.support,
    MvPolynomial.monomial m (p.coeff m) *
      (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1) ^
        (n - (m 0 + m 1))
  map_add' p q := by
    classical
    have hsup : ∀ r : MvPolynomial (Fin 2) ℤ, ∀ S : Finset (Fin 2 →₀ ℕ), r.support ⊆ S →
        (∑ m ∈ r.support, MvPolynomial.monomial m (r.coeff m) * homFactor ^ (n - (m 0 + m 1))) =
          ∑ m ∈ S, MvPolynomial.monomial m (r.coeff m) * homFactor ^ (n - (m 0 + m 1)) :=
      fun r S hS ↦ Finset.sum_subset hS fun m _ hm ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hm, MvPolynomial.monomial_zero, zero_mul]
    let S := p.support ∪ q.support
    rw [hsup (p + q) S MvPolynomial.support_add,
      hsup p S Finset.subset_union_left, hsup q S Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [add_mul]
  map_smul' c p := by
    dsimp only [RingHom.id_apply]
    have hsub : (c • p).support ⊆ p.support := fun m hm ↦ by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hm
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)
    rw [Finset.sum_subset hsub (fun m _ hm ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hm, MvPolynomial.monomial_zero, zero_mul]),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.coeff_smul, ← MvPolynomial.smul_monomial, smul_mul_assoc]

private lemma homogenizeBiv_apply (n : ℕ) (p : MvPolynomial (Fin 2) ℤ) :
    homogenizeBiv n p = ∑ m ∈ p.support,
      MvPolynomial.monomial m (p.coeff m) * homFactor ^ (n - (m 0 + m 1)) := rfl

private lemma homogenizeBiv_monomial (n : ℕ) (m : Fin 2 →₀ ℕ) (c : ℤ) :
    homogenizeBiv n (MvPolynomial.monomial m c) =
      MvPolynomial.monomial m c * homFactor ^ (n - (m 0 + m 1)) := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [homogenizeBiv_apply, MvPolynomial.support_monomial, ite_eq_right_iff.mpr fun h ↦
      (hc h).elim, Finset.sum_singleton, MvPolynomial.coeff_monomial]
    simp

private lemma homogenizeBiv_one (n : ℕ) : homogenizeBiv n 1 = homFactor ^ n := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, homogenizeBiv_monomial]; simp

private lemma homogenizeBiv_rename_swap (n : ℕ) (p : MvPolynomial (Fin 2) ℤ) :
    homogenizeBiv n (MvPolynomial.rename (Equiv.swap 0 1) p) =
      MvPolynomial.rename (Equiv.swap 0 1) (homogenizeBiv n p) := by
  induction p using MvPolynomial.induction_on' with
  | add q r hq hr => simp only [map_add, hq, hr]
  | monomial m c =>
    rw [MvPolynomial.rename_monomial, homogenizeBiv_monomial, homogenizeBiv_monomial, map_mul,
      MvPolynomial.rename_monomial, map_pow]
    have hw : MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) homFactor = homFactor := by
      simp [homFactor]; ring
    have h0 : (Equiv.swap (0 : Fin 2) 1).symm 0 = 1 := rfl
    have h1 : (Equiv.swap (0 : Fin 2) 1).symm 1 = 0 := rfl
    have hdeg : m.mapDomain (Equiv.swap (0 : Fin 2) 1) 0 +
        m.mapDomain (Equiv.swap (0 : Fin 2) 1) 1 = m 0 + m 1 := by
      rw [Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply, h0, h1]; omega
    rw [hw, hdeg]

private lemma homogenizeBiv_X_mul (i : Fin 2) (m : ℕ) {q : MvPolynomial (Fin 2) ℤ}
    (hq : ∀ d ∈ q.support, d 0 + d 1 ≤ m) :
    homogenizeBiv (m + 1) (MvPolynomial.X i * q) = MvPolynomial.X i * homogenizeBiv m q := by
  conv_lhs => rw [MvPolynomial.as_sum q, Finset.mul_sum, map_sum]
  rw [homogenizeBiv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hX : ∀ c : ℤ, MvPolynomial.X i * MvPolynomial.monomial d c =
      MvPolynomial.monomial (Finsupp.single i 1 + d) c := fun c ↦ by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hX, homogenizeBiv_monomial, ← mul_assoc, hX]; congr 2
  have := hq d hd; fin_cases i <;> simp <;> omega

private lemma homogenizeBiv_succ_of_le (m : ℕ) {q : MvPolynomial (Fin 2) ℤ}
    (hq : ∀ d ∈ q.support, d 0 + d 1 ≤ m) :
    homogenizeBiv (m + 1) q = homFactor * homogenizeBiv m q := by
  rw [homogenizeBiv_apply, homogenizeBiv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hsub : m + 1 - (d 0 + d 1) = (m - (d 0 + d 1)) + 1 := by have := hq d hd; omega
  rw [hsub, pow_succ]; ring

/-- `(x + y - x * y)`-homogenized polynomial `H_P(x, y) ∈ ℤ[x, y]` of `P.tuttePoly` at ground
cardinality `|P.E|`, clearing the rational denominators `(x + y - x * y) ^ |P.E|` in the
normalized Tutte invariant. -/
noncomputable def homogenizeTutte (P : BasePolymatroid α) : MvPolynomial (Fin 2) ℤ :=
  ∑ m ∈ P.tuttePoly.support,
    MvPolynomial.monomial m (P.tuttePoly.coeff m) *
      (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1) ^
        (P.E.card - (m 0 + m 1))

/-- Definitional support-sum unfolding of `homogenizeTutte`. -/
theorem homogenizeTutte_def (P : BasePolymatroid α) :
    P.homogenizeTutte = ∑ m ∈ P.tuttePoly.support,
      MvPolynomial.monomial m (P.tuttePoly.coeff m) *
        (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1) ^
          (P.E.card - (m 0 + m 1)) := rfl

private lemma support_tuttePoly_add_le (P : BasePolymatroid α) (d : Fin 2 →₀ ℕ)
    (hd : d ∈ P.tuttePoly.support) : d 0 + d 1 ≤ P.E.card := by
  by_contra hlt
  exact MvPolynomial.mem_support_iff.mp hd (P.coeff_tuttePoly_eq_zero_of_lt_add (by omega))

private lemma aeval_int_alg_congr {R : Type*} [CommRing R] {σ : Type*}
    (alg₁ alg₂ : Algebra ℤ R) (v : σ → R) (f : MvPolynomial σ ℤ) :
    @MvPolynomial.aeval ℤ R σ _ _ alg₁ v f = @MvPolynomial.aeval ℤ R σ _ _ alg₂ v f := by
  rw [@MvPolynomial.aeval_def ℤ R σ _ _ alg₁, @MvPolynomial.aeval_def ℤ R σ _ _ alg₂]
  congr 1
  exact Subsingleton.elim _ _

/-- Commutative-ring specialization of `P.homogenizeTutte`: in any `CommRing R`, whenever
`u * (x + y - x * y) = x` and `v * (x + y - x * y) = y`, evaluating `P.homogenizeTutte` at
`![x, y]` equals `(x + y - x * y) ^ P.E.card * aeval ![u, v] P.tuttePoly`. -/
theorem aeval_homogenizeTutte_of_mul_eq {R : Type*} [CommRing R] (P : BasePolymatroid α)
    {x y u v : R} (hu : u * (x + y - x * y) = x) (hv : v * (x + y - x * y) = y) :
    MvPolynomial.aeval ![x, y] P.homogenizeTutte =
      (x + y - x * y) ^ P.E.card * MvPolynomial.aeval ![u, v] P.tuttePoly := by
  let w : R := x + y - x * y
  rw [homogenizeTutte_def, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum P.tuttePoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m 0 + m 1 ≤ P.E.card := P.support_tuttePoly_add_le m hm
  have hsplit : P.E.card = m 0 + m 1 + (P.E.card - (m 0 + m 1)) := by omega
  rw [map_mul, map_pow, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
    Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [map_sub, map_add, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hpow : w ^ P.E.card * (u ^ m 0 * v ^ m 1) =
      (x ^ m 0 * y ^ m 1) * w ^ (P.E.card - (m 0 + m 1)) := by
    calc w ^ P.E.card * (u ^ m 0 * v ^ m 1)
        = (u * w) ^ m 0 * (v * w) ^ m 1 * w ^ (P.E.card - (m 0 + m 1)) := by
          conv_lhs => rw [hsplit]
          rw [pow_add, pow_add, mul_pow, mul_pow]; ring
      _ = (x ^ m 0 * y ^ m 1) * w ^ (P.E.card - (m 0 + m 1)) := by rw [hu, hv]
  change algebraMap ℤ R (P.tuttePoly.coeff m) * (x ^ m 0 * y ^ m 1) * w ^ (P.E.card - (m 0 + m 1)) =
    w ^ P.E.card * (algebraMap ℤ R (P.tuttePoly.coeff m) * (u ^ m 0 * v ^ m 1))
  calc algebraMap ℤ R (P.tuttePoly.coeff m) * (x ^ m 0 * y ^ m 1) * w ^ (P.E.card - (m 0 + m 1))
      = algebraMap ℤ R (P.tuttePoly.coeff m) *
          ((x ^ m 0 * y ^ m 1) * w ^ (P.E.card - (m 0 + m 1))) := by ring
    _ = algebraMap ℤ R (P.tuttePoly.coeff m) * (w ^ P.E.card * (u ^ m 0 * v ^ m 1)) := by
          rw [← hpow]
    _ = w ^ P.E.card * (algebraMap ℤ R (P.tuttePoly.coeff m) * (u ^ m 0 * v ^ m 1)) := by ring

/-- Unit-denominator commutative-ring specialization of `P.homogenizeTutte`: for any `u : Rˣ` with
`(u : R) = x + y - x * y`, `aeval ![x, y] P.homogenizeTutte` equals
`(x + y - x * y) ^ P.E.card * aeval ![x * ↑u⁻¹, y * ↑u⁻¹] P.tuttePoly`. -/
theorem aeval_homogenizeTutte_unit {R : Type*} [CommRing R] (P : BasePolymatroid α)
    {x y : R} (u : Rˣ) (hu : (u : R) = x + y - x * y) :
    MvPolynomial.aeval ![x, y] P.homogenizeTutte =
      (x + y - x * y) ^ P.E.card * MvPolynomial.aeval ![x * ↑u⁻¹, y * ↑u⁻¹] P.tuttePoly :=
  P.aeval_homogenizeTutte_of_mul_eq
    (by rw [← hu, mul_assoc, Units.inv_mul, mul_one])
    (by rw [← hu, mul_assoc, Units.inv_mul, mul_one])

/-- Canonical normalized polymatroid Tutte invariant `T_P(x, y)` in the integral bivariate Laurent
polynomial algebra `AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ)`, defined as
`x ^ (P.rk P.E - |P.E|) * y ^ (-P.rk P.E) * toBivLaurent P.homogenizeTutte`. -/
noncomputable def normTutteLaurent (P : BasePolymatroid α) :
    AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ) :=
  AddMonoidAlgebra.single (bivExpInt (P.rk P.E - (P.E.card : ℤ)) (-P.rk P.E)) 1 *
    toBivLaurent P.homogenizeTutte

/-- Definitional unfolding of `normTutteLaurent`. -/
theorem normTutteLaurent_def (P : BasePolymatroid α) :
    P.normTutteLaurent =
      AddMonoidAlgebra.single (bivExpInt (P.rk P.E - (P.E.card : ℤ)) (-P.rk P.E)) 1 *
        toBivLaurent P.homogenizeTutte := rfl

/-- Explicit bivariate Laurent support-sum expansion of `P.normTutteLaurent` over
`P.tuttePoly.support`. -/
theorem normTutteLaurent_eq (P : BasePolymatroid α) :
    P.normTutteLaurent = ∑ m ∈ P.tuttePoly.support,
      AddMonoidAlgebra.single
        (bivExpInt ((m 0 : ℤ) + P.rk P.E - (P.E.card : ℤ)) ((m 1 : ℤ) - P.rk P.E))
        (P.tuttePoly.coeff m) *
      (AddMonoidAlgebra.single (bivExpInt 1 0) 1 +
        AddMonoidAlgebra.single (bivExpInt 0 1) 1 -
        AddMonoidAlgebra.single (bivExpInt 1 1) 1) ^ (P.E.card - (m 0 + m 1)) := by
  rw [normTutteLaurent_def, homogenizeTutte_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, toBivLaurent_monomial, map_pow, ← mul_assoc, AddMonoidAlgebra.single_mul_single,
    one_mul, bivExpInt_add]
  congr 2
  · congr 1 <;> ring
  · simp [AddMonoidAlgebra.single_mul_single]

/-- Integer `[x^i y^j]`-coefficient extraction for `P.normTutteLaurent` in terms of
`P.homogenizeTutte`. -/
theorem coeff_normTutteLaurent_bivExpInt (P : BasePolymatroid α) (i j : ℤ) :
    P.normTutteLaurent.coeff (bivExpInt i j) =
      if 0 ≤ i + (P.E.card : ℤ) - P.rk P.E ∧ 0 ≤ j + P.rk P.E then
        P.homogenizeTutte.coeff (Finsupp.equivFunOnFinite.symm
          ![(i + (P.E.card : ℤ) - P.rk P.E).toNat, (j + P.rk P.E).toNat])
      else 0 := by
  rw [normTutteLaurent_def, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, bivExpInt_neg,
    bivExpInt_add, coeff_toBivLaurent_bivExpInt]
  have hi : -(P.rk P.E - (P.E.card : ℤ)) + i = i + (P.E.card : ℤ) - P.rk P.E := by ring
  have hj : - -P.rk P.E + j = j + P.rk P.E := by ring
  rw [hi, hj]

/-- Shifted nonnegative-index `[x^{r + d - n} y^{s - d}]` coefficient identity between
`P.normTutteLaurent` and `P.homogenizeTutte`. -/
theorem coeff_normTutteLaurent_shift (P : BasePolymatroid α) (r s : ℕ) :
    P.normTutteLaurent.coeff
        (bivExpInt ((r : ℤ) + P.rk P.E - (P.E.card : ℤ)) ((s : ℤ) - P.rk P.E)) =
      P.homogenizeTutte.coeff (Finsupp.equivFunOnFinite.symm ![r, s]) := by
  rw [P.coeff_normTutteLaurent_bivExpInt]
  have hr : (r : ℤ) + P.rk P.E - (P.E.card : ℤ) + (P.E.card : ℤ) - P.rk P.E = (r : ℤ) := by ring
  have hs : (s : ℤ) - P.rk P.E + P.rk P.E = (s : ℤ) := by ring
  rw [hr, hs]
  simp

/-- Vanishing of `[x^i y^j] P.normTutteLaurent` below the Laurent shift `(rk(E) - |E|, -rk(E))`. -/
theorem coeff_normTutteLaurent_eq_zero_of_lt (P : BasePolymatroid α) {i j : ℤ}
    (h : i < P.rk P.E - (P.E.card : ℤ) ∨ j < -P.rk P.E) :
    P.normTutteLaurent.coeff (bivExpInt i j) = 0 := by
  rw [P.coeff_normTutteLaurent_bivExpInt]
  split_ifs with h0
  · omega
  · rfl

private lemma degree_homFactor_le {b : Fin 2 →₀ ℕ} (hb : b ∈ homFactor.support) :
    b 0 ≤ 1 ∧ b 1 ≤ 1 := by
  have h1 : homFactor = MvPolynomial.monomial (Finsupp.single 0 1) 1 +
      MvPolynomial.monomial (Finsupp.single 1 1) 1 +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (-1) := by
    rw [homFactor, sub_eq_add_neg, MvPolynomial.X, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul, ← map_neg]
  rw [h1] at hb
  rcases Finset.mem_union.mp (MvPolynomial.support_add hb) with h12 | h3
  · rcases Finset.mem_union.mp (MvPolynomial.support_add h12) with h0 | h1'
    · have hb0 : b = Finsupp.single 0 1 := by
        simpa [MvPolynomial.support_monomial] using h0
      subst hb0; simp
    · have hb1 : b = Finsupp.single 1 1 := by
        simpa [MvPolynomial.support_monomial] using h1'
      subst hb1; simp
  · have hb2 : b = Finsupp.single 0 1 + Finsupp.single 1 1 := by
      simpa [MvPolynomial.support_monomial] using h3
    subst hb2; simp

private lemma degree_homFactor_pow_le (k : ℕ) {d : Fin 2 →₀ ℕ}
    (hd : d ∈ (homFactor ^ k).support) : d 0 ≤ k ∧ d 1 ≤ k := by
  induction k generalizing d with
  | zero =>
    rw [pow_zero] at hd
    have hd0 : d = 0 := by
      by_contra hne
      exact MvPolynomial.mem_support_iff.mp hd (by simp [MvPolynomial.coeff_one, Ne.symm hne])
    subst hd0; simp
  | succ k ih =>
    rw [pow_succ] at hd
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd)
    obtain ⟨ha0, ha1⟩ := ih ha
    obtain ⟨hb0, hb1⟩ := degree_homFactor_le hb
    simp only [Finsupp.coe_add, Pi.add_apply]; omega

private lemma support_homogenizeTutte_bounds (P : BasePolymatroid α) {d : Fin 2 →₀ ℕ}
    (hd : d ∈ P.homogenizeTutte.support) : d 0 ≤ P.E.card ∧ d 1 ≤ P.E.card := by
  classical
  rw [homogenizeTutte_def] at hd
  obtain ⟨m, hm, hmd⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hmd)
  have ha_eq : a = m := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp ha
      (by simp [MvPolynomial.coeff_monomial, Ne.symm hne])
  have hm_le := P.support_tuttePoly_add_le m hm
  obtain ⟨hb0, hb1⟩ := degree_homFactor_pow_le (P.E.card - (m 0 + m 1)) hb
  rw [ha_eq]; simp only [Finsupp.coe_add, Pi.add_apply]; omega

/-- Sharp support box for `P.normTutteLaurent`: every monomial `x^i y^j` appearing with nonzero
coefficient in `P.normTutteLaurent` satisfies `P.rk P.E - |P.E| ≤ i ≤ P.rk P.E` and
`-P.rk P.E ≤ j ≤ |P.E| - P.rk P.E`. -/
theorem mem_support_normTutteLaurent_bounds (P : BasePolymatroid α) {m : Fin 2 →₀ ℤ}
    (hm : m ∈ P.normTutteLaurent.coeff.support) :
    P.rk P.E - (P.E.card : ℤ) ≤ m 0 ∧ m 0 ≤ P.rk P.E ∧
      -P.rk P.E ≤ m 1 ∧ m 1 ≤ (P.E.card : ℤ) - P.rk P.E := by
  have hne : P.normTutteLaurent.coeff (bivExpInt (m 0) (m 1)) ≠ 0 := by
    rw [bivExpInt_apply_eq]; exact Finsupp.mem_support_iff.mp hm
  rw [P.coeff_normTutteLaurent_bivExpInt] at hne
  split_ifs at hne with hnonneg
  · have hmem : bivExpNat (m 0 + (P.E.card : ℤ) - P.rk P.E).toNat (m 1 + P.rk P.E).toNat ∈
        P.homogenizeTutte.support := MvPolynomial.mem_support_iff.mpr hne
    obtain ⟨hd0, hd1⟩ := P.support_homogenizeTutte_bounds hmem
    rw [bivExpNat_apply_zero] at hd0
    rw [bivExpNat_apply_one] at hd1
    omega
  · exact (hne rfl).elim

end HomogenizeAndLaurent

/-! ### 3. Field Evaluations, Rational-Function Invariant, and Laurent Injectivity -/

section RationalAndFieldEval

variable {α : Type*}

/-- Evaluation of the normalized polymatroid Tutte invariant `T_P(x, y)` in any field `K` at
`(x, y : K)`. -/
noncomputable def normTutteEval {K : Type*} [Field K] (P : BasePolymatroid α) (x y : K) : K :=
  let w := x + y - x * y
  w ^ P.E.card / (x ^ ((P.E.card : ℤ) - P.rk P.E) * y ^ P.rk P.E) *
    @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K) ![x / w, y / w] P.tuttePoly

/-- Definitional unfolding of `normTutteEval`. -/
theorem normTutteEval_def {K : Type*} [Field K] (P : BasePolymatroid α) (x y : K) :
    P.normTutteEval x y =
      (x + y - x * y) ^ P.E.card / (x ^ ((P.E.card : ℤ) - P.rk P.E) * y ^ P.rk P.E) *
        @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K)
          ![x / (x + y - x * y), y / (x + y - x * y)] P.tuttePoly := rfl

/-- Canonical normalized polymatroid Tutte invariant `T_P(x, y)` in the rational function field
`FractionRing (MvPolynomial (Fin 2) ℤ)`. -/
noncomputable def normTuttePoly (P : BasePolymatroid α) :
    FractionRing (MvPolynomial (Fin 2) ℤ) :=
  P.normTutteEval
    (algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
      (MvPolynomial.X 0))
    (algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
      (MvPolynomial.X 1))

/-- Definitional unfolding of `normTuttePoly`. -/
theorem normTuttePoly_def (P : BasePolymatroid α) :
    P.normTuttePoly = P.normTutteEval
      (algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
        (MvPolynomial.X 0))
      (algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
        (MvPolynomial.X 1)) := rfl

/-- Ring homomorphism evaluating a bivariate integer Laurent polynomial
`f : AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ)` at nonzero elements `x, y` of a field `K` via
`single m c ↦ (c : K) * (x ^ m 0 * y ^ m 1)`. -/
noncomputable def bivLaurentEval {K : Type*} [Field K] (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ) →+* K :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom K)
    { toFun := fun m ↦ x ^ (Multiplicative.toAdd m 0) * y ^ (Multiplicative.toAdd m 1)
      map_one' := by simp
      map_mul' := fun m₁ m₂ ↦ by
        simp only [toAdd_mul, Finsupp.coe_add, Pi.add_apply, zpow_add₀ hx, zpow_add₀ hy]
        ring }
    (fun _ _ ↦ Commute.all _ _)

/-- Explicit support-sum formula for `bivLaurentEval`. -/
theorem bivLaurentEval_def {K : Type*} [Field K] (x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (f : AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ)) :
    bivLaurentEval x y hx hy f =
      f.coeff.sum (fun m c ↦ (c : K) * (x ^ m 0 * y ^ m 1)) := rfl

@[simp] theorem bivLaurentEval_single {K : Type*} [Field K] (x y : K) (hx : x ≠ 0) (hy : y ≠ 0)
    (m : Fin 2 →₀ ℤ) (c : ℤ) :
    bivLaurentEval x y hx hy (AddMonoidAlgebra.single m c) = (c : K) * (x ^ m 0 * y ^ m 1) := by
  simp [bivLaurentEval]

@[simp] theorem bivLaurentEval_toBivLaurent {K : Type*} [Field K] (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (p : MvPolynomial (Fin 2) ℤ) :
    bivLaurentEval x y hx hy (toBivLaurent p) =
      @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K) ![x, y] p := by
  rw [← aeval_int_alg_congr inferInstance (Ring.toIntAlgebra K)]
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add q r hq hr => simp [hq, hr]
  | mul_X q i hq => fin_cases i <;> simp [hq]

/-- `swapBivLaurent` swaps the evaluation arguments `(x, y) ↦ (y, x)` of `bivLaurentEval`. -/
theorem bivLaurentEval_swapBivLaurent {K : Type*} [Field K] (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (f : AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ)) :
    bivLaurentEval x y hx hy (swapBivLaurent f) = bivLaurentEval y x hy hx f := by
  induction f using AddMonoidAlgebra.induction_on with
  | add g h hg hh => simp [hg, hh]
  | of m =>
    rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd, ← bivExpInt_apply_eq m,
      swapBivLaurent_single_bivExpInt, bivLaurentEval_single, bivLaurentEval_single]
    simp; ring
  | smul r g hg =>
    rw [zsmul_eq_mul, map_mul, map_mul, map_mul, map_intCast, map_intCast, map_intCast, hg]

/-- The first generator `X 0` is nonzero in `FractionRing (MvPolynomial (Fin 2) ℤ)`. -/
theorem fractionRing_X_zero_ne_zero :
    algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
      (MvPolynomial.X 0) ≠ 0 := fun h ↦ by
  have h0 := congrArg (MvPolynomial.eval ![(1 : ℤ), 0])
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) _ (h.trans (map_zero _).symm))
  simp at h0

/-- The second generator `X 1` is nonzero in `FractionRing (MvPolynomial (Fin 2) ℤ)`. -/
theorem fractionRing_X_one_ne_zero :
    algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
      (MvPolynomial.X 1) ≠ 0 := fun h ↦ by
  have h0 := congrArg (MvPolynomial.eval ![(0 : ℤ), 1])
    (IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) _ (h.trans (map_zero _).symm))
  simp at h0

/-- `X 0 + X 1 - X 0 * X 1` is nonzero in `FractionRing (MvPolynomial (Fin 2) ℤ)`. -/
theorem fractionRing_denom_ne_zero :
    let K := FractionRing (MvPolynomial (Fin 2) ℤ)
    let x := algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 0)
    let y := algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 1)
    x + y - x * y ≠ 0 := fun h ↦ by
  have h0 : (MvPolynomial.X 0 + MvPolynomial.X 1 -
      MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
      (by simpa [map_sub, map_add, map_mul] using h)
  have hev := congrArg (MvPolynomial.eval ![(1 : ℤ), 1]) h0; simp at hev

/-- Evaluating `toBivLaurent p` at the canonical generators of
`FractionRing (MvPolynomial (Fin 2) ℤ)` coincides with `algebraMap`. -/
theorem bivLaurentEval_fractionRing_toBivLaurent (p : MvPolynomial (Fin 2) ℤ) :
    let K := FractionRing (MvPolynomial (Fin 2) ℤ)
    bivLaurentEval
      (algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 0))
      (algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 1))
      fractionRing_X_zero_ne_zero fractionRing_X_one_ne_zero (toBivLaurent p) =
    algebraMap (MvPolynomial (Fin 2) ℤ) K p := by
  intro K
  rw [bivLaurentEval_toBivLaurent, ← aeval_int_alg_congr inferInstance (Ring.toIntAlgebra K)]
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add q r hq hr => simp [hq, hr]
  | mul_X q i hq => fin_cases i <;> simp [hq]

/-- Canonical Laurent evaluation into `FractionRing (MvPolynomial (Fin 2) ℤ)` is injective. -/
theorem bivLaurentEval_fractionRing_injective :
    let K := FractionRing (MvPolynomial (Fin 2) ℤ)
    Function.Injective (bivLaurentEval
      (algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 0))
      (algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 1))
      fractionRing_X_zero_ne_zero fractionRing_X_one_ne_zero) := by
  intro K
  let ev := bivLaurentEval
    (algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 0))
    (algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 1))
    fractionRing_X_zero_ne_zero fractionRing_X_one_ne_zero
  refine (injective_iff_map_eq_zero ev).mpr fun f hf ↦ ?_
  classical
  let N : ℕ := f.coeff.support.sup (fun m ↦ (-m 0).toNat + (-m 1).toNat)
  let g : AddMonoidAlgebra ℤ (Fin 2 →₀ ℤ) := AddMonoidAlgebra.single (bivExpInt N N) 1 * f
  have hg_nonneg : ∀ m ∈ g.coeff.support, 0 ≤ m 0 ∧ 0 ≤ m 1 := fun m hm ↦ by
    have hne : g.coeff (bivExpInt (m 0) (m 1)) ≠ 0 := by
      rw [bivExpInt_apply_eq]; exact Finsupp.mem_support_iff.mp hm
    dsimp only [g] at hne
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, bivExpInt_neg, bivExpInt_add] at hne
    have hmem : bivExpInt (-(N : ℤ) + m 0) (-(N : ℤ) + m 1) ∈ f.coeff.support :=
      Finsupp.mem_support_iff.mpr hne
    have hsup := Finset.le_sup (f := fun u : Fin 2 →₀ ℤ ↦ (-u 0).toNat + (-u 1).toNat) hmem
    rw [bivExpInt_apply_zero, bivExpInt_apply_one] at hsup; omega
  let p : MvPolynomial (Fin 2) ℤ := ∑ m ∈ g.coeff.support,
    MvPolynomial.monomial (bivExpNat (m 0).toNat (m 1).toNat) (g.coeff m)
  have hgp : toBivLaurent p = g := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
    rw [← bivExpInt_apply_eq m, coeff_toBivLaurent_bivExpInt]
    split_ifs with h01
    · dsimp only [p]; rw [MvPolynomial.coeff_sum]
      have hneq : ∀ u ∈ g.coeff.support, u ≠ bivExpInt (m 0) (m 1) →
          bivExpNat (u 0).toNat (u 1).toNat ≠ bivExpNat (m 0).toNat (m 1).toNat :=
        fun u hu hne heq ↦ hne <| by
          obtain ⟨hu0, hu1⟩ := hg_nonneg u hu
          have h0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ (d 0 : ℤ)) heq
          have h1 := congrArg (fun d : Fin 2 →₀ ℕ ↦ (d 1 : ℤ)) heq
          simp only [bivExpNat_apply_zero, bivExpNat_apply_one, Int.toNat_of_nonneg hu0,
            Int.toNat_of_nonneg hu1, Int.toNat_of_nonneg h01.1, Int.toNat_of_nonneg h01.2] at h0 h1
          rw [← bivExpInt_apply_eq u, h0, h1]
      by_cases hm : bivExpInt (m 0) (m 1) ∈ g.coeff.support
      · rw [Finset.sum_eq_single (bivExpInt (m 0) (m 1))
          (fun u hu hne ↦ by rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h ↦
            (hneq u hu hne h).elim])
          (fun h ↦ (h hm).elim)]
        simp [bivExpNat]
      · rw [Finset.sum_eq_zero (fun u hu ↦ by
          rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h ↦
            (hneq u hu (fun hu_eq ↦ hm (hu_eq ▸ hu)) h).elim]),
          Finsupp.notMem_support_iff.mp hm]
    · by_contra hne
      rw [bivExpInt_apply_eq] at hne
      exact h01 (hg_nonneg m (Finsupp.mem_support_iff.mpr (Ne.symm hne)))
  have hev_p : algebraMap (MvPolynomial (Fin 2) ℤ) K p = 0 := by
    rw [← bivLaurentEval_fractionRing_toBivLaurent p, hgp]; dsimp only [g]
    rw [map_mul, hf, mul_zero]
  have hp0 : p = 0 := IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) K
    (hev_p.trans (map_zero _).symm)
  have hg0 : g = 0 := by rw [← hgp, hp0, map_zero]
  calc f = AddMonoidAlgebra.single 0 1 * f := by rw [← AddMonoidAlgebra.one_def, one_mul]
    _ = AddMonoidAlgebra.single (bivExpInt (-(N : ℤ)) (-(N : ℤ))) 1 * g := by
        dsimp only [g]; rw [← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul]; simp
    _ = 0 := by rw [hg0, mul_zero]

/-- For `x, y : K` with `x + y - x * y ≠ 0`, `P.normTutteEval x y` equals
`x ^ (P.rk P.E - |P.E|) * y ^ (-P.rk P.E) * aeval ![x, y] P.homogenizeTutte`. -/
theorem normTutteEval_eq_zpow_mul_homogenizeTutte {K : Type*} [Field K] (P : BasePolymatroid α)
    {x y : K} (hw : x + y - x * y ≠ 0) :
    P.normTutteEval x y =
      x ^ (P.rk P.E - (P.E.card : ℤ)) * y ^ (-P.rk P.E) *
        @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K) ![x, y] P.homogenizeTutte := by
  let w : K := x + y - x * y
  have hhom : @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K) ![x, y] P.homogenizeTutte =
      w ^ P.E.card *
        @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K) ![x / w, y / w] P.tuttePoly := by
    rw [← aeval_int_alg_congr inferInstance (Ring.toIntAlgebra K),
      ← aeval_int_alg_congr inferInstance (Ring.toIntAlgebra K)]
    exact P.aeval_homogenizeTutte_of_mul_eq (div_mul_cancel₀ x hw) (div_mul_cancel₀ y hw)
  rw [normTutteEval_def]
  change w ^ P.E.card / (x ^ ((P.E.card : ℤ) - P.rk P.E) * y ^ P.rk P.E) * _ = _
  rw [div_mul_eq_mul_div, ← hhom, div_eq_inv_mul, mul_inv, ← zpow_neg, ← zpow_neg,
    show -((P.E.card : ℤ) - P.rk P.E) = P.rk P.E - (P.E.card : ℤ) by ring]

/-- On nonzero `x, y : K` with `x + y - x * y ≠ 0`, `P.normTutteEval x y` agrees with evaluating
`P.normTutteLaurent` via `bivLaurentEval`. -/
theorem normTutteEval_eq_bivLaurentEval {K : Type*} [Field K] (P : BasePolymatroid α)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hw : x + y - x * y ≠ 0) :
    P.normTutteEval x y = bivLaurentEval x y hx hy P.normTutteLaurent := by
  rw [P.normTutteEval_eq_zpow_mul_homogenizeTutte hw, normTutteLaurent_def, map_mul,
    bivLaurentEval_single, bivLaurentEval_toBivLaurent]
  simp

/-- `P.normTuttePoly` in `FractionRing (MvPolynomial (Fin 2) ℤ)` equals the canonical Laurent
evaluation of `P.normTutteLaurent`. -/
theorem normTuttePoly_eq_bivLaurentEval (P : BasePolymatroid α) :
    let K := FractionRing (MvPolynomial (Fin 2) ℤ)
    P.normTuttePoly = bivLaurentEval
      (algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 0))
      (algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 1))
      fractionRing_X_zero_ne_zero fractionRing_X_one_ne_zero P.normTutteLaurent :=
  P.normTutteEval_eq_bivLaurentEval fractionRing_X_zero_ne_zero fractionRing_X_one_ne_zero
    fractionRing_denom_ne_zero

/-- Two base polymatroids have equal rational-function normalized Tutte invariants if and only if
they have equal integral bivariate Laurent invariants. -/
theorem normTuttePoly_eq_iff_normTutteLaurent_eq {β : Type*}
    (P : BasePolymatroid α) (Q : BasePolymatroid β) :
    P.normTuttePoly = Q.normTuttePoly ↔ P.normTutteLaurent = Q.normTutteLaurent := by
  rw [P.normTuttePoly_eq_bivLaurentEval, Q.normTuttePoly_eq_bivLaurentEval]
  exact bivLaurentEval_fractionRing_injective.eq_iff

/-- Equality of `normTuttePoly` implies equality of `normTutteLaurent`. -/
theorem normTutteLaurent_eq_of_normTuttePoly_eq {β : Type*}
    {P : BasePolymatroid α} {Q : BasePolymatroid β}
    (h : P.normTuttePoly = Q.normTuttePoly) : P.normTutteLaurent = Q.normTutteLaurent :=
  (P.normTuttePoly_eq_iff_normTutteLaurent_eq Q).mp h

private lemma aeval_eq_eval_int (v : Fin 2 → ℤ) (p : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.aeval v p = MvPolynomial.eval v p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add q r _ _ => simp_all
  | mul_X q i _ => fin_cases i <;> simp_all

@[simp] theorem eval_one_one_tuttePoly (P : BasePolymatroid α) :
    MvPolynomial.eval ![(1 : ℤ), 1] P.tuttePoly = P.basesFinset.card := by
  let l : LinearOrder α := @linearOrderOfSTO α WellOrderingRel inferInstance (Classical.decRel _)
  rw [tuttePoly_def, @tuttePolyOrd_def α l, map_sum]
  have h1 : ∀ a ∈ P.basesFinset,
      MvPolynomial.eval ![(1 : ℤ), 1] (@tutteTermOrd α l P a) = 1 := fun a _ ↦ by
    simp only [@tutteTermOrd_def α l, map_mul, map_pow, map_sub, map_add, map_one,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_pow, mul_one, add_sub_cancel_right]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one]

@[simp] theorem eval_one_one_homogenizeTutte (P : BasePolymatroid α) :
    MvPolynomial.eval ![(1 : ℤ), 1] P.homogenizeTutte = P.basesFinset.card := by
  have h := P.aeval_homogenizeTutte_of_mul_eq (R := ℤ) (x := 1) (y := 1) (u := 1) (v := 1)
    (by norm_num) (by norm_num)
  rw [aeval_eq_eval_int, aeval_eq_eval_int, P.eval_one_one_tuttePoly] at h
  simpa using h

@[simp] theorem normTutteEval_one_one {K : Type*} [Field K] (P : BasePolymatroid α) :
    P.normTutteEval (1 : K) 1 = P.basesFinset.card := by
  rw [P.normTutteEval_eq_zpow_mul_homogenizeTutte (by norm_num)]
  have hev : ∀ p : MvPolynomial (Fin 2) ℤ,
      @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K) ![(1 : K), 1] p =
        (MvPolynomial.eval ![(1 : ℤ), 1] p : K) := fun p ↦ by
    rw [← aeval_int_alg_congr inferInstance (Ring.toIntAlgebra K)]
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add q r hq hr => simp [hq, hr]
    | mul_X q i hq => fin_cases i <;> simp [hq]
  rw [one_zpow, one_zpow, one_mul, one_mul, hev, P.eval_one_one_homogenizeTutte, Int.cast_natCast]

/-- `P.homogenizeTutte` is never the zero polynomial. -/
theorem homogenizeTutte_ne_zero (P : BasePolymatroid α) : P.homogenizeTutte ≠ 0 := fun h ↦ by
  have hev := P.eval_one_one_homogenizeTutte
  rw [h, map_zero] at hev
  exact (Finset.card_pos.mpr P.basesFinset_nonempty).ne' (Int.ofNat.inj hev.symm)

/-- `P.normTutteLaurent` is never zero. -/
theorem normTutteLaurent_ne_zero (P : BasePolymatroid α) : P.normTutteLaurent ≠ 0 := fun h ↦ by
  have hev := P.normTutteEval_eq_bivLaurentEval (K := ℚ) (x := 1) (y := 1)
    one_ne_zero one_ne_zero (by norm_num)
  rw [h, map_zero, P.normTutteEval_one_one, Nat.cast_eq_zero] at hev
  exact (Finset.card_pos.mpr P.basesFinset_nonempty).ne' hev

/-- `P.normTuttePoly` is never zero. -/
theorem normTuttePoly_ne_zero (P : BasePolymatroid α) : P.normTuttePoly ≠ 0 := fun h ↦ by
  rw [P.normTuttePoly_eq_bivLaurentEval] at h
  exact P.normTutteLaurent_ne_zero
    (bivLaurentEval_fractionRing_injective (h.trans (map_zero _).symm))

end RationalAndFieldEval

/-! ### 4. Deletion–Contraction Recurrences, Invariances, Translation, and Duality -/

section SymmetriesAndRecurrences

variable {α β : Type*}

/-- If `P.E = ∅`, then `P.homogenizeTutte = 1`. -/
theorem homogenizeTutte_of_E_eq_empty {P : BasePolymatroid α} (hE : P.E = ∅) :
    P.homogenizeTutte = 1 := by
  change homogenizeBiv P.E.card P.tuttePoly = 1
  rw [P.tuttePoly_of_E_eq_empty hE, hE, Finset.card_empty, homogenizeBiv_one, pow_zero]

@[simp] theorem empty_homogenizeTutte : (empty α).homogenizeTutte = 1 :=
  homogenizeTutte_of_E_eq_empty empty_E

/-- If `P.E = ∅`, then `P.normTutteLaurent = 1`. -/
theorem normTutteLaurent_of_E_eq_empty {P : BasePolymatroid α} (hE : P.E = ∅) :
    P.normTutteLaurent = 1 := by
  rw [normTutteLaurent_def, P.homogenizeTutte_of_E_eq_empty hE, map_one, mul_one, hE,
    P.rk_empty, Finset.card_empty]
  simp [AddMonoidAlgebra.one_def]

@[simp] theorem empty_normTutteLaurent : (empty α).normTutteLaurent = 1 :=
  normTutteLaurent_of_E_eq_empty empty_E

/-- If `P.E = ∅`, then `P.normTuttePoly = 1`. -/
theorem normTuttePoly_of_E_eq_empty {P : BasePolymatroid α} (hE : P.E = ∅) :
    P.normTuttePoly = 1 := by
  rw [P.normTuttePoly_eq_bivLaurentEval, P.normTutteLaurent_of_E_eq_empty hE, map_one]

@[simp] theorem empty_normTuttePoly : (empty α).normTuttePoly = 1 :=
  normTuttePoly_of_E_eq_empty empty_E

/-- Degenerate deletion–contraction recurrence for `homogenizeTutte`: when `t ∈ P.E` has
`P.maxCoord t = P.minCoord t`, `P.homogenizeTutte = X 0 * X 1 * (P.delete {t}).homogenizeTutte`. -/
theorem homogenizeTutte_eq_mul_delete_of_maxCoord_eq_minCoord {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (hdeg : P.maxCoord t = P.minCoord t) :
    P.homogenizeTutte =
      MvPolynomial.X 0 * MvPolynomial.X 1 * (P.delete {t}).homogenizeTutte := by
  classical
  have hcard : P.E.card = (P.delete {t}).E.card + 1 := by
    rw [delete_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_add_one ht]
  have hexp : (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) * (P.delete {t}).tuttePoly =
      MvPolynomial.X 0 * (P.delete {t}).tuttePoly +
        MvPolynomial.X 1 * (P.delete {t}).tuttePoly - (P.delete {t}).tuttePoly := by ring
  change homogenizeBiv P.E.card P.tuttePoly =
    MvPolynomial.X 0 * MvPolynomial.X 1 * homogenizeBiv (P.delete {t}).E.card
      (P.delete {t}).tuttePoly
  rw [P.tuttePoly_eq_mul_delete_of_maxCoord_eq_minCoord ht hdeg, hcard, hexp, map_sub, map_add,
    homogenizeBiv_X_mul 0 _ (P.delete {t}).support_tuttePoly_add_le,
    homogenizeBiv_X_mul 1 _ (P.delete {t}).support_tuttePoly_add_le,
    homogenizeBiv_succ_of_le _ (P.delete {t}).support_tuttePoly_add_le]
  dsimp only [homFactor]; ring

/-- Non-degenerate slice deletion–contraction recurrence for `homogenizeTutte`: when `t ∈ P.E` has
`P.minCoord t < P.maxCoord t`. -/
theorem homogenizeTutte_eq_of_minCoord_lt_maxCoord {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (hlt : P.minCoord t < P.maxCoord t) :
    P.homogenizeTutte =
      MvPolynomial.X 0 * (P.delete {t}).homogenizeTutte +
        MvPolynomial.X 1 * (P.contract {t}).homogenizeTutte +
        (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1) *
          ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
            (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).homogenizeTutte := by
  classical
  have hcard_del : (P.delete {t}).E.card = P.E.card - 1 := by
    rw [delete_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht]
  have hcard_con : (P.contract {t}).E.card = P.E.card - 1 := by
    rw [contract_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht]
  have hcard_pos : 0 < P.E.card := Finset.card_pos.mpr ⟨t, ht⟩
  have hcard : P.E.card = (P.E.card - 1) + 1 := by omega
  change homogenizeBiv P.E.card P.tuttePoly = _
  rw [P.tuttePoly_eq_of_minCoord_lt_maxCoord ht hlt, hcard, map_add, map_add, map_sum,
    homogenizeBiv_X_mul 0 _ (fun d hd ↦ hcard_del ▸ (P.delete {t}).support_tuttePoly_add_le d hd),
    homogenizeBiv_X_mul 1 _ (fun d hd ↦ hcard_con ▸ (P.contract {t}).support_tuttePoly_add_le d hd),
    Finset.mul_sum]
  congr 1
  · congr 1
    · rw [← hcard_del]; rfl
    · rw [← hcard_con]; rfl
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    let R := P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)
    have hR : R.E.card = P.E.card - 1 := by rw [eraseSlice_E, Finset.card_erase_of_mem ht]
    rw [homogenizeBiv_succ_of_le _ (fun d hd ↦ hR ▸ R.support_tuttePoly_add_le d hd), ← hR]
    rfl

/-- Degenerate deletion–contraction recurrence for `normTutteLaurent`: when `t ∈ P.E` has
`P.maxCoord t = P.minCoord t`, `P.normTutteLaurent` multiplies `(P.delete {t}).normTutteLaurent`
by `x ^ (P.minCoord t) * y ^ (1 - P.minCoord t)`. -/
theorem normTutteLaurent_eq_mul_delete_of_maxCoord_eq_minCoord {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (hdeg : P.maxCoord t = P.minCoord t) :
    P.normTutteLaurent =
      AddMonoidAlgebra.single (bivExpInt (P.minCoord t) (1 - P.minCoord t)) 1 *
        (P.delete {t}).normTutteLaurent := by
  classical
  have hcard : (P.E.card : ℤ) = ((P.delete {t}).E.card : ℤ) + 1 := by
    rw [delete_E, Finset.sdiff_singleton_eq_erase, ← Nat.cast_one, ← Nat.cast_add,
      Finset.card_erase_add_one ht]
  have hrk : (P.delete {t}).rk (P.delete {t}).E = P.rk P.E - P.minCoord t := by
    rw [delete_E, delete_rk, sdiff_idem, Finset.sdiff_singleton_eq_erase, minCoord_eq]; ring
  rw [normTutteLaurent_def, P.homogenizeTutte_eq_mul_delete_of_maxCoord_eq_minCoord ht hdeg,
    map_mul, map_mul, toBivLaurent_X_zero, toBivLaurent_X_one, normTutteLaurent_def, hcard, hrk]
  simp only [← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, bivExpInt_add]
  congr 3 <;> ring

/-- Single-element ground set formula: when `P.E = {t}`,
`P.normTutteLaurent = single (bivExpInt (P.rk {t}) (1 - P.rk {t})) 1`. -/
theorem normTutteLaurent_of_E_eq_singleton {P : BasePolymatroid α} {t : α} (hE : P.E = {t}) :
    P.normTutteLaurent =
      AddMonoidAlgebra.single (bivExpInt (P.rk {t}) (1 - P.rk {t})) 1 := by
  have ht : t ∈ P.E := by simp [hE]
  have hmin : P.minCoord t = P.rk {t} := by
    classical rw [minCoord_eq, hE, Finset.erase_singleton, P.rk_empty, sub_zero]
  have hdeg : P.maxCoord t = P.minCoord t := by rw [maxCoord_def, hmin]
  have hdelE : (P.delete {t}).E = ∅ := by classical simp [hE]
  rw [P.normTutteLaurent_eq_mul_delete_of_maxCoord_eq_minCoord ht hdeg, hmin,
    normTutteLaurent_of_E_eq_empty hdelE, mul_one]

/-- Non-degenerate slice deletion–contraction recurrence for `normTutteLaurent`: when `t ∈ P.E`
has `P.minCoord t < P.maxCoord t`. -/
theorem normTutteLaurent_eq_of_minCoord_lt_maxCoord {P : BasePolymatroid α} {t : α}
    (ht : t ∈ P.E) (hlt : P.minCoord t < P.maxCoord t) :
    P.normTutteLaurent =
      AddMonoidAlgebra.single (bivExpInt (P.minCoord t) (-P.minCoord t)) 1 *
          (P.delete {t}).normTutteLaurent +
        AddMonoidAlgebra.single (bivExpInt (P.maxCoord t - 1) (1 - P.maxCoord t)) 1 *
          (P.contract {t}).normTutteLaurent +
        ∑ j ∈ (Finset.Ioo (P.minCoord t) (P.maxCoord t)).attach,
          (AddMonoidAlgebra.single (bivExpInt j.1 (-j.1)) 1 +
            AddMonoidAlgebra.single (bivExpInt (j.1 - 1) (1 - j.1)) 1 -
            AddMonoidAlgebra.single (bivExpInt j.1 (1 - j.1)) 1) *
            (P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)).normTutteLaurent := by
  classical
  have hpos : 0 < P.E.card := Finset.card_pos.mpr ⟨t, ht⟩
  have hcard_del : ((P.delete {t}).E.card : ℤ) = (P.E.card : ℤ) - 1 := by
    rw [delete_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht]; omega
  have hcard_con : ((P.contract {t}).E.card : ℤ) = (P.E.card : ℤ) - 1 := by
    rw [contract_E, Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem ht]; omega
  have hrk_del : (P.delete {t}).rk (P.delete {t}).E = P.rk P.E - P.minCoord t := by
    rw [delete_E, delete_rk, sdiff_idem, Finset.sdiff_singleton_eq_erase, minCoord_eq]; ring
  have hrk_con : (P.contract {t}).rk (P.contract {t}).E = P.rk P.E - P.maxCoord t := by
    rw [contract_E, contract_rk, maxCoord_def, Finset.sdiff_union_of_subset
      (Finset.singleton_subset_iff.mpr ht)]
  rw [normTutteLaurent_def, P.homogenizeTutte_eq_of_minCoord_lt_maxCoord ht hlt, map_add, map_add,
    mul_add, mul_add, map_mul, map_mul, map_mul, map_sum, toBivLaurent_X_zero,
    toBivLaurent_X_one, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · congr 1
    · rw [normTutteLaurent_def, hcard_del, hrk_del, ← mul_assoc, ← mul_assoc,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul,
        bivExpInt_add, bivExpInt_add]
      congr 3 <;> ring
    · rw [normTutteLaurent_def, hcard_con, hrk_con, ← mul_assoc, ← mul_assoc,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul,
        bivExpInt_add, bivExpInt_add]
      congr 3 <;> ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    let R := P.eraseSlice ht (P.mem_coordRange_of_mem_Ioo j.2)
    have hcard_R : (R.E.card : ℤ) = (P.E.card : ℤ) - 1 := by
      rw [eraseSlice_E, Finset.card_erase_of_mem ht]; omega
    have hrk_R : R.rk R.E = P.rk P.E - j.1 := by
      rw [eraseSlice_E, P.eraseSlice_rk_of_subset ht _ Finset.Subset.rfl, Finset.insert_erase ht]
      have hj_gt : P.minCoord t < j.1 := (Finset.mem_Ioo.mp j.2).1
      have hmin_eq := P.minCoord_eq t; exact min_eq_right (by omega)
    rw [normTutteLaurent_def (P := R), hcard_R, hrk_R]
    have hw : toBivLaurent (MvPolynomial.X 0 + MvPolynomial.X 1 -
        MvPolynomial.X 0 * MvPolynomial.X 1) =
        AddMonoidAlgebra.single (bivExpInt 1 0) 1 +
          AddMonoidAlgebra.single (bivExpInt 0 1) 1 -
          AddMonoidAlgebra.single (bivExpInt 1 1) 1 := by
      simp [AddMonoidAlgebra.single_mul_single]
    rw [hw, ← mul_assoc, ← mul_assoc]; congr 1
    simp only [mul_sub, mul_add, sub_mul, add_mul, AddMonoidAlgebra.single_mul_single, one_mul,
      bivExpInt_add]
    congr 1
    · congr 1 <;> (congr 2 <;> ring)
    · congr 2 <;> ring

private lemma mapEquiv_rk_ground (P : BasePolymatroid α) (e : α ≃ β) :
    (P.mapEquiv e).rk (P.mapEquiv e).E = P.rk P.E := by
  rw [mapEquiv_E, mapEquiv_rk]; congr 1; ext a; simp [Finset.mem_map_equiv]

@[simp] theorem mapEquiv_homogenizeTutte (P : BasePolymatroid α) (e : α ≃ β) :
    (P.mapEquiv e).homogenizeTutte = P.homogenizeTutte := by
  change homogenizeBiv (P.mapEquiv e).E.card (P.mapEquiv e).tuttePoly =
    homogenizeBiv P.E.card P.tuttePoly
  rw [mapEquiv_E, Finset.card_map, mapEquiv_tuttePoly]

@[simp] theorem mapEquiv_normTutteLaurent (P : BasePolymatroid α) (e : α ≃ β) :
    (P.mapEquiv e).normTutteLaurent = P.normTutteLaurent := by
  rw [normTutteLaurent_def, normTutteLaurent_def, P.mapEquiv_rk_ground e, mapEquiv_E,
    Finset.card_map, mapEquiv_homogenizeTutte]

@[simp] theorem mapEquiv_normTutteEval {K : Type*} [Field K] (P : BasePolymatroid α) (e : α ≃ β)
    (x y : K) : (P.mapEquiv e).normTutteEval x y = P.normTutteEval x y := by
  rw [normTutteEval_def, normTutteEval_def, P.mapEquiv_rk_ground e, mapEquiv_E,
    Finset.card_map, mapEquiv_tuttePoly]

@[simp] theorem mapEquiv_normTuttePoly (P : BasePolymatroid α) (e : α ≃ β) :
    (P.mapEquiv e).normTuttePoly = P.normTuttePoly :=
  P.mapEquiv_normTutteEval e _ _

private lemma card_eq_of_equiv {E' : Finset α} {E : Finset β} (w : ↥E' ≃ ↥E) :
    E'.card = E.card :=
  Finset.card_bij (fun x hx ↦ (w ⟨x, hx⟩).1) (fun x hx ↦ (w ⟨x, hx⟩).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (w.injective (Subtype.ext h)))
    fun y hy ↦ ⟨(w.symm ⟨y, hy⟩).1, (w.symm ⟨y, hy⟩).2,
      congrArg Subtype.val (w.apply_symm_apply ⟨y, hy⟩)⟩

@[simp, grind =] theorem comapOn_homogenizeTutte (P : BasePolymatroid β) (E' : Finset α)
    (w : ↥E' ≃ ↥P.E) : (P.comapOn E' w).homogenizeTutte = P.homogenizeTutte := by
  change homogenizeBiv (P.comapOn E' w).E.card (P.comapOn E' w).tuttePoly =
    homogenizeBiv P.E.card P.tuttePoly
  rw [comapOn_E, card_eq_of_equiv w, comapOn_tuttePoly]

@[simp, grind =] theorem comapOn_normTutteLaurent (P : BasePolymatroid β) (E' : Finset α)
    (w : ↥E' ≃ ↥P.E) : (P.comapOn E' w).normTutteLaurent = P.normTutteLaurent := by
  rw [normTutteLaurent_def, normTutteLaurent_def, comapOn_E, comapOn_rk_ground,
    card_eq_of_equiv w, comapOn_homogenizeTutte]

@[simp] theorem comapOn_normTutteEval {K : Type*} [Field K] (P : BasePolymatroid β) (E' : Finset α)
    (w : ↥E' ≃ ↥P.E) (x y : K) : (P.comapOn E' w).normTutteEval x y = P.normTutteEval x y := by
  rw [normTutteEval_def, normTutteEval_def, comapOn_E, comapOn_rk_ground,
    card_eq_of_equiv w, comapOn_tuttePoly]

@[simp, grind =] theorem comapOn_normTuttePoly (P : BasePolymatroid β) (E' : Finset α)
    (w : ↥E' ≃ ↥P.E) : (P.comapOn E' w).normTuttePoly = P.normTuttePoly :=
  P.comapOn_normTutteEval E' w _ _

@[simp] theorem translate_homogenizeTutte (P : BasePolymatroid α) (c : α → ℤ) :
    (P.translate c).homogenizeTutte = P.homogenizeTutte := by
  change homogenizeBiv (P.translate c).E.card (P.translate c).tuttePoly =
    homogenizeBiv P.E.card P.tuttePoly
  rw [translate_E, translate_tuttePoly]

/-- Translation law for `normTutteLaurent`: translating `P` by `c : α → ℤ` multiplies
`P.normTutteLaurent` by `(x / y) ^ (∑ e ∈ P.E, c e)`. -/
theorem translate_normTutteLaurent (P : BasePolymatroid α) (c : α → ℤ) :
    (P.translate c).normTutteLaurent =
      AddMonoidAlgebra.single (bivExpInt (∑ e ∈ P.E, c e) (-(∑ e ∈ P.E, c e))) 1 *
        P.normTutteLaurent := by
  rw [normTutteLaurent_def, normTutteLaurent_def, translate_E,
    P.translate_rk_of_subset c Finset.Subset.rfl, translate_homogenizeTutte, ← mul_assoc,
    AddMonoidAlgebra.single_mul_single, one_mul, bivExpInt_add]
  congr 3 <;> ring

/-- Translation law for `normTutteEval`: for nonzero `x, y : K`, translating `P` by `c` multiplies
`P.normTutteEval x y` by `(x / y) ^ (∑ e ∈ P.E, c e)`. -/
theorem translate_normTutteEval {K : Type*} [Field K] (P : BasePolymatroid α) (c : α → ℤ)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (P.translate c).normTutteEval x y = (x / y) ^ (∑ e ∈ P.E, c e) * P.normTutteEval x y := by
  let s : ℤ := ∑ e ∈ P.E, c e
  rw [normTutteEval_def, normTutteEval_def, translate_E,
    P.translate_rk_of_subset c Finset.Subset.rfl, translate_tuttePoly]
  have hexp : x ^ ((P.E.card : ℤ) - (P.rk P.E + s)) * y ^ (P.rk P.E + s) =
      (x ^ ((P.E.card : ℤ) - P.rk P.E) * y ^ P.rk P.E) / (x / y) ^ s := by
    rw [div_zpow, show (P.E.card : ℤ) - (P.rk P.E + s) = ((P.E.card : ℤ) - P.rk P.E) - s by ring,
      zpow_sub₀ hx, zpow_add₀ hy]
    field_simp [zpow_ne_zero s hx, zpow_ne_zero s hy]
  rw [hexp, div_div_eq_mul_div]; ring

/-- Translation law for `normTuttePoly` in `FractionRing (MvPolynomial (Fin 2) ℤ)`. -/
theorem translate_normTuttePoly (P : BasePolymatroid α) (c : α → ℤ) :
    let K := FractionRing (MvPolynomial (Fin 2) ℤ)
    let x : K := algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 0)
    let y : K := algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 1)
    (P.translate c).normTuttePoly = (x / y) ^ (∑ e ∈ P.E, c e) * P.normTuttePoly :=
  P.translate_normTutteEval c fractionRing_X_zero_ne_zero fractionRing_X_one_ne_zero

private lemma neg_rk_ground (P : BasePolymatroid α) : (-P).rk (-P).E = -P.rk P.E := by
  classical rw [neg_E, neg_rk, Finset.sdiff_self, P.rk_empty, zero_sub]

/-- Negation duality on `homogenizeTutte` swaps the variables `X 0 ↔ X 1`. -/
theorem neg_homogenizeTutte (P : BasePolymatroid α) :
    (-P).homogenizeTutte = MvPolynomial.rename (Equiv.swap 0 1) P.homogenizeTutte := by
  change homogenizeBiv (-P).E.card (-P).tuttePoly =
    MvPolynomial.rename (Equiv.swap 0 1) (homogenizeBiv P.E.card P.tuttePoly)
  rw [neg_E, P.neg_tuttePoly, homogenizeBiv_rename_swap]

/-- Negation duality law for `normTutteLaurent`: `(-P).normTutteLaurent` swaps `x ↔ y` and
multiplies by `(y / x) ^ |P.E|`. -/
theorem neg_normTutteLaurent (P : BasePolymatroid α) :
    (-P).normTutteLaurent =
      AddMonoidAlgebra.single (bivExpInt (-(P.E.card : ℤ)) (P.E.card : ℤ)) 1 *
        swapBivLaurent P.normTutteLaurent := by
  rw [normTutteLaurent_def, normTutteLaurent_def, P.neg_rk_ground, neg_E, P.neg_homogenizeTutte,
    map_mul, swapBivLaurent_single_bivExpInt, swapBivLaurent_toBivLaurent, ← mul_assoc,
    AddMonoidAlgebra.single_mul_single, one_mul, bivExpInt_add]
  congr 3 <;> ring

/-- Negation duality law for `normTutteEval`: for nonzero `x, y : K`,
`(-P).normTutteEval x y = (y / x) ^ P.E.card * P.normTutteEval y x`. -/
theorem neg_normTutteEval {K : Type*} [Field K] (P : BasePolymatroid α)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (-P).normTutteEval x y = (y / x) ^ P.E.card * P.normTutteEval y x := by
  have hw_symm : y + x - y * x = x + y - x * y := by ring
  have hswap : (![x / (x + y - x * y), y / (x + y - x * y)] ∘ Equiv.swap (0 : Fin 2) 1) =
      ![y / (x + y - x * y), x / (x + y - x * y)] := by
    ext k; fin_cases k <;> rfl
  have haeval : @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K)
      ![x / (x + y - x * y), y / (x + y - x * y)] (-P).tuttePoly =
      @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K)
        ![y / (x + y - x * y), x / (x + y - x * y)] P.tuttePoly := by
    rw [← aeval_int_alg_congr inferInstance (Ring.toIntAlgebra K),
      ← aeval_int_alg_congr inferInstance (Ring.toIntAlgebra K), P.neg_tuttePoly,
      MvPolynomial.aeval_rename, hswap]
  rw [normTutteEval_def, normTutteEval_def, P.neg_rk_ground, neg_E, haeval, hw_symm]
  have hden : x ^ ((P.E.card : ℤ) - -P.rk P.E) * y ^ (-P.rk P.E) =
      (y ^ ((P.E.card : ℤ) - P.rk P.E) * x ^ P.rk P.E) / (y / x) ^ P.E.card := by
    rw [div_pow, show (P.E.card : ℤ) - -P.rk P.E = (P.E.card : ℤ) + P.rk P.E by ring,
      zpow_add₀ hx, zpow_sub₀ hy, zpow_neg, zpow_natCast, zpow_natCast]
    field_simp [pow_ne_zero P.E.card hx, pow_ne_zero P.E.card hy, zpow_ne_zero (P.rk P.E) hy]
  rw [hden, div_div_eq_mul_div]; ring

/-- Negation duality law for `normTuttePoly` in `FractionRing (MvPolynomial (Fin 2) ℤ)`. -/
theorem neg_normTuttePoly (P : BasePolymatroid α) :
    let K := FractionRing (MvPolynomial (Fin 2) ℤ)
    let x : K := algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 0)
    let y : K := algebraMap (MvPolynomial (Fin 2) ℤ) K (MvPolynomial.X 1)
    (-P).normTuttePoly = (y / x) ^ P.E.card * P.normTutteEval y x :=
  P.neg_normTutteEval fractionRing_X_zero_ne_zero fractionRing_X_one_ne_zero

end SymmetriesAndRecurrences

end BasePolymatroid

/-! ### 5. Polymatroid Isomorphism Invariance and Classical Matroid Tutte Specialization -/

namespace Polymatroid

variable {α β : Type*} {P : Polymatroid α} {Q : Polymatroid β}

/-- Isomorphic classical polymatroids have identical `normTutteLaurent` invariants. -/
theorem Iso.toBasePolymatroid_normTutteLaurent_eq (e : P.Iso Q) :
    P.toBasePolymatroid.normTutteLaurent = Q.toBasePolymatroid.normTutteLaurent := by
  rw [e.toBasePolymatroid_eq_comapOn, BasePolymatroid.comapOn_normTutteLaurent]

/-- Isomorphic classical polymatroids have identical `normTuttePoly` invariants. -/
theorem Iso.toBasePolymatroid_normTuttePoly_eq (e : P.Iso Q) :
    P.toBasePolymatroid.normTuttePoly = Q.toBasePolymatroid.normTuttePoly := by
  rw [e.toBasePolymatroid_eq_comapOn, BasePolymatroid.comapOn_normTuttePoly]

end Polymatroid

namespace Matroid

variable {α : Type*}

/-- Over any field `K` and nonzero `x, y : K` with `x + y - x * y ≠ 0`, `M.toBasePolymatroid`'s
normalized Tutte evaluation equals the classical matroid Tutte evaluation
`aeval ![x, y] M.tuttePoly`. -/
theorem toBasePolymatroid_normTutteEval {K : Type*} [Field K] (M : Matroid α) [M.Finite]
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hw : x + y - x * y ≠ 0) :
    M.toBasePolymatroid.normTutteEval x y =
      @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K) ![x, y] M.tuttePoly := by
  have hcard : M.toBasePolymatroid.E.card = M.E.ncard := by
    rw [toBasePolymatroid_E, Set.ncard_eq_toFinset_card M.E M.ground_finite]
  have hrk : M.toBasePolymatroid.rk M.toBasePolymatroid.E = (M.rank : ℤ) := by
    rw [toBasePolymatroid_E, toBasePolymatroid_rk, Set.Finite.coe_toFinset, Matroid.rk_ground]
  have hrk_le : M.rank ≤ M.E.ncard := by
    rw [← Matroid.rk_ground]; exact M.rk_le_ncard M.ground_finite
  rw [BasePolymatroid.normTutteEval_def, hcard, hrk, ← Nat.cast_sub hrk_le, zpow_natCast,
    zpow_natCast]
  exact (M.aeval_tuttePoly_eq_toBasePolymatroid hx hy hw).symm

/-- **Matroid Bridge (Rational Function)**: for any finite matroid `M`, the normalized polymatroid
Tutte invariant `M.toBasePolymatroid.normTuttePoly` recovers `M.tuttePoly` in
`FractionRing (MvPolynomial (Fin 2) ℤ)`. -/
theorem toBasePolymatroid_normTuttePoly (M : Matroid α) [M.Finite] :
    M.toBasePolymatroid.normTuttePoly =
      algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ)) M.tuttePoly := by
  let K := FractionRing (MvPolynomial (Fin 2) ℤ)
  have hcard : M.toBasePolymatroid.E.card = M.E.ncard := by
    rw [toBasePolymatroid_E, Set.ncard_eq_toFinset_card M.E M.ground_finite]
  have hrk : M.toBasePolymatroid.rk M.toBasePolymatroid.E = (M.rank : ℤ) := by
    rw [toBasePolymatroid_E, toBasePolymatroid_rk, Set.Finite.coe_toFinset, Matroid.rk_ground]
  have hrk_le : M.rank ≤ M.E.ncard := by
    rw [← Matroid.rk_ground]; exact M.rk_le_ncard M.ground_finite
  have haeval : ∀ (v : Fin 2 → K) (f : MvPolynomial (Fin 2) ℤ),
      @MvPolynomial.aeval ℤ K _ _ _ (Ring.toIntAlgebra K) v f = MvPolynomial.aeval v f :=
    fun v f ↦ by
      rw [@MvPolynomial.aeval_def ℤ K _ _ _ (Ring.toIntAlgebra K), MvPolynomial.aeval_def]
      congr 1; exact Subsingleton.elim _ _
  rw [BasePolymatroid.normTuttePoly_def, BasePolymatroid.normTutteEval_def, hcard, hrk,
    ← Nat.cast_sub hrk_le, zpow_natCast, zpow_natCast, haeval]
  exact M.tuttePoly_eq_toBasePolymatroid_tuttePoly.symm

/-- **Matroid Bridge (Bivariate Laurent)**: for any finite matroid `M`,
`M.toBasePolymatroid.normTutteLaurent` equals `BasePolymatroid.toBivLaurent M.tuttePoly`. -/
theorem toBasePolymatroid_normTutteLaurent (M : Matroid α) [M.Finite] :
    M.toBasePolymatroid.normTutteLaurent = BasePolymatroid.toBivLaurent M.tuttePoly := by
  apply BasePolymatroid.bivLaurentEval_fractionRing_injective
  rw [← M.toBasePolymatroid.normTuttePoly_eq_bivLaurentEval,
    BasePolymatroid.bivLaurentEval_fractionRing_toBivLaurent, M.toBasePolymatroid_normTuttePoly]

/-- Integer coefficient recovery of `M.tuttePoly` from `M.toBasePolymatroid.normTutteLaurent`. -/
theorem coeff_toBasePolymatroid_normTutteLaurent_natCast (M : Matroid α) [M.Finite] (r s : ℕ) :
    M.toBasePolymatroid.normTutteLaurent.coeff (BasePolymatroid.bivExpInt r s) =
      M.tuttePoly.coeff (Finsupp.equivFunOnFinite.symm ![r, s]) := by
  rw [M.toBasePolymatroid_normTutteLaurent, BasePolymatroid.coeff_toBivLaurent_natCast]

/-- Every monomial appearing in `M.toBasePolymatroid.normTutteLaurent` has nonnegative `x`- and
`y`-exponents. -/
theorem nonneg_of_mem_support_toBasePolymatroid_normTutteLaurent (M : Matroid α) [M.Finite]
    {m : Fin 2 →₀ ℤ} (hm : m ∈ M.toBasePolymatroid.normTutteLaurent.coeff.support) :
    0 ≤ m 0 ∧ 0 ≤ m 1 := by
  have hne : (BasePolymatroid.toBivLaurent M.tuttePoly).coeff
      (BasePolymatroid.bivExpInt (m 0) (m 1)) ≠ 0 := by
    rw [BasePolymatroid.bivExpInt_apply_eq, ← M.toBasePolymatroid_normTutteLaurent]
    exact Finsupp.mem_support_iff.mp hm
  rw [BasePolymatroid.coeff_toBivLaurent_bivExpInt] at hne
  by_contra hnot
  exact hne (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim)

end Matroid

/-! ### 6. Closed-Form Pair Formula and `[Nontrivial α]` Exponent/Sign Witnesses -/

namespace BasePolymatroid

section Witnesses

variable {α : Type*}

/-- Explicit closed-form bivariate Laurent polynomial of `uniformTop {u, v} d` for `u ≠ v` and
`1 ≤ d`: `d x^d y^{1 - d} + d x^{d - 1} y^{2 - d} - (d - 1) x^d y^{2 - d}`. -/
theorem uniformTop_pair_normTutteLaurent [DecidableEq α] {u v : α} (huv : u ≠ v) {d : ℤ}
    (hd0 : 0 ≤ d) (hd1 : 1 ≤ d) :
    (uniformTop ({u, v} : Finset α) d hd0).normTutteLaurent =
      AddMonoidAlgebra.single (bivExpInt d (1 - d)) d +
        AddMonoidAlgebra.single (bivExpInt (d - 1) (2 - d)) d -
        AddMonoidAlgebra.single (bivExpInt d (2 - d)) (d - 1) := by
  let P := uniformTop ({u, v} : Finset α) d hd0
  have hvE : v ∈ P.E := by simp [P]
  have her : ({u, v} : Finset α).erase v = {u} := by
    ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hzv, h⟩ ↦ h.resolve_right hzv, fun hzu ↦ ⟨hzu ▸ huv, Or.inl hzu⟩⟩
  have hmin : P.minCoord v = 0 := by
    rw [minCoord_eq, uniformTop_E, her,
      uniformTop_rk_of_exists hd0 ⟨u, by simp, by simp⟩,
      uniformTop_rk_singleton hd0 (by simp), sub_self]
  have hmax : P.maxCoord v = d := uniformTop_rk_singleton hd0 hvE
  have hlt : P.minCoord v < P.maxCoord v := by omega
  have hsdiff : ({u, v} : Finset α) \ {v} = {u} := by rw [Finset.sdiff_singleton_eq_erase, her]
  have hdel_E : (P.delete {v}).E = {u} := by rw [delete_E, uniformTop_E, hsdiff]
  have hdel_rk : (P.delete {v}).rk {u} = d := by
    rw [delete_rk, show ({u} : Finset α) \ {v} = {u} by simp [huv],
      uniformTop_rk_singleton hd0 (by simp)]
  have hcon_E : (P.contract {v}).E = {u} := by rw [contract_E, uniformTop_E, hsdiff]
  have hcon_rk : (P.contract {v}).rk {u} = 0 := by
    rw [contract_rk, uniformTop_rk_of_exists hd0 ⟨u, by simp, by simp⟩,
      uniformTop_rk_singleton hd0 (by simp), sub_self]
  have hslice_term : ∀ j ∈ (Finset.Ioo (P.minCoord v) (P.maxCoord v)).attach,
      (AddMonoidAlgebra.single (bivExpInt j.1 (-j.1)) (1 : ℤ) +
        AddMonoidAlgebra.single (bivExpInt (j.1 - 1) (1 - j.1)) 1 -
        AddMonoidAlgebra.single (bivExpInt j.1 (1 - j.1)) 1) *
        (P.eraseSlice hvE (P.mem_coordRange_of_mem_Ioo j.2)).normTutteLaurent =
      AddMonoidAlgebra.single (bivExpInt d (1 - d)) 1 +
        AddMonoidAlgebra.single (bivExpInt (d - 1) (2 - d)) 1 -
        AddMonoidAlgebra.single (bivExpInt d (2 - d)) 1 := fun j _ ↦ by
    let hj' := P.mem_coordRange_of_mem_Ioo j.2
    have her_E : (P.eraseSlice hvE hj').E = {u} := by rw [eraseSlice_E, uniformTop_E, her]
    have her_rk : (P.eraseSlice hvE hj').rk {u} = d - j.1 := by
      rw [eraseSlice_rk_of_subset P hvE hj' (by rw [uniformTop_E, her]),
        uniformTop_rk_singleton hd0 (by simp),
        uniformTop_rk_of_exists hd0 ⟨v, by simp, Finset.mem_insert_self v {u}⟩]
      have hj0 := (Finset.mem_Ioo.mp j.2).1
      exact min_eq_right (by omega)
    rw [normTutteLaurent_of_E_eq_singleton her_E, her_rk, sub_mul, add_mul,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, one_mul, bivExpInt_add, bivExpInt_add, bivExpInt_add]
    congr 1
    · congr 1 <;> (congr 2 <;> ring)
    · congr 2 <;> ring
  have hsum : ∑ j ∈ (Finset.Ioo (P.minCoord v) (P.maxCoord v)).attach,
      (AddMonoidAlgebra.single (bivExpInt j.1 (-j.1)) (1 : ℤ) +
        AddMonoidAlgebra.single (bivExpInt (j.1 - 1) (1 - j.1)) 1 -
        AddMonoidAlgebra.single (bivExpInt j.1 (1 - j.1)) 1) *
        (P.eraseSlice hvE (P.mem_coordRange_of_mem_Ioo j.2)).normTutteLaurent =
      AddMonoidAlgebra.single (bivExpInt d (1 - d)) (d - 1) +
        AddMonoidAlgebra.single (bivExpInt (d - 1) (2 - d)) (d - 1) -
        AddMonoidAlgebra.single (bivExpInt d (2 - d)) (d - 1) := by
    rw [Finset.sum_congr rfl hslice_term, Finset.sum_const, Finset.card_attach, hmin, hmax,
      Int.card_Ioo, sub_zero, nsmul_sub, nsmul_add, AddMonoidAlgebra.smul_single,
      AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single, nsmul_one,
      Int.toNat_of_nonneg (by omega : 0 ≤ d - 1)]
  rw [P.normTutteLaurent_eq_of_minCoord_lt_maxCoord hvE hlt,
    normTutteLaurent_of_E_eq_singleton hdel_E, hdel_rk,
    normTutteLaurent_of_E_eq_singleton hcon_E, hcon_rk, hsum, hmin, hmax,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul,
    neg_zero, bivExpInt_zero_zero, zero_add, bivExpInt_add]
  have hb2 : bivExpInt (d - 1 + 0) (1 - d + (1 - 0)) = bivExpInt (d - 1) (2 - d) := by
    congr 1 <;> ring
  rw [hb2]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, Finsupp.coe_add,
    Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  split_ifs <;> omega

/-- Positive witness on `[Nontrivial α]`: on the `2`-element uniform rank-`1` base polymatroid
`uniformTop {u, v} 1` (`U_{1, 2}`), `normTutteLaurent = x + y` has strictly positive coefficients
and nonnegative exponents. -/
theorem exists_normTutteLaurent_nonneg_exp [Nontrivial α] :
    ∃ P : BasePolymatroid α, P.E.Nonempty ∧
      P.normTutteLaurent =
        AddMonoidAlgebra.single (bivExpInt 1 0) 1 +
          AddMonoidAlgebra.single (bivExpInt 0 1) 1 ∧
      ∀ m ∈ P.normTutteLaurent.coeff.support, 0 ≤ m 0 ∧ 0 ≤ m 1 := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  let P := uniformTop ({u, v} : Finset α) 1 zero_le_one
  have hL : P.normTutteLaurent =
      AddMonoidAlgebra.single (bivExpInt 1 0) 1 +
        AddMonoidAlgebra.single (bivExpInt 0 1) 1 := by
    dsimp only [P]
    rw [uniformTop_pair_normTutteLaurent huv zero_le_one le_rfl,
      show (1 - 1 : ℤ) = 0 by rfl, show (2 - 1 : ℤ) = 1 by rfl,
      AddMonoidAlgebra.single_zero, sub_zero]
  refine ⟨P, ⟨u, by simp [P]⟩, hL, fun m hm ↦ ?_⟩
  rw [hL] at hm
  have hne := Finsupp.mem_support_iff.mp hm
  rw [← bivExpInt_apply_eq m] at hne
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, bivExpInt_inj] at hne
  by_contra hnot; omega

/-- Nonnegative polymatroid witness on `[Nontrivial α]` with `(P.E.card : ℤ) < P.rk P.E`:
`P = uniformTop {u, v} 3` (`n = 2 < 3 = d`) has nonnegative integer bases, a strictly negative
`y`-exponent (`bivExpInt 3 (-2) ∈ support`), and a strictly negative integer coefficient
(`[x^3 y^{-1}] T_P = -2 < 0`). -/
theorem exists_normTutteLaurent_of_card_lt_rk [Nontrivial α] :
    ∃ P : BasePolymatroid α, (∀ a, P.IsBase a → ∀ e, 0 ≤ a e) ∧
      (P.E.card : ℤ) < P.rk P.E ∧
      bivExpInt 3 (-2) ∈ P.normTutteLaurent.coeff.support ∧
      P.normTutteLaurent.coeff (bivExpInt 3 (-1)) < 0 := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  have hd0 : (0 : ℤ) ≤ 3 := by omega
  let P := uniformTop ({u, v} : Finset α) 3 hd0
  have hL : P.normTutteLaurent =
      AddMonoidAlgebra.single (bivExpInt 3 (-2)) 3 +
        AddMonoidAlgebra.single (bivExpInt 2 (-1)) 3 -
        AddMonoidAlgebra.single (bivExpInt 3 (-1)) 2 := by
    dsimp only [P]
    rw [uniformTop_pair_normTutteLaurent huv hd0 (by omega),
      show (1 - 3 : ℤ) = -2 by rfl, show (3 - 1 : ℤ) = 2 by rfl,
      show (2 - 3 : ℤ) = -1 by rfl]
  refine ⟨P, fun a ha e ↦ ?_, ?_, ?_, ?_⟩
  · by_cases he : e ∈ P.E
    · have hsum : a u + a v = 3 := by
        have hs := ha.2.2
        rwa [uniformTop_E, Finset.sum_pair huv,
          uniformTop_rk_of_exists hd0 ⟨u, by simp, by simp⟩] at hs
      have hu_le : a u ≤ 3 := by
        simpa [P, uniformTop_rk_singleton hd0] using ha.sum_le_rk {u}
      have hv_le : a v ≤ 3 := by
        simpa [P, uniformTop_rk_singleton hd0] using ha.sum_le_rk {v}
      rcases Finset.mem_insert.mp he with rfl | hev
      · omega
      · rw [Finset.mem_singleton.mp hev]; omega
    · rw [ha.apply_eq_zero_of_notMem he]
  · change (({u, v} : Finset α).card : ℤ) < P.rk {u, v}
    rw [Finset.card_pair huv, uniformTop_rk_of_exists hd0 ⟨u, by simp, by simp⟩]; omega
  · rw [Finsupp.mem_support_iff, hL]; simp [AddMonoidAlgebra.coeff_single]
  · rw [hL]; simp [AddMonoidAlgebra.coeff_single]

/-- Dual signed witness on `[Nontrivial α]` exhibiting a strictly negative `x`-exponent in
`normTutteLaurent.coeff.support` (`bivExpInt (-2) 3 ∈ support` on `-uniformTop {u, v} 1`). -/
theorem exists_normTutteLaurent_neg_x_exp [Nontrivial α] :
    ∃ (P : BasePolymatroid α) (m : Fin 2 →₀ ℤ),
      m ∈ P.normTutteLaurent.coeff.support ∧ m 0 < 0 := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  let Q := uniformTop ({u, v} : Finset α) 1 zero_le_one
  have hQ : Q.normTutteLaurent =
      AddMonoidAlgebra.single (bivExpInt 1 0) 1 +
        AddMonoidAlgebra.single (bivExpInt 0 1) 1 := by
    dsimp only [Q]
    rw [uniformTop_pair_normTutteLaurent huv zero_le_one le_rfl,
      show (1 - 1 : ℤ) = 0 by rfl, show (2 - 1 : ℤ) = 1 by rfl,
      AddMonoidAlgebra.single_zero, sub_zero]
  have hcard : Q.E.card = 2 := Finset.card_pair huv
  refine ⟨-Q, bivExpInt (-2) 3, ?_, by simp⟩
  rw [Finsupp.mem_support_iff, Q.neg_normTutteLaurent, hcard, hQ, map_add,
    swapBivLaurent_single_bivExpInt, swapBivLaurent_single_bivExpInt, mul_add,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul,
    bivExpInt_add, bivExpInt_add]
  simp [AddMonoidAlgebra.coeff_single]

end Witnesses

end BasePolymatroid
