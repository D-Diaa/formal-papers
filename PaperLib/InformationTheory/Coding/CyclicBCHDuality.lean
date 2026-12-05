module

public import PaperLib.InformationTheory.Coding.BCHCode.Basic
public import PaperLib.InformationTheory.Coding.GaloisCyclic
public import PaperLib.InformationTheory.Coding.HermitianCyclic
public import PaperLib.InformationTheory.Coding.HermitianDual

import PaperLib.InformationTheory.Coding.BCHCode.Bounds
import Mathlib.FieldTheory.Separable
import TauCeti.FieldTheory.Finite.Card

/-!
# Cyclic and BCH Code Duality, AKS Parameter Ranges, Exact Distances, and Self-Dual Existence

Euclidean and Hermitian duality theory for cyclic and BCH codes over finite fields on canonical
`TauCeti.LinearCode`, `TauCeti.cyclicCodeOfGenPoly`, `Coding.bchGenPoly`, and `Coding.bchCode`
carriers, proved under standard Lean axioms:

1. **Quadratic Frobenius bridges (`FiniteField`, `CodingTheory`, `Submodule`)**:
   instantiation of `FiniteField.IsQuadraticInvolution` on `FiniteField.qFrobeniusEquiv`, exact
   fixed-subfield cardinality `q₁`, the coordinatewise $q₁$-Frobenius semilinear map
   `CodingTheory.qFrobeniusCodeMap`, the Euclidean–Hermitian duality bridges
   `Submodule.hermitianDual_eq_image_qFrobeniusEquiv`,
   `Submodule.hermitianDual_eq_euclideanDual_image_qFrobeniusEquiv`, and
   `CodingTheory.hammingMinDist_hermitianDual_eq_euclideanDual`, and generator-polynomial bridges
   `CodingTheory.cyclicDefiningSet_eq_definingSet_cyclicCodeOfGenPoly` and
   `CodingTheory.hermitianDual_cyclicCodeOfGenPoly_eq`.
2. **Defining-set duality criteria (`Coding`)**:
   `Coding.mem_definingSet_euclideanDual_cyclicCodeOfGenPoly_iff`,
   `Coding.euclideanDual_cyclicCodeOfGenPoly_le_iff_disjoint_definingSet`,
   `Coding.mem_definingSet_hermitianDual_cyclicCodeOfGenPoly_iff`, and
   `Coding.hermitianDual_cyclicCodeOfGenPoly_le_iff_disjoint_definingSet`.
3. **BCH monotonicity and non-degeneracy (`Coding`)**:
   monotonicity of `bchDefiningSet`, antitonicity of `bchCode` in `δ`, dual monotonicity, and
   non-degeneracy (`Coding.bchCode_ne_top_of_two_le`,
   `Coding.euclideanDual_bchCode_ne_bot_of_two_le`,
   `Coding.hermitianDual_bchCode_ne_bot_of_two_le`, `Coding.bchCode_ne_bot_of_euclideanDual_le`,
   `Coding.bchCode_ne_bot_of_hermitianDual_le`).
4. **Aly–Klappenecker–Sarvepalli dual-containing parameter ranges (`Coding`)**:
   explicit Euclidean and Hermitian dual-containing ranges for narrow-sense primitive BCH codes
   (`Coding.euclideanDual_bchCode_le_of_odd`, `Coding.euclideanDual_bchCode_le_of_even`,
   `Coding.hermitianDual_bchCode_le_of_odd`, `Coding.hermitianDual_bchCode_le_of_even`).
5. **Li–Li–Ding–Liu exact minimum distance (`Coding`)**:
   `Coding.bchCode_ne_bot_of_dvd_gcd` and `Coding.hammingMinDist_bchCode_eq_of_dvd_gcd` showing
   that `bchCode F n β δ b` has minimum Hamming distance `δ` whenever `1 ≤ δ`, `δ ∣ n`, and
   `(δ : ℤ) ∣ b - 1`.
6. **Kai–Zhu characteristic-`2` self-duality classification (`Coding`)**:
   nonexistence of Galois, Euclidean, and Hermitian self-dual cyclic codes over finite fields of
   odd cardinality (`Coding.not_isGaloisSelfDual_cyclicCode_of_odd_card`,
   `Coding.not_isSelfDual_cyclicCode_of_odd_card`,
   `Coding.not_isHermitianSelfDual_cyclicCode_of_odd_card`), explicit `X ^ k - 1` constructions in
   characteristic `2` (`Coding.isSelfDual_cyclicCodeOfGenPoly_X_pow_sub_one_of_even`,
   `Coding.isHermitianSelfDual_cyclicCodeOfGenPoly_X_pow_sub_one_of_even`), and existence
   equivalences (`Coding.exists_isCyclicCode_isSelfDual_iff_even_card`,
   `Coding.exists_isCyclicCode_isHermitianSelfDual_iff_even_card`).
7. **Concrete witnesses (`Coding`)**:
   non-vacuity and sharpness witnesses for `[7, 4, 3]_2` dual-containing and `[7, 1, 7]_2` exact
   BCH codes, length-`4` Euclidean and Hermitian self-dual cyclic codes in characteristic `2`, and
   ternary nonexistence.

## Main declarations

* `FiniteField.isQuadraticInvolution_qFrobeniusEquiv`,
  `FiniteField.natCard_eqLocusField_qFrobeniusEquiv`, `CodingTheory.qFrobeniusCodeMap`,
  `CodingTheory.qFrobeniusCodeMap_def`, `CodingTheory.qFrobeniusCodeMap_apply`,
  `Submodule.hermitianDual_eq_image_qFrobeniusEquiv`,
  `Submodule.hermitianDual_eq_euclideanDual_image_qFrobeniusEquiv`,
  `CodingTheory.hammingMinDist_hermitianDual_eq_euclideanDual`,
  `CodingTheory.cyclicDefiningSet_eq_definingSet_cyclicCodeOfGenPoly`,
  `CodingTheory.hermitianDual_cyclicCodeOfGenPoly_eq`.
* `Coding.mem_definingSet_euclideanDual_cyclicCodeOfGenPoly_iff`,
  `Coding.euclideanDual_cyclicCodeOfGenPoly_le_iff_disjoint_definingSet`,
  `Coding.mem_definingSet_hermitianDual_cyclicCodeOfGenPoly_iff`,
  `Coding.hermitianDual_cyclicCodeOfGenPoly_le_iff_disjoint_definingSet`.
* `Coding.bchDefiningSet_mono`, `Coding.bchCode_antitone`, `Coding.euclideanDual_bchCode_mono`,
  `Coding.hermitianDual_bchCode_mono`, `Coding.bchCode_ne_top_of_two_le`,
  `Coding.euclideanDual_bchCode_ne_bot_of_two_le`,
  `Coding.hermitianDual_bchCode_ne_bot_of_two_le`, `Coding.bchCode_ne_bot_of_euclideanDual_le`,
  `Coding.bchCode_ne_bot_of_hermitianDual_le`.
* `Coding.euclideanDual_bchCode_le_of_odd`, `Coding.euclideanDual_bchCode_le_of_even`,
  `Coding.hermitianDual_bchCode_le_of_odd`, `Coding.hermitianDual_bchCode_le_of_even`.
* `Coding.bchCode_ne_bot_of_dvd_gcd`, `Coding.hammingMinDist_bchCode_eq_of_dvd_gcd`.
* `Coding.not_isGaloisSelfDual_cyclicCode_of_odd_card`,
  `Coding.not_isSelfDual_cyclicCode_of_odd_card`,
  `Coding.not_isHermitianSelfDual_cyclicCode_of_odd_card`,
  `Coding.isSelfDual_cyclicCodeOfGenPoly_X_pow_sub_one_of_even`,
  `Coding.isHermitianSelfDual_cyclicCodeOfGenPoly_X_pow_sub_one_of_even`,
  `Coding.exists_isCyclicCode_isSelfDual_iff_even_card`,
  `Coding.exists_isCyclicCode_isHermitianSelfDual_iff_even_card`.
-/

public section

open Finset Polynomial TauCeti

/-! ### 1. Quadratic Frobenius Bridges and Euclidean–Hermitian Code Equivariance -/

namespace FiniteField

/-- On a finite field `F` of cardinality `q₁ ^ 2`, the $q₁$-power Frobenius automorphism
`qFrobeniusEquiv F q₁ hq` is a quadratic involution. -/
theorem isQuadraticInvolution_qFrobeniusEquiv (F : Type*) [Field F] [Finite F] (q₁ : ℕ)
    (hq : Nat.card F = q₁ ^ 2) :
    IsQuadraticInvolution (qFrobeniusEquiv F q₁ hq).toRingHom where
  involutive := qFrobeniusEquiv_involutive hq
  ne_id := by
    intro heq
    have hq1 : 1 < q₁ := one_lt_of_natCard_eq_sq hq
    let f : F[X] := Polynomial.X ^ q₁ - Polynomial.X
    have hf : f ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq1
    have hdeg : f.natDegree = q₁ := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · simp [hq1]
    classical
    let _ := Fintype.ofFinite F
    have hcard_le : Fintype.card F ≤ f.natDegree := by
      have hsub : (Finset.univ : Finset F) ⊆ f.roots.toFinset := by
        intro x _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot.def]
        have hx := DFunLike.congr_fun heq x
        change qFrobeniusEquiv F q₁ hq x = x at hx
        rw [qFrobeniusEquiv_apply] at hx
        simp [f, hx]
      calc
        Fintype.card F = (Finset.univ : Finset F).card := rfl
        _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' f
    rw [hdeg, ← Nat.card_eq_fintype_card, hq] at hcard_le
    nlinarith

/-- The fixed subfield of `qFrobeniusEquiv F q₁ hq` has exact cardinality `q₁`. -/
theorem natCard_eqLocusField_qFrobeniusEquiv (F : Type*) [Field F] [Finite F] (q₁ : ℕ)
    (hq : Nat.card F = q₁ ^ 2) :
    Nat.card ((qFrobeniusEquiv F q₁ hq).toRingHom.eqLocusField (RingHom.id F)) = q₁ := by
  let _ := isQuadraticInvolution_qFrobeniusEquiv F q₁ hq
  have hsq := IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq
    (σ := (qFrobeniusEquiv F q₁ hq).toRingHom)
  rw [hq] at hsq
  rcases lt_trichotomy
      (Nat.card ((qFrobeniusEquiv F q₁ hq).toRingHom.eqLocusField (RingHom.id F))) q₁ with
    h | heq | h
  · exfalso; nlinarith
  · exact heq
  · exfalso; nlinarith

end FiniteField

namespace CodingTheory

/-- Coordinatewise $q₁$-power Frobenius semilinear map `v ↦ fun i ↦ (v i) ^ q₁` on `ι → F`
when `Nat.card F = q₁ ^ 2`. -/
def qFrobeniusCodeMap (F ι : Type*) [Field F] [Finite F] (q₁ : ℕ)
    (hq : Nat.card F = q₁ ^ 2) :
    (ι → F) →ₛₗ[(FiniteField.qFrobeniusEquiv F q₁ hq : F →+* F)] (ι → F) where
  toFun v i := FiniteField.qFrobeniusEquiv F q₁ hq (v i)
  map_add' u v := funext fun i ↦ map_add _ (u i) (v i)
  map_smul' c v := funext fun i ↦ map_mul _ c (v i)

/-- Definitional formula for `CodingTheory.qFrobeniusCodeMap`. -/
theorem qFrobeniusCodeMap_def (F ι : Type*) [Field F] [Finite F] (q₁ : ℕ)
    (hq : Nat.card F = q₁ ^ 2) (v : ι → F) :
    qFrobeniusCodeMap F ι q₁ hq v = fun i ↦ (v i) ^ q₁ := by
  ext i
  exact FiniteField.qFrobeniusEquiv_apply hq (v i)

/-- Coordinatewise evaluation of `CodingTheory.qFrobeniusCodeMap`. -/
@[simp, grind =]
theorem qFrobeniusCodeMap_apply (F ι : Type*) [Field F] [Finite F] (q₁ : ℕ)
    (hq : Nat.card F = q₁ ^ 2) (v : ι → F) (i : ι) :
    qFrobeniusCodeMap F ι q₁ hq v i = (v i) ^ q₁ :=
  FiniteField.qFrobeniusEquiv_apply hq (v i)

private lemma qFrobeniusCodeMap_involutive (F ι : Type*) [Field F] [Finite F] (q₁ : ℕ)
    (hq : Nat.card F = q₁ ^ 2) (v : ι → F) :
    qFrobeniusCodeMap F ι q₁ hq (qFrobeniusCodeMap F ι q₁ hq v) = v := by
  ext i
  rw [qFrobeniusCodeMap_apply, qFrobeniusCodeMap_apply, ← FiniteField.qFrobeniusEquiv_apply hq,
    ← FiniteField.qFrobeniusEquiv_apply hq, FiniteField.qFrobeniusEquiv_involutive hq]

/-- For `g ∣ X ^ n - 1` (`n ≠ 0`) and `IsPrimitiveRoot β n`, `cyclicDefiningSet β n g` equals
`Coding.definingSet β (cyclicCodeOfGenPoly n g)`. -/
theorem cyclicDefiningSet_eq_definingSet_cyclicCodeOfGenPoly {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {g : F[X]}
    (hg : g ∣ X ^ n - 1) :
    cyclicDefiningSet β n g = Coding.definingSet β (cyclicCodeOfGenPoly n g) := by
  ext i
  rw [mem_cyclicDefiningSet, Coding.mem_definingSet_cyclicCodeOfGenPoly hβ hg]

/-- For `g ∣ X ^ n - 1` (`n ≠ 0`) over a finite field `F` of cardinality `q₁ ^ 2`, the Hermitian
dual of `cyclicCodeOfGenPoly n g` is generated by
`hermitianDualGenPoly (FiniteField.qFrobeniusEquiv F q₁ hq).toRingHom n g`. -/
theorem hermitianDual_cyclicCodeOfGenPoly_eq {F : Type*} [Field F] [Finite F] {q₁ : ℕ}
    (hq : Nat.card F = q₁ ^ 2) {n : ℕ} [NeZero n] {g : F[X]} (hg : g ∣ X ^ n - 1) :
    Submodule.hermitianDual q₁ hq (cyclicCodeOfGenPoly n g) =
      cyclicCodeOfGenPoly n
        (hermitianDualGenPoly (FiniteField.qFrobeniusEquiv F q₁ hq).toRingHom n g) := by
  rw [Submodule.hermitianDual_def]
  have hσ : (FiniteField.qFrobeniusEquiv F q₁ hq).toRingHom.involutiveRingEquiv
      (FiniteField.qFrobeniusEquiv_involutive hq) = FiniteField.qFrobeniusEquiv F q₁ hq :=
    RingEquiv.ext fun _ ↦ rfl
  rw [← hσ]
  exact galoisDual_cyclicCodeOfGenPoly_eq (FiniteField.qFrobeniusEquiv_involutive hq) hg

end CodingTheory

namespace Submodule

section HermitianEuclideanBridge

variable {F ι : Type*} [Field F] [Finite F] [Fintype ι]

/-- **Hermitian dual as Frobenius image of Euclidean dual**: over a finite field of order
`q₁ ^ 2`, `hermitianDual q₁ hq C` equals the coordinatewise $q₁$-Frobenius image of
`euclideanDual C`. -/
theorem hermitianDual_eq_image_qFrobeniusEquiv {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2)
    (C : Submodule F (ι → F)) :
    hermitianDual q₁ hq C =
      (euclideanDual C).map (CodingTheory.qFrobeniusCodeMap F ι q₁ hq) := by
  ext v
  rw [mem_hermitianDual, mem_map]
  constructor
  · intro hv
    refine ⟨CodingTheory.qFrobeniusCodeMap F ι q₁ hq v, ?_,
      CodingTheory.qFrobeniusCodeMap_involutive F ι q₁ hq v⟩
    rw [mem_euclideanDual]
    intro x hx
    simpa only [dotProduct, CodingTheory.qFrobeniusCodeMap_apply,
      CodingTheory.hermitianInner_def, mul_comm] using hv x hx
  · rintro ⟨w, hw, rfl⟩ x hx
    rw [mem_euclideanDual] at hw
    have hdot := hw x hx
    have hinv : ∀ a : F, (a ^ q₁) ^ q₁ = a := fun a ↦ by
      simpa only [← FiniteField.qFrobeniusEquiv_apply hq] using
        FiniteField.qFrobeniusEquiv_involutive hq a
    simp only [CodingTheory.hermitianInner_def, CodingTheory.qFrobeniusCodeMap_apply, hinv]
    simpa only [dotProduct, mul_comm] using hdot

/-- **Hermitian dual as Euclidean dual of Frobenius image**: over a finite field of order
`q₁ ^ 2`, `hermitianDual q₁ hq C` equals the Euclidean dual of the coordinatewise $q₁$-Frobenius
image of `C`. -/
theorem hermitianDual_eq_euclideanDual_image_qFrobeniusEquiv {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2)
    (C : Submodule F (ι → F)) :
    hermitianDual q₁ hq C =
      euclideanDual (C.map (CodingTheory.qFrobeniusCodeMap F ι q₁ hq)) := by
  ext v
  rw [mem_hermitianDual', mem_euclideanDual]
  constructor
  · intro hv y hy
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
    simpa only [dotProduct, CodingTheory.qFrobeniusCodeMap_apply,
      CodingTheory.hermitianInner_def] using hv x hx
  · intro hv x hx
    have hmem : CodingTheory.qFrobeniusCodeMap F ι q₁ hq x ∈
        C.map (CodingTheory.qFrobeniusCodeMap F ι q₁ hq) :=
      mem_map_of_mem hx
    simpa only [dotProduct, CodingTheory.qFrobeniusCodeMap_apply,
      CodingTheory.hermitianInner_def] using hv _ hmem

end HermitianEuclideanBridge

end Submodule

namespace CodingTheory

/-- Over a finite field of order `q₁ ^ 2`, the Hermitian dual and Euclidean dual of any linear
code share the exact same minimum Hamming distance. -/
theorem hammingMinDist_hermitianDual_eq_euclideanDual {F ι : Type*} [Field F] [Finite F]
    [DecidableEq F] [Fintype ι] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) (C : Submodule F (ι → F)) :
    (Submodule.hermitianDual q₁ hq C : Set (ι → F)).hammingMinDist =
      (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist := by
  rw [Submodule.hermitianDual_eq_image_qFrobeniusEquiv hq C]
  change Set.hammingMinDist
      (CodingTheory.qFrobeniusCodeMap F ι q₁ hq '' (Submodule.euclideanDual C : Set (ι → F))) =
    Set.hammingMinDist (Submodule.euclideanDual C : Set (ι → F))
  refine Set.hammingMinDist_image (CodingTheory.qFrobeniusCodeMap F ι q₁ hq) ?_
  intro x _ y _ _
  rw [qFrobeniusCodeMap_def, qFrobeniusCodeMap_def]
  have hinj : Function.Injective (fun a : F ↦ a ^ q₁) := fun a b hab ↦ by
    have ha : FiniteField.qFrobeniusEquiv F q₁ hq a = FiniteField.qFrobeniusEquiv F q₁ hq b := by
      simpa only [FiniteField.qFrobeniusEquiv_apply] using hab
    exact (FiniteField.qFrobeniusEquiv F q₁ hq).injective ha
  exact hammingDist_comp (fun _ a ↦ a ^ q₁) (fun _ ↦ hinj)

end CodingTheory

/-! ### 2. Defining-Set Duality Characterizations -/

namespace Coding

section DefiningSetDuality

private lemma inv_pow_val_eq_pow_neg_val {E : Type*} [Field E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) (j : ZMod n) :
    (β ^ j.val)⁻¹ = β ^ (-j).val := by
  have hsum : ((j.val + (-j).val : ℕ) : ZMod n) = 0 := by
    push_cast
    simp
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (j.val + (-j).val) n).mp hsum
  have hmul : β ^ j.val * β ^ (-j).val = 1 := by
    rw [← pow_add, hk, pow_mul, hβ.pow_eq_one, one_pow]
  exact inv_eq_of_mul_eq_one_right hmul

private lemma X_pow_sub_one_eq_prod_zmod {E : Type*} [Field E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) :
    (X ^ n - 1 : E[X]) = ∏ z : ZMod n, (X - C (β ^ z.val)) := by
  have hpow_inj : Function.Injective (fun z : ZMod n ↦ β ^ z.val) :=
    ZMod.pow_val_injective hβ
  have hmon : (∏ z : ZMod n, (X - C (β ^ z.val))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hdeg : (∏ z : ZMod n, (X - C (β ^ z.val))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp_rw [natDegree_X_sub_C]
    simp
  obtain ⟨q, hq⟩ : (∏ z : ZMod n, (X - C (β ^ z.val))) ∣ (X ^ n - 1 : E[X]) := by
    refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr (hpow_inj.ne hab)))) fun z _ ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm,
      pow_mul, hβ.pow_eq_one, one_pow, sub_self]
  have hXn0 : (X ^ n - 1 : E[X]) ≠ 0 := by
    simpa only [C_1] using (monic_X_pow_sub_C (1 : E) (NeZero.ne n)).ne_zero
  have hq0 : q ≠ 0 := fun h0 ↦ hXn0 (by simpa [h0] using hq)
  have hq_deg : q.natDegree = 0 := by
    have hd := congrArg natDegree hq
    rw [← C_1, natDegree_X_pow_sub_C, natDegree_mul hmon.ne_zero hq0, hdeg] at hd
    omega
  have hmon1 : (X ^ n - 1 : E[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : E) (NeZero.ne n)
  have hq_lc : q.leadingCoeff = 1 := by
    have hlc := congrArg leadingCoeff hq
    rw [hmon1.leadingCoeff, leadingCoeff_mul, hmon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hq_deg,
    show C (q.coeff 0) = 1 by simpa [Polynomial.leadingCoeff, hq_deg] using congrArg C hq_lc,
    mul_one]

private lemma dvd_iff_definingSet_subset_of_dvd {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {g₁ g₂ : F[X]}
    (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    g₁ ∣ g₂ ↔
      definingSet β (cyclicCodeOfGenPoly n g₁) ⊆ definingSet β (cyclicCodeOfGenPoly n g₂) := by
  refine ⟨fun hdvd i hi ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_definingSet_cyclicCodeOfGenPoly hβ hg₂]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero hdvd
      ((mem_definingSet_cyclicCodeOfGenPoly hβ hg₁).mp hi)
  · rw [← Polynomial.map_dvd_map' (algebraMap F E)]
    have hpow_inj : Function.Injective (fun z : ZMod n ↦ β ^ z.val) :=
      ZMod.pow_val_injective hβ
    have hg₁_prod : g₁.map (algebraMap F E) ∣ ∏ z : ZMod n, (X - C (β ^ z.val)) := by
      rw [← X_pow_sub_one_eq_prod_zmod hβ,
        show (X ^ n - 1 : E[X]) = (X ^ n - 1 : F[X]).map (algebraMap F E) by simp]
      exact Polynomial.map_dvd (algebraMap F E) hg₁
    have hdef_dvd :
        (∏ z ∈ definingSet β (cyclicCodeOfGenPoly n g₁), (X - C (β ^ z.val))) ∣
          g₂.map (algebraMap F E) := by
      refine Finset.prod_dvd_of_coprime (fun _ _ _ _ hab ↦
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
          (sub_ne_zero.mpr (hpow_inj.ne hab)))) fun z hz ↦ ?_
      rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
      exact (mem_definingSet_cyclicCodeOfGenPoly hβ hg₂).mp (hsub hz)
    have hg₁_dvd_def :
        g₁.map (algebraMap F E) ∣
          ∏ z ∈ definingSet β (cyclicCodeOfGenPoly n g₁), (X - C (β ^ z.val)) := by
      classical
      rw [← Finset.prod_mul_prod_compl (definingSet β (cyclicCodeOfGenPoly n g₁))
        (fun z : ZMod n ↦ X - C (β ^ z.val))] at hg₁_prod
      refine IsRelPrime.dvd_of_dvd_mul_right
        (IsCoprime.isRelPrime (IsCoprime.prod_right fun z hz ↦ ?_)) hg₁_prod
      have hnot : ¬ (g₁.map (algebraMap F E)).IsRoot (β ^ z.val) := fun h0 ↦
        (Finset.mem_compl.mp hz) ((mem_definingSet_cyclicCodeOfGenPoly hβ hg₁).mpr
          (by simpa [IsRoot.def, aeval_def] using h0))
      exact ((irreducible_X_sub_C (β ^ z.val)).coprime_iff_not_dvd.mpr
        (mt dvd_iff_isRoot.mp hnot)).symm
    exact hg₁_dvd_def.trans hdef_dvd

/-- **Defining set of Euclidean dual cyclic code**: for `g ∣ X ^ n - 1` (`n ≠ 0`) and a
primitive `n`-th root of unity `β : E`,
`j ∈ definingSet β (euclideanDual (cyclicCodeOfGenPoly n g))` if and only if
`-j ∉ definingSet β (cyclicCodeOfGenPoly n g)`. -/
theorem mem_definingSet_euclideanDual_cyclicCodeOfGenPoly_iff {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {g : F[X]}
    (hg : g ∣ X ^ n - 1) (j : ZMod n) :
    j ∈ definingSet β (Submodule.euclideanDual (cyclicCodeOfGenPoly n g)) ↔
      -j ∉ definingSet β (cyclicCodeOfGenPoly n g) := by
  set h : F[X] := (X ^ n - 1) / g
  have hhg : h * g = X ^ n - 1 := by
    rw [mul_comm]
    exact EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_X_pow_sub_one hg) hg
  have hrev_dvd : h.reverse ∣ X ^ n - 1 := reverse_dvd_X_pow_sub_one hhg
  rw [euclideanDual_cyclicCodeOfGenPoly_of_dvd hg, mem_definingSet_cyclicCodeOfGenPoly hβ hrev_dvd,
    mem_definingSet_cyclicCodeOfGenPoly hβ hg]
  have hj0 : β ^ j.val ≠ 0 := pow_ne_zero _ (hβ.ne_zero (NeZero.ne n))
  rw [aeval_reverse_eq_pow_mul h hj0, mul_eq_zero,
    or_iff_right (pow_ne_zero _ hj0), inv_pow_val_eq_pow_neg_val hβ j]
  set w : E := β ^ (-j).val
  have hprod : aeval w h * aeval w g = 0 := by
    rw [← map_mul, hhg, map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm, pow_mul,
      hβ.pow_eq_one, one_pow, sub_self]
  refine ⟨fun hw_h hw_g ↦ ?_, fun hw_g ↦ (mul_eq_zero.mp hprod).resolve_right hw_g⟩
  have hsq : (X - C w) * (X - C w) ∣ (X ^ n - 1 : E[X]) := by
    rw [show (X ^ n - 1 : E[X]) = (X ^ n - 1 : F[X]).map (algebraMap F E) by simp,
      ← hhg, Polynomial.map_mul]
    exact mul_dvd_mul (dvd_iff_isRoot.mpr (by simpa [IsRoot.def, aeval_def] using hw_h))
      (dvd_iff_isRoot.mpr (by simpa [IsRoot.def, aeval_def] using hw_g))
  have : NeZero ((n : ℕ) : E) := hβ.neZero'
  have hsep : (X ^ n - 1 : E[X]).Separable :=
    X_pow_sub_one_separable_iff.mpr (NeZero.ne ((n : ℕ) : E))
  exact Polynomial.not_isUnit_X_sub_C w (hsep.squarefree (X - C w) hsq)

/-- **Euclidean dual-containment criterion via defining sets**: for `g ∣ X ^ n - 1` (`n ≠ 0`) and
`hβ : IsPrimitiveRoot β n`, `Submodule.euclideanDual (cyclicCodeOfGenPoly n g) ≤
cyclicCodeOfGenPoly n g` if and only if `definingSet β (cyclicCodeOfGenPoly n g)` is disjoint from
its negation image `(definingSet β (cyclicCodeOfGenPoly n g)).image (-·)`. -/
theorem euclideanDual_cyclicCodeOfGenPoly_le_iff_disjoint_definingSet {F E : Type*} [Field F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {g : F[X]}
    (hg : g ∣ X ^ n - 1) :
    Submodule.euclideanDual (cyclicCodeOfGenPoly n g) ≤ cyclicCodeOfGenPoly n g ↔
      Disjoint (definingSet β (cyclicCodeOfGenPoly n g))
        ((definingSet β (cyclicCodeOfGenPoly n g)).image (-·)) := by
  have hhg : ((X ^ n - 1) / g) * g = X ^ n - 1 := by
    rw [mul_comm]
    exact EuclideanDomain.mul_div_cancel' (ne_zero_of_dvd_X_pow_sub_one hg) hg
  have hrev_dvd : ((X ^ n - 1) / g).reverse ∣ X ^ n - 1 := reverse_dvd_X_pow_sub_one hhg
  rw [euclideanDual_cyclicCodeOfGenPoly_of_dvd hg,
    CodingTheory.cyclicCodeOfGenPoly_le_iff_dvd hrev_dvd hg,
    dvd_iff_definingSet_subset_of_dvd hβ hg hrev_dvd,
    ← euclideanDual_cyclicCodeOfGenPoly_of_dvd hg, Finset.disjoint_left]
  simp_rw [Finset.subset_iff, mem_definingSet_euclideanDual_cyclicCodeOfGenPoly_iff hβ hg,
    Finset.mem_image]
  refine ⟨fun hsub x hx ⟨y, hy, hyx⟩ ↦ ?_, fun hdisj y hy hy' ↦ hdisj hy' ⟨y, hy, rfl⟩⟩
  exact hsub hy (by simpa [hyx] using hx)

/-- **Defining set of Hermitian dual cyclic code**: over a finite field of order `q₁ ^ 2` with
`g ∣ X ^ n - 1` (`n ≠ 0`) and `hβ : IsPrimitiveRoot β n`,
`j ∈ definingSet β (Submodule.hermitianDual q₁ hq (cyclicCodeOfGenPoly n g))` if and only if
`-(q₁ : ZMod n) * j ∉ definingSet β (cyclicCodeOfGenPoly n g)`. -/
theorem mem_definingSet_hermitianDual_cyclicCodeOfGenPoly_iff {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) {g : F[X]} (hg : g ∣ X ^ n - 1) (j : ZMod n) :
    j ∈ definingSet β (Submodule.hermitianDual q₁ hq (cyclicCodeOfGenPoly n g)) ↔
      -(q₁ : ZMod n) * j ∉ definingSet β (cyclicCodeOfGenPoly n g) := by
  let _ := FiniteField.isQuadraticInvolution_qFrobeniusEquiv F q₁ hq
  rw [CodingTheory.hermitianDual_cyclicCodeOfGenPoly_eq hq hg,
    ← CodingTheory.cyclicDefiningSet_eq_definingSet_cyclicCodeOfGenPoly hβ
      (CodingTheory.hermitianDualGenPoly_dvd_X_pow_sub_one _ hg),
    ← CodingTheory.cyclicDefiningSet_eq_definingSet_cyclicCodeOfGenPoly hβ hg,
    CodingTheory.mem_cyclicDefiningSet_hermitianDualGenPoly_iff hβ hg j,
    FiniteField.natCard_eqLocusField_qFrobeniusEquiv F q₁ hq]

/-- **Hermitian dual-containment criterion via defining sets**: over a finite field of order
`q₁ ^ 2` with `g ∣ X ^ n - 1` (`n ≠ 0`) and `hβ : IsPrimitiveRoot β n`,
`Submodule.hermitianDual q₁ hq (cyclicCodeOfGenPoly n g) ≤ cyclicCodeOfGenPoly n g` if and only
if `definingSet β (cyclicCodeOfGenPoly n g)` is disjoint from its `-(q₁ : ZMod n) * ·` image. -/
theorem hermitianDual_cyclicCodeOfGenPoly_le_iff_disjoint_definingSet {F E : Type*} [Field F]
    [Finite F] [Field E] [Algebra F E] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {n : ℕ} [NeZero n]
    {β : E} (hβ : IsPrimitiveRoot β n) {g : F[X]} (hg : g ∣ X ^ n - 1) :
    Submodule.hermitianDual q₁ hq (cyclicCodeOfGenPoly n g) ≤ cyclicCodeOfGenPoly n g ↔
      Disjoint (definingSet β (cyclicCodeOfGenPoly n g))
        ((definingSet β (cyclicCodeOfGenPoly n g)).image (fun i ↦ -(q₁ : ZMod n) * i)) := by
  let _ := FiniteField.isQuadraticInvolution_qFrobeniusEquiv F q₁ hq
  rw [CodingTheory.hermitianDual_cyclicCodeOfGenPoly_eq hq hg,
    CodingTheory.cyclicCodeOfGenPoly_le_iff_dvd
      (CodingTheory.hermitianDualGenPoly_dvd_X_pow_sub_one _ hg) hg,
    ← CodingTheory.cyclicDefiningSet_eq_definingSet_cyclicCodeOfGenPoly hβ hg,
    ← CodingTheory.dvd_hermitianDualGenPoly_iff_disjoint_cyclicDefiningSet hβ hg,
    FiniteField.natCard_eqLocusField_qFrobeniusEquiv F q₁ hq]

end DefiningSetDuality

/-! ### 3. BCH Monotonicity and Non-Degeneracy -/

section BCHMonotonicity

/-- `bchDefiningSet q n δ b` is monotone in the designed distance `δ`. -/
theorem bchDefiningSet_mono {q n : ℕ} {b : ℤ} {δ₁ δ₂ : ℕ} (h : δ₁ ≤ δ₂) :
    bchDefiningSet q n δ₁ b ⊆ bchDefiningSet q n δ₂ b := by
  intro x hx
  rcases mem_bchDefiningSet.mp hx with ⟨k, hk, hxk⟩
  exact mem_bchDefiningSet.mpr ⟨k, lt_of_lt_of_le hk (Nat.sub_le_sub_right h 1), hxk⟩

/-- `bchCode F n β δ b` is antitone in the designed distance `δ`. -/
theorem bchCode_antitone (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {b : ℤ} {δ₁ δ₂ : ℕ} (h : δ₁ ≤ δ₂) :
    bchCode F n β δ₂ b ≤ bchCode F n β δ₁ b := by
  intro v hv
  rw [mem_bchCode_iff_forall_aeval_eq_zero F hβ] at hv ⊢
  intro i hi
  exact hv i (bchDefiningSet_mono h hi)

/-- `Submodule.euclideanDual (bchCode F n β δ b)` is monotone in the designed distance `δ`. -/
theorem euclideanDual_bchCode_mono (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {b : ℤ} {δ₁ δ₂ : ℕ}
    (h : δ₁ ≤ δ₂) :
    Submodule.euclideanDual (bchCode F n β δ₁ b) ≤
      Submodule.euclideanDual (bchCode F n β δ₂ b) :=
  Submodule.euclideanDual_antitone (bchCode_antitone F hβ h)

/-- `Submodule.hermitianDual q₁ hq (bchCode F n β δ b)` is monotone in the designed distance
`δ`. -/
theorem hermitianDual_bchCode_mono (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) {b : ℤ} {δ₁ δ₂ : ℕ} (h : δ₁ ≤ δ₂) :
    Submodule.hermitianDual q₁ hq (bchCode F n β δ₁ b) ≤
      Submodule.hermitianDual q₁ hq (bchCode F n β δ₂ b) :=
  Submodule.hermitianDual_antitone hq (bchCode_antitone F hβ h)

/-- Whenever `2 ≤ δ`, `bchCode F n β δ b` is a proper submodule (`≠ ⊤`). -/
theorem bchCode_ne_top_of_two_le (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {δ : ℕ} (hδ : 2 ≤ δ)
    (b : ℤ) :
    bchCode F n β δ b ≠ ⊤ := by
  intro htop
  have hmem : ((b + (0 : ℕ) : ℤ) : ZMod n) ∈ bchDefiningSet (Fintype.card F) n δ b :=
    mem_bchDefiningSet_of_lt b (by omega)
  have hpos : 0 < #(bchDefiningSet (Fintype.card F) n δ b) := Finset.card_pos.mpr ⟨_, hmem⟩
  have hdim := finrank_bchCode F hβ δ b
  rw [htop, finrank_top, Module.finrank_fin_fun] at hdim
  have hle : #(bchDefiningSet (Fintype.card F) n δ b) ≤ n := by
    simpa [ZMod.card] using Finset.card_le_univ (bchDefiningSet (Fintype.card F) n δ b)
  omega

/-- Whenever `2 ≤ δ`, `Submodule.euclideanDual (bchCode F n β δ b)` is nonzero (`≠ ⊥`). -/
theorem euclideanDual_bchCode_ne_bot_of_two_le (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {δ : ℕ}
    (hδ : 2 ≤ δ) (b : ℤ) :
    Submodule.euclideanDual (bchCode F n β δ b) ≠ ⊥ := by
  intro hbot
  apply bchCode_ne_top_of_two_le F hβ hδ b
  apply Submodule.euclideanDual_injective
  rw [hbot, Submodule.euclideanDual_top_eq_bot]

/-- Whenever `2 ≤ δ`, `Submodule.hermitianDual q₁ hq (bchCode F n β δ b)` is nonzero (`≠ ⊥`). -/
theorem hermitianDual_bchCode_ne_bot_of_two_le (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) {δ : ℕ} (hδ : 2 ≤ δ) (b : ℤ) :
    Submodule.hermitianDual q₁ hq (bchCode F n β δ b) ≠ ⊥ := by
  intro hbot
  apply bchCode_ne_top_of_two_le F hβ hδ b
  apply Submodule.hermitianDual_injective hq
  rw [hbot, Submodule.hermitianDual_top]

/-- Any Euclidean dual-containing BCH code (`n ≠ 0`) is nonzero (`≠ ⊥`). -/
theorem bchCode_ne_bot_of_euclideanDual_le {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {β : E} {δ : ℕ} {b : ℤ}
    (hle : Submodule.euclideanDual (bchCode F n β δ b) ≤ bchCode F n β δ b) :
    bchCode F n β δ b ≠ ⊥ := by
  intro hbot
  rw [hbot, Submodule.euclideanDual_bot_eq_top] at hle
  have h1 : (fun _ : Fin n ↦ (1 : F)) ∈ (⊥ : Submodule F (Fin n → F)) := hle Submodule.mem_top
  rw [Submodule.mem_bot] at h1
  exact one_ne_zero (congrFun h1 0)

/-- Any Hermitian dual-containing BCH code (`n ≠ 0`) is nonzero (`≠ ⊥`). -/
theorem bchCode_ne_bot_of_hermitianDual_le {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {n : ℕ} [NeZero n] {β : E} {δ : ℕ}
    {b : ℤ} (hle : Submodule.hermitianDual q₁ hq (bchCode F n β δ b) ≤ bchCode F n β δ b) :
    bchCode F n β δ b ≠ ⊥ := by
  intro hbot
  rw [hbot, Submodule.hermitianDual_bot] at hle
  have h1 : (fun _ : Fin n ↦ (1 : F)) ∈ (⊥ : Submodule F (Fin n → F)) := hle Submodule.mem_top
  rw [Submodule.mem_bot] at h1
  exact one_ne_zero (congrFun h1 0)

end BCHMonotonicity

/-! ### 4. Aly–Klappenecker–Sarvepalli Dual-Containing Parameter Ranges -/

section AKSDualContaining

private lemma pos_of_eq_pow_sub_one {q n m : ℕ} [NeZero n] (hn : n = q ^ m - 1) : 1 ≤ m := by
  by_contra hm
  have hm0 : m = 0 := by omega
  subst hm0
  rw [pow_zero, Nat.sub_self] at hn
  exact NeZero.ne n hn

private lemma zmod_pow_eq_one_of_eq_pow_sub_one {q n m : ℕ} [NeZero n] (hq : 2 ≤ q)
    (hn : n = q ^ m - 1) : (q : ZMod n) ^ m = 1 := by
  have hm : 1 ≤ m := pos_of_eq_pow_sub_one hn
  have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have hqm : q ^ m = n + 1 := by omega
  rw [← Nat.cast_pow, hqm, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private lemma zmod_pow_mod_of_pow_eq_one {n q m : ℕ} (hqm : (q : ZMod n) ^ m = 1) (k : ℕ) :
    (q : ZMod n) ^ k = (q : ZMod n) ^ (k % m) := by
  conv_lhs => rw [← Nat.div_add_mod k m]
  rw [pow_add, pow_mul, hqm, one_pow, one_mul]

private lemma mem_bchDefiningSet_one_eq {n q m δ : ℕ} [NeZero n] (hqm : (q : ZMod n) ^ m = 1)
    (hm : 1 ≤ m) {z : ZMod n} (hz : z ∈ bchDefiningSet q n δ 1) :
    ∃ x a : ℕ, 1 ≤ x ∧ x ≤ δ - 1 ∧ a < m ∧ z = (x : ZMod n) * (q : ZMod n) ^ a := by
  rcases mem_bchDefiningSet.mp hz with ⟨k, hk, hzk⟩
  rcases ZMod.mem_cyclotomicCoset.mp hzk with ⟨a, rfl⟩
  refine ⟨k + 1, a % m, by omega, by omega, Nat.mod_lt a hm, ?_⟩
  rw [zmod_pow_mod_of_pow_eq_one hqm a]
  push_cast
  ring

private lemma euclidean_aks_core {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {n m δ t B : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    (hn : n = Fintype.card F ^ m - 1) (hm_le : m ≤ 2 * t + 1) (hδB : δ - 1 ≤ B)
    (hB_lt : B * Fintype.card F ^ t + B < n) :
    Submodule.euclideanDual (bchCode F n β δ 1) ≤ bchCode F n β δ 1 := by
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hm : 1 ≤ m := pos_of_eq_pow_sub_one hn
  have hqm : (q : ZMod n) ^ m = 1 := zmod_pow_eq_one_of_eq_pow_sub_one hq hn
  have hu : IsUnit (q : ZMod n) :=
    IsUnit.of_mul_eq_one ((q : ZMod n) ^ (m - 1))
      (by rw [← pow_succ', Nat.sub_add_cancel hm, hqm])
  rw [bchCode_def, euclideanDual_cyclicCodeOfGenPoly_le_iff_disjoint_definingSet hβ
      (bchGenPoly_dvd_X_pow_sub_one F hβ δ 1),
    ← bchCode_def, definingSet_bchCode F hβ δ 1, Finset.disjoint_left]
  intro z hz hzim
  rcases Finset.mem_image.mp hzim with ⟨w, hw, hwz⟩
  obtain ⟨x, a, hx1, hxB, ha, rfl⟩ := mem_bchDefiningSet_one_eq hqm hm hz
  obtain ⟨y, b, hy1, hyB, hb, rfl⟩ := mem_bchDefiningSet_one_eq hqm hm hw
  have hsum0 : (x : ZMod n) * (q : ZMod n) ^ a + (y : ZMod n) * (q : ZMod n) ^ b = 0 := by
    rw [← hwz, neg_add_cancel]
  have hstep : ∀ (u v k : ℕ), 1 ≤ u → u ≤ B → 1 ≤ v → v ≤ B → k ≤ t →
      (u : ZMod n) * (q : ZMod n) ^ k + (v : ZMod n) = 0 → False := by
    intro u v k hu1 huB hv1 hvB hkt hcong
    have hdvd : n ∣ u * q ^ k + v := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hcong
    have hpos : 0 < u * q ^ k + v := by
      have : 1 ≤ u * q ^ k := Nat.mul_pos hu1 (Nat.one_le_pow k q (by omega))
      omega
    have hle : u * q ^ k + v ≤ B * q ^ t + B :=
      Nat.add_le_add (Nat.mul_le_mul huB (Nat.pow_le_pow_right (by omega) hkt)) hvB
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr (lt_of_le_of_lt hle hB_lt))
  have hordered : ∀ (u v i j : ℕ), 1 ≤ u → u ≤ B → 1 ≤ v → v ≤ B → i < m → j < m →
      j ≤ i → (u : ZMod n) * (q : ZMod n) ^ i + (v : ZMod n) * (q : ZMod n) ^ j = 0 → False := by
    intro u v i j hu1 huB hv1 hvB him hjm hji hsum
    have hmul : (q : ZMod n) ^ j * ((u : ZMod n) * (q : ZMod n) ^ (i - j) + (v : ZMod n)) =
        0 := by
      calc
        (q : ZMod n) ^ j * ((u : ZMod n) * (q : ZMod n) ^ (i - j) + (v : ZMod n))
            = (u : ZMod n) * ((q : ZMod n) ^ j * (q : ZMod n) ^ (i - j)) +
              (v : ZMod n) * (q : ZMod n) ^ j := by ring
        _ = (u : ZMod n) * (q : ZMod n) ^ i + (v : ZMod n) * (q : ZMod n) ^ j := by
            rw [← pow_add, Nat.add_sub_cancel' hji]
        _ = 0 := hsum
    have hred : (u : ZMod n) * (q : ZMod n) ^ (i - j) + (v : ZMod n) = 0 :=
      (hu.pow j).mul_right_eq_zero.mp hmul
    by_cases hk : i - j ≤ t
    · exact hstep u v (i - j) hu1 huB hv1 hvB hk hred
    · have hk' : m - (i - j) ≤ t := by omega
      have hmul' : (q : ZMod n) ^ (m - (i - j)) *
          ((u : ZMod n) * (q : ZMod n) ^ (i - j) + (v : ZMod n)) = 0 := by
        rw [hred, mul_zero]
      have hred' : (v : ZMod n) * (q : ZMod n) ^ (m - (i - j)) + (u : ZMod n) = 0 := by
        calc
          (v : ZMod n) * (q : ZMod n) ^ (m - (i - j)) + (u : ZMod n)
              = (u : ZMod n) * ((q : ZMod n) ^ (m - (i - j)) * (q : ZMod n) ^ (i - j)) +
                (v : ZMod n) * (q : ZMod n) ^ (m - (i - j)) := by
                rw [← pow_add, show m - (i - j) + (i - j) = m by omega, hqm, mul_one, add_comm]
          _ = (q : ZMod n) ^ (m - (i - j)) *
                ((u : ZMod n) * (q : ZMod n) ^ (i - j) + (v : ZMod n)) := by ring
          _ = 0 := hmul'
      exact hstep v u (m - (i - j)) hv1 hvB hu1 huB hk' hred'
  rcases le_or_gt b a with hba | hab
  · exact hordered x y a b hx1 (hxB.trans hδB) hy1 (hyB.trans hδB) ha hb hba hsum0
  · rw [add_comm] at hsum0
    exact hordered y x b a hy1 (hyB.trans hδB) hx1 (hxB.trans hδB) hb ha hab.le hsum0

/-- **Aly–Klappenecker–Sarvepalli Euclidean dual-containing range (odd `m`)**: when
`n = Fintype.card F ^ m - 1` (`n ≠ 0`) with `Odd m` and
`2 ≤ δ ≤ Fintype.card F ^ ((m + 1) / 2) - Fintype.card F + 1`, the narrow-sense primitive BCH
code `bchCode F n β δ 1` contains its Euclidean dual. -/
theorem euclideanDual_bchCode_le_of_odd {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n m δ : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    (hn : n = Fintype.card F ^ m - 1) (hm_odd : Odd m) (_hδ_low : 2 ≤ δ)
    (hδ_high : δ ≤ Fintype.card F ^ ((m + 1) / 2) - Fintype.card F + 1) :
    Submodule.euclideanDual (bchCode F n β δ 1) ≤ bchCode F n β δ 1 := by
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨t, rfl⟩ := hm_odd
  have hm_half : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  have hδB : δ - 1 ≤ q ^ (t + 1) - q := by
    rw [hm_half] at hδ_high
    omega
  have hB_lt : (q ^ (t + 1) - q) * q ^ t + (q ^ (t + 1) - q) < n := by
    set B := q ^ (t + 1)
    set A := q ^ (2 * t + 1)
    have hBqt : B * q ^ t = A := by
      dsimp only [B, A]; rw [← pow_add]; congr 1; omega
    have hqqt : q * q ^ t = B := (pow_succ' q t).symm
    have h1 : (B - q) * q ^ t = A - B := by rw [Nat.sub_mul, hBqt, hqqt]
    have hqB : q ≤ B := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ q) (by omega : 1 ≤ t + 1)
    have hBA : B ≤ A := Nat.pow_le_pow_right (by omega) (by omega)
    rw [h1, hn]
    omega
  exact euclidean_aks_core hβ hn le_rfl hδB hB_lt

/-- **Aly–Klappenecker–Sarvepalli Euclidean dual-containing range (even `m`)**: when
`n = Fintype.card F ^ m - 1` (`n ≠ 0`) with `Even m` and
`2 ≤ δ ≤ Fintype.card F ^ (m / 2) - 1`, the narrow-sense primitive BCH code `bchCode F n β δ 1`
contains its Euclidean dual. -/
theorem euclideanDual_bchCode_le_of_even {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n m δ : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    (hn : n = Fintype.card F ^ m - 1) (hm_even : Even m) (_hδ_low : 2 ≤ δ)
    (hδ_high : δ ≤ Fintype.card F ^ (m / 2) - 1) :
    Submodule.euclideanDual (bchCode F n β δ 1) ≤ bchCode F n β δ 1 := by
  set q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hm : 1 ≤ m := pos_of_eq_pow_sub_one hn
  obtain ⟨t, rfl⟩ := hm_even
  have ht : 1 ≤ t := by omega
  have hm_half : (t + t) / 2 = t := by omega
  have hδB : δ - 1 ≤ q ^ t - 2 := by
    rw [hm_half] at hδ_high
    omega
  have hB_lt : (q ^ t - 2) * q ^ t + (q ^ t - 2) < n := by
    set B := q ^ t
    set A := q ^ (t + t)
    have hBB : B * B = A := (pow_add q t t).symm
    have h1 : (B - 2) * B = A - 2 * B := by rw [Nat.sub_mul, hBB, two_mul]
    have h2B : 2 ≤ B :=
      le_trans hq (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega) ht)
    have h2BA : 2 * B ≤ A := by rw [← hBB]; exact Nat.mul_le_mul_right B h2B
    rw [h1, hn]
    omega
  exact euclidean_aks_core hβ hn (by omega) hδB hB_lt

private lemma hermitian_aks_core {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {q₁ n m δ s B : ℕ} (hq : Nat.card F = q₁ ^ 2) [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) (hn : n = Fintype.card F ^ m - 1)
    (hs : ∀ k < m, 2 * k + 1 ≤ s ∨ 2 * (m - 1 - k) + 1 ≤ s) (hδB : δ - 1 ≤ B)
    (hB_lt : B * q₁ ^ s + B < n) :
    Submodule.hermitianDual q₁ hq (bchCode F n β δ 1) ≤ bchCode F n β δ 1 := by
  have hq1_gt : 1 < q₁ := FiniteField.one_lt_of_natCard_eq_sq hq
  have hcardF : Fintype.card F = q₁ ^ 2 := by rw [← Nat.card_eq_fintype_card, hq]
  have hm : 1 ≤ m := pos_of_eq_pow_sub_one hn
  have hqm : ((q₁ ^ 2 : ℕ) : ZMod n) ^ m = 1 := by
    rw [← hcardF]
    exact zmod_pow_eq_one_of_eq_pow_sub_one Fintype.one_lt_card hn
  have hq₁_2m : (q₁ : ZMod n) ^ (2 * m) = 1 := by
    simpa only [Nat.cast_pow, ← pow_mul] using hqm
  have hu : IsUnit (q₁ : ZMod n) :=
    IsUnit.of_mul_eq_one ((q₁ : ZMod n) ^ (2 * m - 1))
      (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * m), hq₁_2m])
  rw [bchCode_def, hermitianDual_cyclicCodeOfGenPoly_le_iff_disjoint_definingSet hq hβ
      (bchGenPoly_dvd_X_pow_sub_one F hβ δ 1),
    ← bchCode_def, definingSet_bchCode F hβ δ 1, hcardF, Finset.disjoint_left]
  intro w hw hwim
  rcases Finset.mem_image.mp hwim with ⟨z, hz, hzw⟩
  obtain ⟨x, a, hx1, hxB, ha, rfl⟩ := mem_bchDefiningSet_one_eq hqm hm hz
  obtain ⟨y, b, hy1, hyB, hb, rfl⟩ := mem_bchDefiningSet_one_eq hqm hm hw
  have hsum0 : (x : ZMod n) * (q₁ : ZMod n) ^ (2 * a + 1) +
      (y : ZMod n) * (q₁ : ZMod n) ^ (2 * b) = 0 := by
    have hpow2a : ((q₁ ^ 2 : ℕ) : ZMod n) ^ a = (q₁ : ZMod n) ^ (2 * a) := by
      push_cast; rw [← pow_mul]
    have hpow2b : ((q₁ ^ 2 : ℕ) : ZMod n) ^ b = (q₁ : ZMod n) ^ (2 * b) := by
      push_cast; rw [← pow_mul]
    rw [hpow2a, hpow2b] at hzw
    calc
      (x : ZMod n) * (q₁ : ZMod n) ^ (2 * a + 1) + (y : ZMod n) * (q₁ : ZMod n) ^ (2 * b)
          = (q₁ : ZMod n) * ((x : ZMod n) * (q₁ : ZMod n) ^ (2 * a)) +
            (y : ZMod n) * (q₁ : ZMod n) ^ (2 * b) := by rw [pow_succ']; ring
      _ = 0 := by rw [← hzw]; ring
  have hstep : ∀ (u v k : ℕ), 1 ≤ u → u ≤ B → 1 ≤ v → v ≤ B → k ≤ s →
      (u : ZMod n) * (q₁ : ZMod n) ^ k + (v : ZMod n) = 0 → False := by
    intro u v k hu1 huB hv1 hvB hks hcong
    have hdvd : n ∣ u * q₁ ^ k + v := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hcong
    have hpos : 0 < u * q₁ ^ k + v := by
      have : 1 ≤ u * q₁ ^ k := Nat.mul_pos hu1 (Nat.one_le_pow k q₁ (by omega))
      omega
    have hle : u * q₁ ^ k + v ≤ B * q₁ ^ s + B :=
      Nat.add_le_add (Nat.mul_le_mul huB (Nat.pow_le_pow_right (by omega) hks)) hvB
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr (lt_of_le_of_lt hle hB_lt))
  have hreduce : ∀ (u v k : ℕ), 1 ≤ u → u ≤ B → 1 ≤ v → v ≤ B → k < m →
      (u : ZMod n) * (q₁ : ZMod n) ^ (2 * k + 1) + (v : ZMod n) = 0 → False := by
    intro u v k hu1 huB hv1 hvB hkm hcong
    rcases hs k hkm with hk_le | hk'_le
    · exact hstep u v (2 * k + 1) hu1 huB hv1 hvB hk_le hcong
    · have hmul' :
          (q₁ : ZMod n) ^ (2 * (m - 1 - k) + 1) *
            ((u : ZMod n) * (q₁ : ZMod n) ^ (2 * k + 1) + (v : ZMod n)) = 0 := by
        rw [hcong, mul_zero]
      have hred' : (v : ZMod n) * (q₁ : ZMod n) ^ (2 * (m - 1 - k) + 1) + (u : ZMod n) = 0 := by
        calc
          (v : ZMod n) * (q₁ : ZMod n) ^ (2 * (m - 1 - k) + 1) + (u : ZMod n)
              = (u : ZMod n) * ((q₁ : ZMod n) ^ (2 * (m - 1 - k) + 1) *
                  (q₁ : ZMod n) ^ (2 * k + 1)) +
                (v : ZMod n) * (q₁ : ZMod n) ^ (2 * (m - 1 - k) + 1) := by
                rw [← pow_add, show (2 * (m - 1 - k) + 1) + (2 * k + 1) = 2 * m by omega,
                  hq₁_2m, mul_one, add_comm]
          _ = (q₁ : ZMod n) ^ (2 * (m - 1 - k) + 1) *
                ((u : ZMod n) * (q₁ : ZMod n) ^ (2 * k + 1) + (v : ZMod n)) := by ring
          _ = 0 := hmul'
      exact hstep v u (2 * (m - 1 - k) + 1) hv1 hvB hu1 huB hk'_le hred'
  rcases le_or_gt b a with hba | hab
  · have hmul : (q₁ : ZMod n) ^ (2 * b) *
        ((x : ZMod n) * (q₁ : ZMod n) ^ (2 * (a - b) + 1) + (y : ZMod n)) = 0 := by
      calc
        (q₁ : ZMod n) ^ (2 * b) *
            ((x : ZMod n) * (q₁ : ZMod n) ^ (2 * (a - b) + 1) + (y : ZMod n))
            = (x : ZMod n) * ((q₁ : ZMod n) ^ (2 * b) * (q₁ : ZMod n) ^ (2 * (a - b) + 1)) +
              (y : ZMod n) * (q₁ : ZMod n) ^ (2 * b) := by ring
        _ = (x : ZMod n) * (q₁ : ZMod n) ^ (2 * a + 1) +
              (y : ZMod n) * (q₁ : ZMod n) ^ (2 * b) := by
            rw [← pow_add, show 2 * b + (2 * (a - b) + 1) = 2 * a + 1 by omega]
        _ = 0 := hsum0
    have hred : (x : ZMod n) * (q₁ : ZMod n) ^ (2 * (a - b) + 1) + (y : ZMod n) = 0 :=
      (hu.pow (2 * b)).mul_right_eq_zero.mp hmul
    exact hreduce x y (a - b) hx1 (hxB.trans hδB) hy1 (hyB.trans hδB) (by omega) hred
  · have hmul : (q₁ : ZMod n) ^ (2 * a + 1) *
        ((y : ZMod n) * (q₁ : ZMod n) ^ (2 * (b - a - 1) + 1) + (x : ZMod n)) = 0 := by
      calc
        (q₁ : ZMod n) ^ (2 * a + 1) *
            ((y : ZMod n) * (q₁ : ZMod n) ^ (2 * (b - a - 1) + 1) + (x : ZMod n))
            = (x : ZMod n) * (q₁ : ZMod n) ^ (2 * a + 1) +
              (y : ZMod n) * ((q₁ : ZMod n) ^ (2 * a + 1) *
                (q₁ : ZMod n) ^ (2 * (b - a - 1) + 1)) := by ring
        _ = (x : ZMod n) * (q₁ : ZMod n) ^ (2 * a + 1) +
              (y : ZMod n) * (q₁ : ZMod n) ^ (2 * b) := by
            rw [← pow_add, show (2 * a + 1) + (2 * (b - a - 1) + 1) = 2 * b by omega]
        _ = 0 := hsum0
    have hred : (y : ZMod n) * (q₁ : ZMod n) ^ (2 * (b - a - 1) + 1) + (x : ZMod n) = 0 :=
      (hu.pow (2 * a + 1)).mul_right_eq_zero.mp hmul
    exact hreduce y x (b - a - 1) hy1 (hyB.trans hδB) hx1 (hxB.trans hδB) (by omega) hred

/-- **Aly–Klappenecker–Sarvepalli Hermitian dual-containing range (odd `m`)**: over a finite
field `F` of cardinality `q₁ ^ 2`, when `n = Fintype.card F ^ m - 1` (`n ≠ 0`) with `Odd m` and
`2 ≤ δ ≤ q₁ ^ m - 1`, the narrow-sense primitive BCH code `bchCode F n β δ 1` contains its
Hermitian dual. -/
theorem hermitianDual_bchCode_le_of_odd {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {q₁ n m δ : ℕ} (hq : Nat.card F = q₁ ^ 2) [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) (hn : n = Fintype.card F ^ m - 1) (hm_odd : Odd m)
    (_hδ_low : 2 ≤ δ) (hδ_high : δ ≤ q₁ ^ m - 1) :
    Submodule.hermitianDual q₁ hq (bchCode F n β δ 1) ≤ bchCode F n β δ 1 := by
  have hq1_gt : 1 < q₁ := FiniteField.one_lt_of_natCard_eq_sq hq
  have hcardF : Fintype.card F = q₁ ^ 2 := by rw [← Nat.card_eq_fintype_card, hq]
  have hm : 1 ≤ m := pos_of_eq_pow_sub_one hn
  have hδB : δ - 1 ≤ q₁ ^ m - 2 := by omega
  have hB_lt : (q₁ ^ m - 2) * q₁ ^ m + (q₁ ^ m - 2) < n := by
    set B := q₁ ^ m
    set A := q₁ ^ (2 * m)
    have hBB : B * B = A := by dsimp only [B, A]; rw [← pow_add, ← two_mul]
    have h1 : (B - 2) * B = A - 2 * B := by rw [Nat.sub_mul, hBB, two_mul]
    have h2B : 2 ≤ B :=
      lt_of_lt_of_le hq1_gt (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega) hm)
    have h2BA : 2 * B ≤ A := by rw [← hBB]; exact Nat.mul_le_mul_right B h2B
    have hAn : n = A - 1 := by rw [hn, hcardF, ← pow_mul]
    rw [h1, hAn]
    omega
  refine hermitian_aks_core hq hβ hn (fun k hk ↦ ?_) hδB hB_lt
  obtain ⟨t, rfl⟩ := hm_odd
  omega

/-- **Aly–Klappenecker–Sarvepalli Hermitian dual-containing range (even `m`)**: over a finite
field `F` of cardinality `q₁ ^ 2`, when `n = Fintype.card F ^ m - 1` (`n ≠ 0`) with `Even m` and
`2 ≤ δ ≤ q₁ ^ (m + 1) - q₁ ^ 2 + 1`, the narrow-sense primitive BCH code `bchCode F n β δ 1`
contains its Hermitian dual. -/
theorem hermitianDual_bchCode_le_of_even {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {q₁ n m δ : ℕ} (hq : Nat.card F = q₁ ^ 2) [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) (hn : n = Fintype.card F ^ m - 1) (hm_even : Even m)
    (_hδ_low : 2 ≤ δ) (hδ_high : δ ≤ q₁ ^ (m + 1) - q₁ ^ 2 + 1) :
    Submodule.hermitianDual q₁ hq (bchCode F n β δ 1) ≤ bchCode F n β δ 1 := by
  have hq1_gt : 1 < q₁ := FiniteField.one_lt_of_natCard_eq_sq hq
  have hcardF : Fintype.card F = q₁ ^ 2 := by rw [← Nat.card_eq_fintype_card, hq]
  have hm : 1 ≤ m := pos_of_eq_pow_sub_one hn
  obtain ⟨t, rfl⟩ := hm_even
  have ht : 1 ≤ t := by omega
  have hδB : δ - 1 ≤ q₁ ^ (t + t + 1) - q₁ ^ 2 := by omega
  have hB_lt : (q₁ ^ (t + t + 1) - q₁ ^ 2) * q₁ ^ (t + t - 1) +
      (q₁ ^ (t + t + 1) - q₁ ^ 2) < n := by
    set B := q₁ ^ (t + t + 1)
    set C := q₁ ^ 2
    set D := q₁ ^ (t + t - 1)
    set A := q₁ ^ (2 * (t + t))
    have hBD : B * D = A := by dsimp only [B, D, A]; rw [← pow_add]; congr 1; omega
    have hCD : C * D = B := by dsimp only [C, D, B]; rw [← pow_add]; congr 1; omega
    have h1 : (B - C) * D = A - B := by rw [Nat.sub_mul, hBD, hCD]
    have hCB : C ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
    have hBA : B ≤ A := Nat.pow_le_pow_right (by omega) (by omega)
    have h4C : 4 ≤ C := by dsimp only [C]; nlinarith
    have hAn : n = A - 1 := by rw [hn, hcardF, ← pow_mul]
    rw [h1, hAn]
    omega
  refine hermitian_aks_core hq hβ hn (fun k hk ↦ ?_) hδB hB_lt
  omega

end AKSDualContaining

/-! ### 5. Li–Li–Ding–Liu Exact Minimum Distance -/

section LiLiDingLiu

private lemma witness_lldl_mem_bchCode (F : Type*) {E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n)
    {δ : ℕ} (hδ : 1 ≤ δ) {b : ℤ} (hdvd_n : δ ∣ n) (hdvd_b : (δ : ℤ) ∣ b - 1) :
    (fun i : Fin n ↦ if (n / δ) ∣ i.val then (1 : F) else 0) ∈ bchCode F n β δ b := by
  classical
  set q : ℕ := n / δ
  have hn_pos : 0 < n := NeZero.pos n
  have hnq : n = δ * q := (Nat.mul_div_cancel' hdvd_n).symm
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn_pos hdvd_n) hδ
  rw [mem_bchCode_iff_forall_range_aeval_eq_zero F hβ]
  intro k hk
  set r : ℕ := ((b + k : ℤ) : ZMod n).val
  set w : E := β ^ r
  have haeval : aeval w (codewordToPoly
      (fun i : Fin n ↦ if q ∣ i.val then (1 : F) else 0)) =
      ∑ j ∈ Finset.range δ, (w ^ q) ^ j := by
    rw [aeval_codewordToPoly]
    have hfilt : ∑ i : Fin n,
          algebraMap F E (if q ∣ i.val then (1 : F) else 0) * w ^ (i : ℕ) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ q ∣ i.val), w ^ (i : ℕ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hfilt]
    symm
    refine Finset.sum_bij
      (fun j hj ↦ (⟨j * q, by
        have hlt : j < δ := Finset.mem_range.mp hj
        rw [hnq]; exact Nat.mul_lt_mul_of_pos_right hlt hq_pos⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro j _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_left q j⟩
    · intro j₁ _ j₂ _ heq
      exact Nat.eq_of_mul_eq_mul_right hq_pos (congrArg Fin.val heq)
    · intro i hi
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
      have hj_lt : j < δ := by
        have hi_lt : i.val < δ * q := hnq ▸ i.isLt
        rw [hj, mul_comm q j] at hi_lt
        exact Nat.lt_of_mul_lt_mul_right hi_lt
      exact ⟨j, Finset.mem_range.mpr hj_lt, Fin.ext (by dsimp only; rw [hj, mul_comm])⟩
    · intro j _
      dsimp only
      rw [← pow_mul, mul_comm q j]
  rw [haeval]
  set u : E := w ^ q
  have hu_pow : u ^ δ = 1 := by
    change ((β ^ r) ^ q) ^ δ = 1
    rw [← pow_mul, ← pow_mul, mul_comm q δ, ← hnq, mul_comm r n, pow_mul,
      hβ.pow_eq_one, one_pow]
  have hu_ne_one : u ≠ 1 := by
    intro hu1
    change (β ^ r) ^ q = 1 at hu1
    rw [← pow_mul] at hu1
    have hdvd_rq : n ∣ r * q := hβ.dvd_of_pow_eq_one (r * q) hu1
    have hdvd_δr : δ ∣ r := by
      rw [hnq] at hdvd_rq
      exact Nat.dvd_of_mul_dvd_mul_right hq_pos hdvd_rq
    have hcongr : (r : ℤ) ≡ b + k [ZMOD n] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp [r]
    obtain ⟨t, ht⟩ := hcongr.symm.dvd
    have hdvd_bk : (δ : ℤ) ∣ b + k := by
      have h1 : (δ : ℤ) ∣ (r : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_δr
      have h2 : (δ : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_n
      have h3 : (δ : ℤ) ∣ (r : ℤ) - (b + k) := dvd_trans h2 ⟨t, ht⟩
      have h4 : (δ : ℤ) ∣ (r : ℤ) - ((r : ℤ) - (b + k)) := dvd_sub h1 h3
      simpa using h4
    have hdvd_k1 : (δ : ℤ) ∣ (k + 1 : ℕ) := by
      have hsub := dvd_sub hdvd_bk hdvd_b
      simpa only [show b + (k : ℤ) - (b - 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring] using hsub
    have hdvd_k1_nat : δ ∣ k + 1 := Int.natCast_dvd.mp hdvd_k1
    have hk1_le := Nat.le_of_dvd (Nat.succ_pos k) hdvd_k1_nat
    omega
  have hgeom := geom_sum_mul u δ
  rw [hu_pow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hu_ne_one)

private lemma hammingNorm_witness_lldl {F : Type*} [Field F] [DecidableEq F] {n δ : ℕ}
    [NeZero n] (hδ : 1 ≤ δ) (hdvd_n : δ ∣ n) :
    hammingNorm (fun i : Fin n ↦ if (n / δ) ∣ i.val then (1 : F) else 0) = δ := by
  set q : ℕ := n / δ
  have hn_pos : 0 < n := NeZero.pos n
  have hnq : n = δ * q := (Nat.mul_div_cancel' hdvd_n).symm
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hn_pos hdvd_n) hδ
  rw [hammingNorm]
  have hbij : (Finset.univ.filter
      (fun i : Fin n ↦ (if q ∣ i.val then (1 : F) else 0) ≠ 0)).card =
      (Finset.range δ).card := by
    refine Finset.card_bij (fun i _ ↦ i.val / q) ?_ ?_ ?_
    · intro i hi
      have hne : (if q ∣ i.val then (1 : F) else 0) ≠ 0 := (Finset.mem_filter.mp hi).2
      have hdiv : q ∣ i.val := by
        by_contra hndiv
        simp [hndiv] at hne
      have hi_lt : i.val < δ * q := hnq ▸ i.isLt
      exact Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
    · intro i₁ hi₁ i₂ hi₂ heq
      have hne₁ : (if q ∣ i₁.val then (1 : F) else 0) ≠ 0 := (Finset.mem_filter.mp hi₁).2
      have hne₂ : (if q ∣ i₂.val then (1 : F) else 0) ≠ 0 := (Finset.mem_filter.mp hi₂).2
      have hd₁ : q ∣ i₁.val := by by_contra h; simp [h] at hne₁
      have hd₂ : q ∣ i₂.val := by by_contra h; simp [h] at hne₂
      apply Fin.ext
      rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, heq]
    · intro j hj
      have hj_lt : j < δ := Finset.mem_range.mp hj
      refine ⟨⟨j * q, by rw [hnq]; exact Nat.mul_lt_mul_of_pos_right hj_lt hq_pos⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Nat.mul_div_cancel j hq_pos⟩
      simp [dvd_mul_left q j]
  rw [hbij, Finset.card_range]

/-- **Li–Li–Ding–Liu non-triviality**: if `1 ≤ δ`, `δ ∣ n`, and `(δ : ℤ) ∣ b - 1` (`n ≠ 0`),
then `bchCode F n β δ b ≠ ⊥`. -/
theorem bchCode_ne_bot_of_dvd_gcd (F : Type*) {E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {n : ℕ} [NeZero n] {β : E} (hβ : IsPrimitiveRoot β n) {δ : ℕ} (hδ : 1 ≤ δ)
    {b : ℤ} (hdvd_n : δ ∣ n) (hdvd_b : (δ : ℤ) ∣ b - 1) :
    bchCode F n β δ b ≠ ⊥ := by
  classical
  set c : Fin n → F := fun i ↦ if (n / δ) ∣ i.val then 1 else 0
  have hc_mem : c ∈ bchCode F n β δ b := witness_lldl_mem_bchCode F hβ hδ hdvd_n hdvd_b
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hnorm : hammingNorm c = δ := hammingNorm_witness_lldl (F := F) hδ hdvd_n
    rw [hc0, hammingNorm_zero] at hnorm
    omega
  intro hbot
  rw [hbot, Submodule.mem_bot] at hc_mem
  exact hc_ne hc_mem

/-- **Li–Li–Ding–Liu exact minimum distance**: if `1 ≤ δ`, `δ ∣ n`, and `(δ : ℤ) ∣ b - 1`
(`n ≠ 0`), then `(bchCode F n β δ b : Set (Fin n → F)).hammingMinDist = δ`. -/
theorem hammingMinDist_bchCode_eq_of_dvd_gcd (F : Type*) {E : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field E] [Algebra F E] {n : ℕ} [NeZero n] {β : E}
    (hβ : IsPrimitiveRoot β n) {δ : ℕ} (hδ : 1 ≤ δ) {b : ℤ} (hdvd_n : δ ∣ n)
    (hdvd_b : (δ : ℤ) ∣ b - 1) :
    (bchCode F n β δ b : Set (Fin n → F)).hammingMinDist = δ := by
  have hne : bchCode F n β δ b ≠ ⊥ := bchCode_ne_bot_of_dvd_gcd F hβ hδ hdvd_n hdvd_b
  have hlb : δ ≤ (bchCode F n β δ b : Set (Fin n → F)).hammingMinDist :=
    bch_le_hammingMinDist_bchCode F hβ hne
  set c : Fin n → F := fun i ↦ if (n / δ) ∣ i.val then 1 else 0
  have hc_mem : c ∈ bchCode F n β δ b := witness_lldl_mem_bchCode F hβ hδ hdvd_n hdvd_b
  have hnorm : hammingNorm c = δ := hammingNorm_witness_lldl (F := F) hδ hdvd_n
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, hammingNorm_zero] at hnorm
    omega
  have hub : (bchCode F n β δ b : Set (Fin n → F)).hammingMinDist ≤ δ :=
    (Set.hammingMinDist_le_hammingNorm (bchCode F n β δ b).zero_mem hc_mem hc_ne).trans_eq hnorm
  exact le_antisymm hub hlb

end LiLiDingLiu

/-! ### 6. Kai–Zhu Characteristic-`2` Existence Theorem -/

section KaiZhu

private lemma exists_prime_pow_mul_not_dvd {p n : ℕ} (hp : Nat.Prime p) (hn : n ≠ 0) :
    ∃ a m : ℕ, n = p ^ a * m ∧ ¬ p ∣ m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : p ∣ n
    · have hn_div : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
      have hn_div_ne : n / p ≠ 0 := by
        intro h0
        have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hp.pos
        omega
      obtain ⟨a, m, hdiv, hnd⟩ := ih (n / p) hn_div hn_div_ne
      refine ⟨a + 1, m, ?_, hnd⟩
      calc
        n = p * (n / p) := (Nat.mul_div_cancel' hd).symm
        _ = p * (p ^ a * m) := by rw [hdiv]
        _ = p ^ (a + 1) * m := by rw [pow_succ', mul_assoc]
    · exact ⟨0, n, by simp, hd⟩

private lemma rootMultiplicity_pow {F : Type*} [Field F] (x : F) (f : F[X]) (k : ℕ) :
    (f ^ k).rootMultiplicity x = k * f.rootMultiplicity x := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hf : f = 0
    · subst hf
      simp [zero_pow (Nat.succ_ne_zero k)]
    · rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hf) hf), ih,
        add_mul, one_mul]

private lemma rootMultiplicity_one_X_pow_sub_one_eq_one {F : Type*} [Field F] {m : ℕ}
    (hm : (m : F) ≠ 0) :
    (X ^ m - 1 : F[X]).rootMultiplicity 1 = 1 := by
  have hsep : (X ^ m - 1 : F[X]).Separable := X_pow_sub_one_separable_iff.mpr hm
  have hsf : Squarefree (X ^ m - 1 : F[X]) := hsep.squarefree
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (by simp)
  have hXn0 : (X ^ m - 1 : F[X]) ≠ 0 := by
    simpa only [C_1] using (monic_X_pow_sub_C (1 : F) hm0).ne_zero
  have hroot : (X ^ m - 1 : F[X]).IsRoot 1 := by simp [IsRoot.def]
  have hpos : 0 < (X ^ m - 1 : F[X]).rootMultiplicity 1 :=
    (Polynomial.rootMultiplicity_pos hXn0).mpr hroot
  have hle : (X ^ m - 1 : F[X]).rootMultiplicity 1 ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ (X ^ m - 1 : F[X]).rootMultiplicity 1 := by omega
    have hdvd : (X - C 1) ^ 2 ∣ (X ^ m - 1 : F[X]) :=
      (pow_dvd_pow (X - C (1 : F)) h2).trans (Polynomial.pow_rootMultiplicity_dvd _ 1)
    exact Polynomial.not_isUnit_X_sub_C 1 (hsf (X - C 1) (by simpa only [sq] using hdvd))
  omega

private lemma reverse_X_sub_one_pow {F : Type*} [Field F] (k : ℕ) :
    ((X - 1 : F[X]) ^ k).reverse = C ((-1 : F) ^ k) * (X - 1) ^ k := by
  induction k with
  | zero =>
    simpa using Polynomial.reverse_C (1 : F)
  | succ k ih =>
    have hrev1 : (X - 1 : F[X]).reverse = -(X - 1) := by
      simpa only [pow_one] using reverse_X_pow_sub_one (R := F) 1
    rw [pow_succ, reverse_mul_of_domain, ih, hrev1]
    calc
      C ((-1 : F) ^ k) * (X - 1) ^ k * -(X - 1)
          = (C ((-1 : F) ^ k) * C (-1 : F)) * ((X - 1) ^ k * (X - 1)) := by
          rw [C_neg, C_1]; ring
      _ = C ((-1 : F) ^ (k + 1)) * (X - 1) ^ (k + 1) := by
          rw [← C_mul, pow_succ, pow_succ]

private lemma rootMultiplicity_one_reverse_eq {F : Type*} [Field F] {p : F[X]} (hp0 : p ≠ 0)
    (hc0 : p.coeff 0 ≠ 0) :
    p.reverse.rootMultiplicity 1 = p.rootMultiplicity 1 := by
  have hdeg : p.reverse.natDegree = p.natDegree := by
    rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc0),
      Nat.sub_zero]
  have hrev_rev : p.reverse.reverse = p := by
    ext k
    rw [coeff_reverse, coeff_reverse, hdeg, revAt_invol]
  have hrev0 : p.reverse ≠ 0 := reverse_eq_zero.not.mpr hp0
  have hdvd : ∀ (f : F[X]) (k : ℕ), f ≠ 0 → (X - C 1) ^ k ∣ f → (X - C 1) ^ k ∣ f.reverse := by
    intro f k _ ⟨q, hq⟩
    rw [hq, reverse_mul_of_domain]
    have hpow : ((X - C (1 : F)) ^ k).reverse = C ((-1 : F) ^ k) * (X - C 1) ^ k := by
      simpa only [C_1] using reverse_X_sub_one_pow (F := F) k
    rw [hpow]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hle1 : p.rootMultiplicity 1 ≤ p.reverse.rootMultiplicity 1 :=
    (Polynomial.le_rootMultiplicity_iff hrev0).mpr
      (hdvd p (p.rootMultiplicity 1) hp0 (Polynomial.pow_rootMultiplicity_dvd p 1))
  have hle2 : p.reverse.rootMultiplicity 1 ≤ p.rootMultiplicity 1 := by
    have h := (Polynomial.le_rootMultiplicity_iff (by rwa [hrev_rev])).mpr
      (hdvd p.reverse (p.reverse.rootMultiplicity 1) hrev0
        (Polynomial.pow_rootMultiplicity_dvd p.reverse 1))
    rwa [hrev_rev] at h
  exact le_antisymm hle2 hle1

private lemma rootMultiplicity_one_map_eq {F : Type*} [Field F] (θ : F ≃+* F) {p : F[X]}
    (hp0 : p ≠ 0) :
    (p.map θ.toRingHom).rootMultiplicity 1 = p.rootMultiplicity 1 := by
  have hmap0 : p.map θ.toRingHom ≠ 0 := Polynomial.map_ne_zero hp0
  refine le_antisymm ?_ ?_
  · rw [Polynomial.le_rootMultiplicity_iff hp0]
    have hd := Polynomial.map_dvd θ.symm.toRingHom
      (Polynomial.pow_rootMultiplicity_dvd (p.map θ.toRingHom) 1)
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      θ.symm.toRingHom.map_one, Polynomial.map_map, θ.symm_toRingHom_comp_toRingHom,
      Polynomial.map_id] at hd
    exact hd
  · rw [Polynomial.le_rootMultiplicity_iff hmap0]
    have hd := Polynomial.map_dvd θ.toRingHom (Polynomial.pow_rootMultiplicity_dvd p 1)
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      θ.toRingHom.map_one] at hd
    exact hd

private lemma X_pow_sub_one_sq_eq_char_two {F : Type*} [Field F] [CharP F 2] (k : ℕ) :
    (X ^ k - 1 : F[X]) * (X ^ k - 1) = X ^ (2 * k) - 1 := by
  have h2 : (2 : F[X]) = 0 := by rw [← Nat.cast_two, CharP.cast_eq_zero]
  have hsub : (X ^ (2 * k) - 1 : F[X]) = X ^ (2 * k) + 1 := by
    rw [sub_eq_add_neg, add_right_inj]
    have h21 : (2 : F[X]) * 1 = 0 := by rw [h2, zero_mul]
    linear_combination -h21
  calc
    (X ^ k - 1 : F[X]) * (X ^ k - 1)
        = X ^ (2 * k) - 2 * X ^ k + 1 := by rw [two_mul, pow_add]; ring
    _ = X ^ (2 * k) - 1 := by rw [h2, zero_mul, sub_zero, hsub]

private lemma charP_two_of_even_card {F : Type*} [Field F] [Fintype F]
    (heven : Even (Fintype.card F)) : CharP F 2 := by
  obtain ⟨k, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have h2dvd : 2 ∣ ringChar F ^ (k : ℕ) := by
    rw [← hcard]
    exact even_iff_two_dvd.mp heven
  have hp2 : ringChar F = 2 :=
    ((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h2dvd)).resolve_left (by decide) |>.symm
  exact hp2 ▸ ringChar.charP F

/-- **Kai–Zhu nonexistence (Galois self-dual)**: over a finite field of odd cardinality, no
cyclic linear code of length `n ≥ 1` is `σ`-Galois self-dual for any field automorphism
`σ : F ≃+* F`. -/
theorem not_isGaloisSelfDual_cyclicCode_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) (σ : F ≃+* F) {n : ℕ} [NeZero n] (C : LinearCode F (Fin n)) :
    ¬ (IsCyclicCode C ∧ C.IsGaloisSelfDual σ) := by
  rintro ⟨hcyc, hsd⟩
  obtain ⟨g, ⟨hg_mon, hg_dvd, rfl⟩, -⟩ :=
    InformationTheory.existsUnique_monic_dvd_cyclicCodeOfGenPoly hcyc
  set h : F[X] := (X ^ n - 1) / g
  have hgh : g * h = X ^ n - 1 :=
    EuclideanDomain.mul_div_cancel' hg_mon.ne_zero hg_dvd
  have hh_dvd : h ∣ X ^ n - 1 := ⟨g, by rw [← hgh, mul_comm]⟩
  have hh0 : h ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hh_dvd
  have hh_c0 : h.coeff 0 ≠ 0 := by
    simpa only [coeff_zero_eq_eval_zero] using eval_zero_ne_zero_of_dvd_X_pow_sub_one hh_dvd
  have hsd_eq : g = h.galoisReciprocal σ.symm :=
    (InformationTheory.isGaloisSelfDual_cyclicCodeOfGenPoly_iff_eq σ hg_mon hgh).mp hsd
  have hmult_eq : g.rootMultiplicity 1 = h.rootMultiplicity 1 := by
    have hc_ne : (σ.symm (h.coeff 0))⁻¹ ≠ 0 :=
      inv_ne_zero (mt σ.symm.map_eq_zero_iff.mp hh_c0)
    rw [hsd_eq, Polynomial.galoisReciprocal_def, Polynomial.rootMultiplicity_C_mul hc_ne,
      rootMultiplicity_one_reverse_eq (Polynomial.map_ne_zero hh0)
        (by rw [Polynomial.coeff_map]; exact mt σ.symm.map_eq_zero_iff.mp hh_c0),
      rootMultiplicity_one_map_eq σ.symm hh0]
  have hmult_even : Even ((X ^ n - 1 : F[X]).rootMultiplicity 1) := by
    rw [← hgh, Polynomial.rootMultiplicity_mul (mul_ne_zero hg_mon.ne_zero hh0), hmult_eq]
    exact ⟨h.rootMultiplicity 1, rfl⟩
  set p : ℕ := ringChar F
  have hp_prime : Nat.Prime p := CharP.char_is_prime F p
  have hp_ne2 : p ≠ 2 :=
    TauCeti.FiniteField.ringChar_ne_two_of_odd_card (by rwa [Nat.card_eq_fintype_card])
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp_ne2
  obtain ⟨a, m, hn_eq, hndvd⟩ := exists_prime_pow_mul_not_dvd hp_prime (NeZero.ne n)
  have hm_ne : (m : F) ≠ 0 := mt (CharP.cast_eq_zero_iff F p m).mp hndvd
  have : Fact p.Prime := ⟨hp_prime⟩
  have hpow_fac : (X ^ n - 1 : F[X]) = (X ^ m - 1) ^ p ^ a := by
    rw [hn_eq, mul_comm (p ^ a) m, pow_mul, sub_pow_char_pow (X ^ m : F[X]) 1 a (p := p),
      one_pow]
  have hmult_odd : Odd ((X ^ n - 1 : F[X]).rootMultiplicity 1) := by
    rw [hpow_fac, rootMultiplicity_pow, rootMultiplicity_one_X_pow_sub_one_eq_one hm_ne, mul_one]
    exact hp_odd.pow
  exact (Nat.not_odd_iff_even.mpr hmult_even) hmult_odd

/-- **Kai–Zhu nonexistence (Euclidean)**: over a finite field of odd cardinality, no cyclic linear
code of length `n ≥ 1` is Euclidean self-dual. -/
theorem not_isSelfDual_cyclicCode_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {n : ℕ} [NeZero n] (C : LinearCode F (Fin n)) :
    ¬ (IsCyclicCode C ∧ C.IsSelfDual) := by
  rw [← Submodule.isGaloisSelfDual_refl_iff]
  exact not_isGaloisSelfDual_cyclicCode_of_odd_card hodd (RingEquiv.refl F) C

/-- **Kai–Zhu nonexistence (Hermitian)**: over a finite field of odd cardinality `q₁ ^ 2`, no
cyclic linear code of length `n ≥ 1` is Hermitian self-dual. -/
theorem not_isHermitianSelfDual_cyclicCode_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {n : ℕ} [NeZero n]
    (C : LinearCode F (Fin n)) :
    ¬ (IsCyclicCode C ∧ C.IsHermitianSelfDual q₁ hq) := by
  have hiff : C.IsHermitianSelfDual q₁ hq ↔
      C.IsGaloisSelfDual (FiniteField.qFrobeniusEquiv F q₁ hq) := by
    rw [Submodule.isHermitianSelfDual_def, Submodule.hermitianDual_def,
      Submodule.isGaloisSelfDual_def]
  rw [hiff]
  exact not_isGaloisSelfDual_cyclicCode_of_odd_card hodd
    (FiniteField.qFrobeniusEquiv F q₁ hq) C

/-- **Characteristic-`2` construction of self-dual cyclic codes**: over any field of
characteristic `2`, for every `k ≥ 1`, `X ^ k - 1` generates a cyclic Euclidean self-dual code
of length `2 * k`. -/
theorem isSelfDual_cyclicCodeOfGenPoly_X_pow_sub_one_of_even {F : Type*} [Field F] [CharP F 2]
    {k : ℕ} (hk : 1 ≤ k) :
    have : NeZero (2 * k) := ⟨by omega⟩
    IsCyclicCode (cyclicCodeOfGenPoly (2 * k) (X ^ k - 1 : F[X])) ∧
      (cyclicCodeOfGenPoly (2 * k) (X ^ k - 1 : F[X])).IsSelfDual := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero (2 * k) := ⟨by omega⟩
  have hmul : (X ^ k - 1 : F[X]) * (X ^ k - 1) = X ^ (2 * k) - 1 :=
    X_pow_sub_one_sq_eq_char_two k
  have hg_dvd : (X ^ k - 1 : F[X]) ∣ X ^ (2 * k) - 1 := ⟨X ^ k - 1, hmul.symm⟩
  have hg_mon : (X ^ k - 1 : F[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : F) (by omega)
  refine ⟨isCyclicCode_cyclicCodeOfGenPoly hg_dvd, ?_⟩
  rw [← Submodule.isGaloisSelfDual_refl_iff,
    InformationTheory.isGaloisSelfDual_cyclicCodeOfGenPoly_iff_eq (RingEquiv.refl F) hg_mon hmul,
    Polynomial.galoisReciprocal_X_pow_sub_one]

/-- **Characteristic-`2` construction of Hermitian self-dual cyclic codes**: over any finite field
of characteristic `2` and cardinality `q₁ ^ 2`, for every `k ≥ 1`, `X ^ k - 1` generates a cyclic
Hermitian self-dual code of length `2 * k`. -/
theorem isHermitianSelfDual_cyclicCodeOfGenPoly_X_pow_sub_one_of_even {F : Type*} [Field F]
    [Finite F] [CharP F 2] {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) {k : ℕ} (hk : 1 ≤ k) :
    have : NeZero (2 * k) := ⟨by omega⟩
    IsCyclicCode (cyclicCodeOfGenPoly (2 * k) (X ^ k - 1 : F[X])) ∧
      (cyclicCodeOfGenPoly (2 * k) (X ^ k - 1 : F[X])).IsHermitianSelfDual q₁ hq := by
  have : NeZero k := ⟨by omega⟩
  have : NeZero (2 * k) := ⟨by omega⟩
  have hmul : (X ^ k - 1 : F[X]) * (X ^ k - 1) = X ^ (2 * k) - 1 :=
    X_pow_sub_one_sq_eq_char_two k
  have hg_dvd : (X ^ k - 1 : F[X]) ∣ X ^ (2 * k) - 1 := ⟨X ^ k - 1, hmul.symm⟩
  have hg_mon : (X ^ k - 1 : F[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : F) (by omega)
  refine ⟨isCyclicCode_cyclicCodeOfGenPoly hg_dvd, ?_⟩
  rw [Submodule.isHermitianSelfDual_def, Submodule.hermitianDual_def,
    ← Submodule.isGaloisSelfDual_def,
    InformationTheory.isGaloisSelfDual_cyclicCodeOfGenPoly_iff_eq
      (FiniteField.qFrobeniusEquiv F q₁ hq) hg_mon hmul,
    Polynomial.galoisReciprocal_X_pow_sub_one]

/-- **Kai–Zhu characterization theorem**: a finite field `F` admits a nontrivial-length Euclidean
self-dual cyclic code if and only if `Even (Fintype.card F)`. -/
theorem exists_isCyclicCode_isSelfDual_iff_even_card (F : Type*) [Field F] [Fintype F] :
    Even (Fintype.card F) ↔
      ∃ (n : ℕ) (_ : NeZero n) (C : LinearCode F (Fin n)), IsCyclicCode C ∧ C.IsSelfDual := by
  constructor
  · intro heven
    have : CharP F 2 := charP_two_of_even_card heven
    have : NeZero (2 * 1) := ⟨by decide⟩
    exact ⟨2 * 1, inferInstance, cyclicCodeOfGenPoly (2 * 1) (X ^ 1 - 1 : F[X]),
      isSelfDual_cyclicCodeOfGenPoly_X_pow_sub_one_of_even (F := F) (k := 1) le_rfl⟩
  · rintro ⟨n, _, C, hcyc, hsd⟩
    rw [← Nat.not_odd_iff_even]
    intro hodd
    exact not_isSelfDual_cyclicCode_of_odd_card hodd C ⟨hcyc, hsd⟩

/-- **Kai–Zhu Hermitian characterization theorem**: over a finite field `F` of cardinality
`q₁ ^ 2`, a nontrivial-length Hermitian self-dual cyclic code exists if and only if
`Even (Fintype.card F)`. -/
theorem exists_isCyclicCode_isHermitianSelfDual_iff_even_card (F : Type*) [Field F] [Fintype F]
    {q₁ : ℕ} (hq : Nat.card F = q₁ ^ 2) :
    Even (Fintype.card F) ↔
      ∃ (n : ℕ) (_ : NeZero n) (C : LinearCode F (Fin n)),
        IsCyclicCode C ∧ C.IsHermitianSelfDual q₁ hq := by
  constructor
  · intro heven
    have : CharP F 2 := charP_two_of_even_card heven
    have : NeZero (2 * 1) := ⟨by decide⟩
    exact ⟨2 * 1, inferInstance, cyclicCodeOfGenPoly (2 * 1) (X ^ 1 - 1 : F[X]),
      isHermitianSelfDual_cyclicCodeOfGenPoly_X_pow_sub_one_of_even (F := F) hq (k := 1) le_rfl⟩
  · rintro ⟨n, _, C, hcyc, hsd⟩
    rw [← Nat.not_odd_iff_even]
    intro hodd
    exact not_isHermitianSelfDual_cyclicCode_of_odd_card hodd hq C ⟨hcyc, hsd⟩

end KaiZhu

/-! ### 7. Concrete Positive and Negative Witnesses -/

section ConcreteWitnesses

private local instance instFactPrimeTwoBCHDual : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private local instance instFactPrimeThreeBCHDual : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Positive AKS witness at the odd-exponent boundary: over `ZMod 2` at `m = 3, n = 7, δ = 3`
(`3 = 2 ^ 2 - 2 + 1`), `bchCode (ZMod 2) 7 β 3 1` is nonzero, proper, and Euclidean
dual-containing. -/
theorem bchCode_seven_three_euclideanDual_le {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {β : E} (hβ : IsPrimitiveRoot β 7) :
    Submodule.euclideanDual (bchCode (ZMod 2) 7 β 3 1) ≤ bchCode (ZMod 2) 7 β 3 1 ∧
      bchCode (ZMod 2) 7 β 3 1 ≠ ⊥ ∧ bchCode (ZMod 2) 7 β 3 1 ≠ ⊤ := by
  have hle : Submodule.euclideanDual (bchCode (ZMod 2) 7 β 3 1) ≤ bchCode (ZMod 2) 7 β 3 1 :=
    euclideanDual_bchCode_le_of_odd hβ (m := 3) (by rw [ZMod.card]; decide) ⟨1, rfl⟩
      (by decide) (by rw [ZMod.card]; decide)
  exact ⟨hle, bchCode_ne_bot_of_euclideanDual_le hle,
    bchCode_ne_top_of_two_le (ZMod 2) hβ (by decide) 1⟩

/-- Positive Li–Li–Ding–Liu witness: `bchCode (ZMod 2) 7 β 7 1` has exact minimum Hamming
distance `7`. -/
theorem hammingMinDist_bchCode_seven_seven_one {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {β : E} (hβ : IsPrimitiveRoot β 7) :
    bchCode (ZMod 2) 7 β 7 1 ≠ ⊥ ∧
      (bchCode (ZMod 2) 7 β 7 1 : Set (Fin 7 → ZMod 2)).hammingMinDist = 7 :=
  ⟨bchCode_ne_bot_of_dvd_gcd (ZMod 2) hβ (by decide) (dvd_refl 7) (by simp),
    hammingMinDist_bchCode_eq_of_dvd_gcd (ZMod 2) hβ (by decide) (dvd_refl 7) (by simp)⟩

/-- Positive Kai–Zhu Euclidean witness: over `ZMod 2`, `X ^ 2 - 1` generates a Euclidean self-dual
cyclic code of length `4`. -/
theorem isSelfDual_cyclicCode_four_zmod_two :
    IsCyclicCode (cyclicCodeOfGenPoly 4 (X ^ 2 - 1 : (ZMod 2)[X])) ∧
      (cyclicCodeOfGenPoly 4 (X ^ 2 - 1 : (ZMod 2)[X])).IsSelfDual :=
  isSelfDual_cyclicCodeOfGenPoly_X_pow_sub_one_of_even (F := ZMod 2) (k := 2) (by decide)

/-- Positive Kai–Zhu Hermitian witness: over `GaloisField 2 2`, `X ^ 2 - 1` generates a Hermitian
self-dual cyclic code of length `4`. -/
theorem isHermitianSelfDual_cyclicCode_four_galoisField_two_two :
    ∃ hq : Nat.card (GaloisField 2 2) = 2 ^ 2,
      IsCyclicCode (cyclicCodeOfGenPoly 4 (X ^ 2 - 1 : (GaloisField 2 2)[X])) ∧
        (cyclicCodeOfGenPoly 4 (X ^ 2 - 1 : (GaloisField 2 2)[X])).IsHermitianSelfDual 2 hq := by
  have hq : Nat.card (GaloisField 2 2) = 2 ^ 2 := GaloisField.card 2 2 (by decide)
  exact ⟨hq, isHermitianSelfDual_cyclicCodeOfGenPoly_X_pow_sub_one_of_even
    (F := GaloisField 2 2) hq (k := 2) (by decide)⟩

/-- Negative Kai–Zhu witness: over `ZMod 3`, no cyclic linear code of length `n ≥ 1` is Euclidean
self-dual. -/
theorem not_isSelfDual_cyclicCode_zmod_three {n : ℕ} [NeZero n]
    (C : LinearCode (ZMod 3) (Fin n)) :
    ¬ (IsCyclicCode C ∧ C.IsSelfDual) :=
  not_isSelfDual_cyclicCode_of_odd_card (by rw [ZMod.card]; exact ⟨1, rfl⟩) C

end ConcreteWitnesses

end Coding
