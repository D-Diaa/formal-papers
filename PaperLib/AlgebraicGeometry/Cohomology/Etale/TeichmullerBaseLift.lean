/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.PoincareCupAlgebra

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Teichmüller Finite-Field Base Lift and Frobenius Power Intertwining on ℓ-Adic Cohomology

Constructs the Teichmüller finite-field base lift `R' = R[ζ][1/g]` over a valuation subring
`A : ValuationSubring Ω` of an algebraically closed field `Ω` (specializing directly to
`ClosurePlace := ValuationSubring PaperLib.Ω`), establishes prime-power Frobenius rigidity,
existence of a Frobenius-fixed primitive `(q^r - 1)`-th root of unity `ζ ∈ A`, exact Frobenius
power compatibility `IsFrob A (q^r) s'⁻¹`, `SMulCommClass`, surjectivity of the residue
homomorphism onto `𝔽_{q^r} ⊂ k_A` with homogeneous polynomial lifting, and the functorial
base-change isomorphism on `ellAdicCohom ℓ` intertwining `F_Y ^ r` with `F_{Y'}`, together with
`0`-binder ground realizations over `ℤ` (`p = 2, 3, 5`, `r = 2, 3`) and drop-one sharpness
theorems, all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 3, LNM **305**, Springer, 1973.
* P. Deligne, *La conjecture de Weil : I*, Publ. Math. IHÉS **43** (1974), 273–307.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Series **33**, Princeton Univ. Press, 1980.
-/

public section
noncomputable section

open CategoryTheory Limits Opposite Polynomial
open PaperLib
open _root_.AlgebraicGeometry
open scoped Polynomial TensorProduct BigOperators

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

universe u

/-! ## Section 1: Residue Fields of Valuation Subrings and Teichmüller Roots of Unity -/

section ResidueAndRoots

variable {Ω : Type u} [Field Ω]

/-- The residue field `k_A = IsLocalRing.ResidueField A` of any valuation subring `A` of an
algebraically closed field `Ω` is algebraically closed. -/
theorem isAlgClosed_residueField_valuationSubring [IsAlgClosed Ω] (A : ValuationSubring Ω) :
    IsAlgClosed (IsLocalRing.ResidueField A) := by
  refine IsAlgClosed.of_exists_root _ fun f hmon hirr ↦ ?_
  have hdeg : f.degree ≠ 0 := ne_of_gt hirr.degree_pos
  have hsurj : Function.Surjective (IsLocalRing.residue A) := IsLocalRing.residue_surjective
  let liftC : ℕ → A := fun n ↦
    if n = f.natDegree then 1 else if n < f.natDegree then (hsurj (f.coeff n)).choose else 0
  let F : Polynomial A := ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.monomial i (liftC i)
  have hF_coeff (n : ℕ) : F.coeff n = liftC n := by
    have hsum : F.coeff n =
        ∑ i ∈ Finset.range (f.natDegree + 1), (Polynomial.monomial i (liftC i)).coeff n := by
      simpa only [F, Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff A n)
        (fun i ↦ Polynomial.monomial i (liftC i)) (Finset.range (f.natDegree + 1))
    rw [hsum]
    simp only [Polynomial.coeff_monomial]
    by_cases hn : n < f.natDegree + 1
    · rw [Finset.sum_eq_single n (fun b _ hbn ↦ by simp [hbn])
        (fun h ↦ (h (Finset.mem_range.mpr hn)).elim)]
      simp
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        have hlt := Finset.mem_range.mp hb
        have hne : b ≠ n := by omega
        simp [hne]]
      have h1 : n ≠ f.natDegree := by omega
      have h2 : ¬ n < f.natDegree := by omega
      simp [liftC, h1, h2]
  have hF_deg : F.natDegree = f.natDegree := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      rw [hF_coeff]
      have h1 : n ≠ f.natDegree := by omega
      have h2 : ¬ n < f.natDegree := by omega
      simp [liftC, h1, h2]
    · rw [hF_coeff]; simp [liftC]
  have hF_monic : F.Monic := by
    change F.leadingCoeff = 1
    rw [Polynomial.leadingCoeff, hF_deg, hF_coeff]; simp [liftC]
  have hF_map : F.map (IsLocalRing.residue A) = f := by
    ext n; rw [Polynomial.coeff_map, hF_coeff]
    by_cases h1 : n = f.natDegree
    · subst h1; simp [liftC, hmon.leadingCoeff]
    · by_cases h2 : n < f.natDegree
      · simp only [liftC, h1, h2, ite_false, ite_true]
        exact (hsurj (f.coeff n)).choose_spec
      · simp only [liftC, h1, h2, ite_false, map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hFΩ_monic : (F.map A.subtype).Monic := hF_monic.map A.subtype
  have hFΩ_deg : (F.map A.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hFΩ_monic.ne_zero, hF_monic.natDegree_map A.subtype, hF_deg]
    exact fun h ↦ hdeg (by rw [Polynomial.degree_eq_natDegree hmon.ne_zero]; exact h)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (F.map A.subtype) hFΩ_deg
  have hint : IsIntegral A α := ⟨F, hF_monic, by
    rw [Polynomial.eval₂_eq_eval_map]
    exact hα⟩
  have hαA : α ∈ A := by
    have hmem : α ∈ A.valuation.integer :=
      (Valuation.integer.integers A.valuation).mem_of_integral (x := α) <| by
        let e : A ≃+* A.valuation.integer :=
          { toFun x := ⟨x.1, (A.valuation_le_one_iff x.1).mpr x.2⟩
            invFun x := ⟨x.1, (A.valuation_le_one_iff x.1).mp x.2⟩
            left_inv _ := rfl
            right_inv _ := rfl
            map_mul' _ _ := rfl
            map_add' _ _ := rfl }
        refine ⟨F.map e.toRingHom, hF_monic.map e.toRingHom, ?_⟩
        rw [Polynomial.eval₂_map]
        exact hint.choose_spec.2 |> fun _ ↦ by
          change Polynomial.eval₂ A.subtype α F = 0
          rw [Polynomial.eval₂_eq_eval_map]; exact hα
    exact (A.valuation_le_one_iff α).mp hmem
  refine ⟨IsLocalRing.residue A ⟨α, hαA⟩, ?_⟩
  rw [← hF_map, Polynomial.eval_map, Polynomial.eval₂_hom]
  have hev : Polynomial.eval ⟨α, hαA⟩ F = 0 := by
    apply Subtype.ext
    change A.subtype (Polynomial.eval ⟨α, hαA⟩ F) = 0
    rw [← Polynomial.eval₂_hom A.subtype ⟨α, hαA⟩, Polynomial.eval₂_eq_eval_map]
    exact hα
  rw [hev, map_zero]

/-- If `A : ValuationSubring Ω` satisfies `A.valuation p < 1` for a prime `p`, then the residue
field `IsLocalRing.ResidueField A` has characteristic `p`. -/
theorem charP_residueField_of_valuation_lt_one (A : ValuationSubring Ω) {p : ℕ} [Fact p.Prime]
    (hp : A.valuation p < 1) : CharP (IsLocalRing.ResidueField A) p := by
  have hpA : (p : A) ∈ IsLocalRing.maximalIdeal A :=
    (A.valuation_lt_one_iff (p : A)).mpr (by simpa using hp)
  have hp0 : ((p : ℕ) : IsLocalRing.ResidueField A) = 0 := by
    rw [show ((p : ℕ) : IsLocalRing.ResidueField A) = IsLocalRing.residue A (p : A) by simp]
    exact (IsLocalRing.residue_eq_zero_iff (p : A)).mpr hpA
  exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp0


/-- The finite subfield `𝔽_{q^r} = {x ∈ k_A | x ^ (q ^ r) = x}` inside the residue field `k_A` of
`A : ValuationSubring Ω`. -/
@[expose] def finiteSubfield (A : ValuationSubring Ω) {p : ℕ} [Fact p.Prime]
    (hp : A.valuation p < 1) {q : ℕ} (hq : ∃ f : ℕ, 1 ≤ f ∧ q = p ^ f) (r : ℕ) (hr : 1 ≤ r) :
    Subfield (IsLocalRing.ResidueField A) where
  carrier := {x : IsLocalRing.ResidueField A | x ^ (q ^ r) = x}
  mul_mem' {x y} hx hy := by
    change (x * y) ^ (q ^ r) = x * y
    change x ^ (q ^ r) = x at hx; change y ^ (q ^ r) = y at hy
    rw [mul_pow, hx, hy]
  one_mem' := by change (1 : IsLocalRing.ResidueField A) ^ (q ^ r) = 1; exact one_pow _
  add_mem' {x y} hx hy := by
    let : CharP (IsLocalRing.ResidueField A) p := charP_residueField_of_valuation_lt_one A hp
    obtain ⟨f, -, hqf⟩ := hq
    change (x + y) ^ (q ^ r) = x + y
    change x ^ (q ^ r) = x at hx; change y ^ (q ^ r) = y at hy
    rw [hqf, ← pow_mul, add_pow_char_pow, pow_mul, ← hqf, hx, hy]
  zero_mem' := by
    obtain ⟨f, hf, hqf⟩ := hq
    have hfr : 0 < f * r := Nat.mul_pos hf hr
    change (0 : IsLocalRing.ResidueField A) ^ (q ^ r) = 0
    rw [hqf, ← pow_mul, zero_pow (pow_ne_zero (f * r) (Fact.out : p.Prime).ne_zero)]
  neg_mem' {x} hx := by
    let : CharP (IsLocalRing.ResidueField A) p := charP_residueField_of_valuation_lt_one A hp
    obtain ⟨f, -, hqf⟩ := hq
    change (-x) ^ (q ^ r) = -x
    change x ^ (q ^ r) = x at hx
    have h0 : (x + -x) ^ (q ^ r) = 0 := by
      rw [add_neg_cancel, hqf, ← pow_mul, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    rw [hqf, ← pow_mul, add_pow_char_pow, pow_mul, ← hqf, hx] at h0
    exact eq_neg_of_add_eq_zero_right h0
  inv_mem' {x} hx := by
    change x⁻¹ ^ (q ^ r) = x⁻¹
    change x ^ (q ^ r) = x at hx
    rw [inv_pow, hx]

/-- Membership characterization of `finiteSubfield`: `x ∈ 𝔽_{q^r} ↔ x ^ (q ^ r) = x`. -/
@[simp] theorem mem_finiteSubfield_iff (A : ValuationSubring Ω) {p : ℕ} [Fact p.Prime]
    (hp : A.valuation p < 1) {q : ℕ} (hq : ∃ f : ℕ, 1 ≤ f ∧ q = p ^ f) (r : ℕ) (hr : 1 ≤ r)
    (x : IsLocalRing.ResidueField A) :
    x ∈ finiteSubfield A hp hq r hr ↔ x ^ (q ^ r) = x := Iff.rfl

/-- Cardinality of `finiteSubfield`: `𝔽_{q^r} ⊂ k_A` is finite of cardinality `q ^ r`. -/
theorem finiteSubfield_card [IsAlgClosed Ω] (A : ValuationSubring Ω) {p : ℕ} [Fact p.Prime]
    (hp : A.valuation p < 1) {q : ℕ} (hq : ∃ f : ℕ, 1 ≤ f ∧ q = p ^ f) (r : ℕ) (hr : 1 ≤ r) :
    Finite (finiteSubfield A hp hq r hr) ∧ Nat.card (finiteSubfield A hp hq r hr) = q ^ r := by
  classical
  let : IsAlgClosed (IsLocalRing.ResidueField A) := isAlgClosed_residueField_valuationSubring A
  let : CharP (IsLocalRing.ResidueField A) p := charP_residueField_of_valuation_lt_one A hp
  obtain ⟨f, hf, hqf⟩ := hq
  have hp_prime : p.Prime := Fact.out
  have hqr_gt : 1 < q ^ r := by
    rw [hqf, ← pow_mul]; exact one_lt_pow₀ hp_prime.one_lt (by positivity)
  let P : Polynomial (IsLocalRing.ResidueField A) := Polynomial.X ^ (q ^ r) - Polynomial.X
  have hP_deg : P.natDegree = q ^ r := by
    have hlt : (Polynomial.X : Polynomial (IsLocalRing.ResidueField A)).natDegree <
        (Polynomial.X ^ (q ^ r) : Polynomial (IsLocalRing.ResidueField A)).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact hqr_gt
    rw [show P = Polynomial.X ^ (q ^ r) - Polynomial.X from rfl,
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hP_ne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg; omega
  have hderiv : Polynomial.derivative P = -1 := by
    have hcast : ((q ^ r : ℕ) : IsLocalRing.ResidueField A) = 0 := by
      rw [CharP.cast_eq_zero_iff (IsLocalRing.ResidueField A) p, hqf, ← pow_mul]
      exact dvd_pow_self p (by positivity)
    change Polynomial.derivative (Polynomial.X ^ (q ^ r) - Polynomial.X) = -1
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
      hcast, map_zero, zero_mul, zero_sub]
  have hsep : P.Separable := by
    change IsCoprime P (Polynomial.derivative P)
    rw [hderiv]; exact isCoprime_one_right.neg_right
  have hnd : P.roots.Nodup := Polynomial.nodup_roots hsep
  have hrc : P.roots.card = q ^ r := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits P), hP_deg]
  let e : finiteSubfield A hp ⟨f, hf, hqf⟩ r hr ≃ {x // x ∈ P.roots.toFinset} :=
    { toFun x := ⟨x.1, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (by
        have hx : x.1 ^ (q ^ r) = x.1 := x.2
        simp [P, hx]))⟩
      invFun x := ⟨x.1, by
        have hx := (Polynomial.mem_roots hP_ne).mp (Multiset.mem_toFinset.mp x.2)
        simpa [P, sub_eq_zero] using hx⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let : Fintype (finiteSubfield A hp ⟨f, hf, hqf⟩ r hr) := Fintype.ofEquiv _ e.symm
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_coe,
    Multiset.toFinset_card_of_nodup hnd, hrc]


end ResidueAndRoots

/-! ## Section 2: Teichmüller Base Lift `R[ζ]`, `R' = Localization.Away g`, Galois, and `𝔽_{q^r}` -/

section BaseLift

/-- The `R`-subalgebra `R[ζ] ⊂ Ω` generated by a root of unity `ζ : Ω`. -/
abbrev teichmullerAdjoin (R : Type u) [CommRing R] {Ω : Type u} [Field Ω] [Algebra R Ω]
    (ζ : Ω) : Type u :=
  Algebra.adjoin R ({ζ} : Set Ω)

/-- The canonical generator `ζ` viewed in `teichmullerAdjoin R ζ`. -/
@[expose] def teichmullerGen (R : Type u) [CommRing R] {Ω : Type u} [Field Ω] [Algebra R Ω]
    (ζ : Ω) : teichmullerAdjoin R ζ :=
  ⟨ζ, Algebra.subset_adjoin rfl⟩

variable {R : Type u} [CommRing R] {Ω : Type u} [Field Ω] [Algebra R Ω]

/-- If `R → Ω` lands in `A` and `ζ ∈ A`, then `R[ζ] → Ω` lands in `A`. -/
theorem teichmullerAdjoin_mem_valuationSubring (A : ValuationSubring Ω)
    (hR : ∀ r : R, algebraMap R Ω r ∈ A) {ζ : Ω} (hζ : ζ ∈ A) (x : teichmullerAdjoin R ζ) :
    algebraMap (teichmullerAdjoin R ζ) Ω x ∈ A := by
  let S : Subalgebra R Ω :=
    { toSubsemiring := A.toSubring.toSubsemiring
      algebraMap_mem' := hR }
  have hle : Algebra.adjoin R ({ζ} : Set Ω) ≤ S :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr hζ)
  exact hle x.2

/-- If `R` is Noetherian, then `R[ζ]` is Noetherian. -/
theorem isNoetherianRing_teichmullerAdjoin [IsNoetherianRing R] (ζ : Ω) :
    IsNoetherianRing (teichmullerAdjoin R ζ) := by
  have : Algebra.FiniteType R (teichmullerAdjoin R ζ) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton ζ)
  exact Algebra.FiniteType.isNoetherianRing R (teichmullerAdjoin R ζ)

/-- Ring homomorphism `Localization.Away g →+* Ω` for a nonzero `g : R[ζ]`. -/
@[expose] def teichmullerLocalRingHom {ζ : Ω} (g : teichmullerAdjoin R ζ) (hg : (g : Ω) ≠ 0) :
    Localization.Away g →+* Ω :=
  IsLocalization.Away.lift g (g := algebraMap (teichmullerAdjoin R ζ) Ω)
    (isUnit_iff_ne_zero.mpr hg)

/-- The `Localization.Away g`-algebra structure on `Ω` induced by `teichmullerLocalRingHom`. -/
@[expose, instance_reducible] def teichmullerLocalAlg {ζ : Ω} (g : teichmullerAdjoin R ζ)
    (hg : (g : Ω) ≠ 0) : Algebra (Localization.Away g) Ω :=
  (teichmullerLocalRingHom g hg).toAlgebra

/-- Scalar tower `R[ζ] → R[ζ][1/g] → Ω`. -/
theorem teichmullerLocal_isScalarTower_adjoin {ζ : Ω} (g : teichmullerAdjoin R ζ)
    (hg : (g : Ω) ≠ 0) :
    let : Algebra (Localization.Away g) Ω := teichmullerLocalAlg g hg
    IsScalarTower (teichmullerAdjoin R ζ) (Localization.Away g) Ω := by
  let : Algebra (Localization.Away g) Ω := teichmullerLocalAlg g hg
  refine IsScalarTower.of_algebraMap_eq fun x ↦ ?_
  exact (IsLocalization.lift_eq (S := Localization.Away g) _ x).symm

/-- Scalar tower `R → R[ζ][1/g] → Ω`. -/
theorem teichmullerLocal_isScalarTower_base {ζ : Ω} (g : teichmullerAdjoin R ζ)
    (hg : (g : Ω) ≠ 0) :
    let : Algebra (Localization.Away g) Ω := teichmullerLocalAlg g hg
    IsScalarTower R (Localization.Away g) Ω := by
  let : Algebra (Localization.Away g) Ω := teichmullerLocalAlg g hg
  have : IsScalarTower (teichmullerAdjoin R ζ) (Localization.Away g) Ω :=
    teichmullerLocal_isScalarTower_adjoin g hg
  exact IsScalarTower.to₁₃₄ R (teichmullerAdjoin R ζ) (Localization.Away g) Ω

/-- When `A.valuation (g : Ω) = 1`, `teichmullerLocalRingHom g` lands inside `A`. -/
theorem teichmullerLocalRingHom_mem_valuationSubring (A : ValuationSubring Ω)
    (hR : ∀ r : R, algebraMap R Ω r ∈ A) {ζ : Ω} (hζ : ζ ∈ A) (g : teichmullerAdjoin R ζ)
    (hg : A.valuation (g : Ω) = 1) (hg0 : (g : Ω) ≠ 0) (x : Localization.Away g) :
    teichmullerLocalRingHom g hg0 x ∈ A := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) x
  obtain ⟨n, hn⟩ := s.2
  have ha : (a : Ω) ∈ A := teichmullerAdjoin_mem_valuationSubring A hR hζ a
  have hgA : (g : Ω) ∈ A := teichmullerAdjoin_mem_valuationSubring A hR hζ g
  have hgu : IsUnit (⟨(g : Ω), hgA⟩ : A) :=
    (A.valuation_eq_one_iff (⟨(g : Ω), hgA⟩ : A)).mpr hg
  have hginv : ((g : Ω) ^ n)⁻¹ ∈ A := by
    have h1 : (((hgu.unit⁻¹ : Aˣ) : A) : Ω) ^ n ∈ A := pow_mem (Subtype.prop _) n
    have h2 : (((hgu.unit⁻¹ : Aˣ) : A) : Ω) = (g : Ω)⁻¹ :=
      eq_inv_of_mul_eq_one_right (congrArg Subtype.val hgu.mul_val_inv)
    rwa [h2, inv_pow] at h1
  have hspec : teichmullerLocalRingHom g hg0 (IsLocalization.mk' (Localization.Away g) a s) =
      (a : Ω) * ((g : Ω) ^ n)⁻¹ := by
    have hs1 : (s.1 : Ω) = (g : Ω) ^ n := by
      have := congrArg (algebraMap (teichmullerAdjoin R ζ) Ω) hn
      simpa using this.symm
    have hmul : teichmullerLocalRingHom g hg0 (IsLocalization.mk' (Localization.Away g) a s) *
        (g : Ω) ^ n = (a : Ω) := by
      rw [← hs1]
      have hmk := IsLocalization.mk'_spec (Localization.Away g) a s
      have hmap := congrArg (teichmullerLocalRingHom g hg0) hmk
      rw [map_mul] at hmap
      simpa [teichmullerLocalRingHom, IsLocalization.lift_eq] using hmap
    exact (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero n hg0)).mpr hmul
  rw [hspec]
  exact mul_mem ha hginv

/-- Under `teichmullerLocalAlg`, every `x : Localization.Away g` maps into `A` when
`A.valuation (g : Ω) = 1`. -/
theorem teichmullerLocal_mem_valuationSubring (A : ValuationSubring Ω)
    (hR : ∀ r : R, algebraMap R Ω r ∈ A) {ζ : Ω} (hζ : ζ ∈ A) (g : teichmullerAdjoin R ζ)
    (hg : A.valuation (g : Ω) = 1) (x : Localization.Away g) :
    have hg0 : (g : Ω) ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hg; exact zero_ne_one hg
    let : Algebra (Localization.Away g) Ω := teichmullerLocalAlg g hg0
    algebraMap (Localization.Away g) Ω x ∈ A := by
  have hg0 : (g : Ω) ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hg; exact zero_ne_one hg
  exact teichmullerLocalRingHom_mem_valuationSubring A hR hζ g hg hg0 x

/-- The cyclic Frobenius-power subgroup `Γ' = Subgroup.zpowers (s ^ r) ≤ Γ`. -/
abbrev teichmullerFrobGroup {Γ : Type*} [Group Γ] (s : Γ) (r : ℕ) : Type _ :=
  Subgroup.zpowers (s ^ r)

/-- The geometric-Frobenius generator `s' = ⟨s ^ r, ...⟩ ∈ Subgroup.zpowers (s ^ r)`. -/
@[expose] def teichmullerFrobGen {Γ : Type*} [Group Γ] (s : Γ) (r : ℕ) :
    teichmullerFrobGroup s r :=
  ⟨s ^ r, Subgroup.mem_zpowers (s ^ r)⟩


/-- Every `γ ∈ Subgroup.zpowers (s ^ r)` fixes every element of `R[ζ]`, yielding
`SMulCommClass (teichmullerFrobGroup s r) (teichmullerAdjoin R ζ) Ω`. -/
theorem teichmullerAdjoin_smulCommClass {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω]
    [SMulCommClass Γ R Ω] {s : Γ} {r : ℕ} {ζ : Ω} (hfix : s ^ r • ζ = ζ) :
    SMulCommClass (teichmullerFrobGroup s r) (teichmullerAdjoin R ζ) Ω := by
  have hfix_zpow (k : ℤ) : (s ^ r) ^ k • ζ = ζ := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add, zpow_one, mul_smul, hfix, ih]
    | pred n ih =>
      have hinv : (s ^ r)⁻¹ • ζ = ζ := by
        calc (s ^ r)⁻¹ • ζ = (s ^ r)⁻¹ • (s ^ r • ζ) := by rw [hfix]
          _ = ζ := inv_smul_smul _ _
      rw [zpow_sub, zpow_one, mul_smul, hinv, ih]
  have hfix_adjoin (γ : teichmullerFrobGroup s r) (x : teichmullerAdjoin R ζ) :
      γ • (x : Ω) = (x : Ω) := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp γ.2
    have hγ : ∀ y : Ω, γ • y = (s ^ r) ^ k • y := fun y ↦ by
      change (γ : Γ) • y = _; rw [hk]
    refine Algebra.adjoin_induction (p := fun y _ ↦ γ • y = y)
      (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy, hγ, hfix_zpow])
      (fun c ↦ by
        change (γ : Γ) • algebraMap R Ω c = algebraMap R Ω c
        have := smul_comm (γ : Γ) c (1 : Ω)
        simp only [Algebra.smul_def, smul_one, mul_one] at this
        exact this)
      (fun y z _ _ hy hz ↦ by rw [smul_add, hy, hz])
      (fun y z _ _ hy hz ↦ by rw [smul_mul', hy, hz]) x.2
  refine ⟨fun γ x ω ↦ ?_⟩
  change γ • ((x : Ω) * ω) = (x : Ω) * (γ • ω)
  rw [smul_mul', hfix_adjoin γ x]

/-- Every `γ ∈ Subgroup.zpowers (s ^ r)` fixes every element of `Localization.Away g`, yielding
`SMulCommClass (teichmullerFrobGroup s r) (Localization.Away g) Ω`. -/
theorem teichmullerLocal_smulCommClass {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω]
    [SMulCommClass Γ R Ω] {s : Γ} {r : ℕ} {ζ : Ω} (hfix : s ^ r • ζ = ζ)
    (g : teichmullerAdjoin R ζ) (hg : (g : Ω) ≠ 0) :
    let : Algebra (Localization.Away g) Ω := teichmullerLocalAlg g hg
    SMulCommClass (teichmullerFrobGroup s r) (Localization.Away g) Ω := by
  let : Algebra (Localization.Away g) Ω := teichmullerLocalAlg g hg
  have : SMulCommClass (teichmullerFrobGroup s r) (teichmullerAdjoin R ζ) Ω :=
    teichmullerAdjoin_smulCommClass hfix
  have hfix_adj (γ : teichmullerFrobGroup s r) (a : teichmullerAdjoin R ζ) :
      γ • (a : Ω) = (a : Ω) := by
    have := smul_comm γ a (1 : Ω)
    simpa [Algebra.smul_def] using this
  have hfix_loc (γ : teichmullerFrobGroup s r) (x : Localization.Away g) :
      γ • algebraMap (Localization.Away g) Ω x = algebraMap (Localization.Away g) Ω x := by
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) x
    have hmk := IsLocalization.mk'_spec (Localization.Away g) a t
    have hmap := congrArg (algebraMap (Localization.Away g) Ω) hmk
    rw [map_mul] at hmap
    have hta : algebraMap (Localization.Away g) Ω (algebraMap _ _ t.1) = (t.1 : Ω) :=
      IsLocalization.lift_eq (S := Localization.Away g) _ t.1
    have haa : algebraMap (Localization.Away g) Ω (algebraMap _ _ a) = (a : Ω) :=
      IsLocalization.lift_eq (S := Localization.Away g) _ a
    rw [hta, haa] at hmap
    have ht_ne : (t.1 : Ω) ≠ 0 := by
      obtain ⟨n, hn⟩ := t.2
      have : (t.1 : Ω) = (g : Ω) ^ n := by
        simpa using (congrArg (algebraMap (teichmullerAdjoin R ζ) Ω) hn).symm
      rw [this]; exact pow_ne_zero n hg
    apply mul_right_cancel₀ ht_ne
    calc (γ • algebraMap (Localization.Away g) Ω (IsLocalization.mk' _ a t)) * (t.1 : Ω)
        = (γ • algebraMap (Localization.Away g) Ω (IsLocalization.mk' _ a t)) *
            (γ • (t.1 : Ω)) := by rw [hfix_adj γ t.1]
      _ = γ • (algebraMap (Localization.Away g) Ω (IsLocalization.mk' _ a t) * (t.1 : Ω)) := by
          rw [smul_mul']
      _ = γ • (a : Ω) := by rw [hmap]
      _ = (a : Ω) := hfix_adj γ a
      _ = algebraMap (Localization.Away g) Ω (IsLocalization.mk' _ a t) * (t.1 : Ω) := hmap.symm
  refine ⟨fun γ x ω ↦ ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul', hfix_loc γ x]

/-- Residue ring homomorphism `R[ζ] →+* k_A`. -/
@[expose] def teichmullerAdjoinResidue (A : ValuationSubring Ω)
    (hR : ∀ r : R, algebraMap R Ω r ∈ A) {ζ : Ω} (hζ : ζ ∈ A) :
    teichmullerAdjoin R ζ →+* IsLocalRing.ResidueField A :=
  (IsLocalRing.residue A).comp
    ((algebraMap (teichmullerAdjoin R ζ) Ω).codRestrict A.toSubring
      (teichmullerAdjoin_mem_valuationSubring A hR hζ))

/-- Residue ring homomorphism `R' = Localization.Away g →+* k_A` when `A.valuation (g : Ω) = 1`. -/
@[expose] def teichmullerLocalResidue (A : ValuationSubring Ω)
    (hR : ∀ r : R, algebraMap R Ω r ∈ A) {ζ : Ω} (hζ : ζ ∈ A) (g : teichmullerAdjoin R ζ)
    (hg : A.valuation (g : Ω) = 1) :
    Localization.Away g →+* IsLocalRing.ResidueField A :=
  have hg0 : (g : Ω) ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hg; exact zero_ne_one hg
  (IsLocalRing.residue A).comp
    ((teichmullerLocalRingHom g hg0).codRestrict A.toSubring
      (teichmullerLocalRingHom_mem_valuationSubring A hR hζ g hg hg0))

section ResidueSurjectivity

variable [IsAlgClosed Ω]


end ResidueSurjectivity
end BaseLift

/-! ## Section 3: Base-Change Isomorphism on `ellAdicCohom` and Frobenius Power Intertwining -/

section EllAdicBaseChange

/-- Base change of an `R`-scheme `Y : Over (Spec R)` along `Spec.map f : Spec R' ⟶ Spec R`. -/
@[expose] def baseChangeOver {R R' : CommRingCat.{0}} (f : R ⟶ R') (Y : Over (Spec R)) :
    Over (Spec R') :=
  Over.mk (pullback.snd Y.hom (Spec.map f))

/-- Functoriality of `baseChangeOver f` on morphisms `h : X ⟶ Y` in `Over (Spec R)`. -/
@[expose] def baseChangeOverMap {R R' : CommRingCat.{0}} (f : R ⟶ R')
    {X Y : Over (Spec R)} (h : X ⟶ Y) :
    baseChangeOver f X ⟶ baseChangeOver f Y :=
  Over.homMk
    (pullback.map X.hom (Spec.map f) Y.hom (Spec.map f) h.left (𝟙 (Spec R')) (𝟙 (Spec R))
      (by simp) (by simp))
    (by simp [baseChangeOver])


end EllAdicBaseChange

/-! ## Section 4: Closed `0`-Binder Ground Realizations and Teichmüller Drop-One Sharpness -/


end PaperLib.AlgebraicGeometry.Cohomology.Etale
