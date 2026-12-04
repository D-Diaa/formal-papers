module

public import PaperLib.Algebra.OreExtension.PetitAlgebra.Irreducibility
public import Mathlib.Algebra.Quaternion
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Nuclei, Centers, and Right Invariance of Petit Algebras

This module develops nuclei, center, and binomial right-invariance theory for Petit remainder
algebras `PetitAlgebra hf hm`, extending `PaperLib.Algebra.OreExtension.PetitAlgebra.Basic` and
`PaperLib.Algebra.OreExtension.PetitAlgebra.Irreducibility`:

1. **Left and middle nuclei of proper Petit algebras (`leftNucleus_eq_range_toPetitC`,
   `middleNucleus_eq_range_toPetitC`, `leftNucleusRingEquiv`, `middleNucleusRingEquiv`)**:
   over any division ring `D`, when `2 ≤ f.natDegree` and `f` is not right invariant, both the
   left nucleus `NonAssocRing.leftNucleus` and the middle nucleus `NonAssocRing.middleNucleus` of
   `PetitAlgebra hf hm` coincide with the image of `PetitAlgebra.toPetitC`, yielding explicit ring
   isomorphisms onto `D`.
2. **Right invariance, center, and right nucleus of pure-twist binomials `X ^ m - C a`**:
   over a division ring `D` (`2 ≤ m`), `X ^ m - C a` in `OreExtension σ 0` is right invariant iff
   `σ a = a` and `∀ d : D, σ^[m] d * a = a * d` (reducing to
   `a = 0 ∨ ((∀ d, σ^[m] d = d) ∧ σ a = a)` when `a` is central or `D` is a field; an explicit
   `Quaternion ℚ` witness demonstrates sharpness over noncommutative division rings). In a cyclic
   Galois extension `K / F` with `a ∉ F`, `NonAssocRing.assocCenter` is
   `{toPetitC (algebraMap F K c) | c : F}`, and `NonAssocRing.rightNucleus` is characterized
   coefficientwise and identified with the Petit algebra of `X ^ r - C a` over the fixed field `E`
   of the Galois stabilizer of `a` (collapsing to `range toPetitC` when `[K : F]` is prime).
3. **Concrete witnesses**: positive and negative witnesses over `ℂ / ℝ`, `GaloisField 2 2 / ZMod 2`,
   and `Quaternion ℚ`.

## Main definitions

- `PaperLib.OreExtension.leftNucleusRingEquiv`, `PaperLib.OreExtension.middleNucleusRingEquiv`
- `PaperLib.IsGalois.galoisStabilizer`, `PaperLib.IsGalois.restrictPowAlgEquiv`
- `PaperLib.OreExtension.rightNucleusEmbedOre`,
  `PaperLib.OreExtension.rightNucleusSubfieldEquiv`,
  `PaperLib.OreExtension.rightNucleusEquivSubfieldPetit`

## Main results

- `PaperLib.OreExtension.leftNucleus_eq_range_toPetitC`,
  `PaperLib.OreExtension.middleNucleus_eq_range_toPetitC`
- `PaperLib.OreExtension.isRightInvariant_X_pow_sub_C_iff`,
  `PaperLib.OreExtension.isRightInvariant_X_pow_sub_C_iff_of_central`,
  `PaperLib.OreExtension.isRightInvariant_X_pow_sub_C_iff_field`,
  `PaperLib.OreExtension.not_isRightInvariant_X_pow_sub_C_of_map_ne`,
  `PaperLib.OreExtension.mem_assocCenter_X_pow_sub_C_iff`,
  `PaperLib.OreExtension.assocCenter_petitAlgebra_X_pow_sub_C`,
  `PaperLib.OreExtension.mem_rightNucleus_X_pow_sub_C_iff`,
  `PaperLib.IsGalois.galoisStabilizer_structure`,
  `PaperLib.IsGalois.pow_finrank_fixedField_mem_galoisStabilizer`,
  `PaperLib.IsGalois.mem_galoisStabilizer_pow_iff`,
  `PaperLib.OreExtension.rightNucleus_eq_range_toPetitC_of_prime`
- `PaperLib.OreExtension.irreducible_and_isDivisionRing_complex_conj_X_sq_sub_I`,
  `PaperLib.OreExtension.isRightInvariant_and_not_irreducible_complex_conj_X_sq_sub_one`,
  `PaperLib.OreExtension.isDivisionRing_and_nuclei_galoisField_two_two`,
  `PaperLib.OreExtension.exists_isRightInvariant_X_pow_sub_C_quaternion_rat`

## References

- J.-C. Petit, *Sur certains quasi-corps généralisant un type d'anneau-quotient*,
  Sém. Dubreil–Pisot (1966/1967), Exp. 13.
- C. Brown and S. Pumplün, *How a nonassociative algebra reflects the properties of a skew
  polynomial*, Glasgow Math. J. (2019), doi:10.1017/s0017089519000478.
- A. Steele, *Nonassociative cyclic algebras*, Israel J. Math. **200** (2014),
  doi:10.1007/s11856-014-0021-7.
-/

public section

noncomputable section

namespace PaperLib

open TauCeti (OreExtension SigmaDerivation)
open TauCeti.OreExtension

namespace OreExtension

/-! ### 1. Left and middle nuclei of proper Petit algebras -/

section ProperLeftMiddleNuclei

variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D]
  {σ : D →ₐ[k] D} {δ : SigmaDerivation σ}

private lemma divByUnit_eq_C_unit_of_natDegree_eq {p f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hm : 1 ≤ f.natDegree) (hp : p.natDegree = f.natDegree) :
    ∃ c : Dˣ, divByUnit p hf = C (c : D) := by
  have hf_ne : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hm; omega
  set q := divByUnit p hf
  set rem := modByUnit p hf
  have hdiv : q * f + rem = p := divByUnit_mul_add_modByUnit p hf
  have hrem : rem = 0 ∨ rem.natDegree < f.natDegree := modByUnit_eq_zero_or_natDegree_lt p hf
  have hq_ne : q ≠ 0 := fun hq0 ↦ by
    rw [hq0, zero_mul, zero_add] at hdiv
    rcases hrem with h0 | hlt
    · rw [h0] at hdiv; rw [← hdiv, natDegree_zero] at hp; omega
    · rw [hdiv] at hlt; omega
  have hrem_le : rem.natDegree ≤ f.natDegree :=
    hrem.elim (fun h0 ↦ by rw [h0, natDegree_zero]; omega) le_of_lt
  have hqf_le : (q * f).natDegree ≤ f.natDegree := by
    rw [eq_sub_of_add_eq hdiv]; exact (natDegree_sub_le p rem).trans (max_le hp.le hrem_le)
  have hqf_eq := natDegree_mul σ.toRingHom.injective hq_ne hf_ne
  have hqC := eq_C_coeff_zero_of_natDegree_eq_zero (by omega : q.natDegree = 0)
  have hc_ne : coeff q 0 ≠ 0 := fun h0 ↦ hq_ne (by rw [hqC, h0, map_zero])
  exact ⟨Units.mk0 (coeff q 0) hc_ne, hqC⟩

private lemma exists_companion_divByUnit_C {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hm : 1 ≤ f.natDegree) {x : PetitAlgebra hf hm}
    (hx : ¬ ∃ r : D, PetitAlgebra.toPetitC r = x) :
    ∃ y : PetitAlgebra hf hm,
      (∃ c : Dˣ, divByUnit (x.toOre * y.toOre) hf = C (c : D)) ∧
      (∃ c : Dˣ, divByUnit (y.toOre * x.toOre) hf = C (c : D)) := by
  have hx_ne : x.toOre ≠ 0 := fun h0 ↦
    hx ⟨0, PetitAlgebra.ext (by rw [PetitAlgebra.toOre_toPetitC, map_zero, h0])⟩
  have hx_deg_pos : 1 ≤ x.toOre.natDegree := by
    by_contra hlt
    exact hx ⟨coeff x.toOre 0, PetitAlgebra.ext (by
      rw [PetitAlgebra.toOre_toPetitC]
      exact (eq_C_coeff_zero_of_natDegree_eq_zero (by omega)).symm)⟩
  have hx_lt : x.toOre.natDegree < f.natDegree := x.natDegree_toOre_lt
  let y : PetitAlgebra hf hm := PetitAlgebra.ofOre (X ^ (f.natDegree - x.toOre.natDegree))
  have hy_ore : y.toOre = X ^ (f.natDegree - x.toOre.natDegree) :=
    PetitAlgebra.toOre_ofOre_of_natDegree_lt (by rw [natDegree_X_pow]; omega)
  have hy_ne : y.toOre ≠ 0 := by rw [hy_ore]; exact (monic_X_pow _).ne_zero
  exact ⟨y,
    divByUnit_eq_C_unit_of_natDegree_eq hf hm (by
      rw [natDegree_mul σ.toRingHom.injective hx_ne hy_ne, hy_ore, natDegree_X_pow]; omega),
    divByUnit_eq_C_unit_of_natDegree_eq hf hm (by
      rw [natDegree_mul σ.toRingHom.injective hy_ne hx_ne, hy_ore, natDegree_X_pow]; omega)⟩

private lemma isRightInvariant_of_forall_C_mul_f_mul_mem {f : OreExtension σ δ}
    (hf : IsUnit f.leadingCoeff) (hm : 1 ≤ f.natDegree) (hm2 : 2 ≤ f.natDegree)
    (h : ∀ z : PetitAlgebra hf hm,
      ∃ c : Dˣ, C (c : D) * f * z.toOre ∈ Ideal.span ({f} : Set (OreExtension σ δ))) :
    IsRightInvariant f := by
  have hmem : ∀ z : PetitAlgebra hf hm, f * z.toOre ∈ Ideal.span ({f} : Set (OreExtension σ δ)) :=
    fun z ↦ by
      obtain ⟨c, hc⟩ := h z
      simpa only [← mul_assoc, ← C_mul, Units.inv_mul, C_one, one_mul] using
        Ideal.mul_mem_left (Ideal.span ({f} : Set (OreExtension σ δ))) (C (↑c⁻¹ : D)) hc
  rw [isRightInvariant_iff]
  exact ⟨fun r ↦ by simpa only [PetitAlgebra.toOre_toPetitC] using hmem (PetitAlgebra.toPetitC r),
    by simpa only [PetitAlgebra.toOre_t hm2] using hmem PetitAlgebra.t⟩

/-- Over a division ring `D`, when `2 ≤ f.natDegree` and `f` is not right invariant, the left
nucleus of `PetitAlgebra hf hm` equals the range of `PetitAlgebra.toPetitC`. -/
theorem leftNucleus_eq_range_toPetitC {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) (hm2 : 2 ≤ f.natDegree) (hnot : ¬ IsRightInvariant f) :
    ∀ x : PetitAlgebra hf hm,
      x ∈ NonAssocRing.leftNucleus (PetitAlgebra hf hm) ↔ ∃ r : D, PetitAlgebra.toPetitC r = x := by
  intro x
  refine ⟨fun hx ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ toPetitC_mem_leftNucleus r⟩
  by_contra hnot_mem
  obtain ⟨y, ⟨c, hc⟩, _⟩ := exists_companion_divByUnit_C hf hm hnot_mem
  refine hnot (isRightInvariant_of_forall_C_mul_f_mul_mem hf hm hm2 fun z ↦ ⟨c, ?_⟩)
  have hassoc := (petit_mul_assoc_iff x y z).mp
    (NonAssocRing.mem_leftNucleus_iff_mul_assoc.mp hx y z)
  rwa [hc] at hassoc

/-- Over a division ring `D`, when `2 ≤ f.natDegree` and `f` is not right invariant, the middle
nucleus of `PetitAlgebra hf hm` equals the range of `PetitAlgebra.toPetitC`. -/
theorem middleNucleus_eq_range_toPetitC {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) (hm2 : 2 ≤ f.natDegree) (hnot : ¬ IsRightInvariant f) :
    ∀ x : PetitAlgebra hf hm,
      x ∈ NonAssocRing.middleNucleus (PetitAlgebra hf hm) ↔
        ∃ r : D, PetitAlgebra.toPetitC r = x := by
  intro x
  refine ⟨fun hx ↦ ?_, fun ⟨r, hr⟩ ↦ hr ▸ toPetitC_mem_middleNucleus r⟩
  by_contra hnot_mem
  obtain ⟨y, _, ⟨c, hc⟩⟩ := exists_companion_divByUnit_C hf hm hnot_mem
  refine hnot (isRightInvariant_of_forall_C_mul_f_mul_mem hf hm hm2 fun z ↦ ⟨c, ?_⟩)
  have hassoc := (petit_mul_assoc_iff y x z).mp
    (NonAssocRing.mem_middleNucleus_iff_mul_assoc.mp hx y z)
  rwa [hc] at hassoc

/-- Canonical ring isomorphism identifying the left nucleus of a proper Petit algebra over a
division ring `D` with `D`. -/
@[expose] def leftNucleusRingEquiv {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) (hm2 : 2 ≤ f.natDegree) (hnot : ¬ IsRightInvariant f) :
    NonAssocRing.leftNucleus (PetitAlgebra hf hm) ≃+* D where
  toFun x := coeff x.1.toOre 0
  invFun r := ⟨PetitAlgebra.toPetitC r, toPetitC_mem_leftNucleus r⟩
  left_inv x := Subtype.ext <| by
    obtain ⟨r, hr⟩ := (leftNucleus_eq_range_toPetitC hf hm hm2 hnot x.1).mp x.2
    change PetitAlgebra.toPetitC (coeff x.1.toOre 0) = x.1
    rw [← hr, PetitAlgebra.toOre_toPetitC, coeff_C]; simp
  right_inv r := by
    change coeff (PetitAlgebra.toPetitC (hf := hf) (hm := hm) r).toOre 0 = r
    rw [PetitAlgebra.toOre_toPetitC, coeff_C]; simp
  map_mul' x y := by
    obtain ⟨r, hr⟩ := (leftNucleus_eq_range_toPetitC hf hm hm2 hnot x.1).mp x.2
    obtain ⟨s, hs⟩ := (leftNucleus_eq_range_toPetitC hf hm hm2 hnot y.1).mp y.2
    change coeff (x.1 * y.1).toOre 0 = coeff x.1.toOre 0 * coeff y.1.toOre 0
    rw [← hr, ← hs, ← PetitAlgebra.toPetitC_mul, PetitAlgebra.toOre_toPetitC,
      PetitAlgebra.toOre_toPetitC, PetitAlgebra.toOre_toPetitC, coeff_C, coeff_C, coeff_C]
    simp
  map_add' x y := by
    change coeff (x.1 + y.1).toOre 0 = coeff x.1.toOre 0 + coeff y.1.toOre 0
    rw [PetitAlgebra.toOre_add, coeff_add]

@[simp, grind =]
theorem leftNucleusRingEquiv_apply {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) (hm2 : 2 ≤ f.natDegree) (hnot : ¬ IsRightInvariant f)
    (x : NonAssocRing.leftNucleus (PetitAlgebra hf hm)) :
    leftNucleusRingEquiv hf hm hm2 hnot x = coeff x.1.toOre 0 := rfl

@[simp, grind =]
theorem leftNucleusRingEquiv_symm_apply {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) (hm2 : 2 ≤ f.natDegree) (hnot : ¬ IsRightInvariant f) (r : D) :
    (leftNucleusRingEquiv hf hm hm2 hnot).symm r =
      ⟨PetitAlgebra.toPetitC r, toPetitC_mem_leftNucleus r⟩ := rfl

/-- Canonical ring isomorphism identifying the middle nucleus of a proper Petit algebra over a
division ring `D` with `D`. -/
@[expose] def middleNucleusRingEquiv {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) (hm2 : 2 ≤ f.natDegree) (hnot : ¬ IsRightInvariant f) :
    NonAssocRing.middleNucleus (PetitAlgebra hf hm) ≃+* D where
  toFun x := coeff x.1.toOre 0
  invFun r := ⟨PetitAlgebra.toPetitC r, toPetitC_mem_middleNucleus r⟩
  left_inv x := Subtype.ext <| by
    obtain ⟨r, hr⟩ := (middleNucleus_eq_range_toPetitC hf hm hm2 hnot x.1).mp x.2
    change PetitAlgebra.toPetitC (coeff x.1.toOre 0) = x.1
    rw [← hr, PetitAlgebra.toOre_toPetitC, coeff_C]; simp
  right_inv r := by
    change coeff (PetitAlgebra.toPetitC (hf := hf) (hm := hm) r).toOre 0 = r
    rw [PetitAlgebra.toOre_toPetitC, coeff_C]; simp
  map_mul' x y := by
    obtain ⟨r, hr⟩ := (middleNucleus_eq_range_toPetitC hf hm hm2 hnot x.1).mp x.2
    obtain ⟨s, hs⟩ := (middleNucleus_eq_range_toPetitC hf hm hm2 hnot y.1).mp y.2
    change coeff (x.1 * y.1).toOre 0 = coeff x.1.toOre 0 * coeff y.1.toOre 0
    rw [← hr, ← hs, ← PetitAlgebra.toPetitC_mul, PetitAlgebra.toOre_toPetitC,
      PetitAlgebra.toOre_toPetitC, PetitAlgebra.toOre_toPetitC, coeff_C, coeff_C, coeff_C]
    simp
  map_add' x y := by
    change coeff (x.1 + y.1).toOre 0 = coeff x.1.toOre 0 + coeff y.1.toOre 0
    rw [PetitAlgebra.toOre_add, coeff_add]

@[simp, grind =]
theorem middleNucleusRingEquiv_apply {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) (hm2 : 2 ≤ f.natDegree) (hnot : ¬ IsRightInvariant f)
    (x : NonAssocRing.middleNucleus (PetitAlgebra hf hm)) :
    middleNucleusRingEquiv hf hm hm2 hnot x = coeff x.1.toOre 0 := rfl

@[simp, grind =]
theorem middleNucleusRingEquiv_symm_apply {f : OreExtension σ δ} (hf : IsUnit f.leadingCoeff)
    (hm : 1 ≤ f.natDegree) (hm2 : 2 ≤ f.natDegree) (hnot : ¬ IsRightInvariant f) (r : D) :
    (middleNucleusRingEquiv hf hm hm2 hnot).symm r =
      ⟨PetitAlgebra.toPetitC r, toPetitC_mem_middleNucleus r⟩ := rfl

end ProperLeftMiddleNuclei

/-! ### 2. Right invariance, center, and right nucleus of pure-twist binomials -/

section BinomialRightInvariance

variable {k D : Type*} [CommSemiring k] [DivisionRing D] [Algebra k D] {σ : D →ₐ[k] D}

private lemma X_pow_sub_C_mul_C_mem_span_iff {m : ℕ} (hm : 1 ≤ m) (a d : D) :
    (X (σ := σ) (δ := 0) ^ m - C a) * C d ∈
        Ideal.span ({X (σ := σ) (δ := 0) ^ m - C a} : Set (OreExtension σ 0)) ↔
      (σ : D → D)^[m] d * a = a * d := by
  let f : OreExtension σ 0 := X ^ m - C a
  have hf_ne : f ≠ 0 := (monic_X_pow_sub_C hm a).ne_zero
  have hf_deg : f.natDegree = m := natDegree_X_pow_sub_C hm a
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨q, hq⟩
    change q * f = f * C d at hq
    have hmul_eq : f * C d = C ((σ : D → D)^[m] d) * X ^ m - C (a * d) := by
      rw [sub_mul, X_pow_mul_C_zero, ← C_mul]
    have hle : (q * f).natDegree ≤ m := by
      rw [hq, hmul_eq]
      exact (natDegree_sub_le _ _).trans (max_le ((natDegree_mul_le _ _).trans (by simp))
        ((natDegree_C (σ := σ) (δ := 0) (a * d)).le.trans (Nat.zero_le m)))
    have hq_deg : q.natDegree = 0 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have := natDegree_mul σ.toRingHom.injective hq0 hf_ne; rw [hf_deg] at this; omega
    have heq : (C ((σ : D → D)^[m] d) * X ^ m - C (a * d) : OreExtension σ 0) =
        C (coeff q 0) * X ^ m - C (coeff q 0 * a) := by
      conv_lhs =>
        rw [← hmul_eq, ← hq, eq_C_coeff_zero_of_natDegree_eq_zero hq_deg, mul_sub, ← C_mul]
    have hm0 : m ≠ 0 := by omega
    have hcm := congrArg (fun p ↦ coeff p m) heq
    simp only [coeff_sub, C_mul_X_pow_eq_monomial, coeff_monomial, ↓reduceIte, coeff_C, hm0,
      sub_zero] at hcm
    have hc0 := congrArg (fun p ↦ coeff p 0) heq
    simp only [coeff_sub, C_mul_X_pow_eq_monomial, coeff_monomial, ↓reduceIte, coeff_C, hm0,
      zero_sub, neg_inj] at hc0
    rw [← hcm] at hc0
    exact hc0.symm
  · intro hcomm
    exact ⟨C ((σ : D → D)^[m] d),
      by rw [mul_sub, sub_mul, X_pow_mul_C_zero, ← C_mul, ← C_mul, hcomm]⟩

private lemma X_pow_sub_C_mul_X_mem_span_iff {m : ℕ} (hm2 : 2 ≤ m) (a : D) :
    (X (σ := σ) (δ := 0) ^ m - C a) * X ∈
        Ideal.span ({X (σ := σ) (δ := 0) ^ m - C a} : Set (OreExtension σ 0)) ↔
      σ a = a := by
  let f : OreExtension σ 0 := X ^ m - C a
  have hm : 1 ≤ m := by omega
  have hf_mon : f.Monic := monic_X_pow_sub_C hm a
  have hf_ne : f ≠ 0 := hf_mon.ne_zero
  have hf_deg : f.natDegree = m := natDegree_X_pow_sub_C hm a
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨q, hq⟩
    have hfx : f * X = X ^ (m + 1) - C a * X := by rw [sub_mul, ← pow_succ]
    have hfx_ne : f * X ≠ 0 := mul_ne_zero hf_ne monic_X.ne_zero
    have hfx_deg : (f * X).natDegree = m + 1 := by
      rw [natDegree_mul σ.toRingHom.injective hf_ne monic_X.ne_zero, hf_deg, natDegree_X]
    have hq_ne : q ≠ 0 := fun h0 ↦ hfx_ne (by rw [← hq, h0, zero_mul])
    have hq_deg : q.natDegree = 1 := by
      have := natDegree_mul σ.toRingHom.injective hq_ne hf_ne
      rw [hq, hfx_deg, hf_deg] at this; omega
    have hq_lc : coeff q 1 = 1 := by
      have hlc := congrArg leadingCoeff hq
      rw [hf_mon.leadingCoeff_mul q, monic_X.leadingCoeff_mul f, leadingCoeff_def, hq_deg,
        monic_iff.mp hf_mon] at hlc
      exact hlc
    let c : D := coeff q 0
    have hq_eq : q = X + C c := by
      ext n; match n with
      | 0 => simp [c, coeff_add, coeff_X, coeff_C]
      | 1 => simp [coeff_add, coeff_X, coeff_C, hq_lc]
      | n + 2 =>
        rw [coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n + 2), coeff_add, coeff_X,
          coeff_C]; simp
    have hqf : q * f = X ^ (m + 1) + C c * X ^ m - C (σ a) * X - C (c * a) := by
      rw [hq_eq, add_mul, mul_sub, mul_sub, ← pow_succ', X_mul_C_zero, ← C_mul]; abel_nf
    have heq : X ^ (m + 1) + C c * X ^ m - C (σ a) * X - C (c * a) =
        X ^ (m + 1) - C a * X := hqf.symm.trans (hq.trans hfx)
    have hcm := congrArg (fun p ↦ coeff p m) heq
    have hm1 : m ≠ 1 := by omega
    have hm0 : m ≠ 0 := by omega
    have hXp_m : coeff ((X : OreExtension σ 0) ^ (m + 1)) m = 0 := by
      rw [X_pow_eq_monomial, coeff_monomial]; simp
    have hCX_m : ∀ b : D, coeff (C (σ := σ) (δ := 0) b * X) m = 0 := fun b ↦ by
      rw [← pow_one X, C_mul_X_pow_eq_monomial, coeff_monomial]; simp [hm1.symm]
    have hcXm : coeff (C (σ := σ) (δ := 0) c * X ^ m) m = c := by
      rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp
    simp only [coeff_sub, coeff_add, hXp_m, hcXm, hCX_m, coeff_C, hm0, ↓reduceIte,
      zero_add, sub_zero] at hcm
    have hc1 := congrArg (fun p ↦ coeff p 1) heq
    have hXp_1 : coeff ((X : OreExtension σ 0) ^ (m + 1)) 1 = 0 := by
      rw [X_pow_eq_monomial, coeff_monomial]; simp [hm0]
    have hCXm_1 : coeff (C (σ := σ) (δ := 0) c * X ^ m) 1 = 0 := by
      rw [C_mul_X_pow_eq_monomial, coeff_monomial]; simp [hm1]
    have hCX_1 : ∀ b : D, coeff (C (σ := σ) (δ := 0) b * X) 1 = b := fun b ↦ by
      rw [← pow_one X, C_mul_X_pow_eq_monomial, coeff_monomial]; simp
    simp only [coeff_sub, coeff_add, hXp_1, hCXm_1, hCX_1, coeff_C, Nat.one_ne_zero, ↓reduceIte,
      add_zero, zero_sub, sub_zero, neg_inj] at hc1
    exact hc1
  · intro ha
    exact ⟨X, by rw [mul_sub, sub_mul, ← pow_succ, ← pow_succ', X_mul_C_zero, ha]⟩

/-- **Right Invariance Criterion for Pure-Twist Binomials over a Division Ring**: for `2 ≤ m`
and `σ : D →ₐ[k] D`, `X ^ m - C a` in `OreExtension σ 0` is right invariant if and only if
`σ a = a` and `(σ : D → D)^[m] d * a = a * d` for all `d : D`. -/
theorem isRightInvariant_X_pow_sub_C_iff {m : ℕ} (hm2 : 2 ≤ m) (a : D) :
    IsRightInvariant (X (σ := σ) (δ := 0) ^ m - C a) ↔
      σ a = a ∧ ∀ d : D, (σ : D → D)^[m] d * a = a * d := by
  rw [isRightInvariant_iff, X_pow_sub_C_mul_X_mem_span_iff hm2 a]
  simp_rw [X_pow_sub_C_mul_C_mem_span_iff (by omega : 1 ≤ m) a]
  exact and_comm

/-- When `a` is central in a division ring `D`, right invariance of `X ^ m - C a` (`2 ≤ m`) is
equivalent to `a = 0 ∨ ((∀ d : D, (σ : D → D)^[m] d = d) ∧ σ a = a)`. -/
theorem isRightInvariant_X_pow_sub_C_iff_of_central {m : ℕ} (hm2 : 2 ≤ m) {a : D}
    (hcomm : ∀ d : D, d * a = a * d) :
    IsRightInvariant (X (σ := σ) (δ := 0) ^ m - C a) ↔
      a = 0 ∨ ((∀ d : D, (σ : D → D)^[m] d = d) ∧ σ a = a) := by
  rw [isRightInvariant_X_pow_sub_C_iff hm2 a]
  constructor
  · rintro ⟨ha, hσd⟩
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · exact Or.inr ⟨fun d ↦ mul_right_cancel₀ ha0 ((hσd d).trans (hcomm d).symm), ha⟩
  · rintro (rfl | ⟨hσm, ha⟩)
    · simp
    · exact ⟨ha, fun d ↦ by rw [hσm d, hcomm d]⟩

/-- Sufficient condition for right invariance of `X ^ m - C a` over a division ring `D`. -/
theorem isRightInvariant_X_pow_sub_C_of_iterate_eq {m : ℕ} (hm2 : 2 ≤ m) {a : D}
    (h : a = 0 ∨ ((∀ d : D, (σ : D → D)^[m] d = d) ∧ σ a = a ∧ ∀ d : D, d * a = a * d)) :
    IsRightInvariant (X (σ := σ) (δ := 0) ^ m - C a) := by
  rw [isRightInvariant_X_pow_sub_C_iff hm2 a]
  rcases h with rfl | ⟨hσm, ha, hcomm⟩
  · simp
  · exact ⟨ha, fun d ↦ by rw [hσm d, hcomm d]⟩

/-- If `σ a ≠ a` and `2 ≤ m`, then `X ^ m - C a` in `OreExtension σ 0` is not right invariant. -/
theorem not_isRightInvariant_X_pow_sub_C_of_map_ne {m : ℕ} (hm2 : 2 ≤ m) {a : D} (hne : σ a ≠ a) :
    ¬ IsRightInvariant (X (σ := σ) (δ := 0) ^ m - C a) :=
  fun hinv ↦ hne ((isRightInvariant_X_pow_sub_C_iff hm2 a).mp hinv).1

end BinomialRightInvariance

section BinomialFieldAndGalois

/-- **Right Invariance Criterion over a Field**: for `2 ≤ m` and `σ : K →ₐ[k] K`, `X ^ m - C a`
in `OreExtension σ 0` is right invariant iff `a = 0` or `σ^[m] = id` and `σ a = a`. -/
theorem isRightInvariant_X_pow_sub_C_iff_field {k K : Type*} [CommSemiring k] [Field K]
    [Algebra k K] {σ : K →ₐ[k] K} {m : ℕ} (hm2 : 2 ≤ m) (a : K) :
    IsRightInvariant (X (σ := σ) (δ := 0) ^ m - C a) ↔
      a = 0 ∨ ((∀ d : K, (σ : K → K)^[m] d = d) ∧ σ a = a) :=
  isRightInvariant_X_pow_sub_C_iff_of_central hm2 fun d ↦ mul_comm d a

private lemma zpow_apply_eq_of_fix {F K : Type*} [Field F] [Field K] [Algebra F K]
    {σ : K ≃ₐ[F] K} {x : K} (hx : σ x = x) (n : ℤ) : (σ ^ n) x = x := by
  have hnat : ∀ k : ℕ, (σ ^ k) x = x := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hx]
  have hinv : σ⁻¹ x = x := (AlgEquiv.symm_apply_eq σ).mpr hx.symm
  have hnatinv : ∀ k : ℕ, (σ⁻¹ ^ k) x = x := fun k ↦ by
    induction k with | zero => rfl | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hinv]
  cases n with
  | ofNat k => exact hnat k
  | negSucc k => simpa [zpow_negSucc, inv_pow] using hnatinv (k + 1)

private lemma map_ne_of_not_mem_range_algebraMap {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] {σ : K ≃ₐ[F] K}
    (hgen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ) {a : K}
    (ha : a ∉ Set.range (algebraMap F K)) : σ a ≠ a := by
  intro hfix
  apply ha
  refine (IsGalois.mem_range_algebraMap_iff_fixed a).mpr fun τ ↦ ?_
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen τ)
  exact zpow_apply_eq_of_fix hfix n

/-- Membership characterization for the commutative-associative center of `PetitAlgebra` attached
to `X ^ m - C a` in a cyclic Galois extension `K / F` with `a ∉ F`. -/
theorem mem_assocCenter_X_pow_sub_C_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] {σ : K ≃ₐ[F] K}
    (hgen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ) {m : ℕ} (hm2 : 2 ≤ m) {a : K}
    (ha : a ∉ Set.range (algebraMap F K))
    {hf : IsUnit (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a).leadingCoeff}
    {hm : 1 ≤ (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a).natDegree}
    (x : PetitAlgebra hf hm) :
    x ∈ NonAssocRing.assocCenter (PetitAlgebra hf hm) ↔
      ∃ c : F, PetitAlgebra.toPetitC (algebraMap F K c) = x := by
  have hm_deg : (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a).natDegree = m :=
    natDegree_X_pow_sub_C (by omega) a
  have hm2_f : 2 ≤ (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a).natDegree := by rw [hm_deg]; exact hm2
  have hnot_inv : ¬ IsRightInvariant (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a) :=
    not_isRightInvariant_X_pow_sub_C_of_map_ne hm2 (map_ne_of_not_mem_range_algebraMap hgen ha)
  constructor
  · intro hx
    have hx_left : x ∈ NonAssocRing.leftNucleus (PetitAlgebra hf hm) :=
      NonAssocRing.nucleus_le_leftNucleus (NonAssocRing.assocCenter_le_nucleus hx)
    obtain ⟨r, rfl⟩ := (leftNucleus_eq_range_toPetitC hf hm hm2_f hnot_inv x).mp hx_left
    have hcomm_t := (NonAssocRing.mem_assocCenter_iff.mp hx).2 PetitAlgebra.t
    have hlt1 : 1 < (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a).natDegree := by omega
    have hlhs : (PetitAlgebra.toPetitC (hf := hf) (hm := hm) r * PetitAlgebra.t).toOre =
        C r * X := by
      rw [PetitAlgebra.toOre_mul, PetitAlgebra.toOre_toPetitC, PetitAlgebra.toOre_t hm2_f,
        modByUnit_of_natDegree_lt hf ((natDegree_mul_le _ _).trans_lt (by simp [hlt1]))]
    have hrhs : (PetitAlgebra.t * PetitAlgebra.toPetitC (hf := hf) (hm := hm) r).toOre =
        C (σ r) * X := by
      rw [PetitAlgebra.toOre_mul, PetitAlgebra.toOre_toPetitC, PetitAlgebra.toOre_t hm2_f,
        X_mul_C_zero, modByUnit_of_natDegree_lt hf
          ((natDegree_mul_le _ _).trans_lt (by simp [hlt1]))]
      rfl
    have hX := congrArg (fun p ↦ coeff p 1)
      (hlhs.symm.trans ((congrArg PetitAlgebra.toOre hcomm_t).trans hrhs))
    conv_lhs at hX => rw [← pow_one X, C_mul_X_pow_eq_monomial]
    conv_rhs at hX => rw [← pow_one X, C_mul_X_pow_eq_monomial]
    simp only [coeff_monomial, ↓reduceIte] at hX
    obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed r).mpr fun τ ↦ by
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen τ)
      exact zpow_apply_eq_of_fix hX.symm n
    exact ⟨c, congrArg PetitAlgebra.toPetitC hc⟩
  · rintro ⟨c, rfl⟩
    have hcomm_ore : ∀ p : OreExtension σ.toAlgHom 0,
        C (algebraMap F K c) * p = p * C (algebraMap F K c) := fun p ↦ by
      rw [← OreExtension.algebraMap_apply c, Algebra.commutes]
    refine NonAssocRing.mem_assocCenter_iff.mpr ⟨NonAssocRing.mem_nucleus_iff.mpr
      ⟨toPetitC_mem_leftNucleus _, toPetitC_mem_middleNucleus _, ?_⟩, fun y ↦ ?_⟩
    · rw [rightNucleus_eq_eigenring hf hm hm2_f, mem_eigenring_iff, PetitAlgebra.toOre_toPetitC,
        ← hcomm_ore]
      exact Ideal.mem_span_singleton'.mpr ⟨C (algebraMap F K c), rfl⟩
    · exact PetitAlgebra.ext (by
        rw [PetitAlgebra.toOre_mul, PetitAlgebra.toOre_mul, PetitAlgebra.toOre_toPetitC, hcomm_ore])

/-- **Associative Center of a Cyclic Binomial Petit Algebra**: in a cyclic Galois extension `K / F`
with generator `σ`, `2 ≤ m`, and `a ∉ F`, the commutative-associative center of `PetitAlgebra`
for `X ^ m - C a` is `{toPetitC (algebraMap F K c) | c : F}`. -/
theorem assocCenter_petitAlgebra_X_pow_sub_C {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] {σ : K ≃ₐ[F] K}
    (hgen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ) {m : ℕ} (hm2 : 2 ≤ m) {a : K}
    (ha : a ∉ Set.range (algebraMap F K))
    (hf : IsUnit (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a).leadingCoeff)
    (hm : 1 ≤ (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a).natDegree) :
    (NonAssocRing.assocCenter (PetitAlgebra hf hm) : Set (PetitAlgebra hf hm)) =
      {PetitAlgebra.toPetitC (algebraMap F K c) | c : F} := by
  ext x; exact mem_assocCenter_X_pow_sub_C_iff hgen hm2 ha x

/-- Any Ore polynomial of degree strictly less than `m` expands as the finite sum of its
monomials over `Fin m`. -/
theorem ore_eq_sum_fin_monomial {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {m : ℕ} {p : OreExtension σ δ}
    (hp : p.natDegree < m) :
    p = ∑ j : Fin m, monomial (j : ℕ) (coeff p j) := by
  ext n
  rw [finsetSum_coeff]
  by_cases hn : n < m
  · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun j _ hj ↦ by
      rw [coeff_monomial, ite_eq_right (fun h ↦ hj (Fin.ext h))])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem), coeff_monomial]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hp (not_lt.mp hn))]
    exact (Finset.sum_eq_zero fun j _ ↦ by rw [coeff_monomial, ite_eq_right (by omega)]).symm

/-- A finite sum of Ore monomials with exponents strictly bounded by `s ≥ 1` has `natDegree < s`.
-/
theorem natDegree_sum_fin_lt {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {r s : ℕ} (hs : 1 ≤ s) (f : Fin r → ℕ)
    (hf : ∀ q : Fin r, f q < s) (c : Fin r → R) :
    (∑ q : Fin r, monomial (σ := σ) (δ := δ) (f q) (c q)).natDegree < s := by
  refine (natDegree_le_iff.mpr fun n hn ↦ ?_).trans_lt (Nat.sub_lt hs Nat.one_pos)
  rw [finsetSum_coeff]
  exact Finset.sum_eq_zero fun q _ ↦ by
    rw [coeff_monomial, ite_eq_right]; intro heq; have := hf q; omega

private lemma coeff_shift_sub_low {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    {σ : R →ₐ[k] R} {δ : SigmaDerivation σ} {m : ℕ} (u v : Fin m → R) (j : Fin m) :
    coeff (∑ i : Fin m, monomial (σ := σ) (δ := δ) (m + i.1) (u i) -
        ∑ i : Fin m, monomial (σ := σ) (δ := δ) i.1 (v i)) (m + j.1) = u j ∧
      coeff (∑ i : Fin m, monomial (σ := σ) (δ := δ) (m + i.1) (u i) -
        ∑ i : Fin m, monomial (σ := σ) (δ := δ) i.1 (v i)) j.1 = -v j := by
  constructor
  · rw [coeff_sub, finsetSum_coeff, finsetSum_coeff, Finset.sum_eq_single j
      (fun i _ hij ↦ by rw [coeff_monomial, ite_eq_right (fun h ↦ hij (Fin.ext (by omega)))])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem), coeff_monomial,
      Finset.sum_eq_zero fun i _ ↦ by rw [coeff_monomial, ite_eq_right (by omega)], sub_zero]
    simp
  · rw [coeff_sub, finsetSum_coeff, finsetSum_coeff,
      Finset.sum_eq_zero fun i _ ↦ by rw [coeff_monomial, ite_eq_right (by omega)],
      Finset.sum_eq_single j
        (fun i _ hij ↦ by rw [coeff_monomial, ite_eq_right (fun h ↦ hij (Fin.ext h))])
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem),
      coeff_monomial]
    simp

/-- **Right Nucleus Coefficient Criterion for Pure-Twist Binomials**: over a field `K`, an element
`g` of `PetitAlgebra` for `X ^ m - C a` (`2 ≤ m`) belongs to `NonAssocRing.rightNucleus` iff
`∀ j : Fin m, σ^[m] (coeff g.toOre j) * σ^[j] a = a * coeff g.toOre j`. -/
theorem mem_rightNucleus_X_pow_sub_C_iff {k K : Type*} [CommSemiring k] [Field K] [Algebra k K]
    {σ : K →ₐ[k] K} {m : ℕ} (hm2 : 2 ≤ m) (a : K)
    {hf : IsUnit (X (σ := σ) (δ := 0) ^ m - C a).leadingCoeff}
    {hm : 1 ≤ (X (σ := σ) (δ := 0) ^ m - C a).natDegree}
    (g : PetitAlgebra hf hm) :
    g ∈ NonAssocRing.rightNucleus (PetitAlgebra hf hm) ↔
      ∀ j : Fin m, (σ : K → K)^[m] (coeff g.toOre j) * (σ : K → K)^[j] a = a * coeff g.toOre j := by
  let f : OreExtension σ 0 := X ^ m - C a
  have hm_deg : f.natDegree = m := natDegree_X_pow_sub_C (by omega) a
  have hm2_f : 2 ≤ f.natDegree := by rw [hm_deg]; exact hm2
  have hf_mon : f.Monic := monic_X_pow_sub_C (by omega) a
  rw [rightNucleus_eq_eigenring hf hm hm2_f, mem_eigenring_iff, Ideal.mem_span_singleton']
  have hg_lt : g.toOre.natDegree < m := by
    have hlt := g.natDegree_toOre_lt
    dsimp only [f] at hm_deg
    rwa [hm_deg] at hlt
  have hfg_eq : f * g.toOre =
      ∑ j : Fin m, monomial (m + j.1) ((σ : K → K)^[m] (coeff g.toOre j)) -
        ∑ j : Fin m, monomial j.1 (a * coeff g.toOre j) := by
    conv_lhs => rw [ore_eq_sum_fin_monomial hg_lt]
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, X_pow_mul_C_zero, mul_assoc, ← pow_add,
        C_mul_X_pow_eq_monomial]
    · rw [C_mul_monomial]
  have hqf_eq : ∀ q : OreExtension σ 0, q.natDegree < m →
      q * f = ∑ j : Fin m, monomial (m + j.1) (coeff q j) -
        ∑ j : Fin m, monomial j.1 (coeff q j * (σ : K → K)^[j] a) := fun q hq ↦ by
    conv_lhs => rw [ore_eq_sum_fin_monomial hq]
    dsimp only [f]
    rw [Finset.sum_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_add, C_mul_X_pow_eq_monomial, add_comm]
    · rw [← C_mul_X_pow_eq_monomial, mul_assoc, X_pow_mul_C_zero, ← mul_assoc, ← C_mul,
        C_mul_X_pow_eq_monomial]
  constructor
  · rintro ⟨q, hq⟩
    change q * f = f * g.toOre at hq
    have hq_lt : q.natDegree < m := by
      by_cases hq0 : q = 0
      · rw [hq0, natDegree_zero]; omega
      · have hdeg := natDegree_mul σ.toRingHom.injective hq0 hf_mon.ne_zero
        have hfg_lt : (f * g.toOre).natDegree < m + m := by
          rcases eq_or_ne g.toOre 0 with hg0 | hg_ne
          · rw [hg0, mul_zero, natDegree_zero]; omega
          · rw [natDegree_mul σ.toRingHom.injective hf_mon.ne_zero hg_ne, hm_deg]; omega
        rw [hq, hm_deg] at hdeg; omega
    rw [hqf_eq q hq_lt, hfg_eq] at hq
    intro j
    have htop := congrArg (fun p ↦ coeff p (m + j.1)) hq
    have hlow := congrArg (fun p ↦ coeff p j.1) hq
    rw [(coeff_shift_sub_low _ _ j).1, (coeff_shift_sub_low _ _ j).1] at htop
    rw [(coeff_shift_sub_low _ _ j).2, (coeff_shift_sub_low _ _ j).2, neg_inj] at hlow
    rw [← htop, hlow]
  · intro hcond
    refine ⟨∑ j : Fin m, monomial j.1 ((σ : K → K)^[m] (coeff g.toOre j)), ?_⟩
    have hq_lt : (∑ j : Fin m, monomial (σ := σ) (δ := 0) j.1
        ((σ : K → K)^[m] (coeff g.toOre j))).natDegree < m :=
      natDegree_sum_fin_lt (by omega) Fin.val (fun j ↦ j.2) _
    rw [hqf_eq _ hq_lt, hfg_eq]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
    · rw [finsetSum_coeff, Finset.sum_eq_single j (fun i _ hij ↦ by
        rw [coeff_monomial, ite_eq_right (fun h ↦ hij (Fin.ext h))])
        (fun hm ↦ absurd (Finset.mem_univ _) hm), coeff_monomial]
      simp
    · rw [finsetSum_coeff, Finset.sum_eq_single j (fun i _ hij ↦ by
        rw [coeff_monomial, ite_eq_right (fun h ↦ hij (Fin.ext h))])
        (fun hm ↦ absurd (Finset.mem_univ _) hm), coeff_monomial]
      simp [hcond j]

end BinomialFieldAndGalois

end OreExtension

/-- The Galois stabilizer subgroup `{τ : K ≃ₐ[F] K | τ a = a}` of an element `a : K`. -/
@[expose] def IsGalois.galoisStabilizer (F : Type*) {K : Type*} [Field F] [Field K] [Algebra F K]
    (a : K) : Subgroup (K ≃ₐ[F] K) where
  carrier := {τ : K ≃ₐ[F] K | τ a = a}
  one_mem' := rfl
  mul_mem' {τ₁ τ₂} h₁ h₂ := by change (τ₁ * τ₂) a = a; rw [AlgEquiv.mul_apply, h₂, h₁]
  inv_mem' {τ} h := (AlgEquiv.symm_apply_eq τ).mpr h.symm

@[simp, grind =]
theorem IsGalois.mem_galoisStabilizer_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    {a : K} {τ : K ≃ₐ[F] K} : τ ∈ IsGalois.galoisStabilizer F a ↔ τ a = a := Iff.rfl

section CyclicGaloisStabilizer

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private lemma orderOf_eq_finrank_of_zpowers [FiniteDimensional F K] [_root_.IsGalois F K]
    {σ : K ≃ₐ[F] K} (hgen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ) :
    orderOf σ = Module.finrank F K := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hgen, _root_.IsGalois.card_aut_eq_finrank]

private lemma iterate_map_eq_pow_apply (σ : K ≃ₐ[F] K) (n : ℕ) (x : K) :
    ((σ.toAlgHom : K →ₐ[F] K) : K → K)^[n] x = (σ ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', pow_succ', AlgEquiv.mul_apply, ih]; rfl

/-- In a cyclic Galois extension `K / F` generated by `σ`, `σ^[Module.finrank F K]` acts as the
identity on `K`. -/
theorem IsGalois.iterate_finrank_eq_self [FiniteDimensional F K] [_root_.IsGalois F K]
    {σ : K ≃ₐ[F] K} (hgen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ) (x : K) :
    ((σ.toAlgHom : K →ₐ[F] K) : K → K)^[Module.finrank F K] x = x := by
  rw [iterate_map_eq_pow_apply, ← orderOf_eq_finrank_of_zpowers hgen, pow_orderOf_eq_one,
    AlgEquiv.one_apply]

/-- Structure of the Galois stabilizer `H = IsGalois.galoisStabilizer F a` and its fixed field `E`
for `a ∉ F` in a cyclic Galois extension `K / F`: `[E : F] * [K : E] = [K : F]`, `1 ≤ [K : E]`,
`2 ≤ [E : F]`, and `H = Subgroup.zpowers (σ ^ [E : F])`. -/
theorem IsGalois.galoisStabilizer_structure [FiniteDimensional F K] [_root_.IsGalois F K]
    {σ : K ≃ₐ[F] K} (hgen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ) {a : K}
    (ha : a ∉ Set.range (algebraMap F K)) :
    let H := IsGalois.galoisStabilizer F a
    let E := IntermediateField.fixedField H
    let s := Module.finrank F E
    let r := Module.finrank E K
    s * r = Module.finrank F K ∧ 1 ≤ r ∧ 2 ≤ s ∧ H = Subgroup.zpowers (σ ^ s) := by
  intro H E s r
  have hsr : s * r = Module.finrank F K := Module.finrank_mul_finrank F E K
  have hr_pos : 0 < r := Module.finrank_pos
  have hr_eq : r = Nat.card H := IntermediateField.finrank_fixedField_eq_card H
  have hH_ne : H ≠ ⊤ := fun htop ↦
    ha ((_root_.IsGalois.mem_range_algebraMap_iff_fixed a).mpr fun τ ↦ by
      change τ ∈ H; rw [htop]; trivial)
  have hs_ge : 2 ≤ s := by
    by_contra hlt
    have hs1 : s = 1 := by have := Module.finrank_pos (R := F) (M := E); omega
    have : Finite (K ≃ₐ[F] K) := Nat.finite_of_card_ne_zero
      (by rw [_root_.IsGalois.card_aut_eq_finrank]; exact Module.finrank_pos.ne')
    exact hH_ne ((Subgroup.card_eq_iff_eq_top H).mp
      (by rw [← hr_eq, _root_.IsGalois.card_aut_eq_finrank, ← hsr, hs1, one_mul]))
  obtain ⟨k, hk⟩ := (Subgroup.le_zpowers_iff σ H).mp (fun τ _ ↦ hgen τ)
  have hidx_k : H.index = (k : ℤ).gcd (orderOf σ) := by
    rw [hk, ← zpow_natCast, Subgroup.index_zpowers_zpow ((Subgroup.eq_top_iff' _).mpr hgen)]
  have hidx_s : H.index = s := by
    have hmul := H.index_mul_card
    rw [← hr_eq, _root_.IsGalois.card_aut_eq_finrank, ← hsr] at hmul
    exact Nat.mul_right_cancel hr_pos hmul
  have hgcd : (k : ℤ).gcd (orderOf σ) = (s : ℤ).gcd (orderOf σ) := by
    rw [← hidx_k, hidx_s, orderOf_eq_finrank_of_zpowers hgen, Int.gcd_natCast_natCast,
      Nat.gcd_eq_left ⟨r, hsr.symm⟩]
  have hzp : Subgroup.zpowers (σ ^ k) = Subgroup.zpowers (σ ^ s) := by
    rw [← zpow_natCast σ k, ← zpow_natCast σ s, Subgroup.zpowers_eq_zpowers_iff']; exact hgcd
  exact ⟨hsr, hr_pos, hs_ge, hk.trans hzp⟩

/-- Restriction of `σ ^ s` as an `E`-algebra automorphism of `K` over
`E := IntermediateField.fixedField (IsGalois.galoisStabilizer F a)` whenever
`σ ^ s ∈ IsGalois.galoisStabilizer F a`. -/
@[expose] def IsGalois.restrictPowAlgEquiv (σ : K ≃ₐ[F] K) (s : ℕ) {a : K}
    (hσs : σ ^ s ∈ IsGalois.galoisStabilizer F a) :
    K ≃ₐ[IntermediateField.fixedField (IsGalois.galoisStabilizer F a)] K :=
  { (σ ^ s).toRingEquiv with
    commutes' := fun x ↦ x.2 ⟨σ ^ s, hσs⟩ }

@[simp, grind =]
theorem IsGalois.restrictPowAlgEquiv_apply (σ : K ≃ₐ[F] K) (s : ℕ) {a : K}
    (hσs : σ ^ s ∈ IsGalois.galoisStabilizer F a) (x : K) :
    IsGalois.restrictPowAlgEquiv σ s hσs x = (σ ^ s) x := rfl

/-- When `K / F` is cyclic Galois generated by `σ` and `a ∉ F`, `σ ^ [E : F]` stabilizes `a`,
where `E` is the fixed field of `IsGalois.galoisStabilizer F a`. -/
theorem IsGalois.pow_finrank_fixedField_mem_galoisStabilizer [FiniteDimensional F K]
    [_root_.IsGalois F K] {σ : K ≃ₐ[F] K}
    (hgen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ) {a : K}
    (ha : a ∉ Set.range (algebraMap F K)) :
    σ ^ Module.finrank F (IntermediateField.fixedField (IsGalois.galoisStabilizer F a)) ∈
      IsGalois.galoisStabilizer F a := by
  have hH := (IsGalois.galoisStabilizer_structure hgen ha).2.2.2
  exact (SetLike.ext_iff.mp hH _).mpr (Subgroup.mem_zpowers _)

/-- In a cyclic Galois extension `K / F` generated by `σ` with `a ∉ F`, `σ^[j] a = a` holds if
and only if `[E : F] ∣ j`, where `E` is the fixed field of `IsGalois.galoisStabilizer F a`. -/
theorem IsGalois.mem_galoisStabilizer_pow_iff [FiniteDimensional F K] [_root_.IsGalois F K]
    {σ : K ≃ₐ[F] K} (hgen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ) {a : K}
    (ha : a ∉ Set.range (algebraMap F K)) (j : ℕ) :
    ((σ.toAlgHom : K →ₐ[F] K) : K → K)^[j] a = a ↔
      Module.finrank F (IntermediateField.fixedField (IsGalois.galoisStabilizer F a)) ∣ j := by
  obtain ⟨hsr, _, _, hH⟩ := IsGalois.galoisStabilizer_structure hgen ha
  set s := Module.finrank F (IntermediateField.fixedField (IsGalois.galoisStabilizer F a))
  rw [iterate_map_eq_pow_apply, ← IsGalois.mem_galoisStabilizer_iff, hH, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨z, hz⟩
    have hzeq : σ ^ ((s : ℤ) * z) = σ ^ (j : ℤ) := by
      rw [← zpow_natCast σ s, ← zpow_mul] at hz; simpa [zpow_natCast] using hz
    have hdvd : (orderOf σ : ℤ) ∣ (j : ℤ) - (s : ℤ) * z := by
      rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, hzeq, zpow_natCast, mul_inv_cancel]
    rw [orderOf_eq_finrank_of_zpowers hgen, ← hsr, Nat.cast_mul] at hdvd
    have hadd : (s : ℤ) ∣ (j : ℤ) - (s : ℤ) * z + (s : ℤ) * z :=
      dvd_add (dvd_trans (dvd_mul_right (s : ℤ) _) hdvd) (dvd_mul_right (s : ℤ) z)
    rw [sub_add_cancel] at hadd
    exact Int.natCast_dvd_natCast.mp hadd
  · rintro ⟨q, rfl⟩; exact ⟨q, by rw [zpow_natCast, ← pow_mul]⟩

end CyclicGaloisStabilizer

namespace OreExtension

section GaloisRightNucleus

open _root_.PaperLib.IsGalois (galoisStabilizer mem_galoisStabilizer_iff iterate_finrank_eq_self
  galoisStabilizer_structure restrictPowAlgEquiv restrictPowAlgEquiv_apply
  pow_finrank_fixedField_mem_galoisStabilizer mem_galoisStabilizer_pow_iff)

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

/-- The canonical ring embedding `OreExtension (σ ^ s) 0 →+* OreExtension σ 0` sending
`Y ↦ X ^ s` and fixing constants. -/
@[expose] def rightNucleusEmbedOre (σ : K ≃ₐ[F] K) (s : ℕ) {a : K}
    (hσs : σ ^ s ∈ galoisStabilizer F a) :
    OreExtension (restrictPowAlgEquiv σ s hσs).toAlgHom 0 →+* OreExtension σ.toAlgHom 0 :=
  OreExtension.lift (CRingHom (σ := σ.toAlgHom) (δ := 0)) (X (σ := σ.toAlgHom) (δ := 0) ^ s)
    fun d ↦ by
      have hc : ∀ x : K, CRingHom (σ := σ.toAlgHom) (δ := 0) x =
          C (σ := σ.toAlgHom) (δ := 0) x := CRingHom_eq_C
      rw [hc, hc, hc, X_pow_mul_C_zero, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero,
        add_zero]
      exact congrArg (fun c ↦ C (σ := σ.toAlgHom) (δ := 0) c * X ^ s)
        (iterate_map_eq_pow_apply σ s d)

@[simp, grind =]
theorem rightNucleusEmbedOre_C (σ : K ≃ₐ[F] K) (s : ℕ) {a : K}
    (hσs : σ ^ s ∈ galoisStabilizer F a) (d : K) :
    rightNucleusEmbedOre σ s hσs (C d) = C d :=
  (lift_C _ _ _ d).trans (CRingHom_eq_C d)

@[simp, grind =]
theorem rightNucleusEmbedOre_X (σ : K ≃ₐ[F] K) (s : ℕ) {a : K}
    (hσs : σ ^ s ∈ galoisStabilizer F a) :
    rightNucleusEmbedOre σ s hσs X = X ^ s :=
  lift_X _ _ _

@[simp, grind =]
theorem rightNucleusEmbedOre_monomial {σ : K ≃ₐ[F] K} {s : ℕ} {a : K}
    (hσs : σ ^ s ∈ galoisStabilizer F a) (q : ℕ) (d : K) :
    rightNucleusEmbedOre σ s hσs (monomial q d) = monomial (s * q) d := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, rightNucleusEmbedOre_C,
    rightNucleusEmbedOre_X, ← pow_mul, C_mul_X_pow_eq_monomial]

/-- Monomial expansion and degree bound (`< s * r`) for `rightNucleusEmbedOre` applied to
an Ore polynomial of degree `< r`. -/
theorem rightNucleusEmbedOre_eq_sum {σ : K ≃ₐ[F] K} {s r : ℕ} {a : K}
    (hσs : σ ^ s ∈ galoisStabilizer F a) (hr : 1 ≤ r) (hs : 1 ≤ s)
    {p : OreExtension (restrictPowAlgEquiv σ s hσs).toAlgHom 0} (hp : p.natDegree < r) :
    rightNucleusEmbedOre σ s hσs p = ∑ q : Fin r, monomial (s * q.1) (coeff p q) ∧
      (rightNucleusEmbedOre σ s hσs p).natDegree < s * r := by
  have hsum : rightNucleusEmbedOre σ s hσs p = ∑ q : Fin r, monomial (s * q.1) (coeff p q) := by
    conv_lhs => rw [ore_eq_sum_fin_monomial hp, map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ rightNucleusEmbedOre_monomial hσs q.1 _
  refine ⟨hsum, ?_⟩
  rw [hsum]
  exact natDegree_sum_fin_lt (Nat.mul_pos hs hr) (fun q : Fin r ↦ s * q.1)
    (fun q ↦ Nat.mul_lt_mul_of_pos_left q.2 hs) _

/-- Ring isomorphism from the subfield Petit algebra `S_{X^r - a}` over `σ ^ s : K ≃ₐ[E] K` onto
`NonAssocRing.rightNucleus (PetitAlgebra hf hm)` for `X ^ m - C a` (`m = s * r`). -/
@[expose] def rightNucleusSubfieldEquiv [FiniteDimensional F K] [IsGalois F K]
    {σ : K ≃ₐ[F] K}
    (hgen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ) (hm2 : 2 ≤ Module.finrank F K) {a : K}
    (ha : a ∉ Set.range (algebraMap F K))
    (hf : IsUnit (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a).leadingCoeff)
    (hm : 1 ≤ (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a).natDegree) :
    let s := Module.finrank F (IntermediateField.fixedField (galoisStabilizer F a))
    let r := Module.finrank (IntermediateField.fixedField (galoisStabilizer F a)) K
    let τ := restrictPowAlgEquiv σ s (pow_finrank_fixedField_mem_galoisStabilizer hgen ha)
    have hr1 : 1 ≤ r := Module.finrank_pos
    have hfE : IsUnit (X (σ := τ.toAlgHom) (δ := 0) ^ r - C a).leadingCoeff :=
      (monic_X_pow_sub_C hr1 a).isUnit_leadingCoeff
    have hmE : 1 ≤ (X (σ := τ.toAlgHom) (δ := 0) ^ r - C a).natDegree := by
      rw [natDegree_X_pow_sub_C hr1 a]; exact hr1
    PetitAlgebra hfE hmE ≃+* NonAssocRing.rightNucleus (PetitAlgebra hf hm) where
  toFun y := ⟨PetitAlgebra.ofOre (rightNucleusEmbedOre σ _
    (pow_finrank_fixedField_mem_galoisStabilizer hgen ha) y.toOre), by
    have hσs := pow_finrank_fixedField_mem_galoisStabilizer hgen ha
    have hst := galoisStabilizer_structure hgen ha
    set s := Module.finrank F (IntermediateField.fixedField (galoisStabilizer F a))
    set r := Module.finrank (IntermediateField.fixedField (galoisStabilizer F a)) K
    have hsr : s * r = Module.finrank F K := hst.1
    have hs1 : 1 ≤ s := by have := hst.2.2.1; omega
    have hr1 : 1 ≤ r := hst.2.1
    have hdeg_fE : (X (σ := (restrictPowAlgEquiv σ s hσs).toAlgHom) (δ := 0) ^ r - C a).natDegree =
        r := natDegree_X_pow_sub_C hr1 a
    have hdeg_f : (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a).natDegree =
        Module.finrank F K := natDegree_X_pow_sub_C (by omega) a
    have hy_lt : y.toOre.natDegree < r := by have := y.natDegree_toOre_lt; rwa [hdeg_fE] at this
    have htoOre_emb : (PetitAlgebra.ofOre (hf := hf) (hm := hm)
        (rightNucleusEmbedOre σ s hσs y.toOre)).toOre = rightNucleusEmbedOre σ s hσs y.toOre := by
      rw [PetitAlgebra.toOre_ofOre, modByUnit_of_natDegree_lt hf
        (by rw [hdeg_f, ← hsr]; exact (rightNucleusEmbedOre_eq_sum hσs hr1 hs1 hy_lt).2)]
    rw [mem_rightNucleus_X_pow_sub_C_iff hm2 a]
    intro j
    rw [iterate_finrank_eq_self hgen, mul_comm (coeff _ j), ← sub_eq_zero, ← sub_mul, mul_eq_zero,
      sub_eq_zero, mem_galoisStabilizer_pow_iff hgen ha j.1]
    by_cases hdiv : s ∣ j.1
    · exact Or.inl hdiv
    · right
      rw [htoOre_emb, (rightNucleusEmbedOre_eq_sum hσs hr1 hs1 hy_lt).1, finsetSum_coeff]
      exact Finset.sum_eq_zero fun q _ ↦ by
        rw [coeff_monomial, ite_eq_right]
        intro heq; apply hdiv; rw [← heq]; exact dvd_mul_right s q.1⟩
  invFun g := PetitAlgebra.ofOre (∑ q : Fin (Module.finrank
    (IntermediateField.fixedField (galoisStabilizer F a)) K),
      monomial (q : ℕ) (coeff g.1.toOre (Module.finrank F
        (IntermediateField.fixedField (galoisStabilizer F a)) * q.1)))
  left_inv y := PetitAlgebra.ext <| by
    have hσs := pow_finrank_fixedField_mem_galoisStabilizer hgen ha
    have hst := galoisStabilizer_structure hgen ha
    set s := Module.finrank F (IntermediateField.fixedField (galoisStabilizer F a))
    set r := Module.finrank (IntermediateField.fixedField (galoisStabilizer F a)) K
    have hsr : s * r = Module.finrank F K := hst.1
    have hs1 : 1 ≤ s := by have := hst.2.2.1; omega
    have hr1 : 1 ≤ r := hst.2.1
    have hdeg_fE : (X (σ := (restrictPowAlgEquiv σ s hσs).toAlgHom) (δ := 0) ^ r - C a).natDegree =
        r := natDegree_X_pow_sub_C hr1 a
    have hdeg_f : (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a).natDegree =
        Module.finrank F K := natDegree_X_pow_sub_C (by omega) a
    have hy_lt : y.toOre.natDegree < r := by have := y.natDegree_toOre_lt; rwa [hdeg_fE] at this
    have hsum_deg : (∑ q : Fin r, monomial (σ := (restrictPowAlgEquiv σ s hσs).toAlgHom) (δ := 0)
        q.1 (coeff (PetitAlgebra.ofOre (hf := hf) (hm := hm)
          (rightNucleusEmbedOre σ s hσs y.toOre)).toOre (s * q.1))).natDegree < r :=
      natDegree_sum_fin_lt hr1 Fin.val (fun q ↦ q.2) _
    change (PetitAlgebra.ofOre (∑ q : Fin r,
      monomial (σ := (restrictPowAlgEquiv σ s hσs).toAlgHom) (δ := 0) (q : ℕ)
        (coeff (PetitAlgebra.ofOre (hf := hf) (hm := hm)
          (rightNucleusEmbedOre σ s hσs y.toOre)).toOre (s * q.1)))).toOre = y.toOre
    rw [PetitAlgebra.toOre_ofOre, modByUnit_of_natDegree_lt _ (by rw [hdeg_fE]; exact hsum_deg)]
    conv_rhs => rw [ore_eq_sum_fin_monomial hy_lt]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1
    rw [PetitAlgebra.toOre_ofOre, modByUnit_of_natDegree_lt hf
        (by rw [hdeg_f, ← hsr]; exact (rightNucleusEmbedOre_eq_sum hσs hr1 hs1 hy_lt).2),
      (rightNucleusEmbedOre_eq_sum hσs hr1 hs1 hy_lt).1, finsetSum_coeff,
      Finset.sum_eq_single q (fun q' _ hne ↦ by
        rw [coeff_monomial, ite_eq_right]
        intro heq; exact hne (Fin.ext (Nat.mul_left_cancel hs1 heq)))
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem), coeff_monomial]
    simp
  right_inv g := Subtype.ext <| PetitAlgebra.ext <| by
    have hσs := pow_finrank_fixedField_mem_galoisStabilizer hgen ha
    have hst := galoisStabilizer_structure hgen ha
    set s := Module.finrank F (IntermediateField.fixedField (galoisStabilizer F a))
    set r := Module.finrank (IntermediateField.fixedField (galoisStabilizer F a)) K
    have hsr : s * r = Module.finrank F K := hst.1
    have hs1 : 1 ≤ s := by have := hst.2.2.1; omega
    have hr1 : 1 ≤ r := hst.2.1
    have hdeg_fE : (X (σ := (restrictPowAlgEquiv σ s hσs).toAlgHom) (δ := 0) ^ r - C a).natDegree =
        r := natDegree_X_pow_sub_C hr1 a
    have hdeg_f : (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a).natDegree =
        Module.finrank F K := natDegree_X_pow_sub_C (by omega) a
    have hg_lt : g.1.toOre.natDegree < Module.finrank F K := by
      have := g.1.natDegree_toOre_lt; rwa [hdeg_f] at this
    have hmem_rn : ∀ j : Fin (Module.finrank F K), ¬ (s ∣ j.1) → coeff g.1.toOre j = 0 := by
      have hg_rn := (mem_rightNucleus_X_pow_sub_C_iff hm2 a g.1).mp g.2
      intro j hj
      have hj' := hg_rn j
      rw [iterate_finrank_eq_self hgen, mul_comm (coeff g.1.toOre j), ← sub_eq_zero, ← sub_mul,
        mul_eq_zero, sub_eq_zero, mem_galoisStabilizer_pow_iff hgen ha j.1] at hj'
      exact hj'.resolve_left hj
    have hsum_deg : (∑ q : Fin r, monomial (σ := (restrictPowAlgEquiv σ s hσs).toAlgHom) (δ := 0)
        q.1 (coeff g.1.toOre (s * q.1))).natDegree < r :=
      natDegree_sum_fin_lt hr1 Fin.val (fun q ↦ q.2) _
    have hinner : (PetitAlgebra.ofOre
        (hf := (monic_X_pow_sub_C (σ := (restrictPowAlgEquiv σ s hσs).toAlgHom) (δ := 0)
          hr1 a).isUnit_leadingCoeff)
        (hm := by rw [natDegree_X_pow_sub_C hr1 a]; exact hr1)
        (∑ q : Fin r, monomial (σ := (restrictPowAlgEquiv σ s hσs).toAlgHom) (δ := 0) q.1
          (coeff g.1.toOre (s * q.1)))).toOre =
        ∑ q : Fin r, monomial (σ := (restrictPowAlgEquiv σ s hσs).toAlgHom) (δ := 0) q.1
          (coeff g.1.toOre (s * q.1)) := by
      rw [PetitAlgebra.toOre_ofOre, modByUnit_of_natDegree_lt _ (by rw [hdeg_fE]; exact hsum_deg)]
    change (PetitAlgebra.ofOre (hf := hf) (hm := hm) (rightNucleusEmbedOre σ s hσs
      (PetitAlgebra.ofOre
        (hf := (monic_X_pow_sub_C (σ := (restrictPowAlgEquiv σ s hσs).toAlgHom) (δ := 0)
          hr1 a).isUnit_leadingCoeff)
        (hm := by rw [natDegree_X_pow_sub_C hr1 a]; exact hr1)
        (∑ q : Fin r, monomial (σ := (restrictPowAlgEquiv σ s hσs).toAlgHom) (δ := 0) q.1
          (coeff g.1.toOre (s * q.1)))).toOre)).toOre = g.1.toOre
    have hlt_emb : (rightNucleusEmbedOre σ s hσs
        (∑ q : Fin r, monomial (σ := (restrictPowAlgEquiv σ s hσs).toAlgHom) (δ := 0) q.1
          (coeff g.1.toOre (s * q.1)))).natDegree <
        (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a).natDegree := by
      have hlt := (rightNucleusEmbedOre_eq_sum hσs hr1 hs1 hsum_deg).2
      rw [hsr] at hlt
      rwa [hdeg_f]
    rw [hinner, PetitAlgebra.toOre_ofOre, modByUnit_of_natDegree_lt hf hlt_emb, map_sum]
    ext n
    rw [finsetSum_coeff]
    by_cases hn : n < Module.finrank F K
    · by_cases hdiv : s ∣ n
      · obtain ⟨q, rfl⟩ := hdiv
        have hqr : q < r := by rw [← hsr] at hn; exact Nat.lt_of_mul_lt_mul_left hn
        rw [Finset.sum_eq_single ⟨q, hqr⟩ (fun q' _ hne ↦ by
          rw [rightNucleusEmbedOre_monomial, coeff_monomial, ite_eq_right]
          intro heq; exact hne (Fin.ext (Nat.mul_left_cancel hs1 heq)))
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem),
          rightNucleusEmbedOre_monomial, coeff_monomial]
        simp
      · rw [hmem_rn ⟨n, hn⟩ hdiv]
        exact Finset.sum_eq_zero fun q _ ↦ by
          rw [rightNucleusEmbedOre_monomial, coeff_monomial, ite_eq_right]
          intro heq; apply hdiv; rw [← heq]; exact dvd_mul_right s q.1
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hg_lt (not_lt.mp hn))]
      exact Finset.sum_eq_zero fun q _ ↦ by
        rw [rightNucleusEmbedOre_monomial, coeff_monomial, ite_eq_right]
        intro heq
        have hlt : s * q.1 < Module.finrank F K := by
          rw [← hsr]; exact Nat.mul_lt_mul_of_pos_left q.2 hs1
        omega
  map_mul' y₁ y₂ := Subtype.ext <| PetitAlgebra.ext <| by
    have hσs := pow_finrank_fixedField_mem_galoisStabilizer hgen ha
    have hst := galoisStabilizer_structure hgen ha
    set s := Module.finrank F (IntermediateField.fixedField (galoisStabilizer F a))
    set r := Module.finrank (IntermediateField.fixedField (galoisStabilizer F a)) K
    have hsr : s * r = Module.finrank F K := hst.1
    have hs1 : 1 ≤ s := by have := hst.2.2.1; omega
    have hr1 : 1 ≤ r := hst.2.1
    have hdeg_fE : (X (σ := (restrictPowAlgEquiv σ s hσs).toAlgHom) (δ := 0) ^ r - C a).natDegree =
        r := natDegree_X_pow_sub_C hr1 a
    have hdeg_f : (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a).natDegree =
        Module.finrank F K := natDegree_X_pow_sub_C (by omega) a
    have hy₁_ore : (PetitAlgebra.ofOre (hf := hf) (hm := hm)
        (rightNucleusEmbedOre σ s hσs y₁.toOre)).toOre = rightNucleusEmbedOre σ s hσs y₁.toOre := by
      have hy₁_lt : y₁.toOre.natDegree < r := by
        have := y₁.natDegree_toOre_lt; rwa [hdeg_fE] at this
      rw [PetitAlgebra.toOre_ofOre, modByUnit_of_natDegree_lt hf
        (by rw [hdeg_f, ← hsr]; exact (rightNucleusEmbedOre_eq_sum hσs hr1 hs1 hy₁_lt).2)]
    have hy₂_ore : (PetitAlgebra.ofOre (hf := hf) (hm := hm)
        (rightNucleusEmbedOre σ s hσs y₂.toOre)).toOre = rightNucleusEmbedOre σ s hσs y₂.toOre := by
      have hy₂_lt : y₂.toOre.natDegree < r := by
        have := y₂.natDegree_toOre_lt; rwa [hdeg_fE] at this
      rw [PetitAlgebra.toOre_ofOre, modByUnit_of_natDegree_lt hf
        (by rw [hdeg_f, ← hsr]; exact (rightNucleusEmbedOre_eq_sum hσs hr1 hs1 hy₂_lt).2)]
    have hf_map : rightNucleusEmbedOre σ s hσs
        (X (σ := (restrictPowAlgEquiv σ s hσs).toAlgHom) (δ := 0) ^ r - C a) =
        X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a := by
      rw [map_sub, map_pow, rightNucleusEmbedOre_X, rightNucleusEmbedOre_C, ← pow_mul, hsr]
    have hdiv_embed : ∀ p : OreExtension (restrictPowAlgEquiv σ s hσs).toAlgHom 0,
        modByUnit (rightNucleusEmbedOre σ s hσs p) hf =
          rightNucleusEmbedOre σ s hσs (modByUnit p
            (monic_X_pow_sub_C hr1 a).isUnit_leadingCoeff) := fun p ↦ by
      have hp_eq : rightNucleusEmbedOre σ s hσs p =
          rightNucleusEmbedOre σ s hσs (divByUnit p
            (monic_X_pow_sub_C hr1 a).isUnit_leadingCoeff) *
              (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a) +
            rightNucleusEmbedOre σ s hσs (modByUnit p
              (monic_X_pow_sub_C hr1 a).isUnit_leadingCoeff) := by
        conv_lhs =>
          rw [(divByUnit_mul_add_modByUnit p (monic_X_pow_sub_C hr1 a).isUnit_leadingCoeff).symm,
            map_add, map_mul, hf_map]
      have hrem_deg : rightNucleusEmbedOre σ s hσs
            (modByUnit p (monic_X_pow_sub_C hr1 a).isUnit_leadingCoeff) = 0 ∨
          (rightNucleusEmbedOre σ s hσs
            (modByUnit p (monic_X_pow_sub_C hr1 a).isUnit_leadingCoeff)).natDegree <
            (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a).natDegree :=
        (modByUnit_eq_zero_or_natDegree_lt p
          (monic_X_pow_sub_C hr1 a).isUnit_leadingCoeff).imp (fun h0 ↦ by rw [h0, map_zero])
          (fun hlt ↦ by rw [hdeg_f, ← hsr]; exact (rightNucleusEmbedOre_eq_sum hσs hr1 hs1
            (by rwa [hdeg_fE] at hlt)).2)
      exact (eq_divByUnit_and_modByUnit_of_eq hf hp_eq hrem_deg).2.symm
    change (PetitAlgebra.ofOre (hf := hf) (hm := hm)
        (rightNucleusEmbedOre σ s hσs (y₁ * y₂).toOre)).toOre =
      (PetitAlgebra.ofOre (hf := hf) (hm := hm) (rightNucleusEmbedOre σ s hσs y₁.toOre) *
        PetitAlgebra.ofOre (hf := hf) (hm := hm) (rightNucleusEmbedOre σ s hσs y₂.toOre)).toOre
    rw [PetitAlgebra.toOre_ofOre]
    conv_rhs => rw [PetitAlgebra.toOre_mul, hy₁_ore, hy₂_ore]
    conv_lhs => rw [PetitAlgebra.toOre_mul, ← hdiv_embed, modByUnit_modByUnit, map_mul]
  map_add' y₁ y₂ := Subtype.ext <| PetitAlgebra.ext <| by
    simp only [AddMemClass.coe_add, PetitAlgebra.toOre_add, PetitAlgebra.toOre_ofOre, map_add,
      modByUnit_add]

/-- **Right Nucleus Subfield Equivalence**: in a cyclic Galois extension `K / F` of degree
`m = Module.finrank F K ≥ 2` generated by `σ`, for `a ∉ F`, let `H = galoisStabilizer F a`,
`E = IntermediateField.fixedField H`, `s = Module.finrank F E`, `r = Module.finrank E K`
(so `m = s * r`). Then `NonAssocRing.rightNucleus` of `PetitAlgebra` for `X ^ m - C a` is
ring-isomorphic to `PetitAlgebra` for `X ^ r - C a` over `σ ^ s : K ≃ₐ[E] K`. -/
@[expose] def rightNucleusEquivSubfieldPetit [FiniteDimensional F K] [IsGalois F K] {σ : K ≃ₐ[F] K}
    (hgen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ) (hm2 : 2 ≤ Module.finrank F K) {a : K}
    (ha : a ∉ Set.range (algebraMap F K))
    (hf : IsUnit (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a).leadingCoeff)
    (hm : 1 ≤ (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a).natDegree) :
    let s := Module.finrank F (IntermediateField.fixedField (galoisStabilizer F a))
    let r := Module.finrank (IntermediateField.fixedField (galoisStabilizer F a)) K
    let τ := restrictPowAlgEquiv σ s (pow_finrank_fixedField_mem_galoisStabilizer hgen ha)
    have hr1 : 1 ≤ r := Module.finrank_pos
    have hfE : IsUnit (X (σ := τ.toAlgHom) (δ := 0) ^ r - C a).leadingCoeff :=
      (monic_X_pow_sub_C hr1 a).isUnit_leadingCoeff
    have hmE : 1 ≤ (X (σ := τ.toAlgHom) (δ := 0) ^ r - C a).natDegree := by
      rw [natDegree_X_pow_sub_C hr1 a]; exact hr1
    NonAssocRing.rightNucleus (PetitAlgebra hf hm) ≃+* PetitAlgebra hfE hmE :=
  (rightNucleusSubfieldEquiv hgen hm2 ha hf hm).symm

@[simp, grind =]
theorem rightNucleusEquivSubfieldPetit_symm_apply [FiniteDimensional F K] [IsGalois F K]
    {σ : K ≃ₐ[F] K} (hgen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ)
    (hm2 : 2 ≤ Module.finrank F K) {a : K} (ha : a ∉ Set.range (algebraMap F K))
    (hf : IsUnit (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a).leadingCoeff)
    (hm : 1 ≤ (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a).natDegree)
    (y : PetitAlgebra
      ((monic_X_pow_sub_C (σ := (restrictPowAlgEquiv σ _
        (pow_finrank_fixedField_mem_galoisStabilizer hgen ha)).toAlgHom) (δ := 0)
        (Module.finrank_pos (R := IntermediateField.fixedField (galoisStabilizer F a)) (M := K))
        a).isUnit_leadingCoeff)
      (by
        rw [natDegree_X_pow_sub_C
          (Module.finrank_pos (R := IntermediateField.fixedField (galoisStabilizer F a))
            (M := K)) a]
        exact Module.finrank_pos)) :
    (((rightNucleusEquivSubfieldPetit hgen hm2 ha hf hm).symm y :
        NonAssocRing.rightNucleus (PetitAlgebra hf hm)) : PetitAlgebra hf hm).toOre =
      rightNucleusEmbedOre σ _ (pow_finrank_fixedField_mem_galoisStabilizer hgen ha) y.toOre := by
  have hval : (((rightNucleusEquivSubfieldPetit hgen hm2 ha hf hm).symm y :
      NonAssocRing.rightNucleus (PetitAlgebra hf hm)) : PetitAlgebra hf hm) =
    PetitAlgebra.ofOre (rightNucleusEmbedOre σ _
      (pow_finrank_fixedField_mem_galoisStabilizer hgen ha) y.toOre) := rfl
  have hst := galoisStabilizer_structure hgen ha
  have hr1 : 1 ≤ Module.finrank (IntermediateField.fixedField (galoisStabilizer F a)) K := hst.2.1
  have hs1 : 1 ≤ Module.finrank F (IntermediateField.fixedField (galoisStabilizer F a)) := by omega
  have hy_lt : y.toOre.natDegree <
      Module.finrank (IntermediateField.fixedField (galoisStabilizer F a)) K := by
    have := y.natDegree_toOre_lt
    rwa [natDegree_X_pow_sub_C hr1 a] at this
  rw [hval, PetitAlgebra.toOre_ofOre, modByUnit_of_natDegree_lt hf (by
    rw [natDegree_X_pow_sub_C (by omega) a, ← hst.1]
    exact (rightNucleusEmbedOre_eq_sum
      (pow_finrank_fixedField_mem_galoisStabilizer hgen ha) hr1 hs1 hy_lt).2)]

/-- Under `rightNucleusEquivSubfieldPetit`, constants `toPetitC d` (and in particular `E`-scalars)
map identically between the right nucleus and the subfield Petit algebra. -/
theorem rightNucleusEquivSubfieldPetit_toPetitC [FiniteDimensional F K] [IsGalois F K]
    {σ : K ≃ₐ[F] K} (hgen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ)
    (hm2 : 2 ≤ Module.finrank F K) {a : K} (ha : a ∉ Set.range (algebraMap F K))
    (hf : IsUnit (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a).leadingCoeff)
    (hm : 1 ≤ (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a).natDegree) (d : K) :
    ((rightNucleusEquivSubfieldPetit hgen hm2 ha hf hm).symm (PetitAlgebra.toPetitC d) :
        PetitAlgebra hf hm) = PetitAlgebra.toPetitC d := by
  apply PetitAlgebra.ext
  rw [rightNucleusEquivSubfieldPetit_symm_apply, PetitAlgebra.toOre_toPetitC,
    PetitAlgebra.toOre_toPetitC, rightNucleusEmbedOre_C]

/-- **Right Nucleus for Prime-Degree Cyclic Galois Binomials**: when `m = Module.finrank F K` is
prime and `a ∉ F`, `NonAssocRing.rightNucleus` of `PetitAlgebra` for `X ^ m - C a` coincides with
the range of `PetitAlgebra.toPetitC`. -/
theorem rightNucleus_eq_range_toPetitC_of_prime [FiniteDimensional F K] [IsGalois F K]
    {σ : K ≃ₐ[F] K} (hgen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ)
    (hp : (Module.finrank F K).Prime) {a : K} (ha : a ∉ Set.range (algebraMap F K))
    (hf : IsUnit (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a).leadingCoeff)
    (hm : 1 ≤ (X (σ := σ.toAlgHom) (δ := 0) ^ Module.finrank F K - C a).natDegree) :
    ∀ g : PetitAlgebra hf hm,
      g ∈ NonAssocRing.rightNucleus (PetitAlgebra hf hm) ↔
        ∃ c : K, PetitAlgebra.toPetitC c = g := by
  have hm2 : 2 ≤ Module.finrank F K := hp.two_le
  obtain ⟨hsr, hr1, hs2, _⟩ := galoisStabilizer_structure hgen ha
  set s := Module.finrank F (IntermediateField.fixedField (galoisStabilizer F a))
  set r := Module.finrank (IntermediateField.fixedField (galoisStabilizer F a)) K
  have hr_eq : r = 1 := by
    rcases (Nat.dvd_prime hp).mp ⟨r, hsr.symm⟩ with hs1 | hsm
    · omega
    · rw [hsm] at hsr; nlinarith
  intro g
  constructor
  · intro hg
    let y := rightNucleusEquivSubfieldPetit hgen hm2 ha hf hm ⟨g, hg⟩
    have hy_deg0 : y.toOre.natDegree = 0 := by
      have := y.natDegree_toOre_lt; rw [natDegree_X_pow_sub_C hr1 a, hr_eq] at this; omega
    have hyC : y = PetitAlgebra.toPetitC (coeff y.toOre 0) := PetitAlgebra.ext (by
      rw [PetitAlgebra.toOre_toPetitC]
      exact eq_C_coeff_zero_of_natDegree_eq_zero hy_deg0)
    have hsymm := congrArg Subtype.val
      ((rightNucleusEquivSubfieldPetit hgen hm2 ha hf hm).symm_apply_apply ⟨g, hg⟩)
    change (((rightNucleusEquivSubfieldPetit hgen hm2 ha hf hm).symm y :
        NonAssocRing.rightNucleus (PetitAlgebra hf hm)) : PetitAlgebra hf hm) = g at hsymm
    rw [hyC, rightNucleusEquivSubfieldPetit_toPetitC] at hsymm
    exact ⟨coeff y.toOre 0, hsymm⟩
  · rintro ⟨c, rfl⟩
    rw [mem_rightNucleus_X_pow_sub_C_iff hm2 a]
    intro j
    by_cases hj : j.1 = 0
    · rw [hj, Function.iterate_zero_apply, PetitAlgebra.toOre_toPetitC, coeff_C]
      simp only [↓reduceIte, iterate_finrank_eq_self hgen]
      exact mul_comm c a
    · rw [PetitAlgebra.toOre_toPetitC, coeff_C]
      simp [hj]

private lemma rightNucleus_eq_range_toPetitC_of_eq [FiniteDimensional F K] [IsGalois F K]
    {σ : K ≃ₐ[F] K} (hgen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ) {m : ℕ}
    (hm_eq : Module.finrank F K = m) (hp : m.Prime) {a : K} (ha : a ∉ Set.range (algebraMap F K))
    (hf : IsUnit (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a).leadingCoeff)
    (hm : 1 ≤ (X (σ := σ.toAlgHom) (δ := 0) ^ m - C a).natDegree) :
    ∀ g : PetitAlgebra hf hm,
      g ∈ NonAssocRing.rightNucleus (PetitAlgebra hf hm) ↔
        ∃ c : K, PetitAlgebra.toPetitC c = g := by
  subst hm_eq
  exact rightNucleus_eq_range_toPetitC_of_prime hgen hp ha hf hm

end GaloisRightNucleus

/-! ### 3. Concrete division-ring, irreducibility, and nuclei witnesses -/

section Witnesses

open scoped Quaternion

private lemma finite_and_finrank_real_complex :
    FiniteDimensional ℝ ℂ ∧ Module.finrank ℝ ℂ = 2 :=
  ⟨Module.Finite.of_basis Complex.basisOneI,
    by rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]⟩

private lemma isGalois_real_complex : IsGalois ℝ ℂ := by
  have : FiniteDimensional ℝ ℂ := finite_and_finrank_real_complex.1
  apply IsGalois.of_card_aut_eq_finrank ℝ ℂ
  have hbij : Function.Bijective (fun b : Bool ↦ if b then Complex.conjAe else 1 :
      Bool → (ℂ ≃ₐ[ℝ] ℂ)) := by
    refine ⟨fun b₁ b₂ h ↦ ?_, fun τ ↦ ?_⟩
    · cases b₁ <;> cases b₂
      · rfl
      · exfalso; simp only [ite_true] at h
        have hI := congrArg (fun f : ℂ ≃ₐ[ℝ] ℂ ↦ (f Complex.I).im) h; norm_num at hI
      · exfalso; simp only [ite_true] at h
        have hI := congrArg (fun f : ℂ ≃ₐ[ℝ] ℂ ↦ (f Complex.I).im) h; norm_num at hI
      · rfl
    · rcases Complex.real_algHom_eq_id_or_conj τ.toAlgHom with hid | hconj
      · exact ⟨false, AlgEquiv.ext fun z ↦ by simpa using (AlgHom.congr_fun hid z).symm⟩
      · exact ⟨true, AlgEquiv.ext fun z ↦ by simpa using (AlgHom.congr_fun hconj z).symm⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hbij).symm, Nat.card_eq_fintype_card, Fintype.card_bool,
    finite_and_finrank_real_complex.2]

private lemma complex_conjAe_gen : ∀ τ : ℂ ≃ₐ[ℝ] ℂ, τ ∈ Subgroup.zpowers Complex.conjAe := by
  intro τ
  rcases Complex.real_algHom_eq_id_or_conj τ.toAlgHom with hid | hconj
  · have h1 : τ = 1 := AlgEquiv.ext fun z ↦ by simpa using AlgHom.congr_fun hid z
    rw [h1]; exact Subgroup.one_mem _
  · have hc : τ = Complex.conjAe := AlgEquiv.ext fun z ↦ by simpa using AlgHom.congr_fun hconj z
    rw [hc]; exact Subgroup.mem_zpowers _

/-- Positive witness over `ℂ / ℝ`: `f = X ^ 2 - C I` in `ℂ[X; conj, 0]` is irreducible, its
Petit algebra is a nonassociative division ring, all three nuclei coincide with `range toPetitC`
(isomorphic to `ℂ`), and its associative center equals `toPetitC '' ℝ`. -/
theorem irreducible_and_isDivisionRing_complex_conj_X_sq_sub_I :
    let f : OreExtension Complex.conjAe.toAlgHom 0 := X ^ 2 - C Complex.I
    have hf : IsUnit f.leadingCoeff := (monic_X_pow_sub_C (by omega) Complex.I).isUnit_leadingCoeff
    have hm : 1 ≤ f.natDegree := by rw [natDegree_X_pow_sub_C (by omega)]; omega
    Irreducible f ∧ NonAssocRing.IsDivisionRing (PetitAlgebra hf hm) ∧
      (∀ x : PetitAlgebra hf hm,
        x ∈ NonAssocRing.leftNucleus (PetitAlgebra hf hm) ↔ ∃ r : ℂ, PetitAlgebra.toPetitC r = x) ∧
      (∀ x : PetitAlgebra hf hm,
        x ∈ NonAssocRing.middleNucleus (PetitAlgebra hf hm) ↔
          ∃ r : ℂ, PetitAlgebra.toPetitC r = x) ∧
      (∀ x : PetitAlgebra hf hm,
        x ∈ NonAssocRing.rightNucleus (PetitAlgebra hf hm) ↔ ∃ r : ℂ, PetitAlgebra.toPetitC r = x) ∧
      (NonAssocRing.assocCenter (PetitAlgebra hf hm) : Set (PetitAlgebra hf hm)) =
        {PetitAlgebra.toPetitC (algebraMap ℝ ℂ c) | c : ℝ} := by
  intro f hf hm
  have : FiniteDimensional ℝ ℂ := finite_and_finrank_real_complex.1
  have : IsGalois ℝ ℂ := isGalois_real_complex
  have hfin : Module.finrank ℝ ℂ = 2 := finite_and_finrank_real_complex.2
  have hm2 : 2 ≤ f.natDegree := by rw [natDegree_X_pow_sub_C (by omega)]
  have ha_not : Complex.I ∉ Set.range (algebraMap ℝ ℂ) := by
    rintro ⟨r, hr⟩; have him := congrArg Complex.im hr; norm_num at him
  have hnot_inv : ¬ IsRightInvariant f :=
    not_isRightInvariant_X_pow_sub_C_of_map_ne (by omega) (fun h ↦ by
      have him := congrArg Complex.im h; norm_num at him)
  have hirr : Irreducible f := by
    simpa only [hfin] using
      irreducible_X_pow_sub_C_of_adjoin_eq_top Complex.conjAe complex_conjAe_gen
        (by omega) Complex.adjoin_I
  refine ⟨hirr, (isDivisionRing_petitAlgebra_iff_irreducible hf hm).mpr hirr,
    leftNucleus_eq_range_toPetitC hf hm hm2 hnot_inv,
    middleNucleus_eq_range_toPetitC hf hm hm2 hnot_inv,
    rightNucleus_eq_range_toPetitC_of_eq complex_conjAe_gen hfin Nat.prime_two ha_not hf hm,
    assocCenter_petitAlgebra_X_pow_sub_C complex_conjAe_gen (by omega) ha_not hf hm⟩

/-- Negative witness over `ℂ / ℝ`: `f = X ^ 2 - C 1` in `ℂ[X; conj, 0]` is right invariant and
reducible (`normPower conj 0 1 2 = 1`), so its Petit algebra is associative and not a division ring.
-/
theorem isRightInvariant_and_not_irreducible_complex_conj_X_sq_sub_one :
    let f : OreExtension Complex.conjAe.toAlgHom 0 := X ^ 2 - C (1 : ℂ)
    have hf : IsUnit f.leadingCoeff := (monic_X_pow_sub_C (by omega) (1 : ℂ)).isUnit_leadingCoeff
    have hm : 1 ≤ f.natDegree := by rw [natDegree_X_pow_sub_C (by omega)]; omega
    IsRightInvariant f ∧ ¬ Irreducible f ∧ ¬ NonAssocRing.IsDivisionRing (PetitAlgebra hf hm) := by
  intro f hf hm
  have : FiniteDimensional ℝ ℂ := finite_and_finrank_real_complex.1
  have hinv : IsRightInvariant f :=
    (isRightInvariant_X_pow_sub_C_iff_field (by omega) (1 : ℂ)).mpr
      (Or.inr ⟨fun z ↦ by simp [Function.iterate_succ_apply'], by simp⟩)
  have hnot_irr : ¬ Irreducible f := by
    rw [irreducible_X_pow_sub_C_iff_of_prime_or_le_three Complex.conjAe one_ne_zero
      (Or.inl (Or.inl rfl))]
    push Not; exact ⟨1, by simp [normPower_succ]⟩
  exact ⟨hinv, hnot_irr, by rwa [isDivisionRing_petitAlgebra_iff_irreducible hf hm]⟩

/-- Finite-field witness via Steele's theorem: over `F = ZMod 2` and `K = GaloisField 2 2`
(a quadratic Galois extension with Frobenius generator `σ`), any `a ∈ K \ F` yields an
irreducible binomial `X ^ 2 - C a` whose Petit algebra is a finite nonassociative division ring
with all three nuclei equal to `range toPetitC` and associative center `toPetitC '' F`. -/
theorem isDivisionRing_and_nuclei_galoisField_two_two :
    ∃ (σ : GaloisField 2 2 ≃ₐ[ZMod 2] GaloisField 2 2) (a : GaloisField 2 2),
      let f : OreExtension σ.toAlgHom 0 := X ^ 2 - C a
      have hf : IsUnit f.leadingCoeff := (monic_X_pow_sub_C (by omega) a).isUnit_leadingCoeff
      have hm : 1 ≤ f.natDegree := by rw [natDegree_X_pow_sub_C (by omega)]; omega
      ¬ IsRightInvariant f ∧ Irreducible f ∧ NonAssocRing.IsDivisionRing (PetitAlgebra hf hm) ∧
        (NonAssocRing.assocCenter (PetitAlgebra hf hm) : Set (PetitAlgebra hf hm)) =
          {PetitAlgebra.toPetitC (algebraMap (ZMod 2) (GaloisField 2 2) c) | c : ZMod 2} ∧
        (∀ x : PetitAlgebra hf hm,
          x ∈ NonAssocRing.rightNucleus (PetitAlgebra hf hm) ↔
            ∃ r : GaloisField 2 2, PetitAlgebra.toPetitC r = x) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := ZMod 2
  let K := GaloisField 2 2
  have : Fintype K := Fintype.ofFinite K
  have hm_rank : Module.finrank F K = 2 := GaloisField.finrank 2 (by decide)
  let σ : K ≃ₐ[F] K := FiniteField.frobeniusAlgEquivOfAlgebraic F K
  have hgen : ∀ τ : K ≃ₐ[F] K, τ ∈ Subgroup.zpowers σ := fun τ ↦ by
    obtain ⟨⟨i, _⟩, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F K).2 τ
    exact Subgroup.mem_zpowers_iff.mpr ⟨i, by simpa using hi⟩
  have hex_a : ∃ a : K, a ∉ Set.range (algebraMap F K) := by
    by_contra hall; push Not at hall
    have hle := Fintype.card_le_of_surjective (algebraMap F K) hall
    have hK_card : Fintype.card K = 4 := by
      have := GaloisField.card 2 2 (by decide : 2 ≠ 0)
      rwa [Nat.card_eq_fintype_card] at this
    have hF_card : Fintype.card F = 2 := ZMod.card 2
    omega
  obtain ⟨a, ha⟩ := hex_a
  have hadj : Algebra.adjoin F ({a} : Set K) = ⊤ := by
    rw [PaperLib.Algebra.adjoin_singleton_eq_top_iff_forall_intermediateField]
    intro L haL
    have h1_lt : 1 < Module.finrank F L := by
      by_contra hle
      have hL1 : Module.finrank F L = 1 := by
        have := Module.finrank_pos (R := F) (M := L); omega
      rw [IntermediateField.finrank_eq_one_iff.mp hL1] at haL
      exact ha (IntermediateField.mem_bot.mp haL)
    have hm_mul := Module.finrank_mul_finrank F L K
    rw [hm_rank] at hm_mul
    have hdvd : Module.finrank F L ∣ 2 := ⟨Module.finrank L K, hm_mul.symm⟩
    have hL2 : Module.finrank F L = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left (by omega)
    exact IntermediateField.eq_of_le_of_finrank_eq le_top
      (by rw [IntermediateField.finrank_top', hL2, hm_rank])
  refine ⟨σ, a, ?_⟩
  intro f hf hm
  have hnot_inv := not_isRightInvariant_X_pow_sub_C_of_map_ne (σ := σ.toAlgHom) (m := 2) (by omega)
    (map_ne_of_not_mem_range_algebraMap hgen ha)
  have hirr : Irreducible f := by
    simpa only [hm_rank] using
      irreducible_X_pow_sub_C_of_adjoin_eq_top σ hgen (by omega) hadj
  refine ⟨hnot_inv, hirr, (isDivisionRing_petitAlgebra_iff_irreducible hf hm).mpr hirr,
    assocCenter_petitAlgebra_X_pow_sub_C hgen (by omega) ha hf hm,
    rightNucleus_eq_range_toPetitC_of_eq hgen hm_rank Nat.prime_two ha hf hm⟩

/-- Division-ring sharpness witness: over `ℍ[ℚ]` with conjugation twist `σ d = (1 + i) d (1 + i)⁻¹`
and `a = (1 + i)^2 = 2i`, `X ^ 2 - C a` is right invariant even though `a ≠ 0`, `a` is not
central, and `σ^[2] ≠ id`. -/
theorem exists_isRightInvariant_X_pow_sub_C_quaternion_rat :
    ∃ (σ : ℍ[ℚ] →ₐ[ℚ] ℍ[ℚ]) (a : ℍ[ℚ]),
      IsRightInvariant (X (σ := σ) (δ := 0) ^ 2 - C a) ∧
        a ≠ 0 ∧ (∃ d : ℍ[ℚ], d * a ≠ a * d) ∧ (∃ d : ℍ[ℚ], (σ : ℍ[ℚ] → ℍ[ℚ])^[2] d ≠ d) := by
  let u : ℍ[ℚ] := ⟨1, 1, 0, 0⟩
  have hu_ne : u ≠ 0 := by intro h0; have := congrArg (fun x : ℍ[ℚ] ↦ x.re) h0; norm_num [u] at this
  let uUnit : (ℍ[ℚ])ˣ := Units.mk0 u hu_ne
  let σ : ℍ[ℚ] →ₐ[ℚ] ℍ[ℚ] :=
    { toFun := fun d ↦ (uUnit : ℍ[ℚ]) * d * (↑uUnit⁻¹ : ℍ[ℚ])
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp only [mul_assoc, Units.inv_mul_cancel_left]
      map_zero' := by simp
      map_add' := fun _ _ ↦ by rw [mul_add, add_mul]
      commutes' := fun q ↦ by
        rw [← Algebra.commutes q (uUnit : ℍ[ℚ]), mul_assoc, Units.mul_inv, mul_one] }
  let a : ℍ[ℚ] := (uUnit : ℍ[ℚ]) * (uUnit : ℍ[ℚ])
  have hσa : σ a = a := by
    simp only [σ, a, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    simp only [mul_assoc, Units.mul_inv, mul_one]
  have hσ2 : ∀ d : ℍ[ℚ], (σ : ℍ[ℚ] → ℍ[ℚ])^[2] d * a = a * d := fun d ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    simp only [σ, a, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have hnot_comm : ∃ d : ℍ[ℚ], d * a ≠ a * d := ⟨⟨0, 0, 1, 0⟩, fun h ↦ by
    have hk := congrArg (fun x : ℍ[ℚ] ↦ x.imK) h; norm_num [a, uUnit, u] at hk⟩
  have hnot_id : ∃ d : ℍ[ℚ], (σ : ℍ[ℚ] → ℍ[ℚ])^[2] d ≠ d := ⟨⟨0, 0, 1, 0⟩, fun h ↦ by
    have hcomm : (⟨0, 0, 1, 0⟩ : ℍ[ℚ]) * a = a * ⟨0, 0, 1, 0⟩ := by
      rw [← hσ2 ⟨0, 0, 1, 0⟩, h]
    have hk := congrArg (fun x : ℍ[ℚ] ↦ x.imK) hcomm; norm_num [a, uUnit, u] at hk⟩
  exact ⟨σ, a, (isRightInvariant_X_pow_sub_C_iff (by omega) a).mpr ⟨hσa, hσ2⟩,
    mul_ne_zero hu_ne hu_ne, hnot_comm, hnot_id⟩

end Witnesses

end OreExtension

end PaperLib
