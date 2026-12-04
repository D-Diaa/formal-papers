/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Sphere.ThricePuncturedSphere.BelyiPair.Basic

/-!
# Isomorphism Invariance, Riemann–Hurwitz, Shabat Trees, and Clean Belyi Pairs

This module proves isomorphism invariance of all intrinsic numerical invariants and structural
predicates on `TauCeti.AnalyticBelyiPair.{u}`, establishes the analytic Riemann–Hurwitz formula
and the identification of `totalRamification` with both the branch-fiber local-multiplicity sum
and the global `RiemannSurface.ramificationDegree`, characterizes genus-zero analytic Belyi pairs
via a four-way equivalence (`genus_eq_zero_tfae`), and derives the Shabat plane-tree
characterizations and Euler's polyhedral formula (`V - E + F = χ`) for clean dessins.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `PaperLib.AnalyticBelyiPair.Iso.cycleCounts_eq`, `orbitCountZero_eq`, `orbitCountOne_eq`,
  `orbitCountInf_eq`, `eulerChar_eq`, `genus_eq`, `totalRamification_eq`, `orderTriple_eq`,
  `orbifoldEulerChar_eq`, `geometryType_eq`, `conjAutMulEquiv`, `natCard_iso_eq`,
  `isRegular_iff`, `isUniformlyRamified_iff`, `isShabatPolynomial_iff`, `isPlaneTree_iff`,
  `isPreclean_iff`, `isClean_iff`: isomorphism invariance of invariants, automorphism groups, and
  structural predicates on `TauCeti.AnalyticBelyiPair.{u}`.
* `PaperLib.AnalyticBelyiPair.eulerChar_eq_two_sub_two_mul_genus`,
  `eulerChar_eq_two_mul_degree_sub_totalRamification`, `totalRamification_eq`,
  `totalRamification_eq_sum_fiber_localMultiplicity_sub_one`,
  `totalRamification_eq_ramificationDegree`, `genus_eq_zero_iff_eulerChar_eq_two`,
  `genus_eq_zero_iff_totalRamification`, `genus_eq_zero_iff_sum_orbitCount`,
  `genus_eq_zero_tfae`: analytic Riemann–Hurwitz and genus-zero characterizations.
* `PaperLib.AnalyticBelyiPair.IsShabatPolynomial.orbitCount_add_two_mul_genus`,
  `isPlaneTree_iff_isShabatPolynomial_and_orbitCount_add`,
  `isPlaneTree_iff_isShabatPolynomial_and_sub_add`, `IsClean.two_mul_orbitCountOne`,
  `IsClean.even_degree`, `IsClean.eulerChar_eq`: Shabat plane trees and Euler's polyhedral
  formula for clean Belyi pairs.

## References

* O. Forster, *Lectures on Riemann Surfaces* (1981), Graduate Texts in Mathematics 81,
  Springer-Verlag, DOI 10.1007/978-1-4612-5961-9.
* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants* (2011), Cambridge University Press, DOI 10.1017/cbo9781139048910.
* A. Hurwitz, *Ueber Riemann'sche Flächen mit gegebenen Verzweigungspunkten*, Mathematische
  Annalen 39 (1891), 1–60, DOI 10.1007/bf01199469.

## Tags

Riemann-Hurwitz, Belyi pair, Shabat polynomial, plane tree, clean dessin, isomorphism invariance
-/

public section

open Function OnePoint TauCeti

namespace PaperLib

namespace AnalyticBelyiPair

open RiemannSurface ThricePuncturedSphere

universe u

/-! ### Isomorphism invariance -/

namespace Iso

variable {P Q : TauCeti.AnalyticBelyiPair.{u}}

private theorem isoClass_eq_of_iso (e : P.Iso Q) :
    Q.isoClass =
      .mk (TauCeti.PermutationTriple.transport (finCongr e.degree_eq)
        (P.isCoveringMap_restrict.monodromyTriple
          (P.nonempty_restrict_preimage_singleton_equiv basePt).some)) := by
  set ν := (P.nonempty_restrict_preimage_singleton_equiv basePt).some
  obtain ⟨νQ⟩ := Q.nonempty_restrict_preimage_singleton_equiv basePt
  rw [Q.isoClass_eq νQ, e.isoClass_monodromyTriple_eq (ν.trans (finCongr e.degree_eq)) νQ]
  apply congrArg TauCeti.PermutationTriple.IsoClass.mk
  apply TauCeti.PermutationTriple.ext_of_two
  · rw [IsCoveringMap.monodromyTriple_σ0, TauCeti.PermutationTriple.transport_apply_σ0,
      IsCoveringMap.monodromyTriple_σ0]; ext x; simp [Equiv.permCongr_apply]
  · rw [IsCoveringMap.monodromyTriple_σ1, TauCeti.PermutationTriple.transport_apply_σ1,
      IsCoveringMap.monodromyTriple_σ1]; ext x; simp [Equiv.permCongr_apply]

/-- Isomorphic analytic Belyi pairs have equal ordered branch-point cycle counts. -/
theorem cycleCounts_eq (e : P.Iso Q) : cycleCounts P = cycleCounts Q := by
  rw [cycleCounts_eq_isoClass Q, isoClass_eq_of_iso e, PermutationTriple.IsoClass.cycleCounts_mk,
    TauCeti.PermutationTriple.cycleCounts_transport, ← AnalyticBelyiPair.cycleCounts_eq P]

/-- Isomorphic analytic Belyi pairs have the same number of points over `0`. -/
theorem orbitCountZero_eq (e : P.Iso Q) : orbitCountZero P = orbitCountZero Q :=
  congrArg Prod.fst (cycleCounts_eq e)

/-- Isomorphic analytic Belyi pairs have the same number of points over `1`. -/
theorem orbitCountOne_eq (e : P.Iso Q) : orbitCountOne P = orbitCountOne Q :=
  congrArg (fun p ↦ p.2.1) (cycleCounts_eq e)

/-- Isomorphic analytic Belyi pairs have the same number of points over `∞`. -/
theorem orbitCountInf_eq (e : P.Iso Q) : orbitCountInf P = orbitCountInf Q :=
  congrArg (fun p ↦ p.2.2) (cycleCounts_eq e)

/-- Isomorphic analytic Belyi pairs have the same Euler characteristic. -/
theorem eulerChar_eq (e : P.Iso Q) : eulerChar P = eulerChar Q := by
  rw [eulerChar_eq_isoClass Q, isoClass_eq_of_iso e, PermutationTriple.IsoClass.eulerChar_mk,
    TauCeti.PermutationTriple.eulerChar_transport, ← AnalyticBelyiPair.eulerChar_eq P]

/-- Isomorphic analytic Belyi pairs have the same genus. -/
theorem genus_eq (e : P.Iso Q) : genus P = genus Q := by
  rw [genus_eq_isoClass Q, isoClass_eq_of_iso e, PermutationTriple.IsoClass.genus_mk,
    TauCeti.PermutationTriple.genus_transport, ← AnalyticBelyiPair.genus_eq P]

/-- Isomorphic analytic Belyi pairs have the same total ramification. -/
theorem totalRamification_eq (e : P.Iso Q) : totalRamification P = totalRamification Q := by
  rw [totalRamification_eq_isoClass Q, isoClass_eq_of_iso e,
    PermutationTriple.IsoClass.totalRamification_mk,
    TauCeti.PermutationTriple.totalRamification_transport,
    ← totalRamification_eq_monodromyTriple P]

/-- Isomorphic analytic Belyi pairs have the same order triple. -/
theorem orderTriple_eq (e : P.Iso Q) : orderTriple P = orderTriple Q := by
  rw [orderTriple_eq_isoClass Q, isoClass_eq_of_iso e, PermutationTriple.IsoClass.orderTriple_mk,
    TauCeti.PermutationTriple.orderTriple_transport, ← AnalyticBelyiPair.orderTriple_eq P]

/-- Isomorphic analytic Belyi pairs have the same orbifold Euler characteristic. -/
theorem orbifoldEulerChar_eq (e : P.Iso Q) : orbifoldEulerChar P = orbifoldEulerChar Q := by
  rw [orbifoldEulerChar_eq_isoClass Q, isoClass_eq_of_iso e,
    PermutationTriple.IsoClass.orbifoldEulerChar_mk,
    PermutationTriple.orbifoldEulerChar_transport, ← AnalyticBelyiPair.orbifoldEulerChar_eq P]

/-- Isomorphic analytic Belyi pairs have the same geometry type. -/
theorem geometryType_eq (e : P.Iso Q) : geometryType P = geometryType Q := by
  rw [geometryType_eq_isoClass Q, isoClass_eq_of_iso e, PermutationTriple.IsoClass.geometryType_mk,
    TauCeti.PermutationTriple.geometryType_transport, ← AnalyticBelyiPair.geometryType_eq P]

/-- Conjugation by an isomorphism `e : P.Iso Q` gives a group isomorphism `P.Iso P ≃* Q.Iso Q`. -/
noncomputable def conjAutMulEquiv (e : P.Iso Q) : P.Iso P ≃* Q.Iso Q where
  toFun φ := e.symm.trans (φ.trans e)
  invFun ψ := e.trans (ψ.trans e.symm)
  left_inv φ := TauCeti.AnalyticBelyiPair.Iso.ext fun x ↦ by simp
  right_inv ψ := TauCeti.AnalyticBelyiPair.Iso.ext fun y ↦ by simp
  map_mul' φ₁ φ₂ := TauCeti.AnalyticBelyiPair.Iso.ext fun y ↦ by simp

/-- Pointwise evaluation of `conjAutMulEquiv e φ` on `Q.X`. -/
@[simp] theorem conjAutMulEquiv_apply (e : P.Iso Q) (φ : P.Iso P) (y : Q.X) :
    conjAutMulEquiv e φ y = e (φ (e.symm y)) := by
  change (e.symm.trans (φ.trans e)) y = e (φ (e.symm y)); simp

/-- Pointwise evaluation of `(conjAutMulEquiv e).symm ψ` on `P.X`. -/
@[simp] theorem conjAutMulEquiv_symm_apply (e : P.Iso Q) (ψ : Q.Iso Q) (x : P.X) :
    (conjAutMulEquiv e).symm ψ x = e.symm (ψ (e x)) := by
  change (e.trans (ψ.trans e.symm)) x = e.symm (ψ (e x)); simp

/-- Isomorphic analytic Belyi pairs have automorphism groups of equal cardinality. -/
theorem natCard_iso_eq (e : P.Iso Q) : Nat.card (P.Iso P) = Nat.card (Q.Iso Q) :=
  Nat.card_congr (conjAutMulEquiv e).toEquiv

/-- Isomorphism invariance of regularity for analytic Belyi pairs. -/
theorem isRegular_iff (e : P.Iso Q) : IsRegular P ↔ IsRegular Q := by
  rw [isRegular_iff_isoClass Q, isoClass_eq_of_iso e, PermutationTriple.IsoClass.isRegular_mk,
    PermutationTriple.isRegular_transport_iff, ← isRegular_iff_monodromyTriple P]

/-- Isomorphism invariance of uniform ramification for analytic Belyi pairs. -/
theorem isUniformlyRamified_iff (e : P.Iso Q) :
    IsUniformlyRamified P ↔ IsUniformlyRamified Q := by
  rw [isUniformlyRamified_iff_isoClass Q, isoClass_eq_of_iso e,
    PermutationTriple.IsoClass.isUniformlyRamified_mk,
    TauCeti.PermutationTriple.isUniformlyRamified_transport_iff,
    ← isUniformlyRamified_iff_monodromyTriple P]

/-- Isomorphism invariance of the Shabat polynomial property for analytic Belyi pairs. -/
theorem isShabatPolynomial_iff (e : P.Iso Q) :
    IsShabatPolynomial P ↔ IsShabatPolynomial Q := by
  rw [isShabatPolynomial_iff_isoClass Q, isoClass_eq_of_iso e,
    PermutationTriple.IsoClass.isPolynomialTriple_mk,
    TauCeti.PermutationTriple.isPolynomialTriple_transport_iff,
    ← isShabatPolynomial_iff_monodromyTriple P]

/-- Isomorphism invariance of the plane-tree property for analytic Belyi pairs. -/
theorem isPlaneTree_iff (e : P.Iso Q) : IsPlaneTree P ↔ IsPlaneTree Q := by
  rw [isPlaneTree_iff_isoClass Q, isoClass_eq_of_iso e, PermutationTriple.IsoClass.isPlaneTree_mk,
    TauCeti.PermutationTriple.isPlaneTree_transport_iff, ← isPlaneTree_iff_monodromyTriple P]

/-- Isomorphism invariance of pre-cleanliness for analytic Belyi pairs. -/
theorem isPreclean_iff (e : P.Iso Q) : IsPreclean P ↔ IsPreclean Q := by
  rw [isPreclean_iff_isoClass Q, isoClass_eq_of_iso e, PermutationTriple.IsoClass.isPreclean_mk,
    TauCeti.PermutationTriple.isPreclean_transport_iff, ← isPreclean_iff_monodromyTriple P]

/-- Isomorphism invariance of cleanliness for analytic Belyi pairs. -/
theorem isClean_iff (e : P.Iso Q) : IsClean P ↔ IsClean Q := by
  rw [isClean_iff_isoClass Q, isoClass_eq_of_iso e, PermutationTriple.IsoClass.isClean_mk,
    TauCeti.PermutationTriple.isClean_transport_iff, ← isClean_iff_monodromyTriple P]

end Iso

/-! ### Riemann–Hurwitz, Shabat trees, and clean polyhedral formula -/

section RiemannHurwitzAndClean

variable (P : TauCeti.AnalyticBelyiPair.{u})

/-- Euler characteristic of an analytic Belyi pair in terms of its genus: `χ(P) = 2 - 2g(P)`. -/
theorem eulerChar_eq_two_sub_two_mul_genus : eulerChar P = 2 - 2 * (genus P : ℤ) := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [eulerChar_eq P ν, genus_eq P ν,
    ← (P.isCoveringMap_restrict.isConnected_monodromyTriple ν).two_sub_two_mul_genus]

/-- Euler characteristic of an analytic Belyi pair via degree and total ramification:
`χ(P) = 2 * deg(P.β) - R(P)`. -/
theorem eulerChar_eq_two_mul_degree_sub_totalRamification :
    eulerChar P = 2 * (degree P.β : ℤ) - (totalRamification P : ℤ) := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [eulerChar_eq P ν, totalRamification_eq_monodromyTriple P ν,
    TauCeti.PermutationTriple.eulerChar_eq_two_mul_sub_totalRamification]

/-- **Analytic Riemann–Hurwitz formula**: `R(P) = 2 * (deg(P.β) - 1 + g(P))`. -/
theorem totalRamification_eq : totalRamification P = 2 * (degree P.β - 1 + genus P) := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [totalRamification_eq_monodromyTriple P ν, genus_eq P ν,
    (P.isCoveringMap_restrict.isConnected_monodromyTriple ν).totalRamification_eq]

private theorem sum_fiber_localMultiplicity_sub_one_eq (y : OnePoint ℂ) :
    ∑ x ∈ (P.β.finite_fiber y).toFinset, (localMultiplicity P.β x - 1) =
      degree P.β - Nat.card (P.β ⁻¹' {y}) := by
  have hcard : (P.β.finite_fiber y).toFinset.card = Nat.card (P.β ⁻¹' {y}) := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (P.β.finite_fiber y)]
  have hsum := card_fiber_add_sum_localMultiplicity_sub_one P.β y
  omega

/-- **Branch-fiber local-multiplicity formula for total ramification**: `totalRamification P` equals
the sum of `localMultiplicity P.β x - 1` over the three branch fibers `0`, `1`, and `∞`. -/
theorem totalRamification_eq_sum_fiber_localMultiplicity_sub_one :
    totalRamification P =
      (∑ x ∈ (P.β.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset, (localMultiplicity P.β x - 1)) +
        (∑ x ∈ (P.β.finite_fiber ((1 : ℂ) : OnePoint ℂ)).toFinset, (localMultiplicity P.β x - 1)) +
        (∑ x ∈ (P.β.finite_fiber (∞ : OnePoint ℂ)).toFinset, (localMultiplicity P.β x - 1)) := by
  rw [totalRamification_eq_sub_orbitCounts P, orbitCountZero_eq_natCard_fiber P,
    orbitCountOne_eq_natCard_fiber P, orbitCountInf_eq_natCard_fiber P,
    sum_fiber_localMultiplicity_sub_one_eq P, sum_fiber_localMultiplicity_sub_one_eq P,
    sum_fiber_localMultiplicity_sub_one_eq P]

/-- `totalRamification P` coincides with the global analytic `ramificationDegree P.β` summed over
all points of `P.X`. -/
theorem totalRamification_eq_ramificationDegree :
    totalRamification P = ramificationDegree P.β := by
  classical
  set F0 := (P.β.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset
  set F1 := (P.β.finite_fiber ((1 : ℂ) : OnePoint ℂ)).toFinset
  set Finf := (P.β.finite_fiber (∞ : OnePoint ℂ)).toFinset
  have hdisj01 : Disjoint F0 F1 := Finset.disjoint_left.mpr fun x h0 h1 ↦ by
    have hx0 : P.β x = ((0 : ℂ) : OnePoint ℂ) := by simpa [F0] using h0
    have hx1 : P.β x = ((1 : ℂ) : OnePoint ℂ) := by simpa [F1] using h1
    exact absurd (hx0.symm.trans hx1) (by simp)
  have hdisj01_inf : Disjoint (F0 ∪ F1) Finf := Finset.disjoint_left.mpr fun x h01 hinf ↦ by
    have hxinf : P.β x = (∞ : OnePoint ℂ) := by simpa [Finf] using hinf
    rcases Finset.mem_union.mp h01 with h0 | h1
    · exact OnePoint.coe_ne_infty 0 ((by simpa [F0] using h0 : P.β x = _).symm.trans hxinf)
    · exact OnePoint.coe_ne_infty 1 ((by simpa [F1] using h1 : P.β x = _).symm.trans hxinf)
  have hsupp : (support fun x : P.X ↦ localMultiplicity P.β x - 1) ⊆
      ((F0 ∪ F1 ∪ Finf : Finset P.X) : Set P.X) := fun x hx ↦ by
    have hgt : 1 < localMultiplicity P.β x := by
      have hne : localMultiplicity P.β x - 1 ≠ 0 := hx; omega
    have hbv : P.β x ∈ P.β.branchValues := by
      by_contra hnot
      have h1 := (P.β.notMem_branchValues_iff (P.β x)).mp hnot x rfl; omega
    rcases P.branchValues_subset hbv with h0 | h1 | hinf
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        ((P.β.finite_fiber _).mem_toFinset.mpr h0)))
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
        ((P.β.finite_fiber _).mem_toFinset.mpr h1)))
    · exact Finset.mem_coe.mpr (Finset.mem_union_right _
        ((P.β.finite_fiber _).mem_toFinset.mpr hinf))
  rw [ramificationDegree_def, finsum_eq_sum_of_support_subset _ hsupp,
    Finset.sum_union hdisj01_inf, Finset.sum_union hdisj01,
    totalRamification_eq_sum_fiber_localMultiplicity_sub_one P]

/-- An analytic Belyi pair has genus `0` if and only if its Euler characteristic is `2`. -/
theorem genus_eq_zero_iff_eulerChar_eq_two : genus P = 0 ↔ eulerChar P = 2 := by
  have h := eulerChar_eq_two_sub_two_mul_genus P; omega

/-- An analytic Belyi pair has genus `0` iff `totalRamification P = 2 * (degree P.β - 1)`. -/
theorem genus_eq_zero_iff_totalRamification :
    genus P = 0 ↔ totalRamification P = 2 * (degree P.β - 1) := by
  have h := totalRamification_eq P; omega

/-- An analytic Belyi pair has genus `0` if and only if `c₀(P) + c₁(P) + c_∞(P) = deg P.β + 2`. -/
theorem genus_eq_zero_iff_sum_orbitCount :
    genus P = 0 ↔ orbitCountZero P + orbitCountOne P + orbitCountInf P = degree P.β + 2 := by
  rw [genus_eq_zero_iff_eulerChar_eq_two P, eulerChar_eq_orbitCounts P]; omega

/-- Four-way equivalence characterizing genus-zero analytic Belyi pairs. -/
theorem genus_eq_zero_tfae :
    List.TFAE [genus P = 0, eulerChar P = 2, totalRamification P = 2 * (degree P.β - 1),
      orbitCountZero P + orbitCountOne P + orbitCountInf P = degree P.β + 2] := by
  tfae_have 1 ↔ 2 := genus_eq_zero_iff_eulerChar_eq_two P
  tfae_have 1 ↔ 3 := genus_eq_zero_iff_totalRamification P
  tfae_have 1 ↔ 4 := genus_eq_zero_iff_sum_orbitCount P
  tfae_finish

variable {P}

/-- Riemann–Hurwitz identity for a Shabat polynomial Belyi pair:
`c₀(P) + c₁(P) + 2g(P) = deg(P.β) + 1`. -/
theorem IsShabatPolynomial.orbitCount_add_two_mul_genus (hP : IsShabatPolynomial P) :
    orbitCountZero P + orbitCountOne P + 2 * genus P = degree P.β + 1 := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [orbitCountZero_eq P ν, orbitCountOne_eq P ν, genus_eq P ν]
  exact ((isShabatPolynomial_iff_monodromyTriple P ν).mp hP).orbitCount_add_two_mul_genus

variable (P) in
/-- Vertex-edge characterization of plane tree Belyi pairs: `P` is a plane tree if and only if it is
a Shabat polynomial pair and `c₀(P) + c₁(P) = deg(P.β) + 1`. -/
theorem isPlaneTree_iff_isShabatPolynomial_and_orbitCount_add :
    IsPlaneTree P ↔ IsShabatPolynomial P ∧ orbitCountZero P + orbitCountOne P = degree P.β + 1 := by
  rw [isPlaneTree_iff_isShabatPolynomial_and_genus P]
  refine and_congr_right fun hP ↦ ?_
  have h := hP.orbitCount_add_two_mul_genus; omega

variable (P) in
/-- Reflection-geodesic characterization of plane tree Belyi pairs: `P` is a plane tree if and only
if it is a Shabat polynomial pair and `(deg P.β - c₀(P)) + (deg P.β - c₁(P)) = deg P.β - 1`. -/
theorem isPlaneTree_iff_isShabatPolynomial_and_sub_add :
    IsPlaneTree P ↔ IsShabatPolynomial P ∧
      (degree P.β - orbitCountZero P) + (degree P.β - orbitCountOne P) = degree P.β - 1 := by
  rw [isPlaneTree_iff_isShabatPolynomial_and_orbitCount_add P]
  have h0 := orbitCountZero_le_degree P
  have h1 := orbitCountOne_le_degree P
  have hd := degree_pos P.β
  exact and_congr_right fun _ ↦ by omega

/-- For a clean Belyi pair `P`, twice the edge count `orbitCountOne P` equals `degree P.β`. -/
theorem IsClean.two_mul_orbitCountOne (hP : IsClean P) : 2 * orbitCountOne P = degree P.β := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [orbitCountOne_eq P ν]
  exact ((isClean_iff_monodromyTriple P ν).mp hP).two_mul_orbitCount_σ1

/-- Every clean analytic Belyi pair has even degree. -/
theorem IsClean.even_degree (hP : IsClean P) : Even (degree P.β) :=
  ⟨orbitCountOne P, by have h := hP.two_mul_orbitCountOne; omega⟩

/-- **Euler's polyhedral formula (`V - E + F = χ`) for clean analytic Belyi pairs**:
`eulerChar P = c₀(P) - c₁(P) + c_∞(P)`. -/
theorem IsClean.eulerChar_eq (hP : IsClean P) :
    eulerChar P = (orbitCountZero P : ℤ) - orbitCountOne P + orbitCountInf P := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  rw [AnalyticBelyiPair.eulerChar_eq P ν, orbitCountZero_eq P ν, orbitCountOne_eq P ν,
    orbitCountInf_eq P ν]
  exact ((isClean_iff_monodromyTriple P ν).mp hP).eulerChar_eq

end RiemannHurwitzAndClean

end AnalyticBelyiPair

end PaperLib
