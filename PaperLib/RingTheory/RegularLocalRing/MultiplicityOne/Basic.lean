module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.RegularLocalRing.Defs

import PaperLib.RingTheory.Semisimple.CentralIdempotent

/-!
# Power-Sum Elimination, Multiplicity-One Ideals, and Base-Change Descent

This module develops three general algebraic foundations for zero-dimensional polynomial ideals:

1. **Vandermonde / power-sum linear elimination**: over a field `K`, if a finite family of vectors
   `v : ι → V` and pairwise distinct scalars `α : ι → K` satisfy `∑ i, (α i ^ s) • v i = 0` for
   all `0 ≤ s ≤ m` with `m < Fintype.card ι`, then every `v i` lies in the `K`-span of any
   `Fintype.card ι - m - 1` vectors of the family (and hence `Submodule.span K (Set.range v)` equals
   `Submodule.span K (v '' (S : Set ι))`).
2. **Multiplicity-one polynomial ideals**: an ideal `I : Ideal (MvPolynomial σ k)` over a field `k`
   satisfies `PaperLib.Ideal.IsMultiplicityOne I` if every prime localization
   `(MvPolynomial σ k ⧸ I)_P` has `k`-dimension `1`. Every multiplicity-one ideal yields a reduced
   quotient (and, when Artinian, a commutative semisimple and regular ring).
3. **Base-change descent along field extensions**: for any field extension `k / k₀` and ideal
   `I₀ : Ideal (MvPolynomial σ k₀)` with extension
   `I := I₀.map (MvPolynomial.map (algebraMap k₀ k))`, we construct the canonical `k`-algebra
   isomorphism `k ⊗[k₀] (MvPolynomial σ k₀ ⧸ I₀) ≃ₐ[k] MvPolynomial σ k ⧸ I`, show via a
   `k₀`-linear retraction `k →ₗ[k₀] k₀` sending `1 ↦ 1` that the induced map `R₀ ⧸ I₀ →ₐ[k₀] R ⧸ I`
   is injective and reflects ideal extensions `(J.map ι).comap ι = J`, and deduce base-change
   descent of reducedness (`IsReduced`), Artinianness (`IsArtinianRing`), and Noetherianness.

## Main definitions

- `PaperLib.Ideal.IsMultiplicityOne`: predicate that every prime localization of
  `MvPolynomial σ k ⧸ I` has `k`-dimension `1`.
- `PaperLib.MvPolynomial.quotientMapBaseChange`,
  `PaperLib.MvPolynomial.baseChangeQuotientAlgEquiv`: canonical base-change homomorphism and
  isomorphism `k ⊗[k₀] (MvPolynomial σ k₀ ⧸ I₀) ≃ₐ[k] MvPolynomial σ k ⧸ I`.

## Main results

- `PaperLib.Submodule.mem_span_image_of_sum_pow_smul_eq_zero`,
  `PaperLib.Submodule.span_range_eq_span_image_of_sum_pow_smul_eq_zero`,
  `PaperLib.Submodule.mem_span_image_of_sum_pow_smul_eq_zero_fin`,
  `PaperLib.Submodule.span_range_eq_span_image_of_sum_pow_smul_eq_zero_fin`: Vandermonde /
  power-sum linear elimination over arbitrary finite index types and `Fin r`.
- `PaperLib.Ideal.isMultiplicityOne_def`, `PaperLib.Ideal.isMultiplicityOne_iff`,
  `PaperLib.Ideal.IsMultiplicityOne.isReduced`,
  `PaperLib.Ideal.IsMultiplicityOne.isSemisimpleRing_of_isArtinianRing`,
  `PaperLib.CommRing.isRegularRing_of_isArtinianRing_of_isReduced`: reducedness, semisimplicity,
  and regularity of reduced Artinian commutative rings.
- `PaperLib.MvPolynomial.quotientMapBaseChange_mk`,
  `PaperLib.MvPolynomial.baseChangeQuotientAlgEquiv_tmul`,
  `PaperLib.MvPolynomial.baseChangeQuotientAlgEquiv_symm_mk`,
  `PaperLib.MvPolynomial.quotientMapBaseChange_injective`,
  `PaperLib.MvPolynomial.comap_map_quotientMapBaseChange`,
  `PaperLib.MvPolynomial.isReduced_quotient_of_baseChange`,
  `PaperLib.MvPolynomial.isReduced_spec_quotient_of_baseChange`,
  `PaperLib.MvPolynomial.isArtinianRing_quotient_of_baseChange`,
  `PaperLib.MvPolynomial.isNoetherianRing_quotient_of_baseChange`: faithful ideal contraction and
  descent of reducedness and zero-dimensionality.

## References

- D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, 3rd ed., Springer,
  2007, DOI: `10.1007/978-0-387-35651-8`.
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995, DOI: `10.1007/978-1-4612-5350-1`.
- H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  DOI: `10.1017/cbo9781139171762`.
-/

public section

namespace PaperLib

section PowerSumElimination

namespace Submodule

open _root_.Submodule

/-- **Power-sum (Vandermonde) linear elimination**: over a field `K`, if a finite family of
vectors `v : ι → V` and an injective family of scalars `α : ι → K` satisfy
`∑ i, (α i ^ s) • v i = 0` for all `s ≤ m` with `m < Fintype.card ι`, then every `v i` lies in
`Submodule.span K (v '' (S : Set ι))` for any subset `S : Finset ι` of size
`Fintype.card ι - m - 1`. -/
theorem mem_span_image_of_sum_pow_smul_eq_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] :
    ∀ {m : ℕ} {ι : Type*} [Fintype ι] {α : ι → K}, Function.Injective α →
      m < Fintype.card ι → ∀ (v : ι → V),
      (∀ s : ℕ, s ≤ m → ∑ i : ι, (α i ^ s) • v i = 0) →
      ∀ (S : Finset ι), S.card = Fintype.card ι - m - 1 → ∀ i : ι,
      v i ∈ Submodule.span K (v '' (S : Set ι))
  | 0, ι, _, α, _, hm, v, hsum, S, hS, i => by
    classical
    by_cases hi : i ∈ S
    · exact subset_span (Set.mem_image_of_mem v hi)
    · have hsub : S ⊆ Finset.univ.erase i := by
        intro j hj
        exact Finset.mem_erase.mpr ⟨fun hji ↦ hi (hji ▸ hj), Finset.mem_univ j⟩
      have hcard_erase : (Finset.univ.erase i).card = Fintype.card ι - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      have hSeq : S = Finset.univ.erase i :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hS, hcard_erase]; omega)
      have h0 := hsum 0 le_rfl
      simp only [pow_zero, one_smul] at h0
      rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ i), ← hSeq] at h0
      have hvi : v i = - ∑ j ∈ S, v j := eq_neg_of_add_eq_zero_left h0
      rw [hvi]
      exact neg_mem (Submodule.sum_mem _ fun j hj ↦ subset_span (Set.mem_image_of_mem v hj))
  | m + 1, ι, _, α, hα, hm, v, hsum, S, hS, i => by
    classical
    by_cases hi : i ∈ S
    · exact subset_span (Set.mem_image_of_mem v hi)
    · have hcard_ins : (insert i S).card < (Finset.univ : Finset ι).card := by
        rw [Finset.card_insert_of_notMem hi, Finset.card_univ, hS]
        omega
      have hne_sdiff : (Finset.univ \ insert i S).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact absurd (Finset.card_le_card hsub) (not_le_of_gt hcard_ins)
      obtain ⟨k, hk⟩ := hne_sdiff
      have hk' := Finset.mem_sdiff.mp hk
      have hki : k ≠ i := fun h ↦ hk'.2 (h ▸ Finset.mem_insert_self i S)
      have hkS : k ∉ S := fun h ↦ hk'.2 (Finset.mem_insert_of_mem h)
      let ι' := {j : ι // j ≠ k}
      let α' : ι' → K := fun j ↦ α j.1
      let v' : ι' → V := fun j ↦ (α j.1 - α k) • v j.1
      have hα' : Function.Injective α' := fun a b hab ↦ Subtype.ext (hα hab)
      have hcard_ι' : Fintype.card ι' = Fintype.card ι - 1 := by
        rw [Fintype.card_subtype, Finset.filter_ne']
        simp [Finset.card_erase_of_mem]
      have hm' : m < Fintype.card ι' := by omega
      have hsum' : ∀ s : ℕ, s ≤ m → ∑ j : ι', (α' j ^ s) • v' j = 0 := by
        intro s hs
        let f : ι → V := fun j ↦ (α j ^ s * (α j - α k)) • v j
        have hstep : ∑ j : ι', (α' j ^ s) • v' j = ∑ j : ι', f j.1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [α', v', f, smul_smul]
        have hadd := Fintype.sum_subtype_add_sum_subtype (fun j : ι ↦ j ≠ k) f
        have hzero : (∑ j : {j : ι // ¬ (j ≠ k)}, f j.1) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hjk : j.1 = k := not_not.mp j.2
          simp [f, hjk]
        rw [hzero, add_zero] at hadd
        rw [hstep, hadd]
        have hsplit : (∑ j : ι, f j) =
            (∑ j : ι, (α j ^ (s + 1)) • v j) - α k • (∑ j : ι, (α j ^ s) • v j) := by
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [f]
          rw [mul_sub, pow_succ, sub_smul, smul_smul, mul_comm (α k) (α j ^ s)]
        rw [hsplit, hsum (s + 1) (by omega), hsum s (by omega), smul_zero, sub_zero]
      let S' : Finset ι' := S.subtype (· ≠ k)
      have hS'_card : S'.card = S.card := by
        rw [Finset.card_subtype, Finset.filter_eq_self.mpr]
        intro j hj hjk
        exact hkS (hjk ▸ hj)
      have hS' : S'.card = Fintype.card ι' - m - 1 := by omega
      have hih := mem_span_image_of_sum_pow_smul_eq_zero hα' hm' v' hsum' S' hS' ⟨i, hki.symm⟩
      have hle : Submodule.span K (v' '' (S' : Set ι')) ≤ Submodule.span K (v '' (S : Set ι)) := by
        rw [Submodule.span_le]
        rintro _ ⟨j, hjS', rfl⟩
        have hjS : j.1 ∈ S := Finset.mem_subtype.mp hjS'
        exact smul_mem _ _ (subset_span (Set.mem_image_of_mem v hjS))
      have hmem : (α i - α k) • v i ∈ Submodule.span K (v '' (S : Set ι)) := hle hih
      have hne : α i - α k ≠ 0 := sub_ne_zero.mpr (hα.ne hki.symm)
      have hinv := smul_mem (Submodule.span K (v '' (S : Set ι))) (α i - α k)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hinv

/-- **Span equality for power-sum linear elimination**: under the hypotheses of
`PaperLib.Submodule.mem_span_image_of_sum_pow_smul_eq_zero`, the `K`-span of the whole family `v`
equals the `K`-span of `v '' (S : Set ι)`. -/
theorem span_range_eq_span_image_of_sum_pow_smul_eq_zero {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype ι] {α : ι → K} (hα : Function.Injective α)
    {m : ℕ} (hm : m < Fintype.card ι) (v : ι → V)
    (hsum : ∀ s : ℕ, s ≤ m → ∑ i : ι, (α i ^ s) • v i = 0)
    (S : Finset ι) (hS : S.card = Fintype.card ι - m - 1) :
    Submodule.span K (Set.range v) = Submodule.span K (v '' (S : Set ι)) :=
  le_antisymm
    (Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦
      mem_span_image_of_sum_pow_smul_eq_zero hα hm v hsum S hS i)
    (Submodule.span_mono (Set.image_subset_range v S))

/-- Specialization of `PaperLib.Submodule.mem_span_image_of_sum_pow_smul_eq_zero` to `Fin r`. -/
theorem mem_span_image_of_sum_pow_smul_eq_zero_fin {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {r m : ℕ} {α : Fin r → K} (hα : Function.Injective α)
    (hm : m < r) (v : Fin r → V) (hsum : ∀ s : ℕ, s ≤ m → ∑ i : Fin r, (α i ^ s) • v i = 0)
    (S : Finset (Fin r)) (hS : S.card = r - m - 1) (i : Fin r) :
    v i ∈ Submodule.span K (v '' (S : Set (Fin r))) :=
  mem_span_image_of_sum_pow_smul_eq_zero hα (by simpa using hm) v hsum S (by simpa using hS) i

/-- Specialization of `PaperLib.Submodule.span_range_eq_span_image_of_sum_pow_smul_eq_zero` to
`Fin r`. -/
theorem span_range_eq_span_image_of_sum_pow_smul_eq_zero_fin {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {r m : ℕ} {α : Fin r → K} (hα : Function.Injective α)
    (hm : m < r) (v : Fin r → V) (hsum : ∀ s : ℕ, s ≤ m → ∑ i : Fin r, (α i ^ s) • v i = 0)
    (S : Finset (Fin r)) (hS : S.card = r - m - 1) :
    Submodule.span K (Set.range v) = Submodule.span K (v '' (S : Set (Fin r))) :=
  span_range_eq_span_image_of_sum_pow_smul_eq_zero hα (by simpa using hm) v hsum S
    (by simpa using hS)

end Submodule

end PowerSumElimination

section MultiplicityOnePredicate

namespace Ideal

variable {k σ : Type*} [Field k]

/-- An ideal `I : Ideal (MvPolynomial σ k)` has *multiplicity one* if for every prime ideal `P` of
the quotient `MvPolynomial σ k ⧸ I`, the localization `(MvPolynomial σ k ⧸ I)_P` has
`k`-dimension `1`. -/
@[expose]
def IsMultiplicityOne (I : _root_.Ideal (MvPolynomial σ k)) : Prop :=
  ∀ P : PrimeSpectrum (MvPolynomial σ k ⧸ I), Module.finrank k (Localization.AtPrime P.asIdeal) = 1

/-- Definitional unfolding for `PaperLib.Ideal.IsMultiplicityOne`. -/
theorem isMultiplicityOne_def (I : _root_.Ideal (MvPolynomial σ k)) :
    IsMultiplicityOne I =
      ∀ P : PrimeSpectrum (MvPolynomial σ k ⧸ I),
        Module.finrank k (Localization.AtPrime P.asIdeal) = 1 :=
  rfl

/-- Characterization of `PaperLib.Ideal.IsMultiplicityOne` in terms of `Module.finrank k` of prime
localizations of `MvPolynomial σ k ⧸ I`. -/
@[grind =]
theorem isMultiplicityOne_iff {I : _root_.Ideal (MvPolynomial σ k)} :
    IsMultiplicityOne I ↔
      ∀ P : PrimeSpectrum (MvPolynomial σ k ⧸ I),
        Module.finrank k (Localization.AtPrime P.asIdeal) = 1 :=
  Iff.rfl

private lemma isReduced_of_finrank_eq_one (A : Type*) [CommRing A] [Algebra k A]
    (h1 : Module.finrank k A = 1) : IsReduced A := by
  have : Module.Free k A := Module.Free.of_divisionRing k A
  have hbij : Function.Bijective (algebraMap k A) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap (F := k) (E := A)).mp h1
  let e : k ≃+* A := (AlgEquiv.ofBijective (Algebra.ofId k A) hbij).toRingEquiv
  exact isReduced_of_injective e.symm e.symm.injective

/-- Every multiplicity-one polynomial ideal defines a reduced quotient ring
`MvPolynomial σ k ⧸ I`. -/
theorem IsMultiplicityOne.isReduced {I : _root_.Ideal (MvPolynomial σ k)}
    (hI : IsMultiplicityOne I) :
    IsReduced (MvPolynomial σ k ⧸ I) := by
  refine isReduced_ofLocalizationMaximal (MvPolynomial σ k ⧸ I) fun m hm ↦ ?_
  have : m.IsPrime := hm.isPrime
  exact isReduced_of_finrank_eq_one (k := k) (Localization.AtPrime m) (hI ⟨m, hm.isPrime⟩)

/-- If `MvPolynomial σ k ⧸ I` is Artinian and `I` has multiplicity one, then
`MvPolynomial σ k ⧸ I` is a commutative semisimple ring. -/
theorem IsMultiplicityOne.isSemisimpleRing_of_isArtinianRing {I : _root_.Ideal (MvPolynomial σ k)}
    [IsArtinianRing (MvPolynomial σ k ⧸ I)] (hI : IsMultiplicityOne I) :
    IsSemisimpleRing (MvPolynomial σ k ⧸ I) :=
  ((_root_.CommRing.isSemisimpleRing_tfae (MvPolynomial σ k ⧸ I)).out 1 2 rfl rfl).mpr
    ⟨inferInstance, hI.isReduced⟩

end Ideal

/-- Every reduced Artinian commutative ring `R` is a regular ring (`IsRegularRing R`). -/
theorem CommRing.isRegularRing_of_isArtinianRing_of_isReduced (R : Type*) [CommRing R]
    [IsArtinianRing R] [IsReduced R] : IsRegularRing R := by
  rw [isRegularRing_iff]
  intro p _
  have hfield : IsField (Localization.AtPrime p) :=
    IsArtinianRing.isField_of_isReduced_of_isLocalRing _
  let : Field (Localization.AtPrime p) := hfield.toField
  infer_instance

end MultiplicityOnePredicate

section BaseChangeDescent

namespace MvPolynomial

open _root_.MvPolynomial
open scoped TensorProduct

section LinearRetraction

private lemma exists_linearMap_apply_one_eq_one (k₀ k : Type*) [Field k₀] [Field k] [Algebra k₀ k] :
    ∃ r : k →ₗ[k₀] k₀, r 1 = 1 := by
  let L : Submodule k₀ k := Submodule.span k₀ {(1 : k)}
  obtain ⟨C, hLC⟩ := Submodule.exists_isCompl L
  let e : L ≃ₗ[k₀] k₀ := (LinearEquiv.toSpanNonzeroSingleton k₀ k (1 : k) one_ne_zero).symm
  refine ⟨e.toLinearMap.comp (Submodule.projectionOnto L C hLC), ?_⟩
  have h1 : (1 : k) ∈ L := Submodule.subset_span (Set.mem_singleton (1 : k))
  change e (Submodule.projectionOnto L C hLC (⟨(1 : k), h1⟩ : L)) = 1
  rw [Submodule.projectionOnto_apply_left hLC ⟨(1 : k), h1⟩]
  exact (LinearEquiv.toSpanNonzeroSingleton k₀ k (1 : k) one_ne_zero).symm_apply_eq.mpr
    (Subtype.ext (by simp))

end LinearRetraction

section BaseChangeQuotient

variable {k₀ k σ : Type*} [Field k₀] [Field k] [Algebra k₀ k] (I₀ : Ideal (MvPolynomial σ k₀))

/-- The canonical `k₀`-algebra homomorphism
`MvPolynomial σ k₀ ⧸ I₀ →ₐ[k₀] MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k))`. -/
noncomputable def quotientMapBaseChange :
    (MvPolynomial σ k₀ ⧸ I₀) →ₐ[k₀]
      (MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k))) :=
  Ideal.quotientMapₐ (I₀.map (MvPolynomial.map (algebraMap k₀ k)))
    (MvPolynomial.mapAlgHom (Algebra.ofId k₀ k))
    fun _ hp ↦ Ideal.mem_comap.mpr (Ideal.mem_map_of_mem _ hp)

/-- Evaluation of `PaperLib.MvPolynomial.quotientMapBaseChange` on quotient classes. -/
@[simp, grind =]
theorem quotientMapBaseChange_mk (p : MvPolynomial σ k₀) :
    quotientMapBaseChange (k := k) I₀ (Ideal.Quotient.mk I₀ p) =
      Ideal.Quotient.mk (I₀.map (MvPolynomial.map (algebraMap k₀ k)))
        (MvPolynomial.map (algebraMap k₀ k) p) := by
  rfl

private lemma map_aeval_one_tmul_mk (p : MvPolynomial σ k₀) :
    (MvPolynomial.aeval fun s ↦ (1 : k) ⊗ₜ[k₀] Ideal.Quotient.mk I₀ (X s))
        (MvPolynomial.map (algebraMap k₀ k) p) =
      (1 : k) ⊗ₜ[k₀] Ideal.Quotient.mk I₀ p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.map_C, aeval_C]
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← mul_one (algebraMap k₀ k a), ← Algebra.smul_def, TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one, ← Ideal.Quotient.mk_algebraMap]
    rfl
  | add p q ihp ihq =>
    simp only [map_add, ihp, ihq, TensorProduct.tmul_add]
  | mul_X p s ihp =>
    rw [map_mul, MvPolynomial.map_X, map_mul, ihp, aeval_X,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← map_mul]

/-- Canonical `k`-algebra isomorphism identifying the scalar extension
`k ⊗[k₀] (MvPolynomial σ k₀ ⧸ I₀)` with
`MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k))`. -/
noncomputable def baseChangeQuotientAlgEquiv :
    k ⊗[k₀] (MvPolynomial σ k₀ ⧸ I₀) ≃ₐ[k]
      (MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k))) :=
  let φ : MvPolynomial σ k →ₐ[k] k ⊗[k₀] (MvPolynomial σ k₀ ⧸ I₀) :=
    MvPolynomial.aeval fun s ↦ (1 : k) ⊗ₜ[k₀] Ideal.Quotient.mk I₀ (X s)
  have hker : ∀ p ∈ I₀.map (MvPolynomial.map (algebraMap k₀ k)), φ p = 0 := by
    have hle : I₀.map (MvPolynomial.map (algebraMap k₀ k)) ≤ RingHom.ker φ.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro q hq
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change φ (MvPolynomial.map (algebraMap k₀ k) q) = 0
      rw [map_aeval_one_tmul_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hq, TensorProduct.tmul_zero]
    exact fun p hp ↦ hle hp
  let toFun : k ⊗[k₀] (MvPolynomial σ k₀ ⧸ I₀) →ₐ[k]
      (MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k))) :=
    Algebra.TensorProduct.lift
      (Algebra.ofId k (MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k))))
      (quotientMapBaseChange (k := k) I₀)
      (fun _ _ ↦ Commute.all _ _)
  let invFun : (MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k))) →ₐ[k]
      k ⊗[k₀] (MvPolynomial σ k₀ ⧸ I₀) :=
    Ideal.Quotient.liftₐ (I₀.map (MvPolynomial.map (algebraMap k₀ k))) φ hker
  have hinv_mk : ∀ p : MvPolynomial σ k,
      invFun (Ideal.Quotient.mk (I₀.map (MvPolynomial.map (algebraMap k₀ k))) p) = φ p :=
    fun p ↦ DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp _ φ hker) p
  AlgEquiv.ofAlgHom toFun invFun
    (Ideal.Quotient.algHom_ext _ <| MvPolynomial.algHom_ext fun s ↦ by
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply]
      rw [hinv_mk]
      simp [φ, toFun])
    (Algebra.TensorProduct.ext (AlgHom.ext fun c ↦ by
      dsimp only [toFun]
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, AlgHom.id_apply,
        Algebra.TensorProduct.lift_tmul, map_one, mul_one, Algebra.ofId_apply,
        AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply])
      (Ideal.Quotient.algHom_ext _ <| MvPolynomial.algHom_ext fun s ↦ by
        simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
          Algebra.TensorProduct.includeRight_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply]
        change invFun (toFun ((1 : k) ⊗ₜ[k₀] Ideal.Quotient.mk I₀ (X s))) = _
        simp only [toFun, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
          quotientMapBaseChange_mk, MvPolynomial.map_X]
        rw [hinv_mk]
        simp [φ]))

/-- Forward evaluation of `PaperLib.MvPolynomial.baseChangeQuotientAlgEquiv` on pure tensors. -/
@[simp, grind =]
theorem baseChangeQuotientAlgEquiv_tmul (c : k) (q : MvPolynomial σ k₀ ⧸ I₀) :
    baseChangeQuotientAlgEquiv (k := k) I₀ (c ⊗ₜ[k₀] q) =
      c • quotientMapBaseChange (k := k) I₀ q := by
  dsimp only [baseChangeQuotientAlgEquiv]
  simp only [AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply]
  exact (Algebra.smul_def
    (A := MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k))) c _).symm

/-- Inverse evaluation of `PaperLib.MvPolynomial.baseChangeQuotientAlgEquiv` on classes of mapped
polynomials. -/
@[simp, grind =]
theorem baseChangeQuotientAlgEquiv_symm_mk (p : MvPolynomial σ k₀) :
    (baseChangeQuotientAlgEquiv (k := k) I₀).symm
        (Ideal.Quotient.mk (I₀.map (MvPolynomial.map (algebraMap k₀ k)))
          (MvPolynomial.map (algebraMap k₀ k) p)) =
      (1 : k) ⊗ₜ[k₀] Ideal.Quotient.mk I₀ p := by
  rw [AlgEquiv.symm_apply_eq, baseChangeQuotientAlgEquiv_tmul, one_smul, quotientMapBaseChange_mk]

private noncomputable def quotientRetraction (r : k →ₗ[k₀] k₀) :
    (MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k))) →ₗ[k₀]
      (MvPolynomial σ k₀ ⧸ I₀) :=
  ((TensorProduct.lid k₀ (MvPolynomial σ k₀ ⧸ I₀)).toLinearMap ∘ₗ
      r.rTensor (MvPolynomial σ k₀ ⧸ I₀)) ∘ₗ
    ((baseChangeQuotientAlgEquiv (k := k) I₀).symm.toLinearMap.restrictScalars k₀)

private lemma quotientRetraction_apply_smul_quotientMapBaseChange (r : k →ₗ[k₀] k₀)
    (c : k) (q : MvPolynomial σ k₀ ⧸ I₀) :
    quotientRetraction (k := k) I₀ r (c • quotientMapBaseChange (k := k) I₀ q) = r c • q := by
  have h1 : (baseChangeQuotientAlgEquiv (k := k) I₀).symm
      (c • quotientMapBaseChange (k := k) I₀ q) = c ⊗ₜ[k₀] q := by
    rw [← baseChangeQuotientAlgEquiv_tmul, AlgEquiv.symm_apply_apply]
  change (TensorProduct.lid k₀ (MvPolynomial σ k₀ ⧸ I₀))
      (r.rTensor (MvPolynomial σ k₀ ⧸ I₀)
        ((baseChangeQuotientAlgEquiv (k := k) I₀).symm
          (c • quotientMapBaseChange (k := k) I₀ q))) = r c • q
  rw [h1]
  simp

private lemma quotientRetraction_apply_quotientMapBaseChange (r : k →ₗ[k₀] k₀)
    (hr : r 1 = 1) (q : MvPolynomial σ k₀ ⧸ I₀) :
    quotientRetraction (k := k) I₀ r (quotientMapBaseChange (k := k) I₀ q) = q := by
  simpa [hr] using quotientRetraction_apply_smul_quotientMapBaseChange I₀ r 1 q

/-- The base-change quotient map `PaperLib.MvPolynomial.quotientMapBaseChange` is injective. -/
theorem quotientMapBaseChange_injective :
    Function.Injective (quotientMapBaseChange (k := k) I₀) := by
  obtain ⟨r, hr⟩ := exists_linearMap_apply_one_eq_one k₀ k
  exact Function.LeftInverse.injective (quotientRetraction_apply_quotientMapBaseChange I₀ r hr)

/-- Contracting an extended ideal along `PaperLib.MvPolynomial.quotientMapBaseChange` recovers the
original ideal: `(J.map (quotientMapBaseChange I₀).toRingHom).comap _ = J`. -/
theorem comap_map_quotientMapBaseChange (J : Ideal (MvPolynomial σ k₀ ⧸ I₀)) :
    (J.map (quotientMapBaseChange (k := k) I₀).toRingHom).comap
        (quotientMapBaseChange (k := k) I₀).toRingHom = J := by
  refine le_antisymm ?_ Ideal.le_comap_map
  obtain ⟨r, hr⟩ := exists_linearMap_apply_one_eq_one k₀ k
  let ρ := quotientRetraction (k := k) I₀ r
  have hρ_mul : ∀ (y : MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k)))
      (j : MvPolynomial σ k₀ ⧸ I₀),
      j ∈ J → ρ (y * quotientMapBaseChange (k := k) I₀ j) ∈ J := by
    intro y j hj
    obtain ⟨t, rfl⟩ := (baseChangeQuotientAlgEquiv (k := k) I₀).surjective y
    induction t using TensorProduct.inductionOn with
    | tmul c q =>
      rw [baseChangeQuotientAlgEquiv_tmul, smul_mul_assoc, ← map_mul]
      rw [show ρ (c • quotientMapBaseChange (k := k) I₀ (q * j)) = r c • (q * j) from
        quotientRetraction_apply_smul_quotientMapBaseChange I₀ r c (q * j)]
      rw [Algebra.smul_def (A := MvPolynomial σ k₀ ⧸ I₀)]
      exact J.mul_mem_left _ (J.mul_mem_left _ hj)
    | add t₁ t₂ ih₁ ih₂ =>
      rw [map_add, add_mul, map_add]
      exact J.add_mem ih₁ ih₂
  have hρ_mem : ∀ z ∈ J.map (quotientMapBaseChange (k := k) I₀).toRingHom,
      ∀ y : MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k)), ρ (y * z) ∈ J := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, hj, rfl⟩
      intro y
      exact hρ_mul y j hj
    | zero =>
      intro y
      simp [J.zero_mem]
    | add a b _ _ iha ihb =>
      intro y
      rw [mul_add, map_add]
      exact J.add_mem (iha y) (ihb y)
    | smul c a _ iha =>
      intro y
      rw [smul_eq_mul, ← mul_assoc]
      exact iha (y * c)
  intro x hx
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hx
  have hx' := hρ_mem _ hx 1
  rw [one_mul] at hx'
  rwa [show ρ (quotientMapBaseChange (k := k) I₀ x) = x from
    quotientRetraction_apply_quotientMapBaseChange I₀ r hr x] at hx'

private noncomputable def idealOrderEmbeddingBaseChange :
    Ideal (MvPolynomial σ k₀ ⧸ I₀) ↪o
      Ideal (MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k))) :=
  let f := (quotientMapBaseChange (k := k) I₀).toRingHom
  { toFun := Ideal.map f
    inj' := fun J₁ J₂ h ↦ by
      have hcom := congrArg (Ideal.comap f) h
      simpa only [f, comap_map_quotientMapBaseChange] using hcom
    map_rel_iff' := fun {J₁ J₂} ↦ ⟨fun h ↦ by
      have hcom := Ideal.comap_mono (f := f) h
      change (J₁.map f).comap f ≤ (J₂.map f).comap f at hcom
      simpa only [f, comap_map_quotientMapBaseChange] using hcom, fun h ↦ Ideal.map_mono h⟩ }

/-- **Base-change descent of reducedness**: if the scalar-extended quotient
`MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k))` is reduced, then
`MvPolynomial σ k₀ ⧸ I₀` is reduced. -/
theorem isReduced_quotient_of_baseChange
    (hred : IsReduced (MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k)))) :
    IsReduced (MvPolynomial σ k₀ ⧸ I₀) := by
  have := hred
  exact isReduced_of_injective (quotientMapBaseChange (k := k) I₀).toRingHom
    (quotientMapBaseChange_injective I₀)

/-- **Scheme-level base-change descent of reducedness**: if the scalar-extended quotient
`MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k))` is reduced, then
`Spec (.of (MvPolynomial σ k₀ ⧸ I₀))` is a reduced affine scheme. -/
theorem isReduced_spec_quotient_of_baseChange
    (hred : IsReduced (MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k)))) :
    AlgebraicGeometry.IsReduced
      (AlgebraicGeometry.Spec (.of (MvPolynomial σ k₀ ⧸ I₀))) := by
  rw [AlgebraicGeometry.affine_isReduced_iff]
  exact isReduced_quotient_of_baseChange I₀ hred

/-- **Base-change descent of Artinianness (zero-dimensionality)**: if
`MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k))` is Artinian, then
`MvPolynomial σ k₀ ⧸ I₀` is Artinian. -/
theorem isArtinianRing_quotient_of_baseChange
    (hart : IsArtinianRing (MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k)))) :
    IsArtinianRing (MvPolynomial σ k₀ ⧸ I₀) := by
  have := hart
  exact OrderEmbedding.wellFoundedLT (idealOrderEmbeddingBaseChange (k := k) I₀)

/-- **Base-change descent of Noetherianness**: if
`MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k))` is Noetherian, then
`MvPolynomial σ k₀ ⧸ I₀` is Noetherian. -/
theorem isNoetherianRing_quotient_of_baseChange
    (hnoeth : IsNoetherianRing (MvPolynomial σ k ⧸ I₀.map (MvPolynomial.map (algebraMap k₀ k)))) :
    IsNoetherianRing (MvPolynomial σ k₀ ⧸ I₀) := by
  rw [IsNoetherianRing, isNoetherian_iff] at hnoeth ⊢
  exact OrderEmbedding.wellFoundedGT (idealOrderEmbeddingBaseChange (k := k) I₀)

end BaseChangeQuotient

end MvPolynomial

end BaseChangeDescent

end PaperLib
