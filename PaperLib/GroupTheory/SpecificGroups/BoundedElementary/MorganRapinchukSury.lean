module

public import PaperLib.GroupTheory.SpecificGroups.BoundedElementary.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic

import PaperLib.GroupTheory.SpecificGroups.BoundedElementary.LocalCongruence
import PaperLib.GroupTheory.SpecificGroups.BoundedElementary.ModularUnbounded
import PaperLib.GroupTheory.SpecificGroups.BoundedElementary.SInteger
import PaperLib.Meta.Megatheorem
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Morgan–Rapinchuk–Sury Bounded Elementary Generation Pillar

This pillar module states the Morgan–Rapinchuk–Sury theorem on bounded elementary generation of
$\mathrm{SL}_2(\mathcal{O}_{K, S})$ over rings of arithmetic $S$-integers with infinitely many
units, together with its arithmetic corollaries for relative elementary subgroups and
$\mathrm{SL}_2(\mathbb{Z}[1/p])$, plus unconditional base-case and sharpness witnesses proved
under standard Lean axioms.

## Main results (in `namespace PaperLib.Matrix.SpecialLinearGroup`)

* `isBoundedlyElementaryGenerated_of_ringEquiv`: invariance of bounded elementary generation
  under ring isomorphism.
* `isBoundedlyElementaryGenerated_fin_two_sInteger`: canonical megatheorem for
  Morgan–Rapinchuk–Sury (2018), Theorem 1.1.
* `elementaryMatrixSubgroup_fin_two_sInteger_eq_top`,
  `elementaryBoundedlyGenerated_fin_two_sInteger`,
  `finiteIndex_relElementarySubgroup_fin_two_sInteger`,
  `exists_list_prod_relElementarySubgroup_fin_two_sInteger`,
  `isBoundedlyElementaryGenerated_fin_two_localizationAway_natPrime`:
  `@[megatheorem_corollary]` consequences.
* `isBoundedlyElementaryGenerated_fin_two_padicInt`,
  `surjective_map_toZModPow_fin_two_padicInt`,
  `finiteIndex_relElementarySubgroup_padicInt`,
  `not_isBoundedlyElementaryGenerated_fin_two_sInteger_empty_rat`:
  unconditional local witnesses and sharpness counterexample proved under standard Lean axioms.

## References

* A. V. Morgan, A. S. Rapinchuk, and B. Sury, *Bounded generation of $\mathrm{SL}_2$ over rings
  of $S$-integers with infinitely many units*, Algebra Number Theory **12** (2018), no. 8,
  1949–1974, doi:10.2140/ant.2018.12.1949, arXiv:1708.09262.
* V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*, Pure and Applied
  Mathematics, Academic Press, 1994, doi:10.1016/s0079-8169(08)x6121-5.
* R. K. Dennis and L. N. Vaserstein, *On a question of M. Newman on the number of commutators*,
  J. Algebra **118** (1988), 150–161, doi:10.1016/0021-8693(88)90055-5.

## Tags

special linear group, bounded elementary generation, S-integers, Morgan-Rapinchuk-Sury,
relative elementary subgroup, p-adic integers
-/

public section

namespace PaperLib.Matrix.SpecialLinearGroup

open IsDedekindDomain NumberField
open _root_.Matrix (SpecialLinearGroup)
open _root_.Matrix.SpecialLinearGroup

section RingEquivTransport

private lemma transvection_map_ringEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {i j : ι} (hij : i ≠ j) (x : R) :
    SpecialLinearGroup.map e.toRingHom (transvection hij x) = transvection hij (e x) := by
  exact map_transvection e.toRingHom hij x

/-- `IsBoundedlyElementaryGenerated` transfers forward along a ring isomorphism. -/
theorem isBoundedlyElementaryGenerated_of_ringEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (h : IsBoundedlyElementaryGenerated ι R) :
    IsBoundedlyElementaryGenerated ι S := by
  let f : SpecialLinearGroup ι R ≃* SpecialLinearGroup ι S :=
    { toFun := SpecialLinearGroup.map e.toRingHom
      invFun := SpecialLinearGroup.map e.symm.toRingHom
      left_inv := fun A ↦ by
        ext a b
        simp [map_apply_coe]
      right_inv := fun B ↦ by
        ext a b
        simp [map_apply_coe]
      map_mul' := fun A B ↦ map_mul (SpecialLinearGroup.map e.toRingHom) A B }
  obtain ⟨htop, hbg⟩ := (isBoundedlyElementaryGenerated_iff ι R).mp h
  obtain ⟨L, hL⟩ := (elementaryBoundedlyGenerated_iff ι R).mp hbg
  rw [hasBoundedElementaryLength_iff] at hL
  refine (isBoundedlyElementaryGenerated_iff ι S).mpr ⟨?_,
    (elementaryBoundedlyGenerated_iff ι S).mpr
      ⟨L, (hasBoundedElementaryLength_iff ι S L).mpr ?_⟩⟩
  · rw [eq_top_iff]
    intro B _
    have hA : f.symm B ∈ elementaryMatrixSubgroup ι R := htop ▸ Subgroup.mem_top _
    obtain ⟨l, hl, hprod⟩ := mem_elementaryMatrixSubgroup_iff_exists_list_prod.mp hA
    rw [← f.apply_symm_apply B, hprod]
    change SpecialLinearGroup.map e.toRingHom l.prod ∈ elementaryMatrixSubgroup ι S
    rw [map_list_prod]
    refine list_prod_mem fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i, j, hij, c, rfl⟩ := mem_elementaryGeneratingSet_iff.mp (hl x hx)
    rw [transvection_map_ringEquiv]
    exact transvection_mem_elementaryMatrixSubgroup hij (e c)
  · intro B _
    have hA : f.symm B ∈ elementaryMatrixSubgroup ι R := htop ▸ Subgroup.mem_top _
    obtain ⟨l, hlen, hl, hprod⟩ := hL (f.symm B) hA
    refine ⟨l.map f, by simpa using hlen, fun y hy ↦ ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨i, j, hij, c, rfl⟩ := mem_elementaryGeneratingSet_iff.mp (hl x hx)
      change SpecialLinearGroup.map e.toRingHom (transvection hij c) ∈
        elementaryGeneratingSet ι S
      rw [transvection_map_ringEquiv]
      exact transvection_mem_elementaryGeneratingSet hij (e c)
    · rw [← map_list_prod, ← hprod]
      exact (f.apply_symm_apply B).symm

end RingEquivTransport

/-! ### 1. Canonical Megatheorem: Morgan–Rapinchuk–Sury (2018) -/

/-- **Morgan–Rapinchuk–Sury Bounded Elementary Generation Pillar**
(A. V. Morgan, A. S. Rapinchuk, and B. Sury, *Bounded generation of $\mathrm{SL}_2$ over rings
of $S$-integers with infinitely many units*, Algebra & Number Theory **12** (2018), no. 8,
1949–1974, Theorem 1.1, doi:10.2140/ant.2018.12.1949): for any number field $K$ and any finite
set $S$ of height-one prime ideals of $\mathcal{O}_K$ such that the $S$-unit group
$(\mathcal{O}_{K, S})^\times$ is infinite, $\mathrm{SL}_2(\mathcal{O}_{K, S})$ is boundedly
generated by elementary transvections. -/
megatheorem isBoundedlyElementaryGenerated_fin_two_sInteger
    {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (RingOfIntegers K)))
    (hinf : Infinite ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K)ˣ) :
    IsBoundedlyElementaryGenerated (Fin 2)
      ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K)

/-! ### 2. Corollaries from Morgan–Rapinchuk–Sury -/

/-- Over an $S$-integer ring of a number field with infinitely many units,
`elementaryMatrixSubgroup (Fin 2) (S.integer K) = ⊤`. -/
@[megatheorem_corollary]
theorem elementaryMatrixSubgroup_fin_two_sInteger_eq_top
    {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (RingOfIntegers K)))
    (hinf : Infinite ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K)ˣ) :
    elementaryMatrixSubgroup (Fin 2)
        ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K) = ⊤ :=
  ((isBoundedlyElementaryGenerated_iff (Fin 2) _).mp
    (isBoundedlyElementaryGenerated_fin_two_sInteger S hinf)).1

/-- Over an $S$-integer ring of a number field with infinitely many units,
`elementaryMatrixSubgroup (Fin 2) (S.integer K)` is boundedly elementary generated. -/
@[megatheorem_corollary]
theorem elementaryBoundedlyGenerated_fin_two_sInteger
    {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (RingOfIntegers K)))
    (hinf : Infinite ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K)ˣ) :
    ElementaryBoundedlyGenerated (Fin 2)
      ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K) :=
  ((isBoundedlyElementaryGenerated_iff (Fin 2) _).mp
    (isBoundedlyElementaryGenerated_fin_two_sInteger S hinf)).2

/-- For any nonzero ideal `I` of an $S$-integer ring of a number field with infinitely many units,
`relElementarySubgroup (Fin 2) (S.integer K) I` has finite index in
`elementaryMatrixSubgroup (Fin 2) (S.integer K)`. -/
@[megatheorem_corollary]
theorem finiteIndex_relElementarySubgroup_fin_two_sInteger
    {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (RingOfIntegers K)))
    (hinf : Infinite ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K)ˣ)
    {I : Ideal ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K)}
    (hI : I ≠ ⊥) :
    ((relElementarySubgroup (Fin 2)
        ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K) I).subgroupOf
      (elementaryMatrixSubgroup (Fin 2)
        ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K))).FiniteIndex := by
  have _ : Ring.HasFiniteQuotients
      ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K) :=
    PaperLib.Set.integer.hasFiniteQuotients
  have _ :
      Finite (((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K) ⧸ I) :=
    Ring.HasFiniteQuotients.finiteQuotient hI
  exact finiteIndex_relElementarySubgroup_subgroupOf (Fin 2) _ I
    (elementaryBoundedlyGenerated_fin_two_sInteger S hinf)

/-- For any nonzero ideal `I` of an $S$-integer ring of a number field with infinitely many units,
`relElementarySubgroup (Fin 2) (S.integer K) I` factors into a finite product of conjugates of
root subgroups. -/
@[megatheorem_corollary]
theorem exists_list_prod_relElementarySubgroup_fin_two_sInteger
    {K : Type*} [Field K] [NumberField K]
    (S : Finset (HeightOneSpectrum (RingOfIntegers K)))
    (hinf : Infinite ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K)ˣ)
    {I : Ideal ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K)}
    (hI : I ≠ ⊥) :
    ∃ ps : List (elementaryMatrixSubgroup (Fin 2)
        ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K) ×
        { p : Fin 2 × Fin 2 // p.1 ≠ p.2 }),
      ∀ g ∈ relElementarySubgroup (Fin 2)
          ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K) I,
        ∃ zs : Fin ps.length → I,
          g = (List.ofFn fun k ↦
            (ps[k].1 : SpecialLinearGroup (Fin 2)
                ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K)) *
              transvection ps[k].2.2 (zs k :
                ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K)) *
              (ps[k].1 : SpecialLinearGroup (Fin 2)
                ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K))⁻¹).prod := by
  have _ : Ring.HasFiniteQuotients
      ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K) :=
    PaperLib.Set.integer.hasFiniteQuotients
  have _ :
      Finite (((S : _root_.Set (HeightOneSpectrum (RingOfIntegers K))).integer K) ⧸ I) :=
    Ring.HasFiniteQuotients.finiteQuotient hI
  exact exists_list_prod_relElementarySubgroup (Fin 2) _ I
    (elementaryBoundedlyGenerated_fin_two_sInteger S hinf)

/-- For every rational prime `p`, `SL(2, Localization.Away (p : ℤ))` is boundedly generated by
elementary transvections. -/
@[megatheorem_corollary]
theorem isBoundedlyElementaryGenerated_fin_two_localizationAway_natPrime
    (p : ℕ) [hp : Fact p.Prime] :
    IsBoundedlyElementaryGenerated (Fin 2) (Localization.Away (p : ℤ)) := by
  let v : HeightOneSpectrum (RingOfIntegers ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm ⟨p, hp.out⟩
  have hv : Rat.HeightOneSpectrum.natGenerator v = p :=
    congrArg Subtype.val
      (Equiv.apply_symm_apply
        (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)) ⟨p, hp.out⟩)
  let e := PaperLib.Localization.Away.ringEquivSIntegerRat hv
  have hinf_loc : Infinite (Localization.Away (p : ℤ))ˣ :=
    PaperLib.Localization.Away.infinite_units_natPrime
  let S : Finset (HeightOneSpectrum (RingOfIntegers ℚ)) := {v}
  have hS_set : (S : _root_.Set (HeightOneSpectrum (RingOfIntegers ℚ))) = {v} := by simp [S]
  let eS : Localization.Away (p : ℤ) ≃+*
      ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers ℚ))).integer ℚ) :=
    e.trans
      ((Subalgebra.equivOfEq _ _
        (congrArg (fun T ↦ _root_.Set.integer T ℚ) hS_set.symm)).toRingEquiv)
  have hinf_S : Infinite
      ((S : _root_.Set (HeightOneSpectrum (RingOfIntegers ℚ))).integer ℚ)ˣ :=
    (Units.mapEquiv eS.toMulEquiv).toEquiv.infinite_iff.mp hinf_loc
  have hS := isBoundedlyElementaryGenerated_fin_two_sInteger S hinf_S
  exact isBoundedlyElementaryGenerated_of_ringEquiv eS.symm hS

/-! ### 3. Unconditional Local Base Case and Sharpness Counterexamples -/

/-- Unconditional local base case (proved under standard Lean axioms): for every rational prime
`p`, `SL(2, ℤ_[p])` is boundedly elementary generated (with length at most `4`). -/
theorem isBoundedlyElementaryGenerated_fin_two_padicInt (p : ℕ) [Fact p.Prime] :
    IsBoundedlyElementaryGenerated (Fin 2) ℤ_[p] :=
  isBoundedlyElementaryGenerated_fin_two_of_isLocalRing

/-- Unconditional local reduction surjectivity (proved under standard Lean axioms): for every
prime `p` and `k : ℕ`, the reduction map `SL(2, ℤ_[p]) → SL(2, ZMod (p ^ k))` is surjective. -/
theorem surjective_map_toZModPow_fin_two_padicInt (p k : ℕ) [Fact p.Prime] :
    Function.Surjective
      (SpecialLinearGroup.map (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) :
        SpecialLinearGroup (Fin 2) ℤ_[p] →* SpecialLinearGroup (Fin 2) (ZMod (p ^ k))) := by
  intro B
  obtain ⟨A, hA⟩ := map_intCast_zmod_surjective (d := p ^ k) B
  refine ⟨SpecialLinearGroup.map (Int.castRingHom ℤ_[p]) A, ?_⟩
  change ((SpecialLinearGroup.map (PadicInt.toZModPow k)).comp
    (SpecialLinearGroup.map (Int.castRingHom ℤ_[p]))) A = B
  rw [map_comp_map, RingHom.ext_int ((PadicInt.toZModPow k).comp (Int.castRingHom ℤ_[p]))
    (Int.castRingHom (ZMod (p ^ k)))]
  exact hA

/-- Unconditional relative elementary finite-index witness for `ℤ_[p]`: for every prime `p` and
every nonzero ideal `I : Ideal ℤ_[p]`, `relElementarySubgroup (Fin 2) ℤ_[p] I` has finite index
in `SL(2, ℤ_[p])` and equals a finite product of conjugates of root subgroups. -/
theorem finiteIndex_relElementarySubgroup_padicInt (p : ℕ) [Fact p.Prime]
    {I : Ideal ℤ_[p]} (hI : I ≠ ⊥) :
    (relElementarySubgroup (Fin 2) ℤ_[p] I).FiniteIndex ∧
      ∃ ps : List (elementaryMatrixSubgroup (Fin 2) ℤ_[p] ×
          { q : Fin 2 × Fin 2 // q.1 ≠ q.2 }),
        ∀ g ∈ relElementarySubgroup (Fin 2) ℤ_[p] I,
          ∃ zs : Fin ps.length → I,
            g = (List.ofFn fun k ↦
              (ps[k].1 : SpecialLinearGroup (Fin 2) ℤ_[p]) *
                transvection ps[k].2.2 (zs k : ℤ_[p]) *
                (ps[k].1 : SpecialLinearGroup (Fin 2) ℤ_[p])⁻¹).prod := by
  have _ : Ring.HasFiniteQuotients ℤ_[p] := PaperLib.PadicInt.hasFiniteQuotients
  have _ : Finite (ℤ_[p] ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  have hb := isBoundedlyElementaryGenerated_fin_two_padicInt p
  have hbg := ((isBoundedlyElementaryGenerated_iff (Fin 2) ℤ_[p]).mp hb)
  have hsub_fi :
      ((relElementarySubgroup (Fin 2) ℤ_[p] I).subgroupOf
        (elementaryMatrixSubgroup (Fin 2) ℤ_[p])).FiniteIndex :=
    finiteIndex_relElementarySubgroup_subgroupOf (Fin 2) ℤ_[p] I hbg.2
  have hfi : (relElementarySubgroup (Fin 2) ℤ_[p] I).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff]
    have hmul := Subgroup.relIndex_mul_index
      (relElementarySubgroup_le_elementaryMatrixSubgroup (Fin 2) ℤ_[p] I)
    have htop : (elementaryMatrixSubgroup (Fin 2) ℤ_[p]).index = 1 := by
      rw [hbg.1, Subgroup.index_top]
    rw [htop, mul_one] at hmul
    rw [← hmul]
    exact hsub_fi.index_ne_zero
  exact ⟨hfi, exists_list_prod_relElementarySubgroup (Fin 2) ℤ_[p] I hbg.2⟩

/-- Unconditional sharpness counterexample (proved under standard Lean axioms): for `K = ℚ` and
`S = ∅`, the ring `(∅.integer ℚ) ≃+* ℤ` has finite unit group, and `SL(2, ∅.integer ℚ)` is
**not** boundedly elementary generated, showing that the infinite-$S$-unit hypothesis of
`PaperLib.Matrix.SpecialLinearGroup.isBoundedlyElementaryGenerated_fin_two_sInteger` cannot be
omitted. -/
theorem not_isBoundedlyElementaryGenerated_fin_two_sInteger_empty_rat :
    ¬ IsBoundedlyElementaryGenerated (Fin 2)
      (((∅ : Finset (HeightOneSpectrum (RingOfIntegers ℚ))) :
        _root_.Set (HeightOneSpectrum (RingOfIntegers ℚ))).integer ℚ) := by
  let e : ℤ ≃+*
      (((∅ : Finset (HeightOneSpectrum (RingOfIntegers ℚ))) :
        _root_.Set (HeightOneSpectrum (RingOfIntegers ℚ))).integer ℚ) :=
    RingEquiv.ofBijective (Int.castRingHom _)
      ⟨fun a b hab ↦ Int.cast_injective (congrArg Subtype.val hab), fun x ↦ by
        have hx : (x : ℚ) ∈
            (∅ : _root_.Set (HeightOneSpectrum (RingOfIntegers ℚ))).integer ℚ := by
          simpa using x.2
        obtain ⟨a, ha⟩ := (_root_.Set.mem_integer_empty_iff (R := RingOfIntegers ℚ) ℚ).mp hx
        obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective a
        have hnQ : ((Rat.ringOfIntegersEquiv.symm n : 𝓞 ℚ) : ℚ) = (n : ℚ) :=
          Rat.ringOfIntegersEquiv_symm_apply_coe n
        exact ⟨n, Subtype.ext (by simpa [hnQ] using ha)⟩⟩
  intro h
  exact not_isBoundedlyElementaryGenerated_fin_two_int
    (isBoundedlyElementaryGenerated_of_ringEquiv e.symm h)

end PaperLib.Matrix.SpecialLinearGroup
