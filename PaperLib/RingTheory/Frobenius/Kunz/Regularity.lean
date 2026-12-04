module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import PaperLib.RingTheory.Frobenius.BracketPower.Basic
import PaperLib.RingTheory.Frobenius.BracketPower.TightClosure
import PaperLib.RingTheory.Frobenius.BracketPower.Witnesses
import PaperLib.RingTheory.Frobenius.Kunz.Basic
import PaperLib.RingTheory.FrobeniusSplitting.FPurity
import PaperLib.RingTheory.Ideal.TrivSqZeroExt.DualNumber
import Mathlib.RingTheory.DualNumber
import TauCeti.Algebra.CharP.Frobenius.Flat
import TauCeti.Algebra.Module.SpanRank
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.Length.Endomorphism
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Descent
import TauCeti.RingTheory.RegularLocalRing.Parabola

/-!
# Kunz's Regularity Theorem and Non-Regular Witnesses

This module proves Kunz's 1969 local and global regularity theorems characterizing regular
Noetherian rings of prime characteristic `p` via flatness and faithful flatness of the absolute
Frobenius endomorphism `frobenius R p : R →+* R`, `x ↦ x ^ p`, together with the exact regular
Frobenius colength formula `p ^ (dim R * e)`, faithfully flat descent of regularity and Frobenius
flatness, and `[Nontrivial]` non-regular witnesses showing the sharpness of each hypothesis.

Whereas regularity implies flatness of Frobenius in all exponential characteristics (`p = 1` or
prime `p`) by `TauCeti.IsRegularLocalRing.flat_frobenius` and
`TauCeti.IsRegularRing.flat_frobenius`, Kunz's converse requires prime characteristic `p ≥ 2` and
follows from Herzog–Peskine–Szpiro syzygy vanishing
(`IsLocalRing.hasProjectiveDimensionLE_residueField_of_flat_iterateFrobenius`) together with
Serre's homological criterion `TauCeti.IsRegularLocalRing.of_hasProjectiveDimensionLE`.

For perfection and projective-dimension consequences on regular rings of characteristic `p`, see
also `IsPerfectClosure.injective_of_flat_frobenius` and `RingHom.Flat.of_isPerfectClosure` in
`TauCeti.RingTheory.Perfect.PerfectClosure`, and
`IsPerfectClosure.hasProjectiveDimensionLE_succ_of_isRegularRing` in
`TauCeti.RingTheory.Perfect.ProjectiveDimension`.

## Main declarations

- `IsRegularLocalRing.of_flat_iterateFrobenius`, `IsRegularLocalRing.of_flat_frobenius`,
  `IsLocalRing.tfae_isRegularLocalRing_flat_frobenius`,
  `IsLocalRing.isRegularLocalRing_iff_flat_frobenius`,
  `IsLocalRing.isRegularLocalRing_iff_faithfullyFlat_frobenius`,
  `IsRegularLocalRing.length_quotient_map_iterateFrobenius`: local Kunz theorem, five-way `TFAE`
  equivalence, and exact Frobenius colength formula `p ^ (dim R * e)`.
- `IsRegularRing.of_flat_iterateFrobenius`, `IsRegularRing.of_flat_frobenius`,
  `tfae_isRegularRing_flat_frobenius`, `isRegularRing_iff_flat_frobenius`,
  `isRegularRing_iff_faithfullyFlat_frobenius`,
  `IsRegularRing.flat_frobenius_of_faithfullyFlat`: global Kunz regularity theorem, five-way `TFAE`
  equivalence, and faithfully flat descent of regularity and Frobenius flatness.
- `Polynomial.instExpCharQuotientSpanXSq`,
  `Polynomial.not_flat_frobenius_quotient_span_X_sq`,
  `Polynomial.instExpCharOneRatQuotientSpanXSq`,
  `Polynomial.flat_frobenius_one_and_not_isRegularRing_rat_quotient_span_X_sq`,
  `MvPolynomial.instCharPPlaneCusp`, `MvPolynomial.instExpCharPlaneCusp`,
  `MvPolynomial.injective_and_not_flat_frobenius_plane_cusp`: domain-authentic `[Nontrivial]`
  witnesses on `(ZMod p)[X] ⧸ (X ^ 2)`, `ℚ[X] ⧸ (X ^ 2)`, and the plane cusp
  `(ZMod p)[X₀, X₁] ⧸ (X₀ ^ 2 - X₁ ^ 3)`.
-/

public section

open scoped Pointwise

section KunzRegularity

open IsLocalRing
open Ideal
open RingTheory.Sequence

universe u

private lemma length_quotient_pow_smul_of_isSMulRegular {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {x : R} (hx : IsSMulRegular M x) (k : ℕ) :
    Module.length R (M ⧸ ((x ^ k) • ⊤ : Submodule R M)) =
      (k : ℕ∞) * Module.length R (M ⧸ (x • ⊤ : Submodule R M)) := by
  rw [← TauCeti.range_lsmul_eq_smul_top, ← TauCeti.range_lsmul_eq_smul_top]
  induction k with
  | zero =>
    have htop : LinearMap.range (LinearMap.lsmul R M (x ^ 0)) = ⊤ := by
      rw [TauCeti.range_lsmul_eq_smul_top, pow_zero, one_smul]
    have : Subsingleton (M ⧸ LinearMap.range (LinearMap.lsmul R M (x ^ 0))) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    simp
  | succ k ih =>
    have hcomp : LinearMap.lsmul R M (x ^ (k + 1)) =
        LinearMap.lsmul R M x ∘ₗ LinearMap.lsmul R M (x ^ k) := by
      ext m; rw [LinearMap.comp_apply, LinearMap.lsmul_apply, LinearMap.lsmul_apply,
        LinearMap.lsmul_apply, ← mul_smul, ← pow_succ']
    have hx_inj : Function.Injective (LinearMap.lsmul R M x) := hx
    rw [hcomp, TauCeti.length_quotient_range_comp hx_inj, ih, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_comm]

/-- If `(R, 𝔪)` is a Noetherian local ring of prime characteristic `p` and `iterateFrobenius R p e`
is flat for some `1 ≤ e`, then `R` is a regular local ring. -/
theorem IsRegularLocalRing.of_flat_iterateFrobenius {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p] {e : ℕ} (he : 1 ≤ e)
    (hflat : (iterateFrobenius R p e).Flat) : IsRegularLocalRing R := by
  classical
  obtain ⟨s, hs⟩ := (maximalIdeal R).fg_of_isNoetherianRing
  let eqv := s.equivFin
  let x : Fin s.card → R := fun i ↦ (eqv.symm i).1
  have hrange : Set.range x = (s : Set R) := by
    ext r
    simp only [Set.mem_range, x]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eqv.symm i).2, fun hr ↦ ⟨eqv ⟨r, hr⟩, by simp⟩⟩
  have hpd := IsLocalRing.hasProjectiveDimensionLE_residueField_of_flat_iterateFrobenius
    p he hflat x (hrange.symm ▸ hs)
  have : CategoryTheory.HasProjectiveDimensionLE
      (ModuleCat.of R (Shrink.{u} (R ⧸ maximalIdeal R))) (s.card + 1) :=
    CategoryTheory.hasProjectiveDimensionLT_of_iso
      (Shrink.linearEquiv.{u} R (R ⧸ maximalIdeal R)).symm.toModuleIso (s.card + 1 + 1)
  exact TauCeti.IsRegularLocalRing.of_hasProjectiveDimensionLE (s.card + 1)

/-- **Kunz's local regularity theorem.** If `(R, 𝔪)` is a Noetherian local ring of prime
characteristic `p` whose Frobenius endomorphism `frobenius R p` is flat, then `R` is a regular local
ring. -/
theorem IsRegularLocalRing.of_flat_frobenius {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) :
    IsRegularLocalRing R :=
  IsRegularLocalRing.of_flat_iterateFrobenius p le_rfl (by rwa [iterateFrobenius_one])

/-- **Kunz's local five-way equivalence.** For a Noetherian local ring `(R, 𝔪)` of prime
characteristic `p`, the following conditions are equivalent:
1. `IsRegularLocalRing R`;
2. `(frobenius R p).Flat`;
3. `(frobenius R p).FaithfullyFlat`;
4. `∀ e : ℕ, (iterateFrobenius R p e).Flat`;
5. `∃ e ≥ 1, (iterateFrobenius R p e).Flat`. -/
theorem IsLocalRing.tfae_isRegularLocalRing_flat_frobenius {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    List.TFAE [IsRegularLocalRing R,
      (frobenius R p).Flat,
      (frobenius R p).FaithfullyFlat,
      ∀ e : ℕ, (iterateFrobenius R p e).Flat,
      ∃ e ≥ 1, (iterateFrobenius R p e).Flat] := by
  have : ExpChar R p := .prime Fact.out
  tfae_have 1 → 2 := fun h ↦ @TauCeti.IsRegularLocalRing.flat_frobenius R _ p _ h
  tfae_have 2 ↔ 3 := by
    rw [← iterateFrobenius_one (R := R) p, RingHom.faithfullyFlat_iterateFrobenius_iff_flat]
  tfae_have 2 → 4 := fun h e ↦ TauCeti.flat_iterateFrobenius p h e
  tfae_have 4 → 5 := fun h ↦ ⟨1, le_rfl, h 1⟩
  tfae_have 5 → 1 := fun ⟨e, he, hflat⟩ ↦ IsRegularLocalRing.of_flat_iterateFrobenius p he hflat
  tfae_finish

/-- A Noetherian local ring of prime characteristic `p` is regular if and only if its Frobenius
endomorphism is flat. -/
theorem IsLocalRing.isRegularLocalRing_iff_flat_frobenius {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    IsRegularLocalRing R ↔ (frobenius R p).Flat :=
  (IsLocalRing.tfae_isRegularLocalRing_flat_frobenius p).out 1 2

/-- A Noetherian local ring of prime characteristic `p` is regular if and only if its Frobenius
endomorphism is faithfully flat. -/
theorem IsLocalRing.isRegularLocalRing_iff_faithfullyFlat_frobenius {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (p : ℕ) [Fact p.Prime] [CharP R p] :
    IsRegularLocalRing R ↔ (frobenius R p).FaithfullyFlat :=
  (IsLocalRing.tfae_isRegularLocalRing_flat_frobenius p).out 1 3

private lemma isSMulRegular_last_of_isWeaklyRegular {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (rs : List R) (x : R) (h : IsWeaklyRegular M (rs ++ [x])) :
    IsSMulRegular (M ⧸ (ofList rs • ⊤ : Submodule R M)) x := by
  induction rs generalizing M with
  | nil =>
    rw [List.nil_append, isWeaklyRegular_cons_iff] at h
    let e : (M ⧸ (ofList ([] : List R) • ⊤ : Submodule R M)) ≃ₗ[R] M :=
      Submodule.quotEquivOfEqBot _ (by rw [ofList_nil, Submodule.bot_smul])
    exact e.symm.isSMulRegular_congr x |>.mp h.1
  | cons r rs ih =>
    rw [List.cons_append, isWeaklyRegular_cons_iff] at h
    exact (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs).isSMulRegular_congr x
      |>.mpr (ih (M := QuotSMulTop r M) h.2)

private noncomputable def quotientSmulTopQuotientEquivSup {R : Type*} [CommRing R]
    (J : Ideal R) (a : R) :
    ((R ⧸ J) ⧸ (a • ⊤ : Submodule R (R ⧸ J))) ≃ₗ[R] R ⧸ (J ⊔ span {a}) :=
  (Submodule.quotEquivOfEq _ _ (by
    ext z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
      Submodule.mem_map, Ideal.mem_span_singleton]
    exact ⟨fun ⟨q, hq⟩ ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q; exact ⟨a * s, ⟨s, rfl⟩, hq⟩,
      fun ⟨_, ⟨s, rfl⟩, hw⟩ ↦ ⟨Ideal.Quotient.mk J s, hw⟩⟩)).trans
    (Submodule.quotientQuotientEquivQuotientSup J (span {a}))

private lemma length_quotient_maximalIdeal_map_frobenius_aux (d : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (p : ℕ) [Fact p.Prime] [CharP R p],
      (maximalIdeal R).spanFinrank = d →
      Module.length R (R ⧸ (maximalIdeal R).map (frobenius R p)) = (p : ℕ∞) ^ d := by
  induction d with
  | zero =>
    intro R _ _ p _ _ hd
    have hm : maximalIdeal R = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal R).fg_of_isNoetherianRing).mp hd
    rw [hm, Ideal.map_bot, pow_zero, ← hm]
    exact (maximalIdeal R).length_quotient_eq_one
  | succ d ih =>
    intro R _ _ p _ _ hd
    obtain ⟨s, hcard, hspan⟩ :=
      Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal R).fg_of_isNoetherianRing
    obtain ⟨x, rs, hlist⟩ :=
      List.exists_cons_of_length_eq_add_one (by simpa [hd] using hcard : s.toList.length = d + 1)
    have hrs_len : rs.length = d := by
      have h1 := congr_arg List.length hlist
      simp only [Finset.length_toList, List.length_cons] at h1; omega
    have hofList : ofList (x :: rs) = maximalIdeal R := by rw [← hlist]; simpa [ofList] using hspan
    have hmem : ∀ r ∈ x :: rs, r ∈ maximalIdeal R := fun r hr ↦ hofList ▸ subset_span hr
    have hxm : x ∈ maximalIdeal R := hmem x List.mem_cons_self
    let mk := Ideal.Quotient.mk (span {x})
    have hmap_mk : (maximalIdeal R).map mk = ofList (rs.map mk) := by
      rw [← hofList, map_ofList]; simp [mk]
    have hx2 : x ∉ maximalIdeal R ^ 2 := fun hx2 ↦ by
      have hsq := TauCeti.IsLocalRing.spanFinrank_map_maximalIdeal_quotient_of_le_sq
        (maximalIdeal R).fg_of_isNoetherianRing ((span_singleton_le_iff_mem _).mpr hx2)
      have hle_rs : (ofList (rs.map mk)).spanFinrank ≤ rs.length :=
        (Submodule.spanFinrank_span_list_le_length (rs.map mk)).trans_eq (List.length_map _)
      rw [hmap_mk, hd] at hsq; omega
    have hx0 : x ≠ 0 := fun h ↦ hx2 (h ▸ zero_mem _)
    have : IsRegularLocalRing (R ⧸ span {x}) :=
      TauCeti.IsRegularLocalRing.quotient_span_singleton hxm hx2
    have hd' : (maximalIdeal (R ⧸ span {x})).spanFinrank = d := by
      have hdrop :=
        TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_span_singleton_add_one hx0
      omega
    have : CharP (R ⧸ span {x}) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
      rw [← map_natCast mk, CharP.cast_eq_zero, map_zero]
    let seq : List R := rs.map (frobenius R p) ++ [x]
    have hseq_mem : ∀ r ∈ seq, r ∈ maximalIdeal R := fun r hr ↦ by
      rcases List.mem_append.mp hr with hr_frob | hr_x
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr_frob
        exact Ideal.pow_mem_of_mem _ (hmem y (List.mem_cons_of_mem x hy)) p (Fact.out : p.Prime).pos
      · exact (List.mem_singleton.mp hr_x) ▸ hxm
    have hseq_rad : maximalIdeal R ≤ (ofList seq ⊔ Module.annihilator R R).radical := by
      refine le_trans ?_ (Ideal.radical_mono le_sup_left)
      rw [← hofList, ofList, span_le]
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hrs
      · refine ⟨1, ?_⟩
        rw [pow_one]
        exact subset_span (List.mem_append_right _ (List.mem_singleton_self _))
      · refine ⟨p, ?_⟩
        exact subset_span (List.mem_append_left _ (List.mem_map_of_mem (f := frobenius R p) hrs))
    have hseq_reg : IsRegular R seq :=
      TauCeti.IsRegularLocalRing.isCohenMacaulay.isRegular_of_le_radical hseq_mem hseq_rad (by
        rw [Module.supportDim_self_eq_ringKrullDim,
          ← IsRegularLocalRing.spanFinrank_maximalIdeal, hd]
        simp [seq, hrs_len])
    let J : Ideal R := ofList (rs.map (frobenius R p))
    have hx_reg_N : IsSMulRegular (R ⧸ J) x := by
      let eN : (R ⧸ (J • ⊤ : Submodule R R)) ≃ₗ[R] R ⧸ J :=
        Submodule.quotEquivOfEq _ _ (by rw [smul_eq_mul, Ideal.mul_top])
      exact eN.isSMulRegular_congr x |>.mp
        (isSMulRegular_last_of_isWeaklyRegular (rs.map (frobenius R p)) x
          hseq_reg.toIsWeaklyRegular)
    have hLHS : Module.length R ((R ⧸ J) ⧸ ((x ^ p) • ⊤ : Submodule R (R ⧸ J))) =
        Module.length R (R ⧸ (maximalIdeal R).map (frobenius R p)) := by
      have hm_frob : (maximalIdeal R).map (frobenius R p) = J ⊔ span {x ^ p} := by
        rw [← hofList, map_ofList, List.map_cons, ofList_cons, sup_comm]; rfl
      rw [(quotientSmulTopQuotientEquivSup J (x ^ p)).length_eq, hm_frob]
    have hRHS : Module.length R ((R ⧸ J) ⧸ (x • ⊤ : Submodule R (R ⧸ J))) =
        Module.length (R ⧸ span {x})
          ((R ⧸ span {x}) ⧸ (maximalIdeal (R ⧸ span {x})).map (frobenius (R ⧸ span {x}) p)) := by
      have hm_quot : (maximalIdeal (R ⧸ span {x})).map (frobenius (R ⧸ span {x}) p) = J.map mk := by
        change _ = (ofList (rs.map (frobenius R p))).map mk
        rw [← map_maximalIdeal_of_surjective mk Ideal.Quotient.mk_surjective, hmap_mk,
          map_ofList, List.map_map, map_ofList, List.map_map]
        exact congr_arg ofList (congr_arg (fun f ↦ List.map f rs)
          (funext fun y ↦ (mk.map_frobenius p y).symm))
      let e_sup : (R ⧸ (J ⊔ span {x})) ≃+*
          ((R ⧸ span {x}) ⧸ (maximalIdeal (R ⧸ span {x})).map (frobenius (R ⧸ span {x}) p)) :=
        (Ideal.quotEquivOfEq (sup_comm J (span {x}))).trans
          ((DoubleQuot.quotQuotEquivQuotSup (span {x}) J).symm.trans
            (Ideal.quotEquivOfEq hm_quot.symm))
      let e_lin : (R ⧸ (J ⊔ span {x})) ≃ₗ[R]
          ((R ⧸ span {x}) ⧸ (maximalIdeal (R ⧸ span {x})).map (frobenius (R ⧸ span {x}) p)) :=
        { e_sup with
          map_smul' r z := by
            obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
            change e_sup (Ideal.Quotient.mk _ r * Ideal.Quotient.mk _ y) =
              r • e_sup (Ideal.Quotient.mk _ y)
            rw [map_mul e_sup]
            have hr : e_sup (Ideal.Quotient.mk _ r) = algebraMap R _ r := by
              simp [e_sup, DoubleQuot.quotQuotEquivQuotSup_symm_quotQuotMk]
              rfl
            rw [hr, ← algebraMap_smul
              ((R ⧸ span {x}) ⧸ (maximalIdeal (R ⧸ span {x})).map (frobenius (R ⧸ span {x}) p)) r,
              smul_eq_mul] }
      rw [(quotientSmulTopQuotientEquivSup J x).length_eq, e_lin.length_eq,
        Module.length_eq_of_surjective (S := R) (R := R ⧸ span {x}) Ideal.Quotient.mk_surjective]
    rw [← hLHS, length_quotient_pow_smul_of_isSMulRegular hx_reg_N p, hRHS,
      ih (R ⧸ span {x}) p hd', pow_succ']

/-- **Exact Frobenius colength formula on a regular local ring.** Let `(R, 𝔪)` be a regular local
ring of prime characteristic `p`. For every `e : ℕ`, the colength of the `e`-th Frobenius bracket
power of `𝔪` is
`Module.length R (R ⧸ (maximalIdeal R).map (iterateFrobenius R p e)) =`
`(p : ℕ∞) ^ ((maximalIdeal R).spanFinrank * e)`. -/
theorem IsRegularLocalRing.length_quotient_map_iterateFrobenius {R : Type u} [CommRing R]
    [IsRegularLocalRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (e : ℕ) :
    Module.length R (R ⧸ (maximalIdeal R).map (iterateFrobenius R p e)) =
      (p : ℕ∞) ^ ((maximalIdeal R).spanFinrank * e) := by
  have : ExpChar R p := .prime Fact.out
  rw [IsLocalRing.length_quotient_maximalIdeal_map_iterateFrobenius_of_flat p
      (TauCeti.IsRegularLocalRing.flat_frobenius p) e,
    length_quotient_maximalIdeal_map_frobenius_aux (maximalIdeal R).spanFinrank R p rfl, ← pow_mul]

/-- If `R` is a Noetherian commutative ring of prime characteristic `p` and
`iterateFrobenius R p e` is flat for some `1 ≤ e`, then `R` is a regular ring. -/
theorem IsRegularRing.of_flat_iterateFrobenius {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] {e : ℕ} (he : 1 ≤ e)
    (hflat : (iterateFrobenius R p e).Flat) : IsRegularRing R := by
  refine isRegularRing_iff.mpr fun P hP ↦ ?_
  have hQ : P.comap (iterateFrobenius R p e) = P :=
    Ideal.ext fun _ ↦ hP.pow_mem_iff_mem (p ^ e) (pow_pos (Fact.out : p.Prime).pos e)
  have : CharP (Localization.AtPrime P) p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).mpr <| by
      rw [← map_natCast (algebraMap R _), CharP.cast_eq_zero, map_zero]
  have hloc_flat : (Localization.localRingHom P P (iterateFrobenius R p e) hQ.symm).Flat :=
    hflat.localRingHom P P hQ.symm
  have heq : Localization.localRingHom P P (iterateFrobenius R p e) hQ.symm =
      iterateFrobenius (Localization.AtPrime P) p e :=
    IsLocalization.ringHom_ext P.primeCompl <| RingHom.ext fun a ↦ by
      simp [Localization.localRingHom_to_map, iterateFrobenius_def]
  rw [heq] at hloc_flat
  exact IsRegularLocalRing.of_flat_iterateFrobenius p he hloc_flat

/-- **Global Kunz regularity theorem.** If `R` is a Noetherian commutative ring of prime
characteristic `p` whose Frobenius endomorphism `frobenius R p` is flat, then `R` is a regular
ring. -/
theorem IsRegularRing.of_flat_frobenius {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (hflat : (frobenius R p).Flat) : IsRegularRing R :=
  IsRegularRing.of_flat_iterateFrobenius p le_rfl (by rwa [iterateFrobenius_one])

/-- **Global Kunz five-way equivalence.** For a Noetherian commutative ring `R` of prime
characteristic `p`, the following conditions are equivalent:
1. `IsRegularRing R`;
2. `(frobenius R p).Flat`;
3. `(frobenius R p).FaithfullyFlat`;
4. `∀ e : ℕ, (iterateFrobenius R p e).Flat`;
5. `∃ e ≥ 1, (iterateFrobenius R p e).Flat`. -/
theorem tfae_isRegularRing_flat_frobenius {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] :
    List.TFAE [IsRegularRing R,
      (frobenius R p).Flat,
      (frobenius R p).FaithfullyFlat,
      ∀ e : ℕ, (iterateFrobenius R p e).Flat,
      ∃ e ≥ 1, (iterateFrobenius R p e).Flat] := by
  have : ExpChar R p := .prime Fact.out
  tfae_have 1 → 2 := fun h ↦ @TauCeti.IsRegularRing.flat_frobenius R _ p _ h
  tfae_have 2 ↔ 3 := by
    rw [← iterateFrobenius_one (R := R) p, RingHom.faithfullyFlat_iterateFrobenius_iff_flat]
  tfae_have 2 → 4 := fun h e ↦ TauCeti.flat_iterateFrobenius p h e
  tfae_have 4 → 5 := fun h ↦ ⟨1, le_rfl, h 1⟩
  tfae_have 5 → 1 := fun ⟨e, he, hflat⟩ ↦ IsRegularRing.of_flat_iterateFrobenius p he hflat
  tfae_finish

/-- A Noetherian commutative ring of prime characteristic `p` is regular if and only if its
Frobenius endomorphism is flat. -/
theorem isRegularRing_iff_flat_frobenius {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] :
    IsRegularRing R ↔ (frobenius R p).Flat :=
  (tfae_isRegularRing_flat_frobenius p).out 1 2

/-- A Noetherian commutative ring of prime characteristic `p` is regular if and only if its
Frobenius endomorphism is faithfully flat. -/
theorem isRegularRing_iff_faithfullyFlat_frobenius {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] :
    IsRegularRing R ↔ (frobenius R p).FaithfullyFlat :=
  (tfae_isRegularRing_flat_frobenius p).out 1 3

/-- **Frobenius flatness descent along faithfully flat regular extensions.** If `S` is a regular
ring of prime characteristic `p` that is faithfully flat over a commutative ring `A` of
characteristic `p`, then `A` is a regular ring (in particular Noetherian) and `frobenius A p` is
flat. -/
theorem IsRegularRing.flat_frobenius_of_faithfullyFlat {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] (p : ℕ) [Fact p.Prime] [CharP A p] [IsRegularRing S]
    [Module.FaithfullyFlat A S] :
    IsRegularRing A ∧ (frobenius A p).Flat := by
  have : ExpChar A p := .prime Fact.out
  have hreg : IsRegularRing A := TauCeti.IsRegularRing.of_faithfullyFlat (S := S)
  exact ⟨hreg, TauCeti.IsRegularRing.flat_frobenius p⟩

end KunzRegularity

section NonregularWitnesses

section TruncatedPolynomial

namespace Polynomial

/-- The truncated polynomial quotient `R₀ = (ZMod p)[X] ⧸ (X ^ 2)` (`[Fact p.Prime]`) carries
exponential characteristic `p`. -/
scoped instance instExpCharQuotientSpanXSq (p : ℕ) [Fact p.Prime] :
    ExpChar (Polynomial (ZMod p) ⧸
      Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial (ZMod p)))) p := by
  have : Nontrivial (Polynomial (ZMod p) ⧸
      Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial (ZMod p)))) :=
    (DualNumber.quotientSpanXSqAlgEquiv (ZMod p)).toEquiv.nontrivial
  have hp : p.Prime := Fact.out
  have : CharP (Polynomial (ZMod p) ⧸
      Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial (ZMod p)))) p :=
    CharP.of_ringHom_of_ne_zero
      (algebraMap (ZMod p) (Polynomial (ZMod p) ⧸
        Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial (ZMod p))))) p hp.ne_zero
  exact .prime hp

/-- On `R₀ = (ZMod p)[X] ⧸ (X ^ 2)` (`[Fact p.Prime]`), `R₀` is a nontrivial Noetherian local ring
of characteristic `p` whose Frobenius endomorphism is not flat and which is not a regular local
ring. -/
theorem not_flat_frobenius_quotient_span_X_sq (p : ℕ) [Fact p.Prime] :
    Nontrivial (Polynomial (ZMod p) ⧸
        Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial (ZMod p)))) ∧
      IsLocalRing (Polynomial (ZMod p) ⧸
        Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial (ZMod p)))) ∧
      IsNoetherianRing (Polynomial (ZMod p) ⧸
        Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial (ZMod p)))) ∧
      ¬ (frobenius (Polynomial (ZMod p) ⧸
        Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial (ZMod p)))) p).Flat ∧
      ¬ IsRegularLocalRing (Polynomial (ZMod p) ⧸
        Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial (ZMod p)))) := by
  let R₀ := Polynomial (ZMod p) ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial (ZMod p)))
  let e : R₀ ≃+* DualNumber (ZMod p) := (DualNumber.quotientSpanXSqAlgEquiv (ZMod p)).toRingEquiv
  have hnot_red : ¬ IsReduced R₀ := fun _ ↦
    DualNumber.not_isReduced (R := ZMod p) (isReduced_of_injective e.symm e.symm.injective)
  have hnot_flat : ¬ (frobenius R₀ p).Flat := fun hflat ↦
    hnot_red (TauCeti.isReduced_of_flat_frobenius p (Fact.out : p.Prime).one_lt hflat)
  exact ⟨e.toEquiv.nontrivial, e.symm.isLocalRing, inferInstance, hnot_flat, fun hreg ↦
    hnot_flat (@TauCeti.IsRegularLocalRing.flat_frobenius R₀ _ p _ hreg)⟩

/-- The truncated rational polynomial quotient `Q₀ = ℚ[X] ⧸ (X ^ 2)` carries exponential
characteristic `1`. -/
scoped instance instExpCharOneRatQuotientSpanXSq :
    ExpChar (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial ℚ))) 1 := by
  let e := DualNumber.quotientSpanXSqAlgEquiv ℚ
  have hinj : Function.Injective
      (algebraMap ℚ (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial ℚ)))) := by
    intro a b hab
    have h1 := congr_arg e hab
    rw [e.commutes, e.commutes] at h1
    exact RingHom.injective (algebraMap ℚ (DualNumber ℚ)) h1
  have : CharZero (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial ℚ))) :=
    charZero_of_injective_algebraMap hinj
  exact .zero

/-- On `Q₀ = ℚ[X] ⧸ (X ^ 2)` in exponential characteristic `1`, `Q₀` is a nontrivial local ring on
which `frobenius Q₀ 1` (the identity) is flat even though `Q₀` is not a regular ring, showing that
prime characteristic `p ≥ 2` is essential in Kunz's converse. -/
theorem flat_frobenius_one_and_not_isRegularRing_rat_quotient_span_X_sq :
    Nontrivial (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial ℚ))) ∧
      IsLocalRing (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial ℚ))) ∧
      (frobenius (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial ℚ))) 1).Flat ∧
      ¬ IsRegularRing (Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial ℚ))) := by
  let Q₀ := Polynomial ℚ ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial ℚ))
  let e : Q₀ ≃+* DualNumber ℚ := (DualNumber.quotientSpanXSqAlgEquiv ℚ).toRingEquiv
  have hflat : (frobenius Q₀ 1).Flat :=
    RingHom.Flat.of_bijective
      ⟨fun a b h ↦ by simpa [frobenius_def] using h, fun a ↦ ⟨a, by simp [frobenius_def]⟩⟩
  have hnot_red : ¬ IsReduced Q₀ := fun _ ↦
    DualNumber.not_isReduced (R := ℚ) (isReduced_of_injective e.symm e.symm.injective)
  exact ⟨e.toEquiv.nontrivial, e.symm.isLocalRing, hflat, fun hreg ↦
    hnot_red (@TauCeti.IsRegularRing.isReduced Q₀ _ hreg)⟩

end Polynomial

end TruncatedPolynomial

section PlaneCusp

open scoped CuspidalCubicRing

private lemma isDomain_plane_cusp (p : ℕ) [Fact p.Prime] :
    IsDomain (MvPolynomial (Fin 2) (ZMod p) ⧸
      Ideal.span ({MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3} :
        Set (MvPolynomial (Fin 2) (ZMod p)))) := by
  let swapEquiv := MvPolynomial.renameEquiv (ZMod p) (Equiv.swap (0 : Fin 2) 1)
  have hmap : (Ideal.span ({MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3} :
      Set (MvPolynomial (Fin 2) (ZMod p)))).map swapEquiv.toRingHom =
      cuspidalCubicRelIdeal p := by
    rw [Ideal.map_span, Set.image_singleton, cuspidalCubicRelIdeal_def]
    congr 1; simp [swapEquiv]
  let e := Ideal.quotientEquiv _ _ swapEquiv.toRingEquiv hmap.symm
  exact Function.Injective.isDomain e.toRingHom e.injective

private lemma not_isRegularRing_plane_cusp (K : Type*) [Field K] :
    ¬ IsRegularRing (MvPolynomial (Fin 2) K ⧸
      Ideal.span ({MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3} :
        Set (MvPolynomial (Fin 2) K))) := by
  let swapEquiv := MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1)
  let I₀ : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span ({MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3} : Set (MvPolynomial (Fin 2) K))
  let I₁ : Ideal (MvPolynomial (Fin 2) K) :=
    Ideal.span ({MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3} : Set (MvPolynomial (Fin 2) K))
  have hmap_I : I₀.map swapEquiv.toRingHom = I₁ := by
    rw [Ideal.map_span, Set.image_singleton]; congr 1; simp [swapEquiv]
  intro hreg₀
  have hreg₁ : IsRegularRing (MvPolynomial (Fin 2) K ⧸ I₁) :=
    IsRegularRing.of_ringEquiv (Ideal.quotientEquiv I₀ I₁ swapEquiv.toRingEquiv hmap_I.symm)
  let origin := (IsLocalRing.maximalIdeal K).comap (MvPolynomial.constantCoeff (σ := Fin 2))
  have hI₁_le : I₁ ≤ origin := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change MvPolynomial.constantCoeff (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3) ∈
      IsLocalRing.maximalIdeal K
    simp
  let P : Ideal (MvPolynomial (Fin 2) K ⧸ I₁) := origin.map (Ideal.Quotient.mk I₁)
  have hP_prime : P.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hcomap_P : P.comap (Ideal.Quotient.mk I₁) = origin := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hI₁_le]
  let B := Localization.AtPrime origin
  let gB : B := algebraMap (MvPolynomial (Fin 2) K) B (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 3)
  have hspan_B : I₁.map (algebraMap (MvPolynomial (Fin 2) K) B) = Ideal.span ({gB} : Set B) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hsub : Algebra.algebraMapSubmonoid (MvPolynomial (Fin 2) K ⧸ I₁) origin.primeCompl =
      P.primeCompl := by
    ext a; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨fun ⟨b, hb, hba⟩ haP ↦ ?_, fun haP ↦
      ⟨a, fun ha_orig ↦ haP (Ideal.mem_map_of_mem _ ha_orig), rfl⟩⟩
    change Ideal.Quotient.mk I₁ b = Ideal.Quotient.mk I₁ a at hba
    have ha_orig : a ∈ origin := by rw [← hcomap_P]; exact haP
    exact hb (by simpa using add_mem (hI₁_le (Ideal.Quotient.eq.mp hba)) ha_orig)
  have hloc : IsLocalization P.primeCompl (B ⧸ I₁.map (algebraMap (MvPolynomial (Fin 2) K) B)) :=
    hsub ▸ inferInstance
  have hreg_P : IsRegularLocalRing (Localization.AtPrime P) :=
    @IsRegularRing.isRegularLocalRing_localization _ _ hreg₁ P hP_prime
  exact (@TauCeti.IsRegularLocalRing.parabola_regular_and_cusp_not_regular K _ _ _).2.2
    (@IsRegularLocalRing.of_ringEquiv (Localization.AtPrime P) _ hreg_P _ _
      ((IsLocalization.algEquiv P.primeCompl
        (B ⧸ I₁.map (algebraMap (MvPolynomial (Fin 2) K) B))
        (Localization.AtPrime P)).toRingEquiv.symm.trans
        (Ideal.quotientEquivAlgOfEq (MvPolynomial (Fin 2) K) hspan_B).toRingEquiv))

namespace MvPolynomial

/-- The plane cusp coordinate ring `(ZMod p)[X₀, X₁] ⧸ (X₀ ^ 2 - X₁ ^ 3)` (`[Fact p.Prime]`) carries
characteristic `p`. -/
scoped instance instCharPPlaneCusp (p : ℕ) [Fact p.Prime] :
    CharP (MvPolynomial (Fin 2) (ZMod p) ⧸
      Ideal.span ({MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3} :
        Set (MvPolynomial (Fin 2) (ZMod p)))) p := by
  have : IsDomain (MvPolynomial (Fin 2) (ZMod p) ⧸
      Ideal.span ({MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3} :
        Set (MvPolynomial (Fin 2) (ZMod p)))) := isDomain_plane_cusp p
  exact CharP.of_ringHom_of_ne_zero
    (algebraMap (ZMod p) (MvPolynomial (Fin 2) (ZMod p) ⧸
      Ideal.span ({MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3} :
        Set (MvPolynomial (Fin 2) (ZMod p))))) p (Fact.out : p.Prime).ne_zero

/-- The plane cusp coordinate ring `(ZMod p)[X₀, X₁] ⧸ (X₀ ^ 2 - X₁ ^ 3)` (`[Fact p.Prime]`) carries
exponential characteristic `p`. -/
scoped instance instExpCharPlaneCusp (p : ℕ) [Fact p.Prime] :
    ExpChar (MvPolynomial (Fin 2) (ZMod p) ⧸
      Ideal.span ({MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3} :
        Set (MvPolynomial (Fin 2) (ZMod p)))) p :=
  .prime Fact.out

/-- On the plane cusp `R₂ = (ZMod p)[X₀, X₁] ⧸ (X₀ ^ 2 - X₁ ^ 3)` (`[Fact p.Prime]`), `R₂` is a
nontrivial Noetherian integral domain of characteristic `p` whose Frobenius endomorphism is
injective, yet `R₂` is not a regular ring and `frobenius R₂ p` is not flat. -/
theorem injective_and_not_flat_frobenius_plane_cusp (p : ℕ) [Fact p.Prime] :
    Nontrivial (MvPolynomial (Fin 2) (ZMod p) ⧸
        Ideal.span ({MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3} :
          Set (MvPolynomial (Fin 2) (ZMod p)))) ∧
      IsDomain (MvPolynomial (Fin 2) (ZMod p) ⧸
        Ideal.span ({MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3} :
          Set (MvPolynomial (Fin 2) (ZMod p)))) ∧
      IsNoetherianRing (MvPolynomial (Fin 2) (ZMod p) ⧸
        Ideal.span ({MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3} :
          Set (MvPolynomial (Fin 2) (ZMod p)))) ∧
      Function.Injective (frobenius (MvPolynomial (Fin 2) (ZMod p) ⧸
        Ideal.span ({MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3} :
          Set (MvPolynomial (Fin 2) (ZMod p)))) p) ∧
      ¬ IsRegularRing (MvPolynomial (Fin 2) (ZMod p) ⧸
        Ideal.span ({MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3} :
          Set (MvPolynomial (Fin 2) (ZMod p)))) ∧
      ¬ (frobenius (MvPolynomial (Fin 2) (ZMod p) ⧸
        Ideal.span ({MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3} :
          Set (MvPolynomial (Fin 2) (ZMod p)))) p).Flat := by
  let R₂ := MvPolynomial (Fin 2) (ZMod p) ⧸
    Ideal.span ({MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 3} :
      Set (MvPolynomial (Fin 2) (ZMod p)))
  have hdom : IsDomain R₂ := isDomain_plane_cusp p
  have hnot_reg : ¬ IsRegularRing R₂ := not_isRegularRing_plane_cusp (ZMod p)
  exact ⟨inferInstance, hdom, inferInstance, frobenius_inj R₂ p, hnot_reg, fun hflat ↦
    hnot_reg ((isRegularRing_iff_flat_frobenius p).mpr hflat)⟩

end MvPolynomial

end PlaneCusp

end NonregularWitnesses

end
