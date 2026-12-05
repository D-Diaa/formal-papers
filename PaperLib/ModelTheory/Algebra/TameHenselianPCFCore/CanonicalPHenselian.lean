module

public import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.PHenselianComposition
public import PaperLib.RingTheory.Henselian.Comparability
public import PaperLib.RingTheory.Henselian.Valuation
public import PaperLib.RingTheory.Perfectoid.TiltField
public import Mathlib.NumberTheory.Padics.PadicNumbers

import PaperLib.FieldTheory.Galois.ArtinSchreier
import PaperLib.FieldTheory.KummerExtension.Capelli
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Canonical `p`-Henselian Valuations: Incompatibility, Composition, Comparability, and Existence

This module establishes the incompatibility of independent nontrivial `p`-Henselian valuation
subrings, the full composition and comparability theory of `p`-Henselian valuation subrings, and
unconditional existence of a canonical `p`-Henselian valuation subring on every field for every
prime `p`, together with concrete positive and negative witnesses, under standard Lean axioms.

## Main declarations

- **Incompatibility of independent `p`-Henselian valuations (`ValuationSubring`)**:
  `not_hasDegreePGaloisExt_of_isPHenselian_sup_eq_top`,
  `eq_top_or_eq_top_of_isPHenselian_sup_eq_top`.
- **Full composition and comparability (`ValuationSubring`)**:
  `isPHenselian_comapResidue_iff`,
  `comparable_of_isPHenselian_of_hasDegreePGaloisExt_residueField`.
- **Canonical `p`-Henselian existence (`ValuationSubring`)**:
  `isPHenselian_top`, `exists_isCanonicalPHenselian`.
- **Concrete witnesses (`ValuationSubring`)**:
  `isCanonicalPHenselian_top_of_not_hasDegreePGaloisExt`, `isPHenselian_padic`,
  `not_isPHenselian_ratFiveValuationSubring_two`.
-/

public section

universe u

open Polynomial IsLocalRing WithZero
open scoped IntermediateField

open ValuationSubring

namespace PaperLib.ValuationSubring

section CanonicalPHenselian

private theorem comap_pow_eq_self {F E : Type u} [Field F] [Field E] [Algebra F E]
    {W : ValuationSubring E} {e : E ≃ₐ[F] E} (he : W.comap e.toRingHom = W) (n : ℕ) :
    W.comap (e ^ n).toRingHom = W := by
  induction n with
  | zero => ext x; rfl
  | succ n ih =>
    ext x; rw [pow_succ', mem_comap]
    exact (SetLike.ext_iff.mp he ((e ^ n) x)).trans (SetLike.ext_iff.mp ih x)

private theorem one_add_lam_pow_pow {K : Type u} [Field K] {A : ValuationSubring K} {p : ℕ}
    (hp0 : p ≠ 0) (lam b : A) (n : ℕ) :
    ∃ c : A, (1 + lam ^ p * b) ^ n = 1 + lam ^ p * c ∧
      (∀ I : Ideal A, b ∈ I → c ∈ I) ∧
      (∀ {F : Type u} [CommRing F] (φ : A →+* F), φ lam = 0 → φ c = (n : F) * φ b) := by
  induction n with
  | zero => exact ⟨0, by simp, fun I _ ↦ I.zero_mem, fun _ _ ↦ by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, hI, hres⟩ := ih
    refine ⟨c + b + lam ^ p * c * b, by rw [pow_succ, hc]; ring,
      fun I hb ↦ I.add_mem (I.add_mem (hI I hb) hb) (I.mul_mem_left _ hb), fun φ hlam ↦ by
        simp only [map_add, map_mul, map_pow, hlam, zero_pow hp0, zero_mul, add_zero,
          hres φ hlam, Nat.cast_add, Nat.cast_one]; ring⟩

private theorem one_add_lam_pow_prod {K : Type u} [Field K] {A : ValuationSubring K} {p : ℕ}
    (hp0 : p ≠ 0) {ι : Type*} (s : Finset ι) (lam : A) (b : ι → A) :
    ∃ B : A, ∏ i ∈ s, (1 + lam ^ p * b i) = 1 + lam ^ p * B ∧
      (∀ I : Ideal A, (∀ i ∈ s, b i ∈ I) → B ∈ I) ∧
      (∀ {F : Type u} [CommRing F] (φ : A →+* F), φ lam = 0 → φ B = ∑ i ∈ s, φ (b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, fun I _ ↦ I.zero_mem, fun _ _ ↦ by simp⟩
  | insert a s ha ih =>
    obtain ⟨B, hB, hI, hres⟩ := ih
    refine ⟨b a + B + lam ^ p * b a * B, by rw [Finset.prod_insert ha, hB]; ring,
      fun I hb ↦ I.add_mem (I.add_mem (hb a (Finset.mem_insert_self a s))
        (hI I fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)))
        (I.mul_mem_left _ (hI I fun i hi ↦ hb i (Finset.mem_insert_of_mem hi))),
      fun φ hlam ↦ by rw [Finset.sum_insert ha]; simp only [map_add, map_mul, map_pow, hlam,
        zero_pow hp0, zero_mul, add_zero, hres φ hlam]⟩

private theorem comap_comapResidue_eq {K L : Type u} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring K} {A' : ValuationSubring L} (hA' : A'.comap (algebraMap K L) = A)
    [A.valuation.HasExtension A'.valuation] {B : ValuationSubring (ResidueField A)}
    {B' : ValuationSubring (ResidueField A')}
    (hB' : B'.comap (algebraMap (ResidueField A) (ResidueField A')) = B) :
    (A'.comapResidue B').comap (algebraMap K L) = A.comapResidue B := by
  ext x; rw [mem_comap, mem_comapResidue_iff, mem_comapResidue_iff]
  refine ⟨fun ⟨hxA', hxB'⟩ ↦ ⟨hA' ▸ mem_comap.mpr hxA',
      hB' ▸ mem_comap.mpr (by rwa [ResidueField.algebraMap_residue])⟩,
    fun ⟨hxA, hxB⟩ ↦ ⟨mem_comap.mp (hA'.symm ▸ hxA), ?_⟩⟩
  have h1 := mem_comap.mp (hB'.symm ▸ hxB); rwa [ResidueField.algebraMap_residue] at h1

private theorem isPrimitiveRoot_residue {K : Type u} [Field K] {A : ValuationSubring K}
    {p : ℕ} (hp : p.Prime) (hchar : (p : ResidueField A) ≠ 0) {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) (hζA : ζ ∈ A) :
    IsPrimitiveRoot (residue A ⟨ζ, hζA⟩) p := by
  have hpow1 : (residue A ⟨ζ, hζA⟩) ^ p = 1 := by
    rw [← map_pow, show (⟨ζ, hζA⟩ : A) ^ p = 1 from Subtype.ext (by simpa using hζ.pow_eq_one),
      map_one]
  refine (IsPrimitiveRoot.iff_def _ p).mpr ⟨hpow1, fun l hl ↦ ?_⟩
  by_contra hnd
  have h1 : (residue A ⟨ζ, hζA⟩) ^ Nat.gcd l p = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hl) (orderOf_dvd_of_pow_eq_one hpow1))
  rw [(hp.coprime_iff_not_dvd.mpr hnd).symm.gcd_eq_one, pow_one] at h1
  exact residue_primitiveRoot_ne_one hp hchar hζ hζA h1

private theorem exists_artinSchreier_root_of_finrank_lt {k k' : Type u} [Field k] [Field k']
    [Algebra k k'] [FiniteDimensional k k'] {p : ℕ} (hp : p.Prime) [CharP k p]
    (hfin : Module.finrank k k' < p) {a : k} (r : k') (hr : r ^ p - r = algebraMap k k' a) :
    ∃ x : k, x ^ p - x = a := by
  have _ : Fact p.Prime := ⟨hp⟩
  by_contra hno; push Not at hno
  have hrt : Polynomial.aeval r (Polynomial.artinSchreier p a) = 0 := by
    rw [Polynomial.aeval_artinSchreier, sub_eq_zero]; exact hr
  have hdimr : Module.finrank k k⟮r⟯ = p := by
    rw [IntermediateField.adjoin.finrank
        (IntermediateField.isIntegral_of_aeval_artinSchreier_eq_zero hp.one_lt hrt),
      (minpoly.eq_of_irreducible_of_monic ((Polynomial.irreducible_artinSchreier_iff p a).mpr hno)
        hrt (Polynomial.monic_artinSchreier hp.one_lt a)).symm,
      Polynomial.natDegree_artinSchreier hp.one_lt]
  exact Nat.not_dvd_of_pos_of_lt Module.finrank_pos hfin
    ⟨Module.finrank k⟮r⟯ k', by rw [← hdimr, Module.finrank_mul_finrank k k⟮r⟯ k']⟩

private theorem hasDegreePGaloisExt_of_ringEquiv {F₁ F₂ : Type u} [Field F₁] [Field F₂]
    (e : F₁ ≃+* F₂) {p : ℕ} (h : HasDegreePGaloisExt F₁ p) : HasDegreePGaloisExt F₂ p := by
  classical
  obtain ⟨L, _, _, _, _, hdim⟩ := h
  let _ : Algebra F₂ L := ((algebraMap F₁ L).comp e.symm.toRingHom).toAlgebra
  have hsmul : ∀ (a : F₁) (x : L), e a • x = a • x := fun a x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def]
    change algebraMap F₁ L (e.symm (e a)) * x = algebraMap F₁ L a * x; rw [e.symm_apply_apply]
  let b := Module.finBasis F₁ L
  let b₂ : Module.Basis (Fin (Module.finrank F₁ L)) F₂ L :=
    { repr :=
      { toFun := fun x ↦ (b.repr x).mapRange e (map_zero e)
        map_add' := fun _ _ ↦ by ext i; simp [map_add]
        map_smul' := fun r x ↦ by
          ext i; obtain ⟨a, rfl⟩ := e.surjective r; simp [hsmul, map_mul]
        invFun := fun f ↦ b.repr.symm (f.mapRange e.symm (map_zero e.symm))
        left_inv := fun x ↦ by
          dsimp only; rw [show ((b.repr x).mapRange e (map_zero e)).mapRange e.symm
            (map_zero e.symm) = b.repr x by ext i; simp, LinearEquiv.symm_apply_apply]
        right_inv := fun f ↦ by ext i; simp } }
  have hfin₂ : FiniteDimensional F₂ L := Module.Finite.of_basis b₂
  have hdim₂ : Module.finrank F₂ L = p := by
    rw [Module.finrank_eq_card_basis b₂, Fintype.card_fin, hdim]
  let mkAut : (L ≃ₐ[F₁] L) ≃ (L ≃ₐ[F₂] L) :=
    { toFun := fun σ ↦
        { toRingEquiv := σ.toRingEquiv
          commutes' := fun r ↦ by
            obtain ⟨a, rfl⟩ := e.surjective r
            change σ (algebraMap F₁ L (e.symm (e a))) = algebraMap F₁ L (e.symm (e a))
            rw [e.symm_apply_apply, σ.commutes] }
      invFun := fun σ ↦
        { toRingEquiv := σ.toRingEquiv
          commutes' := fun a ↦ by
            have h := σ.commutes (e a)
            change σ (algebraMap F₁ L (e.symm (e a))) = algebraMap F₁ L (e.symm (e a)) at h
            rwa [e.symm_apply_apply] at h }
      left_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl
      right_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl }
  exact ⟨L, inferInstance, inferInstance, hfin₂,
    IsGalois.of_card_aut_eq_finrank (F := F₂) (E := L)
      (by rw [← Nat.card_congr mkAut, IsGalois.card_aut_eq_finrank F₁ L, hdim, hdim₂]), hdim₂⟩

private theorem exists_approx_one_zero_finset {K K' : Type u} [Field K] [Field K'] [Algebra K K']
    [Algebra.IsAlgebraic K K'] {A : ValuationSubring K} {S : Finset (ValuationSubring K')}
    (hS : ∀ W ∈ S, W.comap (algebraMap K K') = A) {A' : ValuationSubring K'} (hA' : A' ∈ S) :
    ∃ w : K', A'.valuation (w - 1) < 1 ∧ ∀ W ∈ S, W ≠ A' → W.valuation w < 1 := by
  classical
  obtain ⟨e, he⟩ := ValuationSubring.exists_valuation_eq_one_and_lt_one A S hS
  let s : K' := ∑ W ∈ S, e W
  have hs_sub : ∀ W ∈ S, W.valuation (s - e W) < 1 := fun W hW ↦ by
    rw [show s = e W + ∑ V ∈ S.erase W, e V from (Finset.add_sum_erase S e hW).symm,
      add_sub_cancel_left]
    exact valuation_sum_lt_one W (S.erase W) e fun V hV ↦
      (he V (Finset.mem_of_mem_erase hV)).2 W hW (Finset.ne_of_mem_erase hV).symm
  have hs_val : ∀ W ∈ S, W.valuation s = 1 := fun W hW ↦ by
    rw [show s = e W + (s - e W) by ring,
      W.valuation.map_add_eq_of_lt_left ((he W hW).1.symm ▸ hs_sub W hW), (he W hW).1]
  have hs0 : s ≠ 0 := fun h0 ↦ by have := hs_val A' hA'; simp [h0] at this
  refine ⟨e A' * s⁻¹, ?_, fun W hW hne ↦ ?_⟩
  · rw [show e A' * s⁻¹ - 1 = -(s - e A') * s⁻¹ by field_simp [hs0]; ring,
      map_mul, Valuation.map_neg, map_inv₀, hs_val A' hA', inv_one, mul_one]; exact hs_sub A' hA'
  · rw [map_mul, map_inv₀, hs_val W hW, inv_one, mul_one]; exact (he A' hA').2 W hW hne

private theorem exists_clear_poles_finset {K K' : Type u} [Field K] [Field K'] [Algebra K K']
    [Algebra.IsAlgebraic K K'] {A : ValuationSubring K} {S : Finset (ValuationSubring K')}
    (hS : ∀ W ∈ S, W.comap (algebraMap K K') = A) {A' : ValuationSubring K'} (hA' : A' ∈ S)
    (a' : A') :
    ∃ a'' : K', (∀ W ∈ S, a'' ∈ W) ∧ A'.valuation (a'' - (a' : K')) < 1 := by
  classical
  obtain ⟨e, he⟩ := ValuationSubring.exists_valuation_eq_one_and_lt_one A S hS
  let T : Finset (ValuationSubring K') := S.filter fun W ↦ W ≠ A' ∧ 1 < W.valuation (a' : K')
  let z : K' := ∑ W ∈ T, e W
  have hnotT : ∀ W ∈ S, W ∉ T → W.valuation z < 1 := fun W hW hWT ↦
    valuation_sum_lt_one W T e fun V hV ↦
      (he V (Finset.mem_of_mem_filter V hV)).2 W hW fun h ↦ hWT (h ▸ hV)
  have hinT : ∀ W ∈ T, W.valuation z = 1 := fun W hW ↦ by
    have hWS : W ∈ S := Finset.mem_of_mem_filter W hW
    rw [show z = e W + ∑ V ∈ T.erase W, e V from (Finset.add_sum_erase T e hW).symm,
      W.valuation.map_add_eq_of_lt_left ((he W hWS).1.symm ▸ valuation_sum_lt_one W (T.erase W) e
        fun V hV ↦ (he V (Finset.mem_of_mem_filter V (Finset.mem_of_mem_erase hV))).2 W hWS
          (Finset.ne_of_mem_erase hV).symm), (he W hWS).1]
  have hza' : A'.valuation (z * (a' : K')) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le ((A'.valuation_le_one_iff _).mpr a'.2)).trans_lt
      (hnotT A' hA' fun h ↦ (Finset.mem_filter.mp h).2.1 rfl)
  have hdenA' : A'.valuation (1 + z * (a' : K')) = 1 := by
    rw [A'.valuation.map_add_eq_of_lt_left (by simpa using hza'), map_one]
  have hden0 : 1 + z * (a' : K') ≠ 0 := fun h0 ↦ by simp [h0] at hdenA'
  refine ⟨(a' : K') * (1 + z * (a' : K'))⁻¹, fun W hW ↦ ?_, ?_⟩
  · rw [← W.valuation_le_one_iff, map_mul, map_inv₀]
    by_cases hWT : W ∈ T
    · have hgt : 1 < W.valuation (a' : K') := (Finset.mem_filter.mp hWT).2.2
      have hprod : W.valuation (z * (a' : K')) = W.valuation (a' : K') := by
        rw [map_mul, hinT W hWT, one_mul]
      rw [show W.valuation (1 + z * (a' : K')) = W.valuation (a' : K') by
        rw [add_comm, W.valuation.map_add_eq_of_lt_left (by rw [hprod, map_one]; exact hgt), hprod],
        mul_inv_cancel₀ (zero_lt_one.trans hgt).ne']
    · have hle : W.valuation (a' : K') ≤ 1 := by
        by_cases hWA : W = A'
        · subst hWA; exact (W.valuation_le_one_iff _).mpr a'.2
        · exact not_lt.mp fun hgt ↦ hWT (Finset.mem_filter.mpr ⟨hW, hWA, hgt⟩)
      have hzaW : W.valuation (z * (a' : K')) < 1 := by
        rw [map_mul]; exact (mul_le_of_le_one_right zero_le hle).trans_lt (hnotT W hW hWT)
      rw [W.valuation.map_add_eq_of_lt_left (by simpa using hzaW), map_one, inv_one, mul_one]
      exact hle
  · rw [show (a' : K') * (1 + z * (a' : K'))⁻¹ - (a' : K') =
        -(z * (a' : K')) * (a' : K') * (1 + z * (a' : K'))⁻¹ from
        mul_right_cancel₀ hden0 (by
          rw [sub_mul, inv_mul_cancel_right₀ hden0, inv_mul_cancel_right₀ hden0]; ring),
      map_mul, map_mul, Valuation.map_neg, map_inv₀, hdenA', inv_one, mul_one]
    exact (mul_le_of_le_one_right zero_le ((A'.valuation_le_one_iff _).mpr a'.2)).trans_lt hza'

private theorem pow_eigenspace_factor {F : Type*} [Field F] {p : ℕ} (hp : p.Prime)
    {a c : F} (ha0 : a ≠ 0) (hc0 : c ≠ 0) (u : (ZMod p)ˣ) :
    ∃ d : F, d ≠ 0 ∧ (a ^ u.val.val * c ^ p) ^ (u⁻¹).val.val = a * d ^ p := by
  have _ : Fact p.Prime := ⟨hp⟩
  set e := (u⁻¹).val.val; set m := u.val.val * e; set q := m / p
  have hm_eq : m = p * q + 1 := by
    rw [← (show m % p = 1 by
      rw [(ZMod.natCast_eq_natCast_iff' m 1 p).mp (by
        simpa only [m, e, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one] using
          (show (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one])), Nat.mod_eq_of_lt hp.one_lt]),
      Nat.div_add_mod]
  refine ⟨a ^ q * c ^ e, mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hc0), ?_⟩
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm p e, show u.val.val * e = p * q + 1 from hm_eq,
    pow_add, pow_one, mul_pow, ← pow_mul, ← pow_mul, mul_comm q p]
  ring


private theorem exists_le_valuation_of_algebraic {K K' : Type u} [Field K] [Field K']
    [Algebra K K'] [Algebra.IsAlgebraic K K'] {A' : ValuationSubring K'} {y : K'} (hy : y ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ A'.valuation (algebraMap K K' c) ≤ A'.valuation y := by
  by_cases h1 : 1 ≤ A'.valuation y
  · exact ⟨1, one_ne_zero, by simpa using h1⟩
  set z : K' := y⁻¹
  have hz0 : z ≠ 0 := inv_ne_zero hy; have hzgt : 1 < A'.valuation z := by
    rw [map_inv₀]; exact (one_lt_inv₀ (A'.valuation.pos_iff.mpr hy)).mpr (not_le.mp h1)
  have hint : IsIntegral K z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  set f := minpoly K z; set n := f.natDegree
  have hsum : z ^ n = -(∑ i ∈ Finset.range n, algebraMap K K' (f.coeff i) * z ^ i) := by
    have haev := minpoly.aeval K z
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
      (minpoly.monic hint).coeff_natDegree, map_one, one_mul, add_eq_zero_iff_eq_neg'] at haev
  obtain ⟨i₀, hi₀, hmax⟩ := (Finset.range n).exists_max_image
    (fun i ↦ A'.valuation (algebraMap K K' (f.coeff i) * z ^ i))
    (Finset.nonempty_range_iff.mpr (minpoly.natDegree_pos hint).ne')
  have hle_c : A'.valuation z ≤ A'.valuation (algebraMap K K' (f.coeff i₀)) := by
    have hpow : A'.valuation z * A'.valuation z ^ i₀ ≤ A'.valuation (z ^ n) := by
      rw [← pow_succ', map_pow]; exact pow_le_pow_right' hzgt.le (Finset.mem_range.mp hi₀)
    have hsum_le : A'.valuation (z ^ n) ≤
        A'.valuation (algebraMap K K' (f.coeff i₀)) * A'.valuation z ^ i₀ := by
      rw [hsum, Valuation.map_neg, ← map_pow, ← map_mul]
      exact A'.valuation.map_sum_le (s := Finset.range n)
        (f := fun i ↦ algebraMap K K' (f.coeff i) * z ^ i) hmax
    have h2 := hpow.trans hsum_le
    have hne : A'.valuation z ^ i₀ ≠ 0 := pow_ne_zero i₀ (A'.valuation.ne_zero_iff.mpr hz0)
    have h3 : A'.valuation z * A'.valuation z ^ i₀ * (A'.valuation z ^ i₀)⁻¹ ≤
        A'.valuation (algebraMap K K' (f.coeff i₀)) * A'.valuation z ^ i₀ *
          (A'.valuation z ^ i₀)⁻¹ := by gcongr
    rwa [mul_inv_cancel_right₀ hne, mul_inv_cancel_right₀ hne] at h3
  have hc0 : f.coeff i₀ ≠ 0 := fun h0 ↦ by
    have := (zero_lt_one.trans hzgt).trans_le hle_c; simp [h0] at this
  refine ⟨(f.coeff i₀)⁻¹, inv_ne_zero hc0, ?_⟩
  rw [map_inv₀, map_inv₀, show A'.valuation y = (A'.valuation z)⁻¹ by rw [map_inv₀, inv_inv]]
  exact inv_anti₀ (A'.valuation.pos_iff.mpr hz0) hle_c

private theorem exists_small_in_base {K K' : Type u} [Field K] [Field K'] [Algebra K K']
    [Algebra.IsAlgebraic K K'] {A : ValuationSubring K} {A' : ValuationSubring K'}
    (hA' : A'.comap (algebraMap K K') = A) {ι : Type*} [Finite ι] [Nonempty ι]
    (f : ι → K') (hf : ∀ i, f i ≠ 0) :
    ∃ a₀ : K, a₀ ≠ 0 ∧ ∀ t : K, A.valuation t < A.valuation a₀ →
      ∀ i, A'.valuation (algebraMap K K' t) < A'.valuation (f i) := by
  classical
  have _ := Fintype.ofFinite ι
  have _ : A.valuation.HasExtension A'.valuation := hasExtension_of_comap_eq hA'
  choose c hc0 hcle using fun i : ι ↦
    exists_le_valuation_of_algebraic (K := K) (K' := K') (A' := A') (hf i)
  obtain ⟨i₀, _, hmin⟩ :=
    Finset.univ.exists_min_image (fun i ↦ A.valuation (c i)) Finset.univ_nonempty
  refine ⟨c i₀, hc0 i₀, fun t ht i ↦ ?_⟩
  have h1 : A'.valuation (algebraMap K K' t) < A'.valuation (algebraMap K K' (c i₀)) := by
    simpa [ValueGroup.map_valuation] using (ValueGroup.map_strictMono A A').lt_iff_lt.mpr ht
  have h2 : A'.valuation (algebraMap K K' (c i₀)) ≤ A'.valuation (algebraMap K K' (c i)) := by
    simpa [ValueGroup.map_valuation] using
      (ValueGroup.map_strictMono A A').le_iff_le.mpr (hmin i (Finset.mem_univ i))
  exact (h1.trans_le h2).trans_le (hcle i)

private theorem pow_eigenspace_projector_of_close {K K' : Type u} [Field K] [Field K']
    [Algebra K K'] [FiniteDimensional K K'] [IsGalois K K'] {p : ℕ} (hp : p.Prime)
    {ζ : K'} (hζ : IsPrimitiveRoot ζ p) {χ : (K' ≃ₐ[K] K') →* (ZMod p)ˣ}
    (hχ_spec : ∀ σ : K' ≃ₐ[K] K', σ ζ = ζ ^ (χ σ).val.val)
    (hcop : Nat.Coprime (Nat.card (K' ≃ₐ[K] K')) p) (hcyc : IsCyclic (K' ≃ₐ[K] K'))
    {V : ValuationSubring K} {V' : ValuationSubring K'}
    (hV : V.IsPHenselian p) (hV' : V'.comap (algebraMap K K') = V) (hζV' : ζ ∈ V')
    (u : K') (hu : ∀ σ : K' ≃ₐ[K] K', V'.valuation (σ u - 1) < V'.valuation ((ζ - 1) ^ p)) :
    ∃ w : K', w ^ p = ∏ σ : K' ≃ₐ[K] K', (σ u) ^ ((χ σ)⁻¹ : (ZMod p)ˣ).val.val := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hlam_p0 : (ζ - 1) ^ p ≠ 0 := pow_ne_zero p (sub_ne_zero.mpr (hζ.ne_one hp.one_lt))
  let e : (K' ≃ₐ[K] K') → ℕ := fun σ ↦ ((χ σ)⁻¹ : (ZMod p)ˣ).val.val
  let P : K' → K' := fun v ↦ ∏ σ : K' ≃ₐ[K] K', (σ v) ^ e σ
  have hP_eig := (eigenspaceProjector_spec (K := K) (K' := K') hp (χ := χ)).2
  have hfac : ∀ σ : K' ≃ₐ[K] K', ∃ c : V',
      (σ u) ^ e σ = (1 + (⟨ζ - 1, V'.sub_mem hζV' V'.one_mem⟩ : V') ^ p * c : V') ∧
      c ∈ maximalIdeal V' := fun σ ↦ by
    have hlt : V'.valuation ((σ u - 1) * ((ζ - 1) ^ p)⁻¹) < 1 := by
      rw [map_mul, map_inv₀, ← mul_inv_cancel₀ (V'.valuation.ne_zero_iff.mpr hlam_p0)]
      have := inv_pos.mpr (V'.valuation.pos_iff.mpr hlam_p0); gcongr; exact hu σ
    let b : V' := ⟨(σ u - 1) * ((ζ - 1) ^ p)⁻¹, (V'.valuation_le_one_iff _).mp hlt.le⟩
    obtain ⟨c, hc_eq, hc_I, _⟩ :=
      one_add_lam_pow_pow hp.ne_zero ⟨ζ - 1, V'.sub_mem hζV' V'.one_mem⟩ b (e σ)
    refine ⟨c, ?_, hc_I (maximalIdeal V') ((V'.valuation_lt_one_iff b).mpr hlt)⟩
    have hσu : σ u = (1 + (⟨ζ - 1, V'.sub_mem hζV' V'.one_mem⟩ : V') ^ p * b : V') := by
      push_cast [b]; field_simp [hlam_p0]; ring
    rw [hσu, ← Subring.coe_pow, hc_eq]
  choose c hc_eq hc_mem using hfac
  obtain ⟨m, hm_eq, hm_I, _⟩ := one_add_lam_pow_prod hp.ne_zero Finset.univ
    ⟨ζ - 1, V'.sub_mem hζV' V'.one_mem⟩ c
  have hPu_eq : P u = 1 + (ζ - 1) ^ p * (m : K') := by
    have h1 : P u = (∏ σ : K' ≃ₐ[K] K',
        (1 + (⟨ζ - 1, V'.sub_mem hζV' V'.one_mem⟩ : V') ^ p * c σ) : V') := by
      push_cast [P]; exact Finset.prod_congr rfl fun σ _ ↦ hc_eq σ
    rw [h1, hm_eq]; push_cast; rfl
  have hu0 : u ≠ 0 := fun h0 ↦ by
    have h1 := hu 1
    simp only [AlgEquiv.one_apply, h0, zero_sub, Valuation.map_neg, map_one] at h1
    exact not_lt.mpr ((V'.valuation_le_one_iff _).mpr
      (V'.pow_mem (V'.sub_mem hζV' V'.one_mem) p)) h1
  change ∃ w : K', w ^ p = P u
  rw [hPu_eq]
  refine one_add_zeta_sub_one_pow_mul_maximalIdeal_subset_pow_of_unique hp hζ
    (hm_I (maximalIdeal V') fun σ _ ↦ hc_mem σ) fun hno ↦
    unique_comap_of_eigenspace_descend hp hζ hχ_spec hcop hcyc
      (fun h0 ↦ hno 0 (by rw [zero_pow hp.ne_zero, h0])) hno (hPu_eq ▸ hP_eig u hu0)
      V hV V' hV'

private theorem not_hasDegreePGaloisExt_of_isPHenselian_sup_eq_top_kummer
    {K L K' : Type u} [Field K] [Field L] [Field K'] [Algebra K L] [Algebra K K']
    [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K K'] [IsGalois K K']
    {p : ℕ} (hp : p.Prime) (hchar : (p : K) ≠ 0) (hdim : Module.finrank K L = p)
    {A B : ValuationSubring K} (hA : A.IsPHenselian p) (hB : B.IsPHenselian p)
    (hA_ne : A ≠ ⊤) (hB_ne : B ≠ ⊤) (hAB : A ⊔ B = ⊤)
    {ζ : K'} (hζ : IsPrimitiveRoot ζ p) {χ : (K' ≃ₐ[K] K') →* (ZMod p)ˣ}
    (hχ_spec : ∀ σ : K' ≃ₐ[K] K', σ ζ = ζ ^ (χ σ).val.val)
    (hcop : Nat.Coprime (Nat.card (K' ≃ₐ[K] K')) p) (hcyc : IsCyclic (K' ≃ₐ[K] K')) :
    False := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha_no, ha0, _, heig⟩ := exists_kummer_eigenspace_of_prime_galois (K := K) (L := L)
    (K' := K') hp hchar hdim (by rwa [← IsGalois.card_aut_eq_finrank K K']) hζ
  have ha_ne1 : a ≠ 1 := fun h1 ↦ ha_no 1 (by rw [one_pow, h1])
  have hσa_sub : ∀ σ : K' ≃ₐ[K] K', σ a - 1 ≠ 0 := fun σ h0 ↦
    ha_ne1 (σ.injective (by rw [map_one]; exact sub_eq_zero.mp h0))
  have hσainv_sub : ∀ σ : K' ≃ₐ[K] K', (σ a)⁻¹ - 1 ≠ 0 := fun σ h0 ↦
    ha_ne1 (σ.injective (by rw [map_one]; exact inv_eq_one.mp (sub_eq_zero.mp h0)))
  obtain ⟨A', hA'⟩ := A.exists_comap_eq (L := K'); obtain ⟨B', hB'⟩ := B.exists_comap_eq (L := K')
  have hζA' := primitiveRoot_mem_valuationSubring A' hp hζ
  have hζB' := primitiveRoot_mem_valuationSubring B' hp hζ
  have hlam_p0 : (ζ - 1) ^ p ≠ 0 := pow_ne_zero p (sub_ne_zero.mpr (hζ.ne_one hp.one_lt))
  obtain ⟨a₀, ha₀, hsmallA⟩ := exists_small_in_base hA'
    (fun σ : K' ≃ₐ[K] K' ↦ (ζ - 1) ^ p * (σ a - 1)⁻¹)
    fun σ ↦ mul_ne_zero hlam_p0 (inv_ne_zero (hσa_sub σ))
  obtain ⟨b₀, hb₀, hsmallB⟩ := exists_small_in_base hB'
    (fun σ : K' ≃ₐ[K] K' ↦ (ζ - 1) ^ p * ((σ a)⁻¹ - 1)⁻¹)
    fun σ ↦ mul_ne_zero hlam_p0 (inv_ne_zero (hσainv_sub σ))
  obtain ⟨t, _, htA, htB⟩ := exists_approx_one_zero_of_sup_eq_top hA_ne hB_ne hAB ha₀ hb₀
  let e : (K' ≃ₐ[K] K') → ℕ := fun σ ↦ ((χ σ)⁻¹ : (ZMod p)ˣ).val.val
  let P : K' → K' := fun u ↦ ∏ σ : K' ≃ₐ[K] K', (σ u) ^ e σ
  have hP_mul := (eigenspaceProjector_spec (K := K) (K' := K') hp (χ := χ)).1
  have hclose : ∀ (V' : ValuationSubring K') (s : K) {g : K'}, g ≠ 0 →
      V'.valuation (algebraMap K K' s) < V'.valuation ((ζ - 1) ^ p * g⁻¹) →
      V'.valuation (algebraMap K K' s * g) < V'.valuation ((ζ - 1) ^ p) :=
    fun V' s {g} hg0 h ↦ by
      rw [map_mul, map_inv₀] at h
      rw [map_mul, ← inv_mul_cancel_right₀ (V'.valuation.ne_zero_iff.mpr hg0)
        (V'.valuation ((ζ - 1) ^ p))]
      have := V'.valuation.pos_iff.mpr hg0; gcongr
  let x : K' := algebraMap K K' (1 - t) + algebraMap K K' t * a
  have hxA : ∀ σ : K' ≃ₐ[K] K', A'.valuation (σ x - 1) < A'.valuation ((ζ - 1) ^ p) := fun σ ↦ by
    rw [show σ x - 1 = algebraMap K K' t * (σ a - 1) by
      simp only [x, map_add, map_mul, σ.commutes, map_sub, map_one]; ring]
    exact hclose A' t (hσa_sub σ) (hsmallA t htA σ)
  have hxB : ∀ σ : K' ≃ₐ[K] K',
      B'.valuation (σ (x * a⁻¹) - 1) < B'.valuation ((ζ - 1) ^ p) := fun σ ↦ by
    have hσa0 : σ a ≠ 0 := (map_ne_zero σ).mpr ha0
    rw [show σ (x * a⁻¹) - 1 = algebraMap K K' (1 - t) * ((σ a)⁻¹ - 1) by
      simp only [x, map_mul, map_add, map_inv₀, σ.commutes, map_sub, map_one]
      field_simp [hσa0]; ring]
    exact hclose B' (1 - t) (hσainv_sub σ) (hsmallB (1 - t) htB σ)
  obtain ⟨w₁, hw₁⟩ := pow_eigenspace_projector_of_close hp hζ hχ_spec hcop hcyc hA hA' hζA' x hxA
  obtain ⟨w₂, hw₂⟩ :=
    pow_eigenspace_projector_of_close hp hζ hχ_spec hcop hcyc hB hB' hζB' (x * a⁻¹) hxB
  change w₁ ^ p = P x at hw₁; change w₂ ^ p = P (x * a⁻¹) at hw₂
  have hw₂0 : w₂ ≠ 0 := fun h0 ↦ by
    have hx0 : x * a⁻¹ ≠ 0 := fun h1 ↦ by
      have := hxB 1
      simp only [AlgEquiv.one_apply, h1, zero_sub, Valuation.map_neg, map_one] at this
      exact not_lt.mpr ((B'.valuation_le_one_iff _).mpr
        (B'.pow_mem (B'.sub_mem hζB' B'.one_mem) p)) this
    have hPne : P (x * a⁻¹) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun σ _ ↦ pow_ne_zero _ ((map_ne_zero σ).mpr hx0)
    exact hPne (by rw [← hw₂, h0, zero_pow hp.ne_zero])
  have hw_pow : (w₁ * w₂⁻¹) ^ p = P a := by
    have hPx_eq : P x = P (x * a⁻¹) * P a := by
      have h1 := hP_mul (x * a⁻¹) a; change P (x * a⁻¹ * a) = P (x * a⁻¹) * P a at h1
      rwa [inv_mul_cancel_right₀ ha0] at h1
    rw [mul_pow, inv_pow, hw₁, hw₂, hPx_eq, mul_comm (P (x * a⁻¹)),
      mul_inv_cancel_right₀ (by rw [← hw₂]; exact pow_ne_zero p hw₂0)]
  have hfac : ∀ σ : K' ≃ₐ[K] K', ∃ d : K', d ≠ 0 ∧ (σ a) ^ e σ = a * d ^ p := fun σ ↦ by
    obtain ⟨c, hc⟩ := heig σ (χ σ) (hχ_spec σ)
    have hc0 : c ≠ 0 := fun h0 ↦ ha0 (σ.injective (show σ a = σ 0 by
      rw [hc, h0, zero_pow hp.ne_zero, mul_zero, map_zero]))
    obtain ⟨d, hd0, hdeq⟩ := pow_eigenspace_factor hp ha0 hc0 (χ σ)
    exact ⟨d, hd0, hc.symm ▸ hdeq⟩
  choose d hd0 hdeq using hfac
  have hPa_eq : P a = a ^ Nat.card (K' ≃ₐ[K] K') * (∏ σ : K' ≃ₐ[K] K', d σ) ^ p := by
    calc P a = ∏ σ : K' ≃ₐ[K] K', (a * d σ ^ p) := Finset.prod_congr rfl fun σ _ ↦ hdeq σ
      _ = (∏ _σ : K' ≃ₐ[K] K', a) * ∏ σ : K' ≃ₐ[K] K', d σ ^ p := Finset.prod_mul_distrib
      _ = a ^ Nat.card (K' ≃ₐ[K] K') * (∏ σ : K' ≃ₐ[K] K', d σ) ^ p := by
        rw [Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Finset.prod_pow]
  exact not_pow_eq_pow_mul_pow hp hcop ha0 (Finset.prod_ne_zero_iff.mpr fun σ _ ↦ hd0 σ) ha_no
    (w₁ * w₂⁻¹) (hw_pow.trans hPa_eq)

/-- If two proper `p`-Henselian valuation subrings `A` and `B` of `K` are independent
(`A ⊔ B = ⊤`), then `K` admits no Galois extension of degree `p`. -/
theorem not_hasDegreePGaloisExt_of_isPHenselian_sup_eq_top {K : Type u} [Field K] {p : ℕ}
    (hp : p.Prime) {A B : ValuationSubring K} (hA : A.IsPHenselian p) (hB : B.IsPHenselian p)
    (hA_ne : A ≠ ⊤) (hB_ne : B ≠ ⊤) (hAB : A ⊔ B = ⊤) : ¬ HasDegreePGaloisExt K p := by
  have _ : Fact p.Prime := ⟨hp⟩
  rintro ⟨L, _, _, _, _, hdim⟩
  by_cases hchar : (p : K) = 0
  · have _ : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hchar
    obtain ⟨a, ha_no, _⟩ := exists_artinSchreier_of_prime_galois hp hdim
    have ha0 : a ≠ 0 := fun h0 ↦ ha_no 0 (by simp [h0, zero_pow hp.ne_zero])
    obtain ⟨t, _, htA, htB⟩ := exists_approx_one_zero_of_sup_eq_top hA_ne hB_ne hAB
      (inv_ne_zero ha0) (inv_ne_zero ha0)
    have hmul_lt : ∀ (V : ValuationSubring K) {s : K}, V.valuation s < V.valuation a⁻¹ →
        V.valuation (s * a) < 1 := fun V {s} hs ↦ by
      rw [map_mul, ← inv_mul_cancel₀ (V.valuation.ne_zero_iff.mpr ha0), ← map_inv₀]
      have := V.valuation.pos_iff.mpr ha0; gcongr
    have hta := hmul_lt A htA; have h1ta := hmul_lt B htB
    obtain ⟨x, hx⟩ := maximalIdeal_subset_artinSchreier_of_isPHenselian hp hA
      ((A.valuation_lt_one_iff ⟨t * a, (A.valuation_le_one_iff _).mp hta.le⟩).mpr hta)
    obtain ⟨y, hy⟩ := maximalIdeal_subset_artinSchreier_of_isPHenselian hp hB
      ((B.valuation_lt_one_iff ⟨(1 - t) * a, (B.valuation_le_one_iff _).mp h1ta.le⟩).mpr h1ta)
    have hx' : (x : K) ^ p - (x : K) = t * a := by simpa using congrArg Subtype.val hx
    have hy' : (y : K) ^ p - (y : K) = (1 - t) * a := by simpa using congrArg Subtype.val hy
    exact ha_no ((x : K) + (y : K)) (by rw [add_pow_char]; linear_combination hx' + hy')
  · obtain ⟨_, ζ, hζ, _, _, hχ_spec, _, hcop, hcyc⟩ := exists_cyclotomic_character hp hchar
    exact not_hasDegreePGaloisExt_of_isPHenselian_sup_eq_top_kummer (L := L) hp hchar hdim
      hA hB hA_ne hB_ne hAB hζ hχ_spec hcop hcyc

/-- If `A` and `B` are `p`-Henselian valuation subrings of `K` with `A ⊔ B = ⊤` and `K` admits a
Galois extension of degree `p`, then `A = ⊤` or `B = ⊤`. -/
theorem eq_top_or_eq_top_of_isPHenselian_sup_eq_top {K : Type u} [Field K] {p : ℕ} (hp : p.Prime)
    {A B : ValuationSubring K} (hA : A.IsPHenselian p) (hB : B.IsPHenselian p) (hAB : A ⊔ B = ⊤)
    (hext : HasDegreePGaloisExt K p) : A = ⊤ ∨ B = ⊤ := by
  by_contra h; push Not at h
  exact not_hasDegreePGaloisExt_of_isPHenselian_sup_eq_top hp hA hB h.1 h.2 hAB hext


private theorem artinSchreier_residue_of_mixedChar_pow {K : Type u} [Field K]
    {A : ValuationSubring K} {p : ℕ} (hp : p.Prime) [CharP (ResidueField A) p] {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) {a₀ : A} {z : K} (hz : z ^ p = 1 + (ζ - 1) ^ p * (a₀ : K)) :
    ∃ r : ResidueField A, r ^ p - r = residue A a₀ := by
  obtain ⟨f, hf_mon, hf_eq, hf_red⟩ := exists_mixedChar_kummer_poly hp hζ a₀
  have hlam0 : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.one_lt)
  let w : K := (z - 1) * (ζ - 1)⁻¹
  have hw_eval : Polynomial.eval w (f.map A.subtype) = 0 := by
    have h1 := congrArg (Polynomial.eval w) hf_eq
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X] at h1
    rw [show 1 + (ζ - 1) * w = z by dsimp only [w]; field_simp [hlam0]; ring, hz, sub_self] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero p hlam0)
  have hwA : w ∈ A := mem_of_monic_eval_eq_zero hf_mon hw_eval
  have hA0 : Polynomial.eval ⟨w, hwA⟩ f = 0 := Subtype.ext (by
    change A.subtype (Polynomial.eval ⟨w, hwA⟩ f) = 0; rwa [← Polynomial.eval_map_apply])
  have h0 : Polynomial.eval (residue A ⟨w, hwA⟩) (f.map (residue A)) = 0 := by
    rw [Polynomial.eval_map_apply, hA0, map_zero]
  rw [hf_red] at h0; exact ⟨residue A ⟨w, hwA⟩, by simpa [sub_eq_zero] using h0⟩

private theorem exists_mixedChar_eigenspace_lift {K K' : Type u} [Field K] [Field K']
    [Algebra K K'] [FiniteDimensional K K'] {p : ℕ} (hp : p.Prime)
    {A : ValuationSubring K} [CharP (ResidueField A) p] {A' : ValuationSubring K'}
    [A.valuation.HasExtension A'.valuation] {C' : ValuationSubring K'} (hCA : C' ≤ A')
    {ζ : K'} (hζ : IsPrimitiveRoot ζ p) {χ : (K' ≃ₐ[K] K') →* (ZMod p)ˣ}
    (hχ_spec : ∀ σ : K' ≃ₐ[K] K', σ ζ = ζ ^ (χ σ).val.val)
    (a₀ : A) (ha₀C' : algebraMap K K' a₀.1 ∈ C') (ha₀_max : (⟨_, ha₀C'⟩ : C') ∈ maximalIdeal C') :
    ∃ b : C', b ∈ maximalIdeal C' ∧
      residue A' ⟨b.1, hCA b.2⟩ =
        (Nat.card (K' ≃ₐ[K] K') : ResidueField A') *
          algebraMap (ResidueField A) (ResidueField A') (residue A a₀) ∧
      (∀ τ : K' ≃ₐ[K] K', ∃ c : K',
        τ (1 + (ζ - 1) ^ p * (b : K')) =
          (1 + (ζ - 1) ^ p * (b : K')) ^ (χ τ).val.val * c ^ p) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP (ResidueField A') p := charP_of_injective_ringHom
    (algebraMap (ResidueField A) (ResidueField A')).injective p
  have hfermat : ∀ n : ℕ, (n : ResidueField A') ^ p = (n : ResidueField A') := fun n ↦ by
    induction n with | zero => simp [zero_pow hp.ne_zero] | succ n ih => simp [add_pow_char, ih]
  have hζC' : ζ ∈ C' := primitiveRoot_mem_valuationSubring C' hp hζ
  let lam : C' := ⟨ζ, hζC'⟩ - 1
  let φ : C' →+* ResidueField A' := (residue A').comp (Subring.inclusion hCA)
  have hζ_res : φ ⟨ζ, hζC'⟩ = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by
    rw [sub_pow_char, one_pow, ← map_pow,
      show (⟨ζ, hζC'⟩ : C') ^ p = 1 from Subtype.ext (by simpa using hζ.pow_eq_one),
      map_one, sub_self]))
  have hlam_res : φ lam = 0 := by simp [lam, hζ_res]
  let a' : C' := ⟨algebraMap K K' a₀.1, ha₀C'⟩
  let q : (K' ≃ₐ[K] K') → C' := fun σ ↦ ∑ j ∈ Finset.range (χ σ).val.val, (⟨ζ, hζC'⟩ : C') ^ j
  let e : (K' ≃ₐ[K] K') → ℕ := fun σ ↦ ((χ σ)⁻¹ : (ZMod p)ˣ).val.val
  let x : K' := 1 + (ζ - 1) ^ p * (a' : K')
  have hfac : ∀ σ : K' ≃ₐ[K] K', ∃ c : C',
      (σ x) ^ e σ = (1 + lam ^ p * c : C') ∧ c ∈ maximalIdeal C' ∧
      φ c = (e σ : ResidueField A') * ((χ σ).val.val : ResidueField A') * φ a' := fun σ ↦ by
    have hq_eq : σ (ζ - 1) = (ζ - 1) * (q σ : K') := by
      rw [map_sub, map_one, hχ_spec σ]; push_cast [q]; exact (mul_geom_sum ζ _).symm
    have hq_res : φ (q σ) = ((χ σ).val.val : ResidueField A') := by
      simp only [q, map_sum, map_pow, hζ_res, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
    have hσx : σ x = (1 + lam ^ p * (q σ ^ p * a') : C') := by
      simp only [x, map_add, map_one, map_mul, map_pow, show σ (a' : K') = (a' : K') from
        σ.commutes a₀.1, hq_eq, mul_pow]; push_cast [lam]; ring
    obtain ⟨c, hc_eq, hc_I, hc_res⟩ := one_add_lam_pow_pow hp.ne_zero lam (q σ ^ p * a') (e σ)
    refine ⟨c, by rw [hσx, ← Subring.coe_pow, hc_eq],
      hc_I (maximalIdeal C') (Ideal.mul_mem_left _ _ ha₀_max), ?_⟩
    rw [hc_res φ hlam_res, map_mul, map_pow, hq_res, hfermat, mul_assoc]
  choose c hc_eq hc_max hc_res using hfac
  obtain ⟨b, hb_eq, hb_I, hb_res⟩ := one_add_lam_pow_prod hp.ne_zero Finset.univ lam c
  have hPx : (∏ σ : K' ≃ₐ[K] K', (σ x) ^ e σ) = 1 + (ζ - 1) ^ p * (b : K') := by
    have h1 : (∏ σ : K' ≃ₐ[K] K', (σ x) ^ e σ) = (∏ σ, (1 + lam ^ p * c σ) : C') := by
      push_cast; exact Finset.prod_congr rfl fun σ _ ↦ hc_eq σ
    rw [h1, hb_eq]; push_cast [lam]; rfl
  have hx0 : x ≠ 0 := fun h0 ↦ by
    have h1 := congrArg φ (Subtype.ext (by push_cast [x, lam]; exact h0) : (1 + lam ^ p * a' : C')
      = 0)
    simp [hlam_res, zero_pow hp.ne_zero] at h1
  refine ⟨b, hb_I (maximalIdeal C') fun σ _ ↦ hc_max σ, ?_, fun τ ↦ ?_⟩
  · change φ b = _; rw [hb_res φ hlam_res]
    have hterm : ∀ σ : K' ≃ₐ[K] K',
        φ (c σ) = algebraMap (ResidueField A) (ResidueField A') (residue A a₀) := fun σ ↦ by
      rw [hc_res σ, show φ a' = algebraMap (ResidueField A) (ResidueField A') (residue A a₀) from
        (ResidueField.algebraMap_residue (R := A) (S := A') a₀).symm]
      have hmod : (e σ * (χ σ).val.val) % p = 1 := by
        have hm : ((e σ * (χ σ).val.val : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          simpa only [e, Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one] using
            (show (((χ σ)⁻¹ : (ZMod p)ˣ) : ZMod p) * ((χ σ : (ZMod p)ˣ) : ZMod p) = 1 by
              rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
        rw [(ZMod.natCast_eq_natCast_iff' _ 1 p).mp hm, Nat.mod_eq_of_lt hp.one_lt]
      rw [← Nat.cast_mul, CharP.cast_eq_mod (R := ResidueField A') p, hmod, Nat.cast_one, one_mul]
    simp [hterm, Nat.card_eq_fintype_card]
  · rw [← hPx]; exact (eigenspaceProjector_spec (K := K) (K' := K') hp (χ := χ)).2 x hx0 τ

private theorem exists_equiChar_eigenspace_lift {K K' : Type u} [Field K] [Field K']
    [Algebra K K'] [FiniteDimensional K K'] [IsGalois K K'] {p : ℕ} (hp : p.Prime)
    {A : ValuationSubring K} {A' : ValuationSubring K'} (hA' : A'.comap (algebraMap K K') = A)
    [A.valuation.HasExtension A'.valuation] {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    {χ : (K' ≃ₐ[K] K') →* (ZMod p)ˣ} (hχ_spec : ∀ σ : K' ≃ₐ[K] K', σ ζ = ζ ^ (χ σ).val.val)
    (hcop : Nat.Coprime (Nat.card (K' ≃ₐ[K] K')) p)
    {a₀ : ResidueField A'} (ha₀0 : a₀ ≠ 0)
    (heig_res : ∀ (τ : ResidueField A' ≃ₐ[ResidueField A] ResidueField A') (u : (ZMod p)ˣ),
      τ (residue A' ⟨ζ, primitiveRoot_mem_valuationSubring A' hp hζ⟩) =
        (residue A' ⟨ζ, primitiveRoot_mem_valuationSubring A' hp hζ⟩) ^ u.val.val →
        ∃ c : ResidueField A', τ a₀ = a₀ ^ u.val.val * c ^ p) :
    ∃ (y : A') (k : ℕ) (d : ResidueField A'),
      Nat.Coprime k p ∧ d ≠ 0 ∧ residue A' y = a₀ ^ k * d ^ p ∧
      (∀ τ : K' ≃ₐ[K] K', ∃ c : K', τ (y : K') = (y : K') ^ (χ τ).val.val * c ^ p) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  let S : Finset (ValuationSubring K') :=
    Finset.univ.image fun σ : K' ≃ₐ[K] K' ↦ A'.comap σ.toRingEquiv.toRingHom
  have hS : ∀ W ∈ S, W.comap (algebraMap K K') = A := fun W hW ↦ by
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hW; ext x; simp [mem_comap, ← hA', σ.commutes]
  have hA'S : A' ∈ S := Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, by ext x; simp⟩
  obtain ⟨a', ha'⟩ := IsLocalRing.residue_surjective (R := A') a₀
  obtain ⟨a'', ha''_W, ha''_close⟩ := exists_clear_poles_finset hS hA'S a'
  obtain ⟨w, hwA', hw_other⟩ := exists_approx_one_zero_finset hS hA'S
  let x : K' := 1 + w * (a'' - 1)
  have hx_A' : A'.valuation (x - (a' : K')) < 1 := by
    rw [show x - (a' : K') = (a'' - (a' : K')) + (w - 1) * (a'' - 1) by dsimp only [x]; ring]
    refine (A'.valuation.map_add _ _).trans_lt (max_lt ha''_close ?_)
    rw [map_mul]; exact (mul_le_of_le_one_right zero_le
      ((A'.valuation_le_one_iff _).mpr (A'.sub_mem (ha''_W A' hA'S) A'.one_mem))).trans_lt hwA'
  have hx_in_A' : x ∈ A' := (A'.valuation_le_one_iff _).mp (by
    have hle := (A'.valuation.map_add (x - (a' : K')) (a' : K')).trans
      (max_le hx_A'.le ((A'.valuation_le_one_iff _).mpr a'.2))
    rwa [sub_add_cancel] at hle)
  have hx_res : residue A' ⟨x, hx_in_A'⟩ = a₀ := by
    rw [← ha', ← sub_eq_zero, ← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr ((A'.valuation_lt_one_iff _).mpr hx_A')
  have hx_other : ∀ W ∈ S, W ≠ A' → W.valuation (x - 1) < 1 := fun W hW hne ↦ by
    rw [show x - 1 = w * (a'' - 1) by dsimp only [x]; ring, map_mul]
    exact (mul_le_of_le_one_right zero_le ((W.valuation_le_one_iff _).mpr
      (W.sub_mem (ha''_W W hW) W.one_mem))).trans_lt (hw_other W hW hne)
  have hσxA' : ∀ σ : K' ≃ₐ[K] K', σ x ∈ A' := fun σ ↦ by
    by_cases hWA : A'.comap σ.toRingEquiv.toRingHom = A'
    · exact (congrArg (x ∈ ·) hWA).mpr hx_in_A'
    · have hle := ((A'.comap σ.toRingEquiv.toRingHom).valuation.map_add (x - 1) 1).trans
        (max_le (hx_other _ (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩) hWA).le
          (by rw [map_one]))
      rw [sub_add_cancel] at hle
      exact ((A'.comap σ.toRingEquiv.toRingHom).valuation_le_one_iff _).mp hle
  let e : (K' ≃ₐ[K] K') → ℕ := fun σ ↦ ((χ σ)⁻¹ : (ZMod p)ˣ).val.val
  let y : A' := ∏ σ : K' ≃ₐ[K] K', (⟨σ x, hσxA' σ⟩ : A') ^ e σ
  have hx0 : x ≠ 0 := fun h0 ↦ ha₀0 (by
    rw [← hx_res, show (⟨x, hx_in_A'⟩ : A') = 0 from Subtype.ext h0, map_zero])
  let D : Subgroup (K' ≃ₐ[K] K') :=
    { carrier := {σ | A'.comap σ.toRingEquiv.toRingHom = A'}, one_mem' := by ext z; simp
      mul_mem' := fun {σ τ} hσ hτ ↦ by
        ext z; change σ (τ z) ∈ A' ↔ z ∈ A'
        rw [show σ (τ z) ∈ A' ↔ τ z ∈ A'.comap σ.toRingEquiv.toRingHom from Iff.rfl, hσ]
        exact SetLike.ext_iff.mp hτ z
      inv_mem' := fun {σ} hσ ↦ by
        ext z; change σ.symm z ∈ A' ↔ z ∈ A'
        simpa [mem_comap] using (congrArg (fun V : ValuationSubring K' ↦ σ.symm z ∈ V) hσ).symm }
  have hres_notD : ∀ σ : K' ≃ₐ[K] K', σ ∉ D → residue A' ⟨σ x, hσxA' σ⟩ = 1 := fun σ hσ ↦ by
    rw [← sub_eq_zero, ← map_one (residue A'), ← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr ((A'.valuation_lt_one_iff _).mpr (by
      simpa using (valuation_comap_lt_one_iff A' σ.toRingEquiv (x - 1)).mp
        (hx_other _ (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩) hσ)))
  have hres_inD : ∀ σ : D, ∃ d : ResidueField A', d ≠ 0 ∧
      (residue A' ⟨σ.1 x, hσxA' σ.1⟩) ^ e σ.1 = a₀ * d ^ p := fun ⟨σ, hσ⟩ ↦ by
    let eA' : A' ≃+* A' :=
      { toFun := fun z ↦ ⟨σ z, (congrArg (z.1 ∈ ·) hσ).mpr z.2⟩
        invFun := fun z ↦ ⟨σ.symm z, (congrArg (z.1 ∈ ·) (D.inv_mem hσ)).mpr z.2⟩
        left_inv := fun z ↦ Subtype.ext (σ.symm_apply_apply z)
        right_inv := fun z ↦ Subtype.ext (σ.apply_symm_apply z)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul σ _ _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add σ _ _) }
    let σ_res : ResidueField A' ≃ₐ[ResidueField A] ResidueField A' :=
      { toRingEquiv := ResidueField.mapEquiv eA', commutes' := fun r ↦ by
          obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective (R := A) r
          change ResidueField.mapEquiv eA'
            (algebraMap (ResidueField A) (ResidueField A') (residue A z)) = _
          rw [ResidueField.algebraMap_residue (R := A) (S := A') z,
            ResidueField.mapEquiv_apply, ResidueField.map_residue]
          congr 1; exact Subtype.ext (σ.commutes z.1) }
    have hσ_app : ∀ z : A', σ_res (residue A' z) = residue A' (eA' z) := fun z ↦ by
      change ResidueField.mapEquiv eA' (residue A' z) = _
      rw [ResidueField.mapEquiv_apply, ResidueField.map_residue]; rfl
    obtain ⟨c, hc⟩ := heig_res σ_res (χ σ) (by
      rw [hσ_app, ← map_pow]; congr 1; exact Subtype.ext (hχ_spec σ))
    have hc0 : c ≠ 0 := fun h0 ↦ ha₀0 (σ_res.injective (show σ_res a₀ = σ_res 0 by
      rw [hc, h0, zero_pow hp.ne_zero, mul_zero, map_zero]))
    obtain ⟨d, hd0, hdeq⟩ := pow_eigenspace_factor hp ha₀0 hc0 (χ σ); exact ⟨d, hd0, by
      rw [show residue A' ⟨σ x, hσxA' σ⟩ = σ_res a₀ by rw [← hx_res, hσ_app]; rfl, hc]; exact hdeq⟩
  choose d hd0 hdeq using hres_inD
  refine ⟨y, Nat.card D, ∏ σ : D, d σ, hcop.coprime_dvd_left (Subgroup.card_subgroup_dvd_card D),
    Finset.prod_ne_zero_iff.mpr fun σ _ ↦ hd0 σ, ?_, fun τ ↦ ?_⟩
  · have hsplit : residue A' y = ∏ σ ∈ Finset.univ.filter (· ∈ D),
        (residue A' ⟨σ x, hσxA' σ⟩) ^ e σ := by
      simp only [y, map_prod, map_pow]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ D),
        show ∏ σ ∈ Finset.univ.filter (fun σ ↦ σ ∉ D), (residue A' ⟨σ x, hσxA' σ⟩) ^ e σ = 1 from
          Finset.prod_eq_one fun σ hσ ↦ by rw [hres_notD σ (Finset.mem_filter.mp hσ).2, one_pow],
        mul_one]
    have hbij : ∏ σ ∈ Finset.univ.filter (· ∈ D), (residue A' ⟨σ x, hσxA' σ⟩) ^ e σ =
        ∏ σ : D, (residue A' ⟨σ.1 x, hσxA' σ.1⟩) ^ e σ.1 :=
      Finset.prod_bij (fun σ hσ ↦ ⟨σ, (Finset.mem_filter.mp hσ).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun σ _ ↦ ⟨σ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2⟩, rfl⟩) (fun _ _ ↦ rfl)
    rw [hsplit, hbij, Finset.prod_congr rfl fun σ _ ↦ hdeq σ, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, ← Finset.prod_pow, Nat.card_eq_fintype_card]
  · rw [show (y : K') = ∏ σ : K' ≃ₐ[K] K', (σ x) ^ e σ by simp [y]]
    exact (eigenspaceProjector_spec (K := K) (K' := K') hp (χ := χ)).2 x hx0 τ

private theorem pow_eq_of_pow_eq_pow_mul_pow {F : Type*} [Field F] {p k : ℕ} (hp : p.Prime)
    (hk : Nat.Coprime k p) {a b d : F} (ha : a ≠ 0) (hd : d ≠ 0) (hb : b ^ p = a ^ k * d ^ p) :
    ∃ γ : F, γ ^ p = a := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hk_ne : (k : ZMod p) ≠ 0 := fun h0 ↦ hp.not_dvd_one (hk.symm.dvd_of_dvd_mul_left (by
    rw [mul_one]; exact (ZMod.natCast_eq_zero_iff k p).mp h0))
  let u : ℕ := ((k : ZMod p)⁻¹).val; set v : ℕ := (u * k) / p
  have huv : u * k = p * v + 1 := by
    rw [← (show (u * k) % p = 1 by
      rw [(ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by
        simp [u, Nat.cast_mul, inv_mul_cancel₀ hk_ne]), Nat.mod_eq_of_lt hp.one_lt]),
      Nat.div_add_mod]
  refine ⟨b ^ u * d⁻¹ ^ u * a⁻¹ ^ v, ?_⟩
  have h1 : (b ^ u) ^ p = a ^ (p * v + 1) * (d ^ u) ^ p := by
    rw [← pow_mul, mul_comm u p, pow_mul, hb, mul_pow, ← pow_mul, mul_comm k u, huv,
      ← pow_mul, mul_comm p u, pow_mul]
  rw [mul_pow, mul_pow, h1, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm v p, pow_add, pow_one]
  calc a ^ (p * v) * a * d ^ (u * p) * (d ^ (u * p))⁻¹ * a⁻¹ ^ (p * v)
      = a * (a ^ (p * v) * a⁻¹ ^ (p * v)) * (d ^ (u * p) * (d ^ (u * p))⁻¹) := by ring
    _ = a := by
        rw [← mul_pow, mul_inv_cancel₀ ha, one_pow,
          mul_inv_cancel₀ (pow_ne_zero _ hd), mul_one, mul_one]

private theorem finrank_residueField_lt_of_card_aut_lt {K K' : Type u} [Field K] [Field K']
    [Algebra K K'] [FiniteDimensional K K'] [IsGalois K K'] {A : ValuationSubring K}
    {A' : ValuationSubring K'} [A.valuation.HasExtension A'.valuation] {p : ℕ}
    (hlt : Nat.card (K' ≃ₐ[K] K') < p) :
    Module.finrank (ResidueField A) (ResidueField A') < p := by
  have hle := A.ramificationIndex_mul_residueDegree_le_finrank A'
  rw [A.residueDegree_def, ← IsGalois.card_aut_eq_finrank K K'] at hle
  have := A.ramificationIndex_pos A'; nlinarith

private theorem exists_aut_residueAutHomOfInv_ne_one_of_kummer {K' : Type u} [Field K'] {p : ℕ}
    (hp : p.Prime) {A' : ValuationSubring K'} {ζ : K'} (hζ : IsPrimitiveRoot ζ p)
    (hζ_res : IsPrimitiveRoot (residue A' ⟨ζ, primitiveRoot_mem_valuationSubring A' hp hζ⟩) p)
    {y : A'} (hy_res0 : residue A' y ≠ 0) (hy_no : ∀ z : K', z ^ p ≠ (y : K'))
    [Fact (Irreducible (X ^ p - C (y : K')))]
    {M : ValuationSubring (AdjoinRoot (X ^ p - C (y : K')))}
    (hM : M.comap (algebraMap K' _) = A') [A'.valuation.HasExtension M.valuation]
    (hM_inv : ∀ g : AdjoinRoot (X ^ p - C (y : K')) ≃ₐ[K'] AdjoinRoot (X ^ p - C (y : K')),
      M.comap g.toRingHom = M) :
    ∃ g : AdjoinRoot (X ^ p - C (y : K')) ≃ₐ[K'] AdjoinRoot (X ^ p - C (y : K')),
      residueAutHomOfInv (A := A') hM_inv g ≠ 1 ∧
        FiniteDimensional (ResidueField A') (ResidueField M) ∧
        Module.finrank (ResidueField A') (ResidueField M) = p := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  let E : Type u := AdjoinRoot (X ^ p - C (y : K'))
  have ⟨_, hdimE', _⟩ := isGalois_adjoinRoot_X_pow_sub_C hp hζ hy_no
  have hy0 : (y : K') ≠ 0 := fun h0 ↦ hy_no 0 (by rw [zero_pow hp.ne_zero, h0])
  let β : E := AdjoinRoot.root (X ^ p - C (y : K'))
  have hβp : β ^ p = algebraMap K' E (y : K') := by
    have h0 := AdjoinRoot.eval₂_root (X ^ p - C (y : K'))
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h0; exact h0
  have hβM : β ∈ M := mem_of_pow_mem_valuationSubring hp.ne_zero (by
    rw [hβp]; exact mem_comap.mp (hM.symm ▸ y.2))
  have _ : Nontrivial (E ≃ₐ[K'] E) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [IsGalois.card_aut_eq_finrank K' E, hdimE']; exact hp.one_lt)
  obtain ⟨g, hg_ne1⟩ := exists_ne (1 : E ≃ₐ[K'] E)
  have hgbar_ne1 : residueAutHomOfInv (A := A') hM_inv g ≠ 1 := fun h1 ↦ by
    have hβ0_ne : β ≠ 0 := fun h0 ↦ hy0 ((algebraMap K' E).injective (by
      rw [← hβp, h0, zero_pow hp.ne_zero, map_zero]))
    obtain ⟨r, hr_lt, hr⟩ := (hζ.map_of_injective (algebraMap K' E).injective).eq_pow_of_pow_eq_one
      (show (g β * β⁻¹) ^ p = 1 by rw [mul_pow, inv_pow, ← map_pow, hβp, g.commutes,
        mul_inv_cancel₀ (by rw [← hβp]; exact pow_ne_zero p hβ0_ne)])
    have hgβ : g β = algebraMap K' E (ζ ^ r) * β := by
      rw [map_pow, hr, mul_assoc, inv_mul_cancel₀ hβ0_ne, mul_one]
    have hr0 : r ≠ 0 := fun h0 ↦ hg_ne1 (AlgEquiv.ext fun z ↦ RingHom.congr_fun
      (AdjoinRoot.ringHom_ext (f := g.toRingHom) (g := RingHom.id E)
        (RingHom.ext fun x ↦ g.commutes x) (by rw [RingHom.id_apply]; simpa [h0, β] using hgβ)) z)
    have hres_eq := congrArg
      (fun f : ResidueField M ≃ₐ[ResidueField A'] ResidueField M ↦ f (residue M ⟨β, hβM⟩)) h1
    rw [AlgEquiv.one_apply, residueAutHomOfInv_apply_residue (A := A') hM_inv g ⟨β, hβM⟩] at hres_eq
    have hβ0p : (residue M ⟨β, hβM⟩) ^ p =
        algebraMap (ResidueField A') (ResidueField M) (residue A' y) := by
      rw [ResidueField.algebraMap_residue (R := A') (S := M) y, ← map_pow]
      congr 1; exact Subtype.ext hβp
    have hβ0ne : residue M ⟨β, hβM⟩ ≠ 0 := fun h0 ↦ hy_res0
      ((algebraMap (ResidueField A') (ResidueField M)).injective (by
        rw [map_zero, ← hβ0p, h0, zero_pow hp.ne_zero]))
    have hζr1 : (residue A' ⟨ζ, primitiveRoot_mem_valuationSubring A' hp hζ⟩) ^ r = 1 :=
      (algebraMap (ResidueField A') (ResidueField M)).injective (by
        rw [map_one]; exact mul_right_cancel₀ hβ0ne (by
          rw [one_mul]; conv_rhs => rw [← hres_eq]
          rw [map_pow, ResidueField.algebraMap_residue (R := A') (S := M), ← map_pow, ← map_mul]
          congr 1; apply Subtype.ext
          change (algebraMap K' E ζ) ^ r * β = g β; rw [← map_pow]; exact hgβ.symm))
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr0) hr_lt
      (hζ_res.dvd_of_pow_eq_one r hζr1)
  have ⟨hfinRM, hdimRM, _⟩ :=
    isGalois_residueField_of_residueAutHomOfInv_ne_one hp hdimE' hM_inv hgbar_ne1
  exact ⟨g, hgbar_ne1, hfinRM, hdimRM⟩

private theorem eq_of_residue_galois_aut_inv {k k' ℓ R : Type u} [Field k] [Field k'] [Field ℓ]
    [Field R] [Algebra k k'] [FiniteDimensional k k'] [Algebra k ℓ] [FiniteDimensional k ℓ]
    [IsGalois k ℓ] [Algebra k' R] [FiniteDimensional k' R] [Algebra k R] [IsScalarTower k k' R]
    {p : ℕ} (hp : p.Prime) (hdim_ℓ : Module.finrank k ℓ = p) (hfin_lt : Module.finrank k k' < p)
    (hdim_R : Module.finrank k' R = p) (ψ : ℓ →ₐ[k] R) (gbar : R ≃ₐ[k'] R) (hgbar_ne1 : gbar ≠ 1)
    {B : ValuationSubring k} {B₁ B₂ : ValuationSubring ℓ} (hB₁ : B₁.comap (algebraMap k ℓ) = B)
    (hB₂ : B₂.comap (algebraMap k ℓ) = B) {B₁' : ValuationSubring R}
    (hB₁' : B₁'.comap ψ.toRingHom = B₁) (hB₁'_inv : B₁'.comap gbar.toRingHom = B₁') :
    B₁ = B₂ := by
  classical
  let gbarK : R ≃ₐ[k] R := gbar.restrictScalars k
  have hnorm : ∀ x : ℓ, ∃ y : ℓ, gbarK (ψ x) = ψ y := fun x ↦ by
    have hrt' : ((minpoly k x).map (algebraMap k R)).IsRoot (gbarK (ψ x)) := by
      rw [IsRoot, eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
        Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero, map_zero]
    rw [show (minpoly k x).map (algebraMap k R) =
        ((minpoly k x).map (algebraMap k ℓ)).map ψ.toRingHom by
      rw [Polynomial.map_map]; congr 1; ext z; exact (ψ.commutes z).symm,
      Polynomial.Splits.eq_prod_roots ((IsGalois.to_normal (F := k) (E := ℓ)).splits x),
      ((minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _).leadingCoeff,
      map_one, one_mul, Polynomial.map_multiset_prod] at hrt'
    simp only [IsRoot, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff,
      Multiset.mem_map] at hrt'
    obtain ⟨_, ⟨q, hq, rfl⟩, hy0⟩ := hrt'; obtain ⟨y, _, rfl⟩ := hq
    exact ⟨y, by simpa [sub_eq_zero] using hy0⟩
  choose τfun hτfun using hnorm
  have hψ : Function.Injective ψ := ψ.injective; let τhom : ℓ →ₐ[k] ℓ :=
    { toFun := τfun, map_one' := hψ (by rw [← hτfun, map_one, map_one])
      map_mul' := fun _ _ ↦ hψ (by rw [← hτfun, map_mul, map_mul, map_mul, hτfun, hτfun])
      map_zero' := hψ (by rw [← hτfun, map_zero, map_zero])
      map_add' := fun _ _ ↦ hψ (by rw [← hτfun, map_add, map_add, map_add, hτfun, hτfun])
      commutes' := fun _ ↦ hψ (by rw [← hτfun, ψ.commutes, gbarK.commutes]) }
  let τ : ℓ ≃ₐ[k] ℓ := AlgEquiv.ofBijective τhom
    ⟨τhom.injective, LinearMap.surjective_of_injective (f := τhom.toLinearMap) τhom.injective⟩
  have hτ_ne1 : τ ≠ 1 := fun h1 ↦ by
    let F := IntermediateField.fixedField (Subgroup.zpowers gbar)
    have hF_ne_top : F ≠ ⊤ := fun htop ↦ hgbar_ne1 (AlgEquiv.ext fun z ↦
      (htop ▸ IntermediateField.mem_top : z ∈ F) ⟨gbar, Subgroup.mem_zpowers gbar⟩)
    have hdim1 : Module.finrank k' F = 1 := by
      have hmul := Module.finrank_mul_finrank k' F R; rw [hdim_R] at hmul
      exact (hp.eq_one_or_self_of_dvd _ ⟨_, hmul.symm⟩).resolve_right fun h ↦ hF_ne_top (by
        have htop : F.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq (h.trans hdim_R.symm)
        exact top_unique fun z _ ↦ by change z ∈ F.toSubmodule; rw [htop]; trivial)
    have hF_bot : F = ⊥ := by
      have hbot : (⊥ : IntermediateField k' R).toSubmodule = F.toSubmodule :=
        Submodule.eq_of_le_of_finrank_eq (fun _ hx ↦ (bot_le : (⊥ : IntermediateField k' R) ≤ F) hx)
          (by change Module.finrank k' (⊥ : IntermediateField k' R) = Module.finrank k' F
              rw [IntermediateField.finrank_bot, hdim1])
      exact le_antisymm (fun z hz ↦ by
        change z ∈ (⊥ : IntermediateField k' R).toSubmodule; rw [hbot]; exact hz) bot_le
    have hψ_le : ∀ x : ℓ, ∃ z : k', algebraMap k' R z = ψ x := fun x ↦ by
      have hfix1 : gbar (ψ x) = ψ x := by
        have := hτfun x; rwa [show τfun x = τ x from rfl, h1, AlgEquiv.one_apply] at this
      have hpow : ∀ n : ℤ, (gbar ^ n) (ψ x) = ψ x := fun n ↦ by
        induction n using Int.induction_on with
        | zero => simp
        | succ n ih => rw [zpow_add_one, AlgEquiv.mul_apply, hfix1, ih]
        | pred n ih =>
          have hinv : gbar⁻¹ (ψ x) = ψ x := gbar.injective (by
            rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hfix1])
          rw [zpow_sub_one, AlgEquiv.mul_apply, hinv, ih]
      exact IntermediateField.mem_bot.mp (hF_bot ▸ (fun ⟨_, hs⟩ ↦ by
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hs; exact hpow n : ψ x ∈ F))
    choose j hj using hψ_le
    have hinj := (algebraMap k' R).injective; let jhom : ℓ →ₐ[k] k' :=
      { toFun := j, map_one' := hinj (by rw [hj, map_one, map_one])
        map_mul' := fun _ _ ↦ hinj (by rw [hj, map_mul, map_mul, hj, hj])
        map_zero' := hinj (by rw [hj, map_zero, map_zero])
        map_add' := fun _ _ ↦ hinj (by rw [hj, map_add, map_add, hj, hj])
        commutes' := fun r ↦ hinj (by rw [hj, ψ.commutes, IsScalarTower.algebraMap_apply k k' R]) }
    let _ : Algebra ℓ k' := jhom.toRingHom.toAlgebra
    have _ : IsScalarTower k ℓ k' := IsScalarTower.of_algebraMap_eq fun r ↦ (jhom.commutes r).symm
    exact Nat.not_dvd_of_pos_of_lt Module.finrank_pos hfin_lt
      ⟨Module.finrank ℓ k', by rw [← hdim_ℓ, Module.finrank_mul_finrank]⟩
  have hB₁_τ : B₁.comap τ.toRingHom = B₁ := by
    ext x; rw [mem_comap, ← hB₁', mem_comap, mem_comap]
    change ψ (τ x) ∈ B₁' ↔ ψ x ∈ B₁'
    rw [show ψ (τ x) = gbar (ψ x) from (hτfun x).symm]; exact SetLike.ext_iff.mp hB₁'_inv (ψ x)
  obtain ⟨_, _, hsurj_τ⟩ := orderOf_and_bijective_pow_of_prime_galois hp hdim_ℓ hτ_ne1
  obtain ⟨σ, hσ⟩ := exists_comap_algEquiv_eq_of_isGalois hB₁ hB₂; obtain ⟨n, rfl⟩ := hsurj_τ σ
  exact (comap_pow_eq_self hB₁_τ n).symm.trans hσ

/-- A composite valuation subring `A.comapResidue B` is `p`-Henselian if and only if both `A` and
the residue valuation subring `B` are `p`-Henselian. -/
theorem isPHenselian_comapResidue_iff {K : Type u} [Field K] (A : ValuationSubring K)
    (B : ValuationSubring (ResidueField A)) {p : ℕ} (hp : p.Prime) :
    (A.comapResidue B).IsPHenselian p ↔ A.IsPHenselian p ∧ B.IsPHenselian p := by
  classical
  refine ⟨fun hC ↦ ⟨isPHenselian_of_le_of_isPHenselian (A.comapResidue_le B) hC, ?_⟩,
    fun ⟨hA, hB⟩ ↦ isPHenselian_comapResidue_of_isPHenselian A B hp hA hB⟩
  have hA : A.IsPHenselian p := isPHenselian_of_le_of_isPHenselian (A.comapResidue_le B) hC
  have _ : Fact p.Prime := ⟨hp⟩
  by_cases hchar_res : (p : ResidueField A) = 0
  · have _ : CharP (ResidueField A) p := (CharP.charP_iff_prime_eq_zero hp).mpr hchar_res
    refine isPHenselian_of_maximalIdeal_subset_artinSchreier hp fun m0 hm0 ↦ ?_
    by_cases hcharK : (p : K) = 0
    · have _ : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hcharK
      obtain ⟨m₀, hm₀⟩ := IsLocalRing.residue_surjective (R := A) m0.1
      have hmC : (m₀ : K) ∈ A.comapResidue B := (mem_comapResidue_iff A).mpr ⟨m₀.2, hm₀.symm ▸ m0.2⟩
      obtain ⟨x, hx⟩ := maximalIdeal_subset_artinSchreier_of_isPHenselian hp hC
        ((mem_maximalIdeal_comapResidue_iff A B ⟨m₀.1, hmC⟩).mpr (by simpa [hm₀] using hm0))
      have hxK : (x : K) ^ p - (x : K) = m₀.1 := congrArg Subtype.val hx
      have hxA : (x : K) ∈ A := mem_of_artinSchreier_mem hp (hxK.symm ▸ m₀.2)
      have h1 : (residue A ⟨x, hxA⟩) ^ p - residue A ⟨x, hxA⟩ = m0.1 := by
        rw [← map_pow, ← map_sub]
        have hsub : (⟨x, hxA⟩ : A) ^ p - ⟨x, hxA⟩ = m₀ := Subtype.ext hxK
        exact (congrArg (residue A) hsub).trans hm₀
      exact ⟨⟨residue A ⟨x, hxA⟩, mem_of_artinSchreier_mem hp (h1.symm ▸ m0.2)⟩, Subtype.ext h1⟩
    · let K' := (X ^ p - 1 : K[X]).SplittingField
      obtain ⟨hgalK', ζ, hζ, χ, _, hχ_spec, hlt_card, hcop, hcyc⟩ :=
        exists_cyclotomic_character hp hcharK
      obtain ⟨A', hA'⟩ := A.exists_comap_eq (L := K')
      have _ : A.valuation.HasExtension A'.valuation := hasExtension_of_comap_eq hA'
      have _ : FiniteDimensional (ResidueField A) (ResidueField A') :=
        A.finiteDimensional_residueField A'
      have hfin_lt := finrank_residueField_lt_of_card_aut_lt (A := A) (A' := A') hlt_card
      have hd0 : (Nat.card (K' ≃ₐ[K] K') : ResidueField A) ≠ 0 := fun h0 ↦
        Nat.not_dvd_of_pos_of_lt Nat.card_pos hlt_card
          ((CharP.cast_eq_zero_iff (ResidueField A) p _).mp h0)
      have hdB : (Nat.card (K' ≃ₐ[K] K') : ResidueField A)⁻¹ ∈ B := by
        let invd : ℕ := ((Nat.card (K' ≃ₐ[K] K') : ZMod p)⁻¹).val
        have hne : (Nat.card (K' ≃ₐ[K] K') : ZMod p) ≠ 0 := fun h0 ↦
          Nat.not_dvd_of_pos_of_lt Nat.card_pos hlt_card ((ZMod.natCast_eq_zero_iff _ p).mp h0)
        have hmul1 : (invd * Nat.card (K' ≃ₐ[K] K')) % p = 1 := by
          rw [(ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by
            simp only [invd, Nat.cast_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hne,
              Nat.cast_one]), Nat.mod_eq_of_lt hp.one_lt]
        exact (inv_eq_of_mul_eq_one_left (by
          rw [← Nat.cast_mul, CharP.cast_eq_mod (R := ResidueField A) p, hmul1, Nat.cast_one]) :
            (Nat.card (K' ≃ₐ[K] K') : ResidueField A)⁻¹ = (invd : ResidueField A)) ▸
          natCast_mem B invd
      let m_sc : B := ⟨(Nat.card (K' ≃ₐ[K] K') : ResidueField A)⁻¹, hdB⟩ * m0
      obtain ⟨a₀, ha₀⟩ := IsLocalRing.residue_surjective (R := A) m_sc.1
      obtain ⟨B', hB'⟩ := B.exists_comap_eq (L := ResidueField A')
      let C' : ValuationSubring K' := A'.comapResidue B'
      have hC' : C'.comap (algebraMap K K') = A.comapResidue B := comap_comapResidue_eq hA' hB'
      have ha₀A' : algebraMap K K' a₀.1 ∈ A' := mem_comap.mp (hA'.symm ▸ a₀.2)
      have ha₀_res : residue A' ⟨algebraMap K K' a₀.1, ha₀A'⟩ =
          algebraMap (ResidueField A) (ResidueField A') m_sc.1 := by
        rw [← ha₀]; exact (ResidueField.algebraMap_residue (R := A) (S := A') a₀).symm
      have ha₀C' : algebraMap K K' a₀.1 ∈ C' := (mem_comapResidue_iff A').mpr
        ⟨ha₀A', by rw [ha₀_res]; exact mem_comap.mp (hB'.symm ▸ m_sc.2)⟩
      have ha₀_max : (⟨algebraMap K K' a₀.1, ha₀C'⟩ : C') ∈ maximalIdeal C' := by
        refine (mem_maximalIdeal_comapResidue_iff A' B' ⟨_, ha₀C'⟩).mpr ?_
        have _ : B.valuation.HasExtension B'.valuation := hasExtension_of_comap_eq hB'
        have hlt := (ValueGroup.map_strictMono B B').lt_iff_lt.mpr
          ((B.valuation_lt_one_iff m_sc).mp (Ideal.mul_mem_left _ _ hm0))
        rw [ValueGroup.map_valuation, map_one] at hlt
        exact (B'.valuation_lt_one_iff _).mpr (by simpa [ha₀_res] using hlt)
      obtain ⟨b, hb_max, hb_res, hb_eig⟩ := exists_mixedChar_eigenspace_lift hp
        (A'.comapResidue_le B') hζ hχ_spec a₀ ha₀C' ha₀_max
      obtain ⟨z, hz⟩ := one_add_zeta_sub_one_pow_mul_maximalIdeal_subset_pow_of_unique (A := C') hp
        hζ hb_max fun hno ↦ unique_comap_of_eigenspace_descend hp hζ hχ_spec hcop hcyc
          (fun h0 ↦ hno 0 (by rw [zero_pow hp.ne_zero, h0])) hno hb_eig (A.comapResidue B) hC C' hC'
      have _ : CharP (ResidueField A') p := charP_of_injective_ringHom
        (algebraMap (ResidueField A) (ResidueField A')).injective p
      obtain ⟨r, hr⟩ := artinSchreier_residue_of_mixedChar_pow (A := A') hp hζ
        (a₀ := ⟨b.1, A'.comapResidue_le B' b.2⟩) hz
      rw [hb_res, ha₀] at hr
      obtain ⟨x, hx⟩ := exists_artinSchreier_root_of_finrank_lt hp hfin_lt (a := m0.1) r (by
        rw [hr, show m_sc.1 = (Nat.card (K' ≃ₐ[K] K') : ResidueField A)⁻¹ * m0.1 from rfl,
          map_mul, map_inv₀, map_natCast, mul_inv_cancel_left₀ (fun h0 ↦
            hd0 ((algebraMap (ResidueField A) (ResidueField A')).injective (by simpa using h0)))])
      exact ⟨⟨x, mem_of_artinSchreier_mem hp (hx.symm ▸ m0.2)⟩, Subtype.ext hx⟩
  · intro ℓ _ _ _ _ hdim_res B₁ B₂ hB₁ hB₂
    have hcharK : (p : K) ≠ 0 := fun h0 ↦ hchar_res (by
      simpa using congrArg (residue A) (Subtype.ext (by simpa using h0) : (p : A) = 0))
    let K' := (X ^ p - 1 : K[X]).SplittingField
    obtain ⟨hgalK', ζ, hζ, χ, _, hχ_spec, hlt_card, hcop, hcyc⟩ :=
      exists_cyclotomic_character hp hcharK
    obtain ⟨A', hA'⟩ := A.exists_comap_eq (L := K')
    have _ : A.valuation.HasExtension A'.valuation := hasExtension_of_comap_eq hA'
    have _ : FiniteDimensional (ResidueField A) (ResidueField A') :=
      A.finiteDimensional_residueField A'
    have hfin_lt := finrank_residueField_lt_of_card_aut_lt (A := A) (A' := A') hlt_card
    have hcop_res : Nat.Coprime (Module.finrank (ResidueField A) (ResidueField A')) p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt Module.finrank_pos hfin_lt)).symm
    have hζ_res := isPrimitiveRoot_residue hp (fun h0 ↦
      hchar_res ((algebraMap (ResidueField A) (ResidueField A')).injective (by simpa using h0)))
      hζ (primitiveRoot_mem_valuationSubring A' hp hζ)
    obtain ⟨a₀, ha₀_no, ha₀0, ⟨ιℓ⟩, heig_res⟩ := exists_kummer_eigenspace_of_prime_galois
      (K := ResidueField A) (L := ℓ) (K' := ResidueField A') hp hchar_res hdim_res hcop_res hζ_res
    obtain ⟨y, kD, d, hkD, hd0, hy_res, hy_eig⟩ :=
      exists_equiChar_eigenspace_lift hp hA' hζ hχ_spec hcop ha₀0 heig_res
    have hy_no : ∀ z : K', z ^ p ≠ (y : K') := fun z hz ↦ by
      have hzA' : z ∈ A' := mem_of_pow_mem_valuationSubring hp.ne_zero (hz.symm ▸ y.2)
      have h1 := congrArg (residue A') (Subtype.ext hz : (⟨z, hzA'⟩ : A') ^ p = y)
      rw [map_pow, hy_res] at h1; exact not_pow_eq_pow_mul_pow hp hkD ha₀0 hd0 ha₀_no _ h1
    have hy0 : (y : K') ≠ 0 := fun h0 ↦ hy_no 0 (by rw [zero_pow hp.ne_zero, h0])
    have _ : Fact (Irreducible (X ^ p - C (y : K'))) := ⟨irreducible_X_pow_sub_C_of_prime hp hy_no⟩
    let E : Type u := AdjoinRoot (X ^ p - C (y : K'))
    have ⟨_, _, _⟩ := isGalois_adjoinRoot_X_pow_sub_C hp hζ hy_no
    obtain ⟨M, hM⟩ := A'.exists_comap_eq (L := E)
    have _ : A'.valuation.HasExtension M.valuation := hasExtension_of_comap_eq hM
    let _ : Algebra (ResidueField A) (ResidueField M) :=
      ((algebraMap (ResidueField A') (ResidueField M)).comp
        (algebraMap (ResidueField A) (ResidueField A'))).toAlgebra
    have _ : IsScalarTower (ResidueField A) (ResidueField A') (ResidueField M) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hM_uniq := unique_comap_of_eigenspace_descend hp hζ hχ_spec hcop hcyc hy0 hy_no hy_eig
    have hM_inv : ∀ g : E ≃ₐ[K'] E, M.comap g.toRingHom = M := fun g ↦
      hM_uniq A hA A' hA' (M.comap g.toRingHom) M (by
        ext z; rw [comap_comap, mem_comap]; change g (algebraMap K' E z) ∈ M ↔ z ∈ A'
        rw [g.commutes, ← mem_comap, hM]) hM
    let β : E := AdjoinRoot.root (X ^ p - C (y : K'))
    have hβp : β ^ p = algebraMap K' E (y : K') := by
      have h0 := AdjoinRoot.eval₂_root (X ^ p - C (y : K'))
      simp only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h0; exact h0
    have hβM : β ∈ M := mem_of_pow_mem_valuationSubring hp.ne_zero (by
      rw [hβp]; exact mem_comap.mp (hM.symm ▸ y.2))
    have hβ_res : (residue M ⟨β, hβM⟩) ^ p =
        (algebraMap (ResidueField A') (ResidueField M) a₀) ^ kD *
        (algebraMap (ResidueField A') (ResidueField M) d) ^ p := by
      let φ := algebraMap (ResidueField A') (ResidueField M)
      calc (residue M ⟨β, hβM⟩) ^ p
          = residue M (⟨β, hβM⟩ ^ p) := (map_pow (residue M) _ p).symm
        _ = residue M (algebraMap A' M y) := by congr 1; exact Subtype.ext hβp
        _ = φ (residue A' y) := (ResidueField.algebraMap_residue (R := A') (S := M) y).symm
        _ = φ (a₀ ^ kD * d ^ p) := by rw [hy_res]
        _ = φ a₀ ^ kD * φ d ^ p := by rw [map_mul, map_pow, map_pow]
    obtain ⟨γ, hγp⟩ := pow_eq_of_pow_eq_pow_mul_pow hp hkD
      (a := algebraMap (ResidueField A') (ResidueField M) a₀)
      (b := residue M ⟨β, hβM⟩) (d := algebraMap (ResidueField A') (ResidueField M) d)
      ((_root_.map_ne_zero _).mpr ha₀0) ((_root_.map_ne_zero _).mpr hd0) hβ_res
    have _ : Fact (Irreducible (X ^ p - C a₀)) := ⟨irreducible_X_pow_sub_C_of_prime hp ha₀_no⟩
    let liftγ : AdjoinRoot (X ^ p - C a₀) →ₐ[ResidueField A'] ResidueField M :=
      { toRingHom := AdjoinRoot.lift (algebraMap (ResidueField A') (ResidueField M)) γ
          (by simp only [eval₂_sub, eval₂_X_pow, eval₂_C, hγp, sub_self])
        commutes' := fun _ ↦ AdjoinRoot.lift_of _ }
    let ψ : ℓ →ₐ[ResidueField A] ResidueField M := (liftγ.restrictScalars _).comp ιℓ
    obtain ⟨B₁', hB₁'⟩ : ∃ B₁' : ValuationSubring (ResidueField M), B₁'.comap ψ.toRingHom = B₁ := by
      let _ : Algebra ℓ (ResidueField M) := ψ.toRingHom.toAlgebra
      exact B₁.exists_comap_eq (L := ResidueField M)
    let B' : ValuationSubring (ResidueField A') :=
      B₁'.comap (algebraMap (ResidueField A') (ResidueField M))
    have hB' : B'.comap (algebraMap (ResidueField A) (ResidueField A')) = B := by
      ext z; simp only [B', comap_comap]
      rw [show (algebraMap (ResidueField A') (ResidueField M)).comp
        (algebraMap (ResidueField A) (ResidueField A')) =
        ψ.toRingHom.comp (algebraMap (ResidueField A) ℓ) from
        RingHom.ext fun r ↦ (ψ.commutes r).symm, ← comap_comap, hB₁', hB₁]
    let C' : ValuationSubring K' := A'.comapResidue B'
    have hC'_eq : C'.comap (algebraMap K K') = A.comapResidue B := comap_comapResidue_eq hA' hB'
    have hM_C' : (M.comapResidue B₁').comap (algebraMap K' E) = C' := comap_comapResidue_eq hM rfl
    have hMC_inv : ∀ g : E ≃ₐ[K'] E,
        B₁'.comap (residueAutHomOfInv (A := A') hM_inv g).toRingHom = B₁' := fun g ↦ by
      have hMg_C' : ((M.comapResidue B₁').comap g.toRingHom).comap (algebraMap K' E) = C' := by
        rw [comap_comap, show g.toRingHom.comp (algebraMap K' E) = algebraMap K' E from
          RingHom.ext fun z ↦ g.commutes z]
        exact hM_C'
      have hCeq : (M.comapResidue B₁').comap g.toRingHom = M.comapResidue B₁' :=
        hM_uniq (A.comapResidue B) hC C' hC'_eq
          ((M.comapResidue B₁').comap g.toRingHom) (M.comapResidue B₁') hMg_C' hM_C'
      ext r; obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective (R := M) r
      have h1 := SetLike.ext_iff.mp hCeq w.1
      rw [mem_comap, mem_comapResidue_iff, mem_comapResidue_iff] at h1; rw [mem_comap]
      change (residueAutHomOfInv (A := A') hM_inv g) (residue M w) ∈ B₁' ↔ residue M w ∈ B₁'
      rw [residueAutHomOfInv_apply_residue (A := A') hM_inv g w]
      exact ⟨fun h ↦ (h1.mp ⟨(SetLike.ext_iff.mp (hM_inv g) w.1).mpr w.2, h⟩).2,
        fun h ↦ (h1.mpr ⟨w.2, h⟩).2⟩
    obtain ⟨g, hgbar_ne1, _, hdimRM⟩ := exists_aut_residueAutHomOfInv_ne_one_of_kummer hp hζ hζ_res
      (by rw [hy_res]; exact mul_ne_zero (pow_ne_zero _ ha₀0) (pow_ne_zero _ hd0)) hy_no hM hM_inv
    exact eq_of_residue_galois_aut_inv hp hdim_res hfin_lt hdimRM ψ
      (residueAutHomOfInv (A := A') hM_inv g) hgbar_ne1 hB₁ hB₂ hB₁' (hMC_inv g)

/-- If `A` and `B` are `p`-Henselian valuation subrings of `K` and the residue field of `A ⊔ B`
admits a Galois extension of degree `p`, then `A ≤ B` or `B ≤ A`. -/
theorem comparable_of_isPHenselian_of_hasDegreePGaloisExt_residueField {K : Type u} [Field K]
    {p : ℕ} (hp : p.Prime) {A B : ValuationSubring K} (hA : A.IsPHenselian p)
      (hB : B.IsPHenselian p)
    (hext : HasDegreePGaloisExt (ResidueField (A ⊔ B : ValuationSubring K)) p) : A ≤ B ∨ B ≤ A := by
  let U := A ⊔ B; let A0 := U.mapResidue A le_sup_left; let B0 := U.mapResidue B le_sup_right
  have hA0 := ((isPHenselian_comapResidue_iff U A0 hp).mp (by rwa [U.comapResidue_mapResidue])).2
  have hB0 := ((isPHenselian_comapResidue_iff U B0 hp).mp (by rwa [U.comapResidue_mapResidue])).2
  have hsup : A0 ⊔ B0 = ⊤ := by
    have hUeq : U.comapResidue (A0 ⊔ B0) = U := le_antisymm (U.comapResidue_le _) (sup_le
      (fun x hx ↦ let h := (mem_comapResidue_iff U).mp (by rwa [U.comapResidue_mapResidue]);
        (mem_comapResidue_iff U).mpr ⟨h.1, (le_sup_left : A0 ≤ A0 ⊔ B0) h.2⟩)
      (fun x hx ↦ let h := (mem_comapResidue_iff U).mp (by rwa [U.comapResidue_mapResidue]);
        (mem_comapResidue_iff U).mpr ⟨h.1, (le_sup_right : B0 ≤ A0 ⊔ B0) h.2⟩))
    exact top_unique fun r _ ↦ by
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := U) r
      exact ((mem_comapResidue_iff U).mp (hUeq.symm ▸ x.2)).2
  rcases eq_top_or_eq_top_of_isPHenselian_sup_eq_top hp hA0 hB0 hsup hext with h1 | h2
  · right; exact (by rw [← U.comapResidue_mapResidue A le_sup_left,
      show U.mapResidue A le_sup_left = ⊤ from h1, comapResidue_top] : A = U) ▸ le_sup_right
  · left; exact (by rw [← U.comapResidue_mapResidue B le_sup_right,
      show U.mapResidue B le_sup_right = ⊤ from h2, comapResidue_top] : B = U) ▸ le_sup_left


private def chainUnion {K : Type u} [Field K] {c : Set (ValuationSubring K)}
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) : ValuationSubring K where
  carrier := ⋃ V ∈ c, (V : Set K)
  zero_mem' := by obtain ⟨V, hV⟩ := hne; exact Set.mem_biUnion hV V.zero_mem
  one_mem' := by obtain ⟨V, hV⟩ := hne; exact Set.mem_biUnion hV V.one_mem
  neg_mem' := fun {x} hx ↦ by
    obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_biUnion hV (V.toSubring.neg_mem hxV)
  add_mem' := fun {x y} hx hy ↦ by
    obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp hx; obtain ⟨W, hW, hyW⟩ := Set.mem_iUnion₂.mp hy
    rcases hc.total hV hW with hVW | hWV
    · exact Set.mem_biUnion hW (W.toSubring.add_mem (hVW hxV) hyW)
    · exact Set.mem_biUnion hV (V.toSubring.add_mem hxV (hWV hyW))
  mul_mem' := fun {x y} hx hy ↦ by
    obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp hx; obtain ⟨W, hW, hyW⟩ := Set.mem_iUnion₂.mp hy
    rcases hc.total hV hW with hVW | hWV
    · exact Set.mem_biUnion hW (W.toSubring.mul_mem (hVW hxV) hyW)
    · exact Set.mem_biUnion hV (V.toSubring.mul_mem hxV (hWV hyW))
  mem_or_inv_mem' := fun x ↦ by
    obtain ⟨V, hV⟩ := hne
    exact (V.mem_or_inv_mem x).imp (Set.mem_biUnion hV) (Set.mem_biUnion hV)

private theorem le_chainUnion {K : Type u} [Field K] {c : Set (ValuationSubring K)}
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) {V : ValuationSubring K} (hV : V ∈ c) :
    V ≤ chainUnion hc hne := fun _ hx ↦ Set.mem_biUnion hV hx

private theorem not_hasDegreePGaloisExt_chainUnion {K : Type u} [Field K] {p : ℕ} (hp : p.Prime)
    {c : Set (ValuationSubring K)} (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (hmem : ∀ V ∈ c, V.IsPHenselian p ∧ ¬ HasDegreePGaloisExt (ResidueField V) p) :
    ¬ HasDegreePGaloisExt (ResidueField (chainUnion hc hne)) p := by
  classical
  let U := chainUnion hc hne
  rintro ⟨ℓ, _, _, _, _, hdim⟩
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element (ResidueField U) ℓ
  have hθ_int : IsIntegral (ResidueField U) θ := Algebra.IsIntegral.isIntegral θ
  let f : (ResidueField U)[X] := minpoly (ResidueField U) θ
  have hf_mon : f.Monic := minpoly.monic hθ_int
  obtain ⟨u, v, huv⟩ : IsCoprime f (Polynomial.derivative f) :=
    Algebra.IsSeparable.isSeparable (ResidueField U) θ
  have hmap_mono : ∀ {V₁ V₂ : ValuationSubring K} (h₁ : V₁ ≤ U) (h₂ : V₂ ≤ U),
      V₁ ≤ V₂ → U.mapResidue V₁ h₁ ≤ U.mapResidue V₂ h₂ := fun {V₁ V₂} h₁ h₂ h12 r hr ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := U) r
    have hx1 : x.1 ∈ V₁ := by
      rw [← U.comapResidue_mapResidue V₁ h₁]; exact (mem_comapResidue_iff U).mpr ⟨x.2, hr⟩
    exact ((mem_comapResidue_iff U).mp
      (by rw [U.comapResidue_mapResidue V₂ h₂]; exact h12 hx1)).2
  have hfin_cov : ∀ S : Finset (ResidueField U),
      ∃ (V : ValuationSubring K) (hV : V ∈ c),
        ∀ r ∈ S, r ∈ U.mapResidue V (le_chainUnion hc hne hV) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => obtain ⟨V, hV⟩ := hne; exact ⟨V, hV, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | insert a s _ ih =>
      obtain ⟨V₁, hV₁, hs⟩ := ih; obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (R := U) a
      obtain ⟨V₂, hV₂, hxV₂⟩ := Set.mem_iUnion₂.mp x.2
      have haV₂ : a ∈ U.mapResidue V₂ (le_chainUnion hc hne hV₂) := by
        rw [← hx]; exact ((mem_comapResidue_iff U).mp
          (by rwa [U.comapResidue_mapResidue V₂ (le_chainUnion hc hne hV₂)])).2
      rcases hc.total hV₁ hV₂ with h12 | h21
      · exact ⟨V₂, hV₂, fun r hr ↦ (Finset.mem_insert.mp hr).elim (· ▸ haV₂)
          (fun hrs ↦ hmap_mono _ _ h12 (hs r hrs))⟩
      · exact ⟨V₁, hV₁, fun r hr ↦ (Finset.mem_insert.mp hr).elim
          (fun h ↦ h ▸ hmap_mono _ _ h21 haV₂) (hs r)⟩
  let S : Finset (ResidueField U) := (Finset.range (f.natDegree + 1)).image f.coeff ∪
    (Finset.range (u.natDegree + 1)).image u.coeff ∪ (Finset.range (v.natDegree + 1)).image v.coeff
  obtain ⟨V, hV, hSV⟩ := hfin_cov S
  let V0 : ValuationSubring (ResidueField U) := U.mapResidue V (le_chainUnion hc hne hV)
  have hV0_p : V0.IsPHenselian p := ((isPHenselian_comapResidue_iff U V0 hp).mp
    (by rw [U.comapResidue_mapResidue V (le_chainUnion hc hne hV)]; exact (hmem V hV).1)).2
  have hlift : ∀ g : (ResidueField U)[X], (Finset.range (g.natDegree + 1)).image g.coeff ⊆ S →
      ∃ g₀ : V0[X], g₀.map V0.subtype = g := fun g hg ↦ by
    have hmemg : ∀ i, g.coeff i ∈ V0 := fun i ↦ if hi : i ≤ g.natDegree then
      hSV _ (hg (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩))
      else by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]; exact V0.zero_mem
    refine ⟨∑ i ∈ Finset.range (g.natDegree + 1), Polynomial.monomial i ⟨g.coeff i, hmemg i⟩, ?_⟩
    ext i
    simp only [Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range,
      Nat.lt_succ_iff]
    split_ifs with h
    · rfl
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp h)).symm
  obtain ⟨f₀, hf₀⟩ := hlift f (Finset.subset_union_left.trans Finset.subset_union_left)
  obtain ⟨u₀, hu₀⟩ := hlift u (Finset.subset_union_right.trans Finset.subset_union_left)
  obtain ⟨v₀, hv₀⟩ := hlift v Finset.subset_union_right
  have hf₀_mon : f₀.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]; apply Subtype.ext
    have hdeg : f₀.natDegree = f.natDegree := by
      rw [← hf₀, Polynomial.natDegree_map_eq_of_injective Subtype.val_injective]
    simpa [hdeg, Polynomial.coeff_map, hf_mon.coeff_natDegree] using
      congrArg (fun q : (ResidueField U)[X] ↦ q.coeff f.natDegree) hf₀
  have huv₀ : u₀ * f₀ + v₀ * Polynomial.derivative f₀ = 1 :=
    Polynomial.map_injective V0.subtype Subtype.val_injective (by
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
        hf₀, hu₀, hv₀, Polynomial.map_one]; exact huv)
  obtain ⟨W, hW⟩ := V0.exists_comap_eq (L := ℓ)
  have _ : V0.valuation.HasExtension W.valuation := hasExtension_of_comap_eq hW
  have hW_inv : ∀ σ : ℓ ≃ₐ[ResidueField U] ℓ, W.comap σ.toRingHom = W := fun σ ↦
    hV0_p ℓ hdim (W.comap σ.toRingHom) W (by ext z; simp [mem_comap, σ.commutes, ← hW]) hW
  have _ : Nontrivial (ℓ ≃ₐ[ResidueField U] ℓ) := Finite.one_lt_card_iff_nontrivial.mp
    (((IsGalois.card_aut_eq_finrank (ResidueField U) ℓ).trans hdim).symm ▸ hp.one_lt)
  obtain ⟨σ₀, hσ₀_ne1⟩ := exists_ne (1 : ℓ ≃ₐ[ResidueField U] ℓ)
  have hσ₀_θ : σ₀ θ ≠ θ := fun hfix ↦ hσ₀_ne1 (AlgEquiv.ext fun x ↦ by
    have hx : x ∈ (ResidueField U)⟮θ⟯ := hθ ▸ IntermediateField.mem_top
    let fixF : IntermediateField (ResidueField U) ℓ :=
      { carrier := {y : ℓ | σ₀ y = y}
        mul_mem' := fun {a b} ha hb ↦ by change σ₀ (a * b) = a * b; rw [map_mul, ha, hb]
        one_mem' := map_one σ₀
        add_mem' := fun {a b} ha hb ↦ by change σ₀ (a + b) = a + b; rw [map_add, ha, hb]
        zero_mem' := map_zero σ₀
        algebraMap_mem' := fun r ↦ σ₀.commutes r
        inv_mem' := fun {a} ha ↦ by change σ₀ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
    have hle : (ResidueField U)⟮θ⟯ ≤ fixF := IntermediateField.adjoin_simple_le_iff.mpr hfix
    exact hle hx)
  have hθW : θ ∈ W := mem_of_monic_eval_eq_zero (hf₀_mon.map (algebraMap V0 W)) (by
    rw [Polynomial.map_map, show W.subtype.comp (algebraMap V0 W) =
      (algebraMap (ResidueField U) ℓ).comp V0.subtype from rfl, ← Polynomial.map_map, hf₀,
      Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval _ θ)
  have hσθW : σ₀ θ ∈ W := (SetLike.ext_iff.mp (hW_inv σ₀) θ).mpr hθW
  have hres_ne : residueAutHomOfInv (A := V0) hW_inv σ₀ ≠ 1 := fun h1 ↦ by
    have heq_res : residue W ⟨σ₀ θ, hσθW⟩ = residue W ⟨θ, hθW⟩ := by
      have h2 := congrArg (fun e : ResidueField W ≃ₐ[ResidueField V0] ResidueField W ↦
        e (residue W ⟨θ, hθW⟩)) h1
      rwa [residueAutHomOfInv_apply_residue (A := V0) hW_inv σ₀ ⟨θ, hθW⟩, AlgEquiv.one_apply] at h2
    let F : W[X] := f₀.map (algebraMap V0 W)
    have hF_eval : ∀ t : W, Polynomial.eval (t : ℓ) (f.map (algebraMap (ResidueField U) ℓ)) = 0 →
        Polynomial.eval t F = 0 := fun t ht ↦ Subtype.ext (by
      have hmap : F.map W.subtype = f.map (algebraMap (ResidueField U) ℓ) := by
        rw [Polynomial.map_map, show W.subtype.comp (algebraMap V0 W) =
          (algebraMap (ResidueField U) ℓ).comp V0.subtype from rfl, ← Polynomial.map_map, hf₀]
      change W.subtype (Polynomial.eval t F) = 0; rw [← Polynomial.eval_map_apply, hmap]; exact ht)
    have hrt1 : Polynomial.eval ⟨θ, hθW⟩ F = 0 :=
      hF_eval _ (by rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact minpoly.aeval _ θ)
    have hrt2 : Polynomial.eval ⟨σ₀ θ, hσθW⟩ F = 0 := hF_eval _ (by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
        minpoly.aeval, map_zero])
    obtain ⟨g₁, hg₁⟩ := Polynomial.dvd_iff_isRoot.mpr hrt1
    obtain ⟨g₂, hg₂⟩ := Polynomial.dvd_iff_isRoot.mpr (show Polynomial.eval ⟨σ₀ θ, hσθW⟩ g₁ = 0 by
      have h2 := congrArg (Polynomial.eval ⟨σ₀ θ, hσθW⟩) hg₁
      rw [hrt2, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left (sub_ne_zero.mpr fun h ↦
        hσ₀_θ (congrArg Subtype.val h)))
    have hUVF : u₀.map (algebraMap V0 W) * F +
        v₀.map (algebraMap V0 W) * Polynomial.derivative F = 1 := by
      have h := congrArg (Polynomial.map (algebraMap V0 W)) huv₀
      simpa [F, ← Polynomial.derivative_map] using h
    set r : ResidueField W := residue W ⟨θ, hθW⟩
    have hF0_fac : F.map (residue W) = (X - C r) * (X - C r) * g₂.map (residue W) := by
      rw [hg₁, hg₂, mul_assoc]; simp [heq_res, r]
    have h1 := congrArg (fun q : W[X] ↦ Polynomial.eval r (q.map (residue W))) hUVF
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
      ← Polynomial.derivative_map, hF0_fac] at h1
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, mul_zero, zero_mul, add_zero] at h1
    exact zero_ne_one h1
  have ⟨hfinW, hdimW, hgalW⟩ :=
    isGalois_residueField_of_residueAutHomOfInv_ne_one hp hdim hW_inv hres_ne
  let eV : ResidueField V0 ≃+* ResidueField V := (U.residueFieldComapResidueEquiv V0).symm.trans
    (ResidueField.mapEquiv (RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
      (U.comapResidue_mapResidue V (le_chainUnion hc hne hV)))))
  exact (hmem V hV).2 (hasDegreePGaloisExt_of_ringEquiv eV
    ⟨ResidueField W, inferInstance, inferInstance, hfinW, hgalW, hdimW⟩)

/-- The trivial valuation subring `⊤` of any field `K` is `p`-Henselian for every `p`. -/
theorem isPHenselian_top {K : Type u} [Field K] (p : ℕ) :
    (⊤ : ValuationSubring K).IsPHenselian p := by
  intro L _ _ _ _ _ B₁ B₂ hB₁ hB₂
  have htop : ∀ B : ValuationSubring L, B.comap (algebraMap K L) = ⊤ → B = ⊤ := fun B hB ↦
    top_unique fun x _ ↦ by
      let toTop : K →+* (⊤ : ValuationSubring K) :=
        { toFun := fun k ↦ ⟨k, trivial⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
          map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
      have _ : (⊤ : ValuationSubring K).valuation.HasExtension B.valuation :=
        hasExtension_of_comap_eq hB
      refine mem_of_monic_eval_eq_zero
        (((minpoly.monic (Algebra.IsIntegral.isIntegral x)).map toTop).map
          (algebraMap (⊤ : ValuationSubring K) B)) ?_
      rw [Polynomial.map_map, Polynomial.map_map,
        show (B.subtype.comp (algebraMap (⊤ : ValuationSubring K) B)).comp toTop = algebraMap K L
          from rfl, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact minpoly.aeval K x
  exact (htop B₁ hB₁).trans (htop B₂ hB₂).symm

/-- Every field `K` admits a canonical `p`-Henselian valuation subring for every prime `p`. -/
theorem exists_isCanonicalPHenselian {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] :
    ∃ A : ValuationSubring K, A.IsCanonicalPHenselian p := by
  have hp : p.Prime := Fact.out
  by_cases hK : HasDegreePGaloisExt K p
  · let H₂ : Set (ValuationSubring K) :=
      {V | V.IsPHenselian p ∧ ¬ HasDegreePGaloisExt (ResidueField V) p}
    by_cases hH₂ : H₂.Nonempty
    · obtain ⟨V₀, hV₀⟩ := hH₂
      obtain ⟨A, _, hA_mem, hA_max⟩ := zorn_le_nonempty₀ H₂ (fun c hc_sub hc y hy ↦
        ⟨chainUnion hc ⟨y, hy⟩,
          ⟨isPHenselian_of_le_of_isPHenselian (le_chainUnion hc ⟨y, hy⟩ hy) (hc_sub hy).1,
            not_hasDegreePGaloisExt_chainUnion hp hc ⟨y, hy⟩ fun V hV ↦ hc_sub hV⟩,
          fun V hV ↦ le_chainUnion hc ⟨y, hy⟩ hV⟩) V₀ hV₀
      refine ⟨A, hA_mem.1, fun U hU ↦ ?_, fun _ _ hAtop ↦ hA_mem.2 ?_⟩
      · by_cases hsup : HasDegreePGaloisExt (ResidueField (A ⊔ U : ValuationSubring K)) p
        · exact comparable_of_isPHenselian_of_hasDegreePGaloisExt_residueField hp hA_mem.1 hU hsup
        · exact Or.inr (le_sup_right.trans (hA_max
            ⟨isPHenselian_of_le_of_isPHenselian le_sup_left hA_mem.1, hsup⟩ le_sup_left))
      · subst hAtop
        let eTop : K ≃+* (⊤ : ValuationSubring K) :=
          { toFun := fun x ↦ ⟨x, trivial⟩, invFun := Subtype.val, left_inv := fun _ ↦ rfl,
            right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
        exact hasDegreePGaloisExt_of_ringEquiv (RingEquiv.ofBijective
          ((residue (⊤ : ValuationSubring K)).comp eTop.toRingHom)
          ⟨RingHom.injective _, fun r ↦ by
            obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := (⊤ : ValuationSubring K)) r
            exact ⟨x.1, rfl⟩⟩) hK
    · by_cases hex : ∃ U : ValuationSubring K, U ≠ ⊤ ∧ U.IsPHenselian p
      · obtain ⟨A, hA_ne, hA_p⟩ := hex
        refine ⟨A, hA_p, fun U hU ↦ comparable_of_isPHenselian_of_hasDegreePGaloisExt_residueField
          hp hA_p hU (by by_contra hno; exact hH₂ ⟨A ⊔ U,
            isPHenselian_of_le_of_isPHenselian le_sup_left hA_p, hno⟩), fun _ _ ↦ hA_ne⟩
      · exact ⟨⊤, isPHenselian_top p, fun U _ ↦ Or.inr (ValuationSubring.le_top U),
          fun _ h ↦ absurd h hex⟩
  · exact ⟨⊤, isPHenselian_top p, fun U _ ↦ Or.inr (ValuationSubring.le_top U),
      fun h _ ↦ absurd h hK⟩

/-- When `K` has no Galois extension of degree `p`, the trivial valuation subring `⊤` is canonical
`p`-Henselian. -/
theorem isCanonicalPHenselian_top_of_not_hasDegreePGaloisExt {K : Type u} [Field K] {p : ℕ}
    (hK : ¬ HasDegreePGaloisExt K p) : (⊤ : ValuationSubring K).IsCanonicalPHenselian p :=
  ⟨isPHenselian_top p, fun U _ ↦ Or.inr (ValuationSubring.le_top U), fun h _ ↦ absurd h hK⟩

/-- The `p`-adic valuation subring of `ℚ_[p]` is `p`-Henselian (in fact, `q`-Henselian for every
`q`). -/
theorem isPHenselian_padic (p : ℕ) [Fact p.Prime] (q : ℕ) :
    (PerfectoidField.valuationSubring ℚ_[p]).IsPHenselian q := by
  have _ : HenselianLocalRing (PerfectoidField.valuationSubring ℚ_[p]) :=
    PerfectoidField.henselianLocalRing_valuationSubring ℚ_[p]
  exact isPHenselian_of_henselianLocalRing _ q

/-- Negative witness: the `5`-adic valuation subring of `ℚ` is not `2`-Henselian. -/
theorem not_isPHenselian_ratFiveValuationSubring_two :
    ¬ ratFiveValuationSubring.IsPHenselian 2 := by
  intro h2
  have _ : Fact (Irreducible (X ^ 2 - C (6 : ℚ))) := ⟨irreducible_X_sq_sub_six_rat⟩
  have hζ : IsPrimitiveRoot (-1 : ℚ) 2 := (IsPrimitiveRoot.iff_def (-1 : ℚ) 2).mpr
    ⟨by norm_num, fun l hl ↦ by
      by_contra hnd; have hodd : l % 2 = 1 := by omega
      have hneg : (-1 : ℚ) ^ l = -1 := by
        rw [← Nat.div_add_mod l 2, hodd, pow_add, pow_mul]; norm_num
      linarith⟩
  have hno : ∀ z : ℚ, z ^ 2 ≠ 6 := fun z hz ↦ by
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (by simp [Polynomial.IsRoot, hz] :
      Polynomial.IsRoot (X ^ 2 - C (6 : ℚ)) z)
    have hq0 : q ≠ 0 := fun h0 ↦ irreducible_X_sq_sub_six_rat.ne_zero (by simp [hq, h0])
    have hdeg : q.natDegree = 1 := by
      have h1 := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_X_pow_sub_C,
        Polynomial.natDegree_mul (Polynomial.monic_X_sub_C z).ne_zero hq0,
        Polynomial.natDegree_X_sub_C] at h1; omega
    rcases irreducible_X_sq_sub_six_rat.isUnit_or_isUnit hq with hu | hu
    · exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by simp)
    · exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by omega)
  have ⟨_, hdim, _⟩ := isGalois_adjoinRoot_X_pow_sub_C Nat.prime_two hζ hno
  obtain ⟨B₁, B₂, hne, h₁, h₂⟩ := exists_ne_comap_eq_ratFiveValuationSubring
  exact hne (h2 (AdjoinRoot (X ^ 2 - C (6 : ℚ))) hdim B₁ B₂ h₁ h₂)

end CanonicalPHenselian

end PaperLib.ValuationSubring
