module

public import PaperLib.RingTheory.Henselian.Valuation
public import PaperLib.RingTheory.Valuation.Defectless
public import PaperLib.RingTheory.Valuation.TameField
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.NumberTheory.Wilson
import PaperLib.FieldTheory.Galois.ArtinSchreier
import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.PHenselianCriteria
import PaperLib.RingTheory.Valuation.GaloisDefect
import PaperLib.RingTheory.Valuation.PrimeLocalization
import PaperLib.RingTheory.Valuation.Ramification.Basic
import PaperLib.RingTheory.Valuation.Ramification.Ostrowski

/-!
# Kuhlmann–Rzepka Independent Defect Criterion in Rank One

This module formalizes Kuhlmann–Rzepka Theorem 1.10 in rank one under standard Lean axioms: over a
rank-one Henselian valued field `(K, A)`, every degree-`p` Galois defect extension `L / K` has
independent defect, both in equal characteristic `p` (when `K` is perfect) and in mixed
characteristic `(0, p)` (when `K` contains a primitive `p`-th root of unity and `A / (ϖ)` is
semi-perfect for some nonzero `ϖ ∈ 𝔪_A`).

## Main results

* `PaperLib.ValuationSubring.isIndependentDefect_of_henselianDefect_eq_prime_charP`: equal
  characteristic `p` rank-one Kuhlmann–Rzepka criterion for independent defect.
* `PaperLib.ValuationSubring.isIndependentDefect_of_henselianDefect_eq_prime_charZero`: mixed
  characteristic `(0, p)` rank-one Kuhlmann–Rzepka criterion for independent defect.

## References

* F.-V. Kuhlmann and A. Rzepka, *The valuation theory of deeply ramified fields and its connection
  with defect extensions*, Trans. Amer. Math. Soc. **376** (2023), no. 4, 2693–2738, Theorem 1.10,
  DOI `10.1090/tran/8763`.
-/

public section

universe u

open ValuationSubring

namespace PaperLib.ValuationSubring

open Polynomial IsLocalRing

section RankOneIndependentDefect

private lemma ramificationIdeal_le_maximalIdeal_of_immediate {K L : Type u} [_root_.Field K]
    [_root_.Field L] [Algebra K L] [FiniteDimensional K L] (A : ValuationSubring K)
    [HenselianLocalRing A]
    (he1 : extRamificationIndex (A.comap_algebraicExtension (L := L)) = 1)
    (hf1 : inertiaDegree (A.comap_algebraicExtension (L := L)) = 1) :
    A.ramificationIdeal (A.algebraicExtension L) ≤ maximalIdeal (A.algebraicExtension L) := by
  let B := A.algebraicExtension L
  let hAB := A.comap_algebraicExtension (L := L)
  rw [ramificationIdeal_def, Ideal.span_le]
  rintro b ⟨σ, a, ha0, hbeq⟩
  have hBσ : B.comap σ.toRingHom = B :=
    A.eq_of_comap_eq (by
      ext k; rw [mem_comap, mem_comap]
      change σ (algebraMap K L k) ∈ B ↔ k ∈ A
      rw [σ.commutes, ← mem_comap (f := algebraMap K L), hAB]) hAB
  have hval_σ : ∀ z : L, B.valuation (σ z) = B.valuation z :=
    valuation_algEquiv_eq_of_comap_eq hBσ
  have heA : A.ramificationIndex B = 1 := by
    rw [← extRamificationIndex_eq_ramificationIndex hAB]; exact he1
  have hsub_top : B.valueGroupSubgroup K = ⊤ := (A.ramificationIndex_eq_one_iff B).mp heA
  have hmem_vg : Units.mk0 (B.valuation a) (B.valuation.ne_zero_iff.mpr ha0) ∈
      B.valueGroupSubgroup K := hsub_top ▸ Subgroup.mem_top _
  obtain ⟨k, hk0, hkv⟩ := (B.mem_valueGroupSubgroup_iff).mp hmem_vg
  have hkv' : B.valuation (algebraMap K L k) = B.valuation a := hkv
  let uL : L := a / algebraMap K L k
  have hu_val : B.valuation uL = 1 := by
    rw [map_div₀, hkv', div_self (B.valuation.ne_zero_iff.mpr ha0)]
  let u : B := ⟨uL, (B.valuation_le_one_iff _).mp hu_val.le⟩
  have hsurj : Function.Surjective (residueFieldMap hAB) :=
    (inertiaDegree_eq_one_iff_surjective hAB).mp hf1
  obtain ⟨r, hr⟩ := hsurj (residue B u)
  obtain ⟨c, rfl⟩ := residue_surjective r
  have huc_lt : B.valuation (uL - algebraMap K L (c : K)) < 1 := by
    have hres0 : residue B (u - restrictAlgebraMap hAB c) = 0 := by
      rw [map_sub, ← residueFieldMap_residue hAB c, hr, sub_self]
    exact (B.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp hres0)
  have hσu_sub : σ uL - uL = σ (uL - algebraMap K L (c : K)) - (uL - algebraMap K L (c : K)) := by
    rw [map_sub, σ.commutes]; ring
  have hσu_lt : B.valuation (σ uL - uL) < 1 := by
    rw [hσu_sub]
    exact lt_of_le_of_lt (B.valuation.map_sub _ _)
      (max_lt (by rw [hval_σ]; exact huc_lt) huc_lt)
  have hbeq' : (b : L) = (σ uL - uL) / uL := by
    rw [hbeq]
    have hka : algebraMap K L k ≠ 0 := (_root_.map_ne_zero (algebraMap K L)).mpr hk0
    have hσu : σ uL = σ a / algebraMap K L k := by rw [map_div₀, σ.commutes]
    rw [hσu]
    dsimp [uL]
    field_simp [ha0, hka]
  exact (B.valuation_lt_one_iff b).mpr (by rw [hbeq', map_div₀, hu_val, div_one]; exact hσu_lt)

private lemma maximalIdeal_idempotent_of_isNonDiscrete {L : Type u} [_root_.Field L]
    (B : ValuationSubring L) (hnd : B.IsNonDiscrete) :
    maximalIdeal B * maximalIdeal B = maximalIdeal B := by
  refine le_antisymm Ideal.mul_le_right fun b hb ↦ ?_
  by_cases hb0 : b = 0
  · rw [hb0]; exact Ideal.zero_mem _
  · have hbL : (b : L) ≠ 0 := fun h ↦ hb0 (Subtype.ext h)
    have hblt : B.valuation (b : L) < 1 := (B.valuation_lt_one_iff b).mp hb
    let gb : B.ValueGroupˣ := Units.mk0 (B.valuation (b : L)) (B.valuation.ne_zero_iff.mpr hbL)
    have hgb_lt : gb < 1 := Units.val_lt_val.mp (by simpa [gb] using hblt)
    obtain ⟨h, hgb_lt', hh_lt⟩ := hnd.exists_between hgb_lt
    obtain ⟨xL, hxL⟩ := B.valuation_surjective (h : B.ValueGroup)
    have hx_lt : B.valuation xL < 1 := by rw [hxL]; exact Units.val_lt_val.mpr hh_lt
    have hx0 : xL ≠ 0 := by intro h0; rw [h0, map_zero] at hxL; exact h.ne_zero hxL.symm
    let x : B := ⟨xL, (B.valuation_le_one_iff _).mp hx_lt.le⟩
    have hy_lt : B.valuation ((b : L) / xL) < 1 := by
      rw [map_div₀, hxL]
      exact (div_lt_one₀ (zero_lt_iff.mpr h.ne_zero)).mpr (Units.val_lt_val.mpr hgb_lt')
    let y : B := ⟨(b : L) / xL, (B.valuation_le_one_iff _).mp hy_lt.le⟩
    have hxy : b = x * y := Subtype.ext <| by
      change (b : L) = xL * ((b : L) / xL); rw [mul_div_cancel₀ _ hx0]
    rw [hxy]
    exact Ideal.mul_mem_mul ((B.valuation_lt_one_iff x).mpr hx_lt)
      ((B.valuation_lt_one_iff y).mpr hy_lt)

private lemma maximalIdeal_ne_bot_of_ne_top {L : Type u} [_root_.Field L]
    (B : ValuationSubring L) (hne : B ≠ ⊤) : maximalIdeal B ≠ ⊥ := by
  have hnot : ¬ ∀ x : L, x ∈ B := fun hall ↦ hne (le_antisymm le_top fun x _ ↦ hall x)
  push Not at hnot
  obtain ⟨x, hx⟩ := hnot
  have hx0 : x ≠ 0 := by rintro rfl; exact hx B.zero_mem
  have hgt : 1 < B.valuation x := not_le.mp ((B.valuation_le_one_iff x).not.mpr hx)
  have hinv_lt : B.valuation x⁻¹ < 1 := by
    rw [map_inv₀]; exact (inv_lt_one₀ (zero_lt_one.trans hgt)).mpr hgt
  let y : B := ⟨x⁻¹, (B.valuation_le_one_iff _).mp hinv_lt.le⟩
  intro hbot
  have hy0 : y = 0 := Ideal.mem_bot.mp (hbot ▸ (B.valuation_lt_one_iff y).mpr hinv_lt)
  exact inv_ne_zero hx0 (congrArg Subtype.val hy0)

private lemma isNonDiscrete_of_isPDivisible {K : Type*} [_root_.Field K] (A : ValuationSubring K)
    (hne : A ≠ ⊤) {p : ℕ} (hp : 1 < p) (hpdiv : A.IsPDivisibleValueGroup p) :
    A.IsNonDiscrete := by
  refine ⟨hne, fun g hg ↦ ?_⟩
  obtain ⟨h, hh⟩ := hpdiv g
  have hh1 : 1 < h := by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (by simpa [hh] using pow_le_pow_left' hle p) hg
  refine ⟨h, hh1, ?_⟩
  rw [← hh]
  calc h = h ^ 1 := (pow_one h).symm
    _ < h ^ p := pow_lt_pow_right' hh1 hp

private lemma isNonDiscrete_of_immediate {K L : Type*} [_root_.Field K] [_root_.Field L]
    [Algebra K L] (A : ValuationSubring K) (B : ValuationSubring L)
    [A.valuation.HasExtension B.valuation] (hnd : A.IsNonDiscrete)
    (he1 : A.ramificationIndex B = 1) : B.IsNonDiscrete := by
  have hstrict : StrictMono (ValueGroup.unitMap A B) := fun u v huv ↦ by
    change ((ValueGroup.unitMap A B u : B.ValueGroupˣ) : B.ValueGroup) <
      ((ValueGroup.unitMap A B v : B.ValueGroupˣ) : B.ValueGroup)
    rw [ValueGroup.coe_unitMap, ValueGroup.coe_unitMap]
    exact ValueGroup.map_strictMono A B huv
  have hBne : B ≠ ⊤ := fun htop ↦ hnd.1 <| by
    have hAB : B.comap (algebraMap K L) = A :=
      (A.mem_extensions_iff).mp ((A.hasExtension_valuation_iff B).mp inferInstance)
    rw [← hAB, htop]; ext k; simp
  refine ⟨hBne, fun g hg ↦ ?_⟩
  have hsub : B.valueGroupSubgroup K = ⊤ := (A.ramificationIndex_eq_one_iff B).mp he1
  rw [← ValueGroup.range_unitMap_eq_valueGroupSubgroup A B] at hsub
  obtain ⟨a, ha⟩ : g ∈ (ValueGroup.unitMap A B : A.ValueGroupˣ →* B.ValueGroupˣ).range :=
    hsub ▸ Subgroup.mem_top g
  have ha1 : 1 < a := hstrict.lt_iff_lt.mp (by rw [map_one]; exact ha.symm ▸ hg)
  obtain ⟨u, hu1, hua⟩ := hnd.2 a ha1
  exact ⟨ValueGroup.unitMap A B u,
    (map_one (ValueGroup.unitMap A B)).symm ▸ hstrict hu1, ha ▸ hstrict hua⟩

/-- **Kuhlmann–Rzepka Theorem 1.10 (equal characteristic `p`, rank one).**
Every degree-`p` Galois defect extension of a rank-one Henselian perfect valued field of
characteristic `p` has independent defect. -/
theorem isIndependentDefect_of_henselianDefect_eq_prime_charP {p : ℕ} [Fact p.Prime]
    {K L : Type u} [_root_.Field K] [_root_.Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (A : ValuationSubring K) [CharP K p] [PerfectField K] [HenselianLocalRing A]
    (hRank : A.HasRankOne) (hdim : Module.finrank K L = p)
    (hdef : henselianDefect (A.comap_algebraicExtension (L := L)) = p) :
    A.IsIndependentDefect (A.algebraicExtension L)
      (A.comap_algebraicExtension (L := L)) p := by
  have hp : p.Prime := Fact.out
  let B := A.algebraicExtension L
  let hAB := A.comap_algebraicExtension (L := L)
  have _ : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
  have hmul := finrank_eq_henselianDefect_mul hAB
  rw [hdim, hdef] at hmul
  have he1 : extRamificationIndex hAB = 1 := by
    have hpos : 0 < inertiaDegree hAB := inertiaDegree_pos hAB
    have hepos : 0 < extRamificationIndex hAB := extRamificationIndex_pos hAB
    have hle1 : p * extRamificationIndex hAB ≤
        p * extRamificationIndex hAB * inertiaDegree hAB := Nat.le_mul_of_pos_right _ hpos
    nlinarith [hp.pos, hle1]
  have hf1 : inertiaDegree hAB = 1 := by
    rw [he1, mul_one] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_one, ← hmul])
  have hle : A.ramificationIdeal B ≤ maximalIdeal B :=
    ramificationIdeal_le_maximalIdeal_of_immediate A he1 hf1
  obtain ⟨d, hd_no, η, hη_eq, hη_top⟩ := exists_artinSchreier_of_prime_galois hp hdim
  have hτ_ex : ∃ τ : L ≃ₐ[K] L, τ η = η + 1 := by
    have _ : Nontrivial (L ≃ₐ[K] L) := Finite.one_lt_card_iff_nontrivial.mp
      (((IsGalois.card_aut_eq_finrank K L).trans hdim).symm ▸ hp.one_lt)
    obtain ⟨σ, hσ1⟩ := exists_ne (1 : L ≃ₐ[K] L)
    have hσ_sub : (σ η - η) ^ p - (σ η - η) = 0 := by
      rw [sub_pow_char]
      have h1 : (σ η) ^ p - σ η = algebraMap K L d := by
        rw [← map_pow, ← map_sub, hη_eq, σ.commutes]
      linear_combination h1 - hη_eq
    have hdiff_ne : σ η - η ≠ 0 := by
      intro h0
      have hfix : σ η = η := sub_eq_zero.mp h0
      apply hσ1
      ext x
      have hx : x ∈ IntermediateField.adjoin K ({η} : Set L) := hη_top ▸ IntermediateField.mem_top
      refine IntermediateField.adjoin_induction K (motive := fun y _ ↦ σ y = y)
        (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy, hfix])
        (fun k ↦ σ.commutes k)
        (fun y z _ _ hy hz ↦ by rw [map_add, hy, hz])
        (fun y _ hy ↦ by rw [map_inv₀, hy])
        (fun y z _ _ hy hz ↦ by rw [map_mul, hy, hz]) hx
    obtain ⟨c, hc⟩ := (Polynomial.aeval_artinSchreier_eq_zero_iff_exists_zmod p
      (by simp [Polynomial.aeval_artinSchreier, hp.ne_zero] :
        Polynomial.aeval (0 : L) (Polynomial.artinSchreier p (0 : L)) = 0)
      (σ η - η)).mp (by
        rw [Polynomial.aeval_artinSchreier_eq_zero_iff, map_zero]
        exact hσ_sub)
    let castL : ZMod p →+* L := ZMod.castHom (dvd_refl p) L
    have hc_val : σ η - η = castL c := by simpa [castL] using hc
    have hc0 : c ≠ 0 := fun h0 ↦ hdiff_ne (by rw [hc_val, h0, map_zero])
    let m : ℕ := (c⁻¹ : ZMod p).val
    refine ⟨σ ^ m, ?_⟩
    have hc_eq : σ η = η + castL c := eq_add_of_sub_eq' hc_val
    have hpow_σ : ∀ n : ℕ, (σ ^ n) η = η + (n : L) * castL c := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, map_mul, map_natCast,
          show σ (castL c) = castL c from RingHom.map_zmodCast (σ : L →+* L) c, hc_eq]
        push_cast; ring
    rw [hpow_σ m]
    have hm_cast : ((m : ℕ) : ZMod p) = c⁻¹ := ZMod.natCast_zmod_val c⁻¹
    have hmc : ((m : ℕ) : L) * castL c = 1 := by
      have hcast : ((m : ℕ) : L) = castL c⁻¹ := by
        rw [← hm_cast, map_natCast]
      rw [hcast, ← map_mul castL, inv_mul_cancel₀ hc0, map_one]
    rw [hmc]
  obtain ⟨τ, hτ⟩ := hτ_ex
  have hgt_one : ∀ k : K, 1 < B.valuation (η - algebraMap K L k) := fun k ↦ by
    by_contra hle; push Not at hle
    have hmem : η - algebraMap K L k ∈ B := (B.valuation_le_one_iff _).mp hle
    have hsurj : Function.Surjective (residueFieldMap hAB) :=
      (inertiaDegree_eq_one_iff_surjective hAB).mp hf1
    obtain ⟨r, hr⟩ := hsurj (residue B ⟨η - algebraMap K L k, hmem⟩)
    obtain ⟨k₁, rfl⟩ := residue_surjective r
    let zB : B := ⟨η - algebraMap K L k, hmem⟩ - restrictAlgebraMap hAB k₁
    have hzB_max : zB ∈ maximalIdeal B :=
      (residue_eq_zero_iff zB).mp (by
        rw [map_sub, ← residueFieldMap_residue hAB k₁, hr, sub_self])
    have hzL : (zB : L) = η - algebraMap K L (k + (k₁ : K)) := by
      change (η - algebraMap K L k) - algebraMap K L (k₁ : K) = _
      rw [map_add]; ring
    have hAS_z : (zB : L) ^ p - (zB : L) =
        algebraMap K L (d - ((k + (k₁ : K)) ^ p - (k + (k₁ : K)))) := by
      rw [hzL, sub_pow_char, map_sub, map_sub, map_pow]
      linear_combination hη_eq
    have hzpow_max : zB ^ p - zB ∈ maximalIdeal B :=
      Ideal.sub_mem _ (Ideal.pow_mem_of_mem _ hzB_max p hp.pos) hzB_max
    have hmA : d - ((k + (k₁ : K)) ^ p - (k + (k₁ : K))) ∈ A := by
      have hmemB : algebraMap K L (d - ((k + (k₁ : K)) ^ p - (k + (k₁ : K)))) ∈ B :=
        hAS_z ▸ (zB ^ p - zB).2
      exact (SetLike.ext_iff.mp hAB _).mp hmemB
    have hm_max : (⟨d - ((k + (k₁ : K)) ^ p - (k + (k₁ : K))), hmA⟩ : A) ∈ maximalIdeal A := by
      apply (A.valuation_lt_one_iff _).mpr
      have hlt : B.valuation ((zB ^ p - zB : B) : L) < 1 := (B.valuation_lt_one_iff _).mp hzpow_max
      have hlt' : B.valuation (algebraMap K L (d - ((k + (k₁ : K)) ^ p - (k + (k₁ : K))))) < 1 := by
        simpa [hAS_z] using hlt
      exact (ValueGroup.map_strictMono A B).lt_iff_lt.mp
        (by rw [ValueGroup.map_valuation, map_one]; exact hlt')
    obtain ⟨x, hx⟩ := maximalIdeal_subset_artinSchreier_of_isPHenselian hp
      (isPHenselian_of_henselianLocalRing A p) hm_max
    have hxK : (x : K) ^ p - (x : K) = d - ((k + (k₁ : K)) ^ p - (k + (k₁ : K))) :=
      congrArg Subtype.val hx
    exact hd_no ((x : K) + (k + (k₁ : K))) (by rw [add_pow_char]; linear_combination hxK)
  let frobInv : K → K := (frobeniusEquiv K p).symm
  have hfrobInv_pow : ∀ x : K, (frobInv x) ^ p = x := fun x ↦ by
    simp [frobInv]
  let seqK : ℕ → K := Nat.rec 0 fun _ kn ↦ kn + frobInv (d - (kn ^ p - kn))
  let seqD : ℕ → K := fun n ↦ d - (seqK n ^ p - seqK n)
  let seqE : ℕ → L := fun n ↦ η - algebraMap K L (seqK n)
  have hseqD_pow : ∀ n : ℕ, (seqD (n + 1)) ^ p = seqD n := fun n ↦ by
    have hstep : seqD (n + 1) = frobInv (seqD n) := by
      dsimp only [seqD, seqK]; rw [add_pow_char, hfrobInv_pow]; ring
    rw [hstep, hfrobInv_pow]
  have hseqE_AS : ∀ n : ℕ, (seqE n) ^ p - seqE n = algebraMap K L (seqD n) := fun n ↦ by
    dsimp only [seqE, seqD]; rw [sub_pow_char, map_sub, map_sub, map_pow]
    linear_combination hη_eq
  have hseqE_gt : ∀ n : ℕ, 1 < B.valuation (seqE n) := fun n ↦ hgt_one (seqK n)
  have hseqE_ne : ∀ n : ℕ, seqE n ≠ 0 := fun n h0 ↦ by
    have h := hseqE_gt n; rw [h0, map_zero] at h; exact not_lt_of_ge zero_le_one h
  have hseqD_val : ∀ n : ℕ, B.valuation (algebraMap K L (seqD n)) = (B.valuation (seqE n)) ^ p :=
    fun n ↦ by
      rw [← hseqE_AS n, ← map_pow]
      have hlt : B.valuation (seqE n) < B.valuation ((seqE n) ^ p) := by
        rw [map_pow]
        calc B.valuation (seqE n) = (B.valuation (seqE n)) ^ 1 := (pow_one _).symm
          _ < (B.valuation (seqE n)) ^ p := pow_lt_pow_right₀ (hseqE_gt n) hp.one_lt
      rw [B.valuation.map_sub_eq_of_lt_left hlt, map_pow]
  have hseqE_pow_step : ∀ n : ℕ, (B.valuation (seqE (n + 1))) ^ p = B.valuation (seqE n) :=
    fun n ↦ by
      have h1 : ((B.valuation (seqE (n + 1))) ^ p) ^ p = (B.valuation (seqE n)) ^ p := by
        rw [← hseqD_val (n + 1), ← map_pow, ← map_pow, hseqD_pow n, hseqD_val n]
      exact (pow_left_inj₀ zero_le zero_le hp.ne_zero).mp h1
  have hseqE_pow : ∀ n : ℕ, (B.valuation (seqE n)) ^ (p ^ n) = B.valuation η := by
    intro n; induction n with
    | zero => simp [seqE, seqK]
    | succ n ih => rw [pow_succ', pow_mul, hseqE_pow_step n, ih]
  have hinv_mem : ∀ n : ℕ, (seqE n)⁻¹ ∈ B := fun n ↦
    (B.valuation_le_one_iff _).mp <| by
      rw [map_inv₀]
      exact (inv_le_one₀ (zero_lt_one.trans (hseqE_gt n))).mpr (hseqE_gt n).le
  have hmem_ram : ∀ n : ℕ, (⟨(seqE n)⁻¹, hinv_mem n⟩ : B) ∈ A.ramificationIdeal B := fun n ↦ by
    rw [ramificationIdeal_def]
    refine Ideal.subset_span ⟨τ, seqE n, hseqE_ne n, ?_⟩
    change (seqE n)⁻¹ = τ (seqE n) / seqE n - 1
    have hτe : τ (seqE n) = seqE n + 1 := by
      dsimp only [seqE]; rw [map_sub, hτ, τ.commutes]; ring
    rw [hτe, add_div, div_self (hseqE_ne n), one_div, add_sub_cancel_left]
  have hge : maximalIdeal B ≤ A.ramificationIdeal B := fun b hb ↦ by
    by_cases hb0 : b = 0
    · rw [hb0]; exact Ideal.zero_mem _
    · have hbL : (b : L) ≠ 0 := fun h ↦ hb0 (Subtype.ext h)
      have hblt : B.valuation (b : L) < 1 := (B.valuation_lt_one_iff b).mp hb
      have hBarch : MulArchimedean B.ValueGroupˣ :=
        ((hasRankOne_iff_ne_top_and_mulArchimedean B).mp
          (hasRankOne_algebraicExtension A hRank)).2
      let gb : B.ValueGroupˣ := Units.mk0 (B.valuation (b : L)) (B.valuation.ne_zero_iff.mpr hbL)
      have hgb_inv : 1 < gb⁻¹ := one_lt_inv'.mpr (Units.val_lt_val.mp (by simpa [gb] using hblt))
      have hη0 : η ≠ 0 := by have h := hseqE_ne 0; simpa [seqE, seqK] using h
      let gη : B.ValueGroupˣ := Units.mk0 (B.valuation η) (B.valuation.ne_zero_iff.mpr hη0)
      obtain ⟨m, hm⟩ := hBarch.arch gη hgb_inv
      have hmp : m ≤ p ^ m := Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)
      have hpow_le : (B.valuation (seqE m)) ^ (p ^ m) ≤
          ((gb⁻¹ : B.ValueGroupˣ) : B.ValueGroup) ^ (p ^ m) := by
        rw [hseqE_pow m]
        calc B.valuation η ≤ ((gb⁻¹ : B.ValueGroupˣ) : B.ValueGroup) ^ m := by
              simpa [gη, Units.val_pow_eq_pow_val] using Units.val_le_val.mpr hm
          _ ≤ ((gb⁻¹ : B.ValueGroupˣ) : B.ValueGroup) ^ (p ^ m) :=
              pow_le_pow_right₀ (Units.val_le_val.mpr hgb_inv.le) hmp
      have hle_inv : B.valuation (seqE m) ≤ (B.valuation (b : L))⁻¹ := by
        have h1 : B.valuation (seqE m) ≤ ((gb⁻¹ : B.ValueGroupˣ) : B.ValueGroup) :=
          le_of_pow_le_pow_left₀ (pow_ne_zero m hp.ne_zero) zero_le hpow_le
        simpa [gb] using h1
      have hdiv_le : B.valuation ((b : L) * seqE m) ≤ 1 := by
        rw [map_mul]
        have hpos : (0 : B.ValueGroup) < B.valuation (b : L) :=
          zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hbL)
        calc B.valuation (b : L) * B.valuation (seqE m)
            ≤ B.valuation (b : L) * (B.valuation (b : L))⁻¹ := mul_le_mul' le_rfl hle_inv
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      let q : B := ⟨(b : L) * seqE m, (B.valuation_le_one_iff _).mp hdiv_le⟩
      have hb_eq : b = q * ⟨(seqE m)⁻¹, hinv_mem m⟩ := Subtype.ext <| by
        change (b : L) = ((b : L) * seqE m) * (seqE m)⁻¹
        rw [mul_assoc, mul_inv_cancel₀ (hseqE_ne m), mul_one]
      rw [hb_eq]
      exact Ideal.mul_mem_left _ q (hmem_ram m)
  have hram_eq : A.ramificationIdeal B = maximalIdeal B := le_antisymm hle hge
  have hpdivA : A.IsPDivisibleValueGroup p := fun g ↦ by
    obtain ⟨x, hx⟩ := A.valuation_surjective (g : A.ValueGroup)
    have hx0 : x ≠ 0 := by intro h0; rw [h0, map_zero] at hx; exact g.ne_zero hx.symm
    have hfx0 : frobInv x ≠ 0 := fun h0 ↦ hx0 (by rw [← hfrobInv_pow x, h0, zero_pow hp.ne_zero])
    refine ⟨Units.mk0 (A.valuation (frobInv x)) (A.valuation.ne_zero_iff.mpr hfx0), Units.ext ?_⟩
    change (A.valuation (frobInv x)) ^ p = (g : A.ValueGroup)
    rw [← map_pow, hfrobInv_pow, hx]
  have hAne : A ≠ ⊤ := ((hasRankOne_iff_ne_top_and_mulArchimedean A).mp hRank).1
  have hBnd : B.IsNonDiscrete := isNonDiscrete_of_immediate A B
    (isNonDiscrete_of_isPDivisible A hAne hp.one_lt hpdivA)
    (by rw [← extRamificationIndex_eq_ramificationIndex hAB]; exact he1)
  rw [isIndependentDefect_iff, hram_eq]
  exact ⟨hp, hdim, hdef, (IsLocalRing.maximalIdeal.isMaximal B).isPrime,
    maximalIdeal_ne_bot_of_ne_top B hBnd.1, maximalIdeal_idempotent_of_isNonDiscrete B hBnd⟩

private lemma valuation_prime_eq_pow_sub_one {K : Type*} [_root_.Field K] (A : ValuationSubring K)
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField A) p] {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ζ - 1 ≠ 0 ∧ A.valuation (ζ - 1) < 1 ∧
      A.valuation (p : K) = (A.valuation (ζ - 1)) ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  have hζA : ζ ∈ A := by
    rw [← A.valuation_le_one_iff]; by_contra hgt; push Not at hgt
    have hpow := one_lt_pow₀ hgt hp.ne_zero
    rw [← map_pow, hζ.pow_eq_one, map_one] at hpow; exact lt_irrefl _ hpow
  have hζres : residue A ⟨ζ, hζA⟩ = 1 := sub_eq_zero.mp <| eq_zero_of_pow_eq_zero (n := p) <| by
    rw [sub_pow_char, one_pow, ← map_pow, show (⟨ζ, hζA⟩ : A) ^ p =
      1 from Subtype.ext hζ.pow_eq_one,
      map_one, sub_self]
  have hlA : ζ - 1 ∈ A := A.sub_mem hζA A.one_mem
  have hlres : residue A ⟨ζ - 1, hlA⟩ = 0 := by
    change residue A (⟨ζ, hζA⟩ - 1) = 0; rw [map_sub, map_one, hζres, sub_self]
  have hlne : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.one_lt)
  have hllt : A.valuation (ζ - 1) < 1 :=
    (A.valuation_lt_one_iff ⟨ζ - 1, hlA⟩).mp ((residue_eq_zero_iff _).mp hlres)
  have hphi_eq : (∑ k ∈ Finset.range p, (X : K[X]) ^ k) =
      ∏ k ∈ Finset.Ico 1 p, (X - C (ζ ^ k)) := by
    have hprod : (X ^ p - 1 : K[X]) = ∏ k ∈ Finset.range p, (X - C (ζ ^ k)) := by
      have hmon_l : (X ^ p - 1 : K[X]).Monic := Polynomial.monic_X_pow_sub_C 1 hp.ne_zero
      have hmon_r : (∏ k ∈ Finset.range p, (X - C (ζ ^ k) : K[X])).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hdvd : ∏ k ∈ Finset.range p, (X - C (ζ ^ k) : K[X]) ∣ X ^ p - 1 := by
        refine Finset.prod_dvd_of_coprime (fun i hi j hj hij ↦ ?_) (fun k _ ↦ ?_)
        · refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr ?_)
          exact sub_ne_zero.mpr fun hpow ↦ hij (hζ.injOn_pow hi hj hpow)
        · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm,
            pow_mul, hζ.pow_eq_one, one_pow, sub_self]
      have hdeg_r : (∏ k ∈ Finset.range p, (X - C (ζ ^ k) : K[X])).natDegree = p := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        rw [Finset.sum_congr rfl fun k _ ↦ Polynomial.natDegree_X_sub_C (ζ ^ k)]
        simp
      have hdeg_l : (X ^ p - 1 : K[X]).natDegree = p := by
        simpa using Polynomial.natDegree_X_pow_sub_C (n := p) (a := (1 : K))
      exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_r hmon_l hdvd
        (by rw [hdeg_l, hdeg_r])
    have hsplit : ∏ k ∈ Finset.range p, (X - C (ζ ^ k) : K[X]) =
        (X - 1) * ∏ k ∈ Finset.Ico 1 p, (X - C (ζ ^ k)) := by
      have := hp.one_lt
      rw [show Finset.range p = insert 0 (Finset.Ico 1 p) by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
        Finset.prod_insert (by simp), pow_zero, map_one]
    exact mul_left_cancel₀ (by simpa using Polynomial.X_sub_C_ne_zero (1 : K))
      (by rw [mul_comm, geom_sum_mul, hprod, hsplit])
  have hp_eq : (p : K) = ∏ k ∈ Finset.Ico 1 p, (1 - ζ ^ k) := by
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_prod] using
      congrArg (Polynomial.eval (1 : K)) hphi_eq
  let uA : A := (-1 : A) ^ (p - 1) * ∏ k ∈ Finset.Ico 1 p, ∑ j ∈ Finset.range k, (⟨ζ, hζA⟩ : A) ^ j
  have huA_val : (uA : K) = (p : K) / (ζ - 1) ^ (p - 1) := by
    rw [eq_div_iff (pow_ne_zero _ hlne), show (uA : K) = (-1 : K) ^ (p - 1) *
        ∏ k ∈ Finset.Ico 1 p, ∑ j ∈ Finset.range k, ζ ^ j by simp [uA],
      mul_right_comm, ← mul_pow, neg_one_mul, neg_sub, show p - 1 = (Finset.Ico 1 p).card by simp,
      ← Finset.prod_const (1 - ζ), ← Finset.prod_mul_distrib, hp_eq]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [mul_comm, geom_sum_mul_neg]
  have hu_res : residue A uA = -1 := by
    simp only [uA, map_mul, map_pow, map_neg, map_one, map_prod, map_sum, hζres, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hp_succ : p = (p - 1) + 1 := by have := hp.pos; omega
    rw [← Nat.cast_prod, hp_succ, Finset.prod_Ico_id_eq_factorial, ← hp_succ,
      ← map_natCast (ZMod.castHom (dvd_refl p) (ResidueField A)), ZMod.wilsons_lemma p,
      map_neg, map_one]
    rcases hp.eq_two_or_odd with rfl | hodd
    · have h2 : (2 : ResidueField A) = 0 := CharP.cast_eq_zero (ResidueField A) 2
      have hneg1 : (-1 : ResidueField A) = 1 := by linear_combination -h2
      simp [hneg1]
    · rw [Even.neg_one_pow (⟨(p - 1) / 2, by omega⟩ : Even (p - 1)), one_mul]
  have hu_unit : IsUnit uA :=
    (residue_ne_zero_iff_isUnit uA).mp (by rw [hu_res]; exact neg_ne_zero.mpr one_ne_zero)
  have hu_val1 : A.valuation (uA : K) = 1 := (A.valuation_eq_one_iff uA).mp hu_unit
  refine ⟨hlne, hllt, ?_⟩
  rw [huA_val, map_div₀, map_pow] at hu_val1
  exact (div_eq_one_iff_eq (pow_ne_zero _ (A.valuation.ne_zero_iff.mpr hlne))).mp hu_val1

private lemma exists_kummer_generator {K L : Type u} [_root_.Field K] [_root_.Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {p : ℕ} [Fact p.Prime]
    (hdim : Module.finrank K L = p) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ∃ (σ : L ≃ₐ[K] L) (η : L) (d : K), η ≠ 0 ∧ d ≠ 0 ∧
      σ η = algebraMap K L ζ * η ∧ η ^ p = algebraMap K L d := by
  have hp : p.Prime := Fact.out
  have _ : Nontrivial (L ≃ₐ[K] L) := Finite.one_lt_card_iff_nontrivial.mp
    (((IsGalois.card_aut_eq_finrank K L).trans hdim).symm ▸ hp.one_lt)
  obtain ⟨σ, hσ1⟩ := exists_ne (1 : L ≃ₐ[K] L)
  obtain ⟨hord, hbij⟩ := orderOf_and_bijective_pow_of_prime_galois hp hdim hσ1
  set ζL : L := algebraMap K L ζ
  have hζL := hζ.map_of_injective (algebraMap K L).injective
  have hζ0 : ζL ≠ 0 := hζL.ne_zero hp.ne_zero
  have hinj : Function.Injective (fun j : Fin p ↦ ((σ ^ (j : ℕ) : L ≃ₐ[K] L) : L →ₐ[K] L)) :=
    fun j₁ j₂ h ↦ hbij.1 (AlgEquiv.ext fun x ↦ congrArg (fun f : L →ₐ[K] L ↦ f x) h)
  obtain ⟨u, hu⟩ : ∃ u : L, ∑ j : Fin p, ζL⁻¹ ^ (j : ℕ) * (σ ^ (j : ℕ)) u ≠ 0 := by
    by_contra! hall
    have hcomp := (linearIndependent_algHom_toLinearMap K L L).comp _ hinj
    have h1 := linearIndependent_iff'.mp hcomp Finset.univ (fun j : Fin p ↦ ζL⁻¹ ^ (j : ℕ))
      (by ext x; simpa [LinearMap.sum_apply] using hall x) ⟨0, hp.pos⟩ (Finset.mem_univ _)
    simp at h1
  set η : L := ∑ j : Fin p, ζL⁻¹ ^ (j : ℕ) * (σ ^ (j : ℕ)) u
  have hση : σ η = ζL * η := by
    let shift : Fin p ≃ Fin p :=
      { toFun := fun j ↦ ⟨((j : ℕ) + 1) % p, Nat.mod_lt _ hp.pos⟩
        invFun := fun j ↦ ⟨((j : ℕ) + (p - 1)) % p, Nat.mod_lt _ hp.pos⟩
        left_inv := fun j ↦ Fin.ext <| by
          have hj := j.isLt; have hp1 := hp.one_lt
          dsimp only; rw [Nat.mod_add_mod, show (j : ℕ) + 1 + (p - 1) = (j : ℕ) + p by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        right_inv := fun j ↦ Fin.ext <| by
          have hj := j.isLt; have hp1 := hp.one_lt
          dsimp only; rw [Nat.mod_add_mod, show (j : ℕ) + (p - 1) + 1 = (j : ℕ) + p by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
    have hσζ : σ ζL = ζL := σ.commutes ζ
    rw [map_sum, Finset.mul_sum]
    refine Fintype.sum_equiv shift _ _ fun j ↦ ?_
    simp only [shift, Equiv.coe_fn_mk, map_mul, map_pow, map_inv₀, hσζ]
    have hpow_step : σ ((σ ^ (j : ℕ)) u) = (σ ^ (((j : ℕ) + 1) % p)) u := by
      change (σ * σ ^ (j : ℕ)) u = _; rw [← pow_succ']
      by_cases hlast : (j : ℕ) + 1 = p
      · rw [hlast, Nat.mod_self, ← hord, pow_orderOf_eq_one, pow_zero]
      · rw [Nat.mod_eq_of_lt (lt_of_le_of_ne j.isLt hlast)]
    rw [hpow_step, ← mul_assoc]; congr 1
    by_cases hlast : (j : ℕ) + 1 = p
    · rw [hlast, Nat.mod_self, pow_zero, mul_one]
      have hpj : ζL⁻¹ ^ (j : ℕ) * ζL⁻¹ = 1 := by
        rw [← pow_succ, hlast, inv_pow, hζL.pow_eq_one, inv_one]
      calc ζL⁻¹ ^ (j : ℕ) = ζL⁻¹ ^ (j : ℕ) * (ζL⁻¹ * ζL) := by rw [inv_mul_cancel₀ hζ0, mul_one]
        _ = (ζL⁻¹ ^ (j : ℕ) * ζL⁻¹) * ζL := by ring
        _ = ζL := by rw [hpj, one_mul]
    · rw [Nat.mod_eq_of_lt (lt_of_le_of_ne j.isLt hlast), pow_succ', ← mul_assoc,
        mul_inv_cancel₀ hζ0, one_mul]
  have hfix : ∀ τ : L ≃ₐ[K] L, τ (η ^ p) = η ^ p := fun τ ↦ by
    obtain ⟨j, rfl⟩ := hbij.2 τ
    have hσp : σ (η ^ p) = η ^ p := by
      rw [map_pow, hση, mul_pow, hζL.pow_eq_one, one_mul]
    have hpow_fix : ∀ n : ℕ, (σ ^ n) (η ^ p) = η ^ p := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hσp]
    exact hpow_fix (j : ℕ)
  have hmem_fix : η ^ p ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) :=
    fun ⟨τ, _⟩ ↦ hfix τ
  rw [IsGalois.fixedField_top] at hmem_fix
  obtain ⟨d, hd⟩ := IntermediateField.mem_bot.mp hmem_fix
  have hd0 : d ≠ 0 := fun h0 ↦ pow_ne_zero p hu (by rw [← hd, h0, map_zero])
  exact ⟨σ, η, d, hu, hd0, hση, hd.symm⟩

private lemma exists_le_of_pow_le_max {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G]
    [hArch : MulArchimedean G] {p : ℕ} (hp : 1 < p) {gϖ gb : G} (hgϖ : gϖ < 1) (hgb : gb < 1)
    (gR : ℕ → G) (hgt : ∀ n, 1 < gR n) (hrec : ∀ n, (gR (n + 1)) ^ p ≤
      max ((gR n) ^ p * gϖ) (gR n)) :
    ∃ n : ℕ, gR n ≤ gb⁻¹ := by
  by_contra! hall
  let q : G := max gϖ (gb ^ (p - 1))
  have hq_lt1 : q < 1 := max_lt hgϖ (pow_lt_one' hgb (by omega))
  have hstep_q : ∀ n : ℕ, (gR (n + 1)) ^ p ≤ (gR n) ^ p * q := fun n ↦ by
    rcases le_max_iff.mp (hrec n) with hL | hR
    · exact le_trans hL (mul_le_mul' le_rfl (le_max_left _ _))
    · have hinv_le : (gR n)⁻¹ ≤ gb := inv_le_of_inv_le' (hall n).le
      have hpow_inv : (gR n)⁻¹ ^ (p - 1) ≤ gb ^ (p - 1) := pow_le_pow_left' hinv_le (p - 1)
      have hR_eq : gR n = (gR n) ^ p * (gR n)⁻¹ ^ (p - 1) := by
        have : (gR n) ^ p = gR n * (gR n) ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [this, inv_pow, mul_assoc, mul_inv_cancel, mul_one]
      calc (gR (n + 1)) ^ p ≤ gR n := hR
        _ = (gR n) ^ p * (gR n)⁻¹ ^ (p - 1) := hR_eq
        _ ≤ (gR n) ^ p * gb ^ (p - 1) := mul_le_mul' le_rfl hpow_inv
        _ ≤ (gR n) ^ p * q := mul_le_mul' le_rfl (le_max_right _ _)
  have hpow_q : ∀ n : ℕ, (gR n) ^ p ≤ (gR 0) ^ p * q ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      calc (gR (n + 1)) ^ p ≤ (gR n) ^ p * q := hstep_q n
        _ ≤ ((gR 0) ^ p * q ^ n) * q := mul_le_mul' ih le_rfl
        _ = (gR 0) ^ p * q ^ (n + 1) := by rw [mul_assoc, ← pow_succ]
  obtain ⟨m, hm⟩ := hArch.arch ((gR 0) ^ p) (one_lt_inv'.mpr hq_lt1)
  have hlt_m1 : (gR 0) ^ p < (q⁻¹) ^ (m + 1) :=
    lt_of_le_of_lt hm (by rw [pow_succ]; exact lt_mul_of_one_lt_right' _ (one_lt_inv'.mpr hq_lt1))
  have hle1 : (gR (m + 1)) ^ p < 1 := by
    calc (gR (m + 1)) ^ p ≤ (gR 0) ^ p * q ^ (m + 1) := hpow_q (m + 1)
      _ < (q⁻¹) ^ (m + 1) * q ^ (m + 1) := mul_lt_mul_left hlt_m1 _
      _ = 1 := by rw [inv_pow, inv_mul_cancel]
  exact not_lt_of_ge (by simpa using pow_le_pow_left' (hgt (m + 1)).le p) hle1

/-- **Kuhlmann–Rzepka Theorem 1.10 (mixed characteristic `(0, p)`, rank one).**
Every degree-`p` Galois defect extension of a rank-one Henselian valued field of mixed
characteristic `(0, p)` containing a primitive `p`-th root of unity and admitting a nonzero
`ϖ ∈ 𝔪_A` with `A / (ϖ)` semi-perfect has independent defect. -/
theorem isIndependentDefect_of_henselianDefect_eq_prime_charZero {p : ℕ} [Fact p.Prime]
    {K L : Type u} [_root_.Field K] [_root_.Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (A : ValuationSubring K) [CharZero K] [CharP (ResidueField A) p]
    [HenselianLocalRing A] (hRank : A.HasRankOne) (hdim : Module.finrank K L = p)
    (hdef : henselianDefect (A.comap_algebraicExtension (L := L)) = p)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (ϖ : A) (hϖ0 : (ϖ : K) ≠ 0) (hϖm : ϖ ∈ maximalIdeal A)
    (hSemi : ∀ a : A, ∃ b : A, ϖ ∣ a - b ^ p) :
    A.IsIndependentDefect (A.algebraicExtension L)
      (A.comap_algebraicExtension (L := L)) p := by
  have hp : p.Prime := Fact.out
  let B := A.algebraicExtension L
  let hAB := A.comap_algebraicExtension (L := L)
  have hmul := finrank_eq_henselianDefect_mul hAB
  rw [hdim, hdef] at hmul
  have he1 : extRamificationIndex hAB = 1 := by
    have hpos : 0 < inertiaDegree hAB := inertiaDegree_pos hAB
    have hepos : 0 < extRamificationIndex hAB := extRamificationIndex_pos hAB
    have hle1 : p * extRamificationIndex hAB ≤
        p * extRamificationIndex hAB * inertiaDegree hAB := Nat.le_mul_of_pos_right _ hpos
    nlinarith [hp.pos, hle1]
  have hf1 : inertiaDegree hAB = 1 := by
    rw [he1, mul_one] at hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_one, ← hmul])
  have hle : A.ramificationIdeal B ≤ maximalIdeal B :=
    ramificationIdeal_le_maximalIdeal_of_immediate A he1 hf1
  have hNotDef : ¬ A.IsDefectless := fun hA ↦ by
    have h1 := (isDefectless_iff_henselianDefect_eq_one A).mp hA L
    exact hp.ne_one (hdef.symm.trans h1)
  have hAnd : A.IsNonDiscrete := isNonDiscrete_of_not_isDefectless_charZero A hRank hNotDef
  have hBnd : B.IsNonDiscrete := isNonDiscrete_of_immediate A B hAnd
    (by rw [← extRamificationIndex_eq_ramificationIndex hAB]; exact he1)
  obtain ⟨hlne, -, hpval⟩ := valuation_prime_eq_pow_sub_one A hζ
  set lam : L := algebraMap K L (ζ - 1)
  have hlam0 : lam ≠ 0 := (_root_.map_ne_zero (algebraMap K L)).mpr hlne
  have hlam_val : B.valuation (algebraMap K L (p : K)) = (B.valuation lam) ^ (p - 1) := by
    rw [← ValueGroup.map_valuation A B (p : K), hpval, map_pow, ValueGroup.map_valuation A B]
  obtain ⟨σ, η_raw, d_raw, hη_raw0, -, hση_raw, hη_raw_p⟩ := exists_kummer_generator hdim hζ
  have heA : A.ramificationIndex B = 1 := by
    rw [← extRamificationIndex_eq_ramificationIndex hAB]; exact he1
  have hsub_top : B.valueGroupSubgroup K = ⊤ := (A.ramificationIndex_eq_one_iff B).mp heA
  obtain ⟨c₁, hc₁0, hc₁v⟩ := (B.mem_valueGroupSubgroup_iff).mp
    (hsub_top ▸ Subgroup.mem_top
      (Units.mk0 (B.valuation η_raw) (B.valuation.ne_zero_iff.mpr hη_raw0)))
  have hc₁v' : B.valuation (algebraMap K L c₁) = B.valuation η_raw := hc₁v
  have hu1_val : B.valuation (η_raw / algebraMap K L c₁) = 1 := by
    rw [map_div₀, hc₁v', div_self (B.valuation.ne_zero_iff.mpr hη_raw0)]
  have hsurj : Function.Surjective (residueFieldMap hAB) :=
    (inertiaDegree_eq_one_iff_surjective hAB).mp hf1
  obtain ⟨r₂, hr₂⟩ := hsurj (residue B ⟨η_raw / algebraMap K L c₁,
    (B.valuation_le_one_iff _).mp hu1_val.le⟩)
  obtain ⟨c₂, rfl⟩ := residue_surjective r₂
  have hc₂_unit : IsUnit c₂ := by
    by_contra hnu
    have hres0 : residue A c₂ = 0 := (residue_eq_zero_iff c₂).mpr ((mem_maximalIdeal c₂).mpr hnu)
    rw [hres0, map_zero] at hr₂
    exact (residue_ne_zero_iff_isUnit _).mpr ((B.valuation_eq_one_iff _).mpr hu1_val) hr₂.symm
  have hc₂0 : (c₂ : K) ≠ 0 := fun h0 ↦ hc₂_unit.ne_zero (Subtype.ext h0)
  let η : L := η_raw / algebraMap K L (c₁ * (c₂ : K))
  let d : K := d_raw / (c₁ * (c₂ : K)) ^ p
  have hη0 : η ≠ 0 := div_ne_zero hη_raw0
    ((_root_.map_ne_zero (algebraMap K L)).mpr (mul_ne_zero hc₁0 hc₂0))
  have hση : σ η = algebraMap K L ζ * η := by
    dsimp only [η]; rw [map_div₀, σ.commutes, hση_raw, mul_div_assoc]
  have hηp : η ^ p = algebraMap K L d := by
    dsimp only [η, d]; rw [div_pow, hη_raw_p, map_div₀, map_pow]
  have hη_sub_lt : B.valuation (η - 1) < 1 := by
    have hdiff : η - 1 = (η_raw / algebraMap K L c₁ - algebraMap K L (c₂ : K)) /
        algebraMap K L (c₂ : K) := by
      dsimp only [η]
      have h1 := (_root_.map_ne_zero (algebraMap K L)).mpr hc₁0
      have h2 := (_root_.map_ne_zero (algebraMap K L)).mpr hc₂0
      rw [map_mul]; field_simp [h1, h2]
    have hc₂_val1 : B.valuation (algebraMap K L (c₂ : K)) = 1 := by
      rw [← ValueGroup.map_valuation A B, (A.valuation_eq_one_iff c₂).mp hc₂_unit, map_one]
    have hnum_lt : B.valuation (η_raw / algebraMap K L c₁ - algebraMap K L (c₂ : K)) < 1 := by
      have hres0 : residue B (⟨η_raw / algebraMap K L c₁,
        (B.valuation_le_one_iff _).mp hu1_val.le⟩ -
          restrictAlgebraMap hAB c₂) = 0 := by
        rw [map_sub, ← residueFieldMap_residue hAB c₂, hr₂, sub_self]
      exact (B.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp hres0)
    rw [hdiff, map_div₀, hc₂_val1, div_one]; exact hnum_lt
  have hη_notK : ∀ k : K, η ≠ algebraMap K L k := fun k hk ↦ by
    have h1 : σ η = η := by rw [hk, σ.commutes]
    rw [hση] at h1
    have hζ1 : algebraMap K L ζ = 1 := mul_right_cancel₀ hη0 (by simpa using h1)
    exact hζ.ne_one hp.one_lt ((algebraMap K L).injective (hζ1.trans (map_one _).symm))
  have hlam_lt : ∀ k : K, k ≠ 0 → B.valuation (η / algebraMap K L k - 1) < 1 →
      B.valuation lam < B.valuation (η / algebraMap K L k - 1) := fun k hk0 hlt ↦ by
    have hka : algebraMap K L k ≠ 0 := (_root_.map_ne_zero (algebraMap K L)).mpr hk0
    have hne : η - algebraMap K L k ≠ 0 := sub_ne_zero.mpr (hη_notK k)
    have hηk_val : B.valuation (η / algebraMap K L k) = 1 := by
      have heq : η / algebraMap K L k = (η / algebraMap K L k - 1) + 1 := by ring
      rw [heq, B.valuation.map_add_eq_of_lt_right (by simpa using hlt), map_one]
    have hgen_eq : σ (η - algebraMap K L k) / (η - algebraMap K L k) - 1 =
        lam * (η / algebraMap K L k) / (η / algebraMap K L k - 1) := by
      rw [map_sub, hση, σ.commutes]; dsimp only [lam]; rw [map_sub, map_one]
      have hne' : η / algebraMap K L k - 1 ≠ 0 := fun h0 ↦
        hη_notK k ((div_eq_one_iff_eq hka).mp (sub_eq_zero.mp h0))
      field_simp [hne, hne', hka]; ring
    have hBσ : B.comap σ.toRingHom = B :=
      A.eq_of_comap_eq (by
        ext c; rw [mem_comap, mem_comap]
        change σ (algebraMap K L c) ∈ B ↔ c ∈ A
        rw [σ.commutes, ← mem_comap (f := algebraMap K L), hAB]) hAB
    have hmem_gen : σ (η - algebraMap K L k) / (η - algebraMap K L k) - 1 ∈ B := by
      have hval1 : B.valuation (σ (η - algebraMap K L k) / (η - algebraMap K L k)) = 1 := by
        rw [map_div₀, valuation_algEquiv_eq_of_comap_eq hBσ,
          div_self (B.valuation.ne_zero_iff.mpr hne)]
      exact B.toSubring.sub_mem ((B.valuation_le_one_iff _).mp hval1.le) B.one_mem
    have hlt1 : B.valuation (σ (η - algebraMap K L k) / (η - algebraMap K L k) - 1) < 1 :=
      (B.valuation_lt_one_iff ⟨_, hmem_gen⟩).mp (hle (Ideal.subset_span ⟨σ, _, hne, rfl⟩))
    rw [hgen_eq, map_div₀, map_mul, hηk_val, mul_one] at hlt1
    have hpos : 0 < B.valuation (η / algebraMap K L k - 1) := zero_lt_iff.mpr <|
      B.valuation.ne_zero_iff.mpr fun h0 ↦
        hη_notK k ((div_eq_one_iff_eq hka).mp (sub_eq_zero.mp h0))
    exact (div_lt_one₀ hpos).mp hlt1
  have hpow_val : ∀ k : K, k ≠ 0 → B.valuation (η / algebraMap K L k - 1) < 1 →
      B.valuation (algebraMap K L (d / k ^ p - 1)) =
        (B.valuation (η / algebraMap K L k - 1)) ^ p := fun k hk0 hlt ↦ by
    set ε : L := η / algebraMap K L k - 1
    have hlam_lt_ε : B.valuation lam < B.valuation ε := hlam_lt k hk0 hlt
    have hka : algebraMap K L k ≠ 0 := (_root_.map_ne_zero (algebraMap K L)).mpr hk0
    have hε0 : ε ≠ 0 := fun h0 ↦ hη_notK k ((div_eq_one_iff_eq hka).mp (sub_eq_zero.mp h0))
    have hexp : algebraMap K L (d / k ^ p - 1) =
        ε ^ p + ∑ j ∈ Finset.Ico 1 p, (Nat.choose p j : L) * ε ^ j := by
      have h1 : algebraMap K L (d / k ^ p) = (1 + ε) ^ p := by
        rw [map_div₀, map_pow, ← hηp, ← div_pow]; congr 1; dsimp only [ε]; ring
      rw [map_sub, map_one, h1, add_comm 1 ε, add_pow, Finset.range_add_one,
        Finset.sum_insert Finset.notMem_range_self,
        show Finset.range p = insert 0 (Finset.Ico 1 p) by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          have := hp.pos; omega,
        Finset.sum_insert (by simp)]
      simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_zero, one_pow, Nat.choose_zero_right]
      have hsum : ∑ j ∈ Finset.Ico 1 p, ε ^ j * (Nat.choose p j : L) =
          ∑ j ∈ Finset.Ico 1 p, (Nat.choose p j : L) * ε ^ j :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hsum]; ring
    have hsum_lt : B.valuation (∑ j ∈ Finset.Ico 1 p, (Nat.choose p j : L) * ε ^ j) <
        B.valuation (ε ^ p) := by
      have hterm : ∀ j ∈ Finset.Ico 1 p,
          B.valuation ((Nat.choose p j : L) * ε ^ j) < B.valuation (ε ^ p) := fun j hj ↦ by
        have ⟨hj1, hjp⟩ := Finset.mem_Ico.mp hj
        obtain ⟨m, hm⟩ := hp.dvd_choose_self (by omega) hjp
        have hcm_le : B.valuation (Nat.choose p j : L) ≤ B.valuation (algebraMap K L (p : K)) := by
          rw [hm, Nat.cast_mul, map_mul, map_natCast (algebraMap K L)]
          have hm_le : B.valuation (m : L) ≤ 1 :=
            (B.valuation_le_one_iff _).mpr (natCast_mem B m)
          simpa using mul_le_mul' (le_refl (B.valuation (p : L))) hm_le
        rw [map_mul, map_pow, map_pow]
        calc B.valuation (Nat.choose p j : L) * (B.valuation ε) ^ j
            ≤ B.valuation (algebraMap K L (p : K)) * (B.valuation ε) ^ j :=
              mul_le_mul' hcm_le le_rfl
          _ = (B.valuation lam) ^ (p - 1) * (B.valuation ε) ^ j := by rw [hlam_val]
          _ ≤ (B.valuation lam) ^ (p - 1) * B.valuation ε :=
              mul_le_mul' le_rfl ((pow_le_pow_of_le_one zero_le hlt.le hj1).trans_eq (pow_one _))
          _ < (B.valuation ε) ^ (p - 1) * B.valuation ε :=
              mul_lt_mul_of_pos_right
                (pow_lt_pow_left₀ hlam_lt_ε zero_le (by have := hp.one_lt; omega))
                (lt_of_le_of_lt zero_le hlam_lt_ε)
          _ = (B.valuation ε) ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.pos]
      have hpos_p : 0 < B.valuation (ε ^ p) :=
        zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr (pow_ne_zero p hε0))
      clear hexp
      generalize Finset.Ico 1 p = s at hterm ⊢
      induction s using Finset.induction_on with
      | empty => simpa using hpos_p
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact lt_of_le_of_lt (B.valuation.map_add _ _)
          (max_lt (hterm a (Finset.mem_insert_self a s))
            (ih fun j hj ↦ hterm j (Finset.mem_insert_of_mem hj)))
    rw [hexp, B.valuation.map_add_eq_of_lt_left hsum_lt, map_pow]
  have hstep : ∀ k : K, k ≠ 0 → B.valuation (η / algebraMap K L k - 1) < 1 →
      ∃ k' : K, k' ≠ 0 ∧ B.valuation (η / algebraMap K L k' - 1) < 1 ∧
        (B.valuation (η / algebraMap K L k' - 1)) ^ p ≤
          max ((B.valuation (η / algebraMap K L k - 1)) ^ p *
              B.valuation (algebraMap K L (ϖ : K)))
            ((B.valuation lam) ^ (p - 1) * B.valuation (η / algebraMap K L k - 1)) :=
    fun k hk0 hlt ↦ by
      set ε : L := η / algebraMap K L k - 1
      have hka : algebraMap K L k ≠ 0 := (_root_.map_ne_zero (algebraMap K L)).mpr hk0
      have hε0 : ε ≠ 0 := fun h0 ↦ hη_notK k ((div_eq_one_iff_eq hka).mp (sub_eq_zero.mp h0))
      obtain ⟨t, ht0, htv⟩ := (B.mem_valueGroupSubgroup_iff).mp
        (hsub_top ▸ Subgroup.mem_top (Units.mk0 (B.valuation ε) (B.valuation.ne_zero_iff.mpr hε0)))
      have htv' : B.valuation (algebraMap K L t) = B.valuation ε := htv
      set u : K := d / k ^ p - 1
      have huv : B.valuation (algebraMap K L u) = (B.valuation ε) ^ p := hpow_val k hk0 hlt
      have hw_val : A.valuation (u / t ^ p) = 1 := by
        have hB1 : B.valuation (algebraMap K L (u / t ^ p)) = 1 := by
          rw [map_div₀, map_div₀, map_pow, map_pow, huv, htv',
            div_self (pow_ne_zero p (B.valuation.ne_zero_iff.mpr hε0))]
        exact (ValueGroup.map_strictMono A B).injective
          (by rw [ValueGroup.map_valuation, map_one]; exact hB1)
      let wA : A := ⟨u / t ^ p, (A.valuation_le_one_iff _).mp hw_val.le⟩
      obtain ⟨rA, qA, hwr⟩ := hSemi wA
      set r : K := (rA : K)
      have hr_le : B.valuation (algebraMap K L r) ≤ 1 := by
        rw [B.valuation_le_one_iff, ← mem_comap (f := algebraMap K L), hAB]; exact rA.2
      have htr_lt : B.valuation (algebraMap K L (t * r)) < 1 := by
        rw [map_mul, map_mul, htv']
        exact lt_of_le_of_lt (mul_le_mul' le_rfl hr_le) (by simpa using hlt)
      have h1tr_val : B.valuation (algebraMap K L (1 + t * r)) = 1 := by
        rw [map_add, map_one, B.valuation.map_add_eq_of_lt_left (by simpa using htr_lt), map_one]
      have h1tr0 : 1 + t * r ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero, map_zero] at h1tr_val; exact zero_ne_one h1tr_val
      let k' : K := k * (1 + t * r)
      have hk'0 : k' ≠ 0 := mul_ne_zero hk0 h1tr0
      have hε'_eq : η / algebraMap K L k' - 1 =
          (ε - algebraMap K L (t * r)) / algebraMap K L (1 + t * r) := by
        dsimp only [k', ε]
        have h2 : (1 : L) + algebraMap K L (t * r) ≠ 0 := by
          simpa [map_add, map_one] using (_root_.map_ne_zero (algebraMap K L)).mpr h1tr0
        rw [map_mul, map_add, map_one]; field_simp [hka, h2]; ring
      have hε'_lt : B.valuation (η / algebraMap K L k' - 1) < 1 := by
        rw [hε'_eq, map_div₀, h1tr_val, div_one]
        exact lt_of_le_of_lt (B.valuation.map_sub _ _) (max_lt hlt htr_lt)
      refine ⟨k', hk'0, hε'_lt, ?_⟩
      rw [← hpow_val k' hk'0 hε'_lt]
      have hd'_eq : d / k' ^ p - 1 = ((1 + u) - (1 + t * r) ^ p) / (1 + t * r) ^ p := by
        dsimp only [k', u]; rw [mul_pow]; field_simp [hk0, h1tr0]; ring
      have hnum_eq : (1 + u) - (1 + t * r) ^ p =
          t ^ p * (u / t ^ p - r ^ p) -
            ∑ j ∈ Finset.Ico 1 p, (Nat.choose p j : K) * (t * r) ^ j := by
        rw [add_comm 1 (t * r), add_pow, Finset.range_add_one,
          Finset.sum_insert Finset.notMem_range_self,
          show Finset.range p = insert 0 (Finset.Ico 1 p) by
            ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
            have := hp.pos; omega,
          Finset.sum_insert (by simp)]
        simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_zero, one_pow, Nat.choose_zero_right]
        have hsum : ∑ j ∈ Finset.Ico 1 p, (t * r) ^ j * (Nat.choose p j : K) =
            ∑ j ∈ Finset.Ico 1 p, (Nat.choose p j : K) * (t * r) ^ j :=
          Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        rw [hsum, mul_sub, mul_div_cancel₀ _ (pow_ne_zero p ht0), mul_pow]; ring
      rw [hd'_eq, map_div₀, map_div₀, map_pow, map_pow, h1tr_val, one_pow, div_one, hnum_eq,
        map_sub]
      refine le_trans (B.valuation.map_sub _ _) (max_le_max ?_ ?_)
      · have hdiff_eq : u / t ^ p - r ^ p = (ϖ : K) * (qA : K) := congrArg Subtype.val hwr
        rw [hdiff_eq, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, htv']
        have hq_le : B.valuation (algebraMap K L (qA : K)) ≤ 1 := by
          rw [B.valuation_le_one_iff, ← mem_comap (f := algebraMap K L), hAB]; exact qA.2
        calc (B.valuation ε) ^ p * (B.valuation (algebraMap K L (ϖ : K)) *
              B.valuation (algebraMap K L (qA : K)))
            ≤ (B.valuation ε) ^ p * (B.valuation (algebraMap K L (ϖ : K)) * 1) :=
              mul_le_mul' le_rfl (mul_le_mul' le_rfl hq_le)
          _ = (B.valuation ε) ^ p * B.valuation (algebraMap K L (ϖ : K)) := by rw [mul_one]
      · rw [map_sum]
        refine B.valuation.map_sum_le fun j hj ↦ ?_
        have ⟨hj1, hjp⟩ := Finset.mem_Ico.mp hj
        obtain ⟨m, hm⟩ := hp.dvd_choose_self (by omega) hjp
        rw [map_mul, map_mul, map_pow, map_pow, map_natCast, hm, Nat.cast_mul, map_mul,
          ← map_natCast (algebraMap K L)]
        have hm_le : B.valuation (m : L) ≤ 1 :=
          (B.valuation_le_one_iff _).mpr (natCast_mem B m)
        have htr_le : B.valuation (algebraMap K L (t * r)) ≤ B.valuation ε := by
          rw [map_mul, map_mul, htv']
          simpa using mul_le_mul' (le_refl (B.valuation ε)) hr_le
        have htr_pow : (B.valuation (algebraMap K L (t * r))) ^ j ≤ B.valuation ε :=
          le_trans (pow_le_pow_of_le_one zero_le htr_lt.le hj1) (by rw [pow_one]; exact htr_le)
        calc B.valuation (algebraMap K L (p : K)) * B.valuation (m : L) *
              (B.valuation (algebraMap K L (t * r))) ^ j
            ≤ B.valuation (algebraMap K L (p : K)) * 1 * B.valuation ε :=
              mul_le_mul' (mul_le_mul' le_rfl hm_le) htr_pow
          _ = (B.valuation lam) ^ (p - 1) * B.valuation ε := by rw [mul_one, hlam_val]
  let seq : ℕ → {k : K // k ≠ 0 ∧ B.valuation (η / algebraMap K L k - 1) < 1} :=
    Nat.rec ⟨1, one_ne_zero, by simpa using hη_sub_lt⟩ fun _ kn ↦
      let h := hstep kn.1 kn.2.1 kn.2.2
      ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
  have hseq_rec : ∀ n : ℕ,
      (B.valuation (η / algebraMap K L (seq (n + 1)).1 - 1)) ^ p ≤
        max ((B.valuation (η / algebraMap K L (seq n).1 - 1)) ^ p *
            B.valuation (algebraMap K L (ϖ : K)))
          ((B.valuation lam) ^ (p - 1) *
            B.valuation (η / algebraMap K L (seq n).1 - 1)) := fun n ↦
    (hstep (seq n).1 (seq n).2.1 (seq n).2.2).choose_spec.2.2
  have hge : maximalIdeal B ≤ A.ramificationIdeal B := fun b hb ↦ by
    by_cases hb0 : b = 0
    · rw [hb0]; exact Ideal.zero_mem _
    · have hbL : (b : L) ≠ 0 := fun h ↦ hb0 (Subtype.ext h)
      have hblt : B.valuation (b : L) < 1 := (B.valuation_lt_one_iff b).mp hb
      let gb : B.ValueGroupˣ := Units.mk0 (B.valuation (b : L)) (B.valuation.ne_zero_iff.mpr hbL)
      let gϖ : B.ValueGroupˣ := Units.mk0 (B.valuation (algebraMap K L (ϖ : K)))
        (B.valuation.ne_zero_iff.mpr ((_root_.map_ne_zero (algebraMap K L)).mpr hϖ0))
      let glam : B.ValueGroupˣ := Units.mk0 (B.valuation lam) (B.valuation.ne_zero_iff.mpr hlam0)
      have hgϖ_lt : gϖ < 1 := Units.val_lt_val.mp <| by
        change B.valuation (algebraMap K L (ϖ : K)) < 1
        rw [← ValueGroup.map_valuation A B, ← map_one (ValueGroup.map A B)]
        exact ValueGroup.map_strictMono A B ((A.valuation_lt_one_iff ϖ).mp hϖm)
      have hgb_lt : gb < 1 := Units.val_lt_val.mp (by simpa [gb] using hblt)
      let gR : ℕ → B.ValueGroupˣ := fun n ↦
        Units.mk0 (B.valuation (η / algebraMap K L (seq n).1 - 1))
          (B.valuation.ne_zero_iff.mpr fun h0 ↦ hη_notK (seq n).1
            ((div_eq_one_iff_eq ((_root_.map_ne_zero (algebraMap K L)).mpr (seq n).2.1)).mp
              (sub_eq_zero.mp h0))) * glam⁻¹
      have hgR_gt1 : ∀ n : ℕ, 1 < gR n := fun n ↦ by
        dsimp only [gR]
        have hlt_u : glam < Units.mk0 (B.valuation (η / algebraMap K L (seq n).1 - 1))
            (B.valuation.ne_zero_iff.mpr fun h0 ↦ hη_notK (seq n).1
              ((div_eq_one_iff_eq ((_root_.map_ne_zero (algebraMap K L)).mpr (seq n).2.1)).mp
                (sub_eq_zero.mp h0))) :=
          Units.val_lt_val.mp (hlam_lt (seq n).1 (seq n).2.1 (seq n).2.2)
        simpa [mul_inv_cancel] using mul_lt_mul_left hlt_u glam⁻¹
      have hgR_rec : ∀ n : ℕ, (gR (n + 1)) ^ p ≤ max ((gR n) ^ p * gϖ) (gR n) := fun n ↦ by
        set γn : B.ValueGroupˣ := Units.mk0 (B.valuation (η / algebraMap K L (seq n).1 - 1))
          (B.valuation.ne_zero_iff.mpr fun h0 ↦ hη_notK (seq n).1
            ((div_eq_one_iff_eq ((_root_.map_ne_zero (algebraMap K L)).mpr (seq n).2.1)).mp
              (sub_eq_zero.mp h0)))
        set γn1 : B.ValueGroupˣ :=
          Units.mk0 (B.valuation (η / algebraMap K L (seq (n + 1)).1 - 1))
            (B.valuation.ne_zero_iff.mpr fun h0 ↦ hη_notK (seq (n + 1)).1
              ((div_eq_one_iff_eq
                ((_root_.map_ne_zero (algebraMap K L)).mpr (seq (n + 1)).2.1)).mp
                (sub_eq_zero.mp h0)))
        have hγ_le : γn1 ^ p ≤ max (γn ^ p * gϖ) (glam ^ (p - 1) * γn) := by
          rcases le_max_iff.mp (hseq_rec n) with hL | hR
          · exact le_max_of_le_left (Units.val_le_val.mp (by simpa [γn1, γn, gϖ] using hL))
          · exact le_max_of_le_right (Units.val_le_val.mp (by simpa [γn1, γn, glam] using hR))
        dsimp only [gR]
        change (γn1 * glam⁻¹) ^ p ≤ max ((γn * glam⁻¹) ^ p * gϖ) (γn * glam⁻¹)
        rw [mul_pow, inv_pow, mul_pow, inv_pow]
        rcases le_max_iff.mp hγ_le with hL | hR
        · refine le_max_of_le_left ?_
          calc γn1 ^ p * (glam ^ p)⁻¹ ≤ (γn ^ p * gϖ) * (glam ^ p)⁻¹ := mul_le_mul' hL le_rfl
            _ = γn ^ p * (glam ^ p)⁻¹ * gϖ := by rw [mul_right_comm]
        · refine le_max_of_le_right ?_
          have hp_sub : glam ^ (p - 1) * (glam ^ p)⁻¹ = glam⁻¹ := by
            have : glam ^ p = glam ^ (p - 1) * glam := by
              rw [← pow_succ, Nat.sub_add_cancel hp.pos]
            rw [this, mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]
          calc γn1 ^ p * (glam ^ p)⁻¹ ≤ (glam ^ (p - 1) * γn) * (glam ^ p)⁻¹ :=
                mul_le_mul' hR le_rfl
            _ = γn * (glam ^ (p - 1) * (glam ^ p)⁻¹) := by rw [mul_comm (glam ^ (p - 1)), mul_assoc]
            _ = γn * glam⁻¹ := by rw [hp_sub]
      have _ : MulArchimedean B.ValueGroupˣ :=
        ((hasRankOne_iff_ne_top_and_mulArchimedean B).mp
          (hasRankOne_algebraicExtension A hRank)).2
      obtain ⟨n, hn⟩ := exists_le_of_pow_le_max hp.one_lt hgϖ_lt hgb_lt gR hgR_gt1 hgR_rec
      set k := (seq n).1
      have hka : algebraMap K L k ≠ 0 := (_root_.map_ne_zero (algebraMap K L)).mpr (seq n).2.1
      have hne : η - algebraMap K L k ≠ 0 := sub_ne_zero.mpr (hη_notK k)
      have hηk_val : B.valuation (η / algebraMap K L k) = 1 := by
        have heq : η / algebraMap K L k = (η / algebraMap K L k - 1) + 1 := by ring
        rw [heq, B.valuation.map_add_eq_of_lt_right (by simpa using (seq n).2.2), map_one]
      have hgen_eq : σ (η - algebraMap K L k) / (η - algebraMap K L k) - 1 =
          lam * (η / algebraMap K L k) / (η / algebraMap K L k - 1) := by
        rw [map_sub, hση, σ.commutes]; dsimp only [lam]; rw [map_sub, map_one]
        have hne' : η / algebraMap K L k - 1 ≠ 0 := fun h0 ↦ hη_notK k
          ((div_eq_one_iff_eq hka).mp (sub_eq_zero.mp h0))
        field_simp [hne, hne', hka]; ring
      have hgen_val : B.valuation (σ (η - algebraMap K L k) / (η - algebraMap K L k) - 1) =
          ((gR n)⁻¹ : B.ValueGroupˣ) := by
        rw [hgen_eq, map_div₀, map_mul, hηk_val, mul_one]
        dsimp only [gR]
        rw [mul_inv, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0,
          div_eq_mul_inv, mul_comm]
      have hgen_mem : σ (η - algebraMap K L k) / (η - algebraMap K L k) - 1 ∈ B := by
        rw [← B.valuation_le_one_iff, hgen_val]
        exact Units.val_le_val.mpr (inv_le_one'.mpr (hgR_gt1 n).le)
      have hgen_ne : σ (η - algebraMap K L k) / (η - algebraMap K L k) - 1 ≠ 0 := fun h0 ↦ by
        rw [h0, map_zero] at hgen_val
        exact ((gR n)⁻¹ : B.ValueGroupˣ).ne_zero hgen_val.symm
      have hb_le_gen : B.valuation (b : L) ≤
          B.valuation (σ (η - algebraMap K L k) / (η - algebraMap K L k) - 1) := by
        rw [hgen_val]; exact Units.val_le_val.mpr (le_inv_of_le_inv hn)
      have hdiv_le : B.valuation ((b : L) /
          (σ (η - algebraMap K L k) / (η - algebraMap K L k) - 1)) ≤ 1 := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hgen_ne))).mpr hb_le_gen
      let q : B := ⟨(b : L) / (σ (η - algebraMap K L k) / (η - algebraMap K L k) - 1),
        (B.valuation_le_one_iff _).mp hdiv_le⟩
      have hb_eq : b = q * ⟨σ (η - algebraMap K L k) / (η - algebraMap K L k) - 1, hgen_mem⟩ :=
        Subtype.ext <| by change (b : L) = ((b : L) / _) * _; rw [div_mul_cancel₀ _ hgen_ne]
      rw [hb_eq]
      exact Ideal.mul_mem_left _ q (Ideal.subset_span ⟨σ, _, hne, rfl⟩)
  have hram_eq : A.ramificationIdeal B = maximalIdeal B := le_antisymm hle hge
  rw [isIndependentDefect_iff, hram_eq]
  exact ⟨hp, hdim, hdef, (IsLocalRing.maximalIdeal.isMaximal B).isPrime,
    maximalIdeal_ne_bot_of_ne_top B hBnd.1, maximalIdeal_idempotent_of_isNonDiscrete B hBnd⟩

end RankOneIndependentDefect

end PaperLib.ValuationSubring
