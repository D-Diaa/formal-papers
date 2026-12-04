/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
public import PaperLib.GroupTheory.GroupExtension.SchurMultiplier
public import PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameResidueExactness

import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import PaperLib.Algebra.KTheory.BassMilnorSerre.DedekindRowReduction
import PaperLib.Algebra.KTheory.BassMilnorSerre.IntegralK2Torsion
import PaperLib.Algebra.KTheory.BassMilnorSerre.SpecialK1Trivial
import PaperLib.Algebra.KTheory.BassMilnorSerre.WhiteheadMennicke
import PaperLib.Algebra.KTheory.GarlandSiegel.FiniteFieldMilnor
import PaperLib.Algebra.KTheory.GarlandSiegel.MilnorResidueIso

/-!
# `S`-Integer Elementary Generation, Equivariant Bar Staircase, and Stable `K₂` Transgression

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems)
three core algebraic-`K`-theoretic ingredients underlying localization exactness for algebraic
`K₂` of number-field rings of integers:

1. **`S`-Integer Elementary Generation (`elemSubgroup_sInteger_eq_top`)**: combines
   Bass–Milnor–Serre elementary generation over `𝓞 F₀` (`SpecialK1Trivial.elemSubgroup_eq_top`),
   Mennicke row multiplicativity (`WhiteheadMennicke.mennicke_row_mul_mod_elem`), and
   Chinese-remainder valuation clearing to prove `elemSubgroup N (T.integer F₀) = ⊤` for every
   finite set of height-one primes `T` and rank `4 ≤ N`.
2. **Equivariant Bar Bicomplex, Shapiro Reduction, and Natural Staircase Transgression**: builds
   the chain-level equivariant bar bicomplex for a group `G` acting on a semi-simplicial set `K`,
   explicit `Finsupp` Shapiro reductions in degrees `1` and `2`, and a natural surjective
   edge-to-base transgression `staircaseMap : ker(vD1(X₁)) →+ Q`.
3. **Stable `K₂` Schur Transgression and Congruence Kernel of `SteinbergGroup`**: proves
   surjectivity, ring-homomorphism naturality, and inner-conjugation invariance of
   `stableElemSchurToK2 R : SchurMultiplier (E(R)) →+ Additive (K₂(R))`, characterizes
   `ker(SteinbergGroup.map π)` for surjective ring homomorphisms `π`, and records `K₂(k) = 0` for
   finite fields `k`.
-/

public noncomputable section

open PaperLib.Algebra.KTheory IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open NumberField TauCeti PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection
open PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameResidueExactness
open PaperLib.Algebra.KTheory.BassMilnorSerre
open PaperLib.Algebra.KTheory.GarlandSiegel.FiniteFieldMilnor
open PaperLib.Algebra.KTheory.GarlandSiegel.MilnorResidueIso
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open scoped BigOperators commutatorElement nonZeroDivisors NumberField

namespace PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameBarStaircase
open PaperLib.Algebra.KTheory (AlgebraicK2)

universe u

/-! ### 1. `S`-Integer Subring Inclusions and Elementary Generation (`4 ≤ N`) -/

section SIntegerElementary

/-- Canonical ring inclusion `S'.integer F →+* S.integer F` for `S' ⊆ S`. -/
@[expose]
def sIntegerInclusion {R : Type u} [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    {S' S : Set (HeightOneSpectrum R)} (hsub : S' ⊆ S) :
    S'.integer F →+* S.integer F :=
  Subring.inclusion fun _ hx v hv ↦ hx v fun hv' ↦ hv (hsub hv')

@[simp]
lemma coe_sIntegerInclusion {R : Type u} [CommRing R] [IsDedekindDomain R]
    (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    {S' S : Set (HeightOneSpectrum R)} (hsub : S' ⊆ S) (x : S'.integer F) :
    ((sIntegerInclusion F hsub x : S.integer F) : F) = (x : F) :=
  rfl

/-- Every height-one prime `v` of `𝓞 F₀` has a positive principal power `v^h = (f)` whose
valuation vanishes only at `v` (`\label{lem:gqk2-tbs-pow-principal}`). -/
theorem exists_prime_pow_principal (F₀ : Type u) [Field F₀] [NumberField F₀]
    (v : HeightOneSpectrum (𝓞 F₀)) :
    ∃ (h : ℕ) (f : 𝓞 F₀), 0 < h ∧ f ≠ 0 ∧ v.asIdeal ^ h = Ideal.span {f} ∧
      v.intValuation f = WithZero.exp (-(h : ℤ)) ∧
      ∀ w : HeightOneSpectrum (𝓞 F₀), w ≠ v → w.intValuation f = 1 := by
  let K := FractionRing (𝓞 F₀)
  let I : FractionalIdeal (𝓞 F₀)⁰ K := v.asIdeal
  have hI0 : I ≠ 0 := fun h0 ↦ v.ne_bot (FractionalIdeal.coeIdeal_eq_zero.mp h0)
  let h : ℕ := Nat.card (ClassGroup (𝓞 F₀))
  have hh_pos : 0 < h := Nat.card_pos
  let uI : (FractionalIdeal (𝓞 F₀)⁰ K)ˣ :=
    ⟨I, I⁻¹, mul_inv_cancel₀ hI0, inv_mul_cancel₀ hI0⟩
  have hmk : ClassGroup.mk K (uI ^ h) = 1 := by
    rw [map_pow]; exact pow_card_eq_one'
  have hcoe : ((uI ^ h : (FractionalIdeal (𝓞 F₀)⁰ K)ˣ) : FractionalIdeal (𝓞 F₀)⁰ K) =
      ↑(v.asIdeal ^ h) := by
    rw [Units.val_pow_eq_pow_val, FractionalIdeal.coeIdeal_pow]
  obtain ⟨f, hf0, hspan⟩ := (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mp hmk
  refine ⟨h, f, hh_pos, hf0, hspan, ?_, fun w hwv ↦ ?_⟩
  · rw [v.intValuation_if_neg hf0]
    congr 1
    have hirr : Irreducible (Associates.mk v.asIdeal) :=
      Associates.irreducible_mk.mpr (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
    rw [← hspan, Associates.mk_pow, Associates.count_pow]
    · rw [Associates.count_self hirr, mul_one]
    · exact Associates.mk_ne_zero.mpr v.ne_bot
    · exact hirr
  · rw [HeightOneSpectrum.intValuation_eq_one_iff]
    intro hmem
    have hdvd : w.asIdeal ∣ v.asIdeal ^ h := by
      rw [hspan]; exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
    have hle : v.asIdeal ≤ w.asIdeal :=
      Ideal.le_of_dvd ((Ideal.prime_of_isPrime w.ne_bot w.isPrime).dvd_of_dvd_pow hdvd)
    exact hwv (HeightOneSpectrum.ext ((v.isMaximal.eq_of_le w.isMaximal.ne_top hle).symm))

/-- Existence of an element of exact `v`-adic order `k` in `𝓞 F₀`. -/
theorem exists_elem_exact_val (F₀ : Type u) [Field F₀] [NumberField F₀]
    (v : HeightOneSpectrum (𝓞 F₀)) (k : ℕ) :
    ∃ a : 𝓞 F₀, a ∈ v.asIdeal ^ k ∧ a ∉ v.asIdeal ^ (k + 1) := by
  have hlt : v.asIdeal ^ (k + 1) < v.asIdeal ^ k :=
    lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ k)) fun heq ↦
      v.isMaximal.ne_top (mul_left_cancel₀ (pow_ne_zero k v.ne_bot)
        (by rw [← pow_succ, heq, Ideal.mul_top]))
  exact IsConcreteLE.exists_of_lt hlt

/-- Finite Chinese remainder theorem for pairwise coprime ideals over a commutative ring. -/
theorem crt_finset_ideal {R : Type u} [CommRing R] {ι : Type*} (T : Finset ι)
    (I : ι → Ideal R) (hcop : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → IsCoprime (I i) (I j))
    (a : ι → R) :
    ∃ y : R, ∀ i ∈ T, y - a i ∈ I i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert i₀ T' hi₀ ih =>
    obtain ⟨y', hy'⟩ := ih fun i hi j hj hij ↦
      hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hcop_prod : IsCoprime (I i₀) (∏ j ∈ T', I j) := IsCoprime.prod_right fun j hj ↦
      hcop i₀ (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (fun h ↦ hi₀ (h ▸ hj))
    obtain ⟨u, hu, t, ht, hut⟩ := Ideal.isCoprime_iff_exists.mp hcop_prod
    refine ⟨u * y' + t * a i₀, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · rw [show u * y' + t * a j - a j = u * (y' - a j) by linear_combination a j * hut]
      exact (I j).mul_mem_right _ hu
    · rw [show u * y' + t * a i₀ - a j = (y' - a j) + t * (a i₀ - y') by
        linear_combination y' * hut]
      exact (I j).add_mem (hy' j hj')
        ((I j).mul_mem_right _ (Ideal.le_of_dvd (Finset.dvd_prod_of_mem I hj') ht))

private theorem intValuation_eq_exp_neg_of_mem_not_mem {R : Type u} [CommRing R]
    [IsDedekindDomain R] (w : HeightOneSpectrum R) {y : R} {k : ℕ}
    (hin : y ∈ w.asIdeal ^ k) (hout : y ∉ w.asIdeal ^ (k + 1)) :
    w.intValuation y = WithZero.exp (-(k : ℤ)) := by
  have hy0 : y ≠ 0 := fun h0 ↦ hout (h0 ▸ (w.asIdeal ^ (k + 1)).zero_mem)
  have hle : w.intValuation y ≤ WithZero.exp (-(k : ℤ)) :=
    (w.intValuation_le_pow_iff_mem y k).mpr hin
  have hgt : WithZero.exp (-((k + 1 : ℕ) : ℤ)) < w.intValuation y :=
    lt_of_not_ge fun h ↦ hout ((w.intValuation_le_pow_iff_mem y (k + 1)).mp h)
  have hy_ne : w.intValuation y ≠ 0 := HeightOneSpectrum.intValuation_ne_zero w y hy0
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp hy_ne
  have hexp : w.intValuation y = WithZero.exp (Multiplicative.toAdd u) := hu.symm
  rw [hexp] at hle hgt ⊢
  rw [WithZero.exp_le_exp] at hle
  rw [WithZero.exp_lt_exp] at hgt
  exact congrArg WithZero.exp (by push_cast at hgt; omega)

private theorem exists_sInteger_val_cancel (F₀ : Type u) [Field F₀] [NumberField F₀]
    (T : Finset (HeightOneSpectrum (𝓞 F₀))) (e : HeightOneSpectrum (𝓞 F₀) → ℕ) :
    ∃ x : (T : Set (HeightOneSpectrum (𝓞 F₀))).integer F₀,
      ∀ w ∈ T, w.valuation F₀ (x : F₀) = WithZero.exp ((e w : ℤ)) := by
  classical
  choose h_of f_of hh_pos _ _ hval_eq hval_ne using exists_prime_pow_principal F₀
  let g : 𝓞 F₀ := ∏ w ∈ T, f_of w ^ e w
  have hval_g : ∀ u : HeightOneSpectrum (𝓞 F₀),
      u.intValuation g =
        if u ∈ T then WithZero.exp (-((h_of u * e u : ℕ) : ℤ)) else 1 := fun u ↦ by
    change u.intValuation (∏ w ∈ T, f_of w ^ e w) = _
    rw [map_prod]
    by_cases huT : u ∈ T
    · rw [ite_eq_left huT, Finset.prod_eq_single u]
      · rw [map_pow, hval_eq u, ← WithZero.exp_nsmul]; congr 1; push_cast; ring
      · intro w _ hwu; rw [map_pow, hval_ne w u hwu.symm, one_pow]
      · intro h; exact False.elim (h huT)
    · rw [ite_eq_right huT, Finset.prod_eq_one]
      intro w hwT
      rw [map_pow, hval_ne w u (fun h ↦ huT (h ▸ hwT)), one_pow]
  let k : HeightOneSpectrum (𝓞 F₀) → ℕ := fun w ↦ (h_of w - 1) * e w
  choose a ha_in ha_out using fun w ↦ exists_elem_exact_val F₀ w (k w)
  have hcop : ∀ w₁ ∈ T, ∀ w₂ ∈ T, w₁ ≠ w₂ →
      IsCoprime (w₁.asIdeal ^ (k w₁ + 1)) (w₂.asIdeal ^ (k w₂ + 1)) := fun w₁ _ w₂ _ hne ↦
    (Ideal.isCoprime_iff_sup_eq.mpr
      (w₁.isMaximal.coprime_of_ne w₂.isMaximal (fun h ↦ hne (HeightOneSpectrum.ext h)))).pow
  obtain ⟨y, hy⟩ := crt_finset_ideal T (fun w ↦ w.asIdeal ^ (k w + 1)) hcop a
  have hy_val : ∀ w ∈ T, w.intValuation y = WithZero.exp (-(k w : ℤ)) := fun w hwT ↦ by
    have hin : y ∈ w.asIdeal ^ k w := by
      have h1 := (w.asIdeal ^ k w).add_mem
        (Ideal.pow_le_pow_right (Nat.le_succ _) (hy w hwT)) (ha_in w)
      simpa using h1
    have hout : y ∉ w.asIdeal ^ (k w + 1) := fun hmem ↦
      ha_out w (by simpa using (w.asIdeal ^ (k w + 1)).sub_mem hmem (hy w hwT))
    exact intValuation_eq_exp_neg_of_mem_not_mem w hin hout
  let xF : F₀ := algebraMap (𝓞 F₀) F₀ y / algebraMap (𝓞 F₀) F₀ g
  refine ⟨⟨xF, fun u huT ↦ ?_⟩, fun w hwT ↦ ?_⟩
  · change u.valuation F₀ (algebraMap (𝓞 F₀) F₀ y / algebraMap (𝓞 F₀) F₀ g) ≤ 1
    rw [map_div₀, u.valuation_of_algebraMap, u.valuation_of_algebraMap, hval_g u,
      ite_eq_right (fun h ↦ huT (Finset.mem_coe.mpr h)), div_one]
    exact u.intValuation_le_one y
  · change w.valuation F₀ (algebraMap (𝓞 F₀) F₀ y / algebraMap (𝓞 F₀) F₀ g) = _
    rw [map_div₀, w.valuation_of_algebraMap, w.valuation_of_algebraMap, hy_val w hwT,
      hval_g w, ite_eq_left hwT, ← WithZero.exp_sub]
    congr 1
    have hk_eq : ((k w : ℕ) : ℤ) = ((h_of w : ℤ) - 1) * (e w : ℤ) := by
      dsimp only [k]; rw [Nat.cast_mul, Nat.cast_sub (hh_pos w), Nat.cast_one]
    rw [hk_eq, Nat.cast_mul]; ring

private theorem exists_sUnit_clear_denom (F₀ : Type u) [Field F₀] [NumberField F₀]
    (T : Finset (HeightOneSpectrum (𝓞 F₀))) (a : (T : Set (HeightOneSpectrum (𝓞 F₀))).integer F₀)
    (m : ℕ) :
    ∃ s : ((T : Set (HeightOneSpectrum (𝓞 F₀))).integer F₀)ˣ,
      (∀ w : HeightOneSpectrum (𝓞 F₀), w.valuation F₀ ((s : F₀) * (a : F₀)) ≤ 1) ∧
      (∀ w ∈ T, w.valuation F₀ ((s : F₀) * (a : F₀)) ≤ WithZero.exp (-(m : ℤ))) := by
  classical
  choose h_of f_of hh_pos hf_ne _ hval_eq hval_ne using exists_prime_pow_principal F₀
  have hex_k : ∀ w ∈ T, ∃ k : ℕ,
      WithZero.exp (-((h_of w * k : ℕ) : ℤ)) * w.valuation F₀ (a : F₀) ≤
        WithZero.exp (-(m : ℤ)) := fun w _ ↦ by
    by_cases ha0 : (a : F₀) = 0
    · exact ⟨0, by rw [ha0, map_zero, mul_zero]; exact zero_le⟩
    · have hva0 : w.valuation F₀ (a : F₀) ≠ 0 := (Valuation.ne_zero_iff (w.valuation F₀)).mpr ha0
      obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp hva0
      let n : ℤ := Multiplicative.toAdd u
      have hn : w.valuation F₀ (a : F₀) = WithZero.exp n := hu.symm
      refine ⟨Int.toNat (n + (m : ℤ)), ?_⟩
      rw [hn, ← WithZero.exp_add]
      apply WithZero.exp_le_exp.mpr
      have hh1 : 1 ≤ (h_of w : ℤ) := by exact_mod_cast hh_pos w
      have hk_ge : n + (m : ℤ) ≤ (Int.toNat (n + (m : ℤ)) : ℤ) := by omega
      have hmul : (Int.toNat (n + (m : ℤ)) : ℤ) ≤
          (h_of w : ℤ) * (Int.toNat (n + (m : ℤ)) : ℤ) := by
        have hk0 : (0 : ℤ) ≤ (Int.toNat (n + (m : ℤ)) : ℤ) := Nat.cast_nonneg _
        nlinarith
      push_cast; linarith
  choose k_of hk_of using fun w : {w // w ∈ T} ↦ hex_k w.1 w.2
  let sInt : 𝓞 F₀ := ∏ w : {w // w ∈ T}, f_of w.1 ^ k_of w
  have hsInt_ne : sInt ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero _ (hf_ne w.1)
  have hs_val : ∀ u : HeightOneSpectrum (𝓞 F₀),
      u.intValuation sInt =
        if hu : u ∈ T then WithZero.exp (-((h_of u * k_of ⟨u, hu⟩ : ℕ) : ℤ)) else 1 := fun u ↦ by
    change u.intValuation (∏ w : {w // w ∈ T}, f_of w.1 ^ k_of w) = _
    rw [map_prod]
    by_cases hu : u ∈ T
    · rw [dite_eq_left hu, Finset.prod_eq_single ⟨u, hu⟩]
      · rw [map_pow, hval_eq u, ← WithZero.exp_nsmul]; congr 1; push_cast; ring
      · intro w _ hwu
        rw [map_pow, hval_ne w.1 u (fun h ↦ hwu (Subtype.ext h.symm)), one_pow]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · rw [dite_eq_right hu, Finset.prod_eq_one]
      intro w _
      rw [map_pow, hval_ne w.1 u (fun h ↦ hu (h ▸ w.2)), one_pow]
  let s : ((T : Set (HeightOneSpectrum (𝓞 F₀))).integer F₀)ˣ :=
    { val := ⟨algebraMap (𝓞 F₀) F₀ sInt, fun u _ ↦ by
        rw [u.valuation_of_algebraMap]; exact u.intValuation_le_one sInt⟩
      inv := ⟨(algebraMap (𝓞 F₀) F₀ sInt)⁻¹, fun u hu ↦ by
        rw [map_inv₀, u.valuation_of_algebraMap, hs_val u,
          dite_eq_right (fun h ↦ hu (Finset.mem_coe.mpr h)), inv_one]⟩
      val_inv := Subtype.ext (mul_inv_cancel₀
        ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₀) F₀)).mpr hsInt_ne))
      inv_val := Subtype.ext (inv_mul_cancel₀
        ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F₀) F₀)).mpr hsInt_ne)) }
  refine ⟨s, fun w ↦ ?_, fun w hwT ↦ ?_⟩
  · change w.valuation F₀ (algebraMap (𝓞 F₀) F₀ sInt * (a : F₀)) ≤ 1
    rw [map_mul, w.valuation_of_algebraMap, hs_val w]
    by_cases hw : w ∈ T
    · rw [dite_eq_left hw]
      exact (hk_of ⟨w, hw⟩).trans (by
        rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by omega))
    · rw [dite_eq_right hw, one_mul]; exact a.2 w (fun h ↦ hw (Finset.mem_coe.mp h))
  · change w.valuation F₀ (algebraMap (𝓞 F₀) F₀ sInt * (a : F₀)) ≤ WithZero.exp (-(m : ℤ))
    rw [map_mul, w.valuation_of_algebraMap, hs_val w, dite_eq_left hwT]; exact hk_of ⟨w, hwT⟩

private theorem map_ringHom_mem_elem {R S : Type u} [CommRing R] [CommRing S] {N : ℕ}
    (φ : R →+* S) {g : Matrix.SpecialLinearGroup (Fin N) R} (hg : g ∈ elemSubgroup N R) :
    Matrix.SpecialLinearGroup.map φ g ∈ elemSubgroup N S := by
  rw [IntegralK2Torsion.mem_elemSubgroup_iff_toGL] at hg ⊢
  have hle : (TauCeti.elementarySubgroup (Fin N) R).map (Matrix.GeneralLinearGroup.map φ) ≤
      TauCeti.elementarySubgroup (Fin N) S := by
    rw [Subgroup.map_le_iff_le_comap, TauCeti.elementarySubgroup_le_iff]
    intro i j hij r
    rw [Subgroup.mem_comap, TauCeti.map_transvectionUnit]
    exact TauCeti.transvectionUnit_mem_elementarySubgroup hij (φ r)
  exact hle ⟨g.toGL, hg, Units.ext rfl⟩

private theorem slPairEmbed_mem_elem_of_mem {R : Type u} [CommRing R] {N : ℕ} (hN : 2 ≤ N)
    {B : Matrix.SpecialLinearGroup (Fin 2) R} (hB : B ∈ elemSubgroup 2 R) :
    slPairEmbed hN R B ∈ elemSubgroup N R := by
  rw [IntegralK2Torsion.mem_elemSubgroup_iff_toGL] at hB ⊢
  have hst : (slPairEmbed hN R B).toGL = TauCeti.stabilizeGL R hN B.toGL := by
    let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hN))
    ext i j
    change (Matrix.reindex e e (Matrix.fromBlocks B.1 0 0 1)) i j = _
    rw [TauCeti.coe_stabilizeGL_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    have hinv : ∀ k : Fin N, e.symm k =
        if hk : (k : ℕ) < 2 then Sum.inl ⟨k.1, hk⟩ else Sum.inr ⟨k.1 - 2, by omega⟩ := fun k ↦ by
      split_ifs with hk
      · rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp [e])
      · rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp [e]; omega)
    rw [hinv i, hinv j]
    by_cases hi : (i : ℕ) < 2
    · by_cases hj : (j : ℕ) < 2
      · simp [hi, hj]
      · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simp [hi, hj, hij]
    · by_cases hj : (j : ℕ) < 2
      · have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
        simp [hi, hj, hij]
      · by_cases hij : i = j
        · subst hij; simp [hi]
        · have hi2 : 2 ≤ i.1 := by omega
          have hj2 : 2 ≤ j.1 := by omega
          have hne : (⟨i.1 - 2, by omega⟩ : Fin (N - 2)) ≠ ⟨j.1 - 2, by omega⟩ := fun h ↦ by
            have hv : i.1 - 2 = j.1 - 2 := congrArg Fin.val h
            exact hij (Fin.ext (by omega))
          simp [hi, hj, hij, hne]
  rw [hst]
  exact TauCeti.map_stabilizeGL_elementarySubgroup_le hN ⟨B.toGL, hB, rfl⟩

/-- **Bass–Milnor–Serre Elementary Generation for `S`-Integers (`4 ≤ N`)**: for every number field
`F₀`, finite set of height-one primes `T`, and rank `4 ≤ N`, `SL_N(T.integer F₀)` is generated by
elementary transvections (`\label{thm:gqk2-tbs-sinteger-elem}`). -/
theorem elemSubgroup_sInteger_eq_top (F₀ : Type) [Field F₀] [NumberField F₀]
    (T : Finset (HeightOneSpectrum (𝓞 F₀))) {N : ℕ} (hN : 4 ≤ N) :
    elemSubgroup N ((T : Set (HeightOneSpectrum (𝓞 F₀))).integer F₀) = ⊤ := by
  let R := (T : Set (HeightOneSpectrum (𝓞 F₀))).integer F₀
  have hBass : HasBassStab R := DedekindRowReduction.bass_stable_two R
  obtain ⟨hNorm, hPair, _⟩ := WhiteheadMennicke.normal_pair_comm_of_hasBassStab R hBass hN
  let _ : (elemSubgroup N R).Normal := hNorm
  rw [Subgroup.eq_top_iff']
  intro g
  obtain ⟨A, hAg⟩ := hPair g
  let eb := slPairEmbed (by omega : 2 ≤ N) R
  suffices hA : eb A ∈ elemSubgroup N R by
    simpa [eb, mul_assoc] using (elemSubgroup N R).mul_mem hAg hA
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have htr2 : ∀ {i j : Fin 2} (hij : i ≠ j) (r : R),
      steinbergToSpecial 2 R (steinbergGenOf 2 R hij r) ∈ elemSubgroup 2 R := fun hij r ↦
    mem_elemSubgroup.mpr ⟨steinbergGenOf 2 R hij r, rfl⟩
  let tr2 : ∀ {i j : Fin 2}, i ≠ j → R → Matrix.SpecialLinearGroup (Fin 2) R :=
    fun hij r ↦ steinbergToSpecial 2 R (steinbergGenOf 2 R hij r)
  have htr2_val : ∀ {i j : Fin 2} (hij : i ≠ j) (r : R),
      (tr2 hij r).1 = 1 + Matrix.single i j r := fun hij r ↦ steinbergToSpecial_gen 2 R hij r
  have hunit01 : ∀ (B : Matrix.SpecialLinearGroup (Fin 2) R),
      IsUnit (B.1 0 1) → B ∈ elemSubgroup 2 R := fun B ⟨u, hu⟩ ↦ by
    have hdet : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 :=
      (Matrix.det_fin_two B.1).symm.trans B.2
    let L₁ := tr2 h01.symm (-B.1 1 1 * (u⁻¹ : Rˣ))
    let L₂ := tr2 h01 (B.1 0 0 * (u : R))
    let W := tr2 h01 (u : R) * tr2 h01.symm (-(u⁻¹ : Rˣ)) * tr2 h01 (u : R)
    have hW_mem : W ∈ elemSubgroup 2 R := (elemSubgroup 2 R).mul_mem
      ((elemSubgroup 2 R).mul_mem (htr2 h01 _) (htr2 h01.symm _)) (htr2 h01 _)
    have heq : L₂ * (L₁ * B) = W := by
      apply Subtype.ext; apply Matrix.ext; intro i j
      have hcu : -B.1 1 1 * (u⁻¹ : Rˣ) * B.1 0 0 + B.1 1 0 = -(u⁻¹ : Rˣ) := by
        have h1 : (u : R) * (-B.1 1 1 * (u⁻¹ : Rˣ) * B.1 0 0 + B.1 1 0) = -1 := by
          calc (u : R) * (-B.1 1 1 * (u⁻¹ : Rˣ) * B.1 0 0 + B.1 1 0)
              = (u : R) * B.1 1 0 - ((u : R) * (u⁻¹ : Rˣ)) * (B.1 0 0 * B.1 1 1) := by ring
            _ = B.1 0 1 * B.1 1 0 - B.1 0 0 * B.1 1 1 := by rw [Units.mul_inv, one_mul, hu]
            _ = -1 := by linear_combination -hdet
        calc -B.1 1 1 * (u⁻¹ : Rˣ) * B.1 0 0 + B.1 1 0
            = ((u⁻¹ : Rˣ) : R) * ((u : R) * (-B.1 1 1 * (u⁻¹ : Rˣ) * B.1 0 0 + B.1 1 0)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = -(u⁻¹ : Rˣ) := by rw [h1]; ring
      have hdu : -B.1 1 1 * (u⁻¹ : Rˣ) * (u : R) + B.1 1 1 = 0 := by
        calc -B.1 1 1 * (u⁻¹ : Rˣ) * (u : R) + B.1 1 1
            = -B.1 1 1 * ((u⁻¹ : Rˣ) * (u : R)) + B.1 1 1 := by ring
          _ = 0 := by rw [Units.inv_mul]; ring
      simp only [L₁, L₂, W, Matrix.SpecialLinearGroup.coe_mul, htr2_val, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      fin_cases i <;> fin_cases j <;>
        simp only [← hu, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
          and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add,
          one_mul, mul_one]
      · rw [hcu]
        calc B.1 0 0 + B.1 0 0 * (u : R) * -(u⁻¹ : Rˣ)
            = B.1 0 0 - B.1 0 0 * ((u : R) * (u⁻¹ : Rˣ)) := by ring
          _ = 0 := by rw [Units.mul_inv]; ring
          _ = 1 - (u : R) * (u⁻¹ : Rˣ) := by rw [Units.mul_inv]; ring
          _ = 1 + (u : R) * -(u⁻¹ : Rˣ) := by ring
      · rw [hdu, mul_zero, add_zero]
        calc (u : R) = (u : R) + (1 - (u : R) * (u⁻¹ : Rˣ)) * (u : R) := by rw [Units.mul_inv]; ring
          _ = (1 + (u : R) * -(u⁻¹ : Rˣ)) * (u : R) + (u : R) := by ring
      · exact hcu
      · rw [hdu]
        calc (0 : R) = 1 - (u⁻¹ : Rˣ) * (u : R) := by rw [Units.inv_mul]; ring
          _ = -(u⁻¹ : Rˣ) * (u : R) + 1 := by ring
    have hB : B = L₁⁻¹ * (L₂⁻¹ * W) := by
      calc B = L₁⁻¹ * (L₂⁻¹ * (L₂ * (L₁ * B))) := by group
        _ = L₁⁻¹ * (L₂⁻¹ * W) := by rw [heq]
    rw [hB]
    exact (elemSubgroup 2 R).mul_mem ((elemSubgroup 2 R).inv_mem (htr2 h01.symm _))
      ((elemSubgroup 2 R).mul_mem ((elemSubgroup 2 R).inv_mem (htr2 h01 _)) hW_mem)
  have hmul01 : ∀ (B : Matrix.SpecialLinearGroup (Fin 2) R) (u : Rˣ),
      ∃ B' : Matrix.SpecialLinearGroup (Fin 2) R,
        B'.1 0 0 = B.1 0 0 ∧ B'.1 0 1 = B.1 0 1 * (u : R) ∧
        (eb B ∈ elemSubgroup N R ↔ eb B' ∈ elemSubgroup N R) := fun B u ↦ by
    let U : Matrix.SpecialLinearGroup (Fin 2) R :=
      ⟨Matrix.of ![![B.1 0 0, (u : R)], ![-(u⁻¹ : Rˣ), 0]], by
        rw [Matrix.det_fin_two]; simp [Units.mul_inv]⟩
    have hU : eb U ∈ elemSubgroup N R :=
      slPairEmbed_mem_elem_of_mem (by omega) (hunit01 U ⟨u, rfl⟩)
    obtain ⟨B', h00, h01', hrel⟩ := WhiteheadMennicke.mennicke_row_mul_mod_elem R hBass hN B U rfl
    refine ⟨B', h00, h01', ⟨fun hB ↦ ?_, fun hB' ↦ ?_⟩⟩
    · have := (elemSubgroup N R).mul_mem ((elemSubgroup N R).inv_mem hrel)
        ((elemSubgroup N R).mul_mem hB hU)
      simpa [eb, mul_assoc] using this
    · have := (elemSubgroup N R).mul_mem ((elemSubgroup N R).mul_mem hrel hB')
        ((elemSubgroup N R).inv_mem hU)
      simpa [eb, mul_assoc] using this
  let W0 : Matrix.SpecialLinearGroup (Fin 2) R := tr2 h01 1 * tr2 h01.symm (-1) * tr2 h01 1
  have hW0_mem : eb W0 ∈ elemSubgroup N R := slPairEmbed_mem_elem_of_mem (by omega)
    ((elemSubgroup 2 R).mul_mem ((elemSubgroup 2 R).mul_mem (htr2 h01 1) (htr2 h01.symm (-1)))
      (htr2 h01 1))
  have hW0_val : W0.1 = Matrix.of ![![0, 1], ![-1, 0]] := by
    apply Matrix.ext; intro i j
    simp only [W0, Matrix.SpecialLinearGroup.coe_mul, htr2_val, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    fin_cases i <;> fin_cases j <;> simp
  have hW0_inv : W0⁻¹.1 = Matrix.of ![![0, -1], ![1, 0]] := by
    have hmul : W0.1 * Matrix.of ![![0, -1], ![1, 0]] = 1 := by
      rw [hW0_val]; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hEq : W0⁻¹ = ⟨Matrix.of ![![0, -1], ![1, 0]], by
        rw [Matrix.det_fin_two]; simp⟩ :=
      inv_eq_of_mul_eq_one_right (Subtype.ext hmul)
    exact congrArg Subtype.val hEq
  by_cases ha0 : A.1 0 0 = 0
  · have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 :=
      (Matrix.det_fin_two A.1).symm.trans A.2
    rw [ha0, zero_mul, zero_sub] at hdet
    exact slPairEmbed_mem_elem_of_mem (by omega)
      (hunit01 A (isUnit_iff_exists_inv.mpr ⟨-A.1 1 0, by linear_combination hdet⟩))
  · obtain ⟨s₁, hs₁_int, _⟩ := exists_sUnit_clear_denom F₀ T (A.1 0 0) 0
    obtain ⟨A₁', _, hA₁'_01, hA₁'_iff⟩ := hmul01 (A * W0) s₁
    let A₁ := A₁' * W0⁻¹
    have hA_iff_A₁ : eb A ∈ elemSubgroup N R ↔ eb A₁ ∈ elemSubgroup N R := by
      have hmulW : ∀ (X : Matrix.SpecialLinearGroup (Fin 2) R),
          eb X ∈ elemSubgroup N R ↔ eb (X * W0) ∈ elemSubgroup N R := fun X ↦ by
        rw [map_mul]
        exact ⟨fun h ↦ (elemSubgroup N R).mul_mem h hW0_mem,
          fun h ↦ by
            simpa [mul_assoc] using (elemSubgroup N R).mul_mem h
              ((elemSubgroup N R).inv_mem hW0_mem)⟩
      rw [hmulW A, hA₁'_iff, hmulW A₁, show A₁ * W0 = A₁' by simp [A₁]]
    rw [hA_iff_A₁]
    have hA₁_00 : A₁.1 0 0 = (s₁ : R) * A.1 0 0 := by
      have h1 : A₁.1 0 0 = A₁'.1 0 1 := by
        change (A₁'.1 * W0⁻¹.1) 0 0 = _; rw [hW0_inv]; simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h2 : (A * W0).1 0 1 = A.1 0 0 := by
        change (A.1 * W0.1) 0 1 = _; rw [hW0_val]; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h1, hA₁'_01, h2, mul_comm]
    have ha₁_int : ∀ w : HeightOneSpectrum (𝓞 F₀), w.valuation F₀ ((A₁.1 0 0 : R) : F₀) ≤ 1 := by
      rw [hA₁_00]; exact hs₁_int
    obtain ⟨a₁Int, ha₁Int_coe⟩ :=
      HeightOneSpectrum.mem_integers_of_valuation_le_one F₀ ((A₁.1 0 0 : R) : F₀) ha₁_int
    have ha₁Int_ne : a₁Int ≠ 0 := fun h0 ↦ ha0 <| by
      have h1 : ((s₁ : R) * A.1 0 0 : R) = 0 := Subtype.ext (by
        rw [← hA₁_00, ← ha₁Int_coe, h0, map_zero]; rfl)
      simpa using congrArg (fun x : R ↦ (s₁⁻¹ : Rˣ) * x) h1
    let e : HeightOneSpectrum (𝓞 F₀) → ℕ := fun w ↦
      (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {a₁Int})).factors
    obtain ⟨s₂, _, hs₂_deep⟩ := exists_sUnit_clear_denom F₀ T (A₁.1 0 1) (T.sup e + 1)
    obtain ⟨A₂, hA₂_00, hA₂_01, hA₂_iff⟩ := hmul01 A₁ s₂
    rw [hA₂_iff]
    obtain ⟨xR, hxR⟩ := exists_sInteger_val_cancel F₀ T e
    let A₃ := A₂ * tr2 h01 xR
    suffices hA₃ : eb A₃ ∈ elemSubgroup N R by
      have htrN : eb (tr2 h01 xR) ∈ elemSubgroup N R :=
        slPairEmbed_mem_elem_of_mem (by omega) (htr2 h01 xR)
      simpa [A₃, map_mul, mul_assoc] using
        (elemSubgroup N R).mul_mem hA₃ ((elemSubgroup N R).inv_mem htrN)
    have hA₃_00 : A₃.1 0 0 = A₁.1 0 0 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, htr2_val]
      simp [Matrix.mul_apply, Matrix.one_apply, hA₂_00]
    have hA₃_01 : A₃.1 0 1 = A₁.1 0 0 * xR + (s₂ : R) * A₁.1 0 1 := by
      rw [Matrix.SpecialLinearGroup.coe_mul, htr2_val]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply,
        Matrix.single_apply, Fin.isValue, zero_ne_one, and_self, false_and, ↓reduceIte,
        add_zero, zero_add, mul_one, hA₂_00, hA₂_01]
      ring
    have hb₃_val_T : ∀ w ∈ T, w.valuation F₀ ((A₃.1 0 1 : R) : F₀) = 1 := fun w hwT ↦ by
      have hxa : w.valuation F₀ (((A₁.1 0 0 : R) : F₀) * (xR : F₀)) = 1 := by
        rw [map_mul, hxR w hwT, ← ha₁Int_coe, w.valuation_of_algebraMap,
          w.intValuation_if_neg ha₁Int_ne, ← WithZero.exp_add]
        change WithZero.exp (-(e w : ℤ) + (e w : ℤ)) = 1
        rw [neg_add_cancel, WithZero.exp_zero]
      have hsb_lt : w.valuation F₀ ((s₂ : F₀) * ((A₁.1 0 1 : R) : F₀)) < 1 :=
        (hs₂_deep w hwT).trans_lt (by
          rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by omega))
      have heq : ((A₃.1 0 1 : R) : F₀) = ((A₁.1 0 0 : R) : F₀) * (xR : F₀) +
          (s₂ : F₀) * ((A₁.1 0 1 : R) : F₀) := congrArg Subtype.val hA₃_01
      rw [heq, Valuation.map_add_of_distinct_val _ (ne_of_gt (hxa ▸ hsb_lt)),
        max_eq_left (hxa ▸ hsb_lt.le), hxa]
    have hb₃_int : ∀ w : HeightOneSpectrum (𝓞 F₀),
        w.valuation F₀ ((A₃.1 0 1 : R) : F₀) ≤ 1 := fun w ↦ by
      by_cases hwT : w ∈ T
      · rw [hb₃_val_T w hwT]
      · exact (A₃.1 0 1).2 w (fun h ↦ hwT (Finset.mem_coe.mp h))
    obtain ⟨b₃Int, hb₃Int_coe⟩ :=
      HeightOneSpectrum.mem_integers_of_valuation_le_one F₀ ((A₃.1 0 1 : R) : F₀) hb₃_int
    have hcop_int : IsCoprime a₁Int b₃Int := by
      rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
      by_contra hne_top
      obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal _ hne_top
      have ha_m : a₁Int ∈ 𝔪 := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a₁Int))
      have hb_m : b₃Int ∈ 𝔪 := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self b₃Int))
      let w : HeightOneSpectrum (𝓞 F₀) :=
        ⟨𝔪, h𝔪_max.isPrime, fun hb ↦ ha₁Int_ne (by simpa [hb] using ha_m)⟩
      have hw_not_T : w ∉ T := fun hwT ↦ by
        have hv1 := hb₃_val_T w hwT
        rw [← hb₃Int_coe, w.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_eq_one_iff] at hv1
        exact hv1 hb_m
      have h1 : w.valuation F₀ ((A₃.1 0 0 : R) : F₀) < 1 := by
        rw [hA₃_00, ← ha₁Int_coe, w.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_lt_one_iff_dvd]
        exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha_m)
      have h2 : w.valuation F₀ ((A₃.1 0 1 : R) : F₀) < 1 := by
        rw [← hb₃Int_coe, w.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_dvd]
        exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hb_m)
      have hlt1 : w.valuation F₀ (((A₃.1 0 0 * A₃.1 1 1 - A₃.1 0 1 * A₃.1 1 0 : R) : F₀)) < 1 := by
        change w.valuation F₀ (((A₃.1 0 0 : R) : F₀) * ((A₃.1 1 1 : R) : F₀) -
            ((A₃.1 0 1 : R) : F₀) * ((A₃.1 1 0 : R) : F₀)) < 1
        refine (Valuation.map_sub (w.valuation F₀) _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul]
          have hb1 := (A₃.1 1 1).2 w (fun h ↦ hw_not_T (Finset.mem_coe.mp h))
          exact (mul_le_mul' le_rfl hb1).trans_lt (by simpa only [mul_one] using h1)
        · rw [map_mul]
          have hb0 := (A₃.1 1 0).2 w (fun h ↦ hw_not_T (Finset.mem_coe.mp h))
          exact (mul_le_mul' le_rfl hb0).trans_lt (by simpa only [mul_one] using h2)
      have hdet3 : A₃.1 0 0 * A₃.1 1 1 - A₃.1 0 1 * A₃.1 1 0 = 1 :=
        (Matrix.det_fin_two A₃.1).symm.trans A₃.2
      rw [hdet3, OneMemClass.coe_one, map_one] at hlt1
      exact lt_irrefl _ hlt1
    obtain ⟨d₀, c₀', hdc⟩ := hcop_int
    let M₀ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F₀) :=
      ⟨Matrix.of ![![a₁Int, b₃Int], ![-c₀', d₀]], by
        rw [Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination hdc⟩
    let ι : 𝓞 F₀ →+* R := intLocHom (𝓞 F₀) F₀ (T : Set (HeightOneSpectrum (𝓞 F₀)))
    have hM₀_R : eb (Matrix.SpecialLinearGroup.map ι M₀) ∈ elemSubgroup N R := by
      have hcomm : eb (Matrix.SpecialLinearGroup.map ι M₀) =
          Matrix.SpecialLinearGroup.map ι (slPairEmbed (by omega : 2 ≤ N) (𝓞 F₀) M₀) := by
        apply Subtype.ext; apply Matrix.ext; intro i j
        change (Matrix.reindex _ _ (Matrix.fromBlocks (M₀.1.map ι) 0 0 1)) i j =
          ι ((Matrix.reindex _ _ (Matrix.fromBlocks M₀.1 0 0 1)) i j)
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
        cases (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (by omega : 2 ≤ N)))).symm i <;>
        cases (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (by omega : 2 ≤ N)))).symm j <;>
        simp [Matrix.one_apply, apply_ite ι]
      rw [hcomm]
      exact map_ringHom_mem_elem ι (by rw [SpecialK1Trivial.elemSubgroup_eq_top F₀ hN]; trivial)
    let M₀R := Matrix.SpecialLinearGroup.map ι M₀
    have hrow0 : M₀R.1 0 0 = A₃.1 0 0 ∧ M₀R.1 0 1 = A₃.1 0 1 :=
      ⟨Subtype.ext (by rw [hA₃_00, ← ha₁Int_coe]; rfl),
       Subtype.ext (by rw [← hb₃Int_coe]; rfl)⟩
    let U := A₃ * M₀R⁻¹
    have hU_mem : U ∈ elemSubgroup 2 R := by
      have hdM := (Matrix.det_fin_two M₀R.1).symm.trans M₀R.2
      have hMinv : M₀R⁻¹.1 =
          Matrix.of ![![M₀R.1 1 1, -M₀R.1 0 1], ![-M₀R.1 1 0, M₀R.1 0 0]] := by
        have hmul : M₀R.1 *
            Matrix.of ![![M₀R.1 1 1, -M₀R.1 0 1], ![-M₀R.1 1 0, M₀R.1 0 0]] = 1 := by
          apply Matrix.ext; intro p q; fin_cases p <;> fin_cases q <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two]
          · linear_combination hdM
          · ring
          · ring
          · linear_combination hdM
        have hEq : M₀R⁻¹ = ⟨Matrix.of ![![M₀R.1 1 1, -M₀R.1 0 1], ![-M₀R.1 1 0, M₀R.1 0 0]], by
            rw [Matrix.det_fin_two]; simp; linear_combination hdM⟩ :=
          inv_eq_of_mul_eq_one_right (Subtype.ext hmul)
        exact congrArg Subtype.val hEq
      have hU_eq : U = tr2 h01.symm (A₃.1 1 0 * M₀R.1 1 1 - A₃.1 1 1 * M₀R.1 1 0) := by
        have hdA := (Matrix.det_fin_two A₃.1).symm.trans A₃.2
        apply Subtype.ext; apply Matrix.ext; intro i j
        rw [Matrix.SpecialLinearGroup.coe_mul, hMinv, htr2_val]
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;>
          dsimp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply]
        · rw [Matrix.one_apply_eq, Matrix.single_apply, ite_eq_right (by decide), add_zero,
            ← hrow0.1, ← hrow0.2]; linear_combination hdM
        · rw [Matrix.one_apply_ne (by decide), Matrix.single_apply, ite_eq_right (by decide),
            add_zero, ← hrow0.1, ← hrow0.2]; ring
        · rw [Matrix.one_apply_ne (by decide), Matrix.single_apply, ite_eq_left ⟨rfl, rfl⟩]; ring
        · rw [Matrix.one_apply_eq, Matrix.single_apply, ite_eq_right (by decide), add_zero,
            hrow0.1, hrow0.2]; linear_combination hdA
      rw [hU_eq]; exact htr2 h01.symm _
    rw [show A₃ = U * M₀R by simp [U], map_mul]
    exact (elemSubgroup N R).mul_mem (slPairEmbed_mem_elem_of_mem (by omega) hU_mem) hM₀_R

end SIntegerElementary

/-! ### 2. Explicit Equivariant Bar Bicomplex, Shapiro Reduction, and Natural Staircase -/

section BarBicomplex

/-- A semi-simplicial `G`-set (`\label{def:gqk2-tbs-simpgset}`). -/
structure SimpGSet (G : Type u) [Group G] where
  /-- Type of `p`-simplices. -/
  X : ℕ → Type u
  /-- `G`-action on `p`-simplices. -/
  instAct : ∀ p, MulAction G (X p)
  /-- `i`-th face map `X (p + 1) → X p`. -/
  face : ∀ p, Fin (p + 2) → X (p + 1) → X p
  face_smul : ∀ p i (g : G) (x : X (p + 1)), face p i (g • x) = g • face p i x
  face_comp : ∀ p (a b : Fin (p + 2)), a ≤ b → ∀ x : X (p + 2),
    face p b (face (p + 1) a.castSucc x) = face p a (face (p + 1) b.succ x)

attribute [local instance] SimpGSet.instAct

/-- Vertical bar differential `∂₁ : (G × X →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ)`. -/
@[expose] def vD1 {G X : Type u} [Group G] [MulAction G X] : (G × X →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ) :=
  Finsupp.lsum ℤ fun gx ↦ Finsupp.lsingle (gx.1⁻¹ • gx.2) - Finsupp.lsingle gx.2

/-- Vertical bar differential `∂₂ : ((G × G) × X →₀ ℤ) →ₗ[ℤ] (G × X →₀ ℤ)`. -/
@[expose] def vD2 {G X : Type u} [Group G] [MulAction G X] :
    ((G × G) × X →₀ ℤ) →ₗ[ℤ] (G × X →₀ ℤ) :=
  Finsupp.lsum ℤ fun p ↦
    Finsupp.lsingle (p.1.2, p.1.1⁻¹ • p.2) - Finsupp.lsingle (p.1.1 * p.1.2, p.2) +
      Finsupp.lsingle (p.1.1, p.2)

lemma vD1_single {G X : Type u} [Group G] [MulAction G X] (g : G) (x : X) (n : ℤ) :
    vD1 (Finsupp.single (g, x) n) = Finsupp.single (g⁻¹ • x) n - Finsupp.single x n := by
  simp [vD1]

lemma vD2_single {G X : Type u} [Group G] [MulAction G X]
    (g₁ g₂ : G) (x : X) (n : ℤ) :
    vD2 (Finsupp.single ((g₁, g₂), x) n) =
      Finsupp.single (g₂, g₁⁻¹ • x) n - Finsupp.single (g₁ * g₂, x) n +
        Finsupp.single (g₁, x) n := by
  simp [vD2]

lemma vD1_vD2 {G X : Type u} [Group G] [MulAction G X] (c : (G × G) × X →₀ ℤ) :
    vD1 (vD2 c) = 0 := by
  have hc : (vD1 (G := G) (X := X)).comp vD2 = 0 := Finsupp.lhom_ext fun ⟨⟨g₁, g₂⟩, x⟩ n ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, vD2_single,
      map_add, map_sub, vD1_single, _root_.mul_inv_rev, mul_smul]; abel
  exact DFunLike.congr_fun hc c

/-- Horizontal augmentation `ε : (α × X →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ)`. -/
@[expose]
def hAug {α X : Type u} : (α × X →₀ ℤ) →ₗ[ℤ] (α →₀ ℤ) :=
  Finsupp.lsum ℤ fun p ↦ Finsupp.lsingle p.1

/-- Horizontal alternating face differential `(α × K.X (p+1) →₀ ℤ) →ₗ[ℤ] (α × K.X p →₀ ℤ)`. -/
@[expose]
def hFace {G α : Type u} [Group G] (K : SimpGSet G) (p : ℕ) :
    (α × K.X (p + 1) →₀ ℤ) →ₗ[ℤ] (α × K.X p →₀ ℤ) :=
  Finsupp.lsum ℤ fun q ↦
    ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.lsingle (q.1, K.face p i q.2)

/-- Degree-`0` horizontal alternating face differential `(K.X (p+1) →₀ ℤ) →ₗ[ℤ] (K.X p →₀ ℤ)`. -/
@[expose]
def hFace0 {G : Type u} [Group G] (K : SimpGSet G) (p : ℕ) :
    (K.X (p + 1) →₀ ℤ) →ₗ[ℤ] (K.X p →₀ ℤ) :=
  Finsupp.lsum ℤ fun x ↦
    ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.lsingle (K.face p i x)

lemma hAug_single {α X : Type u} (a : α) (x : X) (n : ℤ) :
    hAug (Finsupp.single (a, x) n) = Finsupp.single a n := by simp [hAug]

lemma hFace_single {G α : Type u} [Group G] (K : SimpGSet G) (p : ℕ)
    (a : α) (x : K.X (p + 1)) (n : ℤ) :
    hFace K p (Finsupp.single (a, x) n) =
      ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (a, K.face p i x) n := by
  simp [hFace]

lemma hFace0_single {G : Type u} [Group G] (K : SimpGSet G) (p : ℕ)
    (x : K.X (p + 1)) (n : ℤ) :
    hFace0 K p (Finsupp.single x n) =
      ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (K.face p i x) n := by
  simp [hFace0]

lemma hAug_hFace_zero {G α : Type u} [Group G] (K : SimpGSet G)
    (c : α × K.X 1 →₀ ℤ) : hAug (hFace K 0 c) = 0 := by
  have hc : (hAug (α := α) (X := K.X 0)).comp (hFace K 0) = 0 :=
    Finsupp.lhom_ext fun ⟨a, x⟩ n ↦ by simp [hFace_single, Fin.sum_univ_two, hAug_single]
  exact DFunLike.congr_fun hc c

lemma hFace_hFace {G α : Type u} [Group G] (K : SimpGSet G) (p : ℕ)
    (c : α × K.X (p + 2) →₀ ℤ) : hFace K p (hFace K (p + 1) c) = 0 := by
  have hc : (hFace (α := α) K p).comp (hFace K (p + 1)) = 0 := Finsupp.lhom_ext fun ⟨a, x⟩ n ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply, hFace_single,
      map_sum, map_zsmul]
    let f : Fin (p + 3) → Fin (p + 2) → (α × K.X p →₀ ℤ) := fun i j ↦
      ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) • Finsupp.single (a, K.face p j (K.face (p + 1) i x)) n
    have hsum : (∑ i : Fin (p + 3), ((-1 : ℤ) ^ (i : ℕ)) •
        ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          Finsupp.single (a, K.face p j (K.face (p + 1) i x)) n) =
        ∑ q : Fin (p + 3) × Fin (p + 2), f q.1 q.2 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, ← pow_add]
    rw [hsum]
    let S₁ := Finset.univ.filter fun q : Fin (p + 3) × Fin (p + 2) ↦ (q.1 : ℕ) ≤ (q.2 : ℕ)
    let S₂ := Finset.univ.filter fun q : Fin (p + 3) × Fin (p + 2) ↦ (q.2 : ℕ) < (q.1 : ℕ)
    rw [← show S₁ ∪ S₂ = Finset.univ by ext q; simp [S₁, S₂]; omega,
      Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    have hneg : ∑ q ∈ S₁, f q.1 q.2 = -(∑ q ∈ S₂, f q.1 q.2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun q hq ↦ (q.2.succ, ⟨q.1.1, by
          have := (Finset.mem_filter.mp hq).2; omega⟩))
        (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hq).2; dsimp; omega⟩)
        (fun q₁ _ q₂ _ h ↦ Prod.ext (Fin.ext (congrArg (fun r ↦ r.2.1) h))
          (Fin.succ_inj.mp (congrArg Prod.fst h)))
        (fun q hq ↦ ⟨(q.2.castSucc, ⟨q.1.1 - 1, by have := (Finset.mem_filter.mp hq).2; omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hq).2; dsimp; omega⟩,
          Prod.ext (Fin.ext (by have := (Finset.mem_filter.mp hq).2; dsimp; omega)) (Fin.ext rfl)⟩)
        (fun q hq ↦ ?_)
      have hfc := K.face_comp p ⟨q.1.1, by have := (Finset.mem_filter.mp hq).2; omega⟩ q.2
        (Finset.mem_filter.mp hq).2 x
      dsimp only [f]
      rw [show (⟨q.1.1, _⟩ : Fin (p + 2)).castSucc = q.1 from Fin.ext rfl] at hfc
      rw [hfc, ← neg_smul, show (q.2.succ : ℕ) + q.1.1 = (q.1.1 + q.2.1) + 1 by simp; omega,
        pow_succ, mul_neg_one, neg_neg]
    rw [hneg, neg_add_cancel]
  exact DFunLike.congr_fun hc c

lemma barD2_hAug {G X : Type u} [Group G] [MulAction G X] (c : (G × G) × X →₀ ℤ) :
    Group.barD₂ G (hAug c) = hAug (vD2 c) := by
  have hc : (Group.barD₂ G).comp (hAug (α := G × G) (X := X)) = hAug.comp vD2 :=
    Finsupp.lhom_ext fun ⟨⟨g₁, g₂⟩, x⟩ n ↦ by simp [hAug_single, vD2_single, Group.barD₂_single]
  exact DFunLike.congr_fun hc c

lemma vD1_hFace_eq {G : Type u} [Group G] (K : SimpGSet G) (p : ℕ)
    (c : G × K.X (p + 1) →₀ ℤ) :
    vD1 (hFace K p c) = hFace0 K p (vD1 c) := by
  have hc : (vD1 (G := G) (X := K.X p)).comp (hFace K p) = (hFace0 K p).comp vD1 :=
    Finsupp.lhom_ext fun ⟨g, x⟩ n ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, hFace_single, vD1_single, map_sum,
        map_zsmul, map_sub, hFace0_single, K.face_smul, Finset.sum_sub_distrib, smul_sub]
  exact DFunLike.congr_fun hc c

lemma vD2_hFace_eq {G : Type u} [Group G] (K : SimpGSet G) (p : ℕ)
    (c : (G × G) × K.X (p + 1) →₀ ℤ) :
    vD2 (hFace K p c) = hFace K p (vD2 c) := by
  have hc : (vD2 (G := G) (X := K.X p)).comp (hFace K p) = (hFace K p).comp vD2 :=
    Finsupp.lhom_ext fun ⟨⟨g₁, g₂⟩, x⟩ n ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, hFace_single, vD2_single, map_sum,
        map_zsmul, map_add, map_sub, K.face_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        smul_add, smul_sub]
  exact DFunLike.congr_fun hc c

lemma hFace0_hFace0 {G : Type u} [Group G] (K : SimpGSet G) (p : ℕ)
    (c : K.X (p + 2) →₀ ℤ) : hFace0 K p (hFace0 K (p + 1) c) = 0 := by
  let e : ∀ q, (K.X q →₀ ℤ) →ₗ[ℤ] (PUnit × K.X q →₀ ℤ) :=
    fun _ ↦ Finsupp.lmapDomain ℤ ℤ (fun x ↦ (PUnit.unit, x))
  have hcomm : ∀ q u, e q (hFace0 K q u) = hFace K q (e (q + 1) u) := fun q u ↦ by
    have hc : (e q).comp (hFace0 K q) = (hFace K q).comp (e (q + 1)) :=
      Finsupp.lhom_ext fun x n ↦ by simp [e, hFace0_single, hFace_single, map_sum]
    exact DFunLike.congr_fun hc u
  have h1 : e p (hFace0 K p (hFace0 K (p + 1) c)) = 0 := by
    rw [hcomm p, hcomm (p + 1), hFace_hFace]
  have h2 := congrArg (Finsupp.lmapDomain ℤ ℤ (Prod.snd : PUnit × K.X p → K.X p)) h1
  rw [map_zero] at h2
  change Finsupp.mapDomain Prod.snd
      (Finsupp.mapDomain (fun x ↦ (PUnit.unit, x)) (hFace0 K p (hFace0 K (p + 1) c))) = 0 at h2
  rw [← Finsupp.mapDomain_comp] at h2
  simpa [Function.comp_def] using h2

/-- Degree-`1` Shapiro reduction on a `G`-set `X` (`\label{prop:gqk2-tbs-shapiro}`). -/
theorem shapiro_q1_reduce {G X : Type u} [Group G] [MulAction G X]
    (rep : X → X) (sec : X → G) (hsec : ∀ x, sec x • rep x = x)
    (z : G × X →₀ ℤ) (hz : vD1 z = 0) :
    let h : G → X → G := fun g x ↦ (sec (g⁻¹ • x))⁻¹ * g⁻¹ * sec x
    z - Finsupp.lsum ℤ
        (fun gx : G × X ↦ Finsupp.lsingle (R := ℤ) ((h gx.1 gx.2)⁻¹, rep gx.2)) z ∈
      LinearMap.range (vD2 (G := G) (X := X)) := by
  intro h
  let W : (G × X →₀ ℤ) →ₗ[ℤ] ((G × G) × X →₀ ℤ) :=
    Finsupp.lsum ℤ fun gx ↦
      Finsupp.lsingle (R := ℤ) ((gx.1, sec (gx.1⁻¹ • gx.2)), gx.2) -
        Finsupp.lsingle (R := ℤ) ((sec gx.2, (h gx.1 gx.2)⁻¹), gx.2)
  let θ : (X →₀ ℤ) →ₗ[ℤ] (G × X →₀ ℤ) :=
    Finsupp.lsum ℤ fun y ↦ Finsupp.lsingle (R := ℤ) (sec y, y)
  let R : (G × X →₀ ℤ) →ₗ[ℤ] (G × X →₀ ℤ) :=
    Finsupp.lsum ℤ fun gx : G × X ↦ Finsupp.lsingle (R := ℤ) ((h gx.1 gx.2)⁻¹, rep gx.2)
  have hcomp : vD2.comp W = LinearMap.id - R + θ.comp vD1 :=
    Finsupp.lhom_ext fun ⟨g, x⟩ n ↦ by
      simp only [LinearMap.coe_comp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
        Function.comp_apply, W, θ, R, Finsupp.lsum_single, Finsupp.lsingle_apply, map_sub,
        vD2_single, vD1_single]
      have hsec_inv : (sec x)⁻¹ • x = rep x := by
        calc (sec x)⁻¹ • x = (sec x)⁻¹ • (sec x • rep x) := by rw [hsec x]
          _ = rep x := inv_smul_smul (sec x) (rep x)
      rw [show g * sec (g⁻¹ • x) = sec x * (h g x)⁻¹ by dsimp only [h]; group, hsec_inv]; abel
  refine ⟨W z, ?_⟩
  have hbdry := DFunLike.congr_fun hcomp z
  simp only [LinearMap.coe_comp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    Function.comp_apply, hz, map_zero, add_zero] at hbdry
  exact hbdry

/-- Degree-`2` Shapiro reduction for a central-extension transgression on a `G`-set `X`
(`\label{prop:gqk2-tbs-shapiro}`). -/
theorem shapiro_q2_transgression {G X E : Type u} [Group G] [MulAction G X] [DecidableEq X]
    [Group E] {p : E →* G} (hp : p.IsCentralExtension) (sE : G → E) (hsE : ∀ g, p (sE g) = g)
    (rep : X → X) (sec : X → G) (hrep : ∀ (g : G) (x : X), rep (g • x) = rep x)
    (z : (G × G) × X →₀ ℤ) (hz : vD2 z = 0) :
    let h : G → X → G := fun g x ↦ (sec (g⁻¹ • x))⁻¹ * g⁻¹ * sec x
    let zH : (G × G) × X →₀ ℤ :=
      Finsupp.lsum ℤ (fun q : (G × G) × X ↦
        Finsupp.lsingle (R := ℤ) (((h q.1.1 q.2)⁻¹, (h q.1.2 (q.1.1⁻¹ • q.2))⁻¹), rep q.2)) z
    (∀ r : X, Group.barD₂ G (Finsupp.lsum ℤ (fun q : (G × G) × X ↦
        if rep q.2 = r then
          Finsupp.lsingle (R := ℤ) ((h q.1.1 q.2)⁻¹, (h q.1.2 (q.1.1⁻¹ • q.2))⁻¹)
        else 0) z) = 0) ∧
      @MonoidHom.IsCentralExtension.sectionChainMap G _ E _ p hp sE hsE (hAug z) =
        @MonoidHom.IsCentralExtension.sectionChainMap G _ E _ p hp sE hsE (hAug zH) := by
  let _ : CommGroup ↥p.ker := hp.kerCommGroup
  intro h zH
  have hh_mul : ∀ g₁ g₂ x, (h g₁ x)⁻¹ * (h g₂ (g₁⁻¹ • x))⁻¹ = (h (g₁ * g₂) x)⁻¹ := fun g₁ g₂ x ↦ by
    dsimp only [h]; rw [show g₂⁻¹ • g₁⁻¹ • x = (g₁ * g₂)⁻¹ • x by rw [_root_.mul_inv_rev, mul_smul]]
    group
  constructor
  · intro r
    let Lr : ((G × G) × X →₀ ℤ) →ₗ[ℤ] (G × G →₀ ℤ) :=
      Finsupp.lsum ℤ fun q : (G × G) × X ↦
        if rep q.2 = r then
          Finsupp.lsingle (R := ℤ) ((h q.1.1 q.2)⁻¹, (h q.1.2 (q.1.1⁻¹ • q.2))⁻¹)
        else 0
    let θr : (G × X →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ) :=
      Finsupp.lsum ℤ fun gx ↦ if rep gx.2 = r then Finsupp.lsingle (R := ℤ) (h gx.1 gx.2)⁻¹ else 0
    have hcomp : (Group.barD₂ G).comp Lr = θr.comp vD2 :=
      Finsupp.lhom_ext fun ⟨⟨g₁, g₂⟩, x⟩ n ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, Lr, θr, Finsupp.lsum_single,
          vD2_single, map_add, map_sub, hrep g₁⁻¹ x]
        split_ifs with hxr <;> simp [Group.barD₂_single, hh_mul]
    have hev := DFunLike.congr_fun hcomp z
    simpa [Lr, hz] using hev
  · let d : G × X → ↥p.ker := fun gx ↦
      ⟨sE (sec gx.2) * sE (h gx.1 gx.2)⁻¹ * (sE (sec (gx.1⁻¹ • gx.2)))⁻¹ * (sE gx.1)⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, hsE, hsE, hsE, hsE]
        dsimp only [h]; group⟩
    let δ : (G × X →₀ ℤ) →+ Additive ↥p.ker :=
      Finsupp.liftAddHom fun gx ↦ zmultiplesHom (Additive ↥p.ker) (Additive.ofMul (d gx))
    let ΦH : ((G × G) × X →₀ ℤ) →ₗ[ℤ] ((G × G) × X →₀ ℤ) :=
      Finsupp.lsum ℤ fun q : (G × G) × X ↦
        Finsupp.lsingle (R := ℤ) (((h q.1.1 q.2)⁻¹, (h q.1.2 (q.1.1⁻¹ • q.2))⁻¹), rep q.2)
    have hcomp : (hp.sectionChainMap sE hsE).comp hAug.toAddMonoidHom -
        (hp.sectionChainMap sE hsE).comp (hAug.comp ΦH).toAddMonoidHom =
        -(δ.comp vD2.toAddMonoidHom) := by
      refine Finsupp.addHom_ext' fun ⟨⟨g₁, g₂⟩, x⟩ ↦ AddMonoidHom.ext_int ?_
      change hp.sectionChainMap sE hsE (hAug (Finsupp.single ((g₁, g₂), x) 1)) -
          hp.sectionChainMap sE hsE (hAug (ΦH (Finsupp.single ((g₁, g₂), x) 1))) =
        -(δ (vD2 (Finsupp.single ((g₁, g₂), x) 1)))
      simp only [ΦH, Finsupp.lsum_single, Finsupp.lsingle_apply, hAug_single,
        hp.sectionChainMap_single_one, vD2_single, map_add, map_sub, δ,
        Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
      apply Additive.toMul.injective; apply Subtype.ext
      simp only [toMul_sub, toMul_neg, toMul_add, toMul_ofMul, div_eq_mul_inv, Subgroup.coe_mul,
        Subgroup.coe_inv, MonoidHom.IsCentralExtension.coe_sectionFactor]
      let a₁ := (h g₁ x)⁻¹; let a₂ := (h g₂ (g₁⁻¹ • x))⁻¹
      let s₀ := sec x; let s₁ := sec (g₁⁻¹ • x); let s₂ := sec ((g₁ * g₂)⁻¹ • x)
      have hc_d : ∀ q e, Commute (d q : E) e := fun q e ↦
        (Subgroup.mem_center_iff.mp (hp.ker_le_center (d q).2) e).symm
      have hc_fac : ∀ x₁ x₂ e, Commute (sE x₁ * sE x₂ * (sE (x₁ * x₂))⁻¹) e := fun x₁ x₂ e ↦ by
        have h1 := Subgroup.mem_center_iff.mp (hp.ker_le_center
          (MonoidHom.IsCentralExtension.sectionFactor sE hsE x₁ x₂).2) e
        rw [MonoidHom.IsCentralExtension.coe_sectionFactor] at h1
        exact h1.symm
      have hfac_eq : ∀ g y,
          sE g = (d (g, y) : E)⁻¹ * (sE (sec y) * sE (h g y)⁻¹ * (sE (sec (g⁻¹ • y)))⁻¹) :=
        fun g y ↦ by dsimp only [d]; group
      have hgrp : ∀ {d₁ d₂ d₃ x₀ x₁ x₂ y₁ y₂ y₁₂ : E},
          (∀ e, Commute d₁ e) → (∀ e, Commute d₂ e) → (∀ e, Commute d₃ e) →
          Commute (y₁ * y₂ * y₁₂⁻¹) x₀ →
          (d₁⁻¹ * (x₀ * y₁ * x₁⁻¹)) * (d₂⁻¹ * (x₁ * y₂ * x₂⁻¹)) *
              (d₃⁻¹ * (x₀ * y₁₂ * x₂⁻¹))⁻¹ * (y₁ * y₂ * y₁₂⁻¹)⁻¹ =
            (d₂ * d₃⁻¹ * d₁)⁻¹ := by
        intro d₁ d₂ d₃ x₀ x₁ x₂ y₁ y₂ y₁₂ h1 h2 h3 hf
        have h2' := (h2 (x₀ * y₁ * x₁⁻¹)).inv_left.eq
        have h3f := (h3 (y₁ * y₂ * y₁₂⁻¹)⁻¹).eq
        have h32 := (h3 d₂⁻¹).eq
        calc _ = d₁⁻¹ * ((x₀ * y₁ * x₁⁻¹) * d₂⁻¹) * (x₁ * y₂ * x₂⁻¹) *
              ((x₀ * y₁₂ * x₂⁻¹)⁻¹ * d₃) * (y₁ * y₂ * y₁₂⁻¹)⁻¹ := by
                rw [_root_.mul_inv_rev, inv_inv]; group
          _ = d₁⁻¹ * (d₂⁻¹ * (x₀ * y₁ * x₁⁻¹)) * (x₁ * y₂ * x₂⁻¹) *
              (x₀ * y₁₂ * x₂⁻¹)⁻¹ * (d₃ * (y₁ * y₂ * y₁₂⁻¹)⁻¹) := by rw [← h2']; group
          _ = d₁⁻¹ * d₂⁻¹ * (x₀ * (y₁ * y₂ * y₁₂⁻¹) * x₀⁻¹) *
              ((y₁ * y₂ * y₁₂⁻¹)⁻¹ * d₃) := by rw [h3f]; group
          _ = d₁⁻¹ * d₂⁻¹ * d₃ := by rw [← hf.eq]; group
          _ = d₁⁻¹ * (d₃ * d₂⁻¹) := by rw [mul_assoc, ← h32]
          _ = (d₂ * d₃⁻¹ * d₁)⁻¹ := by group
      rw [hfac_eq g₁ x, hfac_eq g₂ (g₁⁻¹ • x), hfac_eq (g₁ * g₂) x,
        show g₂⁻¹ • (g₁⁻¹ • x) = (g₁ * g₂)⁻¹ • x by rw [_root_.mul_inv_rev, mul_smul],
        ← hh_mul g₁ g₂ x]
      exact hgrp (hc_d (g₁, x)) (hc_d (g₂, g₁⁻¹ • x)) (hc_d (g₁ * g₂, x))
        (hc_fac a₁ a₂ (sE s₀))
    have hdiff := DFunLike.congr_fun hcomp z
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, Function.comp_apply, hz, map_zero,
      neg_zero] at hdiff
    exact sub_eq_zero.mp hdiff

/-- Admissibility hypotheses for the chain-level equivariant bar staircase transgression:
vanishing of `H₁(G, ℤ[K.X 0])` and annihilation of `X₀`-supported `2`-cycles under `ψ`
(`\label{def:gqk2-tbs-staircase}`). -/
@[expose]
def IsStaircaseAdmissible {G : Type u} [Group G] (K : SimpGSet G)
    {Q : Type u} [AddCommGroup Q] (ψ : Group.SchurMultiplier G →+ Q) : Prop :=
  (∀ y : G × K.X 0 →₀ ℤ, vD1 y = 0 → y ∈ LinearMap.range (vD2 (G := G) (X := K.X 0))) ∧
  (∀ z : (G × G) × K.X 0 →₀ ℤ, (hz : vD2 z = 0) →
    ψ (Group.SchurMultiplier.mk ⟨hAug z, by rw [LinearMap.mem_ker, barD2_hAug, hz, map_zero]⟩) = 0)

private lemma staircase_indep {G : Type u} [Group G] {K : SimpGSet G} {Q : Type u} [AddCommGroup Q]
    {ψ : Group.SchurMultiplier G →+ Q} (hD : IsStaircaseAdmissible K ψ)
    {a : ↥(LinearMap.ker (vD1 (G := G) (X := K.X 1)))}
    {b₁ b₂ : (G × G) × K.X 0 →₀ ℤ} (hb₁ : vD2 b₁ = hFace K 0 a.1)
    (hb₂ : vD2 b₂ = hFace K 0 a.1) :
    ψ (Group.SchurMultiplier.mk ⟨hAug b₁, by
        rw [LinearMap.mem_ker, barD2_hAug, hb₁, hAug_hFace_zero]⟩) =
      ψ (Group.SchurMultiplier.mk ⟨hAug b₂, by
        rw [LinearMap.mem_ker, barD2_hAug, hb₂, hAug_hFace_zero]⟩) := by
  refine sub_eq_zero.mp ?_
  rw [← map_sub, ← map_sub]
  have hsub : (⟨hAug b₁, by rw [LinearMap.mem_ker, barD2_hAug, hb₁, hAug_hFace_zero]⟩ :
      ↥(LinearMap.ker (Group.barD₂ G))) -
      ⟨hAug b₂, by rw [LinearMap.mem_ker, barD2_hAug, hb₂, hAug_hFace_zero]⟩ =
      ⟨hAug (b₁ - b₂), by
        rw [LinearMap.mem_ker, barD2_hAug, map_sub, hb₁, hb₂, sub_self, map_zero]⟩ :=
    Subtype.ext (map_sub hAug b₁ b₂).symm
  rw [hsub]
  exact hD.2 (b₁ - b₂) (by rw [map_sub, hb₁, hb₂, sub_self])

/-- Chain-level staircase transgression homomorphism `ker(vD1(X₁)) →+ Q`
(`\label{def:gqk2-tbs-staircase}`). -/
def staircaseMap {G : Type u} [Group G] {K : SimpGSet G} {Q : Type u} [AddCommGroup Q]
    {ψ : Group.SchurMultiplier G →+ Q} (hD : IsStaircaseAdmissible K ψ) :
    ↥(LinearMap.ker (vD1 (G := G) (X := K.X 1))) →+ Q :=
  let hlift : ∀ a : ↥(LinearMap.ker (vD1 (G := G) (X := K.X 1))),
      ∃ b : (G × G) × K.X 0 →₀ ℤ, vD2 b = hFace K 0 a.1 := fun a ↦
    hD.1 (hFace K 0 a.1) (by rw [vD1_hFace_eq, LinearMap.mem_ker.mp a.2, map_zero])
  { toFun := fun a ↦ ψ (Group.SchurMultiplier.mk ⟨hAug (hlift a).choose, by
      rw [LinearMap.mem_ker, barD2_hAug, (hlift a).choose_spec, hAug_hFace_zero]⟩)
    map_zero' := by
      rw [staircase_indep hD (hlift 0).choose_spec (b₂ := 0) (by simp)]
      have h0 : (⟨hAug (0 : (G × G) × K.X 0 →₀ ℤ), by simp⟩ :
          ↥(LinearMap.ker (Group.barD₂ G))) = 0 := Subtype.ext (map_zero _)
      rw [h0, map_zero, map_zero]
    map_add' := fun a₁ a₂ ↦ by
      have hb₁₂ : vD2 ((hlift a₁).choose + (hlift a₂).choose) = hFace K 0 (a₁ + a₂).1 := by
        rw [map_add, (hlift a₁).choose_spec, (hlift a₂).choose_spec, Submodule.coe_add, map_add]
      rw [staircase_indep hD (hlift (a₁ + a₂)).choose_spec hb₁₂, ← map_add, ← map_add]
      congr 1; exact congrArg Group.SchurMultiplier.mk (Subtype.ext (by simp [map_add])) }

/-- Evaluating `staircaseMap` via any chosen vertical lift `vD2 b = hFace K 0 a`. -/
theorem staircaseMap_apply_of_lift {G : Type u} [Group G] {K : SimpGSet G}
    {Q : Type u} [AddCommGroup Q] {ψ : Group.SchurMultiplier G →+ Q}
    (hD : IsStaircaseAdmissible K ψ) (a : ↥(LinearMap.ker (vD1 (G := G) (X := K.X 1))))
    (b : (G × G) × K.X 0 →₀ ℤ) (hb : vD2 b = hFace K 0 a.1) :
    staircaseMap hD a =
      ψ (Group.SchurMultiplier.mk ⟨hAug b, by
        rw [LinearMap.mem_ker, barD2_hAug, hb, hAug_hFace_zero]⟩) := by
  dsimp only [staircaseMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact staircase_indep hD (hD.1 (hFace K 0 a.1)
    (by rw [vD1_hFace_eq, LinearMap.mem_ker.mp a.2, map_zero])).choose_spec hb

/-- `staircaseMap` vanishes on vertical `2`-boundaries `vD2 c`. -/
theorem staircaseMap_vD2 {G : Type u} [Group G] {K : SimpGSet G}
    {Q : Type u} [AddCommGroup Q] {ψ : Group.SchurMultiplier G →+ Q}
    (hD : IsStaircaseAdmissible K ψ) (c : (G × G) × K.X 1 →₀ ℤ) :
    staircaseMap hD ⟨vD2 c, LinearMap.mem_ker.mpr (vD1_vD2 c)⟩ = 0 := by
  let a : ↥(LinearMap.ker (vD1 (G := G) (X := K.X 1))) :=
    ⟨vD2 c, LinearMap.mem_ker.mpr (vD1_vD2 c)⟩
  rw [staircaseMap_apply_of_lift hD a (hFace K 0 c) (vD2_hFace_eq K 0 c)]
  have h0 : (⟨hAug (hFace K 0 c), by
      rw [LinearMap.mem_ker, barD2_hAug, vD2_hFace_eq, hAug_hFace_zero]⟩ :
      ↥(LinearMap.ker (Group.barD₂ G))) = 0 := Subtype.ext (hAug_hFace_zero K c)
  rw [h0, map_zero, map_zero]

/-- `staircaseMap` vanishes on horizontal boundaries `hFace K 1 w` of vertical `1`-cycles. -/
theorem staircaseMap_hFace {G : Type u} [Group G] {K : SimpGSet G}
    {Q : Type u} [AddCommGroup Q] {ψ : Group.SchurMultiplier G →+ Q}
    (hD : IsStaircaseAdmissible K ψ) (w : G × K.X 2 →₀ ℤ) (hw : vD1 w = 0) :
    staircaseMap hD
      ⟨hFace K 1 w, LinearMap.mem_ker.mpr (by rw [vD1_hFace_eq, hw, map_zero])⟩ = 0 := by
  let a : ↥(LinearMap.ker (vD1 (G := G) (X := K.X 1))) :=
    ⟨hFace K 1 w, LinearMap.mem_ker.mpr (by rw [vD1_hFace_eq, hw, map_zero])⟩
  rw [staircaseMap_apply_of_lift hD a 0 (by rw [map_zero]; exact (hFace_hFace K 0 w).symm)]
  have h0 : (⟨hAug (0 : (G × G) × K.X 0 →₀ ℤ), by simp⟩ :
      ↥(LinearMap.ker (Group.barD₂ G))) = 0 := Subtype.ext (map_zero _)
  rw [h0, map_zero, map_zero]

/-- Surjectivity of `staircaseMap` under degree-`0, 1` augmented acyclicity of `K` and
`H₂(K / G) = 0` (`\label{thm:gqk2-tbs-staircase}`). -/
theorem staircaseMap_surjective {G : Type u} [Group G] {K : SimpGSet G}
    {Q : Type u} [AddCommGroup Q] {ψ : Group.SchurMultiplier G →+ Q}
    (hD : IsStaircaseAdmissible K ψ) (hψ : Function.Surjective ψ) (hne : Nonempty (K.X 0))
    (hacyc1 : ∀ y : K.X 0 →₀ ℤ,
      (Finsupp.lsum ℤ fun _ : K.X 0 ↦ (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) y = 0 →
      y ∈ LinearMap.range (hFace0 K 0))
    (hacyc2 : ∀ u : K.X 1 →₀ ℤ, hFace0 K 0 u = 0 → u ∈ LinearMap.range (hFace0 K 1))
    (hquot2 : ∀ w : K.X 2 →₀ ℤ, hFace0 K 1 w ∈ LinearMap.range (vD1 (G := G) (X := K.X 1)) →
      ∃ (t : K.X 3 →₀ ℤ) (s : G × K.X 2 →₀ ℤ), w - hFace0 K 2 t = vD1 s) :
    Function.Surjective (staircaseMap hD) := by
  classical
  intro q
  obtain ⟨m, rfl⟩ := hψ q
  obtain ⟨z, rfl⟩ := Group.SchurMultiplier.mk_surjective m
  obtain ⟨x₀⟩ := hne
  let liftX0 : (G × G →₀ ℤ) →ₗ[ℤ] ((G × G) × K.X 0 →₀ ℤ) :=
    Finsupp.lsum ℤ fun gg : G × G ↦ Finsupp.lsingle (R := ℤ) (gg, x₀)
  let b : (G × G) × K.X 0 →₀ ℤ := liftX0 z.1
  have hb_aug : hAug b = z.1 := by
    have hc : (hAug (α := G × G) (X := K.X 0)).comp liftX0 = LinearMap.id :=
      Finsupp.lhom_ext fun gg n ↦ by simp [liftX0, hAug_single]
    exact DFunLike.congr_fun hc z.1
  have hrow1 : ∀ g : G, ∃ a_g : K.X 1 →₀ ℤ,
      hFace0 K 0 a_g =
        Finsupp.lsum ℤ
          (fun gx : G × K.X 0 ↦ if gx.1 = g then Finsupp.lsingle (R := ℤ) gx.2 else 0)
          (vD2 b) := fun g ↦ by
    apply hacyc1
    let aug0 : (K.X 0 →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.lsum ℤ fun _ ↦ (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
    let filt : (G × K.X 0 →₀ ℤ) →ₗ[ℤ] (K.X 0 →₀ ℤ) :=
      Finsupp.lsum ℤ fun gx ↦ if gx.1 = g then Finsupp.lsingle (R := ℤ) gx.2 else 0
    have hc : aug0.comp filt = (Finsupp.lapply (R := ℤ) g).comp hAug :=
      Finsupp.lhom_ext fun ⟨g', x⟩ n ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, aug0, filt, Finsupp.lsum_single,
          hAug_single, Finsupp.lapply_apply, Finsupp.single_apply]
        split_ifs with h <;> simp
    have hproj_eq := DFunLike.congr_fun hc (vD2 b)
    change aug0 (filt (vD2 b)) = (hAug (vD2 b)) g at hproj_eq
    rw [hproj_eq, ← barD2_hAug, hb_aug, LinearMap.mem_ker.mp z.2, Finsupp.zero_apply]
  choose a_of ha_of using hrow1
  let suppG : Finset G := (vD2 b).support.image Prod.fst
  let a₀ : G × K.X 1 →₀ ℤ := ∑ g ∈ suppG, Finsupp.lmapDomain ℤ ℤ (fun x ↦ (g, x)) (a_of g)
  have ha₀_face : hFace K 0 a₀ = vD2 b := by
    have hsplit : vD2 b = ∑ g ∈ suppG,
        Finsupp.lmapDomain ℤ ℤ (fun x ↦ (g, x))
          (Finsupp.lsum ℤ
            (fun gx : G × K.X 0 ↦ if gx.1 = g then Finsupp.lsingle (R := ℤ) gx.2 else 0)
            (vD2 b)) := by
      have hinner : ∀ p ∈ (vD2 b).support,
          (∑ g ∈ suppG, Finsupp.lmapDomain ℤ ℤ (fun x ↦ (g, x))
            (Finsupp.lsum ℤ
              (fun gx : G × K.X 0 ↦ if gx.1 = g then Finsupp.lsingle (R := ℤ) gx.2 else 0)
              (Finsupp.single p ((vD2 b) p)))) = Finsupp.single p ((vD2 b) p) := fun p hp ↦ by
        rw [Finset.sum_eq_single p.1]
        · simp [Finsupp.lmapDomain_apply]
        · intro g _ hgp; simp [hgp.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
      calc vD2 b = ∑ p ∈ (vD2 b).support, Finsupp.single p ((vD2 b) p) :=
            (Finsupp.sum_single (vD2 b)).symm
        _ = ∑ p ∈ (vD2 b).support, ∑ g ∈ suppG, Finsupp.lmapDomain ℤ ℤ (fun x ↦ (g, x))
              (Finsupp.lsum ℤ
                (fun gx : G × K.X 0 ↦ if gx.1 = g then Finsupp.lsingle (R := ℤ) gx.2 else 0)
                (Finsupp.single p ((vD2 b) p))) :=
            (Finset.sum_congr rfl hinner).symm
        _ = ∑ g ∈ suppG, ∑ p ∈ (vD2 b).support, Finsupp.lmapDomain ℤ ℤ (fun x ↦ (g, x))
              (Finsupp.lsum ℤ
                (fun gx : G × K.X 0 ↦ if gx.1 = g then Finsupp.lsingle (R := ℤ) gx.2 else 0)
                (Finsupp.single p ((vD2 b) p))) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun g _ ↦ by
            rw [← map_sum, ← map_sum, ← Finsupp.sum, Finsupp.sum_single]
    rw [hsplit, map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← ha_of g]
    have hc : (hFace K 0).comp (Finsupp.lmapDomain ℤ ℤ fun x ↦ (g, x)) =
        (Finsupp.lmapDomain ℤ ℤ fun x ↦ (g, x)).comp (hFace0 K 0) :=
      Finsupp.lhom_ext fun x n ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, hFace_single, hFace0_single, map_sum, map_zsmul]
    exact DFunLike.congr_fun hc (a_of g)
  obtain ⟨w, hw⟩ := hacyc2 (vD1 a₀) (by rw [← vD1_hFace_eq, ha₀_face, vD1_vD2])
  obtain ⟨t, s, hts⟩ := hquot2 w ⟨a₀, hw.symm⟩
  let a : G × K.X 1 →₀ ℤ := a₀ - hFace K 1 s
  have ha_ker : vD1 a = 0 := by
    rw [map_sub, vD1_hFace_eq, ← hts, map_sub, hw, hFace0_hFace0, sub_zero, sub_self]
  refine ⟨⟨a, LinearMap.mem_ker.mpr ha_ker⟩, ?_⟩
  rw [staircaseMap_apply_of_lift hD ⟨a, LinearMap.mem_ker.mpr ha_ker⟩ b
    (by rw [map_sub, ha₀_face, hFace_hFace, sub_zero])]
  congr 1; exact congrArg Group.SchurMultiplier.mk (Subtype.ext hb_aug)

private lemma barD2_lmapDomain {G₁ G₂ : Type u} [Group G₁] [Group G₂] (φ : G₁ →* G₂)
    (z : G₁ × G₁ →₀ ℤ) :
    Group.barD₂ G₂ (Finsupp.lmapDomain ℤ ℤ (fun p : G₁ × G₁ ↦ (φ p.1, φ p.2)) z) =
      Finsupp.lmapDomain ℤ ℤ φ (Group.barD₂ G₁ z) := by
  have hc : (Group.barD₂ G₂).comp
        (Finsupp.lmapDomain ℤ ℤ fun p : G₁ × G₁ ↦ (φ p.1, φ p.2)) =
      (Finsupp.lmapDomain ℤ ℤ φ).comp (Group.barD₂ G₁) :=
    Finsupp.lhom_ext fun ⟨g₁, g₂⟩ n ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Group.barD₂_single, map_add, map_sub, map_mul]
  exact DFunLike.congr_fun hc z

private lemma barD3_lmapDomain {G₁ G₂ : Type u} [Group G₁] [Group G₂] (φ : G₁ →* G₂)
    (w : G₁ × G₁ × G₁ →₀ ℤ) :
    Group.barD₃ G₂ (Finsupp.lmapDomain ℤ ℤ
        (fun t : G₁ × G₁ × G₁ ↦ (φ t.1, φ t.2.1, φ t.2.2)) w) =
      Finsupp.lmapDomain ℤ ℤ (fun p : G₁ × G₁ ↦ (φ p.1, φ p.2)) (Group.barD₃ G₁ w) := by
  have hc : (Group.barD₃ G₂).comp
        (Finsupp.lmapDomain ℤ ℤ fun t : G₁ × G₁ × G₁ ↦ (φ t.1, φ t.2.1, φ t.2.2)) =
      (Finsupp.lmapDomain ℤ ℤ fun p : G₁ × G₁ ↦ (φ p.1, φ p.2)).comp (Group.barD₃ G₁) :=
    Finsupp.lhom_ext fun ⟨a, b, c⟩ n ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Group.barD₃_single, map_add, map_sub, map_mul]
  exact DFunLike.congr_fun hc w

/-- Naturality of `staircaseMap` along equivariant morphisms `(φG, φX, φQ)`
(`\label{thm:gqk2-tbs-staircase}`). -/
theorem staircaseMap_natural {G₁ G₂ : Type u} [Group G₁] [Group G₂]
    {K₁ : SimpGSet G₁} {K₂ : SimpGSet G₂}
    {Q₁ Q₂ : Type u} [AddCommGroup Q₁] [AddCommGroup Q₂]
    {ψ₁ : Group.SchurMultiplier G₁ →+ Q₁} {ψ₂ : Group.SchurMultiplier G₂ →+ Q₂}
    (hD₁ : IsStaircaseAdmissible K₁ ψ₁) (hD₂ : IsStaircaseAdmissible K₂ ψ₂)
    (φG : G₁ →* G₂) (φX : ∀ p, K₁.X p → K₂.X p)
    (hφ_smul : ∀ p g x, φX p (g • x) = φG g • φX p x)
    (hφ_face : ∀ p i x, φX p (K₁.face p i x) = K₂.face p i (φX (p + 1) x))
    (φQ : Q₁ →+ Q₂)
    (hψ : ∀ z : ↥(LinearMap.ker (Group.barD₂ G₁)),
      φQ (ψ₁ (Group.SchurMultiplier.mk z)) =
        ψ₂ (Group.SchurMultiplier.mk ⟨Finsupp.lmapDomain ℤ ℤ (fun p ↦ (φG p.1, φG p.2)) z.1, by
          rw [LinearMap.mem_ker, barD2_lmapDomain, LinearMap.mem_ker.mp z.2, map_zero]⟩))
    (a : ↥(LinearMap.ker (vD1 (G := G₁) (X := K₁.X 1)))) :
    let mapA : (G₁ × K₁.X 1 →₀ ℤ) →ₗ[ℤ] (G₂ × K₂.X 1 →₀ ℤ) :=
      Finsupp.lmapDomain ℤ ℤ fun gx ↦ (φG gx.1, φX 1 gx.2)
    φQ (staircaseMap hD₁ a) =
      staircaseMap hD₂ ⟨mapA a.1, by
        rw [LinearMap.mem_ker]
        have hc : (vD1 (G := G₂) (X := K₂.X 1)).comp mapA =
            (Finsupp.lmapDomain ℤ ℤ (φX 1)).comp vD1 :=
          Finsupp.lhom_ext fun ⟨g, x⟩ n ↦ by
            simp only [LinearMap.coe_comp, Function.comp_apply, mapA, Finsupp.lmapDomain_apply,
              Finsupp.mapDomain_single, vD1_single, map_sub, hφ_smul, map_inv]
        have hev := DFunLike.congr_fun hc a.1
        change vD1 (mapA a.1) = Finsupp.lmapDomain ℤ ℤ (φX 1) (vD1 a.1) at hev
        rw [hev, LinearMap.mem_ker.mp a.2, map_zero]⟩ := by
  intro mapA
  obtain ⟨b, hb⟩ := hD₁.1 (hFace K₁ 0 a.1)
    (by rw [vD1_hFace_eq, LinearMap.mem_ker.mp a.2, map_zero])
  let mapB : ((G₁ × G₁) × K₁.X 0 →₀ ℤ) →ₗ[ℤ] ((G₂ × G₂) × K₂.X 0 →₀ ℤ) :=
    Finsupp.lmapDomain ℤ ℤ fun q ↦ ((φG q.1.1, φG q.1.2), φX 0 q.2)
  let mapM : (G₁ × K₁.X 0 →₀ ℤ) →ₗ[ℤ] (G₂ × K₂.X 0 →₀ ℤ) :=
    Finsupp.lmapDomain ℤ ℤ fun gx ↦ (φG gx.1, φX 0 gx.2)
  have hmapB : vD2 (mapB b) = hFace K₂ 0 (mapA a.1) := by
    have h1 : (vD2 (G := G₂) (X := K₂.X 0)).comp mapB = mapM.comp vD2 :=
      Finsupp.lhom_ext fun ⟨⟨g₁, g₂⟩, x⟩ n ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, mapB, mapM, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, vD2_single, map_add, map_sub, hφ_smul, map_inv, map_mul]
    have h2 : (hFace K₂ 0).comp mapA = mapM.comp (hFace K₁ 0) :=
      Finsupp.lhom_ext fun ⟨g, x⟩ n ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, mapA, mapM, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, hFace_single, map_sum, map_zsmul, hφ_face]
    calc vD2 (mapB b) = mapM (vD2 b) := DFunLike.congr_fun h1 b
      _ = mapM (hFace K₁ 0 a.1) := by rw [hb]
      _ = hFace K₂ 0 (mapA a.1) := (DFunLike.congr_fun h2 a.1).symm
  let a₂ : ↥(LinearMap.ker (vD1 (G := G₂) (X := K₂.X 1))) :=
    ⟨mapA a.1, by
      rw [LinearMap.mem_ker]
      have hc : (vD1 (G := G₂) (X := K₂.X 1)).comp mapA =
          (Finsupp.lmapDomain ℤ ℤ (φX 1)).comp vD1 :=
        Finsupp.lhom_ext fun ⟨g, x⟩ n ↦ by
          simp only [LinearMap.coe_comp, Function.comp_apply, mapA, Finsupp.lmapDomain_apply,
            Finsupp.mapDomain_single, vD1_single, map_sub, hφ_smul, map_inv]
      have hev := DFunLike.congr_fun hc a.1
      change vD1 (mapA a.1) = Finsupp.lmapDomain ℤ ℤ (φX 1) (vD1 a.1) at hev
      rw [hev, LinearMap.mem_ker.mp a.2, map_zero]⟩
  rw [staircaseMap_apply_of_lift hD₁ a b hb, staircaseMap_apply_of_lift hD₂ a₂ (mapB b) hmapB, hψ]
  congr 1; apply congrArg Group.SchurMultiplier.mk; apply Subtype.ext
  have h3 : (Finsupp.lmapDomain ℤ ℤ fun p : G₁ × G₁ ↦ (φG p.1, φG p.2)).comp
      (hAug (α := G₁ × G₁) (X := K₁.X 0)) = hAug.comp mapB :=
    Finsupp.lhom_ext fun ⟨⟨g₁, g₂⟩, x⟩ n ↦ by simp [mapB, hAug_single]
  exact DFunLike.congr_fun h3 b

end BarBicomplex

/-! ### 3. Stable `K₂` Schur Transgression and Congruence Kernel of `SteinbergGroup` -/

section SchurK2Bridge

/-- Surjective stem projection
`SteinbergGroup R →* StableGeneralLinearGroup.elementarySubgroup R`. -/
@[expose]
def toStableElem (R : Type u) [Ring R] :
    SteinbergGroup R →* TauCeti.StableGeneralLinearGroup.elementarySubgroup R :=
  (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).codRestrict _ fun x ↦
    PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL R ▸ ⟨x, rfl⟩

/-- `toStableElem R` is a stem central extension for every ring `R`
(`\label{prop:gqk2-tbs-schur}`). -/
theorem isStemExtension_toStableElem (R : Type u) [Ring R] :
    (toStableElem R).IsStemExtension := by
  refine ⟨⟨fun ⟨g, hg⟩ ↦ ?_, fun x hx ↦ ?_⟩, ?_⟩
  · obtain ⟨s, hs⟩ := PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL R ▸ hg
    exact ⟨s, Subtype.ext hs⟩
  · have hker : x ∈ (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).ker :=
      MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))
    rwa [← PaperLib.Algebra.KTheory.SteinbergGroup.ker_toStableGL_eq_center R]
  · rw [PaperLib.Algebra.KTheory.SteinbergGroup.commutator_eq_top R]; exact le_top

/-- Functoriality of `Group.SchurMultiplier` along a group homomorphism `φ : G₁ →* G₂`. -/
@[expose]
def schurMap {G₁ G₂ : Type u} [Group G₁] [Group G₂] (φ : G₁ →* G₂) :
    Group.SchurMultiplier G₁ →+ Group.SchurMultiplier G₂ :=
  let liftKer : ↥(LinearMap.ker (Group.barD₂ G₁)) →ₗ[ℤ] ↥(LinearMap.ker (Group.barD₂ G₂)) :=
    ((Finsupp.lmapDomain ℤ ℤ (fun p : G₁ × G₁ ↦ (φ p.1, φ p.2))).comp
      (LinearMap.ker (Group.barD₂ G₁)).subtype).codRestrict _ fun z ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, barD2_lmapDomain,
        LinearMap.mem_ker.mp z.2, map_zero]
  (Submodule.liftQ _ (Group.SchurMultiplier.mk.comp liftKer) fun z hz ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Group.SchurMultiplier.mk_eq_zero_iff]
    obtain ⟨w, hw⟩ := hz
    refine ⟨Finsupp.lmapDomain ℤ ℤ (fun t : G₁ × G₁ × G₁ ↦ (φ t.1, φ t.2.1, φ t.2.2)) w, ?_⟩
    rw [barD3_lmapDomain, hw]; rfl).toAddMonoidHom

lemma schurMap_mk {G₁ G₂ : Type u} [Group G₁] [Group G₂] (φ : G₁ →* G₂)
    (z : ↥(LinearMap.ker (Group.barD₂ G₁))) :
    schurMap φ (Group.SchurMultiplier.mk z) =
      Group.SchurMultiplier.mk ⟨Finsupp.lmapDomain ℤ ℤ (fun p ↦ (φ p.1, φ p.2)) z.1, by
        rw [LinearMap.mem_ker, barD2_lmapDomain, LinearMap.mem_ker.mp z.2, map_zero]⟩ := by
  dsimp only [schurMap]
  have hmk : Group.SchurMultiplier.mk z = Submodule.Quotient.mk z := by
    rw [Group.SchurMultiplier.mk_def]; rfl
  rw [hmk]
  rfl

/-- Canonical surjective Schur transgression `M(E(R)) →+ Additive (K₂(R))`
(`\label{def:gqk2-tbs-schur}`). -/
@[expose]
def stableElemSchurToK2 (R : Type u) [Ring R] :
    Group.SchurMultiplier (TauCeti.StableGeneralLinearGroup.elementarySubgroup R) →+
      Additive (PaperLib.Algebra.KTheory.AlgebraicK2 R) :=
  let hp := (isStemExtension_toStableElem R).toIsCentralExtension
  let _ : CommGroup ↥(toStableElem R).ker := hp.kerCommGroup
  let toK2 : ↥(toStableElem R).ker →* PaperLib.Algebra.KTheory.AlgebraicK2 R :=
    { toFun := fun k ↦
        ⟨k.1, MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp k.2))⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  (MonoidHom.toAdditive (toK2.comp hp.schurTransgression)).comp
    { toFun := fun x ↦ Additive.ofMul (Multiplicative.ofAdd x)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

/-- Surjectivity of `stableElemSchurToK2 R` for every ring `R` (`\label{prop:gqk2-tbs-schur}`). -/
theorem stableElemSchurToK2_surjective (R : Type u) [Ring R] :
    Function.Surjective (stableElemSchurToK2 R) := by
  have _ : Group.IsPerfect (TauCeti.StableGeneralLinearGroup.elementarySubgroup R) :=
    PaperLib.Algebra.KTheory.SteinbergGroup.isPerfect_elementarySubgroup R
  intro y
  let z : PaperLib.Algebra.KTheory.AlgebraicK2 R := Additive.toMul y
  have hz : z.1 ∈ (toStableElem R).ker :=
    MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp z.2))
  obtain ⟨m, hm⟩ := (isStemExtension_toStableElem R).surjective_schurTransgression ⟨z.1, hz⟩
  refine ⟨Multiplicative.toAdd m, Additive.toMul.injective (Subtype.ext ?_)⟩
  change (((isStemExtension_toStableElem R).toIsCentralExtension.schurTransgression m :
    ↥(toStableElem R).ker) : PaperLib.Algebra.KTheory.SteinbergGroup R) = z.1
  exact congrArg Subtype.val hm

/-- Evaluation of `stableElemSchurToK2 R` via any section `s` of `toStableElem R`. -/
theorem stableElemSchurToK2_apply_mk {R : Type u} [Ring R]
    (s : TauCeti.StableGeneralLinearGroup.elementarySubgroup R → SteinbergGroup R)
    (hs : ∀ g, toStableElem R (s g) = g)
    (z : ↥(LinearMap.ker (Group.barD₂ (TauCeti.StableGeneralLinearGroup.elementarySubgroup R)))) :
    let hp := (isStemExtension_toStableElem R).toIsCentralExtension
    ((Additive.toMul (stableElemSchurToK2 R (Group.SchurMultiplier.mk z)) :
        PaperLib.Algebra.KTheory.AlgebraicK2 R) : PaperLib.Algebra.KTheory.SteinbergGroup R) =
      ((Additive.toMul (@MonoidHom.IsCentralExtension.sectionChainMap _ _ _ _ _ hp s hs z.1) :
        ↥(toStableElem R).ker) : PaperLib.Algebra.KTheory.SteinbergGroup R) := by
  let hp := (isStemExtension_toStableElem R).toIsCentralExtension
  let _ : CommGroup ↥(toStableElem R).ker := hp.kerCommGroup
  change ((hp.schurTransgression (Multiplicative.ofAdd (Group.SchurMultiplier.mk z)) :
      ↥(toStableElem R).ker) : PaperLib.Algebra.KTheory.SteinbergGroup R) = _
  rw [hp.schurTransgression_ofAdd_mk hs z]

/-- Functoriality of `stableElemSchurToK2` along any ring homomorphism `f : R →+* S`
(`\label{prop:gqk2-tbs-schur}`). -/
theorem stableElemSchurToK2_natural {R S : Type u} [Ring R] [Ring S] (f : R →+* S)
    (x : Group.SchurMultiplier (TauCeti.StableGeneralLinearGroup.elementarySubgroup R)) :
    let fE : TauCeti.StableGeneralLinearGroup.elementarySubgroup R →*
        TauCeti.StableGeneralLinearGroup.elementarySubgroup S :=
      ((PaperLib.Algebra.KTheory.StableGeneralLinearGroup.map f).comp
          (Subgroup.subtype _)).codRestrict _ fun g ↦ by
        have hg : g.1 ∈ (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R).range := by
          rw [PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL R]; exact g.2
        obtain ⟨s, hs⟩ := hg
        rw [← PaperLib.Algebra.KTheory.SteinbergGroup.range_toStableGL S]
        exact ⟨PaperLib.Algebra.KTheory.SteinbergGroup.map f s, by
          rw [PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_map, hs]; rfl⟩
    MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map f) (stableElemSchurToK2 R x) =
      stableElemSchurToK2 S (schurMap fE x) := by
  intro fE
  obtain ⟨z, rfl⟩ := Group.SchurMultiplier.mk_surjective x
  let hpR := (isStemExtension_toStableElem R).toIsCentralExtension
  let hpS := (isStemExtension_toStableElem S).toIsCentralExtension
  let _ : CommGroup ↥(toStableElem R).ker := hpR.kerCommGroup
  let _ : CommGroup ↥(toStableElem S).ker := hpS.kerCommGroup
  let sR := Function.surjInv hpR.surjective
  have hsR : ∀ g, toStableElem R (sR g) = g := Function.surjInv_eq hpR.surjective
  let sS := Function.surjInv hpS.surjective
  have hsS : ∀ g, toStableElem S (sS g) = g := Function.surjInv_eq hpS.surjective
  let c : TauCeti.StableGeneralLinearGroup.elementarySubgroup R → ↥(toStableElem S).ker :=
    fun g ↦ ⟨PaperLib.Algebra.KTheory.SteinbergGroup.map f (sR g) * (sS (fE g))⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hsS]; apply Subtype.ext
      change SteinbergGroup.toStableGL S (SteinbergGroup.map f (sR g)) *
          (fE g).1⁻¹ = 1
      have hg : SteinbergGroup.toStableGL R (sR g) = g.1 := congrArg Subtype.val (hsR g)
      rw [PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_map, hg]
      exact mul_inv_cancel (fE g).1⟩
  have hsec_eq : ∀ g, PaperLib.Algebra.KTheory.SteinbergGroup.map f (sR g) =
      (c g : SteinbergGroup S) * sS (fE g) := fun g ↦ (inv_mul_cancel_right _ _).symm
  apply Additive.toMul.injective; apply Subtype.ext
  have hlhs : ((Additive.toMul (MonoidHom.toAdditive (PaperLib.Algebra.KTheory.AlgebraicK2.map f)
      (stableElemSchurToK2 R (Group.SchurMultiplier.mk z))) :
      PaperLib.Algebra.KTheory.AlgebraicK2 S) : PaperLib.Algebra.KTheory.SteinbergGroup S) =
      PaperLib.Algebra.KTheory.SteinbergGroup.map f
        ((Additive.toMul (stableElemSchurToK2 R (Group.SchurMultiplier.mk z)) :
          PaperLib.Algebra.KTheory.AlgebraicK2 R) : PaperLib.Algebra.KTheory.SteinbergGroup R) :=
    PaperLib.Algebra.KTheory.AlgebraicK2.subtype_map f _
  rw [hlhs, stableElemSchurToK2_apply_mk sR hsR z, schurMap_mk, stableElemSchurToK2_apply_mk sS hsS]
  let fKer : Additive ↥(toStableElem R).ker →+ Additive ↥(toStableElem S).ker :=
    AddMonoidHom.toMultiplicative.symm
      (((SteinbergGroup.map f).comp (toStableElem R).ker.subtype).codRestrict _ fun k ↦ by
        rw [MonoidHom.mem_ker]; apply Subtype.ext
        change SteinbergGroup.toStableGL S (SteinbergGroup.map f k.1) = 1
        have hk : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL R k.1 = 1 :=
          congrArg Subtype.val (MonoidHom.mem_ker.mp k.2)
        rw [PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL_map, hk, map_one])
  let δc : (TauCeti.StableGeneralLinearGroup.elementarySubgroup R →₀ ℤ) →+
      Additive ↥(toStableElem S).ker :=
    Finsupp.liftAddHom fun g ↦ zmultiplesHom (Additive ↥(toStableElem S).ker) (Additive.ofMul (c g))
  have hchain : fKer.comp (hpR.sectionChainMap sR hsR) -
      (hpS.sectionChainMap sS hsS).comp
        (Finsupp.lmapDomain ℤ ℤ (fun p ↦ (fE p.1, fE p.2))).toAddMonoidHom =
      δc.comp (Group.barD₂ _).toAddMonoidHom := by
    refine Finsupp.addHom_ext' fun ⟨g₁, g₂⟩ ↦ AddMonoidHom.ext_int ?_
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      Finsupp.singleAddHom_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      hpR.sectionChainMap_single_one, hpS.sectionChainMap_single_one, Group.barD₂_single,
      map_add, map_sub, δc, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_zsmul]
    apply Additive.toMul.injective; apply Subtype.ext
    simp only [toMul_sub, toMul_add, toMul_ofMul, div_eq_mul_inv, Subgroup.coe_mul,
      Subgroup.coe_inv]
    have hfKer : ∀ k : ↥(toStableElem R).ker,
        ((Additive.toMul (fKer (Additive.ofMul k)) : ↥(toStableElem S).ker) :
          SteinbergGroup S) = SteinbergGroup.map f k.1 := fun _ ↦ rfl
    rw [hfKer, MonoidHom.IsCentralExtension.coe_sectionFactor,
      MonoidHom.IsCentralExtension.coe_sectionFactor]
    rw [map_mul, map_mul, map_inv, hsec_eq g₁, hsec_eq g₂, hsec_eq (g₁ * g₂), map_mul fE,
      _root_.mul_inv_rev]
    have hcen : ∀ a e, Commute (c a : PaperLib.Algebra.KTheory.SteinbergGroup S) e := fun a e ↦
      (Subgroup.mem_center_iff.mp (hpS.ker_le_center (c a).2) e).symm
    have h1 := (hcen g₂ (sS (fE g₁))).eq
    have h2 := (hcen (g₁ * g₂) (sS (fE g₁) * sS (fE g₂) * (sS (fE g₁ * fE g₂))⁻¹)).inv_left.eq
    have h3 := (hcen g₁ (c g₂ : PaperLib.Algebra.KTheory.SteinbergGroup S)).eq
    have h4 := (hcen g₁ (c (g₁ * g₂) : PaperLib.Algebra.KTheory.SteinbergGroup S)⁻¹).eq
    calc _ = (c g₁ : PaperLib.Algebra.KTheory.SteinbergGroup S) *
          ((sS (fE g₁) * (c g₂ : PaperLib.Algebra.KTheory.SteinbergGroup S)) *
          sS (fE g₂) * (sS (fE g₁ * fE g₂))⁻¹ * (c (g₁ * g₂) : SteinbergGroup S)⁻¹ *
          (sS (fE g₁) * sS (fE g₂) * (sS (fE g₁ * fE g₂))⁻¹)⁻¹) := by group
      _ = (c g₁ : SteinbergGroup S) * (c g₂ : SteinbergGroup S) *
          ((sS (fE g₁) * sS (fE g₂) * (sS (fE g₁ * fE g₂))⁻¹) *
            (c (g₁ * g₂) : PaperLib.Algebra.KTheory.SteinbergGroup S)⁻¹) *
          (sS (fE g₁) * sS (fE g₂) * (sS (fE g₁ * fE g₂))⁻¹)⁻¹ := by rw [← h1]; group
      _ = (c g₁ : SteinbergGroup S) * (c g₂ : SteinbergGroup S) *
          (c (g₁ * g₂) : PaperLib.Algebra.KTheory.SteinbergGroup S)⁻¹ := by rw [← h2]; group
      _ = _ := by rw [h3, mul_assoc, h4]; group
  have heval := DFunLike.congr_fun hchain z.1
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    LinearMap.mem_ker.mp z.2, map_zero, sub_eq_zero] at heval
  exact congrArg (fun a : Additive ↥(toStableElem S).ker ↦
    ((Additive.toMul a : ↥(toStableElem S).ker) : PaperLib.Algebra.KTheory.SteinbergGroup S)) heval

/-- Inner-conjugation invariance of `stableElemSchurToK2 R` (`\label{prop:gqk2-tbs-schur}`). -/
theorem stableElemSchurToK2_innerConj {R : Type u} [Ring R]
    (c : TauCeti.StableGeneralLinearGroup.elementarySubgroup R)
    (x : Group.SchurMultiplier (TauCeti.StableGeneralLinearGroup.elementarySubgroup R)) :
    stableElemSchurToK2 R (schurMap (MulAut.conj c).toMonoidHom x) = stableElemSchurToK2 R x := by
  obtain ⟨z, rfl⟩ := Group.SchurMultiplier.mk_surjective x
  let hp := (isStemExtension_toStableElem R).toIsCentralExtension
  let _ : CommGroup ↥(toStableElem R).ker := hp.kerCommGroup
  let s := Function.surjInv hp.surjective
  have hs : ∀ g, toStableElem R (s g) = g := Function.surjInv_eq hp.surjective
  obtain ⟨ct, hct⟩ := hp.surjective c
  let s' : TauCeti.StableGeneralLinearGroup.elementarySubgroup R → SteinbergGroup R :=
    fun g ↦ ct * s (c⁻¹ * g * c) * ct⁻¹
  have hs' : ∀ g, toStableElem R (s' g) = g := fun g ↦ by
    simp only [s', map_mul, map_inv, hct, hs]; group
  apply Additive.toMul.injective; apply Subtype.ext
  rw [schurMap_mk, stableElemSchurToK2_apply_mk s' hs', stableElemSchurToK2_apply_mk s hs]
  have hchain : (hp.sectionChainMap s' hs').comp
      (Finsupp.lmapDomain ℤ ℤ (fun p ↦ (c * p.1 * c⁻¹, c * p.2 * c⁻¹))).toAddMonoidHom =
      hp.sectionChainMap s hs := by
    refine Finsupp.addHom_ext' fun ⟨g₁, g₂⟩ ↦ AddMonoidHom.ext_int ?_
    change hp.sectionChainMap s' hs' (Finsupp.mapDomain (fun p ↦ (c * p.1 * c⁻¹, c * p.2 * c⁻¹))
        (Finsupp.single (g₁, g₂) 1)) =
      hp.sectionChainMap s hs (Finsupp.single (g₁, g₂) 1)
    rw [Finsupp.mapDomain_single, hp.sectionChainMap_single_one, hp.sectionChainMap_single_one]
    apply Additive.toMul.injective; apply Subtype.ext
    simp only [toMul_ofMul, MonoidHom.IsCentralExtension.coe_sectionFactor, s']
    rw [show c⁻¹ * (c * g₁ * c⁻¹) * c = g₁ by group,
      show c⁻¹ * (c * g₂ * c⁻¹) * c = g₂ by group,
      show c⁻¹ * (c * g₁ * c⁻¹ * (c * g₂ * c⁻¹)) * c = g₁ * g₂ by group]
    have heq : ct * s g₁ * ct⁻¹ * (ct * s g₂ * ct⁻¹) * (ct * s (g₁ * g₂) * ct⁻¹)⁻¹ =
        ct * (s g₁ * s g₂ * (s (g₁ * g₂))⁻¹) * ct⁻¹ := by group
    have hcen := Subgroup.mem_center_iff.mp
      (hp.ker_le_center (MonoidHom.IsCentralExtension.sectionFactor s hs g₁ g₂).2) ct
    rw [MonoidHom.IsCentralExtension.coe_sectionFactor] at hcen
    rw [heq, hcen, mul_inv_cancel_right]
  exact congrArg (fun a : Additive ↥(toStableElem R).ker ↦
    ((Additive.toMul a : ↥(toStableElem R).ker) : PaperLib.Algebra.KTheory.SteinbergGroup R))
    (DFunLike.congr_fun hchain z.1)

/-- **Congruence Kernel of `SteinbergGroup.map`**: for any surjective ring homomorphism
`π : A →+* k`, `ker(St(π))` is the normal closure in `St(A)` of the generators `x_{ij}(t)` with
`π t = 0` (`\label{thm:gqk2-tbs-steinberg-ker}`). -/
theorem ker_steinbergMap_surjective {A k : Type u} [Ring A] [Ring k]
    (π : A →+* k) (hπ : Function.Surjective π) :
    (PaperLib.Algebra.KTheory.SteinbergGroup.map π).ker =
      Subgroup.normalClosure
        {x : PaperLib.Algebra.KTheory.SteinbergGroup A |
          ∃ (i j : ℕ) (hij : i ≠ j) (t : A), π t = 0 ∧
            x = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij t} := by
  classical
  let N : Subgroup (PaperLib.Algebra.KTheory.SteinbergGroup A) :=
    Subgroup.normalClosure {x | ∃ (i j : ℕ) (hij : i ≠ j) (t : A), π t = 0 ∧
      x = PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij t}
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal fun x ⟨i, j, hij, t, ht, hx⟩ ↦ by
    rw [hx, SetLike.mem_coe, MonoidHom.mem_ker, PaperLib.Algebra.KTheory.SteinbergGroup.map_gen, ht,
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_zero])
  let σ : k → A := fun y ↦ if y = 0 then 0 else (hπ y).choose
  have hσ : ∀ y, π (σ y) = y := fun y ↦ by
    by_cases hy : y = 0
    · simp [σ, hy]
    · simp [σ, hy, (hπ y).choose_spec]
  let mkN := QuotientGroup.mk' N
  have hmk_eq : ∀ {i j : ℕ} (hij : i ≠ j) {a b : A}, π a = π b →
      mkN (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij a) =
        mkN (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij b) := fun hij a b hab ↦ by
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
    rw [IndexedSteinbergGroup.gen_inv, IndexedSteinbergGroup.gen_mul_gen]
    exact Subgroup.subset_normalClosure ⟨_, _, hij, -a + b, by simp [hab], rfl⟩
  let liftHom : SteinbergGroup k →* SteinbergGroup A ⧸ N :=
    PaperLib.Algebra.KTheory.IndexedSteinbergGroup.lift
      (fun {i j} hij y ↦ mkN (PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen hij (σ y)))
      (fun hij y₁ y₂ ↦ by
        rw [← map_mul, PaperLib.Algebra.KTheory.IndexedSteinbergGroup.gen_mul_gen]
        exact hmk_eq hij (by simp [hσ]))
      (fun hij hkl hjk hil y₁ y₂ ↦
        (IndexedSteinbergGroup.commute_gen hij hkl hjk hil (σ y₁) (σ y₂)).map mkN)
      (fun hij hjk hik y₁ y₂ ↦ by
        rw [← map_commutatorElement, IndexedSteinbergGroup.commutatorElement_gen]
        exact hmk_eq hik (by simp [hσ]))
  have hcomp : liftHom.comp (PaperLib.Algebra.KTheory.SteinbergGroup.map π) = mkN := by
    refine PaperLib.Algebra.KTheory.IndexedSteinbergGroup.hom_ext fun {i j} hij a ↦ ?_
    simp only [MonoidHom.comp_apply, PaperLib.Algebra.KTheory.SteinbergGroup.map_gen, liftHom,
      PaperLib.Algebra.KTheory.IndexedSteinbergGroup.lift_gen]
    exact hmk_eq hij (hσ (π a))
  intro s hs
  have h1 : mkN s = 1 := by
    rw [← DFunLike.congr_fun hcomp s, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hs, map_one]
  exact (QuotientGroup.eq_one_iff s).mp h1

/-- **Steinberg Vanishing for Finite Fields**: `PaperLib.Algebra.KTheory.AlgebraicK2 k` is
subsingleton for every
finite field `k` (`\label{prop:gqk2-tbs-finite-field-k2}`). -/
theorem subsingleton_algebraicK2_finiteField (k : Type u) [Field k] [Finite k] :
    Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 k) := by
  have _ : Subsingleton (PureMilnor k) := pureMilnor_subsingleton k
  refine ⟨fun x y ↦ Additive.ofMul.injective ?_⟩
  exact (pureFieldEquiv k).symm.injective (Subsingleton.elim _ _)

/-- Closed `0`-binder ground witness exercising `elemSubgroup_sInteger_eq_top`,
`stableElemSchurToK2_surjective`, and `subsingleton_algebraicK2_finiteField` over `ℚ` and `ZMod 2`
(`\label{prop:gqk2-tbs-ground}`). -/
theorem ground_tame_bar_staircase :
    elemSubgroup 4 (((∅ : Finset (HeightOneSpectrum (𝓞 ℚ))) :
        Set (HeightOneSpectrum (𝓞 ℚ))).integer ℚ) = ⊤ ∧
      Function.Surjective (stableElemSchurToK2 ℤ) ∧
      Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 (ZMod 2)) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨elemSubgroup_sInteger_eq_top ℚ ∅ (by omega),
    stableElemSchurToK2_surjective ℤ,
    subsingleton_algebraicK2_finiteField (ZMod 2)⟩

end SchurK2Bridge

end PaperLib.NumberTheory.Iwasawa.GarlandQuillenK2.TameBarStaircase
