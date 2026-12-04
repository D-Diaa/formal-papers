/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Polynomial.LefschetzPolynomial
public import PaperLib.RingTheory.GradedAlgebra.HilbertReduction
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.IwanagaGorenstein

import PaperLib.RingTheory.Artinian.GorensteinSocle
import PaperLib.RingTheory.Depth.Gorenstein
import PaperLib.RingTheory.Gorenstein.CanonicalModuleExistence
import PaperLib.RingTheory.Gorenstein.IwanagaGorenstein
import PaperLib.RingTheory.GradedAlgebra.GradedCanonicalDual
import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import PaperLib.RingTheory.GradedAlgebra.Local
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.GradedAlgebra.AlgHom
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.CohenMacaulay.Basic
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.GradedAlgebra.Degree.One
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Stanley's Gorenstein–Palindromic Criterion for Standard Graded Algebras

This module proves Richard P. Stanley's characterization (1978, Theorems 4.1 and 4.4) of
Iwanaga–Gorenstein standard graded algebras over an arbitrary field `k` completely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with homogeneous prime
avoidance over finite fields and positive and non-domain sharpness witnesses:

- **Homogeneous prime avoidance over arbitrary fields**
  (`GradedAlgebra.exists_homogeneous_mem_notMem_of_finite_primes` and
  `GradedAlgebra.IsStandardGraded.exists_homogeneous_isWeaklyRegular_artinian`): every nontrivial
  Noetherian standard graded `k`-algebra whose localization at `𝒜₊` is Cohen–Macaulay of Krull
  dimension `d` admits a homogeneous weakly regular sequence `fs` of length `d` in positive degrees
  whose quotient is Artinian, without assuming `k` is infinite.
- **Stanley (1978), Theorem 4.1** (under standard Lean axioms, arbitrary field `k`):
  `GradedAlgebra.IsStandardGraded.isPalindromicAt_of_isArtinianRing_of_isIwanagaGorenstein` proves
  palindromicity for Artinian Iwanaga–Gorenstein standard graded algebras via the socle pairing
  `ℬ i × ℬ (N - i) → ℬ N = socle(B)`, and
  `GradedAlgebra.IsStandardGraded.isPalindromicAt_of_isIwanagaGorenstein` deduces
  `h.IsPalindromicAt h.natDegree` in arbitrary dimension by dividing out a homogeneous regular
  system of parameters and canceling `∏ i, ∑ j < e_i, X^j`.
- **Stanley (1978), Theorem 4.4** (under standard Lean axioms, arbitrary field `k`):
  `GradedAlgebra.stanley_cm_domain_isIwanagaGorenstein_of_isPalindromic` proves the converse for
  Cohen–Macaulay domains by viewing `A` as a finitely generated graded free module over a weighted
  polynomial ring `S = k[f₁, …, fᵣ]` via
  `GradedAlgebra.isIwanagaGorenstein_of_hilbertSeries_eq_of_isPalindromic`, and
  `GradedAlgebra.IsStandardGraded.isIwanagaGorenstein_iff_isPalindromicAt_of_isCohenMacaulay_domain`
  gives the full equivalence.
- **Base-case and sharpness witnesses** (under standard Lean axioms):
  `GradedAlgebra.isIwanagaGorenstein_and_isPalindromicAt_mvPolynomial_fin_one` (`ℚ[X]`) and
  `GradedAlgebra.exists_cm_nonDomain_isPalindromicAt_not_isIwanagaGorenstein`
  (`ℚ[X, Y] / (X^2, X * Y, Y^3)` with `h(t) = 1 + 2 t + t^2`).

## Main declarations

- `GradedAlgebra.exists_homogeneous_mem_notMem_of_finite_primes`
- `GradedAlgebra.IsStandardGraded.exists_homogeneous_isWeaklyRegular_artinian`
- `GradedAlgebra.IsStandardGraded.isPalindromicAt_of_isArtinianRing_of_isIwanagaGorenstein`
- `GradedAlgebra.IsStandardGraded.isPalindromicAt_of_isIwanagaGorenstein`
- `GradedAlgebra.stanley_cm_domain_isIwanagaGorenstein_of_isPalindromic`
- `GradedAlgebra.IsStandardGraded.isIwanagaGorenstein_iff_isPalindromicAt_of_isCohenMacaulay_domain`
- `GradedAlgebra.isIwanagaGorenstein_and_isPalindromicAt_mvPolynomial_fin_one`
- `GradedAlgebra.exists_cm_nonDomain_isPalindromicAt_not_isIwanagaGorenstein`
-/

@[expose] public section

universe u v

open DirectSum HomogeneousIdeal

namespace GradedAlgebra

/-! ### 1. Homogeneous prime avoidance over arbitrary fields -/

section HomogeneousPrimeAvoidance

variable {k : Type u} {A : Type v} [CommSemiring k] [CommRing A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

private lemma exists_homogeneous_pos_mem_notMem_of_isHomogeneous {I p : Ideal A}
    (hI_hom : I.IsHomogeneous 𝒜) (hI_le : I ≤ (irrelevant 𝒜).toIdeal) (hnot : ¬ I ≤ p) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ x ∈ 𝒜 d, x ∈ I ∧ x ∉ p := by
  classical
  obtain ⟨z, hzI, hzp⟩ : ∃ z ∈ I, z ∉ p := by by_contra! hsub; exact hnot hsub
  have hcomp : ∃ d ∈ (decompose 𝒜 z).support, (decompose 𝒜 z d : A) ∉ p := by
    by_contra! hall
    exact hzp (sum_support_decompose 𝒜 z ▸ p.sum_mem fun d hd ↦ hall d hd)
  obtain ⟨d, -, hdp⟩ := hcomp
  refine ⟨d, ?_, (decompose 𝒜 z d : A), (decompose 𝒜 z d).2, hI_hom d hzI, hdp⟩
  refine Nat.pos_of_ne_zero fun hd0 ↦ hdp ?_
  subst hd0
  have hmem_irr : (decompose 𝒜 z 0 : A) ∈ (irrelevant 𝒜).toIdeal := hI_le (hI_hom 0 hzI)
  rw [HomogeneousIdeal.mem_iff, mem_irrelevant_iff, GradedRing.proj_apply,
    decompose_of_mem_same 𝒜 (decompose 𝒜 z 0).2] at hmem_irr
  exact hmem_irr.symm ▸ p.zero_mem

private lemma exists_homogeneous_mem_notMem_pairwise_incomparable {I : Ideal A}
    (hI_hom : I.IsHomogeneous 𝒜) (hI_le : I ≤ (irrelevant 𝒜).toIdeal) (hI_ne : I ≠ ⊥) :
    ∀ s : Finset (Ideal A),
      (∀ p ∈ s, p.IsPrime) → (∀ p ∈ s, p.IsHomogeneous 𝒜) → (∀ p ∈ s, ¬ I ≤ p) →
      (∀ p ∈ s, ∀ q ∈ s, p ≤ q → p = q) →
      ∃ d : ℕ, 1 ≤ d ∧ ∃ x ∈ 𝒜 d, x ∈ I ∧ ∀ p ∈ s, x ∉ p := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ _ _
    obtain ⟨z, hzI, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne
    have hcomp : ∃ d ∈ (decompose 𝒜 z).support, (decompose 𝒜 z d : A) ≠ 0 := by
      by_contra! hall
      exact hz0 (sum_support_decompose 𝒜 z ▸ Finset.sum_eq_zero fun d hd ↦ hall d hd)
    obtain ⟨d, -, hd0⟩ := hcomp
    refine ⟨d, ?_, (decompose 𝒜 z d : A), (decompose 𝒜 z d).2, hI_hom d hzI,
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    refine Nat.pos_of_ne_zero fun h0 ↦ hd0 ?_
    subst h0
    have hirr := hI_le (hI_hom 0 hzI)
    rw [HomogeneousIdeal.mem_iff, mem_irrelevant_iff, GradedRing.proj_apply,
      decompose_of_mem_same 𝒜 (decompose 𝒜 z 0).2] at hirr
    exact hirr
  | @insert p s' hp_not ih =>
    intro hs_prime hs_hom hs_not hs_incomp
    have hs'_prime : ∀ q ∈ s', q.IsPrime := fun q hq ↦ hs_prime q (Finset.mem_insert_of_mem hq)
    have hs'_hom : ∀ q ∈ s', q.IsHomogeneous 𝒜 :=
      fun q hq ↦ hs_hom q (Finset.mem_insert_of_mem hq)
    have hs'_not : ∀ q ∈ s', ¬ I ≤ q := fun q hq ↦ hs_not q (Finset.mem_insert_of_mem hq)
    have hs'_incomp : ∀ q₁ ∈ s', ∀ q₂ ∈ s', q₁ ≤ q₂ → q₁ = q₂ := fun q₁ h₁ q₂ h₂ hle ↦
      hs_incomp q₁ (Finset.mem_insert_of_mem h₁) q₂ (Finset.mem_insert_of_mem h₂) hle
    have hp_prime : p.IsPrime := hs_prime p (Finset.mem_insert_self p s')
    obtain ⟨d, hd, x, hx_deg, hxI, hx_avoid⟩ := ih hs'_prime hs'_hom hs'_not hs'_incomp
    by_cases hxp : x ∈ p
    · by_cases hs'_emp : s' = ∅
      · obtain ⟨e, he, y, hy_deg, hyI, hyp⟩ :=
          exists_homogeneous_pos_mem_notMem_of_isHomogeneous 𝒜 hI_hom hI_le
            (hs_not p (Finset.mem_insert_self p s'))
        refine ⟨e, he, y, hy_deg, hyI, fun q hq ↦ ?_⟩
        rw [Finset.mem_insert, hs'_emp] at hq
        rcases hq with hqp | hq'
        · exact hqp ▸ hyp
        · exact (Finset.notMem_empty _ hq').elim
      · have hpick : ∀ q : s', ∃ e : ℕ, ∃ b ∈ 𝒜 e, b ∈ q.1 ∧ b ∉ p := fun ⟨q, hq⟩ ↦ by
          have hnot_le : ¬ q ≤ p := fun hle ↦
            hp_not (hs_incomp q (Finset.mem_insert_of_mem hq) p
              (Finset.mem_insert_self p s') hle ▸ hq)
          obtain ⟨z, hzq, hzp⟩ := Set.not_subset.mp hnot_le
          have hcomp : ∃ e ∈ (decompose 𝒜 z).support, (decompose 𝒜 z e : A) ∉ p := by
            by_contra! hall
            exact hzp (sum_support_decompose 𝒜 z ▸ p.sum_mem fun e he ↦ hall e he)
          obtain ⟨e, -, hep⟩ := hcomp
          exact ⟨e, (decompose 𝒜 z e : A), (decompose 𝒜 z e).2, hs'_hom q hq e hzq, hep⟩
        choose e_q b_q hb_deg hb_mem hb_notMem using hpick
        obtain ⟨e₀, he₀, y, hy_deg, hyI, hyp⟩ :=
          exists_homogeneous_pos_mem_notMem_of_isHomogeneous 𝒜 hI_hom hI_le
            (hs_not p (Finset.mem_insert_self p s'))
        let prod_b : A := ∏ q : s', b_q q
        let sum_e : ℕ := ∑ q : s', e_q q
        have hprod_deg : prod_b ∈ 𝒜 sum_e := by
          dsimp only [prod_b, sum_e]
          induction (Finset.univ : Finset s') using Finset.induction_on with
          | empty => simpa using SetLike.GradedOne.one_mem
          | @insert q t hqt ih_t =>
            rw [Finset.prod_insert hqt, Finset.sum_insert hqt]
            exact SetLike.mul_mem_graded (hb_deg q) ih_t
        have hprod_notMem_p : prod_b ∉ p := by
          intro hmem
          obtain ⟨q, -, hqp⟩ := hp_prime.prod_mem_iff.mp hmem
          exact hb_notMem q hqp
        let w : A := y * prod_b
        let e : ℕ := e₀ + sum_e
        have he : 1 ≤ e := Nat.le_add_right_of_le he₀
        have hw_deg : w ∈ 𝒜 e := SetLike.mul_mem_graded hy_deg hprod_deg
        have hwI : w ∈ I := I.mul_mem_right prod_b hyI
        have hwp : w ∉ p := fun hmem ↦ (hp_prime.mem_or_mem hmem).elim hyp hprod_notMem_p
        have hw_mem_s' : ∀ q ∈ s', w ∈ q := fun q hq ↦ by
          dsimp only [w, prod_b]
          rw [← Finset.mul_prod_erase (s := (Finset.univ : Finset s')) (f := b_q)
            (Finset.mem_univ ⟨q, hq⟩), ← mul_assoc]
          exact q.mul_mem_right _ (q.mul_mem_left y (hb_mem ⟨q, hq⟩))
        have hx_pow_deg : x ^ e ∈ 𝒜 (d * e) := by
          simpa only [smul_eq_mul, mul_comm e d] using SetLike.pow_mem_graded e hx_deg
        have hw_pow_deg : w ^ d ∈ 𝒜 (d * e) := by
          simpa only [smul_eq_mul] using SetLike.pow_mem_graded d hw_deg
        refine ⟨d * e, Nat.mul_pos hd he, x ^ e + w ^ d,
          (𝒜 (d * e)).add_mem hx_pow_deg hw_pow_deg,
          I.add_mem (I.pow_mem_of_mem hxI e he) (I.pow_mem_of_mem hwI d hd), fun q hq ↦ ?_⟩
        rw [Finset.mem_insert] at hq
        rcases hq with hqp | hq'
        · rw [hqp]; intro hsum
          have hwdp : w ^ d ∈ p := by
            simpa only [add_sub_cancel_left] using p.sub_mem hsum (p.pow_mem_of_mem hxp e he)
          exact hwp (hp_prime.mem_of_pow_mem d hwdp)
        · intro hsum
          have hxeq : x ^ e ∈ q := by
            simpa only [add_sub_cancel_right] using
              q.sub_mem hsum (q.pow_mem_of_mem (hw_mem_s' q hq') d hd)
          exact hx_avoid q hq' ((hs'_prime q hq').mem_of_pow_mem e hxeq)
    · refine ⟨d, hd, x, hx_deg, hxI, fun q hq ↦ ?_⟩
      rw [Finset.mem_insert] at hq
      rcases hq with hqp | hq'
      · exact hqp ▸ hxp
      · exact hx_avoid q hq'

private lemma exists_maximal_above_in_finset (s : Finset (Ideal A))
    [DecidableRel (· ≤ · : Ideal A → Ideal A → Prop)] :
    ∀ n : ℕ, ∀ q ∈ s, {r ∈ s | q ≤ r}.card = n →
      ∃ m ∈ s, q ≤ m ∧ ∀ r ∈ s, m ≤ r → r = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hq hcard
    by_cases hmax : ∀ r ∈ s, q ≤ r → r = q
    · exact ⟨q, hq, le_rfl, hmax⟩
    · push Not at hmax
      obtain ⟨r, hr_s, hqr, hrq⟩ := hmax
      have hsub : {t ∈ s | r ≤ t} ⊂ {t ∈ s | q ≤ t} := by
        rw [Finset.ssubset_iff_of_subset fun t ht ↦ by
          obtain ⟨ht_s, hrt⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨ht_s, hqr.trans hrt⟩]
        exact ⟨q, Finset.mem_filter.mpr ⟨hq, le_rfl⟩, fun hmem ↦
          hrq (le_antisymm hqr (Finset.mem_filter.mp hmem).2).symm⟩
      have hlt : {t ∈ s | r ≤ t}.card < n := hcard ▸ Finset.card_lt_card hsub
      obtain ⟨m, hm_s, hrm, hm_max⟩ := ih _ hlt r hr_s rfl
      exact ⟨m, hm_s, hqr.trans hrm, hm_max⟩

/-- **Homogeneous prime avoidance over arbitrary fields.** Let `A = ⨁ 𝒜 n` be an `ℕ`-graded
`k`-algebra, `I ≤ 𝒜₊` a nonzero homogeneous ideal, and `s` a finite set of homogeneous prime
ideals of `A`, none containing `I`. Then there exists a homogeneous element `x ∈ 𝒜 d ∩ I` of
positive degree `d ≥ 1` avoiding every prime in `s`. -/
theorem exists_homogeneous_mem_notMem_of_finite_primes
    {I : Ideal A} (hI_hom : I.IsHomogeneous 𝒜) (hI_le : I ≤ (irrelevant 𝒜).toIdeal)
    {s : Finset (Ideal A)} (hs_prime : ∀ p ∈ s, p.IsPrime)
    (hs_hom : ∀ p ∈ s, p.IsHomogeneous 𝒜) (hs_not : ∀ p ∈ s, ¬ I ≤ p) (hI_ne : I ≠ ⊥) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ x ∈ 𝒜 d, x ∈ I ∧ ∀ p ∈ s, x ∉ p := by
  classical
  let s_max : Finset (Ideal A) := s.filter fun p ↦ ∀ q ∈ s, p ≤ q → q = p
  have hs_max_sub : s_max ⊆ s := Finset.filter_subset _ s
  obtain ⟨d, hd, x, hx_deg, hxI, hx_max⟩ :=
    exists_homogeneous_mem_notMem_pairwise_incomparable 𝒜 hI_hom hI_le hI_ne s_max
      (fun p hp ↦ hs_prime p (hs_max_sub hp)) (fun p hp ↦ hs_hom p (hs_max_sub hp))
      (fun p hp ↦ hs_not p (hs_max_sub hp))
      (fun p hp q hq hpq ↦ ((Finset.mem_filter.mp hp).2 q (hs_max_sub hq) hpq).symm)
  refine ⟨d, hd, x, hx_deg, hxI, fun q hq xq ↦ ?_⟩
  obtain ⟨m, hm_s, hqm, hm_max⟩ := exists_maximal_above_in_finset s _ q hq rfl
  exact hx_max m (Finset.mem_filter.mpr ⟨hm_s, hm_max⟩) (hqm xq)

end HomogeneousPrimeAvoidance

/-! ### 2. Homogeneous regular sequences with Artinian quotient over arbitrary fields -/

section HomogeneousRegularSystem

variable {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

private theorem moduleFinite_grade_of_isConnected [IsNoetherianRing A]
    (hconn : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k A)) (i : ℕ) : Module.Finite k (𝒜 i) := by
  have : Module.Finite (𝒜 0) (𝒜 i) := GradedRing.moduleFinite_grade_of_isNoetherianRing 𝒜 i
  have : Module.Finite k (𝒜 0) := Module.Finite.of_surjective
    ({ toFun := fun c ↦ ⟨algebraMap k A c, by
        simpa [Algebra.smul_def] using (𝒜 0).smul_mem c SetLike.GradedOne.one_mem⟩
       map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
       map_smul' := fun c a ↦ Subtype.ext (by simp [Algebra.smul_def]) } : k →ₗ[k] 𝒜 0)
    fun ⟨z, hz⟩ ↦ let ⟨c, hc⟩ := Algebra.mem_bot.mp (hconn z hz); ⟨c, Subtype.ext hc⟩
  have : IsScalarTower k (𝒜 0) (𝒜 i) := ⟨fun c r x ↦ Subtype.ext (by
    change ((c • r : 𝒜 0) : A) * (x : A) = c • ((r : A) * (x : A))
    simp [Algebra.smul_def, mul_assoc])⟩
  exact Module.Finite.trans (𝒜 0) (𝒜 i)

private theorem isArtinianRing_of_ringKrullDim_eq_zero [IsNoetherianRing A] [Nontrivial A]
    (hstd : IsStandardGraded k 𝒜)
    (hdim : have : (irrelevant 𝒜).toIdeal.IsMaximal :=
        TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
      ringKrullDim (Localization.AtPrime (irrelevant 𝒜).toIdeal) = (0 : WithBot ℕ∞)) :
    IsArtinianRing A := by
  have : (irrelevant 𝒜).toIdeal.IsMaximal :=
    TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
  let Aₘ := Localization.AtPrime (irrelevant 𝒜).toIdeal
  have : Ring.KrullDimLE 0 Aₘ := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdim
  have : IsArtinianRing Aₘ := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have hnil_elem : ∀ x ∈ (irrelevant 𝒜).toIdeal, IsNilpotent x := fun x hx ↦ by
    have hnil_loc : IsNilpotent (algebraMap A Aₘ x) := by
      rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
      intro p hp
      have hmax : Ideal.IsMaximal (p : Ideal Aₘ) :=
        Ring.krullDimLE_zero_iff.mp inferInstance (p : Ideal Aₘ) hp
      rw [IsLocalRing.eq_maximalIdeal hmax]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Aₘ (irrelevant 𝒜).toIdeal x).mpr hx
    obtain ⟨n, hn⟩ := hnil_loc; rw [← map_pow] at hn
    obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff
      (irrelevant 𝒜).toIdeal.primeCompl Aₘ _).mp hn
    exact ⟨n, eq_zero_of_mul_eq_zero_of_notMem_irrelevant 𝒜 hstd.1 u.2 hu⟩
  have hle_rad : (irrelevant 𝒜).toIdeal ≤ (⊥ : Ideal A).radical := fun x hx ↦ hnil_elem x hx
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle_rad (IsNoetherian.noetherian _)
  let f : k →+* 𝒜 0 :=
    { toFun := fun c ↦ ⟨algebraMap k A c, by
        simpa [Algebra.smul_def] using (𝒜 0).smul_mem c SetLike.GradedOne.one_mem⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun a b ↦ Subtype.ext (map_add _ a b) }
  have hArt0 : IsArtinianRing (𝒜 0) := (RingEquiv.ofBijective f
    ⟨fun a b hab ↦ (algebraMap k A).injective (congr_arg Subtype.val hab),
     fun ⟨x, hx⟩ ↦ let ⟨c, hc⟩ := Algebra.mem_bot.mp (hstd.1 x hx)
       ⟨c, Subtype.ext hc⟩⟩).isArtinianRing
  have ht := (GradedAlgebra.isArtinianRing_tfae 𝒜).out 1 2
  exact ht.mpr ⟨‹IsNoetherianRing A›, hArt0, N,
    (hstd.irrelevant_pow_eq_bot_iff N).mp (le_bot_iff.mp hN)⟩

private theorem comap_irrelevant_quotientPiece_eq {I : Ideal A} (hI : I.IsHomogeneous 𝒜)
    (hI_le : I ≤ (irrelevant 𝒜).toIdeal) :
    let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
    (irrelevant (TauCeti.GradedAlgebra.quotientPiece 𝒜 I)).toIdeal.comap (Ideal.Quotient.mk I) =
      (irrelevant 𝒜).toIdeal := by
  let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
  let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
  ext a; change Ideal.Quotient.mk I a ∈ irrelevant ℬ ↔ a ∈ irrelevant 𝒜
  rw [mem_irrelevant_iff, mem_irrelevant_iff]
  change (decompose ℬ (Ideal.Quotient.mk I a) 0 : A ⧸ I) = 0 ↔ (decompose 𝒜 a 0 : A) = 0
  have hmk : Ideal.Quotient.mk I (decompose 𝒜 a 0 : A) =
      (decompose ℬ (Ideal.Quotient.mk I a) 0 : A ⧸ I) :=
    map_directSumDecompose 𝒜 ℬ (GradedAlgHom.mk (Ideal.Quotient.mkₐ k I)
      fun hx ↦ TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hx)
  rw [← hmk, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fun haI ↦ ?_, fun ha0 ↦ ha0 ▸ I.zero_mem⟩
  have hmem : (decompose 𝒜 a 0 : A) ∈ irrelevant 𝒜 := hI_le haI
  rw [mem_irrelevant_iff, GradedRing.proj_apply] at hmem
  exact (decompose_of_mem_same 𝒜 (decompose 𝒜 a 0).2).symm.trans hmem

private theorem nontrivial_quotient_of_le_irrelevant [Nontrivial A] {I : Ideal A}
    (hconn : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k A)) (hI_le : I ≤ (irrelevant 𝒜).toIdeal) :
    Nontrivial (A ⧸ I) :=
  Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hconn).ne_top
      (top_unique (htop ▸ hI_le))

private theorem isLocalization_quotient_irrelevant_primeCompl [Nontrivial A]
    (hstd : IsStandardGraded k 𝒜) {I : Ideal A}
    (hI_hom : I.IsHomogeneous 𝒜) (hI_le : I ≤ (irrelevant 𝒜).toIdeal)
    (hmaxA : (irrelevant 𝒜).toIdeal.IsMaximal :=
      TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1)
    (hmaxB : let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI_hom
      (irrelevant (TauCeti.GradedAlgebra.quotientPiece 𝒜 I)).toIdeal.IsMaximal :=
      let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI_hom
      have : Nontrivial (A ⧸ I) := nontrivial_quotient_of_le_irrelevant 𝒜 hstd.1 hI_le
      TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant _ (hstd.quotient hI_hom).1) :
    let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI_hom
    let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
    IsLocalization (irrelevant ℬ).toIdeal.primeCompl
      (Localization.AtPrime (irrelevant 𝒜).toIdeal ⧸
        I.map (algebraMap A (Localization.AtPrime (irrelevant 𝒜).toIdeal))) := by
  let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
  let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI_hom
  have : (irrelevant ℬ).toIdeal.IsMaximal := hmaxB
  have hcomap_m := comap_irrelevant_quotientPiece_eq 𝒜 hI_hom hI_le
  have hmap_primeCompl :
      Algebra.algebraMapSubmonoid (A ⧸ I) (irrelevant 𝒜).toIdeal.primeCompl =
        (irrelevant ℬ).toIdeal.primeCompl := by
    apply Submonoid.ext; intro y; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [Ideal.mem_primeCompl_iff]
    refine ⟨fun ⟨a', ha', ha_eq⟩ haB ↦ ha' (by
      have ham : a ∈ (irrelevant 𝒜).toIdeal := by rw [← hcomap_m]; exact haB
      simpa [sub_add_cancel] using (irrelevant 𝒜).toIdeal.add_mem
        (hI_le (Ideal.Quotient.eq.mp ha_eq)) ham),
      fun hyB ↦ ⟨a, fun ham ↦ hyB (by rw [← hcomap_m] at ham; exact ham), rfl⟩⟩
  dsimp only; rw [← hmap_primeCompl]; exact inferInstance

private theorem isHomogeneous_comap_associatedPrime_localization [IsNoetherianRing A]
    [Nontrivial A] (hconn : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k A))
    (_hmax : (irrelevant 𝒜).toIdeal.IsMaximal :=
      TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hconn)
    {q : Ideal (Localization.AtPrime (irrelevant 𝒜).toIdeal)}
    (hq : q ∈ associatedPrimes (Localization.AtPrime (irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (irrelevant 𝒜).toIdeal)) :
    (q.comap (algebraMap A (Localization.AtPrime (irrelevant 𝒜).toIdeal))).IsHomogeneous 𝒜 := by
  let m : Ideal A := (irrelevant 𝒜).toIdeal
  let Aₘ := Localization.AtPrime m
  have : IsLocalizedModule m.primeCompl (Algebra.linearMap A Aₘ) :=
    (isLocalizedModule_iff_isLocalization' m.primeCompl Aₘ).mpr inferInstance
  have hcomap : q.comap (algebraMap A Aₘ) ∈ associatedPrimes A A := by
    open Module.associatedPrimes in
    exact comap_mem_associatedPrimes_of_mem_associatedPrimes_of_isLocalizedModule_of_fg
      (R := A) (R' := Aₘ) m.primeCompl (Algebra.linearMap A Aₘ) q hq
      ((isNoetherianRing_iff_ideal_fg A).mp inferInstance _)
  have hquot : q.comap (algebraMap A Aₘ) ∈ associatedPrimes A (A ⧸ (⊥ : Ideal A)) :=
    ((AlgEquiv.quotientBot A A).symm.toLinearEquiv.isAssociatedPrime_iff
      (I := q.comap (algebraMap A Aₘ))).mp hcomap
  exact (Ideal.IsHomogeneous.bot 𝒜).isHomogeneous_of_mem_associatedPrimes_quotient hquot

/-- **Homogeneous system of parameters over an arbitrary field.** Let `A = ⨁ 𝒜 n` be a
nontrivial Noetherian standard graded `k`-algebra over any field `k` (possibly finite) whose
localization `A_𝔪` at `𝔪 = 𝒜₊` is Cohen–Macaulay of Krull dimension `d`. Then there exists a
list `fs : List (A × ℕ)` of length `d` of positive-degree homogeneous elements whose quotient
`A ⧸ Ideal.ofList (fs.map Prod.fst)` is Artinian and whose underlying element list is `A`-weakly
regular. -/
theorem IsStandardGraded.exists_homogeneous_isWeaklyRegular_artinian
    [IsNoetherianRing A] [Nontrivial A] (hstd : IsStandardGraded k 𝒜)
    (hCM : have : (irrelevant 𝒜).toIdeal.IsMaximal :=
        TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
      Module.IsCohenMacaulay (Localization.AtPrime (irrelevant 𝒜).toIdeal)
        (Localization.AtPrime (irrelevant 𝒜).toIdeal))
    {d : ℕ}
    (hdim : have : (irrelevant 𝒜).toIdeal.IsMaximal :=
        TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
      ringKrullDim (Localization.AtPrime (irrelevant 𝒜).toIdeal) = (d : WithBot ℕ∞)) :
    ∃ fs : List (A × ℕ),
      fs.length = d ∧ (∀ p ∈ fs, 1 ≤ p.2 ∧ p.1 ∈ 𝒜 p.2) ∧
      RingTheory.Sequence.IsWeaklyRegular A (fs.map Prod.fst) ∧
      IsArtinianRing (A ⧸ Ideal.ofList (fs.map Prod.fst)) := by
  classical
  induction d generalizing A with
  | zero =>
    have : IsArtinianRing A := isArtinianRing_of_ringKrullDim_eq_zero 𝒜 hstd hdim
    exact ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim,
      RingTheory.Sequence.IsWeaklyRegular.nil A A, Ideal.Quotient.mk_surjective.isArtinianRing⟩
  | succ d ih =>
    have : (irrelevant 𝒜).toIdeal.IsMaximal :=
      TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
    let m : Ideal A := (irrelevant 𝒜).toIdeal
    let Aₘ := Localization.AtPrime m
    have hm_ne_bot : m ≠ ⊥ := by
      intro hm0
      have hmax0 : IsLocalRing.maximalIdeal Aₘ = ⊥ :=
        (IsLocalization.AtPrime.map_eq_maximalIdeal m Aₘ).symm.trans
          ((congrArg (Ideal.map (algebraMap A Aₘ)) hm0).trans
            (Ideal.map_bot (f := algebraMap A Aₘ)))
      have h0 := ringKrullDim_eq_zero_of_isField (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hmax0)
      rw [hdim] at h0
      exact absurd (by exact_mod_cast h0 : d + 1 = 0) (Nat.succ_ne_zero d)
    have hass_fin : (associatedPrimes Aₘ Aₘ).Finite := associatedPrimes.finite Aₘ Aₘ
    let s : Finset (Ideal A) := hass_fin.toFinset.image (Ideal.comap (algebraMap A Aₘ))
    have hs_prime : ∀ p ∈ s, p.IsPrime := fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact (AssociatedPrimes.mem_iff.mp (hass_fin.mem_toFinset.mp hq)).isPrime.comap _
    have hs_hom : ∀ p ∈ s, p.IsHomogeneous 𝒜 := fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact isHomogeneous_comap_associatedPrime_localization 𝒜 hstd.1 inferInstance
        (hass_fin.mem_toFinset.mp hq)
    have hs_not : ∀ p ∈ s, ¬ m ≤ p := by
      rintro p hp hm_le
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hq_ass : IsAssociatedPrime q Aₘ :=
        AssociatedPrimes.mem_iff.mp (hass_fin.mem_toFinset.mp hq)
      have hq_eq : q = IsLocalRing.maximalIdeal Aₘ := le_antisymm
        (IsLocalRing.le_maximalIdeal hq_ass.isPrime.ne_top)
        (by rwa [← IsLocalization.AtPrime.map_eq_maximalIdeal m Aₘ, Ideal.map_le_iff_le_comap])
      have hcm_dim := hCM.ringKrullDim_quotient_eq_supportDim hq_ass
      rw [hq_eq, ringKrullDim_eq_zero_of_isField (Ideal.Quotient.field _).toIsField,
        Module.supportDim_self_eq_ringKrullDim, hdim] at hcm_dim
      have : (0 : ℕ) = d + 1 := by exact_mod_cast hcm_dim
      omega
    obtain ⟨e, he, x, hx_deg, hx_m, hx_avoid⟩ :=
      exists_homogeneous_mem_notMem_of_finite_primes 𝒜 (irrelevant 𝒜).isHomogeneous le_rfl
        hs_prime hs_hom hs_not hm_ne_bot
    have hx_loc_m : algebraMap A Aₘ x ∈ IsLocalRing.maximalIdeal Aₘ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff Aₘ m x).mpr hx_m
    have hx_loc_reg : IsSMulRegular Aₘ (algebraMap A Aₘ x) := by
      by_contra hnot
      have hmem : algebraMap A Aₘ x ∈ ⋃ q ∈ associatedPrimes Aₘ Aₘ, (q : Set Aₘ) := by
        rw [biUnion_associatedPrimes_eq_compl_regular Aₘ Aₘ]; exact hnot
      obtain ⟨q, hq_ass, hxq⟩ := Set.mem_iUnion₂.mp hmem
      exact hx_avoid (q.comap (algebraMap A Aₘ))
        (Finset.mem_image.mpr ⟨q, hass_fin.mem_toFinset.mpr hq_ass, rfl⟩) hxq
    have hx_reg : IsSMulRegular A x :=
      (isSMulRegular_iff_localization_irrelevant 𝒜 hstd.1 x).mpr hx_loc_reg
    let I : Ideal A := Ideal.span {x}
    have hI_hom : I.IsHomogeneous 𝒜 := Ideal.isHomogeneous_span_singleton 𝒜 ⟨e, hx_deg⟩
    have hI_le_m : I ≤ m := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_m)
    let B := A ⧸ I
    let ℬ : ℕ → Submodule k B := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
    let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI_hom
    have hstdB : IsStandardGraded k ℬ := hstd.quotient hI_hom
    have : Nontrivial B := nontrivial_quotient_of_le_irrelevant 𝒜 hstd.1 hI_le_m
    have : IsNoetherianRing B :=
      isNoetherianRing_of_surjective A B (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have : (irrelevant ℬ).toIdeal.IsMaximal :=
      TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant ℬ hstdB.1
    have : IsLocalization (irrelevant ℬ).toIdeal.primeCompl
        (Aₘ ⧸ I.map (algebraMap A Aₘ)) :=
      isLocalization_quotient_irrelevant_primeCompl 𝒜 hstd hI_hom hI_le_m
    let eSpan : (Aₘ ⧸ Ideal.span {algebraMap A Aₘ x}) ≃+*
        Localization.AtPrime (irrelevant ℬ).toIdeal :=
      (Ideal.quotientEquivAlgOfEq Aₘ (by simp [I, Ideal.map_span] :
        Ideal.span {algebraMap A Aₘ x} = I.map (algebraMap A Aₘ))).toRingEquiv.trans
        (IsLocalization.algEquiv (irrelevant ℬ).toIdeal.primeCompl
          (Aₘ ⧸ I.map (algebraMap A Aₘ))
          (Localization.AtPrime (irrelevant ℬ).toIdeal)).toRingEquiv
    have : IsLocalRing (Aₘ ⧸ Ideal.span {algebraMap A Aₘ x}) := eSpan.symm.isLocalRing
    have hdimB : ringKrullDim (Localization.AtPrime (irrelevant ℬ).toIdeal) = (d : WithBot ℕ∞) := by
      rw [← ringKrullDim_eq_of_ringEquiv eSpan]
      have hstep := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hx_loc_reg hx_loc_m
      rw [hdim, Nat.cast_succ] at hstep; exact ENat.WithBot.add_one_cancel.mp hstep
    have hCMB : Module.IsCohenMacaulay (Localization.AtPrime (irrelevant ℬ).toIdeal)
        (Localization.AtPrime (irrelevant ℬ).toIdeal) := by
      rw [← eSpan.isCohenMacaulay_self_iff]
      let eQ : QuotSMulTop (algebraMap A Aₘ x) Aₘ ≃ₗ[Aₘ] (Aₘ ⧸ Ideal.span {algebraMap A Aₘ x}) :=
        Submodule.quotEquivOfEq _ _ (by
          rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top])
      exact (Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective
        Ideal.Quotient.mk_surjective).mp (eQ.isCohenMacaulay_iff.mp
          ((Module.isCohenMacaulay_quotSMulTop_iff hx_loc_reg hx_loc_m).mpr hCM))
    obtain ⟨ys, hys_len, hys_mem, hys_reg, hys_art⟩ := ih ℬ hstdB hCMB hdimB
    have hex_lift : ∃ as : List (A × ℕ), as.length = ys.length ∧
        (∀ p ∈ as, 1 ≤ p.2 ∧ p.1 ∈ 𝒜 p.2) ∧
        (as.map Prod.fst).map (Ideal.Quotient.mk I) = ys.map Prod.fst := by
      clear hys_len hys_reg hys_art
      induction ys with
      | nil => exact ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim, rfl⟩
      | cons y ys ih_l =>
        obtain ⟨hy_deg_pos, hy_mem⟩ := hys_mem y List.mem_cons_self
        obtain ⟨a, ha_mem, ha_mk⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp hy_mem
        obtain ⟨as, has_len, has_mem, has_mk⟩ :=
          ih_l fun z hz ↦ hys_mem z (List.mem_cons_of_mem y hz)
        refine ⟨(a, y.2) :: as, by simp [has_len], fun p hp ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp hp with hp_eq | hp'
          · exact hp_eq ▸ ⟨hy_deg_pos, ha_mem⟩
          · exact has_mem p hp'
        · rw [List.map_cons, List.map_cons, List.map_cons, ha_mk, has_mk]
    obtain ⟨as, has_len, has_mem, has_mk⟩ := hex_lift
    refine ⟨(x, e) :: as, by simp [has_len, hys_len], fun p hp ↦ ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hp with hp_eq | hp'
      · exact hp_eq ▸ ⟨he, hx_deg⟩
      · exact has_mem p hp'
    · rw [List.map_cons, RingTheory.Sequence.isWeaklyRegular_cons_iff]
      refine ⟨hx_reg, ?_⟩
      let eQuot : QuotSMulTop x A ≃ₗ[A] B := Submodule.quotEquivOfEq _ _ (by
        rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top])
      rw [← has_mk] at hys_reg
      exact (eQuot.isWeaklyRegular_congr (as.map Prod.fst)).mpr
        ((RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (R := A) (S := B)
          (M := B) (as.map Prod.fst)).mp hys_reg)
    · let eD : (A ⧸ Ideal.ofList (((x, e) :: as).map Prod.fst)) ≃+*
          (B ⧸ Ideal.ofList (ys.map Prod.fst)) :=
        (Ideal.quotientEquivAlgOfEq A (by simp [I, Ideal.ofList_cons])).toRingEquiv.trans
          ((DoubleQuot.quotQuotEquivQuotSup I (Ideal.ofList (as.map Prod.fst))).symm.trans
            (Ideal.quotientEquivAlgOfEq B (by rw [← has_mk, Ideal.map_ofList])).toRingEquiv)
      exact eD.symm.isArtinianRing

end HomogeneousRegularSystem

/-! ### 3. Stanley (1978), Theorem 4.1: Artinian and general Iwanaga–Gorenstein algebras -/

section StanleyTheoremFourOne

variable {k : Type u} [Field k]

private theorem isLocalRing_and_maximalIdeal_eq_irrelevant_of_isArtinian
    {B : Type v} [CommRing B] [Algebra k B] (ℬ : ℕ → Submodule k B) [GradedAlgebra ℬ]
    [Nontrivial B] [IsArtinianRing B] (hstd : IsStandardGraded k ℬ) :
    ∃ _hloc : IsLocalRing B, IsLocalRing.maximalIdeal B = (irrelevant ℬ).toIdeal := by
  have : (irrelevant ℬ).toIdeal.IsMaximal :=
    TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant ℬ hstd.1
  obtain ⟨_, _, N, hN⟩ :=
    ((GradedAlgebra.isArtinianRing_tfae ℬ).out 1 2).mp (inferInstance : IsArtinianRing B)
  have hpow : (irrelevant ℬ).toIdeal ^ N = ⊥ := (hstd.irrelevant_pow_eq_bot_iff N).mpr hN
  have hloc : IsLocalRing B := IsLocalRing.of_unique_max_ideal
    ⟨(irrelevant ℬ).toIdeal, inferInstance, fun M hM ↦ by
      have hle : (irrelevant ℬ).toIdeal ≤ M := fun a ha ↦ by
        have hp : a ^ N ∈ (irrelevant ℬ).toIdeal ^ N := Ideal.pow_mem_pow ha N
        rw [hpow, Ideal.mem_bot] at hp
        exact hM.isPrime.mem_of_pow_mem N (hp ▸ M.zero_mem)
      exact ((inferInstance : (irrelevant ℬ).toIdeal.IsMaximal).eq_of_le hM.ne_top hle).symm⟩
  let _ : IsLocalRing B := hloc
  exact ⟨hloc, (IsLocalRing.eq_maximalIdeal (R := B)
    (inferInstance : (irrelevant ℬ).toIdeal.IsMaximal)).symm⟩

/-- If `B = ⨁ ℬ n` is a nontrivial Artinian Iwanaga–Gorenstein standard graded `k`-algebra with
Hilbert polynomial `h : Polynomial ℤ`, then `h` is palindromic at `h.natDegree`. -/
theorem IsStandardGraded.isPalindromicAt_of_isArtinianRing_of_isIwanagaGorenstein
    {B : Type v} [CommRing B] [Algebra k B] (ℬ : ℕ → Submodule k B) [GradedAlgebra ℬ]
    [Nontrivial B] [IsArtinianRing B] [TauCeti.IsIwanagaGorenstein B]
    (hstd : IsStandardGraded k ℬ)
    {h : Polynomial ℤ} (hh : hilbertSeries k ℬ = (h : PowerSeries ℤ)) :
    PaperLib.Polynomial.IsPalindromicAt h.natDegree h := by
  classical
  obtain ⟨hloc, hmax⟩ := isLocalRing_and_maximalIdeal_eq_irrelevant_of_isArtinian ℬ hstd
  let _ : IsLocalRing B := hloc
  have hGA : IsLocalRing.IsGorensteinArtin B :=
    (IsLocalRing.isGorensteinArtin_iff_isIwanagaGorenstein B).mpr inferInstance
  have hsimple : IsSimpleModule B ((IsLocalRing.maximalIdeal B).socle B) :=
    (IsLocalRing.isGorensteinArtin_iff_isSimpleModule_socle B).mp hGA
  have hfin : ∀ n, Module.Finite k (ℬ n) := fun n ↦ moduleFinite_grade_of_isConnected ℬ hstd.1 n
  have hcoeff : ∀ n, h.coeff n = (Module.finrank k (ℬ n) : ℤ) := fun n ↦ by
    simpa [coeff_hilbertSeries] using (congr_arg (PowerSeries.coeff n) hh).symm
  set N : ℕ := h.natDegree
  have hvan : ∀ n > N, ℬ n = ⊥ := fun n hn ↦ by
    have h0 : h.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hn
    rw [hcoeff n] at h0; exact Submodule.finrank_eq_zero.mp (by exact_mod_cast h0)
  have hBN_ne : ℬ N ≠ ⊥ := by
    by_cases hN0 : N = 0
    · rw [hN0]; intro hbot
      have h1 : (1 : B) ∈ ℬ 0 := SetLike.GradedOne.one_mem
      rw [hbot, Submodule.mem_bot] at h1; exact one_ne_zero h1
    · have hlc : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by
        have := hPoly_coeff_zero_eq_one ℬ hstd.1 hh
        rw [h0, Polynomial.coeff_zero] at this; exact zero_ne_one this
      change h.coeff N ≠ 0 at hlc; rw [hcoeff N] at hlc
      intro hbot; rw [hbot, finrank_bot, Nat.cast_zero] at hlc; exact hlc rfl
  let S : Ideal B := (IsLocalRing.maximalIdeal B).socle B
  have hBN_le_S : ℬ N ≤ S.restrictScalars k := by
    intro x hx; rw [Submodule.restrictScalars_mem]
    change ∀ a ∈ IsLocalRing.maximalIdeal B, a • x = 0
    rw [hmax, hstd.irrelevant_eq_span_grade_one]
    let ann : Ideal B :=
      { carrier := {a : B | a • x = 0}
        zero_mem' := zero_smul B x
        add_mem' := fun ha hb ↦ by change (_ + _) • x = 0; rw [add_smul, ha, hb, add_zero]
        smul_mem' := fun r a ha ↦ by
          change (r • a) • x = 0
          simp only [smul_eq_mul] at ha ⊢
          rw [mul_assoc, ha, mul_zero] }
    intro a ha; change a ∈ ann
    exact (Ideal.span_le.mpr fun b hb ↦ by
      change b • x = 0; rw [smul_eq_mul]
      have hmul : b * x ∈ ℬ (1 + N) := SetLike.mul_mem_graded hb hx
      rwa [hvan (1 + N) (Nat.lt_add_of_pos_left one_pos), Submodule.mem_bot] at hmul) ha
  have hS_ne_bot : S ≠ ⊥ := by
    rw [ne_eq, Ideal.socle_maximalIdeal_eq_bot_iff]; exact not_subsingleton B
  obtain ⟨s₀, hs₀, hs₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne_bot
  have hspan_B : Submodule.span B ({⟨s₀, hs₀⟩} : Set S) = ⊤ := by
    rcases hsimple.eq_bot_or_eq_top (Submodule.span B ({⟨s₀, hs₀⟩} : Set S)) with hbot | htop
    · exfalso
      have hmem : (⟨s₀, hs₀⟩ : S) ∈ (⊥ : Submodule B S) :=
        hbot ▸ Submodule.subset_span (Set.mem_singleton _)
      rw [Submodule.mem_bot] at hmem
      exact hs₀_ne (congr_arg Subtype.val hmem)
    · exact htop
  have hS_eq_span : S.restrictScalars k = Submodule.span k ({s₀} : Set B) := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hs₀))
    have hx_top : (⟨x, hx⟩ : S) ∈ Submodule.span B ({⟨s₀, hs₀⟩} : Set S) := by rw [hspan_B]; trivial
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx_top
    have hbx : b * s₀ = x := by simpa [smul_eq_mul] using congr_arg Subtype.val hb
    obtain ⟨c, hc⟩ := TauCeti.GradedAlgebra.exists_sub_algebraMap_mem_irrelevant ℬ hstd.1 b
    have hkill : (b - algebraMap k B c) * s₀ = 0 := by
      simpa [smul_eq_mul] using hs₀ _ (hmax ▸ hc)
    have hx_c : c • s₀ = x := by
      rw [Algebra.smul_def, ← hbx,
        show algebraMap k B c * s₀ = b * s₀ - (b - algebraMap k B c) * s₀ by ring, hkill, sub_zero]
    exact hx_c ▸ (Submodule.span k {s₀}).smul_mem c (Submodule.subset_span (Set.mem_singleton s₀))
  have : Module.Finite k (S.restrictScalars k) := by rw [hS_eq_span]; infer_instance
  have hfin_S : Module.finrank k (S.restrictScalars k) = 1 := by
    rw [hS_eq_span, finrank_span_singleton hs₀_ne]
  have _ := hfin N
  have hfin_BN : Module.finrank k (ℬ N) = 1 := by
    have hle := Submodule.finrank_mono hBN_le_S
    have hpos := (Module.finrank_pos_iff (R := k) (M := ℬ N)).mpr
      (Submodule.nontrivial_iff_ne_bot.mpr hBN_ne)
    omega
  obtain ⟨t₀, ht₀_BN, ht₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hBN_ne
  have ht₀_S : t₀ ∈ S := hBN_le_S ht₀_BN
  have hfin_le : ∀ i ≤ N, Module.finrank k (ℬ i) ≤ Module.finrank k (ℬ (N - i)) := by
    intro i hi; have _ := hfin i; have _ := hfin (N - i)
    let pair : ℬ i →ₗ[k] (ℬ (N - i) →ₗ[k] ℬ N) :=
      { toFun := fun a ↦
          { toFun := fun y ↦ ⟨(a : B) * (y : B), by
              have h := SetLike.mul_mem_graded a.2 y.2; rwa [Nat.add_sub_of_le hi] at h⟩
            map_add' := fun y₁ y₂ ↦ Subtype.ext (mul_add _ _ _)
            map_smul' := fun c y ↦ Subtype.ext (by simp [Algebra.smul_def]; ring) }
        map_add' := fun a₁ a₂ ↦ by ext y; simp [LinearMap.add_apply, Submodule.coe_add, add_mul]
        map_smul' := fun c a ↦ by
          ext y; simp [LinearMap.smul_apply, SetLike.val_smul, Algebra.smul_def, mul_assoc] }
    have hpair_inj : Function.Injective pair := by
      rw [injective_iff_map_eq_zero]; intro a ha_zero; by_contra ha_ne
      have ha_val_ne : (a : B) ≠ 0 := fun h0 ↦ ha_ne (Subtype.ext h0)
      let K : Ideal B := Ideal.span {(a : B)}
      have hK_ne : K ≠ ⊥ := fun hbot ↦ ha_val_ne
        ((Submodule.mem_bot B).mp (hbot ▸ Ideal.subset_span (Set.mem_singleton _)))
      have hKS_comap_ne : Submodule.comap S.subtype K ≠ ⊥ := fun hbot ↦ by
        apply Submodule.inf_socle_maximalIdeal_ne_bot hK_ne
        rw [Submodule.eq_bot_iff]
        intro x hx
        have hmem : (⟨x, hx.2⟩ : S) ∈ (⊥ : Submodule B S) := hbot ▸ hx.1
        rw [Submodule.mem_bot] at hmem
        exact congr_arg Subtype.val hmem
      have hS_le_K : S ≤ K := by
        rcases hsimple.eq_bot_or_eq_top (Submodule.comap S.subtype K) with hbot | htop
        · exact absurd hbot hKS_comap_ne
        · intro y hy; have : (⟨y, hy⟩ : S) ∈ Submodule.comap S.subtype K := by rw [htop]; trivial
          exact this
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hS_le_K ht₀_S)
      have hproj : t₀ = (decompose ℬ ((a : B) * b) N : B) := by
        rw [← hb, decompose_of_mem_same ℬ ht₀_BN]
      rw [coe_decompose_mul_of_left_mem ℬ N a.2] at hproj
      simp only [hi, ↓reduceIte] at hproj
      have ha_zero_y := congr_arg Subtype.val
        (LinearMap.congr_fun ha_zero ⟨(decompose ℬ b (N - i) : B), (decompose ℬ b (N - i)).2⟩)
      change (a : B) * (decompose ℬ b (N - i) : B) = 0 at ha_zero_y
      exact ht₀_ne (hproj.trans ha_zero_y)
    have hle := LinearMap.finrank_le_finrank_of_injective hpair_inj
    rwa [Module.finrank_linearMap, hfin_BN, mul_one] at hle
  rw [PaperLib.Polynomial.isPalindromicAt_iff_coeff]; refine ⟨le_rfl, fun i hi ↦ ?_⟩
  rw [hcoeff (N - i), hcoeff i]
  have h1 := hfin_le i hi; have h2 := hfin_le (N - i) (Nat.sub_le N i)
  rw [Nat.sub_sub_self hi] at h2; exact_mod_cast le_antisymm h2 h1

private lemma isWeaklyRegular_of_isLocalization {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] (S : Submonoid R) [IsLocalization S R'] {L : List R}
    (h : RingTheory.Sequence.IsWeaklyRegular R L) :
    RingTheory.Sequence.IsWeaklyRegular R' (L.map (algebraMap R R')) := by
  have _ : Module.Flat R R' := IsLocalization.flat R' S
  have hA : RingTheory.Sequence.IsWeaklyRegular R' L :=
    ((TensorProduct.rid R R').isWeaklyRegular_congr L).mp (h.isWeaklyRegular_lTensor (M₂ := R'))
  exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff R' R' L).mpr hA

private lemma isPalindromicAt_geomSum (e : ℕ) (he : 1 ≤ e) :
    PaperLib.Polynomial.IsPalindromicAt (e - 1)
      (∑ j ∈ Finset.range e, (Polynomial.X : Polynomial ℤ) ^ j) := by
  have heq : ∑ j ∈ Finset.range e, (Polynomial.X : Polynomial ℤ) ^ j =
      PaperLib.Polynomial.symmInterval ℤ (e - 1) 0 := by
    rw [PaperLib.Polynomial.symmInterval_def, tsub_zero]; congr 1; ext j
    simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [heq]; exact PaperLib.Polynomial.isPalindromicAt_symmInterval ℤ (e - 1) 0

private lemma monic_geomSum (e : ℕ) (he : 1 ≤ e) :
    (∑ j ∈ Finset.range e, (Polynomial.X : Polynomial ℤ) ^ j).Monic ∧
    (∑ j ∈ Finset.range e, (Polynomial.X : Polynomial ℤ) ^ j).natDegree = e - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' he; rw [add_tsub_cancel_right]
  let p : Polynomial ℤ := ∑ j ∈ Finset.range (m + 1), Polynomial.X ^ j
  have hcoeff (n : ℕ) : p.coeff n = if n ≤ m then 1 else 0 := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Finset.sum_ite_eq,
      Finset.mem_range]
    split_ifs <;> omega
  have hdeg : p.natDegree = m := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      rw [hcoeff, ite_eq_right (by omega)])
    (Polynomial.le_natDegree_of_ne_zero (by simp [hcoeff m]))
  refine ⟨?_, hdeg⟩
  change p.leadingCoeff = 1; rw [Polynomial.leadingCoeff, hdeg, hcoeff m, ite_eq_left le_rfl]

private lemma exists_hilbertFactor_of_isCohenMacaulay
    {A : Type v} [CommRing A] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    [TauCeti.Ring.IsCohenMacaulay A] (hstd : IsStandardGraded k 𝒜)
    {d : ℕ} {h : Polynomial ℤ}
    (hh : hilbertSeries k 𝒜 * (1 - PowerSeries.X) ^ d = (h : PowerSeries ℤ))
    (heval : h.eval 1 ≠ 0) :
    ∃ (fs : List (A × ℕ)) (hB P : Polynomial ℤ),
      Nontrivial A ∧
      fs.length = d ∧
      (∀ p ∈ fs, 1 ≤ p.2 ∧ p.1 ∈ 𝒜 p.2) ∧
      RingTheory.Sequence.IsWeaklyRegular A (fs.map Prod.fst) ∧
      IsArtinianRing (A ⧸ Ideal.ofList (fs.map Prod.fst)) ∧
      Ideal.ofList (fs.map Prod.fst) ≤ (irrelevant 𝒜).toIdeal ∧
      (Ideal.ofList (fs.map Prod.fst)).IsHomogeneous 𝒜 ∧
      hilbertSeries k
          (TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.ofList (fs.map Prod.fst))) =
        (hB : PowerSeries ℤ) ∧
      (hB : PowerSeries ℤ) = hilbertSeries k 𝒜 *
        (fs.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod ∧
      hB = h * P ∧ P.Monic ∧ PaperLib.Polynomial.IsPalindromicAt P.natDegree P ∧
      hB.natDegree = h.natDegree + P.natDegree := by
  classical
  have : Nontrivial A := by
    rcases subsingleton_or_nontrivial A with hsub | hnt
    · exfalso
      have hser0 : hilbertSeries k 𝒜 = 0 := by
        ext n; rw [coeff_hilbertSeries, map_zero,
          (Submodule.eq_bot_of_subsingleton (p := 𝒜 n)), finrank_bot, Nat.cast_zero]
      rw [hser0, zero_mul] at hh
      have h0 : h = 0 := by
        ext n; simpa [Polynomial.coeff_coe] using (congr_arg (PowerSeries.coeff n) hh).symm
      rw [h0, Polynomial.eval_zero] at heval; exact heval rfl
    · exact hnt
  have : (irrelevant 𝒜).toIdeal.IsMaximal :=
    TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
  let m : Ideal A := (irrelevant 𝒜).toIdeal
  let Aₘ := Localization.AtPrime m
  have hCM_loc : Module.IsCohenMacaulay Aₘ Aₘ :=
    TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization m
  have : IsNoetherianRing Aₘ := IsLocalization.isNoetherianRing m.primeCompl Aₘ inferInstance
  obtain ⟨r, hr_dim⟩ := IsLocalRing.exists_ringKrullDim_eq_natCast (R := Aₘ)
  obtain ⟨fs, hfs_len, hfs_mem, hfs_reg, hArt_B⟩ :=
    hstd.exists_homogeneous_isWeaklyRegular_artinian 𝒜 hCM_loc hr_dim
  let xs : List A := fs.map Prod.fst
  let I : Ideal A := Ideal.ofList xs
  have hI_hom : I.IsHomogeneous 𝒜 :=
    TauCeti.GradedAlgebra.isHomogeneous_ofList 𝒜 fun p hp ↦ (hfs_mem p hp).2
  have hI_le_m : I ≤ m := Ideal.span_le.mpr fun x hx ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact mem_irrelevant_of_mem 𝒜 (hfs_mem p hp).1 (hfs_mem p hp).2
  have : Nontrivial (A ⧸ I) := nontrivial_quotient_of_le_irrelevant 𝒜 hstd.1 hI_le_m
  let B := A ⧸ I
  let ℬ : ℕ → Submodule k B := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
  let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI_hom
  have hstdB : IsStandardGraded k ℬ := hstd.quotient hI_hom
  have hfin_B : ∀ n, Module.Finite k (ℬ n) := fun n ↦ moduleFinite_grade_of_isConnected ℬ hstdB.1 n
  have hfin_A : ∀ n, Module.Finite k (𝒜 n) := fun n ↦ moduleFinite_grade_of_isConnected 𝒜 hstd.1 n
  obtain ⟨_, _, M, hM⟩ := ((GradedAlgebra.isArtinianRing_tfae ℬ).out 1 2).mp hArt_B
  obtain ⟨hB, hhB, hB_coeff, _⟩ :=
    exists_polynomial_hilbertSeries_of_eventually_bot ℬ (s := M) fun n hn ↦ hM n hn.le
  have hB_eval : hB.eval 1 ≠ 0 := by
    have hcoeff0 : hB.coeff 0 = 1 := hPoly_coeff_zero_eq_one ℬ hstdB.1 hhB
    have hge : 1 ≤ hB.eval 1 := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
      simp only [_root_.pow_zero, mul_one, one_pow, hcoeff0]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range hB.natDegree) ↦
        (by rw [hB_coeff]; exact Nat.cast_nonneg _ : 0 ≤ hB.coeff (i + 1))]
    omega
  have hhB_mul : (hB : PowerSeries ℤ) =
      hilbertSeries k 𝒜 * (fs.map (fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ))).prod := by
    rw [← hhB]
    simpa only [hilbertSeries_def, I, xs] using
      TauCeti.GradedAlgebra.mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℤ) 𝒜 fs
        (fun p hp ↦ (hfs_mem p hp).2) hfs_reg
  let P_list : List (Polynomial ℤ) := fs.map fun p ↦ ∑ j ∈ Finset.range p.2, Polynomial.X ^ j
  let P : Polynomial ℤ := P_list.prod
  have hP_coe : (P : PowerSeries ℤ) =
      (fs.map fun p ↦ ∑ j ∈ Finset.range p.2, (PowerSeries.X : PowerSeries ℤ) ^ j).prod := by
    change Polynomial.coeToPowerSeries.ringHom P_list.prod = _; rw [map_list_prod]
    simp [P_list, List.map_map, Function.comp_def, map_sum, map_pow]
  have hprod_eq : (fs.map (fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ))).prod =
      (P : PowerSeries ℤ) * (1 - PowerSeries.X) ^ r := by
    rw [hP_coe, ← hfs_len, ← List.prod_replicate, ← List.map_const', ← List.prod_map_mul]
    congr 1; exact List.map_congr_left fun p _ ↦ (geom_sum_mul_neg PowerSeries.X p.2).symm
  have hpoly_eq : hB * (1 - Polynomial.X) ^ d = h * P * (1 - Polynomial.X) ^ r := by
    have hps : ((hB * (1 - Polynomial.X) ^ d : Polynomial ℤ) : PowerSeries ℤ) =
        ((h * P * (1 - Polynomial.X) ^ r : Polynomial ℤ) : PowerSeries ℤ) := by
      have h1 : ((hB * (1 - Polynomial.X) ^ d : Polynomial ℤ) : PowerSeries ℤ) =
          (hB : PowerSeries ℤ) * (1 - PowerSeries.X) ^ d := by
        change Polynomial.coeToPowerSeries.ringHom _ = _; simp [map_mul, map_pow, map_sub]
      have h2 : ((h * P * (1 - Polynomial.X) ^ r : Polynomial ℤ) : PowerSeries ℤ) =
          (h : PowerSeries ℤ) * (P : PowerSeries ℤ) * (1 - PowerSeries.X) ^ r := by
        change Polynomial.coeToPowerSeries.ringHom _ = _; simp [map_mul, map_pow, map_sub]
      rw [h1, h2, hhB_mul, hprod_eq, ← hh]; ring
    ext n; simpa only [Polynomial.coeff_coe] using congr_arg (PowerSeries.coeff n) hps
  have hP_eval : P.eval 1 ≠ 0 := by
    have hev : P.eval 1 = (P_list.map (Polynomial.eval 1)).prod := by
      change Polynomial.evalRingHom 1 P_list.prod = _; rw [map_list_prod]; rfl
    rw [hev]; apply List.prod_ne_zero; intro h0
    obtain ⟨q, hq, hq0⟩ := List.mem_map.mp h0; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    change (∑ j ∈ Finset.range p.2, Polynomial.X ^ j).eval 1 = 0 at hq0
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hq0
    exact Nat.cast_ne_zero.mpr (by have := (hfs_mem p hp).1; omega) hq0
  have hX1_ne : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := fun h0 ↦ by
    have := congr_arg (Polynomial.eval 0) h0; simp at this
  have hdr : d = r := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcancel : hB = h * P * (1 - Polynomial.X) ^ (r - d) := mul_right_cancel₀
        (pow_ne_zero d hX1_ne) (by
          rw [hpoly_eq, mul_assoc (h * P), ← pow_add, Nat.sub_add_cancel hlt.le])
      have hev := congr_arg (Polynomial.eval 1) hcancel
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, sub_self,
        zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero] at hev
      exact hB_eval hev
    · have hcancel : hB * (1 - Polynomial.X) ^ (d - r) = h * P := mul_right_cancel₀
        (pow_ne_zero r hX1_ne) (by
          rw [← hpoly_eq, mul_assoc hB, ← pow_add, Nat.sub_add_cancel hgt.le])
      have hev := congr_arg (Polynomial.eval 1) hcancel
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, sub_self,
        zero_pow (Nat.sub_ne_zero_of_lt hgt), mul_zero] at hev
      exact (mul_ne_zero heval hP_eval) hev.symm
  subst hdr
  have hhB_eq : hB = h * P := mul_right_cancel₀ (pow_ne_zero d hX1_ne) hpoly_eq
  have hP_pal_monic : ∀ (ls : List (A × ℕ)), (∀ p ∈ ls, 1 ≤ p.2) →
      let Q := (ls.map fun p ↦ ∑ j ∈ Finset.range p.2, (Polynomial.X : Polynomial ℤ) ^ j).prod
      Q.Monic ∧ PaperLib.Polynomial.IsPalindromicAt Q.natDegree Q := fun ls hls ↦ by
    induction ls with
    | nil => exact ⟨Polynomial.monic_one, by simp⟩
    | cons p ps ih =>
      have hp1 : 1 ≤ p.2 := hls p List.mem_cons_self
      obtain ⟨hQ_monic, hQ_pal⟩ := ih fun q hq ↦ hls q (List.mem_cons_of_mem p hq)
      obtain ⟨hG_monic, hG_deg⟩ := monic_geomSum p.2 hp1
      have hG_pal : PaperLib.Polynomial.IsPalindromicAt
          (∑ j ∈ Finset.range p.2, (Polynomial.X : Polynomial ℤ) ^ j).natDegree
          (∑ j ∈ Finset.range p.2, (Polynomial.X : Polynomial ℤ) ^ j) :=
        hG_deg ▸ isPalindromicAt_geomSum p.2 hp1
      simp only [List.map_cons, List.prod_cons]
      refine ⟨hG_monic.mul hQ_monic, ?_⟩
      rw [Polynomial.natDegree_mul' (by
        rw [hG_monic.leadingCoeff, hQ_monic.leadingCoeff, one_mul]; exact one_ne_zero)]
      exact hG_pal.mul hQ_pal
  obtain ⟨hP_monic, hP_pal⟩ := hP_pal_monic fs fun p hp ↦ (hfs_mem p hp).1
  change P.Monic at hP_monic; change PaperLib.Polynomial.IsPalindromicAt P.natDegree P at hP_pal
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hdeg_eq : hB.natDegree = h.natDegree + P.natDegree := by
    rw [hhB_eq, Polynomial.natDegree_mul (fun h0 ↦ heval (by rw [h0, Polynomial.eval_zero])) hP_ne]
  exact ⟨fs, hB, P, ‹Nontrivial A›, hfs_len, hfs_mem, hfs_reg, hArt_B, hI_le_m, hI_hom, hhB,
    hhB_mul, hhB_eq, hP_monic, hP_pal, hdeg_eq⟩

/-- **Stanley (1978), Theorem 4.1 (under standard Lean axioms, arbitrary field `k`).** Let
`A = ⨁ 𝒜 n` be an Iwanaga–Gorenstein standard graded `k`-algebra over any field `k`. If its
Hilbert series satisfies `hilbertSeries k 𝒜 * (1 - X) ^ d = h` for some `h : Polynomial ℤ` with
`h.eval 1 ≠ 0`, then `h` is palindromic at `h.natDegree`. -/
theorem IsStandardGraded.isPalindromicAt_of_isIwanagaGorenstein
    {A : Type v} [CommRing A] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    [TauCeti.IsIwanagaGorenstein A] (hstd : IsStandardGraded k 𝒜)
    {d : ℕ} {h : Polynomial ℤ}
    (hh : hilbertSeries k 𝒜 * (1 - PowerSeries.X) ^ d = (h : PowerSeries ℤ))
    (heval : h.eval 1 ≠ 0) :
    PaperLib.Polynomial.IsPalindromicAt h.natDegree h := by
  classical
  have : TauCeti.Ring.IsCohenMacaulay A := inferInstance
  obtain ⟨fs, hB, P, hntA, _, hfs_mem, hfs_reg, hArt_B, hI_le_m, hI_hom, hhB, _, hhB_eq,
      hP_monic, hP_pal, hdeg_eq⟩ :=
    exists_hilbertFactor_of_isCohenMacaulay 𝒜 hstd hh heval
  let _ : Nontrivial A := hntA
  have : (irrelevant 𝒜).toIdeal.IsMaximal :=
    TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
  let m : Ideal A := (irrelevant 𝒜).toIdeal
  let Aₘ := Localization.AtPrime m
  let xs : List A := fs.map Prod.fst
  let I : Ideal A := Ideal.ofList xs
  let B := A ⧸ I
  let ℬ : ℕ → Submodule k B := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
  let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI_hom
  have hstdB : IsStandardGraded k ℬ := hstd.quotient hI_hom
  have : Nontrivial B := nontrivial_quotient_of_le_irrelevant 𝒜 hstd.1 hI_le_m
  have : (irrelevant ℬ).toIdeal.IsMaximal :=
    TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant ℬ hstdB.1
  obtain ⟨hlocB, hmaxB⟩ := isLocalRing_and_maximalIdeal_eq_irrelevant_of_isArtinian ℬ hstdB
  let _ : IsLocalRing B := hlocB
  have : IsLocalization (irrelevant ℬ).toIdeal.primeCompl (Aₘ ⧸ I.map (algebraMap A Aₘ)) :=
    isLocalization_quotient_irrelevant_primeCompl 𝒜 hstd hI_hom hI_le_m
  let eB : B ≃ₐ[B] Localization.AtPrime (irrelevant ℬ).toIdeal :=
    IsLocalization.atUnits B (irrelevant ℬ).toIdeal.primeCompl fun x hx ↦ by
      rw [IsUnit.mem_submonoid_iff]
      exact IsLocalRing.notMem_maximalIdeal.mp (hmaxB ▸ hx)
  let eQuot : B ≃+* (Aₘ ⧸ Ideal.ofList (xs.map (algebraMap A Aₘ))) :=
    eB.toRingEquiv.trans
      ((IsLocalization.algEquiv (irrelevant ℬ).toIdeal.primeCompl
        (Localization.AtPrime (irrelevant ℬ).toIdeal)
        (Aₘ ⧸ I.map (algebraMap A Aₘ))).toRingEquiv.trans
        (Ideal.quotientEquivAlgOfEq Aₘ (I := I.map (algebraMap A Aₘ))
          (J := Ideal.ofList (xs.map (algebraMap A Aₘ)))
          (by simp [I])).toRingEquiv)
  have hxs_loc_reg : RingTheory.Sequence.IsRegular Aₘ (xs.map (algebraMap A Aₘ)) :=
    RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal (L := Aₘ)
      (fun y hy ↦ by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Aₘ m a).mpr
          (hI_le_m (Ideal.subset_span ha)))
      (isWeaklyRegular_of_isLocalization m.primeCompl hfs_reg)
  have : TauCeti.IsIwanagaGorenstein Aₘ := TauCeti.IsIwanagaGorenstein.localization m.primeCompl
  have : TauCeti.IsIwanagaGorenstein (Aₘ ⧸ Ideal.ofList (xs.map (algebraMap A Aₘ))) :=
    (TauCeti.isIwanagaGorenstein_iff_quotient_ofList hxs_loc_reg).mp inferInstance
  have : TauCeti.IsIwanagaGorenstein B := eQuot.isIwanagaGorenstein_iff.mpr inferInstance
  have hB_pal : PaperLib.Polynomial.IsPalindromicAt hB.natDegree hB :=
    hstdB.isPalindromicAt_of_isArtinianRing_of_isIwanagaGorenstein ℬ hhB
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have href : hB = h.reflect h.natDegree * P := calc
    hB = hB.reflect hB.natDegree := hB_pal.reflect_eq.symm
    _ = (h * P).reflect (h.natDegree + P.natDegree) := by rw [hdeg_eq, ← hhB_eq]
    _ = h.reflect h.natDegree * P.reflect P.natDegree := Polynomial.reflect_mul h P le_rfl le_rfl
    _ = h.reflect h.natDegree * P := by rw [hP_pal.reflect_eq]
  exact PaperLib.Polynomial.isPalindromicAt_iff.mpr
    ⟨le_rfl, mul_right_cancel₀ hP_ne (href.symm.trans hhB_eq)⟩

end StanleyTheoremFourOne

/-! ### 4. Stanley (1978), Theorem 4.4 and equivalence corollary -/

section StanleyTheoremFourFour

/-- **Stanley's Gorenstein Criterion for Graded Cohen–Macaulay Domains** (R. P. Stanley,
*Hilbert functions of graded algebras*, Adv. Math. **28** (1978), pp. 57–83, Theorem 4.4):
let `A = ⨁ 𝒜 n` be a standard graded `k`-algebra over a field `k` that is an integral domain and
a Cohen–Macaulay ring (`TauCeti.Ring.IsCohenMacaulay A`). If the Hilbert series of `𝒜` satisfies
`hilbertSeries k 𝒜 * (1 - X) ^ d = (h : PowerSeries ℤ)` for some `h : Polynomial ℤ` with
`h.eval 1 ≠ 0` and `PaperLib.Polynomial.IsPalindromicAt h.natDegree h`, then `A` is
Iwanaga–Gorenstein (`TauCeti.IsIwanagaGorenstein A`). -/
theorem stanley_cm_domain_isIwanagaGorenstein_of_isPalindromic
    {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    [IsDomain A] [TauCeti.Ring.IsCohenMacaulay A]
    (hstd : IsStandardGraded k 𝒜)
    {d : ℕ} {h : Polynomial ℤ}
    (hh : hilbertSeries k 𝒜 * (1 - PowerSeries.X) ^ d = (h : PowerSeries ℤ))
    (heval : h.eval 1 ≠ 0)
    (hpal : PaperLib.Polynomial.IsPalindromicAt h.natDegree h) :
    TauCeti.IsIwanagaGorenstein A := by
  classical
  obtain ⟨fs, hB, P, _, _, hfs_mem, _, _, _, _, hhB, hhB_mul, hhB_eq, _, hP_pal, hdeg_eq⟩ :=
    exists_hilbertFactor_of_isCohenMacaulay 𝒜 hstd hh heval
  have _ : ∀ n, Module.Finite k (𝒜 n) := fun n ↦ moduleFinite_grade_of_isConnected 𝒜 hstd.1 n
  let r : ℕ := fs.length
  let w : Fin r → ℕ := fun i ↦ fs[i].2
  have hw : ∀ i, 1 ≤ w i := fun i ↦ (hfs_mem fs[i] (List.getElem_mem ..)).1
  let S := MvPolynomial (Fin r) k
  let 𝒮 : ℕ → Submodule k S := MvPolynomial.weightedHomogeneousSubmodule k w
  let := MvPolynomial.weightedGradedAlgebra k w
  have _ : ∀ n, Module.Finite k (𝒮 n) := moduleFinite_weightedHomogeneousSubmodule k hw
  have _ : TauCeti.IsIwanagaGorenstein S := MvPolynomial.isIwanagaGorenstein_of_field (Fin r) k
  let φ : S →ₐ[k] A := MvPolynomial.aeval fun i : Fin r ↦ fs[i].1
  let _ : Algebra S A := RingHom.toAlgebra φ.toRingHom
  have _ : IsScalarTower k S A := IsScalarTower.of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have hgr : ∀ n, ∀ s ∈ 𝒮 n, algebraMap S A s ∈ 𝒜 n := fun n s hs ↦ by
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hs
    change φ s ∈ 𝒜 n
    exact hs.aeval_mem (fun i ↦ (hfs_mem fs[i] (List.getElem_mem ..)).2)
  have hIrr_map :
      (irrelevant 𝒮).toIdeal.map (algebraMap S A) = Ideal.ofList (fs.map Prod.fst) := by
    rw [irrelevant_weightedHomogeneousSubmodule_eq_span_X k hw, Ideal.map_span, Ideal.ofList]
    congr 1; ext a
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_ofPred_eq, List.mem_map]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨fs[i], List.getElem_mem .., ?_⟩, fun ⟨p, hp, hpa⟩ ↦ ?_⟩
    · change φ (MvPolynomial.X i) = a at hi; rwa [MvPolynomial.aeval_X] at hi
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      refine ⟨⟨i, hi⟩, ?_⟩
      change φ (MvPolynomial.X ⟨i, hi⟩) = _; rw [MvPolynomial.aeval_X]; exact hpa
  have hhB' : hilbertSeries k (TauCeti.GradedAlgebra.quotientPiece 𝒜
      ((irrelevant 𝒮).toIdeal.map (algebraMap S A))) = (hB : PowerSeries ℤ) := by
    rw [hIrr_map]; exact hhB
  have hhs := hilbertSeries_weightedMvPolynomial_mul k w hw
  have hprod_eq : (fs.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod =
      ∏ i : Fin r, (1 - PowerSeries.X ^ w i) := by
    rw [← List.toFinset_finRange r, List.prod_toFinset _ (List.nodup_finRange r)]
    congr 1
    refine List.ext_getElem (by simp [r]) fun i hi₁ hi₂ ↦ ?_
    simp [w]
  have hh_eq : hilbertSeries k 𝒜 = (hB : PowerSeries ℤ) * hilbertSeries k 𝒮 := calc
    hilbertSeries k 𝒜
        = hilbertSeries k 𝒜 * (hilbertSeries k 𝒮 * ∏ i : Fin r, (1 - PowerSeries.X ^ w i)) := by
            rw [hhs, mul_one]
    _ = (hilbertSeries k 𝒜 *
          (fs.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod) *
          hilbertSeries k 𝒮 := by rw [← hprod_eq]; ring
    _ = (hB : PowerSeries ℤ) * hilbertSeries k 𝒮 := by rw [← hhB_mul]
  have hB_pal : PaperLib.Polynomial.IsPalindromicAt hB.natDegree hB := by
    rw [hdeg_eq, hhB_eq]
    exact hpal.mul hP_pal
  exact isIwanagaGorenstein_of_hilbertSeries_eq_of_isPalindromic 𝒮 𝒜 hgr hhB' hh_eq hB_pal

/-- **Stanley's Gorenstein equivalence for standard graded Cohen–Macaulay domains**: a standard
graded `k`-algebra `A = ⨁ 𝒜 n` that is a Cohen–Macaulay domain with Hilbert series
`hilbertSeries k 𝒜 * (1 - X) ^ d = h` (`h.eval 1 ≠ 0`) is Iwanaga–Gorenstein if and only if
`h` is palindromic at `h.natDegree`. -/
theorem IsStandardGraded.isIwanagaGorenstein_iff_isPalindromicAt_of_isCohenMacaulay_domain
    {k : Type u} {A : Type v} [Field k] [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
    [IsDomain A] [TauCeti.Ring.IsCohenMacaulay A]
    (hstd : IsStandardGraded k 𝒜)
    {d : ℕ} {h : Polynomial ℤ}
    (hh : hilbertSeries k 𝒜 * (1 - PowerSeries.X) ^ d = (h : PowerSeries ℤ))
    (heval : h.eval 1 ≠ 0) :
    TauCeti.IsIwanagaGorenstein A ↔ PaperLib.Polynomial.IsPalindromicAt h.natDegree h :=
  ⟨fun _ ↦ hstd.isPalindromicAt_of_isIwanagaGorenstein 𝒜 hh heval,
   fun hpal ↦ stanley_cm_domain_isIwanagaGorenstein_of_isPalindromic 𝒜 hstd hh heval hpal⟩

end StanleyTheoremFourFour

/-! ### 5. Base-case and non-domain sharpness witnesses -/

section ConcreteWitnesses

/-- Concrete positive witness on `ℚ[X]`: `MvPolynomial (Fin 1) ℚ` with its standard total-degree
grading is Iwanaga–Gorenstein, standard graded, has Hilbert series
`hilbertSeries * (1 - X) ^ 1 = 1`, and `1` is palindromic at `0`. -/
theorem isIwanagaGorenstein_and_isPalindromicAt_mvPolynomial_fin_one :
    let := MvPolynomial.gradedAlgebra (σ := Fin 1) (R := ℚ)
    TauCeti.IsIwanagaGorenstein (MvPolynomial (Fin 1) ℚ) ∧
    IsStandardGraded ℚ (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) ∧
    hilbertSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) *
      (1 - PowerSeries.X) ^ 1 = ((1 : Polynomial ℤ) : PowerSeries ℤ) ∧
    PaperLib.Polynomial.IsPalindromicAt (1 : Polynomial ℤ).natDegree (1 : Polynomial ℤ) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin 1) (R := ℚ)
  let e : MvPolynomial (Fin 1) ℚ ≃+* Polynomial ℚ :=
    (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingEquiv
  refine ⟨e.isIwanagaGorenstein_iff.mpr (TauCeti.IsIwanagaGorenstein.of_isPrincipalIdealRing _),
    isStandardGraded_mvPolynomial_fin_one,
    by simpa using hilbertSeries_mvPolynomial_fin_one_mul_one_sub_X, by simp⟩

private noncomputable def stanleyEx43Ideal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.ofList [MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 3]

private noncomputable def stanleyEx43BasisExps : Finset (Fin 2 →₀ ℕ) :=
  {0, Finsupp.single 0 1, Finsupp.single 1 1, Finsupp.single 1 2}

private lemma mem_stanleyEx43BasisExps_of_le {b e : Fin 2 →₀ ℕ}
    (he : e ∈ stanleyEx43BasisExps) (hbe : b ≤ e) : b ∈ stanleyEx43BasisExps := by
  have hb0 := hbe 0; have hb1 := hbe 1
  have he0 : e 0 ≤ 1 ∧ e 1 ≤ 2 ∧ (e 0 = 0 ∨ e 1 = 0) := by
    simp only [stanleyEx43BasisExps, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp
  have hcases : (b 0 = 0 ∧ b 1 = 0) ∨ (b 0 = 1 ∧ b 1 = 0) ∨
      (b 0 = 0 ∧ b 1 = 1) ∨ (b 0 = 0 ∧ b 1 = 2) := by omega
  simp only [stanleyEx43BasisExps, Finset.mem_insert, Finset.mem_singleton]
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    [left; (right; left); (right; right; left); (right; right; right)] <;>
    (ext i; fin_cases i <;> simp [h0, h1])

private lemma mem_stanleyEx43Ideal_iff (p : MvPolynomial (Fin 2) ℚ) :
    p ∈ stanleyEx43Ideal ↔ ∀ e ∈ stanleyEx43BasisExps, p.coeff e = 0 := by
  constructor
  · intro hp
    let J : Ideal (MvPolynomial (Fin 2) ℚ) :=
      { carrier := {q | ∀ e ∈ stanleyEx43BasisExps, q.coeff e = 0}
        zero_mem' := fun _ _ ↦ by simp
        add_mem' := fun ha hb e he ↦ by simp [ha e he, hb e he]
        smul_mem' := fun r q hq e he ↦ by
          change (r * q).coeff e = 0; rw [MvPolynomial.coeff_mul]
          refine Finset.sum_eq_zero fun ab hab ↦ ?_
          have hle : ab.2 ≤ e := fun i ↦ by
            have := congr_fun (congr_arg DFunLike.coe (Finset.mem_antidiagonal.mp hab)) i
            simp only [Finsupp.coe_add, Pi.add_apply] at this; omega
          rw [hq ab.2 (mem_stanleyEx43BasisExps_of_le he hle), mul_zero] }
    have hle : stanleyEx43Ideal ≤ J := by
      rw [stanleyEx43Ideal, Ideal.ofList, Ideal.span_le]; intro g hg e he
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hg
      have hexp : e 0 ≤ 1 ∧ e 1 ≤ 2 ∧ (e 0 = 0 ∨ e 1 = 0) := by
        simp only [stanleyEx43BasisExps, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp
      rcases hg with rfl | rfl | rfl
      · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
        intro h; have := hexp.1; rw [← h] at this; simp at this
      · rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) * MvPolynomial.X 1 =
            MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
            simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial],
          MvPolynomial.coeff_monomial, ite_eq_right_iff]
        intro h; have := hexp.2.2; rw [← h] at this; simp at this
      · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
        intro h; have := hexp.2.1; rw [← h] at this; simp at this
    exact hle hp
  · intro hp; rw [p.as_sum]
    refine stanleyEx43Ideal.sum_mem fun d hd ↦ ?_
    have hd_not : d ∉ stanleyEx43BasisExps := fun hmem ↦
      (MvPolynomial.mem_support_iff.mp hd) (hp d hmem)
    have hcases : 2 ≤ d 0 ∨ (1 ≤ d 0 ∧ 1 ≤ d 1) ∨ 3 ≤ d 1 := by
      by_contra! hnot
      have h0 : d 0 = 0 ∨ d 0 = 1 := by omega
      have h1 : d 1 = 0 ∨ d 1 = 1 ∨ d 1 = 2 := by omega
      apply hd_not; simp only [stanleyEx43BasisExps, Finset.mem_insert, Finset.mem_singleton]
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 | h1
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
      · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      all_goals omega
    have hmul_mon (u : Fin 2 →₀ ℕ) (hu_le : u ≤ d) (g : MvPolynomial (Fin 2) ℚ)
        (hg : g = MvPolynomial.monomial u 1) (hgI : g ∈ stanleyEx43Ideal) :
        MvPolynomial.monomial d (p.coeff d) ∈ stanleyEx43Ideal := by
      rw [show MvPolynomial.monomial d (p.coeff d) =
          g * MvPolynomial.monomial (d - u) (p.coeff d) by
        rw [hg, MvPolynomial.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hu_le]]
      exact stanleyEx43Ideal.mul_mem_right _ hgI
    rcases hcases with ha2 | ⟨ha1, hb1⟩ | hb3
    · exact hmul_mon (Finsupp.single 0 2) (fun i ↦ by fin_cases i <;> simp [ha2])
        (MvPolynomial.X 0 ^ 2) (by simp [MvPolynomial.X_pow_eq_monomial])
        (Ideal.subset_span (by simp))
    · exact hmul_mon (Finsupp.single 0 1 + Finsupp.single 1 1)
        (fun i ↦ by fin_cases i <;> simp [ha1, hb1]) (MvPolynomial.X 0 * MvPolynomial.X 1)
        (by simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial])
        (Ideal.subset_span (by simp))
    · exact hmul_mon (Finsupp.single 1 3) (fun i ↦ by fin_cases i <;> simp [hb3])
        (MvPolynomial.X 1 ^ 3) (by simp [MvPolynomial.X_pow_eq_monomial])
        (Ideal.subset_span (by simp))

/-- Sharpness counterexample for Stanley (1978), Theorem 4.4
(`stanley_cm_domain_isIwanagaGorenstein_of_isPalindromic`), adapted from Stanley (1978,
Example 4.3): over `ℚ`, the zero-dimensional quotient `B = ℚ[X₀, X₁] / (X₀², X₀ X₁, X₁³)` is
standard graded, Artinian, Cohen–Macaulay, has Hilbert polynomial `1 + 2 t + t²` (palindromic of
degree `2` with `h(1) = 4 ≠ 0`), yet `B` is neither an integral domain nor Iwanaga–Gorenstein. -/
theorem exists_cm_nonDomain_isPalindromicAt_not_isIwanagaGorenstein :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℚ B) (ℬ : ℕ → Submodule ℚ B) (_ : GradedAlgebra ℬ),
      TauCeti.Ring.IsCohenMacaulay B ∧ IsStandardGraded ℚ ℬ ∧
      (∃ h : Polynomial ℤ,
        hilbertSeries ℚ ℬ * (1 - PowerSeries.X) ^ 0 = (h : PowerSeries ℤ) ∧
        h.eval 1 ≠ 0 ∧ PaperLib.Polynomial.IsPalindromicAt h.natDegree h) ∧
      ¬ IsDomain B ∧ ¬ TauCeti.IsIwanagaGorenstein B := by
  classical
  let R := MvPolynomial (Fin 2) ℚ
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) ℚ
  let := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := ℚ)
  have h01 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := ne_of_apply_ne (· 0) (by simp)
  have h02 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 2 := ne_of_apply_ne (· 0) (by simp)
  have h12 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 1 2 := ne_of_apply_ne (· 1) (by simp)
  have h00_2 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 2 := ne_of_apply_ne (· 1) (by simp)
  have hI_hom : stanleyEx43Ideal.IsHomogeneous 𝒜 := by
    rw [stanleyEx43Ideal, Ideal.ofList]
    refine Ideal.homogeneous_span 𝒜 _ fun g hg ↦ ?_
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact ⟨2, (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr
        (MvPolynomial.isHomogeneous_X_pow 0 2)⟩
    · exact ⟨1 + 1, (MvPolynomial.mem_homogeneousSubmodule (1 + 1) _).mpr
        ((MvPolynomial.isHomogeneous_X ℚ 0).mul (MvPolynomial.isHomogeneous_X ℚ 1))⟩
    · exact ⟨3, (MvPolynomial.mem_homogeneousSubmodule 3 _).mpr
        (MvPolynomial.isHomogeneous_X_pow 1 3)⟩
  let B := R ⧸ stanleyEx43Ideal
  let ℬ : ℕ → Submodule ℚ B := TauCeti.GradedAlgebra.quotientPiece 𝒜 stanleyEx43Ideal
  let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 stanleyEx43Ideal hI_hom
  have hstd_R : IsStandardGraded ℚ 𝒜 := by
    refine ⟨fun p hp ↦ ?_, _root_.eq_top_iff.mpr fun p _ ↦ ?_⟩
    · rw [MvPolynomial.mem_homogeneousSubmodule] at hp
      refine Algebra.mem_bot.mpr ⟨p.coeff 0, ?_⟩; ext d
      by_cases hd : d = 0
      · subst hd; simp [MvPolynomial.algebraMap_eq]
      · have h0 : p.coeff d = 0 := by_contra fun hne ↦ hd (Finsupp.ext fun j ↦ by
          have hwt := hp hne
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hwt
          have hj := Finset.single_le_sum (f := fun i ↦ d i) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ j)
          simp only [Finsupp.coe_zero, Pi.zero_apply, Pi.one_apply, smul_eq_mul, mul_one] at hwt ⊢
          omega)
        rw [h0, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C, ite_eq_right (Ne.symm hd)]
    · induction p using MvPolynomial.induction_on with
      | C a => rw [← MvPolynomial.algebraMap_eq]; exact Subalgebra.algebraMap_mem _ a
      | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
      | mul_X p i hp =>
        exact mul_mem (hp trivial) (Algebra.subset_adjoin
          ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X ℚ i)))
  have hstdB : IsStandardGraded ℚ ℬ := hstd_R.quotient hI_hom
  have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
    have h1 := (mem_stanleyEx43Ideal_iff 1).mp (htop ▸ Submodule.mem_top) 0
      (by simp [stanleyEx43BasisExps])
    simp at h1
  have : IsNoetherianRing B := isNoetherianRing_of_surjective R B _ Ideal.Quotient.mk_surjective
  have hB_ge3 : ∀ n ≥ 3, ℬ n = ⊥ := fun n hn ↦ by
    rw [TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff]
    intro p hp; rw [mem_stanleyEx43Ideal_iff]; intro e he; by_contra hne
    have hwt := (MvPolynomial.mem_homogeneousSubmodule n p).mp hp hne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hwt
    simp only [stanleyEx43BasisExps, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp at hwt <;> omega
  let e0Ring : ℚ ≃+* ℬ 0 := RingEquiv.ofBijective
    ({ toFun := fun c ↦ ⟨algebraMap ℚ B c, by
         simpa [Algebra.smul_def] using (ℬ 0).smul_mem c SetLike.GradedOne.one_mem⟩
       map_one' := Subtype.ext (map_one _), map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b)
       map_zero' := Subtype.ext (map_zero _), map_add' := fun a b ↦ Subtype.ext (map_add _ a b) } :
      ℚ →+* ℬ 0)
    ⟨fun a b hab ↦ (algebraMap ℚ B).injective (congr_arg Subtype.val hab),
     fun ⟨x, hx⟩ ↦ let ⟨c, hc⟩ := Algebra.mem_bot.mp (hstdB.1 x hx); ⟨c, Subtype.ext hc⟩⟩
  have hArt_B : IsArtinianRing B := by
    have ht := (GradedAlgebra.isArtinianRing_tfae ℬ).out 1 2
    exact ht.mpr ⟨inferInstance, e0Ring.isArtinianRing, 3, hB_ge3⟩
  have hCM_B : TauCeti.Ring.IsCohenMacaulay B :=
    have : Ring.KrullDimLE 0 B := inferInstance
    TauCeti.Ring.IsCohenMacaulay.of_krullDimLE_zero
  let mk : R →ₐ[ℚ] B := Ideal.Quotient.mkₐ ℚ stanleyEx43Ideal
  have hfin0 : Module.finrank ℚ (ℬ 0) = 1 := by
    have he0 (q : ℚ) : (e0Ring q : B) = algebraMap ℚ B q := rfl
    let f : ℚ →ₗ[ℚ] ℬ 0 :=
      { toFun := e0Ring, map_add' := fun a b ↦ e0Ring.map_add a b
        map_smul' := fun c a ↦ Subtype.ext (by
          rw [smul_eq_mul, map_mul]; simp [Algebra.smul_def, he0]) }
    exact ((LinearEquiv.ofBijective f e0Ring.bijective).symm.finrank_eq).trans
      (Module.finrank_self ℚ)
  have hfin1 : Module.finrank ℚ (ℬ 1) = 2 := by
    let f : (ℚ × ℚ) →ₗ[ℚ] ℬ 1 :=
      { toFun := fun v ↦
          ⟨mk (MvPolynomial.C v.1 * MvPolynomial.X 0 + MvPolynomial.C v.2 * MvPolynomial.X 1),
            TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 stanleyEx43Ideal ((𝒜 1).add_mem
              (by simpa [← MvPolynomial.smul_eq_C_mul] using
                (𝒜 1).smul_mem v.1 (MvPolynomial.isHomogeneous_X ℚ 0))
              (by simpa [← MvPolynomial.smul_eq_C_mul] using
                (𝒜 1).smul_mem v.2 (MvPolynomial.isHomogeneous_X ℚ 1)))⟩
        map_add' := fun u v ↦ Subtype.ext (by simp [map_add, add_mul]; ring)
        map_smul' := fun c v ↦ Subtype.ext (by
          change mk (MvPolynomial.C (c * v.1) * MvPolynomial.X 0 +
            MvPolynomial.C (c * v.2) * MvPolynomial.X 1) = c • mk _
          rw [Algebra.smul_def, ← AlgHom.commutes mk c, MvPolynomial.algebraMap_eq]
          simp only [map_mul, map_add]; ring) }
    have hf_eq (v : ℚ × ℚ) : (f v : B) = Ideal.Quotient.mk stanleyEx43Ideal
        (MvPolynomial.C v.1 * MvPolynomial.X 0 + MvPolynomial.C v.2 * MvPolynomial.X 1) := rfl
    have hbij : Function.Bijective f := by
      refine ⟨fun u v huv ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
      · have hmem : MvPolynomial.C (u.1 - v.1) * MvPolynomial.X 0 +
            MvPolynomial.C (u.2 - v.2) * MvPolynomial.X 1 ∈ stanleyEx43Ideal := by
          rw [← Ideal.Quotient.eq_zero_iff_mem,
            show Ideal.Quotient.mk stanleyEx43Ideal (MvPolynomial.C (u.1 - v.1) * MvPolynomial.X 0 +
              MvPolynomial.C (u.2 - v.2) * MvPolynomial.X 1) = (f u : B) - (f v : B) by
              rw [hf_eq u, hf_eq v]; simp only [map_add, map_mul, map_sub]; ring,
            congr_arg Subtype.val huv, sub_self]
        have h0 := (mem_stanleyEx43Ideal_iff _).mp hmem (Finsupp.single 0 1)
          (by simp [stanleyEx43BasisExps])
        have h1 := (mem_stanleyEx43Ideal_iff _).mp hmem (Finsupp.single 1 1)
          (by simp [stanleyEx43BasisExps])
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X, ite_true, mul_one, ite_eq_right h01.symm, ite_eq_right h01,
          mul_zero, add_zero, zero_add] at h0 h1
        exact Prod.ext (sub_eq_zero.mp h0) (sub_eq_zero.mp h1)
      · obtain ⟨p, hp, rfl⟩ :=
          (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 stanleyEx43Ideal).mp hy
        refine ⟨(p.coeff (Finsupp.single 0 1), p.coeff (Finsupp.single 1 1)), Subtype.ext ?_⟩
        rw [hf_eq, Ideal.Quotient.eq]
        change (MvPolynomial.C (p.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
          MvPolynomial.C (p.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1) - p ∈ stanleyEx43Ideal
        rw [mem_stanleyEx43Ideal_iff]; intro e he
        rw [MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X, MvPolynomial.coeff_X]
        have hp_wt (d : Fin 2 →₀ ℕ) (hd : p.coeff d ≠ 0) : ∑ i : Fin 2, d i = 1 := by
          have := (MvPolynomial.mem_homogeneousSubmodule 1 p).mp hp hd
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at this
          simpa only [Pi.one_apply, smul_eq_mul, mul_one] using this
        simp only [stanleyEx43BasisExps, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · have hp0 : p.coeff 0 = 0 := by by_contra h0; have := hp_wt 0 h0; simp at this
          simp [hp0]
        · simp [h01.symm]
        · simp [h01]
        · have hp2 : p.coeff (Finsupp.single 1 2) = 0 := by
            by_contra h2; have := hp_wt (Finsupp.single 1 2) h2; simp at this
          simp [h02, h12, hp2]
    rw [← (LinearEquiv.ofBijective f hbij).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hfin2 : Module.finrank ℚ (ℬ 2) = 1 := by
    let f : ℚ →ₗ[ℚ] ℬ 2 :=
      { toFun := fun c ↦ ⟨mk (MvPolynomial.C c * MvPolynomial.X 1 ^ 2),
          TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 stanleyEx43Ideal (by
            rw [← MvPolynomial.smul_eq_C_mul]
            exact (𝒜 2).smul_mem c ((MvPolynomial.mem_homogeneousSubmodule 2 _).mpr
              (MvPolynomial.isHomogeneous_X_pow 1 2)))⟩
        map_add' := fun a b ↦ Subtype.ext (by simp [map_add, add_mul])
        map_smul' := fun c a ↦ Subtype.ext (by
          change mk (MvPolynomial.C (c * a) * MvPolynomial.X 1 ^ 2) = c • mk _
          rw [Algebra.smul_def, ← AlgHom.commutes mk c, MvPolynomial.algebraMap_eq]
          simp only [map_mul]; ring) }
    have hf_eq (c : ℚ) : (f c : B) = Ideal.Quotient.mk stanleyEx43Ideal
        (MvPolynomial.C c * MvPolynomial.X 1 ^ 2) := rfl
    have hbij : Function.Bijective f := by
      refine ⟨fun a b hab ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
      · have hmem : MvPolynomial.C (a - b) * MvPolynomial.X 1 ^ 2 ∈ stanleyEx43Ideal := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, show Ideal.Quotient.mk stanleyEx43Ideal
              (MvPolynomial.C (a - b) * MvPolynomial.X 1 ^ 2) = (f a : B) - (f b : B) by
              rw [hf_eq a, hf_eq b]; simp only [map_sub, map_mul]; ring,
            congr_arg Subtype.val hab, sub_self]
        have h0 := (mem_stanleyEx43Ideal_iff _).mp hmem (Finsupp.single 1 2)
          (by simp [stanleyEx43BasisExps])
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one] at h0
        exact sub_eq_zero.mp h0
      · obtain ⟨p, hp, rfl⟩ :=
          (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 stanleyEx43Ideal).mp hy
        refine ⟨p.coeff (Finsupp.single 1 2), Subtype.ext ?_⟩
        rw [hf_eq, Ideal.Quotient.eq]
        change MvPolynomial.C (p.coeff (Finsupp.single 1 2)) * MvPolynomial.X 1 ^ 2 - p ∈
          stanleyEx43Ideal
        rw [mem_stanleyEx43Ideal_iff]; intro e he
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.coeff_monomial]
        have hp_wt (d : Fin 2 →₀ ℕ) (hd : p.coeff d ≠ 0) : ∑ i : Fin 2, d i = 2 := by
          have := (MvPolynomial.mem_homogeneousSubmodule 2 p).mp hp hd
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at this
          simpa only [Pi.one_apply, smul_eq_mul, mul_one] using this
        simp only [stanleyEx43BasisExps, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · rw [ite_eq_right h00_2.symm, mul_zero, zero_sub, neg_eq_zero]
          by_contra h0; exact absurd (hp_wt 0 h0) (by simp)
        · rw [ite_eq_right h02.symm, mul_zero, zero_sub, neg_eq_zero]
          by_contra h0; exact absurd (hp_wt _ h0) (by simp)
        · rw [ite_eq_right h12.symm, mul_zero, zero_sub, neg_eq_zero]
          by_contra h0; exact absurd (hp_wt _ h0) (by simp)
        · simp
    rw [← (LinearEquiv.ofBijective f hbij).finrank_eq, Module.finrank_self]
  let h : Polynomial ℤ := 1 + 2 * Polynomial.X + Polynomial.X ^ 2
  have hc (n : ℕ) : h.coeff n =
      (if n = 0 then 1 else 0) + 2 * (if 1 = n then 1 else 0) + (if n = 2 then 1 else 0) := by
    simp only [h, Polynomial.coeff_add, Polynomial.coeff_one,
      show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hh : hilbertSeries ℚ ℬ * (1 - PowerSeries.X) ^ 0 = (h : PowerSeries ℤ) := by
    rw [_root_.pow_zero, mul_one]; ext n; rw [coeff_hilbertSeries, Polynomial.coeff_coe, hc]
    rcases n with _ | _ | _ | n <;> [simp [hfin0]; simp [hfin1]; simp [hfin2];
      (rw [hB_ge3 (n + 3) (by omega), finrank_bot]; simp)]
  have hpal : PaperLib.Polynomial.IsPalindromicAt h.natDegree h := by
    have hdeg : h.natDegree = 2 := le_antisymm
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by rw [hc]; split_ifs <;> omega)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; norm_num))
    rw [PaperLib.Polynomial.isPalindromicAt_iff_coeff, hdeg]; refine ⟨le_rfl, fun i hi ↦ ?_⟩
    rw [hc, hc]; rcases i with _ | _ | _ | i <;> [simp; simp; simp; omega]
  have hnot_dom : ¬ IsDomain B := fun _ ↦ by
    rcases mul_eq_zero.mp (show mk (MvPolynomial.X 0) * mk (MvPolynomial.X 1) = 0 by
        rw [← map_mul]; change Ideal.Quotient.mk _ _ = 0; rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span (by change _ ∈ [_, _, _]; simp)) with hx0 | hx1
    · have h0 := (mem_stanleyEx43Ideal_iff _).mp (Ideal.Quotient.eq_zero_iff_mem.mp hx0)
        (Finsupp.single 0 1) (by simp [stanleyEx43BasisExps]); simp at h0
    · have h0 := (mem_stanleyEx43Ideal_iff _).mp (Ideal.Quotient.eq_zero_iff_mem.mp hx1)
        (Finsupp.single 1 1) (by simp [stanleyEx43BasisExps]); simp at h0
  have hnot_IG : ¬ TauCeti.IsIwanagaGorenstein B := by
    intro hIG
    obtain ⟨hlocB, hmaxB⟩ := isLocalRing_and_maximalIdeal_eq_irrelevant_of_isArtinian ℬ hstdB
    let _ : IsLocalRing B := hlocB
    have hsimple : IsSimpleModule B ((IsLocalRing.maximalIdeal B).socle B) :=
      (IsLocalRing.isGorensteinArtin_iff_isSimpleModule_socle B).mp
        ((IsLocalRing.isGorensteinArtin_iff_isIwanagaGorenstein B).mpr hIG)
    let x₀ : B := Ideal.Quotient.mk stanleyEx43Ideal (MvPolynomial.X 0)
    let x₁ : B := Ideal.Quotient.mk stanleyEx43Ideal (MvPolynomial.X 1 ^ 2)
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
      have hc := (mem_stanleyEx43Ideal_iff _).mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
        (Finsupp.single 0 1) (by simp [stanleyEx43BasisExps]); simp at hc
    let S : Ideal B := (IsLocalRing.maximalIdeal B).socle B
    have hmem_S_of_deg1 : ∀ z : B, (∀ g ∈ ℬ 1, g * z = 0) → z ∈ S := fun z hz a ha ↦ by
      rw [hmaxB, hstdB.irrelevant_eq_span_grade_one] at ha; change a * z = 0
      induction ha using Submodule.span_induction with
      | mem g hg => exact hz g hg
      | zero => exact zero_mul z
      | add x y _ _ hx hy => rw [add_mul, hx, hy, add_zero]
      | smul r x _ hx => rw [smul_eq_mul, mul_assoc, hx, mul_zero]
    have hx₀_S : x₀ ∈ S := hmem_S_of_deg1 x₀ fun g hg ↦ by
      obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 stanleyEx43Ideal).mp hg
      change Ideal.Quotient.mk stanleyEx43Ideal (p * MvPolynomial.X 0) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_stanleyEx43Ideal_iff]; intro e he
      have hmul_zero_of_e0 (he0 : e 0 = 0) : (p * MvPolynomial.X 0).coeff e = 0 := by
        rw [MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hsum0 := congr_fun (congr_arg DFunLike.coe (Finset.mem_antidiagonal.mp hab)) 0
        have hX0 : (MvPolynomial.X 0 : R).coeff ab.2 = 0 := by
          rw [MvPolynomial.coeff_X, ite_eq_right_iff]; intro h
          rw [← h] at hsum0; simp [Finsupp.add_apply, he0] at hsum0
        rw [hX0, mul_zero]
      simp only [stanleyEx43BasisExps, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact hmul_zero_of_e0 rfl
      · rw [show Finsupp.single (0 : Fin 2) 1 = 0 + Finsupp.single 0 1 from (zero_add _).symm,
          MvPolynomial.coeff_mul_X]
        by_contra hne0
        have hwt := (MvPolynomial.mem_homogeneousSubmodule 1 p).mp hp hne0
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hwt; simp at hwt
      · exact hmul_zero_of_e0 (by simp)
      · exact hmul_zero_of_e0 (by simp)
    have hx₁_S : x₁ ∈ S := hmem_S_of_deg1 x₁ fun g hg ↦ by
      have hx₁_2 : x₁ ∈ ℬ 2 := TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 stanleyEx43Ideal
        ((MvPolynomial.mem_homogeneousSubmodule 2 _).mpr (MvPolynomial.isHomogeneous_X_pow 1 2))
      have hmul : g * x₁ ∈ ℬ (1 + 2) := SetLike.mul_mem_graded hg hx₁_2
      rwa [hB_ge3 (1 + 2) le_rfl, Submodule.mem_bot] at hmul
    let T : Submodule B S := Submodule.span B ({⟨x₀, hx₀_S⟩} : Set S)
    have hspan_S : T = ⊤ := (hsimple.eq_bot_or_eq_top T).resolve_left fun hbot ↦ by
      have hm : (⟨x₀, hx₀_S⟩ : S) ∈ (⊥ : Submodule B S) :=
        hbot ▸ Submodule.subset_span (Set.mem_singleton _)
      exact hx₀_ne (congr_arg Subtype.val ((Submodule.mem_bot B).mp hm))
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp
      (by rw [hspan_S]; trivial : (⟨x₁, hx₁_S⟩ : S) ∈ T)
    have hbx : b * x₀ = x₁ := by simpa [smul_eq_mul] using congr_arg Subtype.val hb
    obtain ⟨c, hc⟩ := TauCeti.GradedAlgebra.exists_sub_algebraMap_mem_irrelevant ℬ hstdB.1 b
    have hkill : (b - algebraMap ℚ B c) * x₀ = 0 := by
      simpa [smul_eq_mul] using hx₀_S _ (hmaxB ▸ hc)
    have hx₁_c : MvPolynomial.C c * MvPolynomial.X 0 - MvPolynomial.X 1 ^ 2 ∈ stanleyEx43Ideal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ← MvPolynomial.algebraMap_eq,
        ← Ideal.Quotient.algebraMap_eq]
      change algebraMap ℚ B c * x₀ - x₁ = 0
      rw [← hbx, show algebraMap ℚ B c * x₀ - b * x₀ = -((b - algebraMap ℚ B c) * x₀) by ring,
        hkill, neg_zero]
    have h0 := (mem_stanleyEx43Ideal_iff _).mp hx₁_c (Finsupp.single 1 2)
      (by simp [stanleyEx43BasisExps])
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      ite_eq_right h02, mul_zero, zero_sub, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial, ite_eq_left rfl] at h0
    norm_num at h0
  exact ⟨B, inferInstance, inferInstance, ℬ, inferInstance, hCM_B, hstdB,
    ⟨h, hh, by norm_num [h], hpal⟩, hnot_dom, hnot_IG⟩

end ConcreteWitnesses

end GradedAlgebra
