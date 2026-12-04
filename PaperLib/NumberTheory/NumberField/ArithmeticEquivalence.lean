module

public import PaperLib.NumberTheory.NumberField.LocalSplitting
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic

import Mathlib.NumberTheory.LSeries.Injectivity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta

/-!
# Perlis's Dedekind Zeta Equivalence for Number Fields

This module formalizes R. Perlis's (1977) Dedekind zeta characterization of arithmetically
equivalent algebraic number fields over $\mathbb{Q}$, building on
`PaperLib.NumberTheory.NumberField.LocalSplitting`:

- **Arithmetic equivalence**: `NumberField.IsArithmeticallyEquivalent E₁ E₂` characterizes equality
  $\zeta_{E_1}(s) = \zeta_{E_2}(s)$ for all $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$, with
  reflexivity, symmetry, transitivity, `RingEquiv`/`AlgEquiv` invariance, and agreement of
  meromorphic continuations `TauCeti.LFunctions.dedekindZetaC` on the entire complex plane.
- **Perlis's standalone field-level theorem (`NumberField.perlis_field_tfae`)**: for arbitrary
  number fields $L_1, L_2$ (requiring no ambient Galois closure), local splitting equivalence over
  $\mathbb{Q}$, equal counts of integral ideals of absolute norm $n$ for every $n \ge 1$, and
  arithmetic equivalence $\zeta_{L_1}(s) = \zeta_{L_2}(s)$ on $\mathrm{Re}(s) > 1$ are equivalent,
  proved via Euler-product norm fiber bijections and logarithmic-derivative inversion of
  `TauCeti.primeVonMangoldtCoeff`.
- **Gassmann–Perlis synthesis (`NumberField.gassmann_perlis_tfae`)**: inside any finite Galois
  extension $M / \mathbb{Q}$, almost conjugacy of fixing subgroups, coset full cycle-type equality,
  local splitting equivalence over $\mathbb{Q}$, Dirichlet density $0$ of the exceptional prime
  set, equal ideal-norm counts, and equality of Dedekind zeta functions are all equivalent.

## Main declarations

- `NumberField.IsArithmeticallyEquivalent`, `NumberField.isArithmeticallyEquivalent_of_ringEquiv`,
  `NumberField.dedekindZetaC_eq_of_isArithmeticallyEquivalent`: arithmetic equivalence of number
  fields and meromorphic continuation invariance.
- `NumberField.isArithmeticallyEquivalent_of_isLocallySplittingEquivalent_rat`,
  `NumberField.isArithmeticallyEquivalent_iff_forall_natCard_absNorm_eq`,
  `NumberField.isLocallySplittingEquivalent_rat_of_isArithmeticallyEquivalent`,
  `NumberField.isArithmeticallyEquivalent_iff_isLocallySplittingEquivalent_rat`,
  `NumberField.perlis_field_tfae`: Perlis's standalone equivalence over $\mathbb{Q}$.
- `NumberField.gassmann_perlis_tfae`, `NumberField.almostConjugate_iff_isArithmeticallyEquivalent`,
  `NumberField.almostConjugate_iff_forall_natCard_absNorm_eq`: six-way Gassmann–Perlis equivalence
  in Galois extensions of $\mathbb{Q}$.
-/

public section

open IsDedekindDomain (HeightOneSpectrum)
open IntermediateField NumberField
open scoped NumberField nonZeroDivisors Real Topology

namespace NumberField

/-! ### Arithmetic equivalence of number fields -/

section Defs

/-- Two number fields `E₁` and `E₂` are **arithmetically equivalent** if their Dedekind zeta
functions agree at every `s ∈ ℂ` with `1 < s.re`. -/
def IsArithmeticallyEquivalent (E₁ E₂ : Type*) [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] : Prop :=
  ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta E₁ s = NumberField.dedekindZeta E₂ s

/-- Defining unfolding of `NumberField.IsArithmeticallyEquivalent`. -/
theorem isArithmeticallyEquivalent_def (E₁ E₂ : Type*) [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] :
    IsArithmeticallyEquivalent E₁ E₂ =
      (∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta E₁ s = NumberField.dedekindZeta E₂ s) :=
  (rfl)

/-- Unfolding equivalence characterizing `NumberField.IsArithmeticallyEquivalent`. -/
@[simp, grind =]
theorem isArithmeticallyEquivalent_iff {E₁ E₂ : Type*} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] :
    IsArithmeticallyEquivalent E₁ E₂ ↔
      ∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta E₁ s = NumberField.dedekindZeta E₂ s :=
  (Iff.rfl)

/-- Arithmetic equivalence of number fields is reflexive. -/
theorem IsArithmeticallyEquivalent.refl (E : Type*) [Field E] [NumberField E] :
    IsArithmeticallyEquivalent E E :=
  fun _ _ ↦ rfl

/-- Arithmetic equivalence of number fields is symmetric. -/
@[symm]
theorem IsArithmeticallyEquivalent.symm {E₁ E₂ : Type*} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] (h : IsArithmeticallyEquivalent E₁ E₂) :
    IsArithmeticallyEquivalent E₂ E₁ :=
  fun s hs ↦ (h s hs).symm

/-- Arithmetic equivalence of number fields is transitive. -/
@[trans]
theorem IsArithmeticallyEquivalent.trans {E₁ E₂ E₃ : Type*} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] [Field E₃] [NumberField E₃]
    (h₁₂ : IsArithmeticallyEquivalent E₁ E₂) (h₂₃ : IsArithmeticallyEquivalent E₂ E₃) :
    IsArithmeticallyEquivalent E₁ E₃ :=
  fun s hs ↦ (h₁₂ s hs).trans (h₂₃ s hs)

/-- Ring-isomorphic number fields are arithmetically equivalent. -/
theorem isArithmeticallyEquivalent_of_ringEquiv {E₁ E₂ : Type*} [Field E₁] [NumberField E₁]
    [Field E₂] [NumberField E₂] (e : E₁ ≃+* E₂) :
    IsArithmeticallyEquivalent E₁ E₂ := by
  intro s _
  rw [TauCeti.dedekindZeta_eq_LSeries_normCoeff_one,
    TauCeti.dedekindZeta_eq_LSeries_normCoeff_one,
    ← TauCeti.IdealArithmeticFunction.map_one e]
  exact LSeries_congr (fun {n} _ ↦ (TauCeti.normCoeff_map E₁ e 1 n).symm) s

/-- Algebra-isomorphic number fields over any base field `K` are arithmetically equivalent. -/
theorem isArithmeticallyEquivalent_of_algEquiv {K E₁ E₂ : Type*} [Field K]
    [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂] [Algebra K E₁] [Algebra K E₂]
    (e : E₁ ≃ₐ[K] E₂) :
    IsArithmeticallyEquivalent E₁ E₂ :=
  isArithmeticallyEquivalent_of_ringEquiv e.toRingEquiv

end Defs

/-! ### Perlis's Dedekind zeta equivalence over `ℚ` -/

section PerlisZeta

private def primesOverEquivHeightOne {L : Type*} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    {P : HeightOneSpectrum (𝓞 L) // P.under (𝓞 ℚ) = v} ≃ v.asIdeal.primesOver (𝓞 L) where
  toFun P := ⟨P.1.asIdeal, P.1.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal P.2).symm⟩⟩
  invFun P := ⟨⟨P.1, P.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P.1⟩,
    HeightOneSpectrum.ext P.2.2.over.symm⟩
  left_inv _ := Subtype.ext (HeightOneSpectrum.ext rfl)
  right_inv _ := Subtype.ext rfl

private def normFiberEquivSubtype {L : Type*} [Field L] [NumberField L] {n : ℕ} (hn : n ≠ 0) :
    TauCeti.normFiber L n ≃ {I : Ideal (𝓞 L) // Ideal.absNorm I = n} where
  toFun I := ⟨I.1.1, (TauCeti.mem_normFiber L).mp I.2⟩
  invFun I :=
    ⟨⟨I.1, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp (by rw [I.2]; exact hn)⟩,
      (TauCeti.mem_normFiber L).mpr I.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

private lemma exists_equiv_heightOneSpectrum_of_isLocallySplittingEquivalent_rat
    {L₁ L₂ : Type*} [Field L₁] [NumberField L₁] [Field L₂] [NumberField L₂]
    (h : IsLocallySplittingEquivalent ℚ L₁ L₂) :
    ∃ e : HeightOneSpectrum (𝓞 L₁) ≃ HeightOneSpectrum (𝓞 L₂),
      ∀ P : HeightOneSpectrum (𝓞 L₁), Ideal.absNorm (e P).asIdeal = Ideal.absNorm P.asIdeal := by
  classical
  have hfib (v : HeightOneSpectrum (𝓞 ℚ)) :
      ∃ ev : {P : HeightOneSpectrum (𝓞 L₁) // P.under (𝓞 ℚ) = v} ≃
        {Q : HeightOneSpectrum (𝓞 L₂) // Q.under (𝓞 ℚ) = v},
        ∀ P, (ev P).1.asIdeal.inertiaDeg (𝓞 ℚ) = P.1.asIdeal.inertiaDeg (𝓞 ℚ) := by
    have hst := isLocallySplittingEquivalent_iff.mp h v
    rw [splittingType_def, splittingType_def] at hst
    have hcard_d : ∀ d : ℕ,
        Fintype.card {P : v.asIdeal.primesOver (𝓞 L₁) // P.1.inertiaDeg (𝓞 ℚ) = d} =
          Fintype.card {Q : v.asIdeal.primesOver (𝓞 L₂) // Q.1.inertiaDeg (𝓞 ℚ) = d} := by
      intro d
      have hc := congrArg (Multiset.count d) hst
      rw [Multiset.count_map, Multiset.count_map] at hc
      have h1 : (Multiset.filter (fun P : v.asIdeal.primesOver (𝓞 L₁) ↦ d = P.1.inertiaDeg (𝓞 ℚ))
          Finset.univ.val).card =
          Fintype.card {P : v.asIdeal.primesOver (𝓞 L₁) // P.1.inertiaDeg (𝓞 ℚ) = d} := by
        rw [Fintype.card_subtype, ← Finset.card_val, Finset.filter_val]
        congr 2; ext P; exact eq_comm
      have h2 : (Multiset.filter (fun P : v.asIdeal.primesOver (𝓞 L₂) ↦ d = P.1.inertiaDeg (𝓞 ℚ))
          Finset.univ.val).card =
          Fintype.card {P : v.asIdeal.primesOver (𝓞 L₂) // P.1.inertiaDeg (𝓞 ℚ) = d} := by
        rw [Fintype.card_subtype, ← Finset.card_val, Finset.filter_val]
        congr 2; ext P; exact eq_comm
      rwa [h1, h2] at hc
    let e_sigma : (Σ d : ℕ, {P : v.asIdeal.primesOver (𝓞 L₁) // P.1.inertiaDeg (𝓞 ℚ) = d}) ≃
        (Σ d : ℕ, {Q : v.asIdeal.primesOver (𝓞 L₂) // Q.1.inertiaDeg (𝓞 ℚ) = d}) :=
      Equiv.sigmaCongrRight fun d ↦ Fintype.equivOfCardEq (hcard_d d)
    let e_over : v.asIdeal.primesOver (𝓞 L₁) ≃ v.asIdeal.primesOver (𝓞 L₂) :=
      (Equiv.sigmaFiberEquiv
        (fun P : v.asIdeal.primesOver (𝓞 L₁) ↦ P.1.inertiaDeg (𝓞 ℚ))).symm.trans
          (e_sigma.trans (Equiv.sigmaFiberEquiv fun Q : v.asIdeal.primesOver (𝓞 L₂) ↦
            Q.1.inertiaDeg (𝓞 ℚ)))
    refine ⟨(primesOverEquivHeightOne v).trans (e_over.trans (primesOverEquivHeightOne v).symm),
      fun P ↦ (e_sigma ⟨_, ⟨primesOverEquivHeightOne v P, rfl⟩⟩).2.2⟩
  choose ev hev using hfib
  let e_tot : (Σ v : HeightOneSpectrum (𝓞 ℚ),
      {P : HeightOneSpectrum (𝓞 L₁) // P.under (𝓞 ℚ) = v}) ≃
      (Σ v : HeightOneSpectrum (𝓞 ℚ),
        {Q : HeightOneSpectrum (𝓞 L₂) // Q.under (𝓞 ℚ) = v}) :=
    Equiv.sigmaCongrRight ev
  let e : HeightOneSpectrum (𝓞 L₁) ≃ HeightOneSpectrum (𝓞 L₂) :=
    (Equiv.sigmaFiberEquiv (fun P : HeightOneSpectrum (𝓞 L₁) ↦ P.under (𝓞 ℚ))).symm.trans
      (e_tot.trans (Equiv.sigmaFiberEquiv fun Q : HeightOneSpectrum (𝓞 L₂) ↦ Q.under (𝓞 ℚ)))
  refine ⟨e, fun P ↦ ?_⟩
  let v := P.under (𝓞 ℚ)
  have hunder : (e P).under (𝓞 ℚ) = v := (ev v ⟨P, rfl⟩).2
  have hf_eq : (e P).asIdeal.inertiaDeg (𝓞 ℚ) = P.asIdeal.inertiaDeg (𝓞 ℚ) := hev v ⟨P, rfl⟩
  rw [Ideal.inertiaDeg_ringOfIntegers_rat_eq_int,
    Ideal.inertiaDeg_ringOfIntegers_rat_eq_int] at hf_eq
  rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow (e P),
    TauCeti.absNorm_eq_rationalPrimeBelow_pow P, hf_eq]
  congr 1
  rw [TauCeti.rationalPrimeBelow_def, TauCeti.rationalPrimeBelow_def,
    ← Ideal.absNorm_under_ringOfIntegers_rat, ← Ideal.absNorm_under_ringOfIntegers_rat]
  exact congrArg (fun u : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm u.asIdeal) hunder

/-- Local splitting equivalence over `ℚ` implies arithmetic equivalence (equality of Dedekind zeta
functions on `Re s > 1`). -/
theorem isArithmeticallyEquivalent_of_isLocallySplittingEquivalent_rat
    {L₁ L₂ : Type*} [Field L₁] [NumberField L₁] [Field L₂] [NumberField L₂]
    (h : IsLocallySplittingEquivalent ℚ L₁ L₂) :
    IsArithmeticallyEquivalent L₁ L₂ := by
  obtain ⟨e, he⟩ := exists_equiv_heightOneSpectrum_of_isLocallySplittingEquivalent_rat h
  intro s hs
  have hp1 := (TauCeti.dedekindZeta_eulerProduct_hasProd (K := L₁) hs).tprod_eq
  have hp2 := (TauCeti.dedekindZeta_eulerProduct_hasProd (K := L₂) hs).tprod_eq
  rw [← hp1, ← hp2, ← e.tprod_eq]
  exact tprod_congr fun P ↦ by rw [he P]

/-- Two number fields `L₁` and `L₂` are arithmetically equivalent if and only if `𝓞 L₁` and `𝓞 L₂`
have the same number of integral ideals of absolute norm `n` for every `n ≥ 1`. -/
theorem isArithmeticallyEquivalent_iff_forall_natCard_absNorm_eq
    {L₁ L₂ : Type*} [Field L₁] [NumberField L₁] [Field L₂] [NumberField L₂] :
    IsArithmeticallyEquivalent L₁ L₂ ↔
      ∀ n : ℕ, 1 ≤ n →
        Nat.card {I : Ideal (𝓞 L₁) // Ideal.absNorm I = n} =
          Nat.card {I : Ideal (𝓞 L₂) // Ideal.absNorm I = n} := by
  constructor
  · intro h n hn
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    have heq_c : (TauCeti.dedekindZetaCoeff L₁ n : ℂ) = (TauCeti.dedekindZetaCoeff L₂ n : ℂ) := by
      refine LSeries.eq_of_LSeries_eventually_eq
        (f := fun k ↦ (TauCeti.dedekindZetaCoeff L₁ k : ℂ))
        (g := fun k ↦ (TauCeti.dedekindZetaCoeff L₂ k : ℂ)) ?_ ?_ ?_ hn0
      · rw [TauCeti.abscissaOfAbsConv_dedekindZetaCoeff]; exact EReal.coe_lt_top 1
      · rw [TauCeti.abscissaOfAbsConv_dedekindZetaCoeff]; exact EReal.coe_lt_top 1
      · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
        rw [← TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff,
          ← TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff]
        exact h x (by simpa using hx)
    have heq_n : TauCeti.dedekindZetaCoeff L₁ n = TauCeti.dedekindZetaCoeff L₂ n :=
      Nat.cast_injective heq_c
    rw [← Nat.card_congr (normFiberEquivSubtype (L := L₁) hn0),
      ← Nat.card_congr (normFiberEquivSubtype (L := L₂) hn0),
      Nat.card_eq_finsetCard, Nat.card_eq_finsetCard,
      TauCeti.card_normFiber_eq_dedekindZetaCoeff L₁ hn0,
      TauCeti.card_normFiber_eq_dedekindZetaCoeff L₂ hn0, heq_n]
  · intro h s _
    rw [TauCeti.dedekindZeta_eq_LSeries_normCoeff_one,
      TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
    refine LSeries_congr (fun {n} hn ↦ ?_) s
    rw [TauCeti.normCoeff_one_apply, TauCeti.normCoeff_one_apply, ite_eq_right hn, ite_eq_right hn]
    congr 1
    have h1 := h n (Nat.pos_of_ne_zero hn)
    rw [← Nat.card_congr (normFiberEquivSubtype (L := L₁) hn),
      ← Nat.card_congr (normFiberEquivSubtype (L := L₂) hn),
      Nat.card_eq_finsetCard, Nat.card_eq_finsetCard,
      TauCeti.card_normFiber_eq_dedekindZetaCoeff L₁ hn,
      TauCeti.card_normFiber_eq_dedekindZetaCoeff L₂ hn] at h1
    exact h1

private lemma primeVonMangoldtCoeff_univ_absNorm_pow
    (L : Type*) [Field L] [NumberField L] (v : HeightOneSpectrum (𝓞 ℚ))
    {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.primeVonMangoldtCoeff L Set.univ (Ideal.absNorm v.asIdeal ^ m) =
      (∑ d ∈ m.divisors, d * (splittingType ℚ L v).count d : ℕ) *
        Real.log (Ideal.absNorm v.asIdeal) := by
  classical
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm
  let p := Ideal.absNorm v.asIdeal
  have hp : p.Prime := by
    have hgen := Rat.HeightOneSpectrum.prime_natGenerator v
    rwa [← Rat.HeightOneSpectrum.absNorm_asIdeal] at hgen
  rw [TauCeti.primeVonMangoldtCoeff_apply]
  let S : Finset ((Ideal (𝓞 L))⁰) :=
    (TauCeti.normFiber L (p ^ m)).filter fun I ↦ IsPrimePow (I : Ideal (𝓞 L))
  have hsumS : ∑ I ∈ TauCeti.normFiber L (p ^ m), TauCeti.primeVonMangoldtWeight L Set.univ I =
      ∑ I ∈ S, TauCeti.primeVonMangoldtWeight L Set.univ I := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun I hI hIS ↦ ?_).symm
    exact TauCeti.primeVonMangoldtWeight_eq_zero_of_not_isPrimePow
      fun hpI ↦ hIS (Finset.mem_filter.mpr ⟨hI, hpI⟩)
  rw [hsumS]
  let toPrime : ∀ I ∈ S, v.asIdeal.primesOver (𝓞 L) := fun I hI ↦
    let A : TauCeti.IdealPrimePower L := ⟨I, (Finset.mem_filter.mp hI).2⟩
    let P := TauCeti.primePowerBase A
    ⟨P.asIdeal, P.isPrime, ⟨by
      have hnorm : Ideal.absNorm (I : Ideal (𝓞 L)) = p ^ m :=
        (TauCeti.mem_normFiber L).mp (Finset.mem_filter.mp hI).1
      have hA : P.asIdeal ^ TauCeti.primePowerExponent A = (I : Ideal (𝓞 L)) :=
        TauCeti.primePowerBase_pow_primePowerExponent A
      rw [← hA, map_pow, TauCeti.absNorm_eq_rationalPrimeBelow_pow, ← pow_mul] at hnorm
      have hp_eq : TauCeti.rationalPrimeBelow P = p := by
        have hdvd : p ∣ TauCeti.rationalPrimeBelow P ^
            (P.asIdeal.inertiaDeg ℤ * TauCeti.primePowerExponent A) := by
          rw [hnorm]
          exact dvd_pow_self p hm0
        exact ((Nat.prime_dvd_prime_iff_eq hp (TauCeti.prime_rationalPrimeBelow P)).mp
          (hp.dvd_of_dvd_pow hdvd)).symm
      have hunder : Ideal.absNorm (P.under (𝓞 ℚ)).asIdeal = Ideal.absNorm v.asIdeal := by
        change Ideal.absNorm (Ideal.under (𝓞 ℚ) P.asIdeal) = p
        rw [Ideal.absNorm_under_ringOfIntegers_rat, ← TauCeti.rationalPrimeBelow_def, hp_eq]
      have hv_eq : v = P.under (𝓞 ℚ) := by
        apply HeightOneSpectrum.ext
        rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal,
          ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self (P.under (𝓞 ℚ)).asIdeal, hunder]
      exact congrArg HeightOneSpectrum.asIdeal hv_eq⟩⟩
  let T : Finset (v.asIdeal.primesOver (𝓞 L)) :=
    Finset.univ.filter fun P ↦ P.1.inertiaDeg (𝓞 ℚ) ∣ m
  let ofPrime : ∀ P ∈ T, (Ideal (𝓞 L))⁰ := fun P _ ↦
    let k := m / P.1.inertiaDeg (𝓞 ℚ)
    ⟨P.1 ^ k, pow_mem (mem_nonZeroDivisors_of_ne_zero
      (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P.1)) k⟩
  have hbij : Finset.sum S (fun I ↦ TauCeti.primeVonMangoldtWeight L Set.univ I) =
      ∑ P ∈ T, (P.1.inertiaDeg (𝓞 ℚ) : ℝ) * Real.log p := by
    refine Finset.sum_bij' (fun I hI ↦ toPrime I hI) (fun P hP ↦ ofPrime P hP)
      (fun I hI ↦ ?_) (fun P hP ↦ ?_) (fun I hI ↦ ?_) (fun P _ ↦ ?_) (fun I hI ↦ ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      let A : TauCeti.IdealPrimePower L := ⟨I, (Finset.mem_filter.mp hI).2⟩
      have hnorm : Ideal.absNorm (I : Ideal (𝓞 L)) = p ^ m :=
        (TauCeti.mem_normFiber L).mp (Finset.mem_filter.mp hI).1
      have hA : (TauCeti.primePowerBase A).asIdeal ^ TauCeti.primePowerExponent A =
          (I : Ideal (𝓞 L)) :=
        TauCeti.primePowerBase_pow_primePowerExponent A
      have hbase_over : (toPrime I hI).1 = (TauCeti.primePowerBase A).asIdeal := rfl
      have hover : (TauCeti.primePowerBase A).asIdeal.LiesOver v.asIdeal := (toPrime I hI).2.2
      have hp_eq : TauCeti.rationalPrimeBelow (TauCeti.primePowerBase A) = p := by
        rw [TauCeti.rationalPrimeBelow_def, ← Ideal.absNorm_under_ringOfIntegers_rat,
          ← hover.over]
      rw [← hA, map_pow, TauCeti.absNorm_eq_rationalPrimeBelow_pow, hp_eq, ← pow_mul] at hnorm
      have hexp := Nat.pow_right_injective hp.one_lt hnorm
      rw [hbase_over, Ideal.inertiaDeg_ringOfIntegers_rat_eq_int]
      exact ⟨TauCeti.primePowerExponent A, hexp.symm⟩
    · have hdvd : P.1.inertiaDeg (𝓞 ℚ) ∣ m := (Finset.mem_filter.mp hP).2
      have hfpos : 0 < P.1.inertiaDeg (𝓞 ℚ) := Ideal.inertiaDeg_pos P.1 (𝓞 ℚ)
      have hkpos : 0 < m / P.1.inertiaDeg (𝓞 ℚ) := Nat.div_pos (Nat.le_of_dvd hm hdvd) hfpos
      have hne : P.1 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P.1
      let P_ho : HeightOneSpectrum (𝓞 L) := ⟨P.1, P.2.1, hne⟩
      have hover : P.1.LiesOver v.asIdeal := P.2.2
      have hp_eq : TauCeti.rationalPrimeBelow P_ho = p := by
        rw [TauCeti.rationalPrimeBelow_def, ← Ideal.absNorm_under_ringOfIntegers_rat]
        exact congrArg Ideal.absNorm hover.over.symm
      refine Finset.mem_filter.mpr ⟨(TauCeti.mem_normFiber L).mpr ?_, ?_⟩
      · change Ideal.absNorm (P_ho.asIdeal ^ (m / P.1.inertiaDeg (𝓞 ℚ))) = p ^ m
        rw [map_pow, TauCeti.absNorm_eq_rationalPrimeBelow_pow, hp_eq, ← pow_mul,
          ← Ideal.inertiaDeg_ringOfIntegers_rat_eq_int]
        exact congrArg (p ^ ·) (Nat.mul_div_cancel' hdvd)
      · exact ⟨P.1, m / P.1.inertiaDeg (𝓞 ℚ), Ideal.prime_of_isPrime hne P.2.1, hkpos, rfl⟩
    · let A : TauCeti.IdealPrimePower L := ⟨I, (Finset.mem_filter.mp hI).2⟩
      have hnorm : Ideal.absNorm (I : Ideal (𝓞 L)) = p ^ m :=
        (TauCeti.mem_normFiber L).mp (Finset.mem_filter.mp hI).1
      have hA : (TauCeti.primePowerBase A).asIdeal ^ TauCeti.primePowerExponent A =
          (I : Ideal (𝓞 L)) :=
        TauCeti.primePowerBase_pow_primePowerExponent A
      have hover : (TauCeti.primePowerBase A).asIdeal.LiesOver v.asIdeal := (toPrime I hI).2.2
      have hp_eq : TauCeti.rationalPrimeBelow (TauCeti.primePowerBase A) = p := by
        rw [TauCeti.rationalPrimeBelow_def, ← Ideal.absNorm_under_ringOfIntegers_rat,
          ← hover.over]
      rw [← hA, map_pow, TauCeti.absNorm_eq_rationalPrimeBelow_pow, hp_eq, ← pow_mul,
        ← Ideal.inertiaDeg_ringOfIntegers_rat_eq_int] at hnorm
      have hexp := Nat.pow_right_injective hp.one_lt hnorm
      have hfpos : 0 < (TauCeti.primePowerBase A).asIdeal.inertiaDeg (𝓞 ℚ) :=
        Ideal.inertiaDeg_pos _ (𝓞 ℚ)
      have hk : m / (TauCeti.primePowerBase A).asIdeal.inertiaDeg (𝓞 ℚ) =
          TauCeti.primePowerExponent A := by
        rw [← hexp, Nat.mul_div_cancel_left _ hfpos]
      apply Subtype.ext
      change (TauCeti.primePowerBase A).asIdeal ^
        (m / (TauCeti.primePowerBase A).asIdeal.inertiaDeg (𝓞 ℚ)) = (I : Ideal (𝓞 L))
      rw [hk, hA]
    · apply Subtype.ext
      exact TauCeti.primePowerBase_asIdeal_eq
        (Ideal.prime_of_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P.1) P.2.1) rfl
    · let A : TauCeti.IdealPrimePower L := ⟨I, (Finset.mem_filter.mp hI).2⟩
      have hA : (TauCeti.primePowerBase A).asIdeal ^ TauCeti.primePowerExponent A =
          (I : Ideal (𝓞 L)) :=
        TauCeti.primePowerBase_pow_primePowerExponent A
      have hover : (TauCeti.primePowerBase A).asIdeal.LiesOver v.asIdeal := (toPrime I hI).2.2
      have hp_eq : TauCeti.rationalPrimeBelow (TauCeti.primePowerBase A) = p := by
        rw [TauCeti.rationalPrimeBelow_def, ← Ideal.absNorm_under_ringOfIntegers_rat,
          ← hover.over]
      rw [TauCeti.primeVonMangoldtWeight_of_pow_of_mem (Set.mem_univ (TauCeti.primePowerBase A))
        (TauCeti.primePowerExponent_pos A) hA, TauCeti.absNorm_eq_rationalPrimeBelow_pow, hp_eq,
        Nat.cast_pow, Real.log_pow, ← Ideal.inertiaDeg_ringOfIntegers_rat_eq_int]
  rw [hbij, ← Finset.sum_mul]
  congr 1
  norm_cast
  have hbiU : T = m.divisors.biUnion (fun d ↦
      Finset.univ.filter fun P : v.asIdeal.primesOver (𝓞 L) ↦ P.1.inertiaDeg (𝓞 ℚ) = d) := by
    ext P
    simp only [T, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.mem_divisors]
    exact ⟨fun hd ↦ ⟨_, ⟨hd, hm0⟩, rfl⟩, fun ⟨d, hd, hP⟩ ↦ hP ▸ hd.1⟩
  rw [hbiU, Finset.sum_biUnion (fun d₁ _ d₂ _ hne ↦ Finset.disjoint_left.mpr fun P h₁ h₂ ↦
    hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)), splittingType_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hconst : ∑ P ∈ Finset.univ.filter (fun P : v.asIdeal.primesOver (𝓞 L) ↦
      P.1.inertiaDeg (𝓞 ℚ) = d), P.1.inertiaDeg (𝓞 ℚ) =
      ∑ _P ∈ Finset.univ.filter (fun P : v.asIdeal.primesOver (𝓞 L) ↦
        P.1.inertiaDeg (𝓞 ℚ) = d), d :=
    Finset.sum_congr rfl fun P hP ↦ (Finset.mem_filter.mp hP).2
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm d, Multiset.count_map]
  congr 1
  have hfilt : (Finset.univ.filter fun P : v.asIdeal.primesOver (𝓞 L) ↦
      P.1.inertiaDeg (𝓞 ℚ) = d) =
      Finset.univ.filter fun P : v.asIdeal.primesOver (𝓞 L) ↦
        d = P.1.inertiaDeg (𝓞 ℚ) := by
    ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
  rw [hfilt, ← Finset.filter_val, Finset.card_val]

/-- Arithmetic equivalence of arbitrary number fields `L₁` and `L₂` implies local splitting
equivalence over `ℚ` at every rational prime. -/
theorem isLocallySplittingEquivalent_rat_of_isArithmeticallyEquivalent
    {L₁ L₂ : Type*} [Field L₁] [NumberField L₁] [Field L₂] [NumberField L₂]
    (h : IsArithmeticallyEquivalent L₁ L₂) :
    IsLocallySplittingEquivalent ℚ L₁ L₂ := by
  rw [isLocallySplittingEquivalent_iff]
  intro v
  have h0_1 : 0 ∉ splittingType ℚ L₁ v := by
    rw [splittingType_def, Multiset.mem_map]
    rintro ⟨P, -, h0⟩
    exact (Ideal.inertiaDeg_pos P.1 (𝓞 ℚ)).ne' h0
  have h0_2 : 0 ∉ splittingType ℚ L₂ v := by
    rw [splittingType_def, Multiset.mem_map]
    rintro ⟨P, -, h0⟩
    exact (Ideal.inertiaDeg_pos P.1 (𝓞 ℚ)).ne' h0
  rw [Multiset.eq_iff_forall_sum_divisors_mul_count_eq h0_1 h0_2]
  intro m hm
  let p := Ideal.absNorm v.asIdeal
  have hp : p.Prime := by
    have hgen := Rat.HeightOneSpectrum.prime_natGenerator v
    rwa [← Rat.HeightOneSpectrum.absNorm_asIdeal] at hgen
  have hlogp : Real.log p ≠ 0 := (Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)).ne'
  have hpm0 : p ^ m ≠ 0 := pow_ne_zero m hp.ne_zero
  have hΛ : (TauCeti.primeVonMangoldtCoeff L₁ Set.univ (p ^ m) : ℂ) =
      (TauCeti.primeVonMangoldtCoeff L₂ Set.univ (p ^ m) : ℂ) := by
    refine LSeries.eq_of_LSeries_eventually_eq
      (f := fun n ↦ (TauCeti.primeVonMangoldtCoeff L₁ Set.univ n : ℂ))
      (g := fun n ↦ (TauCeti.primeVonMangoldtCoeff L₂ Set.univ n : ℂ)) ?_ ?_ ?_ hpm0
    · exact (TauCeti.LSeriesHasSum_primeVonMangoldtCoeff_univ (K := L₁) (s := 2)
        (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top 2)
    · exact (TauCeti.LSeriesHasSum_primeVonMangoldtCoeff_univ (K := L₂) (s := 2)
        (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top 2)
    · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
      have hx' : 1 < (x : ℂ).re := by simpa using hx
      rw [TauCeti.LSeries_primeVonMangoldtCoeff_univ_eq_deriv_dedekindZeta_div hx',
        TauCeti.LSeries_primeVonMangoldtCoeff_univ_eq_deriv_dedekindZeta_div hx', h x hx']
      have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
      have hderiv : deriv (dedekindZeta L₁) x = deriv (dedekindZeta L₂) x :=
        Filter.EventuallyEq.deriv_eq <| Filter.eventuallyEq_of_mem
          (hopen.mem_nhds hx') fun z hz ↦ h z hz
      rw [hderiv]
  have hΛ_re : TauCeti.primeVonMangoldtCoeff L₁ Set.univ (p ^ m) =
      TauCeti.primeVonMangoldtCoeff L₂ Set.univ (p ^ m) := Complex.ofReal_injective hΛ
  rw [primeVonMangoldtCoeff_univ_absNorm_pow L₁ v hm,
    primeVonMangoldtCoeff_univ_absNorm_pow L₂ v hm] at hΛ_re
  exact Nat.cast_injective (mul_right_cancel₀ hlogp hΛ_re)

/-- Two arbitrary number fields `L₁, L₂` are arithmetically equivalent if and only if they are
locally splitting equivalent over `ℚ`. -/
theorem isArithmeticallyEquivalent_iff_isLocallySplittingEquivalent_rat
    {L₁ L₂ : Type*} [Field L₁] [NumberField L₁] [Field L₂] [NumberField L₂] :
    IsArithmeticallyEquivalent L₁ L₂ ↔ IsLocallySplittingEquivalent ℚ L₁ L₂ :=
  ⟨isLocallySplittingEquivalent_rat_of_isArithmeticallyEquivalent,
    isArithmeticallyEquivalent_of_isLocallySplittingEquivalent_rat⟩

/-- **Perlis's standalone field-level theorem**: for arbitrary number fields `L₁` and `L₂` (with
no ambient Galois closure required), local splitting equivalence over `ℚ`, equal ideal-norm
counts for all `n ≥ 1`, and arithmetic equivalence (`ζ_{L₁}(s) = ζ_{L₂}(s)` on `Re s > 1`) are
equivalent. -/
theorem perlis_field_tfae (L₁ L₂ : Type*) [Field L₁] [NumberField L₁]
    [Field L₂] [NumberField L₂] :
    [IsLocallySplittingEquivalent ℚ L₁ L₂,
      ∀ n : ℕ, 1 ≤ n →
        Nat.card {I : Ideal (𝓞 L₁) // Ideal.absNorm I = n} =
          Nat.card {I : Ideal (𝓞 L₂) // Ideal.absNorm I = n},
      IsArithmeticallyEquivalent L₁ L₂].TFAE := by
  tfae_have 3 ↔ 1 := isArithmeticallyEquivalent_iff_isLocallySplittingEquivalent_rat
  tfae_have 3 ↔ 2 := isArithmeticallyEquivalent_iff_forall_natCard_absNorm_eq
  tfae_finish

/-- Arithmetic equivalence of number fields `E₁, E₂` implies equality of their canonical
meromorphic continuations `TauCeti.LFunctions.dedekindZetaC` on the entire complex plane `ℂ`. -/
theorem dedekindZetaC_eq_of_isArithmeticallyEquivalent
    {E₁ E₂ : Type*} [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    (h : IsArithmeticallyEquivalent E₁ E₂) :
    TauCeti.LFunctions.dedekindZetaC E₁ = TauCeti.LFunctions.dedekindZetaC E₂ := by
  rw [TauCeti.LFunctions.dedekindZetaC_def, TauCeti.LFunctions.dedekindZetaC_def]
  exact TauCeti.meromorphicContinuation_congr fun s hs ↦ h s hs

/-- **Gassmann–Perlis theorem over `ℚ`** (`List.TFAE` form): for intermediate fields `E₁, E₂` of
a finite Galois extension `M / ℚ` of number fields, almost conjugacy of fixing subgroups,
coset full cycle-type equality, local splitting equivalence over `ℚ`, Dirichlet density `0` of
the exceptional prime set, equal ideal-norm counts for all `n ≥ 1`, and arithmetic equivalence
(`ζ_{E₁}(s) = ζ_{E₂}(s)` for `Re s > 1`) are all equivalent. -/
theorem gassmann_perlis_tfae {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    (E₁ E₂ : IntermediateField ℚ M) :
    [E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup,
      ∀ g : M ≃ₐ[ℚ] M, cosetFullCycleType E₁ g = cosetFullCycleType E₂ g,
      IsLocallySplittingEquivalent ℚ E₁ E₂,
      NumberField.Set.HasDirichletDensity
        {𝔭 : HeightOneSpectrum (𝓞 ℚ) | splittingType ℚ E₁ 𝔭 ≠ splittingType ℚ E₂ 𝔭} 0,
      ∀ n : ℕ, 1 ≤ n →
        Nat.card {I : Ideal (𝓞 E₁) // Ideal.absNorm I = n} =
          Nat.card {I : Ideal (𝓞 E₂) // Ideal.absNorm I = n},
      IsArithmeticallyEquivalent E₁ E₂].TFAE := by
  tfae_have 1 ↔ 2 := almostConjugate_iff_forall_cosetFullCycleType_eq E₁ E₂
  tfae_have 1 ↔ 3 := almostConjugate_iff_isLocallySplittingEquivalent E₁ E₂
  tfae_have 1 ↔ 4 := almostConjugate_iff_hasDirichletDensity_splittingType_ne_zero E₁ E₂
  tfae_have 6 ↔ 3 := isArithmeticallyEquivalent_iff_isLocallySplittingEquivalent_rat
  tfae_have 6 ↔ 5 := isArithmeticallyEquivalent_iff_forall_natCard_absNorm_eq
  tfae_finish

/-- Two intermediate fields of `M / ℚ` have almost-conjugate fixing subgroups in `Gal(M / ℚ)` if
and only if they are arithmetically equivalent. -/
theorem almostConjugate_iff_isArithmeticallyEquivalent
    {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    (E₁ E₂ : IntermediateField ℚ M) :
    E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup ↔
      IsArithmeticallyEquivalent E₁ E₂ :=
  (gassmann_perlis_tfae E₁ E₂).out 1 6

/-- Two intermediate fields of `M / ℚ` have almost-conjugate fixing subgroups in `Gal(M / ℚ)` if
and only if `𝓞 E₁` and `𝓞 E₂` have equally many integral ideals of absolute norm `n` for every
`n ≥ 1`. -/
theorem almostConjugate_iff_forall_natCard_absNorm_eq
    {M : Type*} [Field M] [NumberField M] [IsGalois ℚ M]
    (E₁ E₂ : IntermediateField ℚ M) :
    E₁.fixingSubgroup.AlmostConjugate E₂.fixingSubgroup ↔
      ∀ n : ℕ, 1 ≤ n →
        Nat.card {I : Ideal (𝓞 E₁) // Ideal.absNorm I = n} =
          Nat.card {I : Ideal (𝓞 E₂) // Ideal.absNorm I = n} :=
  (gassmann_perlis_tfae E₁ E₂).out 1 5

end PerlisZeta


end NumberField
