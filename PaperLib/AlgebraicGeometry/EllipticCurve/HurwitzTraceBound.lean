module

public import PaperLib.NumberTheory.ClassFieldHecke.BurnsideMass
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reduced

import PaperLib.AlgebraicGeometry.EllipticCurve.SupersingularAut
import PaperLib.NumberTheory.ClassFieldHecke.SchoofCount
import PaperLib.NumberTheory.QuadraticOrder.HurwitzBound

/-!
# Prime-Field Frobenius-Trace Fibers and Automorphism-Weighted Isomorphism Bounds

This module bridges Schoof's elliptic-curve isomorphism-class count on
`TauCeti.BurnsideMass.IsoClass (ZMod p)` with the Hurwitz–Kronecker reduced-form upper envelope to
bound single-trace and subset-summed automorphism-weighted counts over $\mathbb{F}_p$ for primes
$p > 3$ (H. W. Lenstra Jr., *Ann. of Math.* (2) **126** (1987), Proposition 1.9(a)).

## Main declarations

- Strict Hasse trace bounds over prime fields:
  `WeierstrassCurve.not_isSquare_four_mul_prime`,
  `WeierstrassCurve.sq_sub_lt_four_mul_prime_of_abs_sub_le_two_mul_sqrt`.
- Automorphism order lower bound, Schoof prime-field trace-fiber count, and weighted trace sums:
  `WeierstrassCurve.two_le_isoClass_autCard`,
  `WeierstrassCurve.ncard_isoClass_frobeniusTrace_zmod_eq_card_reducedForms`,
  `WeierstrassCurve.weightedTraceSum`,
  `WeierstrassCurve.weightedTraceSum_eq_sum`,
  `WeierstrassCurve.weightedTraceSum_eq_sum_singleton`,
  `WeierstrassCurve.weightedTraceSum_singleton_zmod_le`,
  `WeierstrassCurve.exists_weightedTraceSum_image_sub_le`.
- Base-case and characteristic-$3$ sharpness witnesses:
  `WeierstrassCurve.ncard_isoClass_frobeniusTrace_zero_zmod_five`,
  `WeierstrassCurve.char_three_nonzero_supersingular_trace_sharpness`.
-/

public section

open scoped BigOperators

namespace WeierstrassCurve

open TauCeti.BurnsideMass

/-! ### Section 1: Strict Hasse trace bounds for prime fields -/

/-- For every prime $p$, the integer $4 p$ is not a square in $\mathbb{Z}$. -/
theorem not_isSquare_four_mul_prime {p : ℕ} (hp : p.Prime) : ¬ IsSquare (4 * (p : ℤ)) := by
  rintro ⟨r, hr⟩
  have hnat : r.natAbs ^ 2 = 4 * p := by
    have hZ : ((r.natAbs ^ 2 : ℕ) : ℤ) = ((4 * p : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq, ← hr]
    exact Int.ofNat.inj hZ
  have h2dvd : 2 ∣ r.natAbs := by
    have hdvd2 : 2 ∣ r.natAbs ^ 2 := by
      rw [hnat]
      exact ⟨2 * p, by ring⟩
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd2
  obtain ⟨m, hm⟩ := h2dvd
  have hmp : m * m = p := by
    have : 4 * (m * m) = 4 * p := by
      calc 4 * (m * m) = (2 * m) ^ 2 := by ring
        _ = 4 * p := hm ▸ hnat
    omega
  rcases hp.eq_one_or_self_of_dvd m ⟨m, hmp.symm⟩ with rfl | rfl
  · have := hp.two_le
    omega
  · have := hp.two_le
    nlinarith

/-- If $p$ is prime and $n \in \mathbb{Z}$ lies in the real Hasse interval
$\lvert n - (p + 1)\rvert \le 2\sqrt{p}$, then the associated trace $t = p + 1 - n$ satisfies the
strict inequality $t^2 < 4 p$. -/
theorem sq_sub_lt_four_mul_prime_of_abs_sub_le_two_mul_sqrt {p : ℕ} (hp : p.Prime) {n : ℤ}
    (hn : |(n : ℝ) - ((p : ℝ) + 1)| ≤ 2 * Real.sqrt (p : ℝ)) :
    ((p : ℤ) + 1 - n) ^ 2 < 4 * (p : ℤ) := by
  have h2sqrt_nn : 0 ≤ 2 * Real.sqrt (p : ℝ) := by positivity
  have hsqR : ((p : ℝ) + 1 - (n : ℝ)) ^ 2 ≤ 4 * (p : ℝ) := by
    have habs : |(p : ℝ) + 1 - (n : ℝ)| ≤ |2 * Real.sqrt (p : ℝ)| := by
      rw [abs_of_nonneg h2sqrt_nn, show (p : ℝ) + 1 - (n : ℝ) = -((n : ℝ) - ((p : ℝ) + 1)) by ring,
        abs_neg]
      exact hn
    calc ((p : ℝ) + 1 - (n : ℝ)) ^ 2
        ≤ (2 * Real.sqrt (p : ℝ)) ^ 2 := sq_le_sq.mpr habs
      _ = 4 * (Real.sqrt (p : ℝ)) ^ 2 := by ring
      _ = 4 * (p : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg p)]
  have hsqZ : ((p : ℤ) + 1 - n) ^ 2 ≤ 4 * (p : ℤ) := by
    have hcast : ((((p : ℤ) + 1 - n) ^ 2 : ℤ) : ℝ) ≤ ((4 * (p : ℤ) : ℤ) : ℝ) := by
      push_cast; exact hsqR
    exact_mod_cast hcast
  refine lt_of_le_of_ne hsqZ fun heq ↦ not_isSquare_four_mul_prime hp ⟨(p : ℤ) + 1 - n, ?_⟩
  linarith

/-! ### Section 2: Schoof prime-field trace fibers and weighted bounds -/

/-- Every elliptic-curve isomorphism class in `TauCeti.BurnsideMass.IsoClass F` has at least $2$
automorphisms. -/
theorem two_le_isoClass_autCard {F : Type*} [Field F] (c : IsoClass F) : 2 ≤ c.autCard := by
  obtain ⟨E, rfl⟩ := Quotient.exists_rep c
  let _ := E.2
  rw [IsoClass.autCard_mk]
  exact Nat.le_of_dvd Nat.card_pos (two_dvd_natCard_autGroup E.1)

private lemma not_isSquare_prime_nat {p : ℕ} (hp : p.Prime) : ¬ IsSquare p := by
  rintro ⟨m, hm⟩
  rcases hp.eq_one_or_self_of_dvd m ⟨m, hm⟩ with rfl | rfl
  · have := hp.two_le
    omega
  · have := hp.two_le
    nlinarith

/-- **Schoof's isomorphism-class count over $\mathbb{F}_p$ ($p > 3$)**: for every prime $p > 3$ and
every integer $t$ with $t^2 < 4 p$, the number of $\mathbb{F}_p$-isomorphism classes of elliptic
curves over $\mathbb{F}_p$ of Frobenius trace $t$ equals
$\#\mathrm{reducedForms}((4 p - t^2).\mathrm{toNat})$. -/
theorem ncard_isoClass_frobeniusTrace_zmod_eq_card_reducedForms {p : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) {t : ℤ} (ht : t ^ 2 < 4 * (p : ℤ)) :
    {c : IsoClass (ZMod p) | c.frobeniusTrace = t}.ncard =
      (TauCeti.reducedForms (4 * (p : ℤ) - t ^ 2).toNat).card := by
  have hp : p.Prime := Fact.out
  have hp5 : 5 ≤ p := by
    rcases eq_or_ne p 4 with rfl | hp4
    · exact absurd hp (by decide : ¬ Nat.Prime 4)
    · omega
  have hrc : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hcase :
      ¬ ((ringChar (ZMod p) : ℕ) : ℤ) ∣ t ∨ (t = 0 ∧ ¬ IsSquare (Fintype.card (ZMod p))) := by
    rw [hrc, hcard]
    by_cases hdvd : (p : ℤ) ∣ t
    · right
      refine ⟨?_, not_isSquare_prime_nat hp⟩
      obtain ⟨k, rfl⟩ := hdvd
      by_contra hne
      have hk0 : k ≠ 0 := fun h ↦ hne (by simp [h])
      have hk1 : 1 ≤ k ^ 2 := by
        have habs : 1 ≤ |k| := Int.one_le_abs hk0
        nlinarith [sq_abs k]
      have hp5Z : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
      have hp_sq : 5 * (p : ℤ) ≤ ((p : ℤ) * k) ^ 2 := by
        calc 5 * (p : ℤ)
            ≤ (p : ℤ) ^ 2 * 1 := by nlinarith
          _ ≤ (p : ℤ) ^ 2 * k ^ 2 := mul_le_mul_of_nonneg_left hk1 (sq_nonneg _)
          _ = ((p : ℤ) * k) ^ 2 := by ring
      linarith
    · exact Or.inl hdvd
  have hp_rc : (ringChar (ZMod p)).Prime := by rwa [hrc]
  have ht_card : t ^ 2 < 4 * (Fintype.card (ZMod p) : ℤ) := by rwa [hcard]
  have hschoof := TauCeti.SchoofCount.schoof_isoClassCount (F := ZMod p) hp_rc ht_card hcase
  rw [hschoof, hrc, hcard]
  split_ifs with ht0
  · subst ht0
    have h4p : (4 * (p : ℤ) - (0 : ℤ) ^ 2).toNat = 4 * p := by omega
    rw [h4p]
  · rfl

/-- Automorphism-weighted count
$\sum_{[E],\, \mathrm{tr}(E) \in T} \lvert\mathrm{Aut}_F(E)\rvert^{-1}$ of $F$-isomorphism classes
of elliptic curves over a finite field $F$ whose Frobenius trace lies in $T$. -/
noncomputable def weightedTraceSum (F : Type*) [Field F] [Finite F] (T : Finset ℤ) : ℝ :=
  have : Finite (IsoClass F) := finite_isoClass F
  ∑ c ∈ (Set.toFinite {c : IsoClass F | c.frobeniusTrace ∈ T}).toFinset, (c.autCard : ℝ)⁻¹

/-- Explicit sum formula for `weightedTraceSum` over the finite subset of `IsoClass F` whose
Frobenius trace belongs to `T`. -/
theorem weightedTraceSum_eq_sum (F : Type*) [Field F] [Finite F] [Finite (IsoClass F)]
    (T : Finset ℤ) :
    weightedTraceSum F T =
      ∑ c ∈ (Set.toFinite {c : IsoClass F | c.frobeniusTrace ∈ T}).toFinset,
        (c.autCard : ℝ)⁻¹ := by
  rfl

/-- `weightedTraceSum F T` decomposes additively as the sum of single-trace fiber weights over
$t \in T$. -/
theorem weightedTraceSum_eq_sum_singleton (F : Type*) [Field F] [Finite F] (T : Finset ℤ) :
    weightedTraceSum F T = ∑ t ∈ T, weightedTraceSum F {t} := by
  have : Finite (IsoClass F) := finite_isoClass F
  induction T using Finset.cons_induction with
  | empty =>
    have hemp :
        (Set.toFinite {c : IsoClass F | c.frobeniusTrace ∈ (∅ : Finset ℤ)}).toFinset = ∅ := by
      ext c
      simp
    change (∑ c ∈ (Set.toFinite {c : IsoClass F | c.frobeniusTrace ∈ (∅ : Finset ℤ)}).toFinset,
      (c.autCard : ℝ)⁻¹) = _
    rw [hemp, Finset.sum_empty, Finset.sum_empty]
  | cons t₀ T ht₀ ih =>
    set s₁ : Finset (IsoClass F) :=
      (Set.toFinite {c : IsoClass F | c.frobeniusTrace ∈ ({t₀} : Finset ℤ)}).toFinset
    set s₂ : Finset (IsoClass F) :=
      (Set.toFinite {c : IsoClass F | c.frobeniusTrace ∈ T}).toFinset
    set s : Finset (IsoClass F) :=
      (Set.toFinite {c : IsoClass F | c.frobeniusTrace ∈ T.cons t₀ ht₀}).toFinset
    have hdisj : Disjoint s₁ s₂ := by
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      simp only [s₁, s₂, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Finset.mem_singleton] at hc₁ hc₂
      rw [hc₁] at hc₂
      exact ht₀ hc₂
    have hs : s = s₁.disjUnion s₂ hdisj := by
      ext c
      simp only [s, s₁, s₂, Finset.mem_disjUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Finset.mem_cons, Finset.mem_singleton]
    change (∑ c ∈ s, (c.autCard : ℝ)⁻¹) = _
    rw [hs, Finset.sum_disjUnion hdisj, Finset.sum_cons, ← ih]
    rfl

/-- For every prime $p > 3$ and every integer $t$ with $t^2 < 4 p$, the automorphism-weighted count
of $\mathbb{F}_p$-isomorphism classes of Frobenius trace $t$ is at most
$\frac{1}{2}\,\#\mathrm{reducedForms}((4 p - t^2).\mathrm{toNat})$. -/
theorem weightedTraceSum_singleton_zmod_le {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) {t : ℤ}
    (ht : t ^ 2 < 4 * (p : ℤ)) :
    weightedTraceSum (ZMod p) {t} ≤
      ((TauCeti.reducedForms (4 * (p : ℤ) - t ^ 2).toNat).card : ℝ) / 2 := by
  have : Finite (IsoClass (ZMod p)) := finite_isoClass (ZMod p)
  set s : Finset (IsoClass (ZMod p)) :=
    (Set.toFinite {c : IsoClass (ZMod p) | c.frobeniusTrace ∈ ({t} : Finset ℤ)}).toFinset
  change (∑ c ∈ s, (c.autCard : ℝ)⁻¹) ≤ _
  have hterm : ∀ c ∈ s, (c.autCard : ℝ)⁻¹ ≤ (1 / 2 : ℝ) := by
    intro c _
    have h2 : (2 : ℝ) ≤ (c.autCard : ℝ) := by exact_mod_cast two_le_isoClass_autCard c
    rw [one_div]
    exact inv_anti₀ zero_lt_two h2
  have hcard_eq : s.card = (TauCeti.reducedForms (4 * (p : ℤ) - t ^ 2).toNat).card := by
    rw [← ncard_isoClass_frobeniusTrace_zmod_eq_card_reducedForms hp3 ht,
      ← Set.ncard_coe_finset s, Set.Finite.coe_toFinset]
    congr 1
    ext c
    simp
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, hcard_eq, mul_one_div]

/-- **Subset-summed Frobenius-trace isomorphism bound over $\mathbb{F}_p$**: there exists an
absolute constant $c > 0$ such that for every prime $p > 3$ and every finite subset
$N \subseteq \{n \in \mathbb{Z} : \lvert n - (p + 1)\rvert \le 2\sqrt{p}\}$, the weighted sum over
traces $T = \{p + 1 - n : n \in N\}$ satisfies
`weightedTraceSum (ZMod p) T ≤ c * N.card * √p * log p * (log (log p)) ^ 2`. -/
theorem exists_weightedTraceSum_image_sub_le :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime],
      3 < p → ∀ (N : Finset ℤ),
        (∀ n ∈ N, |(n : ℝ) - ((p : ℝ) + 1)| ≤ 2 * Real.sqrt (p : ℝ)) →
        weightedTraceSum (ZMod p) (N.image fun n : ℤ ↦ (p : ℤ) + 1 - n) ≤
          c * (N.card : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) *
            (Real.log (Real.log (p : ℝ))) ^ 2 := by
  obtain ⟨C, hC_pos, hC⟩ := QuadraticOrder.exists_card_reducedForms_le_of_le_four_mul
  refine ⟨C / 2, by positivity, fun p _ hp3 N hN ↦ ?_⟩
  have hp : p.Prime := Fact.out
  set T : Finset ℤ := N.image fun n : ℤ ↦ (p : ℤ) + 1 - n
  have hT_card : T.card = N.card :=
    Finset.card_image_of_injective N fun a b (h : (p : ℤ) + 1 - a = (p : ℤ) + 1 - b) ↦ by omega
  have hper_t :
      ∀ t ∈ T,
        weightedTraceSum (ZMod p) {t} ≤
          (C / 2) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) *
            (Real.log (Real.log (p : ℝ))) ^ 2 := by
    intro t ht_mem
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ht_mem
    have ht : ((p : ℤ) + 1 - n) ^ 2 < 4 * (p : ℤ) :=
      sq_sub_lt_four_mul_prime_of_abs_sub_le_two_mul_sqrt hp (hN n hn)
    have hΔ_le : (4 * (p : ℤ) - ((p : ℤ) + 1 - n) ^ 2).toNat ≤ 4 * p := by
      have : 0 ≤ ((p : ℤ) + 1 - n) ^ 2 := sq_nonneg _
      omega
    have hred := hC (by omega : 3 ≤ p) hΔ_le
    refine (weightedTraceSum_singleton_zmod_le hp3 ht).trans ?_
    exact (div_le_div_of_nonneg_right hred zero_le_two).trans_eq (by ring)
  rw [weightedTraceSum_eq_sum_singleton]
  calc (∑ t ∈ T, weightedTraceSum (ZMod p) {t})
      ≤ ∑ _t ∈ T,
          (C / 2) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) *
            (Real.log (Real.log (p : ℝ))) ^ 2 := Finset.sum_le_sum hper_t
    _ = (T.card : ℝ) *
          ((C / 2) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) *
            (Real.log (Real.log (p : ℝ))) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (C / 2) * (N.card : ℝ) * Real.sqrt (p : ℝ) * Real.log (p : ℝ) *
          (Real.log (Real.log (p : ℝ))) ^ 2 := by
        rw [hT_card]; ring

/-! ### Section 3: Base-case and characteristic-$3$ sharpness witnesses -/

/-- Base-case witness over $\mathbb{F}_5$: there are exactly $2$ isomorphism classes of elliptic
curves over $\mathbb{F}_5$ of Frobenius trace $0$ (matching $\#\mathrm{reducedForms}(20) = 2$). -/
theorem ncard_isoClass_frobeniusTrace_zero_zmod_five :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    {c : IsoClass (ZMod 5) | c.frobeniusTrace = 0}.ncard = 2 := by
  intro _
  rw [ncard_isoClass_frobeniusTrace_zmod_eq_card_reducedForms (by decide : 3 < 5)
    (by decide : (0 : ℤ) ^ 2 < 4 * (5 : ℤ))]
  decide +kernel

/-- Characteristic-$3$ sharpness witness: at $p = 3$, the nonzero supersingular trace $t = 3$
satisfies $t^2 = 9 < 12 = 4 p$ and $p \mid t$, whereas `(reducedForms 3).card = 1` has discriminant
$-3$ rather than $-12$, showing that the uniform formula over all $t^2 < 4 p$ requires $p > 3$. -/
theorem char_three_nonzero_supersingular_trace_sharpness :
    (3 : ℤ) ^ 2 < 4 * (3 : ℤ) ∧
      ((3 : ℕ) : ℤ) ∣ (3 : ℤ) ∧
      (3 : ℤ) ≠ 0 ∧
      (TauCeti.reducedForms (4 * (3 : ℤ) - (3 : ℤ) ^ 2).toNat).card = 1 ∧
      (TauCeti.reducedForms (4 * 3)).card = 2 := by
  refine ⟨by decide, dvd_refl _, by decide, by decide +kernel, by decide +kernel⟩

end WeierstrassCurve

end
