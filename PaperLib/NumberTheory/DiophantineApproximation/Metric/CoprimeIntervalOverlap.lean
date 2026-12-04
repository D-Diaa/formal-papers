module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Inhomogeneous Coprime Approximable Sets, Totient Sieves, and Shifted Interval Overlap

This module defines the one-dimensional inhomogeneous coprime $\theta$-approximable set and
develops the arithmetic sieve and Diophantine separation estimates governing shifted coprime
rationals $(p + y) / q$ across dyadic denominator shells:

- **Inhomogeneous coprime approximable set**
  (`DiophantineApproximation.inhomCoprimeApproximableSet`): the set of real numbers $x$ admitting
  infinitely many integer pairs $(p, q) \in \mathbb{Z} \times \mathbb{Z}$ with $q \ge 1$,
  $\gcd(p, q) = 1$, and $|q x - p - y| < \theta(|q|)$, equipped with integer-translation
  invariance, negation symmetry, threshold monotonicity, nonpositive vanishing, and Borel
  measurability.
- **Interval coprime sieve and dyadic totient averages**: Möbius-sieve remainder bound bounded by
  the divisor count (`DiophantineApproximation.abs_card_Ioc_coprime_sub_le`), radical totient lower
  bound (`DiophantineApproximation.inv_two_sqrt_le_totient_div`), uniform coprime numerator count
  in scaled intervals (`DiophantineApproximation.exists_coprime_interval_lower`), and dyadic
  totient shell lower bound (`DiophantineApproximation.sum_totient_Ioc_ge`).
- **Shifted coprime interval overlap bounds**: coprime Dirichlet rational approximation
  (`DiophantineApproximation.exists_coprime_dirichlet_approx`), linear-congruence window counting
  (`DiophantineApproximation.card_Icc_abs_mul_sub_mul_le`), major-arc pair exclusion near
  low-denominator rationals (`DiophantineApproximation.card_bad_inhom_pairs_le`), and bounded
  pairwise overlap multiplicity around Diophantine-separated dyadic centres
  (`DiophantineApproximation.card_good_neighbors_le`), together with concrete evaluations and
  coprimality sharpness witnesses.

## Main declarations

- `DiophantineApproximation.inhomCoprimeApproximableSet`,
  `DiophantineApproximation.inhomCoprimeApproximableSet_def`,
  `DiophantineApproximation.mem_inhomCoprimeApproximableSet`,
  `DiophantineApproximation.add_intCast_mem_inhomCoprimeApproximableSet_iff`,
  `DiophantineApproximation.neg_mem_inhomCoprimeApproximableSet_iff`,
  `DiophantineApproximation.inhomCoprimeApproximableSet_mono`,
  `DiophantineApproximation.inhomCoprimeApproximableSet_eq_empty_of_nonpos`,
  `DiophantineApproximation.measurableSet_inhomCoprimeApproximableSet`.
- `DiophantineApproximation.abs_card_Ioc_coprime_sub_le`,
  `DiophantineApproximation.inv_two_sqrt_le_totient_div`,
  `DiophantineApproximation.exists_coprime_interval_lower`,
  `DiophantineApproximation.sum_totient_Ioc_ge`.
- `DiophantineApproximation.exists_coprime_dirichlet_approx`,
  `DiophantineApproximation.card_Icc_abs_mul_sub_mul_le`,
  `DiophantineApproximation.card_bad_inhom_pairs_le`,
  `DiophantineApproximation.card_good_neighbors_le`.
- `DiophantineApproximation.zero_mem_inhomCoprimeApproximableSet_half_const_one`,
  `DiophantineApproximation.card_Ioc_zero_six_coprime_eq_two`,
  `DiophantineApproximation.exists_not_coprime_card_Icc_gt_window_bound`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology Nat

namespace DiophantineApproximation

/-! ### Inhomogeneous Coprime Approximable Set -/

section Definitions

/-- The one-dimensional inhomogeneous coprime $\theta$-approximable set for shift $y \in \mathbb{R}$
and threshold function $\theta : \mathbb{N} \to \mathbb{R}$: the set of real numbers $x$ admitting
infinitely many integer pairs $(p, q) \in \mathbb{Z} \times \mathbb{Z}$ with $q \ge 1$,
$\gcd(p, q) = 1$, and $|q x - p - y| < \theta(|q|)$. -/
def inhomCoprimeApproximableSet (y : ℝ) (θ : ℕ → ℝ) : Set ℝ :=
  {x : ℝ | {pq : ℤ × ℤ | 1 ≤ pq.2 ∧ IsCoprime pq.1 pq.2 ∧
    |(pq.2 : ℝ) * x - (pq.1 : ℝ) - y| < θ pq.2.natAbs}.Infinite}

/-- Explicit set-builder formula for `DiophantineApproximation.inhomCoprimeApproximableSet`. -/
theorem inhomCoprimeApproximableSet_def (y : ℝ) (θ : ℕ → ℝ) :
    inhomCoprimeApproximableSet y θ =
      {x : ℝ | {pq : ℤ × ℤ | 1 ≤ pq.2 ∧ IsCoprime pq.1 pq.2 ∧
        |(pq.2 : ℝ) * x - (pq.1 : ℝ) - y| < θ pq.2.natAbs}.Infinite} :=
  rfl

/-- Membership characterization for `DiophantineApproximation.inhomCoprimeApproximableSet`. -/
@[simp, grind =]
theorem mem_inhomCoprimeApproximableSet {y : ℝ} {θ : ℕ → ℝ} {x : ℝ} :
    x ∈ inhomCoprimeApproximableSet y θ ↔
      {pq : ℤ × ℤ | 1 ≤ pq.2 ∧ IsCoprime pq.1 pq.2 ∧
        |(pq.2 : ℝ) * x - (pq.1 : ℝ) - y| < θ pq.2.natAbs}.Infinite :=
  Iff.rfl

/-- Integer-translation invariance of `DiophantineApproximation.inhomCoprimeApproximableSet`. -/
theorem add_intCast_mem_inhomCoprimeApproximableSet_iff {y : ℝ} {θ : ℕ → ℝ} {x : ℝ} (z : ℤ) :
    x + (z : ℝ) ∈ inhomCoprimeApproximableSet y θ ↔ x ∈ inhomCoprimeApproximableSet y θ := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun pq ↦ (pq.1 - pq.2 * z, pq.2)
      invFun := fun pq ↦ (pq.1 + pq.2 * z, pq.2)
      left_inv := fun ⟨p, q⟩ ↦ by simp
      right_inv := fun ⟨p, q⟩ ↦ by simp }
  have hpre :
      e ⁻¹' {pq : ℤ × ℤ | 1 ≤ pq.2 ∧ IsCoprime pq.1 pq.2 ∧
        |(pq.2 : ℝ) * x - (pq.1 : ℝ) - y| < θ pq.2.natAbs} =
      {pq : ℤ × ℤ | 1 ≤ pq.2 ∧ IsCoprime pq.1 pq.2 ∧
        |(pq.2 : ℝ) * (x + (z : ℝ)) - (pq.1 : ℝ) - y| < θ pq.2.natAbs} := by
    ext ⟨p, q⟩
    simp only [mem_preimage, mem_ofPred_eq, e, Equiv.coe_fn_mk]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · constructor
      · intro h
        have h' := h.add_mul_left_left z
        simpa [sub_eq_add_neg, mul_comm q z, add_assoc] using h'
      · intro h
        have h' := h.add_mul_left_left (-z)
        simpa [sub_eq_add_neg, mul_comm q z] using h'
    · have heq :
          (q : ℝ) * x - ((p - q * z : ℤ) : ℝ) - y =
            (q : ℝ) * (x + (z : ℝ)) - (p : ℝ) - y := by
        push_cast; ring
      rw [heq]
  simp only [mem_inhomCoprimeApproximableSet, ← hpre]
  exact ⟨fun h ↦ (h.image e.injective.injOn).mono (Set.image_preimage_subset _ _),
    fun h ↦ h.preimage fun b _ ↦ e.surjective b⟩

/-- Simultaneous negation symmetry of `DiophantineApproximation.inhomCoprimeApproximableSet` in
the target point `x` and shift `y`. -/
theorem neg_mem_inhomCoprimeApproximableSet_iff {y : ℝ} {θ : ℕ → ℝ} {x : ℝ} :
    -x ∈ inhomCoprimeApproximableSet (-y) θ ↔ x ∈ inhomCoprimeApproximableSet y θ := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun pq ↦ (-pq.1, pq.2)
      invFun := fun pq ↦ (-pq.1, pq.2)
      left_inv := fun ⟨p, q⟩ ↦ by simp
      right_inv := fun ⟨p, q⟩ ↦ by simp }
  have hpre :
      e ⁻¹' {pq : ℤ × ℤ | 1 ≤ pq.2 ∧ IsCoprime pq.1 pq.2 ∧
        |(pq.2 : ℝ) * x - (pq.1 : ℝ) - y| < θ pq.2.natAbs} =
      {pq : ℤ × ℤ | 1 ≤ pq.2 ∧ IsCoprime pq.1 pq.2 ∧
        |(pq.2 : ℝ) * (-x) - (pq.1 : ℝ) - (-y)| < θ pq.2.natAbs} := by
    ext ⟨p, q⟩
    simp only [mem_preimage, mem_ofPred_eq, e, Equiv.coe_fn_mk, IsCoprime.neg_left_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have heq : (q : ℝ) * (-x) - (p : ℝ) - (-y) = -((q : ℝ) * x - ((-p : ℤ) : ℝ) - y) := by
      push_cast; ring
    rw [heq, abs_neg]
  simp only [mem_inhomCoprimeApproximableSet, ← hpre]
  exact ⟨fun h ↦ (h.image e.injective.injOn).mono (Set.image_preimage_subset _ _),
    fun h ↦ h.preimage fun b _ ↦ e.surjective b⟩

/-- Pointwise monotonicity of `DiophantineApproximation.inhomCoprimeApproximableSet` on positive
denominators $q \ge 1$. -/
theorem inhomCoprimeApproximableSet_mono {y : ℝ} {θ₁ θ₂ : ℕ → ℝ}
    (hθ : ∀ q, 1 ≤ q → θ₁ q ≤ θ₂ q) :
    inhomCoprimeApproximableSet y θ₁ ⊆ inhomCoprimeApproximableSet y θ₂ := fun x hx ↦
  hx.mono fun ⟨p, q⟩ ⟨hq, hcop, hlt⟩ ↦
    ⟨hq, hcop, hlt.trans_le (hθ q.natAbs (by omega))⟩

/-- `DiophantineApproximation.inhomCoprimeApproximableSet y θ` is empty whenever `θ q ≤ 0` for all
positive denominators $q \ge 1$. -/
theorem inhomCoprimeApproximableSet_eq_empty_of_nonpos (y : ℝ) {θ : ℕ → ℝ}
    (hθ : ∀ q, 1 ≤ q → θ q ≤ 0) :
    inhomCoprimeApproximableSet y θ = ∅ := by
  ext x
  simp only [mem_inhomCoprimeApproximableSet, mem_empty_iff_false, iff_false]
  intro hinf
  obtain ⟨⟨p, q⟩, hq, _, hlt⟩ := hinf.nonempty
  linarith [abs_nonneg ((q : ℝ) * x - (p : ℝ) - y), hθ q.natAbs (by omega)]

/-- `DiophantineApproximation.inhomCoprimeApproximableSet y θ` is Borel measurable for every shift
`y` and threshold function `θ`. -/
theorem measurableSet_inhomCoprimeApproximableSet (y : ℝ) (θ : ℕ → ℝ) :
    MeasurableSet (inhomCoprimeApproximableSet y θ) := by
  have heq : inhomCoprimeApproximableSet y θ =
      ⋂ n : ℕ, ⋃ (pq : ℤ × ℤ) (_ : n ≤ pq.1.natAbs + pq.2.natAbs ∧ 1 ≤ pq.2 ∧
        IsCoprime pq.1 pq.2),
          {x : ℝ | |(pq.2 : ℝ) * x - (pq.1 : ℝ) - y| < θ pq.2.natAbs} := by
    ext x
    simp only [mem_inhomCoprimeApproximableSet, mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hinf n
      let F : Finset (ℤ × ℤ) := Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)
      obtain ⟨pq, hpq, hpq_not⟩ := (hinf.sdiff F.finite_toSet).nonempty
      refine ⟨pq, ⟨?_, hpq.1, hpq.2.1⟩, hpq.2.2⟩
      by_contra hlt
      refine hpq_not (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, ?_⟩)) <;>
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro h
      let Sx : Set (ℤ × ℤ) := {pq : ℤ × ℤ | 1 ≤ pq.2 ∧ IsCoprime pq.1 pq.2 ∧
        |(pq.2 : ℝ) * x - (pq.1 : ℝ) - y| < θ pq.2.natAbs}
      refine (Set.infinite_of_not_bddAbove (s := (fun pq : ℤ × ℤ ↦ pq.1.natAbs + pq.2.natAbs) ''
        Sx) ?_).of_image
      rintro ⟨M, hM⟩
      obtain ⟨pq, ⟨hge, h1, hcop⟩, hlt⟩ := h (M + 1)
      have hmem : pq.1.natAbs + pq.2.natAbs ∈
          (fun pq : ℤ × ℤ ↦ pq.1.natAbs + pq.2.natAbs) '' Sx := ⟨pq, ⟨h1, hcop, hlt⟩, rfl⟩
      have := hM hmem
      omega
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun pq ↦ MeasurableSet.iUnion fun _ ↦
    (isOpen_lt (((continuous_const.mul continuous_id).sub continuous_const).sub
      continuous_const).abs continuous_const).measurableSet

end Definitions

/-! ### Coprime Interval Sieve and Totient Average Engine -/

section ArithmeticEngine

private lemma card_Ioc_dvd_int (a₀ b₀ : ℤ) (hab : a₀ ≤ b₀) {d : ℕ} (hd : 1 ≤ d) :
    |(((Finset.Ioc a₀ b₀).filter fun p : ℤ ↦ (d : ℤ) ∣ p).card : ℝ) -
      ((b₀ - a₀ : ℤ) : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let S := (Finset.Ioc a₀ b₀).filter fun p : ℤ ↦ (d : ℤ) ∣ p
  let lo : ℤ := a₀ / (d : ℤ); let hi : ℤ := b₀ / (d : ℤ)
  have hlo_le : lo ≤ hi := Int.ediv_le_ediv hdZ hab
  have hbij : S = (Finset.Ioc lo hi).image fun k : ℤ ↦ (d : ℤ) * k := by
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hpa, hpb⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · have h1 := Int.ediv_mul_le a₀ hdZ.ne'
        have hlt : (d : ℤ) * lo < (d : ℤ) * k := by linarith
        exact lt_of_mul_lt_mul_left hlt hdZ.le
      · rw [Int.le_ediv_iff_mul_le hdZ]; linarith
    · rintro ⟨k, ⟨hlo_k, hhi_k⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨k, rfl⟩⟩
      · have h1 : lo + 1 ≤ k := Int.add_one_le_iff.mpr hlo_k
        have h2 : a₀ < (lo + 1) * (d : ℤ) := Int.lt_ediv_add_one_mul_self a₀ hdZ
        nlinarith
      · have h1 := Int.ediv_mul_le b₀ hdZ.ne'
        nlinarith
  have hcard : S.card = (Finset.Ioc lo hi).card := by
    rw [hbij, Finset.card_image_of_injective _ fun _ _ h ↦ mul_left_cancel₀ hdZ.ne' h]
  rw [hcard, Int.card_Ioc]
  have hto : (((hi - lo).toNat : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hlo_le)
  rw [hto]
  have hbd : ∀ z : ℤ, (z : ℝ) / (d : ℝ) - 1 < ((z / (d : ℤ) : ℤ) : ℝ) ∧
      ((z / (d : ℤ) : ℤ) : ℝ) ≤ (z : ℝ) / (d : ℝ) := fun z ↦
    ⟨by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hdR]
        have h1 : (z : ℝ) < ((z / (d : ℤ) + 1 : ℤ) : ℝ) * (d : ℝ) := by
          exact_mod_cast Int.lt_ediv_add_one_mul_self z hdZ
        push_cast at h1; linarith,
      by rw [le_div_iff₀ hdR]; exact_mod_cast Int.ediv_mul_le z hdZ.ne'⟩
  have hlo_bd := hbd a₀; have hhi_bd := hbd b₀
  have hm_eq : ((b₀ - a₀ : ℤ) : ℝ) / (d : ℝ) = (b₀ : ℝ) / (d : ℝ) - (a₀ : ℝ) / (d : ℝ) := by
    push_cast; rw [sub_div]
  rw [hm_eq, abs_le]; constructor <;> linarith

private lemma sum_moebius_divisors_eq {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, ArithmeticFunction.moebius d = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f m) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
    Nat.sum_divisorsAntidiagonal (f := fun d e ↦ ArithmeticFunction.moebius d *
      ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) e))] at h
  rw [← h]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hq_ne : m / d ≠ 0 := by
    have hd_le : d ≤ m := Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)
    exact (Nat.div_pos hd_le (Nat.pos_of_mem_divisors hd)).ne'
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hq_ne]

private lemma totient_eq_sum_moebius_div (q : ℕ) :
    (Nat.totient q : ℝ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * ((q : ℝ) / (d : ℝ)) := by
  have hsum_nat : ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℤ) * ((q / d : ℕ) : ℤ) =
      (Nat.totient q : ℤ) := by
    let tot : ArithmeticFunction ℤ := ⟨fun n ↦ (Nat.totient n : ℤ), by simp⟩
    have hmul : ArithmeticFunction.moebius * (ArithmeticFunction.id : ArithmeticFunction ℤ) =
        tot := by
      have hmz : tot * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) =
          (ArithmeticFunction.id : ArithmeticFunction ℤ) := by
        ext n
        rw [ArithmeticFunction.mul_apply,
          Nat.sum_divisorsAntidiagonal (f := fun d e ↦ tot d *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) e))]
        simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply]
        by_cases hn : n = 0
        · subst hn; simp
        · trans ∑ d ∈ n.divisors, (Nat.totient d : ℤ)
          · refine Finset.sum_congr rfl fun d hd ↦ ?_
            have hne : n / d ≠ 0 := (Nat.div_pos
              (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors hd))
              (Nat.pos_of_mem_divisors hd)).ne'
            simp [tot, ArithmeticFunction.zeta_apply, hne]
          · exact_mod_cast Nat.sum_totient n
      calc ArithmeticFunction.moebius * (ArithmeticFunction.id : ArithmeticFunction ℤ)
          = ArithmeticFunction.moebius * (tot * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) :=
            by rw [hmz]
        _ = (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) * tot :=
            by ring
        _ = tot := by rw [ArithmeticFunction.moebius_mul_coe_zeta, one_mul]
    have h2 : (ArithmeticFunction.moebius * (ArithmeticFunction.id : ArithmeticFunction ℤ)) q =
        (Nat.totient q : ℤ) := by
      simpa [tot] using congrArg (fun f : ArithmeticFunction ℤ ↦ f q) hmul
    rw [← h2, ArithmeticFunction.mul_apply]
    simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply]
    exact (Nat.sum_divisorsAntidiagonal
      (f := fun d e ↦ (ArithmeticFunction.moebius d : ℤ) * (e : ℤ))).symm
  have hcast : (Nat.totient q : ℝ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * ((q / d : ℕ) : ℝ) := by
    have hc := congrArg (Int.cast : ℤ → ℝ) hsum_nat.symm
    push_cast at hc
    exact hc
  rw [hcast]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
  congr 1; rw [eq_div_iff hdR.ne']; exact_mod_cast Nat.div_mul_cancel hd_dvd

/-- **Möbius interval coprime count estimate**: for every positive integer $q \ge 1$ and integer
endpoints $a_0 \le b_0$, the number of integers $p \in (a_0, b_0]$ coprime to $q$ differs from
$(b_0 - a_0) \varphi(q) / q$ by at most the number of positive divisors $\tau(q)$ of $q$. -/
theorem abs_card_Ioc_coprime_sub_le {q : ℕ} (hq : 1 ≤ q) (a₀ b₀ : ℤ) (hab : a₀ ≤ b₀) :
    |(((Finset.Ioc a₀ b₀).filter fun p : ℤ ↦ IsCoprime p (q : ℤ)).card : ℝ) -
      ((b₀ - a₀ : ℤ) : ℝ) * (Nat.totient q : ℝ) / (q : ℝ)| ≤ (q.divisors.card : ℝ) := by
  let m : ℤ := b₀ - a₀
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hind : ∀ p : ℤ,
      (if IsCoprime p (q : ℤ) then (1 : ℝ) else 0) =
        ∑ d ∈ q.divisors, if (d : ℤ) ∣ p then (ArithmeticFunction.moebius d : ℝ) else 0 := by
    intro p
    have hcop_iff : IsCoprime p (q : ℤ) ↔ Nat.gcd p.natAbs q = 1 := by
      rw [Int.isCoprime_iff_gcd_eq_one]; rfl
    have hfilt : (q.divisors.filter fun d : ℕ ↦ (d : ℤ) ∣ p) =
        (Nat.gcd p.natAbs q).divisors := by
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Int.natCast_dvd]
      refine ⟨fun ⟨⟨hdq, _⟩, hdp⟩ ↦
        ⟨Nat.dvd_gcd hdp hdq, (Nat.gcd_pos_of_pos_right p.natAbs hq).ne'⟩,
        fun ⟨hdg, _⟩ ↦ ⟨⟨hdg.trans (Nat.gcd_dvd_right _ _), by omega⟩,
          hdg.trans (Nat.gcd_dvd_left _ _)⟩⟩
    rw [← Finset.sum_filter, hfilt, ← Int.cast_sum,
      sum_moebius_divisors_eq (Nat.gcd_pos_of_pos_right p.natAbs hq)]
    simp only [hcop_iff]
    split_ifs <;> simp
  have hcard_eq :
      (((Finset.Ioc a₀ b₀).filter fun p : ℤ ↦ IsCoprime p (q : ℤ)).card : ℝ) =
        ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
          (((Finset.Ioc a₀ b₀).filter fun p : ℤ ↦ (d : ℤ) ∣ p).card : ℝ) := by
    calc (((Finset.Ioc a₀ b₀).filter fun p : ℤ ↦ IsCoprime p (q : ℤ)).card : ℝ)
        = ∑ p ∈ Finset.Ioc a₀ b₀, if IsCoprime p (q : ℤ) then (1 : ℝ) else 0 := by
            rw [Finset.sum_boole]
      _ = ∑ p ∈ Finset.Ioc a₀ b₀, ∑ d ∈ q.divisors,
            if (d : ℤ) ∣ p then (ArithmeticFunction.moebius d : ℝ) else 0 :=
            Finset.sum_congr rfl fun p _ ↦ hind p
      _ = ∑ d ∈ q.divisors, ∑ p ∈ Finset.Ioc a₀ b₀,
            if (d : ℤ) ∣ p then (ArithmeticFunction.moebius d : ℝ) else 0 := Finset.sum_comm
      _ = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
            (((Finset.Ioc a₀ b₀).filter fun p : ℤ ↦ (d : ℤ) ∣ p).card : ℝ) :=
            Finset.sum_congr rfl fun _ _ ↦ by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain_eq : (m : ℝ) * (Nat.totient q : ℝ) / (q : ℝ) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * ((m : ℝ) / (d : ℝ)) := by
    rw [totient_eq_sum_moebius_div q, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
    field_simp [hqR.ne', hdR.ne']
  change |(((Finset.Ioc a₀ b₀).filter fun p : ℤ ↦ IsCoprime p (q : ℤ)).card : ℝ) -
    (m : ℝ) * (Nat.totient q : ℝ) / (q : ℝ)| ≤ (q.divisors.card : ℝ)
  rw [hcard_eq, hmain_eq, ← Finset.sum_sub_distrib]
  calc |∑ d ∈ q.divisors, _|
      ≤ ∑ d ∈ q.divisors, |(ArithmeticFunction.moebius d : ℝ) *
          ((((Finset.Ioc a₀ b₀).filter fun p : ℤ ↦ (d : ℤ) ∣ p).card : ℝ) -
            (m : ℝ) / (d : ℝ))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ by rw [mul_sub])
    _ ≤ ∑ _d ∈ q.divisors, (1 : ℝ) := Finset.sum_le_sum fun d hd ↦ by
        rw [abs_mul]
        have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]
        have hbd := card_Ioc_dvd_int a₀ b₀ hab (Nat.pos_of_mem_divisors hd)
        nlinarith [abs_nonneg (ArithmeticFunction.moebius d : ℝ),
          abs_nonneg ((((Finset.Ioc a₀ b₀).filter fun p : ℤ ↦ (d : ℤ) ∣ p).card : ℝ) -
            (m : ℝ) / (d : ℝ))]
    _ = (q.divisors.card : ℝ) := by simp

/-- **Elementary radical totient lower bound**: for every positive integer $q \ge 1$,
$\varphi(q) / q \ge 1 / (2 \sqrt{q})$. -/
theorem inv_two_sqrt_le_totient_div {q : ℕ} (hq : 1 ≤ q) :
    1 / (2 * Real.sqrt (q : ℝ)) ≤ (Nat.totient q : ℝ) / (q : ℝ) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hprod_eq : (Nat.totient q : ℝ) / (q : ℝ) =
      ∏ ℓ ∈ q.primeFactors, (1 - (1 : ℝ) / (ℓ : ℝ)) := by
    have hnat : (Nat.totient q : ℝ) * ∏ ℓ ∈ q.primeFactors, (ℓ : ℝ) =
        (q : ℝ) * ∏ ℓ ∈ q.primeFactors, ((ℓ - 1 : ℕ) : ℝ) := by
      have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors q)
      push_cast at hc
      exact hc
    have hden_ne : (∏ ℓ ∈ q.primeFactors, (ℓ : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ℓ hℓ ↦
        (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hℓ).pos).ne'
    have h1 : (Nat.totient q : ℝ) / (q : ℝ) =
        ∏ ℓ ∈ q.primeFactors, ((ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ) := by
      rw [Finset.prod_div_distrib, div_eq_div_iff hqR.ne' hden_ne]; linarith
    rw [h1]
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ1 : 1 ≤ ℓ := (Nat.prime_of_mem_primeFactors hℓ).one_le
    have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ1
    rw [Nat.cast_sub hℓ1, Nat.cast_one, sub_div, div_self hℓR.ne']
  rw [hprod_eq]
  have hq_ge : (∏ ℓ ∈ q.primeFactors, (ℓ : ℝ)) ≤ (q : ℝ) := by
    have hc : ((∏ ℓ ∈ q.primeFactors, ℓ : ℕ) : ℝ) ≤ (q : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))
    push_cast at hc
    exact hc
  have hsqrt_le : 1 / Real.sqrt (q : ℝ) ≤ ∏ ℓ ∈ q.primeFactors, (1 / Real.sqrt (ℓ : ℝ)) := by
    have h1 : ∏ ℓ ∈ q.primeFactors, (1 / Real.sqrt (ℓ : ℝ)) =
        1 / Real.sqrt (∏ ℓ ∈ q.primeFactors, (ℓ : ℝ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one,
        Real.sqrt_prod _ fun ℓ _ ↦ Nat.cast_nonneg ℓ]
    rw [h1]
    have hprod_pos : 0 < ∏ ℓ ∈ q.primeFactors, (ℓ : ℝ) :=
      Finset.prod_pos fun ℓ hℓ ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hℓ).pos
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hprod_pos) (Real.sqrt_le_sqrt hq_ge)
  have hodd_step : ∀ ℓ ∈ q.primeFactors.erase 2,
      1 / Real.sqrt (ℓ : ℝ) ≤ 1 - (1 : ℝ) / (ℓ : ℝ) := fun ℓ hℓ ↦ by
    have hℓp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hℓ)
    have hne2 : ℓ ≠ 2 := (Finset.mem_erase.mp hℓ).1
    have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast (show 3 ≤ ℓ by have := hℓp.two_le; omega)
    have hℓR : (0 : ℝ) < ℓ := by linarith
    have hsq : Real.sqrt (ℓ : ℝ) ≤ (ℓ : ℝ) - 1 :=
      (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
    rw [one_sub_div hℓR.ne', div_le_div_iff₀ (Real.sqrt_pos.mpr hℓR) hℓR]
    nlinarith [Real.mul_self_sqrt hℓR.le, Real.sqrt_nonneg (ℓ : ℝ)]
  by_cases h2 : 2 ∈ q.primeFactors
  · rw [← Finset.mul_prod_erase _ _ h2] at hsqrt_le ⊢
    have hprod_ge : ∏ ℓ ∈ q.primeFactors.erase 2, (1 / Real.sqrt (ℓ : ℝ)) ≤
        ∏ ℓ ∈ q.primeFactors.erase 2, (1 - (1 : ℝ) / (ℓ : ℝ)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hodd_step
    have h2fac : (1 / 2 : ℝ) * (1 / Real.sqrt (2 : ℝ)) ≤ 1 - (1 : ℝ) / ((2 : ℕ) : ℝ) := by
      have h1le : (1 : ℝ) ≤ Real.sqrt (2 : ℝ) := Real.one_le_sqrt.mpr (by norm_num)
      have hinv : 1 / Real.sqrt (2 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr h1le
      have hrhs : 1 - (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
      rw [hrhs]; linarith
    have hhalf_eq : 1 / (2 * Real.sqrt (q : ℝ)) = (1 / 2 : ℝ) * (1 / Real.sqrt (q : ℝ)) := by ring
    rw [hhalf_eq]
    calc (1 / 2 : ℝ) * (1 / Real.sqrt (q : ℝ))
        ≤ (1 / 2 : ℝ) * ((1 / Real.sqrt ((2 : ℕ) : ℝ)) *
            ∏ ℓ ∈ q.primeFactors.erase 2, (1 / Real.sqrt (ℓ : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      _ = ((1 / 2 : ℝ) * (1 / Real.sqrt (2 : ℝ))) *
            ∏ ℓ ∈ q.primeFactors.erase 2, (1 / Real.sqrt (ℓ : ℝ)) := by norm_num; ring
      _ ≤ (1 - (1 : ℝ) / ((2 : ℕ) : ℝ)) *
            ∏ ℓ ∈ q.primeFactors.erase 2, (1 - (1 : ℝ) / (ℓ : ℝ)) :=
          mul_le_mul h2fac hprod_ge (Finset.prod_nonneg fun _ _ ↦ by positivity) (by norm_num)
  · have hprod_ge : ∏ ℓ ∈ q.primeFactors, (1 / Real.sqrt (ℓ : ℝ)) ≤
        ∏ ℓ ∈ q.primeFactors, (1 - (1 : ℝ) / (ℓ : ℝ)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun ℓ hℓ ↦
        hodd_step ℓ (Finset.mem_erase.mpr ⟨fun h ↦ h2 (h ▸ hℓ), hℓ⟩)
    have h1 : 1 / (2 * Real.sqrt (q : ℝ)) ≤ 1 / Real.sqrt (q : ℝ) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr hqR) (by linarith [Real.sqrt_pos.mpr hqR])
    exact h1.trans (hsqrt_le.trans hprod_ge)

/-- **Uniform lower bound for coprime numerators in scaled intervals**: for every minimum length
$L > 0$, there exists $Q_0 \ge 1$ such that for every $q \ge Q_0$ and all $u, v \in \mathbb{R}$
with $v - u \ge L$, the interval $(\lfloor q u \rfloor, \lfloor q v \rfloor]$ contains at least
$(v - u) \varphi(q) / 2$ integers coprime to $q$. -/
theorem exists_coprime_interval_lower {L : ℝ} (hL : 0 < L) :
    ∃ Q₀ : ℕ, 1 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q → ∀ u v : ℝ, L ≤ v - u →
      (v - u) * (Nat.totient q : ℝ) / 2 ≤
        (((Finset.Ioc ⌊(q : ℝ) * u⌋ ⌊(q : ℝ) * v⌋).filter fun p : ℤ ↦
          IsCoprime p (q : ℤ)).card : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    TauCeti.exists_pos_card_divisors_le_rpow (ε := (1 / 8 : ℝ)) (by norm_num)
  have hlim : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  obtain ⟨Q₁, hQ₁⟩ := eventually_atTop.mp (hlim.eventually_gt_atTop (4 * (C + 2) / L))
  refine ⟨max Q₁ 16, by omega, fun q hq u v huv ↦ ?_⟩
  have hq1 : 1 ≤ q := le_trans (by omega : 1 ≤ max Q₁ 16) hq
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hq_pow : 4 * (C + 2) / L < (q : ℝ) ^ (1 / 4 : ℝ) := hQ₁ q (le_trans (le_max_left _ _) hq)
  let a₀ : ℤ := ⌊(q : ℝ) * u⌋; let b₀ : ℤ := ⌊(q : ℝ) * v⌋
  have hab : a₀ ≤ b₀ := Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith) hqR.le)
  have herr := abs_card_Ioc_coprime_sub_le hq1 a₀ b₀ hab
  have hm_lb : (q : ℝ) * (v - u) - 1 ≤ ((b₀ - a₀ : ℤ) : ℝ) := by
    push_cast; linarith [Int.floor_le ((q : ℝ) * u), Int.sub_one_lt_floor ((q : ℝ) * v)]
  have hφ_le_q : (Nat.totient q : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.totient_le q)
  have hmain_lb : (v - u) * (Nat.totient q : ℝ) - 1 ≤
      ((b₀ - a₀ : ℤ) : ℝ) * (Nat.totient q : ℝ) / (q : ℝ) := by
    have h1 : ((q : ℝ) * (v - u) - 1) * (Nat.totient q : ℝ) / (q : ℝ) ≤
        ((b₀ - a₀ : ℤ) : ℝ) * (Nat.totient q : ℝ) / (q : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm_lb (Nat.cast_nonneg _)) hqR.le
    have h2 : ((q : ℝ) * (v - u) - 1) * (Nat.totient q : ℝ) / (q : ℝ) =
        (v - u) * (Nat.totient q : ℝ) - (Nat.totient q : ℝ) / (q : ℝ) := by
      field_simp [hqR.ne']
    have h3 : (Nat.totient q : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hqR).mpr hφ_le_q
    linarith
  have hφ_lb : Real.sqrt (q : ℝ) / 2 ≤ (Nat.totient q : ℝ) := by
    have h1 := (le_div_iff₀ hqR).mp (inv_two_sqrt_le_totient_div hq1)
    have hsp : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hqR
    have hsq : 1 / (2 * Real.sqrt (q : ℝ)) * (q : ℝ) = Real.sqrt (q : ℝ) / 2 := by
      field_simp [hsp.ne']; linarith [Real.mul_self_sqrt hqR.le]
    linarith
  have hsmall : (q.divisors.card : ℝ) + 1 ≤ (v - u) * (Nat.totient q : ℝ) / 2 := by
    have hdiv_ub : (q.divisors.card : ℝ) ≤ C * (q : ℝ) ^ (1 / 8 : ℝ) := hC q
    have hq18_le : (q : ℝ) ^ (1 / 8 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq1) (by norm_num)
    have h1_le : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hq1) (by norm_num)
    have hC1 : (q.divisors.card : ℝ) + 1 ≤ (C + 2) * (q : ℝ) ^ (1 / 4 : ℝ) := by nlinarith
    have hCL : 4 * (C + 2) ≤ L * (q : ℝ) ^ (1 / 4 : ℝ) := by
      linarith [((div_lt_iff₀ hL).mp hq_pow).le]
    have hprod_rpow : (q : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (q : ℝ) := by
      rw [← Real.rpow_add hqR, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
        Real.sqrt_eq_rpow]
    have hCL2 : 4 * (C + 2) * (q : ℝ) ^ (1 / 4 : ℝ) ≤ L * Real.sqrt (q : ℝ) := by
      rw [← hprod_rpow]
      have := mul_le_mul_of_nonneg_right hCL (Real.rpow_nonneg hqR.le (1 / 4 : ℝ))
      linarith
    have hvu : L * Real.sqrt (q : ℝ) ≤ (v - u) * Real.sqrt (q : ℝ) :=
      mul_le_mul_of_nonneg_right huv (Real.sqrt_nonneg _)
    nlinarith
  linarith [(abs_le.mp herr).1]

private lemma sum_inv_sq_Icc_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((a : ℝ) - 1) := by
  have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty_of_lt hab, Finset.sum_empty]; positivity
  have htel : ∀ k ∈ Finset.Icc a b,
      (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := fun k hk ↦ by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (ha.trans (Finset.mem_Icc.mp hk).1)
    have hk0 : (0 : ℝ) < k := by linarith
    have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    rw [div_sub_div _ _ hk1.ne' hk0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum_tel : ∀ m, a ≤ m →
      ∑ k ∈ Finset.Icc a m, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
        1 / ((a : ℝ) - 1) - 1 / (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih,
        show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring]
      ring
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  linarith [(Finset.sum_le_sum htel).trans_eq (hsum_tel b (not_lt.mp hab)),
    show (0 : ℝ) ≤ 1 / (b : ℝ) by positivity]

private lemma card_Ioc_dvd_nat_le (u v d : ℕ) (hd : 1 ≤ d) :
    (((Finset.Ioc u v).filter fun q ↦ d ∣ q).card : ℝ) ≤ ((v - u : ℕ) : ℝ) / (d : ℝ) + 1 := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hbij : (Finset.Ioc u v).filter (fun q ↦ d ∣ q) =
      (Finset.Ioc (u / d) (v / d)).image (d * ·) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hu, hv⟩, ⟨k, rfl⟩⟩
      exact ⟨k, ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by linarith),
        (Nat.le_div_iff_mul_le hd).mpr (by linarith)⟩, rfl⟩
    · rintro ⟨k, ⟨hu, hv⟩, rfl⟩
      exact ⟨⟨((Nat.div_lt_iff_lt_mul hd).mp hu).trans_eq (mul_comm _ _),
        ((Nat.le_div_iff_mul_le hd).mp hv).trans_eq' (mul_comm _ _)⟩, ⟨k, rfl⟩⟩
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd h),
    Nat.card_Ioc]
  by_cases huv : v ≤ u
  · rw [Nat.sub_eq_zero_of_le (Nat.div_le_div_right huv), Nat.cast_zero]; positivity
  · have h1 : v / d * d ≤ v := Nat.div_mul_le_self v d
    have h2 : u < u / d * d + d := Nat.lt_div_mul_add hd
    have h3 : (v / d - u / d) * d ≤ (v - u) + d := by
      rw [Nat.sub_mul]; omega
    have hcast : ((v / d - u / d : ℕ) : ℝ) * (d : ℝ) ≤ ((v - u : ℕ) : ℝ) + (d : ℝ) := by
      exact_mod_cast h3
    have h4 : ((v / d - u / d : ℕ) : ℝ) ≤ (((v - u : ℕ) : ℝ) + (d : ℝ)) / (d : ℝ) :=
      (le_div_iff₀ hdR).mpr hcast
    rwa [add_div, div_self hdR.ne'] at h4

/-- **Dyadic totient shell lower bound**: for every scale $N \ge 20000$, the sum of Euler's
totient function over the dyadic shell $(N / 2, N]$ satisfies
$\sum_{q \in (N/2, N]} \varphi(q) \ge N^2 / 40$. -/
theorem sum_totient_Ioc_ge {N : ℕ} (hN : 20000 ≤ N) :
    (N : ℝ) ^ 2 / 40 ≤ ∑ q ∈ Finset.Ioc (N / 2) N, (Nat.totient q : ℝ) := by
  let u : ℕ := N / 2; let L : ℕ := N - u
  have hL_ge : 10000 ≤ L := by dsimp [L, u]; omega
  have hLR : (10000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  let M : ℕ := Nat.sqrt L
  have hM100 : 100 ≤ M := Nat.le_sqrt.mpr (by omega)
  have hM_sq : M * M ≤ L := Nat.sqrt_le L
  have hL_lt : L < (M + 1) * (M + 1) := Nat.lt_succ_sqrt L
  have hprod_ge : ∀ q ∈ Finset.Ioc u N,
      (1 / 2 : ℝ) * (1 - ∑ ℓ ∈ q.primeFactors.erase 2, (1 : ℝ) / (ℓ : ℝ)) ≤
        (Nat.totient q : ℝ) / (q : ℝ) := by
    intro q hq
    have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have htot_prod : (Nat.totient q : ℝ) / (q : ℝ) =
        ∏ ℓ ∈ q.primeFactors, (1 - (1 : ℝ) / (ℓ : ℝ)) := by
      have hnat : (Nat.totient q : ℝ) * ∏ ℓ ∈ q.primeFactors, (ℓ : ℝ) =
          (q : ℝ) * ∏ ℓ ∈ q.primeFactors, ((ℓ - 1 : ℕ) : ℝ) := by
        have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors q)
        push_cast at hc
        exact hc
      have hden_ne : (∏ ℓ ∈ q.primeFactors, (ℓ : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun ℓ hℓ ↦
          (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hℓ).pos).ne'
      have h1 : (Nat.totient q : ℝ) / (q : ℝ) =
          ∏ ℓ ∈ q.primeFactors, ((ℓ - 1 : ℕ) : ℝ) / (ℓ : ℝ) := by
        rw [Finset.prod_div_distrib, div_eq_div_iff hqR.ne' hden_ne]; linarith
      rw [h1]; refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hℓ1 : 1 ≤ ℓ := (Nat.prime_of_mem_primeFactors hℓ).one_le
      have hℓR : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ1
      rw [Nat.cast_sub hℓ1, Nat.cast_one, sub_div, div_self hℓR.ne']
    have honesub : ∀ s : Finset ℕ, (∀ ℓ ∈ s, 2 ≤ ℓ) →
        1 - ∑ ℓ ∈ s, (1 : ℝ) / (ℓ : ℝ) ≤ ∏ ℓ ∈ s, (1 - (1 : ℝ) / (ℓ : ℝ)) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.prod_insert hx]
        have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hs x (Finset.mem_insert_self x s)
        have hfx0 : 0 ≤ (1 : ℝ) / (x : ℝ) := by positivity
        have hfx1 : (1 : ℝ) / (x : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have hih := ih fun ℓ hℓ ↦ hs ℓ (Finset.mem_insert_of_mem hℓ)
        have hsnn : 0 ≤ ∑ ℓ ∈ s, (1 : ℝ) / (ℓ : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
        nlinarith
    have hodd_lb := honesub (q.primeFactors.erase 2) fun ℓ hℓ ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hℓ)).two_le
    rw [htot_prod]
    by_cases h2 : 2 ∈ q.primeFactors
    · rw [← Finset.mul_prod_erase _ _ h2]
      have h2eq : (1 - (1 : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
      rw [h2eq]; exact mul_le_mul_of_nonneg_left hodd_lb (by norm_num)
    · rw [Finset.erase_eq_of_notMem h2] at hodd_lb ⊢
      have hprod_nn : 0 ≤ ∏ ℓ ∈ q.primeFactors, (1 - (1 : ℝ) / (ℓ : ℝ)) :=
        Finset.prod_nonneg fun ℓ hℓ ↦ by
          have : (2 : ℝ) ≤ ℓ := by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).two_le
          rw [sub_nonneg, div_le_one (by linarith)]; linarith
      linarith
  have hsmall : ∑ q ∈ Finset.Ioc u N,
      ∑ ℓ ∈ (q.primeFactors.erase 2).filter (· ≤ M), (1 : ℝ) / (ℓ : ℝ) ≤
      (L : ℝ) / 2 + (L : ℝ) / 100 := by
    have hswap : ∑ q ∈ Finset.Ioc u N,
        ∑ ℓ ∈ (q.primeFactors.erase 2).filter (· ≤ M), (1 : ℝ) / (ℓ : ℝ) ≤
        ∑ ℓ ∈ Finset.Icc 3 M, (1 / (ℓ : ℝ)) * (((Finset.Ioc u N).filter (ℓ ∣ ·)).card : ℝ) := by
      calc ∑ q ∈ Finset.Ioc u N, ∑ ℓ ∈ (q.primeFactors.erase 2).filter (· ≤ M), (1 : ℝ) / (ℓ : ℝ)
          = ∑ q ∈ Finset.Ioc u N, ∑ ℓ ∈ Finset.Icc 3 M,
              if ℓ ∈ q.primeFactors then (1 : ℝ) / (ℓ : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext ℓ; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]
            exact ⟨fun ⟨⟨hne, hℓ⟩, hle⟩ ↦
              ⟨⟨by have := (Nat.prime_of_mem_primeFactors hℓ).two_le; omega, hle⟩, hℓ⟩,
              fun ⟨⟨h3, hle⟩, hℓ⟩ ↦ ⟨⟨by omega, hℓ⟩, hle⟩⟩
        _ = ∑ ℓ ∈ Finset.Icc 3 M, ∑ q ∈ Finset.Ioc u N,
              if ℓ ∈ q.primeFactors then (1 : ℝ) / (ℓ : ℝ) else 0 := Finset.sum_comm
        _ ≤ ∑ ℓ ∈ Finset.Icc 3 M, (1 / (ℓ : ℝ)) * (((Finset.Ioc u N).filter (ℓ ∣ ·)).card : ℝ) :=
            Finset.sum_le_sum fun ℓ _ ↦ by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm (1 / (ℓ : ℝ))]
              refine mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Finset.card_le_card fun q hq ↦ ?_)) (by positivity)
              simp only [Finset.mem_filter] at hq ⊢
              exact ⟨hq.1, Nat.dvd_of_mem_primeFactors hq.2⟩
    have hbd : ∑ ℓ ∈ Finset.Icc 3 M, (1 / (ℓ : ℝ)) * (((Finset.Ioc u N).filter (ℓ ∣ ·)).card : ℝ) ≤
        (L : ℝ) * (∑ ℓ ∈ Finset.Icc 3 M, (1 : ℝ) / ((ℓ : ℝ) ^ 2)) +
          ((Finset.Icc 3 M).card : ℝ) * (1 / 3) := by
      have hterm : ∀ ℓ ∈ Finset.Icc 3 M,
          (1 / (ℓ : ℝ)) * (((Finset.Ioc u N).filter (ℓ ∣ ·)).card : ℝ) ≤
            (L : ℝ) * (1 / ((ℓ : ℝ) ^ 2)) + 1 / 3 := fun ℓ hℓ ↦ by
        have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast (Finset.mem_Icc.mp hℓ).1
        have hℓR : (0 : ℝ) < ℓ := by linarith
        have hc := card_Ioc_dvd_nat_le u N ℓ (by have := (Finset.mem_Icc.mp hℓ).1; omega)
        have h13 : 1 / (ℓ : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
        calc (1 / (ℓ : ℝ)) * (((Finset.Ioc u N).filter (ℓ ∣ ·)).card : ℝ)
            ≤ (1 / (ℓ : ℝ)) * ((L : ℝ) / (ℓ : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hc (by positivity)
          _ = (L : ℝ) * (1 / ((ℓ : ℝ) ^ 2)) + 1 / (ℓ : ℝ) := by field_simp [hℓR.ne']
          _ ≤ (L : ℝ) * (1 / ((ℓ : ℝ) ^ 2)) + 1 / 3 := by linarith
      calc ∑ ℓ ∈ Finset.Icc 3 M, _
          ≤ ∑ ℓ ∈ Finset.Icc 3 M, ((L : ℝ) * (1 / ((ℓ : ℝ) ^ 2)) + 1 / 3) :=
            Finset.sum_le_sum hterm
        _ = (L : ℝ) * (∑ ℓ ∈ Finset.Icc 3 M, (1 : ℝ) / ((ℓ : ℝ) ^ 2)) +
              ((Finset.Icc 3 M).card : ℝ) * (1 / 3) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hsq3 := sum_inv_sq_Icc_le 3 M (by omega)
    have hcardM : ((Finset.Icc 3 M).card : ℝ) ≤ (M : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : M + 1 - 3 ≤ M)
    have hM_le : 100 * (M : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right M hM100).trans hM_sq
    have h1 := mul_le_mul_of_nonneg_left hsq3 (Nat.cast_nonneg L)
    linarith [hswap.trans hbd]
  have hlarge : ∑ q ∈ Finset.Ioc u N,
      ∑ ℓ ∈ (q.primeFactors.erase 2).filter (¬ · ≤ M), (1 : ℝ) / (ℓ : ℝ) ≤ (L : ℝ) / 50 := by
    have hq_bd : ∀ q ∈ Finset.Ioc u N,
        ∑ ℓ ∈ (q.primeFactors.erase 2).filter (¬ · ≤ M), (1 : ℝ) / (ℓ : ℝ) ≤ 1 / 50 := by
      intro q hq
      have hqI := Finset.mem_Ioc.mp hq
      have hq1 : 1 ≤ q := by omega
      let P := (q.primeFactors.erase 2).filter (¬ · ≤ M)
      have hP_card : P.card ≤ 2 := by
        by_contra hge
        have hprod_le : ∏ ℓ ∈ P, ℓ ≤ q :=
          Nat.le_of_dvd hq1 (((Finset.prod_dvd_prod_of_subset _ _ _
            ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)))).trans
            (Nat.prod_primeFactors_dvd q))
        have hprod_ge : (M + 1) ^ P.card ≤ ∏ ℓ ∈ P, ℓ := by
          calc (M + 1) ^ P.card = ∏ _ℓ ∈ P, (M + 1) := by rw [Finset.prod_const]
            _ ≤ ∏ ℓ ∈ P, ℓ := Finset.prod_le_prod fun ℓ hℓ ↦ by
                have := (Finset.mem_filter.mp hℓ).2; omega
        have hcube : (M + 1) ^ 3 ≤ (M + 1) ^ P.card :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hN_le2L : N ≤ 2 * L := by dsimp [L, u]; omega
        have hcube_gt : 2 * L < (M + 1) ^ 3 := by
          have : (M + 1) ^ 3 = (M + 1) * ((M + 1) * (M + 1)) := by ring
          nlinarith
        omega
      calc ∑ ℓ ∈ P, (1 : ℝ) / (ℓ : ℝ)
          ≤ ∑ _ℓ ∈ P, (1 : ℝ) / 100 := Finset.sum_le_sum fun ℓ hℓ ↦ by
              have hgt : 100 ≤ ℓ := by have := (Finset.mem_filter.mp hℓ).2; omega
              exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hgt)
        _ = (P.card : ℝ) * (1 / 100) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (1 / 100) := mul_le_mul_of_nonneg_right (by exact_mod_cast hP_card) (by norm_num)
        _ = 1 / 50 := by norm_num
    calc ∑ q ∈ Finset.Ioc u N, _
        ≤ ∑ _q ∈ Finset.Ioc u N, (1 / 50 : ℝ) := Finset.sum_le_sum hq_bd
      _ = (L : ℝ) * (1 / 50) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
      _ = (L : ℝ) / 50 := by ring
  have hsum_div : (L : ℝ) / 5 ≤ ∑ q ∈ Finset.Ioc u N, (Nat.totient q : ℝ) / (q : ℝ) := by
    have hsplit : ∀ q ∈ Finset.Ioc u N,
        ∑ ℓ ∈ q.primeFactors.erase 2, (1 : ℝ) / (ℓ : ℝ) =
          (∑ ℓ ∈ (q.primeFactors.erase 2).filter (· ≤ M), (1 : ℝ) / (ℓ : ℝ)) +
            (∑ ℓ ∈ (q.primeFactors.erase 2).filter (¬ · ≤ M), (1 : ℝ) / (ℓ : ℝ)) := fun _ _ ↦
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hsum := Finset.sum_le_sum hprod_ge
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.card_Ioc, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib] at hsum
    linarith
  have hterm_mul : ∀ q ∈ Finset.Ioc u N,
      (u : ℝ) * ((Nat.totient q : ℝ) / (q : ℝ)) ≤ (Nat.totient q : ℝ) := fun q hq ↦ by
    have hqI := Finset.mem_Ioc.mp hq
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    rw [mul_div_assoc', div_le_iff₀ hqR, mul_comm (Nat.totient q : ℝ) (q : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqI.1.le) (Nat.cast_nonneg _)
  have hsum_q : (u : ℝ) * ((L : ℝ) / 5) ≤ ∑ q ∈ Finset.Ioc u N, (Nat.totient q : ℝ) :=
    (mul_le_mul_of_nonneg_left hsum_div (Nat.cast_nonneg u)).trans
      ((Finset.mul_sum _ _ _).le.trans (Finset.sum_le_sum hterm_mul))
  have hu_lb : (N : ℝ) * (2 / 5 : ℝ) ≤ (u : ℝ) := by
    have : (2 : ℝ) * (N : ℝ) ≤ 5 * (u : ℝ) := by
      exact_mod_cast (show 2 * N ≤ 5 * u by dsimp [u]; omega)
    linarith
  have hL_lb : (N : ℝ) / 2 ≤ (L : ℝ) := by
    have : (N : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (show N ≤ 2 * L by dsimp [L, u]; omega)
    linarith
  have hprod : (N : ℝ) ^ 2 / 40 ≤ (u : ℝ) * ((L : ℝ) / 5) := by
    nlinarith [mul_le_mul hu_lb (div_le_div_of_nonneg_right hL_lb (by norm_num : (0 : ℝ) ≤ 5))
      (by positivity) (Nat.cast_nonneg u)]
  exact hprod.trans hsum_q

end ArithmeticEngine

/-! ### Shifted Coprime Interval Overlap and Diophantine Separation Bounds -/

section ShiftedIntervalOverlap

private lemma sum_inv_Icc_le_two_sqrt (N : ℕ) :
    ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hsqrt_step : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) := by
      have hsq_pos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) := by positivity
      have hdiff : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
        have h1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        push_cast at h1 ⊢; nlinarith
      have hsub_eq : Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) =
          1 / (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) := by
        rw [eq_div_iff hsq_pos.ne']; exact hdiff
      have hle_sum : Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) ≤
          2 * ((n + 1 : ℕ) : ℝ) := by
        have h1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          nlinarith [Real.sq_sqrt (Nat.cast_nonneg (n + 1)), Real.sqrt_nonneg ((n + 1 : ℕ) : ℝ)]
        have h2 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
        linarith
      have hinv := one_div_le_one_div_of_le hsq_pos hle_sum
      have h2eq : 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) =
          2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) := by ring
      rw [h2eq, hsub_eq]
      have hmul := mul_le_mul_of_nonneg_left hinv zero_le_two
      calc (1 : ℝ) / ((n + 1 : ℕ) : ℝ) = 2 * (1 / (2 * ((n + 1 : ℕ) : ℝ))) := by
            field_simp [hn1_pos.ne']
        _ ≤ 2 * (1 / (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ))) := hmul
    linarith

/-- **Coprime Dirichlet rational approximation**: for every real number $x \in \mathbb{R}$ and
integer cutoff $Q \ge 1$, there exist $a \in \mathbb{Z}$ and $b \in \mathbb{N}$ with
$1 \le b \le Q$, $\gcd(a, b) = 1$, and $|x - a / b| < 1 / (b Q)$. -/
theorem exists_coprime_dirichlet_approx (x : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (a : ℤ) (b : ℕ), 1 ≤ b ∧ b ≤ Q ∧ IsCoprime a (b : ℤ) ∧
      |x - (a : ℝ) / (b : ℝ)| < 1 / ((b : ℝ) * (Q : ℝ)) := by
  obtain ⟨k, hk_pos, hk_le, hk_approx⟩ := Real.exists_nat_abs_mul_sub_round_le x hQ
  let m : ℤ := round ((k : ℝ) * x)
  let g : ℕ := Int.gcd m (k : ℤ)
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right m.natAbs hk_pos
  have hg_dvd_m : (g : ℤ) ∣ m := Int.gcd_dvd_left m (k : ℤ)
  have hg_dvd_k : g ∣ k := by simpa [g, Int.gcd] using Nat.gcd_dvd_right m.natAbs k
  let a : ℤ := m / (g : ℤ)
  let b : ℕ := k / g
  have hb_mul : g * b = k := Nat.mul_div_cancel' hg_dvd_k
  have ha_mul : (g : ℤ) * a = m := Int.mul_ediv_cancel' hg_dvd_m
  have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hb_mul; omega
  have hb_le : b ≤ Q := (Nat.div_le_self k g).trans hk_le
  have hcop_nat : Nat.Coprime a.natAbs b := by
    have hnat_eq : a.natAbs = m.natAbs / g := by
      have h1 : (g : ℤ).natAbs * a.natAbs = m.natAbs := by
        rw [← Int.natAbs_mul, ha_mul]
      simp only [Int.natAbs_natCast] at h1
      have hgd : g ∣ m.natAbs := by simpa [g, Int.gcd] using Nat.gcd_dvd_left m.natAbs k
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g)
        (by rw [h1, Nat.mul_div_cancel' hgd])
    rw [hnat_eq]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop : IsCoprime a (b : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using hcop_nat
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
  have hQR : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hfrac_eq : (a : ℝ) / (b : ℝ) = (m : ℝ) / (k : ℝ) := by
    have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
    have h1 : (g : ℝ) * (a : ℝ) = (m : ℝ) := by exact_mod_cast ha_mul
    have h2 : (g : ℝ) * (b : ℝ) = (k : ℝ) := by exact_mod_cast hb_mul
    rw [div_eq_div_iff hbR.ne' hkR.ne']
    exact mul_left_cancel₀ hgR.ne' (by linear_combination (k : ℝ) * h1 - (m : ℝ) * h2)
  refine ⟨a, b, hb_pos, hb_le, hcop, ?_⟩
  rw [hfrac_eq]
  have h1 : |x - (m : ℝ) / (k : ℝ)| = |(k : ℝ) * x - (m : ℝ)| / (k : ℝ) := by
    rw [show (k : ℝ) * x - (m : ℝ) = (k : ℝ) * (x - (m : ℝ) / (k : ℝ)) by
      field_simp [hkR.ne'], abs_mul, abs_of_pos hkR, mul_div_cancel_left₀ _ hkR.ne']
  rw [h1]
  have hlt1 : 1 / ((Q : ℝ) + 1) < 1 / (Q : ℝ) :=
    one_div_lt_one_div_of_lt hQR (by linarith)
  have hlt2 : |(k : ℝ) * x - (m : ℝ)| < 1 / (Q : ℝ) := hk_approx.trans_lt hlt1
  have hdiv_lt : |(k : ℝ) * x - (m : ℝ)| / (k : ℝ) < (1 / (Q : ℝ)) / (k : ℝ) :=
    div_lt_div_of_pos_right hlt2 hkR
  have hbk : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.div_le_self k g
  calc |(k : ℝ) * x - (m : ℝ)| / (k : ℝ) < (1 / (Q : ℝ)) / (k : ℝ) := hdiv_lt
    _ = 1 / ((k : ℝ) * (Q : ℝ)) := by rw [div_div, mul_comm]
    _ ≤ 1 / ((b : ℝ) * (Q : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hbk hQR.le)

/-- **Linear-congruence window cardinality bound**: for coprime integers $a \in \mathbb{Z}$ and
$b \ge 1$, any finite subset $S \subseteq [-N, N] \cap \mathbb{Z}$ whose elements satisfy
$|u a - v b| \le K$ for some $v \in \mathbb{Z}$ has cardinality at most
$(\lfloor (2 N + 1) / b \rfloor + 1)(2 K + 1)$. -/
theorem card_Icc_abs_mul_sub_mul_le {a : ℤ} {b N K : ℕ} (hb : 1 ≤ b)
    (hab : IsCoprime a (b : ℤ)) (S : Finset ℤ)
    (hS : ∀ u ∈ S, u ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
      ∃ v : ℤ, |u * a - v * (b : ℤ)| ≤ (K : ℤ)) :
    S.card ≤ ((2 * N + 1) / b + 1) * (2 * K + 1) := by
  classical
  let M : ℕ := (2 * N + 1) / b + 1
  let T : Finset (ℕ × ℤ) := Finset.range M ×ˢ Finset.Icc (-(K : ℤ)) (K : ℤ)
  let f : ℤ → ℕ × ℤ := fun u ↦
    if hu : u ∈ S then
      ((u + (N : ℤ)).toNat / b, u * a - (hS u hu).2.choose * (b : ℤ))
    else (0, 0)
  have hf_maps : Set.MapsTo f (S : Set ℤ) (T : Set (ℕ × ℤ)) := by
    intro u hu
    have hu' : u ∈ S := Finset.mem_coe.mp hu
    have huI := Finset.mem_Icc.mp (hS u hu').1
    have hv := (hS u hu').2.choose_spec
    simp only [Finset.mem_coe, T, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, f, hu',
      ↓reduceDIte]
    refine ⟨?_, abs_le.mp hv⟩
    have hlt_le : (u + (N : ℤ)).toNat < 2 * N + 1 := by omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt_le.le)
  have hf_inj : Set.InjOn f (S : Set ℤ) := by
    intro u₁ h₁ u₂ h₂ heq
    have h₁' : u₁ ∈ S := Finset.mem_coe.mp h₁
    have h₂' : u₂ ∈ S := Finset.mem_coe.mp h₂
    have hu₁ := Finset.mem_Icc.mp (hS u₁ h₁').1
    have hu₂ := Finset.mem_Icc.mp (hS u₂ h₂').1
    simp only [f, h₁', h₂', ↓reduceDIte, Prod.mk.injEq] at heq
    obtain ⟨hq_eq, hr_eq⟩ := heq
    let v₁ := (hS u₁ h₁').2.choose
    let v₂ := (hS u₂ h₂').2.choose
    have hdvd1 : (b : ℤ) ∣ (u₁ - u₂) * a := ⟨v₁ - v₂, by linear_combination hr_eq⟩
    have hdvd2 : (b : ℤ) ∣ (u₁ - u₂) := hab.symm.dvd_of_dvd_mul_right hdvd1
    obtain ⟨t, ht⟩ := hdvd2
    have hdiff_lt : |u₁ - u₂| < (b : ℤ) := by
      let n₁ : ℕ := (u₁ + (N : ℤ)).toNat
      let n₂ : ℕ := (u₂ + (N : ℤ)).toNat
      have hn₁ : (n₁ : ℤ) = u₁ + (N : ℤ) := Int.toNat_of_nonneg (by omega)
      have hn₂ : (n₂ : ℤ) = u₂ + (N : ℤ) := Int.toNat_of_nonneg (by omega)
      have hdiv : n₁ / b = n₂ / b := hq_eq
      have hm1 : (b : ℤ) * ((n₁ / b : ℕ) : ℤ) + ((n₁ % b : ℕ) : ℤ) = (n₁ : ℤ) := by
        exact_mod_cast Nat.div_add_mod n₁ b
      have hm2 : (b : ℤ) * ((n₂ / b : ℕ) : ℤ) + ((n₂ % b : ℕ) : ℤ) = (n₂ : ℤ) := by
        exact_mod_cast Nat.div_add_mod n₂ b
      have hr1 : ((n₁ % b : ℕ) : ℤ) < (b : ℤ) := by exact_mod_cast Nat.mod_lt n₁ hb
      have hr2 : ((n₂ % b : ℕ) : ℤ) < (b : ℤ) := by exact_mod_cast Nat.mod_lt n₂ hb
      rw [hdiv] at hm1
      rw [abs_lt]; omega
    have ht0 : t = 0 := by
      rw [ht, abs_mul, abs_of_pos (by exact_mod_cast hb : (0 : ℤ) < b)] at hdiff_lt
      have hb1Z : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
      exact Int.abs_lt_one_iff.mp (by nlinarith)
    rw [ht0, mul_zero] at ht; omega
  have hle := Finset.card_le_card_of_injOn f hf_maps hf_inj
  simp only [T, Finset.card_product, Finset.card_range, Int.card_Icc] at hle
  have hK : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
  rwa [hK] at hle

/-- **Major-arc count for shifted dyadic coprime pairs**: for $N \ge 20000$ and $\alpha < \beta$
with $1 / N < (\beta - \alpha) / 4$, the number of dyadic coprime pairs $(q, p)$ with
$q \in (N/2, N]$ whose shifted centre $(p + y) / q$ lies inside the interior margin
$(\alpha + (\beta - \alpha)/4, \beta - (\beta - \alpha)/4]$ and within $1 / (4 b N)$ of some
reduced fraction $a / b$ of small denominator $1 \le b \le N / 10000$ is at most
$(N^2 / 10000)(\beta - \alpha) + 2 N \sqrt{N}$. -/
theorem card_bad_inhom_pairs_le {y α β : ℝ} {N : ℕ} (hN : 20000 ≤ N)
    (hαβ : α < β) (hN_margin : 1 / (N : ℝ) < (β - α) / 4)
    (BadPairs : Finset (ℕ × ℤ))
    (hBad : ∀ qp ∈ BadPairs,
      qp.1 ∈ Finset.Ioc (N / 2) N ∧
      qp.2 ∈ Finset.Ioc ⌊(qp.1 : ℝ) * (α + (β - α) / 4) - y⌋
        ⌊(qp.1 : ℝ) * (β - (β - α) / 4) - y⌋ ∧
      IsCoprime qp.2 (qp.1 : ℤ) ∧
      ∃ b ∈ Finset.Icc 1 (N / 10000), ∃ a : ℤ, IsCoprime a (b : ℤ) ∧
        |((qp.2 : ℝ) + y) / (qp.1 : ℝ) - (a : ℝ) / (b : ℝ)| < 1 / (4 * (b : ℝ) * (N : ℝ))) :
    (BadPairs.card : ℝ) ≤
      ((N : ℝ) ^ 2 / 10000) * (β - α) + 2 * (N : ℝ) * Real.sqrt (N : ℝ) := by
  classical
  let margin : ℝ := (β - α) / 4
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let B_set : Finset ℕ := Finset.Icc 1 (N / 10000)
  let A_of (b : ℕ) : Finset ℤ :=
    (Finset.Ioc ⌊(b : ℝ) * α⌋ ⌊(b : ℝ) * β⌋).filter fun a : ℤ ↦ IsCoprime a (b : ℤ)
  let Hit (b : ℕ) (a : ℤ) : Finset (ℕ × ℤ) :=
    BadPairs.filter fun qp ↦
      |((qp.2 : ℝ) + y) / (qp.1 : ℝ) - (a : ℝ) / (b : ℝ)| < 1 / (4 * (b : ℝ) * (N : ℝ))
  have hBad_sub : BadPairs ⊆ B_set.biUnion fun b ↦ (A_of b).biUnion fun a ↦ Hit b a := by
    intro qp hqp
    obtain ⟨hq_f, hp_I, _, b, hb, a, hab, hdist⟩ := hBad qp hqp
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
    have hqI := Finset.mem_Ioc.mp hq_f
    have hqR : (0 : ℝ) < qp.1 := Nat.cast_pos.mpr (by omega)
    have hpI := Finset.mem_Ioc.mp hp_I
    have hc_lo : α + margin < ((qp.2 : ℝ) + y) / (qp.1 : ℝ) := by
      rw [lt_div_iff₀ hqR]
      have h1 : ((⌊(qp.1 : ℝ) * (α + margin) - y⌋ : ℤ) : ℝ) + 1 ≤ (qp.2 : ℝ) := by
        exact_mod_cast Int.add_one_le_iff.mpr hpI.1
      linarith [Int.lt_floor_add_one ((qp.1 : ℝ) * (α + margin) - y)]
    have hc_hi : ((qp.2 : ℝ) + y) / (qp.1 : ℝ) ≤ β - margin := by
      rw [div_le_iff₀ hqR]
      have h1 : (qp.2 : ℝ) ≤ (⌊(qp.1 : ℝ) * (β - margin) - y⌋ : ℝ) := Int.cast_le.mpr hpI.2
      linarith [Int.floor_le ((qp.1 : ℝ) * (β - margin) - y)]
    have h4bN : 1 / (4 * (b : ℝ) * (N : ℝ)) < margin := by
      have hb1R : (1 : ℝ) ≤ b := by exact_mod_cast hb1
      have h1 : 1 / (4 * (b : ℝ) * (N : ℝ)) ≤ 1 / (N : ℝ) :=
        one_div_le_one_div_of_le hNR (by nlinarith)
      exact h1.trans_lt hN_margin
    have ha_lo : α < (a : ℝ) / (b : ℝ) := by linarith [(abs_lt.mp hdist).2]
    have ha_hi : (a : ℝ) / (b : ℝ) < β := by linarith [(abs_lt.mp hdist).1]
    have ha_mem : a ∈ A_of b := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨Int.floor_lt.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hbR).mp ha_lo),
        Int.le_floor.mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hbR).mp ha_hi).le)⟩, hab⟩
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_biUnion.mpr
      ⟨a, ha_mem, Finset.mem_filter.mpr ⟨hqp, hdist⟩⟩⟩
  have hHit_card : ∀ b ∈ B_set, ∀ a ∈ A_of b, ((Hit b a).card : ℝ) ≤ (N : ℝ) / (b : ℝ) := by
    intro b hb a ha
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hb_le : b ≤ N / 10000 := (Finset.mem_Icc.mp hb).2
    have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
    have hab : IsCoprime a (b : ℤ) := (Finset.mem_filter.mp ha).2
    by_cases hemp : (Hit b a).Nonempty
    · obtain ⟨qp₀, hqp₀⟩ := hemp
      have hmem_eq : ∀ qp ∈ Hit b a,
          (b : ℤ) * qp.2 - a * (qp.1 : ℤ) = (b : ℤ) * qp₀.2 - a * (qp₀.1 : ℤ) := by
        intro qp hqp
        have hlt_aux : ∀ x ∈ Hit b a,
            |((b : ℤ) * x.2 - a * (x.1 : ℤ) : ℝ) + (b : ℝ) * y| < 1 / 4 := fun x hx ↦ by
          obtain ⟨hx_bad, hdist⟩ := Finset.mem_filter.mp hx
          have hqI := Finset.mem_Ioc.mp (hBad x hx_bad).1
          have hqR : (0 : ℝ) < x.1 := Nat.cast_pos.mpr (by omega)
          have hq_leN : (x.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hqI.2
          have hid : ((b : ℤ) * x.2 - a * (x.1 : ℤ) : ℝ) + (b : ℝ) * y =
              (b : ℝ) * (x.1 : ℝ) * (((x.2 : ℝ) + y) / (x.1 : ℝ) - (a : ℝ) / (b : ℝ)) := by
            push_cast; field_simp [hbR.ne', hqR.ne']; ring
          rw [hid, abs_mul, abs_of_pos (by positivity)]
          calc (b : ℝ) * (x.1 : ℝ) * |((x.2 : ℝ) + y) / (x.1 : ℝ) - (a : ℝ) / (b : ℝ)|
              < (b : ℝ) * (x.1 : ℝ) * (1 / (4 * (b : ℝ) * (N : ℝ))) :=
                mul_lt_mul_of_pos_left hdist (by positivity)
            _ = (x.1 : ℝ) / (4 * (N : ℝ)) := by field_simp [hbR.ne', hNR.ne']
            _ ≤ (N : ℝ) / (4 * (N : ℝ)) := div_le_div_of_nonneg_right hq_leN (by positivity)
            _ = 1 / 4 := by field_simp [hNR.ne']
        have h1 := hlt_aux qp hqp
        have h2 := hlt_aux qp₀ hqp₀
        have hdiff : |(((b : ℤ) * qp.2 - a * (qp.1 : ℤ)) -
            ((b : ℤ) * qp₀.2 - a * (qp₀.1 : ℤ)) : ℝ)| < 1 := by
          have htri := abs_sub (((b : ℤ) * qp.2 - a * (qp.1 : ℤ) : ℝ) + (b : ℝ) * y)
            (((b : ℤ) * qp₀.2 - a * (qp₀.1 : ℤ) : ℝ) + (b : ℝ) * y)
          have heq : (((b : ℤ) * qp.2 - a * (qp.1 : ℤ) : ℝ) + (b : ℝ) * y) -
              (((b : ℤ) * qp₀.2 - a * (qp₀.1 : ℤ) : ℝ) + (b : ℝ) * y) =
              (((b : ℤ) * qp.2 - a * (qp.1 : ℤ)) - ((b : ℤ) * qp₀.2 - a * (qp₀.1 : ℤ)) : ℝ) := by
            ring
          rw [heq] at htri; linarith
        have hdiffZ : |((b : ℤ) * qp.2 - a * (qp.1 : ℤ)) -
            ((b : ℤ) * qp₀.2 - a * (qp₀.1 : ℤ))| < 1 := by exact_mod_cast hdiff
        exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hdiffZ)
      let g : ℕ × ℤ → ℕ := fun qp ↦ (qp.1 - N / 2) / b
      have hg_maps : Set.MapsTo g (Hit b a : Set (ℕ × ℤ))
          ((Finset.range ((N - N / 2) / b + 1) : Finset ℕ) : Set ℕ) := by
        intro qp hqp
        have hqI := Finset.mem_Ioc.mp (hBad qp (Finset.mem_filter.mp (Finset.mem_coe.mp hqp)).1).1
        simp only [Finset.mem_coe, Finset.mem_range, g]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      have hg_inj : Set.InjOn g (Hit b a : Set (ℕ × ℤ)) := by
        intro x hx z hz heq
        have hx' : x ∈ Hit b a := Finset.mem_coe.mp hx
        have hz' : z ∈ Hit b a := Finset.mem_coe.mp hz
        have heq1 := (hmem_eq x hx').trans (hmem_eq z hz').symm
        have hdvd1 : (b : ℤ) ∣ a * ((x.1 : ℤ) - (z.1 : ℤ)) :=
          ⟨x.2 - z.2, by linear_combination -heq1⟩
        have hdvd2 : (b : ℤ) ∣ (x.1 : ℤ) - (z.1 : ℤ) := hab.symm.dvd_of_dvd_mul_left hdvd1
        have hx_gt : N / 2 < x.1 :=
          (Finset.mem_Ioc.mp (hBad x (Finset.mem_filter.mp hx').1).1).1
        have hz_gt : N / 2 < z.1 :=
          (Finset.mem_Ioc.mp (hBad z (Finset.mem_filter.mp hz').1).1).1
        have hsub_lt : |(x.1 : ℤ) - (z.1 : ℤ)| < (b : ℤ) := by
          let n₁ : ℕ := x.1 - N / 2
          let n₂ : ℕ := z.1 - N / 2
          have hn₁ : (n₁ : ℤ) = (x.1 : ℤ) - ((N / 2 : ℕ) : ℤ) := by omega
          have hn₂ : (n₂ : ℤ) = (z.1 : ℤ) - ((N / 2 : ℕ) : ℤ) := by omega
          have hdiv : n₁ / b = n₂ / b := heq
          have hm1 : (b : ℤ) * ((n₁ / b : ℕ) : ℤ) + ((n₁ % b : ℕ) : ℤ) = (n₁ : ℤ) := by
            exact_mod_cast Nat.div_add_mod n₁ b
          have hm2 : (b : ℤ) * ((n₂ / b : ℕ) : ℤ) + ((n₂ % b : ℕ) : ℤ) = (n₂ : ℤ) := by
            exact_mod_cast Nat.div_add_mod n₂ b
          have hr1 : ((n₁ % b : ℕ) : ℤ) < (b : ℤ) := by exact_mod_cast Nat.mod_lt n₁ hb1
          have hr2 : ((n₂ % b : ℕ) : ℤ) < (b : ℤ) := by exact_mod_cast Nat.mod_lt n₂ hb1
          rw [hdiv] at hm1
          rw [abs_lt]; omega
        obtain ⟨t, ht⟩ := hdvd2
        have ht0 : t = 0 := by
          rw [ht, abs_mul, abs_of_pos (by exact_mod_cast hb1 : (0 : ℤ) < b)] at hsub_lt
          have hb1Z : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb1
          exact Int.abs_lt_one_iff.mp (by nlinarith)
        have h1eq : x.1 = z.1 := by rw [ht0, mul_zero] at ht; omega
        have h2eq : x.2 = z.2 := by
          have hb0 : (b : ℤ) ≠ 0 := by omega
          have hmul : (b : ℤ) * (x.2 - z.2) = 0 := by rw [h1eq] at heq1; linear_combination heq1
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb0)
        exact Prod.ext h1eq h2eq
      have hcard_le := Finset.card_le_card_of_injOn g hg_maps hg_inj
      rw [Finset.card_range] at hcard_le
      have hdiv_le : ((N - N / 2) / b + 1) * b ≤ N := by
        rw [add_mul, one_mul]
        have h1 : (N - N / 2) / b * b ≤ N - N / 2 := Nat.div_mul_le_self _ _
        have h2 : b ≤ N / 2 := by omega
        omega
      rw [le_div_iff₀ hbR]
      exact_mod_cast (Nat.mul_le_mul_right b hcard_le).trans hdiv_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  have hA_card : ∀ b ∈ B_set, ((A_of b).card : ℝ) ≤ (b : ℝ) * (β - α) + 1 := by
    intro b _
    have hsub : (A_of b).card ≤ (Finset.Ioc ⌊(b : ℝ) * α⌋ ⌊(b : ℝ) * β⌋).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Int.card_Ioc] at hsub
    have hle : ⌊(b : ℝ) * α⌋ ≤ ⌊(b : ℝ) * β⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_left hαβ.le (Nat.cast_nonneg b))
    have hto : (((⌊(b : ℝ) * β⌋ - ⌊(b : ℝ) * α⌋).toNat : ℕ) : ℝ) =
        (⌊(b : ℝ) * β⌋ : ℝ) - (⌊(b : ℝ) * α⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hle)
    have hcast : ((A_of b).card : ℝ) ≤ (⌊(b : ℝ) * β⌋ : ℝ) - (⌊(b : ℝ) * α⌋ : ℝ) :=
      (Nat.cast_le.mpr hsub).trans_eq hto
    linarith [Int.floor_le ((b : ℝ) * β), Int.sub_one_lt_floor ((b : ℝ) * α)]
  have hcard_sum : (BadPairs.card : ℝ) ≤
      ∑ b ∈ B_set, ∑ a ∈ A_of b, ((Hit b a).card : ℝ) := by
    have h1 := Finset.card_le_card hBad_sub
    have h2 : (B_set.biUnion fun b ↦ (A_of b).biUnion fun a ↦ Hit b a).card ≤
        ∑ b ∈ B_set, ((A_of b).biUnion fun a ↦ Hit b a).card := Finset.card_biUnion_le
    have h3 : ∑ b ∈ B_set, ((A_of b).biUnion fun a ↦ Hit b a).card ≤
        ∑ b ∈ B_set, ∑ a ∈ A_of b, (Hit b a).card :=
      Finset.sum_le_sum fun b _ ↦ Finset.card_biUnion_le
    exact_mod_cast (h1.trans (h2.trans h3))
  have hB_sub : B_set ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (Nat.div_le_self N 10000)
  have hB_card : (B_set.card : ℝ) ≤ (N : ℝ) / 10000 := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hnat : (N / 10000) * 10000 ≤ N := Nat.div_mul_le_self N 10000
    have hr : ((N / 10000 : ℕ) : ℝ) * 10000 ≤ (N : ℝ) := by exact_mod_cast hnat
    linarith
  calc (BadPairs.card : ℝ)
      ≤ ∑ b ∈ B_set, ∑ a ∈ A_of b, ((Hit b a).card : ℝ) := hcard_sum
    _ ≤ ∑ b ∈ B_set, ∑ _a ∈ A_of b, ((N : ℝ) / (b : ℝ)) :=
        Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun a ha ↦ hHit_card b hb a ha
    _ = ∑ b ∈ B_set, ((A_of b).card : ℝ) * ((N : ℝ) / (b : ℝ)) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ b ∈ B_set, ((b : ℝ) * (β - α) + 1) * ((N : ℝ) / (b : ℝ)) :=
        Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_right (hA_card b hb) (by positivity)
    _ = ∑ b ∈ B_set, ((N : ℝ) * (β - α) + (N : ℝ) * ((1 : ℝ) / (b : ℝ))) :=
        Finset.sum_congr rfl fun b hb ↦ by
          have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr (Finset.mem_Icc.mp hb).1
          field_simp [hbR.ne']
    _ = (B_set.card : ℝ) * ((N : ℝ) * (β - α)) +
          (N : ℝ) * ∑ b ∈ B_set, (1 : ℝ) / (b : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ ((N : ℝ) / 10000) * ((N : ℝ) * (β - α)) +
          (N : ℝ) * ∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / (b : ℝ) := by
        have hba_nn : 0 ≤ (N : ℝ) * (β - α) := mul_nonneg hNR.le (sub_nonneg.mpr hαβ.le)
        exact add_le_add (mul_le_mul_of_nonneg_right hB_card hba_nn)
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hB_sub
            fun _ _ _ ↦ by positivity) hNR.le)
    _ ≤ ((N : ℝ) ^ 2 / 10000) * (β - α) + 2 * (N : ℝ) * Real.sqrt (N : ℝ) := by
        have hsq := mul_le_mul_of_nonneg_left (sum_inv_Icc_le_two_sqrt N) hNR.le
        linarith [show ((N : ℝ) / 10000) * ((N : ℝ) * (β - α)) =
          ((N : ℝ) ^ 2 / 10000) * (β - α) by ring]

/-- **Pairwise shifted-coprime-interval overlap multiplicity bound**: for $N \ge 20000$ and any
dyadic pair $(q_0, p_0)$ with $q_0 \in (N/2, N]$ whose shifted centre $(p_0 + y) / q_0$ satisfies
$|(p_0 + y) / q_0 - a / b| \ge 1 / (4 b N)$ for every reduced fraction $a / b$ of denominator
$1 \le b \le N / 10000$, at most $1{,}100{,}000$ pairs $(q, p) \in (N/2, N] \times \mathbb{Z}$
satisfy $|(p + y) / q - (p_0 + y) / q_0| < 2 / N^2$. -/
theorem card_good_neighbors_le {y : ℝ} {N : ℕ} (hN : 20000 ≤ N)
    {qp₀ : ℕ × ℤ} (hq₀ : qp₀.1 ∈ Finset.Ioc (N / 2) N)
    (hgood₀ : ∀ b ∈ Finset.Icc 1 (N / 10000), ∀ a : ℤ, IsCoprime a (b : ℤ) →
      1 / (4 * (b : ℝ) * (N : ℝ)) ≤ |((qp₀.2 : ℝ) + y) / (qp₀.1 : ℝ) - (a : ℝ) / (b : ℝ)|)
    (S : Finset (ℕ × ℤ))
    (hS : ∀ qp ∈ S, qp.1 ∈ Finset.Ioc (N / 2) N ∧
      |((qp.2 : ℝ) + y) / (qp.1 : ℝ) - ((qp₀.2 : ℝ) + y) / (qp₀.1 : ℝ)| <
        2 / (N : ℝ) ^ 2) :
    S.card ≤ 1100000 := by
  classical
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let x₀ : ℝ := ((qp₀.2 : ℝ) + y) / (qp₀.1 : ℝ)
  obtain ⟨a, b, hb1, hb_le4N, hab, hx₀_approx⟩ := exists_coprime_dirichlet_approx x₀ (Q := 4 * N)
    (by omega)
  have hb_gt : N / 10000 < b := by
    by_contra hle
    have hb_mem : b ∈ Finset.Icc 1 (N / 10000) := Finset.mem_Icc.mpr ⟨hb1, not_lt.mp hle⟩
    have hlb := hgood₀ b hb_mem a hab
    have heq : 1 / ((b : ℝ) * ((4 * N : ℕ) : ℝ)) = 1 / (4 * (b : ℝ) * (N : ℝ)) := by
      push_cast; ring
    rw [heq] at hx₀_approx
    linarith
  have hU_mem : ∀ qp ∈ S, (qp.1 : ℤ) - (qp₀.1 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
      ∃ v : ℤ, |((qp.1 : ℤ) - (qp₀.1 : ℤ)) * a - v * (b : ℤ)| ≤ (11 : ℤ) := by
    intro qp hqp
    obtain ⟨hqI_raw, hdist⟩ := hS qp hqp
    have hqI := Finset.mem_Ioc.mp hqI_raw
    have hq₀I := Finset.mem_Ioc.mp hq₀
    refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, qp.2 - qp₀.2, ?_⟩
    have hqR : (0 : ℝ) < qp.1 := Nat.cast_pos.mpr (by omega)
    have hq₀R : (0 : ℝ) < qp₀.1 := Nat.cast_pos.mpr (by omega)
    have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
    have hdiff_id : (((qp.1 : ℤ) - (qp₀.1 : ℤ)) * a - (qp.2 - qp₀.2) * (b : ℤ) : ℝ) =
        (b : ℝ) * (((qp.1 : ℝ) - (qp₀.1 : ℝ)) * ((a : ℝ) / (b : ℝ) - x₀) -
          (qp.1 : ℝ) * (((qp.2 : ℝ) + y) / (qp.1 : ℝ) - x₀)) := by
      dsimp only [x₀]; push_cast; field_simp [hbR.ne', hqR.ne', hq₀R.ne']; ring
    have h1_lt : |(qp.1 : ℝ) - (qp₀.1 : ℝ)| * |(a : ℝ) / (b : ℝ) - x₀| ≤
        (N : ℝ) / (4 * (b : ℝ) * (N : ℝ)) := by
      have hdiff_le : |(qp.1 : ℝ) - (qp₀.1 : ℝ)| ≤ (N : ℝ) := by
        have hq₀_le : (qp₀.1 : ℝ) ≤ N := Nat.cast_le.mpr hq₀I.2
        have hq_le : (qp.1 : ℝ) ≤ N := Nat.cast_le.mpr hqI.2
        rw [abs_le]
        exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) qp.1],
          by linarith [Nat.cast_nonneg (α := ℝ) qp₀.1]⟩
      have hax : |(a : ℝ) / (b : ℝ) - x₀| ≤ 1 / (4 * (b : ℝ) * (N : ℝ)) := by
        rw [abs_sub_comm]; have := hx₀_approx.le
        rwa [show 1 / ((b : ℝ) * ((4 * N : ℕ) : ℝ)) = 1 / (4 * (b : ℝ) * (N : ℝ)) by
          push_cast; ring] at this
      calc |(qp.1 : ℝ) - (qp₀.1 : ℝ)| * |(a : ℝ) / (b : ℝ) - x₀|
          ≤ (N : ℝ) * (1 / (4 * (b : ℝ) * (N : ℝ))) :=
            mul_le_mul hdiff_le hax (abs_nonneg _) hNR.le
        _ = (N : ℝ) / (4 * (b : ℝ) * (N : ℝ)) := by ring
    have h2_lt : (qp.1 : ℝ) * |((qp.2 : ℝ) + y) / (qp.1 : ℝ) - x₀| ≤ 2 / (N : ℝ) := by
      have hqle : (qp.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hqI.2
      calc (qp.1 : ℝ) * |((qp.2 : ℝ) + y) / (qp.1 : ℝ) - x₀|
          ≤ (N : ℝ) * (2 / (N : ℝ) ^ 2) := mul_le_mul hqle hdist.le (abs_nonneg _) hNR.le
        _ = 2 / (N : ℝ) := by field_simp [hNR.ne']
    have hreal_le : |(((qp.1 : ℤ) - (qp₀.1 : ℤ)) * a - (qp.2 - qp₀.2) * (b : ℤ) : ℝ)| ≤ 11 := by
      rw [hdiff_id, abs_mul, abs_of_pos hbR]
      have htri := abs_sub (((qp.1 : ℝ) - (qp₀.1 : ℝ)) * ((a : ℝ) / (b : ℝ) - x₀))
        ((qp.1 : ℝ) * (((qp.2 : ℝ) + y) / (qp.1 : ℝ) - x₀))
      rw [abs_mul, abs_mul, abs_of_pos hqR] at htri
      have hb_leR : (b : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hb_le4N
      have hbound : (b : ℝ) * ((N : ℝ) / (4 * (b : ℝ) * (N : ℝ)) + 2 / (N : ℝ)) ≤ 11 := by
        have heq1 : (b : ℝ) * ((N : ℝ) / (4 * (b : ℝ) * (N : ℝ)) + 2 / (N : ℝ)) =
            1 / 4 + 2 * (b : ℝ) / (N : ℝ) := by field_simp [hbR.ne', hNR.ne']
        rw [heq1]
        have h2b : 2 * (b : ℝ) / (N : ℝ) ≤ 8 := by
          rw [div_le_iff₀ hNR]; linarith
        linarith
      exact (mul_le_mul_of_nonneg_left (htri.trans (add_le_add h1_lt h2_lt)) hbR.le).trans hbound
    exact_mod_cast hreal_le
  let f : ℕ × ℤ → ℤ := fun qp ↦ (qp.1 : ℤ) - (qp₀.1 : ℤ)
  have hf_inj : Set.InjOn f (S : Set (ℕ × ℤ)) := by
    intro qp₁ h₁ qp₂ h₂ heq
    have h₁' : qp₁ ∈ S := Finset.mem_coe.mp h₁
    have h₂' : qp₂ ∈ S := Finset.mem_coe.mp h₂
    have hq_eq : qp₁.1 = qp₂.1 := by dsimp only [f] at heq; omega
    have hqI := Finset.mem_Ioc.mp (hS qp₁ h₁').1
    have hqR : (0 : ℝ) < qp₁.1 := Nat.cast_pos.mpr (by omega)
    have hq_leN : (qp₁.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hqI.2
    have h1 := (hS qp₁ h₁').2
    have h2 := (hS qp₂ h₂').2
    rw [← hq_eq] at h2
    have htri : |((qp₁.2 : ℝ) - (qp₂.2 : ℝ)) / (qp₁.1 : ℝ)| < 4 / (N : ℝ) ^ 2 := by
      have hid : ((qp₁.2 : ℝ) - (qp₂.2 : ℝ)) / (qp₁.1 : ℝ) =
          (((qp₁.2 : ℝ) + y) / (qp₁.1 : ℝ) - x₀) - (((qp₂.2 : ℝ) + y) / (qp₁.1 : ℝ) - x₀) := by
        ring
      rw [hid]
      have h4 : (2 : ℝ) / (N : ℝ) ^ 2 + 2 / (N : ℝ) ^ 2 = 4 / (N : ℝ) ^ 2 := by ring
      exact (abs_sub _ _).trans_lt (by dsimp only [x₀]; linarith)
    rw [abs_div, abs_of_pos hqR, div_lt_iff₀ hqR] at htri
    have hlt1 : |(qp₁.2 : ℝ) - (qp₂.2 : ℝ)| < 1 := by
      have h4N : (4 / (N : ℝ) ^ 2) * (qp₁.1 : ℝ) ≤ 4 / (N : ℝ) := by
        calc (4 / (N : ℝ) ^ 2) * (qp₁.1 : ℝ) ≤ (4 / (N : ℝ) ^ 2) * (N : ℝ) :=
              mul_le_mul_of_nonneg_left hq_leN (by positivity)
          _ = 4 / (N : ℝ) := by field_simp [hNR.ne']
      have hNge : (20000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h4lt : 4 / (N : ℝ) < 1 := by rw [div_lt_one hNR]; linarith
      linarith
    have hp_eq : qp₁.2 = qp₂.2 := by
      have hltZ : |qp₁.2 - qp₂.2| < 1 := by exact_mod_cast hlt1
      exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hltZ)
    exact Prod.ext hq_eq hp_eq
  have hcard1 : S.card ≤ (S.image f).card := by
    rw [Finset.card_image_of_injOn hf_inj]
  have hcard2 := card_Icc_abs_mul_sub_mul_le (N := N) (K := 11) hb1 hab (S.image f) fun u hu ↦ by
    obtain ⟨qp, hqp, rfl⟩ := Finset.mem_image.mp hu
    exact hU_mem qp hqp
  have hdiv_ub : (2 * N + 1) / b ≤ 40000 := by
    rw [Nat.div_le_iff_le_mul_add_pred hb1]
    have h1 : N ≤ 20000 * (N / 10000) := by omega
    have h2 : N / 10000 + 1 ≤ b := hb_gt
    nlinarith
  have hbound : ((2 * N + 1) / b + 1) * (2 * 11 + 1) ≤ 1100000 := by omega
  exact hcard1.trans (hcard2.trans hbound)

end ShiftedIntervalOverlap

/-! ### Concrete Evaluations and Sharpness Witnesses -/

section Witnesses

/-- Concrete membership witness: $0 \in \mathcal{W}^{\mathrm{cop}}_{1/2}(1)$, realized by the
infinite family of coprime pairs $(-1, q)$ for $q \ge 1$. -/
theorem zero_mem_inhomCoprimeApproximableSet_half_const_one :
    (0 : ℝ) ∈ inhomCoprimeApproximableSet (1 / 2) (fun _ ↦ 1) := by
  rw [mem_inhomCoprimeApproximableSet]
  let f : ℕ → ℤ × ℤ := fun n ↦ (-1, ((n + 1 : ℕ) : ℤ))
  have hf_inj : Function.Injective f := fun m n h ↦ by
    have h2 := (Prod.mk.inj h).2
    omega
  refine (Set.infinite_univ.image hf_inj.injOn).mono ?_
  rintro _ ⟨n, -, rfl⟩
  refine ⟨by dsimp [f]; omega, isCoprime_one_left.neg_left, ?_⟩
  dsimp [f]; norm_num

/-- Concrete evaluation of the interval coprime count on $(0, 6] \cap \mathbb{Z}$ for modulus
$q = 6$: exactly $2$ integers ($1$ and $5$) are coprime to $6$, matching $\varphi(6) = 2$. -/
theorem card_Ioc_zero_six_coprime_eq_two :
    ((Finset.Ioc (0 : ℤ) 6).filter fun p : ℤ ↦ IsCoprime p 6).card = 2 := by
  simp only [Int.isCoprime_iff_gcd_eq_one]
  decide

/-- Sharpness of the coprimality hypothesis `IsCoprime a (b : ℤ)` in
`DiophantineApproximation.card_Icc_abs_mul_sub_mul_le`: for $a = 0$, $b = 3$, $N = 2$, and $K = 0$
($\gcd(0, 3) = 3 \ne 1$), the full interval $S = [-2, 2] \cap \mathbb{Z}$ satisfies
$|u a - 0 \cdot b| = 0 \le K$ for every $u \in S$, whereas
$(\lfloor (2 N + 1) / b \rfloor + 1)(2 K + 1) = 2 < 5 = |S|$. -/
theorem exists_not_coprime_card_Icc_gt_window_bound :
    ∃ (a : ℤ) (b N K : ℕ) (S : Finset ℤ),
      1 ≤ b ∧ ¬ IsCoprime a (b : ℤ) ∧
      (∀ u ∈ S, u ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
        ∃ v : ℤ, |u * a - v * (b : ℤ)| ≤ (K : ℤ)) ∧
      ((2 * N + 1) / b + 1) * (2 * K + 1) < S.card := by
  refine ⟨0, 3, 2, 0, Finset.Icc (-2 : ℤ) 2, by omega, ?_, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]; decide
  · intro u hu; exact ⟨hu, 0, by simp⟩
  · decide

end Witnesses

end DiophantineApproximation
