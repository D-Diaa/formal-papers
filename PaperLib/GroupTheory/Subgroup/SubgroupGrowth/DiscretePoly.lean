module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Monad

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multivariate Rational-Polynomial Integer Functions and Finite Differences

This module develops `PaperLib.IsMvRatPolyDeg`, the predicate that an integer-valued function
`P : (Fin m → ℤ) → ℤ` agrees on `ℤ^m` with a multivariate polynomial over `ℚ` of total degree at
most `d`, together with closure under addition, subtraction, multiplication, exact integer
division, composition, discrete summation (`PaperLib.sumLast`), and vanishing of the `(d + 1)`-st
iterated forward difference (`PaperLib.intDelta_iterate_eq_zero_of_isMvRatPolyDeg`).

## References

* P. Hall, *Nilpotent Groups*, Queen Mary College Mathematics Notes, 1957 (reprinted as
  *The Edmonton Notes on Nilpotent Groups*, Queen Mary College, 1969), Ch. 6.
* D. Segal, *Words: Notes on Verbal Width in Groups*, LMS Lecture Note Series **361**, Cambridge
  Univ. Press, 2009, Ch. 4.
-/

public section

open scoped BigOperators

namespace PaperLib

/-- Forward difference operator `(intDelta P) z = P (z + 1) - P z` on `ℤ → ℤ`. -/
def intDelta (P : ℤ → ℤ) : ℤ → ℤ := fun z ↦ P (z + 1) - P z

@[simp]
theorem intDelta_apply (P : ℤ → ℤ) (z : ℤ) : intDelta P z = P (z + 1) - P z := by
  simp only [intDelta]

/-- Signed discrete antiderivative `sumZ P : ℤ → ℤ` satisfying `sumZ P 0 = 0` and
`sumZ P (z + 1) = sumZ P z + P z` for all `z : ℤ`. -/
def sumZ (P : ℤ → ℤ) : ℤ → ℤ
  | Int.ofNat n => ∑ i ∈ Finset.range n, P (i : ℤ)
  | Int.negSucc n => -(∑ i ∈ Finset.range (n + 1), P (-(i : ℤ) - 1))

theorem sumZ_zero (P : ℤ → ℤ) : sumZ P 0 = 0 := by
  simp [sumZ]

theorem sumZ_add_one (P : ℤ → ℤ) (z : ℤ) : sumZ P (z + 1) = sumZ P z + P z := by
  cases z with
  | ofNat n =>
    change sumZ P (Int.ofNat (n + 1)) = _
    simp [sumZ, Finset.sum_range_succ]
  | negSucc n =>
    cases n with
    | zero =>
      change sumZ P (Int.ofNat 0) = _
      simp [sumZ]
    | succ k =>
      have h1 : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [h1]
      simp only [sumZ, Finset.sum_range_succ]
      have h2 : Int.negSucc (k + 1) = -((k + 1 : ℕ) : ℤ) - 1 := by omega
      rw [h2]
      ring

/-- Signed discrete antiderivative `sumZRat P : ℤ → ℚ` over `ℚ`. -/
def sumZRat (P : ℤ → ℚ) : ℤ → ℚ
  | Int.ofNat n => ∑ i ∈ Finset.range n, P (i : ℤ)
  | Int.negSucc n => -(∑ i ∈ Finset.range (n + 1), P (-(i : ℤ) - 1))

theorem sumZRat_zero (P : ℤ → ℚ) : sumZRat P 0 = 0 := by
  simp [sumZRat]

theorem sumZRat_add_one (P : ℤ → ℚ) (z : ℤ) : sumZRat P (z + 1) = sumZRat P z + P z := by
  cases z with
  | ofNat n =>
    change sumZRat P (Int.ofNat (n + 1)) = _
    simp [sumZRat, Finset.sum_range_succ]
  | negSucc n =>
    cases n with
    | zero =>
      change sumZRat P (Int.ofNat 0) = _
      simp [sumZRat]
    | succ k =>
      have h1 : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [h1]
      simp only [sumZRat, Finset.sum_range_succ]
      have h2 : Int.negSucc (k + 1) = -((k + 1 : ℕ) : ℤ) - 1 := by omega
      rw [h2]
      ring

theorem cast_sumZ (P : ℤ → ℤ) (z : ℤ) : (sumZ P z : ℚ) = sumZRat (fun i ↦ (P i : ℚ)) z := by
  refine Int.induction_on z ?_ ?_ ?_
  · simp [sumZ_zero, sumZRat_zero]
  · intro i ih
    rw [sumZ_add_one, sumZRat_add_one, Int.cast_add, ih]
  · intro i ih
    have h1 := sumZ_add_one P (-(i : ℤ) - 1)
    have h2 := sumZRat_add_one (fun j ↦ (P j : ℚ)) (-(i : ℤ) - 1)
    have h3 : (-(i : ℤ) - 1) + 1 = -(i : ℤ) := by ring
    rw [h3] at h1 h2
    have h1' :
        (sumZ P (-(i : ℤ)) : ℚ) = (sumZ P (-(i : ℤ) - 1) : ℚ) + (P (-(i : ℤ) - 1) : ℚ) := by
      exact_mod_cast h1
    linarith

private theorem exists_poly_sumZRat_pow (k : ℕ) :
    ∃ g : Polynomial ℚ, g.natDegree ≤ k + 1 ∧ g.eval 0 = 0 ∧
      ∀ x : ℚ, g.eval (x + 1) - g.eval x = x ^ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hF_binom : ∀ x : ℚ,
        (x + 1) ^ (k + 1) - x ^ (k + 1) =
          ((k + 1 : ℕ) : ℚ) * x ^ k +
            ∑ j ∈ Finset.range k, ((Nat.choose (k + 1) j : ℕ) : ℚ) * x ^ j := by
      intro x
      rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, Nat.choose_succ_self_right]
      have hcomm :
          ∑ j ∈ Finset.range k, x ^ j * ((Nat.choose (k + 1) j : ℕ) : ℚ) =
            ∑ j ∈ Finset.range k, ((Nat.choose (k + 1) j : ℕ) : ℚ) * x ^ j :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm]
      ring
    choose gs hgs_deg hgs_zero hgs_diff using fun j (hj : j < k) ↦ ih j hj
    let lower : Polynomial ℚ :=
      ∑ j ∈ Finset.range k,
        if hj : j < k then Polynomial.C ((Nat.choose (k + 1) j : ℕ) : ℚ) * gs j hj else 0
    let c : ℚ := ((k + 1 : ℕ) : ℚ)⁻¹
    let g : Polynomial ℚ := Polynomial.C c * (Polynomial.X ^ (k + 1) - lower)
    have hlower_deg : lower.natDegree ≤ k := by
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le k, fun j hj ↦ ?_⟩
      have hjk : j < k := Finset.mem_range.mp hj
      simp only [Function.comp_apply, hjk, ↓reduceDIte]
      exact ((Polynomial.natDegree_C_mul_le _ _).trans (hgs_deg j hjk)).trans hjk
    have hlower_zero : lower.eval 0 = 0 := by
      change Polynomial.evalRingHom 0 lower = 0
      simp only [lower, map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      simp [hjk, hgs_zero j hjk]
    have hlower_diff : ∀ x : ℚ,
        lower.eval (x + 1) - lower.eval x =
          ∑ j ∈ Finset.range k, ((Nat.choose (k + 1) j : ℕ) : ℚ) * x ^ j := by
      intro x
      change Polynomial.evalRingHom (x + 1) lower - Polynomial.evalRingHom x lower = _
      simp only [lower, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      simp only [hjk, ↓reduceDIte, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
        Polynomial.eval_C]
      rw [← mul_sub, hgs_diff j hjk x]
    refine ⟨g, ?_, ?_, ?_⟩
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans
        (max_le ?_ (hlower_deg.trans (Nat.le_succ k)))
      simp
    · simp [g, hlower_zero]
    · intro x
      have hc : c * ((k + 1 : ℕ) : ℚ) = 1 := by
        have hne : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        exact inv_mul_cancel₀ hne
      simp only [g, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X]
      have h1 :
          c * ((x + 1) ^ (k + 1) - lower.eval (x + 1)) - c * (x ^ (k + 1) - lower.eval x) =
            c * (((x + 1) ^ (k + 1) - x ^ (k + 1)) - (lower.eval (x + 1) - lower.eval x)) := by
        ring
      rw [h1, hF_binom x, hlower_diff x]
      have h2 :
          ((k + 1 : ℕ) : ℚ) * x ^ k +
              ∑ j ∈ Finset.range k, ((Nat.choose (k + 1) j : ℕ) : ℚ) * x ^ j -
              ∑ j ∈ Finset.range k, ((Nat.choose (k + 1) j : ℕ) : ℚ) * x ^ j =
            ((k + 1 : ℕ) : ℚ) * x ^ k := by
        ring
      rw [h2, ← mul_assoc, hc, one_mul]

private theorem sumZRat_eq_eval_of_diff (g : Polynomial ℚ) (P : ℤ → ℚ)
    (hg0 : g.eval 0 = 0) (hg : ∀ z : ℤ, g.eval ((z : ℚ) + 1) - g.eval (z : ℚ) = P z) (z : ℤ) :
    sumZRat P z = g.eval (z : ℚ) := by
  refine Int.induction_on z ?_ ?_ ?_
  · simpa [sumZRat_zero] using hg0.symm
  · intro i ih
    rw [sumZRat_add_one, ih, Int.cast_add, Int.cast_one]
    have := hg (i : ℤ)
    linarith
  · intro i ih
    have h1 := sumZRat_add_one P (-(i : ℤ) - 1)
    have h2 := hg (-(i : ℤ) - 1)
    have h3 : (-(i : ℤ) - 1) + 1 = -(i : ℤ) := by ring
    rw [h3] at h1
    have h4 : ((-(i : ℤ) - 1 : ℤ) : ℚ) + 1 = ((-(i : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [h4] at h2
    linarith

/-- A function `P : (Fin m → ℤ) → ℤ` has rational-polynomial degree at most `d` if there exists a
multivariate rational polynomial `f : MvPolynomial (Fin m) ℚ` of total degree `≤ d` agreeing with
`P` on `ℤ^m`. -/
def IsMvRatPolyDeg {m : ℕ} (d : ℕ) (P : (Fin m → ℤ) → ℤ) : Prop :=
  ∃ f : MvPolynomial (Fin m) ℚ, f.totalDegree ≤ d ∧
    ∀ a : Fin m → ℤ, (P a : ℚ) = MvPolynomial.eval (fun i ↦ (a i : ℚ)) f

theorem IsMvRatPolyDeg.mono {m d₁ d₂ : ℕ} {P : (Fin m → ℤ) → ℤ}
    (h : IsMvRatPolyDeg d₁ P) (hle : d₁ ≤ d₂) : IsMvRatPolyDeg d₂ P :=
  let ⟨f, hf, hev⟩ := h
  ⟨f, hf.trans hle, hev⟩

theorem isMvRatPolyDeg_const {m : ℕ} (c : ℤ) :
    IsMvRatPolyDeg (m := m) 0 (fun _ ↦ c) :=
  ⟨MvPolynomial.C (c : ℚ), by rw [MvPolynomial.totalDegree_C], fun _ ↦ by simp⟩

theorem isMvRatPolyDeg_coord {m : ℕ} (i : Fin m) :
    IsMvRatPolyDeg 1 (fun a : Fin m → ℤ ↦ a i) :=
  ⟨MvPolynomial.X i, by rw [MvPolynomial.totalDegree_X], fun _ ↦ by simp⟩

theorem IsMvRatPolyDeg.add {m d₁ d₂ : ℕ} {P Q : (Fin m → ℤ) → ℤ}
    (hP : IsMvRatPolyDeg d₁ P) (hQ : IsMvRatPolyDeg d₂ Q) :
    IsMvRatPolyDeg (max d₁ d₂) (fun a ↦ P a + Q a) := by
  obtain ⟨f, hf, hfe⟩ := hP
  obtain ⟨g, hg, hge⟩ := hQ
  refine ⟨f + g, (MvPolynomial.totalDegree_add f g).trans (max_le_max hf hg), fun a ↦ ?_⟩
  simp [hfe a, hge a]

theorem IsMvRatPolyDeg.neg {m d : ℕ} {P : (Fin m → ℤ) → ℤ}
    (hP : IsMvRatPolyDeg d P) : IsMvRatPolyDeg d (fun a ↦ -P a) := by
  obtain ⟨f, hf, hfe⟩ := hP
  refine ⟨-f, ?_, fun a ↦ ?_⟩
  · have hneg : -f = (-1 : ℚ) • f := by simp
    rw [hneg]
    exact (MvPolynomial.totalDegree_smul_le (-1 : ℚ) f).trans hf
  · simp [hfe a]

theorem IsMvRatPolyDeg.sub {m d₁ d₂ : ℕ} {P Q : (Fin m → ℤ) → ℤ}
    (hP : IsMvRatPolyDeg d₁ P) (hQ : IsMvRatPolyDeg d₂ Q) :
    IsMvRatPolyDeg (max d₁ d₂) (fun a ↦ P a - Q a) := by
  simpa [sub_eq_add_neg] using hP.add hQ.neg

theorem IsMvRatPolyDeg.mul {m d₁ d₂ : ℕ} {P Q : (Fin m → ℤ) → ℤ}
    (hP : IsMvRatPolyDeg d₁ P) (hQ : IsMvRatPolyDeg d₂ Q) :
    IsMvRatPolyDeg (d₁ + d₂) (fun a ↦ P a * Q a) := by
  obtain ⟨f, hf, hfe⟩ := hP
  obtain ⟨g, hg, hge⟩ := hQ
  refine ⟨f * g, (MvPolynomial.totalDegree_mul f g).trans (Nat.add_le_add hf hg), fun a ↦ ?_⟩
  simp [hfe a, hge a]

theorem IsMvRatPolyDeg.div_exact {m d : ℕ} {P : (Fin m → ℤ) → ℤ} (k : ℤ) (hk : k ≠ 0)
    (hdvd : ∀ a, k ∣ P a) (hP : IsMvRatPolyDeg d P) :
    IsMvRatPolyDeg d (fun a ↦ P a / k) := by
  obtain ⟨f, hf, hfe⟩ := hP
  refine ⟨MvPolynomial.C (k : ℚ)⁻¹ * f, ?_, fun a ↦ ?_⟩
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact hf
  · obtain ⟨q, hq⟩ := hdvd a
    have hqk : P a / k = q := by rw [hq, Int.mul_ediv_cancel_left q hk]
    have hq' : (P a : ℚ) = (k : ℚ) * (q : ℚ) := by exact_mod_cast hq
    have hk' : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
    simp only [hqk, map_mul, MvPolynomial.eval_C, ← hfe a, hq']
    rw [← mul_assoc, inv_mul_cancel₀ hk', one_mul]

private theorem totalDegree_aeval_le {σ τ : Type*} [Finite σ]
    (g : σ → MvPolynomial τ ℚ) (q : ℕ)
    (hg : ∀ i, (g i).totalDegree ≤ q) (f : MvPolynomial σ ℚ) :
    (MvPolynomial.aeval g f).totalDegree ≤ f.totalDegree * q := by
  have : Fintype σ := Fintype.ofFinite σ
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro s hs
  have h1 :
      (MvPolynomial.C (f.coeff s) * ∏ i : σ, g i ^ s i).totalDegree ≤
        (∏ i : σ, g i ^ s i).totalDegree := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
  refine h1.trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have h2 : ∑ i : σ, (g i ^ s i).totalDegree ≤ ∑ i : σ, s i * q := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (s i) (hg i))
  refine h2.trans ?_
  rw [← Finset.sum_mul]
  have hsum : (∑ i : σ, s i) = s.sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  rw [hsum]
  exact Nat.mul_le_mul_right q (MvPolynomial.le_totalDegree hs)

theorem IsMvRatPolyDeg.comp {m m' d q : ℕ} {P : (Fin m' → ℤ) → ℤ}
    {Q : Fin m' → (Fin m → ℤ) → ℤ}
    (hP : IsMvRatPolyDeg d P) (hQ : ∀ j, IsMvRatPolyDeg q (Q j)) :
    IsMvRatPolyDeg (d * q) (fun a ↦ P (fun j ↦ Q j a)) := by
  obtain ⟨f, hf, hfe⟩ := hP
  choose g hg hge using hQ
  refine ⟨MvPolynomial.aeval g f, ?_, fun a ↦ ?_⟩
  · exact (totalDegree_aeval_le g q hg f).trans (Nat.mul_le_mul_right q hf)
  · rw [hfe]
    have hcomp : ∀ h : MvPolynomial (Fin m') ℚ,
        MvPolynomial.eval (fun i ↦ (a i : ℚ)) (MvPolynomial.aeval g h) =
          MvPolynomial.eval (fun j ↦ MvPolynomial.eval (fun i ↦ (a i : ℚ)) (g j)) h := by
      intro h
      induction h using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
      | mul_X p j ih =>
        rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ih]
    rw [hcomp f]
    congr 2
    funext j
    exact hge j a

/-- Discrete antiderivative in the last coordinate of `Fin (m + 1) → ℤ`. -/
def sumLast {m : ℕ} (P : (Fin (m + 1) → ℤ) → ℤ) (a : Fin (m + 1) → ℤ) : ℤ :=
  sumZ (fun i ↦ P (Fin.snoc (Fin.init a) i)) (a (Fin.last m))

@[simp]
theorem sumLast_apply {m : ℕ} (P : (Fin (m + 1) → ℤ) → ℤ) (a : Fin (m + 1) → ℤ) :
    sumLast P a = sumZ (fun i ↦ P (Fin.snoc (Fin.init a) i)) (a (Fin.last m)) := by
  simp only [sumLast]

theorem IsMvRatPolyDeg.sumLast {m d : ℕ} {P : (Fin (m + 1) → ℤ) → ℤ}
    (hP : IsMvRatPolyDeg d P) :
    IsMvRatPolyDeg (d + 1) (PaperLib.sumLast P) := by
  obtain ⟨f, hf, hfe⟩ := hP
  choose sumP hsumP_deg hsumP_zero hsumP_diff using exists_poly_sumZRat_pow
  let liftPoly (p : Polynomial ℚ) : MvPolynomial (Fin (m + 1)) ℚ :=
    Polynomial.aeval (MvPolynomial.X (Fin.last m)) p
  have hlift_eval : ∀ (p : Polynomial ℚ) (v : Fin (m + 1) → ℚ),
      MvPolynomial.eval v (liftPoly p) = p.eval (v (Fin.last m)) := by
    intro p v
    induction p using Polynomial.induction_on with
    | C c => simp [liftPoly]
    | add p₁ p₂ ih₁ ih₂ => simp [liftPoly, ih₁, ih₂]
    | monomial n c _ => simp [liftPoly]
  have hlift_deg : ∀ (p : Polynomial ℚ), (liftPoly p).totalDegree ≤ p.natDegree := by
    intro p
    conv_lhs => rw [p.as_sum_support]
    simp only [liftPoly, map_sum, Polynomial.aeval_monomial]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro n hn
    have h1 :
        (algebraMap ℚ (MvPolynomial (Fin (m + 1)) ℚ) (p.coeff n) *
          (MvPolynomial.X (Fin.last m)) ^ n).totalDegree ≤ n := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hC : (algebraMap ℚ (MvPolynomial (Fin (m + 1)) ℚ) (p.coeff n)).totalDegree = 0 :=
        MvPolynomial.totalDegree_C _
      have hX : ((MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) ℚ) ^ n).totalDegree ≤
          n := by
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        rw [MvPolynomial.totalDegree_X, mul_one]
      omega
    exact h1.trans (Polynomial.le_natDegree_of_mem_supp n hn)
  let term (s : Fin (m + 1) →₀ ℕ) : MvPolynomial (Fin (m + 1)) ℚ :=
    MvPolynomial.C (f.coeff s) *
      (∏ j : Fin m, (MvPolynomial.X j.castSucc) ^ s j.castSucc) *
      liftPoly (sumP (s (Fin.last m)))
  let F : MvPolynomial (Fin (m + 1)) ℚ := ∑ s ∈ f.support, term s
  refine ⟨F, ?_, fun a ↦ ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro s hs
    have hdeg_s : (∑ i : Fin (m + 1), s i) ≤ d := by
      have h1 : (s.sum fun _ e ↦ e) ≤ f.totalDegree := MvPolynomial.le_totalDegree hs
      have h2 : (s.sum fun _ e ↦ e) = ∑ i : Fin (m + 1), s i := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      omega
    have hsplit : (∑ i : Fin (m + 1), s i) = (∑ j : Fin m, s j.castSucc) + s (Fin.last m) :=
      Fin.sum_univ_castSucc (fun i ↦ s i)
    have ht1 : (term s).totalDegree ≤
        (∏ j : Fin m,
            (MvPolynomial.X j.castSucc : MvPolynomial (Fin (m + 1)) ℚ) ^ s j.castSucc).totalDegree +
          (liftPoly (sumP (s (Fin.last m)))).totalDegree := by
      refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
    have ht2 :
        (∏ j : Fin m,
            (MvPolynomial.X j.castSucc : MvPolynomial (Fin (m + 1)) ℚ) ^ s j.castSucc).totalDegree ≤
          ∑ j : Fin m, s j.castSucc := by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      refine Finset.sum_le_sum fun j _ ↦ ?_
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, mul_one]
    have ht3 : (liftPoly (sumP (s (Fin.last m)))).totalDegree ≤ s (Fin.last m) + 1 :=
      (hlift_deg _).trans (hsumP_deg _)
    omega
  · rw [PaperLib.sumLast, cast_sumZ]
    let g : Polynomial ℚ :=
      ∑ s ∈ f.support,
        Polynomial.C
          (f.coeff s * ∏ j : Fin m, (a j.castSucc : ℚ) ^ s j.castSucc) *
          sumP (s (Fin.last m))
    have hg0 : g.eval 0 = 0 := by
      change Polynomial.evalRingHom 0 g = 0
      simp only [g, map_sum]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      simp [hsumP_zero]
    have hg_diff : ∀ z : ℤ,
        g.eval ((z : ℚ) + 1) - g.eval (z : ℚ) = (P (Fin.snoc (Fin.init a) z) : ℚ) := by
      intro z
      rw [hfe (Fin.snoc (Fin.init a) z), MvPolynomial.eval_eq']
      change Polynomial.evalRingHom ((z : ℚ) + 1) g - Polynomial.evalRingHom (z : ℚ) g = _
      simp only [g, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
      rw [← mul_sub, hsumP_diff (s (Fin.last m)) (z : ℚ)]
      have hprod :
          (∏ i : Fin (m + 1), (Fin.snoc (Fin.init a) z i : ℚ) ^ s i) =
            (∏ j : Fin m, (a j.castSucc : ℚ) ^ s j.castSucc) * (z : ℚ) ^ s (Fin.last m) := by
        rw [Fin.prod_univ_castSucc]
        simp [Fin.init]
      rw [hprod]
      ring
    rw [sumZRat_eq_eval_of_diff g _ hg0 hg_diff (a (Fin.last m))]
    change Polynomial.evalRingHom (a (Fin.last m) : ℚ) g = _
    simp only [F, g, term, map_sum, map_mul, MvPolynomial.eval_C, map_prod, map_pow,
      MvPolynomial.eval_X, hlift_eval, Polynomial.coe_evalRingHom, Polynomial.eval_C]

/-- If a single-variable function `P : (Fin 1 → ℤ) → ℤ` has rational-polynomial degree `≤ d`, then
its `(d + 1)`-st iterated forward difference vanishes identically. -/
theorem intDelta_iterate_eq_zero_of_isMvRatPolyDeg {d : ℕ} {P : (Fin 1 → ℤ) → ℤ}
    (hP : IsMvRatPolyDeg d P) :
    (intDelta^[d + 1] (fun z : ℤ ↦ P (fun _ ↦ z))) = fun _ ↦ 0 := by
  obtain ⟨f, hf, hfe⟩ := hP
  let p : Polynomial ℚ := MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) f
  have hp_deg : p.natDegree ≤ d := by
    have h1 : ∀ q : MvPolynomial (Fin 1) ℚ,
        (MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℚ)) q).natDegree ≤
          q.totalDegree := by
      intro q
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun s hs ↦ ?_⟩
      simp only [Function.comp_apply]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      have hprod :
          (∏ i : Fin 1, (Polynomial.X : Polynomial ℚ) ^ s i).natDegree ≤
            ∑ i : Fin 1, s i := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp
      have hsum : (∑ i : Fin 1, s i) = s.sum (fun _ e ↦ e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      rw [hsum] at hprod
      exact hprod.trans (MvPolynomial.le_totalDegree hs)
    exact (h1 f).trans hf
  have hp_eval : ∀ z : ℤ, (P (fun _ ↦ z) : ℚ) = p.eval (z : ℚ) := by
    intro z
    rw [hfe (fun _ ↦ z)]
    have hgen : ∀ q : MvPolynomial (Fin 1) ℚ,
        MvPolynomial.eval (fun _ ↦ (z : ℚ)) q =
          Polynomial.eval (z : ℚ) (MvPolynomial.aeval (fun _ : Fin 1 ↦ Polynomial.X) q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X q i ih => simp [ih]
    exact hgen f
  suffices hmain : ∀ (k : ℕ) (Q : ℤ → ℤ) (q : Polynomial ℚ),
      q.natDegree ≤ k → (∀ z : ℤ, (Q z : ℚ) = q.eval (z : ℚ)) →
      (intDelta^[k + 1] Q) = fun _ ↦ 0 from
    hmain d (fun z ↦ P (fun _ ↦ z)) p hp_deg hp_eval
  intro k
  induction k with
  | zero =>
    intro Q q hq hQe
    funext z
    have hqC : q = Polynomial.C (q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hq)
    have h0 : ((intDelta Q z : ℤ) : ℚ) = 0 := by
      rw [intDelta, Int.cast_sub, hQe (z + 1), hQe z, hqC, Polynomial.eval_C, Polynomial.eval_C,
        sub_self]
    exact Int.cast_eq_zero.mp h0
  | succ k ih =>
    intro Q q hq hQe
    rw [Function.iterate_succ_apply]
    let q' : Polynomial ℚ := q.comp (Polynomial.X + 1) - q
    have hq'_eval : ∀ z : ℤ, (intDelta Q z : ℚ) = q'.eval (z : ℚ) := by
      intro z
      rw [intDelta, Int.cast_sub, hQe (z + 1), hQe z, Int.cast_add, Int.cast_one]
      simp only [q', Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
    have hX1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by simp
    have hq'_deg : q'.natDegree ≤ k := by
      refine Polynomial.natDegree_le_of_degree_le ?_
      rw [Polynomial.degree_le_iff_coeff_zero]
      intro m hm
      have hmk : k + 1 ≤ m := by
        have : (k : WithBot ℕ) < (m : WithBot ℕ) := hm
        exact_mod_cast this
      by_cases hm1 : m = k + 1
      · subst hm1
        have hcomp_coeff : (q.comp (Polynomial.X + 1)).coeff (k + 1) = q.coeff (k + 1) := by
          rw [Polynomial.comp_eq_sum_left, Polynomial.coeff_sum, Polynomial.sum_def]
          have hsum :
              ∑ i ∈ q.support,
                  (Polynomial.C (q.coeff i) * (Polynomial.X + 1) ^ i).coeff (k + 1) =
                (Polynomial.C (q.coeff (k + 1)) * (Polynomial.X + 1) ^ (k + 1)).coeff (k + 1) := by
            by_cases hmem : k + 1 ∈ q.support
            · refine Finset.sum_eq_single (k + 1) (fun i hi hne ↦ ?_) (fun h ↦ absurd hmem h)
              have hik : i < k + 1 := by
                have := Polynomial.le_natDegree_of_mem_supp i hi
                omega
              refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
              refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
              have hdeg : ((Polynomial.X + 1 : Polynomial ℚ) ^ i).natDegree ≤ i := by
                refine Polynomial.natDegree_pow_le.trans ?_
                rw [hX1, mul_one]
              omega
            · have hzero : q.coeff (k + 1) = 0 := Polynomial.notMem_support_iff.mp hmem
              rw [hzero, map_zero, zero_mul, Polynomial.coeff_zero]
              refine Finset.sum_eq_zero fun i hi ↦ ?_
              have hik : i < k + 1 := by
                have hle := Polynomial.le_natDegree_of_mem_supp i hi
                have hne : i ≠ k + 1 := fun heq ↦ hmem (heq ▸ hi)
                omega
              refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
              refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
              have hdeg : ((Polynomial.X + 1 : Polynomial ℚ) ^ i).natDegree ≤ i := by
                refine Polynomial.natDegree_pow_le.trans ?_
                rw [hX1, mul_one]
              omega
          rw [hsum, Polynomial.coeff_C_mul]
          have hmon : ((Polynomial.X + 1 : Polynomial ℚ) ^ (k + 1)).coeff (k + 1) = 1 := by
            have hX1m : (Polynomial.X + 1 : Polynomial ℚ).Monic := by
              simpa using Polynomial.monic_X_add_C (1 : ℚ)
            have hmonic : ((Polynomial.X + 1 : Polynomial ℚ) ^ (k + 1)).Monic := hX1m.pow (k + 1)
            have hdeg : ((Polynomial.X + 1 : Polynomial ℚ) ^ (k + 1)).natDegree = k + 1 := by
              rw [Polynomial.natDegree_pow, hX1, mul_one]
            have hlead := hmonic.leadingCoeff
            rw [Polynomial.leadingCoeff, hdeg] at hlead
            exact hlead
          rw [hmon, mul_one]
        simp [q', hcomp_coeff]
      · have hgt : k + 1 < m := by omega
        have hc1 : (q.comp (Polynomial.X + 1)).coeff m = 0 := by
          refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
          have := Polynomial.natDegree_comp_le (p := q) (q := Polynomial.X + 1)
          rw [hX1, mul_one] at this
          omega
        have hc2 : q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [q', hc1, hc2]
    exact ih (intDelta Q) q' hq'_deg hq'_eval

end PaperLib
