module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.MacdonaldFormula
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flag-Bundle Koszul Pushforward and Determinantal Reduction in `EvenCohom g n`

This module develops the exact combinatorial algebra governing the pushforward of the positively
twisted Koszul complex `∏_{i=1}^r (H_i - 1)^v` from an `r`-step Grothendieck quotient flag bundle
`X_r → C^n` of a rank-`n` vector bundle `F` down to `C^n`:

1. **Complete symmetric polynomials and binomial differences**: For any `u : Fin m → R`,
   `completeSym u b` is the composition sum `∑_{∑ e = b} ∏ u_a^{e_a}`. For `u_a = 1 + z_a` with
   `z_a ∈ EvenCohom g n` of `HasMinDeg 2`, we express `completeSym (1 + z) b` in terms of
   `hSym z k` and evaluate its alternating binomial differences as `shiftSym z m q`.
2. **Exact flag-bundle pushforward determinant**: Defining `flagPush` (matching step-by-step
   Grothendieck projective-bundle pushforwards `R^0 π_* O(b) = Sym^b(K)`) and its alternating
   binomial sum `koszulPush r v u`, we prove by a polynomial column-operation identity and
   unit-triangular Pascal reductions that
   `koszulPush r v (fun a => 1 + z a) = det_{i, j} shiftSym z (n - r) (v + j - i)`.
3. **Leading-degree extraction**: Specializing to `z_a = expNilp (c_a) - 1` (`c_a = chernRoot`),
   we prove that `koszulPush r v (expNilp ∘ c)` has `HasMinDeg (2 * r * s)` and agrees modulo
   `HasMinDeg (2 * r * s + 2)` with `brillNoetherDet g n r s = det_{i, j} h_{s + j - i}(c)`.

## Main declarations

* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.completeSym`: composition sum `h_b(u)`.
* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.shiftSym`: Pascal-shifted symmetric class.
* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.flagPush`: recursive flag-bundle pushforward.
* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.koszulPush`: alternating Koszul pushforward.
* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.brillNoetherDet`: `det_{i, j} h_{s + j - i}(c)`.
* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.koszulPush_eq_det`: exact determinant identity.
* `AlgebraicGeometry.BrillNoetherFormula.EvenCohom.koszulPush_sub_brillNoetherDet_hasMinDeg`:
  leading-degree agreement with `brillNoetherDet`.
-/

@[expose] public section

namespace AlgebraicGeometry.BrillNoetherFormula

namespace EvenCohom

/-! ### 1. Complete Symmetric Polynomials and Binomial Differences -/

/-- Complete homogeneous symmetric polynomial `h_b(u)` as a finite sum over compositions. -/
def completeSym {R : Type*} [CommRing R] {m : ℕ} (u : Fin m → R) (b : ℕ) : R :=
  ∑ e ∈ (Finset.univ : Finset (Fin m → Fin (b + 1))).filter (fun e => ∑ a, (e a).1 = b),
    ∏ a : Fin m, u a ^ (e a).1

@[simp]
lemma completeSym_zero {R : Type*} [CommRing R] {m : ℕ} (u : Fin m → R) :
    completeSym u 0 = 1 := by
  unfold completeSym
  have hf : ((Finset.univ : Finset (Fin m → Fin 1)).filter fun e => ∑ a, (e a).1 = 0) =
      {fun _ => 0} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; funext a; exact Fin.ext (Nat.lt_one_iff.mp (e a).2)
    · rintro rfl; simp
  rw [hf, Finset.sum_singleton]
  simp

lemma completeSym_zero_var {R : Type*} [CommRing R] (u : Fin 0 → R) (b : ℕ) :
    completeSym u b = if b = 0 then 1 else 0 := by
  unfold completeSym
  split_ifs with hb
  · subst hb; simp [Finset.filter_true_of_mem]
  · have hempty : ((Finset.univ : Finset (Fin 0 → Fin (b + 1))).filter
        fun e => ∑ a, (e a).1 = b) = ∅ := by
      ext e; simp [hb, eq_comm]
    rw [hempty, Finset.sum_empty]

lemma completeSym_succ_var {R : Type*} [CommRing R] {m : ℕ} (u : Fin (m + 1) → R) (b : ℕ) :
    completeSym u b =
      ∑ j ∈ Finset.range (b + 1), u 0 ^ j * completeSym (u ∘ Fin.succ) (b - j) := by
  unfold completeSym
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij
    (fun e he =>
      ⟨(e 0).1, fun a : Fin m =>
        ⟨(e a.succ).1, by
          have hsum := (Finset.mem_filter.mp he).2
          rw [Fin.sum_univ_succ] at hsum
          have hle : (e a.succ).1 ≤ ∑ c : Fin m, (e c.succ).1 :=
            Finset.single_le_sum (f := fun c : Fin m => (e c.succ).1)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          omega⟩⟩)
    ?_ ?_ ?_ ?_
  · intro e he
    have hsum := (Finset.mem_filter.mp he).2
    rw [Fin.sum_univ_succ] at hsum
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(e 0).2, by omega⟩
  · intro e₁ he₁ e₂ he₂ heq
    have h0 : (e₁ 0).1 = (e₂ 0).1 := congrArg Sigma.fst heq
    have hsucc : ∀ a : Fin m, (e₁ a.succ).1 = (e₂ a.succ).1 := by
      intro a
      have hfn : ∀ p₁ p₂ : Σ k, Fin m → Fin (b - k + 1), p₁ = p₂ → (p₁.2 a).1 = (p₂.2 a).1 := by
        rintro p _ rfl; rfl
      exact hfn _ _ heq
    funext i
    refine Fin.cases (Fin.ext h0) (fun a => Fin.ext (hsucc a)) i
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    refine ⟨Fin.cons ⟨p.1, hp.1⟩ (fun a => ⟨(p.2 a).1, by
        have hle := (p.2 a).2; omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ]
      omega
    · refine Sigma.ext (by simp) (heq_of_eq (by funext a; ext; simp))
  · intro e _
    rw [Fin.prod_univ_succ]
    rfl

private lemma prod_invOneSubPoly_coeff_eq_completeSym {g n : ℕ} :
    ∀ {m : ℕ} (z : Fin m → EvenCohom g n), (∀ a, (z a).HasMinDeg 2) →
      ∀ b ≤ n, (∏ a : Fin m, invOneSubPoly (z a)).coeff b = completeSym z b
  | 0, z, _, b, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, completeSym_zero_var, Polynomial.coeff_one]
  | m + 1, z, hz, b, hbn => by
    rw [Fin.prod_univ_succ, Polynomial.coeff_mul, completeSym_succ_var]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j k => (invOneSubPoly (z 0)).coeff j * (∏ a : Fin m, invOneSubPoly (z a.succ)).coeff k)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hrec := prod_invOneSubPoly_coeff_eq_completeSym (z ∘ Fin.succ)
      (fun a => hz a.succ) (b - j) (by omega)
    rw [invOneSubPoly_coeff, ite_eq_left_iff.mpr fun h => (h (by omega)).elim]
    exact congrArg (z 0 ^ j * ·) hrec

lemma completeSym_hasMinDeg {g n m : ℕ} {z : Fin m → EvenCohom g n}
    (hz : ∀ a, (z a).HasMinDeg 2) (b : ℕ) : (completeSym z b).HasMinDeg (2 * b) := by
  unfold completeSym
  refine HasMinDeg.sum fun e he => ?_
  have hsum : ∑ a : Fin m, (e a).1 = b := (Finset.mem_filter.mp he).2
  have hprod : ∀ s : Finset (Fin m),
      (∏ a ∈ s, z a ^ (e a).1).HasMinDeg (2 * ∑ a ∈ s, (e a).1) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, mul_zero]
      intro u _; exact Nat.zero_le _
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_add]
      have ha2 : (z a ^ (e a).1).HasMinDeg (2 * (e a).1) := by
        simpa [mul_comm] using (hz a).pow (e a).1
      exact ha2.mul ih
  simpa [hsum] using hprod Finset.univ

lemma completeSym_eq_hSym {g n : ℕ} {z : Fin n → EvenCohom g n}
    (hz : ∀ a, (z a).HasMinDeg 2) (b : ℕ) : completeSym z b = hSym z b := by
  by_cases hbn : b ≤ n
  · rw [hSym_eq, hSymPoly_eq]
    exact (prod_invOneSubPoly_coeff_eq_completeSym z hz b hbn).symm
  · have hlt : n < b := not_le.mp hbn
    rw [eq_zero_of_hasMinDeg_gt (by omega) (completeSym_hasMinDeg hz b),
      eq_zero_of_hasMinDeg_gt (by omega) (hSym_hasMinDeg hz b)]

private lemma sum_choose_mul_choose (M a d : ℕ) :
    ∑ r ∈ Finset.range (M + 1), (r + a).choose a * (M - r + d).choose d =
      (M + a + d + 1).choose (a + d + 1) := by
  induction M generalizing a d with
  | zero => simp
  | succ M ihM =>
    induction a generalizing d with
    | zero =>
      simp only [add_zero, Nat.choose_zero_right, one_mul, zero_add]
      have hrec : ∀ K : ℕ, ∑ r ∈ Finset.range (K + 1), (K - r + d).choose d =
          (K + d + 1).choose (d + 1) := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
          have h1 : K + 1 + d = K + d + 1 := by omega
          rw [ih, h1, Nat.choose_succ_succ (K + d + 1) d, add_comm]
      exact hrec (M + 1)
    | succ a iha =>
      have hterm : ∀ r ∈ Finset.range (M + 2),
          (r + (a + 1)).choose (a + 1) * (M + 1 - r + d).choose d =
            ((r + a).choose a + (if r = 0 then 0 else (r - 1 + (a + 1)).choose (a + 1))) *
              (M + 1 - r + d).choose d := by
        intro r _
        cases r with
        | zero => simp
        | succ r =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have h1 : r + 1 + (a + 1) = (r + 1 + a) + 1 := by omega
          rw [h1, Nat.choose_succ_succ (r + 1 + a) a, add_comm ((r + 1 + a).choose a)]
          have h2 : r + 1 + a = r + (a + 1) := by omega
          rw [h2]; ring
      rw [Finset.sum_congr rfl hterm]
      simp_rw [add_mul]
      rw [Finset.sum_add_distrib]
      have hA : ∑ r ∈ Finset.range (M + 2), (r + a).choose a * (M + 1 - r + d).choose d =
          (M + 1 + a + d + 1).choose (a + d + 1) := iha d
      have hB : ∑ r ∈ Finset.range (M + 2),
          (if r = 0 then 0 else (r - 1 + (a + 1)).choose (a + 1)) * (M + 1 - r + d).choose d =
          (M + (a + 1) + d + 1).choose (a + 1 + d + 1) := by
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.succ_sub_succ_eq_sub]
        exact ihM (a + 1) d
      rw [hA, hB]
      have h3 : M + 1 + (a + 1) + d + 1 = (M + a + d + 2) + 1 := by omega
      have h4 : a + 1 + d + 1 = (a + d + 1) + 1 := by omega
      have h5 : M + 1 + a + d + 1 = M + a + d + 2 := by omega
      have h6 : M + (a + 1) + d + 1 = M + a + d + 2 := by omega
      rw [h3, h4, h5, h6, Nat.choose_succ_succ (M + a + d + 2) (a + d + 1)]

lemma completeSym_one_add {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (z : Fin (m + 1) → R) (b : ℕ),
      completeSym (fun a => 1 + z a) b =
        ∑ k ∈ Finset.range (b + 1), (m + b).choose (b - k) • completeSym z k
  | 0, z, b => by
    rw [completeSym_succ_var]
    simp only [completeSym_zero_var, zero_add]
    have hlhs : ∑ j ∈ Finset.range (b + 1), (1 + z 0) ^ j * (if b - j = 0 then 1 else 0) =
        (1 + z 0) ^ b := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro j hj hjb
        have hlt : j < b := by have := Finset.mem_range.mp hj; omega
        rw [ite_eq_right_iff.mpr (by omega), mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self b))).elim
    have hrhs : ∀ k ∈ Finset.range (b + 1),
        completeSym z k = z 0 ^ k := by
      intro k _
      rw [completeSym_succ_var]
      simp only [completeSym_zero_var]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j hj hjk
        have hlt : j < k := by have := Finset.mem_range.mp hj; omega
        rw [ite_eq_right_iff.mpr (by omega), mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim
    rw [hlhs, add_comm 1 (z 0), add_pow]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkb : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hrhs k hk, one_pow, mul_one, Nat.choose_symm hkb, nsmul_eq_mul, mul_comm]
  | m + 1, z, b => by
    rw [completeSym_succ_var]
    have hstep : ∀ j ∈ Finset.range (b + 1),
        (1 + z 0) ^ j * completeSym ((fun a => 1 + z a) ∘ Fin.succ) (b - j) =
          ∑ a ∈ Finset.range (j + 1), ∑ c ∈ Finset.range (b - j + 1),
            (j.choose a * (m + (b - j)).choose (b - j - c)) •
              (z 0 ^ a * completeSym (z ∘ Fin.succ) c) := by
      intro j _
      rw [show ((fun a => 1 + z a) ∘ Fin.succ) = fun a => 1 + z a.succ from rfl,
        completeSym_one_add (fun a => z a.succ) (b - j), add_comm 1 (z 0), add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      change z 0 ^ a * 1 ^ (j - a) * ↑(j.choose a) *
          ((m + (b - j)).choose (b - j - c) • completeSym (z ∘ Fin.succ) c) = _
      simp only [one_pow, mul_one, nsmul_eq_mul, Nat.cast_mul]
      ring
    rw [Finset.sum_congr rfl hstep]
    have hrhs : ∑ k ∈ Finset.range (b + 1), (m + 1 + b).choose (b - k) • completeSym z k =
        ∑ k ∈ Finset.range (b + 1), ∑ a ∈ Finset.range (k + 1),
          (m + 1 + b).choose (b - k) • (z 0 ^ a * completeSym (z ∘ Fin.succ) (k - a)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [completeSym_succ_var, Finset.smul_sum]
    rw [hrhs]
    -- Reindex both sides as sums over pairs `(a, c)` with `a + c ≤ b`.
    have hlhs_ac :
        ∑ j ∈ Finset.range (b + 1), ∑ a ∈ Finset.range (j + 1), ∑ c ∈ Finset.range (b - j + 1),
          (j.choose a * (m + (b - j)).choose (b - j - c)) •
            (z 0 ^ a * completeSym (z ∘ Fin.succ) c) =
        ∑ p ∈ (Finset.range (b + 1) ×ˢ Finset.range (b + 1)).filter (fun p => p.1 + p.2 ≤ b),
          (∑ r ∈ Finset.range (b - p.1 - p.2 + 1),
            (r + p.1).choose p.1 * (b - p.1 - p.2 - r + (m + p.2)).choose (m + p.2)) •
            (z 0 ^ p.1 * completeSym (z ∘ Fin.succ) p.2) := by
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij
        (fun q hq => ⟨(q.1.2, q.2), q.1.1 - q.1.2⟩) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter,
          Finset.mem_product] at hq ⊢
        omega
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hq₁ hq₂
        have h1 : (q₁.1.2, q₁.2) = (q₂.1.2, q₂.2) := congrArg Sigma.fst heq
        have ha : q₁.1.2 = q₂.1.2 := congrArg Prod.fst h1
        have hc : q₁.2 = q₂.2 := congrArg Prod.snd h1
        have hr : q₁.1.1 - q₁.1.2 = q₂.1.1 - q₂.1.2 := eq_of_heq (Sigma.mk.inj heq).2
        have hj : q₁.1.1 = q₂.1.1 := by omega
        rcases q₁ with ⟨⟨j₁, a₁⟩, c₁⟩; rcases q₂ with ⟨⟨j₂, a₂⟩, c₂⟩
        simp_all
      · intro t ht
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
        refine ⟨⟨⟨t.2 + t.1.1, t.1.1⟩, t.1.2⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · refine Sigma.ext rfl (heq_of_eq ?_); dsimp only; omega
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range] at hq
        have h1 : q.1.1 - q.1.2 + q.1.2 = q.1.1 := by omega
        have h2 : b - q.1.2 - q.2 - (q.1.1 - q.1.2) + (m + q.2) = m + (b - q.1.1) := by omega
        have h3 : m + q.2 ≤ m + (b - q.1.1) := by omega
        have h4 : m + (b - q.1.1) - (m + q.2) = b - q.1.1 - q.2 := by omega
        dsimp only
        rw [h1, h2, ← h4, Nat.choose_symm h3]
    rw [hlhs_ac]
    have hrhs_ac :
        ∑ k ∈ Finset.range (b + 1), ∑ a ∈ Finset.range (k + 1),
          (m + 1 + b).choose (b - k) • (z 0 ^ a * completeSym (z ∘ Fin.succ) (k - a)) =
        ∑ p ∈ (Finset.range (b + 1) ×ˢ Finset.range (b + 1)).filter (fun p => p.1 + p.2 ≤ b),
          (m + 1 + b).choose (b - (p.1 + p.2)) • (z 0 ^ p.1 * completeSym (z ∘ Fin.succ) p.2) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun q _ => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range] at hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hq₁ hq₂
        have ha : q₁.2 = q₂.2 := congrArg Prod.fst heq
        have hc : q₁.1 - q₁.2 = q₂.1 - q₂.2 := congrArg Prod.snd heq
        rcases q₁ with ⟨k₁, a₁⟩; rcases q₂ with ⟨k₂, a₂⟩
        simp only at ha hc hq₁ hq₂
        have hk : k₁ = k₂ := by omega
        subst hk; subst ha; rfl
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · ext <;> simp
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range] at hq
        have hka : q.2 + (q.1 - q.2) = q.1 := by omega
        rw [hka]
    rw [hrhs_ac]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rw [sum_choose_mul_choose (b - p.1 - p.2) p.1 (m + p.2)]
    have htop : b - p.1 - p.2 + p.1 + (m + p.2) + 1 = m + 1 + b := by omega
    have hbot : p.1 + (m + p.2) + 1 ≤ m + 1 + b := by omega
    have hsub : m + 1 + b - (p.1 + (m + p.2) + 1) = b - (p.1 + p.2) := by omega
    rw [htop, ← Nat.choose_symm hbot, hsub]

private lemma sum_alternating_choose_mul_choose :
    ∀ (p m d : ℕ),
      ∑ b ∈ Finset.range (p + 1),
        (-1 : ℚ) ^ (p - b) * (p.choose b : ℚ) * ((m + b).choose d : ℚ) =
        if p ≤ d then (m.choose (d - p) : ℚ) else 0
  | 0, m, d => by simp
  | p + 1, m, d => by
    have hsplit :
        ∑ b ∈ Finset.range (p + 2),
          (-1 : ℚ) ^ (p + 1 - b) * ((p + 1).choose b : ℚ) * ((m + b).choose d : ℚ) =
        ∑ b ∈ Finset.range (p + 1),
          (-1 : ℚ) ^ (p - b) * (p.choose b : ℚ) *
            (((m + b + 1).choose d : ℚ) - ((m + b).choose d : ℚ)) := by
      have h1 : ∑ b ∈ Finset.range (p + 2),
          (-1 : ℚ) ^ (p + 1 - b) * ((p + 1).choose b : ℚ) * ((m + b).choose d : ℚ) =
          (-1 : ℚ) ^ (p + 1) * ((m.choose d : ℚ)) +
          ∑ b ∈ Finset.range (p + 1),
            (-1 : ℚ) ^ (p - b) * (((p.choose b : ℚ) + (p.choose (b + 1) : ℚ)) *
              ((m + (b + 1)).choose d : ℚ)) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero,
          Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [h1]
      have h2 : ∑ b ∈ Finset.range (p + 1),
          (-1 : ℚ) ^ (p - b) * (((p.choose b : ℚ) + (p.choose (b + 1) : ℚ)) *
            ((m + (b + 1)).choose d : ℚ)) =
          ∑ b ∈ Finset.range (p + 1),
            (-1 : ℚ) ^ (p - b) * (p.choose b : ℚ) * ((m + b + 1).choose d : ℚ) +
          ∑ b ∈ Finset.range (p + 1),
            (-1 : ℚ) ^ (p - b) * (p.choose (b + 1) : ℚ) * ((m + (b + 1)).choose d : ℚ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => by
          rw [add_assoc m b 1]
          ring
      rw [h2]
      have h3 : (-1 : ℚ) ^ (p + 1) * (m.choose d : ℚ) +
          ∑ b ∈ Finset.range (p + 1),
            (-1 : ℚ) ^ (p - b) * (p.choose (b + 1) : ℚ) * ((m + (b + 1)).choose d : ℚ) =
          -(∑ b ∈ Finset.range (p + 1),
            (-1 : ℚ) ^ (p - b) * (p.choose b : ℚ) * ((m + b).choose d : ℚ)) := by
        rw [Finset.sum_range_succ (fun b => (-1 : ℚ) ^ (p - b) * (p.choose (b + 1) : ℚ) *
            ((m + (b + 1)).choose d : ℚ)) p]
        simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
        conv_rhs =>
          rw [Finset.sum_range_succ' (fun b => (-1 : ℚ) ^ (p - b) * (p.choose b : ℚ) *
            ((m + b).choose d : ℚ)) p]
        simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero, neg_add,
          ← Finset.sum_neg_distrib]
        conv_rhs => rw [add_comm]
        congr 1
        · rw [pow_succ]; ring
        · refine Finset.sum_congr rfl fun b hb => ?_
          have hbp : b < p := Finset.mem_range.mp hb
          have hexp : p - b = (p - (b + 1)) + 1 := by omega
          rw [hexp, pow_succ]; ring
      calc
        (-1 : ℚ) ^ (p + 1) * (m.choose d : ℚ) +
            (∑ b ∈ Finset.range (p + 1),
              (-1 : ℚ) ^ (p - b) * (p.choose b : ℚ) * ((m + b + 1).choose d : ℚ) +
            ∑ b ∈ Finset.range (p + 1),
              (-1 : ℚ) ^ (p - b) * (p.choose (b + 1) : ℚ) * ((m + (b + 1)).choose d : ℚ))
          = ∑ b ∈ Finset.range (p + 1),
              (-1 : ℚ) ^ (p - b) * (p.choose b : ℚ) * ((m + b + 1).choose d : ℚ) +
            ((-1 : ℚ) ^ (p + 1) * (m.choose d : ℚ) +
              ∑ b ∈ Finset.range (p + 1),
                (-1 : ℚ) ^ (p - b) * (p.choose (b + 1) : ℚ) * ((m + (b + 1)).choose d : ℚ)) := by
              ring
        _ = ∑ b ∈ Finset.range (p + 1),
              (-1 : ℚ) ^ (p - b) * (p.choose b : ℚ) * ((m + b + 1).choose d : ℚ) -
            ∑ b ∈ Finset.range (p + 1),
              (-1 : ℚ) ^ (p - b) * (p.choose b : ℚ) * ((m + b).choose d : ℚ) := by
              rw [h3, sub_eq_add_neg]
        _ = _ := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsplit]
    cases d with
    | zero =>
      simp
    | succ d =>
      have hdiff : ∀ b : ℕ,
          (((m + b + 1).choose (d + 1) : ℚ) - ((m + b).choose (d + 1) : ℚ)) =
            ((m + b).choose d : ℚ) := by
        intro b
        rw [Nat.choose_succ_succ (m + b) d, Nat.cast_add]
        ring
      simp_rw [hdiff]
      rw [sum_alternating_choose_mul_choose p m d]
      split_ifs with h1 h2
      · simp [Nat.succ_sub_succ_eq_sub]
      · omega
      · omega
      · rfl

/-- Pascal-shifted symmetric class `A(m, q) = ∑_{k ≤ q} C(m, q - k) • h_k(z)` in `EvenCohom g n`. -/
noncomputable def shiftSym {g n : ℕ} (z : Fin n → EvenCohom g n) (m : ℕ) (q : ℤ) : EvenCohom g n :=
  if 0 ≤ q then
    ∑ k ∈ Finset.range (q.toNat + 1), (m.choose (q.toNat - k) : ℚ) • hSym z k
  else 0

@[simp]
lemma shiftSym_of_neg {g n : ℕ} (z : Fin n → EvenCohom g n) (m : ℕ) {q : ℤ} (hq : q < 0) :
    shiftSym z m q = 0 := by
  unfold shiftSym
  rw [ite_eq_right_iff.mpr fun h => (not_le_of_gt hq h).elim]

lemma shiftSym_of_nonneg {g n : ℕ} (z : Fin n → EvenCohom g n) (m : ℕ) {q : ℤ} (hq : 0 ≤ q) :
    shiftSym z m q =
      ∑ k ∈ Finset.range (q.toNat + 1), (m.choose (q.toNat - k) : ℚ) • hSym z k := by
  unfold shiftSym
  rw [ite_eq_left_iff.mpr fun h => (h hq).elim]

lemma shiftSym_add_one {g n : ℕ} (z : Fin n → EvenCohom g n) (m : ℕ) (q : ℤ) :
    shiftSym z (m + 1) q = shiftSym z m q + shiftSym z m (q - 1) := by
  by_cases hq : q < 0
  · rw [shiftSym_of_neg z (m + 1) hq, shiftSym_of_neg z m hq, shiftSym_of_neg z m (by omega),
      add_zero]
  · have hq0 : 0 ≤ q := not_lt.mp hq
    by_cases hq1 : q = 0
    · subst hq1
      rw [shiftSym_of_nonneg z (m + 1) le_rfl, shiftSym_of_nonneg z m le_rfl,
        shiftSym_of_neg z m (by omega), add_zero]
      simp
    · have hqm : 0 ≤ q - 1 := by omega
      have htn : q.toNat = (q - 1).toNat + 1 := by omega
      rw [shiftSym_of_nonneg z (m + 1) hq0, shiftSym_of_nonneg z m hq0,
        shiftSym_of_nonneg z m hqm, htn]
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => arg 1; rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_smul]
      have hterm : ∀ k ∈ Finset.range ((q - 1).toNat + 1),
          ((m + 1).choose ((q - 1).toNat + 1 - k) : ℚ) • hSym z k =
            (m.choose ((q - 1).toNat + 1 - k) : ℚ) • hSym z k +
              (m.choose ((q - 1).toNat - k) : ℚ) • hSym z k := by
        intro k hk
        have hle : k ≤ (q - 1).toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : (q - 1).toNat + 1 - k = ((q - 1).toNat - k) + 1 := by omega
        rw [hsub, Nat.choose_succ_succ, Nat.cast_add, add_smul, add_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      abel

lemma shiftSym_add {g n : ℕ} (z : Fin n → EvenCohom g n) (m d : ℕ) (q : ℤ) :
    shiftSym z (m + d) q =
      ∑ a ∈ Finset.range (d + 1), (d.choose a : ℚ) • shiftSym z m (q - (a : ℤ)) := by
  induction d generalizing q with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, shiftSym_add_one, ih q, ih (q - 1)]
    have hsplit : ∑ a ∈ Finset.range (d + 2),
          ((d + 1).choose a : ℚ) • shiftSym z m (q - (a : ℤ)) =
        shiftSym z m q +
        ∑ a ∈ Finset.range (d + 1),
          ((d.choose a : ℚ) + (d.choose (a + 1) : ℚ)) • shiftSym z m (q - ((a + 1 : ℕ) : ℤ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, sub_zero, Nat.choose_zero_right, Nat.cast_one, one_smul,
        Nat.choose_succ_succ, Nat.cast_add]
      rw [add_comm]
    rw [hsplit]
    simp_rw [add_smul]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ (fun a => (d.choose (a + 1) : ℚ) •
        shiftSym z m (q - ((a + 1 : ℕ) : ℤ))) d]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_smul, add_zero]
    conv_lhs =>
      rw [Finset.sum_range_succ' (fun a => (d.choose a : ℚ) • shiftSym z m (q - (a : ℤ))) d]
    simp only [Nat.cast_zero, sub_zero, Nat.choose_zero_right, Nat.cast_one, one_smul]
    have hshift : ∀ a : ℕ, q - 1 - (a : ℤ) = q - ((a + 1 : ℕ) : ℤ) := fun a => by omega
    simp_rw [hshift]
    ring

/-- Exact alternating binomial-difference evaluation of `completeSym (1 + z)` via `shiftSym`. -/
lemma binomDiff_completeSym {g n : ℕ} (hn : 1 ≤ n) {z : Fin n → EvenCohom g n}
    (hz : ∀ a, (z a).HasMinDeg 2) (p : ℕ) (s : ℤ) (hs : 1 ≤ (n : ℤ) + s) :
    ∑ b : Fin (p + 1),
      ((-1 : ℚ) ^ (p - b.1) * (p.choose b.1 : ℚ)) •
        (if 0 ≤ (b.1 : ℤ) + s then
          completeSym (fun a => 1 + z a) ((b.1 : ℤ) + s).toNat else 0) =
      shiftSym z ((n : ℤ) + s - 1).toNat ((p : ℤ) + s) := by
  by_cases hps : (p : ℤ) + s < 0
  · rw [shiftSym_of_neg z _ hps]
    refine Finset.sum_eq_zero fun b _ => ?_
    have hbs : ¬ (0 ≤ (b.1 : ℤ) + s) := by have := b.2; omega
    rw [ite_eq_right_iff.mpr fun h => (hbs h).elim, smul_zero]
  · have hps0 : 0 ≤ (p : ℤ) + s := not_lt.mp hps
    set m : ℕ := ((n : ℤ) + s - 1).toNat
    have hm : (m : ℤ) = (n : ℤ) + s - 1 := by omega
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hterm : ∀ b : Fin (p + 1),
        (if 0 ≤ (b.1 : ℤ) + s then
          completeSym (fun a => 1 + z a) ((b.1 : ℤ) + s).toNat else 0) =
        ∑ k ∈ Finset.range (((p : ℤ) + s).toNat + 1),
          ((m + b.1).choose (n' + k) : ℚ) • hSym z k := by
      intro b
      split_ifs with hbs
      · rw [completeSym_one_add z ((b.1 : ℤ) + s).toNat]
        have hle_top : ((b.1 : ℤ) + s).toNat ≤ ((p : ℤ) + s).toNat := by have := b.2; omega
        have hsub : Finset.range (((b.1 : ℤ) + s).toNat + 1) ⊆
            Finset.range (((p : ℤ) + s).toNat + 1) :=
          Finset.range_mono (Nat.succ_le_succ hle_top)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hkb : k ≤ ((b.1 : ℤ) + s).toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have heq1 : n' + ((b.1 : ℤ) + s).toNat = m + b.1 := by omega
          have heq2 : n' + k ≤ m + b.1 := by omega
          have heq3 : m + b.1 - (n' + k) = ((b.1 : ℤ) + s).toNat - k := by omega
          rw [completeSym_eq_hSym hz k, ← Nat.cast_smul_eq_nsmul ℚ, heq1, ← heq3,
            Nat.choose_symm heq2]
        · intro k _ hnot
          have hkgt : ((b.1 : ℤ) + s).toNat < k := by
            simp only [Finset.mem_range, not_lt] at hnot; omega
          have hlt : m + b.1 < n' + k := by omega
          rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul]
      · symm
        refine Finset.sum_eq_zero fun k _ => ?_
        have hlt : m + b.1 < n' + k := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul]
    simp_rw [hterm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, shiftSym_of_nonneg z m hps0]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ ((p : ℤ) + s).toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_smul, Fin.sum_univ_eq_sum_range (fun b =>
        (-1 : ℚ) ^ (p - b) * (p.choose b : ℚ) * ((m + b).choose (n' + k) : ℚ)) (p + 1),
      sum_alternating_choose_mul_choose p m (n' + k)]
    congr 1
    split_ifs with hpd
    · have hle : n' + k - p ≤ m := by omega
      have hsub : m - (n' + k - p) = ((p : ℤ) + s).toNat - k := by omega
      rw [← Nat.choose_symm hle, hsub]
    · have hlt : m < ((p : ℤ) + s).toNat - k := by omega
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]

/-! ### 2. Recursive Flag-Bundle Pushforward and Exact Determinant Formula -/

/-- Recursive pushforward of `∏_{i < r} H_i^{p_i}` from the `r`-step quotient flag bundle
`X_r → C^n` down to `C^n`, expressed via `completeSym u`. -/
def flagPush {g n : ℕ} : (r : ℕ) → (Fin r → ℕ) → (Fin n → EvenCohom g n) → EvenCohom g n
  | 0, _, _ => 1
  | r + 1, p, u =>
      ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset.filter (fun S => S.card ≤ p (Fin.last r)),
        ((-1 : ℚ) ^ S.card) •
          (flagPush r (fun i => p i.castSucc + if i ∈ S then 1 else 0) u *
            completeSym u (p (Fin.last r) - S.card))

@[simp]
lemma flagPush_zero {g n : ℕ} (p : Fin 0 → ℕ) (u : Fin n → EvenCohom g n) :
    flagPush 0 p u = 1 := rfl

/-- Pushforward of the positively twisted Koszul class `∏_{i < r} (H_i - 1)^v` from `X_r`
down to `C^n`. -/
def koszulPush {g n : ℕ} (r v : ℕ) (u : Fin n → EvenCohom g n) : EvenCohom g n :=
  ∑ p : Fin r → Fin (v + 1),
    (∏ i : Fin r, (-1 : ℚ) ^ (v - (p i).1) * (v.choose (p i).1 : ℚ)) •
      flagPush r (fun i => (p i).1) u

private def koszulPushShift {g n : ℕ} (r v : ℕ) (sh : Fin r → ℕ)
    (u : Fin n → EvenCohom g n) : EvenCohom g n :=
  ∑ p : Fin r → Fin (v + 1),
    (∏ i : Fin r, (-1 : ℚ) ^ (v - (p i).1) * (v.choose (p i).1 : ℚ)) •
      flagPush r (fun i => (p i).1 + sh i) u

private lemma koszulPush_eq_shift_zero {g n : ℕ} (r v : ℕ) (u : Fin n → EvenCohom g n) :
    koszulPush r v u = koszulPushShift r v (fun _ => 0) u := by
  unfold koszulPush koszulPushShift
  refine Finset.sum_congr rfl fun p _ => by simp

/-- Column-shift Pieri determinant identity for expanding `∑_S (-1)^|S| det(f_i(j + 1_{i ∈ S}))`. -/
private lemma sum_powerset_det_shift {R : Type*} [CommRing R] {r : ℕ}
    (f : Fin r → ℤ → R) (h : ℕ → R) :
    ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
      ((-1 : ℤ) ^ S.card) •
        (Matrix.det (Matrix.of fun i j : Fin r =>
            f i ((j.1 : ℤ) + if i ∈ S then 1 else 0)) * h S.card) =
      Matrix.det (Matrix.of (Fin.snoc
        (fun i : Fin r => fun j : Fin (r + 1) => f i (j.1 : ℤ))
        (fun j : Fin (r + 1) => h (r - j.1)))) := by
  -- Compare coefficients of `X^k` in `det(f_i(j) + X * f_i(j + 1))` via an `(r+1)×(r+1)` matrix.
  set P : Polynomial R :=
    Matrix.det (Matrix.of fun i j : Fin r =>
      Polynomial.C (f i (j.1 : ℤ)) + Polynomial.X * Polynomial.C (f i ((j.1 : ℤ) + 1)))
  set N : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial R) :=
    Matrix.of (Fin.snoc
      (fun i : Fin r => fun j : Fin (r + 1) => Polynomial.C (f i (j.1 : ℤ)))
      (fun j : Fin (r + 1) => (-Polynomial.X) ^ (r - j.1)))
  set U : Matrix (Fin (r + 1)) (Fin (r + 1)) (Polynomial R) :=
    Matrix.of fun a b : Fin (r + 1) =>
      if a = b then 1 else if a.1 = b.1 + 1 then Polynomial.X else 0
  have hU_low : U.IsLowerTriangular := by
    intro a b hab
    have hlt : a.1 < b.1 := hab
    have h1 : a ≠ b := fun h => by subst h; omega
    have h2 : a.1 ≠ b.1 + 1 := by omega
    simp [U, h1, h2]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_low]
    exact Finset.prod_eq_one fun a _ => by simp [U]
  have hNU_last : ∀ j : Fin (r + 1),
      (N * U) (Fin.last r) j = if j = Fin.last r then 1 else 0 := by
    intro j
    rw [Matrix.mul_apply]
    by_cases hj : j = Fin.last r
    · subst hj
      rw [ite_eq_left_iff.mpr (fun h => (h rfl).elim), Finset.sum_eq_single (Fin.last r)]
      · simp [N, U]
      · intro a _ ha
        have h1 : a ≠ Fin.last r := ha
        have h2 : a.1 ≠ r + 1 := by have := a.2; omega
        simp [U, h1, h2]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [ite_eq_right_iff.mpr fun h => (hj h).elim]
      have hj_lt : j.1 < r := by
        have := j.2; have hne : j.1 ≠ r := fun h => hj (Fin.ext h); omega
      let j1 : Fin (r + 1) := ⟨j.1 + 1, by omega⟩
      have hjj1 : j ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j1] at this; omega
      have hsum2 : ∑ a : Fin (r + 1), N (Fin.last r) a * U a j =
          N (Fin.last r) j * U j j + N (Fin.last r) j1 * U j1 j := by
        rw [← Finset.sum_pair (f := fun a => N (Fin.last r) a * U a j) hjj1]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro a _ ha
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        have h1 : a ≠ j := ha.1
        have h2 : a.1 ≠ j.1 + 1 := fun h => ha.2 (Fin.ext h)
        simp [U, h1, h2]
      rw [hsum2]
      have hsub : r - j.1 = (r - j1.1) + 1 := by dsimp [j1]; omega
      simp only [N, U, Matrix.of_apply, Fin.snoc_last, ↓reduceIte, mul_one, hjj1.symm, j1]
      rw [hsub, pow_succ]
      ring
  have hNU_top : ∀ (i j : Fin r),
      (N * U) i.castSucc j.castSucc =
        Polynomial.C (f i (j.1 : ℤ)) + Polynomial.X * Polynomial.C (f i ((j.1 : ℤ) + 1)) := by
    intro i j
    rw [Matrix.mul_apply]
    let j1 : Fin (r + 1) := ⟨j.1 + 1, by omega⟩
    have hjj1 : j.castSucc ≠ j1 := fun h => by
      have := congrArg Fin.val h; dsimp [j1] at this; omega
    have hsum2 : ∑ a : Fin (r + 1), N i.castSucc a * U a j.castSucc =
        N i.castSucc j.castSucc * U j.castSucc j.castSucc + N i.castSucc j1 * U j1 j.castSucc := by
      rw [← Finset.sum_pair (f := fun a => N i.castSucc a * U a j.castSucc) hjj1]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      have h1 : a ≠ j.castSucc := ha.1
      have h2 : a.1 ≠ j.1 + 1 := fun h => ha.2 (Fin.ext h)
      simp [U, h1, h2]
    rw [hsum2]
    simp only [N, U, Matrix.of_apply, Fin.snoc_castSucc, ↓reduceIte, mul_one, hjj1.symm,
      Fin.val_castSucc, j1, Nat.cast_add, Nat.cast_one]
    ring
  have hdet_eq : N.det = P := by
    calc
      N.det = (N * U).det := by rw [Matrix.det_mul, hU_det, mul_one]
      _ = ∑ j : Fin (r + 1),
            (-1 : Polynomial R) ^ ((Fin.last r : ℕ) + (j : ℕ)) * (N * U) (Fin.last r) j *
              ((N * U).submatrix (Fin.last r).succAbove j.succAbove).det :=
            Matrix.det_succ_row (N * U) (Fin.last r)
      _ = (-1 : Polynomial R) ^ (r + r) * 1 *
            ((N * U).submatrix (Fin.last r).succAbove (Fin.last r).succAbove).det := by
          rw [Finset.sum_eq_single (Fin.last r)]
          · simp [hNU_last]
          · intro j _ hj; simp [hNU_last j, hj]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
      _ = P := by
          have hsign : (-1 : Polynomial R) ^ (r + r) = 1 := by
            rw [← two_mul, pow_mul]; norm_num
          rw [hsign, mul_one, one_mul]
          congr 1
          refine Matrix.ext fun i j => ?_
          simp only [Matrix.submatrix_apply, Fin.succAbove_last, Matrix.of_apply]
          exact hNU_top i j
  -- Expand `P` as a powerset sum in `Polynomial R` via Leibniz formula.
  have hP_exp : P = ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
      Polynomial.X ^ S.card * Polynomial.C (Matrix.det (Matrix.of fun i j : Fin r =>
        f i ((j.1 : ℤ) + if i ∈ S then 1 else 0))) := by
    simp only [P, Matrix.det_apply, map_sum, Matrix.of_apply]
    have hperm : ∀ σ : Equiv.Perm (Fin r),
        ∏ i : Fin r, (Polynomial.C (f (σ i) (i.1 : ℤ)) +
          Polynomial.X * Polynomial.C (f (σ i) ((i.1 : ℤ) + 1))) =
        ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
          Polynomial.X ^ S.card *
            ∏ i : Fin r, Polynomial.C (f (σ i) ((i.1 : ℤ) + if σ i ∈ S then 1 else 0)) := by
      intro σ
      have hcomm : ∏ i : Fin r, (Polynomial.C (f (σ i) (i.1 : ℤ)) +
            Polynomial.X * Polynomial.C (f (σ i) ((i.1 : ℤ) + 1))) =
          ∏ i : Fin r, (Polynomial.X * Polynomial.C (f (σ i) ((i.1 : ℤ) + 1)) +
            Polynomial.C (f (σ i) (i.1 : ℤ))) :=
        Finset.prod_congr rfl fun i _ => add_comm _ _
      rw [hcomm, Finset.prod_add]
      refine Finset.sum_bij (fun T _ => T.image σ) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
      · intro T₁ _ T₂ _ heq
        exact Finset.image_injective σ.injective heq
      · intro S _
        refine ⟨S.image σ.symm, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        ext x; simp [Finset.mem_image]
      · intro T _
        have hcard : (T.image σ).card = T.card := Finset.card_image_of_injective T σ.injective
        have h1 : ∏ i ∈ Finset.univ \ T, Polynomial.C (f (σ i) (i.1 : ℤ)) =
            ∏ i ∈ Finset.univ \ T,
              Polynomial.C (f (σ i) ((i.1 : ℤ) + if σ i ∈ T.image σ then 1 else 0)) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hnot : σ i ∉ T.image σ := by
            intro hmem
            obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
            have : j = i := σ.injective hji
            subst this; exact (Finset.mem_sdiff.mp hi).2 hj
          simp [hnot]
        have h2 : ∏ i ∈ T, (Polynomial.X * Polynomial.C (f (σ i) ((i.1 : ℤ) + 1))) =
            Polynomial.X ^ T.card *
              ∏ i ∈ T, Polynomial.C (f (σ i) ((i.1 : ℤ) + if σ i ∈ T.image σ then 1 else 0)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hmem : σ i ∈ T.image σ := Finset.mem_image_of_mem σ hi
          simp [hmem]
        rw [h1, h2, hcard]
        have hdisj : Disjoint T (Finset.univ \ T) := disjoint_sdiff_self_right
        have hunion : T ∪ (Finset.univ \ T) = Finset.univ := Finset.union_sdiff_of_subset
          (Finset.subset_univ T)
        rw [mul_assoc, ← Finset.prod_union hdisj, hunion]
    simp_rw [hperm, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul, map_mul, map_prod, mul_left_comm]
  -- Expand `N.det` along row `Fin.last r`.
  set M0 : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
    Matrix.of (Fin.snoc
      (fun i : Fin r => fun j : Fin (r + 1) => f i (j.1 : ℤ))
      (fun j : Fin (r + 1) => h (r - j.1)))
  have hN_exp : N.det = ∑ j : Fin (r + 1),
      Polynomial.X ^ (r - j.1) *
        Polynomial.C (M0.submatrix (Fin.last r).succAbove j.succAbove).det := by
    rw [Matrix.det_succ_row N (Fin.last r)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsubm : (N.submatrix (Fin.last r).succAbove j.succAbove).det =
        Polynomial.C (M0.submatrix (Fin.last r).succAbove j.succAbove).det := by
      rw [RingHom.map_det]
      congr 1
      refine Matrix.ext fun a b => ?_
      simp [N, M0, Fin.succAbove_last]
    rw [hsubm]
    simp only [N, Matrix.of_apply, Fin.snoc_last, Fin.val_last]
    have hneg : (-Polynomial.X : Polynomial R) ^ (r - j.1) =
        (-1 : Polynomial R) ^ (r - j.1) * Polynomial.X ^ (r - j.1) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hsign : (-1 : Polynomial R) ^ (r + j.1) * (-1 : Polynomial R) ^ (r - j.1) = 1 := by
      rw [← pow_add]
      have hev : r + j.1 + (r - j.1) = 2 * r := by have := j.2; omega
      rw [hev, pow_mul]; norm_num
    rw [hneg, ← mul_assoc, hsign, one_mul]
  -- Extract the `X^(r - j.1)` coefficient of `P = N.det` for each `j : Fin (r + 1)`.
  have hcoeff : ∀ j : Fin (r + 1),
      ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard (r - j.1),
        Matrix.det (Matrix.of fun i a : Fin r => f i ((a.1 : ℤ) + if i ∈ S then 1 else 0)) =
      (M0.submatrix (Fin.last r).succAbove j.succAbove).det := by
    intro j
    have hceq := congrArg (Polynomial.lcoeff R (r - j.1))
      (hP_exp.symm.trans (hdet_eq.symm.trans hN_exp))
    simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow_mul',
      Polynomial.coeff_C] at hceq
    have hlhs : ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
        (if S.card ≤ r - j.1 then if r - j.1 - S.card = 0 then
          Matrix.det (Matrix.of fun i a : Fin r => f i ((a.1 : ℤ) + if i ∈ S then 1 else 0))
          else 0 else 0) =
        ∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard (r - j.1),
          Matrix.det (Matrix.of fun i a : Fin r => f i ((a.1 : ℤ) + if i ∈ S then 1 else 0)) := by
      rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hcard : S.card = r - j.1
      · simp [hcard]
      · split_ifs <;> try omega
        · rfl
        · rfl
    have hrhs : ∑ b : Fin (r + 1),
        (if r - b.1 ≤ r - j.1 then if r - j.1 - (r - b.1) = 0 then
          (M0.submatrix (Fin.last r).succAbove b.succAbove).det else 0 else 0) =
        (M0.submatrix (Fin.last r).succAbove j.succAbove).det := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        have hne : r - b.1 ≠ r - j.1 := by
          have hb := b.2; have hj := j.2
          intro heq; apply hbj; exact Fin.ext (by omega)
        split_ifs <;> try omega
        · rfl
        · rfl
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    rw [hlhs, hrhs] at hceq
    exact hceq
  -- Assemble the Laplace expansion of `M0.det` along `Fin.last r`.
  rw [Matrix.det_succ_row M0 (Fin.last r)]
  have hpart :
      ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
        ((-1 : ℤ) ^ S.card) •
          (Matrix.det (Matrix.of fun i a : Fin r =>
              f i ((a.1 : ℤ) + if i ∈ S then 1 else 0)) * h S.card) =
      ∑ j : Fin (r + 1),
        ((-1 : ℤ) ^ (r - j.1)) •
          ((∑ S ∈ (Finset.univ : Finset (Fin r)).powersetCard (r - j.1),
            Matrix.det (Matrix.of fun i a : Fin r =>
              f i ((a.1 : ℤ) + if i ∈ S then 1 else 0))) * h (r - j.1)) := by
    simp_rw [Finset.sum_mul, Finset.smul_sum]
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp
      exact Finset.mem_powerset.mpr hp.1
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp₁ hp₂
      have hj : p₁.1 = p₂.1 := by
        have h1 := p₁.1.2; have h2 := p₂.1.2
        have hcard : r - p₁.1.1 = r - p₂.1.1 := by rw [← hp₁.2, ← hp₂.2, heq]
        exact Fin.ext (by omega)
      cases p₁; cases p₂; simp only at hj heq; subst hj; subst heq; rfl
    · intro S hS
      have hle : S.card ≤ r := by
        have := Finset.card_le_card (Finset.mem_powerset.mp hS)
        simpa using this
      refine ⟨⟨⟨r - S.card, by omega⟩, S⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      exact ⟨Finset.mem_powerset.mp hS, by omega⟩
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard] at hp
      rw [hp.2]
  rw [hpart]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcoeff j]
  simp only [M0, Matrix.of_apply, Fin.snoc_last, Fin.val_last, zsmul_eq_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  have hsign : (-1 : R) ^ (r - j.1) = (-1 : R) ^ (r + j.1) := by
    have h2 : r + j.1 = (r - j.1) + 2 * j.1 := by have := j.2; omega
    rw [h2, pow_add, pow_mul]; norm_num
  rw [hsign]; ring

private lemma koszulPushShift_eq_det {g n : ℕ} (hn : 1 ≤ n) {z : Fin n → EvenCohom g n}
    (hz : ∀ a, (z a).HasMinDeg 2) (v : ℕ) :
    ∀ (r : ℕ), r ≤ n → ∀ (sh : Fin r → ℕ),
      koszulPushShift r v sh (fun a => 1 + z a) =
        Matrix.det (Matrix.of fun i j : Fin r =>
          shiftSym z ((n : ℤ) - 1 + (sh i : ℤ) + (j.1 : ℤ) - (i.1 : ℤ)).toNat
            ((v : ℤ) + (sh i : ℤ) + (j.1 : ℤ) - (i.1 : ℤ)))
  | 0, _, _ => by
    unfold koszulPushShift
    rw [Fintype.sum_unique]
    simp
  | r + 1, hr, sh => by
    unfold koszulPushShift
    -- Split `p : Fin (r + 1) → Fin (v + 1)` into `(p_init : Fin r → Fin (v + 1), b : Fin (v + 1))`.
    have hsplit_fn :
        ∑ p : Fin (r + 1) → Fin (v + 1),
          (∏ i : Fin (r + 1), (-1 : ℚ) ^ (v - (p i).1) * (v.choose (p i).1 : ℚ)) •
            flagPush (r + 1) (fun i => (p i).1 + sh i) (fun a => 1 + z a) =
        ∑ p : Fin r → Fin (v + 1), ∑ b : Fin (v + 1),
          ((∏ i : Fin r, (-1 : ℚ) ^ (v - (p i).1) * (v.choose (p i).1 : ℚ)) *
            ((-1 : ℚ) ^ (v - b.1) * (v.choose b.1 : ℚ))) •
            flagPush (r + 1) (Fin.snoc (fun i => (p i).1 + sh i.castSucc) (b.1 + sh (Fin.last r)))
              (fun a => 1 + z a) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun p _ => (fun i => p i.castSucc, p (Fin.last r))) ?_ ?_ ?_ ?_
      · intro _ _; simp
      · intro p₁ _ p₂ _ heq
        funext i
        refine Fin.lastCases ?_ ?_ i
        · exact congrArg Prod.snd heq
        · intro j; exact congrFun (congrArg Prod.fst heq) j
      · intro q _
        refine ⟨Fin.snoc q.1 q.2, Finset.mem_univ _, ?_⟩
        ext i <;> simp
      · intro p _
        rw [Fin.prod_univ_castSucc]
        congr 1
        refine congrArg (fun f => flagPush (r + 1) f (fun a => 1 + z a)) ?_
        funext i
        refine Fin.lastCases (by simp) (fun j => by simp) i
    rw [hsplit_fn]
    -- Expand `flagPush (r + 1)` using `Finset.sum_filter` to decouple `S` from `b`.
    have hstep : ∀ (p : Fin r → Fin (v + 1)) (b : Fin (v + 1)),
        flagPush (r + 1) (Fin.snoc (fun i => (p i).1 + sh i.castSucc) (b.1 + sh (Fin.last r)))
          (fun a => 1 + z a) =
        ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
          ((-1 : ℚ) ^ S.card) •
            (flagPush r (fun i => (p i).1 + (sh i.castSucc + if i ∈ S then 1 else 0))
              (fun a => 1 + z a) *
              (if 0 ≤ (b.1 : ℤ) + ((sh (Fin.last r) : ℤ) - (S.card : ℤ)) then
                completeSym (fun a => 1 + z a)
                  ((b.1 : ℤ) + ((sh (Fin.last r) : ℤ) - (S.card : ℤ))).toNat
              else 0)) := by
      intro p b
      conv_lhs => unfold flagPush
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hle : S.card ≤ b.1 + sh (Fin.last r)
      · have h0 : 0 ≤ (b.1 : ℤ) + ((sh (Fin.last r) : ℤ) - (S.card : ℤ)) := by omega
        have htn : ((b.1 : ℤ) + ((sh (Fin.last r) : ℤ) - (S.card : ℤ))).toNat =
            b.1 + sh (Fin.last r) - S.card := by omega
        rw [ite_eq_left_iff.mpr fun h => (h hle).elim, ite_eq_left_iff.mpr fun h => (h h0).elim,
          htn]
        congr 2
        refine congrArg (fun f => flagPush r f (fun a => 1 + z a)) ?_
        funext i; omega
      · have h0 : ¬ (0 ≤ (b.1 : ℤ) + ((sh (Fin.last r) : ℤ) - (S.card : ℤ))) := by omega
        rw [ite_eq_right_iff.mpr fun h => (hle h).elim, ite_eq_right_iff.mpr fun h => (h0 h).elim,
          mul_zero, smul_zero]
    simp_rw [hstep, Finset.smul_sum]
    -- Swap `∑ p`, `∑ b`, and `∑ S` so `∑ S` is outermost.
    calc
      ∑ p : Fin r → Fin (v + 1), ∑ b : Fin (v + 1),
          ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
            ((∏ i : Fin r, (-1 : ℚ) ^ (v - (p i).1) * (v.choose (p i).1 : ℚ)) *
              ((-1 : ℚ) ^ (v - b.1) * (v.choose b.1 : ℚ))) •
              ((-1 : ℚ) ^ S.card) •
                (flagPush r (fun i => (p i).1 + (sh i.castSucc + if i ∈ S then 1 else 0))
                    (fun a => 1 + z a) *
                  (if 0 ≤ (b.1 : ℤ) + ((sh (Fin.last r) : ℤ) - (S.card : ℤ)) then
                    completeSym (fun a => 1 + z a)
                      ((b.1 : ℤ) + ((sh (Fin.last r) : ℤ) - (S.card : ℤ))).toNat
                  else 0))
        = ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
            ((-1 : ℚ) ^ S.card) •
              (koszulPushShift r v (fun i => sh i.castSucc + if i ∈ S then 1 else 0)
                  (fun a => 1 + z a) *
                ∑ b : Fin (v + 1),
                  ((-1 : ℚ) ^ (v - b.1) * (v.choose b.1 : ℚ)) •
                    (if 0 ≤ (b.1 : ℤ) + ((sh (Fin.last r) : ℤ) - (S.card : ℤ)) then
                      completeSym (fun a => 1 + z a)
                        ((b.1 : ℤ) + ((sh (Fin.last r) : ℤ) - (S.card : ℤ))).toNat
                    else 0)) := by
          conv_lhs =>
            arg 2; ext p; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ => ?_
          unfold koszulPushShift
          rw [Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [smul_mul_smul_comm, smul_smul, smul_smul]
          congr 1; ring
      _ = ∑ S ∈ (Finset.univ : Finset (Fin r)).powerset,
            ((-1 : ℤ) ^ S.card) •
              (Matrix.det (Matrix.of fun i j : Fin r =>
                  shiftSym z
                    ((n : ℤ) - 1 + (sh i.castSucc : ℤ) - (i.1 : ℤ) +
                      ((j.1 : ℤ) + if i ∈ S then 1 else 0)).toNat
                    ((v : ℤ) + (sh i.castSucc : ℤ) - (i.1 : ℤ) +
                      ((j.1 : ℤ) + if i ∈ S then 1 else 0))) *
                shiftSym z
                  ((n : ℤ) + ((sh (Fin.last r) : ℤ) - (S.card : ℤ)) - 1).toNat
                  ((v : ℤ) + ((sh (Fin.last r) : ℤ) - (S.card : ℤ)))) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          have hScard : S.card ≤ r := by
            have := Finset.card_le_card (Finset.mem_powerset.mp hS); simpa using this
          rw [koszulPushShift_eq_det hn hz v r (by omega),
            binomDiff_completeSym hn hz v ((sh (Fin.last r) : ℤ) - (S.card : ℤ)) (by omega)]
          rw [← Int.cast_smul_eq_zsmul ℚ]
          simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
          refine congrArg (_ • ·) (congrArg (· * _) (congrArg Matrix.det ?_))
          refine Matrix.ext fun i j => ?_
          simp only [Matrix.of_apply]
          refine congrArg₂ (shiftSym z) ?_ ?_
          · congr 1; split_ifs <;> push_cast <;> ring
          · split_ifs <;> push_cast <;> ring
      _ = _ := by
          rw [sum_powerset_det_shift
            (fun (i : Fin r) (t : ℤ) =>
              shiftSym z ((n : ℤ) - 1 + (sh i.castSucc : ℤ) - (i.1 : ℤ) + t).toNat
                ((v : ℤ) + (sh i.castSucc : ℤ) - (i.1 : ℤ) + t))
            (fun k : ℕ =>
              shiftSym z ((n : ℤ) + ((sh (Fin.last r) : ℤ) - (k : ℤ)) - 1).toNat
                ((v : ℤ) + ((sh (Fin.last r) : ℤ) - (k : ℤ))))]
          congr 1
          refine Matrix.ext fun i j => ?_
          simp only [Matrix.of_apply]
          refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last, Fin.val_last]
            have h1 : ((r - j.1 : ℕ) : ℤ) = (r : ℤ) - (j.1 : ℤ) := by have := j.2; omega
            refine congrArg₂ (shiftSym z) ?_ ?_
            · congr 1; omega
            · omega
          · intro i'
            simp only [Fin.snoc_castSucc, Fin.val_castSucc]
            refine congrArg₂ (shiftSym z) ?_ ?_
            · congr 1; ring
            · ring

/-- Exact determinantal formula for `koszulPush r v (1 + z)`:
`koszulPush r v (1 + z) = det_{i, j} shiftSym z (n - r) (v + j - i)`. -/
theorem koszulPush_eq_det {g n : ℕ} (hn : 1 ≤ n) {z : Fin n → EvenCohom g n}
    (hz : ∀ a, (z a).HasMinDeg 2) {r : ℕ} (hr : r ≤ n) (v : ℕ) :
    koszulPush r v (fun a => 1 + z a) =
      Matrix.det (Matrix.of fun i j : Fin r =>
        shiftSym z (n - r) ((v : ℤ) + (j.1 : ℤ) - (i.1 : ℤ))) := by
  rw [koszulPush_eq_shift_zero, koszulPushShift_eq_det hn hz v r hr (fun _ => 0)]
  -- Factor `M = L * M2 * R` with unit upper triangular Pascal matrices `L` and `R`.
  set M2 : Matrix (Fin r) (Fin r) (EvenCohom g n) :=
    Matrix.of fun i j : Fin r => shiftSym z (n - r) ((v : ℤ) + (j.1 : ℤ) - (i.1 : ℤ))
  set M1 : Matrix (Fin r) (Fin r) (EvenCohom g n) :=
    Matrix.of fun i j : Fin r => shiftSym z (n - 1 - i.1) ((v : ℤ) + (j.1 : ℤ) - (i.1 : ℤ))
  set L : Matrix (Fin r) (Fin r) (EvenCohom g n) :=
    Matrix.of fun i k : Fin r =>
      if i.1 ≤ k.1 then ((r - 1 - i.1).choose (k.1 - i.1) : ℚ) • (1 : EvenCohom g n) else 0
  set R : Matrix (Fin r) (Fin r) (EvenCohom g n) :=
    Matrix.of fun k j : Fin r =>
      if k.1 ≤ j.1 then (j.1.choose k.1 : ℚ) • (1 : EvenCohom g n) else 0
  have hL_tri : L.IsUpperTriangular := by
    intro i k hki
    have hnot : ¬ (i ≤ k) := not_le_of_gt hki
    simp [L, hnot]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hL_tri]
    exact Finset.prod_eq_one fun i _ => by simp [L]
  have hR_tri : R.IsUpperTriangular := by
    intro k j hjk
    have hnot : ¬ (k ≤ j) := not_le_of_gt hjk
    simp [R, hnot]
  have hR_det : R.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hR_tri]
    exact Finset.prod_eq_one fun j _ => by simp [R]
  have hLM2 : L * M2 = M1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [L, M2, M1, Matrix.of_apply]
    have hsum : ∑ k : Fin r,
        (if i.1 ≤ k.1 then ((r - 1 - i.1).choose (k.1 - i.1) : ℚ) • (1 : EvenCohom g n) else 0) *
          shiftSym z (n - r) ((v : ℤ) + (j.1 : ℤ) - (k.1 : ℤ)) =
        ∑ a ∈ Finset.range (r - 1 - i.1 + 1),
          ((r - 1 - i.1).choose a : ℚ) •
            shiftSym z (n - r) (((v : ℤ) + (j.1 : ℤ) - (i.1 : ℤ)) - (a : ℤ)) := by
      have hfilt : ∑ k : Fin r,
          (if i.1 ≤ k.1 then ((r - 1 - i.1).choose (k.1 - i.1) : ℚ) • (1 : EvenCohom g n) else 0) *
            shiftSym z (n - r) ((v : ℤ) + (j.1 : ℤ) - (k.1 : ℤ)) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin r => i.1 ≤ k.1),
            ((r - 1 - i.1).choose (k.1 - i.1) : ℚ) •
              shiftSym z (n - r) ((v : ℤ) + (j.1 : ℤ) - (k.1 : ℤ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      rw [hfilt]
      refine Finset.sum_bij (fun k _ => k.1 - i.1) ?_ ?_ ?_ ?_
      · intro k hk
        have hik := (Finset.mem_filter.mp hk).2
        have hkr := k.2; simp only [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        exact Fin.ext (by omega)
      · intro a ha
        have har : a ≤ r - 1 - i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hir := i.2
        refine ⟨⟨i.1 + a, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · dsimp only; omega
      · intro k hk
        have hik := (Finset.mem_filter.mp hk).2
        exact congrArg (_ • ·) (congrArg (shiftSym z (n - r)) (by omega))
    rw [hsum, ← shiftSym_add z (n - r) (r - 1 - i.1)]
    have hidx : n - r + (r - 1 - i.1) = n - 1 - i.1 := by have := i.2; omega
    rw [hidx]
  have hM1R : M1 * R = Matrix.of fun i j : Fin r =>
      shiftSym z ((n : ℤ) - 1 + 0 + (j.1 : ℤ) - (i.1 : ℤ)).toNat
        ((v : ℤ) + 0 + (j.1 : ℤ) - (i.1 : ℤ)) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [M1, R, Matrix.of_apply, add_zero]
    have hsum : ∑ k : Fin r,
        shiftSym z (n - 1 - i.1) ((v : ℤ) + (k.1 : ℤ) - (i.1 : ℤ)) *
          (if k.1 ≤ j.1 then (j.1.choose k.1 : ℚ) • (1 : EvenCohom g n) else 0) =
        ∑ a ∈ Finset.range (j.1 + 1),
          (j.1.choose a : ℚ) •
            shiftSym z (n - 1 - i.1) (((v : ℤ) + (j.1 : ℤ) - (i.1 : ℤ)) - (a : ℤ)) := by
      have hfilt : ∑ k : Fin r,
          shiftSym z (n - 1 - i.1) ((v : ℤ) + (k.1 : ℤ) - (i.1 : ℤ)) *
            (if k.1 ≤ j.1 then (j.1.choose k.1 : ℚ) • (1 : EvenCohom g n) else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.1 ≤ j.1),
            (j.1.choose k.1 : ℚ) •
              shiftSym z (n - 1 - i.1) ((v : ℤ) + (k.1 : ℤ) - (i.1 : ℤ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      rw [hfilt]
      refine Finset.sum_bij (fun k _ => j.1 - k.1) ?_ ?_ ?_ ?_
      · intro k hk
        have hkj := (Finset.mem_filter.mp hk).2
        simp only [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1 := (Finset.mem_filter.mp hk₁).2
        have h2 := (Finset.mem_filter.mp hk₂).2
        exact Fin.ext (by omega)
      · intro a ha
        have haj : a ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hjr := j.2
        refine ⟨⟨j.1 - a, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · dsimp only; omega
      · intro k hk
        have hkj := (Finset.mem_filter.mp hk).2
        rw [Nat.choose_symm hkj]
        exact congrArg (_ • ·) (congrArg (shiftSym z (n - 1 - i.1)) (by omega))
    rw [hsum, ← shiftSym_add z (n - 1 - i.1) j.1]
    have hidx : n - 1 - i.1 + j.1 = ((n : ℤ) - 1 + (j.1 : ℤ) - (i.1 : ℤ)).toNat := by
      have := i.2; omega
    rw [hidx]
  simp only [Nat.cast_zero]
  rw [← hM1R, ← hLM2, Matrix.det_mul, Matrix.det_mul, hL_det, hR_det, one_mul, mul_one]

/-! ### 3. Leading-Degree Extraction to the Brill–Noether Determinant -/

/-- The `r × r` Brill–Noether determinantal class `det_{i, j} h_{s + j - i}(chernRoot g n r)`
in `EvenCohom g n`. -/
noncomputable def brillNoetherDet (g n r s : ℕ) : EvenCohom g n :=
  Matrix.det (Matrix.of fun i j : Fin r =>
    if 0 ≤ (s : ℤ) + (j.1 : ℤ) - (i.1 : ℤ) then
      hSym (chernRoot g n r) ((s : ℤ) + (j.1 : ℤ) - (i.1 : ℤ)).toNat
    else 0)

private lemma expNilp_sub_one_hasMinDeg {g n : ℕ} {x : EvenCohom g n} (hx : x.HasMinDeg 2) :
    (expNilp x - 1).HasMinDeg 2 := by
  by_cases hn : n = 0
  · subst hn
    have h0 : expNilp x - 1 = 0 := by simp [expNilp_eq]
    rw [h0]; exact HasMinDeg.zero 2
  · have heq : expNilp x - 1 =
        ∑ k ∈ (Finset.range (n + 1)).filter (1 ≤ ·), ((k.factorial : ℚ)⁻¹) • x ^ k := by
      rw [expNilp_eq, Finset.sum_range_succ']
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
        add_sub_cancel_right]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
      · intro k₁ _ k₂ _ h; omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [heq]
    refine HasMinDeg.sum fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_filter.mp hk).2
    refine HasMinDeg.smul _ ?_
    intro u hu
    have hle := (hx.pow k) u hu
    omega

private lemma expNilp_sub_one_sub_hasMinDeg {g n : ℕ} {x : EvenCohom g n} (hx : x.HasMinDeg 2) :
    (expNilp x - 1 - x).HasMinDeg 4 := by
  by_cases hn : n ≤ 1
  · have h1 : expNilp x - 1 - x = 0 := by
      cases n with
      | zero =>
        rw [expNilp_eq]
        have hx0 : x = 0 := eq_zero_of_hasMinDeg_gt (by omega) hx
        simp [hx0]
      | succ n' =>
        have hn' : n' = 0 := by omega
        subst hn'
        rw [expNilp_eq, Finset.sum_range_succ, Finset.sum_range_one]
        simp
    rw [h1]; exact HasMinDeg.zero 4
  · have heq : expNilp x - 1 - x =
        ∑ k ∈ (Finset.range (n + 1)).filter (2 ≤ ·), ((k.factorial : ℚ)⁻¹) • x ^ k := by
      rw [expNilp_eq]
      have hsplit : Finset.range (n + 1) = {0, 1} ∪ (Finset.range (n + 1)).filter (2 ≤ ·) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_filter]; omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) ((Finset.range (n + 1)).filter (2 ≤ ·)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        have := (Finset.mem_filter.mp h2).2; omega
      conv_lhs => rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by omega)]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one,
        pow_one]
      abel
    rw [heq]
    refine HasMinDeg.sum fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_filter.mp hk).2
    refine HasMinDeg.smul _ ?_
    intro u hu
    have hle := (hx.pow k) u hu
    omega

private lemma pow_sub_pow_hasMinDeg {g n : ℕ} {x y : EvenCohom g n}
    (hx : x.HasMinDeg 2) (hy : y.HasMinDeg 2) (hxy : (x - y).HasMinDeg 4) :
    ∀ k : ℕ, (x ^ k - y ^ k).HasMinDeg (2 * k + 2)
  | 0 => by simp only [mul_zero, zero_add, pow_zero, sub_self]; exact HasMinDeg.zero 2
  | k + 1 => by
    have hdecomp : x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) := by ring
    rw [hdecomp]
    have h1 : ((x - y) * x ^ k).HasMinDeg (2 * (k + 1) + 2) := by
      have := hxy.mul (hx.pow k)
      intro u hu; have := this u hu; omega
    have h2 : (y * (x ^ k - y ^ k)).HasMinDeg (2 * (k + 1) + 2) := by
      have := hy.mul (pow_sub_pow_hasMinDeg hx hy hxy k)
      intro u hu; have := this u hu; omega
    exact h1.add h2

private lemma hSym_sub_hasMinDeg {g n : ℕ} {x y : Fin n → EvenCohom g n}
    (hx : ∀ a, (x a).HasMinDeg 2) (hy : ∀ a, (y a).HasMinDeg 2)
    (hxy : ∀ a, (x a - y a).HasMinDeg 4) (k : ℕ) :
    (hSym x k - hSym y k).HasMinDeg (2 * k + 2) := by
  rw [← completeSym_eq_hSym hx k, ← completeSym_eq_hSym hy k]
  unfold completeSym
  rw [← Finset.sum_sub_distrib]
  refine HasMinDeg.sum fun e he => ?_
  have hsum : ∑ a : Fin n, (e a).1 = k := (Finset.mem_filter.mp he).2
  have hprod_diff : ∀ s : Finset (Fin n),
      (∏ a ∈ s, x a ^ (e a).1 - ∏ a ∈ s, y a ^ (e a).1).HasMinDeg (2 * ∑ a ∈ s, (e a).1 + 2) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, sub_self, Finset.sum_empty, mul_zero, zero_add]
      exact HasMinDeg.zero 2
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have hdecomp : x a ^ (e a).1 * ∏ b ∈ s, x b ^ (e b).1 -
          y a ^ (e a).1 * ∏ b ∈ s, y b ^ (e b).1 =
          (x a ^ (e a).1 - y a ^ (e a).1) * ∏ b ∈ s, x b ^ (e b).1 +
          y a ^ (e a).1 * (∏ b ∈ s, x b ^ (e b).1 - ∏ b ∈ s, y b ^ (e b).1) := by ring
      rw [hdecomp]
      have hpx : (∏ b ∈ s, x b ^ (e b).1).HasMinDeg (2 * ∑ b ∈ s, (e b).1) := by
        clear ih hdecomp ha
        induction s using Finset.induction with
        | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty, mul_zero]
          intro u _; exact Nat.zero_le _
        | insert b t hb iht =>
          rw [Finset.prod_insert hb, Finset.sum_insert hb, mul_add]
          have hba : (x b ^ (e b).1).HasMinDeg (2 * (e b).1) := by
            simpa [mul_comm] using (hx b).pow (e b).1
          exact hba.mul iht
      have h1 : ((x a ^ (e a).1 - y a ^ (e a).1) * ∏ b ∈ s, x b ^ (e b).1).HasMinDeg
          (2 * ((e a).1 + ∑ b ∈ s, (e b).1) + 2) := by
        have := (pow_sub_pow_hasMinDeg (hx a) (hy a) (hxy a) (e a).1).mul hpx
        intro u hu; have := this u hu; omega
      have h2 : (y a ^ (e a).1 * (∏ b ∈ s, x b ^ (e b).1 - ∏ b ∈ s, y b ^ (e b).1)).HasMinDeg
          (2 * ((e a).1 + ∑ b ∈ s, (e b).1) + 2) := by
        have := ((hy a).pow (e a).1).mul ih
        intro u hu; have := this u hu; omega
      exact h1.add h2
  simpa [hsum] using hprod_diff Finset.univ

private lemma shiftSym_hasMinDeg_entry {g n : ℕ} {z : Fin n → EvenCohom g n}
    (hz : ∀ a, (z a).HasMinDeg 2) (m : ℕ) (t : ℤ) :
    (shiftSym z m ((m : ℤ) + t)).HasMinDeg (2 * t.toNat) := by
  by_cases h0 : (m : ℤ) + t < 0
  · rw [shiftSym_of_neg z m h0]; exact HasMinDeg.zero _
  · rw [shiftSym_of_nonneg z m (not_lt.mp h0)]
    refine HasMinDeg.sum fun k hk => ?_
    by_cases hle : ((m : ℤ) + t).toNat - k ≤ m
    · have hkge : t.toNat ≤ k := by omega
      refine HasMinDeg.smul _ ?_
      intro u hu
      have h := hSym_hasMinDeg hz k u hu
      omega
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp hle), Nat.cast_zero, zero_smul]
      exact HasMinDeg.zero _

private lemma shiftSym_sub_hSym_hasMinDeg {g n : ℕ} {z c : Fin n → EvenCohom g n}
    (hz : ∀ a, (z a).HasMinDeg 2) (hc : ∀ a, (c a).HasMinDeg 2)
    (hzc : ∀ a, (z a - c a).HasMinDeg 4) (m : ℕ) {t : ℤ} (ht : 0 ≤ t) :
    (shiftSym z m ((m : ℤ) + t) - hSym c t.toNat).HasMinDeg (2 * t.toNat + 2) := by
  have h0 : 0 ≤ (m : ℤ) + t := by omega
  rw [shiftSym_of_nonneg z m h0]
  have hmem : t.toNat ∈ Finset.range (((m : ℤ) + t).toNat + 1) := by
    rw [Finset.mem_range]; omega
  rw [← Finset.add_sum_erase _ _ hmem]
  have hdiag : ((m : ℤ) + t).toNat - t.toNat = m := by omega
  rw [hdiag, Nat.choose_self, Nat.cast_one, one_smul, add_sub_right_comm]
  refine (hSym_sub_hasMinDeg hz hc hzc t.toNat).add (HasMinDeg.sum fun k hk => ?_)
  have hkne : k ≠ t.toNat := Finset.ne_of_mem_erase hk
  by_cases hle : ((m : ℤ) + t).toNat - k ≤ m
  · have hkgt : t.toNat < k := by omega
    refine HasMinDeg.smul _ ?_
    intro u hu
    have h := hSym_hasMinDeg hz k u hu
    omega
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hle), Nat.cast_zero, zero_smul]
    exact HasMinDeg.zero _

/-- Leading-degree extraction: for `v = n - r + s` and `r ≤ n`, `koszulPush r v (expNilp ∘ c)`
has `HasMinDeg (2 * r * s)` and differs from `brillNoetherDet g n r s` by a class of
`HasMinDeg (2 * r * s + 2)`. -/
theorem koszulPush_sub_brillNoetherDet_hasMinDeg {g n r s : ℕ} (hn : 1 ≤ n) (hr : r ≤ n) :
    (koszulPush r (n - r + s) (fun a => expNilp (chernRoot g n r a))).HasMinDeg (2 * r * s) ∧
    (koszulPush r (n - r + s) (fun a => expNilp (chernRoot g n r a)) -
      brillNoetherDet g n r s).HasMinDeg (2 * r * s + 2) := by
  set c : Fin n → EvenCohom g n := chernRoot g n r
  set z : Fin n → EvenCohom g n := fun a => expNilp (c a) - 1
  have hc : ∀ a, (c a).HasMinDeg 2 := fun a => hasMinDeg_chernRootGen g n _ a
  have hz : ∀ a, (z a).HasMinDeg 2 := fun a => expNilp_sub_one_hasMinDeg (hc a)
  have hzc : ∀ a, (z a - c a).HasMinDeg 4 := fun a => expNilp_sub_one_sub_hasMinDeg (hc a)
  have hexp : (fun a => expNilp (c a)) = fun a => 1 + z a := by
    funext a; dsimp [z]; ring
  rw [hexp, koszulPush_eq_det hn hz hr (n - r + s)]
  set A : Matrix (Fin r) (Fin r) (EvenCohom g n) :=
    Matrix.of fun i j : Fin r => shiftSym z (n - r) (((n - r + s : ℕ) : ℤ) + (j.1 : ℤ) - (i.1 : ℤ))
  set B : Matrix (Fin r) (Fin r) (EvenCohom g n) :=
    Matrix.of fun i j : Fin r =>
      if 0 ≤ (s : ℤ) + (j.1 : ℤ) - (i.1 : ℤ) then
        hSym c ((s : ℤ) + (j.1 : ℤ) - (i.1 : ℤ)).toNat
      else 0
  have hA_deg : ∀ i j : Fin r, (A i j).HasMinDeg (2 * ((s : ℤ) + (j.1 : ℤ) - (i.1 : ℤ)).toNat) := by
    intro i j
    have heq : (((n - r + s : ℕ) : ℤ) + (j.1 : ℤ) - (i.1 : ℤ)) =
        ((n - r : ℕ) : ℤ) + ((s : ℤ) + (j.1 : ℤ) - (i.1 : ℤ)) := by omega
    change (shiftSym z (n - r) _).HasMinDeg _
    rw [heq]
    exact shiftSym_hasMinDeg_entry hz (n - r) ((s : ℤ) + (j.1 : ℤ) - (i.1 : ℤ))
  have hB_deg : ∀ i j : Fin r, (B i j).HasMinDeg (2 * ((s : ℤ) + (j.1 : ℤ) - (i.1 : ℤ)).toNat) := by
    intro i j
    simp only [B, Matrix.of_apply]
    split_ifs with h0
    · exact hSym_hasMinDeg hc _
    · exact HasMinDeg.zero _
  have hsum_idx : ∀ σ : Equiv.Perm (Fin r),
      ∑ i : Fin r, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)) = (r : ℤ) * (s : ℤ) := by
    intro σ
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hperm : ∑ i : Fin r, ((σ i).1 : ℤ) = ∑ i : Fin r, (i.1 : ℤ) :=
      Equiv.sum_comp σ (fun i : Fin r => (i.1 : ℤ))
    rw [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  have hprod_deg : ∀ (σ : Equiv.Perm (Fin r)) (S : Finset (Fin r))
      (f : Fin r → EvenCohom g n),
      (∀ i, (f i).HasMinDeg (2 * ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat)) →
      (∏ i ∈ S, f i).HasMinDeg
        (∑ i ∈ S, 2 * ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat) := by
    intro σ S f hf
    induction S using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      intro u _; exact Nat.zero_le _
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (hf a).mul ih
  have hsum_ge : ∀ σ : Equiv.Perm (Fin r),
      2 * r * s ≤ ∑ i : Fin r, 2 * ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat := by
    intro σ
    have h1 : (r : ℤ) * (s : ℤ) ≤
        ((∑ i : Fin r, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_sum, ← hsum_idx σ]
      exact Finset.sum_le_sum fun i _ => Int.self_le_toNat _
    have h2 : ∑ i : Fin r, 2 * ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat =
        2 * ∑ i : Fin r, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat := by
      rw [Finset.mul_sum]
    have h1' : r * s ≤ ∑ i : Fin r, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat := by
      exact_mod_cast h1
    rw [h2, mul_assoc]; omega
  constructor
  · rw [Matrix.det_apply]
    refine HasMinDeg.sum fun σ _ => ?_
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ]
    refine HasMinDeg.smul _ ?_
    have h := hprod_deg σ Finset.univ (fun i => A (σ i) i) (fun i => hA_deg (σ i) i)
    intro u hu
    exact le_trans (hsum_ge σ) (h u hu)
  · change (A.det - B.det).HasMinDeg (2 * r * s + 2)
    rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
    refine HasMinDeg.sum fun σ _ => ?_
    rw [← smul_sub, Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ]
    refine HasMinDeg.smul _ ?_
    by_cases hall : ∀ i : Fin r, 0 ≤ (s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)
    · -- All entries satisfy `s + i - σ i ≥ 0`: telescope the product difference.
      have hdiff_entry : ∀ i : Fin r,
          (A (σ i) i - B (σ i) i).HasMinDeg
            (2 * ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat + 2) := by
        intro i
        have hi := hall i
        have heq : (((n - r + s : ℕ) : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)) =
            ((n - r : ℕ) : ℤ) + ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)) := by omega
        change (shiftSym z (n - r) _ - (if _ then _ else 0)).HasMinDeg _
        rw [heq, ite_eq_left_iff.mpr fun h => (h hi).elim]
        exact shiftSym_sub_hSym_hasMinDeg hz hc hzc (n - r) hi
      have htele : ∀ S : Finset (Fin r),
          (∏ i ∈ S, A (σ i) i - ∏ i ∈ S, B (σ i) i).HasMinDeg
            ((∑ i ∈ S, 2 * ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat) + 2) := by
        intro S
        induction S using Finset.induction with
        | empty =>
          simp only [Finset.prod_empty, sub_self, Finset.sum_empty, zero_add]
          exact HasMinDeg.zero 2
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
          have hdec : A (σ a) a * ∏ i ∈ S, A (σ i) i - B (σ a) a * ∏ i ∈ S, B (σ i) i =
              (A (σ a) a - B (σ a) a) * ∏ i ∈ S, A (σ i) i +
              B (σ a) a * (∏ i ∈ S, A (σ i) i - ∏ i ∈ S, B (σ i) i) := by ring
          rw [hdec]
          have h1 := (hdiff_entry a).mul (hprod_deg σ S (fun i => A (σ i) i)
            (fun i => hA_deg (σ i) i))
          have h2 := (hB_deg (σ a) a).mul ih
          refine HasMinDeg.add (fun u hu => ?_) (fun u hu => ?_)
          · have := h1 u hu; omega
          · have := h2 u hu; omega
      have htot := htele Finset.univ
      intro u hu
      have h1 := htot u hu
      have h2 := hsum_ge σ
      omega
    · -- Some `i₀` has `s + i₀ - σ i₀ < 0`: `B (σ i₀) i₀ = 0` and `∏ A` has deg `≥ 2rs + 2`.
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have hB0 : ∏ i : Fin r, B (σ i) i = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        have hnot : ¬ (0 ≤ (s : ℤ) + (i₀.1 : ℤ) - ((σ i₀).1 : ℤ)) := not_le_of_gt hi₀
        simp only [B, Matrix.of_apply, ite_eq_right_iff]
        intro h; exact (hnot h).elim
      rw [hB0, sub_zero]
      have hstrict : 2 * r * s + 2 ≤
          ∑ i : Fin r, 2 * ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat := by
        have h1 : (r : ℤ) * (s : ℤ) + 1 ≤
            ((∑ i : Fin r, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat : ℕ) : ℤ) := by
          rw [Nat.cast_sum, ← hsum_idx σ,
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
          have hrest : ∑ i ∈ Finset.univ.erase i₀, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)) ≤
              ∑ i ∈ Finset.univ.erase i₀, (((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat : ℤ) :=
            Finset.sum_le_sum fun i _ => Int.self_le_toNat _
          have hi0_le : (s : ℤ) + (i₀.1 : ℤ) - ((σ i₀).1 : ℤ) + 1 ≤
              (((s : ℤ) + (i₀.1 : ℤ) - ((σ i₀).1 : ℤ)).toNat : ℤ) := by omega
          omega
        have h2 : ∑ i : Fin r, 2 * ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat =
            2 * ∑ i : Fin r, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat := by
          rw [Finset.mul_sum]
        have h1' : r * s + 1 ≤ ∑ i : Fin r, ((s : ℤ) + (i.1 : ℤ) - ((σ i).1 : ℤ)).toNat := by
          exact_mod_cast h1
        rw [h2, mul_assoc]; omega
      have h := hprod_deg σ Finset.univ (fun i => A (σ i) i) (fun i => hA_deg (σ i) i)
      intro u hu
      exact le_trans hstrict (h u hu)

end EvenCohom

end AlgebraicGeometry.BrillNoetherFormula

end
