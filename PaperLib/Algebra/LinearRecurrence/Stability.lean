module

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Oscillation and Schur--Cohn Stability of Real Second-Order Recurrences

This module develops oscillation and global asymptotic stability criteria for real second-order
constant-coefficient linear recurrences `W (n + 2) = s * W (n + 1) + t * W n` (modeled via
`LinearRecurrence.horadam` and `LinearRecurrence.orderTwo s (-t)`), building on the algebraic and
real trichotomy theory in `PaperLib.Algebra.LinearRecurrence.Horadam`.

We establish:
* weak and strict oscillation predicates `Function.IsWeaklyOscillatory` and
  `Function.IsStrictlyOscillatory` on `ℕ → ℝ`, together with shift-invariance APIs;
* exact characteristic-root oscillation criteria showing that every solution of
  `W (n + 2) = s * W (n + 1) + t * W n` is weakly oscillatory (and every nonzero solution is
  strictly oscillatory when `t ≠ 0`) if and only if `r ^ 2 - s * r - t` has no strictly positive
  real roots;
* the Schur--Cohn / Jury stability characterization: every solution of
  `W (n + 2) = s * W (n + 1) + t * W n` converges to `0` if and only if `|s| < 1 - t` and `-1 < t`,
  equivalently if and only if every complex root `z` of `(orderTwo s (-t)).charPoly` satisfies
  `‖z‖ < 1` (and, when `0 ≤ s` and `0 ≤ s ^ 2 + 4 * t`, if and only if
  `max (horadamRootPlus s t) (horadamRootMinus s t) < 1`).

## Main declarations

* `Function.IsWeaklyOscillatory`, `Function.isWeaklyOscillatory_def`,
  `Function.isWeaklyOscillatory_iff`, `Function.IsWeaklyOscillatory.shift`,
  `Function.isWeaklyOscillatory_shift_iff`: weak oscillation predicate and shift invariance.
* `Function.IsStrictlyOscillatory`, `Function.isStrictlyOscillatory_def`,
  `Function.isStrictlyOscillatory_iff`, `Function.IsStrictlyOscillatory.isWeaklyOscillatory`,
  `Function.IsStrictlyOscillatory.shift`, `Function.isStrictlyOscillatory_shift_iff`:
  strict oscillation predicate, implication to weak oscillation, and shift invariance.
* `LinearRecurrence.forall_isWeaklyOscillatory_horadam_iff`,
  `LinearRecurrence.forall_isWeaklyOscillatory_orderTwo_iff`,
  `LinearRecurrence.forall_isStrictlyOscillatory_horadam_iff`,
  `LinearRecurrence.forall_isStrictlyOscillatory_orderTwo_iff`:
  oscillation criteria for real second-order linear recurrences.
* `LinearRecurrence.forall_tendsto_horadam_zero_iff`,
  `LinearRecurrence.forall_tendsto_orderTwo_zero_iff`,
  `LinearRecurrence.abs_lt_one_sub_and_neg_one_lt_iff_forall_root_norm_lt_one`,
  `LinearRecurrence.forall_tendsto_horadam_zero_iff_complex_roots`,
  `LinearRecurrence.forall_tendsto_horadam_zero_iff_max_real_root_lt_one`:
  Schur--Cohn / Jury global asymptotic stability characterizations.
-/

namespace Function

/-! ### Weak and strict oscillation of real sequences -/

/-- A real sequence `u : ℕ → ℝ` is *weakly oscillatory* if it is neither eventually strictly
positive nor eventually strictly negative. -/
@[expose] public def IsWeaklyOscillatory (u : ℕ → ℝ) : Prop :=
  ¬ (∃ N : ℕ, ∀ n ≥ N, 0 < u n) ∧ ¬ (∃ N : ℕ, ∀ n ≥ N, u n < 0)

/-- Definitional formula for `Function.IsWeaklyOscillatory`. -/
public theorem isWeaklyOscillatory_def (u : ℕ → ℝ) :
    IsWeaklyOscillatory u = (¬ (∃ N : ℕ, ∀ n ≥ N, 0 < u n) ∧ ¬ (∃ N : ℕ, ∀ n ≥ N, u n < 0)) :=
  rfl

/-- Characterization of `Function.IsWeaklyOscillatory`. -/
public theorem isWeaklyOscillatory_iff (u : ℕ → ℝ) :
    IsWeaklyOscillatory u ↔ ¬ (∃ N : ℕ, ∀ n ≥ N, 0 < u n) ∧ ¬ (∃ N : ℕ, ∀ n ≥ N, u n < 0) :=
  Iff.rfl

private lemma exists_forall_ge_shift_iff {P : ℝ → Prop} (u : ℕ → ℝ) (k : ℕ) :
    (∃ N : ℕ, ∀ n ≥ N, P (u (n + k))) ↔ ∃ N : ℕ, ∀ n ≥ N, P (u n) := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N + k, fun n hn ↦ ?_⟩
    have hsub : n - k + k = n := Nat.sub_add_cancel (by omega)
    simpa only [hsub] using hN (n - k) (by omega)
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ hN (n + k) (by omega)⟩

/-- A real sequence is weakly oscillatory after shifting by `k` steps if and only if the original
sequence is weakly oscillatory. -/
public theorem isWeaklyOscillatory_shift_iff (u : ℕ → ℝ) (k : ℕ) :
    IsWeaklyOscillatory (fun n ↦ u (n + k)) ↔ IsWeaklyOscillatory u := by
  simp only [isWeaklyOscillatory_iff, exists_forall_ge_shift_iff (P := (0 < ·)),
    exists_forall_ge_shift_iff (P := (· < 0))]

/-- Shifting a real sequence by `k` steps preserves weak oscillation. -/
public theorem IsWeaklyOscillatory.shift {u : ℕ → ℝ} (hu : IsWeaklyOscillatory u) (k : ℕ) :
    IsWeaklyOscillatory (fun n ↦ u (n + k)) :=
  (isWeaklyOscillatory_shift_iff u k).mpr hu

/-- A real sequence `u : ℕ → ℝ` is *strictly oscillatory* if it takes both strictly positive and
strictly negative values at arbitrarily large indices. -/
@[expose] public def IsStrictlyOscillatory (u : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, (∃ n ≥ N, 0 < u n) ∧ (∃ m ≥ N, u m < 0)

/-- Definitional formula for `Function.IsStrictlyOscillatory`. -/
public theorem isStrictlyOscillatory_def (u : ℕ → ℝ) :
    IsStrictlyOscillatory u = ∀ N : ℕ, (∃ n ≥ N, 0 < u n) ∧ (∃ m ≥ N, u m < 0) :=
  rfl

/-- Characterization of `Function.IsStrictlyOscillatory`. -/
public theorem isStrictlyOscillatory_iff (u : ℕ → ℝ) :
    IsStrictlyOscillatory u ↔ ∀ N : ℕ, (∃ n ≥ N, 0 < u n) ∧ (∃ m ≥ N, u m < 0) :=
  Iff.rfl

/-- Every strictly oscillatory sequence is weakly oscillatory. -/
public theorem IsStrictlyOscillatory.isWeaklyOscillatory {u : ℕ → ℝ}
    (hu : IsStrictlyOscillatory u) : IsWeaklyOscillatory u := by
  rw [isStrictlyOscillatory_iff] at hu
  rw [isWeaklyOscillatory_iff]
  constructor
  · rintro ⟨N, hN⟩
    obtain ⟨_, ⟨m, hm, hm_neg⟩⟩ := hu N
    exact lt_asymm (hN m hm) hm_neg
  · rintro ⟨N, hN⟩
    obtain ⟨⟨n, hn, hn_pos⟩, _⟩ := hu N
    exact lt_asymm hn_pos (hN n hn)

/-- A real sequence is strictly oscillatory after shifting by `k` steps if and only if the
original sequence is strictly oscillatory. -/
public theorem isStrictlyOscillatory_shift_iff (u : ℕ → ℝ) (k : ℕ) :
    IsStrictlyOscillatory (fun n ↦ u (n + k)) ↔ IsStrictlyOscillatory u := by
  simp only [isStrictlyOscillatory_iff]
  constructor
  · intro h N
    obtain ⟨⟨n, hn, hn_pos⟩, ⟨m, hm, hm_neg⟩⟩ := h N
    exact ⟨⟨n + k, by omega, hn_pos⟩, ⟨m + k, by omega, hm_neg⟩⟩
  · intro h N
    obtain ⟨⟨n, hn, hn_pos⟩, ⟨m, hm, hm_neg⟩⟩ := h (N + k)
    refine ⟨⟨n - k, by omega, ?_⟩, ⟨m - k, by omega, ?_⟩⟩
    · have hsub : n - k + k = n := Nat.sub_add_cancel (by omega)
      simpa only [hsub] using hn_pos
    · have hsub : m - k + k = m := Nat.sub_add_cancel (by omega)
      simpa only [hsub] using hm_neg

/-- Shifting a real sequence by `k` steps preserves strict oscillation. -/
public theorem IsStrictlyOscillatory.shift {u : ℕ → ℝ} (hu : IsStrictlyOscillatory u) (k : ℕ) :
    IsStrictlyOscillatory (fun n ↦ u (n + k)) :=
  (isStrictlyOscillatory_shift_iff u k).mpr hu

end Function

namespace LinearRecurrence

/-! ### Oscillation of real second-order linear recurrences -/

private lemma isWeaklyOscillatory_of_eventually_zero {u : ℕ → ℝ}
    (h0 : ∃ N : ℕ, ∀ n ≥ N, u n = 0) : Function.IsWeaklyOscillatory u := by
  rw [Function.isWeaklyOscillatory_iff]
  obtain ⟨N₀, hN₀⟩ := h0
  refine ⟨fun ⟨N, hN⟩ ↦ lt_irrefl 0 ?_, fun ⟨N, hN⟩ ↦ lt_irrefl 0 ?_⟩
  · simpa [hN₀ (max N N₀) (le_max_right N N₀)] using hN (max N N₀) (le_max_left N N₀)
  · simpa [hN₀ (max N N₀) (le_max_right N N₀)] using hN (max N N₀) (le_max_left N N₀)

private lemma isStrictlyOscillatory_pow_mul_of_eventually_sign {ρ : ℝ} (hρ : ρ < 0)
    {f : ℕ → ℝ} (hf : (∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < f n) ∨ (∃ N₀ : ℕ, ∀ n ≥ N₀, f n < 0)) :
    Function.IsStrictlyOscillatory (fun n ↦ ρ ^ n * f n) := by
  rw [Function.isStrictlyOscillatory_iff]
  intro N
  rcases hf with ⟨N₀, hf_pos⟩ | ⟨N₀, hf_neg⟩
  · set k : ℕ := max N N₀
    have hev : 0 < ρ ^ (2 * k) := Even.pow_pos (even_two_mul k) hρ.ne
    have hod : ρ ^ (2 * k + 1) < 0 := by rw [pow_succ']; exact mul_neg_of_neg_of_pos hρ hev
    exact ⟨⟨2 * k, by omega, mul_pos hev (hf_pos (2 * k) (by omega))⟩,
      ⟨2 * k + 1, by omega, mul_neg_of_neg_of_pos hod (hf_pos (2 * k + 1) (by omega))⟩⟩
  · set k : ℕ := max N N₀
    have hev : 0 < ρ ^ (2 * k) := Even.pow_pos (even_two_mul k) hρ.ne
    have hod : ρ ^ (2 * k + 1) < 0 := by rw [pow_succ']; exact mul_neg_of_neg_of_pos hρ hev
    exact ⟨⟨2 * k + 1, by omega, mul_pos_of_neg_of_neg hod (hf_neg (2 * k + 1) (by omega))⟩,
      ⟨2 * k, by omega, mul_neg_of_pos_of_neg hev (hf_neg (2 * k) (by omega))⟩⟩

private lemma exists_ge_mem_Ioo_add_nat_mul_two_pi (α c : ℝ) {θ : ℝ}
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (N : ℕ) :
    ∃ n k : ℕ, N ≤ n ∧
      (k : ℝ) * (2 * Real.pi) + c < (n : ℝ) * θ + α ∧
      (n : ℝ) * θ + α < (k : ℝ) * (2 * Real.pi) + c + Real.pi := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_gt (((N : ℝ) * θ + α - c) / (2 * Real.pi))
  have hk_gt : (N : ℝ) * θ + α < (k : ℝ) * (2 * Real.pi) + c := by
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hk]
  have hex : ∃ m : ℕ, (k : ℝ) * (2 * Real.pi) + c < (m : ℝ) * θ + α := by
    obtain ⟨m, hm⟩ := exists_nat_gt (((k : ℝ) * (2 * Real.pi) + c - α) / θ)
    exact ⟨m, by linarith [(div_lt_iff₀ hθ0).mp hm]⟩
  set n : ℕ := Nat.find hex
  have hn_spec : (k : ℝ) * (2 * Real.pi) + c < (n : ℝ) * θ + α := Nat.find_spec hex
  have hn_ge : N ≤ n := by
    by_contra hlt
    have hle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.lt_of_not_ge hlt).le
    linarith [mul_le_mul_of_nonneg_right hle hθ0.le]
  have hn_pos : 0 < n := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, zero_mul, zero_add] at hn_spec
    linarith [show (0 : ℝ) ≤ (N : ℝ) * θ by positivity]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  have hm_le : (m : ℝ) * θ + α ≤ (k : ℝ) * (2 * Real.pi) + c :=
    le_of_not_gt (Nat.find_min hex (by omega))
  have hmul : (n : ℝ) * θ = (m : ℝ) * θ + θ := by
    have hnm : (n : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hm
    rw [hnm]; ring
  exact ⟨n, k, hn_ge, hn_spec, by linarith⟩

private lemma isStrictlyOscillatory_sin_linear (α : ℝ) {θ : ℝ} (hθ0 : 0 < θ)
    (hθpi : θ < Real.pi) :
    Function.IsStrictlyOscillatory (fun n : ℕ ↦ Real.sin ((n : ℝ) * θ + α)) := by
  rw [Function.isStrictlyOscillatory_iff]
  intro N
  constructor
  · obtain ⟨n, k, hnN, hlo, hhi⟩ := exists_ge_mem_Ioo_add_nat_mul_two_pi α 0 hθ0 hθpi N
    refine ⟨n, hnN, ?_⟩
    rw [← Real.sin_sub_nat_mul_two_pi ((n : ℝ) * θ + α) k]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  · obtain ⟨m, k, hmN, hlo, hhi⟩ := exists_ge_mem_Ioo_add_nat_mul_two_pi α Real.pi hθ0 hθpi N
    refine ⟨m, hmN, ?_⟩
    rw [← Real.sin_sub_nat_mul_two_pi ((m : ℝ) * θ + α) (k + 1)]
    refine Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_ <;> (push_cast; linarith)

private lemma exists_amplitude_phase (A B : ℝ) (hAB : A ≠ 0 ∨ B ≠ 0) :
    ∃ R α : ℝ, 0 < R ∧ ∀ x : ℝ, A * Real.sin x + B * Real.cos x = R * Real.sin (x + α) := by
  set R : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
  have hsum_pos : 0 < A ^ 2 + B ^ 2 := by rcases hAB with hA | hB <;> positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hsum_pos
  have hR_sq : R ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt hsum_pos.le
  set u : ℝ := A / R
  set v : ℝ := B / R
  have huv : u ^ 2 + v ^ 2 = 1 := by
    dsimp only [u, v]
    rw [div_pow, div_pow, ← add_div, ← hR_sq, div_self (pow_ne_zero 2 hR_pos.ne')]
  have hu_le : -1 ≤ u ∧ u ≤ 1 :=
    abs_le.mp ((sq_le_one_iff_abs_le_one u).mp (by nlinarith [sq_nonneg v]))
  let α : ℝ := if 0 ≤ v then Real.arccos u else -Real.arccos u
  have hcos : Real.cos α = u := by
    dsimp only [α]
    split_ifs <;> simp [Real.cos_arccos hu_le.1 hu_le.2]
  have hsin : Real.sin α = v := by
    have hsin_arc : Real.sin (Real.arccos u) = |v| := by
      rw [Real.sin_arccos, show (1 - u ^ 2) = v ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    dsimp only [α]
    split_ifs with hv
    · rw [hsin_arc, abs_of_nonneg hv]
    · rw [Real.sin_neg, hsin_arc, abs_of_neg (lt_of_not_ge hv), neg_neg]
  refine ⟨R, α, hR_pos, fun x ↦ ?_⟩
  rw [Real.sin_add, hcos, hsin]
  dsimp only [u, v]
  field_simp [hR_pos.ne']

private lemma horadam_one_eq_pow {r s t : ℝ} (hr : r ^ 2 - s * r - t = 0) (n : ℕ) :
    horadam 1 r s t n = r ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [horadam_add_two, ih0, ih1]
    have hrec : s * r + t = r ^ 2 := by linarith
    calc
      s * r ^ (n + 1) + t * r ^ n = (s * r + t) * r ^ n := by ring
      _ = r ^ (n + 2) := by rw [hrec]; ring

private lemma horadam_zero_zero_eq_zero (s t : ℝ) (n : ℕ) :
    horadam (0 : ℝ) 0 s t n = 0 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih0 ih1 => simp [horadam_add_two, ih0, ih1]

private lemma horadam_eq_mul_pow_of_t_zero (a b s : ℝ) (n : ℕ) :
    horadam a b s 0 (n + 1) = b * s ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [horadam_add_two, ih]; ring

private lemma root_eq_zero_horadamRootPlus {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) :
    horadamRootPlus s t ^ 2 - s * horadamRootPlus s t - t = 0 := by
  have hsum := horadamRootPlus_add_horadamRootMinus s t
  have hmul := horadamRootPlus_mul_horadamRootMinus hΔ
  linear_combination (horadamRootPlus s t) * hsum - hmul

private lemma isStrictlyOscillatory_horadam_of_no_pos_root {s t : ℝ} (ht : t ≠ 0)
    (hno : ∀ r : ℝ, 0 < r → r ^ 2 - s * r - t ≠ 0) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    Function.IsStrictlyOscillatory (horadam a b s t) := by
  set Δ : ℝ := s ^ 2 + 4 * t
  rcases lt_trichotomy Δ 0 with hΔ_neg | hΔ_zero | hΔ_pos
  · have ht_neg : t < 0 := by nlinarith [sq_nonneg s]
    set r : ℝ := horadamEllipticModulus t
    set θ : ℝ := horadamEllipticAngle s t
    have hr_pos : 0 < r := horadamEllipticModulus_pos ht_neg
    have hsin_pos : 0 < Real.sin θ := sin_horadamEllipticAngle_pos hΔ_neg
    have hθ_pos : 0 < θ := lt_of_le_of_ne (Real.arccos_nonneg _) fun h0 ↦
      lt_irrefl (0 : ℝ) (by rwa [← h0, Real.sin_zero] at hsin_pos)
    have hθ_lt_pi : θ < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi _) fun hpi ↦
      lt_irrefl (0 : ℝ) (by rwa [hpi, Real.sin_pi] at hsin_pos)
    set A : ℝ := b * Real.cos θ - a * r
    set B : ℝ := b * Real.sin θ
    have hAB : A ≠ 0 ∨ B ≠ 0 := by
      by_cases hb0 : b = 0
      · left
        have ha0 : a ≠ 0 := hab.resolve_right (not_not.mpr hb0)
        dsimp only [A]
        rw [hb0, zero_mul, zero_sub]
        exact neg_ne_zero.mpr (mul_ne_zero ha0 hr_pos.ne')
      · exact Or.inr (mul_ne_zero hb0 hsin_pos.ne')
    obtain ⟨R, α, hR_pos, hcomb⟩ := exists_amplitude_phase A B hAB
    have hsin_osc := isStrictlyOscillatory_sin_linear α hθ_pos hθ_lt_pi
    rw [← Function.isStrictlyOscillatory_shift_iff (horadam a b s t) 1]
    rw [Function.isStrictlyOscillatory_iff] at hsin_osc ⊢
    intro N
    obtain ⟨⟨n, hn, hn_pos⟩, ⟨m, hm, hm_neg⟩⟩ := hsin_osc N
    have hform : ∀ k : ℕ, horadam a b s t (k + 1) =
        (r ^ k / Real.sin θ) * (R * Real.sin ((k : ℝ) * θ + α)) := by
      intro k
      rw [horadam_real_elliptic_succ a b hΔ_neg k, ← hcomb ((k : ℝ) * θ)]
      have hadd : ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ := by push_cast; ring
      have htrig : b * Real.sin ((k : ℝ) * θ + θ) - a * r * Real.sin ((k : ℝ) * θ) =
          A * Real.sin ((k : ℝ) * θ) + B * Real.cos ((k : ℝ) * θ) := by
        rw [Real.sin_add]; dsimp only [A, B]; ring
      rw [hadd, ← htrig]
      ring
    refine ⟨⟨n, hn, ?_⟩, ⟨m, hm, ?_⟩⟩
    · rw [hform n]
      exact mul_pos (div_pos (pow_pos hr_pos n) hsin_pos) (mul_pos hR_pos hn_pos)
    · rw [hform m]
      exact mul_neg_of_pos_of_neg (div_pos (pow_pos hr_pos m) hsin_pos)
        (mul_neg_of_pos_of_neg hR_pos hm_neg)
  · set ρ : ℝ := s / 2
    have hρ_le : ρ ≤ 0 := by
      by_contra hgt
      exact hno ρ (lt_of_not_ge hgt) (by dsimp only [ρ]; linarith)
    have hρ_ne : ρ ≠ 0 := by
      intro h0
      have hs0 : s = 0 := by dsimp only [ρ] at h0; linarith
      exact ht (by dsimp only [Δ] at hΔ_zero; rw [hs0] at hΔ_zero; linarith)
    have hρ_neg : ρ < 0 := lt_of_le_of_ne hρ_le hρ_ne
    rw [← Function.isStrictlyOscillatory_shift_iff (horadam a b s t) 1]
    have hform : (fun n : ℕ ↦ horadam a b s t (n + 1)) =
        fun n : ℕ ↦ ρ ^ n * (ρ * a + (n + 1 : ℝ) * (b - ρ * a)) := by
      ext n; rw [horadam_real_parabolic_succ a b hΔ_zero n]; dsimp only [ρ]; ring
    rw [hform]
    refine isStrictlyOscillatory_pow_mul_of_eventually_sign hρ_neg ?_
    by_cases hc : b - ρ * a = 0
    · have ha0 : a ≠ 0 := fun ha ↦ hab.elim (fun h ↦ h ha)
        (fun hb ↦ hb (by rwa [ha, mul_zero, sub_zero] at hc))
      rcases lt_or_gt_of_ne (mul_ne_zero hρ_neg.ne ha0) with hneg | hpos
      · exact Or.inr ⟨0, fun n _ ↦ by simpa [hc] using hneg⟩
      · exact Or.inl ⟨0, fun n _ ↦ by simpa [hc] using hpos⟩
    · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|ρ * a| / |b - ρ * a|)
      have hdom : ∀ n ≥ N₀, |ρ * a| < ((n : ℝ) + 1) * |b - ρ * a| := fun n hn ↦
        (div_lt_iff₀ (abs_pos.mpr hc)).mp (by
          have hn' : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith)
      rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
      · refine Or.inr ⟨N₀, fun n hn ↦ ?_⟩
        have hlt := hdom n hn
        rw [abs_of_neg hc_neg] at hlt
        linarith [le_abs_self (ρ * a)]
      · refine Or.inl ⟨N₀, fun n hn ↦ ?_⟩
        have hlt := hdom n hn
        rw [abs_of_pos hc_pos] at hlt
        linarith [neg_abs_le (ρ * a)]
  · set φ : ℝ := horadamRootPlus s t
    set ψ : ℝ := horadamRootMinus s t
    have hφ_le : φ ≤ 0 := by
      by_contra hgt
      exact hno φ (lt_of_not_ge hgt) (root_eq_zero_horadamRootPlus hΔ_pos.le)
    have hdiff_pos : 0 < φ - ψ := by
      rw [horadamRootPlus_sub_horadamRootMinus]
      exact Real.sqrt_pos.mpr hΔ_pos
    have hφ_ne : φ ≠ 0 := by
      intro h0
      have hmul := horadamRootPlus_mul_horadamRootMinus hΔ_pos.le
      rw [show horadamRootPlus s t = φ from rfl, h0, zero_mul] at hmul
      exact ht (by linarith)
    have hφ_neg : φ < 0 := lt_of_le_of_ne hφ_le hφ_ne
    have hψ_lt_φ : ψ < φ := sub_pos.mp hdiff_pos
    have hψ_neg : ψ < 0 := hψ_lt_φ.trans hφ_neg
    by_cases hB : b - a * φ = 0
    · have ha0 : a ≠ 0 := fun ha ↦ hab.elim (fun h ↦ h ha)
        (fun hb ↦ hb (by rwa [ha, zero_mul, sub_zero] at hB))
      have hform : horadam a b s t = fun n : ℕ ↦ φ ^ n * a := by
        ext n
        rw [horadam_real_hyperbolic a b hΔ_pos n]
        have hb_eq : b = a * φ := sub_eq_zero.mp hB
        rw [hb_eq]
        have hnum : (a * φ - a * ψ) * φ ^ n - (a * φ - a * φ) * ψ ^ n =
            (φ - ψ) * (φ ^ n * a) := by ring
        change ((a * φ - a * ψ) * φ ^ n - (a * φ - a * φ) * ψ ^ n) / (φ - ψ) = φ ^ n * a
        rw [hnum, mul_div_cancel_left₀ _ hdiff_pos.ne']
      rw [hform]
      rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
      · exact isStrictlyOscillatory_pow_mul_of_eventually_sign hφ_neg (Or.inr ⟨0, fun _ _ ↦ ha_neg⟩)
      · exact isStrictlyOscillatory_pow_mul_of_eventually_sign hφ_neg (Or.inl ⟨0, fun _ _ ↦ ha_pos⟩)
    · have hform : horadam a b s t =
          fun n : ℕ ↦ ψ ^ n * (((b - a * ψ) * (φ / ψ) ^ n - (b - a * φ)) / (φ - ψ)) := by
        ext n
        rw [horadam_real_hyperbolic a b hΔ_pos n]
        change ((b - a * ψ) * φ ^ n - (b - a * φ) * ψ ^ n) / (φ - ψ) =
          ψ ^ n * (((b - a * ψ) * (φ / ψ) ^ n - (b - a * φ)) / (φ - ψ))
        rw [div_pow]
        field_simp [hψ_neg.ne, hdiff_pos.ne']
      rw [hform]
      refine isStrictlyOscillatory_pow_mul_of_eventually_sign hψ_neg ?_
      have hratio_abs : |φ / ψ| < 1 := by
        rw [abs_of_pos (div_pos_of_neg_of_neg hφ_neg hψ_neg), div_lt_one_of_neg hψ_neg]
        exact hψ_lt_φ
      have htend :
          Filter.Tendsto (fun n : ℕ ↦ (b - a * ψ) * (φ / ψ) ^ n) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hratio_abs).const_mul (b - a * ψ)
      have hball : ∀ᶠ n in Filter.atTop, |(b - a * ψ) * (φ / ψ) ^ n| < |b - a * φ| / 2 := by
        have hpos : 0 < |b - a * φ| / 2 := by positivity
        simpa [Real.dist_eq, abs_div] using
          (Metric.tendsto_atTop.mp htend) (|b - a * φ| / 2) hpos
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hball
      rcases lt_or_gt_of_ne hB with hB_neg | hB_pos
      · refine Or.inl ⟨N₀, fun n hn ↦ div_pos ?_ hdiff_pos⟩
        have hle := (abs_lt.mp (hN₀ n hn)).1
        rw [abs_of_neg hB_neg] at hle; linarith
      · refine Or.inr ⟨N₀, fun n hn ↦ div_neg_of_neg_of_pos ?_ hdiff_pos⟩
        have hle := (abs_lt.mp (hN₀ n hn)).2
        rw [abs_of_pos hB_pos] at hle; linarith

/-- **Oscillation criterion for Horadam sequences.** Every real Horadam sequence
`horadam a b s t` is weakly oscillatory if and only if the characteristic polynomial
`r ^ 2 - s * r - t` has no strictly positive real roots. -/
public theorem forall_isWeaklyOscillatory_horadam_iff (s t : ℝ) :
    (∀ a b : ℝ, Function.IsWeaklyOscillatory (horadam a b s t)) ↔
      ∀ r : ℝ, 0 < r → r ^ 2 - s * r - t ≠ 0 := by
  constructor
  · intro h r hr hroot
    have hw := h 1 r
    rw [Function.isWeaklyOscillatory_iff] at hw
    exact hw.1 ⟨0, fun n _ ↦ by rw [horadam_one_eq_pow hroot n]; exact pow_pos hr n⟩
  · intro hno a b
    by_cases ht : t = 0
    · subst ht
      have hs : s ≤ 0 := by
        by_contra hgt
        exact hno s (lt_of_not_ge hgt) (by ring)
      rcases eq_or_lt_of_le hs with rfl | hs_neg
      · refine isWeaklyOscillatory_of_eventually_zero ⟨2, fun n hn ↦ ?_⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [horadam_add_two, zero_mul, zero_mul, add_zero]
      · by_cases hb : b = 0
        · refine isWeaklyOscillatory_of_eventually_zero ⟨1, fun n hn ↦ ?_⟩
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
          rw [horadam_eq_mul_pow_of_t_zero, hb, zero_mul]
        · rw [← Function.isWeaklyOscillatory_shift_iff (horadam a b s 0) 1]
          have hform : (fun n : ℕ ↦ horadam a b s 0 (n + 1)) = fun n : ℕ ↦ s ^ n * b := by
            ext n
            rw [horadam_eq_mul_pow_of_t_zero, mul_comm]
          rw [hform]
          rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
          · exact (isStrictlyOscillatory_pow_mul_of_eventually_sign hs_neg
              (Or.inr ⟨0, fun _ _ ↦ hb_neg⟩)).isWeaklyOscillatory
          · exact (isStrictlyOscillatory_pow_mul_of_eventually_sign hs_neg
              (Or.inl ⟨0, fun _ _ ↦ hb_pos⟩)).isWeaklyOscillatory
    · by_cases hab : a ≠ 0 ∨ b ≠ 0
      · exact (isStrictlyOscillatory_horadam_of_no_pos_root ht hno hab).isWeaklyOscillatory
      · push Not at hab
        rw [hab.1, hab.2]
        exact isWeaklyOscillatory_of_eventually_zero ⟨0, fun n _ ↦ horadam_zero_zero_eq_zero s t n⟩

private lemma forall_orderTwo_iff_forall_horadam {P : (ℕ → ℝ) → Prop} (s t : ℝ) :
    (∀ u : ℕ → ℝ, (orderTwo s (-t)).IsSolution u → P u) ↔
      ∀ a b : ℝ, P (horadam a b s t) := by
  constructor
  · intro h a b; exact h (horadam a b s t) (isSolution_orderTwo_horadam a b s t)
  · intro h u hu
    rw [show u = horadam (u 0) (u 1) s t from
      funext fun n ↦ (horadam_eq_of_isSolution hu n).symm]
    exact h (u 0) (u 1)

/-- **Oscillation criterion for second-order linear recurrences.** Every real solution of
`orderTwo s (-t)` is weakly oscillatory if and only if `r ^ 2 - s * r - t` has no strictly
positive real roots. -/
public theorem forall_isWeaklyOscillatory_orderTwo_iff (s t : ℝ) :
    (∀ u : ℕ → ℝ, (orderTwo s (-t)).IsSolution u → Function.IsWeaklyOscillatory u) ↔
      ∀ r : ℝ, 0 < r → r ^ 2 - s * r - t ≠ 0 :=
  (forall_orderTwo_iff_forall_horadam s t).trans (forall_isWeaklyOscillatory_horadam_iff s t)

/-- **Strict oscillation criterion for Horadam sequences.** Assuming `t ≠ 0`, every nontrivial
Horadam sequence `horadam a b s t` (`a ≠ 0 ∨ b ≠ 0`) is strictly oscillatory if and only if
`r ^ 2 - s * r - t` has no strictly positive real roots. -/
public theorem forall_isStrictlyOscillatory_horadam_iff {s t : ℝ} (ht : t ≠ 0) :
    (∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → Function.IsStrictlyOscillatory (horadam a b s t)) ↔
      ∀ r : ℝ, 0 < r → r ^ 2 - s * r - t ≠ 0 := by
  constructor
  · intro h r hr hroot
    have hs := (h 1 r (Or.inl one_ne_zero)).isWeaklyOscillatory
    rw [Function.isWeaklyOscillatory_iff] at hs
    exact hs.1 ⟨0, fun n _ ↦ by rw [horadam_one_eq_pow hroot n]; exact pow_pos hr n⟩
  · intro hno a b hab
    exact isStrictlyOscillatory_horadam_of_no_pos_root ht hno hab

/-- **Strict oscillation criterion for second-order linear recurrences.** Assuming `t ≠ 0`, every
nonzero solution of `orderTwo s (-t)` is strictly oscillatory if and only if `r ^ 2 - s * r - t`
has no strictly positive real roots. -/
public theorem forall_isStrictlyOscillatory_orderTwo_iff {s t : ℝ} (ht : t ≠ 0) :
    (∀ u : ℕ → ℝ, (orderTwo s (-t)).IsSolution u → (∃ n, u n ≠ 0) →
        Function.IsStrictlyOscillatory u) ↔
      ∀ r : ℝ, 0 < r → r ^ 2 - s * r - t ≠ 0 := by
  have heq :
      (∀ u : ℕ → ℝ, (orderTwo s (-t)).IsSolution u → (∃ n, u n ≠ 0) →
        Function.IsStrictlyOscillatory u) ↔
      (∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → Function.IsStrictlyOscillatory (horadam a b s t)) := by
    constructor
    · intro h a b hab
      refine h (horadam a b s t) (isSolution_orderTwo_horadam a b s t) ?_
      rcases hab with ha | hb
      · exact ⟨0, by simpa using ha⟩
      · exact ⟨1, by simpa using hb⟩
    · intro h u hu ⟨n, hn⟩
      have hfun : u = horadam (u 0) (u 1) s t :=
        funext fun k ↦ (horadam_eq_of_isSolution hu k).symm
      have hab : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
        by_contra hzero; push Not at hzero
        exact hn (by rw [hfun, hzero.1, hzero.2]; exact horadam_zero_zero_eq_zero s t n)
      rw [hfun]; exact h (u 0) (u 1) hab
  exact heq.trans (forall_isStrictlyOscillatory_horadam_iff ht)

/-! ### Schur--Cohn / Jury global asymptotic stability -/

private lemma isRoot_charPoly_orderTwo_complex_iff (s t : ℝ) (z : ℂ) :
    ((orderTwo s (-t)).charPoly.map (algebraMap ℝ ℂ)).IsRoot z ↔
      z ^ 2 - (s : ℂ) * z - (t : ℂ) = 0 := by
  rw [Polynomial.IsRoot, charPoly_orderTwo]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Complex.coe_algebraMap, Complex.ofReal_neg, ← sub_eq_add_neg]

private lemma complex_quadratic_eq_zero_of_roots {s t : ℝ} (z z₁ z₂ : ℂ)
    (hsum : z₁ + z₂ = (s : ℂ)) (hprod : z₁ * z₂ = (-t : ℂ)) :
    z ^ 2 - (s : ℂ) * z - (t : ℂ) = (z - z₁) * (z - z₂) := by
  calc
    z ^ 2 - (s : ℂ) * z - (t : ℂ) = z ^ 2 - (z₁ + z₂) * z + (z₁ * z₂) := by
      rw [hsum, hprod]
      ring
    _ = (z - z₁) * (z - z₂) := by ring

private lemma real_roots_quadratic_factor {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) (z : ℂ) :
    z ^ 2 - (s : ℂ) * z - (t : ℂ) =
      (z - (horadamRootPlus s t : ℂ)) * (z - (horadamRootMinus s t : ℂ)) := by
  have hsum : (horadamRootPlus s t : ℂ) + (horadamRootMinus s t : ℂ) = (s : ℂ) := by
    exact_mod_cast horadamRootPlus_add_horadamRootMinus s t
  have hprod : (horadamRootPlus s t : ℂ) * (horadamRootMinus s t : ℂ) = (-t : ℂ) := by
    exact_mod_cast horadamRootPlus_mul_horadamRootMinus hΔ
  exact complex_quadratic_eq_zero_of_roots z _ _ hsum hprod

private lemma elliptic_complex_roots_spec {s t : ℝ} (hΔ : s ^ 2 + 4 * t < 0) :
    ∃ z₁ z₂ : ℂ, z₁ + z₂ = (s : ℂ) ∧ z₁ * z₂ = (-t : ℂ) ∧ ‖z₁‖ ^ 2 = -t ∧ ‖z₂‖ = ‖z₁‖ := by
  set u : ℝ := Real.sqrt (-(s ^ 2 + 4 * t)) / 2
  let z₁ : ℂ := ⟨s / 2, u⟩
  let z₂ : ℂ := ⟨s / 2, -u⟩
  have hu_sq : u ^ 2 = -(s ^ 2 + 4 * t) / 4 := by
    dsimp only [u]; rw [div_pow, Real.sq_sqrt (neg_pos.mpr hΔ).le]; ring
  refine ⟨z₁, z₂, ?_, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [z₁, z₂]
  · apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.neg_re, z₁, z₂]; nlinarith [hu_sq]
    · simp [z₁, z₂]; ring
  · rw [Complex.sq_norm, Complex.normSq_apply]; simp only [z₁]; nlinarith [hu_sq]
  · have hconj : z₂ = starRingEnd ℂ z₁ := by apply Complex.ext <;> simp [z₁, z₂]
    rw [hconj, Complex.norm_conj]

private lemma abs_horadamRoot_lt_one_of_schurCohn {s t : ℝ} (hs : |s| < 1 - t) (ht : -1 < t) :
    |horadamRootPlus s t| < 1 ∧ |horadamRootMinus s t| < 1 := by
  have hs_lt : s < 1 - t := (abs_lt.mp hs).2
  have hns_lt : -s < 1 - t := by linarith [(abs_lt.mp hs).1]
  have hsqrt_pos_lt : Real.sqrt (s ^ 2 + 4 * t) < 2 - s := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  have hsqrt_neg_lt : Real.sqrt (s ^ 2 + 4 * t) < 2 + s := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  have hplus_lt : horadamRootPlus s t < 1 := by rw [horadamRootPlus_def]; linarith
  have hminus_gt : -1 < horadamRootMinus s t := by rw [horadamRootMinus_def]; linarith
  have hle : horadamRootMinus s t ≤ horadamRootPlus s t := by
    rw [horadamRootMinus_def, horadamRootPlus_def]; linarith [Real.sqrt_nonneg (s ^ 2 + 4 * t)]
  exact ⟨abs_lt.mpr ⟨by linarith, hplus_lt⟩, abs_lt.mpr ⟨hminus_gt, by linarith⟩⟩

/-- **Schur--Cohn / Jury root criterion for second-order polynomials.** Both complex roots of
`X ^ 2 - s * X - t` lie strictly inside the open unit disc (`‖z‖ < 1`) if and only if
`|s| < 1 - t` and `-1 < t`. -/
public theorem abs_lt_one_sub_and_neg_one_lt_iff_forall_root_norm_lt_one (s t : ℝ) :
    (|s| < 1 - t ∧ -1 < t) ↔
      ∀ z : ℂ, ((orderTwo s (-t)).charPoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ < 1 := by
  simp only [isRoot_charPoly_orderTwo_complex_iff]
  constructor
  · rintro ⟨hs, ht⟩ z hz
    by_cases hΔ : 0 ≤ s ^ 2 + 4 * t
    · have hroots := abs_horadamRoot_lt_one_of_schurCohn hs ht
      rw [real_roots_quadratic_factor hΔ z, mul_eq_zero] at hz
      rcases hz with h1 | h2
      · rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_eq_abs]; exact hroots.1
      · rw [sub_eq_zero.mp h2, Complex.norm_real, Real.norm_eq_abs]; exact hroots.2
    · obtain ⟨z₁, z₂, hsum, hprod, hnorm_sq, hnorm_eq⟩ :=
        elliptic_complex_roots_spec (lt_of_not_ge hΔ)
      have hnorm1 : ‖z₁‖ < 1 := (sq_lt_one_iff₀ (norm_nonneg z₁)).mp (by linarith)
      rw [complex_quadratic_eq_zero_of_roots z z₁ z₂ hsum hprod, mul_eq_zero] at hz
      rcases hz with h1 | h2
      · rw [sub_eq_zero.mp h1]; exact hnorm1
      · rw [sub_eq_zero.mp h2, hnorm_eq]; exact hnorm1
  · intro hroots
    by_cases hΔ : 0 ≤ s ^ 2 + 4 * t
    · have h1 : |horadamRootPlus s t| < 1 := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using hroots (horadamRootPlus s t : ℂ)
          (by rw [real_roots_quadratic_factor hΔ, sub_self, zero_mul])
      have h2 : |horadamRootMinus s t| < 1 := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using hroots (horadamRootMinus s t : ℂ)
          (by rw [real_roots_quadratic_factor hΔ, sub_self, mul_zero])
      have hp := abs_lt.mp h1
      have hm := abs_lt.mp h2
      have hs' := horadamRootPlus_add_horadamRootMinus s t
      have ht' := horadamRootPlus_mul_horadamRootMinus hΔ
      have hplus : 0 < 1 - s - t := by
        rw [show 1 - s - t = (1 - horadamRootPlus s t) * (1 - horadamRootMinus s t) by nlinarith]
        exact mul_pos (by linarith) (by linarith)
      have hminus : 0 < 1 + s - t := by
        rw [show 1 + s - t = (1 + horadamRootPlus s t) * (1 + horadamRootMinus s t) by nlinarith]
        exact mul_pos (by linarith) (by linarith)
      have ht_abs : |t| < 1 := by
        rw [show |t| = |horadamRootPlus s t| * |horadamRootMinus s t| by
          rw [← abs_mul, ht', abs_neg]]
        nlinarith [abs_nonneg (horadamRootPlus s t), abs_nonneg (horadamRootMinus s t)]
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, (abs_lt.mp ht_abs).1⟩
    · obtain ⟨z₁, z₂, hsum, hprod, hnorm_sq, _⟩ :=
        elliptic_complex_roots_spec (lt_of_not_ge hΔ)
      have hnorm1 : ‖z₁‖ < 1 := hroots z₁ (by
        rw [complex_quadratic_eq_zero_of_roots z₁ z₁ z₂ hsum hprod, sub_self, zero_mul])
      have ht_gt : -1 < t := by
        linarith [(sq_lt_one_iff₀ (norm_nonneg z₁)).mpr hnorm1]
      have hs_lt : |s| < 1 - t := by
        have hid : 4 * (1 - t - |s|) = (2 - |s|) ^ 2 - (s ^ 2 + 4 * t) := by
          rw [sub_sq, sq_abs]; ring
        linarith [sq_nonneg (2 - |s|), lt_of_not_ge hΔ]
      exact ⟨hs_lt, ht_gt⟩

private lemma pow_eq_horadam_complex_linear {s t : ℝ} {z : ℂ}
    (hz : z ^ 2 - (s : ℂ) * z - (t : ℂ) = 0) (n : ℕ) :
    z ^ n = Complex.ofReal (horadam (1 : ℝ) 0 s t n) +
      z * Complex.ofReal (horadam (0 : ℝ) 1 s t n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    have hrec : z ^ 2 = (s : ℂ) * z + (t : ℂ) := by linear_combination hz
    calc
      z ^ (n + 2) = z ^ 2 * z ^ n := by ring
      _ = (s : ℂ) * z ^ (n + 1) + (t : ℂ) * z ^ n := by rw [hrec]; ring
      _ = (s : ℂ) * (Complex.ofReal (horadam (1 : ℝ) 0 s t (n + 1)) +
              z * Complex.ofReal (horadam (0 : ℝ) 1 s t (n + 1))) +
            (t : ℂ) * (Complex.ofReal (horadam (1 : ℝ) 0 s t n) +
              z * Complex.ofReal (horadam (0 : ℝ) 1 s t n)) := by rw [ih0, ih1]
      _ = Complex.ofReal (horadam (1 : ℝ) 0 s t (n + 2)) +
            z * Complex.ofReal (horadam (0 : ℝ) 1 s t (n + 2)) := by
          rw [horadam_add_two, horadam_add_two]
          simp only [Complex.ofReal_add, Complex.ofReal_mul]; ring

/-- **Schur--Cohn / Jury stability criterion for Horadam sequences.** Every real Horadam
sequence `horadam a b s t` converges to `0` if and only if `|s| < 1 - t` and `-1 < t`. -/
theorem forall_tendsto_horadam_zero_iff (s t : ℝ) :
    (∀ a b : ℝ, Filter.Tendsto (horadam a b s t) Filter.atTop (nhds 0)) ↔
      |s| < 1 - t ∧ -1 < t := by
  constructor
  · intro htend
    rw [abs_lt_one_sub_and_neg_one_lt_iff_forall_root_norm_lt_one]
    intro z hz
    rw [isRoot_charPoly_orderTwo_complex_iff] at hz
    have hu : Filter.Tendsto (fun n : ℕ ↦ Complex.ofReal (horadam (1 : ℝ) 0 s t n))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (htend 1 0))
    have hv : Filter.Tendsto (fun n : ℕ ↦ Complex.ofReal (horadam (0 : ℝ) 1 s t n))
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (htend 0 1))
    have hz_pow : Filter.Tendsto (fun n : ℕ ↦ z ^ n) Filter.atTop (nhds 0) := by
      have hadd := hu.add (hv.const_mul z)
      rw [mul_zero, add_zero] at hadd
      exact hadd.congr fun n ↦ (pow_eq_horadam_complex_linear hz n).symm
    have hnorm : Filter.Tendsto (fun n : ℕ ↦ ‖z‖ ^ n) Filter.atTop (nhds 0) := by
      simpa only [norm_pow, norm_zero] using hz_pow.norm
    by_contra hge
    have hpow_ge : ∀ n : ℕ, (1 : ℝ) ≤ ‖z‖ ^ n := fun n ↦ one_le_pow₀ (le_of_not_gt hge)
    have hcontra : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm hpow_ge
    linarith
  · rintro ⟨hs, ht⟩ a b
    set Δ : ℝ := s ^ 2 + 4 * t
    rcases lt_trichotomy Δ 0 with hΔ_neg | hΔ_zero | hΔ_pos
    · have ht_neg : t < 0 := by nlinarith [sq_nonneg s]
      set r : ℝ := horadamEllipticModulus t
      set θ : ℝ := horadamEllipticAngle s t
      have hr_pos : 0 < r := horadamEllipticModulus_pos ht_neg
      have hr_lt : r < 1 := by
        dsimp only [r]
        rw [horadamEllipticModulus_def, Real.sqrt_lt' one_pos]
        linarith
      have hr_abs : |r| < 1 := by rwa [abs_of_pos hr_pos]
      have hsin_pos : 0 < Real.sin θ := sin_horadamEllipticAngle_pos hΔ_neg
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      set C : ℝ := (|b| + |a| * r) / Real.sin θ
      have hC_tend : Filter.Tendsto (fun n : ℕ ↦ C * r ^ n) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr_abs).const_mul C
      refine squeeze_zero_norm (fun n ↦ ?_) hC_tend
      rw [horadam_real_elliptic_succ a b hΔ_neg n, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg hr_pos.le n), mul_comm C (r ^ n)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr_pos.le n)
      have hsin_div : ∀ x : ℝ, |Real.sin x / Real.sin θ| ≤ 1 / Real.sin θ := fun x ↦ by
        rw [abs_div, abs_of_pos hsin_pos]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) hsin_pos.le
      have h1 : |b * (Real.sin ((n + 1 : ℕ) * θ) / Real.sin θ)| ≤ |b| / Real.sin θ := by
        rw [abs_mul]; simpa only [mul_one_div] using
          mul_le_mul_of_nonneg_left (hsin_div _) (abs_nonneg b)
      have h2 : |a * r * (Real.sin (n * θ) / Real.sin θ)| ≤ |a| * r / Real.sin θ := by
        rw [abs_mul, abs_mul, abs_of_pos hr_pos]; simpa only [mul_one_div] using
          mul_le_mul_of_nonneg_left (hsin_div _) (mul_nonneg (abs_nonneg a) hr_pos.le)
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [C]; ring))
    · set ρ : ℝ := s / 2
      have hρ_abs : |ρ| < 1 := by
        have hs_lt : s < 2 := by linarith [(abs_lt.mp hs).2]
        have hns_lt : -2 < s := by linarith [(abs_lt.mp hs).1]
        exact abs_lt.mpr ⟨by dsimp only [ρ]; linarith, by dsimp only [ρ]; linarith⟩
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      have hp1 : Filter.Tendsto (fun n : ℕ ↦ (a * ρ + (b - ρ * a)) * ρ ^ n)
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ_abs).const_mul (a * ρ + (b - ρ * a))
      have hp2 : Filter.Tendsto (fun n : ℕ ↦ (b - ρ * a) * ((n : ℝ) * ρ ^ n))
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using
          (tendsto_self_mul_const_pow_of_abs_lt_one hρ_abs).const_mul (b - ρ * a)
      have hsum : Filter.Tendsto
          (fun n : ℕ ↦ (a * ρ + (b - ρ * a)) * ρ ^ n + (b - ρ * a) * ((n : ℝ) * ρ ^ n))
          Filter.atTop (nhds 0) := by simpa only [add_zero] using hp1.add hp2
      refine hsum.congr fun n ↦ ?_
      rw [horadam_real_parabolic_succ a b hΔ_zero n]
      dsimp only [ρ]; ring
    · have hroots := abs_horadamRoot_lt_one_of_schurCohn hs ht
      have h1 : Filter.Tendsto
          (fun n : ℕ ↦ (b - a * horadamRootMinus s t) * horadamRootPlus s t ^ n)
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hroots.1).const_mul _
      have h2 : Filter.Tendsto
          (fun n : ℕ ↦ (b - a * horadamRootPlus s t) * horadamRootMinus s t ^ n)
          Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hroots.2).const_mul _
      have hdiv : Filter.Tendsto (fun n : ℕ ↦ ((b - a * horadamRootMinus s t) *
            horadamRootPlus s t ^ n - (b - a * horadamRootPlus s t) * horadamRootMinus s t ^ n) /
            (horadamRootPlus s t - horadamRootMinus s t)) Filter.atTop (nhds 0) := by
        simpa only [sub_zero, zero_div] using
          (h1.sub h2).div_const (horadamRootPlus s t - horadamRootMinus s t)
      exact hdiv.congr fun n ↦ (horadam_real_hyperbolic a b hΔ_pos n).symm

/-- **Schur--Cohn / Jury stability criterion for second-order linear recurrences.** Every real
solution of `orderTwo s (-t)` converges to `0` if and only if `|s| < 1 - t` and `-1 < t`. -/
theorem forall_tendsto_orderTwo_zero_iff (s t : ℝ) :
    (∀ u : ℕ → ℝ, (orderTwo s (-t)).IsSolution u → Filter.Tendsto u Filter.atTop (nhds 0)) ↔
      |s| < 1 - t ∧ -1 < t :=
  (forall_orderTwo_iff_forall_horadam s t).trans (forall_tendsto_horadam_zero_iff s t)

/-- **Complex-root stability criterion for Horadam sequences.** Every real Horadam sequence
`horadam a b s t` converges to `0` if and only if every complex root `z` of
`(orderTwo s (-t)).charPoly` satisfies `‖z‖ < 1`. -/
theorem forall_tendsto_horadam_zero_iff_complex_roots (s t : ℝ) :
    (∀ a b : ℝ, Filter.Tendsto (horadam a b s t) Filter.atTop (nhds 0)) ↔
      ∀ z : ℂ, ((orderTwo s (-t)).charPoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ < 1 :=
  (forall_tendsto_horadam_zero_iff s t).trans
    (abs_lt_one_sub_and_neg_one_lt_iff_forall_root_norm_lt_one s t)

/-- **Nonnegative-trace real-root stability criterion.** When `0 ≤ s` and `0 ≤ s ^ 2 + 4 * t`,
every real Horadam sequence `horadam a b s t` converges to `0` if and only if
`max (horadamRootPlus s t) (horadamRootMinus s t) < 1`. -/
theorem forall_tendsto_horadam_zero_iff_max_real_root_lt_one {s t : ℝ} (hs : 0 ≤ s)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) :
    (∀ a b : ℝ, Filter.Tendsto (horadam a b s t) Filter.atTop (nhds 0)) ↔
      max (horadamRootPlus s t) (horadamRootMinus s t) < 1 := by
  rw [forall_tendsto_horadam_zero_iff]
  have hle : horadamRootMinus s t ≤ horadamRootPlus s t := by
    rw [horadamRootMinus_def, horadamRootPlus_def]
    linarith [Real.sqrt_nonneg (s ^ 2 + 4 * t)]
  rw [max_eq_left hle]
  constructor
  · rintro ⟨hs_abs, ht⟩
    exact (abs_lt.mp (abs_horadamRoot_lt_one_of_schurCohn hs_abs ht).1).2
  · intro hplus
    rw [horadamRootPlus_def] at hplus
    have hsqrt_lt : Real.sqrt (s ^ 2 + 4 * t) < 2 - s := by linarith
    have hs_lt2 : s < 2 := by linarith [Real.sqrt_nonneg (s ^ 2 + 4 * t)]
    have hsq : s ^ 2 + 4 * t < (2 - s) ^ 2 := by
      linarith [(Real.sqrt_lt' (by linarith)).mp hsqrt_lt]
    have hs_abs : |s| < 1 - t := by rw [abs_of_nonneg hs]; linarith
    have ht_gt : -1 < t := by linarith [show s ^ 2 < 4 by nlinarith]
    exact ⟨hs_abs, ht_gt⟩

/-! ### Concrete positive and negative sharpness witnesses -/

/-- Positive elliptic oscillation witness: for `(s, t) = (1, -1)`, every nontrivial Horadam
sequence `horadam a b 1 (-1)` is strictly oscillatory. -/
theorem isStrictlyOscillatory_horadam_elliptic_witness (a b : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) :
    Function.IsStrictlyOscillatory (horadam a b 1 (-1)) := by
  refine (forall_isStrictlyOscillatory_horadam_iff (s := 1) (t := -1) (by norm_num)).mpr
    (fun r _ h0 ↦ ?_) a b hab
  nlinarith [sq_nonneg (r - 1 / 2)]

/-- Negative oscillation witness: the Fibonacci Horadam sequence `horadam 1 1 1 1` has a positive
characteristic root and fails to be weakly oscillatory. -/
theorem not_isWeaklyOscillatory_pos_root_witness :
    ¬ Function.IsWeaklyOscillatory (horadam (1 : ℝ) 1 1 1) := by
  rw [Function.isWeaklyOscillatory_iff]
  rintro ⟨hnot, _⟩
  have hge : ∀ n : ℕ, 1 ≤ horadam (1 : ℝ) 1 1 1 n := fun n ↦ by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n ih0 ih1 => rw [horadam_add_two]; linarith
  exact hnot ⟨0, fun n _ ↦ lt_of_lt_of_le one_pos (hge n)⟩

/-- Sharpness witness for `t ≠ 0` in strict oscillation: for `(s, t) = (-1, 0)`, the characteristic
polynomial `r ^ 2 + r` has no positive real roots, yet `horadam 1 0 (-1) 0` (with `a = 1 ≠ 0`)
vanishes for all `n ≥ 1` and is therefore weakly oscillatory without being strictly oscillatory. -/
theorem not_isStrictlyOscillatory_zero_coeff_witness :
    ¬ Function.IsStrictlyOscillatory (horadam (1 : ℝ) 0 (-1) 0) := by
  rw [Function.isStrictlyOscillatory_iff]
  intro h
  obtain ⟨⟨n, hn, hn_pos⟩, _⟩ := h 1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [horadam_eq_mul_pow_of_t_zero, zero_mul] at hn_pos
  exact lt_irrefl 0 hn_pos

/-- Positive Schur--Cohn stability witness: for `(s, t) = (1 / 2, -(1 / 4))`, every Horadam
sequence `horadam a b (1 / 2) (-(1 / 4))` converges to `0`. -/
theorem tendsto_horadam_zero_witness (a b : ℝ) :
    Filter.Tendsto (horadam a b (1 / 2) (-(1 / 4))) Filter.atTop (nhds 0) := by
  refine (forall_tendsto_horadam_zero_iff (1 / 2 : ℝ) (-(1 / 4 : ℝ))).mpr ?_ a b
  norm_num

/-- Negative stability and `0 ≤ s` sharpness witness: for `(s, t) = (-(3 / 2), 1)`, the
discriminant is positive and `max (horadamRootPlus (-(3 / 2)) 1) (horadamRootMinus (-(3 / 2)) 1)
= 1 / 2 < 1`, yet `horadam 1 (-2) (-(3 / 2)) 1` diverges as `(-2) ^ n` and does not converge to
`0`. -/
theorem not_tendsto_horadam_zero_neg_coeff_witness :
    ¬ Filter.Tendsto (horadam (1 : ℝ) (-2) (-(3 / 2)) 1) Filter.atTop (nhds 0) := by
  intro htend
  have hform : ∀ n : ℕ, horadam (1 : ℝ) (-2) (-(3 / 2)) 1 n = (-2 : ℝ) ^ n :=
    fun n ↦ horadam_one_eq_pow (by norm_num) n
  have htwo : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
  have hnorm : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa only [hform, Real.norm_eq_abs, abs_pow, abs_neg, htwo, norm_zero] using htend.norm
  have hge : ∀ n : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ n := fun n ↦ one_le_pow₀ (by norm_num)
  have hcontra : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm hge
  linarith

end LinearRecurrence
