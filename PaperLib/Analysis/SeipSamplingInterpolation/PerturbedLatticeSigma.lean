module

public import PaperLib.Analysis.SeipSamplingInterpolation.SquareLatticeSigma
public import Mathlib.Analysis.Meromorphic.Order

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Perturbed Square-Lattice Generating Function and Two-Sided Gaussian-Log Bounds

This module constructs the truncated perturbed Weierstrass generating function
`Complex.perturbedSigmaN` associated to a bounded-displacement perturbation `lam : ℤ × ℤ → ℂ`
of the square lattice `a (ℤ + I ℤ)` (`a > 0`), and establishes the analytic properties needed for
the Cauchy-residue Lagrange interpolation step of the Seip–Wallstén sampling sufficiency proof:

1. **Integer-box geometry** (`Complex.latticeLInf`, `Complex.latticeBox`): the `ℓ^∞` lattice norm
   and integer boxes `[-N, N]^2 ⊆ ℤ × ℤ`, with exact cardinality and shell-summation bounds.
2. **Meromorphicity and exact simple zeros** (`Complex.meromorphicAt_and_order_perturbedSigmaN`):
   inside `{z | ‖z‖ + M ≤ a * N}`, `perturbedSigmaN a M lam N` is meromorphic with exact simple
   zeros on `Set.range lam` and no poles (order `0` off `Set.range lam`).
3. **Master two-sided Gaussian-log bounds** (`Complex.exists_master_bounds_perturbedSigmaN`):
   uniform two-sided estimates of `‖perturbedSigmaN a M lam N ζ‖` matching
   `exp (π / (2 a²) ‖ζ‖² ± C* (1 + ‖ζ‖) log (2 + ‖ζ‖))` times the finite product over the nearby
   lattice box `Complex.perturbedNearFinset a M δ ζ`.

## Main declarations

- `Complex.latticeLInf`, `Complex.latticeLInf_def`, `Complex.latticeBox`, `Complex.latticeBox_def`,
  `Complex.mem_latticeBox_iff`, `Complex.card_latticeBox`,
  `Complex.mul_latticeLInf_le_norm_squareLatticePoint`: integer-box geometry on `ℤ × ℤ`.
- `Complex.absorb_linear_log_into_sq`, `Complex.eventually_ne_squareLatticePoint`: analytic
  growth-absorption and lattice-avoidance lemmas.
- `Complex.perturbedCutoff`, `Complex.perturbedCutoff_def`, `Complex.perturbedNearRadius`,
  `Complex.perturbedNearRadius_def`, `Complex.perturbedNearFinset`,
  `Complex.perturbedNearFinset_def`, `Complex.mem_perturbedNearFinset_iff`,
  `Complex.card_perturbedNearFinset_le`, `Complex.mul_ge_of_perturbedCutoff_le`:
  cutoff and local near-zero finset API.
- `Complex.perturbedSigmaN`, `Complex.perturbedSigmaN_def`,
  `Complex.meromorphicAt_and_order_perturbedSigmaN`,
  `Complex.exists_master_bounds_perturbedSigmaN`: truncated perturbed generating function,
  meromorphic order classification, and uniform two-sided Gaussian-log bounds.
-/

public noncomputable section

open Filter Metric Set TopologicalSpace Topology
open scoped Real

namespace Complex

/-! ### 1. Integer-Box Geometry and Shell Sums -/

section IntegerBox

/-- The `ℓ^∞` integer norm `max |p.1| |p.2|` on `ℤ × ℤ`. -/
def latticeLInf (p : ℤ × ℤ) : ℕ := max p.1.natAbs p.2.natAbs

/-- Definitional formula for `Complex.latticeLInf`. -/
theorem latticeLInf_def (p : ℤ × ℤ) : latticeLInf p = max p.1.natAbs p.2.natAbs := by rfl

/-- The square integer box `[-N, N] × [-N, N] ⊆ ℤ × ℤ`. -/
def latticeBox (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Definitional formula for `Complex.latticeBox`. -/
theorem latticeBox_def (N : ℕ) :
    latticeBox N = Finset.Icc (-(N : ℤ)) (N : ℤ) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ) := by rfl

/-- Membership in `Complex.latticeBox N` is equivalent to `Complex.latticeLInf p ≤ N`. -/
@[simp] theorem mem_latticeBox_iff {N : ℕ} {p : ℤ × ℤ} : p ∈ latticeBox N ↔ latticeLInf p ≤ N := by
  simp only [latticeBox, Finset.mem_product, Finset.mem_Icc, latticeLInf, max_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> omega

private lemma latticeBox_mono {M N : ℕ} (h : M ≤ N) : latticeBox M ⊆ latticeBox N :=
  fun _ hp ↦ mem_latticeBox_iff.mpr ((mem_latticeBox_iff.mp hp).trans h)

/-- Exact cardinality of `Complex.latticeBox N`. -/
theorem card_latticeBox (N : ℕ) : (latticeBox N).card = (2 * N + 1) ^ 2 := by
  simp only [latticeBox, Finset.card_product, Int.card_Icc, sq]
  rw [show ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 by omega]

private lemma card_latticeBox_sdiff {k : ℕ} (hk : 1 ≤ k) :
    (latticeBox k \ latticeBox (k - 1)).card = 8 * k := by
  rw [Finset.card_sdiff_of_subset (latticeBox_mono (Nat.sub_le k 1)), card_latticeBox,
    card_latticeBox]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [Nat.add_sub_cancel]
  have : (2 * (m + 1) + 1) ^ 2 = (2 * m + 1) ^ 2 + 8 * (m + 1) := by ring
  omega

/-- Lower bound `a * latticeLInf p ≤ ‖squareLatticePoint a p‖` for `a > 0`. -/
theorem mul_latticeLInf_le_norm_squareLatticePoint {a : ℝ} (ha : 0 < a) (p : ℤ × ℤ) :
    a * (latticeLInf p : ℝ) ≤ ‖squareLatticePoint a p‖ := by
  have h1 : a * (p.1.natAbs : ℝ) ≤ ‖squareLatticePoint a p‖ :=
    (by rw [squareLatticePoint_re, abs_mul, abs_of_pos ha, ← Int.cast_abs, ← Int.natCast_natAbs,
          Int.cast_natCast] : a * (p.1.natAbs : ℝ) = |(squareLatticePoint a p).re|).le.trans
      (Complex.abs_re_le_norm _)
  have h2 : a * (p.2.natAbs : ℝ) ≤ ‖squareLatticePoint a p‖ :=
    (by rw [squareLatticePoint_im, abs_mul, abs_of_pos ha, ← Int.cast_abs, ← Int.natCast_natAbs,
          Int.cast_natCast] : a * (p.2.natAbs : ℝ) = |(squareLatticePoint a p).im|).le.trans
      (Complex.abs_im_le_norm _)
  rw [latticeLInf_def]
  rcases max_choice p.1.natAbs p.2.natAbs with h | h <;> rw [h] <;> assumption

private lemma half_mul_latticeLInf_le_norm_sub_nearest {a : ℝ} (ha : 0 < a) (z : ℂ) (p : ℤ × ℤ) :
    (a / 2) * (latticeLInf (p - nearestSquareLattice a z) : ℝ) ≤ ‖z - squareLatticePoint a p‖ := by
  set p₀ := nearestSquareLattice a z; set w := z - squareLatticePoint a p₀
  have hw := norm_sub_nearestSquareLattice_re_im ha z
  have hsub : z - squareLatticePoint a p = w - squareLatticePoint a (p - p₀) := by
    simp only [w, squareLatticePoint_apply, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring
  have hcoord : ∀ {x : ℝ} {k : ℤ}, |x| ≤ a / 2 → (a / 2) * (k.natAbs : ℝ) ≤ |x - a * k| := by
    intro x k hx; by_cases hk : k.natAbs = 0
    · simp [hk]
    · have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have htri : |a * (k : ℝ)| - |x| ≤ |x - a * (k : ℝ)| := by
        simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (a * (k : ℝ)) x
      have hab : |a * (k : ℝ)| = a * (k.natAbs : ℝ) := by
        rw [abs_mul, abs_of_pos ha, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      nlinarith
  have h1 : (a / 2) * ((p - p₀).1.natAbs : ℝ) ≤ ‖z - squareLatticePoint a p‖ := by
    rw [hsub]
    exact (hcoord hw.1).trans_eq (by rw [← squareLatticePoint_re, ← sub_re]) |>.trans
      (Complex.abs_re_le_norm _)
  have h2 : (a / 2) * ((p - p₀).2.natAbs : ℝ) ≤ ‖z - squareLatticePoint a p‖ := by
    rw [hsub]
    exact (hcoord hw.2).trans_eq (by rw [← squareLatticePoint_im, ← sub_im]) |>.trans
      (Complex.abs_im_le_norm _)
  rw [latticeLInf_def]
  rcases max_choice (p - p₀).1.natAbs (p - p₀).2.natAbs with h | h <;> rw [h] <;> assumption

private lemma sum_latticeBox_shell_eq (g : ℕ → ℝ) (N : ℕ) :
    ∑ p ∈ latticeBox N \ latticeBox 0, g (latticeLInf p) =
      ∑ k ∈ Finset.Icc 1 N, (8 * (k : ℝ)) * g k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : latticeBox (N + 1) \ latticeBox 0 =
        (latticeBox N \ latticeBox 0) ∪ (latticeBox (N + 1) \ latticeBox N) := by
      ext p; simp only [Finset.mem_sdiff, Finset.mem_union, mem_latticeBox_iff]; omega
    have hdisj : Disjoint (latticeBox N \ latticeBox 0) (latticeBox (N + 1) \ latticeBox N) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    have hshell : ∑ p ∈ latticeBox (N + 1) \ latticeBox N, g (latticeLInf p) =
        (8 * ((N + 1 : ℕ) : ℝ)) * g (N + 1) := by
      have hcongr : ∀ p ∈ latticeBox (N + 1) \ latticeBox N, g (latticeLInf p) = g (N + 1) := by
        intro p hp
        simp only [Finset.mem_sdiff, mem_latticeBox_iff] at hp
        exact congrArg g (by omega)
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        show latticeBox (N + 1) \ latticeBox N = latticeBox (N + 1) \ latticeBox ((N + 1) - 1) from
          rfl,
        card_latticeBox_sdiff (Nat.succ_pos N), nsmul_eq_mul]
      push_cast; ring
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_union hdisj, ih, hshell, hIcc, Finset.sum_insert (by simp), add_comm]

private lemma sum_latticeBox_inv_latticeLInf (N : ℕ) :
    ∑ p ∈ latticeBox N \ latticeBox 0, ((latticeLInf p : ℝ))⁻¹ = 8 * (N : ℝ) := by
  rw [sum_latticeBox_shell_eq (fun k ↦ (k : ℝ)⁻¹), Finset.sum_congr rfl fun k hk ↦ by
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at hk; omega)
      field_simp [hk0],
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

private lemma sum_latticeBox_inv_latticeLInf_sq (N : ℕ) :
    ∑ p ∈ latticeBox N \ latticeBox 0, (((latticeLInf p : ℝ)) ^ 2)⁻¹ ≤
      8 * (1 + Real.log (max 1 (N : ℝ))) := by
  have hlog : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 n, ((k : ℝ))⁻¹ ≤ 1 + Real.log (max 1 (n : ℝ)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
        rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
        have h1 := Real.one_sub_inv_le_log_of_pos
          (show 0 < ((n + 1 : ℕ) : ℝ) / (n : ℝ) by positivity)
        rw [Real.log_div (by positivity) (by positivity),
          show 1 - (((n + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹ = (((n + 1 : ℕ) : ℝ))⁻¹ by
            push_cast; field_simp; ring] at h1
        rw [max_eq_right hn1] at ih
        rw [max_eq_right (by push_cast; linarith : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]; linarith
  rw [sum_latticeBox_shell_eq (fun k ↦ ((k : ℝ) ^ 2)⁻¹), Finset.sum_congr rfl fun k hk ↦ by
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at hk; omega)
      change (8 * (k : ℝ)) * ((k : ℝ) ^ 2)⁻¹ = 8 * (k : ℝ)⁻¹; field_simp [hk0],
    ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hlog N) (by norm_num)

private lemma sum_latticeBox_sdiff_inv_latticeLInf_cube {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (h12 : N₁ ≤ N₂) :
    ∑ p ∈ latticeBox N₂ \ latticeBox N₁, (((latticeLInf p : ℝ)) ^ 3)⁻¹ ≤ 8 / (N₁ : ℝ) := by
  have hsub : latticeBox N₁ \ latticeBox 0 ⊆ latticeBox N₂ \ latticeBox 0 :=
    Finset.sdiff_subset_sdiff (latticeBox_mono h12) Subset.rfl
  have hsd : latticeBox N₂ \ latticeBox N₁ =
      (latticeBox N₂ \ latticeBox 0) \ (latticeBox N₁ \ latticeBox 0) := by
    ext p; simp only [Finset.mem_sdiff, mem_latticeBox_iff]; omega
  rw [hsd, Finset.sum_sdiff_eq_sub hsub, sum_latticeBox_shell_eq (fun k ↦ ((k : ℝ) ^ 3)⁻¹),
    sum_latticeBox_shell_eq (fun k ↦ ((k : ℝ) ^ 3)⁻¹),
    ← Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right h12)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h12
  have htel : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 (N₁ + m) \ Finset.Icc 1 N₁,
      (8 * (k : ℝ)) * ((k : ℝ) ^ 3)⁻¹ ≤ 8 * ((N₁ : ℝ)⁻¹ - ((N₁ + m : ℕ) : ℝ)⁻¹) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hins : Finset.Icc 1 (N₁ + (m + 1)) \ Finset.Icc 1 N₁ =
          insert (N₁ + m + 1) (Finset.Icc 1 (N₁ + m) \ Finset.Icc 1 N₁) := by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]
      have hp1 : (0 : ℝ) < (N₁ + m : ℕ) := by exact_mod_cast (by omega : 0 < N₁ + m)
      have hp2 : (0 : ℝ) < (N₁ + m + 1 : ℕ) := by exact_mod_cast (by omega : 0 < N₁ + m + 1)
      have hst : (8 * ((N₁ + m + 1 : ℕ) : ℝ)) * (((N₁ + m + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤
          8 * (((N₁ + m : ℕ) : ℝ)⁻¹ - ((N₁ + m + 1 : ℕ) : ℝ)⁻¹) := by
        rw [show (8 * ((N₁ + m + 1 : ℕ) : ℝ)) * (((N₁ + m + 1 : ℕ) : ℝ) ^ 3)⁻¹ =
            8 * (((N₁ + m + 1 : ℕ) : ℝ) ^ 2)⁻¹ by field_simp [hp2.ne'],
          inv_sub_inv hp1.ne' hp2.ne',
          show ((N₁ + m + 1 : ℕ) : ℝ) - ((N₁ + m : ℕ) : ℝ) = 1 by push_cast; ring, one_div]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hp1 hp2) (by push_cast; nlinarith))
          (by norm_num)
      have hcast : ((N₁ + (m + 1) : ℕ) : ℝ) = ((N₁ + m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_assoc N₁ m 1).symm
      rw [hcast]; linarith
  exact (htel m).trans (by
    rw [div_eq_mul_inv]; linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (N₁ + m))])

private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1 : 1 ≤ (1 - t) * Real.exp (2 * t) :=
    (by nlinarith : (1 : ℝ) ≤ (1 - t) * (1 + 2 * t)).trans
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * t)]) (by linarith))
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2 * t)).le
  rw [one_mul, mul_assoc, ← Real.exp_add] at h2; simpa using h2

/-- Absorption of sub-quadratic linear-logarithmic growth `A (1 + r) log (2 + r)` into
`η r² + C` for any `A ≥ 0` and `η > 0`. -/
theorem absorb_linear_log_into_sq {A η : ℝ} (hA : 0 ≤ A) (hη : 0 < η) :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r → A * (1 + r) * Real.log (2 + r) ≤ η * r ^ 2 + C := by
  let s : ℝ := η / (2 * (A + 1)); have hs : 0 < s := by positivity
  let B : ℝ := max 0 (-1 - Real.log s); have hB : 0 ≤ B := le_max_left _ _
  refine ⟨1 + (A + 1) * (2 * s + B) + ((A + 1) * (3 * s + B)) ^ 2 / (2 * η), by positivity,
    fun r hr ↦ ?_⟩
  have hlog : Real.log (2 + r) ≤ s * (2 + r) + B := by
    have h1 := Real.log_le_sub_one_of_pos (mul_pos hs (by linarith : 0 < 2 + r))
    rw [Real.log_mul hs.ne' (by linarith)] at h1; linarith [le_max_right 0 (-1 - Real.log s)]
  have hAs : A * s ≤ η / 2 := by
    rw [show A * s = (A / (A + 1)) * (η / 2) by dsimp only [s]; field_simp]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
  have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ A * (1 + r) by positivity)
  have h2 : A * (1 + r) * (s * (2 + r) + B) =
      (A * s) * r ^ 2 + (A * (3 * s + B)) * r + A * (2 * s + B) := by ring
  have hsq : 0 ≤ (η * r - (A + 1) * (3 * s + B)) ^ 2 / (2 * η) := by positivity
  have hcs : (η * r - (A + 1) * (3 * s + B)) ^ 2 / (2 * η) =
      (η / 2) * r ^ 2 - (A + 1) * (3 * s + B) * r + ((A + 1) * (3 * s + B)) ^ 2 / (2 * η) := by
    field_simp [hη.ne']; ring
  nlinarith [sq_nonneg r, mul_nonneg (show 0 ≤ 3 * s + B by positivity) hr]

private lemma norm_weierstrass_log_sub_le {u v : ℂ} (hu : ‖u‖ ≤ 1 / 2) (hv : ‖v‖ ≤ 1 / 2) :
    ‖(Complex.log (1 - u) + u) - (Complex.log (1 - v) + v)‖ ≤ 2 * max ‖u‖ ‖v‖ * ‖u - v‖ := by
  let r : ℝ := max ‖u‖ ‖v‖; have hr : r ≤ 1 / 2 := max_le hu hv
  let φ : ℂ → ℂ := fun t ↦ Complex.log (1 - t) + t
  have hderiv : ∀ t ∈ closedBall (0 : ℂ) r, HasDerivAt φ (-t / (1 - t)) t := fun t ht ↦ by
    rw [mem_closedBall_zero_iff] at ht
    have hre : 0 < (1 - t).re := by
      have := (Complex.abs_re_le_norm t).trans (ht.trans hr)
      rw [sub_re, one_re]; linarith [le_abs_self t.re]
    have hne : 1 - t ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
    have h2 : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) (-1 / (1 - t)) t :=
      ((hasDerivAt_id t).const_sub 1).clog (Or.inl hre)
    simpa [show -1 / (1 - t) + 1 = -t / (1 - t) by field_simp [hne]; ring] using
      h2.fun_add (hasDerivAt_id t)
  have hbound : ∀ t ∈ closedBall (0 : ℂ) r, ‖deriv φ t‖ ≤ 2 * r := fun t ht ↦ by
    rw [(hderiv t ht).deriv, norm_div, norm_neg]; rw [mem_closedBall_zero_iff] at ht
    have h1t : 1 / 2 ≤ ‖1 - t‖ := by
      have := norm_sub_norm_le (1 : ℂ) t; simp only [norm_one] at this; linarith
    calc ‖t‖ / ‖1 - t‖ ≤ r / (1 / 2) := div_le_div₀ (by positivity) ht (by norm_num) h1t
      _ = 2 * r := by ring
  simpa [φ, norm_sub_rev] using (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun t ht ↦ (hderiv t ht).differentiableAt) hbound
    (mem_closedBall_zero_iff.mpr (le_max_right _ _))
    (mem_closedBall_zero_iff.mpr (le_max_left _ _))

end IntegerBox

/-! ### 2. Truncated Perturbed Generating Function and Meromorphic Order -/

section PerturbedSigma

/-- Cutoff radius `⌈4 M / a⌉₊ + 2` separating the inner rational replacement box from the outer
Weierstrass-factorized annulus in `Complex.perturbedSigmaN`. -/
def perturbedCutoff (a M : ℝ) : ℕ := Nat.ceil (4 * M / a) + 2

/-- Definitional formula for `Complex.perturbedCutoff`. -/
theorem perturbedCutoff_def (a M : ℝ) : perturbedCutoff a M = Nat.ceil (4 * M / a) + 2 := by rfl

private def perturbedLogTerm (a : ℝ) (lam : ℤ × ℤ → ℂ) (p : ℤ × ℤ) (z : ℂ) : ℂ :=
  (Complex.log (1 - z / lam p) + z / lam p) -
    (Complex.log (1 - z / squareLatticePoint a p) + z / squareLatticePoint a p)

/-- Truncated perturbed Weierstrass generating function `F_N(z)` replacing the square-lattice
zeros `squareLatticePoint a p` inside `latticeBox N` by perturbed nodes `lam p` with genus-1
convergence factors outside `latticeBox (perturbedCutoff a M)`. -/
def perturbedSigmaN (a M : ℝ) (lam : ℤ × ℤ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  squareLatticeSigma a z *
    (∏ p ∈ latticeBox (perturbedCutoff a M), (z - lam p) / (z - squareLatticePoint a p)) *
    (∏ p ∈ latticeBox N \ latticeBox (perturbedCutoff a M),
      ((1 - z / lam p) / (1 - z / squareLatticePoint a p)) *
        cexp (z * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹)))

/-- Definitional formula for `Complex.perturbedSigmaN`. -/
theorem perturbedSigmaN_def (a M : ℝ) (lam : ℤ × ℤ → ℂ) (N : ℕ) (z : ℂ) :
    perturbedSigmaN a M lam N z =
      squareLatticeSigma a z *
        (∏ p ∈ latticeBox (perturbedCutoff a M), (z - lam p) / (z - squareLatticePoint a p)) *
        (∏ p ∈ latticeBox N \ latticeBox (perturbedCutoff a M),
          ((1 - z / lam p) / (1 - z / squareLatticePoint a p)) *
            cexp (z * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹))) := by rfl

private lemma perturbed_outside_bounds {a M : ℝ} (ha : 0 < a) {lam : ℤ × ℤ → ℂ}
    (hdisp : ∀ p, ‖lam p - squareLatticePoint a p‖ ≤ M)
    {p : ℤ × ℤ} (hp : p ∉ latticeBox (perturbedCutoff a M)) :
    4 * M + 2 * a < ‖squareLatticePoint a p‖ ∧
    (3 / 4 : ℝ) * ‖squareLatticePoint a p‖ ≤ ‖lam p‖ ∧
    ‖lam p‖ ≤ (5 / 4 : ℝ) * ‖squareLatticePoint a p‖ := by
  have hl : (perturbedCutoff a M : ℝ) + 1 ≤ (latticeLInf p : ℝ) := by
    exact_mod_cast Nat.lt_of_not_le (mt mem_latticeBox_iff.mpr hp)
  have hγ : 4 * M + 2 * a < ‖squareLatticePoint a p‖ := by
    have h1 := mul_latticeLInf_le_norm_squareLatticePoint ha p
    have h2 : 4 * M ≤ a * (Nat.ceil (4 * M / a) : ℝ) := (div_le_iff₀' ha).mp (Nat.le_ceil _)
    have h3 : 4 * M + 2 * a < a * ((perturbedCutoff a M : ℝ) + 1) := by
      dsimp only [perturbedCutoff]; push_cast; nlinarith
    linarith [mul_le_mul_of_nonneg_left hl ha.le]
  have hd := hdisp p
  have h1 := norm_sub_norm_le (squareLatticePoint a p) (lam p); rw [norm_sub_rev] at h1
  have h2 := norm_sub_norm_le (lam p) (squareLatticePoint a p)
  exact ⟨hγ, by linarith, by linarith⟩

private lemma norm_perturbedLogTerm_le {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) {lam : ℤ × ℤ → ℂ}
    (hdisp : ∀ p, ‖lam p - squareLatticePoint a p‖ ≤ M) {N : ℕ} (hN : perturbedCutoff a M ≤ N)
    {z : ℂ} (hz : ‖z‖ ≤ a * (N : ℝ) / 4) {p : ℤ × ℤ} (hp : p ∉ latticeBox N) :
    ‖z / lam p‖ ≤ 1 / 2 ∧ ‖z / squareLatticePoint a p‖ ≤ 1 / 4 ∧
    ‖perturbedLogTerm a lam p z‖ ≤ (8 * M * ‖z‖ ^ 2 / a ^ 3) * (((latticeLInf p : ℝ)) ^ 3)⁻¹ := by
  obtain ⟨hγ_gt, hlam_lo, _⟩ :=
    perturbed_outside_bounds ha hdisp (fun h ↦ hp (latticeBox_mono hN h))
  have hγ_pos : 0 < ‖squareLatticePoint a p‖ := by linarith
  have hlam_pos : 0 < ‖lam p‖ := by linarith
  have hγ_ge : a * (N : ℝ) ≤ ‖squareLatticePoint a p‖ :=
    (mul_le_mul_of_nonneg_left
      (by exact_mod_cast (Nat.lt_of_not_le (mt mem_latticeBox_iff.mpr hp)).le) ha.le).trans
      (mul_latticeLInf_le_norm_squareLatticePoint ha p)
  have hv : ‖z / squareLatticePoint a p‖ ≤ 1 / 4 := by rw [norm_div, div_le_iff₀ hγ_pos]; linarith
  have hu : ‖z / lam p‖ ≤ 1 / 2 := by rw [norm_div, div_le_iff₀ hlam_pos]; linarith
  have hdiff : ‖z / lam p - z / squareLatticePoint a p‖ ≤
      (4 / 3 : ℝ) * M * ‖z‖ / ‖squareLatticePoint a p‖ ^ 2 := by
    have hγ_ne : squareLatticePoint a p ≠ 0 := norm_pos_iff.mp hγ_pos
    have hlam_ne : lam p ≠ 0 := norm_pos_iff.mp hlam_pos
    rw [show z / lam p - z / squareLatticePoint a p =
          z * (squareLatticePoint a p - lam p) / (lam p * squareLatticePoint a p) by
          field_simp [hlam_ne, hγ_ne],
      norm_div, norm_mul, norm_mul, norm_sub_rev]
    calc ‖z‖ * ‖lam p - squareLatticePoint a p‖ / (‖lam p‖ * ‖squareLatticePoint a p‖)
        ≤ ‖z‖ * M / ((3 / 4 : ℝ) * ‖squareLatticePoint a p‖ * ‖squareLatticePoint a p‖) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hdisp p) (norm_nonneg z))
            (by positivity) (mul_le_mul_of_nonneg_right hlam_lo hγ_pos.le)
      _ = (4 / 3 : ℝ) * M * ‖z‖ / ‖squareLatticePoint a p‖ ^ 2 := by ring
  have hmax : max ‖z / lam p‖ ‖z / squareLatticePoint a p‖ ≤
      (4 / 3 : ℝ) * ‖z‖ / ‖squareLatticePoint a p‖ := by
    rw [norm_div, norm_div]
    refine max_le ?_ (div_le_div_of_nonneg_right (by linarith [norm_nonneg z]) hγ_pos.le)
    calc ‖z‖ / ‖lam p‖ ≤ ‖z‖ / ((3 / 4 : ℝ) * ‖squareLatticePoint a p‖) :=
          div_le_div_of_nonneg_left (norm_nonneg z) (by positivity) hlam_lo
      _ = (4 / 3 : ℝ) * ‖z‖ / ‖squareLatticePoint a p‖ := by ring
  have hlt : N < latticeLInf p := Nat.lt_of_not_le (mt mem_latticeBox_iff.mpr hp)
  have hl_pos : 0 < (latticeLInf p : ℝ) := by
    have : 1 ≤ N := by dsimp only [perturbedCutoff] at hN; omega
    exact_mod_cast (by omega : 0 < latticeLInf p)
  refine ⟨hu, hv, ?_⟩
  have hinv : (‖squareLatticePoint a p‖ ^ 3)⁻¹ ≤ (a ^ 3)⁻¹ * (((latticeLInf p : ℝ)) ^ 3)⁻¹ := by
    rw [← mul_inv, ← mul_pow]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_latticeLInf_le_norm_squareLatticePoint ha p) 3)
  calc ‖perturbedLogTerm a lam p z‖
      ≤ 2 * ((4 / 3 : ℝ) * ‖z‖ / ‖squareLatticePoint a p‖) *
          ((4 / 3 : ℝ) * M * ‖z‖ / ‖squareLatticePoint a p‖ ^ 2) :=
        (norm_weierstrass_log_sub_le hu (hv.trans (by norm_num))).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left hmax (by norm_num)) hdiff (norm_nonneg _)
            (by positivity))
    _ ≤ (8 * M * ‖z‖ ^ 2) * (‖squareLatticePoint a p‖ ^ 3)⁻¹ := by
        rw [show 2 * ((4 / 3 : ℝ) * ‖z‖ / ‖squareLatticePoint a p‖) *
            ((4 / 3 : ℝ) * M * ‖z‖ / ‖squareLatticePoint a p‖ ^ 2) =
            (32 / 9 : ℝ) * M * ‖z‖ ^ 2 / ‖squareLatticePoint a p‖ ^ 3 by ring, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖z‖]) (by positivity)
    _ ≤ (8 * M * ‖z‖ ^ 2 / a ^ 3) * (((latticeLInf p : ℝ)) ^ 3)⁻¹ := by
        calc _ ≤ (8 * M * ‖z‖ ^ 2) * ((a ^ 3)⁻¹ * (((latticeLInf p : ℝ)) ^ 3)⁻¹) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = _ := by rw [div_eq_mul_inv]; ring

private lemma annulus_prod_bounds {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) {lam : ℤ × ℤ → ℂ}
    (hdisp : ∀ p, ‖lam p - squareLatticePoint a p‖ ≤ M) {N₁ N : ℕ}
    (hN₁ : perturbedCutoff a M ≤ N₁) (h1N : N₁ ≤ N) {ζ : ℂ} (hζ : ‖ζ‖ ≤ a * (N₁ : ℝ) / 4) :
    Real.exp (-((16 * M / a ^ 2) * (1 + ‖ζ‖))) ≤
      ‖∏ p ∈ latticeBox N \ latticeBox N₁,
        ((1 - ζ / lam p) / (1 - ζ / squareLatticePoint a p)) *
          cexp (ζ * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹))‖ ∧
    ‖∏ p ∈ latticeBox N \ latticeBox N₁,
        ((1 - ζ / lam p) / (1 - ζ / squareLatticePoint a p)) *
          cexp (ζ * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹))‖ ≤
      Real.exp ((16 * M / a ^ 2) * (1 + ‖ζ‖)) := by
  have hexp_term : ∀ p ∈ latticeBox N \ latticeBox N₁,
      ((1 - ζ / lam p) / (1 - ζ / squareLatticePoint a p)) *
        cexp (ζ * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹)) =
      cexp (perturbedLogTerm a lam p ζ) := fun p hp ↦ by
    obtain ⟨hu, hv, _⟩ := norm_perturbedLogTerm_le ha hM hdisp hN₁ hζ (Finset.mem_sdiff.mp hp).2
    have h1 : 1 - ζ / lam p ≠ 0 := fun h0 ↦ by
      have : ‖ζ / lam p‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      linarith
    have h2 : 1 - ζ / squareLatticePoint a p ≠ 0 := fun h0 ↦ by
      have : ‖ζ / squareLatticePoint a p‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      linarith
    dsimp only [perturbedLogTerm]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_log h1, Complex.exp_log h2,
      show ζ * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹) =
        ζ / lam p - ζ / squareLatticePoint a p by ring, Complex.exp_sub]
    field_simp [h2, Complex.exp_ne_zero _]
  rw [Finset.prod_congr rfl hexp_term, ← Complex.exp_sum, Complex.norm_exp]
  have hN1_ge1 : 1 ≤ N₁ := by dsimp only [perturbedCutoff] at hN₁; omega
  have hN1_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hsum_norm : ‖∑ p ∈ latticeBox N \ latticeBox N₁, perturbedLogTerm a lam p ζ‖ ≤
      (16 * M / a ^ 2) * (1 + ‖ζ‖) :=
    calc ‖∑ p ∈ latticeBox N \ latticeBox N₁, perturbedLogTerm a lam p ζ‖
        ≤ (8 * M * ‖ζ‖ ^ 2 / a ^ 3) *
            ∑ p ∈ latticeBox N \ latticeBox N₁, (((latticeLInf p : ℝ)) ^ 3)⁻¹ := by
          rw [Finset.mul_sum]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦
            (norm_perturbedLogTerm_le ha hM hdisp hN₁ hζ (Finset.mem_sdiff.mp hp).2).2.2)
      _ ≤ 64 * M * (‖ζ‖ * (a * (N₁ : ℝ) / 4)) / (a ^ 3 * (N₁ : ℝ)) := by
          calc _ ≤ (8 * M * ‖ζ‖ ^ 2 / a ^ 3) * (8 / (N₁ : ℝ)) :=
                mul_le_mul_of_nonneg_left (sum_latticeBox_sdiff_inv_latticeLInf_cube hN1_ge1 h1N)
                  (by positivity)
            _ = 64 * M * ‖ζ‖ ^ 2 / (a ^ 3 * (N₁ : ℝ)) := by ring
            _ ≤ _ := by gcongr; rw [sq]; exact mul_le_mul_of_nonneg_left hζ (norm_nonneg ζ)
      _ = (16 * M / a ^ 2) * ‖ζ‖ := by field_simp [ha.ne', hN1_pos.ne']; ring
      _ ≤ (16 * M / a ^ 2) * (1 + ‖ζ‖) := by gcongr; linarith
  have habs := (Complex.abs_re_le_norm _).trans hsum_norm
  exact ⟨Real.exp_le_exp.mpr (by linarith [neg_le_of_abs_le habs]),
    Real.exp_le_exp.mpr (le_of_abs_le habs)⟩

/-- Every punctured neighborhood `𝓝[≠] z` eventually avoids all square-lattice points
`squareLatticePoint a p` (`a > 0`). -/
theorem eventually_ne_squareLatticePoint {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ∀ᶠ ζ in 𝓝[≠] z, ∀ p : ℤ × ℤ, ζ ≠ squareLatticePoint a p := by
  let S : Finset (ℤ × ℤ) := latticeBox (Nat.ceil ((‖z‖ + 1) / a) + 1)
  have hfin : {ζ : ℂ | ∀ p ∈ S, ζ ≠ squareLatticePoint a p} ∈ 𝓝[≠] z :=
    Filter.mem_of_superset ((Filter.biInter_finset_mem S).mpr fun p _ ↦ by
      by_cases hzp : z = squareLatticePoint a p
      · rw [hzp]; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds
          ((isOpen_ne : IsOpen {ζ : ℂ | ζ ≠ squareLatticePoint a p}).mem_nhds hzp))
      fun ζ hζ p hp ↦ Set.mem_iInter₂.mp hζ p hp
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)), hfin]
    with ζ hζb hζf p
  by_cases hp : p ∈ S
  · exact hζf p hp
  · intro heq; apply hp; rw [mem_latticeBox_iff]
    have h1 := mul_latticeLInf_le_norm_squareLatticePoint ha p
    have h2 : ‖ζ‖ < ‖z‖ + 1 := by
      have := norm_sub_norm_le ζ z; rw [mem_ball, dist_eq_norm] at hζb; linarith
    have h3 : (latticeLInf p : ℝ) ≤ (‖z‖ + 1) / a :=
      (le_div_iff₀' ha).mpr (by rw [← heq] at h1; linarith)
    have h4 : (latticeLInf p : ℝ) ≤ (Nat.ceil ((‖z‖ + 1) / a) : ℝ) + 1 :=
      h3.trans (by linarith [Nat.le_ceil ((‖z‖ + 1) / a)])
    exact_mod_cast h4

private lemma perturbedSigmaN_eq_split {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) {lam : ℤ × ℤ → ℂ}
    (hdisp : ∀ p, ‖lam p - squareLatticePoint a p‖ ≤ M) {N₁ N : ℕ}
    (hN0 : perturbedCutoff a M ≤ N₁) (h1N : N₁ ≤ N) {w : ℂ}
    (hav : ∀ p ∈ latticeBox N₁, w ≠ squareLatticePoint a p) :
    perturbedSigmaN a M lam N w =
      (squareLatticeSigma a w / ∏ p ∈ latticeBox N₁, (w - squareLatticePoint a p)) *
      (∏ p ∈ latticeBox N₁, (w - lam p)) *
      (∏ p ∈ latticeBox N₁ \ latticeBox (perturbedCutoff a M),
        (squareLatticePoint a p / lam p) *
          cexp (w * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹))) *
      (∏ p ∈ latticeBox N \ latticeBox N₁,
        ((1 - w / lam p) / (1 - w / squareLatticePoint a p)) *
          cexp (w * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹))) := by
  have hsp : latticeBox N \ latticeBox (perturbedCutoff a M) =
      (latticeBox N₁ \ latticeBox (perturbedCutoff a M)) ∪ (latticeBox N \ latticeBox N₁) := by
    ext p; simp only [Finset.mem_sdiff, Finset.mem_union, mem_latticeBox_iff]; omega
  have hdj : Disjoint (latticeBox N₁ \ latticeBox (perturbedCutoff a M))
      (latticeBox N \ latticeBox N₁) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hrew : ∀ p ∈ latticeBox N₁ \ latticeBox (perturbedCutoff a M),
      ((1 - w / lam p) / (1 - w / squareLatticePoint a p)) *
        cexp (w * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹)) =
      ((w - lam p) / (w - squareLatticePoint a p)) *
        ((squareLatticePoint a p / lam p) *
          cexp (w * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹))) := fun p hp ↦ by
    obtain ⟨hγ_gt, hlam_lo, _⟩ := perturbed_outside_bounds ha hdisp (Finset.mem_sdiff.mp hp).2
    have hγ_ne : squareLatticePoint a p ≠ 0 := norm_pos_iff.mp (by linarith)
    have hlam_ne : lam p ≠ 0 := norm_pos_iff.mp (by linarith)
    have hw_ne := sub_ne_zero.mpr (hav p (Finset.mem_sdiff.mp hp).1)
    have hgw_ne := sub_ne_zero.mpr (hav p (Finset.mem_sdiff.mp hp).1).symm
    rw [show 1 - w / lam p = (lam p - w) / lam p by field_simp [hlam_ne],
      show 1 - w / squareLatticePoint a p =
        (squareLatticePoint a p - w) / squareLatticePoint a p by field_simp [hγ_ne]]
    field_simp [hγ_ne, hlam_ne, hw_ne, hgw_ne]; ring
  have hcomb : (∏ p ∈ latticeBox (perturbedCutoff a M),
        (w - lam p) / (w - squareLatticePoint a p)) *
      (∏ p ∈ latticeBox N₁ \ latticeBox (perturbedCutoff a M),
        (w - lam p) / (w - squareLatticePoint a p)) =
      (∏ p ∈ latticeBox N₁, (w - lam p)) / (∏ p ∈ latticeBox N₁, (w - squareLatticePoint a p)) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (latticeBox_mono hN0), Finset.prod_div_distrib]
  dsimp only [perturbedSigmaN]
  rw [hsp, Finset.prod_union hdj, Finset.prod_congr rfl hrew, Finset.prod_mul_distrib]
  linear_combination squareLatticeSigma a w *
    (∏ p ∈ latticeBox N₁ \ latticeBox (perturbedCutoff a M),
      (squareLatticePoint a p / lam p) * cexp (w * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹))) *
    (∏ p ∈ latticeBox N \ latticeBox N₁,
      ((1 - w / lam p) / (1 - w / squareLatticePoint a p)) *
        cexp (w * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹))) * hcomb

/-- Inside `{z | ‖z‖ + M ≤ a * N}`, `Complex.perturbedSigmaN a M lam N` is meromorphic at `z`
with meromorphic order `1` on `Set.range lam` and `0` off `Set.range lam`. -/
theorem meromorphicAt_and_order_perturbedSigmaN {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {lam : ℤ × ℤ → ℂ} (hlam_inj : Function.Injective lam)
    (hdisp : ∀ p, ‖lam p - squareLatticePoint a p‖ ≤ M) {N : ℕ}
    (hN0 : perturbedCutoff a M ≤ N) {z : ℂ} (hzN : ‖z‖ + M ≤ a * (N : ℝ)) :
    MeromorphicAt (perturbedSigmaN a M lam N) z ∧
    (z ∈ Set.range lam → meromorphicOrderAt (perturbedSigmaN a M lam N) z = 1) ∧
    (z ∉ Set.range lam → meromorphicOrderAt (perturbedSigmaN a M lam N) z = 0) := by
  classical
  let U_fn : ℂ → ℂ := fun w ↦
    ∏ p ∈ latticeBox N \ latticeBox (perturbedCutoff a M),
      (squareLatticePoint a p / lam p) * cexp (w * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹))
  let Q_fn : ℂ → ℂ := fun w ↦
    squareLatticeSigma a w / ∏ p ∈ latticeBox N, (w - squareLatticePoint a p)
  let P_fn : ℂ → ℂ := fun w ↦ ∏ p ∈ latticeBox N, (w - lam p)
  have hU_an : AnalyticAt ℂ U_fn z := Finset.analyticAt_fun_prod _ fun _ _ ↦
    analyticAt_const.mul (analyticAt_id.mul analyticAt_const).cexp
  have hU_ne : U_fn z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
    obtain ⟨hγ_gt, hlam_lo, _⟩ := perturbed_outside_bounds ha hdisp (Finset.mem_sdiff.mp hp).2
    exact mul_ne_zero (div_ne_zero (norm_pos_iff.mp (by linarith))
      (norm_pos_iff.mp (by linarith))) (Complex.exp_ne_zero _)
  have hev_eq : perturbedSigmaN a M lam N =ᶠ[𝓝[≠] z] fun w ↦ Q_fn w * P_fn w * U_fn w := by
    filter_upwards [eventually_ne_squareLatticePoint ha z] with w hav
    simpa [Q_fn, P_fn, U_fn] using perturbedSigmaN_eq_split ha hM hdisp hN0 le_rfl (fun p _ ↦ hav p)
  have hsig_an : AnalyticAt ℂ (squareLatticeSigma a) z :=
    (differentiable_squareLatticeSigma a).differentiableOn.analyticOnNhd isOpen_univ z (mem_univ z)
  have hden_an : AnalyticAt ℂ (fun w ↦ ∏ p ∈ latticeBox N, (w - squareLatticePoint a p)) z :=
    Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_id.fun_sub analyticAt_const
  have hP_an : AnalyticAt ℂ P_fn z :=
    Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_id.fun_sub analyticAt_const
  have hQ_m : MeromorphicAt Q_fn z := hsig_an.meromorphicAt.fun_div hden_an.meromorphicAt
  have hprod_ord : ∀ (g : ℤ × ℤ → ℂ), Function.Injective g →
      meromorphicOrderAt (fun w ↦ ∏ p ∈ latticeBox N, (w - g p)) z =
        if ∃ p ∈ latticeBox N, g p = z then 1 else 0 := fun g hg ↦ by
    rw [meromorphicOrderAt_fun_prod
      fun _ _ ↦ (analyticAt_id.fun_sub analyticAt_const).meromorphicAt]
    have hzero : ∀ {p : ℤ × ℤ}, z ≠ g p → meromorphicOrderAt (fun w ↦ w - g p) z = 0 :=
      fun {p} hne ↦ by
        have hlin : AnalyticAt ℂ (fun w ↦ w - g p) z := analyticAt_id.fun_sub analyticAt_const
        rw [hlin.meromorphicOrderAt_eq, hlin.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hne)]; rfl
    by_cases hex : ∃ p ∈ latticeBox N, g p = z
    · obtain ⟨p₀, hp₀, rfl⟩ := hex
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨p₀, hp₀, rfl⟩ h, ← Finset.add_sum_erase _ _ hp₀,
        show meromorphicOrderAt (fun w ↦ w - g p₀) (g p₀) = 1 by simp,
        Finset.sum_eq_zero fun p hp ↦ hzero fun h ↦ Finset.ne_of_mem_erase hp (hg h.symm), add_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hex]
      exact Finset.sum_eq_zero fun p hp ↦ hzero fun h ↦ hex ⟨p, hp, h.symm⟩
  have hQ_ord : meromorphicOrderAt Q_fn z = 0 := by
    change meromorphicOrderAt
      (squareLatticeSigma a / fun w ↦ ∏ p ∈ latticeBox N, (w - squareLatticePoint a p)) z = 0
    rw [meromorphicOrderAt_div hsig_an.meromorphicAt hden_an.meromorphicAt,
      hprod_ord (squareLatticePoint a) (squareLatticePoint_injective ha)]
    by_cases hz_lat : ∃ p : ℤ × ℤ, squareLatticePoint a p = z
    · obtain ⟨p₀, hp₀⟩ := hz_lat
      have hp₀_box : p₀ ∈ latticeBox N := mem_latticeBox_iff.mpr (by
        have h1 := mul_latticeLInf_le_norm_squareLatticePoint ha p₀; rw [hp₀] at h1
        exact_mod_cast (by nlinarith : (latticeLInf p₀ : ℝ) ≤ (N : ℝ)))
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨p₀, hp₀_box, hp₀⟩ h, hsig_an.meromorphicOrderAt_eq,
        ← hp₀, analyticOrderAt_squareLatticeSigma_lattice ha p₀]; rfl
    · rw [ite_eq_right_iff.mpr fun ⟨p, _, hp⟩ ↦ absurd ⟨p, hp⟩ hz_lat,
        hsig_an.meromorphicOrderAt_eq, hsig_an.analyticOrderAt_eq_zero.mpr
          (mt (squareLatticeSigma_eq_zero_iff ha z).mp fun ⟨p, hp⟩ ↦ hz_lat ⟨p, hp.symm⟩)]; rfl
  have hP_ord : meromorphicOrderAt P_fn z = if z ∈ Set.range lam then 1 else 0 := by
    rw [hprod_ord lam hlam_inj]; congr 1; apply propext
    refine ⟨fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, mem_latticeBox_iff.mpr ?_, hp⟩⟩
    have h1 := mul_latticeLInf_le_norm_squareLatticePoint ha p
    have h2 := norm_sub_norm_le (squareLatticePoint a p) (lam p); rw [norm_sub_rev, hp] at h2
    have h3 : ‖z - squareLatticePoint a p‖ ≤ M := hp ▸ hdisp p
    exact_mod_cast (by nlinarith : (latticeLInf p : ℝ) ≤ (N : ℝ))
  have hU_ord : meromorphicOrderAt U_fn z = 0 := by
    rw [hU_an.meromorphicOrderAt_eq, hU_an.analyticOrderAt_eq_zero.mpr hU_ne]; rfl
  have hord : meromorphicOrderAt (perturbedSigmaN a M lam N) z =
      if z ∈ Set.range lam then 1 else 0 := by
    rw [meromorphicOrderAt_congr hev_eq]
    change meromorphicOrderAt (Q_fn * P_fn * U_fn) z = _
    rw [meromorphicOrderAt_mul (hQ_m.mul hP_an.meromorphicAt) hU_an.meromorphicAt,
      meromorphicOrderAt_mul hQ_m hP_an.meromorphicAt, hQ_ord, hP_ord, hU_ord, zero_add, add_zero]
  refine ⟨((hQ_m.fun_mul hP_an.meromorphicAt).fun_mul hU_an.meromorphicAt).congr hev_eq.symm,
    fun h ↦ by rw [hord]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
    fun h ↦ by rw [hord]; exact ite_eq_right_iff.mpr fun hp ↦ absurd hp h⟩

end PerturbedSigma

/-! ### 3. Master Two-Sided Gaussian-Log Bounds for `perturbedSigmaN` -/

section MasterBounds

/-- Local exclusion radius `2 M + a + δ` around `ζ` for the finite nearby-zero product. -/
def perturbedNearRadius (a M δ : ℝ) : ℝ := 2 * M + a + δ

/-- Definitional formula for `Complex.perturbedNearRadius`. -/
theorem perturbedNearRadius_def (a M δ : ℝ) : perturbedNearRadius a M δ = 2 * M + a + δ := by rfl

/-- Finite set of lattice indices `p ∈ ℤ × ℤ` with
`‖ζ - squareLatticePoint a p‖ ≤ perturbedNearRadius a M δ`. -/
def perturbedNearFinset (a M δ : ℝ) (ζ : ℂ) : Finset (ℤ × ℤ) :=
  ((latticeBox (Nat.ceil (perturbedNearRadius a M δ / (a / 2)) + 1)).image
      (· + nearestSquareLattice a ζ)).filter
    (fun p ↦ ‖ζ - squareLatticePoint a p‖ ≤ perturbedNearRadius a M δ)

/-- Definitional formula for `Complex.perturbedNearFinset`. -/
theorem perturbedNearFinset_def (a M δ : ℝ) (ζ : ℂ) :
    perturbedNearFinset a M δ ζ =
      ((latticeBox (Nat.ceil (perturbedNearRadius a M δ / (a / 2)) + 1)).image
          (· + nearestSquareLattice a ζ)).filter
        (fun p ↦ ‖ζ - squareLatticePoint a p‖ ≤ perturbedNearRadius a M δ) := by rfl

/-- Membership characterization of `Complex.perturbedNearFinset a M δ ζ` for `a > 0`. -/
theorem mem_perturbedNearFinset_iff {a M δ : ℝ} (ha : 0 < a) {ζ : ℂ} {p : ℤ × ℤ} :
    p ∈ perturbedNearFinset a M δ ζ ↔ ‖ζ - squareLatticePoint a p‖ ≤ perturbedNearRadius a M δ := by
  simp only [perturbedNearFinset, Finset.mem_filter, Finset.mem_image, and_iff_right_iff_imp]
  intro hle; refine ⟨p - nearestSquareLattice a ζ, mem_latticeBox_iff.mpr ?_, sub_add_cancel _ _⟩
  have h2 := (le_div_iff₀' (half_pos ha)).mpr
    ((half_mul_latticeLInf_le_norm_sub_nearest ha ζ p).trans hle)
  have h3 : latticeLInf (p - nearestSquareLattice a ζ) ≤
      Nat.ceil (perturbedNearRadius a M δ / (a / 2)) := by
    exact_mod_cast h2.trans (Nat.le_ceil _)
  exact h3.trans (Nat.le_succ _)

/-- Uniform cardinality bound on `Complex.perturbedNearFinset a M δ ζ` independent of `ζ`. -/
theorem card_perturbedNearFinset_le (a M δ : ℝ) (ζ : ℂ) :
    (perturbedNearFinset a M δ ζ).card ≤
      (2 * (Nat.ceil (perturbedNearRadius a M δ / (a / 2)) + 1) + 1) ^ 2 :=
  (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (card_latticeBox _).le)

private lemma one_add_norm_exp_bounds {w : ℂ} {t : ℝ} (hw : ‖w‖ ≤ t) (ht : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ ‖1 + w‖ ∧ ‖1 + w‖ ≤ Real.exp (2 * t) := by
  have ht0 : 0 ≤ t := (norm_nonneg w).trans hw
  refine ⟨?_, ((norm_add_le 1 w).trans (by simp [hw])).trans
    ((by linarith [Real.add_one_le_exp t] : 1 + t ≤ Real.exp t).trans
      (Real.exp_le_exp.mpr (by linarith)))⟩
  have htri := norm_sub_norm_le (1 : ℂ) (-w)
  simp only [norm_one, sub_neg_eq_add, norm_neg] at htri
  exact (exp_neg_two_mul_le_one_sub ht0 ht).trans (by linarith)

private lemma prod_exp_bounds {ι : Type*} (s : Finset ι) {f b : ι → ℝ} {B : ℝ}
    (hf0 : ∀ p ∈ s, 0 ≤ f p)
    (hterm : ∀ p ∈ s, Real.exp (-b p) ≤ f p ∧ f p ≤ Real.exp (b p))
    (hsum : ∑ p ∈ s, b p ≤ B) :
    Real.exp (-B) ≤ ∏ p ∈ s, f p ∧ ∏ p ∈ s, f p ≤ Real.exp B :=
  ⟨(Real.exp_le_exp.mpr (neg_le_neg hsum)).trans
      (by rw [← Finset.sum_neg_distrib, Real.exp_sum]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun p hp ↦ (hterm p hp).1),
    (Finset.prod_le_prod₀ hf0 fun p hp ↦ (hterm p hp).2).trans
      ((Real.exp_sum s b).symm ▸ Real.exp_le_exp.mpr hsum)⟩

private lemma far_ratio_prod_bounds {a M δ : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hδ : 0 < δ)
    {lam : ℤ × ℤ → ℂ} (hdisp : ∀ p, ‖lam p - squareLatticePoint a p‖ ≤ M)
    {N : ℕ} {ζ : ℂ} (hp₀_box : nearestSquareLattice a ζ ∈ latticeBox N) :
    Real.exp (-(64 * M / a * (N : ℝ))) ≤
      ∏ p ∈ latticeBox N \ perturbedNearFinset a M δ ζ,
        ‖(ζ - lam p) / (ζ - squareLatticePoint a p)‖ ∧
    ∏ p ∈ latticeBox N \ perturbedNearFinset a M δ ζ,
        ‖(ζ - lam p) / (ζ - squareLatticePoint a p)‖ ≤
      Real.exp (64 * M / a * (N : ℝ)) := by
  set p₀ := nearestSquareLattice a ζ
  have hp₀_near : p₀ ∈ perturbedNearFinset a M δ ζ := (mem_perturbedNearFinset_iff ha).mpr (by
    have hw := norm_sub_nearestSquareLattice_re_im ha ζ
    have := (Complex.norm_le_abs_re_add_abs_im (ζ - squareLatticePoint a p₀)).trans
      (by linarith [hw.1, hw.2] : |(ζ - squareLatticePoint a p₀).re| +
        |(ζ - squareLatticePoint a p₀).im| ≤ a)
    dsimp only [perturbedNearRadius]; linarith)
  refine prod_exp_bounds _ (fun _ _ ↦ norm_nonneg _)
    (b := fun p ↦ 2 * M / ‖ζ - squareLatticePoint a p‖) (fun p hp ↦ ?_) ?_
  · have hgt := lt_of_not_ge (mt (mem_perturbedNearFinset_iff ha).mpr (Finset.mem_sdiff.mp hp).2)
    have hden_pos : 0 < ‖ζ - squareLatticePoint a p‖ := by
      dsimp only [perturbedNearRadius] at hgt; linarith
    have hden_ne : ζ - squareLatticePoint a p ≠ 0 := norm_pos_iff.mp hden_pos
    have heq : (ζ - lam p) / (ζ - squareLatticePoint a p) =
        1 + (squareLatticePoint a p - lam p) / (ζ - squareLatticePoint a p) := by
      field_simp [hden_ne]; ring
    rw [heq]
    have hmul : 2 * (M / ‖ζ - squareLatticePoint a p‖) = 2 * M / ‖ζ - squareLatticePoint a p‖ := by
      ring
    have hneg : -2 * (M / ‖ζ - squareLatticePoint a p‖) =
        -(2 * M / ‖ζ - squareLatticePoint a p‖) := by ring
    have hbd := one_add_norm_exp_bounds (w := (squareLatticePoint a p - lam p) /
        (ζ - squareLatticePoint a p)) (t := M / ‖ζ - squareLatticePoint a p‖)
      (by rw [norm_div, norm_sub_rev]; exact div_le_div_of_nonneg_right (hdisp p) hden_pos.le)
      (by rw [div_le_iff₀ hden_pos]; dsimp only [perturbedNearRadius] at hgt; linarith)
    rwa [hmul, hneg] at hbd
  · have hshift : (latticeBox N \ perturbedNearFinset a M δ ζ).image (· - p₀) ⊆
        latticeBox (2 * N) \ latticeBox 0 := by
      intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hp1 := mem_latticeBox_iff.mp (Finset.mem_sdiff.mp hp).1
      have hp0l := mem_latticeBox_iff.mp hp₀_box
      have hne : p ≠ p₀ := fun h ↦ (Finset.mem_sdiff.mp hp).2 (h ▸ hp₀_near)
      simp only [Finset.mem_sdiff, mem_latticeBox_iff]
      refine ⟨by
          simp only [latticeLInf, Prod.fst_sub, Prod.snd_sub, max_le_iff] at hp1 hp0l ⊢; omega,
        fun h0 ↦ hne (by
          simp only [latticeLInf, Prod.fst_sub, Prod.snd_sub, max_le_iff, Nat.le_zero] at h0
          ext <;> omega)⟩
    have h1 : ∑ p ∈ latticeBox N \ perturbedNearFinset a M δ ζ,
          2 * M / ‖ζ - squareLatticePoint a p‖ ≤
        (4 * M / a) * ∑ p ∈ latticeBox N \ perturbedNearFinset a M δ ζ,
          ((latticeLInf (p - p₀) : ℝ))⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp ↦ ?_
      have hne : p ≠ p₀ := fun h ↦ (Finset.mem_sdiff.mp hp).2 (h ▸ hp₀_near)
      have hl_pos : (0 : ℝ) < (latticeLInf (p - p₀) : ℝ) := by
        have : 0 < latticeLInf (p - p₀) := Nat.pos_of_ne_zero fun h0 ↦ hne (by
          simp only [latticeLInf, Prod.fst_sub, Prod.snd_sub, max_eq_zero] at h0; ext <;> omega)
        exact_mod_cast this
      calc 2 * M / ‖ζ - squareLatticePoint a p‖
          ≤ 2 * M / ((a / 2) * (latticeLInf (p - p₀) : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (half_mul_latticeLInf_le_norm_sub_nearest ha ζ p)
        _ = (4 * M / a) * ((latticeLInf (p - p₀) : ℝ))⁻¹ := by
            field_simp [ha.ne', hl_pos.ne']; ring
    have h2 : ∑ p ∈ latticeBox N \ perturbedNearFinset a M δ ζ,
          ((latticeLInf (p - p₀) : ℝ))⁻¹ ≤
        8 * ((2 * N : ℕ) : ℝ) := by
      rw [← sum_latticeBox_inv_latticeLInf (2 * N),
        ← Finset.sum_image (f := fun q ↦ ((latticeLInf q : ℝ))⁻¹)
        (g := (· - p₀)) (fun _ _ _ _ h ↦ sub_left_inj.mp h)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hshift fun _ _ _ ↦ by positivity
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by push_cast; ring)

private lemma outside_ratio_exp_prod_bounds {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    {lam : ℤ × ℤ → ℂ} (hdisp : ∀ p, ‖lam p - squareLatticePoint a p‖ ≤ M)
    {N : ℕ} (ζ : ℂ) :
    let E := 16 * M / a * (N : ℝ) +
      (32 * M / (3 * a ^ 2)) * ‖ζ‖ * (1 + Real.log (max 1 (N : ℝ)))
    Real.exp (-E) ≤
      (∏ p ∈ latticeBox N \ latticeBox (perturbedCutoff a M), ‖squareLatticePoint a p / lam p‖ *
        ‖cexp (ζ * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹))‖) ∧
    (∏ p ∈ latticeBox N \ latticeBox (perturbedCutoff a M), ‖squareLatticePoint a p / lam p‖ *
      ‖cexp (ζ * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹))‖) ≤ Real.exp E := by
  intro E; let N₀ := perturbedCutoff a M
  refine prod_exp_bounds _ (fun _ _ ↦ by positivity) (b := fun p ↦
    2 * M / ‖squareLatticePoint a p‖ + (4 / 3 : ℝ) * M * ‖ζ‖ / ‖squareLatticePoint a p‖ ^ 2)
    (fun p hp ↦ ?_) ?_
  · obtain ⟨hγ_gt, hlam_lo, _⟩ := perturbed_outside_bounds ha hdisp (Finset.mem_sdiff.mp hp).2
    have hγ_pos : 0 < ‖squareLatticePoint a p‖ := by linarith
    have hlam_pos : 0 < ‖lam p‖ := by linarith
    have hγ_ne : squareLatticePoint a p ≠ 0 := norm_pos_iff.mp hγ_pos
    have hlam_ne : lam p ≠ 0 := norm_pos_iff.mp hlam_pos
    have h1w : lam p / squareLatticePoint a p =
        1 + (lam p - squareLatticePoint a p) / squareLatticePoint a p := by
      field_simp [hγ_ne]; ring
    have hrat_b := one_add_norm_exp_bounds (t := M / ‖squareLatticePoint a p‖)
      (by rw [norm_div]; exact div_le_div_of_nonneg_right (hdisp p) hγ_pos.le)
      (by rw [div_le_iff₀ hγ_pos]; linarith)
    rw [← h1w, norm_div] at hrat_b
    have hinv_b : Real.exp (-(2 * M / ‖squareLatticePoint a p‖)) ≤
          ‖squareLatticePoint a p / lam p‖ ∧
        ‖squareLatticePoint a p / lam p‖ ≤ Real.exp (2 * M / ‖squareLatticePoint a p‖) := by
      rw [norm_div, show ‖squareLatticePoint a p‖ / ‖lam p‖ =
        (‖lam p‖ / ‖squareLatticePoint a p‖)⁻¹ by rw [inv_div]]
      refine ⟨Real.exp_neg _ ▸ inv_anti₀ (div_pos hlam_pos hγ_pos)
        (by simpa [mul_div_assoc] using hrat_b.2), ?_⟩
      simpa [← Real.exp_neg, mul_div_assoc] using inv_anti₀ (Real.exp_pos _) hrat_b.1
    have hexp_re : |(ζ * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹)).re| ≤
        (4 / 3 : ℝ) * M * ‖ζ‖ / ‖squareLatticePoint a p‖ ^ 2 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [show ζ * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹) =
            ζ * (squareLatticePoint a p - lam p) / (lam p * squareLatticePoint a p) by
            field_simp [hγ_ne, hlam_ne],
        norm_div, norm_mul, norm_mul, norm_sub_rev]
      calc ‖ζ‖ * ‖lam p - squareLatticePoint a p‖ / (‖lam p‖ * ‖squareLatticePoint a p‖)
          ≤ ‖ζ‖ * M / ((3 / 4 : ℝ) * ‖squareLatticePoint a p‖ * ‖squareLatticePoint a p‖) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hdisp p) (norm_nonneg ζ))
              (by positivity) (mul_le_mul_of_nonneg_right hlam_lo hγ_pos.le)
        _ = (4 / 3 : ℝ) * M * ‖ζ‖ / ‖squareLatticePoint a p‖ ^ 2 := by ring
    rw [Complex.norm_exp, neg_add, Real.exp_add, Real.exp_add]
    exact ⟨mul_le_mul hinv_b.1 (Real.exp_le_exp.mpr (by linarith [neg_le_of_abs_le hexp_re]))
        (Real.exp_pos _).le (norm_nonneg _),
      mul_le_mul hinv_b.2 (Real.exp_le_exp.mpr (le_of_abs_le hexp_re))
        (Real.exp_pos _).le (Real.exp_pos _).le⟩
  · have hsub0 : latticeBox N \ latticeBox N₀ ⊆ latticeBox N \ latticeBox 0 :=
      Finset.sdiff_subset_sdiff Subset.rfl (latticeBox_mono (Nat.zero_le N₀))
    have hl_pos : ∀ {p : ℤ × ℤ}, p ∈ latticeBox N \ latticeBox N₀ → (0 : ℝ) < (latticeLInf p : ℝ) :=
      fun {p} hp ↦ by
        have := (Finset.mem_sdiff.mp (hsub0 hp)).2; rw [mem_latticeBox_iff] at this
        exact_mod_cast (by omega : 0 < latticeLInf p)
    have h1 : ∑ p ∈ latticeBox N \ latticeBox N₀, 2 * M / ‖squareLatticePoint a p‖ ≤
        16 * M / a * (N : ℝ) := by
      have hle : ∑ p ∈ latticeBox N \ latticeBox N₀, 2 * M / ‖squareLatticePoint a p‖ ≤
          (2 * M / a) * ∑ p ∈ latticeBox N \ latticeBox 0, ((latticeLInf p : ℝ))⁻¹ := by
        rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun _ _ _ ↦ by positivity)
        have := hl_pos hp
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_latticeLInf_le_norm_squareLatticePoint ha p)).trans_eq
          (by rw [div_mul_eq_div_div, div_eq_mul_inv])
      exact (sum_latticeBox_inv_latticeLInf N ▸ hle).trans_eq (by ring)
    have h2 : ∑ p ∈ latticeBox N \ latticeBox N₀,
          (4 / 3 : ℝ) * M * ‖ζ‖ / ‖squareLatticePoint a p‖ ^ 2 ≤
        (32 * M / (3 * a ^ 2)) * ‖ζ‖ * (1 + Real.log (max 1 (N : ℝ))) := by
      have hle : ∑ p ∈ latticeBox N \ latticeBox N₀,
            (4 / 3 : ℝ) * M * ‖ζ‖ / ‖squareLatticePoint a p‖ ^ 2 ≤
          ((4 / 3 : ℝ) * M * ‖ζ‖ / a ^ 2) *
            ∑ p ∈ latticeBox N \ latticeBox 0, (((latticeLInf p : ℝ)) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun _ _ _ ↦ by positivity)
        have := hl_pos hp
        exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity)
            (mul_latticeLInf_le_norm_squareLatticePoint ha p) 2)).trans_eq
          (by rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv])
      exact (hle.trans (mul_le_mul_of_nonneg_left (sum_latticeBox_inv_latticeLInf_sq N)
        (by positivity))).trans_eq (by ring)
    dsimp only [E]; rw [Finset.sum_add_distrib]; linarith

private lemma exp_tot_le_linear_log {a M C_N r : ℝ} {N : ℕ} (ha : 0 < a) (hM : 0 ≤ M)
    (hCN : 0 ≤ C_N) (hr : 0 ≤ r) (hN_le : (N : ℝ) ≤ C_N * (1 + r)) :
    64 * M / a * (N : ℝ) + (16 * M / a * (N : ℝ) +
      (32 * M / (3 * a ^ 2)) * r * (1 + Real.log (max 1 (N : ℝ)))) +
      (16 * M / a ^ 2) * (1 + r) ≤
    (((80 * M / a) * C_N + 16 * M / a ^ 2 +
      (32 * M / (3 * a ^ 2)) * (3 + 2 * Real.log (max 1 C_N)) + 1) / Real.log 2) *
      (1 + r) * Real.log (2 + r) := by
  let C_1 : ℝ := (80 * M / a) * C_N + 16 * M / a ^ 2
  let C_2 : ℝ := (32 * M / (3 * a ^ 2)) * (3 + 2 * Real.log (max 1 C_N))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log (2 + r) := Real.log_le_log (by norm_num) (by linarith)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlog2_lt : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hlc : 0 ≤ Real.log (max 1 C_N) := Real.log_nonneg (le_max_left _ _)
  have hC1 : 0 ≤ C_1 := by dsimp only [C_1]; positivity
  have hC2 : 0 ≤ C_2 := by dsimp only [C_2]; positivity
  have hlogN : 1 + Real.log (max 1 (N : ℝ)) ≤
      (3 + 2 * Real.log (max 1 C_N)) * Real.log (2 + r) := by
    have hlog1 : Real.log (max 1 (N : ℝ)) ≤ Real.log (max 1 C_N) + Real.log (2 + r) := by
      rw [← Real.log_mul (by positivity) (by linarith)]
      exact Real.log_le_log (by positivity) (max_le
        (le_trans (by norm_num : (1 : ℝ) ≤ 1 * 2)
          (mul_le_mul (le_max_left _ _) (by linarith) (by norm_num) (by positivity)))
        (hN_le.trans (mul_le_mul (le_max_right _ _) (by linarith) (by positivity) (by positivity))))
    nlinarith
  have hN1 : 64 * M / a * (N : ℝ) + 16 * M / a * (N : ℝ) ≤ (80 * M / a) * C_N * (1 + r) := by
    rw [show 64 * M / a * (N : ℝ) + 16 * M / a * (N : ℝ) = (80 * M / a) * (N : ℝ) by ring,
      mul_assoc]; gcongr
  have hN2 : (32 * M / (3 * a ^ 2)) * r * (1 + Real.log (max 1 (N : ℝ))) ≤
      C_2 * (1 + r) * Real.log (2 + r) := by
    calc _ ≤ (32 * M / (3 * a ^ 2)) * (1 + r) *
            ((3 + 2 * Real.log (max 1 C_N)) * Real.log (2 + r)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hlogN
            (by linarith [Real.log_nonneg (le_max_left (1 : ℝ) (N : ℝ))]) (by positivity)
      _ = C_2 * (1 + r) * Real.log (2 + r) := by dsimp only [C_2]; ring
  have hC1_exp : C_1 * (1 + r) = (80 * M / a) * C_N * (1 + r) + (16 * M / a ^ 2) * (1 + r) := by
    dsimp only [C_1]; ring
  have h2 : C_1 * (1 + r) ≤ (C_1 / Real.log 2) * (1 + r) * Real.log (2 + r) := by
    rw [show C_1 * (1 + r) = (C_1 / Real.log 2) * (1 + r) * Real.log 2 by field_simp [hlog2.ne']]
    gcongr
  have h3 : C_2 * (1 + r) * Real.log (2 + r) ≤
      ((C_2 + 1) / Real.log 2) * (1 + r) * Real.log (2 + r) := by
    have : C_2 ≤ (C_2 + 1) / Real.log 2 := (le_div_iff₀ hlog2).mpr (by nlinarith)
    gcongr; exact Real.log_nonneg (by linarith)
  have hcomb : (C_1 / Real.log 2) * (1 + r) * Real.log (2 + r) +
      ((C_2 + 1) / Real.log 2) * (1 + r) * Real.log (2 + r) =
      (((80 * M / a) * C_N + 16 * M / a ^ 2 +
        (32 * M / (3 * a ^ 2)) * (3 + 2 * Real.log (max 1 C_N)) + 1) / Real.log 2) *
        (1 + r) * Real.log (2 + r) := by dsimp only [C_1, C_2]; ring
  linarith

/-- Linear lower bound on `a * N` implied by the master truncation cutoff. -/
theorem mul_ge_of_perturbedCutoff_le {a M δ r : ℝ} {N : ℕ} (ha : 0 < a)
    (hN : max (perturbedCutoff a M)
      (Nat.ceil (4 * (r + perturbedNearRadius a M δ) / a) + 2) ≤ N) :
    4 * (r + perturbedNearRadius a M δ) + 2 * a ≤ a * (N : ℝ) := by
  have h1 := (div_le_iff₀' ha).mp (Nat.le_ceil (4 * (r + perturbedNearRadius a M δ) / a))
  have h2 : (Nat.ceil (4 * (r + perturbedNearRadius a M δ) / a) : ℝ) + 2 ≤ (N : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans hN
  nlinarith

/-- **Master two-sided Gaussian-log bounds for `Complex.perturbedSigmaN`**: for any `a > 0`,
`M ≥ 0`, and `δ > 0`, there exist uniform constants `c_lo, c_hi, C_star > 0` independent of `lam`
and `N` controlling `‖perturbedSigmaN a M lam N ζ‖` from above and below in terms of
`exp (π / (2 a²) ‖ζ‖² ± C_star (1 + ‖ζ‖) log (2 + ‖ζ‖))` times the local nearby-zero product. -/
theorem exists_master_bounds_perturbedSigmaN {a M δ : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hδ : 0 < δ) :
    ∃ c_lo > 0, ∃ c_hi > 0, ∃ C_star > 0,
      ∀ (lam : ℤ × ℤ → ℂ), (∀ p, ‖lam p - squareLatticePoint a p‖ ≤ M) →
      ∀ (N : ℕ) (ζ : ℂ),
        max (perturbedCutoff a M)
          (Nat.ceil (4 * (‖ζ‖ + perturbedNearRadius a M δ) / a) + 2) ≤ N →
        (∀ p, ζ ≠ squareLatticePoint a p) →
        c_lo * Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2 -
            C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) *
          (∏ p ∈ perturbedNearFinset a M δ ζ, ‖ζ - lam p‖) ≤
            ‖perturbedSigmaN a M lam N ζ‖ ∧
        ‖perturbedSigmaN a M lam N ζ‖ ≤
          c_hi * Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2 +
            C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)) *
          (∏ p ∈ perturbedNearFinset a M δ ζ, ‖ζ - lam p‖) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hsig⟩ := exists_two_sided_bounds_squareLatticeSigma ha
  let K_near : ℕ := (2 * (Nat.ceil (perturbedNearRadius a M δ / (a / 2)) + 1) + 1) ^ 2
  let c_lo : ℝ := c₁ * min 1 ((perturbedNearRadius a M δ)⁻¹) ^ K_near
  let c_hi : ℝ := c₂ * max 1 (2 / a) ^ K_near
  let N₀ : ℕ := perturbedCutoff a M
  let C_N : ℝ := (N₀ : ℝ) + 4 / a + 4 * perturbedNearRadius a M δ / a + 4
  let C_star : ℝ := ((80 * M / a) * C_N + 16 * M / a ^ 2 +
    (32 * M / (3 * a ^ 2)) * (3 + 2 * Real.log (max 1 C_N)) + 1) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnr_pos : 0 < perturbedNearRadius a M δ := by dsimp only [perturbedNearRadius]; linarith
  have hCN : 0 ≤ C_N := by dsimp only [C_N]; positivity
  have hlc : 0 ≤ Real.log (max 1 C_N) := Real.log_nonneg (le_max_left _ _)
  refine ⟨c_lo, mul_pos hc₁ (pow_pos (lt_min one_pos (inv_pos.mpr hnr_pos)) _),
    c_hi, mul_pos hc₂ (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _),
    C_star, by dsimp only [C_star]; positivity, fun lam hdisp N ζ hN_ge hζ_ne ↦ ?_⟩
  let N₁ : ℕ := max N₀ (Nat.ceil (4 * (‖ζ‖ + perturbedNearRadius a M δ) / a) + 2)
  have hN0 : N₀ ≤ N₁ := le_max_left _ _
  have hN1_mul : 4 * (‖ζ‖ + perturbedNearRadius a M δ) + 2 * a ≤ a * (N₁ : ℝ) :=
    mul_ge_of_perturbedCutoff_le ha le_rfl
  have hN1_le : (N₁ : ℝ) ≤ C_N * (1 + ‖ζ‖) := by
    have hceil := Nat.ceil_lt_add_one
      (show 0 ≤ 4 * (‖ζ‖ + perturbedNearRadius a M δ) / a by positivity)
    have h2 : (N₁ : ℝ) ≤ (N₀ : ℝ) + (4 * (‖ζ‖ + perturbedNearRadius a M δ) / a + 3) := by
      dsimp only [N₁]
      rcases max_choice N₀ (Nat.ceil (4 * (‖ζ‖ + perturbedNearRadius a M δ) / a) + 2) with h | h
      · rw [h]; linarith [show 0 ≤ 4 * (‖ζ‖ + perturbedNearRadius a M δ) / a + 3 by positivity]
      · rw [h]; push_cast; linarith
    have hexp : C_N * (1 + ‖ζ‖) = (N₀ : ℝ) + (4 * (‖ζ‖ + perturbedNearRadius a M δ) / a + 3) +
        ((N₀ : ℝ) * ‖ζ‖ + (4 * perturbedNearRadius a M δ / a) * ‖ζ‖ + 4 / a + 4 * ‖ζ‖ + 1) := by
      dsimp only [C_N]; ring
    linarith [show 0 ≤ (N₀ : ℝ) * ‖ζ‖ + (4 * perturbedNearRadius a M δ / a) * ‖ζ‖ +
      4 / a + 4 * ‖ζ‖ + 1 by positivity]
  have hnear_sub : perturbedNearFinset a M δ ζ ⊆ latticeBox N₁ := fun p hp ↦
    mem_latticeBox_iff.mpr (by
      have h1 := (mem_perturbedNearFinset_iff ha).mp hp
      have h2 := mul_latticeLInf_le_norm_squareLatticePoint ha p
      have h3 : ‖squareLatticePoint a p‖ ≤ ‖ζ‖ + perturbedNearRadius a M δ := by
        have := norm_sub_norm_le (squareLatticePoint a p) ζ; rw [norm_sub_rev] at this; linarith
      exact_mod_cast le_of_mul_le_mul_left (by nlinarith : a * (latticeLInf p : ℝ) ≤ a * (N₁ : ℝ))
        ha)
  set p₀ := nearestSquareLattice a ζ
  have hp₀_near : p₀ ∈ perturbedNearFinset a M δ ζ := (mem_perturbedNearFinset_iff ha).mpr (by
    have hw := norm_sub_nearestSquareLattice_re_im ha ζ
    have := (Complex.norm_le_abs_re_add_abs_im (ζ - squareLatticePoint a p₀)).trans
      (by linarith [hw.1, hw.2] : |(ζ - squareLatticePoint a p₀).re| +
        |(ζ - squareLatticePoint a p₀).im| ≤ a)
    dsimp only [perturbedNearRadius]; linarith)
  have hF_eq : ‖perturbedSigmaN a M lam N ζ‖ =
      (‖squareLatticeSigma a ζ‖ / ‖ζ - squareLatticePoint a p₀‖) *
      (∏ p ∈ perturbedNearFinset a M δ ζ, ‖ζ - lam p‖) *
      (∏ p ∈ (perturbedNearFinset a M δ ζ).erase p₀, (‖ζ - squareLatticePoint a p‖)⁻¹) *
      (∏ p ∈ latticeBox N₁ \ perturbedNearFinset a M δ ζ,
        ‖(ζ - lam p) / (ζ - squareLatticePoint a p)‖) *
      (∏ p ∈ latticeBox N₁ \ latticeBox N₀, ‖squareLatticePoint a p / lam p‖ *
        ‖cexp (ζ * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹))‖) *
      ‖∏ p ∈ latticeBox N \ latticeBox N₁,
        ((1 - ζ / lam p) / (1 - ζ / squareLatticePoint a p)) *
          cexp (ζ * ((lam p)⁻¹ - (squareLatticePoint a p)⁻¹))‖ := by
    rw [perturbedSigmaN_eq_split ha hM hdisp hN0 hN_ge (fun p _ ↦ hζ_ne p)]
    have hs := (Finset.union_sdiff_of_subset hnear_sub).symm
    have hnum_sp : ∏ p ∈ latticeBox N₁, (ζ - lam p) =
        (∏ p ∈ perturbedNearFinset a M δ ζ, (ζ - lam p)) *
          ∏ p ∈ latticeBox N₁ \ perturbedNearFinset a M δ ζ, (ζ - lam p) := by
      conv_lhs => rw [hs, Finset.prod_union Finset.disjoint_sdiff]
    have hden_sp : ∏ p ∈ latticeBox N₁, (ζ - squareLatticePoint a p) =
        (ζ - squareLatticePoint a p₀) *
          (∏ p ∈ (perturbedNearFinset a M δ ζ).erase p₀, (ζ - squareLatticePoint a p)) *
          ∏ p ∈ latticeBox N₁ \ perturbedNearFinset a M δ ζ, (ζ - squareLatticePoint a p) := by
      conv_lhs => rw [hs, Finset.prod_union Finset.disjoint_sdiff]
      rw [Finset.mul_prod_erase (perturbedNearFinset a M δ ζ)
        (fun p ↦ ζ - squareLatticePoint a p) hp₀_near]
    rw [hnum_sp, hden_sp]; dsimp only [N₀]
    rw [norm_mul, norm_mul (squareLatticeSigma a ζ / _ * _),
      norm_mul (squareLatticeSigma a ζ / _), norm_div, norm_mul, norm_mul, norm_mul,
      norm_prod, norm_prod, norm_prod, norm_prod, norm_prod]
    simp only [div_eq_mul_inv, mul_inv, Finset.prod_inv_distrib, Finset.prod_mul_distrib,
      norm_mul, norm_inv]; ring
  have hf1_pos : 0 < ‖ζ - squareLatticePoint a p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hζ_ne p₀))
  have hf1_lo : c₁ * Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2) ≤
      ‖squareLatticeSigma a ζ‖ / ‖ζ - squareLatticePoint a p₀‖ :=
    (le_div_iff₀ hf1_pos).mpr (by linarith [(hsig ζ).1])
  have hf1_hi : ‖squareLatticeSigma a ζ‖ / ‖ζ - squareLatticePoint a p₀‖ ≤
      c₂ * Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2) :=
    (div_le_iff₀ hf1_pos).mpr (by linarith [(hsig ζ).2])
  have hf3_lo : min 1 ((perturbedNearRadius a M δ)⁻¹) ^ K_near ≤
      ∏ p ∈ (perturbedNearFinset a M δ ζ).erase p₀, (‖ζ - squareLatticePoint a p‖)⁻¹ :=
    (pow_le_pow_of_le_one (le_min zero_le_one (inv_nonneg.mpr hnr_pos.le)) (min_le_left _ _)
      (Finset.card_erase_le.trans (card_perturbedNearFinset_le a M δ ζ))).trans (by
        rw [← Finset.prod_const (s := (perturbedNearFinset a M δ ζ).erase p₀)]
        exact Finset.prod_le_prod₀
          (fun _ _ ↦ le_min zero_le_one (inv_nonneg.mpr hnr_pos.le)) fun p hp ↦
            (min_le_right _ _).trans (inv_anti₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hζ_ne p)))
              ((mem_perturbedNearFinset_iff ha).mp (Finset.mem_of_mem_erase hp))))
  have hf3_hi : ∏ p ∈ (perturbedNearFinset a M δ ζ).erase p₀, (‖ζ - squareLatticePoint a p‖)⁻¹ ≤
      max 1 (2 / a) ^ K_near := by
    calc ∏ p ∈ (perturbedNearFinset a M δ ζ).erase p₀, (‖ζ - squareLatticePoint a p‖)⁻¹
        ≤ ∏ _p ∈ (perturbedNearFinset a M δ ζ).erase p₀, max 1 (2 / a) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)) fun p hp ↦
            ((inv_anti₀ (half_pos ha) (le_norm_sub_of_ne_nearestSquareLattice ha ζ
              (Finset.ne_of_mem_erase hp))).trans_eq (inv_div a 2)).trans (le_max_right 1 (2 / a))
      _ = max 1 (2 / a) ^ ((perturbedNearFinset a M δ ζ).erase p₀).card := Finset.prod_const _
      _ ≤ max 1 (2 / a) ^ K_near :=
          pow_le_pow_right₀ (le_max_left 1 (2 / a))
            (Finset.card_erase_le.trans (card_perturbedNearFinset_le a M δ ζ))
  have hf4 := far_ratio_prod_bounds ha hM hδ hdisp (hnear_sub hp₀_near)
  have hf5 := outside_ratio_exp_prod_bounds ha hM hdisp (N := N₁) ζ
  have hζ_le_N1 : ‖ζ‖ ≤ a * (N₁ : ℝ) / 4 := by linarith
  have hf6 := annulus_prod_bounds ha hM hdisp hN0 hN_ge hζ_le_N1
  set E_tot : ℝ := 64 * M / a * (N₁ : ℝ) + (16 * M / a * (N₁ : ℝ) +
    (32 * M / (3 * a ^ 2)) * ‖ζ‖ * (1 + Real.log (max 1 (N₁ : ℝ)))) +
    (16 * M / a ^ 2) * (1 + ‖ζ‖)
  have hE_le : E_tot ≤ C_star * (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖) :=
    exp_tot_le_linear_log ha hM hCN (norm_nonneg ζ) hN1_le
  have hP_nn : 0 ≤ ∏ p ∈ perturbedNearFinset a M δ ζ, ‖ζ - lam p‖ :=
    Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  constructor
  · rw [hF_eq]
    refine le_trans ?_ (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hf1_lo le_rfl
      hP_nn (by positivity)) hf3_lo (by positivity) (by positivity))
      hf4.1 (Real.exp_pos _).le (by positivity)) hf5.1 (Real.exp_pos _).le (by positivity))
      hf6.1 (Real.exp_pos _).le (by positivity))
    have hexp : Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2) * Real.exp (-(64 * M / a * (N₁ : ℝ))) *
        Real.exp (-(16 * M / a * (N₁ : ℝ) +
          32 * M / (3 * a ^ 2) * ‖ζ‖ * (1 + Real.log (max 1 (N₁ : ℝ))))) *
        Real.exp (-((16 * M / a ^ 2) * (1 + ‖ζ‖))) =
      Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2 - E_tot) := by
      dsimp only [E_tot]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hre : c₁ * Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2) *
        (∏ p ∈ perturbedNearFinset a M δ ζ, ‖ζ - lam p‖) *
        min 1 (perturbedNearRadius a M δ)⁻¹ ^ K_near *
        Real.exp (-(64 * M / a * (N₁ : ℝ))) *
        Real.exp (-(16 * M / a * (N₁ : ℝ) +
          32 * M / (3 * a ^ 2) * ‖ζ‖ * (1 + Real.log (max 1 (N₁ : ℝ))))) *
        Real.exp (-((16 * M / a ^ 2) * (1 + ‖ζ‖))) =
      c_lo * Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2 - E_tot) *
        (∏ p ∈ perturbedNearFinset a M δ ζ, ‖ζ - lam p‖) := by
      dsimp only [c_lo]
      linear_combination c₁ * min 1 (perturbedNearRadius a M δ)⁻¹ ^ K_near *
        (∏ p ∈ perturbedNearFinset a M δ ζ, ‖ζ - lam p‖) * hexp
    rw [hre]; gcongr
  · rw [hF_eq]
    refine (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hf1_hi le_rfl
      hP_nn (by positivity)) hf3_hi (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
      (by positivity)) hf4.2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity))
      hf5.2 (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity))
      hf6.2 (norm_nonneg _) (by positivity)).trans ?_
    have hexp : Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2) * Real.exp (64 * M / a * (N₁ : ℝ)) *
        Real.exp (16 * M / a * (N₁ : ℝ) +
          32 * M / (3 * a ^ 2) * ‖ζ‖ * (1 + Real.log (max 1 (N₁ : ℝ)))) *
        Real.exp ((16 * M / a ^ 2) * (1 + ‖ζ‖)) =
      Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2 + E_tot) := by
      dsimp only [E_tot]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hre : c₂ * Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2) *
        (∏ p ∈ perturbedNearFinset a M δ ζ, ‖ζ - lam p‖) * max 1 (2 / a) ^ K_near *
        Real.exp (64 * M / a * (N₁ : ℝ)) *
        Real.exp (16 * M / a * (N₁ : ℝ) +
          32 * M / (3 * a ^ 2) * ‖ζ‖ * (1 + Real.log (max 1 (N₁ : ℝ)))) *
        Real.exp ((16 * M / a ^ 2) * (1 + ‖ζ‖)) =
      c_hi * Real.exp ((π / (2 * a ^ 2)) * ‖ζ‖ ^ 2 + E_tot) *
        (∏ p ∈ perturbedNearFinset a M δ ζ, ‖ζ - lam p‖) := by
      dsimp only [c_hi]
      linear_combination c₂ * max 1 (2 / a) ^ K_near *
        (∏ p ∈ perturbedNearFinset a M δ ζ, ‖ζ - lam p‖) * hexp
    rw [hre]; gcongr

end MasterBounds

end Complex
