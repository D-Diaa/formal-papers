module

public import PaperLib.Analysis.Sobolev.PeriodicVector.Projection

/-!
# Closed Periodic Vector Sobolev Balls and Quantitative Tail Decay

This module defines closed fractional Sobolev balls $\mathbb{B}_a(c_a) \subset
L^2(\mathbb{T}^d; E)$ on the $d$-dimensional unit torus `UnitAddTorus (Fin d)` with values in a
finite-dimensional real Hilbert space `E`, establishes basic geometric properties (symmetry,
zero membership, and $L^2$ norm bounds), proves quantitative $O((K + 1)^{-a})$ box Fourier
projection tail decay via `PeriodicVectorSobolev.norm_sub_boxFourierProj_le_of_le`, and constructs
a concrete non-constant Fourier-mode witness inside $\mathbb{B}_a(c_a)$.

## Main declarations

* `UnitAddTorus.sobolevBall`, `UnitAddTorus.euclideanSobolevBall`,
  `UnitAddTorus.sobolevBall_def`, `UnitAddTorus.mem_sobolevBall_iff`,
  `UnitAddTorus.mem_sobolevBall_iff_toL2`: closed Sobolev balls $\mathbb{B}_a(c_a)$ inside
  `TorusVectorL2 d E` and `TorusEuclideanL2 d m`.
* `UnitAddTorus.neg_mem_sobolevBall`, `UnitAddTorus.zero_mem_sobolevBall`,
  `UnitAddTorus.norm_le_of_mem_sobolevBall`: negation symmetry, origin membership, and $L^2$ norm
  domination for `0 ≤ a`.
* `UnitAddTorus.norm_torusBoxFourierProjL2_sub_le_of_mem_sobolevBall`,
  `UnitAddTorus.norm_torusBoxFourierProjL2_succ_sub_le_of_mem_sobolevBall`: quantitative
  $(1 + K^2)^{-a/2}$ and $(K + 1)^{-a}$ box Fourier approximation rates on $\mathbb{B}_a(c_a)$.
* `UnitAddTorus.exists_nontrivial_mem_sobolevBall`: concrete non-constant single-mode witness in
  `sobolevBall d E a c_a` under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set

namespace UnitAddTorus

/-- Closed fractional periodic vector Sobolev ball
$\mathbb{B}_a(c_a) = \{u \in L^2(\mathbb{T}^d; E) \mid \exists v \in H^a(\mathbb{T}^d; E),\,
v = u \wedge \|v\|_{H^a} \le c_a\}$. -/
def sobolevBall (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a c_a : ℝ) : Set (TorusVectorL2 d E) :=
  {u | ∃ v : PeriodicVectorSobolev d a E, v.val = u ∧ ‖v‖ ≤ c_a}

/-- Closed fractional periodic Euclidean Sobolev ball
$\mathbb{B}_a(c_a) \subset L^2(\mathbb{T}^d; \mathbb{R}^m)$. -/
abbrev euclideanSobolevBall (d m : ℕ) (a c_a : ℝ) : Set (TorusEuclideanL2 d m) :=
  sobolevBall d (EuclideanSpace ℝ (Fin m)) a c_a

/-- Definitional unfolding of `sobolevBall`. -/
theorem sobolevBall_def (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a c_a : ℝ) :
    sobolevBall d E a c_a = {u | ∃ v : PeriodicVectorSobolev d a E, v.val = u ∧ ‖v‖ ≤ c_a} := by
  rfl

/-- `0` belongs to `sobolevBall d E a c_a` whenever `0 ≤ c_a`. -/
theorem zero_mem_sobolevBall (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a c_a : ℝ} (hc : 0 ≤ c_a) :
    (0 : TorusVectorL2 d E) ∈ sobolevBall d E a c_a :=
  ⟨0, PeriodicVectorSobolev.val_zero, by simpa only [norm_zero] using hc⟩

section SobolevBall

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Membership characterization for `sobolevBall`. -/
@[simp, grind =]
theorem mem_sobolevBall_iff {a c_a : ℝ} {u : TorusVectorL2 d E} :
    u ∈ sobolevBall d E a c_a ↔ ∃ v : PeriodicVectorSobolev d a E, v.val = u ∧ ‖v‖ ≤ c_a :=
  Iff.rfl

/-- Membership characterization of `sobolevBall` via the contractive inclusion `toL2 ha` for
`0 ≤ a`. -/
theorem mem_sobolevBall_iff_toL2 {a c_a : ℝ} (ha : 0 ≤ a) {u : TorusVectorL2 d E} :
    u ∈ sobolevBall d E a c_a ↔
      ∃ v : PeriodicVectorSobolev d a E, PeriodicVectorSobolev.toL2 ha v = u ∧ ‖v‖ ≤ c_a := by
  simp only [mem_sobolevBall_iff, PeriodicVectorSobolev.toL2_apply]

/-- `sobolevBall` is symmetric under negation. -/
theorem neg_mem_sobolevBall {a c_a : ℝ} {u : TorusVectorL2 d E}
    (hu : u ∈ sobolevBall d E a c_a) : -u ∈ sobolevBall d E a c_a := by
  obtain ⟨v, rfl, hv⟩ := hu
  exact ⟨-v, PeriodicVectorSobolev.val_neg v, by simpa only [norm_neg] using hv⟩

/-- Every element of `sobolevBall d E a c_a` (`0 ≤ a`) has `L²` norm at most `c_a`. -/
theorem norm_le_of_mem_sobolevBall {a c_a : ℝ} (ha : 0 ≤ a) {u : TorusVectorL2 d E}
    (hu : u ∈ sobolevBall d E a c_a) : ‖u‖ ≤ c_a := by
  obtain ⟨v, rfl, hv⟩ := hu
  simpa only [PeriodicVectorSobolev.toL2_apply] using
    (PeriodicVectorSobolev.norm_toL2_le ha v).trans hv

/-- Box Fourier tail decay on `sobolevBall d E a c_a`:
`‖torusBoxFourierProjL2 K u - u‖ ≤ c_a * (1 + K^2)^(-a/2)` for `0 ≤ a`. -/
theorem norm_torusBoxFourierProjL2_sub_le_of_mem_sobolevBall {K : ℕ} {a c_a : ℝ}
    (ha : 0 ≤ a) {u : TorusVectorL2 d E} (hu : u ∈ sobolevBall d E a c_a) :
    ‖torusBoxFourierProjL2 K u - u‖ ≤ c_a * (1 + (K : ℝ) ^ 2) ^ (-a / 2) := by
  obtain ⟨v, rfl, hv⟩ := hu
  let v₀ : PeriodicVectorSobolev d 0 E := PeriodicVectorSobolev.toLower ha v
  have hnorm_eq :
      ‖torusBoxFourierProjL2 K v.val - v.val‖ =
        ‖v₀ - PeriodicVectorSobolev.boxFourierProj K v₀‖ := by
    rw [norm_sub_rev, ← PeriodicVectorSobolev.equivL2Zero.norm_map, map_sub]
    simp only [v₀, PeriodicVectorSobolev.equivL2Zero_apply, PeriodicVectorSobolev.val_toLower,
      PeriodicVectorSobolev.val_boxFourierProj]
  have htail := PeriodicVectorSobolev.norm_sub_boxFourierProj_le_of_le ha K v
  have hdiff_le : ‖v - PeriodicVectorSobolev.boxFourierProj K v‖ ≤ ‖v‖ := by
    have hpyth := PeriodicVectorSobolev.norm_sq_eq_boxFourierProj_add_sub K v
    have hsq : ‖v - PeriodicVectorSobolev.boxFourierProj K v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      nlinarith [sq_nonneg ‖PeriodicVectorSobolev.boxFourierProj K v‖]
    nlinarith [norm_nonneg (v - PeriodicVectorSobolev.boxFourierProj K v), norm_nonneg v]
  rw [hnorm_eq]
  refine htail.trans ?_
  rw [sub_zero, mul_comm]
  exact mul_le_mul_of_nonneg_right (hdiff_le.trans hv)
    (Real.rpow_pos_of_pos (by positivity) _).le

/-- Box Fourier tail decay on `[-K, K]^d = torusModeBox d (K + 1)`:
`‖torusBoxFourierProjL2 (K + 1) u - u‖ ≤ c_a * (K + 1)^(-a)` for `0 ≤ a` and `0 ≤ c_a`. -/
theorem norm_torusBoxFourierProjL2_succ_sub_le_of_mem_sobolevBall {K : ℕ} {a c_a : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c_a) {u : TorusVectorL2 d E} (hu : u ∈ sobolevBall d E a c_a) :
    ‖torusBoxFourierProjL2 (K + 1) u - u‖ ≤ c_a * ((K : ℝ) + 1) ^ (-a) := by
  have hbase := norm_torusBoxFourierProjL2_sub_le_of_mem_sobolevBall (K := K + 1) ha hu
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hsq_le : ((K : ℝ) + 1) ^ 2 ≤ 1 + ((K + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast
    linarith
  have hrpow_le : (1 + ((K + 1 : ℕ) : ℝ) ^ 2) ^ (-a / 2) ≤ ((K : ℝ) + 1) ^ (-a) := by
    have hpow : (((K : ℝ) + 1) ^ 2) ^ (a / 2) ≤ (1 + ((K + 1 : ℕ) : ℝ) ^ 2) ^ (a / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) hsq_le (by linarith)
    have hinv : (1 + ((K + 1 : ℕ) : ℝ) ^ 2) ^ (-(a / 2)) ≤ (((K : ℝ) + 1) ^ 2) ^ (-(a / 2)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (sq_nonneg _)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (sq_pos_of_pos hK1_pos) _) hpow
    have heq1 : -a / 2 = -(a / 2) := by ring
    have heq2 : (((K : ℝ) + 1) ^ 2) ^ (-(a / 2)) = ((K : ℝ) + 1) ^ (-a) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hK1_pos.le]
      congr 1
      ring
    rwa [heq1, ← heq2]
  exact hbase.trans (mul_le_mul_of_nonneg_left hrpow_le hc)

/-- Concrete non-constant single-mode witness inside `sobolevBall d E a c_a` whenever `0 < d`,
`Nontrivial E`, `0 ≤ a`, and `0 < c_a`. -/
theorem exists_nontrivial_mem_sobolevBall (hd : 0 < d) [Nontrivial E] {a c_a : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c_a) :
    ∃ u : TorusVectorL2 d E, u ∈ sobolevBall d E a c_a ∧ u ≠ 0 ∧
      torusCosCoeff u (Pi.single ⟨0, hd⟩ 1) ≠ 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let e₀ : E := ‖v₀‖⁻¹ • v₀
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv₀)]
  let k₀ : Fin d → ℤ := Pi.single ⟨0, hd⟩ 1
  have hk₀_ne : k₀ ≠ -k₀ := by
    intro h0
    have h := congrArg (fun f : Fin d → ℤ ↦ f ⟨0, hd⟩) h0
    simp [k₀] at h
  let w : ℝ := (1 + torusFreqSq k₀) ^ (-(a / 2)) * (c_a / 2)
  have hw_pos : 0 < w :=
    mul_pos (one_add_torusFreqSq_rpow_pos (-(a / 2)) k₀) (half_pos hc)
  let c : (Fin d → ℤ) → E := fun k ↦ if k = k₀ ∨ k = -k₀ then w • e₀ else 0
  let σ : (Fin d → ℤ) → E := 0
  have hc_even (k : Fin d → ℤ) : c (-k) = c k := by
    by_cases h1 : k = k₀ <;> by_cases h2 : k = -k₀ <;>
      simp [c, h1, h2, neg_eq_iff_eq_neg]
  have hσ_odd (k : Fin d → ℤ) : σ (-k) = -σ k := by simp [σ]
  have hsum : Summable fun k : Fin d → ℤ ↦
      (1 + torusFreqSq k) ^ a * (‖c k‖ ^ 2 + ‖σ k‖ ^ 2) := by
    refine summable_of_ne_finset_zero (s := {k₀, -k₀}) fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [c, σ, hk.1, hk.2]
  let v := PeriodicVectorSobolev.ofVectorFourierCoeffs ha c σ hc_even hσ_odd hsum
  have hv_sq : ‖v‖ ^ 2 = (1 + torusFreqSq k₀) ^ a * (2 * w ^ 2) := by
    rw [PeriodicVectorSobolev.norm_sq_ofVectorFourierCoeffs]
    rw [tsum_eq_sum (s := ({k₀, -k₀} : Finset (Fin d → ℤ)))]
    · rw [Finset.sum_pair hk₀_ne, torusFreqSq_neg]
      simp only [c, σ, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, add_zero, true_or, or_true,
        ↓reduceIte, norm_smul, he₀, mul_one, Real.norm_of_nonneg hw_pos.le]
      ring
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [c, σ, hk.1, hk.2]
  have hv_le : ‖v‖ ≤ c_a := by
    have hpos : 0 < 1 + torusFreqSq k₀ := one_add_torusFreqSq_pos k₀
    have hpow : (1 + torusFreqSq k₀) ^ a * w ^ 2 = (c_a / 2) ^ 2 := by
      dsimp only [w]
      rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le, ← mul_assoc,
        ← Real.rpow_add hpos]
      have hexp : a + -(a / 2) * (2 : ℕ) = 0 := by norm_num
      rw [hexp, Real.rpow_zero, one_mul]
    have hsq : ‖v‖ ^ 2 ≤ c_a ^ 2 := by
      rw [hv_sq]
      nlinarith [sq_nonneg c_a, hpow]
    nlinarith [norm_nonneg v, hc]
  have hcos_k₀ : torusCosCoeff v.val k₀ = w • e₀ := by
    rw [PeriodicVectorSobolev.torusCosCoeff_ofVectorFourierCoeffs]
    simp [c]
  have hcos_ne : torusCosCoeff v.val k₀ ≠ 0 := by
    rw [hcos_k₀]
    intro h0
    have hnorm := congrArg norm h0
    rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg hw_pos.le, norm_zero] at hnorm
    linarith
  refine ⟨v.val, ⟨v, rfl, hv_le⟩, ?_, hcos_ne⟩
  intro h0
  rw [h0, torusCosCoeff_lp_zero] at hcos_ne
  exact hcos_ne rfl

end SobolevBall

end UnitAddTorus
