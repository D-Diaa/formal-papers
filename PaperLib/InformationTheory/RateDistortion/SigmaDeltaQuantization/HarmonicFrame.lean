module

public import PaperLib.InformationTheory.RateDistortion.SigmaDeltaQuantization.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Real Harmonic Frames, Uniform Variation Bounds, and Orthogonal-Mode Error Estimates

Construction of the real harmonic finite unit-norm tight frames `H_N^d` in
`EuclideanSpace ℝ (Fin d)` for all `d ≥ 1` and `N ≥ d`, proof of the unit-norm and `(N / d)`-tight
frame properties via discrete exponential sums, the uniform identity-permutation frame variation
bound `σ(H_N^d, id) ≤ π d / √3` (and its weakened form `2π(d + 1) / √3`), and the sharper
orthogonal-mode `O(N⁻¹)` first-order $\Sigma\Delta$ quantization error bound.

## Main definitions

- `PaperLib.InformationTheory.harmonicFrameSeq`, `PaperLib.InformationTheory.harmonicFrame`:
  the real harmonic unit-norm tight frame `H_N^d : Fin N → EuclideanSpace ℝ (Fin d)`.

## Main results

- `PaperLib.InformationTheory.norm_harmonicFrame`: every frame vector of `H_N^d` has Euclidean
  norm `1`.
- `PaperLib.InformationTheory.isTight_harmonicFrame`: `H_N^d` is an `(N / d)`-tight frame for
  `d ≥ 1` and `N ≥ d`.
- `PaperLib.InformationTheory.harmonicFrame_frameVariation_le_tight`,
  `PaperLib.InformationTheory.harmonicFrame_frameVariation_le`:
  uniform identity-permutation frame variation bounds `σ(H_N^d, id) ≤ π d / √3 ≤ 2π(d + 1) / √3`.
- `PaperLib.InformationTheory.harmonicFrame_sigmaDeltaApprox_variation_error_le_tight`,
  `PaperLib.InformationTheory.harmonicFrame_sigmaDeltaApprox_variation_error_le`:
  first-order $\Sigma\Delta$ reconstruction bounds for all `d ≥ 1` and `N ≥ d` obtained from
  the uniform identity-permutation frame variation bounds.
- `PaperLib.InformationTheory.harmonicFrame_sigmaDeltaApprox_error_le`,
  `PaperLib.InformationTheory.harmonicFrame_sigmaDeltaApprox_sharp_error_le`:
  sharper orthogonal-mode `O(N⁻¹)` reconstruction bounds, including
  `‖x - x̄‖ ≤ (δ d / (2 N)) * (1 + π √d)`.

## References

- J. J. Benedetto and M. Fickus, *Finite normalized tight frames*, Adv. Comput. Math. **18**
  (2003), 357–385. DOI: `10.1023/a:1021323312367`.
- J. J. Benedetto, A. M. Powell, and Ö. Yılmaz, *Sigma-delta quantization and finite frames*,
  IEEE ICASSP (2004). DOI: `10.1109/icassp.2004.1326700`.
- B. G. Bodmann and V. I. Paulsen, *Frame paths and error bounds for sigma-delta quantization*,
  Appl. Comput. Harmon. Anal. **22** (2007), 176–197. DOI: `10.1016/j.acha.2006.05.010`.
- O. Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser, 2003.
  DOI: `10.1007/978-0-8176-8224-8`.
- S. F. D. Waldron, *An Introduction to Finite Tight Frames*, Birkhäuser, 2018.
  DOI: `10.1007/978-0-8176-4815-2`.
-/

public section
noncomputable section

open Module (finrank)
open FiniteFrame (IsTight)
open scoped InnerProductSpace Real

namespace PaperLib.InformationTheory

/-! ### Construction of Real Harmonic Frames -/

section Definition

/-- Indexed sequence `k ↦ e_k` (`k : ℕ`) generating the real harmonic frame `H_N^d`. -/
def harmonicFrameSeq (d N k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦
    if d % 2 = 0 then
      let r : ℕ := i.val / 2
      let θ : ℝ := π * ((2 * r + 1 : ℕ) : ℝ) * (k : ℝ) / (N : ℝ)
      if i.val % 2 = 0 then Real.sqrt (2 / (d : ℝ)) * Real.cos θ
      else Real.sqrt (2 / (d : ℝ)) * Real.sin θ
    else
      if i.val = 0 then Real.sqrt (1 / (d : ℝ))
      else
        let r : ℕ := (i.val - 1) / 2
        let θ : ℝ := 2 * π * ((r + 1 : ℕ) : ℝ) * (k : ℝ) / (N : ℝ)
        if (i.val - 1) % 2 = 0 then Real.sqrt (2 / (d : ℝ)) * Real.cos θ
        else Real.sqrt (2 / (d : ℝ)) * Real.sin θ

/-- The real harmonic frame `H_N^d : Fin N → EuclideanSpace ℝ (Fin d)`. -/
def harmonicFrame (d N : ℕ) (j : Fin N) : EuclideanSpace ℝ (Fin d) :=
  harmonicFrameSeq d N j.val

/-- Definitional equation for `PaperLib.InformationTheory.harmonicFrame`. -/
theorem harmonicFrame_def (d N : ℕ) (j : Fin N) :
    harmonicFrame d N j = harmonicFrameSeq d N j.val := by rfl

@[simp, grind =]
theorem harmonicFrameSeq_apply_even_two_mul {m N k r : ℕ} (hr : r < m) :
    harmonicFrameSeq (2 * m) N k ⟨2 * r, by omega⟩ =
      Real.sqrt (2 / ((2 * m : ℕ) : ℝ)) *
        Real.cos (π * ((2 * r + 1 : ℕ) : ℝ) * (k : ℝ) / (N : ℝ)) := by
  have hev : ((2 * m) % 2 = 0) ↔ True := iff_true_intro (by omega)
  have hdiv : 2 * r / 2 = r := by omega
  have hmod : ((2 * r) % 2 = 0) ↔ True := iff_true_intro (by omega)
  dsimp only [harmonicFrameSeq]
  simp only [hev, hdiv, hmod, ↓reduceIte]

@[simp, grind =]
theorem harmonicFrameSeq_apply_even_two_mul_add_one {m N k r : ℕ} (hr : r < m) :
    harmonicFrameSeq (2 * m) N k ⟨2 * r + 1, by omega⟩ =
      Real.sqrt (2 / ((2 * m : ℕ) : ℝ)) *
        Real.sin (π * ((2 * r + 1 : ℕ) : ℝ) * (k : ℝ) / (N : ℝ)) := by
  have hev : ((2 * m) % 2 = 0) ↔ True := iff_true_intro (by omega)
  have hdiv : (2 * r + 1) / 2 = r := by omega
  have hmod : ((2 * r + 1) % 2 = 0) ↔ False := iff_false_intro (by omega)
  dsimp only [harmonicFrameSeq]
  simp only [hev, hdiv, hmod, ↓reduceIte]

@[simp, grind =]
theorem harmonicFrameSeq_apply_odd_zero (m N k : ℕ) :
    harmonicFrameSeq (2 * m + 1) N k 0 =
      Real.sqrt (1 / ((2 * m + 1 : ℕ) : ℝ)) := by
  have hodd : ((2 * m + 1) % 2 = 0) ↔ False := iff_false_intro (by omega)
  dsimp only [harmonicFrameSeq]
  simp only [hodd, Fin.val_zero, ↓reduceIte]

@[simp, grind =]
theorem harmonicFrameSeq_apply_odd_two_mul_add_one {m N k r : ℕ} (hr : r < m) :
    harmonicFrameSeq (2 * m + 1) N k ⟨2 * r + 1, by omega⟩ =
      Real.sqrt (2 / ((2 * m + 1 : ℕ) : ℝ)) *
        Real.cos (2 * π * ((r + 1 : ℕ) : ℝ) * (k : ℝ) / (N : ℝ)) := by
  have hodd : ((2 * m + 1) % 2 = 0) ↔ False := iff_false_intro (by omega)
  have hne : ((2 * r + 1 : ℕ) = 0) ↔ False := iff_false_intro (by omega)
  have hdiv : (2 * r + 1 - 1) / 2 = r := by omega
  have hmod : ((2 * r + 1 - 1) % 2 = 0) ↔ True := iff_true_intro (by omega)
  dsimp only [harmonicFrameSeq]
  simp only [hodd, hne, hdiv, hmod, ↓reduceIte]

@[simp, grind =]
theorem harmonicFrameSeq_apply_odd_two_mul_add_two {m N k r : ℕ} (hr : r < m) :
    harmonicFrameSeq (2 * m + 1) N k ⟨2 * r + 2, by omega⟩ =
      Real.sqrt (2 / ((2 * m + 1 : ℕ) : ℝ)) *
        Real.sin (2 * π * ((r + 1 : ℕ) : ℝ) * (k : ℝ) / (N : ℝ)) := by
  have hodd : ((2 * m + 1) % 2 = 0) ↔ False := iff_false_intro (by omega)
  have hne : ((2 * r + 2 : ℕ) = 0) ↔ False := iff_false_intro (by omega)
  have hdiv : (2 * r + 2 - 1) / 2 = r := by omega
  have hmod : ((2 * r + 2 - 1) % 2 = 0) ↔ False := iff_false_intro (by omega)
  dsimp only [harmonicFrameSeq]
  simp only [hodd, hne, hdiv, hmod, ↓reduceIte]

theorem harmonicFrame_apply_even_two_mul {m N : ℕ} (j : Fin N) {r : ℕ} (hr : r < m) :
    harmonicFrame (2 * m) N j ⟨2 * r, by omega⟩ =
      Real.sqrt (2 / ((2 * m : ℕ) : ℝ)) *
        Real.cos (π * ((2 * r + 1 : ℕ) : ℝ) * (j : ℝ) / (N : ℝ)) :=
  harmonicFrameSeq_apply_even_two_mul hr

theorem harmonicFrame_apply_even_two_mul_add_one {m N : ℕ} (j : Fin N) {r : ℕ} (hr : r < m) :
    harmonicFrame (2 * m) N j ⟨2 * r + 1, by omega⟩ =
      Real.sqrt (2 / ((2 * m : ℕ) : ℝ)) *
        Real.sin (π * ((2 * r + 1 : ℕ) : ℝ) * (j : ℝ) / (N : ℝ)) :=
  harmonicFrameSeq_apply_even_two_mul_add_one hr

theorem harmonicFrame_apply_odd_zero {m N : ℕ} (j : Fin N) :
    harmonicFrame (2 * m + 1) N j ⟨0, by omega⟩ =
      Real.sqrt (1 / ((2 * m + 1 : ℕ) : ℝ)) :=
  harmonicFrameSeq_apply_odd_zero m N j.val

theorem harmonicFrame_apply_odd_two_mul_add_one {m N : ℕ} (j : Fin N) {r : ℕ} (hr : r < m) :
    harmonicFrame (2 * m + 1) N j ⟨2 * r + 1, by omega⟩ =
      Real.sqrt (2 / ((2 * m + 1 : ℕ) : ℝ)) *
        Real.cos (2 * π * ((r + 1 : ℕ) : ℝ) * (j : ℝ) / (N : ℝ)) :=
  harmonicFrameSeq_apply_odd_two_mul_add_one hr

theorem harmonicFrame_apply_odd_two_mul_add_two {m N : ℕ} (j : Fin N) {r : ℕ} (hr : r < m) :
    harmonicFrame (2 * m + 1) N j ⟨2 * r + 2, by omega⟩ =
      Real.sqrt (2 / ((2 * m + 1 : ℕ) : ℝ)) *
        Real.sin (2 * π * ((r + 1 : ℕ) : ℝ) * (j : ℝ) / (N : ℝ)) :=
  harmonicFrameSeq_apply_odd_two_mul_add_two hr

end Definition

/-! ### Sum Grouping and Discrete Orthogonality Helpers -/

section Helpers

private lemma sum_fin_two_mul (m : ℕ) (f : Fin (2 * m) → ℝ) :
    ∑ i : Fin (2 * m), f i =
      ∑ r : Fin m, (f ⟨2 * r.val, by omega⟩ + f ⟨2 * r.val + 1, by omega⟩) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ∑ i : Fin (2 * (m + 1)), f i =
        (∑ i : Fin (2 * m), f ⟨i.val, by omega⟩) +
          (f ⟨2 * m, by omega⟩ + f ⟨2 * m + 1, by omega⟩) := by
      have hcast := Fintype.sum_equiv
        (Fin.castOrderIso (by omega : 2 * (m + 1) = (2 * m + 1) + 1)).toEquiv
        f (fun i ↦ f ⟨i.val, by omega⟩) (fun _ ↦ rfl)
      rw [hcast, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_assoc]
      rfl
    rw [hsplit, ih (fun i ↦ f ⟨i.val, by omega⟩), Fin.sum_univ_castSucc]
    rfl

private lemma sum_fin_two_mul_add_one (m : ℕ) (f : Fin (2 * m + 1) → ℝ) :
    ∑ i : Fin (2 * m + 1), f i =
      f ⟨0, by omega⟩ +
        ∑ r : Fin m, (f ⟨2 * r.val + 1, by omega⟩ + f ⟨2 * r.val + 2, by omega⟩) := by
  rw [Fin.sum_univ_succ, sum_fin_two_mul m (fun i ↦ f i.succ)]
  rfl

private lemma angle_ne_int_mul_two_pi {N : ℕ} (hN : 0 < N) {k : ℤ}
    (hk0 : k ≠ 0) (hk_lt : k.natAbs < N) (m : ℤ) :
    2 * π * (k : ℝ) / (N : ℝ) ≠ (m : ℝ) * (2 * π) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  intro hm
  have hmul : (k : ℝ) = (m : ℝ) * (N : ℝ) := by
    have := congrArg (fun t ↦ t * (N : ℝ) / (2 * π)) hm
    field_simp [hNpos.ne', Real.pi_ne_zero] at this ⊢
    linarith
  have hkz : k = m * (N : ℤ) := by exact_mod_cast hmul
  have hdvd : (N : ℤ) ∣ k := ⟨m, by rw [hkz, mul_comm]⟩
  have hndvd : N ∣ k.natAbs := Int.natCast_dvd.mp hdvd
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) hndvd).not_gt hk_lt

private lemma sum_cos_two_pi_int_mul_div {N : ℕ} (hN : 0 < N) {k : ℤ}
    (hk0 : k ≠ 0) (hk_lt : k.natAbs < N) :
    ∑ j : Fin N, Real.cos (2 * π * (k : ℝ) * (j : ℝ) / (N : ℝ)) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let a : ℝ := 2 * π * (k : ℝ) / (N : ℝ)
  have hrew : ∑ j : Fin N, Real.cos (2 * π * (k : ℝ) * (j : ℝ) / (N : ℝ)) =
      ∑ j ∈ Finset.range N, Real.cos (a * (j : ℝ) + 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Real.cos (a * (j : ℝ) + 0)) N]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [a, add_zero]
    ring_nf
  rw [hrew, Real.sum_cos N (angle_ne_int_mul_two_pi hN hk0 hk_lt) 0]
  have hna : (N : ℝ) * a / 2 = (k : ℝ) * π := by
    simp only [a]
    field_simp [hNpos.ne']
  rw [hna, Real.sin_int_mul_pi, zero_mul, zero_div]

private lemma sum_sin_two_pi_int_mul_div {N : ℕ} (hN : 0 < N) {k : ℤ}
    (hk_lt : k.natAbs < N) :
    ∑ j : Fin N, Real.sin (2 * π * (k : ℝ) * (j : ℝ) / (N : ℝ)) = 0 := by
  by_cases hk0 : k = 0
  · simp [hk0]
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let a : ℝ := 2 * π * (k : ℝ) / (N : ℝ)
    have hrew : ∑ j : Fin N, Real.sin (2 * π * (k : ℝ) * (j : ℝ) / (N : ℝ)) =
        ∑ j ∈ Finset.range N, Real.sin (a * (j : ℝ) + 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Real.sin (a * (j : ℝ) + 0)) N]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [a, add_zero]
      ring_nf
    rw [hrew, Real.sum_sin N (angle_ne_int_mul_two_pi hN hk0 hk_lt) 0]
    have hna : (N : ℝ) * a / 2 = (k : ℝ) * π := by
      simp only [a]
      field_simp [hNpos.ne']
    rw [hna, Real.sin_int_mul_pi, zero_mul, zero_div]

private lemma pi_mul_add_div_eq {N : ℕ} {m₁ m₂ : ℕ} {k₁ : ℤ}
    (hk₁ : (m₁ : ℝ) + (m₂ : ℝ) = 2 * (k₁ : ℝ)) (j : ℝ) :
    π * (m₁ : ℝ) * j / (N : ℝ) + π * (m₂ : ℝ) * j / (N : ℝ) =
      2 * π * (k₁ : ℝ) * j / (N : ℝ) := by
  calc
    π * (m₁ : ℝ) * j / (N : ℝ) + π * (m₂ : ℝ) * j / (N : ℝ)
        = π * ((m₁ : ℝ) + (m₂ : ℝ)) * j / (N : ℝ) := by ring
    _ = 2 * π * (k₁ : ℝ) * j / (N : ℝ) := by rw [hk₁]; ring

private lemma pi_mul_sub_div_eq {N : ℕ} {m₁ m₂ : ℕ} {k₂ : ℤ}
    (hk₂ : (m₁ : ℝ) - (m₂ : ℝ) = 2 * (k₂ : ℝ)) (j : ℝ) :
    π * (m₁ : ℝ) * j / (N : ℝ) - π * (m₂ : ℝ) * j / (N : ℝ) =
      2 * π * (k₂ : ℝ) * j / (N : ℝ) := by
  calc
    π * (m₁ : ℝ) * j / (N : ℝ) - π * (m₂ : ℝ) * j / (N : ℝ)
        = π * ((m₁ : ℝ) - (m₂ : ℝ)) * j / (N : ℝ) := by ring
    _ = 2 * π * (k₂ : ℝ) * j / (N : ℝ) := by rw [hk₂]; ring

private lemma even_add_sub_half {N m₁ m₂ : ℕ} (hadd : m₁ + m₂ < 2 * N)
    (heven_add : Even (m₁ + m₂)) (heven_sub : Even (m₁ - m₂ : ℤ)) :
    ∃ (k₁ : ℕ) (k₂ : ℤ),
      m₁ + m₂ = 2 * k₁ ∧ (m₁ : ℤ) - (m₂ : ℤ) = 2 * k₂ ∧
      ((m₁ : ℝ) + (m₂ : ℝ) = 2 * ((k₁ : ℤ) : ℝ)) ∧
      ((m₁ : ℝ) - (m₂ : ℝ) = 2 * (k₂ : ℝ)) ∧
      k₁ < N ∧ k₂.natAbs < N := by
  obtain ⟨k₁, hk₁⟩ := heven_add
  obtain ⟨k₂, hk₂⟩ := heven_sub
  refine ⟨k₁, k₂, by omega, by omega, ?_, ?_, by omega, by omega⟩
  · exact_mod_cast (by omega : m₁ + m₂ = 2 * k₁)
  · exact_mod_cast (by omega : (m₁ : ℤ) - (m₂ : ℤ) = 2 * k₂)

private lemma sum_cos_mul_cos_eq {N : ℕ} (hN : 0 < N) {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hadd : m₁ + m₂ < 2 * N)
    (heven_add : Even (m₁ + m₂)) (heven_sub : Even (m₁ - m₂ : ℤ)) :
    ∑ j : Fin N,
        Real.cos (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ)) *
          Real.cos (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ)) =
      if m₁ = m₂ then (N : ℝ) / 2 else 0 := by
  obtain ⟨k₁, k₂, hk₁_nat, hk₂_int, hk₁', hk₂', _hk₁_lt, hk₂_lt⟩ :=
    even_add_sub_half hadd heven_add heven_sub
  have hprod : ∀ j : Fin N,
      Real.cos (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ)) *
          Real.cos (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ)) =
        (1 / 2 : ℝ) *
          (Real.cos (2 * π * ((k₁ : ℤ) : ℝ) * (j : ℝ) / (N : ℝ)) +
            Real.cos (2 * π * (k₂ : ℝ) * (j : ℝ) / (N : ℝ))) := fun j ↦ by
    rw [← pi_mul_add_div_eq hk₁' (j : ℝ), ← pi_mul_sub_div_eq hk₂' (j : ℝ),
      Real.cos_add, Real.cos_sub]
    ring
  simp_rw [hprod, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [sum_cos_two_pi_int_mul_div hN (by omega : (k₁ : ℤ) ≠ 0) (by omega : (k₁ : ℤ).natAbs < N),
    zero_add]
  by_cases hmeq : m₁ = m₂
  · subst hmeq
    simp [show k₂ = 0 by omega]
    ring
  · rw [sum_cos_two_pi_int_mul_div hN (by omega : k₂ ≠ 0) hk₂_lt, mul_zero]
    simp only [hmeq, ↓reduceIte]

private lemma sum_sin_mul_sin_eq {N : ℕ} (hN : 0 < N) {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hadd : m₁ + m₂ < 2 * N)
    (heven_add : Even (m₁ + m₂)) (heven_sub : Even (m₁ - m₂ : ℤ)) :
    ∑ j : Fin N,
        Real.sin (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ)) *
          Real.sin (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ)) =
      if m₁ = m₂ then (N : ℝ) / 2 else 0 := by
  obtain ⟨k₁, k₂, hk₁_nat, hk₂_int, hk₁', hk₂', _hk₁_lt, hk₂_lt⟩ :=
    even_add_sub_half hadd heven_add heven_sub
  have hprod : ∀ j : Fin N,
      Real.sin (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ)) *
          Real.sin (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ)) =
        (1 / 2 : ℝ) *
          (Real.cos (2 * π * (k₂ : ℝ) * (j : ℝ) / (N : ℝ)) -
            Real.cos (2 * π * ((k₁ : ℤ) : ℝ) * (j : ℝ) / (N : ℝ))) := fun j ↦ by
    rw [← pi_mul_add_div_eq hk₁' (j : ℝ), ← pi_mul_sub_div_eq hk₂' (j : ℝ),
      Real.cos_add, Real.cos_sub]
    ring
  simp_rw [hprod, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [sum_cos_two_pi_int_mul_div hN (by omega : (k₁ : ℤ) ≠ 0) (by omega : (k₁ : ℤ).natAbs < N),
    sub_zero]
  by_cases hmeq : m₁ = m₂
  · subst hmeq
    simp [show k₂ = 0 by omega]
    ring
  · rw [sum_cos_two_pi_int_mul_div hN (by omega : k₂ ≠ 0) hk₂_lt, mul_zero]
    simp only [hmeq, ↓reduceIte]

private lemma sum_cos_mul_sin_eq_zero {N : ℕ} (hN : 0 < N) {m₁ m₂ : ℕ}
    (hadd : m₁ + m₂ < 2 * N)
    (heven_add : Even (m₁ + m₂)) (heven_sub : Even (m₁ - m₂ : ℤ)) :
    ∑ j : Fin N,
        Real.cos (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ)) *
          Real.sin (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ)) = 0 := by
  obtain ⟨k₁, k₂, hk₁_nat, _hk₂_int, hk₁', hk₂', _hk₁_lt, hk₂_lt⟩ :=
    even_add_sub_half hadd heven_add heven_sub
  have hprod : ∀ j : Fin N,
      Real.cos (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ)) *
          Real.sin (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ)) =
        (1 / 2 : ℝ) *
          (Real.sin (2 * π * ((k₁ : ℤ) : ℝ) * (j : ℝ) / (N : ℝ)) -
            Real.sin (2 * π * (k₂ : ℝ) * (j : ℝ) / (N : ℝ))) := fun j ↦ by
    rw [← pi_mul_add_div_eq hk₁' (j : ℝ), ← pi_mul_sub_div_eq hk₂' (j : ℝ),
      Real.sin_add, Real.sin_sub]
    ring
  simp_rw [hprod, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [sum_sin_two_pi_int_mul_div hN (by omega : (k₁ : ℤ).natAbs < N),
    sum_sin_two_pi_int_mul_div hN hk₂_lt, sub_zero, mul_zero]

end Helpers

/-! ### Unit-Norm and Tight-Frame Properties -/

section FrameProperties

private lemma norm_sq_harmonicFrameSeq {d N : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ‖harmonicFrameSeq d N k‖ ^ 2 = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h2m : d = 2 * m := by omega
    subst h2m
    rw [sum_fin_two_mul]
    have hpair : ∀ r : Fin m,
        harmonicFrameSeq (2 * m) N k ⟨2 * r.val, by omega⟩ ^ 2 +
          harmonicFrameSeq (2 * m) N k ⟨2 * r.val + 1, by omega⟩ ^ 2 =
          2 / ((2 * m : ℕ) : ℝ) := fun r ↦ by
      rw [harmonicFrameSeq_apply_even_two_mul r.isLt,
        harmonicFrameSeq_apply_even_two_mul_add_one r.isLt,
        mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
        Real.sq_sqrt (by positivity)]
    simp_rw [hpair, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : 0 < m := by omega
      exact Nat.cast_pos.mpr this
    push_cast
    field_simp [hm_pos.ne']
  · have h2m1 : d = 2 * m + 1 := by omega
    subst h2m1
    rw [sum_fin_two_mul_add_one]
    have hzero : harmonicFrameSeq (2 * m + 1) N k ⟨0, by omega⟩ ^ 2 =
        1 / ((2 * m + 1 : ℕ) : ℝ) := by
      change harmonicFrameSeq (2 * m + 1) N k 0 ^ 2 = _
      rw [harmonicFrameSeq_apply_odd_zero, Real.sq_sqrt (by positivity)]
    have hpair : ∀ r : Fin m,
        harmonicFrameSeq (2 * m + 1) N k ⟨2 * r.val + 1, by omega⟩ ^ 2 +
          harmonicFrameSeq (2 * m + 1) N k ⟨2 * r.val + 2, by omega⟩ ^ 2 =
          2 / ((2 * m + 1 : ℕ) : ℝ) := fun r ↦ by
      rw [harmonicFrameSeq_apply_odd_two_mul_add_one r.isLt,
        harmonicFrameSeq_apply_odd_two_mul_add_two r.isLt,
        mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one,
        Real.sq_sqrt (by positivity)]
    rw [hzero]
    simp_rw [hpair, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']
    push_cast
    ring

/-- Every vector in the real harmonic frame `harmonicFrame d N` (`1 ≤ d`) has unit Euclidean norm.
-/
theorem norm_harmonicFrame {d N : ℕ} (hd : 1 ≤ d) (j : Fin N) :
    ‖harmonicFrame d N j‖ = 1 := by
  have hsq : ‖harmonicFrame d N j‖ ^ 2 = 1 := norm_sq_harmonicFrameSeq hd j.val
  have hnn : 0 ≤ ‖harmonicFrame d N j‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖harmonicFrame d N j‖ - 1)]

private lemma sum_sqrt_cos_mul_cos {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c) {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hadd : m₁ + m₂ < 2 * N)
    (heven_add : Even (m₁ + m₂)) (heven_sub : Even (m₁ - m₂ : ℤ)) :
    ∑ j : Fin N,
        (Real.sqrt c * Real.cos (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ))) *
          (Real.sqrt c * Real.cos (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ))) =
      if m₁ = m₂ then c * ((N : ℝ) / 2) else 0 := by
  have hmul : ∑ j : Fin N,
        (Real.sqrt c * Real.cos (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ))) *
          (Real.sqrt c * Real.cos (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ))) =
      c * ∑ j : Fin N,
        Real.cos (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ)) *
          Real.cos (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      (Real.sqrt c * Real.cos (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ))) *
          (Real.sqrt c * Real.cos (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ)))
          = (Real.sqrt c * Real.sqrt c) *
              (Real.cos (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ)) *
                Real.cos (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ))) := by ring
      _ = c * (Real.cos (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ)) *
            Real.cos (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ))) := by rw [Real.mul_self_sqrt hc]
  rw [hmul, sum_cos_mul_cos_eq hN hm₁ hm₂ hadd heven_add heven_sub]
  split_ifs <;> simp

private lemma sum_sqrt_sin_mul_sin {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 ≤ c) {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hadd : m₁ + m₂ < 2 * N)
    (heven_add : Even (m₁ + m₂)) (heven_sub : Even (m₁ - m₂ : ℤ)) :
    ∑ j : Fin N,
        (Real.sqrt c * Real.sin (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ))) *
          (Real.sqrt c * Real.sin (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ))) =
      if m₁ = m₂ then c * ((N : ℝ) / 2) else 0 := by
  have hmul : ∑ j : Fin N,
        (Real.sqrt c * Real.sin (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ))) *
          (Real.sqrt c * Real.sin (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ))) =
      c * ∑ j : Fin N,
        Real.sin (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ)) *
          Real.sin (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      (Real.sqrt c * Real.sin (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ))) *
          (Real.sqrt c * Real.sin (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ)))
          = (Real.sqrt c * Real.sqrt c) *
              (Real.sin (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ)) *
                Real.sin (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ))) := by ring
      _ = c * (Real.sin (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ)) *
            Real.sin (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ))) := by rw [Real.mul_self_sqrt hc]
  rw [hmul, sum_sin_mul_sin_eq hN hm₁ hm₂ hadd heven_add heven_sub]
  split_ifs <;> simp

private lemma sum_sqrt_cos_mul_sin {N : ℕ} (hN : 0 < N) (c : ℝ) {m₁ m₂ : ℕ}
    (hadd : m₁ + m₂ < 2 * N)
    (heven_add : Even (m₁ + m₂)) (heven_sub : Even (m₁ - m₂ : ℤ)) :
    ∑ j : Fin N,
        (Real.sqrt c * Real.cos (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ))) *
          (Real.sqrt c * Real.sin (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ))) = 0 := by
  have hmul : ∑ j : Fin N,
        (Real.sqrt c * Real.cos (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ))) *
          (Real.sqrt c * Real.sin (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ))) =
      (Real.sqrt c * Real.sqrt c) * ∑ j : Fin N,
        Real.cos (π * (m₁ : ℝ) * (j : ℝ) / (N : ℝ)) *
          Real.sin (π * (m₂ : ℝ) * (j : ℝ) / (N : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul, sum_cos_mul_sin_eq_zero hN hadd heven_add heven_sub, mul_zero]

private lemma harmonicFrame_row_inner_even {m N : ℕ} (hm : 1 ≤ m) (hN : 2 * m ≤ N)
    (i₁ i₂ : Fin (2 * m)) :
    ∑ j : Fin N, harmonicFrame (2 * m) N j i₁ * harmonicFrame (2 * m) N j i₂ =
      if i₁ = i₂ then (N : ℝ) / ((2 * m : ℕ) : ℝ) else 0 := by
  have hNpos : 0 < N := by omega
  let r₁ : ℕ := i₁.val / 2
  let r₂ : ℕ := i₂.val / 2
  let m₁ : ℕ := 2 * r₁ + 1
  let m₂ : ℕ := 2 * r₂ + 1
  have hr₁ : r₁ < m := by omega
  have hr₂ : r₂ < m := by omega
  have hev12 : Even (m₁ + m₂) := ⟨r₁ + r₂ + 1, by simp [m₁, m₂]; omega⟩
  have hevs12 : Even (m₁ - m₂ : ℤ) := ⟨(r₁ : ℤ) - (r₂ : ℤ), by simp [m₁, m₂]; ring⟩
  have hev21 : Even (m₂ + m₁) := ⟨r₂ + r₁ + 1, by simp [m₁, m₂]; omega⟩
  have hevs21 : Even (m₂ - m₁ : ℤ) := ⟨(r₂ : ℤ) - (r₁ : ℤ), by simp [m₁, m₂]; ring⟩
  have hcoord : ∀ (j : Fin N) (i : Fin (2 * m)),
      harmonicFrame (2 * m) N j i =
        if i.val % 2 = 0 then
          Real.sqrt (2 / ((2 * m : ℕ) : ℝ)) *
            Real.cos (π * ((2 * (i.val / 2) + 1 : ℕ) : ℝ) * (j : ℝ) / (N : ℝ))
        else
          Real.sqrt (2 / ((2 * m : ℕ) : ℝ)) *
            Real.sin (π * ((2 * (i.val / 2) + 1 : ℕ) : ℝ) * (j : ℝ) / (N : ℝ)) := by
    intro j i
    by_cases hp : i.val % 2 = 0
    · have hi_eq : i = ⟨2 * (i.val / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [hp, ↓reduceIte]
      conv_lhs => rw [hi_eq]
      exact harmonicFrame_apply_even_two_mul j (m := m) (by omega : i.val / 2 < m)
    · have hi_eq : i = ⟨2 * (i.val / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [hp, ↓reduceIte]
      conv_lhs => rw [hi_eq]
      exact harmonicFrame_apply_even_two_mul_add_one j (m := m) (by omega : i.val / 2 < m)
  simp_rw [hcoord]
  by_cases hp₁ : i₁.val % 2 = 0 <;> by_cases hp₂ : i₂.val % 2 = 0
  · simp only [hp₁, hp₂, ↓reduceIte]
    by_cases heq : i₁ = i₂
    · subst heq
      simp only [↓reduceIte]
      rw [sum_sqrt_cos_mul_cos hNpos (by positivity) (by omega) (by omega) (by omega)
        hev12 hevs12]
      have hm12 : m₁ = m₂ := rfl
      simp only [hm12, ↓reduceIte]
      ring
    · have hmne : m₁ ≠ m₂ := fun h ↦ heq (Fin.ext (by simp [m₁, m₂, r₁, r₂] at h; omega))
      simp only [heq, ↓reduceIte]
      rw [sum_sqrt_cos_mul_cos hNpos (by positivity) (by omega) (by omega) (by omega)
        hev12 hevs12]
      change (if m₁ = m₂ then _ else 0) = 0
      simp only [hmne, ↓reduceIte]
  · have hne : i₁ ≠ i₂ := fun h ↦ hp₂ (h ▸ hp₁)
    simp only [hp₁, hp₂, hne, ↓reduceIte]
    exact sum_sqrt_cos_mul_sin hNpos _ (by omega) hev12 hevs12
  · have hne : i₁ ≠ i₂ := fun h ↦ hp₁ (h ▸ hp₂)
    simp only [hp₁, hp₂, hne, ↓reduceIte]
    have hmul : ∀ j : Fin N,
        (Real.sqrt (2 / ((2 * m : ℕ) : ℝ)) *
            Real.sin (π * ((2 * (i₁.val / 2) + 1 : ℕ) : ℝ) * (j : ℝ) / (N : ℝ))) *
          (Real.sqrt (2 / ((2 * m : ℕ) : ℝ)) *
            Real.cos (π * ((2 * (i₂.val / 2) + 1 : ℕ) : ℝ) * (j : ℝ) / (N : ℝ))) =
          (Real.sqrt (2 / ((2 * m : ℕ) : ℝ)) *
            Real.cos (π * ((2 * (i₂.val / 2) + 1 : ℕ) : ℝ) * (j : ℝ) / (N : ℝ))) *
          (Real.sqrt (2 / ((2 * m : ℕ) : ℝ)) *
            Real.sin (π * ((2 * (i₁.val / 2) + 1 : ℕ) : ℝ) * (j : ℝ) / (N : ℝ))) :=
      fun j ↦ mul_comm _ _
    simp_rw [hmul]
    exact sum_sqrt_cos_mul_sin hNpos (2 / ((2 * m : ℕ) : ℝ)) (by omega) hev21 hevs21
  · simp only [hp₁, hp₂, ↓reduceIte]
    by_cases heq : i₁ = i₂
    · subst heq
      simp only [↓reduceIte]
      rw [sum_sqrt_sin_mul_sin hNpos (by positivity) (by omega) (by omega) (by omega)
        hev12 hevs12]
      have hm12 : m₁ = m₂ := rfl
      simp only [hm12, ↓reduceIte]
      ring
    · have hmne : m₁ ≠ m₂ := fun h ↦ heq (Fin.ext (by simp [m₁, m₂, r₁, r₂] at h; omega))
      simp only [heq, ↓reduceIte]
      rw [sum_sqrt_sin_mul_sin hNpos (by positivity) (by omega) (by omega) (by omega)
        hev12 hevs12]
      change (if m₁ = m₂ then _ else 0) = 0
      simp only [hmne, ↓reduceIte]

private lemma harmonicFrame_row_inner_odd {m N : ℕ} (hN : 2 * m + 1 ≤ N)
    (i₁ i₂ : Fin (2 * m + 1)) :
    ∑ j : Fin N, harmonicFrame (2 * m + 1) N j i₁ * harmonicFrame (2 * m + 1) N j i₂ =
      if i₁ = i₂ then (N : ℝ) / ((2 * m + 1 : ℕ) : ℝ) else 0 := by
  have hNpos : 0 < N := by omega
  have hcoord : ∀ (j : Fin N) (i : Fin (2 * m + 1)),
      harmonicFrame (2 * m + 1) N j i =
        if i.val = 0 then Real.sqrt (1 / ((2 * m + 1 : ℕ) : ℝ))
        else if (i.val - 1) % 2 = 0 then
          Real.sqrt (2 / ((2 * m + 1 : ℕ) : ℝ)) *
            Real.cos (π * ((2 * ((i.val - 1) / 2 + 1) : ℕ) : ℝ) * (j : ℝ) / (N : ℝ))
        else
          Real.sqrt (2 / ((2 * m + 1 : ℕ) : ℝ)) *
            Real.sin (π * ((2 * ((i.val - 1) / 2 + 1) : ℕ) : ℝ) * (j : ℝ) / (N : ℝ)) := by
    intro j i
    by_cases hi : i.val = 0
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [hi, ↓reduceIte]
      conv_lhs => rw [hi_eq]
      exact harmonicFrame_apply_odd_zero j
    · by_cases hp : (i.val - 1) % 2 = 0
      · have hi_eq : i = ⟨2 * ((i.val - 1) / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [hi, hp, ↓reduceIte]
        conv_lhs => rw [hi_eq]
        rw [harmonicFrame_apply_odd_two_mul_add_one j (m := m) (by omega)]
        congr 2
        push_cast
        ring
      · have hi_eq : i = ⟨2 * ((i.val - 1) / 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        simp only [hi, hp, ↓reduceIte]
        conv_lhs => rw [hi_eq]
        rw [harmonicFrame_apply_odd_two_mul_add_two j (m := m) (by omega)]
        congr 2
        push_cast
        ring
  simp_rw [hcoord]
  by_cases hi1 : i₁.val = 0 <;> by_cases hi2 : i₂.val = 0
  · have hieq : i₁ = i₂ := Fin.ext (by omega)
    have hsqrt1 : Real.sqrt (1 / ((2 * m + 1 : ℕ) : ℝ)) *
        Real.sqrt (1 / ((2 * m + 1 : ℕ) : ℝ)) = 1 / ((2 * m + 1 : ℕ) : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    simp only [hi2, hieq, ↓reduceIte, hsqrt1, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    ring
  · have hne : i₁ ≠ i₂ := fun h ↦ hi2 (h ▸ hi1)
    simp only [hi1, hi2, hne, ↓reduceIte]
    let r₂ : ℕ := (i₂.val - 1) / 2 + 1
    have hr2_ne : (r₂ : ℤ) ≠ 0 := by dsimp [r₂]; omega
    have hr2_lt : (r₂ : ℤ).natAbs < N := by dsimp [r₂]; omega
    have hrew : ∀ j : Fin N,
        π * ((2 * ((i₂.val - 1) / 2 + 1) : ℕ) : ℝ) * (j : ℝ) / (N : ℝ) =
          2 * π * ((r₂ : ℤ) : ℝ) * (j : ℝ) / (N : ℝ) := fun j ↦ by
      rw [Int.cast_natCast]; dsimp [r₂]; push_cast; ring
    by_cases hp₂ : (i₂.val - 1) % 2 = 0
    · simp only [hp₂, ↓reduceIte, ← Finset.mul_sum]
      simp_rw [hrew]
      rw [sum_cos_two_pi_int_mul_div hNpos hr2_ne hr2_lt, mul_zero, mul_zero]
    · simp only [hp₂, ↓reduceIte, ← Finset.mul_sum]
      simp_rw [hrew]
      rw [sum_sin_two_pi_int_mul_div hNpos hr2_lt, mul_zero, mul_zero]
  · have hne : i₁ ≠ i₂ := fun h ↦ hi1 (h ▸ hi2)
    simp only [hi1, hi2, hne, ↓reduceIte]
    let r₁ : ℕ := (i₁.val - 1) / 2 + 1
    have hr1_ne : (r₁ : ℤ) ≠ 0 := by dsimp [r₁]; omega
    have hr1_lt : (r₁ : ℤ).natAbs < N := by dsimp [r₁]; omega
    have hrew : ∀ j : Fin N,
        π * ((2 * ((i₁.val - 1) / 2 + 1) : ℕ) : ℝ) * (j : ℝ) / (N : ℝ) =
          2 * π * ((r₁ : ℤ) : ℝ) * (j : ℝ) / (N : ℝ) := fun j ↦ by
      rw [Int.cast_natCast]; dsimp [r₁]; push_cast; ring
    by_cases hp₁ : (i₁.val - 1) % 2 = 0
    · simp only [hp₁, ↓reduceIte, mul_comm _ (Real.sqrt (1 / _)), ← Finset.mul_sum]
      simp_rw [hrew]
      rw [sum_cos_two_pi_int_mul_div hNpos hr1_ne hr1_lt, mul_zero, mul_zero]
    · simp only [hp₁, ↓reduceIte, mul_comm _ (Real.sqrt (1 / _)), ← Finset.mul_sum]
      simp_rw [hrew]
      rw [sum_sin_two_pi_int_mul_div hNpos hr1_lt, mul_zero, mul_zero]
  · simp only [hi1, hi2, ↓reduceIte]
    let r₁ : ℕ := (i₁.val - 1) / 2
    let r₂ : ℕ := (i₂.val - 1) / 2
    let m₁ : ℕ := 2 * (r₁ + 1)
    let m₂ : ℕ := 2 * (r₂ + 1)
    have hr₁ : r₁ < m := by omega
    have hr₂ : r₂ < m := by omega
    have hev12 : Even (m₁ + m₂) := ⟨r₁ + r₂ + 2, by simp [m₁, m₂]; omega⟩
    have hevs12 : Even (m₁ - m₂ : ℤ) := ⟨(r₁ : ℤ) - (r₂ : ℤ), by simp [m₁, m₂]; ring⟩
    have hev21 : Even (m₂ + m₁) := ⟨r₂ + r₁ + 2, by simp [m₁, m₂]; omega⟩
    have hevs21 : Even (m₂ - m₁ : ℤ) := ⟨(r₂ : ℤ) - (r₁ : ℤ), by simp [m₁, m₂]; ring⟩
    by_cases hp₁ : (i₁.val - 1) % 2 = 0 <;> by_cases hp₂ : (i₂.val - 1) % 2 = 0
    · simp only [hp₁, hp₂, ↓reduceIte]
      by_cases heq : i₁ = i₂
      · subst heq
        simp only [↓reduceIte]
        rw [sum_sqrt_cos_mul_cos hNpos (by positivity) (by omega) (by omega) (by omega)
          hev12 hevs12]
        have hm12 : m₁ = m₂ := rfl
        simp only [hm12, ↓reduceIte]
        ring
      · have hmne : m₁ ≠ m₂ := fun h ↦ heq (Fin.ext (by simp [m₁, m₂, r₁, r₂] at h; omega))
        simp only [heq, ↓reduceIte]
        rw [sum_sqrt_cos_mul_cos hNpos (by positivity) (by omega) (by omega) (by omega)
          hev12 hevs12]
        change (if m₁ = m₂ then _ else 0) = 0
        simp only [hmne, ↓reduceIte]
    · have hne : i₁ ≠ i₂ := fun h ↦ hp₂ (h ▸ hp₁)
      simp only [hp₁, hp₂, hne, ↓reduceIte]
      exact sum_sqrt_cos_mul_sin hNpos _ (by omega) hev12 hevs12
    · have hne : i₁ ≠ i₂ := fun h ↦ hp₁ (h ▸ hp₂)
      simp only [hp₁, hp₂, hne, ↓reduceIte]
      have hmul : ∀ j : Fin N,
          (Real.sqrt (2 / ((2 * m + 1 : ℕ) : ℝ)) *
              Real.sin (π * ((2 * ((i₁.val - 1) / 2 + 1) : ℕ) : ℝ) * (j : ℝ) / (N : ℝ))) *
            (Real.sqrt (2 / ((2 * m + 1 : ℕ) : ℝ)) *
              Real.cos (π * ((2 * ((i₂.val - 1) / 2 + 1) : ℕ) : ℝ) * (j : ℝ) / (N : ℝ))) =
            (Real.sqrt (2 / ((2 * m + 1 : ℕ) : ℝ)) *
              Real.cos (π * ((2 * ((i₂.val - 1) / 2 + 1) : ℕ) : ℝ) * (j : ℝ) / (N : ℝ))) *
            (Real.sqrt (2 / ((2 * m + 1 : ℕ) : ℝ)) *
              Real.sin (π * ((2 * ((i₁.val - 1) / 2 + 1) : ℕ) : ℝ) * (j : ℝ) / (N : ℝ))) :=
        fun j ↦ mul_comm _ _
      simp_rw [hmul]
      exact sum_sqrt_cos_mul_sin hNpos (2 / ((2 * m + 1 : ℕ) : ℝ)) (by omega) hev21 hevs21
    · simp only [hp₁, hp₂, ↓reduceIte]
      by_cases heq : i₁ = i₂
      · subst heq
        simp only [↓reduceIte]
        rw [sum_sqrt_sin_mul_sin hNpos (by positivity) (by omega) (by omega) (by omega)
          hev12 hevs12]
        have hm12 : m₁ = m₂ := rfl
        simp only [hm12, ↓reduceIte]
        ring
      · have hmne : m₁ ≠ m₂ := fun h ↦ heq (Fin.ext (by simp [m₁, m₂, r₁, r₂] at h; omega))
        simp only [heq, ↓reduceIte]
        rw [sum_sqrt_sin_mul_sin hNpos (by positivity) (by omega) (by omega) (by omega)
          hev12 hevs12]
        change (if m₁ = m₂ then _ else 0) = 0
        simp only [hmne, ↓reduceIte]

private lemma harmonicFrame_row_inner {d N : ℕ} (hd : 1 ≤ d) (hN : d ≤ N) (i₁ i₂ : Fin d) :
    ∑ j : Fin N, harmonicFrame d N j i₁ * harmonicFrame d N j i₂ =
      if i₁ = i₂ then (N : ℝ) / (d : ℝ) else 0 := by
  rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h2m : d = 2 * m := by omega
    subst h2m
    exact harmonicFrame_row_inner_even (by omega) hN i₁ i₂
  · have h2m1 : d = 2 * m + 1 := by omega
    subst h2m1
    exact harmonicFrame_row_inner_odd hN i₁ i₂

/-- **Tightness of real harmonic frames.** For every `d ≥ 1` and `N ≥ d`, `harmonicFrame d N` is an
`(N / d)`-tight finite unit-norm frame in `EuclideanSpace ℝ (Fin d)`. -/
theorem isTight_harmonicFrame {d N : ℕ} (hd : 1 ≤ d) (hN : d ≤ N) :
    IsTight ℝ ((N : ℝ) / (d : ℝ)) (harmonicFrame d N) := by
  refine ⟨div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hd), fun x ↦ ?_⟩
  have hinner : ∀ j : Fin N, ‖⟪harmonicFrame d N j, x⟫_ℝ‖ ^ 2 =
      ∑ i₁ : Fin d, ∑ i₂ : Fin d,
        x i₁ * x i₂ * (harmonicFrame d N j i₁ * harmonicFrame d N j i₂) := fun j ↦ by
    have hdot : ⟪harmonicFrame d N j, x⟫_ℝ = ∑ i : Fin d, x i * harmonicFrame d N j i := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [Real.norm_eq_abs, sq_abs, hdot, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ by ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hswap : ∀ i₁ : Fin d,
      ∑ j : Fin N, ∑ i₂ : Fin d,
          x i₁ * x i₂ * (harmonicFrame d N j i₁ * harmonicFrame d N j i₂) =
        ∑ i₂ : Fin d,
          x i₁ * x i₂ * ∑ j : Fin N, harmonicFrame d N j i₁ * harmonicFrame d N j i₂ := fun i₁ ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [← Finset.mul_sum]
  simp_rw [hswap, harmonicFrame_row_inner hd hN]
  have hdiag : ∀ i₁ : Fin d,
      ∑ i₂ : Fin d, x i₁ * x i₂ * (if i₁ = i₂ then (N : ℝ) / (d : ℝ) else 0) =
        ((N : ℝ) / (d : ℝ)) * x i₁ ^ 2 := fun i₁ ↦ by
    rw [Finset.sum_eq_single i₁]
    · simp; ring
    · intro i₂ _ hne
      simp [hne.symm]
    · intro hi₁
      exact absurd (Finset.mem_univ i₁) hi₁
  simp_rw [hdiag, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

end FrameProperties

/-! ### Uniform Frame Variation and Orthogonal-Mode Error Estimates -/

section VariationAndError

private lemma sum_sq_two_mul_add_one_eq (m : ℕ) :
    3 * ∑ r ∈ Finset.range m, (2 * r + 1) ^ 2 + m = 4 * m ^ 3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add]
    linarith [ih]

private lemma sum_sq_two_mul_succ_eq (m : ℕ) :
    3 * ∑ r ∈ Finset.range m, (2 * (r + 1)) ^ 2 = 2 * m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma step_cos_sub (θ : ℝ) (k : ℕ) :
    Real.cos (θ * (k : ℝ)) - Real.cos (θ * ((k + 1 : ℕ) : ℝ)) =
      2 * Real.sin (θ * (k : ℝ) + θ / 2) * Real.sin (θ / 2) := by
  rw [Real.cos_sub_cos]
  have h1 : (θ * (k : ℝ) + θ * ((k + 1 : ℕ) : ℝ)) / 2 = θ * (k : ℝ) + θ / 2 := by
    push_cast; ring
  have h2 : (θ * (k : ℝ) - θ * ((k + 1 : ℕ) : ℝ)) / 2 = -(θ / 2) := by
    push_cast; ring
  rw [h1, h2, Real.sin_neg]
  ring

private lemma step_sin_sub (θ : ℝ) (k : ℕ) :
    Real.sin (θ * (k : ℝ)) - Real.sin (θ * ((k + 1 : ℕ) : ℝ)) =
      -2 * Real.cos (θ * (k : ℝ) + θ / 2) * Real.sin (θ / 2) := by
  rw [Real.sin_sub_sin]
  have h1 : (θ * (k : ℝ) - θ * ((k + 1 : ℕ) : ℝ)) / 2 = -(θ / 2) := by
    push_cast; ring
  have h2 : (θ * (k : ℝ) + θ * ((k + 1 : ℕ) : ℝ)) / 2 = θ * (k : ℝ) + θ / 2 := by
    push_cast; ring
  rw [h1, h2, Real.sin_neg]
  ring

private lemma step_norm_sq_harmonicFrameSeq {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) (k : ℕ) :
    ‖harmonicFrameSeq d N k - harmonicFrameSeq d N (k + 1)‖ ^ 2 ≤
      Real.pi ^ 2 * (d : ℝ) ^ 2 / (3 * (N : ℝ) ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [EuclideanSpace.norm_sq_eq]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hdiff_trig : ∀ (θ : ℝ),
      (Real.cos (θ * (k : ℝ)) - Real.cos (θ * ((k + 1 : ℕ) : ℝ))) ^ 2 +
          (Real.sin (θ * (k : ℝ)) - Real.sin (θ * ((k + 1 : ℕ) : ℝ))) ^ 2 ≤
        θ ^ 2 := fun θ ↦ by
    rw [step_cos_sub θ k, step_sin_sub θ k]
    have hsq : (2 * Real.sin (θ * (k : ℝ) + θ / 2) * Real.sin (θ / 2)) ^ 2 +
          (-2 * Real.cos (θ * (k : ℝ) + θ / 2) * Real.sin (θ / 2)) ^ 2 =
        4 * Real.sin (θ / 2) ^ 2 := by
      have hid := Real.sin_sq_add_cos_sq (θ * (k : ℝ) + θ / 2)
      calc
        (2 * Real.sin (θ * (k : ℝ) + θ / 2) * Real.sin (θ / 2)) ^ 2 +
            (-2 * Real.cos (θ * (k : ℝ) + θ / 2) * Real.sin (θ / 2)) ^ 2
            = 4 * Real.sin (θ / 2) ^ 2 *
                (Real.sin (θ * (k : ℝ) + θ / 2) ^ 2 +
                  Real.cos (θ * (k : ℝ) + θ / 2) ^ 2) := by ring
        _ = 4 * Real.sin (θ / 2) ^ 2 := by rw [hid, mul_one]
    rw [hsq]
    have hsin_le : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsq_le : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := sq_le_sq.mpr hsin_le
    linarith
  rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h2m : d = 2 * m := by omega
    subst h2m
    rw [sum_fin_two_mul]
    have hpair : ∀ r : Fin m,
        (harmonicFrameSeq (2 * m) N k ⟨2 * r.val, by omega⟩ -
            harmonicFrameSeq (2 * m) N (k + 1) ⟨2 * r.val, by omega⟩) ^ 2 +
          (harmonicFrameSeq (2 * m) N k ⟨2 * r.val + 1, by omega⟩ -
            harmonicFrameSeq (2 * m) N (k + 1) ⟨2 * r.val + 1, by omega⟩) ^ 2 ≤
          (2 / ((2 * m : ℕ) : ℝ)) * (π * ((2 * r.val + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 := fun r ↦ by
      have ha0 : ∀ t : ℕ, harmonicFrameSeq (2 * m) N t ⟨2 * r.val, by omega⟩ =
          Real.sqrt (2 / ((2 * m : ℕ) : ℝ)) *
            Real.cos ((π * ((2 * r.val + 1 : ℕ) : ℝ) / (N : ℝ)) * (t : ℝ)) := fun t ↦ by
        rw [harmonicFrameSeq_apply_even_two_mul r.isLt]
        congr 2; ring
      have ha1 : ∀ t : ℕ, harmonicFrameSeq (2 * m) N t ⟨2 * r.val + 1, by omega⟩ =
          Real.sqrt (2 / ((2 * m : ℕ) : ℝ)) *
            Real.sin ((π * ((2 * r.val + 1 : ℕ) : ℝ) / (N : ℝ)) * (t : ℝ)) := fun t ↦ by
        rw [harmonicFrameSeq_apply_even_two_mul_add_one r.isLt]
        congr 2; ring
      rw [ha0 k, ha0 (k + 1), ha1 k, ha1 (k + 1), ← mul_sub, ← mul_sub, mul_pow, mul_pow,
        ← mul_add, Real.sq_sqrt (by positivity)]
      exact mul_le_mul_of_nonneg_left (hdiff_trig _) (by positivity)
    have hsum_le : ∑ r : Fin m,
        ((harmonicFrameSeq (2 * m) N k ⟨2 * r.val, by omega⟩ -
            harmonicFrameSeq (2 * m) N (k + 1) ⟨2 * r.val, by omega⟩) ^ 2 +
          (harmonicFrameSeq (2 * m) N k ⟨2 * r.val + 1, by omega⟩ -
            harmonicFrameSeq (2 * m) N (k + 1) ⟨2 * r.val + 1, by omega⟩) ^ 2) ≤
        (2 / ((2 * m : ℕ) : ℝ)) * (π ^ 2 / (N : ℝ) ^ 2) *
          ∑ r : Fin m, ((2 * r.val + 1 : ℕ) : ℝ) ^ 2 := by
      calc
        ∑ r : Fin m, _ ≤ ∑ r : Fin m,
            (2 / ((2 * m : ℕ) : ℝ)) * (π * ((2 * r.val + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ hpair r
        _ = (2 / ((2 * m : ℕ) : ℝ)) * (π ^ 2 / (N : ℝ) ^ 2) *
              ∑ r : Fin m, ((2 * r.val + 1 : ℕ) : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hnat : 6 * ∑ r : Fin m, (2 * r.val + 1) ^ 2 ≤ (2 * m) ^ 3 := by
      have h0 := sum_sq_two_mul_add_one_eq m
      have hsum_r : ∑ r : Fin m, (2 * r.val + 1) ^ 2 =
          ∑ r ∈ Finset.range m, (2 * r + 1) ^ 2 :=
        Fin.sum_univ_eq_sum_range (fun r ↦ (2 * r + 1) ^ 2) m
      have hcube : (2 * m) ^ 3 = 8 * m ^ 3 := by ring
      rw [hsum_r, hcube]
      omega
    have hreal : ∑ r : Fin m, ((2 * r.val + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * m : ℕ) : ℝ) ^ 3 / 6 := by
      have hreal' : 6 * ∑ r : Fin m, ((2 * r.val + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 * m : ℕ) : ℝ) ^ 3 := by
        exact_mod_cast hnat
      linarith
    calc
      ∑ r : Fin m, _ ≤ (2 / ((2 * m : ℕ) : ℝ)) * (π ^ 2 / (N : ℝ) ^ 2) *
          ∑ r : Fin m, ((2 * r.val + 1 : ℕ) : ℝ) ^ 2 := hsum_le
      _ ≤ (2 / ((2 * m : ℕ) : ℝ)) * (π ^ 2 / (N : ℝ) ^ 2) * (((2 * m : ℕ) : ℝ) ^ 3 / 6) :=
          mul_le_mul_of_nonneg_left hreal (by positivity)
      _ = π ^ 2 * ((2 * m : ℕ) : ℝ) ^ 2 / (3 * (N : ℝ) ^ 2) := by
          field_simp [hd_pos.ne', hN_pos.ne']
          ring
  · have h2m1 : d = 2 * m + 1 := by omega
    subst h2m1
    rw [sum_fin_two_mul_add_one]
    have hzero : (harmonicFrameSeq (2 * m + 1) N k ⟨0, by omega⟩ -
        harmonicFrameSeq (2 * m + 1) N (k + 1) ⟨0, by omega⟩) ^ 2 = 0 := by
      change (harmonicFrameSeq (2 * m + 1) N k 0 -
        harmonicFrameSeq (2 * m + 1) N (k + 1) 0) ^ 2 = 0
      rw [harmonicFrameSeq_apply_odd_zero, harmonicFrameSeq_apply_odd_zero, sub_self, sq, mul_zero]
    have hpair : ∀ r : Fin m,
        (harmonicFrameSeq (2 * m + 1) N k ⟨2 * r.val + 1, by omega⟩ -
            harmonicFrameSeq (2 * m + 1) N (k + 1) ⟨2 * r.val + 1, by omega⟩) ^ 2 +
          (harmonicFrameSeq (2 * m + 1) N k ⟨2 * r.val + 2, by omega⟩ -
            harmonicFrameSeq (2 * m + 1) N (k + 1) ⟨2 * r.val + 2, by omega⟩) ^ 2 ≤
          (2 / ((2 * m + 1 : ℕ) : ℝ)) * (π * ((2 * (r.val + 1) : ℕ) : ℝ) / (N : ℝ)) ^ 2 :=
      fun r ↦ by
        have ha1 : ∀ t : ℕ, harmonicFrameSeq (2 * m + 1) N t ⟨2 * r.val + 1, by omega⟩ =
            Real.sqrt (2 / ((2 * m + 1 : ℕ) : ℝ)) *
              Real.cos ((π * ((2 * (r.val + 1) : ℕ) : ℝ) / (N : ℝ)) * (t : ℝ)) := fun t ↦ by
          rw [harmonicFrameSeq_apply_odd_two_mul_add_one r.isLt]
          congr 2; push_cast; ring
        have ha2 : ∀ t : ℕ, harmonicFrameSeq (2 * m + 1) N t ⟨2 * r.val + 2, by omega⟩ =
            Real.sqrt (2 / ((2 * m + 1 : ℕ) : ℝ)) *
              Real.sin ((π * ((2 * (r.val + 1) : ℕ) : ℝ) / (N : ℝ)) * (t : ℝ)) := fun t ↦ by
          rw [harmonicFrameSeq_apply_odd_two_mul_add_two r.isLt]
          congr 2; push_cast; ring
        rw [ha1 k, ha1 (k + 1), ha2 k, ha2 (k + 1), ← mul_sub, ← mul_sub, mul_pow, mul_pow,
          ← mul_add, Real.sq_sqrt (by positivity)]
        exact mul_le_mul_of_nonneg_left (hdiff_trig _) (by positivity)
    rw [hzero, zero_add]
    have hsum_le : ∑ r : Fin m,
        ((harmonicFrameSeq (2 * m + 1) N k ⟨2 * r.val + 1, by omega⟩ -
            harmonicFrameSeq (2 * m + 1) N (k + 1) ⟨2 * r.val + 1, by omega⟩) ^ 2 +
          (harmonicFrameSeq (2 * m + 1) N k ⟨2 * r.val + 2, by omega⟩ -
            harmonicFrameSeq (2 * m + 1) N (k + 1) ⟨2 * r.val + 2, by omega⟩) ^ 2) ≤
        (2 / ((2 * m + 1 : ℕ) : ℝ)) * (π ^ 2 / (N : ℝ) ^ 2) *
          ∑ r : Fin m, ((2 * (r.val + 1) : ℕ) : ℝ) ^ 2 := by
      calc
        ∑ r : Fin m, _ ≤ ∑ r : Fin m,
            (2 / ((2 * m + 1 : ℕ) : ℝ)) * (π * ((2 * (r.val + 1) : ℕ) : ℝ) / (N : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ hpair r
        _ = (2 / ((2 * m + 1 : ℕ) : ℝ)) * (π ^ 2 / (N : ℝ) ^ 2) *
              ∑ r : Fin m, ((2 * (r.val + 1) : ℕ) : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hnat : 6 * ∑ r : Fin m, (2 * (r.val + 1)) ^ 2 ≤ (2 * m + 1) ^ 3 := by
      have h0 := sum_sq_two_mul_succ_eq m
      have hsum_r : ∑ r : Fin m, (2 * (r.val + 1)) ^ 2 =
          ∑ r ∈ Finset.range m, (2 * (r + 1)) ^ 2 :=
        Fin.sum_univ_eq_sum_range (fun r ↦ (2 * (r + 1)) ^ 2) m
      rw [hsum_r]
      nlinarith
    have hreal :
        ∑ r : Fin m, ((2 * (r.val + 1) : ℕ) : ℝ) ^ 2 ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 3 / 6 := by
      have hreal' :
          6 * ∑ r : Fin m, ((2 * (r.val + 1) : ℕ) : ℝ) ^ 2 ≤ ((2 * m + 1 : ℕ) : ℝ) ^ 3 := by
        exact_mod_cast hnat
      linarith
    calc
      ∑ r : Fin m, _ ≤ (2 / ((2 * m + 1 : ℕ) : ℝ)) * (π ^ 2 / (N : ℝ) ^ 2) *
          ∑ r : Fin m, ((2 * (r.val + 1) : ℕ) : ℝ) ^ 2 := hsum_le
      _ ≤ (2 / ((2 * m + 1 : ℕ) : ℝ)) * (π ^ 2 / (N : ℝ) ^ 2) *
            (((2 * m + 1 : ℕ) : ℝ) ^ 3 / 6) :=
          mul_le_mul_of_nonneg_left hreal (by positivity)
      _ = π ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 / (3 * (N : ℝ) ^ 2) := by
          field_simp [hd_pos.ne', hN_pos.ne']
          ring

/-- Tight identity-permutation frame variation bound for `harmonicFrame d N`:
`frameVariation (harmonicFrame d N) 1 ≤ π * d / √3`. -/
theorem harmonicFrame_frameVariation_le_tight {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    frameVariation (harmonicFrame d N) 1 ≤ π * (d : ℝ) / Real.sqrt 3 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep : ∀ k : ℕ,
      ‖harmonicFrameSeq d N k - harmonicFrameSeq d N (k + 1)‖ ≤
        π * (d : ℝ) / (Real.sqrt 3 * (N : ℝ)) := fun k ↦ by
    have hsq := step_norm_sq_harmonicFrameSeq hd hN k
    have hrhs : (π * (d : ℝ) / (Real.sqrt 3 * (N : ℝ))) ^ 2 =
        π ^ 2 * (d : ℝ) ^ 2 / (3 * (N : ℝ) ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    rw [← hrhs] at hsq
    have h1 : 0 ≤ ‖harmonicFrameSeq d N k - harmonicFrameSeq d N (k + 1)‖ := norm_nonneg _
    have h2 : 0 ≤ π * (d : ℝ) / (Real.sqrt 3 * (N : ℝ)) := by positivity
    nlinarith [sq_nonneg (π * (d : ℝ) / (Real.sqrt 3 * (N : ℝ)) -
      ‖harmonicFrameSeq d N k - harmonicFrameSeq d N (k + 1)‖), h1, h2]
  rw [frameVariation_def]
  calc
    ∑ k : Fin (N - 1),
        ‖harmonicFrame d N ((1 : Equiv.Perm (Fin N)) ⟨k.val, by omega⟩) -
          harmonicFrame d N ((1 : Equiv.Perm (Fin N)) ⟨k.val + 1, by omega⟩)‖
        = ∑ k : Fin (N - 1), ‖harmonicFrameSeq d N k.val - harmonicFrameSeq d N (k.val + 1)‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Equiv.Perm.one_apply, harmonicFrame_def]
    _ ≤ ∑ _ : Fin (N - 1), (π * (d : ℝ) / (Real.sqrt 3 * (N : ℝ))) :=
          Finset.sum_le_sum fun k _ ↦ hstep k.val
    _ = ((N - 1 : ℕ) : ℝ) * (π * (d : ℝ) / (Real.sqrt 3 * (N : ℝ))) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (π * (d : ℝ) / (Real.sqrt 3 * (N : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Nat.sub_le N 1)
    _ = π * (d : ℝ) / Real.sqrt 3 := by
          field_simp [hN_pos.ne']

/-- Identity-permutation frame variation bound for real harmonic frames:
`frameVariation (harmonicFrame d N) 1 ≤ 2 * π * (d + 1) / √3`. -/
theorem harmonicFrame_frameVariation_le {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    frameVariation (harmonicFrame d N) 1 ≤ 2 * π * ((d : ℝ) + 1) / Real.sqrt 3 := by
  have h1 := harmonicFrame_frameVariation_le_tight (N := N) hd hN
  have h2 : π * (d : ℝ) / Real.sqrt 3 ≤ 2 * π * ((d : ℝ) + 1) / Real.sqrt 3 := by
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg 3)
    nlinarith [Real.pi_pos]
  exact h1.trans h2

/-- Tight first-order $\Sigma\Delta$ variation error bound for `harmonicFrame d N` obtained
directly from `harmonicFrame_frameVariation_le_tight`. -/
theorem harmonicFrame_sigmaDeltaApprox_variation_error_le_tight {d N K : ℕ} (hd : 1 ≤ d)
    (hN : d ≤ N) {δ : ℝ} (hδ : 0 < δ) {Q : ℝ → ℝ} (hQ : IsMidriseQuantizer K δ Q)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ ((K : ℝ) - 1 / 2) * δ) :
    ‖x - sigmaDeltaApprox (harmonicFrame d N) 1 Q x‖ ≤
      (δ * (d : ℝ) / (2 * (N : ℝ))) * (π * (d : ℝ) / Real.sqrt 3 + 1) := by
  have htight := isTight_harmonicFrame hd hN
  have herr := sigmaDeltaApprox_error_le htight (norm_harmonicFrame hd)
    (by simpa [finrank_euclideanSpace_fin] using (by omega : 0 < d)) hδ hQ 1 hx
  rw [finrank_euclideanSpace_fin] at herr
  refine herr.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [harmonicFrame_frameVariation_le_tight (N := N) hd (by omega)]

/-- First-order $\Sigma\Delta$ error bound for `harmonicFrame d N` obtained directly from
the uniform frame variation bound `harmonicFrame_frameVariation_le`. -/
theorem harmonicFrame_sigmaDeltaApprox_variation_error_le {d N K : ℕ} (hd : 1 ≤ d) (hN : d ≤ N)
    {δ : ℝ} (hδ : 0 < δ) {Q : ℝ → ℝ} (hQ : IsMidriseQuantizer K δ Q)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ ((K : ℝ) - 1 / 2) * δ) :
    ‖x - sigmaDeltaApprox (harmonicFrame d N) 1 Q x‖ ≤
      (δ * (d : ℝ) / (2 * (N : ℝ))) * (2 * π * ((d : ℝ) + 1) / Real.sqrt 3 + 1) := by
  refine (harmonicFrame_sigmaDeltaApprox_variation_error_le_tight hd hN hδ hQ hx).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hdiv : π * (d : ℝ) / Real.sqrt 3 ≤ 2 * π * ((d : ℝ) + 1) / Real.sqrt 3 := by
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg 3)
    nlinarith [Real.pi_pos]
  linarith

private lemma rot_block_norm_sq (φ a b : ℝ) :
    ((-2 * Real.sin φ * b) * Real.cos φ + (2 * Real.sin φ * a) * Real.sin φ) ^ 2 +
        (-(-2 * Real.sin φ * b) * Real.sin φ + (2 * Real.sin φ * a) * Real.cos φ) ^ 2 =
      4 * Real.sin φ ^ 2 * (a ^ 2 + b ^ 2) := by
  have hid := Real.cos_sq_add_sin_sq φ
  calc
    ((-2 * Real.sin φ * b) * Real.cos φ + (2 * Real.sin φ * a) * Real.sin φ) ^ 2 +
        (-(-2 * Real.sin φ * b) * Real.sin φ + (2 * Real.sin φ * a) * Real.cos φ) ^ 2
        = 4 * Real.sin φ ^ 2 * (a ^ 2 + b ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
    _ = 4 * Real.sin φ ^ 2 * (a ^ 2 + b ^ 2) := by rw [hid, mul_one]

private lemma four_sin_half_sq_le {θ M : ℝ} (hθ : |θ| ≤ M) :
    4 * Real.sin (θ / 2) ^ 2 ≤ M ^ 2 := by
  have h1 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := sq_le_sq.mpr Real.abs_sin_le_abs
  have h2 : 4 * (θ / 2) ^ 2 = θ ^ 2 := by ring
  have h3 : θ ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs θ]
    exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
  linarith [h1, h2, h3]

private lemma exists_shifted_rotation_harmonicSeq {d N : ℕ} (hd : 1 ≤ d) (hN : d ≤ N)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∃ w : EuclideanSpace ℝ (Fin d),
      (∀ k : ℕ, ⟪v, harmonicFrameSeq d N k - harmonicFrameSeq d N (k + 1)⟫_ℝ =
        ⟪w, harmonicFrameSeq d N k⟫_ℝ) ∧
      ‖w‖ ≤ (π * (d : ℝ) / (N : ℝ)) * ‖v‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h2m : d = 2 * m := by omega
    subst h2m
    let wFun : Fin (2 * m) → ℝ := fun i ↦
      let r : ℕ := i.val / 2
      let θ : ℝ := π * ((2 * r + 1 : ℕ) : ℝ) / (N : ℝ)
      let φ : ℝ := θ / 2
      let a : ℝ := v ⟨2 * r, by omega⟩
      let b : ℝ := v ⟨2 * r + 1, by omega⟩
      let p : ℝ := -2 * Real.sin φ * b
      let q : ℝ := 2 * Real.sin φ * a
      if i.val % 2 = 0 then p * Real.cos φ + q * Real.sin φ
      else -p * Real.sin φ + q * Real.cos φ
    let w : EuclideanSpace ℝ (Fin (2 * m)) := WithLp.toLp 2 wFun
    have hw_pair : ∀ r : Fin m,
        let φ : ℝ := (π * ((2 * r.val + 1 : ℕ) : ℝ) / (N : ℝ)) / 2
        w ⟨2 * r.val, by omega⟩ =
          (-2 * Real.sin φ * v ⟨2 * r.val + 1, by omega⟩) * Real.cos φ +
            (2 * Real.sin φ * v ⟨2 * r.val, by omega⟩) * Real.sin φ ∧
        w ⟨2 * r.val + 1, by omega⟩ =
          -(-2 * Real.sin φ * v ⟨2 * r.val + 1, by omega⟩) * Real.sin φ +
            (2 * Real.sin φ * v ⟨2 * r.val, by omega⟩) * Real.cos φ := fun r ↦ by
      have hdiv0 : 2 * r.val / 2 = r.val := by omega
      have hmod0 : ((2 * r.val) % 2 = 0) ↔ True := iff_true_intro (by omega)
      have hdiv1 : (2 * r.val + 1) / 2 = r.val := by omega
      have hmod1 : ((2 * r.val + 1) % 2 = 0) ↔ False := iff_false_intro (by omega)
      constructor
      · dsimp only [w, wFun]
        simp only [hdiv0, hmod0, ↓reduceIte]
      · dsimp only [w, wFun]
        simp only [hdiv1, hmod1, ↓reduceIte]
    refine ⟨w, fun k ↦ ?_, ?_⟩
    · simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        PiLp.sub_apply]
      rw [sum_fin_two_mul, sum_fin_two_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      let θ : ℝ := π * ((2 * r.val + 1 : ℕ) : ℝ) / (N : ℝ)
      let φ : ℝ := θ / 2
      have hco0 : ∀ t : ℕ, harmonicFrameSeq (2 * m) N t ⟨2 * r.val, by omega⟩ =
          Real.sqrt (2 / ((2 * m : ℕ) : ℝ)) * Real.cos (θ * (t : ℝ)) := fun t ↦ by
        rw [harmonicFrameSeq_apply_even_two_mul r.isLt]
        congr 2; dsimp [θ]; ring
      have hco1 : ∀ t : ℕ, harmonicFrameSeq (2 * m) N t ⟨2 * r.val + 1, by omega⟩ =
          Real.sqrt (2 / ((2 * m : ℕ) : ℝ)) * Real.sin (θ * (t : ℝ)) := fun t ↦ by
        rw [harmonicFrameSeq_apply_even_two_mul_add_one r.isLt]
        congr 2; dsimp [θ]; ring
      obtain ⟨hw0, hw1⟩ := hw_pair r
      rw [hco0 k, hco0 (k + 1), hco1 k, hco1 (k + 1), hw0, hw1, ← mul_sub, ← mul_sub,
        step_cos_sub θ k, step_sin_sub θ k, show θ / 2 = φ from rfl, Real.sin_add, Real.cos_add]
      ring
    · have hsq : ‖w‖ ^ 2 ≤ ((π * ((2 * m : ℕ) : ℝ) / (N : ℝ)) * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        rw [sum_fin_two_mul, sum_fin_two_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        let θ : ℝ := π * ((2 * r.val + 1 : ℕ) : ℝ) / (N : ℝ)
        let φ : ℝ := θ / 2
        obtain ⟨hw0, hw1⟩ := hw_pair r
        have hrot : w ⟨2 * r.val, by omega⟩ ^ 2 + w ⟨2 * r.val + 1, by omega⟩ ^ 2 =
            4 * Real.sin φ ^ 2 *
              (v ⟨2 * r.val, by omega⟩ ^ 2 + v ⟨2 * r.val + 1, by omega⟩ ^ 2) := by
          rw [hw0, hw1, rot_block_norm_sq]
        have hθ_le : |θ| ≤ π * ((2 * m : ℕ) : ℝ) / (N : ℝ) := by
          have hnn : 0 ≤ θ := by positivity
          rw [abs_of_nonneg hnn]
          refine div_le_div_of_nonneg_right ?_ hNpos.le
          refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
          exact_mod_cast (by omega : 2 * r.val + 1 ≤ 2 * m)
        have hsin_le : 4 * Real.sin φ ^ 2 ≤ (π * ((2 * m : ℕ) : ℝ) / (N : ℝ)) ^ 2 :=
          four_sin_half_sq_le hθ_le
        rw [hrot]
        exact mul_le_mul_of_nonneg_right hsin_le (by positivity)
      have h1 : 0 ≤ ‖w‖ := norm_nonneg _
      have h2 : 0 ≤ (π * ((2 * m : ℕ) : ℝ) / (N : ℝ)) * ‖v‖ := by positivity
      nlinarith [sq_nonneg ((π * ((2 * m : ℕ) : ℝ) / (N : ℝ)) * ‖v‖ - ‖w‖), h1, h2]
  · have h2m1 : d = 2 * m + 1 := by omega
    subst h2m1
    let wFun : Fin (2 * m + 1) → ℝ := fun i ↦
      if hi : i.val = 0 then 0
      else
        let r : ℕ := (i.val - 1) / 2
        let θ : ℝ := 2 * π * ((r + 1 : ℕ) : ℝ) / (N : ℝ)
        let φ : ℝ := θ / 2
        let a : ℝ := v ⟨2 * r + 1, by omega⟩
        let b : ℝ := v ⟨2 * r + 2, by omega⟩
        let p : ℝ := -2 * Real.sin φ * b
        let q : ℝ := 2 * Real.sin φ * a
        if (i.val - 1) % 2 = 0 then p * Real.cos φ + q * Real.sin φ
        else -p * Real.sin φ + q * Real.cos φ
    let w : EuclideanSpace ℝ (Fin (2 * m + 1)) := WithLp.toLp 2 wFun
    have hw_pair : ∀ r : Fin m,
        let φ : ℝ := (2 * π * ((r.val + 1 : ℕ) : ℝ) / (N : ℝ)) / 2
        w ⟨2 * r.val + 1, by omega⟩ =
          (-2 * Real.sin φ * v ⟨2 * r.val + 2, by omega⟩) * Real.cos φ +
            (2 * Real.sin φ * v ⟨2 * r.val + 1, by omega⟩) * Real.sin φ ∧
        w ⟨2 * r.val + 2, by omega⟩ =
          -(-2 * Real.sin φ * v ⟨2 * r.val + 2, by omega⟩) * Real.sin φ +
            (2 * Real.sin φ * v ⟨2 * r.val + 1, by omega⟩) * Real.cos φ := fun r ↦ by
      have hne1 : (2 * r.val + 1 : ℕ) ≠ 0 := by omega
      have hne2 : (2 * r.val + 2 : ℕ) ≠ 0 := by omega
      have hdiv1 : (2 * r.val + 1 - 1) / 2 = r.val := by omega
      have hmod1 : ((2 * r.val + 1 - 1) % 2 = 0) ↔ True := iff_true_intro (by omega)
      have hdiv2 : (2 * r.val + 2 - 1) / 2 = r.val := by omega
      have hmod2 : ((2 * r.val + 2 - 1) % 2 = 0) ↔ False := iff_false_intro (by omega)
      constructor
      · dsimp only [w, wFun]
        simp only [hne1, ↓reduceDIte, hdiv1, hmod1, ↓reduceIte]
      · dsimp only [w, wFun]
        simp only [hne2, ↓reduceDIte, hdiv2, hmod2, ↓reduceIte]
    refine ⟨w, fun k ↦ ?_, ?_⟩
    · simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        PiLp.sub_apply]
      rw [sum_fin_two_mul_add_one, sum_fin_two_mul_add_one]
      have h0_lhs : (harmonicFrameSeq (2 * m + 1) N k ⟨0, by omega⟩ -
          harmonicFrameSeq (2 * m + 1) N (k + 1) ⟨0, by omega⟩) * v ⟨0, by omega⟩ = 0 := by
        change (harmonicFrameSeq (2 * m + 1) N k 0 -
            harmonicFrameSeq (2 * m + 1) N (k + 1) 0) * v ⟨0, by omega⟩ = 0
        rw [harmonicFrameSeq_apply_odd_zero, harmonicFrameSeq_apply_odd_zero, sub_self, zero_mul]
      have h0_rhs : harmonicFrameSeq (2 * m + 1) N k ⟨0, by omega⟩ * w ⟨0, by omega⟩ = 0 := by
        dsimp only [w, wFun]
        simp only [↓reduceDIte, mul_zero]
      rw [h0_lhs, h0_rhs, zero_add, zero_add]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      let θ : ℝ := 2 * π * ((r.val + 1 : ℕ) : ℝ) / (N : ℝ)
      let φ : ℝ := θ / 2
      have hco1 : ∀ t : ℕ, harmonicFrameSeq (2 * m + 1) N t ⟨2 * r.val + 1, by omega⟩ =
          Real.sqrt (2 / ((2 * m + 1 : ℕ) : ℝ)) * Real.cos (θ * (t : ℝ)) := fun t ↦ by
        rw [harmonicFrameSeq_apply_odd_two_mul_add_one r.isLt]
        congr 2; dsimp [θ]; ring
      have hco2 : ∀ t : ℕ, harmonicFrameSeq (2 * m + 1) N t ⟨2 * r.val + 2, by omega⟩ =
          Real.sqrt (2 / ((2 * m + 1 : ℕ) : ℝ)) * Real.sin (θ * (t : ℝ)) := fun t ↦ by
        rw [harmonicFrameSeq_apply_odd_two_mul_add_two r.isLt]
        congr 2; dsimp [θ]; ring
      obtain ⟨hw1, hw2⟩ := hw_pair r
      rw [hco1 k, hco1 (k + 1), hco2 k, hco2 (k + 1), hw1, hw2, ← mul_sub, ← mul_sub,
        step_cos_sub θ k, step_sin_sub θ k, show θ / 2 = φ from rfl, Real.sin_add, Real.cos_add]
      ring
    · have hsq : ‖w‖ ^ 2 ≤ ((π * ((2 * m + 1 : ℕ) : ℝ) / (N : ℝ)) * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        rw [sum_fin_two_mul_add_one, sum_fin_two_mul_add_one, mul_add]
        have hw0 : w ⟨0, by omega⟩ ^ 2 ≤
            (π * ((2 * m + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 * v ⟨0, by omega⟩ ^ 2 := by
          dsimp only [w, wFun]
          simp only [↓reduceDIte, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow]
          positivity
        refine add_le_add hw0 ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        let θ : ℝ := 2 * π * ((r.val + 1 : ℕ) : ℝ) / (N : ℝ)
        let φ : ℝ := θ / 2
        obtain ⟨hw1, hw2⟩ := hw_pair r
        have hrot : w ⟨2 * r.val + 1, by omega⟩ ^ 2 + w ⟨2 * r.val + 2, by omega⟩ ^ 2 =
            4 * Real.sin φ ^ 2 *
              (v ⟨2 * r.val + 1, by omega⟩ ^ 2 + v ⟨2 * r.val + 2, by omega⟩ ^ 2) := by
          rw [hw1, hw2, rot_block_norm_sq]
        have hθ_le : |θ| ≤ π * ((2 * m + 1 : ℕ) : ℝ) / (N : ℝ) := by
          have hnn : 0 ≤ θ := by positivity
          rw [abs_of_nonneg hnn]
          refine div_le_div_of_nonneg_right ?_ hNpos.le
          have hmul : 2 * π * ((r.val + 1 : ℕ) : ℝ) = π * ((2 * (r.val + 1) : ℕ) : ℝ) := by
            push_cast; ring
          rw [hmul]
          refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
          exact_mod_cast (by omega : 2 * (r.val + 1) ≤ 2 * m + 1)
        have hsin_le : 4 * Real.sin φ ^ 2 ≤ (π * ((2 * m + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 :=
          four_sin_half_sq_le hθ_le
        rw [hrot]
        exact mul_le_mul_of_nonneg_right hsin_le (by positivity)
      have h1 : 0 ≤ ‖w‖ := norm_nonneg _
      have h2 : 0 ≤ (π * ((2 * m + 1 : ℕ) : ℝ) / (N : ℝ)) * ‖v‖ := by positivity
      nlinarith [sq_nonneg ((π * ((2 * m + 1 : ℕ) : ℝ) / (N : ℝ)) * ‖v‖ - ‖w‖), h1, h2]

/-- **Orthogonal-mode $\Sigma\Delta$ error bound for real harmonic frames (`d ≥ 1`, `N ≥ d`).**
Every `x` with `‖x‖ ≤ (K - 1/2) * δ` satisfies
`‖x - sigmaDeltaApprox (harmonicFrame d N) 1 Q x‖ ≤ (δ * d / (2 * N)) * (1 + π * √d)`. -/
theorem harmonicFrame_sigmaDeltaApprox_error_le {d N K : ℕ} (hd : 1 ≤ d) (hN : d ≤ N)
    {δ : ℝ} (hδ : 0 < δ) {Q : ℝ → ℝ} (hQ : IsMidriseQuantizer K δ Q)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ ((K : ℝ) - 1 / 2) * δ) :
    ‖x - sigmaDeltaApprox (harmonicFrame d N) 1 Q x‖ ≤
      (δ * (d : ℝ) / (2 * (N : ℝ))) * (1 + π * Real.sqrt (d : ℝ)) := by
  have hNpos : 0 < N := by omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
  subst hn
  have htight := isTight_harmonicFrame hd hN
  have hunit := norm_harmonicFrame (N := n + 1) hd
  have hd_fr : 0 < finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using (by omega : 0 < d)
  let v : EuclideanSpace ℝ (Fin d) := x - sigmaDeltaApprox (harmonicFrame d (n + 1)) 1 Q x
  by_cases hv : v = 0
  · rw [show x - sigmaDeltaApprox (harmonicFrame d (n + 1)) 1 Q x = v from rfl, hv, norm_zero]
    positivity
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let coeff : Fin (n + 1) → ℝ := fun i ↦ ⟪x, harmonicFrame d (n + 1) i⟫_ℝ
  have hcoeff : ∀ i : Fin (n + 1), |coeff i| ≤ ((K : ℝ) - 1 / 2) * δ := fun i ↦ by
    have hcs := abs_real_inner_le_norm x (harmonicFrame d (n + 1) i)
    rw [hunit i, mul_one] at hcs
    exact hcs.trans hx
  have hu_bound : ∀ k : ℕ, |sigmaDeltaState Q 1 coeff k| ≤ δ / 2 :=
    sigmaDeltaState_abs_le hδ hQ 1 hcoeff
  have hsub := sub_sigmaDeltaApprox_eq_summation_by_parts htight hunit hd_fr 1 Q x
  rw [finrank_euclideanSpace_fin] at hsub
  let u := sigmaDeltaState Q 1 coeff
  have hv_sq : ‖v‖ ^ 2 = ((d : ℝ) / ((n + 1 : ℕ) : ℝ)) *
      (u (n + 1) * ⟪v, harmonicFrame d (n + 1) (Fin.last n)⟫_ℝ +
        ∑ k : Fin n, u (k.val + 1) *
          ⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ) := by
    calc
      ‖v‖ ^ 2 = ⟪v, v⟫_ℝ := (real_inner_self_eq_norm_sq v).symm
      _ = ⟪v, ((d : ℝ) / ((n + 1 : ℕ) : ℝ)) •
            (u (n + 1) • harmonicFrame d (n + 1) (Fin.last n) +
              ∑ k : Fin n, u (k.val + 1) •
                (harmonicFrame d (n + 1) k.castSucc -
                  harmonicFrame d (n + 1) k.succ))⟫_ℝ :=
          congrArg (⟪v, ·⟫_ℝ) (by simpa using hsub)
      _ = ((d : ℝ) / ((n + 1 : ℕ) : ℝ)) * _ := by
          rw [inner_smul_right, inner_add_right, inner_smul_right, inner_sum]
          congr 2
          refine Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right]
  have hlast : |u (n + 1) * ⟪v, harmonicFrame d (n + 1) (Fin.last n)⟫_ℝ| ≤ (δ / 2) * ‖v‖ := by
    rw [abs_mul]
    have h1 := hu_bound (n + 1)
    have h2 := abs_real_inner_le_norm v (harmonicFrame d (n + 1) (Fin.last n))
    rw [hunit _, mul_one] at h2
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  obtain ⟨w, hw_inner, hw_norm⟩ := exists_shifted_rotation_harmonicSeq hd hN v
  have hsum_sq : ∑ k : Fin n,
      ⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ ^ 2 ≤
        (π ^ 2 * (d : ℝ) / ((n + 1 : ℕ) : ℝ)) * ‖v‖ ^ 2 := by
    have hpart : ∑ k : Fin n,
          ⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ ^ 2 ≤
        ∑ k : Fin (n + 1), ⟪w, harmonicFrame d (n + 1) k⟫_ℝ ^ 2 := by
      have hle_full : ∑ k : Fin n, ⟪w, harmonicFrame d (n + 1) k.castSucc⟫_ℝ ^ 2 ≤
          ∑ k : Fin (n + 1), ⟪w, harmonicFrame d (n + 1) k⟫_ℝ ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        exact le_add_of_nonneg_right (sq_nonneg _)
      refine le_trans (le_of_eq ?_) hle_full
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ⟪v, harmonicFrameSeq d (n + 1) k.val -
          harmonicFrameSeq d (n + 1) (k.val + 1)⟫_ℝ ^ 2 =
        ⟪w, harmonicFrameSeq d (n + 1) k.val⟫_ℝ ^ 2
      rw [hw_inner k.val]
    have htight_w : ∑ k : Fin (n + 1), ⟪w, harmonicFrame d (n + 1) k⟫_ℝ ^ 2 =
        (((n + 1 : ℕ) : ℝ) / (d : ℝ)) * ‖w‖ ^ 2 := by
      have := htight.sum_norm_inner_sq w
      simpa [real_inner_comm w, Real.norm_eq_abs, sq_abs] using this
    have hw_sq : ‖w‖ ^ 2 ≤ ((π * (d : ℝ) / ((n + 1 : ℕ) : ℝ)) * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
    have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    calc
      ∑ k : Fin n, _ ≤ (((n + 1 : ℕ) : ℝ) / (d : ℝ)) * ‖w‖ ^ 2 := hpart.trans_eq htight_w
      _ ≤ (((n + 1 : ℕ) : ℝ) / (d : ℝ)) *
            ((π * (d : ℝ) / ((n + 1 : ℕ) : ℝ)) * ‖v‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hw_sq (by positivity)
      _ = (π ^ 2 * (d : ℝ) / ((n + 1 : ℕ) : ℝ)) * ‖v‖ ^ 2 := by
          field_simp [hN_pos.ne', hd_pos.ne']
  have hsum_abs : ∑ k : Fin n,
      |⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ| ≤
        π * Real.sqrt (d : ℝ) * ‖v‖ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ ↦ (1 : ℝ))
      (fun k ↦ |⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      sq_abs] at hcs
    have hbound_sq : (∑ k : Fin n,
        |⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ|) ^ 2 ≤
        (π * Real.sqrt (d : ℝ) * ‖v‖) ^ 2 := by
      have hn_le : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
      calc
        (∑ k : Fin n, _) ^ 2 ≤ (n : ℝ) * ∑ k : Fin n,
            ⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ ^ 2 :=
          hcs
        _ ≤ ((n + 1 : ℕ) : ℝ) * ((π ^ 2 * (d : ℝ) / ((n + 1 : ℕ) : ℝ)) * ‖v‖ ^ 2) :=
            mul_le_mul hn_le hsum_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
        _ = (π * Real.sqrt (d : ℝ) * ‖v‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            field_simp [hN_pos.ne']
    have h1 : 0 ≤ ∑ k : Fin n,
        |⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h2 : 0 ≤ π * Real.sqrt (d : ℝ) * ‖v‖ := by positivity
    nlinarith [sq_nonneg (π * Real.sqrt (d : ℝ) * ‖v‖ - ∑ k : Fin n,
      |⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ|), h1, h2]
  have hsum_term : ∑ k : Fin n, u (k.val + 1) *
      ⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ ≤
        (δ / 2) * (π * Real.sqrt (d : ℝ) * ‖v‖) := by
    calc
      ∑ k : Fin n, _ ≤ ∑ k : Fin n, (δ / 2) *
          |⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ| := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        calc
          u (k.val + 1) *
              ⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ
              ≤ |u (k.val + 1) *
                  ⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ| :=
                le_abs_self _
          _ = |u (k.val + 1)| *
                |⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ| :=
              abs_mul _ _
          _ ≤ (δ / 2) *
                |⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ| :=
              mul_le_mul_of_nonneg_right (hu_bound (k.val + 1)) (abs_nonneg _)
      _ = (δ / 2) * ∑ k : Fin n,
            |⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (δ / 2) * (π * Real.sqrt (d : ℝ) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hsum_abs (by positivity)
  have htotal : ‖v‖ ^ 2 ≤
      ((δ * (d : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) * (1 + π * Real.sqrt (d : ℝ))) * ‖v‖ := by
    have h1 := (le_abs_self _).trans hlast
    have hcomb : u (n + 1) * ⟪v, harmonicFrame d (n + 1) (Fin.last n)⟫_ℝ +
        ∑ k : Fin n, u (k.val + 1) *
          ⟪v, harmonicFrame d (n + 1) k.castSucc - harmonicFrame d (n + 1) k.succ⟫_ℝ ≤
        (δ / 2) * (1 + π * Real.sqrt (d : ℝ)) * ‖v‖ := by
      linarith
    calc
      ‖v‖ ^ 2 = ((d : ℝ) / ((n + 1 : ℕ) : ℝ)) * _ := hv_sq
      _ ≤ ((d : ℝ) / ((n + 1 : ℕ) : ℝ)) * ((δ / 2) * (1 + π * Real.sqrt (d : ℝ)) * ‖v‖) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = ((δ * (d : ℝ) / (2 * ((n + 1 : ℕ) : ℝ))) * (1 + π * Real.sqrt (d : ℝ))) * ‖v‖ := by
          ring
  change ‖v‖ ≤ _
  exact (mul_le_mul_iff_left₀ hv_pos).mp (by simpa [sq] using htotal)

/-- **Sharper `O(N⁻¹)` harmonic frame error bound (`d ≥ 3`, `N ≥ d`).**
Every `x` with `‖x‖ ≤ (K - 1/2) * δ` satisfies
`‖x - sigmaDeltaApprox (harmonicFrame d N) 1 Q x‖ ≤ ((8π + √3) / (6√3)) δ d √d N⁻¹`. -/
theorem harmonicFrame_sigmaDeltaApprox_sharp_error_le {d N K : ℕ} (hd : 3 ≤ d) (hN : d ≤ N)
    {δ : ℝ} (hδ : 0 < δ) {Q : ℝ → ℝ} (hQ : IsMidriseQuantizer K δ Q)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ ((K : ℝ) - 1 / 2) * δ) :
    ‖x - sigmaDeltaApprox (harmonicFrame d N) 1 Q x‖ ≤
      ((8 * π + Real.sqrt 3) / (6 * Real.sqrt 3)) *
        δ * (d : ℝ) * Real.sqrt (d : ℝ) * (N : ℝ)⁻¹ := by
  have h1 := harmonicFrame_sigmaDeltaApprox_error_le (by omega : 1 ≤ d) hN hδ hQ hx
  refine h1.trans ?_
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hs3_le_sd : Real.sqrt 3 ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have hinv : (Real.sqrt (d : ℝ))⁻¹ ≤ (Real.sqrt 3)⁻¹ := inv_anti₀ hs3_pos hs3_le_sd
  have hconst : (1 + π * Real.sqrt (d : ℝ)) / 2 ≤
      ((8 * π + Real.sqrt 3) / (6 * Real.sqrt 3)) * Real.sqrt (d : ℝ) := by
    have hcoeff : (Real.sqrt (d : ℝ))⁻¹ + π ≤ (Real.sqrt 3)⁻¹ + π := by linarith
    have hnum : 3 * (1 + π * Real.sqrt 3) ≤ 8 * π + Real.sqrt 3 := by
      have hs3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hs3_lt : 3 * Real.sqrt 3 < 52 / 10 := by
        have : (3 * Real.sqrt 3) ^ 2 < (52 / 10 : ℝ) ^ 2 := by
          calc
            (3 * Real.sqrt 3) ^ 2 = 9 * (Real.sqrt 3 * Real.sqrt 3) := by ring
            _ = 27 := by rw [hs3_sq]; norm_num
            _ < (52 / 10 : ℝ) ^ 2 := by norm_num
        nlinarith [sq_nonneg (52 / 10 - 3 * Real.sqrt 3)]
      have hpi : 3 < π := Real.pi_gt_three
      nlinarith [Real.sqrt_nonneg 3]
    have hmid : ((Real.sqrt 3)⁻¹ + π) / 2 ≤ (8 * π + Real.sqrt 3) / (6 * Real.sqrt 3) := by
      rw [inv_eq_one_div,
        ← mul_div_mul_left (1 / Real.sqrt 3 + π) _ (by norm_num : (3 : ℝ) ≠ 0)]
      field_simp [hs3_pos.ne']
      linarith
    have hlhs : (1 + π * Real.sqrt (d : ℝ)) / 2 =
        ((Real.sqrt (d : ℝ))⁻¹ + π) / 2 * Real.sqrt (d : ℝ) := by
      field_simp [hsd_pos.ne']
    rw [hlhs]
    exact mul_le_mul_of_nonneg_right (by linarith [hcoeff, hmid]) hsd_pos.le
  calc
    (δ * (d : ℝ) / (2 * (N : ℝ))) * (1 + π * Real.sqrt (d : ℝ))
        = δ * (d : ℝ) * (N : ℝ)⁻¹ * ((1 + π * Real.sqrt (d : ℝ)) / 2) := by ring
    _ ≤ δ * (d : ℝ) * (N : ℝ)⁻¹ *
          (((8 * π + Real.sqrt 3) / (6 * Real.sqrt 3)) * Real.sqrt (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hconst (by positivity)
    _ = ((8 * π + Real.sqrt 3) / (6 * Real.sqrt 3)) *
          δ * (d : ℝ) * Real.sqrt (d : ℝ) * (N : ℝ)⁻¹ := by ring

end VariationAndError

end PaperLib.InformationTheory
