module

public import PaperLib.Combinatorics.Additive.FiniteFieldDistance.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Additive.FiniteFieldDistance.SphereFourier
import PaperLib.Combinatorics.FiniteFieldIncidence.EuclideanDistance
import Mathlib.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.RieszThorin
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Quadric

/-!
# Finite-Field Sphere Fourier Extension Theorems

This module establishes the finite-field sphere Fourier extension theorems of Iosevich and Koh
(2008) on `Fin d → F` over a finite field `F` of odd characteristic (`ringChar F ≠ 2`), together
with sharp uniform sphere-cardinality bounds and dual Fourier restriction inequalities.

## Main declarations

- `PaperLib.FiniteFieldDistance.sphereExtOp`, `PaperLib.FiniteFieldDistance.sphereExtOp_def`,
  `PaperLib.FiniteFieldDistance.sphereExtOp_apply`: the normalized spherical Fourier extension
  operator `(sphereExtOp e d t f) m = |sphere d t|⁻¹ * ∑ x ∈ sphere d t, e (m ⬝ᵥ x) * f x`.
- `PaperLib.FiniteFieldDistance.card_sphere_ne_zero`,
  `PaperLib.FiniteFieldDistance.card_sphere_lower_bound`,
  `PaperLib.FiniteFieldDistance.card_sphere_upper_bound`: uniform sphere size bounds
  `(2 / 3) * |F| ^ (d - 1) ≤ |sphere d t| ≤ (4 / 3) * |F| ^ (d - 1)` for `d ≥ 2`, `t ≠ 0`, and
  `ringChar F ≠ 2`.
- `PaperLib.FiniteFieldDistance.sphereExtension_two_to_rpow`,
  `PaperLib.FiniteFieldDistance.sphereExtension_two_to_rpow_neg`: Iosevich–Koh `L²(dσ) → ℓ^a`
  extension estimate for all `d ≥ 2` and `a ≥ (2d + 2) / (d - 1)`.
- `PaperLib.FiniteFieldDistance.sphereExtension_two_to_four`,
  `PaperLib.FiniteFieldDistance.sphereExtension_two_to_four_neg`: `L²(dσ) → ℓ⁴` sphere extension
  estimate for all `d ≥ 2` (combining the `d ≥ 3` range with the planar `d = 2` additive-energy
  proof).
- `PaperLib.FiniteFieldDistance.sum_sphere_norm_fourier_le`,
  `PaperLib.FiniteFieldDistance.sum_sphere_norm_fourier_four_thirds_le`: dual Fourier restriction
  bounds on nonzero-radius spheres.
-/

public section

namespace PaperLib.FiniteFieldDistance

/-! ### Sphere extension operator and uniform cardinality bounds -/

private lemma three_le_card {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    (3 : ℝ) ≤ (Fintype.card F : ℝ) := by
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  exact_mod_cast (by omega : 3 ≤ Fintype.card F)

section OperatorAndCard

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma abs_quadraticChar_le_one (a : F) :
    |(quadraticChar F a : ℝ)| ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rcases quadraticChar_dichotomy ha with h | h <;> (rw [h]; norm_num)

/-- The normalized spherical Fourier extension operator associated to `sphere d t`:
`sphereExtOp e d t f m = |sphere d t|⁻¹ * ∑ x ∈ sphere d t, e (m ⬝ᵥ x) * f x`. -/
noncomputable def sphereExtOp (e : AddChar F ℂ) (d : ℕ) (t : F) (f : (Fin d → F) → ℂ)
    (m : Fin d → F) : ℂ :=
  ((sphere d t).card : ℂ)⁻¹ * ∑ x ∈ sphere d t, e (m ⬝ᵥ x) * f x

theorem sphereExtOp_def (e : AddChar F ℂ) (d : ℕ) (t : F) (f : (Fin d → F) → ℂ) :
    sphereExtOp e d t f =
      fun m ↦ ((sphere d t).card : ℂ)⁻¹ * ∑ x ∈ sphere d t, e (m ⬝ᵥ x) * f x := by
  unfold sphereExtOp
  rfl

@[simp]
theorem sphereExtOp_apply (e : AddChar F ℂ) (d : ℕ) (t : F) (f : (Fin d → F) → ℂ)
    (m : Fin d → F) :
    sphereExtOp e d t f m =
      ((sphere d t).card : ℂ)⁻¹ * ∑ x ∈ sphere d t, e (m ⬝ᵥ x) * f x := by
  unfold sphereExtOp
  rfl

private lemma card_sphere_eq_filter_sum_sq (d : ℕ) (t : F) :
    (sphere d t).card =
      (Finset.univ.filter fun x : Fin d → F ↦ ∑ i, (1 : F) * x i ^ 2 = t).card := by
  congr 1
  ext x
  simp [mem_sphere_iff, quadNormSq_def]

private lemma card_sphere_sub_pow_abs_le (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {t : F} (ht : t ≠ 0) :
    |((sphere d t).card : ℝ) - (Fintype.card F : ℝ) ^ (d - 1)| ≤
      (1 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (d - 1) := by
  set q : ℝ := (Fintype.card F : ℝ)
  have hq3 : 3 ≤ q := three_le_card hF
  have hq0 : 0 < q := by linarith
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · have _hk1 : 1 ≤ k := by omega
    let m : ℕ := k - 1
    have hd_eq : Fintype.card (Fin d) = 2 * m + 2 := by
      rw [Fintype.card_fin]
      omega
    have hcard := TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_two hF hd_eq
      (w := fun _ : Fin d ↦ (1 : F)) (fun _ ↦ one_ne_zero) t
    have hite : (if t = 0 then (Fintype.card F : ℤ) - 1 else -1) = -1 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h ht
    rw [← card_sphere_eq_filter_sum_sq, hite] at hcard
    have hcardR : ((sphere d t).card : ℝ) - q ^ (2 * m + 1) =
        -(quadraticChar F ((-1) ^ (m + 1) * ∏ _ : Fin d, (1 : F)) : ℝ) * q ^ m := by
      have hcard' : (((sphere d t).card : ℤ) : ℝ) =
          (((Fintype.card F : ℤ) ^ (2 * m + 1) +
            quadraticChar F ((-1) ^ (m + 1) * ∏ _ : Fin d, (1 : F)) *
              (Fintype.card F : ℤ) ^ m * (-1) : ℤ) : ℝ) := by
        exact_mod_cast hcard
      push_cast at hcard'
      linarith
    have hdm : d - 1 = 2 * m + 1 := by omega
    rw [hdm, hcardR, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hq0.le m)]
    have hχ := abs_quadraticChar_le_one (F := F) ((-1) ^ (m + 1) * ∏ _ : Fin d, (1 : F))
    have hpow : 3 * q ^ m ≤ q ^ (2 * m + 1) := by
      have hqpow : 3 ≤ q ^ (m + 1) :=
        le_trans hq3 (le_self_pow₀ (by linarith) (Nat.succ_ne_zero m))
      calc 3 * q ^ m ≤ q ^ (m + 1) * q ^ m := by gcongr
        _ = q ^ (2 * m + 1) := by rw [← pow_add]; ring_nf
    calc |(quadraticChar F _ : ℝ)| * q ^ m ≤ 1 * q ^ m := by gcongr
      _ = q ^ m := one_mul _
      _ ≤ (1 / 3 : ℝ) * q ^ (2 * m + 1) := by linarith
  · have _hk1 : 1 ≤ k := by omega
    have hd_eq : Fintype.card (Fin d) = 2 * k + 1 := by
      rw [Fintype.card_fin]
      omega
    have hcard := TauCeti.card_sum_mul_sq_eq_of_card_eq_two_mul_add_one hF hd_eq
      (w := fun _ : Fin d ↦ (1 : F)) (fun _ ↦ one_ne_zero) t
    rw [← card_sphere_eq_filter_sum_sq] at hcard
    have hcardR : ((sphere d t).card : ℝ) - q ^ (2 * k) =
        (quadraticChar F ((-1) ^ k * (∏ _ : Fin d, (1 : F)) * t) : ℝ) * q ^ k := by
      have hcard' : (((sphere d t).card : ℤ) : ℝ) =
          (((Fintype.card F : ℤ) ^ (2 * k) +
            quadraticChar F ((-1) ^ k * (∏ _ : Fin d, (1 : F)) * t) *
              (Fintype.card F : ℤ) ^ k : ℤ) : ℝ) := by
        exact_mod_cast hcard
      push_cast at hcard'
      linarith
    have hdm : d - 1 = 2 * k := by omega
    rw [hdm, hcardR, abs_mul, abs_of_nonneg (pow_nonneg hq0.le k)]
    have hχ := abs_quadraticChar_le_one (F := F) ((-1) ^ k * (∏ _ : Fin d, (1 : F)) * t)
    have hpow : 3 * q ^ k ≤ q ^ (2 * k) := by
      have hqpow : 3 ≤ q ^ k := le_trans hq3 (le_self_pow₀ (by linarith) (by omega))
      calc 3 * q ^ k ≤ q ^ k * q ^ k := by gcongr
        _ = q ^ (2 * k) := by rw [← pow_add]; ring_nf
    calc |(quadraticChar F _ : ℝ)| * q ^ k ≤ 1 * q ^ k := by gcongr
      _ = q ^ k := one_mul _
      _ ≤ (1 / 3 : ℝ) * q ^ (2 * k) := by linarith

/-- Uniform lower bound on the cardinality of a nonzero-radius finite-field sphere in dimension
`d ≥ 2` when `ringChar F ≠ 2`: `(2 / 3) * |F| ^ (d - 1) ≤ |sphere d t|`. -/
theorem card_sphere_lower_bound (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {t : F} (ht : t ≠ 0) :
    (2 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (d - 1) ≤ ((sphere d t).card : ℝ) := by
  have h := (abs_le.mp (card_sphere_sub_pow_abs_le hF hd ht)).1
  linarith

/-- Uniform upper bound on the cardinality of a nonzero-radius finite-field sphere in dimension
`d ≥ 2` when `ringChar F ≠ 2`: `|sphere d t| ≤ (4 / 3) * |F| ^ (d - 1)`. -/
theorem card_sphere_upper_bound (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {t : F} (ht : t ≠ 0) :
    ((sphere d t).card : ℝ) ≤ (4 / 3 : ℝ) * (Fintype.card F : ℝ) ^ (d - 1) := by
  have h := (abs_le.mp (card_sphere_sub_pow_abs_le hF hd ht)).2
  linarith

/-- Every nonzero-radius finite-field sphere in dimension `d ≥ 2` over a field with
`ringChar F ≠ 2` is nonempty. -/
theorem card_sphere_ne_zero (hF : ringChar F ≠ 2) {d : ℕ} (hd : 2 ≤ d)
    {t : F} (ht : t ≠ 0) : (sphere d t).card ≠ 0 := by
  have hq : (0 : ℝ) < (Fintype.card F : ℝ) ^ (d - 1) :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) (d - 1)
  have hlb := card_sphere_lower_bound hF hd ht
  intro h0
  rw [h0, Nat.cast_zero] at hlb
  linarith

end OperatorAndCard

/-! ### Discrete `ℓ^p` norm helpers -/

section DiscreteLp

open MeasureTheory

private lemma sum_rpow_rpow_le_sum_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∑ i ∈ s, f i ^ q) ^ (1 / q) ≤ (∑ i ∈ s, f i ^ p) ^ (1 / p) := by
  rw [one_div q, one_div p]
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  set M : ℝ := (∑ i ∈ s, f i ^ p) ^ p⁻¹
  have hM_nonneg : 0 ≤ M := Real.rpow_nonneg (Finset.sum_nonneg fun i hi ↦
    Real.rpow_nonneg (hf i hi) p) _
  rcases hM_nonneg.eq_or_lt with hM0 | hMpos
  · have hsum0 : ∑ i ∈ s, f i ^ p = 0 := by
      have hMp : M ^ p = ∑ i ∈ s, f i ^ p :=
        Real.rpow_inv_rpow (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) p) hp.ne'
      rw [← hMp, ← hM0, Real.zero_rpow hp.ne']
    have hzero : ∀ i ∈ s, f i = 0 := fun i hi ↦ by
      have hfi : f i ^ p = 0 := le_antisymm
        ((Finset.single_le_sum (fun j hj ↦ Real.rpow_nonneg (hf j hj) p) hi).trans hsum0.le)
        (Real.rpow_nonneg (hf i hi) p)
      exact (Real.rpow_eq_zero (hf i hi) hp.ne').mp hfi
    have hsumq0 : ∑ i ∈ s, f i ^ q = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, Real.zero_rpow hq.ne']
    rw [hsumq0, Real.zero_rpow (inv_ne_zero hq.ne'), ← hM0]
  · have hMp : M ^ p = ∑ i ∈ s, f i ^ p :=
      Real.rpow_inv_rpow (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) p) hp.ne'
    have hle1 : ∀ i ∈ s, f i / M ≤ 1 := fun i hi ↦ by
      have hfp : f i ^ p ≤ M ^ p := by
        rw [hMp]
        exact Finset.single_le_sum (fun j hj ↦ Real.rpow_nonneg (hf j hj) p) hi
      rw [div_le_one hMpos]
      exact (Real.rpow_le_rpow_iff (hf i hi) hM_nonneg hp).mp hfp
    have hsum_div (r : ℝ) : ∑ i ∈ s, (f i / M) ^ r = (∑ i ∈ s, f i ^ r) / M ^ r := by
      calc ∑ i ∈ s, (f i / M) ^ r
          = ∑ i ∈ s, f i ^ r / M ^ r :=
            Finset.sum_congr rfl fun i hi ↦ Real.div_rpow (hf i hi) hM_nonneg r
        _ = (∑ i ∈ s, f i ^ r) / M ^ r := (Finset.sum_div s _ _).symm
    have hdivsum : ∑ i ∈ s, (f i / M) ^ q ≤ 1 := by
      calc ∑ i ∈ s, (f i / M) ^ q
          ≤ ∑ i ∈ s, (f i / M) ^ p :=
            Finset.sum_le_sum fun i hi ↦
              Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (hf i hi) hM_nonneg) (hle1 i hi)
                hp.le hpq
        _ = (∑ i ∈ s, f i ^ p) / M ^ p := hsum_div p
        _ = 1 := by rw [← hMp, div_self (Real.rpow_pos_of_pos hMpos p).ne']
    have hqsum : ∑ i ∈ s, f i ^ q ≤ M ^ q := by
      rw [hsum_div q, div_le_one (Real.rpow_pos_of_pos hMpos q)] at hdivsum
      exact hdivsum
    calc (∑ i ∈ s, f i ^ q) ^ q⁻¹
        ≤ (M ^ q) ^ q⁻¹ :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hf i hi) q) hqsum
            (inv_nonneg.mpr hq.le)
      _ = M := Real.rpow_rpow_inv hM_nonneg hq.ne'

private lemma eLpNorm_count_ofReal_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {p : ℝ} (hp : 0 < p) (f : α → ℂ) :
    eLpNorm f (ENNReal.ofReal p) Measure.count =
      ENNReal.ofReal ((∑ i : α, ‖f i‖ ^ p) ^ (1 / p)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  rw [MeasureTheory.eLpNorm_count_eq_tsum hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le,
    tsum_fintype]
  have hterm (i : α) : ‖f i‖ₑ ^ p = ENNReal.ofReal (‖f i‖ ^ p) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i _ ↦
      Real.rpow_nonneg (norm_nonneg _) p) (one_div_nonneg.mpr hp.le)]

private lemma eLpNorm_count_top_le_of_forall {α : Type*} [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {C : ℝ} {f : α → ℂ} (hf : ∀ i, ‖f i‖ ≤ C) :
    eLpNorm f ⊤ Measure.count ≤ ENNReal.ofReal C := by
  rw [MeasureTheory.eLpNorm_count_top]
  refine iSup_le fun i ↦ ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hf i)

private lemma sum_rpow_add_le_aux {α : Type*} [Fintype α] (m : MeasurableSpace α)
    [DiscreteMeasurableSpace α] {p : ℝ} (hp : 1 ≤ p) (u v : α → ℂ) :
    (∑ i : α, ‖u i + v i‖ ^ p) ^ (1 / p) ≤
      (∑ i : α, ‖u i‖ ^ p) ^ (1 / p) + (∑ i : α, ‖v i‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have h := MeasureTheory.eLpNorm_add_le (μ := (Measure.count : Measure α)) (f := u) (g := v) hp1
  rw [eLpNorm_count_ofReal_eq hp0, eLpNorm_count_ofReal_eq hp0, eLpNorm_count_ofReal_eq hp0,
    ← ENNReal.ofReal_add (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _))).mp h

private lemma sum_rpow_add_le {α : Type*} [Fintype α] {p : ℝ} (hp : 1 ≤ p) (u v : α → ℂ) :
    (∑ i : α, ‖u i + v i‖ ^ p) ^ (1 / p) ≤
      (∑ i : α, ‖u i‖ ^ p) ^ (1 / p) + (∑ i : α, ‖v i‖ ^ p) ^ (1 / p) :=
  sum_rpow_add_le_aux ⊤ hp u v

end DiscreteLp

/-! ### Planar circle-chord intersection bound (`d = 2`) -/

section PlanarChord

private lemma card_circleChord_le_two_of_fst_ne_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0)
    {v : Fin 2 → F} (hv0 : v 0 ≠ 0) :
    ((sphere 2 t).filter (fun m ↦ v - m ∈ sphere 2 t)).card ≤ 2 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by
    simpa [show (4 : F) = 2 * 2 by norm_num] using mul_ne_zero h2 h2
  set C := (sphere 2 t).filter (fun m ↦ v - m ∈ sphere 2 t)
  let N : F := v 0 ^ 2 + v 1 ^ 2
  have hmem_eq {m : Fin 2 → F} (hm : m ∈ C) :
      m 0 ^ 2 + m 1 ^ 2 = t ∧ (v 0 - m 0) ^ 2 + (v 1 - m 1) ^ 2 = t := by
    rcases Finset.mem_filter.mp hm with ⟨hm1, hm2⟩
    rw [mem_sphere_iff, quadNormSq_def, Fin.sum_univ_two] at hm1 hm2
    exact ⟨hm1, hm2⟩
  have hlin {m : Fin 2 → F} (hm : m ∈ C) : 2 * v 0 * m 0 = N - 2 * v 1 * m 1 := by
    rcases hmem_eq hm with ⟨hm1, hm2⟩
    dsimp only [N]
    linear_combination hm1 - hm2
  have hquad {m : Fin 2 → F} (hm : m ∈ C) :
      4 * N * m 1 ^ 2 - 4 * N * v 1 * m 1 + (N ^ 2 - 4 * v 0 ^ 2 * t) = 0 := by
    rcases hmem_eq hm with ⟨hm1, hm2⟩
    dsimp only [N]
    linear_combination 4 * v 0 ^ 2 * hm1 -
      (2 * v 0 * m 0 + v 0 ^ 2 + v 1 ^ 2 - 2 * v 1 * m 1) * (hm1 - hm2)
  by_cases hne : C.Nonempty
  · rcases hne with ⟨a, ha⟩
    by_cases hN : N = 0
    · exfalso
      have hqa := hquad ha
      rw [hN] at hqa
      have hnz : 4 * v 0 ^ 2 * t ≠ 0 := mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 2 hv0)) ht
      exact hnz (by linear_combination -hqa)
    · have hsub : C ⊆ {a, v - a} := by
        intro b hb
        have hfac : (4 * N) * ((b 1 - a 1) * (b 1 - (v 1 - a 1))) = 0 := by
          linear_combination hquad hb - hquad ha
        have hroots : (b 1 - a 1) * (b 1 - (v 1 - a 1)) = 0 :=
          (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero h4 hN)
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases mul_eq_zero.mp hroots with hb1 | hb1
        · left
          have hb1' : b 1 = a 1 := sub_eq_zero.mp hb1
          have hl2 := hlin hb
          rw [hb1'] at hl2
          have hb0_mul : (2 * v 0) * (b 0 - a 0) = 0 := by
            linear_combination hl2 - hlin ha
          have hb0' : b 0 = a 0 :=
            sub_eq_zero.mp ((mul_eq_zero.mp hb0_mul).resolve_left (mul_ne_zero h2 hv0))
          ext i
          fin_cases i
          · exact hb0'
          · exact hb1'
        · right
          have hb1' : b 1 = v 1 - a 1 := sub_eq_zero.mp hb1
          have hl1 := hlin ha
          have hl2 := hlin hb
          rw [hb1'] at hl2
          dsimp only [N] at hl1 hl2
          have hb0_mul : (2 * v 0) * (b 0 - (v 0 - a 0)) = 0 := by
            linear_combination hl1 + hl2
          have hb0' : b 0 = v 0 - a 0 :=
            sub_eq_zero.mp ((mul_eq_zero.mp hb0_mul).resolve_left (mul_ne_zero h2 hv0))
          ext i
          fin_cases i
          · exact hb0'
          · exact hb1'
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le 2

private lemma card_circleChord_le_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) {v : Fin 2 → F} (hv : v ≠ 0) :
    ((sphere 2 t).filter (fun m ↦ v - m ∈ sphere 2 t)).card ≤ 2 := by
  by_cases hv0 : v 0 ≠ 0
  · exact card_circleChord_le_two_of_fst_ne_zero hF ht hv0
  · push Not at hv0
    have hv1 : v 1 ≠ 0 := by
      intro hv1
      apply hv
      ext i
      fin_cases i
      · exact hv0
      · exact hv1
    let σ : (Fin 2 → F) ≃ (Fin 2 → F) := Equiv.piCongrLeft' (fun _ ↦ F) (Equiv.swap 0 1)
    have hnorm (x : Fin 2 → F) : quadNormSq (σ x) = quadNormSq x := by
      simp [σ, quadNormSq_def, Fin.sum_univ_two, add_comm]
    have hcard_eq :
        ((sphere 2 t).filter (fun m ↦ v - m ∈ sphere 2 t)).card =
        ((sphere 2 t).filter (fun m ↦ σ v - m ∈ sphere 2 t)).card := by
      refine Finset.card_equiv σ fun m ↦ ?_
      have hsub : σ v - σ m = σ (v - m) := by ext i; rfl
      simp only [Finset.mem_filter, mem_sphere_iff, hsub, hnorm]
    rw [hcard_eq]
    have hσv0 : (σ v) 0 ≠ 0 := by simpa [σ] using hv1
    exact card_circleChord_le_two_of_fst_ne_zero hF ht hσv0

private lemma sum_circleChord_fiber {F M : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    [AddCommMonoid M] (S : Finset (Fin 2 → F)) (φ : (Fin 2 → F) → (Fin 2 → F) → M) :
    ∑ v : Fin 2 → F, ∑ m ∈ S.filter (fun m ↦ v - m ∈ S), φ m (v - m) =
      ∑ m₁ ∈ S, ∑ m₂ ∈ S, φ m₁ m₂ := by
  have hpart := (Finset.sum_fiberwise_of_maps_to
    (s := S ×ˢ S) (t := (Finset.univ : Finset (Fin 2 → F)))
    (g := fun p : (Fin 2 → F) × (Fin 2 → F) ↦ p.1 + p.2) (fun _ _ ↦ Finset.mem_univ _)
    (f := fun p ↦ φ p.1 p.2)).symm
  rw [Finset.sum_product] at hpart
  rw [hpart]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  refine Finset.sum_nbij' (fun m ↦ (m, v - m)) Prod.fst ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hm1, hm2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm1, hm2⟩, add_sub_cancel m v⟩
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hpv⟩
    rcases Finset.mem_product.mp hpS with ⟨hp1, hp2⟩
    refine Finset.mem_filter.mpr ⟨hp1, ?_⟩
    rwa [← hpv, add_sub_cancel_left]
  · intro _ _; rfl
  · intro ⟨m₁, m₂⟩ hp
    have hpv : m₁ + m₂ = v := (Finset.mem_filter.mp hp).2
    ext <;> simp [← hpv]
  · intro _ _; rfl

end PlanarChord

/-! ### `L² → ℓ^a` sphere extension theorems -/

private lemma star_addChar_eq_neg {F : Type*} [AddCommGroup F] [Finite F]
    (e : AddChar F ℂ) (a : F) : star (e a) = e (-a) := by
  change starRingEnd ℂ (e a) = e (-a)
  exact (AddChar.map_neg_eq_conj e a).symm

section SphereExtensionProofs

open scoped ENNReal NNReal

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma sphereExtOp_neg_eq_sphereExtOp (e : AddChar F ℂ) (d : ℕ) (t : F)
    (f : (Fin d → F) → ℂ) (m : Fin d → F) :
    ((sphere d t).card : ℂ)⁻¹ * ∑ x ∈ sphere d t, e (-(m ⬝ᵥ x)) * f x =
      sphereExtOp e d t (fun x ↦ f (-x)) m := by
  rw [sphereExtOp_apply]
  congr 1
  refine Finset.sum_equiv (Equiv.neg (Fin d → F)) (fun x ↦ by simp) fun x _ ↦ ?_
  simp [dotProduct_neg]

private lemma sphereExtension_two_to_rpow_endpoint (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {d : ℕ} (hd : 2 ≤ d) {t : F} (ht : t ≠ 0)
    (f : (Fin d → F) → ℂ) :
    let a₀ : ℝ := (2 * (d : ℝ) + 2) / ((d : ℝ) - 1)
    (∑ m : Fin d → F, ‖sphereExtOp e d t f m‖ ^ a₀) ^ (1 / a₀) ≤
      2 * ((((sphere d t).card : ℝ)⁻¹ * ∑ x ∈ sphere d t, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  intro a₀
  set S : Finset (Fin d → F) := sphere d t
  set q : ℝ := (Fintype.card F : ℝ)
  have hq3 : 3 ≤ q := three_le_card hF
  have hq0 : 0 < q := by linarith
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS_ne : S.card ≠ 0 := card_sphere_ne_zero hF hd ht
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS_ne)
  have hS_C : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne
  have hS_lb : (2 / 3 : ℝ) * q ^ (d - 1) ≤ (S.card : ℝ) := card_sphere_lower_bound hF hd ht
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have ha₀_gt_two : 2 < a₀ := by
    dsimp only [a₀]
    rw [lt_div_iff₀ hd_sub_pos]
    linarith
  have ha₀_gt_one : 1 < a₀ := by linarith
  have ha₀_pos : 0 < a₀ := by linarith
  set b₀ : ℝ := a₀ / (a₀ - 1)
  have hab : a₀.HolderConjugate b₀ := Real.HolderConjugate.conjExponent ha₀_gt_one
  have hba : b₀.HolderConjugate a₀ := hab.symm
  have hb₀_pos : 0 < b₀ := hba.pos
  have hb₀_lt_a₀ : b₀ ≤ a₀ := by
    have hb_lt_two : b₀ < 2 := by
      have hinv : 1 / 2 < 1 / b₀ := by
        have hsum := hab.inv_add_inv_eq_one
        have ha_inv : a₀⁻¹ < (2 : ℝ)⁻¹ := by
          simpa [one_div] using one_div_lt_one_div_of_lt (by norm_num) ha₀_gt_two
        have hb_inv : (2 : ℝ)⁻¹ < b₀⁻¹ := by linarith
        simpa [one_div] using hb_inv
      exact (one_div_lt_one_div (by norm_num) hb₀_pos).mp hinv
    linarith
  let K : (Fin d → F) → ℂ := fun u ↦ ((S.card : ℂ)⁻¹ * ∑ x ∈ S, e (u ⬝ᵥ x))
  let K₁ : (Fin d → F) → ℂ := fun u ↦ if u = 0 then 0 else K u
  let A₁ : ((Fin d → F) → ℂ) → (Fin d → F) → ℂ := fun g m ↦ ∑ n : Fin d → F, K₁ (m - n) * g n
  let M₀r : ℝ := 3 * q ^ (-(((d : ℝ) - 1) / 2))
  let M₁r : ℝ := (3 / 2 : ℝ) * q
  have hM₀r_nonneg : 0 ≤ M₀r := by positivity
  have hM₁r_nonneg : 0 ≤ M₁r := by positivity
  have hK₁_bound (u : Fin d → F) : ‖K₁ u‖ ≤ M₀r := by
    by_cases hu : u = 0
    · simp only [K₁, hu, ↓reduceIte, norm_zero]
      exact hM₀r_nonneg
    · simp only [K₁, hu, ↓reduceIte, K]
      have hK_eq : ((S.card : ℂ)⁻¹ * ∑ x ∈ S, e (u ⬝ᵥ x)) =
          ((Fintype.card F : ℂ) ^ d / (S.card : ℂ)) *
            vecFourier e (sphereIndicator d t) (-u) := by
        rw [vecFourier_def]
        have hsum : ∑ x : Fin d → F, sphereIndicator d t x * e (-(x ⬝ᵥ (-u))) =
            ∑ x ∈ S, e (u ⬝ᵥ x) := by
          simp only [sphereIndicator_eq_ite, ite_mul, one_mul, zero_mul, ← mem_sphere_iff,
            Finset.sum_ite_mem, Finset.univ_inter]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [dotProduct_neg, neg_neg, dotProduct_comm]
        rw [hsum]
        have hqdC : (Fintype.card F : ℂ) ^ d ≠ 0 := pow_ne_zero d hqC
        field_simp [hqdC, hS_C]
      rw [hK_eq, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
      have hdecay := FiniteFieldIncidence.norm_vecFourier_sphereIndicator_le hF hd he ht
        (neg_ne_zero.mpr hu)
      have hratio : q ^ d / (S.card : ℝ) ≤ (3 / 2 : ℝ) * q := by
        rw [div_le_iff₀ hS_pos]
        have hpow : q ^ d = q * q ^ (d - 1) := by
          have hd1 : 1 ≤ d := by omega
          conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
        nlinarith [hS_lb]
      calc q ^ d / (S.card : ℝ) * ‖vecFourier e (sphereIndicator d t) (-u)‖
          ≤ ((3 / 2 : ℝ) * q) * (2 * q ^ (((d : ℝ) - 1) / 2) / q ^ d) := by
            exact mul_le_mul hratio hdecay (norm_nonneg _) (by positivity)
        _ = 3 * (q * q ^ (((d : ℝ) - 1) / 2) / q ^ d) := by ring
        _ = 3 * q ^ (-(((d : ℝ) - 1) / 2)) := by
            have hpowR : q ^ (d : ℝ) = q * q ^ ((d : ℝ) - 1) := by
              rw [← Real.rpow_one_add' hq0.le (by linarith)]
              congr 1; ring
            have hqhalf : q ^ ((d : ℝ) - 1) =
                q ^ (((d : ℝ) - 1) / 2) * q ^ (((d : ℝ) - 1) / 2) := by
              rw [← Real.rpow_add hq0]
              congr 1; ring
            rw [← Real.rpow_natCast q d, hpowR, hqhalf, Real.rpow_neg hq0.le]
            have h1 : q ^ (((d : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
            field_simp [hq0.ne', h1]
  have hA₁_linfty (g : (Fin d → F) → ℂ) (m : Fin d → F) :
      ‖A₁ g m‖ ≤ M₀r * ∑ n : Fin d → F, ‖g n‖ := by
    calc ‖A₁ g m‖
        ≤ ∑ n : Fin d → F, ‖K₁ (m - n) * g n‖ := norm_sum_le _ _
      _ = ∑ n : Fin d → F, ‖K₁ (m - n)‖ * ‖g n‖ := by simp_rw [norm_mul]
      _ ≤ ∑ n : Fin d → F, M₀r * ‖g n‖ :=
          Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right (hK₁_bound (m - n)) (norm_nonneg _)
      _ = M₀r * ∑ n : Fin d → F, ‖g n‖ := (Finset.mul_sum _ _ _).symm
  have hA₁_four (g : (Fin d → F) → ℂ) (ξ : Fin d → F) :
      vecFourier e (A₁ g) ξ =
        ((Fintype.card F : ℂ) ^ d / (S.card : ℂ) * (if ξ ∈ S then 1 else 0) - 1) *
          vecFourier e g ξ := by
    have hK0 : K 0 = 1 := by
      simp only [K, zero_dotProduct, e.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hS_C
    have hK₁_sub (u : Fin d → F) : K₁ u = K u - if u = 0 then 1 else 0 := by
      by_cases hu : u = 0
      · simp [K₁, hu, hK0]
      · simp [K₁, hu]
    have hswap : ∑ m : Fin d → F, A₁ g m * e (-(m ⬝ᵥ ξ)) =
        (∑ u : Fin d → F, K₁ u * e (-(u ⬝ᵥ ξ))) * ∑ n : Fin d → F, g n * e (-(n ⬝ᵥ ξ)) := by
      calc ∑ m : Fin d → F, A₁ g m * e (-(m ⬝ᵥ ξ))
          = ∑ m : Fin d → F, ∑ n : Fin d → F, K₁ (m - n) * g n * e (-(m ⬝ᵥ ξ)) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            dsimp only [A₁]
            rw [Finset.sum_mul]
        _ = ∑ n : Fin d → F, ∑ m : Fin d → F, K₁ (m - n) * g n * e (-(m ⬝ᵥ ξ)) :=
            Finset.sum_comm
        _ = ∑ n : Fin d → F, (∑ u : Fin d → F, K₁ u * e (-(u ⬝ᵥ ξ))) * (g n * e (-(n ⬝ᵥ ξ))) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.sum_mul]
            refine Fintype.sum_equiv (Equiv.subRight n) _ _ fun m ↦ ?_
            simp only [Equiv.subRight_apply]
            have hexp : e (-(m ⬝ᵥ ξ)) = e (-((m - n) ⬝ᵥ ξ)) * e (-(n ⬝ᵥ ξ)) := by
              rw [← e.map_add_eq_mul, sub_dotProduct]
              congr 1; ring
            rw [hexp]
            ring
        _ = (∑ u : Fin d → F, K₁ u * e (-(u ⬝ᵥ ξ))) * ∑ n : Fin d → F, g n * e (-(n ⬝ᵥ ξ)) :=
            (Finset.mul_sum ..).symm
    have hK₁_hat : ∑ u : Fin d → F, K₁ u * e (-(u ⬝ᵥ ξ)) =
        (Fintype.card F : ℂ) ^ d / (S.card : ℂ) * (if ξ ∈ S then 1 else 0) - 1 := by
      simp_rw [hK₁_sub, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ u : Fin d → F, (if u = 0 then (1 : ℂ) else 0) * e (-(u ⬝ᵥ ξ)) = 1 := by
        simp
      have h2 : ∑ u : Fin d → F, K u * e (-(u ⬝ᵥ ξ)) =
          (Fintype.card F : ℂ) ^ d / (S.card : ℂ) * (if ξ ∈ S then 1 else 0) := by
        simp only [K, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hinner (x : Fin d → F) :
            ∑ u : Fin d → F, e (u ⬝ᵥ x) * e (-(u ⬝ᵥ ξ)) =
              if x = ξ then (Fintype.card F : ℂ) ^ d else 0 := by
          have heq : ∑ u : Fin d → F, e (u ⬝ᵥ x) * e (-(u ⬝ᵥ ξ)) =
              ∑ u : Fin d → F, e (u ⬝ᵥ (x - ξ)) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← e.map_add_eq_mul, dotProduct_sub]
            congr 1; ring
          rw [heq, sum_addChar_dotProduct_eq_ite he (x - ξ)]
          simp only [sub_eq_zero]
        simp_rw [hinner]
        have hsum_ite : ∑ x ∈ S, (if x = ξ then (Fintype.card F : ℂ) ^ d else 0) =
            (Fintype.card F : ℂ) ^ d * (if ξ ∈ S then 1 else 0) := by
          by_cases hξ : ξ ∈ S <;> simp [hξ]
        rw [hsum_ite]
        ring
      rw [h2, h1]
    rw [vecFourier_def, vecFourier_def, hswap, hK₁_hat]
    ring
  have hmult_le (ξ : Fin d → F) :
      ‖(Fintype.card F : ℂ) ^ d / (S.card : ℂ) * (if ξ ∈ S then 1 else 0) - 1‖ ≤ M₁r := by
    by_cases hξ : ξ ∈ S
    · simp only [hξ, ↓reduceIte, mul_one]
      have hle : ((S.card : ℝ) ≤ q ^ d) := by
        calc (S.card : ℝ) ≤ (Fintype.card (Fin d → F) : ℝ) := by
              exact_mod_cast Finset.card_le_univ S
          _ = q ^ d := by simp [q]
      have hge1 : 1 ≤ q ^ d / (S.card : ℝ) := (one_le_div hS_pos).mpr hle
      have hreal : ((Fintype.card F : ℂ) ^ d / (S.card : ℂ) - 1 : ℂ) =
          ((q ^ d / (S.card : ℝ) - 1 : ℝ) : ℂ) := by
        push_cast [q]; rfl
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hge1)]
      have hratio : q ^ d / (S.card : ℝ) ≤ M₁r := by
        rw [div_le_iff₀ hS_pos]
        have hpow : q ^ d = q * q ^ (d - 1) := by
          have hd1 : 1 ≤ d := by omega
          conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
        dsimp only [M₁r]
        nlinarith [hS_lb]
      linarith
    · simp only [hξ, ↓reduceIte, mul_zero, zero_sub, norm_neg, norm_one]
      dsimp only [M₁r]; linarith
  have hA₁_l2 (g : (Fin d → F) → ℂ) :
      (∑ m : Fin d → F, ‖A₁ g m‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        M₁r * (∑ n : Fin d → F, ‖g n‖ ^ 2) ^ (1 / 2 : ℝ) := by
    have hqd_pos : (0 : ℝ) < q ^ d := pow_pos hq0 d
    have hsq : ∑ m : Fin d → F, ‖A₁ g m‖ ^ 2 ≤ M₁r ^ 2 * ∑ n : Fin d → F, ‖g n‖ ^ 2 := by
      have hp1 := sum_norm_vecFourier_sq he (A₁ g)
      have hp2 := sum_norm_vecFourier_sq he g
      have hfour_le : ∑ ξ : Fin d → F, ‖vecFourier e (A₁ g) ξ‖ ^ 2 ≤
          M₁r ^ 2 * ∑ ξ : Fin d → F, ‖vecFourier e g ξ‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun ξ _ ↦ ?_
        rw [hA₁_four g ξ, norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hmult_le ξ) 2) (sq_nonneg _)
      rw [hp1, hp2] at hfour_le
      have hinv : (q ^ d)⁻¹ * ∑ m : Fin d → F, ‖A₁ g m‖ ^ 2 ≤
          (q ^ d)⁻¹ * (M₁r ^ 2 * ∑ n : Fin d → F, ‖g n‖ ^ 2) := by
        linarith
      exact (mul_le_mul_iff_right₀ (inv_pos.mpr hqd_pos)).mp hinv
    calc (∑ m : Fin d → F, ‖A₁ g m‖ ^ 2) ^ (1 / 2 : ℝ)
        ≤ (M₁r ^ 2 * ∑ n : Fin d → F, ‖g n‖ ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq (by norm_num)
      _ = (M₁r ^ 2) ^ (1 / 2 : ℝ) * (∑ n : Fin d → F, ‖g n‖ ^ 2) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = M₁r * (∑ n : Fin d → F, ‖g n‖ ^ 2) ^ (1 / 2 : ℝ) := by
          congr 1
          rw [← Real.rpow_natCast M₁r 2, ← Real.rpow_mul hM₁r_nonneg]
          norm_num
  have hA₁_lp (g : (Fin d → F) → ℂ) :
      (∑ m : Fin d → F, ‖A₁ g m‖ ^ a₀) ^ (1 / a₀) ≤
        3 * (∑ n : Fin d → F, ‖g n‖ ^ b₀) ^ (1 / b₀) := by
    let : MeasurableSpace (Fin d → F) := ⊤
    have : DiscreteMeasurableSpace (Fin d → F) := ⟨fun _ ↦ trivial⟩
    have : MeasurableSingletonClass (Fin d → F) := ⟨fun _ ↦ trivial⟩
    let T₁ : MeasureTheory.SimpleFunc (Fin d → F) ℂ →ₗ[ℂ]
        ((Fin d → F) →ₘ[MeasureTheory.Measure.count] ℂ) :=
      { toFun := fun s ↦ MeasureTheory.AEEqFun.mk (A₁ s)
          (Measurable.of_discrete.aestronglyMeasurable)
        map_add' := fun s₁ s₂ ↦ by
          rw [MeasureTheory.AEEqFun.mk_add_mk, MeasureTheory.AEEqFun.mk_eq_mk]
          exact Filter.Eventually.of_forall fun x ↦ by
            simp only [A₁, FunLike.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c s ↦ by
          rw [MeasureTheory.AEEqFun.smul_mk, MeasureTheory.AEEqFun.mk_eq_mk]
          exact Filter.Eventually.of_forall fun x ↦ by
            simp only [A₁, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
              RingHom.id_apply]
            exact Finset.sum_congr rfl fun n _ ↦ by ring }
    have hT₁_coe (s : MeasureTheory.SimpleFunc (Fin d → F) ℂ) (qexp : ℝ≥0∞) :
        MeasureTheory.eLpNorm (T₁ s) qexp MeasureTheory.Measure.count =
          MeasureTheory.eLpNorm (A₁ s) qexp MeasureTheory.Measure.count :=
      MeasureTheory.eLpNorm_congr_ae
        (MeasureTheory.AEEqFun.coeFn_mk (A₁ s) Measurable.of_discrete.aestronglyMeasurable)
    set θ : ℝ := ((d : ℝ) - 1) / ((d : ℝ) + 1)
    have hθ_pos : 0 < θ := div_pos hd_sub_pos (by linarith)
    have hθ_lt_one : θ < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ_pos, hθ_lt_one⟩
    have hp_inv : (ENNReal.ofReal b₀)⁻¹ =
        ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
      have hb_inv : b₀⁻¹ = (1 - θ) * 1 + θ * (1 / 2 : ℝ) := by
        have h1 : b₀⁻¹ = 1 - a₀⁻¹ := by linarith [hab.inv_add_inv_eq_one]
        have ha_inv : a₀⁻¹ = θ / 2 := by
          dsimp only [a₀, θ]
          field_simp
        linarith
      rw [← ENNReal.ofReal_inv_of_pos hb₀_pos, hb_inv,
        ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ_lt_one.le) zero_le_one)
          (mul_nonneg hθ_pos.le (by norm_num)),
        ENNReal.ofReal_mul (sub_nonneg.mpr hθ_lt_one.le),
        ENNReal.ofReal_mul hθ_pos.le, ENNReal.ofReal_one, inv_one]
      have h2 : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [h2]
    have hq_inv : (ENNReal.ofReal a₀)⁻¹ =
        ENNReal.ofReal (1 - θ) * (⊤ : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (2 : ℝ≥0∞)⁻¹ := by
      have ha_inv : a₀⁻¹ = θ * (1 / 2 : ℝ) := by
        dsimp only [a₀, θ]
        field_simp
      rw [← ENNReal.ofReal_inv_of_pos ha₀_pos, ha_inv, ENNReal.inv_top, mul_zero, zero_add,
        ENNReal.ofReal_mul hθ_pos.le]
      have h2 : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [h2]
    let M₀ : ℝ≥0 := ⟨M₀r, hM₀r_nonneg⟩
    let M₁ : ℝ≥0 := ⟨M₁r, hM₁r_nonneg⟩
    have h0 (s : MeasureTheory.SimpleFunc (Fin d → F) ℂ) :
        MeasureTheory.eLpNorm (T₁ s) ⊤ MeasureTheory.Measure.count ≤
          (M₀ : ℝ≥0∞) * MeasureTheory.eLpNorm s 1 MeasureTheory.Measure.count := by
      rw [hT₁_coe]
      refine (eLpNorm_count_top_le_of_forall (hA₁_linfty s)).trans_eq ?_
      have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
      rw [h1, eLpNorm_count_ofReal_eq one_pos]
      simp only [Real.rpow_one, one_div, inv_one]
      have hM₀_coe : (M₀ : ℝ≥0∞) = ENNReal.ofReal M₀r := (ENNReal.ofReal_coe_nnreal).symm
      rw [hM₀_coe, ← ENNReal.ofReal_mul hM₀r_nonneg]
    have h1 (s : MeasureTheory.SimpleFunc (Fin d → F) ℂ) :
        MeasureTheory.eLpNorm (T₁ s) 2 MeasureTheory.Measure.count ≤
          (M₁ : ℝ≥0∞) * MeasureTheory.eLpNorm s 2 MeasureTheory.Measure.count := by
      rw [hT₁_coe]
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      rw [h2, eLpNorm_count_ofReal_eq (by norm_num), eLpNorm_count_ofReal_eq (by norm_num)]
      have hpow2 (x : ℝ) : x ^ (2 : ℝ) = x ^ (2 : ℕ) := Real.rpow_two x
      have hl2s := hA₁_l2 s
      simp_rw [hpow2]
      have hM₁_coe : (M₁ : ℝ≥0∞) = ENNReal.ofReal M₁r := (ENNReal.ofReal_coe_nnreal).symm
      rw [hM₁_coe, ← ENNReal.ofReal_mul hM₁r_nonneg]
      exact ENNReal.ofReal_le_ofReal (by simpa only [← hpow2, one_div] using hl2s)
    have hinterp := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := T₁)
      (μ := MeasureTheory.Measure.count) (ν := MeasureTheory.Measure.count)
      le_top one_le_two hθ hp_inv hq_inv ENNReal.ofReal_ne_top h0 h1
      (MeasureTheory.SimpleFunc.ofFinite g)
    rw [hT₁_coe, eLpNorm_count_ofReal_eq ha₀_pos, eLpNorm_count_ofReal_eq hb₀_pos] at hinterp
    have hM_le : (M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) ≤ ⟨3, by norm_num⟩ := by
      change M₀r ^ (1 - θ) * M₁r ^ θ ≤ 3
      dsimp only [M₀r, M₁r]
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq0.le _),
        Real.mul_rpow (by norm_num) hq0.le, ← Real.rpow_mul hq0.le]
      have hq_exp : -(((d : ℝ) - 1) / 2) * (1 - θ) + θ = 0 := by
        dsimp only [θ]
        field_simp
        ring
      have hq_cancel : q ^ (-(((d : ℝ) - 1) / 2) * (1 - θ)) * q ^ θ = 1 := by
        rw [← Real.rpow_add hq0, hq_exp, Real.rpow_zero]
      calc (3 : ℝ) ^ (1 - θ) * q ^ (-(((d : ℝ) - 1) / 2) * (1 - θ)) * ((3 / 2) ^ θ * q ^ θ)
          = (3 : ℝ) ^ (1 - θ) * (3 / 2 : ℝ) ^ θ *
              (q ^ (-(((d : ℝ) - 1) / 2) * (1 - θ)) * q ^ θ) := by ring
        _ = (3 : ℝ) ^ (1 - θ) * (3 / 2 : ℝ) ^ θ := by rw [hq_cancel, mul_one]
        _ ≤ (3 : ℝ) ^ (1 - θ) * (3 : ℝ) ^ θ := by
            gcongr
            norm_num
        _ = 3 := by rw [← Real.rpow_add (by norm_num), sub_add_cancel, Real.rpow_one]
    have hcoe_le : (↑(M₀ ^ (1 - θ) * M₁ ^ θ) : ℝ≥0∞) ≤ ENNReal.ofReal 3 := by
      exact_mod_cast hM_le
    have hrhs_le : (↑(M₀ ^ (1 - θ) * M₁ ^ θ) : ℝ≥0∞) *
          ENNReal.ofReal ((∑ i : Fin d → F, ‖g i‖ ^ b₀) ^ (1 / b₀)) ≤
        ENNReal.ofReal (3 * (∑ i : Fin d → F, ‖g i‖ ^ b₀) ^ (1 / b₀)) := by
      rw [ENNReal.ofReal_mul (by norm_num)]
      gcongr
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hinterp.trans hrhs_le)
  let Kg : ((Fin d → F) → ℂ) → (Fin d → F) → ℂ := fun g m ↦ ∑ n : Fin d → F, K (m - n) * g n
  have hKg_split (g : (Fin d → F) → ℂ) (m : Fin d → F) :
      Kg g m = g m + A₁ g m := by
    have hK0 : K 0 = 1 := by
      simp only [K, zero_dotProduct, e.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hS_C
    have hK_split (u : Fin d → F) : K u = (if u = 0 then 1 else 0) + K₁ u := by
      by_cases hu : u = 0 <;> simp [K₁, hu, hK0]
    simp only [Kg, A₁]
    calc ∑ n : Fin d → F, K (m - n) * g n
        = ∑ n : Fin d → F, ((if m - n = 0 then 1 else 0) * g n + K₁ (m - n) * g n) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [hK_split (m - n), add_mul]
      _ = (∑ n : Fin d → F, (if m - n = 0 then (1 : ℂ) else 0) * g n) +
            ∑ n : Fin d → F, K₁ (m - n) * g n := Finset.sum_add_distrib
      _ = g m + A₁ g m := by
          congr 1
          simp [sub_eq_zero]
  have hKg_lp (g : (Fin d → F) → ℂ) :
      (∑ m : Fin d → F, ‖Kg g m‖ ^ a₀) ^ (1 / a₀) ≤
        4 * (∑ n : Fin d → F, ‖g n‖ ^ b₀) ^ (1 / b₀) := by
    have hfun : Kg g = g + A₁ g := funext (hKg_split g)
    have htri := sum_rpow_add_le ha₀_gt_one.le g (A₁ g)
    have hnest := sum_rpow_rpow_le_sum_rpow (Finset.univ : Finset (Fin d → F))
      (fun n _ ↦ norm_nonneg (g n)) hb₀_pos hb₀_lt_a₀
    rw [hfun]
    simp only [Pi.add_apply]
    linarith [htri, hnest, hA₁_lp g]
  have hTTstar (g : (Fin d → F) → ℂ) :
      ((S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ^ 2) ^ (1 / 2 : ℝ) ≤
        2 * (∑ m : Fin d → F, ‖g m‖ ^ b₀) ^ (1 / b₀) := by
    have hid : ((S.card : ℂ)⁻¹ * ∑ x ∈ S,
          (‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ^ 2 : ℂ)) =
        ∑ n : Fin d → F, star (g n) * Kg g n := by
      have hterm (x : Fin d → F) : (‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ^ 2 : ℂ) =
          (∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m) *
            (∑ n : Fin d → F, star (g n) * e (n ⬝ᵥ x)) := by
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
          starRingEnd_apply]
        congr 1
        simp only [star_sum, star_mul, star_addChar_eq_neg, neg_neg, mul_comm]
      simp_rw [hterm]
      calc ((S.card : ℂ)⁻¹ * ∑ x ∈ S,
              (∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m) *
                (∑ n : Fin d → F, star (g n) * e (n ⬝ᵥ x)))
          = ((S.card : ℂ)⁻¹ * ∑ x ∈ S, ∑ m : Fin d → F, ∑ n : Fin d → F,
              star (g n) * (e ((n - m) ⬝ᵥ x) * g m)) := by
            congr 1
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            have hexp : e (-(m ⬝ᵥ x)) * e (n ⬝ᵥ x) = e ((n - m) ⬝ᵥ x) := by
              rw [← e.map_add_eq_mul, sub_dotProduct]
              congr 1; ring
            calc e (-(m ⬝ᵥ x)) * g m * (star (g n) * e (n ⬝ᵥ x))
                = star (g n) * ((e (-(m ⬝ᵥ x)) * e (n ⬝ᵥ x)) * g m) := by ring
              _ = star (g n) * (e ((n - m) ⬝ᵥ x) * g m) := by rw [hexp]
        _ = ∑ n : Fin d → F, star (g n) * Kg g n := by
            have hswap1 : ∑ x ∈ S, ∑ m : Fin d → F, ∑ n : Fin d → F,
                star (g n) * (e ((n - m) ⬝ᵥ x) * g m) =
                ∑ n : Fin d → F, ∑ x ∈ S, ∑ m : Fin d → F,
                  star (g n) * (e ((n - m) ⬝ᵥ x) * g m) := by
              conv_lhs =>
                arg 2; ext x
                rw [Finset.sum_comm]
              exact Finset.sum_comm
            rw [hswap1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            have hinner1 : ∑ x ∈ S, ∑ m : Fin d → F, star (g n) * (e ((n - m) ⬝ᵥ x) * g m) =
                star (g n) * ∑ m : Fin d → F, (∑ x ∈ S, e ((n - m) ⬝ᵥ x)) * g m := by
              simp_rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul S _ (g m)).symm
            rw [hinner1, mul_left_comm]
            congr 1
            dsimp only [Kg, K]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hnorm_lhs : ‖((S.card : ℂ)⁻¹ * ∑ x ∈ S,
          (‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ^ 2 : ℂ))‖ =
        (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ^ 2 := by
      have hreal : ((S.card : ℂ)⁻¹ * ∑ x ∈ S,
            (‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ^ 2 : ℂ)) =
          (((S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hreal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hsq : (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ^ 2 ≤
        4 * ((∑ m : Fin d → F, ‖g m‖ ^ b₀) ^ (1 / b₀)) ^ 2 := by
      calc (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ^ 2
          = ‖∑ n : Fin d → F, star (g n) * Kg g n‖ := by rw [← hnorm_lhs, hid]
        _ ≤ ∑ n : Fin d → F, ‖star (g n) * Kg g n‖ := norm_sum_le _ _
        _ = ∑ n : Fin d → F, ‖g n‖ * ‖Kg g n‖ := by
            refine Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, norm_star]
        _ ≤ (∑ n : Fin d → F, ‖g n‖ ^ b₀) ^ (1 / b₀) *
              (∑ n : Fin d → F, ‖Kg g n‖ ^ a₀) ^ (1 / a₀) :=
            Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hba
              (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
        _ ≤ (∑ n : Fin d → F, ‖g n‖ ^ b₀) ^ (1 / b₀) *
              (4 * (∑ n : Fin d → F, ‖g n‖ ^ b₀) ^ (1 / b₀)) :=
            mul_le_mul_of_nonneg_left (hKg_lp g) (by positivity)
        _ = 4 * ((∑ n : Fin d → F, ‖g n‖ ^ b₀) ^ (1 / b₀)) ^ 2 := by ring
    calc ((S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ^ 2) ^ (1 / 2 : ℝ)
        ≤ (4 * ((∑ m : Fin d → F, ‖g m‖ ^ b₀) ^ (1 / b₀)) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hsq (by norm_num)
      _ = (4 : ℝ) ^ (1 / 2 : ℝ) *
            (((∑ m : Fin d → F, ‖g m‖ ^ b₀) ^ (1 / b₀)) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) (sq_nonneg _)
      _ = 2 * (∑ m : Fin d → F, ‖g m‖ ^ b₀) ^ (1 / b₀) := by
          have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
              ← Real.rpow_mul (by norm_num)]
            norm_num
          have h2 : (((∑ m : Fin d → F, ‖g m‖ ^ b₀) ^ (1 / b₀)) ^ 2) ^ (1 / 2 : ℝ) =
              (∑ m : Fin d → F, ‖g m‖ ^ b₀) ^ (1 / b₀) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
            norm_num
          rw [h4, h2]
  have hpair (g : (Fin d → F) → ℂ) :
      ‖∑ m : Fin d → F, sphereExtOp e d t f m * star (g m)‖ ≤
        2 * (((S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ)) *
          (∑ m : Fin d → F, ‖g m‖ ^ b₀) ^ (1 / b₀) := by
    have hswap : ∑ m : Fin d → F, sphereExtOp e d t f m * star (g m) =
        (S.card : ℂ)⁻¹ * ∑ x ∈ S,
          f x * star (∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m) := by
      calc ∑ m : Fin d → F, sphereExtOp e d t f m * star (g m)
          = ∑ m : Fin d → F, ∑ x ∈ S,
              (S.card : ℂ)⁻¹ * (e (m ⬝ᵥ x) * f x * star (g m)) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [sphereExtOp_apply, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = ∑ x ∈ S, ∑ m : Fin d → F,
              (S.card : ℂ)⁻¹ * (e (m ⬝ᵥ x) * f x * star (g m)) := Finset.sum_comm
        _ = (S.card : ℂ)⁻¹ * ∑ x ∈ S,
              f x * star (∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp only [star_sum, star_mul, star_addChar_eq_neg, neg_neg, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hcs : ∑ x ∈ S, ‖f x‖ * ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ≤
        (∑ x ∈ S, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ) *
          (∑ x ∈ S, ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ^ 2) ^ (1 / 2 : ℝ) := by
      have hsqcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun x ↦ ‖f x‖)
        (fun x ↦ ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖)
      have hnonneg : 0 ≤ ∑ x ∈ S, ‖f x‖ * ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      calc ∑ x ∈ S, ‖f x‖ * ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖
          = ((∑ x ∈ S, ‖f x‖ * ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖) ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]
            norm_num
        _ ≤ ((∑ x ∈ S, ‖f x‖ ^ 2) *
              ∑ x ∈ S, ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (sq_nonneg _) hsqcs (by norm_num)
        _ = (∑ x ∈ S, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ) *
              (∑ x ∈ S, ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ^ 2) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    calc ‖∑ m : Fin d → F, sphereExtOp e d t f m * star (g m)‖
        = ‖(S.card : ℂ)⁻¹ * ∑ x ∈ S,
            f x * star (∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m)‖ := by rw [hswap]
      _ = (S.card : ℝ)⁻¹ * ‖∑ x ∈ S,
            f x * star (∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m)‖ := by
            rw [norm_mul, norm_inv, Complex.norm_natCast]
      _ ≤ (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖f x * star (∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖f x‖ * ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ := by
            congr 1
            refine Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, norm_star]
      _ ≤ (S.card : ℝ)⁻¹ * ((∑ x ∈ S, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ) *
              (∑ x ∈ S, ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ^ 2) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = ((S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ) *
            ((S.card : ℝ)⁻¹ *
              ∑ x ∈ S, ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ^ 2) ^ (1 / 2 : ℝ) := by
            rw [Real.mul_rpow (inv_nonneg.mpr hS_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              Real.mul_rpow (inv_nonneg.mpr hS_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            have hinv : ((S.card : ℝ)⁻¹) ^ (1 / 2 : ℝ) * ((S.card : ℝ)⁻¹) ^ (1 / 2 : ℝ) =
                (S.card : ℝ)⁻¹ := by
              rw [← Real.rpow_add (inv_pos.mpr hS_pos)]
              norm_num
            calc (S.card : ℝ)⁻¹ * (_ * _)
                = (((S.card : ℝ)⁻¹) ^ (1 / 2 : ℝ) * ((S.card : ℝ)⁻¹) ^ (1 / 2 : ℝ)) *
                    ((∑ x ∈ S, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ) *
                      (∑ x ∈ S, ‖∑ m : Fin d → F, e (-(m ⬝ᵥ x)) * g m‖ ^ 2) ^ (1 / 2 : ℝ)) := by
                    rw [hinv]
              _ = _ := by ring
      _ ≤ ((S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ) *
            (2 * (∑ m : Fin d → F, ‖g m‖ ^ b₀) ^ (1 / b₀)) :=
            mul_le_mul_of_nonneg_left (hTTstar g) (by positivity)
      _ = 2 * (((S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ)) *
            (∑ m : Fin d → F, ‖g m‖ ^ b₀) ^ (1 / b₀) := by ring
  let g : (Fin d → F) → ℂ := fun m ↦
    ((‖sphereExtOp e d t f m‖ ^ (a₀ - 2) : ℝ) : ℂ) * sphereExtOp e d t f m
  have hg_pair : ∑ m : Fin d → F, sphereExtOp e d t f m * star (g m) =
      ((∑ m : Fin d → F, ‖sphereExtOp e d t f m‖ ^ a₀ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    set z : ℂ := sphereExtOp e d t f m
    change z * star (((‖z‖ ^ (a₀ - 2) : ℝ) : ℂ) * z) = ((‖z‖ ^ a₀ : ℝ) : ℂ)
    rcases eq_or_ne z 0 with hz0 | hz0
    · have ha₀0 : a₀ ≠ 0 := ha₀_pos.ne'
      simp [hz0, Real.zero_rpow ha₀0]
    · have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hzz : z * star z = ((‖z‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
        change z * starRingEnd ℂ z = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Real.rpow_two]
      have hmul : z * star (((‖z‖ ^ (a₀ - 2) : ℝ) : ℂ) * z) =
          ((‖z‖ ^ (a₀ - 2) * ‖z‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
        calc z * star (((‖z‖ ^ (a₀ - 2) : ℝ) : ℂ) * z)
            = (z * star z) * star ((‖z‖ ^ (a₀ - 2) : ℝ) : ℂ) := by rw [star_mul]; ring
          _ = ((‖z‖ ^ (2 : ℝ) : ℝ) : ℂ) * ((‖z‖ ^ (a₀ - 2) : ℝ) : ℂ) := by
              rw [hzz, Complex.star_def, Complex.conj_ofReal]
          _ = ((‖z‖ ^ (a₀ - 2) * ‖z‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
              push_cast; ring
      have hpow : ‖z‖ ^ (a₀ - 2) * ‖z‖ ^ (2 : ℝ) = ‖z‖ ^ a₀ := by
        rw [← Real.rpow_add hz_norm, sub_add_cancel]
      rwa [hpow] at hmul
  have hg_norm (m : Fin d → F) : ‖g m‖ ^ b₀ = ‖sphereExtOp e d t f m‖ ^ a₀ := by
    set z : ℂ := sphereExtOp e d t f m
    change ‖((‖z‖ ^ (a₀ - 2) : ℝ) : ℂ) * z‖ ^ b₀ = ‖z‖ ^ a₀
    rcases eq_or_ne z 0 with hz0 | hz0
    · rw [hz0, mul_zero, norm_zero, Real.zero_rpow hb₀_pos.ne', Real.zero_rpow ha₀_pos.ne']
    · have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hgn : ‖((‖z‖ ^ (a₀ - 2) : ℝ) : ℂ) * z‖ = ‖z‖ ^ (a₀ - 1) := by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        conv_rhs => rw [show a₀ - 1 = (a₀ - 2) + 1 by ring]
        rw [Real.rpow_add hz_norm, Real.rpow_one]
      rw [hgn, ← Real.rpow_mul hz_norm.le]
      congr 1
      dsimp only [b₀]
      have ha1 : a₀ - 1 ≠ 0 := by linarith
      field_simp [ha1]
  set I : ℝ := ∑ m : Fin d → F, ‖sphereExtOp e d t f m‖ ^ a₀
  have hI_nonneg : 0 ≤ I := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rcases hI_nonneg.eq_or_lt with hI0 | hIpos
  · rw [← hI0, Real.zero_rpow (one_div_ne_zero ha₀_pos.ne')]
    positivity
  · have hbound := hpair g
    rw [hg_pair, Complex.norm_real, Real.norm_of_nonneg hI_nonneg] at hbound
    simp_rw [hg_norm] at hbound
    have hI_eq : I = I ^ (1 / a₀) * I ^ (1 / b₀) := by
      rw [← Real.rpow_add hIpos,
        show 1 / a₀ + 1 / b₀ = 1 by simpa [one_div] using hab.inv_add_inv_eq_one,
        Real.rpow_one]
    have hb_pos : 0 < I ^ (1 / b₀) := Real.rpow_pos_of_pos hIpos _
    rw [hI_eq] at hbound
    exact le_of_mul_le_mul_right hbound hb_pos

/-- **Iosevich–Koh `L²(dσ) → ℓ^a` sphere extension estimate**: for `ringChar F ≠ 2`,
a primitive additive character `e`, `d ≥ 2`, `t ≠ 0`, and `a ≥ (2d + 2) / (d - 1)`,
`(∑ m, ‖sphereExtOp e d t f m‖ ^ a) ^ (1 / a)` is at most
`2 * (|sphere d t|⁻¹ * ∑ x ∈ sphere d t, ‖f x‖ ^ 2) ^ (1 / 2)`. -/
theorem sphereExtension_two_to_rpow (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {d : ℕ} (hd : 2 ≤ d) {t : F} (ht : t ≠ 0) {a : ℝ}
    (ha : (2 * (d : ℝ) + 2) / ((d : ℝ) - 1) ≤ a) (f : (Fin d → F) → ℂ) :
    (∑ m : Fin d → F, ‖sphereExtOp e d t f m‖ ^ a) ^ (1 / a) ≤
      2 * ((((sphere d t).card : ℝ)⁻¹ * ∑ x ∈ sphere d t, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have ha₀_pos : 0 < (2 * (d : ℝ) + 2) / ((d : ℝ) - 1) := by positivity
  exact (sum_rpow_rpow_le_sum_rpow Finset.univ (fun _ _ ↦ norm_nonneg _) ha₀_pos ha).trans
    (sphereExtension_two_to_rpow_endpoint hF he hd ht f)

/-- Sign-reversed variant of `PaperLib.FiniteFieldDistance.sphereExtension_two_to_rpow` with phase
`e (-(m ⬝ᵥ x))`. -/
theorem sphereExtension_two_to_rpow_neg (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {d : ℕ} (hd : 2 ≤ d) {t : F} (ht : t ≠ 0) {a : ℝ}
    (ha : (2 * (d : ℝ) + 2) / ((d : ℝ) - 1) ≤ a) (f : (Fin d → F) → ℂ) :
    (∑ m : Fin d → F,
        ‖((sphere d t).card : ℂ)⁻¹ * ∑ x ∈ sphere d t, e (-(m ⬝ᵥ x)) * f x‖ ^ a) ^ (1 / a) ≤
      2 * ((((sphere d t).card : ℝ)⁻¹ * ∑ x ∈ sphere d t, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  simp_rw [sphereExtOp_neg_eq_sphereExtOp]
  have h := sphereExtension_two_to_rpow hF he hd ht ha (fun x ↦ f (-x))
  have hsum : ∑ x ∈ sphere d t, ‖f (-x)‖ ^ 2 = ∑ x ∈ sphere d t, ‖f x‖ ^ 2 :=
    Finset.sum_equiv (Equiv.neg (Fin d → F)) (fun x ↦ by simp) fun _ _ ↦ rfl
  rwa [hsum] at h

private lemma sphereExtension_two_to_four_planar (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {t : F} (ht : t ≠ 0) (f : (Fin 2 → F) → ℂ) :
    (∑ m : Fin 2 → F, ‖sphereExtOp e 2 t f m‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤
      2 * ((((sphere 2 t).card : ℝ)⁻¹ * ∑ x ∈ sphere 2 t, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  set S : Finset (Fin 2 → F) := sphere 2 t
  set q : ℝ := (Fintype.card F : ℝ)
  have hq0 : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqC : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hS_ne : S.card ≠ 0 := card_sphere_ne_zero hF le_rfl ht
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS_ne)
  have hS_lb : (2 / 3 : ℝ) * q ≤ (S.card : ℝ) := by
    simpa using card_sphere_lower_bound hF le_rfl ht
  let C : (Fin 2 → F) → Finset (Fin 2 → F) := fun v ↦ S.filter (fun m ↦ v - m ∈ S)
  let H : (Fin 2 → F) → ℂ := fun v ↦ ∑ x ∈ C v, f x * f (v - x)
  let σ : ℝ := (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖f x‖ ^ 2
  have hσ_nonneg : 0 ≤ σ := by positivity
  let σ₀ : ℝ := ∑ x ∈ S, ‖f x‖ ^ 2
  have hσ₀_nonneg : 0 ≤ σ₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hTf_sq (m : Fin 2 → F) :
      (sphereExtOp e 2 t f m) ^ 2 =
        ((S.card : ℂ) ^ 2)⁻¹ * ((Fintype.card F : ℂ) ^ 2 * vecFourier e H (-m)) := by
    have hcancel : (Fintype.card F : ℂ) ^ 2 *
        (((Fintype.card F : ℂ) ^ 2)⁻¹ * ∑ v : Fin 2 → F, H v * e (-(v ⬝ᵥ (-m)))) =
        ∑ v : Fin 2 → F, H v * e (-(v ⬝ᵥ (-m))) := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hqC), one_mul]
    rw [sphereExtOp_apply, mul_pow, inv_pow, vecFourier_def, hcancel]
    congr 1
    calc (∑ x ∈ S, e (m ⬝ᵥ x) * f x) ^ 2
        = (∑ x₁ ∈ S, e (m ⬝ᵥ x₁) * f x₁) * ∑ x₂ ∈ S, e (m ⬝ᵥ x₂) * f x₂ := sq _
      _ = ∑ x₁ ∈ S, ∑ x₂ ∈ S, f x₁ * f x₂ * e (m ⬝ᵥ (x₁ + x₂)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
          rw [dotProduct_add, e.map_add_eq_mul]
          ring
      _ = ∑ v : Fin 2 → F, ∑ x ∈ C v, f x * f (v - x) * e (m ⬝ᵥ (x + (v - x))) :=
          (sum_circleChord_fiber S fun x₁ x₂ ↦ f x₁ * f x₂ * e (m ⬝ᵥ (x₁ + x₂))).symm
      _ = ∑ v : Fin 2 → F, H v * e (-(v ⬝ᵥ (-m))) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp only [H, Finset.sum_mul, add_sub_cancel, dotProduct_neg, neg_neg,
            dotProduct_comm m v]
  have hL4 : ∑ m : Fin 2 → F, ‖sphereExtOp e 2 t f m‖ ^ 4 ≤
      3 * q ^ 2 / (S.card : ℝ) ^ 4 * σ₀ ^ 2 := by
    have h4_eq (m : Fin 2 → F) :
        ‖sphereExtOp e 2 t f m‖ ^ 4 =
          (q ^ 4 / (S.card : ℝ) ^ 4) * ‖vecFourier e H (-m)‖ ^ 2 := by
      calc ‖sphereExtOp e 2 t f m‖ ^ 4
          = ‖(sphereExtOp e 2 t f m) ^ 2‖ ^ 2 := by rw [norm_pow]; ring
        _ = ((S.card : ℝ) ^ 2)⁻¹ ^ 2 *
              ((q ^ 2) ^ 2 * ‖vecFourier e H (-m)‖ ^ 2) := by
            rw [hTf_sq m, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
              norm_mul, norm_pow, Complex.norm_natCast, mul_pow, mul_pow]
        _ = (q ^ 4 / (S.card : ℝ) ^ 4) * ‖vecFourier e H (-m)‖ ^ 2 := by ring
    have hsum_neg : ∑ m : Fin 2 → F, ‖vecFourier e H (-m)‖ ^ 2 =
        ∑ m : Fin 2 → F, ‖vecFourier e H m‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.neg (Fin 2 → F)) _ _ fun _ ↦ rfl
    simp_rw [h4_eq, ← Finset.mul_sum, hsum_neg, sum_norm_vecFourier_sq he H]
    have hq_simp : q ^ 4 / (S.card : ℝ) ^ 4 * ((q ^ 2)⁻¹ * ∑ v : Fin 2 → F, ‖H v‖ ^ 2) =
        q ^ 2 / (S.card : ℝ) ^ 4 * ∑ v : Fin 2 → F, ‖H v‖ ^ 2 := by
      field_simp [hq0.ne', hS_pos.ne']
    rw [hq_simp, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 2 → F))]
    have hH0 : ‖H 0‖ ^ 2 ≤ σ₀ ^ 2 := by
      have hC0 : C 0 = S := by ext x; simp [C, S]
      calc ‖H 0‖ ^ 2
          ≤ (∑ x ∈ C 0, ‖f x * f (0 - x)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ x ∈ S, ‖f x‖ * ‖f (-x)‖) ^ 2 := by
            rw [hC0]; congr 1
            exact Finset.sum_congr rfl fun x _ ↦ by rw [zero_sub, norm_mul]
        _ ≤ (∑ x ∈ S, ‖f x‖ ^ 2) * ∑ x ∈ S, ‖f (-x)‖ ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = σ₀ ^ 2 := by
            have hneg_sum : ∑ x ∈ S, ‖f (-x)‖ ^ 2 = ∑ x ∈ S, ‖f x‖ ^ 2 :=
              Finset.sum_equiv (Equiv.neg (Fin 2 → F)) (fun x ↦ by simp [S]) fun _ _ ↦ rfl
            rw [hneg_sum, sq]
    have hHnz : ∑ v ∈ Finset.univ.erase (0 : Fin 2 → F), ‖H v‖ ^ 2 ≤ 2 * σ₀ ^ 2 := by
      have hv_le (v : Fin 2 → F) (hv : v ∈ Finset.univ.erase (0 : Fin 2 → F)) :
          ‖H v‖ ^ 2 ≤ 2 * ∑ x ∈ C v, ‖f x‖ ^ 2 * ‖f (v - x)‖ ^ 2 := by
        have hcard : ((C v).card : ℝ) ≤ 2 := by
          exact_mod_cast card_circleChord_le_two hF ht (Finset.mem_erase.mp hv).1
        calc ‖H v‖ ^ 2
            ≤ (∑ x ∈ C v, (1 : ℝ) * ‖f x * f (v - x)‖) ^ 2 := by
              simp only [one_mul]
              exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ (∑ _x ∈ C v, (1 : ℝ) ^ 2) * ∑ x ∈ C v, ‖f x * f (v - x)‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          _ = ((C v).card : ℝ) * ∑ x ∈ C v, ‖f x‖ ^ 2 * ‖f (v - x)‖ ^ 2 := by simp [mul_pow]
          _ ≤ 2 * ∑ x ∈ C v, ‖f x‖ ^ 2 * ‖f (v - x)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ ↦ by positivity)
      calc ∑ v ∈ Finset.univ.erase (0 : Fin 2 → F), ‖H v‖ ^ 2
          ≤ ∑ v ∈ Finset.univ.erase (0 : Fin 2 → F),
              2 * ∑ x ∈ C v, ‖f x‖ ^ 2 * ‖f (v - x)‖ ^ 2 := Finset.sum_le_sum hv_le
        _ ≤ ∑ v : Fin 2 → F, 2 * ∑ x ∈ C v, ‖f x‖ ^ 2 * ‖f (v - x)‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
        _ = 2 * ∑ v : Fin 2 → F, ∑ x ∈ C v, ‖f x‖ ^ 2 * ‖f (v - x)‖ ^ 2 :=
            (Finset.mul_sum ..).symm
        _ = 2 * ∑ x₁ ∈ S, ∑ x₂ ∈ S, ‖f x₁‖ ^ 2 * ‖f x₂‖ ^ 2 := by
            rw [sum_circleChord_fiber S fun x₁ x₂ ↦ ‖f x₁‖ ^ 2 * ‖f x₂‖ ^ 2]
        _ = 2 * σ₀ ^ 2 := by rw [← Finset.sum_mul_sum, sq]
    calc q ^ 2 / (S.card : ℝ) ^ 4 * (‖H 0‖ ^ 2 + ∑ v ∈ Finset.univ.erase 0, ‖H v‖ ^ 2)
        ≤ q ^ 2 / (S.card : ℝ) ^ 4 * (σ₀ ^ 2 + 2 * σ₀ ^ 2) := by
          gcongr
      _ = 3 * q ^ 2 / (S.card : ℝ) ^ 4 * σ₀ ^ 2 := by ring
  have hL4_sigma : ∑ m : Fin 2 → F, ‖sphereExtOp e 2 t f m‖ ^ (4 : ℝ) ≤ 16 * σ ^ 2 := by
    have hq_nn : 0 ≤ q / (S.card : ℝ) := by positivity
    have hq_ratio : q / (S.card : ℝ) ≤ 3 / 2 := by
      rw [div_le_iff₀ hS_pos]
      linarith
    have hq_sq : 3 * (q / (S.card : ℝ)) ^ 2 ≤ 16 := by nlinarith
    have hpow4 : ∀ m : Fin 2 → F,
        ‖sphereExtOp e 2 t f m‖ ^ (4 : ℝ) = ‖sphereExtOp e 2 t f m‖ ^ (4 : ℕ) :=
      fun m ↦ Real.rpow_natCast _ 4
    simp_rw [hpow4]
    calc ∑ m : Fin 2 → F, ‖sphereExtOp e 2 t f m‖ ^ 4
        ≤ 3 * q ^ 2 / (S.card : ℝ) ^ 4 * σ₀ ^ 2 := hL4
      _ = (3 * (q / (S.card : ℝ)) ^ 2) * σ ^ 2 := by
          dsimp only [σ, σ₀]
          field_simp [hS_pos.ne']
      _ ≤ 16 * σ ^ 2 := mul_le_mul_of_nonneg_right hq_sq (sq_nonneg _)
  calc (∑ m : Fin 2 → F, ‖sphereExtOp e 2 t f m‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ)
      ≤ (16 * σ ^ 2) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hL4_sigma (by norm_num)
    _ = (16 : ℝ) ^ (1 / 4 : ℝ) * (σ ^ 2) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) (sq_nonneg _)
    _ = 2 * σ ^ (1 / 2 : ℝ) := by
        have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 4,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        have hσ2 : (σ ^ 2) ^ (1 / 4 : ℝ) = σ ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ_nonneg]
          norm_num
        rw [h16, hσ2]

/-- **Iosevich–Koh `L²(dσ) → ℓ⁴` sphere extension estimate**: for `ringChar F ≠ 2`,
a primitive additive character `e`, `d ≥ 2`, and `t ≠ 0`,
`(∑ m, ‖sphereExtOp e d t f m‖ ^ 4) ^ (1 / 4)` is at most
`2 * (|sphere d t|⁻¹ * ∑ x ∈ sphere d t, ‖f x‖ ^ 2) ^ (1 / 2)`. -/
theorem sphereExtension_two_to_four (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {d : ℕ} (hd : 2 ≤ d) {t : F} (ht : t ≠ 0) (f : (Fin d → F) → ℂ) :
    (∑ m : Fin d → F, ‖sphereExtOp e d t f m‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤
      2 * ((((sphere d t).card : ℝ)⁻¹ * ∑ x ∈ sphere d t, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · exact sphereExtension_two_to_four_planar hF he ht f
  · have ha : (2 * (d : ℝ) + 2) / ((d : ℝ) - 1) ≤ (4 : ℝ) := by
      have hd_cast : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact sphereExtension_two_to_rpow hF he hd ht ha f

/-- Sign-reversed variant of `PaperLib.FiniteFieldDistance.sphereExtension_two_to_four` with phase
`e (-(m ⬝ᵥ x))`. -/
theorem sphereExtension_two_to_four_neg (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {d : ℕ} (hd : 2 ≤ d) {t : F} (ht : t ≠ 0) (f : (Fin d → F) → ℂ) :
    (∑ m : Fin d → F,
        ‖((sphere d t).card : ℂ)⁻¹ *
          ∑ x ∈ sphere d t, e (-(m ⬝ᵥ x)) * f x‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤
      2 * ((((sphere d t).card : ℝ)⁻¹ * ∑ x ∈ sphere d t, ‖f x‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  simp_rw [sphereExtOp_neg_eq_sphereExtOp]
  have h := sphereExtension_two_to_four hF he hd ht (fun x ↦ f (-x))
  have hsum : ∑ x ∈ sphere d t, ‖f (-x)‖ ^ 2 = ∑ x ∈ sphere d t, ‖f x‖ ^ 2 :=
    Finset.sum_equiv (Equiv.neg (Fin d → F)) (fun x ↦ by simp) fun _ _ ↦ rfl
  rwa [hsum] at h

/-- **Dual spherical Fourier restriction estimate**: for `ringChar F ≠ 2`, primitive `e`,
`d ≥ 2`, `t ≠ 0`, conjugate exponents `a.HolderConjugate b` with `a ≥ (2d + 2) / (d - 1)`,
and `g : (Fin d → F) → ℂ`,
`(|sphere d t|⁻¹ * ∑ x ∈ sphere d t, ‖vecFourier e g x‖ ^ 2) ^ (1 / 2)`
is at most `(2 / |F| ^ d) * (∑ m, ‖g m‖ ^ b) ^ (1 / b)`. -/
theorem sum_sphere_norm_fourier_le (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {d : ℕ} (hd : 2 ≤ d) {t : F} (ht : t ≠ 0) {a b : ℝ} (hab : a.HolderConjugate b)
    (ha : (2 * (d : ℝ) + 2) / ((d : ℝ) - 1) ≤ a) (g : (Fin d → F) → ℂ) :
    (((sphere d t).card : ℝ)⁻¹ * ∑ x ∈ sphere d t, ‖vecFourier e g x‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      (2 / (Fintype.card F : ℝ) ^ d) * (∑ m : Fin d → F, ‖g m‖ ^ b) ^ (1 / b) := by
  set S : Finset (Fin d → F) := sphere d t
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hS_ne : S.card ≠ 0 := card_sphere_ne_zero hF hd ht
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS_ne)
  let f : (Fin d → F) → ℂ := fun x ↦ star (vecFourier e g x)
  set L : ℝ := (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖vecFourier e g x‖ ^ 2
  have hL_nonneg : 0 ≤ L := by positivity
  have hL_eq : ((L : ℝ) : ℂ) = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ m : Fin d → F,
      g m * (((S.card : ℂ)⁻¹ * ∑ x ∈ S, e (-(m ⬝ᵥ x)) * f x)) := by
    have hL_c : ((L : ℝ) : ℂ) = (S.card : ℂ)⁻¹ * ∑ x ∈ S, vecFourier e g x * f x := by
      dsimp only [L, f]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      rfl
    calc ((L : ℝ) : ℂ)
        = (S.card : ℂ)⁻¹ * ∑ x ∈ S, vecFourier e g x * f x := hL_c
      _ = (S.card : ℂ)⁻¹ * ∑ x ∈ S,
            (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ m : Fin d → F, g m * e (-(m ⬝ᵥ x))) * f x := by
          simp_rw [vecFourier_def]
      _ = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x ∈ S, ∑ m : Fin d → F,
            (S.card : ℂ)⁻¹ * (g m * e (-(m ⬝ᵥ x)) * f x) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ m : Fin d → F,
            g m * ((S.card : ℂ)⁻¹ * ∑ x ∈ S, e (-(m ⬝ᵥ x)) * f x) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hL_le : L ≤ (2 / q ^ d) * (∑ m : Fin d → F, ‖g m‖ ^ b) ^ (1 / b) * L ^ (1 / 2 : ℝ) := by
    calc L = ‖((L : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hL_nonneg]
      _ = (q ^ d)⁻¹ * ‖∑ m : Fin d → F,
            g m * (((S.card : ℂ)⁻¹ * ∑ x ∈ S, e (-(m ⬝ᵥ x)) * f x))‖ := by
          rw [hL_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      _ ≤ (q ^ d)⁻¹ * ∑ m : Fin d → F,
            ‖g m‖ * ‖((S.card : ℂ)⁻¹ * ∑ x ∈ S, e (-(m ⬝ᵥ x)) * f x)‖ := by
          gcongr
          calc ‖∑ m : Fin d → F, _‖
              ≤ ∑ m : Fin d → F, ‖g m * (((S.card : ℂ)⁻¹ * ∑ x ∈ S, e (-(m ⬝ᵥ x)) * f x))‖ :=
                norm_sum_le _ _
            _ = _ := Finset.sum_congr rfl fun m _ ↦ norm_mul _ _
      _ ≤ (q ^ d)⁻¹ * ((∑ m : Fin d → F, ‖g m‖ ^ b) ^ (1 / b) *
            (∑ m : Fin d → F,
              ‖((S.card : ℂ)⁻¹ * ∑ x ∈ S, e (-(m ⬝ᵥ x)) * f x)‖ ^ a) ^ (1 / a)) := by
          gcongr
          exact Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hab.symm
            (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
      _ ≤ (q ^ d)⁻¹ * ((∑ m : Fin d → F, ‖g m‖ ^ b) ^ (1 / b) * (2 * L ^ (1 / 2 : ℝ))) := by
          have hext := sphereExtension_two_to_rpow_neg hF he hd ht ha f
          have hf_eq : ∑ x ∈ S, ‖f x‖ ^ 2 = ∑ x ∈ S, ‖vecFourier e g x‖ ^ 2 :=
            Finset.sum_congr rfl fun x _ ↦ by simp [f]
          rw [hf_eq] at hext
          gcongr
      _ = (2 / q ^ d) * (∑ m : Fin d → F, ‖g m‖ ^ b) ^ (1 / b) * L ^ (1 / 2 : ℝ) := by ring
  rcases hL_nonneg.eq_or_lt with hL0 | hLpos
  · rw [← hL0, Real.zero_rpow (by norm_num)]
    positivity
  · have hhalf : 0 < L ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have hL_sq : L = L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hLpos]
      norm_num
    conv_lhs at hL_le => rw [hL_sq]
    exact le_of_mul_le_mul_right hL_le hhalf

/-- **Dual `ℓ^{4/3} → L²(dσ)` spherical Fourier restriction estimate**: unconditionally for all
`d ≥ 2`, `ringChar F ≠ 2`, primitive `e`, and `t ≠ 0`,
`(|sphere d t|⁻¹ * ∑ x ∈ sphere d t, ‖vecFourier e g x‖ ^ 2) ^ (1 / 2)`
is at most `(2 / |F| ^ d) * (∑ m, ‖g m‖ ^ (4 / 3)) ^ (3 / 4)`. -/
theorem sum_sphere_norm_fourier_four_thirds_le (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {d : ℕ} (hd : 2 ≤ d) {t : F} (ht : t ≠ 0) (g : (Fin d → F) → ℂ) :
    (((sphere d t).card : ℝ)⁻¹ * ∑ x ∈ sphere d t, ‖vecFourier e g x‖ ^ 2) ^ (1 / 2 : ℝ) ≤
      (2 / (Fintype.card F : ℝ) ^ d) *
        (∑ m : Fin d → F, ‖g m‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
  set S : Finset (Fin d → F) := sphere d t
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hS_ne : S.card ≠ 0 := card_sphere_ne_zero hF hd ht
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS_ne)
  have h43 : (4 : ℝ).HolderConjugate (4 / 3 : ℝ) := by
    rw [Real.holderConjugate_iff]
    constructor <;> norm_num
  let f : (Fin d → F) → ℂ := fun x ↦ star (vecFourier e g x)
  set L : ℝ := (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖vecFourier e g x‖ ^ 2
  have hL_nonneg : 0 ≤ L := by positivity
  have hL_eq : ((L : ℝ) : ℂ) = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ m : Fin d → F,
      g m * (((S.card : ℂ)⁻¹ * ∑ x ∈ S, e (-(m ⬝ᵥ x)) * f x)) := by
    have hL_c : ((L : ℝ) : ℂ) = (S.card : ℂ)⁻¹ * ∑ x ∈ S, vecFourier e g x * f x := by
      dsimp only [L, f]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      rfl
    calc ((L : ℝ) : ℂ)
        = (S.card : ℂ)⁻¹ * ∑ x ∈ S, vecFourier e g x * f x := hL_c
      _ = (S.card : ℂ)⁻¹ * ∑ x ∈ S,
            (((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ m : Fin d → F, g m * e (-(m ⬝ᵥ x))) * f x := by
          simp_rw [vecFourier_def]
      _ = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ x ∈ S, ∑ m : Fin d → F,
            (S.card : ℂ)⁻¹ * (g m * e (-(m ⬝ᵥ x)) * f x) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ((Fintype.card F : ℂ) ^ d)⁻¹ * ∑ m : Fin d → F,
            g m * ((S.card : ℂ)⁻¹ * ∑ x ∈ S, e (-(m ⬝ᵥ x)) * f x) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hL_le : L ≤ (2 / q ^ d) * (∑ m : Fin d → F, ‖g m‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) *
      L ^ (1 / 2 : ℝ) := by
    calc L = ‖((L : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hL_nonneg]
      _ = (q ^ d)⁻¹ * ‖∑ m : Fin d → F,
            g m * (((S.card : ℂ)⁻¹ * ∑ x ∈ S, e (-(m ⬝ᵥ x)) * f x))‖ := by
          rw [hL_eq, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      _ ≤ (q ^ d)⁻¹ * ∑ m : Fin d → F,
            ‖g m‖ * ‖((S.card : ℂ)⁻¹ * ∑ x ∈ S, e (-(m ⬝ᵥ x)) * f x)‖ := by
          gcongr
          calc ‖∑ m : Fin d → F, _‖
              ≤ ∑ m : Fin d → F, ‖g m * (((S.card : ℂ)⁻¹ * ∑ x ∈ S, e (-(m ⬝ᵥ x)) * f x))‖ :=
                norm_sum_le _ _
            _ = _ := Finset.sum_congr rfl fun m _ ↦ norm_mul _ _
      _ ≤ (q ^ d)⁻¹ * ((∑ m : Fin d → F, ‖g m‖ ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) *
            (∑ m : Fin d → F,
              ‖((S.card : ℂ)⁻¹ * ∑ x ∈ S, e (-(m ⬝ᵥ x)) * f x)‖ ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) := by
          gcongr
          exact Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ h43.symm
            (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
      _ ≤ (q ^ d)⁻¹ * ((∑ m : Fin d → F, ‖g m‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) *
            (2 * L ^ (1 / 2 : ℝ))) := by
          have hext := sphereExtension_two_to_four_neg hF he hd ht f
          have hf_eq : ∑ x ∈ S, ‖f x‖ ^ 2 = ∑ x ∈ S, ‖vecFourier e g x‖ ^ 2 :=
            Finset.sum_congr rfl fun x _ ↦ by simp [f]
          rw [hf_eq] at hext
          rw [show (1 / (4 / 3 : ℝ) : ℝ) = (3 / 4 : ℝ) by norm_num]
          gcongr
      _ = (2 / q ^ d) * (∑ m : Fin d → F, ‖g m‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) *
            L ^ (1 / 2 : ℝ) := by ring
  rcases hL_nonneg.eq_or_lt with hL0 | hLpos
  · rw [← hL0, Real.zero_rpow (by norm_num)]
    positivity
  · have hhalf : 0 < L ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hLpos _
    have hL_sq : L = L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hLpos]
      norm_num
    conv_lhs at hL_le => rw [hL_sq]
    exact le_of_mul_le_mul_right hL_le hhalf

end SphereExtensionProofs

end PaperLib.FiniteFieldDistance
