module

public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Duality
public import PaperLib.Analysis.Sobolev.CompactBesselPotential.RestrictionUpper
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Sharp Kolmogorov and Singular Number Asymptotics for Fractional Sobolev Restrictions

Proves matching two-sided power-law asymptotics `Θ((n + 1) ^ (-α / d))` for the Kolmogorov and
singular numbers (and hence Gelfand and Bernstein numbers on Hilbert spaces) of:

1. the `L²(T)` embedding `RealFracSobolevOn E s T →L[ℝ] Lp ℝ 2 (volume.restrict T)` (`α = s`)
   for `d / 2 < s`, and
2. the Sobolev order embedding `RealFracSobolevOn E s T →L[ℝ] RealFracSobolevOn E r T`
   (`α = s - r`) for `d / 2 < r < s`,

on any bounded measurable set `T ⊆ E` with nonempty interior in a `d`-dimensional (`1 ≤ d`)
real inner product space `E`, together with the trace-class (`s > d`) and Hilbert–Schmidt
(`r < s - d / 2`) characterizations.

## Main declarations

* `TauCeti.RealFracSobolevOn.exists_kolmogorovNumber_toLpCLM_bounds`:
  two-sided `Θ((n + 1) ^ (-s / d))` asymptotics for `toLpCLM`.
* `TauCeti.RealFracSobolevOn.exists_kolmogorovNumber_embCLM_bounds`:
  two-sided `Θ((n + 1) ^ (-(s - r) / d))` asymptotics for `embCLM`.
* `TauCeti.RealFracSobolevOn.exists_singularValue_toLpCLM_bounds`,
  `TauCeti.RealFracSobolevOn.exists_singularValue_embCLM_bounds`:
  corresponding two-sided singular-value asymptotics.
* `TauCeti.RealFracSobolevOn.toLpCLM_nuclearENorm_lt_top_iff`,
  `TauCeti.RealFracSobolevOn.toLpCLM_mem_traceClass_iff`:
  `toLpCLM` is trace-class (nuclear) iff `d < s`.
* `TauCeti.RealFracSobolevOn.embCLM_mem_hilbertSchmidt_iff`:
  `embCLM` is Hilbert–Schmidt iff `r < s - d / 2`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real Topology

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti

namespace RealFracSobolevOn

section Asymptotics

section LowerBounds

private lemma rpow_half_sq' {a : ℝ} (ha : 0 ≤ a) (t : ℝ) : (a ^ (t / 2)) ^ 2 = a ^ t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num

private lemma continuous_jb_rpow' {E : Type*} [NormedAddCommGroup E] (r : ℝ) :
    Continuous (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ r) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ ↦
    Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖ξ‖)).ne'

/-- Positive integer frequency block `A = [M, 2M)^d` with `n < M^d`, `M ≤ 2(n+1)^{1/d}`,
zero sum-avoidance `k + m ≠ 0`, and uniform box-frequency bound. -/
private lemma exists_positive_mode_block {d : ℕ} (hd1 : 1 ≤ d) {δ : ℝ} (hδ_pos : 0 < δ)
    {L : Fin d → ℝ} (hL_eq : ∀ j, L j = 2 * δ) (n : ℕ) :
    ∃ (M : ℕ) (A : Finset (Fin d → ℤ)),
      1 ≤ M ∧ (n : ℝ) < (M : ℝ) ^ d ∧ (M : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹) ∧
      A.card = M ^ d ∧ (∀ k ∈ A, ∀ m ∈ A, k + m ≠ 0) ∧
      (∀ k ∈ A, ∀ j : Fin d, (M : ℤ) ≤ k j ∧ k j < 2 * (M : ℤ)) ∧
      ∀ k : A, 1 + PeriodicBox.freqSq L k.1 ≤
        (1 + (d : ℝ) * (2 * π / (2 * δ)) ^ 2 * 4) * (M : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  let M : ℕ := Nat.floor ((n : ℝ) ^ ((d : ℝ)⁻¹)) + 1
  have hM_ge1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_ge1
  have hM_pow : (n : ℝ) < (M : ℝ) ^ d := by
    have hn_nn : 0 ≤ (n : ℝ) ^ ((d : ℝ)⁻¹) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hlt' : (n : ℝ) ^ ((d : ℝ)⁻¹) < (M : ℝ) := by
      exact_mod_cast Nat.lt_floor_add_one ((n : ℝ) ^ ((d : ℝ)⁻¹))
    calc (n : ℝ) = ((n : ℝ) ^ ((d : ℝ)⁻¹)) ^ (d : ℝ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg n), inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
      _ < (M : ℝ) ^ (d : ℝ) := Real.rpow_lt_rpow hn_nn hlt' hd_pos
      _ = (M : ℝ) ^ d := Real.rpow_natCast _ _
  have hM_le : (M : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹) := by
    have hfl : (Nat.floor ((n : ℝ) ^ ((d : ℝ)⁻¹)) : ℝ) ≤ (n : ℝ) ^ ((d : ℝ)⁻¹) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have h2 : (n : ℝ) ^ ((d : ℝ)⁻¹) ≤ ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) (by positivity)
    have hM_eq : (M : ℝ) = (Nat.floor ((n : ℝ) ^ ((d : ℝ)⁻¹)) : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  let A : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (M : ℤ) (2 * M : ℤ)
  have hA_card : A.card = M ^ d := by
    rw [Fintype.card_piFinset]
    simp [Int.card_Ico, show (2 * (M : ℤ) - (M : ℤ)).toNat = M by omega]
  have hA_mem : ∀ k ∈ A, ∀ j : Fin d, (M : ℤ) ≤ k j ∧ k j < 2 * (M : ℤ) :=
    fun k hk j ↦ Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hk j)
  have hA_pos : ∀ k ∈ A, ∀ m ∈ A, k + m ≠ 0 := by
    intro k hk m hm hsum
    have hk0 := (hA_mem k hk ⟨0, by omega⟩).1
    have hm0 := (hA_mem m hm ⟨0, by omega⟩).1
    have h0 := congrFun hsum ⟨0, by omega⟩
    simp only [Pi.add_apply, Pi.zero_apply] at h0
    omega
  have hA_freq (k : A) :
      1 + PeriodicBox.freqSq L k.1 ≤ (1 + (d : ℝ) * (2 * π / (2 * δ)) ^ 2 * 4) * (M : ℝ) ^ 2 := by
    rw [PeriodicBox.freqSq_def]
    have hterm (j : Fin d) :
        PeriodicBox.freq L k.1 j ^ 2 ≤ (2 * π / (2 * δ)) ^ 2 * 4 * (M : ℝ) ^ 2 := by
      have hkj := hA_mem k.1 k.2 j
      have hLj_pos : 0 < L j := by rw [hL_eq j]; positivity
      rw [PeriodicBox.freq_of_pos hLj_pos, hL_eq j]
      have hk_abs : |(k.1 j : ℝ)| ≤ 2 * (M : ℝ) := by
        rw [abs_le]
        exact ⟨by exact_mod_cast (by omega : -(2 * (M : ℤ)) ≤ k.1 j),
          by exact_mod_cast (by omega : k.1 j ≤ 2 * (M : ℤ))⟩
      have hmul : |2 * π * (k.1 j : ℝ) / (2 * δ)| ≤ 2 * π / (2 * δ) * (2 * (M : ℝ)) := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
          abs_of_pos (by positivity : (0 : ℝ) < 2 * δ), div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk_abs (by positivity))
          (by positivity)
      calc (2 * π * (k.1 j : ℝ) / (2 * δ)) ^ 2
          = |2 * π * (k.1 j : ℝ) / (2 * δ)| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * π / (2 * δ) * (2 * (M : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmul 2
        _ = (2 * π / (2 * δ)) ^ 2 * 4 * (M : ℝ) ^ 2 := by ring
    have h1_le : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hM_ge1)
    calc 1 + ∑ j : Fin d, PeriodicBox.freq L k.1 j ^ 2
        ≤ (M : ℝ) ^ 2 + ∑ _j : Fin d, (2 * π / (2 * δ)) ^ 2 * 4 * (M : ℝ) ^ 2 :=
          add_le_add h1_le (Finset.sum_le_sum fun j _ ↦ hterm j)
      _ = (1 + (d : ℝ) * (2 * π / (2 * δ)) ^ 2 * 4) * (M : ℝ) ^ 2 := by simp; ring
  exact ⟨M, A, hM_ge1, hM_pow, hM_le, hA_card, hA_pos, hA_mem, hA_freq⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma sq_integral_mul_le' {g h : E → ℝ} (hg2 : Integrable (fun x ↦ g x ^ 2) volume)
    (hh2 : Integrable (fun x ↦ h x ^ 2) volume) (hgh : Integrable (fun x ↦ g x * h x) volume) :
    (∫ x, g x * h x) ^ 2 ≤ (∫ x, g x ^ 2) * (∫ x, h x ^ 2) := by
  set A : ℝ := ∫ x, g x ^ 2
  set B : ℝ := ∫ x, g x * h x
  set C : ℝ := ∫ x, h x ^ 2
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hq (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    have hnonneg : 0 ≤ ∫ x, (t * g x - h x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have hrew : (fun x ↦ (t * g x - h x) ^ 2) =
        fun x ↦ (t ^ 2 * g x ^ 2 - 2 * t * (g x * h x)) + h x ^ 2 := by ext x; ring
    have heq : ∫ x, (t * g x - h x) ^ 2 = t ^ 2 * A - 2 * t * B + C := by
      rw [hrew, integral_add (f := fun x ↦ t ^ 2 * g x ^ 2 - 2 * t * (g x * h x))
        (g := fun x ↦ h x ^ 2) ((hg2.const_mul _).sub (hgh.const_mul _)) hh2,
        integral_sub (hg2.const_mul _) (hgh.const_mul _),
        integral_const_mul, integral_const_mul]
    linarith
  by_cases hA : A = 0
  · by_contra hlt
    push Not at hlt
    have hBne : B ≠ 0 := by
      intro hB0; rw [hA, hB0] at hlt
      have : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    have h1 := hq ((C + 1) / (2 * B))
    rw [hA, mul_zero, zero_sub] at h1
    have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
    linarith
  · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA)
    have h1 := hq (B / A)
    have hmul : 0 ≤ A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) := mul_nonneg hApos.le h1
    have hsimp : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
      field_simp [hApos.ne']; ring
    linarith

/-- `L²(boxDomain a b')` integral of the square of a real cosine/sine trigonometric polynomial
whose frequencies lie in `A ⊆ ℤᵈ` with `k + m ≠ 0` for all `k, m ∈ A`. -/
private lemma integral_re_boxChar_sum_sq {d : ℕ} {a b' : Fin d → ℝ} (hab : ∀ j, a j < b' j)
    (A : Finset (Fin d → ℤ)) (hA_pos : ∀ k ∈ A, ∀ m ∈ A, k + m ≠ 0) (c : A → ℝ) :
    ∫ y in PeriodicBox.boxDomain a b',
        (∑ k : A, (c k : ℂ) * PeriodicBox.boxChar a b' k.1 y).re ^ 2 =
      PeriodicBox.boxVol (fun j ↦ b' j - a j) / 2 * ∑ k : A, c k ^ 2 := by
  let L : Fin d → ℝ := fun j ↦ b' j - a j
  let V : ℝ := PeriodicBox.boxVol L
  have hV : 0 < V := PeriodicBox.boxVol_pos L
  have : IsFiniteMeasure (volume.restrict (PeriodicBox.boxDomain a b')) :=
    PeriodicBox.isFiniteMeasure_boxDomain hab
  let S : (Fin d → ℝ) → ℂ := fun y ↦ ∑ k : A, (c k : ℂ) * PeriodicBox.boxChar a b' k.1 y
  have hS_cont : Continuous S :=
    continuous_finsetSum Finset.univ fun k _ ↦
      continuous_const.mul (PeriodicBox.continuous_boxChar a b' k.1)
  have hpt (y : Fin d → ℝ) :
      ((S y).re : ℂ) ^ 2 =
        (1 / 4 : ℂ) * (S y * starRingEnd ℂ (S y) + S y * S y +
          starRingEnd ℂ (S y) * S y + starRingEnd ℂ (S y) * starRingEnd ℂ (S y)) := by
    have hre : ((S y).re : ℂ) = (1 / 2 : ℂ) * (S y + starRingEnd ℂ (S y)) := by
      rw [Complex.add_conj]; push_cast; ring
    rw [hre]; ring
  have hint_char (p q : Fin d → ℤ) :
      Integrable (fun y : Fin d → ℝ ↦
        PeriodicBox.boxChar a b' p y * starRingEnd ℂ (PeriodicBox.boxChar a b' q y))
        (volume.restrict (PeriodicBox.boxDomain a b')) :=
    Integrable.of_bound
      ((PeriodicBox.continuous_boxChar a b' p).mul
        (Complex.continuous_conj.comp
          (PeriodicBox.continuous_boxChar a b' q))).aestronglyMeasurable
      1 (ae_of_all _ fun y ↦ by
        rw [norm_mul, Complex.norm_conj, PeriodicBox.norm_boxChar,
          PeriodicBox.norm_boxChar, mul_one])
  have h_orth (p q : Fin d → ℤ) :
      (∫ y in PeriodicBox.boxDomain a b',
        PeriodicBox.boxChar a b' p y * starRingEnd ℂ (PeriodicBox.boxChar a b' q y)) =
        if q = p then (V : ℂ) else 0 := by
    have h := PeriodicBox.boxFourierCoeff_boxChar a b' hab p q
    rw [PeriodicBox.boxFourierCoeff_def] at h
    have hmul : (V : ℂ) *
        (((V : ℂ)⁻¹) * ∫ y in PeriodicBox.boxDomain a b',
          PeriodicBox.boxChar a b' p y * starRingEnd ℂ (PeriodicBox.boxChar a b' q y)) =
        (V : ℂ) * (if q = p then 1 else 0) := congrArg ((V : ℂ) * ·) h
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hV.ne'), one_mul] at hmul
    rw [hmul]
    split_ifs <;> simp
  have h_orth_neg (p q : Fin d → ℤ) :
      (∫ y in PeriodicBox.boxDomain a b',
        PeriodicBox.boxChar a b' p y * PeriodicBox.boxChar a b' q y) =
        if (-q) = p then (V : ℂ) else 0 := by
    have heq : (fun y : Fin d → ℝ ↦
        PeriodicBox.boxChar a b' p y * PeriodicBox.boxChar a b' q y) =
        fun y ↦ PeriodicBox.boxChar a b' p y * starRingEnd ℂ (PeriodicBox.boxChar a b' (-q) y) := by
      ext y; rw [PeriodicBox.starRingEnd_boxChar, neg_neg]
    rw [heq]; exact h_orth p (-q)
  have hI_S_conj : (∫ y in PeriodicBox.boxDomain a b', S y * starRingEnd ℂ (S y)) =
      (V : ℂ) * ∑ k : A, ((c k ^ 2 : ℝ) : ℂ) := by
    have hexp (y : Fin d → ℝ) : S y * starRingEnd ℂ (S y) =
        ∑ k : A, ∑ m : A, ((c k * c m : ℝ) : ℂ) *
          (PeriodicBox.boxChar a b' k.1 y * starRingEnd ℂ (PeriodicBox.boxChar a b' m.1 y)) := by
      dsimp only [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal]; push_cast; ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦
        (hint_char k.1 m.1).const_mul _]
    calc ∑ k : A, ∫ y in PeriodicBox.boxDomain a b', ∑ m : A, ((c k * c m : ℝ) : ℂ) *
          (PeriodicBox.boxChar a b' k.1 y * starRingEnd ℂ (PeriodicBox.boxChar a b' m.1 y))
        = ∑ k : A, ∑ m : A, ((c k * c m : ℝ) : ℂ) *
            ∫ y in PeriodicBox.boxDomain a b',
              PeriodicBox.boxChar a b' k.1 y * starRingEnd ℂ (PeriodicBox.boxChar a b' m.1 y) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_finsetSum _ fun m _ ↦ (hint_char k.1 m.1).const_mul _]
          refine Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
      _ = ∑ k : A, ∑ m : A, ((c k * c m : ℝ) : ℂ) * (if m.1 = k.1 then (V : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          rw [h_orth k.1 m.1]
      _ = ∑ k : A, ((c k ^ 2 : ℝ) : ℂ) * (V : ℂ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_eq_single k (fun m _ hm ↦ by
              have hne : m.1 ≠ k.1 := fun h ↦ hm (Subtype.ext h)
              simp [hne]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
          simp [sq]
      _ = (V : ℂ) * ∑ k : A, ((c k ^ 2 : ℝ) : ℂ) := by
          rw [← Finset.sum_mul, mul_comm]
  have hI_S_sq : (∫ y in PeriodicBox.boxDomain a b', S y * S y) = 0 := by
    have hexp (y : Fin d → ℝ) : S y * S y =
        ∑ k : A, ∑ m : A, ((c k * c m : ℝ) : ℂ) *
          (PeriodicBox.boxChar a b' k.1 y * PeriodicBox.boxChar a b' m.1 y) := by
      dsimp only [S]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      push_cast; ring
    have hint2 (p q : Fin d → ℤ) :
        Integrable (fun y : Fin d → ℝ ↦
          PeriodicBox.boxChar a b' p y * PeriodicBox.boxChar a b' q y)
          (volume.restrict (PeriodicBox.boxDomain a b')) := by
      have heq : (fun y : Fin d → ℝ ↦
          PeriodicBox.boxChar a b' p y * PeriodicBox.boxChar a b' q y) =
          fun y ↦ PeriodicBox.boxChar a b' p y *
            starRingEnd ℂ (PeriodicBox.boxChar a b' (-q) y) := by
        ext y; rw [PeriodicBox.starRingEnd_boxChar, neg_neg]
      rw [heq]; exact hint_char p (-q)
    simp_rw [hexp]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦
        (hint2 k.1 m.1).const_mul _]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_finsetSum _ fun m _ ↦ (hint2 k.1 m.1).const_mul _]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [integral_const_mul, h_orth_neg k.1 m.1]
    have hne : -m.1 ≠ k.1 := fun h ↦
      hA_pos k.1 k.2 m.1 m.2 (by rw [← h, neg_add_cancel])
    simp [hne]
  have hI_conj_S : (∫ y in PeriodicBox.boxDomain a b', starRingEnd ℂ (S y) * S y) =
      (V : ℂ) * ∑ k : A, ((c k ^ 2 : ℝ) : ℂ) := by
    have heq : (fun y : Fin d → ℝ ↦ starRingEnd ℂ (S y) * S y) =
        fun y ↦ S y * starRingEnd ℂ (S y) := funext fun y ↦ mul_comm _ _
    rw [heq]; exact hI_S_conj
  have hI_conj_sq : (∫ y in PeriodicBox.boxDomain a b',
      starRingEnd ℂ (S y) * starRingEnd ℂ (S y)) = 0 := by
    have heq : (fun y : Fin d → ℝ ↦ starRingEnd ℂ (S y) * starRingEnd ℂ (S y)) =
        fun y ↦ starRingEnd ℂ (S y * S y) := funext fun y ↦ (map_mul _ _ _).symm
    rw [heq, integral_conj, hI_S_sq, map_zero]
  have hint_ss1 : Integrable (fun y ↦ S y * starRingEnd ℂ (S y))
      (volume.restrict (PeriodicBox.boxDomain a b')) :=
    Integrable.of_bound
      (hS_cont.mul (Complex.continuous_conj.comp hS_cont)).aestronglyMeasurable
      ((∑ k : A, |c k|) ^ 2) (ae_of_all _ fun y ↦ by
        have hbn : ‖S y‖ ≤ ∑ k : A, |c k| := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_mul, Complex.norm_real, PeriodicBox.norm_boxChar, mul_one, Real.norm_eq_abs]
        rw [norm_mul, Complex.norm_conj, ← sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hbn 2)
  have hint_ss2 : Integrable (fun y ↦ S y * S y)
      (volume.restrict (PeriodicBox.boxDomain a b')) :=
    Integrable.of_bound
      (hS_cont.mul hS_cont).aestronglyMeasurable
      ((∑ k : A, |c k|) ^ 2) (ae_of_all _ fun y ↦ by
        have hbn : ‖S y‖ ≤ ∑ k : A, |c k| := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_mul, Complex.norm_real, PeriodicBox.norm_boxChar, mul_one, Real.norm_eq_abs]
        rw [norm_mul, ← sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hbn 2)
  have hint_ss3 : Integrable (fun y ↦ starRingEnd ℂ (S y) * S y)
      (volume.restrict (PeriodicBox.boxDomain a b')) :=
    hint_ss1.congr (.of_forall fun y ↦ mul_comm _ _)
  have hint_ss4 : Integrable (fun y ↦ starRingEnd ℂ (S y) * starRingEnd ℂ (S y))
      (volume.restrict (PeriodicBox.boxDomain a b')) :=
    Integrable.of_bound
      ((Complex.continuous_conj.comp hS_cont).mul
        (Complex.continuous_conj.comp hS_cont)).aestronglyMeasurable
      ((∑ k : A, |c k|) ^ 2) (ae_of_all _ fun y ↦ by
        have hbn : ‖S y‖ ≤ ∑ k : A, |c k| := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_mul, Complex.norm_real, PeriodicBox.norm_boxChar, mul_one, Real.norm_eq_abs]
        rw [norm_mul, Complex.norm_conj, ← sq]
        exact pow_le_pow_left₀ (norm_nonneg _) hbn 2)
  have hC_int : (∫ y in PeriodicBox.boxDomain a b', ((S y).re : ℂ) ^ 2) =
      ((V / 2 * ∑ k : A, c k ^ 2 : ℝ) : ℂ) := by
    have hint12 : Integrable (fun y ↦ S y * starRingEnd ℂ (S y) + S y * S y)
        (volume.restrict (PeriodicBox.boxDomain a b')) := hint_ss1.add hint_ss2
    have hint123 : Integrable (fun y ↦ S y * starRingEnd ℂ (S y) + S y * S y +
        starRingEnd ℂ (S y) * S y)
        (volume.restrict (PeriodicBox.boxDomain a b')) := hint12.add hint_ss3
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_add (f := fun y ↦ S y * starRingEnd ℂ (S y) + S y * S y +
        starRingEnd ℂ (S y) * S y)
        (g := fun y ↦ starRingEnd ℂ (S y) * starRingEnd ℂ (S y)) hint123 hint_ss4,
      integral_add (f := fun y ↦ S y * starRingEnd ℂ (S y) + S y * S y)
        (g := fun y ↦ starRingEnd ℂ (S y) * S y) hint12 hint_ss3,
      integral_add hint_ss1 hint_ss2,
      hI_S_conj, hI_S_sq, hI_conj_S, hI_conj_sq]
    push_cast; ring
  have hre := congrArg Complex.re hC_int
  have hI_real : (∫ y in PeriodicBox.boxDomain a b', ((S y).re : ℂ) ^ 2).re =
      ∫ y in PeriodicBox.boxDomain a b', (S y).re ^ 2 := by
    have hint_r : Integrable (fun y ↦ (S y).re ^ 2)
        (volume.restrict (PeriodicBox.boxDomain a b')) := by
      have hre_cont : Continuous fun y ↦ (S y).re ^ 2 :=
        (Complex.continuous_re.comp hS_cont).pow 2
      exact Integrable.of_bound hre_cont.aestronglyMeasurable
        ((∑ k : A, |c k|) ^ 2) (ae_of_all _ fun y ↦ by
          have hbn : ‖S y‖ ≤ ∑ k : A, |c k| := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            rw [norm_mul, Complex.norm_real, PeriodicBox.norm_boxChar, mul_one, Real.norm_eq_abs]
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (S y).re]
          exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans hbn) 2)
    have hre_eq : (fun y : Fin d → ℝ ↦ ((S y).re : ℂ) ^ 2) =
        fun y ↦ (((S y).re ^ 2 : ℝ) : ℂ) := funext fun y ↦ by push_cast; rfl
    have heq_int := Complex.ofRealCLM.integral_comp_comm hint_r
    simp only [Complex.ofRealCLM_apply] at heq_int
    rw [hre_eq, heq_int]
    simp
  rw [hI_real, Complex.ofReal_re] at hre
  exact hre

omit [MeasurableSpace E] [BorelSpace E] in
/-- Nested coordinate boxes `B₀₀ ⊂ B₀ ⊆ T` inside a set `T` with nonempty interior and a smooth
cutoff `χ` equal to `1` on `B₀₀` and supported in `B₀`. -/
private lemma exists_interior_box_cutoff {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ E = d) {T : Set E} (hT_int : (interior T).Nonempty) :
    ∃ (b : OrthonormalBasis (Fin d) ℝ E) (δ : ℝ), 0 < δ ∧
      ∃ (a₀ b₀ a₀₀ b₀₀ : Fin d → ℝ),
        (∀ j, a₀₀ j < b₀₀ j) ∧ (∀ j, b₀₀ j - a₀₀ j = 2 * δ) ∧
        (coordEquiv b ⁻¹' PeriodicBox.boxDomain a₀ b₀ ⊆ T) ∧
        (coordEquiv b ⁻¹' PeriodicBox.boxDomain a₀₀ b₀₀ ⊆ T) ∧
        ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
          (∀ x, (∀ j, a₀₀ j ≤ coordEquiv b x j ∧ coordEquiv b x j ≤ b₀₀ j) → χ x = 1) ∧
          (∀ x, χ x ≠ 0 → coordEquiv b x ∈ PeriodicBox.boxDomain a₀ b₀) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E |>.reindex (finCongr hd)
  obtain ⟨x₀, hx₀_int⟩ := hT_int
  obtain ⟨ρ, hρ_pos, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
  have hball_T : Metric.ball x₀ ρ ⊆ T := hball_sub.trans interior_subset
  let δ : ℝ := ρ / (4 * Real.sqrt d)
  have hδ_pos : 0 < δ := by positivity
  let a₀ : Fin d → ℝ := fun j ↦ coordEquiv b x₀ j - 2 * δ
  let b₀ : Fin d → ℝ := fun j ↦ coordEquiv b x₀ j + 2 * δ
  let a₀₀ : Fin d → ℝ := fun j ↦ coordEquiv b x₀ j - δ
  let b₀₀ : Fin d → ℝ := fun j ↦ coordEquiv b x₀ j + δ
  have hca : ∀ j, a₀ j < a₀₀ j := fun j ↦ by dsimp [a₀, a₀₀]; linarith
  have hcd : ∀ j, a₀₀ j ≤ b₀₀ j := fun j ↦ by dsimp [a₀₀, b₀₀]; linarith
  have hdb : ∀ j, b₀₀ j < b₀ j := fun j ↦ by dsimp [b₀₀, b₀]; linarith
  have hab₀₀ : ∀ j, a₀₀ j < b₀₀ j := fun j ↦ by dsimp [a₀₀, b₀₀]; linarith
  have hL₀₀_eq : ∀ j, b₀₀ j - a₀₀ j = 2 * δ := fun j ↦ by dsimp [a₀₀, b₀₀]; ring
  obtain ⟨χ, hχ_cd, hχ_cs, _, hχ_one, hχ_supp⟩ :=
    exists_box_cutoff b a₀ b₀ a₀₀ b₀₀ hca hcd hdb
  have hB₀_sub_T : coordEquiv b ⁻¹' PeriodicBox.boxDomain a₀ b₀ ⊆ T := by
    intro x hx
    refine hball_T ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖x - x₀‖ ^ 2 < ρ ^ 2 := by
      rw [norm_sq_eq_sum_coordEquiv_sq b]
      have hterm (j : Fin d) : (coordEquiv b (x - x₀) j) ^ 2 < (2 * δ) ^ 2 := by
        have hmem := (PeriodicBox.mem_boxDomain.mp hx) j
        rw [map_sub, Pi.sub_apply]
        dsimp [a₀, b₀] at hmem
        have habs : |coordEquiv b x j - coordEquiv b x₀ j| < 2 * δ :=
          abs_lt.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        simpa [sq_abs] using sq_lt_sq'
          (by linarith [abs_nonneg (coordEquiv b x j - coordEquiv b x₀ j)]) habs
      have hne_d : (Finset.univ : Finset (Fin d)).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      calc ∑ j : Fin d, (coordEquiv b (x - x₀) j) ^ 2
          < ∑ _j : Fin d, (2 * δ) ^ 2 := Finset.sum_lt_sum_of_nonempty hne_d fun j _ ↦ hterm j
        _ = (d : ℝ) * (2 * δ) ^ 2 := by simp
        _ = ρ ^ 2 / 4 := by
            dsimp [δ]
            have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
            field_simp [hsd]
            rw [Real.sq_sqrt hd_pos.le]; ring
        _ < ρ ^ 2 := by linarith [sq_pos_of_pos hρ_pos]
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hρ_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have hB₀₀_sub_T : coordEquiv b ⁻¹' PeriodicBox.boxDomain a₀₀ b₀₀ ⊆ T := by
    refine Subset.trans ?_ hB₀_sub_T
    intro x hx
    rw [Set.mem_preimage, PeriodicBox.mem_boxDomain] at hx ⊢
    intro j
    exact ⟨(hca j).trans (hx j).1, (hx j).2.trans (hdb j)⟩
  exact ⟨b, δ, hδ_pos, a₀, b₀, a₀₀, b₀₀, hab₀₀, hL₀₀_eq, hB₀_sub_T, hB₀₀_sub_T,
    χ, hχ_cd, hχ_cs, hχ_one, hχ_supp⟩

/-- **Lower Kolmogorov bound for `toLpCLM`**: `c * (n + 1) ^ (-s / d) ≤ d_n(toLpCLM)` for any
measurable set `T ⊆ E` with `(interior T).Nonempty` and `d / 2 < s` (`1 ≤ d`). -/
private lemma exists_kolmogorovNumber_toLpCLM_ge {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ E = d) {s : ℝ} [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    {T : Set E} (hT_int : (interior T).Nonempty) (hTm : MeasurableSet T) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      C * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) ≤
        ((toLpCLM (E := E) (s := s) hTm).kolmogorovNumber n : ℝ) := by
  have hs_d : (d : ℝ) / 2 < s := by rw [← hd]; exact Fact.out
  have hs0 : 0 ≤ s := PeriodicBox.nonneg_of_div_two_lt hs_d
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  obtain ⟨b, δ, hδ_pos, a₀, b₀, a₀₀, b₀₀, hab₀₀, hL₀₀_eq, _, hB₀₀_sub_T,
    χ, hχ_cd, hχ_cs, hχ_one, _⟩ := exists_interior_box_cutoff hd1 hd hT_int
  let L₀₀ : Fin d → ℝ := fun j ↦ b₀₀ j - a₀₀ j
  let V₀₀ : ℝ := PeriodicBox.boxVol L₀₀
  have hV₀₀_pos : 0 < V₀₀ := PeriodicBox.boxVol_pos L₀₀
  obtain ⟨C_tr, hC_tr_pos, h_tr⟩ := exists_norm_cutoff_trig_poly_le b hab₀₀ hχ_cd hχ_cs hs0
  let C_fq : ℝ := 1 + (d : ℝ) * (2 * π / (2 * δ)) ^ 2 * 4
  have hC_fq_pos : 0 < C_fq := by positivity
  let C_low : ℝ := Real.sqrt (V₀₀ / 2) / (C_tr * C_fq ^ (s / 2) * (2 : ℝ) ^ s)
  have hC_low_pos : 0 < C_low := by positivity
  refine ⟨C_low, hC_low_pos, fun n ↦ ?_⟩
  obtain ⟨M, A, hM_ge1, hM_pow, hM_le, hA_card, hA_pos, _, hA_freq⟩ :=
    exists_positive_mode_block hd1 hδ_pos hL₀₀_eq n
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_ge1
  let elem (k : A) : RealFracSobolevOn E s T :=
    mkCLM T (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E s
      (RealFracSobolev.ofCompactSupport (h_tr {k.1} (fun _ ↦ 1)).choose
        (h_tr {k.1} (fun _ ↦ 1)).choose_spec.choose))
  let Ψ : (A → ℝ) →ₗ[ℝ] RealFracSobolevOn E s T :=
    { toFun := fun c ↦ ∑ k : A, c k • elem k
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  let g_fun (c : A → ℝ) : E → ℝ := fun x ↦
    χ x * (∑ k : A, (c k : ℂ) * PeriodicBox.boxChar a₀₀ b₀₀ k.1 (coordEquiv b x)).re
  have hg_props (c : A → ℝ) :
      ContDiff ℝ (⊤ : ℕ∞) (g_fun c) ∧ HasCompactSupport (g_fun c) ∧
      ‖RealFracSobolev.ofCompactSupport (s := s)
          (h_tr A (fun k ↦ if hk : k ∈ A then (c ⟨k, hk⟩ : ℂ) else 0)).choose
          (h_tr A (fun k ↦ if hk : k ∈ A then (c ⟨k, hk⟩ : ℂ) else 0)).choose_spec.choose‖ ^ 2 ≤
        C_tr ^ 2 * C_fq ^ s * (M : ℝ) ^ (2 * s) * ∑ k : A, c k ^ 2 := by
    let c' : (Fin d → ℤ) → ℂ := fun k ↦ if hk : k ∈ A then (c ⟨k, hk⟩ : ℂ) else 0
    obtain ⟨hg_cd, hg_cs, hnorm_sq⟩ := h_tr A c'
    have hg_eq :
        (fun x ↦ χ x * (∑ k ∈ A, c' k * PeriodicBox.boxChar a₀₀ b₀₀ k (coordEquiv b x)).re) =
          g_fun c := by
      ext x
      congr 2
      rw [← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [c', k.2]
    refine ⟨hg_eq ▸ hg_cd, hg_eq ▸ hg_cs, ?_⟩
    have hfq_sum : ∑ k ∈ A, (1 + PeriodicBox.freqSq L₀₀ k) ^ s * ‖c' k‖ ^ 2 ≤
        C_fq ^ s * (M : ℝ) ^ (2 * s) * ∑ k : A, c k ^ 2 := by
      rw [← Finset.sum_coe_sort A, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hc'k : ‖c' k.1‖ ^ 2 = c k ^ 2 := by
        simp [c', k.2, Complex.norm_real, sq_abs]
      have hfq_rpow : (1 + PeriodicBox.freqSq L₀₀ k.1) ^ s ≤ C_fq ^ s * (M : ℝ) ^ (2 * s) := by
        calc (1 + PeriodicBox.freqSq L₀₀ k.1) ^ s
            ≤ (C_fq * (M : ℝ) ^ 2) ^ s :=
              Real.rpow_le_rpow (by linarith [PeriodicBox.freqSq_nonneg L₀₀ k.1]) (hA_freq k) hs0
          _ = C_fq ^ s * ((M : ℝ) ^ 2) ^ s := Real.mul_rpow hC_fq_pos.le (sq_nonneg _)
          _ = C_fq ^ s * (M : ℝ) ^ (2 * s) := by
              rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_mul hM_pos.le, Nat.cast_ofNat,
                mul_comm 2 s]
      rw [hc'k]
      calc (1 + PeriodicBox.freqSq L₀₀ k.1) ^ s * c k ^ 2
          ≤ (C_fq ^ s * (M : ℝ) ^ (2 * s)) * c k ^ 2 :=
            mul_le_mul_of_nonneg_right hfq_rpow (sq_nonneg _)
        _ = C_fq ^ s * (M : ℝ) ^ (2 * s) * c k ^ 2 := by ring
    exact hnorm_sq.trans ((mul_le_mul_of_nonneg_left hfq_sum (sq_nonneg C_tr)).trans_eq (by ring))
  let w_sob (c : A → ℝ) : RealFracSobolev E s :=
    RealFracSobolev.ofCompactSupport (hg_props c).1 (hg_props c).2.1
  have hΨ_eq_mk (c : A → ℝ) :
      Ψ c = mkCLM T (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E s (w_sob c)) := by
    ext x
    rw [mkCLM_apply, RealFracSobolevRKHS.coe_apply,
      RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ,
      RealFracSobolev.toZeroAtInftyCLM_ofCompactSupport]
    have hsum_val : (Ψ c) x = ∑ k : A, c k * (elem k) x := by
      dsimp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]
      clear hg_props w_sob
      induction (Finset.univ : Finset A) using Finset.induction_on with
      | empty => simp
      | insert k s' hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk, RKHS.coe_add, Pi.add_apply,
            RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
    rw [hsum_val]
    have helem (k : A) : elem k x =
        χ x.1 * (PeriodicBox.boxChar a₀₀ b₀₀ k.1 (coordEquiv b x.1)).re := by
      dsimp [elem]
      rw [mkCLM_apply, RealFracSobolevRKHS.coe_apply,
        RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ,
        RealFracSobolev.toZeroAtInftyCLM_ofCompactSupport]
      simp [Finset.sum_singleton, one_mul]
    simp_rw [helem]
    rw [show (∑ k : A, c k * (χ x.1 * (PeriodicBox.boxChar a₀₀ b₀₀ k.1 (coordEquiv b x.1)).re)) =
        χ x.1 * ∑ k : A, c k * (PeriodicBox.boxChar a₀₀ b₀₀ k.1 (coordEquiv b x.1)).re by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring]
    congr 1
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hΨ_norm_le (c : A → ℝ) :
      ‖Ψ c‖ ≤ C_tr * C_fq ^ (s / 2) * (M : ℝ) ^ s * Real.sqrt (∑ k : A, c k ^ 2) := by
    have h1 : ‖Ψ c‖ ≤ ‖w_sob c‖ := by
      rw [hΨ_eq_mk c, mkCLM_def]
      let K := RKHS.pullbackKer (RealFracSobolevRKHS E s) (Subtype.val : T → E)
      exact (K.mkQL.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (Submodule.norm_mkQL_le K)).trans_eq
          ((RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E s).norm_map (w_sob c)))
    have h2 : ‖w_sob c‖ ^ 2 ≤
        (C_tr * C_fq ^ (s / 2) * (M : ℝ) ^ s * Real.sqrt (∑ k : A, c k ^ 2)) ^ 2 := by
      have hsq : ‖w_sob c‖ ^ 2 ≤ C_tr ^ 2 * C_fq ^ s * (M : ℝ) ^ (2 * s) * ∑ k : A, c k ^ 2 := by
        have hp := (hg_props c).2.2
        have hw_eq : w_sob c = RealFracSobolev.ofCompactSupport (s := s)
            (h_tr A (fun k ↦ if hk : k ∈ A then (c ⟨k, hk⟩ : ℂ) else 0)).choose
            (h_tr A (fun k ↦ if hk : k ∈ A then (c ⟨k, hk⟩ : ℂ) else 0)).choose_spec.choose := by
          apply RealFracSobolev.toLp_injective
          refine Lp.ext ?_
          filter_upwards [RealFracSobolev.ofCompactSupport_toLp_ae (hg_props c).1 (hg_props c).2.1,
            RealFracSobolev.ofCompactSupport_toLp_ae
              (h_tr A (fun k ↦ if hk : k ∈ A then (c ⟨k, hk⟩ : ℂ) else 0)).choose
              (h_tr A (fun k ↦ if hk : k ∈ A then (c ⟨k, hk⟩ : ℂ) else 0)).choose_spec.choose]
            with x h1 h2
          rw [h1, h2]
          dsimp [g_fun]
          congr 2
          rw [← Finset.sum_coe_sort A]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [k.2]
        rwa [hw_eq]
      refine hsq.trans_eq ?_
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        ← Real.rpow_natCast (C_fq ^ (s / 2)) 2, ← Real.rpow_mul hC_fq_pos.le,
        ← Real.rpow_natCast ((M : ℝ) ^ s) 2, ← Real.rpow_mul hM_pos.le]
      congr 2
      · congr 1; ring_nf
      · ring_nf
    exact h1.trans ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2)
  have hL2_lb (c : A → ℝ) :
      V₀₀ / 2 * ∑ k : A, c k ^ 2 ≤ ‖toLpCLM (E := E) (s := s) hTm (Ψ c)‖ ^ 2 := by
    have hnorm_T : ‖toLpCLM (E := E) (s := s) hTm (Ψ c)‖ ^ 2 =
        ∫ x in T, (toLpCLM (E := E) (s := s) hTm (Ψ c) x) ^ 2 := by
      have hre := L2.inner_def (𝕜 := ℝ) (toLpCLM (E := E) (s := s) hTm (Ψ c))
        (toLpCLM (E := E) (s := s) hTm (Ψ c))
      rw [real_inner_self_eq_norm_sq] at hre
      rw [hre]
      refine integral_congr_ae ?_
      filter_upwards with x
      rw [RCLike.inner_apply, conj_trivial, ← sq]
    have htoLp_ae :
        (toLpCLM (E := E) (s := s) hTm (Ψ c) : E → ℝ) =ᵐ[volume.restrict T] g_fun c := by
      rw [hΨ_eq_mk c]
      filter_upwards [toLpCLM_mk_ae hTm (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E s (w_sob c)),
        ae_restrict_of_ae (RealFracSobolev.ofCompactSupport_toLp_ae
          (hg_props c).1 (hg_props c).2.1)] with x h1 h2
      rw [RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ] at h1
      exact h1.trans h2
    have hsq_ae :
        (fun x : E ↦ (toLpCLM (E := E) (s := s) hTm (Ψ c) x) ^ 2) =ᵐ[volume.restrict T]
          fun x ↦ g_fun c x ^ 2 :=
      htoLp_ae.mono fun x hx ↦ by dsimp only; rw [hx]
    have hg_int_E : Integrable (fun x : E ↦ g_fun c x ^ 2) volume :=
      ((hg_props c).1.continuous.pow 2).integrable_of_hasCompactSupport
        (by simpa [sq] using (hg_props c).2.1.mul_left (f := g_fun c))
    let e : E ≃ₜ (Fin d → ℝ) :=
      { toEquiv := (coordEquiv b).toEquiv
        continuous_toFun := continuous_coordEquiv b
        continuous_invFun := continuous_coordEquiv_symm b }
    have hmp := (measurePreserving_coordEquiv b).restrict_preimage_emb
      e.toMeasurableEquiv.measurableEmbedding (PeriodicBox.boxDomain a₀₀ b₀₀)
    let S_fun : (Fin d → ℝ) → ℝ := fun y ↦
      (∑ k : A, (c k : ℂ) * PeriodicBox.boxChar a₀₀ b₀₀ k.1 y).re ^ 2
    have hB_eq :
        (∫ x in coordEquiv b ⁻¹' PeriodicBox.boxDomain a₀₀ b₀₀, g_fun c x ^ 2) =
          ∫ y in PeriodicBox.boxDomain a₀₀ b₀₀, S_fun y := by
      have hcongr :
          (∫ x in coordEquiv b ⁻¹' PeriodicBox.boxDomain a₀₀ b₀₀, g_fun c x ^ 2) =
            ∫ x in coordEquiv b ⁻¹' PeriodicBox.boxDomain a₀₀ b₀₀, S_fun (coordEquiv b x) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem
          ((PeriodicBox.measurableSet_boxDomain a₀₀ b₀₀).preimage
            (continuous_coordEquiv b).measurable)] with x hx
        have hx1 : χ x = 1 := hχ_one x fun j ↦ by
          have := (PeriodicBox.mem_boxDomain.mp hx) j
          exact ⟨this.1.le, this.2.le⟩
        simp [g_fun, S_fun, hx1]
      rw [hcongr]
      exact hmp.integral_comp e.toMeasurableEquiv.measurableEmbedding S_fun
    calc V₀₀ / 2 * ∑ k : A, c k ^ 2
        = ∫ y in PeriodicBox.boxDomain a₀₀ b₀₀, S_fun y :=
          (integral_re_boxChar_sum_sq hab₀₀ A hA_pos c).symm
      _ = ∫ x in coordEquiv b ⁻¹' PeriodicBox.boxDomain a₀₀ b₀₀, g_fun c x ^ 2 :=
          hB_eq.symm
      _ ≤ ∫ x in T, g_fun c x ^ 2 :=
          setIntegral_mono_set hg_int_E.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall hB₀₀_sub_T)
      _ = ∫ x in T, (toLpCLM (E := E) (s := s) hTm (Ψ c) x) ^ 2 :=
          integral_congr_ae hsq_ae.symm
      _ = ‖toLpCLM (E := E) (s := s) hTm (Ψ c)‖ ^ 2 := hnorm_T.symm
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum0 : ∑ k : A, c k ^ 2 = 0 := by
      have hle := hL2_lb c
      rw [hc, map_zero, norm_zero, sq, mul_zero] at hle
      have hpos_v : 0 < V₀₀ / 2 := by positivity
      have hnn : 0 ≤ ∑ k : A, c k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    ext k
    have hsq0 : c k ^ 2 = 0 :=
      le_antisymm ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
        hsum0.le) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  let V : Submodule ℝ (RealFracSobolevOn E s T) := LinearMap.range Ψ
  have hV_rank : (n : Cardinal) < Module.rank ℝ V := by
    have hle := (LinearEquiv.ofInjective Ψ hΨ_inj).lift_rank_eq
    rw [rank_fun', Fintype.card_coe, Cardinal.lift_natCast, Cardinal.lift_id'] at hle
    rw [← hle, hA_card]
    exact_mod_cast (show n < M ^ d by exact_mod_cast hM_pow)
  let r_val : ℝ := C_low * ((n : ℝ) + 1) ^ (-s / (d : ℝ))
  have hr_pos : 0 < r_val := by positivity
  let r_nn : ℝ≥0 := ⟨r_val, hr_pos.le⟩
  have hcoerc : ∀ u ∈ V, (r_nn : ℝ) * ‖u‖ ≤ ‖toLpCLM (E := E) (s := s) hTm u‖ := by
    rintro _ ⟨c, rfl⟩
    have hM_s : (M : ℝ) ^ (-s) ≥ (2 : ℝ) ^ (-s) * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) := by
      have h1 : (M : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹) := hM_le
      calc (2 : ℝ) ^ (-s) * ((n : ℝ) + 1) ^ (-s / (d : ℝ))
          = (2 * ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹)) ^ (-s) := by
            rw [Real.mul_rpow (by norm_num) (by positivity),
              ← Real.rpow_mul (by positivity)]
            congr 2; ring
        _ ≤ (M : ℝ) ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos hM_pos h1 (by linarith)
    have h1 : Real.sqrt (V₀₀ / 2) * Real.sqrt (∑ k : A, c k ^ 2) ≤
        ‖toLpCLM (E := E) (s := s) hTm (Ψ c)‖ := by
      have hsq : (Real.sqrt (V₀₀ / 2) * Real.sqrt (∑ k : A, c k ^ 2)) ^ 2 ≤
          ‖toLpCLM (E := E) (s := s) hTm (Ψ c)‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        exact hL2_lb c
      exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq
    have h2 : (r_nn : ℝ) * ‖Ψ c‖ ≤ Real.sqrt (V₀₀ / 2) * Real.sqrt (∑ k : A, c k ^ 2) := by
      have hC_eq : r_val * (C_tr * C_fq ^ (s / 2) * (M : ℝ) ^ s) =
          Real.sqrt (V₀₀ / 2) *
            ((2 : ℝ) ^ (-s) * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) * (M : ℝ) ^ s) := by
        dsimp [r_val, C_low]
        have : C_tr * C_fq ^ (s / 2) * (2 : ℝ) ^ s ≠ 0 := by positivity
        rw [show (2 : ℝ) ^ (-s) = ((2 : ℝ) ^ s)⁻¹ from Real.rpow_neg zero_le_two s]
        field_simp [this]
      have hM_mul : (2 : ℝ) ^ (-s) * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) * (M : ℝ) ^ s ≤ 1 := by
        calc (2 : ℝ) ^ (-s) * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) * (M : ℝ) ^ s
            ≤ (M : ℝ) ^ (-s) * (M : ℝ) ^ s := by gcongr
          _ = 1 := by rw [← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero]
      calc (r_nn : ℝ) * ‖Ψ c‖
          ≤ r_val * (C_tr * C_fq ^ (s / 2) * (M : ℝ) ^ s * Real.sqrt (∑ k : A, c k ^ 2)) :=
            mul_le_mul_of_nonneg_left (hΨ_norm_le c) hr_pos.le
        _ = (r_val * (C_tr * C_fq ^ (s / 2) * (M : ℝ) ^ s)) *
              Real.sqrt (∑ k : A, c k ^ 2) := by ring
        _ = Real.sqrt (V₀₀ / 2) * ((2 : ℝ) ^ (-s) * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) * (M : ℝ) ^ s) *
              Real.sqrt (∑ k : A, c k ^ 2) := by rw [hC_eq]
        _ ≤ Real.sqrt (V₀₀ / 2) * 1 * Real.sqrt (∑ k : A, c k ^ 2) := by
            gcongr
        _ = Real.sqrt (V₀₀ / 2) * Real.sqrt (∑ k : A, c k ^ 2) := by ring
    exact h2.trans h1
  have hbn := (toLpCLM (E := E) (s := s) hTm).le_bernsteinNumber hV_rank hcoerc
  exact NNReal.coe_le_coe.mpr
    (hbn.trans ((toLpCLM (E := E) (s := s) hTm).bernsteinNumber_le_kolmogorovNumber n))

/-- **Lower Kolmogorov bound for `embCLM`**: `c * (n + 1) ^ (-(s - r) / d) ≤ d_n(embCLM)` for any
set `T ⊆ E` with `(interior T).Nonempty` and `d / 2 < r < s` (`1 ≤ d`). -/
private lemma exists_kolmogorovNumber_embCLM_ge {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ E = d) {r s : ℝ}
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < r)] [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    (hrs : r < s) {T : Set E} (hT_int : (interior T).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      C * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) ≤
        ((embCLM (E := E) (r := r) (s := s) T hrs.le).kolmogorovNumber n : ℝ) := by
  have hr_d : (d : ℝ) / 2 < r := by rw [← hd]; exact Fact.out
  have hs_d : (d : ℝ) / 2 < s := by rw [← hd]; exact Fact.out
  have hr0 : 0 ≤ r := PeriodicBox.nonneg_of_div_two_lt hr_d
  have hs0 : 0 ≤ s := PeriodicBox.nonneg_of_div_two_lt hs_d
  have hsr0 : 0 ≤ s - r := sub_nonneg.mpr hrs.le
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  obtain ⟨b, δ, hδ_pos, a₀, b₀, a₀₀, b₀₀, hab₀₀, hL₀₀_eq, hB₀_sub_T, hB₀₀_sub_T,
    χ, hχ_cd, hχ_cs, hχ_one, hχ_supp⟩ := exists_interior_box_cutoff hd1 hd hT_int
  let L₀₀ : Fin d → ℝ := fun j ↦ b₀₀ j - a₀₀ j
  let V₀₀ : ℝ := PeriodicBox.boxVol L₀₀
  have hV₀₀_pos : 0 < V₀₀ := PeriodicBox.boxVol_pos L₀₀
  obtain ⟨C_tr, hC_tr_pos, h_tr⟩ := exists_norm_cutoff_trig_poly_le b hab₀₀ hχ_cd hχ_cs hs0
  obtain ⟨C_neg, hC_neg_pos, h_neg⟩ :=
    exists_integral_jb_mul_fourier_cutoff_trig_poly_le b hab₀₀ hχ_cd hχ_cs (-r)
  set C_fq : ℝ := 1 + (d : ℝ) * (2 * π / (2 * δ)) ^ 2 * 4
  have hC_fq_pos : 0 < C_fq := by positivity
  set c_lat : ℝ := min 1 ((PeriodicBox.safeLen (2 * δ))⁻¹ ^ 2)
  have hc_lat_pos : 0 < c_lat := by
    have := PeriodicBox.safeLen_pos (2 * δ)
    positivity
  set C_low : ℝ := (V₀₀ / 2) /
    ((2 : ℝ) ^ (r / 2) * C_neg * c_lat ^ (-r / 2) * C_tr * C_fq ^ (s / 2) * (2 : ℝ) ^ (s - r))
  have hC_low_pos : 0 < C_low := by positivity
  refine ⟨C_low, hC_low_pos, fun n ↦ ?_⟩
  obtain ⟨M, A, hM_ge1, hM_pow, hM_le, hA_card, hA_pos, hA_mem, hA_freq⟩ :=
    exists_positive_mode_block hd1 hδ_pos hL₀₀_eq n
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_ge1
  have hA_lat (k : A) : c_lat * (M : ℝ) ^ 2 ≤ 1 + ‖latticeFreq b L₀₀ k.1‖ ^ 2 := by
    let j₀ : Fin d := ⟨0, by omega⟩
    have hkj₀ : (M : ℝ) ≤ (k.1 j₀ : ℝ) := by exact_mod_cast (hA_mem k.1 k.2 j₀).1
    have hcomp_sq : (PeriodicBox.safeLen (2 * δ))⁻¹ ^ 2 * (M : ℝ) ^ 2 ≤
        (coordEquiv b (latticeFreq b L₀₀ k.1) j₀) ^ 2 := by
      have hLj₀ : L₀₀ j₀ = 2 * δ := hL₀₀_eq j₀
      rw [coordEquiv_latticeFreq, hLj₀, div_eq_inv_mul, mul_pow]
      have : (M : ℝ) ^ 2 ≤ (k.1 j₀ : ℝ) ^ 2 := pow_le_pow_left₀ hM_pos.le hkj₀ 2
      gcongr
    have hnorm_sq :
        (coordEquiv b (latticeFreq b L₀₀ k.1) j₀) ^ 2 ≤ ‖latticeFreq b L₀₀ k.1‖ ^ 2 := by
      rw [norm_sq_eq_sum_coordEquiv_sq b]
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
    have hmin : c_lat ≤ (PeriodicBox.safeLen (2 * δ))⁻¹ ^ 2 := min_le_right _ _
    have h1 : c_lat * (M : ℝ) ^ 2 ≤ (PeriodicBox.safeLen (2 * δ))⁻¹ ^ 2 * (M : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
    linarith [show (0 : ℝ) ≤ 1 from zero_le_one]
  let elem (k : A) : RealFracSobolevOn E s T :=
    mkCLM T (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E s
      (RealFracSobolev.ofCompactSupport (h_tr {k.1} (fun _ ↦ 1)).choose
        (h_tr {k.1} (fun _ ↦ 1)).choose_spec.choose))
  let Ψ : (A → ℝ) →ₗ[ℝ] RealFracSobolevOn E s T :=
    { toFun := fun c ↦ ∑ k : A, c k • elem k
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  let g_fun (c : A → ℝ) : E → ℝ := fun x ↦
    χ x * (∑ k : A, (c k : ℂ) * PeriodicBox.boxChar a₀₀ b₀₀ k.1 (coordEquiv b x)).re
  have hg_props (c : A → ℝ) :
      ContDiff ℝ (⊤ : ℕ∞) (g_fun c) ∧ HasCompactSupport (g_fun c) ∧
      ‖RealFracSobolev.ofCompactSupport (s := s)
          (h_tr A (fun k ↦ if hk : k ∈ A then (c ⟨k, hk⟩ : ℂ) else 0)).choose
          (h_tr A (fun k ↦ if hk : k ∈ A then (c ⟨k, hk⟩ : ℂ) else 0)).choose_spec.choose‖ ^ 2 ≤
        C_tr ^ 2 * C_fq ^ s * (M : ℝ) ^ (2 * s) * ∑ k : A, c k ^ 2 := by
    let c' : (Fin d → ℤ) → ℂ := fun k ↦ if hk : k ∈ A then (c ⟨k, hk⟩ : ℂ) else 0
    obtain ⟨hg_cd, hg_cs, hnorm_sq⟩ := h_tr A c'
    have hg_eq :
        (fun x ↦ χ x * (∑ k ∈ A, c' k * PeriodicBox.boxChar a₀₀ b₀₀ k (coordEquiv b x)).re) =
          g_fun c := by
      ext x
      congr 2
      rw [← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [c', k.2]
    refine ⟨hg_eq ▸ hg_cd, hg_eq ▸ hg_cs, ?_⟩
    have hfq_sum : ∑ k ∈ A, (1 + PeriodicBox.freqSq L₀₀ k) ^ s * ‖c' k‖ ^ 2 ≤
        C_fq ^ s * (M : ℝ) ^ (2 * s) * ∑ k : A, c k ^ 2 := by
      rw [← Finset.sum_coe_sort A, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hc'k : ‖c' k.1‖ ^ 2 = c k ^ 2 := by
        simp [c', k.2, Complex.norm_real, sq_abs]
      have hfq_rpow : (1 + PeriodicBox.freqSq L₀₀ k.1) ^ s ≤ C_fq ^ s * (M : ℝ) ^ (2 * s) := by
        calc (1 + PeriodicBox.freqSq L₀₀ k.1) ^ s
            ≤ (C_fq * (M : ℝ) ^ 2) ^ s :=
              Real.rpow_le_rpow (by linarith [PeriodicBox.freqSq_nonneg L₀₀ k.1]) (hA_freq k) hs0
          _ = C_fq ^ s * ((M : ℝ) ^ 2) ^ s := Real.mul_rpow hC_fq_pos.le (sq_nonneg _)
          _ = C_fq ^ s * (M : ℝ) ^ (2 * s) := by
              rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_mul hM_pos.le, Nat.cast_ofNat,
                mul_comm 2 s]
      rw [hc'k]
      calc (1 + PeriodicBox.freqSq L₀₀ k.1) ^ s * c k ^ 2
          ≤ (C_fq ^ s * (M : ℝ) ^ (2 * s)) * c k ^ 2 :=
            mul_le_mul_of_nonneg_right hfq_rpow (sq_nonneg _)
        _ = C_fq ^ s * (M : ℝ) ^ (2 * s) * c k ^ 2 := by ring
    exact hnorm_sq.trans ((mul_le_mul_of_nonneg_left hfq_sum (sq_nonneg C_tr)).trans_eq (by ring))
  let w_sob (c : A → ℝ) : RealFracSobolev E s :=
    RealFracSobolev.ofCompactSupport (hg_props c).1 (hg_props c).2.1
  have hΨ_eq_mk (c : A → ℝ) :
      Ψ c = mkCLM T (RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E s (w_sob c)) := by
    ext x
    rw [mkCLM_apply, RealFracSobolevRKHS.coe_apply,
      RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ,
      RealFracSobolev.toZeroAtInftyCLM_ofCompactSupport]
    have hsum_val : (Ψ c) x = ∑ k : A, c k * (elem k) x := by
      dsimp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]
      clear hg_props w_sob
      induction (Finset.univ : Finset A) using Finset.induction_on with
      | empty => simp
      | insert k s' hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk, RKHS.coe_add, Pi.add_apply,
            RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, ih]
    rw [hsum_val]
    have helem (k : A) :
        elem k x = χ x.1 * (PeriodicBox.boxChar a₀₀ b₀₀ k.1 (coordEquiv b x.1)).re := by
      dsimp [elem]
      rw [mkCLM_apply, RealFracSobolevRKHS.coe_apply,
        RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ,
        RealFracSobolev.toZeroAtInftyCLM_ofCompactSupport]
      simp [Finset.sum_singleton, one_mul]
    simp_rw [helem]
    rw [show (∑ k : A, c k * (χ x.1 * (PeriodicBox.boxChar a₀₀ b₀₀ k.1 (coordEquiv b x.1)).re)) =
        χ x.1 * ∑ k : A, c k * (PeriodicBox.boxChar a₀₀ b₀₀ k.1 (coordEquiv b x.1)).re by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring]
    congr 1
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hΨ_norm_le (c : A → ℝ) :
      ‖Ψ c‖ ≤ C_tr * C_fq ^ (s / 2) * (M : ℝ) ^ s * Real.sqrt (∑ k : A, c k ^ 2) := by
    have h1 : ‖Ψ c‖ ≤ ‖w_sob c‖ := by
      rw [hΨ_eq_mk c, mkCLM_def]
      let K := RKHS.pullbackKer (RealFracSobolevRKHS E s) (Subtype.val : T → E)
      exact (K.mkQL.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (Submodule.norm_mkQL_le K)).trans_eq
          ((RealFracSobolevRKHS.ofRealFracSobolevₗᵢ E s).norm_map (w_sob c)))
    have h2 : ‖w_sob c‖ ^ 2 ≤
        (C_tr * C_fq ^ (s / 2) * (M : ℝ) ^ s * Real.sqrt (∑ k : A, c k ^ 2)) ^ 2 := by
      have hsq : ‖w_sob c‖ ^ 2 ≤ C_tr ^ 2 * C_fq ^ s * (M : ℝ) ^ (2 * s) * ∑ k : A, c k ^ 2 := by
        have hp := (hg_props c).2.2
        have hw_eq : w_sob c = RealFracSobolev.ofCompactSupport (s := s)
            (h_tr A (fun k ↦ if hk : k ∈ A then (c ⟨k, hk⟩ : ℂ) else 0)).choose
            (h_tr A (fun k ↦ if hk : k ∈ A then (c ⟨k, hk⟩ : ℂ) else 0)).choose_spec.choose := by
          apply RealFracSobolev.toLp_injective
          refine Lp.ext ?_
          filter_upwards [RealFracSobolev.ofCompactSupport_toLp_ae (hg_props c).1 (hg_props c).2.1,
            RealFracSobolev.ofCompactSupport_toLp_ae
              (h_tr A (fun k ↦ if hk : k ∈ A then (c ⟨k, hk⟩ : ℂ) else 0)).choose
              (h_tr A (fun k ↦ if hk : k ∈ A then (c ⟨k, hk⟩ : ℂ) else 0)).choose_spec.choose]
            with x h1 h2
          rw [h1, h2]
          dsimp [g_fun]
          congr 2
          rw [← Finset.sum_coe_sort A]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [k.2]
        rwa [hw_eq]
      refine hsq.trans_eq ?_
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        ← Real.rpow_natCast (C_fq ^ (s / 2)) 2, ← Real.rpow_mul hC_fq_pos.le,
        ← Real.rpow_natCast ((M : ℝ) ^ s) 2, ← Real.rpow_mul hM_pos.le]
      congr 2
      · congr 1; ring_nf
      · ring_nf
    exact h1.trans ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2)
  have hg_L2_lb (c : A → ℝ) : V₀₀ / 2 * ∑ k : A, c k ^ 2 ≤ ∫ x : E, g_fun c x ^ 2 := by
    have hg_int_E : Integrable (fun x : E ↦ g_fun c x ^ 2) volume :=
      ((hg_props c).1.continuous.pow 2).integrable_of_hasCompactSupport
        (by simpa [sq] using (hg_props c).2.1.mul_left (f := g_fun c))
    let e : E ≃ₜ (Fin d → ℝ) :=
      { toEquiv := (coordEquiv b).toEquiv
        continuous_toFun := continuous_coordEquiv b
        continuous_invFun := continuous_coordEquiv_symm b }
    have hmp := (measurePreserving_coordEquiv b).restrict_preimage_emb
      e.toMeasurableEquiv.measurableEmbedding (PeriodicBox.boxDomain a₀₀ b₀₀)
    let S_fun : (Fin d → ℝ) → ℝ := fun y ↦
      (∑ k : A, (c k : ℂ) * PeriodicBox.boxChar a₀₀ b₀₀ k.1 y).re ^ 2
    have hB_eq : (∫ x in coordEquiv b ⁻¹' PeriodicBox.boxDomain a₀₀ b₀₀, g_fun c x ^ 2) =
        ∫ y in PeriodicBox.boxDomain a₀₀ b₀₀, S_fun y := by
      have hcongr : (∫ x in coordEquiv b ⁻¹' PeriodicBox.boxDomain a₀₀ b₀₀, g_fun c x ^ 2) =
          ∫ x in coordEquiv b ⁻¹' PeriodicBox.boxDomain a₀₀ b₀₀, S_fun (coordEquiv b x) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem ((PeriodicBox.measurableSet_boxDomain a₀₀ b₀₀).preimage
          (continuous_coordEquiv b).measurable)] with x hx
        have hx1 : χ x = 1 := hχ_one x fun j ↦ by
          have := (PeriodicBox.mem_boxDomain.mp hx) j
          exact ⟨this.1.le, this.2.le⟩
        simp [g_fun, S_fun, hx1]
      rw [hcongr]
      exact hmp.integral_comp e.toMeasurableEquiv.measurableEmbedding S_fun
    calc V₀₀ / 2 * ∑ k : A, c k ^ 2
        = ∫ y in PeriodicBox.boxDomain a₀₀ b₀₀, S_fun y :=
          (integral_re_boxChar_sum_sq hab₀₀ A hA_pos c).symm
      _ = ∫ x in coordEquiv b ⁻¹' PeriodicBox.boxDomain a₀₀ b₀₀, g_fun c x ^ 2 := hB_eq.symm
      _ ≤ ∫ x : E, g_fun c x ^ 2 :=
          setIntegral_le_integral hg_int_E (.of_forall fun _ ↦ sq_nonneg _)
  have h_emb_lb (c : A → ℝ) :
      V₀₀ / 2 * ∑ k : A, c k ^ 2 ≤
        (2 : ℝ) ^ (r / 2) * ‖embCLM (E := E) (r := r) (s := s) T hrs.le (Ψ c)‖ *
          (C_neg * c_lat ^ (-r / 2) * (M : ℝ) ^ (-r) * Real.sqrt (∑ k : A, c k ^ 2)) := by
    let u : RealFracSobolevOn E r T := embCLM (E := E) (r := r) (s := s) T hrs.le (Ψ c)
    let h_rkhs : RealFracSobolevRKHS E r := minNormExtCLM T u
    let h : RealFracSobolev E r := h_rkhs.toSobolev
    have hh_norm : ‖h‖ = ‖u‖ := by
      dsimp [h, h_rkhs]
      rw [RealFracSobolevRKHS.norm_toSobolev, norm_minNormExtCLM]
    have hg_eq_on_supp : ∀ x : E, g_fun c x ≠ 0 → x ∈ T := fun x hx ↦ by
      have hχne : χ x ≠ 0 := fun h0 ↦ hx (by simp [g_fun, h0])
      exact hB₀_sub_T (hχ_supp x hχne)
    have hrE : (Module.finrank ℝ E : ℝ) / 2 < r := by rw [hd]; exact hr_d
    have hsE : (Module.finrank ℝ E : ℝ) / 2 < s := by rw [hd]; exact hs_d
    have hh_val (x : T) : RealFracSobolev.toZeroAtInftyCLM hrE h x.1 = g_fun c x.1 := by
      have h1 : RealFracSobolev.toZeroAtInftyCLM hrE h x.1 = u x := by
        simpa [h, h_rkhs, RealFracSobolevRKHS.coe_apply] using minNormExtCLM_apply T u x
      have h2 : u x = (Ψ c) x := embCLM_apply T hrs.le (Ψ c) x
      have h3 : (Ψ c) x = g_fun c x.1 := by
        rw [hΨ_eq_mk c, mkCLM_apply, RealFracSobolevRKHS.coe_apply,
          RealFracSobolevRKHS.toSobolev_ofRealFracSobolevₗᵢ,
          RealFracSobolev.toZeroAtInftyCLM_ofCompactSupport]
      exact h1.trans (h2.trans h3)
    have h_int_eq : (∫ x : E, g_fun c x ^ 2) = ∫ x : E, h.toLp x * g_fun c x := by
      have hg_int2 : Integrable (fun x : E ↦ g_fun c x ^ 2) volume :=
        ((hg_props c).1.continuous.pow 2).integrable_of_hasCompactSupport
          (by simpa [sq] using (hg_props c).2.1.mul_left (f := g_fun c))
      have hhg_int : Integrable (fun x : E ↦ h.toLp x * g_fun c x) volume := by
        have hg_m2 : MemLp (g_fun c) 2 volume :=
          (hg_props c).1.continuous.memLp_of_hasCompactSupport (hg_props c).2.1
        exact (Lp.memLp h.toLp).integrable_mul hg_m2
      refine integral_congr_ae ?_
      filter_upwards [RealFracSobolev.toLp_ae_eq_toZeroAtInftyCLM hrE h] with x hx
      by_cases hxT : x ∈ T
      · rw [hx, hh_val ⟨x, hxT⟩, sq]
      · have hg0 : g_fun c x = 0 := by
          by_contra hne
          exact hxT (hg_eq_on_supp x hne)
        simp [hg0]
    let c' : (Fin d → ℤ) → ℂ := fun k ↦ if hk : k ∈ A then (c ⟨k, hk⟩ : ℂ) else 0
    obtain ⟨hg_cd', hg_cs', hint_neg, hneg_le⟩ := h_neg A c'
    have hg_eq' :
        (fun x ↦ χ x * (∑ k ∈ A, c' k * PeriodicBox.boxChar a₀₀ b₀₀ k (coordEquiv b x)).re) =
          g_fun c := by
      ext x
      congr 2
      rw [← Finset.sum_coe_sort A]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [c', k.2]
    rw [hg_eq'] at hint_neg hneg_le
    have hL₀₀_def : (fun j ↦ b₀₀ j - a₀₀ j) = L₀₀ := rfl
    rw [hL₀₀_def] at hneg_le
    have hg_C_int : Integrable (fun x : E ↦ (g_fun c x : ℂ)) volume :=
      (Complex.ofRealCLM.continuous.comp (hg_props c).1.continuous).integrable_of_hasCompactSupport
        ((hg_props c).2.1.comp_left Complex.ofReal_zero)
    have hg_C_m2 : MemLp (fun x : E ↦ (g_fun c x : ℂ)) 2 volume :=
      (Complex.ofRealCLM.continuous.comp (hg_props c).1.continuous).memLp_of_hasCompactSupport
        ((hg_props c).2.1.comp_left Complex.ofReal_zero)
    have hplan := (Lp.fourierTransformₗᵢ E ℂ).inner_map_map
      (Complex.ofRealCLM.compLp h.toLp) (hg_C_m2.toLp (fun x ↦ (g_fun c x : ℂ)))
    have hlhs : ⟪Complex.ofRealCLM.compLp h.toLp, hg_C_m2.toLp (fun x ↦ (g_fun c x : ℂ))⟫_ℂ =
        ((∫ x : E, h.toLp x * g_fun c x : ℝ) : ℂ) := by
      rw [L2.inner_def]
      have hre_int : (∫ x : E, ((h.toLp x * g_fun c x : ℝ) : ℂ)) =
          ((∫ x : E, h.toLp x * g_fun c x : ℝ) : ℂ) := by
        have hhg_int : Integrable (fun x : E ↦ h.toLp x * g_fun c x) volume :=
          (Lp.memLp h.toLp).integrable_mul
            ((hg_props c).1.continuous.memLp_of_hasCompactSupport (hg_props c).2.1 (p := 2))
        exact Complex.ofRealCLM.integral_comp_comm hhg_int
      rw [← hre_int]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp h.toLp, hg_C_m2.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply']
      simp only [Complex.ofRealCLM_apply, Complex.conj_ofReal]
      push_cast; ring
    have hrhs : ⟪(Lp.fourierTransformₗᵢ E ℂ) (Complex.ofRealCLM.compLp h.toLp),
          (Lp.fourierTransformₗᵢ E ℂ) (hg_C_m2.toLp (fun x ↦ (g_fun c x : ℂ)))⟫_ℂ =
        ∫ ξ : E, starRingEnd ℂ (h.fourierLp ξ) * 𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MeasureTheory.Integrable.coeFn_fourier_toLp hg_C_int hg_C_m2] with ξ hξ
      have hft : (Lp.fourierTransformₗᵢ E ℂ) (Complex.ofRealCLM.compLp h.toLp) = h.fourierLp :=
        h.fourierLp_def.symm
      rw [hft, RCLike.inner_apply']
      change starRingEnd ℂ (h.fourierLp ξ) *
        (𝓕 (hg_C_m2.toLp (fun x ↦ (g_fun c x : ℂ))) : Lp ℂ 2 (volume : Measure E)) ξ = _
      rw [hξ]
    have hnorm_inner :
        ‖∫ ξ : E, starRingEnd ℂ (h.fourierLp ξ) * 𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖ ≤
          ‖h.toBessel‖ * Real.sqrt
            (∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ (-r) * ‖𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖ ^ 2) := by
      have hbes_eq : ‖h.toBessel‖ ^ 2 =
          ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ r * ‖h.fourierLp ξ‖ ^ 2 := by
        have hnorm_sq : ‖(𝓕 h.toBessel.toLp : Lp ℂ 2 (volume : Measure E))‖ ^ 2 =
            ∫ ξ : E, ‖(𝓕 h.toBessel.toLp : Lp ℂ 2 (volume : Measure E)) ξ‖ ^ 2 := by
          have hre := congrArg Complex.re
            (L2.inner_def (𝓕 h.toBessel.toLp) (𝓕 h.toBessel.toLp))
          rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, RCLike.re_eq_complex_re] at hre
          rw [hre, ← Complex.reCLM_apply,
            ← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          simp [← Complex.ofReal_pow]
        rw [← BesselPotentialSpace.norm_fourier_toLp_eq, hnorm_sq]
        refine integral_congr_ae ?_
        filter_upwards [RealFracSobolev.fourier_toBessel_toLp_ae h] with ξ h1
        rw [h1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          mul_pow, rpow_half_sq' (by positivity)]
      have hbes_int : Integrable (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ r * ‖h.fourierLp ξ‖ ^ 2) volume := by
        refine (Lp.memLp (𝓕 h.toBessel.toLp)).integrable_norm_pow two_ne_zero |>.congr ?_
        filter_upwards [RealFracSobolev.fourier_toBessel_toLp_ae h] with ξ h1
        rw [h1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          mul_pow, rpow_half_sq' (by positivity)]
      let f₁ : E → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (r / 2) * ‖h.fourierLp ξ‖
      let f₂ : E → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ (-r / 2) * ‖𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖
      have hf₁_sq : Integrable (fun ξ : E ↦ f₁ ξ ^ 2) volume :=
        hbes_int.congr (.of_forall fun ξ ↦ by
          dsimp [f₁]; rw [mul_pow, rpow_half_sq' (by positivity)])
      have hf₂_sq : Integrable (fun ξ : E ↦ f₂ ξ ^ 2) volume :=
        hint_neg.congr (.of_forall fun ξ ↦ by
          dsimp [f₂]; rw [mul_pow, rpow_half_sq' (by positivity)])
      have hf₁f₂_eq (ξ : E) : ‖starRingEnd ℂ (h.fourierLp ξ) * 𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖ =
          f₁ ξ * f₂ ξ := by
        rw [norm_mul, Complex.norm_conj]
        dsimp [f₁, f₂]
        have hmul1 : (1 + ‖ξ‖ ^ 2) ^ (r / 2) * (1 + ‖ξ‖ ^ 2) ^ (-r / 2) = 1 := by
          rw [← Real.rpow_add (by positivity), show r / 2 + -r / 2 = 0 by ring, Real.rpow_zero]
        calc ‖h.fourierLp ξ‖ * ‖𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖
            = 1 * ‖h.fourierLp ξ‖ * ‖𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖ := by rw [one_mul]
          _ = ((1 + ‖ξ‖ ^ 2) ^ (r / 2) * (1 + ‖ξ‖ ^ 2) ^ (-r / 2)) *
                ‖h.fourierLp ξ‖ * ‖𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖ := by rw [hmul1]
          _ = ((1 + ‖ξ‖ ^ 2) ^ (r / 2) * ‖h.fourierLp ξ‖) *
                ((1 + ‖ξ‖ ^ 2) ^ (-r / 2) * ‖𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖) := by ring
      have hf₁f₂_int : Integrable (fun ξ : E ↦ f₁ ξ * f₂ ξ) volume := by
        have hdom : Integrable (fun ξ : E ↦ (1 / 2 : ℝ) * (f₁ ξ ^ 2 + f₂ ξ ^ 2)) volume :=
          (hf₁_sq.add hf₂_sq).const_mul _
        refine hdom.mono' ?_ (.of_forall fun ξ ↦ ?_)
        · exact ((continuous_jb_rpow' (r / 2)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable h.fourierLp).norm).mul
            ((continuous_jb_rpow' (-r / 2)).aestronglyMeasurable.mul
              (MeasureTheory.Integrable.continuous_fourier hg_C_int).norm.aestronglyMeasurable)
        · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by positivity))]
          nlinarith [sq_nonneg (f₁ ξ - f₂ ξ)]
      have hcs := sq_integral_mul_le' hf₁_sq hf₂_sq hf₁f₂_int
      have hcs_sqrt : ∫ ξ : E, f₁ ξ * f₂ ξ ≤
          Real.sqrt (∫ ξ : E, f₁ ξ ^ 2) * Real.sqrt (∫ ξ : E, f₂ ξ ^ 2) := by
        have h1 : (∫ ξ : E, f₁ ξ * f₂ ξ) ^ 2 ≤ (Real.sqrt (∫ ξ : E, f₁ ξ ^ 2) *
            Real.sqrt (∫ ξ : E, f₂ ξ ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact hcs
        have hnn : 0 ≤ ∫ ξ : E, f₁ ξ * f₂ ξ :=
          integral_nonneg fun ξ ↦ mul_nonneg (by positivity) (by positivity)
        exact (pow_le_pow_iff_left₀ hnn (by positivity) two_ne_zero).1 h1
      have hI₁ : Real.sqrt (∫ ξ : E, f₁ ξ ^ 2) = ‖h.toBessel‖ := by
        have hsq : (∫ ξ : E, f₁ ξ ^ 2) = ‖h.toBessel‖ ^ 2 := by
          rw [hbes_eq]
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          dsimp [f₁]
          rw [mul_pow, rpow_half_sq' (by positivity)]
        rw [hsq, Real.sqrt_sq (norm_nonneg _)]
      have hI₂ : Real.sqrt (∫ ξ : E, f₂ ξ ^ 2) =
          Real.sqrt (∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ (-r) * ‖𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖ ^ 2) := by
        congr 1
        refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
        dsimp [f₂]
        rw [mul_pow, rpow_half_sq' (by positivity)]
      calc ‖∫ ξ : E, starRingEnd ℂ (h.fourierLp ξ) * 𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖
          ≤ ∫ ξ : E, ‖starRingEnd ℂ (h.fourierLp ξ) * 𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ ξ : E, f₁ ξ * f₂ ξ := integral_congr_ae (.of_forall hf₁f₂_eq)
        _ ≤ Real.sqrt (∫ ξ : E, f₁ ξ ^ 2) * Real.sqrt (∫ ξ : E, f₂ ξ ^ 2) := hcs_sqrt
        _ = ‖h.toBessel‖ * Real.sqrt
              (∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ (-r) * ‖𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖ ^ 2) := by
            rw [hI₁, hI₂]
    have hbes_le : ‖h.toBessel‖ ≤ (2 : ℝ) ^ (r / 2) * ‖u‖ := by
      have hle := RealFracSobolev.norm_toBessel_le hr0 h
      calc ‖h.toBessel‖ = (2 : ℝ) ^ (r / 2) * ((2 : ℝ) ^ (-r / 2) * ‖h.toBessel‖) := by
            rw [← mul_assoc, show -r / 2 = -(r / 2) by ring, Real.rpow_neg zero_le_two,
              mul_inv_cancel₀ (by positivity), one_mul]
        _ ≤ (2 : ℝ) ^ (r / 2) * ‖h‖ := by gcongr
        _ = (2 : ℝ) ^ (r / 2) * ‖u‖ := by rw [hh_norm]
    have hneg_sq :
        (∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ (-r) * ‖𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖ ^ 2) ≤
          (C_neg * c_lat ^ (-r / 2) * (M : ℝ) ^ (-r)) ^ 2 * ∑ k : A, c k ^ 2 := by
      have hlat_sum : ∑ k ∈ A, (1 + ‖latticeFreq b L₀₀ k‖ ^ 2) ^ (-r) * ‖c' k‖ ^ 2 ≤
          (c_lat ^ (-r / 2) * (M : ℝ) ^ (-r)) ^ 2 * ∑ k : A, c k ^ 2 := by
        rw [← Finset.sum_coe_sort A, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hc'k : ‖c' k.1‖ ^ 2 = c k ^ 2 := by
          simp [c', k.2, Complex.norm_real, sq_abs]
        have hlat_rpow : (1 + ‖latticeFreq b L₀₀ k.1‖ ^ 2) ^ (-r) ≤
            (c_lat ^ (-r / 2) * (M : ℝ) ^ (-r)) ^ 2 := by
          have hc1 : (c_lat * (M : ℝ) ^ 2) ^ (-r) = (c_lat ^ (-r / 2) * (M : ℝ) ^ (-r)) ^ 2 := by
            rw [Real.mul_rpow hc_lat_pos.le (sq_nonneg _), mul_pow,
              ← Real.rpow_natCast (c_lat ^ (-r / 2)) 2, ← Real.rpow_mul hc_lat_pos.le,
              ← Real.rpow_natCast ((M : ℝ) ^ (-r)) 2, ← Real.rpow_mul hM_pos.le,
              ← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_mul hM_pos.le]
            simp only [Nat.cast_ofNat]
            rw [show (-r / 2) * 2 = -r by ring, show (2 : ℝ) * -r = -r * 2 by ring]
          rw [← hc1]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (hA_lat k) (by linarith)
        rw [hc'k]
        exact mul_le_mul_of_nonneg_right hlat_rpow (sq_nonneg _)
      exact hneg_le.trans
        ((mul_le_mul_of_nonneg_left hlat_sum (sq_nonneg C_neg)).trans_eq (by ring))
    have hsqrt_le :
        Real.sqrt (∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ (-r) * ‖𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖ ^ 2) ≤
          C_neg * c_lat ^ (-r / 2) * (M : ℝ) ^ (-r) * Real.sqrt (∑ k : A, c k ^ 2) := by
      calc Real.sqrt (∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ (-r) * ‖𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖ ^ 2)
          ≤ Real.sqrt ((C_neg * c_lat ^ (-r / 2) * (M : ℝ) ^ (-r)) ^ 2 * ∑ k : A, c k ^ 2) :=
            Real.sqrt_le_sqrt hneg_sq
        _ = Real.sqrt ((C_neg * c_lat ^ (-r / 2) * (M : ℝ) ^ (-r)) ^ 2) *
              Real.sqrt (∑ k : A, c k ^ 2) :=
            Real.sqrt_mul (sq_nonneg _) _
        _ = C_neg * c_lat ^ (-r / 2) * (M : ℝ) ^ (-r) * Real.sqrt (∑ k : A, c k ^ 2) := by
            rw [Real.sqrt_sq (by positivity)]
    have heq_inner : ((∫ x : E, h.toLp x * g_fun c x : ℝ) : ℂ) =
        ∫ ξ : E, starRingEnd ℂ (h.fourierLp ξ) * 𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ := by
      rw [← hlhs, ← hrhs, hplan]
    have hnorm_eq : |∫ x : E, h.toLp x * g_fun c x| =
        ‖∫ ξ : E, starRingEnd ℂ (h.fourierLp ξ) * 𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖ := by
      rw [← heq_inner, Complex.norm_real, Real.norm_eq_abs]
    calc V₀₀ / 2 * ∑ k : A, c k ^ 2
        ≤ ∫ x : E, g_fun c x ^ 2 := hg_L2_lb c
      _ = ∫ x : E, h.toLp x * g_fun c x := h_int_eq
      _ ≤ |∫ x : E, h.toLp x * g_fun c x| := le_abs_self _
      _ = ‖∫ ξ : E, starRingEnd ℂ (h.fourierLp ξ) * 𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖ := hnorm_eq
      _ ≤ ‖h.toBessel‖ *
            Real.sqrt (∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ (-r) * ‖𝓕 (fun x : E ↦ (g_fun c x : ℂ)) ξ‖ ^ 2) :=
          hnorm_inner
      _ ≤ ((2 : ℝ) ^ (r / 2) * ‖u‖) *
            (C_neg * c_lat ^ (-r / 2) * (M : ℝ) ^ (-r) * Real.sqrt (∑ k : A, c k ^ 2)) :=
          mul_le_mul hbes_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (r / 2) * ‖u‖ *
            (C_neg * c_lat ^ (-r / 2) * (M : ℝ) ^ (-r) * Real.sqrt (∑ k : A, c k ^ 2)) := by ring
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hsum0 : ∑ k : A, c k ^ 2 = 0 := by
      have hle := h_emb_lb c
      rw [hc, map_zero, norm_zero, mul_zero, zero_mul] at hle
      have hpos_v : 0 < V₀₀ / 2 := by positivity
      have hnn : 0 ≤ ∑ k : A, c k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    ext k
    have hsq0 : c k ^ 2 = 0 :=
      le_antisymm ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
        hsum0.le) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  let V : Submodule ℝ (RealFracSobolevOn E s T) := LinearMap.range Ψ
  have hV_rank : (n : Cardinal) < Module.rank ℝ V := by
    have hle := (LinearEquiv.ofInjective Ψ hΨ_inj).lift_rank_eq
    rw [rank_fun', Fintype.card_coe, Cardinal.lift_natCast, Cardinal.lift_id'] at hle
    rw [← hle, hA_card]
    exact_mod_cast (show n < M ^ d by exact_mod_cast hM_pow)
  let r_val : ℝ := C_low * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ))
  have hr_pos : 0 < r_val := by positivity
  let r_nn : ℝ≥0 := ⟨r_val, hr_pos.le⟩
  have hcoerc : ∀ u ∈ V,
      (r_nn : ℝ) * ‖u‖ ≤ ‖embCLM (E := E) (r := r) (s := s) T hrs.le u‖ := by
    rintro _ ⟨c, rfl⟩
    by_cases hc0 : ∑ k : A, c k ^ 2 = 0
    · have hc_zero : c = 0 := by
        ext k
        have hsq0 : c k ^ 2 = 0 :=
          le_antisymm ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
            hc0.le) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
      simp [hc_zero]
    · have hsum_pos : 0 < ∑ k : A, c k ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hc0)
      have hsqrt_pos : 0 < Real.sqrt (∑ k : A, c k ^ 2) := Real.sqrt_pos.mpr hsum_pos
      have hsum_sq : ∑ k : A, c k ^ 2 =
          Real.sqrt (∑ k : A, c k ^ 2) * Real.sqrt (∑ k : A, c k ^ 2) :=
        (Real.mul_self_sqrt hsum_pos.le).symm
      have h_cancel :
          V₀₀ / 2 * Real.sqrt (∑ k : A, c k ^ 2) ≤
            (2 : ℝ) ^ (r / 2) * ‖embCLM (E := E) (r := r) (s := s) T hrs.le (Ψ c)‖ *
              (C_neg * c_lat ^ (-r / 2) * (M : ℝ) ^ (-r)) := by
        have hle := h_emb_lb c
        have hle' : (V₀₀ / 2 * Real.sqrt (∑ k : A, c k ^ 2)) * Real.sqrt (∑ k : A, c k ^ 2) ≤
            ((2 : ℝ) ^ (r / 2) * ‖embCLM (E := E) (r := r) (s := s) T hrs.le (Ψ c)‖ *
              (C_neg * c_lat ^ (-r / 2) * (M : ℝ) ^ (-r))) * Real.sqrt (∑ k : A, c k ^ 2) := by
          calc (V₀₀ / 2 * Real.sqrt (∑ k : A, c k ^ 2)) * Real.sqrt (∑ k : A, c k ^ 2)
              = V₀₀ / 2 * (Real.sqrt (∑ k : A, c k ^ 2) * Real.sqrt (∑ k : A, c k ^ 2)) := by
                ring
            _ = V₀₀ / 2 * ∑ k : A, c k ^ 2 := by rw [← hsum_sq]
            _ ≤ (2 : ℝ) ^ (r / 2) * ‖embCLM (E := E) (r := r) (s := s) T hrs.le (Ψ c)‖ *
                  (C_neg * c_lat ^ (-r / 2) * (M : ℝ) ^ (-r) * Real.sqrt (∑ k : A, c k ^ 2)) :=
                hle
            _ = ((2 : ℝ) ^ (r / 2) * ‖embCLM (E := E) (r := r) (s := s) T hrs.le (Ψ c)‖ *
                  (C_neg * c_lat ^ (-r / 2) * (M : ℝ) ^ (-r))) * Real.sqrt (∑ k : A, c k ^ 2) := by
                ring
        exact le_of_mul_le_mul_right hle' hsqrt_pos
      let D0 : ℝ := (2 : ℝ) ^ (r / 2) * C_neg * c_lat ^ (-r / 2)
      have hD0_pos : 0 < D0 := by positivity
      have h_emb_min :
          (V₀₀ / 2) / D0 * (M : ℝ) ^ r * Real.sqrt (∑ k : A, c k ^ 2) ≤
            ‖embCLM (E := E) (r := r) (s := s) T hrs.le (Ψ c)‖ := by
        have hMr : (M : ℝ) ^ r * (M : ℝ) ^ (-r) = 1 := by
          rw [← Real.rpow_add hM_pos, add_neg_cancel, Real.rpow_zero]
        have hmul_div :
            ((V₀₀ / 2) / D0 * (M : ℝ) ^ r * Real.sqrt (∑ k : A, c k ^ 2)) * D0 ≤
              ‖embCLM (E := E) (r := r) (s := s) T hrs.le (Ψ c)‖ * D0 := by
          have h_lhs_eq :
              ((V₀₀ / 2) / D0 * (M : ℝ) ^ r * Real.sqrt (∑ k : A, c k ^ 2)) * D0 =
                (V₀₀ / 2 * Real.sqrt (∑ k : A, c k ^ 2)) * (M : ℝ) ^ r := by
            rw [show ((V₀₀ / 2) / D0 * (M : ℝ) ^ r * Real.sqrt (∑ k : A, c k ^ 2)) * D0 =
                ((V₀₀ / 2) / D0 * D0) * ((M : ℝ) ^ r * Real.sqrt (∑ k : A, c k ^ 2)) by ring,
              div_mul_cancel₀ _ hD0_pos.ne']
            ring
          rw [h_lhs_eq]
          calc (V₀₀ / 2 * Real.sqrt (∑ k : A, c k ^ 2)) * (M : ℝ) ^ r
              ≤ ((2 : ℝ) ^ (r / 2) * ‖embCLM (E := E) (r := r) (s := s) T hrs.le (Ψ c)‖ *
                  (C_neg * c_lat ^ (-r / 2) * (M : ℝ) ^ (-r))) * (M : ℝ) ^ r := by gcongr
            _ = ‖embCLM (E := E) (r := r) (s := s) T hrs.le (Ψ c)‖ *
                  D0 * ((M : ℝ) ^ r * (M : ℝ) ^ (-r)) := by dsimp [D0]; ring
            _ = ‖embCLM (E := E) (r := r) (s := s) T hrs.le (Ψ c)‖ * D0 := by rw [hMr, mul_one]
        exact le_of_mul_le_mul_right hmul_div hD0_pos
      have hM_sr : (2 : ℝ) ^ (-(s - r)) * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) ≤
          (M : ℝ) ^ (-(s - r)) := by
        have h1 : (M : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹) := hM_le
        calc (2 : ℝ) ^ (-(s - r)) * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ))
            = (2 * ((n : ℝ) + 1) ^ ((d : ℝ)⁻¹)) ^ (-(s - r)) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)]
              congr 2; ring
          _ ≤ (M : ℝ) ^ (-(s - r)) :=
              Real.rpow_le_rpow_of_nonpos hM_pos h1 (by linarith)
      have hC_eq :
          r_val * (C_tr * C_fq ^ (s / 2) * (M : ℝ) ^ s) =
            (V₀₀ / 2) / D0 * (M : ℝ) ^ r *
              ((2 : ℝ) ^ (-(s - r)) * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) *
                (M : ℝ) ^ (s - r)) := by
        dsimp [r_val, C_low, D0]
        have h1 : (2 : ℝ) ^ (-(s - r)) = ((2 : ℝ) ^ (s - r))⁻¹ :=
          Real.rpow_neg zero_le_two (s - r)
        have h2 : (M : ℝ) ^ r * (M : ℝ) ^ (s - r) = (M : ℝ) ^ s := by
          rw [← Real.rpow_add hM_pos, add_sub_cancel]
        rw [h1, ← h2]
        have hden1 : (2 : ℝ) ^ (r / 2) * C_neg * c_lat ^ (-r / 2) * C_tr * C_fq ^ (s / 2) *
            (2 : ℝ) ^ (s - r) ≠ 0 := by positivity
        have hden2 : (2 : ℝ) ^ (r / 2) * C_neg * c_lat ^ (-r / 2) ≠ 0 := by positivity
        field_simp [hden1, hden2]
      have hM_mul :
          (2 : ℝ) ^ (-(s - r)) * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) * (M : ℝ) ^ (s - r) ≤ 1 := by
        calc (2 : ℝ) ^ (-(s - r)) * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) * (M : ℝ) ^ (s - r)
            ≤ (M : ℝ) ^ (-(s - r)) * (M : ℝ) ^ (s - r) := by gcongr
          _ = 1 := by rw [← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero]
      calc (r_nn : ℝ) * ‖Ψ c‖
          ≤ r_val * (C_tr * C_fq ^ (s / 2) * (M : ℝ) ^ s * Real.sqrt (∑ k : A, c k ^ 2)) :=
            mul_le_mul_of_nonneg_left (hΨ_norm_le c) hr_pos.le
        _ = (r_val * (C_tr * C_fq ^ (s / 2) * (M : ℝ) ^ s)) * Real.sqrt (∑ k : A, c k ^ 2) := by
            ring
        _ = ((V₀₀ / 2) / D0 * (M : ℝ) ^ r *
              ((2 : ℝ) ^ (-(s - r)) * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) * (M : ℝ) ^ (s - r))) *
              Real.sqrt (∑ k : A, c k ^ 2) := by rw [hC_eq]
        _ ≤ ((V₀₀ / 2) / D0 * (M : ℝ) ^ r * 1) * Real.sqrt (∑ k : A, c k ^ 2) := by gcongr
        _ = (V₀₀ / 2) / D0 * (M : ℝ) ^ r * Real.sqrt (∑ k : A, c k ^ 2) := by ring
        _ ≤ ‖embCLM (E := E) (r := r) (s := s) T hrs.le (Ψ c)‖ := h_emb_min
  have hbn := (embCLM (E := E) (r := r) (s := s) T hrs.le).le_bernsteinNumber hV_rank hcoerc
  exact NNReal.coe_le_coe.mpr
    (hbn.trans ((embCLM (E := E) (r := r) (s := s) T hrs.le).bernsteinNumber_le_kolmogorovNumber n))

end LowerBounds

/-! ### 2. Sharp Two-Sided Kolmogorov & Singular Number Asymptotics -/

section MainAsymptotics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Sharp two-sided Kolmogorov number asymptotics for `toLpCLM`**: on any bounded measurable
set `T ⊆ E` with nonempty interior in a `d`-dimensional (`1 ≤ d`) real inner product space `E`,
and any `s > d / 2`,
`c₁ * (n + 1) ^ (-s / d) ≤ d_n(toLpCLM) ≤ c₂ * (n + 1) ^ (-s / d)` for all `n : ℕ`.
(On Hilbert spaces, `b_n = c_n = d_n = a_n` by `ContinuousLinearMap.snumber_hilbert_collapse`.) -/
theorem exists_kolmogorovNumber_toLpCLM_bounds {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ E = d) {s : ℝ} [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    {T : Set E} (hT_bd : Bornology.IsBounded T) (hT_int : (interior T).Nonempty)
    (hTm : MeasurableSet T) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ,
      c₁ * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) ≤
        ((toLpCLM (E := E) (s := s) hTm).kolmogorovNumber n : ℝ) ∧
      ((toLpCLM (E := E) (s := s) hTm).kolmogorovNumber n : ℝ) ≤
        c₂ * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_kolmogorovNumber_toLpCLM_ge (s := s) hd1 hd hT_int hTm
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := exists_kolmogorovNumber_toLpCLM_le (s := s) hd1 hd hT_bd hTm
  exact ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun n ↦ ⟨hc₁ n, hc₂ n⟩⟩

/-- **Sharp two-sided Kolmogorov number asymptotics for `embCLM`**: on any bounded set `T ⊆ E`
with nonempty interior in a `d`-dimensional (`1 ≤ d`) real inner product space `E`, and any
`d / 2 < r < s`,
`c₁ * (n + 1) ^ (-(s - r) / d) ≤ d_n(embCLM) ≤ c₂ * (n + 1) ^ (-(s - r) / d)` for all `n : ℕ`.
(On Hilbert spaces, `b_n = c_n = d_n = a_n` by `ContinuousLinearMap.snumber_hilbert_collapse`.) -/
theorem exists_kolmogorovNumber_embCLM_bounds {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ E = d) {r s : ℝ}
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < r)] [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    (hrs : r < s) {T : Set E} (hT_bd : Bornology.IsBounded T)
    (hT_int : (interior T).Nonempty) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ,
      c₁ * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) ≤
        ((embCLM (E := E) (r := r) (s := s) T hrs.le).kolmogorovNumber n : ℝ) ∧
      ((embCLM (E := E) (r := r) (s := s) T hrs.le).kolmogorovNumber n : ℝ) ≤
        c₂ * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) := by
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_kolmogorovNumber_embCLM_ge (r := r) (s := s) hd1 hd hrs hT_int
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := exists_kolmogorovNumber_embCLM_le (r := r) (s := s) hd1 hd hrs hT_bd
  exact ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun n ↦ ⟨hc₁ n, hc₂ n⟩⟩

/-- **Sharp two-sided singular value asymptotics for `toLpCLM`**: on any bounded measurable
set `T ⊆ E` with nonempty interior in a `d`-dimensional (`1 ≤ d`) real inner product space `E`,
and any `s > d / 2`,
`c₁ * (n + 1) ^ (-s / d) ≤ a_n(toLpCLM) ≤ c₂ * (n + 1) ^ (-s / d)` for all `n : ℕ`. -/
theorem exists_singularValue_toLpCLM_bounds {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ E = d) {s : ℝ} [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    {T : Set E} (hT_bd : Bornology.IsBounded T) (hT_int : (interior T).Nonempty)
    (hTm : MeasurableSet T) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ,
      c₁ * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) ≤
        ((toLpCLM (E := E) (s := s) hTm).singularValue n : ℝ) ∧
      ((toLpCLM (E := E) (s := s) hTm).singularValue n : ℝ) ≤
        c₂ * ((n : ℝ) + 1) ^ (-s / (d : ℝ)) := by
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hbounds⟩ :=
    exists_kolmogorovNumber_toLpCLM_bounds (s := s) hd1 hd hT_bd hT_int hTm
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun n ↦ ?_⟩
  simpa only [ContinuousLinearMap.kolmogorovNumber_eq_singularValue] using hbounds n

/-- **Sharp two-sided singular value asymptotics for `embCLM`**: on any bounded set `T ⊆ E`
with nonempty interior in a `d`-dimensional (`1 ≤ d`) real inner product space `E`, and any
`d / 2 < r < s`,
`c₁ * (n + 1) ^ (-(s - r) / d) ≤ a_n(embCLM) ≤ c₂ * (n + 1) ^ (-(s - r) / d)` for all `n : ℕ`. -/
theorem exists_singularValue_embCLM_bounds {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ E = d) {r s : ℝ}
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < r)] [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    (hrs : r < s) {T : Set E} (hT_bd : Bornology.IsBounded T)
    (hT_int : (interior T).Nonempty) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ n : ℕ,
      c₁ * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) ≤
        ((embCLM (E := E) (r := r) (s := s) T hrs.le).singularValue n : ℝ) ∧
      ((embCLM (E := E) (r := r) (s := s) T hrs.le).singularValue n : ℝ) ≤
        c₂ * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ)) := by
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hbounds⟩ :=
    exists_kolmogorovNumber_embCLM_bounds (r := r) (s := s) hd1 hd hrs hT_bd hT_int
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun n ↦ ?_⟩
  simpa only [ContinuousLinearMap.kolmogorovNumber_eq_singularValue] using hbounds n

/-- **Trace-class (nuclear) characterization of `toLpCLM`**: on any bounded measurable set
`T ⊆ E` with nonempty interior in a `d`-dimensional (`1 ≤ d`) real inner product space `E`,
for `d / 2 < s`, the embedding `toLpCLM : H^s(T) → L²(T)` belongs to the trace-class ideal
iff `d < s`. -/
theorem toLpCLM_mem_traceClass_iff {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ E = d) {s : ℝ} [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    {T : Set E} (hT_bd : Bornology.IsBounded T) (hT_int : (interior T).Nonempty)
    (hTm : MeasurableSet T) :
    toLpCLM (E := E) (s := s) hTm ∈
        ((OperatorIdealFamily.traceClass ℝ).operatorGauge
          (RealFracSobolevOn E s T) (Lp ℝ 2 (volume.restrict T))).finiteSubmodule ↔
      (d : ℝ) < s := by
  rw [OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff, ← NNReal.summable_coe]
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hbounds⟩ :=
    exists_singularValue_toLpCLM_bounds (s := s) hd1 hd hT_bd hT_int hTm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hsum_rpow :
      Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s / (d : ℝ))) ↔ -s / (d : ℝ) < -1 := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-s / (d : ℝ))) 1).trans
        Real.summable_nat_rpow
  have hexp_iff : -s / (d : ℝ) < -1 ↔ (d : ℝ) < s := by
    rw [neg_div, neg_lt_neg_iff, one_lt_div hd_pos]
  rw [← hexp_iff, ← hsum_rpow]
  constructor
  · intro hsum
    refine Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (by positivity) _) (fun n ↦ ?_)
      (hsum.mul_left c₁⁻¹)
    calc ((n : ℝ) + 1) ^ (-s / (d : ℝ))
        = c₁⁻¹ * (c₁ * ((n : ℝ) + 1) ^ (-s / (d : ℝ))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc₁_pos.ne', one_mul]
      _ ≤ c₁⁻¹ * ((toLpCLM (E := E) (s := s) hTm).singularValue n : ℝ) :=
          mul_le_mul_of_nonneg_left (hbounds n).1 (by positivity)
  · intro hsum
    exact Summable.of_nonneg_of_le (fun _ ↦ NNReal.coe_nonneg _) (fun n ↦ (hbounds n).2)
      (hsum.mul_left c₂)

/-- **Finiteness of the nuclear gauge of `toLpCLM`**: on any bounded measurable set `T ⊆ E` with
nonempty interior in a `d`-dimensional (`1 ≤ d`) real inner product space `E`, for `d / 2 < s`,
`(toLpCLM hTm).nuclearENorm < ⊤` iff `d < s`. -/
theorem toLpCLM_nuclearENorm_lt_top_iff {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ E = d) {s : ℝ} [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    {T : Set E} (hT_bd : Bornology.IsBounded T) (hT_int : (interior T).Nonempty)
    (hTm : MeasurableSet T) :
    (toLpCLM (E := E) (s := s) hTm).nuclearENorm < ⊤ ↔ (d : ℝ) < s := by
  rw [lt_top_iff_ne_top, ContinuousLinearMap.nuclearENorm_ne_top_iff_summable,
    ← OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff]
  exact toLpCLM_mem_traceClass_iff (s := s) hd1 hd hT_bd hT_int hTm

/-- **Hilbert–Schmidt characterization of `embCLM`**: on any bounded set `T ⊆ E` with nonempty
interior in a `d`-dimensional (`1 ≤ d`) real inner product space `E`, for `d / 2 < r < s`, the
order embedding `embCLM : H^s(T) → H^r(T)` belongs to the Hilbert–Schmidt ideal iff
`r < s - d / 2`. -/
theorem embCLM_mem_hilbertSchmidt_iff {d : ℕ} (hd1 : 1 ≤ d)
    (hd : Module.finrank ℝ E = d) {r s : ℝ}
    [Fact ((Module.finrank ℝ E : ℝ) / 2 < r)] [Fact ((Module.finrank ℝ E : ℝ) / 2 < s)]
    (hrs : r < s) {T : Set E} (hT_bd : Bornology.IsBounded T)
    (hT_int : (interior T).Nonempty) :
    embCLM (E := E) (r := r) (s := s) T hrs.le ∈
        ((OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge
          (RealFracSobolevOn E s T) (RealFracSobolevOn E r T)).finiteSubmodule ↔
      r < s - (d : ℝ) / 2 := by
  rw [← OperatorIdealFamily.schatten_two, OperatorIdealFamily.mem_finiteSubmodule_schatten_iff,
    ← NNReal.summable_coe]
  have hcast :
      (fun n : ℕ ↦
        (((embCLM (E := E) (r := r) (s := s) T hrs.le).singularValue n ^ (2 : ℝ) : ℝ≥0) : ℝ)) =
        fun n ↦ ((embCLM (E := E) (r := r) (s := s) T hrs.le).singularValue n : ℝ) ^ 2 := by
    ext n; simp
  rw [hcast]
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hbounds⟩ :=
    exists_singularValue_embCLM_bounds (r := r) (s := s) hd1 hd hrs hT_bd hT_int
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hsq_eq (n : ℕ) :
      (((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ))) ^ 2 = ((n : ℝ) + 1) ^ (-(2 * (s - r)) / (d : ℝ)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat]; congr 1; ring
  have hsum_rpow :
      Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(2 * (s - r)) / (d : ℝ))) ↔
        -(2 * (s - r)) / (d : ℝ) < -1 := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-(2 * (s - r)) / (d : ℝ))) 1).trans
        Real.summable_nat_rpow
  have hexp_iff : -(2 * (s - r)) / (d : ℝ) < -1 ↔ r < s - (d : ℝ) / 2 := by
    rw [neg_div, neg_lt_neg_iff, one_lt_div hd_pos]
    constructor <;> intro h <;> linarith
  rw [← hexp_iff, ← hsum_rpow]
  constructor
  · intro hsum
    refine Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (by positivity) _) (fun n ↦ ?_)
      (hsum.mul_left (c₁ ^ 2)⁻¹)
    have hlow : (c₁ * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ))) ^ 2 ≤
        ((embCLM (E := E) (r := r) (s := s) T hrs.le).singularValue n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hbounds n).1 2
    rw [mul_pow, hsq_eq n] at hlow
    calc ((n : ℝ) + 1) ^ (-(2 * (s - r)) / (d : ℝ))
        = (c₁ ^ 2)⁻¹ * (c₁ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * (s - r)) / (d : ℝ))) := by
          rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      _ ≤ (c₁ ^ 2)⁻¹ *
            ((embCLM (E := E) (r := r) (s := s) T hrs.le).singularValue n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  · intro hsum
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (hsum.mul_left (c₂ ^ 2))
    have hup : ((embCLM (E := E) (r := r) (s := s) T hrs.le).singularValue n : ℝ) ^ 2 ≤
        (c₂ * ((n : ℝ) + 1) ^ (-(s - r) / (d : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (NNReal.coe_nonneg _) (hbounds n).2 2
    rwa [mul_pow, hsq_eq n] at hup

end MainAsymptotics

end Asymptotics

end RealFracSobolevOn

end TauCeti
