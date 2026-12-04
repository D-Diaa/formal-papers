/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.DiscreteCZContinuity
public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.DiscreteRieszTransform
public import PaperLib.Analysis.HarmonicAnalysis.DiscreteHilbert

/-!
# Discrete Riesz Transforms and Hilbert Transform on `H^p(ℤ^n)` and `H^p(ℤ)`

Unconditional `H^p(ℤ^n) → H^p(ℤ^n)` and `H^p(ℤ^n) → ℓ^p(ℤ^n)` boundedness of the discrete Riesz
transforms `R_l^d` (`1 ≤ n`, `0 < p ≤ 1`, all admissible `(q, s)`), together with the exact `n = 1`
identification with the discrete Hilbert transform `H_d` (`piHilbertTransform` and
`hilbertTransform`), `H^1(ℤ) → ℓ^1(ℤ)` and `H^1(ℤ) → H^1(ℤ)` continuity, unboundedness on `ℓ^1(ℤ)`,
positive dipole boundedness, and the Hardy-space cancellation law
`f, H_d f ∈ ℓ^1(ℤ) ⟹ ∑' k, f k = 0`.
Proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.finOneEquivInt`: coordinate equivalence `(Fin 1 → ℤ) ≃ ℤ`.
* `PaperLib.BozaCarroDiscreteHardy.lpFinOneEquiv`: isometric equivalence `ℓ²(Fin 1 → ℤ) ≃ₗᵢ[ℂ]
  ℓ²(ℤ)`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.isDiscreteCZOperator_discreteRieszTransform`,
  `PaperLib.BozaCarroDiscreteHardy.isDiscreteConvCZOperator_discreteRieszTransform`: arbitrary-order
  `(s_ker, 1)`-regular convolution Calderón–Zygmund regularity of `discreteRieszTransform hn l`.
* `PaperLib.BozaCarroDiscreteHardy.exists_discreteAtomicHardyEPow_discreteRieszTransform_le`,
  `PaperLib.BozaCarroDiscreteHardy.discreteRieszTransform_hardy_bound`,
  `PaperLib.BozaCarroDiscreteHardy.discreteRieszTransform_lp_bound`: boundedness of `R_l^d` from
  `H^{p, q, s}_{at}(ℤ^n)` to `H^{p, q, s}_{at}(ℤ^n)` and `ℓ^p(ℤ^n)` for `0 < p ≤ 1`.
* `PaperLib.BozaCarroDiscreteHardy.discreteRieszTransform_one_eq_piHilbertTransform`,
  `PaperLib.BozaCarroDiscreteHardy.hilbertTransform_eq_smul_discreteRieszTransform`: exact
  identification
  of `discreteRieszTransform` in dimension `n = 1` with `DiscreteHilbert.piHilbertTransform` and
  `DiscreteHilbert.hilbertTransform`.
* `PaperLib.BozaCarroDiscreteHardy.piHilbertTransform_hardy_bound`,
  `PaperLib.BozaCarroDiscreteHardy.piHilbertTransform_lp_bound`,
  `PaperLib.BozaCarroDiscreteHardy.hilbertTransform_hardy_bound`,
  `PaperLib.BozaCarroDiscreteHardy.hilbertTransform_lp_bound`: `H^p(ℤ) → H^p(ℤ)` and `H^p(ℤ) →
  ℓ^p(ℤ)`
  continuity (`0 < p ≤ 1`), together with `ℓ^1(ℤ)` failure at `δ₀`, dipole integrability, and
  `PaperLib.BozaCarroDiscreteHardy.tsum_eq_zero_of_summable_hilbertTransform`,
  `PaperLib.BozaCarroDiscreteHardy.tsum_eq_zero_of_summable_piHilbertTransform`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.BozaCarroDiscreteHardy

/-! ### 1. Discrete Calderón–Zygmund Regularity and `H^p` Continuity of Riesz Transforms -/

section RieszHardy

private lemma discreteFwdDiff_rev_translate {n : ℕ} (β : Fin n → ℕ) (f : (Fin n → ℤ) → ℂ)
    (j k : Fin n → ℤ) :
    discreteFwdDiff β (fun u ↦ f (j - u)) k =
      (-1 : ℂ) ^ (∑ i, β i) * discreteFwdDiff β f (j - k - fun i ↦ (β i : ℤ)) := by
  suffices h : ∀ d : ℕ, ∀ β : Fin n → ℕ, (∑ i, β i) = d → ∀ k : Fin n → ℤ,
      discreteFwdDiff β (fun u ↦ f (j - u)) k =
        (-1 : ℂ) ^ d * discreteFwdDiff β f (j - k - fun i ↦ (β i : ℤ)) from
    h (∑ i, β i) β rfl k
  intro d
  induction d with
  | zero =>
    intro β hβ k
    have hβ0 : β = 0 := funext fun i ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans hβ.le)
    subst hβ0
    simp [show (fun _ : Fin n ↦ (0 : ℤ)) = 0 from rfl]
  | succ d ih =>
    intro β hβ k
    have hne : ∃ r : Fin n, β r ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h0 : ∑ i, β i = 0 := Finset.sum_eq_zero fun i _ ↦ hcon i
      omega
    obtain ⟨r, hr⟩ := hne
    let β' : Fin n → ℕ := Function.update β r (β r - 1)
    have hβ_eq : β = β' + Pi.single r (1 : ℕ) := by
      ext i
      by_cases hi : i = r
      · subst hi; simp [β']; omega
      · simp [β', hi]
    have hβ'_sum : ∑ i, β' i = d := by
      have h1 : (∑ i : Fin n, (Pi.single r (1 : ℕ) : Fin n → ℕ) i) = 1 :=
        (Finset.sum_eq_single r (fun i _ hi ↦ Pi.single_eq_of_ne hi 1)
          (fun h ↦ (h (Finset.mem_univ r)).elim)).trans (Pi.single_eq_same r 1)
      have hsum : (∑ i, β i) = ∑ i, β' i + ∑ i, (Pi.single r (1 : ℕ) : Fin n → ℕ) i := by
        rw [← Finset.sum_add_distrib]
        exact congrArg (Finset.sum Finset.univ) hβ_eq
      rw [h1] at hsum
      omega
    have hIH1 := ih β' hβ'_sum (k + Pi.single r 1)
    have hIH2 := ih β' hβ'_sum k
    have hx₁ : j - (k + Pi.single r 1) - (fun i ↦ (β' i : ℤ)) =
        j - k - (fun i ↦ (β i : ℤ)) := by
      ext i
      have hbi : β i = β' i + (Pi.single r (1 : ℕ) : Fin n → ℕ) i := congrFun hβ_eq i
      by_cases hi : i = r
      · subst hi; simp only [hbi, Pi.single_eq_same, Pi.sub_apply, Pi.add_apply]; omega
      · simp only [hbi, Pi.single_eq_of_ne hi, add_zero, Pi.sub_apply, Pi.add_apply]
    have hx₂ : j - k - (fun i ↦ (β' i : ℤ)) =
        (j - k - (fun i ↦ (β i : ℤ))) + Pi.single r 1 := by
      ext i
      have hbi : β i = β' i + (Pi.single r (1 : ℕ) : Fin n → ℕ) i := congrFun hβ_eq i
      by_cases hi : i = r
      · subst hi; simp only [hbi, Pi.single_eq_same, Pi.sub_apply, Pi.add_apply]; omega
      · simp only [hbi, Pi.single_eq_of_ne hi, add_zero, Pi.sub_apply, Pi.add_apply]
    have hL : discreteFwdDiff β (fun u ↦ f (j - u)) k =
        discreteFwdDiffStep r (discreteFwdDiff β' (fun u ↦ f (j - u))) k :=
      congrFun (by rw [hβ_eq, discreteFwdDiff_add_single]) k
    have hR : discreteFwdDiff β f (j - k - fun i ↦ (β i : ℤ)) =
        discreteFwdDiffStep r (discreteFwdDiff β' f) (j - k - fun i ↦ (β i : ℤ)) :=
      congrFun (by rw [hβ_eq, discreteFwdDiff_add_single]) _
    rw [hL, hR, discreteFwdDiffStep_def, discreteFwdDiffStep_def, hIH1, hIH2, hx₁, hx₂, pow_succ]
    ring

private lemma norm_sub_le_of_step_1D (h : ℤ → ℂ) (a b : ℤ) {M : ℝ}
    (hstep : ∀ z : ℤ, min a b ≤ z → z + 1 ≤ max a b → ‖h (z + 1) - h z‖ ≤ M) :
    ‖h b - h a‖ ≤ |(b - a : ℝ)| * M := by
  have hfwd : ∀ (d : ℕ) (z₀ : ℤ),
      (∀ z : ℤ, z₀ ≤ z → z + 1 ≤ z₀ + (d : ℤ) → ‖h (z + 1) - h z‖ ≤ M) →
      ‖h (z₀ + (d : ℤ)) - h z₀‖ ≤ (d : ℝ) * M := by
    intro d
    induction d with
    | zero => intro z₀ _; simp
    | succ d ih =>
      intro z₀ hz
      have h1 : ‖h (z₀ + ((d + 1 : ℕ) : ℤ)) - h (z₀ + (d : ℤ))‖ ≤ M := by
        have hstep1 := hz (z₀ + (d : ℤ)) (by omega) (by push_cast; omega)
        simpa [add_assoc] using hstep1
      have h2 : ‖h (z₀ + (d : ℤ)) - h z₀‖ ≤ (d : ℝ) * M :=
        ih z₀ fun z hz1 hz2 ↦ hz z hz1 (by omega)
      calc
        ‖h (z₀ + ((d + 1 : ℕ) : ℤ)) - h z₀‖
            = ‖(h (z₀ + ((d + 1 : ℕ) : ℤ)) - h (z₀ + (d : ℤ))) +
                (h (z₀ + (d : ℤ)) - h z₀)‖ := by ring_nf
        _ ≤ ‖h (z₀ + ((d + 1 : ℕ) : ℤ)) - h (z₀ + (d : ℤ))‖ +
              ‖h (z₀ + (d : ℤ)) - h z₀‖ := norm_add_le _ _
        _ ≤ M + (d : ℝ) * M := add_le_add h1 h2
        _ = ((d + 1 : ℕ) : ℝ) * M := by push_cast; ring
  rcases le_total a b with hab | hba
  · let d : ℕ := (b - a).toNat
    have hd_eq : a + (d : ℤ) = b := by dsimp [d]; omega
    have hbd := hfwd d a fun z hz1 hz2 ↦ hstep z (by rw [min_eq_left hab]; exact hz1)
      (by rw [max_eq_right hab, ← hd_eq]; exact hz2)
    rw [hd_eq] at hbd
    refine hbd.trans_eq ?_
    have hdiff : ((d : ℤ) : ℝ) = |(b - a : ℝ)| := by
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab))]
      exact_mod_cast (by dsimp [d]; omega : (d : ℤ) = b - a)
    rw [← hdiff]; simp
  · let d : ℕ := (a - b).toNat
    have hd_eq : b + (d : ℤ) = a := by dsimp [d]; omega
    have hbd := hfwd d b fun z hz1 hz2 ↦ hstep z (by rw [min_eq_right hba]; exact hz1)
      (by rw [max_eq_left hba, ← hd_eq]; exact hz2)
    rw [hd_eq, norm_sub_rev] at hbd
    refine hbd.trans_eq ?_
    have hdiff : ((d : ℤ) : ℝ) = |(b - a : ℝ)| := by
      rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hba)), neg_sub]
      exact_mod_cast (by dsimp [d]; omega : (d : ℤ) = a - b)
    rw [← hdiff]; simp

private lemma norm_sub_le_sum_coord_steps {n : ℕ} (g : (Fin n → ℤ) → ℂ) (k k₀ : Fin n → ℤ)
    {M : ℝ}
    (hstep : ∀ (r : Fin n) (u : Fin n → ℤ),
      (∀ i, min (k₀ i) (k i) ≤ u i ∧ u i ≤ max (k₀ i) (k i)) →
      min (k₀ r) (k r) ≤ u r → u r + 1 ≤ max (k₀ r) (k r) →
      ‖g (u + Pi.single r 1) - g u‖ ≤ M) :
    ‖g k - g k₀‖ ≤ (∑ r : Fin n, |(k r - k₀ r : ℝ)|) * M := by
  let w : ℕ → Fin n → ℤ := fun m i ↦ if i.1 < m then k i else k₀ i
  have hw_prefix : ∀ m : ℕ, m ≤ n →
      ‖g (w m) - g k₀‖ ≤ (∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ r.1 < m),
        |(k r - k₀ r : ℝ)|) * M := by
    intro m
    induction m with
    | zero =>
      intro _
      have hw0 : w 0 = k₀ := funext fun i ↦ by simp [w]
      rw [hw0, sub_self, norm_zero]
      simp
    | succ m ih =>
      intro hm
      have hm_le : m ≤ n := Nat.le_of_succ_le hm
      let r : Fin n := ⟨m, hm⟩
      have hwm_r : w m r = k₀ r := by simp [w, r]
      have hsucc_eq : w (m + 1) = Function.update (w m) r (k r) := by
        ext i
        by_cases hi : i = r
        · subst hi; simp [w, r]
        · have hi' : i.1 ≠ m := fun h ↦ hi (Fin.ext h)
          simp only [w, Function.update_apply, hi, ↓reduceIte]
          by_cases h1 : i.1 < m + 1 <;> by_cases h2 : i.1 < m <;> simp [h1, h2] <;> omega
      have hwm_eq : w m = Function.update (w m) r (k₀ r) := by
        ext i
        by_cases hi : i = r
        · subst hi; simp [hwm_r]
        · simp [hi]
      have h1D := norm_sub_le_of_step_1D (fun z ↦ g (Function.update (w m) r z)) (k₀ r) (k r)
        fun z hz1 hz2 ↦ by
          let u : Fin n → ℤ := Function.update (w m) r z
          have hu_succ : Function.update (w m) r (z + 1) = u + Pi.single r 1 := by
            ext i
            by_cases hi : i = r <;> simp [u, hi]
          have hu_box : ∀ i, min (k₀ i) (k i) ≤ u i ∧ u i ≤ max (k₀ i) (k i) := fun i ↦ by
            by_cases hi : i = r
            · subst hi; simp only [u, Function.update_self]; exact ⟨hz1, by omega⟩
            · simp only [u, Function.update_of_ne hi, w]
              split_ifs
              · exact ⟨min_le_right _ _, le_max_right _ _⟩
              · exact ⟨min_le_left _ _, le_max_left _ _⟩
          have hur₁ : min (k₀ r) (k r) ≤ u r := by simpa [u] using hz1
          have hur₂ : u r + 1 ≤ max (k₀ r) (k r) := by simpa [u] using hz2
          rw [hu_succ]
          exact hstep r u hu_box hur₁ hur₂
      rw [← hsucc_eq] at h1D
      conv_lhs at h1D => rw [← hwm_eq]
      have hr_notMem : r ∉ Finset.univ.filter (fun r' : Fin n ↦ r'.1 < m) := by
        simp [r]
      have hfilt : Finset.univ.filter (fun r' : Fin n ↦ r'.1 < m + 1) =
          insert r (Finset.univ.filter (fun r' : Fin n ↦ r'.1 < m)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, r]
        omega
      calc
        ‖g (w (m + 1)) - g k₀‖
            = ‖(g (w (m + 1)) - g (w m)) + (g (w m) - g k₀)‖ := by ring_nf
        _ ≤ ‖g (w (m + 1)) - g (w m)‖ + ‖g (w m) - g k₀‖ := norm_add_le _ _
        _ ≤ |(k r - k₀ r : ℝ)| * M +
              (∑ r' ∈ Finset.univ.filter (fun r' : Fin n ↦ r'.1 < m),
                |(k r' - k₀ r' : ℝ)|) * M := add_le_add h1D (ih hm_le)
        _ = (∑ r' ∈ Finset.univ.filter (fun r' : Fin n ↦ r'.1 < m + 1),
              |(k r' - k₀ r' : ℝ)|) * M := by
            rw [hfilt, Finset.sum_insert hr_notMem, add_mul]
  have hwn : w n = k := funext fun i ↦ by simp [w, i.isLt]
  have huniv : Finset.univ.filter (fun r : Fin n ↦ r.1 < n) = Finset.univ := by
    ext r; simp
  simpa [hwn, huniv] using hw_prefix n le_rfl

private lemma discreteLatticeNorm_shift_le {n s : ℕ} (β : Fin n → ℕ) (hβ : ∑ i, β i = s) :
    discreteLatticeNorm (fun i ↦ (β i : ℤ)) ≤ (s : ℝ) := by
  have hsq : discreteLatticeNorm (fun i ↦ (β i : ℤ)) ^ 2 ≤ (s : ℝ) ^ 2 := by
    rw [discreteLatticeNorm_sq, PaperLib.Lattice.cast_latticeNormSq]
    have hsum : (∑ i : Fin n, ((β i : ℤ) : ℝ) ^ 2) ≤ (∑ i : Fin n, (β i : ℝ)) ^ 2 := by
      calc
        ∑ i : Fin n, ((β i : ℤ) : ℝ) ^ 2
            = ∑ i : Fin n, (β i : ℝ) * (β i : ℝ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast; ring
        _ ≤ ∑ i : Fin n, (β i : ℝ) * (∑ j : Fin n, (β j : ℝ)) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i))
                (Nat.cast_nonneg _)
        _ = (∑ i : Fin n, (β i : ℝ)) ^ 2 := by rw [← Finset.sum_mul, sq]
    simpa [← Nat.cast_sum, hβ] using hsum
  nlinarith [discreteLatticeNorm_nonneg (fun i ↦ (β i : ℤ)), Nat.cast_nonneg (α := ℝ) s]

/-- For every smoothness order `s_ker : ℕ`, `1 ≤ n`, and `l : Fin n`, the discrete Riesz transform
`discreteRieszTransform hn l` is an `(s_ker, 1)`-regular discrete Calderón–Zygmund operator with
kernel `(j, k) ↦ discreteRieszKernel n l (j - k)`. -/
theorem isDiscreteCZOperator_discreteRieszTransform (n s_ker : ℕ) (hn : 1 ≤ n) (l : Fin n) :
    IsDiscreteCZOperator n s_ker 1 (discreteRieszTransform hn l)
      (fun j k ↦ discreteRieszKernel n l (j - k)) := by
  obtain ⟨C_ker, hC_ker, hker_bd⟩ :=
    exists_norm_discreteFwdDiff_discreteRieszKernel_all_le n s_ker hn l
  let scale : ℝ := 2 * (s_ker + 2 : ℝ)
  let B : ℝ := max (2 ^ (n : ℝ)) ((n : ℝ) * C_ker * scale ^ ((n : ℝ) + s_ker + 1))
  have hscale_pos : 0 < scale := by dsimp [scale]; positivity
  have h2pow_pos : (0 : ℝ) < 2 ^ (n : ℝ) := Real.rpow_pos_of_pos two_pos _
  have hB_pos : 0 < B := lt_of_lt_of_le h2pow_pos (le_max_left _ _)
  refine ⟨by norm_num, le_rfl, hasSum_discreteRieszTransform_coord hn l, B, hB_pos, ?_, ?_⟩
  · intro j k
    by_cases hjk : j - k = 0
    · rw [hjk, discreteRieszKernel_zero, norm_zero]
      exact mul_nonneg hB_pos.le
        (Real.rpow_nonneg (by linarith [discreteLatticeNorm_nonneg (0 : Fin n → ℤ)]) _)
    · have h1m_le : 1 + discreteLatticeNorm (j - k) ≤ 2 * discreteLatticeNorm (j - k) := by
        linarith [one_le_discreteLatticeNorm_of_ne_zero hjk]
      have hm_pos : 0 < discreteLatticeNorm (j - k) := discreteLatticeNorm_pos_iff.mpr hjk
      have h1m_pos : 0 < 1 + discreteLatticeNorm (j - k) := by linarith
      have hrpow := Real.rpow_le_rpow_of_nonpos h1m_pos h1m_le
        (by simp : -(n : ℝ) ≤ 0)
      have h2m : (2 * discreteLatticeNorm (j - k)) ^ (-(n : ℝ)) =
          (2 ^ (n : ℝ))⁻¹ * discreteLatticeNorm (j - k) ^ (-(n : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hm_pos.le, ← Real.rpow_neg (by norm_num)]
      rw [h2m] at hrpow
      have hrpow' : discreteLatticeNorm (j - k) ^ (-(n : ℝ)) ≤
          2 ^ (n : ℝ) * (1 + discreteLatticeNorm (j - k)) ^ (-(n : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hrpow h2pow_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ h2pow_pos.ne', one_mul] at hm
      exact (norm_discreteRieszKernel_le l hjk).trans (hrpow'.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1m_pos.le _)))
  · intro α hα j k k₀ hdist
    let M : ℝ := C_ker * scale ^ ((n : ℝ) + s_ker + 1) *
      (1 + discreteLatticeNorm (j - k₀)) ^ (-(n : ℝ) - s_ker - 1)
    have hM_nonneg : 0 ≤ M := by
      have hjk0_pos : 0 ≤ 1 + discreteLatticeNorm (j - k₀) := by
        linarith [discreteLatticeNorm_nonneg (j - k₀)]
      exact mul_nonneg (mul_nonneg hC_ker.le (Real.rpow_nonneg hscale_pos.le _))
        (Real.rpow_nonneg hjk0_pos _)
    have hstep : ∀ (r : Fin n) (u : Fin n → ℤ),
        (∀ i, min (k₀ i) (k i) ≤ u i ∧ u i ≤ max (k₀ i) (k i)) →
        min (k₀ r) (k r) ≤ u r → u r + 1 ≤ max (k₀ r) (k r) →
        ‖discreteFwdDiff α (fun v ↦ discreteRieszKernel n l (j - v)) (u + Pi.single r 1) -
          discreteFwdDiff α (fun v ↦ discreteRieszKernel n l (j - v)) u‖ ≤ M := by
      intro r u hu_box _ _
      let β : Fin n → ℕ := α + Pi.single r 1
      have hβ_sum : ∑ i, β i = s_ker + 1 := by
        have h1 : (∑ i : Fin n, (Pi.single r (1 : ℕ) : Fin n → ℕ) i) = 1 :=
          (Finset.sum_eq_single r (fun i _ hi ↦ Pi.single_eq_of_ne hi 1)
            (fun h ↦ (h (Finset.mem_univ r)).elim)).trans (Pi.single_eq_same r 1)
        dsimp [β]
        rw [Finset.sum_add_distrib, hα, h1]
      have hdiff_eq :
          discreteFwdDiff α (fun v ↦ discreteRieszKernel n l (j - v)) (u + Pi.single r 1) -
            discreteFwdDiff α (fun v ↦ discreteRieszKernel n l (j - v)) u =
            (-1 : ℂ) ^ (s_ker + 1) *
              discreteFwdDiff β (discreteRieszKernel n l) (j - u - fun i ↦ (β i : ℤ)) := by
        rw [← discreteFwdDiffStep_def r, ← discreteFwdDiff_add_single α r,
          discreteFwdDiff_rev_translate β (discreteRieszKernel n l) j u, hβ_sum]
      rw [hdiff_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hu_k₀ : discreteLatticeNorm (u - k₀) ≤ discreteLatticeNorm (k - k₀) := by
        rw [discreteLatticeNorm_def, discreteLatticeNorm_def]
        refine Real.sqrt_le_sqrt ?_
        rw [PaperLib.Lattice.cast_latticeNormSq, PaperLib.Lattice.cast_latticeNormSq]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hbox := hu_box i
        have habs : |(u i - k₀ i : ℝ)| ≤ |(k i - k₀ i : ℝ)| := by
          rcases le_total (k₀ i) (k i) with hik | hik
          · have hu1 : (k₀ i : ℝ) ≤ (u i : ℝ) := by
              exact_mod_cast (min_eq_left hik ▸ hbox.1)
            have hu2 : (u i : ℝ) ≤ (k i : ℝ) := by
              exact_mod_cast (max_eq_right hik ▸ hbox.2)
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            linarith
          · have hu1 : (k i : ℝ) ≤ (u i : ℝ) := by
              exact_mod_cast (min_eq_right hik ▸ hbox.1)
            have hu2 : (u i : ℝ) ≤ (k₀ i : ℝ) := by
              exact_mod_cast (max_eq_left hik ▸ hbox.2)
            rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            linarith
        simpa [← sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hhalf_jk₀ :
          discreteLatticeNorm (j - k₀) ≤ 2 * discreteLatticeNorm (j - u) := by
        have htri : discreteLatticeNorm (j - k₀) ≤
            discreteLatticeNorm (j - u) + discreteLatticeNorm (u - k₀) := by
          simpa [sub_eq_add_neg, add_assoc] using discreteLatticeNorm_add_le (j - u) (u - k₀)
        linarith
      let v : Fin n → ℤ := fun i ↦ (β i : ℤ)
      have hv_norm : discreteLatticeNorm v ≤ (s_ker + 1 : ℝ) := by
        simpa using discreteLatticeNorm_shift_le β hβ_sum
      have hju_sub : discreteLatticeNorm (j - u) ≤
          discreteLatticeNorm (j - u - v) + (s_ker + 1 : ℝ) := by
        have htri : discreteLatticeNorm (j - u) ≤
            discreteLatticeNorm (j - u - v) + discreteLatticeNorm v := by
          simpa [sub_eq_add_neg, add_assoc] using discreteLatticeNorm_add_le (j - u - v) v
        linarith
      have h1m_cmp : 1 + discreteLatticeNorm (j - k₀) ≤
          scale * (1 + discreteLatticeNorm (j - u - v)) := by
        have hm_nn := discreteLatticeNorm_nonneg (j - u - v)
        dsimp [scale]
        nlinarith
      have hexp : -(n : ℝ) - (s_ker + 1 : ℝ) ≤ 0 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hrpow_cmp :
          (1 + discreteLatticeNorm (j - u - v)) ^ (-(n : ℝ) - (s_ker + 1 : ℝ)) ≤
            scale ^ ((n : ℝ) + s_ker + 1) *
              (1 + discreteLatticeNorm (j - k₀)) ^ (-(n : ℝ) - s_ker - 1) := by
        have h1pos : 0 < 1 + discreteLatticeNorm (j - u - v) := by
          linarith [discreteLatticeNorm_nonneg (j - u - v)]
        have h1jk0_pos : 0 < 1 + discreteLatticeNorm (j - k₀) := by
          linarith [discreteLatticeNorm_nonneg (j - k₀)]
        have hr1 : (scale * (1 + discreteLatticeNorm (j - u - v))) ^
            (-(n : ℝ) - (s_ker + 1 : ℝ)) ≤
            (1 + discreteLatticeNorm (j - k₀)) ^ (-(n : ℝ) - (s_ker + 1 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos h1jk0_pos h1m_cmp hexp
        have hr_mul :
            (scale * (1 + discreteLatticeNorm (j - u - v))) ^ (-(n : ℝ) - (s_ker + 1 : ℝ)) =
              (scale ^ ((n : ℝ) + s_ker + 1))⁻¹ *
                (1 + discreteLatticeNorm (j - u - v)) ^ (-(n : ℝ) - (s_ker + 1 : ℝ)) := by
          rw [Real.mul_rpow hscale_pos.le h1pos.le, ← Real.rpow_neg hscale_pos.le]
          congr 2; ring
        rw [hr_mul] at hr1
        have hsp_pos : 0 < scale ^ ((n : ℝ) + s_ker + 1) :=
          Real.rpow_pos_of_pos hscale_pos _
        have hm := mul_le_mul_of_nonneg_left hr1 hsp_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hsp_pos.ne', one_mul] at hm
        convert hm using 2; ring_nf
      refine (hker_bd β hβ_sum (j - u - v)).trans ?_
      refine (mul_le_mul_of_nonneg_left hrpow_cmp hC_ker.le).trans_eq ?_
      dsimp [M]; ring
    have hsum_bd := norm_sub_le_sum_coord_steps
      (fun u ↦ discreteFwdDiff α (fun v ↦ discreteRieszKernel n l (j - v)) u) k k₀ hstep
    have hl1 := sum_abs_coord_le_mul_discreteLatticeNorm (k - k₀)
    have hsum_eq : (∑ r : Fin n, |(k r - k₀ r : ℝ)|) =
        ∑ r : Fin n, |((k - k₀) r : ℝ)| := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_; simp
    rw [hsum_eq] at hsum_bd
    refine hsum_bd.trans ((mul_le_mul_of_nonneg_right hl1 hM_nonneg).trans ?_)
    rw [Real.rpow_one]
    have hcalc : (n : ℝ) * discreteLatticeNorm (k - k₀) * M =
        ((n : ℝ) * C_ker * scale ^ ((n : ℝ) + s_ker + 1)) *
          discreteLatticeNorm (k - k₀) *
            (1 + discreteLatticeNorm (j - k₀)) ^ (-(n : ℝ) - s_ker - 1) := by
      dsimp [M]; ring
    rw [hcalc]
    have hjk0_nn : 0 ≤ (1 + discreteLatticeNorm (j - k₀)) ^ (-(n : ℝ) - s_ker - 1) :=
      Real.rpow_nonneg (by linarith [discreteLatticeNorm_nonneg (j - k₀)]) _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (discreteLatticeNorm_nonneg _)) hjk0_nn

/-- For every smoothness order `s_ker : ℕ`, `1 ≤ n`, and `l : Fin n`, `discreteRieszTransform hn l`
is an `(s_ker, 1)`-regular convolution discrete Calderón–Zygmund operator with kernel
`discreteRieszKernel n l` and symbol `discreteRieszSymbol n l`. -/
theorem isDiscreteConvCZOperator_discreteRieszTransform (n s_ker : ℕ) (hn : 1 ≤ n) (l : Fin n) :
    IsDiscreteConvCZOperator n s_ker 1 (discreteRieszTransform hn l)
      (discreteRieszKernel n l) (discreteRieszSymbol n l) where
  toIsDiscreteCZOperator := isDiscreteCZOperator_discreteRieszTransform n s_ker hn l
  measurable_symbol := measurable_discreteRieszSymbol hn l
  exists_symbol_bound := exists_norm_discreteRieszSymbol_le n hn l
  symbol_rep := discreteRieszTransform_def hn l

/-- Unconditional `H^{p, q, s}_{at}(ℤ^n) → H^{p, q, s}_{at}(ℤ^n)` energy continuity of the
discrete Riesz transform `discreteRieszTransform hn l` for all `1 ≤ n`, `0 < p ≤ 1`,
`1 ≤ q ≤ ∞` with `p < q`, and `discreteHardyOrder n p ≤ s`. -/
theorem exists_discreteAtomicHardyEPow_discreteRieszTransform_le {n : ℕ} (hn : 1 ≤ n)
    (l : Fin n) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (hpq : ENNReal.ofReal p < q) {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C > (0 : ℝ), ∀ (f : (Fin n → ℤ) → ℂ) (hf₂ : eLpNorm f 2 Measure.count < ⊤),
      discreteAtomicHardyEPow n p q s
          (⇑(discreteRieszTransform hn l (discreteToLp2 hf₂))) ≤
        ENNReal.ofReal C * discreteAtomicHardyEPow n p q s f := by
  have hp_ker : (n : ℝ) * (p⁻¹ - 1) < (discreteHardyOrder n p : ℝ) + 1 :=
    lt_discreteHardyOrder_add_one n p
  exact exists_discreteAtomicHardyEPow_le_of_conv_cz hn
    (isDiscreteConvCZOperator_discreteRieszTransform n (discreteHardyOrder n p) hn l)
    hp₀ hp₁ hp_ker hq hpq hs

/-- Unconditional `H^{p, q, s}_{at}(ℤ^n) → H^{p, q, s}_{at}(ℤ^n)` continuity of the discrete
Riesz transform `discreteRieszTransform hn l` for all `1 ≤ n`, `0 < p ≤ 1`, and admissible
`(q, s)`. -/
theorem discreteRieszTransform_hardy_bound {n : ℕ} (hn : 1 ≤ n) (l : Fin n) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C > (0 : ℝ), ∀ (f : (Fin n → ℤ) → ℂ) (hf : MemDiscreteAtomicHardy n p q s f),
      MemDiscreteAtomicHardy n p q s
          (⇑(discreteRieszTransform hn l (hardyToLp2 hp₀ hp₁ hq hf))) ∧
        discreteAtomicHardyNorm n p q s
            (⇑(discreteRieszTransform hn l (hardyToLp2 hp₀ hp₁ hq hf))) ≤
          C * discreteAtomicHardyNorm n p q s f := by
  have hp_ker : (n : ℝ) * (p⁻¹ - 1) < (discreteHardyOrder n p : ℝ) + 1 :=
    lt_discreteHardyOrder_add_one n p
  exact (isDiscreteConvCZOperator_discreteRieszTransform n
    (discreteHardyOrder n p) hn l).hardy_bound hn hp₀ hp₁ hp_ker hq hpq hs

/-- Unconditional `H^{p, q, s}_{at}(ℤ^n) → ℓ^p(ℤ^n)` continuity of the discrete Riesz transform
`discreteRieszTransform hn l` for all `1 ≤ n`, `0 < p ≤ 1`, and admissible `(q, s)`. -/
theorem discreteRieszTransform_lp_bound {n : ℕ} (hn : 1 ≤ n) (l : Fin n) {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q)
    {s : ℕ} (hs : discreteHardyOrder n p ≤ s) :
    ∃ C > (0 : ℝ), ∀ (f : (Fin n → ℤ) → ℂ) (hf : MemDiscreteAtomicHardy n p q s f),
      Summable (fun j : Fin n → ℤ ↦
          ‖discreteRieszTransform hn l (hardyToLp2 hp₀ hp₁ hq hf) j‖ ^ p) ∧
        (∑' j : Fin n → ℤ,
            ‖discreteRieszTransform hn l (hardyToLp2 hp₀ hp₁ hq hf) j‖ ^ p) ^ (1 / p) ≤
          C * discreteAtomicHardyNorm n p q s f := by
  have hp_ker : (n : ℝ) * (p⁻¹ - 1) < (discreteHardyOrder n p : ℝ) + 1 :=
    lt_discreteHardyOrder_add_one n p
  exact (isDiscreteConvCZOperator_discreteRieszTransform n
    (discreteHardyOrder n p) hn l).lp_bound hn hp₀ hp₁ hp_ker hq hpq hs

end RieszHardy

/-! ### 2. 1D Discrete Hilbert Transform Bridge on `H^p(ℤ)` -/

section HilbertBridge

/-- Coordinate equivalence `(Fin 1 → ℤ) ≃ ℤ`. -/
@[expose] def finOneEquivInt : (Fin 1 → ℤ) ≃ ℤ where
  toFun j := j 0
  invFun z _ := z
  left_inv j := by ext i; fin_cases i; rfl
  right_inv _ := rfl

/-- Evaluation of `finOneEquivInt` at `j : Fin 1 → ℤ`. -/
theorem finOneEquivInt_apply (j : Fin 1 → ℤ) : finOneEquivInt j = j 0 := rfl

/-- Evaluation of `finOneEquivInt.symm` at `z : ℤ` and `i : Fin 1`. -/
theorem finOneEquivInt_symm_apply (z : ℤ) (i : Fin 1) : finOneEquivInt.symm z i = z := rfl

/-- Isometric linear equivalence `ℓ²(Fin 1 → ℤ) ≃ₗᵢ[ℂ] ℓ²(ℤ)`. -/
@[expose] noncomputable def lpFinOneEquiv :
    lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun a := ⟨fun z ↦ a (finOneEquivInt.symm z), by
    have ha : Memℓp (a : (Fin 1 → ℤ) → ℂ) 2 := a.property
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at ha
    exact (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
      ((finOneEquivInt.symm.summable_iff (f := fun j ↦ ‖a j‖ ^ (2 : ℝ≥0∞).toReal)).mpr ha)⟩
  invFun b := ⟨fun j ↦ b (finOneEquivInt j), by
    have hb : Memℓp (b : ℤ → ℂ) 2 := b.property
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hb
    exact (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
      ((finOneEquivInt.summable_iff (f := fun z ↦ ‖b z‖ ^ (2 : ℝ≥0∞).toReal)).mpr hb)⟩
  left_inv a := by
    ext j
    exact congrArg (a : (Fin 1 → ℤ) → ℂ) (finOneEquivInt.left_inv j)
  right_inv b := by ext z; rfl
  map_add' _ _ := by ext z; rfl
  map_smul' _ _ := by ext z; rfl
  norm_map' a := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    congr 1
    exact finOneEquivInt.symm.tsum_eq fun j ↦ ‖a j‖ ^ (2 : ℝ≥0∞).toReal

/-- Coordinate evaluation of `lpFinOneEquiv a` at `z : ℤ`. -/
theorem lpFinOneEquiv_apply_coord (a : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) (z : ℤ) :
    lpFinOneEquiv a z = a (fun _ ↦ z) := rfl

/-- Coordinate evaluation of `lpFinOneEquiv.symm b` at `j : Fin 1 → ℤ`. -/
theorem lpFinOneEquiv_symm_apply_coord (b : lp (fun _ : ℤ ↦ ℂ) 2) (j : Fin 1 → ℤ) :
    lpFinOneEquiv.symm b j = b (j 0) := rfl

/-- Exact identification of the 1D discrete Riesz transform `R_0^d` with
`DiscreteHilbert.piHilbertTransform` under `lpFinOneEquiv`. -/
theorem discreteRieszTransform_one_eq_piHilbertTransform
    (a : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) :
    lpFinOneEquiv (discreteRieszTransform (by norm_num : 1 ≤ 1) 0 a) =
      DiscreteHilbert.piHilbertTransform (lpFinOneEquiv a) := by
  ext z
  rw [lpFinOneEquiv_apply_coord, discreteRieszTransform_apply_coord (by norm_num : 1 ≤ 1) 0 a,
    DiscreteHilbert.piHilbertTransform_apply_coord]
  rw [← finOneEquivInt.tsum_eq fun w ↦
    if w = z then 0 else lpFinOneEquiv a w / ((z : ℂ) - (w : ℂ))]
  refine tsum_congr fun k ↦ ?_
  by_cases hkz : k 0 = z
  · have hdiff : (fun _ : Fin 1 ↦ z) - k = 0 := by ext i; fin_cases i; simp [hkz]
    simp [finOneEquivInt_apply, hkz, hdiff, discreteRieszKernel_zero]
  · have hdiff_ne : (fun _ : Fin 1 ↦ z) - k ≠ 0 := fun h0 ↦
      hkz (by have := congrFun h0 0; simp at this; omega)
    have hnorm_sq : discreteLatticeNorm ((fun _ : Fin 1 ↦ z) - k) ^ 2 =
        ((z : ℝ) - (k 0 : ℝ)) ^ 2 := by
      rw [discreteLatticeNorm_sq, PaperLib.Lattice.cast_latticeNormSq]
      simp
    have hker : discreteRieszKernel 1 0 ((fun _ : Fin 1 ↦ z) - k) =
        ((z : ℂ) - (k 0 : ℂ))⁻¹ := by
      rw [discreteRieszKernel_def]
      simp only [hdiff_ne, ↓reduceIte]
      have hdz : (z : ℝ) - (k 0 : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hkz)
      have hreal : (((((fun _ : Fin 1 ↦ z) - k) 0 : ℤ) : ℝ) /
          discreteLatticeNorm ((fun _ : Fin 1 ↦ z) - k) ^ (1 + 1)) =
          ((z : ℝ) - (k 0 : ℝ))⁻¹ := by
        rw [show (1 + 1 : ℕ) = 2 by rfl, hnorm_sq]
        simp only [Pi.sub_apply, Int.cast_sub]
        field_simp [hdz]
      rw [hreal]
      push_cast; rfl
    simp only [finOneEquivInt_apply, hkz, ↓reduceIte, lpFinOneEquiv_apply_coord, hker,
      div_eq_mul_inv]
    have hk_eq : k = (fun _ : Fin 1 ↦ k 0) := by ext i; fin_cases i; rfl
    rw [← hk_eq, mul_comm]

/-- Identification of the normalized discrete Hilbert transform `DiscreteHilbert.hilbertTransform`
with `π⁻¹ • discreteRieszTransform` in dimension `n = 1`. -/
theorem hilbertTransform_eq_smul_discreteRieszTransform (b : lp (fun _ : ℤ ↦ ℂ) 2) :
    DiscreteHilbert.hilbertTransform b =
      (Real.pi : ℂ)⁻¹ • lpFinOneEquiv
        (discreteRieszTransform (by norm_num : 1 ≤ 1) 0 (lpFinOneEquiv.symm b)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h := discreteRieszTransform_one_eq_piHilbertTransform (lpFinOneEquiv.symm b)
  rw [LinearIsometryEquiv.apply_symm_apply, DiscreteHilbert.piHilbertTransform_apply] at h
  have hsmul := congrArg ((Real.pi : ℂ)⁻¹ • ·) h
  rw [smul_smul, inv_mul_cancel₀ hpi, one_smul] at hsmul
  exact hsmul.symm

/-- `H^p(ℤ) → H^p(ℤ)` continuity of `DiscreteHilbert.piHilbertTransform` for all `0 < p ≤ 1`
and admissible `(q, s)`. -/
theorem piHilbertTransform_hardy_bound {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ}
    (hs : discreteHardyOrder 1 p ≤ s) :
    ∃ C > (0 : ℝ), ∀ (f : ℤ → ℂ) (hf : MemDiscreteAtomicHardy 1 p q s (fun j ↦ f (j 0))),
      MemDiscreteAtomicHardy 1 p q s
          (fun j ↦ DiscreteHilbert.piHilbertTransform (lpFinOneEquiv (hardyToLp2 hp₀ hp₁ hq hf))
            (j 0)) ∧
        discreteAtomicHardyNorm 1 p q s
            (fun j ↦ DiscreteHilbert.piHilbertTransform
              (lpFinOneEquiv (hardyToLp2 hp₀ hp₁ hq hf)) (j 0)) ≤
          C * discreteAtomicHardyNorm 1 p q s (fun j ↦ f (j 0)) := by
  obtain ⟨C, hC, hbd⟩ :=
    discreteRieszTransform_hardy_bound (by norm_num : 1 ≤ 1) 0 hp₀ hp₁ hq hpq hs
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  have hfn : (fun j : Fin 1 → ℤ ↦ DiscreteHilbert.piHilbertTransform
      (lpFinOneEquiv (hardyToLp2 hp₀ hp₁ hq hf)) (j 0)) =
      ⇑(discreteRieszTransform (by norm_num : 1 ≤ 1) 0 (hardyToLp2 hp₀ hp₁ hq hf)) := by
    ext j
    rw [← discreteRieszTransform_one_eq_piHilbertTransform, lpFinOneEquiv_apply_coord]
    exact congrArg (discreteRieszTransform (by norm_num : 1 ≤ 1) 0 (hardyToLp2 hp₀ hp₁ hq hf) :
      (Fin 1 → ℤ) → ℂ) (by ext i; fin_cases i; rfl)
  rw [hfn]
  exact hbd (fun j ↦ f (j 0)) hf

/-- `H^p(ℤ) → ℓ^p(ℤ)` continuity of `DiscreteHilbert.piHilbertTransform` for all `0 < p ≤ 1`
and admissible `(q, s)`. -/
theorem piHilbertTransform_lp_bound {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ}
    (hs : discreteHardyOrder 1 p ≤ s) :
    ∃ C > (0 : ℝ), ∀ (f : ℤ → ℂ) (hf : MemDiscreteAtomicHardy 1 p q s (fun j ↦ f (j 0))),
      Summable (fun z : ℤ ↦ ‖DiscreteHilbert.piHilbertTransform
          (lpFinOneEquiv (hardyToLp2 hp₀ hp₁ hq hf)) z‖ ^ p) ∧
        (∑' z : ℤ, ‖DiscreteHilbert.piHilbertTransform
            (lpFinOneEquiv (hardyToLp2 hp₀ hp₁ hq hf)) z‖ ^ p) ^ (1 / p) ≤
          C * discreteAtomicHardyNorm 1 p q s (fun j ↦ f (j 0)) := by
  obtain ⟨C, hC, hbd⟩ :=
    discreteRieszTransform_lp_bound (by norm_num : 1 ≤ 1) 0 hp₀ hp₁ hq hpq hs
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  obtain ⟨hsum, hnorm⟩ := hbd (fun j ↦ f (j 0)) hf
  have hterm : (fun z : ℤ ↦ ‖DiscreteHilbert.piHilbertTransform
      (lpFinOneEquiv (hardyToLp2 hp₀ hp₁ hq hf)) z‖ ^ p) =
      fun z ↦ ‖discreteRieszTransform (by norm_num : 1 ≤ 1) 0
        (hardyToLp2 hp₀ hp₁ hq hf) (finOneEquivInt.symm z)‖ ^ p := by
    ext z
    rw [← discreteRieszTransform_one_eq_piHilbertTransform, lpFinOneEquiv_apply_coord]
    rfl
  rw [hterm]
  refine ⟨(finOneEquivInt.symm.summable_iff).mpr hsum, ?_⟩
  rw [finOneEquivInt.symm.tsum_eq fun j ↦
    ‖discreteRieszTransform (by norm_num : 1 ≤ 1) 0 (hardyToLp2 hp₀ hp₁ hq hf) j‖ ^ p]
  exact hnorm

/-- `H^p(ℤ) → H^p(ℤ)` continuity of `DiscreteHilbert.hilbertTransform` for all `0 < p ≤ 1`
and admissible `(q, s)`. -/
theorem hilbertTransform_hardy_bound {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ}
    (hs : discreteHardyOrder 1 p ≤ s) :
    ∃ C > (0 : ℝ), ∀ (f : ℤ → ℂ) (hf : MemDiscreteAtomicHardy 1 p q s (fun j ↦ f (j 0))),
      MemDiscreteAtomicHardy 1 p q s
          (fun j ↦ DiscreteHilbert.hilbertTransform (lpFinOneEquiv (hardyToLp2 hp₀ hp₁ hq hf))
            (j 0)) ∧
        discreteAtomicHardyNorm 1 p q s
            (fun j ↦ DiscreteHilbert.hilbertTransform
              (lpFinOneEquiv (hardyToLp2 hp₀ hp₁ hq hf)) (j 0)) ≤
          C * discreteAtomicHardyNorm 1 p q s (fun j ↦ f (j 0)) := by
  obtain ⟨C, hC, hbd⟩ := piHilbertTransform_hardy_bound hp₀ hp₁ hq hpq hs
  refine ⟨Real.pi⁻¹ * C, mul_pos (inv_pos.mpr Real.pi_pos) hC, fun f hf ↦ ?_⟩
  obtain ⟨hmem, hnorm⟩ := hbd f hf
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have heq : (fun j : Fin 1 → ℤ ↦ DiscreteHilbert.hilbertTransform
      (lpFinOneEquiv (hardyToLp2 hp₀ hp₁ hq hf)) (j 0)) =
      (Real.pi : ℂ)⁻¹ • (fun j : Fin 1 → ℤ ↦ DiscreteHilbert.piHilbertTransform
        (lpFinOneEquiv (hardyToLp2 hp₀ hp₁ hq hf)) (j 0)) := by
    ext j
    rw [Pi.smul_apply, smul_eq_mul, DiscreteHilbert.piHilbertTransform_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  rw [heq, discreteAtomicHardyNorm_smul hp₀]
  refine ⟨hmem.smul hp₀ _, ?_⟩
  have hnorm_pi : ‖((Real.pi : ℂ)⁻¹)‖ = Real.pi⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hnorm_pi, mul_assoc]
  exact mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr Real.pi_pos.le)

/-- `H^p(ℤ) → ℓ^p(ℤ)` continuity of `DiscreteHilbert.hilbertTransform` for all `0 < p ≤ 1`
and admissible `(q, s)`. -/
theorem hilbertTransform_lp_bound {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ}
    (hs : discreteHardyOrder 1 p ≤ s) :
    ∃ C > (0 : ℝ), ∀ (f : ℤ → ℂ) (hf : MemDiscreteAtomicHardy 1 p q s (fun j ↦ f (j 0))),
      Summable (fun z : ℤ ↦ ‖DiscreteHilbert.hilbertTransform
          (lpFinOneEquiv (hardyToLp2 hp₀ hp₁ hq hf)) z‖ ^ p) ∧
        (∑' z : ℤ, ‖DiscreteHilbert.hilbertTransform
            (lpFinOneEquiv (hardyToLp2 hp₀ hp₁ hq hf)) z‖ ^ p) ^ (1 / p) ≤
          C * discreteAtomicHardyNorm 1 p q s (fun j ↦ f (j 0)) := by
  obtain ⟨C, hC, hbd⟩ := piHilbertTransform_lp_bound hp₀ hp₁ hq hpq hs
  refine ⟨Real.pi⁻¹ * C, mul_pos (inv_pos.mpr Real.pi_pos) hC, fun f hf ↦ ?_⟩
  obtain ⟨hsum, hnorm⟩ := hbd f hf
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hterm : (fun z : ℤ ↦ ‖DiscreteHilbert.hilbertTransform
      (lpFinOneEquiv (hardyToLp2 hp₀ hp₁ hq hf)) z‖ ^ p) =
      fun z ↦ Real.pi⁻¹ ^ p * ‖DiscreteHilbert.piHilbertTransform
        (lpFinOneEquiv (hardyToLp2 hp₀ hp₁ hq hf)) z‖ ^ p := by
    ext z
    rw [DiscreteHilbert.piHilbertTransform_apply, lp.coeFn_smul, Pi.smul_apply, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hpi.le, Real.mul_rpow hpi.le (norm_nonneg _),
      ← mul_assoc, ← Real.mul_rpow (inv_nonneg.mpr hpi.le) hpi.le, inv_mul_cancel₀ hpi.ne',
      Real.one_rpow, one_mul]
  rw [hterm]
  refine ⟨hsum.mul_left _, ?_⟩
  rw [tsum_mul_left, Real.mul_rpow (by positivity) (tsum_nonneg fun _ ↦ by positivity),
    ← Real.rpow_mul (inv_nonneg.mpr hpi.le), mul_one_div_cancel hp₀.ne', Real.rpow_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hpi.le)

/-- `DiscreteHilbert.piHilbertTransform` fails to map the point mass `δ₀` into `ℓ¹(ℤ)`. -/
theorem not_summable_piHilbertTransform_single_zero :
    ¬ Summable fun z : ℤ ↦
      ‖DiscreteHilbert.piHilbertTransform (lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (1 : ℂ)) z‖ := by
  have hsing : lpFinOneEquiv (lp.single (E := fun _ : Fin 1 → ℤ ↦ ℂ) 2 0 (1 : ℂ)) =
      lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (1 : ℂ) := by
    ext z
    rw [lpFinOneEquiv_apply_coord, lp.single_apply, lp.single_apply]
    by_cases hz : z = 0
    · subst hz; simp [show (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 by rfl]
    · have hne : (fun _ : Fin 1 ↦ z) ≠ 0 := fun h0 ↦ hz (congrFun h0 0)
      simp [hz, hne]
  intro hsum
  apply not_summable_discreteRieszTransform_single_zero (by norm_num : 1 ≤ 1) 0
  have heq : (fun j : Fin 1 → ℤ ↦
      ‖discreteRieszTransform (by norm_num : 1 ≤ 1) 0 (lp.single 2 0 (1 : ℂ)) j‖) =
      fun j ↦ ‖DiscreteHilbert.piHilbertTransform
        (lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (1 : ℂ)) (finOneEquivInt j)‖ := by
    ext j
    rw [← hsing, ← discreteRieszTransform_one_eq_piHilbertTransform, lpFinOneEquiv_apply_coord]
    congr 1
    exact congrArg (discreteRieszTransform (by norm_num : 1 ≤ 1) 0 (lp.single 2 0 (1 : ℂ)) :
      (Fin 1 → ℤ) → ℂ) (by ext i; fin_cases i; rfl)
  rw [heq]
  exact (finOneEquivInt.summable_iff).mpr hsum

/-- `DiscreteHilbert.hilbertTransform` fails to map the point mass `δ₀` into `ℓ¹(ℤ)`. -/
theorem not_summable_hilbertTransform_single_zero :
    ¬ Summable fun z : ℤ ↦
      ‖DiscreteHilbert.hilbertTransform (lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (1 : ℂ)) z‖ := by
  intro hsum
  apply not_summable_piHilbertTransform_single_zero
  have hterm : (fun z : ℤ ↦ ‖DiscreteHilbert.piHilbertTransform
      (lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (1 : ℂ)) z‖) =
      fun z ↦ Real.pi * ‖DiscreteHilbert.hilbertTransform
        (lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (1 : ℂ)) z‖ := by
    ext z
    rw [DiscreteHilbert.piHilbertTransform_apply, lp.coeFn_smul, Pi.smul_apply, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hterm]
  exact hsum.mul_left Real.pi

end HilbertBridge

/-! ### 3. Positive Dipole Boundedness and `ℓ¹` Cancellation Principle -/

section DipoleAndCancellation

/-- 1D discrete dipole `δ₀ - δ₁` belonging to `H^1(ℤ)`. -/
private def dipole1D : ℤ → ℂ := fun z ↦ if z = 0 then 1 else if z = 1 then -1 else 0

private lemma memDiscreteAtomicHardy_dipole1D :
    MemDiscreteAtomicHardy 1 1 ∞ 0 (fun j : Fin 1 → ℤ ↦ dipole1D (j 0)) := by
  let Q : Finset (Fin 1 → ℤ) := discreteCube 0 2
  let a : (Fin 1 → ℤ) → ℂ := fun j ↦ (2⁻¹ : ℂ) * dipole1D (j 0)
  have hQ : IsDiscreteCube Q := isDiscreteCube_discreteCube 0 (by norm_num : 1 ≤ 2)
  have hcard : Q.card = 2 := by simp [Q, card_discreteCube]
  have ha : IsDiscretePQAtom 1 ∞ 0 Q a := by
    refine isDiscretePQAtom_top_iff.mpr ⟨hQ, ?_, ?_, ?_⟩
    · intro j hj
      have hj0 : ¬ (0 ≤ j 0 ∧ j 0 < 2) := fun h ↦
        hj (mem_discreteCube.mpr fun i ↦ by fin_cases i; simpa using h)
      have hne0 : j 0 ≠ 0 := fun h ↦ hj0 ⟨by omega, by omega⟩
      have hne1 : j 0 ≠ 1 := fun h ↦ hj0 ⟨by omega, by omega⟩
      simp [a, dipole1D, hne0, hne1]
    · intro j
      rw [hcard, Nat.cast_ofNat, inv_one, Real.rpow_neg_one]
      dsimp [a, dipole1D]
      split_ifs <;> norm_num
    · intro β hβ
      have hβ0_val : β 0 = 0 := by
        have hle : ∑ i : Fin 1, β i ≤ 0 := hβ
        simp only [Fin.sum_univ_one] at hle
        exact Nat.eq_zero_of_le_zero hle
      have hβ0 : β = 0 := funext fun i ↦ by fin_cases i; exact hβ0_val
      subst hβ0
      have hsub : ({(0 : Fin 1 → ℤ), (fun _ : Fin 1 ↦ (1 : ℤ))} : Finset (Fin 1 → ℤ)) ⊆ Q := by
        intro j hj
        rw [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [mem_discreteCube]
        rcases hj with rfl | rfl <;> intro i <;> fin_cases i <;> simp
      have heq0 : ∀ j ∈ Q, j ∉ ({(0 : Fin 1 → ℤ), (fun _ : Fin 1 ↦ (1 : ℤ))} :
          Finset (Fin 1 → ℤ)) → multiPow j 0 * a j = 0 := fun j _ hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hj0 : j 0 ≠ 0 := fun h ↦ hj.1 (by ext i; fin_cases i; exact h)
        have hj1 : j 0 ≠ 1 := fun h ↦ hj.2 (by ext i; fin_cases i; exact h)
        simp [a, dipole1D, hj0, hj1]
      rw [← Finset.sum_subset hsub heq0, Finset.sum_pair (by
        intro h01; exact (by norm_num : (0 : ℤ) ≠ 1) (congrFun h01 0))]
      simp [a, dipole1D]
  have hsmul : (fun j : Fin 1 → ℤ ↦ dipole1D (j 0)) = (2 : ℂ) • a := by
    ext j; dsimp [a]; ring
  rw [hsmul]
  exact (ha.memDiscreteAtomicHardy (by norm_num)).smul (by norm_num) 2

/-- Positive `H^1(ℤ) ∩ ℓ^1(ℤ)` dipole result: `H_d(δ₀ - δ₁)` lies in both `H^{1, ∞, 0}(ℤ)` and
`ℓ¹(ℤ)`. -/
theorem memDiscreteAtomicHardy_and_summable_hilbertTransform_dipole :
    let d : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 (0 : ℤ) 1 - lp.single 2 (1 : ℤ) 1
    MemDiscreteAtomicHardy 1 1 ∞ 0 (fun j ↦ DiscreteHilbert.hilbertTransform d (j 0)) ∧
      Summable (fun z : ℤ ↦ ‖DiscreteHilbert.hilbertTransform d z‖) := by
  intro d
  have hf := memDiscreteAtomicHardy_dipole1D
  have hlp : lpFinOneEquiv (hardyToLp2 (by norm_num : (0 : ℝ) < 1) le_rfl le_top hf) = d := by
    ext z
    rw [lpFinOneEquiv_apply_coord, hardyToLp2_apply]
    change dipole1D z = (lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 1 -
      lp.single (E := fun _ : ℤ ↦ ℂ) 2 1 1) z
    rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, lp.single_apply]
    dsimp [dipole1D]
    by_cases h0 : z = 0 <;> by_cases h1 : z = 1 <;> simp [h0, h1]
  obtain ⟨_, _, hH⟩ := hilbertTransform_hardy_bound (by norm_num : (0 : ℝ) < 1) le_rfl le_top
    (by norm_num : ENNReal.ofReal 1 < ∞) (by simp)
  obtain ⟨_, _, hL⟩ := hilbertTransform_lp_bound (by norm_num : (0 : ℝ) < 1) le_rfl le_top
    (by norm_num : ENNReal.ofReal 1 < ∞) (by simp)
  have hH1 := (hH dipole1D hf).1
  have hL1 := (hL dipole1D hf).1
  rw [hlp] at hH1 hL1
  refine ⟨hH1, hL1.congr fun z ↦ ?_⟩
  simp

private lemma norm_fourier_two_pi (k : ℤ) (θ : AddCircle (2 * Real.pi)) : ‖fourier k θ‖ = 1 := by
  induction θ using QuotientAddGroup.induction_on' with
  | H x =>
    rw [fourier_coe_apply]
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        ((k : ℝ) * x : ℝ) * Complex.I := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]
    rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma repr_symm_eq_toLp_of_summable (h2pi : Fact (0 < 2 * Real.pi))
    (c : lp (fun _ : ℤ ↦ ℂ) 2) (hc : Summable fun k : ℤ ↦ ‖c k‖) :
    let Φ : AddCircle (2 * Real.pi) → ℂ := fun θ ↦ ∑' k : ℤ, c k * fourier k θ
    have hΦ_cont : Continuous Φ :=
      continuous_tsum (fun k ↦ by fun_prop) hc fun k θ ↦ by
        rw [norm_mul, norm_fourier_two_pi, mul_one]
    have hΦ_mem : MemLp Φ 2 AddCircle.haarAddCircle :=
      ContinuousMap.memLp (p := 2) AddCircle.haarAddCircle ℂ ⟨Φ, hΦ_cont⟩
    (fourierBasis (T := 2 * Real.pi)).repr.symm c = hΦ_mem.toLp Φ := by
  intro Φ hΦ_cont hΦ_mem
  apply (fourierBasis (T := 2 * Real.pi)).repr.injective
  ext m
  rw [LinearIsometryEquiv.apply_symm_apply, fourierBasis_repr,
    fourierCoeff_congr_ae hΦ_mem.coeFn_toLp]
  change c m = ∫ θ : AddCircle (2 * Real.pi),
    (fourier (-m) θ) • (∑' k : ℤ, c k * fourier k θ) ∂AddCircle.haarAddCircle
  have hsmul_tsum : ∀ θ : AddCircle (2 * Real.pi),
      (fourier (-m) θ) • (∑' k : ℤ, c k * fourier k θ) =
        ∑' k : ℤ, c k • ((fourier (-m) θ) • fourier k θ) := fun θ ↦ by
    rw [smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [smul_eq_mul, smul_eq_mul, mul_left_comm (fourier (-m) θ)]
  simp_rw [hsmul_tsum]
  have hsum_k : ∀ k : ℤ, AEStronglyMeasurable
      (fun θ : AddCircle (2 * Real.pi) ↦ c k • ((fourier (-m) θ) • fourier k θ))
      AddCircle.haarAddCircle := fun k ↦ (by fun_prop : Continuous _).aestronglyMeasurable
  have hbd_k : ∑' k : ℤ, ∫⁻ θ : AddCircle (2 * Real.pi),
      ‖c k • ((fourier (-m) θ) • fourier k θ)‖ₑ ∂AddCircle.haarAddCircle ≠ ⊤ := by
    have hterm : ∀ k : ℤ, ∫⁻ θ : AddCircle (2 * Real.pi),
        ‖c k • ((fourier (-m) θ) • fourier k θ)‖ₑ ∂AddCircle.haarAddCircle =
        ‖c k‖ₑ * AddCircle.haarAddCircle Set.univ := fun k ↦ by
      have hconst : ∀ θ : AddCircle (2 * Real.pi),
          ‖c k • ((fourier (-m) θ) • fourier k θ)‖ₑ = ‖c k‖ₑ := fun θ ↦ by
        rw [← ofReal_norm, ← ofReal_norm, norm_smul, norm_smul, norm_fourier_two_pi,
          norm_fourier_two_pi, mul_one, mul_one]
      rw [lintegral_congr hconst, lintegral_const, mul_comm]
    simp_rw [hterm, ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ (measure_ne_top AddCircle.haarAddCircle Set.univ)
    have htsum : (∑' k : ℤ, ‖c k‖ₑ) = ENNReal.ofReal (∑' k : ℤ, ‖c k‖) := by
      simp_rw [← ofReal_norm]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hc).symm
    rw [htsum]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hsum_k hbd_k]
  have hcoeff_k : ∀ k : ℤ,
      (∫ θ : AddCircle (2 * Real.pi), c k • ((fourier (-m) θ) • fourier k θ)
        ∂AddCircle.haarAddCircle) = c k • Pi.single (M := fun _ ↦ ℂ) k (1 : ℂ) m := fun k ↦ by
    rw [integral_smul]
    congr 1
    have hfc := congrFun (fourierCoeff_fourier (T := 2 * Real.pi) k) m
    dsimp [fourierCoeff] at hfc
    exact hfc
  simp_rw [hcoeff_k]
  rw [tsum_eq_single m (fun k hk ↦ by simp only [Pi.single_eq_of_ne (Ne.symm hk), smul_zero])]
  simp only [Pi.single_eq_same, smul_eq_mul, mul_one]

/-- Hardy-space cancellation law for the discrete Hilbert transform: if `a ∈ ℓ²(ℤ)` satisfies both
`a ∈ ℓ¹(ℤ)` and `H_d a ∈ ℓ¹(ℤ)` (equivalently `a ∈ H¹(ℤ)`), then `∑' k : ℤ, a k = 0`. -/
theorem tsum_eq_zero_of_summable_hilbertTransform (a : lp (fun _ : ℤ ↦ ℂ) 2)
    (ha : Summable fun k : ℤ ↦ ‖a k‖)
    (hHa : Summable fun k : ℤ ↦ ‖DiscreteHilbert.hilbertTransform a k‖) :
    ∑' k : ℤ, a k = 0 := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let F : AddCircle (2 * Real.pi) → ℂ := fun θ ↦ ∑' k : ℤ, a k * fourier k θ
  let G : AddCircle (2 * Real.pi) → ℂ :=
    fun θ ↦ ∑' k : ℤ, DiscreteHilbert.hilbertTransform a k * fourier k θ
  have hF_cont : Continuous F := continuous_tsum (fun k ↦ by fun_prop) ha fun k θ ↦ by
    rw [norm_mul, norm_fourier_two_pi, mul_one]
  have hG_cont : Continuous G := continuous_tsum (fun k ↦ by fun_prop) hHa fun k θ ↦ by
    rw [norm_mul, norm_fourier_two_pi, mul_one]
  have hF_mem : MemLp F 2 AddCircle.haarAddCircle :=
    ContinuousMap.memLp (p := 2) AddCircle.haarAddCircle ℂ ⟨F, hF_cont⟩
  have hG_mem : MemLp G 2 AddCircle.haarAddCircle :=
    ContinuousMap.memLp (p := 2) AddCircle.haarAddCircle ℂ ⟨G, hG_cont⟩
  have ha_repr := repr_symm_eq_toLp_of_summable h2pi a ha
  have hHa_repr := repr_symm_eq_toLp_of_summable h2pi (DiscreteHilbert.hilbertTransform a) hHa
  have hLp_eq : hG_mem.toLp G =
      (DiscreteHilbert.sawtoothSymbolLp • hF_mem.toLp F :
        Lp ℂ 2 (@AddCircle.haarAddCircle (2 * Real.pi) _)) := by
    rw [← hHa_repr, ← ha_repr, DiscreteHilbert.fourierBasis_repr_symm_hilbertTransform]
  have hsaw_ae : (DiscreteHilbert.sawtoothSymbolLp : AddCircle (2 * Real.pi) → ℂ) =ᵐ[
      AddCircle.haarAddCircle] DiscreteHilbert.sawtoothSymbol := by
    rw [DiscreteHilbert.sawtoothSymbolLp_def]
    exact DiscreteHilbert.memLp_sawtoothSymbol.coeFn_toLp
  have hae : G =ᵐ[AddCircle.haarAddCircle] fun θ ↦ DiscreteHilbert.sawtoothSymbol θ * F θ := by
    have h0 := Lp.ext_iff.mp hLp_eq
    filter_upwards [h0, hG_mem.coeFn_toLp,
      MeasureTheory.Lp.coeFn_lpSMul (r := 2) DiscreteHilbert.sawtoothSymbolLp (hF_mem.toLp F),
      hsaw_ae, hF_mem.coeFn_toLp] with θ hθ hG hsm hsaw hF
    simp only [smul_eq_mul, Pi.mul_apply] at hsm
    rw [← hG, hθ, hsm, hsaw, hF]
  have hpos_side : ∀ n : ℕ, ∃ t ∈ Set.Ioo (0 : ℝ) (Real.pi / (n + 1 : ℝ)),
      G (t : AddCircle (2 * Real.pi)) =
        DiscreteHilbert.sawtoothSymbol (t : AddCircle (2 * Real.pi)) *
          F (t : AddCircle (2 * Real.pi)) := fun n ↦ by
    let U : Set (AddCircle (2 * Real.pi)) :=
      ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Ioo (0 : ℝ) (Real.pi / (n + 1 : ℝ))
    have hU_open : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    have hU_ne : U.Nonempty := ⟨((Real.pi / (2 * (n + 1 : ℝ)) : ℝ) : AddCircle (2 * Real.pi)),
      Real.pi / (2 * (n + 1 : ℝ)), ⟨by positivity,
        div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)⟩, rfl⟩
    have hpos_meas : 0 < AddCircle.haarAddCircle U :=
      hU_open.measure_pos AddCircle.haarAddCircle hU_ne
    by_contra hnone
    push Not at hnone
    have hnull : AddCircle.haarAddCircle U = 0 :=
      measure_mono_null (fun θ ⟨t, ht, hθ⟩ ↦ hθ ▸ hnone t ht) (ae_iff.mp hae)
    exact hpos_meas.ne' hnull
  have hneg_side : ∀ n : ℕ, ∃ t ∈ Set.Ioo (-(Real.pi / (n + 1 : ℝ))) (0 : ℝ),
      G (t : AddCircle (2 * Real.pi)) =
        DiscreteHilbert.sawtoothSymbol (t : AddCircle (2 * Real.pi)) *
          F (t : AddCircle (2 * Real.pi)) := fun n ↦ by
    let U : Set (AddCircle (2 * Real.pi)) :=
      ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Ioo (-(Real.pi / (n + 1 : ℝ))) (0 : ℝ)
    have hU_open : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
    have hU_ne : U.Nonempty := ⟨((-(Real.pi / (2 * (n + 1 : ℝ))) : ℝ) : AddCircle (2 * Real.pi)),
      -(Real.pi / (2 * (n + 1 : ℝ))), ⟨by
        have hlt : Real.pi / (2 * (n + 1 : ℝ)) < Real.pi / (n + 1 : ℝ) :=
          div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
        linarith,
        neg_lt_zero.mpr (by positivity)⟩, rfl⟩
    have hpos_meas : 0 < AddCircle.haarAddCircle U :=
      hU_open.measure_pos AddCircle.haarAddCircle hU_ne
    by_contra hnone
    push Not at hnone
    have hnull : AddCircle.haarAddCircle U = 0 :=
      measure_mono_null (fun θ ⟨t, ht, hθ⟩ ↦ hθ ▸ hnone t ht) (ae_iff.mp hae)
    exact hpos_meas.ne' hnull
  choose tPos htPos_mem htPos_eq using hpos_side
  choose tNeg htNeg_mem htNeg_eq using hneg_side
  have hpi_lim : Tendsto (fun n : ℕ ↦ Real.pi / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
    exact (tendsto_const_nhds (x := Real.pi)).div_atTop hadd
  have htPos_tendsto : Tendsto tPos atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpi_lim
      (fun n ↦ (htPos_mem n).1.le) (fun n ↦ (htPos_mem n).2.le)
  have htNeg_tendsto : Tendsto tNeg atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hpi_lim.neg) tendsto_const_nhds
      (fun n ↦ (htNeg_mem n).1.le) (fun n ↦ (htNeg_mem n).2.le)
  have hG_pos : G 0 = Complex.I * F 0 := by
    have ht1 : Tendsto (fun n ↦ G (tPos n : AddCircle (2 * Real.pi))) atTop (𝓝 (G 0)) :=
      (hG_cont.continuousAt.tendsto.comp
        (QuotientAddGroup.continuous_mk.continuousAt.tendsto.comp htPos_tendsto)).congr'
        (Eventually.of_forall fun _ ↦ rfl)
    have ht2 : Tendsto (fun n ↦ DiscreteHilbert.sawtoothSymbol (tPos n : AddCircle (2 * Real.pi)) *
        F (tPos n : AddCircle (2 * Real.pi))) atTop (𝓝 (Complex.I * F 0)) := by
      have hsaw : ∀ n : ℕ, DiscreteHilbert.sawtoothSymbol (tPos n : AddCircle (2 * Real.pi)) =
          Complex.I * ((1 - tPos n / Real.pi : ℝ) : ℂ) := fun n ↦
        DiscreteHilbert.sawtoothSymbol_coe_of_Ioo_pos (htPos_mem n).1
          ((htPos_mem n).2.trans_le (div_le_self Real.pi_pos.le (by linarith)))
      have hsaw_lim : Tendsto (fun n ↦ DiscreteHilbert.sawtoothSymbol
          (tPos n : AddCircle (2 * Real.pi))) atTop (𝓝 Complex.I) := by
        simp_rw [hsaw]
        have hr : Tendsto (fun n : ℕ ↦ (1 - tPos n / Real.pi : ℝ)) atTop (𝓝 (1 : ℝ)) := by
          simpa using tendsto_const_nhds.sub (htPos_tendsto.div_const Real.pi)
        simpa using tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hr)
      have hF_lim : Tendsto (fun n ↦ F (tPos n : AddCircle (2 * Real.pi))) atTop (𝓝 (F 0)) :=
        hF_cont.continuousAt.tendsto.comp
          (QuotientAddGroup.continuous_mk.continuousAt.tendsto.comp htPos_tendsto)
      exact hsaw_lim.mul hF_lim
    exact tendsto_nhds_unique ht1 (ht2.congr' (Eventually.of_forall fun n ↦ (htPos_eq n).symm))
  have hG_neg : G 0 = (-Complex.I) * F 0 := by
    have ht1 : Tendsto (fun n ↦ G (tNeg n : AddCircle (2 * Real.pi))) atTop (𝓝 (G 0)) :=
      hG_cont.continuousAt.tendsto.comp
        (QuotientAddGroup.continuous_mk.continuousAt.tendsto.comp htNeg_tendsto)
    have ht2 : Tendsto (fun n ↦ DiscreteHilbert.sawtoothSymbol (tNeg n : AddCircle (2 * Real.pi)) *
        F (tNeg n : AddCircle (2 * Real.pi))) atTop (𝓝 ((-Complex.I) * F 0)) := by
      have hsaw : ∀ n : ℕ, DiscreteHilbert.sawtoothSymbol (tNeg n : AddCircle (2 * Real.pi)) =
          -Complex.I * ((1 + tNeg n / Real.pi : ℝ) : ℂ) := fun n ↦
        DiscreteHilbert.sawtoothSymbol_coe_of_Ioo_neg
          (lt_of_le_of_lt (neg_le_neg (div_le_self Real.pi_pos.le (by linarith)))
            (htNeg_mem n).1)
          (htNeg_mem n).2
      have hsaw_lim : Tendsto (fun n ↦ DiscreteHilbert.sawtoothSymbol
          (tNeg n : AddCircle (2 * Real.pi))) atTop (𝓝 (-Complex.I)) := by
        simp_rw [hsaw]
        have hr : Tendsto (fun n : ℕ ↦ (1 + tNeg n / Real.pi : ℝ)) atTop (𝓝 (1 : ℝ)) := by
          simpa using tendsto_const_nhds.add (htNeg_tendsto.div_const Real.pi)
        simpa using tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hr)
      have hF_lim : Tendsto (fun n ↦ F (tNeg n : AddCircle (2 * Real.pi))) atTop (𝓝 (F 0)) :=
        hF_cont.continuousAt.tendsto.comp
          (QuotientAddGroup.continuous_mk.continuousAt.tendsto.comp htNeg_tendsto)
      exact hsaw_lim.mul hF_lim
    exact tendsto_nhds_unique ht1 (ht2.congr' (Eventually.of_forall fun n ↦ (htNeg_eq n).symm))
  have hF0 : F 0 = 0 := by
    have h2I : (2 : ℂ) * Complex.I * F 0 = 0 := by
      calc (2 : ℂ) * Complex.I * F 0
          = Complex.I * F 0 - (-Complex.I) * F 0 := by ring
      _ = G 0 - G 0 := by rw [← hG_pos, ← hG_neg]
      _ = 0 := sub_self _
    exact (mul_eq_zero.mp h2I).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hk0 : ∀ k : ℤ, fourier (T := 2 * Real.pi) k 0 = 1 := fun k ↦ by
    change fourier k ((0 : ℝ) : AddCircle (2 * Real.pi)) = 1
    rw [fourier_coe_apply]; simp
  have hF0_eq : F 0 = ∑' k : ℤ, a k := by
    change (∑' k : ℤ, a k * fourier (T := 2 * Real.pi) k 0) = ∑' k : ℤ, a k
    simp_rw [hk0, mul_one]
  exact hF0_eq ▸ hF0

/-- Hardy-space cancellation law for `DiscreteHilbert.piHilbertTransform`: if `a ∈ ℓ²(ℤ)`
satisfies both `a ∈ ℓ¹(ℤ)` and `π H_d a ∈ ℓ¹(ℤ)`, then `∑' k : ℤ, a k = 0`. -/
theorem tsum_eq_zero_of_summable_piHilbertTransform (a : lp (fun _ : ℤ ↦ ℂ) 2)
    (ha : Summable fun k : ℤ ↦ ‖a k‖)
    (hHa : Summable fun k : ℤ ↦ ‖DiscreteHilbert.piHilbertTransform a k‖) :
    ∑' k : ℤ, a k = 0 := by
  refine tsum_eq_zero_of_summable_hilbertTransform a ha ?_
  have hterm : (fun k : ℤ ↦ ‖DiscreteHilbert.hilbertTransform a k‖) =
      fun k ↦ Real.pi⁻¹ * ‖DiscreteHilbert.piHilbertTransform a k‖ := by
    ext k
    rw [DiscreteHilbert.piHilbertTransform_apply, lp.coeFn_smul, Pi.smul_apply, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, ← mul_assoc,
      inv_mul_cancel₀ Real.pi_pos.ne', one_mul]
  rw [hterm]
  exact hHa.mul_left Real.pi⁻¹

end DipoleAndCancellation

end PaperLib.BozaCarroDiscreteHardy
