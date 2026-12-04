module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.DiscreteConvolution

/-!
# Quarter-Regularity `H^{d/4} × H^{d/4} → H⁰` Periodic Sobolev Multiplication

This module establishes the critical quarter-regularity bilinear multiplication estimate
`H^{d/4}_{per}(Ω) × H^{d/4}_{per}(Ω) → H⁰_{per}(Ω)` on periodic box Sobolev spaces
`PeriodicBoxSobolev L s` (`PeriodicBox.Basic`, `PeriodicBox.Embedding`) via dyadic frequency-shell
decomposition, together with a sharpness counterexample in dimension `d = 1`:

1. **Quarter-regularity `H^{d/4} × H^{d/4} → H⁰` product (`quarterMul`)**:
   Fourier convolution defines a continuous commutative bilinear multiplication
   `quarterMul L :`
   `PeriodicBoxSobolev L (d / 4) →L[ℂ] PeriodicBoxSobolev L (d / 4) →L[ℂ] PeriodicBoxSobolev L 0`
   with explicit constant `quarterMulConst L`, conjugation symmetry, and compatibility with the
   supercritical algebra product `mul` when `σ > d / 2`.
2. **Sharpness in dimension `d = 1` (`exists_norm_mul_zero_gt_quarter`)**:
   truncated Dirichlet kernels `∑_{j=1}^N e^{i j x}` on `(0, 2π)` demonstrate that no
   `‖u^2‖_{H⁰} ≤ C ‖u‖_{Hˢ}^2` bilinear estimate holds for any `s < 1 / 4`.

## Main declarations

* Quarter-regularity bilinear multiplication: `PeriodicBox.quarterMulConst`,
  `PeriodicBox.quarterMulConst_def`, `PeriodicBox.quarterMulConst_pos`,
  `PeriodicBox.quarterMulConst_nonneg`, `PeriodicBox.quarterMul`, `PeriodicBox.quarterMul_def`,
  `PeriodicBox.quarterMul_coeff`, `PeriodicBox.norm_quarterMul_le`,
  `PeriodicBox.opNorm_quarterMul_le`, `PeriodicBox.quarterMul_comm`,
  `PeriodicBox.conj_quarterMul`, `PeriodicBox.inclusion_mul_eq_quarterMul`.
* Sharpness benchmark: `PeriodicBox.exists_norm_mul_zero_gt_quarter`.
-/

public section

noncomputable section

open scoped ENNReal DiscreteConvolution

namespace PeriodicBox

/-! ### Shared Convolution & `ℝ≥0∞` Helpers -/

section Helpers

variable {d : ℕ}

private theorem ennreal_sq_rpow_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private theorem ennreal_rpow_half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private theorem ennreal_add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b one_le_two
  norm_num [ENNReal.rpow_two] at h; exact h

private theorem ennreal_sum_tsum {ι κ : Type*} (s : Finset ι) (f : ι → κ → ℝ≥0∞) :
    (∑ i ∈ s, ∑' j : κ, f i j) = ∑' j : κ, ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; rw [ih, _root_.tsum_add]

private theorem tsum_sq_enormWeight_mul_enorm_eq {L : Fin d → ℝ} {s : ℝ}
    (u : PeriodicBoxSobolev L s) :
    (∑' k, (ENNReal.ofReal (normWeight L s k) * ‖u.coeff k‖ₑ) ^ 2) = ENNReal.ofReal (‖u‖ ^ 2) := by
  have hsum : HasSum (fun k ↦ (normWeight L s k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
    convert hasSum_norm_sq u using 2 with k; rw [mul_pow, normWeight_sq]
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_pow (mul_nonneg (normWeight_nonneg L s k) (norm_nonneg _)),
    ENNReal.ofReal_mul (normWeight_nonneg L s k), ofReal_norm]

private theorem finset_sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞) :
    (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, g i ^ 2 := by
  have h := ENNReal.inner_le_Lp_mul_Lq s (fun _ ↦ (1 : ℝ≥0∞)) g Real.HolderConjugate.two_two
  simp only [one_mul] at h; refine (pow_le_pow_left' h 2).trans_eq ?_
  simp only [ENNReal.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_pow,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.rpow_two]; norm_num

private theorem weighted_finset_sum_sq_le {ι : Type*} (s : Finset ι) (w g : ι → ℝ≥0∞)
    (hw0 : ∀ i, 0 < w i) (hwT : ∀ i, w i ≠ ⊤) :
    (∑ i ∈ s, g i) ^ 2 ≤ (∑ i ∈ s, w i ^ 2) * ∑ i ∈ s, (w i)⁻¹ ^ 2 * g i ^ 2 := by
  have h := ENNReal.inner_le_Lp_mul_Lq s w (fun i ↦ (w i)⁻¹ * g i) Real.HolderConjugate.two_two
  have hrew : ∑ i ∈ s, w i * ((w i)⁻¹ * g i) = ∑ i ∈ s, g i := Finset.sum_congr rfl fun i _ ↦ by
    rw [← _root_.mul_assoc, ENNReal.mul_inv_cancel (hw0 i).ne' (hwT i), one_mul]
  rw [hrew] at h; refine (pow_le_pow_left' h 2).trans_eq ?_
  simp only [ENNReal.rpow_two, mul_pow, ← ENNReal.rpow_mul_natCast]; norm_num

private theorem memℓp_conv_of_enorm_sq_le {L : Fin d → ℝ} {s₁ s₂ t C : ℝ}
    (u : PeriodicBoxSobolev L s₁) (v : PeriodicBoxSobolev L s₂)
    (hbound : ∑' k, (ENNReal.ofReal (normWeight L t k) *
        ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ) ^ 2 ≤ ENNReal.ofReal ((C * ‖u‖ * ‖v‖) ^ 2)) :
    Memℓp (fun k ↦ normWeight L t k • ∑' m, u.coeff m * v.coeff (k - m)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  have hle : ∑' k, ENNReal.ofReal
      ((normWeight L t k * ‖∑' m, u.coeff m * v.coeff (k - m)‖) ^ 2) ≤
      ENNReal.ofReal ((C * ‖u‖ * ‖v‖) ^ 2) := by
    refine le_trans (le_of_eq (tsum_congr fun k ↦ ?_)) hbound
    rw [ENNReal.ofReal_pow (mul_nonneg (normWeight_nonneg L t k) (norm_nonneg _)),
      ENNReal.ofReal_mul (normWeight_nonneg L t k), ofReal_norm]
  have hsum := (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)).congr
    fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  convert hsum using 1; ext k
  simp [ENNReal.toReal_ofNat, Real.norm_of_nonneg (normWeight_nonneg L t k)]

private theorem norm_conv_le_of_enorm_sq_le {L : Fin d → ℝ} {s₁ s₂ t C : ℝ} (hC : 0 ≤ C)
    (u : PeriodicBoxSobolev L s₁) (v : PeriodicBoxSobolev L s₂)
    (hbound : ∑' k, (ENNReal.ofReal (normWeight L t k) *
        ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ) ^ 2 ≤ ENNReal.ofReal ((C * ‖u‖ * ‖v‖) ^ 2)) :
    ‖(⟨fun k ↦ ∑' m, u.coeff m * v.coeff (k - m),
        memℓp_conv_of_enorm_sq_le u v hbound⟩ : PeriodicBoxSobolev L t)‖ ≤ C * ‖u‖ * ‖v‖ := by
  have hsq : ENNReal.ofReal (‖(⟨fun k ↦ ∑' m, u.coeff m * v.coeff (k - m),
      memℓp_conv_of_enorm_sq_le u v hbound⟩ : PeriodicBoxSobolev L t)‖ ^ 2) ≤
      ENNReal.ofReal ((C * ‖u‖ * ‖v‖) ^ 2) :=
    (tsum_sq_enormWeight_mul_enorm_eq _).symm.trans_le hbound
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hC (norm_nonneg u)) (norm_nonneg v)) two_ne_zero).1
    ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 hsq)

private def mkConvCLM (L : Fin d → ℝ) (s₁ s₂ t C : ℝ) (hC : 0 ≤ C)
    (hsumm : ∀ (u : PeriodicBoxSobolev L s₁) (v : PeriodicBoxSobolev L s₂) (k : Fin d → ℤ),
      Summable fun m : Fin d → ℤ ↦ u.coeff m * v.coeff (k - m))
    (hbound : ∀ (u : PeriodicBoxSobolev L s₁) (v : PeriodicBoxSobolev L s₂),
      ∑' k, (ENNReal.ofReal (normWeight L t k) * ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ) ^ 2 ≤
        ENNReal.ofReal ((C * ‖u‖ * ‖v‖) ^ 2)) :
    PeriodicBoxSobolev L s₁ →L[ℂ] PeriodicBoxSobolev L s₂ →L[ℂ] PeriodicBoxSobolev L t :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ
      (fun u v ↦ ⟨fun k ↦ ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m),
        memℓp_conv_of_enorm_sq_le u v (hbound u v)⟩)
      (fun u₁ u₂ v ↦ by
        ext k; simp only [add_coeff, _root_.add_mul]
        exact (hsumm u₁ v k).tsum_add (hsumm u₂ v k))
      (fun c u v ↦ by ext k; simp only [smul_coeff, _root_.mul_assoc, tsum_mul_left])
      (fun u v₁ v₂ ↦ by
        ext k; simp only [add_coeff, _root_.mul_add]
        exact (hsumm u v₁ k).tsum_add (hsumm u v₂ k))
      (fun c u v ↦ by ext k; simp only [smul_coeff, mul_left_comm, tsum_mul_left]))
    C (fun u v ↦ norm_conv_le_of_enorm_sq_le hC u v (hbound u v))

end Helpers

/-! ### 1. Quarter-Regularity `H^{d/4} × H^{d/4} → H⁰` Product -/

section QuarterMul

variable {d : ℕ}

/-- Explicit positive constant governing the critical quarter-regularity multiplication
`H^{d/4} × H^{d/4} → H⁰`. -/
def quarterMulConst (L : Fin d → ℝ) : ℝ :=
  if 0 < d then
    16 * (2 : ℝ) ^ (2 * (d : ℝ)) * (Real.sqrt (boxVol L))⁻¹ *
      (min 1 (maxLen L)⁻¹) ^ (-((d : ℝ) / 2)) *
      (1 - (2 : ℝ) ^ (-((d : ℝ) / 2)))⁻¹
  else
    (Real.sqrt (boxVol L))⁻¹

theorem quarterMulConst_def (L : Fin d → ℝ) :
    quarterMulConst L =
      if 0 < d then
        16 * (2 : ℝ) ^ (2 * (d : ℝ)) * (Real.sqrt (boxVol L))⁻¹ *
          (min 1 (maxLen L)⁻¹) ^ (-((d : ℝ) / 2)) *
          (1 - (2 : ℝ) ^ (-((d : ℝ) / 2)))⁻¹
      else
        (Real.sqrt (boxVol L))⁻¹ := by rfl

theorem quarterMulConst_pos (L : Fin d → ℝ) : 0 < quarterMulConst L := by
  rw [quarterMulConst_def]; split_ifs with hd
  · have := maxLen_pos L hd; have := lt_min zero_lt_one (inv_pos.2 ‹_›)
    have : (2 : ℝ) ^ (-((d : ℝ) / 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 (by positivity))
    have := Real.sqrt_pos.2 (boxVol_pos L); positivity
  · exact inv_pos.2 (Real.sqrt_pos.2 (boxVol_pos L))

theorem quarterMulConst_nonneg (L : Fin d → ℝ) : 0 ≤ quarterMulConst L :=
  (quarterMulConst_pos L).le

private def dyadicBall (d j : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦
    Finset.Icc (-((2 ^ j : ℕ) : ℤ) + 1) (((2 ^ j : ℕ) : ℤ) - 1)

private theorem mem_dyadicBall {j : ℕ} {k : Fin d → ℤ} :
    k ∈ dyadicBall d j ↔ ∀ i, |k i| < (2 ^ j : ℕ) := by
  simp only [dyadicBall, Fintype.mem_piFinset, Finset.mem_Icc, abs_lt]
  exact forall_congr' fun _ ↦ by omega

private theorem dyadicBall_mono {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    dyadicBall d j₁ ⊆ dyadicBall d j₂ := fun k hk ↦ by
  rw [mem_dyadicBall] at hk ⊢
  have hpow : ((2 ^ j₁ : ℕ) : ℤ) ≤ ((2 ^ j₂ : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right two_pos h
  exact fun i ↦ lt_of_lt_of_le (hk i) hpow

private def dyadicShell (d : ℕ) : ℕ → Finset (Fin d → ℤ)
  | 0 => dyadicBall d 0
  | j + 1 => dyadicBall d (j + 1) \ dyadicBall d j

private theorem dyadicShell_subset_dyadicBall (d j : ℕ) : dyadicShell d j ⊆ dyadicBall d j := by
  cases j with | zero => exact Finset.Subset.rfl | succ _ => exact Finset.sdiff_subset

private theorem card_dyadicShell_le (d j : ℕ) : (dyadicShell d j).card ≤ (2 * 2 ^ j) ^ d := by
  refine (Finset.card_le_card (dyadicShell_subset_dyadicBall d j)).trans ?_
  rw [dyadicBall, Fintype.card_piFinset_const, Int.card_Icc]; exact Nat.pow_le_pow_left (by omega) d

private theorem mem_dyadicShell_succ {j : ℕ} {k : Fin d → ℤ} :
    k ∈ dyadicShell d (j + 1) ↔
      (∀ i, |k i| < (2 ^ (j + 1) : ℕ)) ∧ (∃ i, ((2 ^ j : ℕ) : ℤ) ≤ |k i|) := by
  simp only [dyadicShell, Finset.mem_sdiff, mem_dyadicBall, not_forall, not_lt]

private theorem existsUnique_mem_dyadicShell (k : Fin d → ℤ) : ∃! j : ℕ, k ∈ dyadicShell d j := by
  have hex : ∃ j : ℕ, k ∈ dyadicBall d j := by
    refine ⟨Finset.univ.sup (fun i : Fin d ↦ (k i).natAbs) + 1, ?_⟩
    rw [mem_dyadicBall]; intro i
    have h1 : (k i).natAbs ≤ Finset.univ.sup (fun i' : Fin d ↦ (k i').natAbs) :=
      Finset.le_sup (f := fun i' : Fin d ↦ (k i').natAbs) (Finset.mem_univ i)
    have h2 : (k i).natAbs < 2 ^ (Finset.univ.sup (fun i' : Fin d ↦ (k i').natAbs) + 1) :=
      lt_of_le_of_lt h1 (lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right one_lt_two (by omega)))
    have habs_cast : |k i| = ((k i).natAbs : ℤ) := Int.abs_eq_natAbs (k i)
    omega
  classical
  let j₀ := Nat.find hex
  have hj₀ : k ∈ dyadicBall d j₀ := Nat.find_spec hex
  have hmem : k ∈ dyadicShell d j₀ := by
    cases h : j₀ with
    | zero => simpa [dyadicShell, h] using hj₀
    | succ m =>
      rw [dyadicShell, Finset.mem_sdiff]
      exact ⟨by simpa [h] using hj₀, fun hprev ↦ Nat.find_min hex (by omega : m < j₀) hprev⟩
  refine ⟨j₀, hmem, fun j hj ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · cases hj₀_s : j₀ with
    | zero => omega
    | succ m =>
      rw [hj₀_s, dyadicShell, Finset.mem_sdiff] at hmem
      exact hmem.2 (dyadicBall_mono (by omega : j ≤ m) (dyadicShell_subset_dyadicBall d j hj))
  · cases hj_s : j with
    | zero => omega
    | succ m =>
      rw [hj_s, dyadicShell, Finset.mem_sdiff] at hj
      exact hj.2 (dyadicBall_mono (by omega : j₀ ≤ m) (dyadicShell_subset_dyadicBall d j₀ hmem))

private def dyadicShellEquiv (d : ℕ) : (Σ j : ℕ, {k : Fin d → ℤ // k ∈ dyadicShell d j}) ≃
    (Fin d → ℤ) where
  toFun p := p.2.1
  invFun k := ⟨Classical.choose (existsUnique_mem_dyadicShell k),
    ⟨k, (Classical.choose_spec (existsUnique_mem_dyadicShell k)).1⟩⟩
  left_inv p := by
    rcases p with ⟨j, ⟨k, hk⟩⟩
    have hj : Classical.choose (existsUnique_mem_dyadicShell k) = j :=
      ((Classical.choose_spec (existsUnique_mem_dyadicShell k)).2 j hk).symm
    subst hj; rfl
  right_inv _ := rfl

private theorem tsum_eq_tsum_dyadicShell {α : Type*} [AddCommMonoid α] [CompleteLattice α]
    [CanonicallyOrderedAdd α] [TopologicalSpace α] [SupConvergenceClass α] [ContinuousAdd α]
    [T3Space α] (f : (Fin d → ℤ) → α) :
    ∑' k : Fin d → ℤ, f k = ∑' j : ℕ, ∑ k ∈ dyadicShell d j, f k := by
  rw [← (dyadicShellEquiv d).tsum_eq, _root_.tsum_sigma']
  exact tsum_congr fun j ↦ Finset.tsum_subtype (dyadicShell d j) f

private theorem dyadicShell_add_upper {j₁ j₂ j₃ : ℕ} {m n : Fin d → ℤ}
    (hm : m ∈ dyadicShell d j₁) (hn : n ∈ dyadicShell d j₂)
    (hmn : m + n ∈ dyadicShell d j₃) : j₃ ≤ max j₁ j₂ + 1 := by
  by_contra hgt
  have hball : m + n ∈ dyadicBall d (max j₁ j₂ + 1) := by
    rw [mem_dyadicBall]; intro i
    have hm' := mem_dyadicBall.1 (dyadicShell_subset_dyadicBall d j₁ hm) i
    have hn' := mem_dyadicBall.1 (dyadicShell_subset_dyadicBall d j₂ hn) i
    have hp1 : ((2 ^ j₁ : ℕ) : ℤ) ≤ ((2 ^ max j₁ j₂ : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right two_pos (le_max_left j₁ j₂)
    have hp2 : ((2 ^ j₂ : ℕ) : ℤ) ≤ ((2 ^ max j₁ j₂ : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right two_pos (le_max_right j₁ j₂)
    have hpow : ((2 ^ (max j₁ j₂ + 1) : ℕ) : ℤ) =
        ((2 ^ max j₁ j₂ : ℕ) : ℤ) + ((2 ^ max j₁ j₂ : ℕ) : ℤ) := by push_cast; ring
    have habs : |(m + n) i| ≤ |m i| + |n i| := abs_add_le (m i) (n i)
    omega
  cases hj₃ : j₃ with
  | zero => omega
  | succ m₃ =>
    rw [hj₃, dyadicShell, Finset.mem_sdiff] at hmn
    exact hmn.2 (dyadicBall_mono (by omega : max j₁ j₂ + 1 ≤ m₃) hball)

private theorem dyadicShell_add_high_low {j₁ j₂ j₃ : ℕ} {m n : Fin d → ℤ}
    (hm : m ∈ dyadicShell d j₁) (hn : n ∈ dyadicShell d j₂)
    (hmn : m + n ∈ dyadicShell d j₃) (hsep : j₂ + 2 ≤ j₁) : j₁ ≤ j₃ + 1 := by
  by_contra hlt
  have hj₁ : j₁ = (j₁ - 1) + 1 := by omega
  rw [hj₁, mem_dyadicShell_succ] at hm; obtain ⟨_, i, hi⟩ := hm
  have hn' := mem_dyadicBall.1 (dyadicShell_subset_dyadicBall d j₂ hn) i
  have hmn' := mem_dyadicBall.1 (dyadicShell_subset_dyadicBall d j₃ hmn) i
  have hp_j₂ : ((2 ^ j₂ : ℕ) : ℤ) ≤ ((2 ^ (j₁ - 2) : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right two_pos (by omega : j₂ ≤ j₁ - 2)
  have hp_j₃ : ((2 ^ j₃ : ℕ) : ℤ) ≤ ((2 ^ (j₁ - 2) : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right two_pos (by omega : j₃ ≤ j₁ - 2)
  have hp_split : ((2 ^ (j₁ - 1) : ℕ) : ℤ) =
      ((2 ^ (j₁ - 2) : ℕ) : ℤ) + ((2 ^ (j₁ - 2) : ℕ) : ℤ) := by
    have hpow : 2 ^ (j₁ - 1) = 2 ^ ((j₁ - 2) + 1) := by congr 1; omega
    rw [hpow, Nat.pow_succ]; push_cast; ring
  have habs : |m i| ≤ |(m + n) i| + |n i| := by
    simpa [sub_eq_add_neg] using abs_add_le ((m + n) i) (-n i)
  omega

private theorem sobolevWeight_quarter_ge_of_mem_dyadicShell (L : Fin d → ℝ) (hd : 0 < d) {j : ℕ}
    {k : Fin d → ℤ} (hk : k ∈ dyadicShell d j) :
    (min 1 (maxLen L)⁻¹) ^ ((d : ℝ) / 4) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 4) ≤
      sobolevWeight L ((d : ℝ) / 4) k := by
  have hc_pos : 0 < min 1 (maxLen L)⁻¹ := lt_min zero_lt_one (inv_pos.2 (maxLen_pos L hd))
  have hsqrt : min 1 (maxLen L)⁻¹ * (2 : ℝ) ^ j ≤ Real.sqrt (1 + freqSq L k) := by
    cases j with
    | zero =>
      simp only [pow_zero, mul_one]
      exact (min_le_left 1 (maxLen L)⁻¹).trans
        (Real.sqrt_one.symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (freqSq_nonneg L k))))
    | succ m =>
      obtain ⟨_, i, hi⟩ := mem_dyadicShell_succ.1 hk
      have hi' : (2 : ℝ) ^ m ≤ |(k i : ℝ)| := by exact_mod_cast hi
      have hfreq : min 1 (maxLen L)⁻¹ * (2 : ℝ) ^ (m + 1) ≤ |freq L k i| := by
        rw [freq_def, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
          abs_of_pos (safeLen_pos (L i))]
        have hnum : (2 : ℝ) ^ (m + 1) ≤ 2 * Real.pi * |(k i : ℝ)| := by
          have hpi : (1 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.two_le_pi
          calc (2 : ℝ) ^ (m + 1) = 2 * 1 * (2 : ℝ) ^ m := by rw [pow_succ]; ring
            _ ≤ 2 * Real.pi * |(k i : ℝ)| := by gcongr
        calc min 1 (maxLen L)⁻¹ * (2 : ℝ) ^ (m + 1) ≤ (maxLen L)⁻¹ * (2 : ℝ) ^ (m + 1) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = (2 : ℝ) ^ (m + 1) / maxLen L := by rw [inv_mul_eq_div]
          _ ≤ 2 * Real.pi * |(k i : ℝ)| / safeLen (L i) :=
              div_le_div₀ (by positivity) hnum (safeLen_pos (L i)) (le_maxLen L i)
      have hsq_i : freq L k i ^ 2 ≤ 1 + freqSq L k := by
        have hle : freq L k i ^ 2 ≤ freqSq L k := by
          rw [freqSq_def]; exact Finset.single_le_sum (fun i' _ ↦ sq_nonneg _) (Finset.mem_univ i)
        linarith
      exact hfreq.trans ((Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq_i))
  have hrpow := Real.rpow_le_rpow (by positivity) hsqrt (by positivity : (0 : ℝ) ≤ (d : ℝ) / 4)
  rw [Real.mul_rpow hc_pos.le (by positivity)] at hrpow; refine hrpow.trans_eq ?_
  rw [sobolevWeight_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith [freqSq_nonneg L k])]
  congr 1; ring

private def quarterScale (L : Fin d → ℝ) : ℝ :=
  (Real.sqrt (boxVol L))⁻¹ * (min 1 (maxLen L)⁻¹) ^ (-((d : ℝ) / 4))

private theorem quarterScale_pos (L : Fin d → ℝ) (hd : 0 < d) : 0 < quarterScale L := by
  have := maxLen_pos L hd; have := lt_min zero_lt_one (inv_pos.2 ‹_›)
  have := Real.sqrt_pos.2 (boxVol_pos L); dsimp only [quarterScale]; positivity

private def shellSlice (L : Fin d → ℝ) (u : PeriodicBoxSobolev L ((d : ℝ) / 4)) (j : ℕ)
    (k : Fin d → ℤ) : ℝ≥0∞ :=
  if k ∈ dyadicShell d j then ‖u.coeff k‖ₑ else 0

private def shellEnergy (L : Fin d → ℝ) (u : PeriodicBoxSobolev L ((d : ℝ) / 4)) (j : ℕ) : ℝ≥0∞ :=
  (∑ k ∈ dyadicShell d j, (ENNReal.ofReal (normWeight L ((d : ℝ) / 4) k) * ‖u.coeff k‖ₑ) ^ 2) ^
    (1 / 2 : ℝ)

private theorem shellEnergy_sq (L : Fin d → ℝ) (u : PeriodicBoxSobolev L ((d : ℝ) / 4)) (j : ℕ) :
    shellEnergy L u j ^ 2 =
      ∑ k ∈ dyadicShell d j,
        (ENNReal.ofReal (normWeight L ((d : ℝ) / 4) k) * ‖u.coeff k‖ₑ) ^ 2 := by
  dsimp only [shellEnergy]; exact ennreal_rpow_half_sq _

private theorem tsum_shellEnergy_sq (L : Fin d → ℝ) (u : PeriodicBoxSobolev L ((d : ℝ) / 4)) :
    ∑' j : ℕ, shellEnergy L u j ^ 2 = ENNReal.ofReal (‖u‖ ^ 2) := by
  simp_rw [shellEnergy_sq]; rw [← tsum_eq_tsum_dyadicShell, tsum_sq_enormWeight_mul_enorm_eq]

private theorem tsum_shellSlice_sq_le (L : Fin d → ℝ) (hd : 0 < d)
    (u : PeriodicBoxSobolev L ((d : ℝ) / 4)) (j : ℕ) :
    ∑' k, shellSlice L u j k ^ 2 ≤
      (ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j) ^ (-((d : ℝ) / 4))) *
        shellEnergy L u j) ^ 2 := by
  have hc_pos : 0 < min 1 (maxLen L)⁻¹ := lt_min zero_lt_one (inv_pos.2 (maxLen_pos L hd))
  have hV : 0 < Real.sqrt (boxVol L) := Real.sqrt_pos.2 (boxVol_pos L)
  have hq : 0 < quarterScale L := quarterScale_pos L hd
  have hsum : ∑' k, shellSlice L u j k ^ 2 = ∑ k ∈ dyadicShell d j, ‖u.coeff k‖ₑ ^ 2 := by
    rw [tsum_eq_sum (s := dyadicShell d j) fun k hk ↦ by simp [shellSlice, hk]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [shellSlice, hk]
  rw [hsum, mul_pow, shellEnergy_sq, Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
  have hw_ge := sobolevWeight_quarter_ge_of_mem_dyadicShell L hd hk
  have h1 : (1 : ℝ≥0∞) ≤
      ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j) ^ (-((d : ℝ) / 4)) *
        normWeight L ((d : ℝ) / 4) k) := by
    rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_; dsimp only [quarterScale]
    rw [normWeight_def, Real.rpow_neg hc_pos.le, Real.rpow_neg (by positivity)]
    have hprod : 0 < Real.sqrt (boxVol L) *
        ((min 1 (maxLen L)⁻¹) ^ ((d : ℝ) / 4) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 4)) := by positivity
    rw [show (Real.sqrt (boxVol L))⁻¹ * ((min 1 (maxLen L)⁻¹) ^ ((d : ℝ) / 4))⁻¹ *
        (((2 : ℝ) ^ j) ^ ((d : ℝ) / 4))⁻¹ *
        (Real.sqrt (boxVol L) * sobolevWeight L ((d : ℝ) / 4) k) =
      (Real.sqrt (boxVol L) * sobolevWeight L ((d : ℝ) / 4) k) /
        (Real.sqrt (boxVol L) * ((min 1 (maxLen L)⁻¹) ^ ((d : ℝ) / 4) *
          ((2 : ℝ) ^ j) ^ ((d : ℝ) / 4))) by ring, one_le_div hprod]
    exact mul_le_mul_of_nonneg_left hw_ge hV.le
  have hmul : ‖u.coeff k‖ₑ ≤
      ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j) ^ (-((d : ℝ) / 4))) *
        (ENNReal.ofReal (normWeight L ((d : ℝ) / 4) k) * ‖u.coeff k‖ₑ) := by
    calc ‖u.coeff k‖ₑ = 1 * ‖u.coeff k‖ₑ := (one_mul _).symm
      _ ≤ ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j) ^ (-((d : ℝ) / 4)) *
            normWeight L ((d : ℝ) / 4) k) * ‖u.coeff k‖ₑ := by gcongr
      _ = ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j) ^ (-((d : ℝ) / 4))) *
            (ENNReal.ofReal (normWeight L ((d : ℝ) / 4) k) * ‖u.coeff k‖ₑ) := by
          rw [ENNReal.ofReal_mul (by positivity), _root_.mul_assoc]
  exact (pow_le_pow_left' hmul 2).trans_eq (mul_pow _ _ 2)

private theorem tsum_shellSlice_le (L : Fin d → ℝ) (hd : 0 < d)
    (u : PeriodicBoxSobolev L ((d : ℝ) / 4)) (j : ℕ) :
    ∑' k, shellSlice L u j k ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) * quarterScale L * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 4)) *
        shellEnergy L u j := by
  have hq : 0 < quarterScale L := quarterScale_pos L hd
  have hsum : ∑' k, shellSlice L u j k = ∑ k ∈ dyadicShell d j, ‖u.coeff k‖ₑ := by
    rw [tsum_eq_sum (s := dyadicShell d j) fun k hk ↦ by simp [shellSlice, hk]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [shellSlice, hk]
  have hsq : (∑' k, shellSlice L u j k) ^ 2 ≤
      (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) * quarterScale L * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 4)) *
        shellEnergy L u j) ^ 2 := by
    rw [hsum]
    refine (finset_sum_sq_le_card_mul_sum_sq (dyadicShell d j) fun k ↦ ‖u.coeff k‖ₑ).trans ?_
    have hcard : ((dyadicShell d j).card : ℝ≥0∞) ≤
        ENNReal.ofReal (((2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2)) ^ 2) := by
      rw [← ENNReal.ofReal_natCast]; refine ENNReal.ofReal_le_ofReal ?_
      refine (Nat.cast_le.2 (card_dyadicShell_le d j) :
        ((dyadicShell d j).card : ℝ) ≤ (((2 * 2 ^ j) ^ d : ℕ) : ℝ)).trans_eq ?_
      push_cast
      rw [mul_pow, ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_natCast ((2 : ℝ) ^ j) d,
        mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast (((2 : ℝ) ^ j) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul (by positivity)]
      congr 1 <;> [congr 1; congr 1] <;> ring
    have hsum_eq : ∑ k ∈ dyadicShell d j, ‖u.coeff k‖ₑ ^ 2 = ∑' k, shellSlice L u j k ^ 2 := by
      rw [tsum_eq_sum (s := dyadicShell d j) fun k hk ↦ by simp [shellSlice, hk]]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [shellSlice, hk]
    calc ((dyadicShell d j).card : ℝ≥0∞) * ∑ k ∈ dyadicShell d j, ‖u.coeff k‖ₑ ^ 2 ≤
          ENNReal.ofReal (((2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2)) ^ 2) *
            (ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j) ^ (-((d : ℝ) / 4))) *
              shellEnergy L u j) ^ 2 := by
          rw [hsum_eq]; exact mul_le_mul' hcard (tsum_shellSlice_sq_le L hd u j)
      _ = (ENNReal.ofReal (((2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2)) ^ 2) *
            ENNReal.ofReal ((quarterScale L * ((2 : ℝ) ^ j) ^ (-((d : ℝ) / 4))) ^ 2)) *
            shellEnergy L u j ^ 2 := by
          rw [mul_pow (ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j) ^ (-((d : ℝ) / 4)))),
            ← ENNReal.ofReal_pow (by positivity) 2, _root_.mul_assoc]
      _ = ENNReal.ofReal (((2 : ℝ) ^ ((d : ℝ) / 2) * quarterScale L *
            ((2 : ℝ) ^ j) ^ ((d : ℝ) / 4)) ^ 2) * shellEnergy L u j ^ 2 := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]; congr 2
          have hpow_id : ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ (-((d : ℝ) / 4)) =
              ((2 : ℝ) ^ j) ^ ((d : ℝ) / 4) := by
            rw [← Real.rpow_add (by positivity)]; congr 1; ring
          calc ((2 : ℝ) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2)) ^ 2 *
                (quarterScale L * ((2 : ℝ) ^ j) ^ (-((d : ℝ) / 4))) ^ 2 =
              ((2 : ℝ) ^ ((d : ℝ) / 2) * quarterScale L *
                (((2 : ℝ) ^ j) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ (-((d : ℝ) / 4)))) ^ 2 := by ring
            _ = ((2 : ℝ) ^ ((d : ℝ) / 2) * quarterScale L *
                  ((2 : ℝ) ^ j) ^ ((d : ℝ) / 4)) ^ 2 := by rw [hpow_id]
      _ = (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) * quarterScale L *
            ((2 : ℝ) ^ j) ^ ((d : ℝ) / 4)) * shellEnergy L u j) ^ 2 := by
          rw [mul_pow (ENNReal.ofReal _) (shellEnergy L u j), ENNReal.ofReal_pow (by positivity) 2]
  have hmono : ((∑' k, shellSlice L u j k) ^ 2) ^ (1 / 2 : ℝ) ≤
      ((ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) * quarterScale L * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 4)) *
        shellEnergy L u j) ^ 2) ^ (1 / 2 : ℝ) := by gcongr
  rwa [ennreal_sq_rpow_half, ennreal_sq_rpow_half] at hmono

private theorem quarter_hl_coeff_alg {V c r : ℝ} (hV : V ≠ 0) (hc : 0 < c)
    {j₁ j₂ : ℕ} (hj : j₂ ≤ j₁) :
    V ^ 2 * ((2 : ℝ) ^ (r / 2) * (V⁻¹ * c ^ (-(r / 4))) * ((2 : ℝ) ^ j₂) ^ (r / 4)) ^ 2 *
        (V⁻¹ * c ^ (-(r / 4)) * ((2 : ℝ) ^ j₁) ^ (-(r / 4))) ^ 2 =
      ((2 : ℝ) ^ (r / 2) * V⁻¹ * c ^ (-(r / 2))) ^ 2 * ((2 : ℝ) ^ (-(r / 2))) ^ (j₁ - j₂) := by
  have hc_id : c ^ (-(r / 4)) * c ^ (-(r / 4)) = c ^ (-(r / 2)) := by
    rw [← Real.rpow_add hc]; congr 1; ring
  have hj_eq : (j₁ : ℝ) = ((j₁ - j₂ : ℕ) : ℝ) + (j₂ : ℝ) := by rw [Nat.cast_sub hj]; ring
  have hpow_j₁ : ((2 : ℝ) ^ j₁) ^ (-(r / 4)) =
      ((2 : ℝ) ^ (j₁ - j₂)) ^ (-(r / 4)) * ((2 : ℝ) ^ j₂) ^ (-(r / 4)) := by
    rw [← Real.rpow_natCast (2 : ℝ) j₁, hj_eq, Real.rpow_add two_pos,
      Real.mul_rpow (by positivity) (by positivity), Real.rpow_natCast, Real.rpow_natCast]
  have hpow_j₂ : ((2 : ℝ) ^ j₂) ^ (r / 4) * ((2 : ℝ) ^ j₂) ^ (-(r / 4)) = 1 := by
    rw [← Real.rpow_add (by positivity)]; simp
  have hrho_pow : (((2 : ℝ) ^ (j₁ - j₂)) ^ (-(r / 4))) ^ 2 =
      ((2 : ℝ) ^ (-(r / 2))) ^ (j₁ - j₂) := by
    rw [← Real.rpow_natCast (((2 : ℝ) ^ (j₁ - j₂)) ^ (-(r / 4))) 2,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (2 : ℝ) (j₁ - j₂),
      ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast ((2 : ℝ) ^ (-(r / 2))) (j₁ - j₂), ← Real.rpow_mul zero_le_two]
    congr 1; push_cast; ring
  calc V ^ 2 * ((2 : ℝ) ^ (r / 2) * (V⁻¹ * c ^ (-(r / 4))) * ((2 : ℝ) ^ j₂) ^ (r / 4)) ^ 2 *
        (V⁻¹ * c ^ (-(r / 4)) * ((2 : ℝ) ^ j₁) ^ (-(r / 4))) ^ 2 =
      (V * V⁻¹) ^ 2 * ((2 : ℝ) ^ (r / 2) * V⁻¹ * (c ^ (-(r / 4)) * c ^ (-(r / 4))) *
        (((2 : ℝ) ^ j₂) ^ (r / 4) * ((2 : ℝ) ^ j₂) ^ (-(r / 4))) *
        ((2 : ℝ) ^ (j₁ - j₂)) ^ (-(r / 4))) ^ 2 := by rw [hpow_j₁]; ring
    _ = 1 ^ 2 * ((2 : ℝ) ^ (r / 2) * V⁻¹ * c ^ (-(r / 2)) * 1 *
          ((2 : ℝ) ^ (j₁ - j₂)) ^ (-(r / 4))) ^ 2 := by rw [mul_inv_cancel₀ hV, hc_id, hpow_j₂]
    _ = ((2 : ℝ) ^ (r / 2) * V⁻¹ * c ^ (-(r / 2))) ^ 2 * ((2 : ℝ) ^ (-(r / 2))) ^ (j₁ - j₂) := by
        rw [one_pow, one_mul, mul_one, mul_pow, hrho_pow]

private theorem quarter_hh_coeff_alg {V c r : ℝ} (hV : 0 < V) (hc : 0 < c) (hr : 0 ≤ r)
    {j₁ j₂ j₃ : ℕ} (h12 : j₁ ≤ j₂ + 1) (h31 : j₃ ≤ j₁ + 2) :
    ((2 * 2 ^ j₃) ^ r : ℝ) * V ^ 2 *
        (V⁻¹ * c ^ (-(r / 4)) * ((2 : ℝ) ^ j₁) ^ (-(r / 4))) ^ 2 *
        (V⁻¹ * c ^ (-(r / 4)) * ((2 : ℝ) ^ j₂) ^ (-(r / 4))) ^ 2 ≤
      ((2 : ℝ) ^ (7 * r / 4) * V⁻¹ * c ^ (-(r / 2))) ^ 2 *
        (((2 : ℝ) ^ (-(r / 2))) ^ (j₁ + 2 - j₃)) ^ 2 := by
  have hj12 : ((2 : ℝ) ^ j₂) ^ (-(r / 4)) ≤
      (2 : ℝ) ^ (r / 4) * ((2 : ℝ) ^ j₁) ^ (-(r / 4)) := by
    have hle : ((2 : ℝ) ^ (j₂ + 1)) ^ (-(r / 4)) ≤ ((2 : ℝ) ^ j₁) ^ (-(r / 4)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (pow_le_pow_right₀ one_le_two h12) (neg_nonpos.2 (div_nonneg hr (by norm_num)))
    have heq2 : ((2 : ℝ) ^ (j₂ + 1)) ^ (-(r / 4)) =
        (2 : ℝ) ^ (-(r / 4)) * ((2 : ℝ) ^ j₂) ^ (-(r / 4)) := by
      rw [pow_succ', Real.mul_rpow (by positivity) (by positivity)]
    calc ((2 : ℝ) ^ j₂) ^ (-(r / 4)) =
          (2 : ℝ) ^ (r / 4) * ((2 : ℝ) ^ (-(r / 4)) * ((2 : ℝ) ^ j₂) ^ (-(r / 4))) := by
          rw [← _root_.mul_assoc, ← Real.rpow_add two_pos]; simp
      _ = (2 : ℝ) ^ (r / 4) * ((2 : ℝ) ^ (j₂ + 1)) ^ (-(r / 4)) := by rw [heq2]
      _ ≤ (2 : ℝ) ^ (r / 4) * ((2 : ℝ) ^ j₁) ^ (-(r / 4)) := by gcongr
  have hpow_j3 : ((2 : ℝ) ^ j₃) ^ (r / 2) * ((2 : ℝ) ^ j₁) ^ (-(r / 2)) =
      (2 : ℝ) ^ r * ((2 : ℝ) ^ (-(r / 2))) ^ (j₁ + 2 - j₃) := by
    have hj_eq : ((j₁ + 2 : ℕ) : ℝ) = ((j₁ + 2 - j₃ : ℕ) : ℝ) + (j₃ : ℝ) := by
      rw [Nat.cast_sub h31]; ring
    have hsplit : ((2 : ℝ) ^ (j₁ + 2)) ^ (-(r / 2)) =
        ((2 : ℝ) ^ (-(r / 2))) ^ (j₁ + 2 - j₃) * ((2 : ℝ) ^ j₃) ^ (-(r / 2)) := by
      have ha : ((2 : ℝ) ^ (j₁ + 2)) ^ (-(r / 2)) =
          (2 : ℝ) ^ (((j₁ + 2 - j₃ : ℕ) : ℝ) * -(r / 2) + (j₃ : ℝ) * -(r / 2)) := by
        rw [← Real.rpow_natCast (2 : ℝ) (j₁ + 2), hj_eq, ← Real.rpow_mul zero_le_two]; ring_nf
      have hb : ((2 : ℝ) ^ (-(r / 2))) ^ (j₁ + 2 - j₃) =
          (2 : ℝ) ^ (((j₁ + 2 - j₃ : ℕ) : ℝ) * -(r / 2)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(r / 2))) (j₁ + 2 - j₃),
          ← Real.rpow_mul zero_le_two]; ring_nf
      have hc' : ((2 : ℝ) ^ j₃) ^ (-(r / 2)) = (2 : ℝ) ^ ((j₃ : ℝ) * -(r / 2)) := by
        rw [← Real.rpow_natCast (2 : ℝ) j₃, ← Real.rpow_mul zero_le_two]
      rw [ha, hb, hc', Real.rpow_add two_pos]
    have hshift : ((2 : ℝ) ^ j₁) ^ (-(r / 2)) =
        (2 : ℝ) ^ r * ((2 : ℝ) ^ (j₁ + 2)) ^ (-(r / 2)) := by
      rw [pow_add, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul zero_le_two,
        mul_left_comm, ← Real.rpow_add two_pos,
        show r + ((2 : ℕ) : ℝ) * -(r / 2) = 0 by push_cast; ring, Real.rpow_zero, mul_one]
    calc ((2 : ℝ) ^ j₃) ^ (r / 2) * ((2 : ℝ) ^ j₁) ^ (-(r / 2)) =
          (2 : ℝ) ^ r * ((2 : ℝ) ^ (-(r / 2))) ^ (j₁ + 2 - j₃) *
            (((2 : ℝ) ^ j₃) ^ (r / 2) * ((2 : ℝ) ^ j₃) ^ (-(r / 2))) := by rw [hshift, hsplit]; ring
      _ = (2 : ℝ) ^ r * ((2 : ℝ) ^ (-(r / 2))) ^ (j₁ + 2 - j₃) := by
          rw [← Real.rpow_add (by positivity)]; simp
  have hc_id : c ^ (-(r / 4)) * c ^ (-(r / 4)) = c ^ (-(r / 2)) := by
    rw [← Real.rpow_add hc]; congr 1; ring
  have hj1_sq : ((2 : ℝ) ^ j₁) ^ (-(r / 4)) * ((2 : ℝ) ^ j₁) ^ (-(r / 4)) =
      ((2 : ℝ) ^ j₁) ^ (-(r / 2)) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  have hball_eq : ((2 * 2 ^ j₃) ^ r : ℝ) = ((2 : ℝ) ^ (r / 2) * ((2 : ℝ) ^ j₃) ^ (r / 2)) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (r / 2)) 2, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast (((2 : ℝ) ^ j₃) ^ (r / 2)) 2, ← Real.rpow_mul (by positivity),
      ← Real.mul_rpow zero_le_two (by positivity)]; congr 1; ring
  have hd_comb : (2 : ℝ) ^ (r / 2) * (2 : ℝ) ^ (r / 4) * (2 : ℝ) ^ r =
      (2 : ℝ) ^ (7 * r / 4) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
  calc ((2 * 2 ^ j₃) ^ r : ℝ) * V ^ 2 *
        (V⁻¹ * c ^ (-(r / 4)) * ((2 : ℝ) ^ j₁) ^ (-(r / 4))) ^ 2 *
        (V⁻¹ * c ^ (-(r / 4)) * ((2 : ℝ) ^ j₂) ^ (-(r / 4))) ^ 2 ≤
      ((2 * 2 ^ j₃) ^ r : ℝ) * V ^ 2 *
        (V⁻¹ * c ^ (-(r / 4)) * ((2 : ℝ) ^ j₁) ^ (-(r / 4))) ^ 2 *
        (V⁻¹ * c ^ (-(r / 4)) * ((2 : ℝ) ^ (r / 4) * ((2 : ℝ) ^ j₁) ^ (-(r / 4)))) ^ 2 := by gcongr
    _ = (V * V⁻¹) ^ 2 *
          ((2 : ℝ) ^ (r / 2) * (2 : ℝ) ^ (r / 4) * V⁻¹ * (c ^ (-(r / 4)) * c ^ (-(r / 4))) *
            (((2 : ℝ) ^ j₃) ^ (r / 2) *
              (((2 : ℝ) ^ j₁) ^ (-(r / 4)) * ((2 : ℝ) ^ j₁) ^ (-(r / 4))))) ^ 2 := by
        rw [hball_eq]; ring
    _ = 1 ^ 2 * (((2 : ℝ) ^ (7 * r / 4) * V⁻¹ * c ^ (-(r / 2))) *
          ((2 : ℝ) ^ (-(r / 2))) ^ (j₁ + 2 - j₃)) ^ 2 := by
        rw [mul_inv_cancel₀ hV.ne', hc_id, hj1_sq, hpow_j3]
        have hrearr : (2 : ℝ) ^ (r / 2) * (2 : ℝ) ^ (r / 4) * V⁻¹ * c ^ (-(r / 2)) *
            ((2 : ℝ) ^ r * ((2 : ℝ) ^ (-(r / 2))) ^ (j₁ + 2 - j₃)) =
            ((2 : ℝ) ^ (r / 2) * (2 : ℝ) ^ (r / 4) * (2 : ℝ) ^ r) * V⁻¹ * c ^ (-(r / 2)) *
              ((2 : ℝ) ^ (-(r / 2))) ^ (j₁ + 2 - j₃) := by ring
        rw [hrearr, hd_comb]
    _ = ((2 : ℝ) ^ (7 * r / 4) * V⁻¹ * c ^ (-(r / 2))) ^ 2 *
          (((2 : ℝ) ^ (-(r / 2))) ^ (j₁ + 2 - j₃)) ^ 2 := by rw [one_pow, one_mul, mul_pow]

private theorem tsum_dyadic_band_le {d : ℕ} {F : ℕ → ℕ → (Fin d → ℤ) → ℝ≥0∞}
    {w A B : ℕ → ℝ≥0∞} {C G : ℝ≥0∞}
    (hw_pos : ∀ s, 0 < w s) (hw_top : ∀ s, w s ≠ ⊤)
    (hw_sum : ∀ j, ∑ l ∈ Finset.range (j + 1), w (j - l) ^ 2 ≤ G)
    (hpair : ∀ {j l : ℕ}, l ≤ j → ∑' k, F j l k ^ 2 ≤ C * w (j - l) ^ 2 * A j ^ 2 * B l ^ 2) :
    ∑' j₃ : ℕ, ∑ k ∈ dyadicShell d j₃,
      (∑ j ∈ Finset.Icc (j₃ - 1) (j₃ + 1), ∑ l ∈ Finset.range (j + 1), F j l k) ^ 2 ≤
      9 * C * G * (∑' j : ℕ, A j ^ 2) * (∑' l : ℕ, B l ^ 2) := by
  have hw_id (s : ℕ) : (w s)⁻¹ ^ 2 * w s ^ 2 = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel (hw_pos s).ne' (hw_top s), one_pow]
  have hterm (j₃ : ℕ) :
      ∑ k ∈ dyadicShell d j₃,
        (∑ j ∈ Finset.Icc (j₃ - 1) (j₃ + 1), ∑ l ∈ Finset.range (j + 1), F j l k) ^ 2 ≤
        3 * ∑ j ∈ Finset.Icc (j₃ - 1) (j₃ + 1), C * G * A j ^ 2 * (∑' l : ℕ, B l ^ 2) := by
    have hcard3 : ((Finset.Icc (j₃ - 1) (j₃ + 1)).card : ℝ≥0∞) ≤ 3 := by
      have hc : (Finset.Icc (j₃ - 1) (j₃ + 1)).card ≤ 3 := by rw [Nat.card_Icc]; omega
      exact_mod_cast hc
    have hsum_k :
        ∑ k ∈ dyadicShell d j₃,
          (∑ j ∈ Finset.Icc (j₃ - 1) (j₃ + 1), ∑ l ∈ Finset.range (j + 1), F j l k) ^ 2 ≤
          3 * ∑ j ∈ Finset.Icc (j₃ - 1) (j₃ + 1),
            ∑ k ∈ dyadicShell d j₃, (∑ l ∈ Finset.range (j + 1), F j l k) ^ 2 := by
      calc ∑ k ∈ dyadicShell d j₃,
            (∑ j ∈ Finset.Icc (j₃ - 1) (j₃ + 1), ∑ l ∈ Finset.range (j + 1), F j l k) ^ 2 ≤
          ∑ k ∈ dyadicShell d j₃, 3 * ∑ j ∈ Finset.Icc (j₃ - 1) (j₃ + 1),
            (∑ l ∈ Finset.range (j + 1), F j l k) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ (finset_sum_sq_le_card_mul_sum_sq _ _).trans (by gcongr)
        _ = 3 * ∑ j ∈ Finset.Icc (j₃ - 1) (j₃ + 1),
              ∑ k ∈ dyadicShell d j₃, (∑ l ∈ Finset.range (j + 1), F j l k) ^ 2 := by
          rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm
    refine hsum_k.trans ?_; gcongr with j _
    calc ∑ k ∈ dyadicShell d j₃, (∑ l ∈ Finset.range (j + 1), F j l k) ^ 2 ≤
          ∑ k ∈ dyadicShell d j₃, G * ∑ l ∈ Finset.range (j + 1),
            (w (j - l))⁻¹ ^ 2 * F j l k ^ 2 :=
          Finset.sum_le_sum fun k _ ↦
            (weighted_finset_sum_sq_le (Finset.range (j + 1)) (fun l ↦ w (j - l)) (fun l ↦ F j l k)
              (fun l ↦ hw_pos _) (fun l ↦ hw_top _)).trans (by gcongr; exact hw_sum j)
      _ = G * ∑ l ∈ Finset.range (j + 1), (w (j - l))⁻¹ ^ 2 *
            ∑ k ∈ dyadicShell d j₃, F j l k ^ 2 := by
          rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ G * ∑ l ∈ Finset.range (j + 1), (w (j - l))⁻¹ ^ 2 * ∑' k, F j l k ^ 2 := by
          gcongr with l; exact sum_le_tsum _
      _ ≤ G * ∑ l ∈ Finset.range (j + 1),
            (w (j - l))⁻¹ ^ 2 * (C * w (j - l) ^ 2 * A j ^ 2 * B l ^ 2) := by
          gcongr with l hl; exact hpair (Nat.le_of_lt_succ (Finset.mem_range.1 hl))
      _ = G * ∑ l ∈ Finset.range (j + 1), C * A j ^ 2 * B l ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
          calc (w (j - l))⁻¹ ^ 2 * (C * w (j - l) ^ 2 * A j ^ 2 * B l ^ 2) =
                ((w (j - l))⁻¹ ^ 2 * w (j - l) ^ 2) * (C * A j ^ 2 * B l ^ 2) := by ring
            _ = C * A j ^ 2 * B l ^ 2 := by rw [hw_id, one_mul]
      _ ≤ G * (C * A j ^ 2 * ∑' l : ℕ, B l ^ 2) := by
          rw [← Finset.mul_sum]; gcongr; exact sum_le_tsum _
      _ = C * G * A j ^ 2 * ∑' l : ℕ, B l ^ 2 := by ring
  calc ∑' j₃ : ℕ, ∑ k ∈ dyadicShell d j₃,
        (∑ j ∈ Finset.Icc (j₃ - 1) (j₃ + 1), ∑ l ∈ Finset.range (j + 1), F j l k) ^ 2 ≤
      ∑' j₃ : ℕ, 3 * ∑ j ∈ Finset.Icc (j₃ - 1) (j₃ + 1),
        C * G * A j ^ 2 * (∑' l : ℕ, B l ^ 2) := _root_.tsum_le_tsum hterm
    _ = 3 * ∑' j₃ : ℕ, ∑' j : ℕ,
          if j ∈ Finset.Icc (j₃ - 1) (j₃ + 1) then
            C * G * A j ^ 2 * (∑' l : ℕ, B l ^ 2) else 0 := by
        rw [ENNReal.tsum_mul_left]; congr 1; refine tsum_congr fun j₃ ↦ ?_
        rw [tsum_eq_sum (s := Finset.Icc (j₃ - 1) (j₃ + 1)) fun j hj ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h hj]
        exact Finset.sum_congr rfl fun j hj ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hj h).symm
    _ = 3 * ∑' j : ℕ, ∑' j₃ : ℕ,
          if j ∈ Finset.Icc (j₃ - 1) (j₃ + 1) then
            C * G * A j ^ 2 * (∑' l : ℕ, B l ^ 2) else 0 := by rw [_root_.tsum_comm]
    _ ≤ 3 * ∑' j : ℕ, 3 * (C * G * A j ^ 2 * (∑' l : ℕ, B l ^ 2)) := by
        gcongr with j
        have hsub : ∑' j₃ : ℕ, (if j ∈ Finset.Icc (j₃ - 1) (j₃ + 1) then
              C * G * A j ^ 2 * (∑' l : ℕ, B l ^ 2) else 0) =
            ∑ j₃ ∈ Finset.Icc (j - 1) (j + 1), C * G * A j ^ 2 * (∑' l : ℕ, B l ^ 2) := by
          rw [tsum_eq_sum (s := Finset.Icc (j - 1) (j + 1)) fun j₃ hj₃ ↦ by
            simp only [Finset.mem_Icc, not_and_or, not_le] at hj₃
            have hnot : j ∉ Finset.Icc (j₃ - 1) (j₃ + 1) := by simp only [Finset.mem_Icc]; omega
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
          refine Finset.sum_congr rfl fun j₃ hj₃ ↦ ?_; simp only [Finset.mem_Icc] at hj₃
          have hmem : j ∈ Finset.Icc (j₃ - 1) (j₃ + 1) := by simp only [Finset.mem_Icc]; omega
          exact ite_eq_left_iff.mpr fun h ↦ absurd hmem h
        rw [hsub, Finset.sum_const, nsmul_eq_mul]
        have hc : ((Finset.Icc (j - 1) (j + 1)).card : ℝ≥0∞) ≤ 3 := by
          have hc' : (Finset.Icc (j - 1) (j + 1)).card ≤ 3 := by rw [Nat.card_Icc]; omega
          exact_mod_cast hc'
        gcongr
    _ = 9 * C * G * (∑' j : ℕ, A j ^ 2) * (∑' l : ℕ, B l ^ 2) := by
        have hrew : ∀ j : ℕ, 3 * (C * G * A j ^ 2 * ∑' l : ℕ, B l ^ 2) =
            (3 * C * G * ∑' l : ℕ, B l ^ 2) * A j ^ 2 := fun j ↦ by ring
        simp_rw [hrew, ENNReal.tsum_mul_left]; ring

private theorem tsum_quarter_half_sq_le (L : Fin d → ℝ) (hd : 0 < d)
    (u v : PeriodicBoxSobolev L ((d : ℝ) / 4)) :
    ∑' j₃ : ℕ, ∑ k ∈ dyadicShell d j₃,
      (ENNReal.ofReal (Real.sqrt (boxVol L)) *
        ∑' j₁ : ℕ, ∑' j₂ : ℕ,
          if j₂ ≤ j₁ then (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k else 0) ^ 2 ≤
      ENNReal.ofReal (((2 : ℝ) ^ (7 * (d : ℝ) / 4) * (Real.sqrt (boxVol L))⁻¹ *
        (min 1 (maxLen L)⁻¹) ^ (-((d : ℝ) / 2)) *
        (1 - (2 : ℝ) ^ (-((d : ℝ) / 2)))⁻¹ * ‖u‖ * ‖v‖) ^ 2) * 32 := by
  have hc_pos : 0 < min 1 (maxLen L)⁻¹ := lt_min zero_lt_one (inv_pos.2 (maxLen_pos L hd))
  have hV : 0 < Real.sqrt (boxVol L) := Real.sqrt_pos.2 (boxVol_pos L)
  have hq_nn : 0 ≤ quarterScale L := (quarterScale_pos L hd).le
  set c_L : ℝ := min 1 (maxLen L)⁻¹
  set ρ : ℝ := (2 : ℝ) ^ (-((d : ℝ) / 2))
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 (by positivity))
  set G : ℝ≥0∞ := ENNReal.ofReal ((1 - ρ)⁻¹)
  have hG_ge_one : 1 ≤ G := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_inv₀ (by linarith)).2 (by linarith))
  have hG_sum : ∑' s : ℕ, ENNReal.ofReal (ρ ^ s) = G := by
    dsimp only [G]
    rw [← tsum_geometric_of_lt_one hρ0 hρ1,
      ENNReal.ofReal_tsum_of_nonneg (fun s ↦ pow_nonneg hρ0 s)
        (summable_geometric_of_lt_one hρ0 hρ1)]
  let ω0 : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (boxVol L))
  let U : ℕ → ℝ≥0∞ := shellEnergy L u
  let V : ℕ → ℝ≥0∞ := shellEnergy L v
  let w : ℕ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (((2 : ℝ) ^ (-((d : ℝ) / 4))) ^ s)
  have hw_sq (s : ℕ) : w s ^ 2 = ENNReal.ofReal (ρ ^ s) := by
    dsimp only [w, ρ]
    rw [← ENNReal.ofReal_pow (by positivity), ← pow_mul, _root_.mul_comm s 2, pow_mul]
    congr 2; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; congr 1; ring
  have hw_inv_sq_mul (s : ℕ) : (w s)⁻¹ ^ 2 * w s ^ 2 = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_pow]
  have hw_range_le (j₁ : ℕ) : ∑ j₂ ∈ Finset.range (j₁ + 1), w (j₁ - j₂) ^ 2 ≤ G := by
    simp_rw [hw_sq]
    have himg : ∑ j₂ ∈ Finset.range (j₁ + 1), ENNReal.ofReal (ρ ^ (j₁ - j₂)) =
        ∑ s ∈ (Finset.range (j₁ + 1)).image (fun j₂ ↦ j₁ - j₂), ENNReal.ofReal (ρ ^ s) := by
      rw [Finset.sum_image]
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb; dsimp only at hab; omega
    rw [himg]; exact (sum_le_tsum _).trans_eq hG_sum
  let HL (j₃ : ℕ) (k : Fin d → ℤ) : ℝ≥0∞ :=
    ∑' j₁ : ℕ, ∑' j₂ : ℕ,
      if j₂ + 2 ≤ j₁ ∧ j₁ ≤ j₃ + 1 ∧ j₃ ≤ j₁ + 1 then
        (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k else 0
  let HH (j₃ : ℕ) (k : Fin d → ℤ) : ℝ≥0∞ :=
    ∑' j₁ : ℕ, ∑' j₂ : ℕ,
      if j₂ ≤ j₁ ∧ j₁ ≤ j₂ + 1 ∧ j₃ ≤ j₁ + 2 then
        (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k else 0
  have hsplit_half (j₃ : ℕ) {k : Fin d → ℤ} (hk : k ∈ dyadicShell d j₃) :
      (∑' j₁ : ℕ, ∑' j₂ : ℕ,
        if j₂ ≤ j₁ then (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k else 0) ≤
        HL j₃ k + HH j₃ k := by
    dsimp only [HL, HH]; rw [← _root_.tsum_add]
    refine _root_.tsum_le_tsum fun j₁ ↦ ?_; rw [← _root_.tsum_add]
    refine _root_.tsum_le_tsum fun j₂ ↦ ?_
    by_cases hnz : (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k = 0
    · rw [hnz]; simp
    · by_cases h21 : j₂ ≤ j₁
      · rw [DiscreteConvolution.addRingConvolution_eq_tsum_sub] at hnz
        have hex_m : ∃ m, shellSlice L u j₁ (k - m) * shellSlice L v j₂ m ≠ 0 := by
          by_contra hall; push Not at hall; exact hnz (by simp [hall])
        obtain ⟨n, hn_ne⟩ := hex_m
        have hm_mem : k - n ∈ dyadicShell d j₁ := by
          by_contra hnot; simp [shellSlice, hnot] at hn_ne
        have hn_mem : n ∈ dyadicShell d j₂ := by
          by_contra hnot; simp [shellSlice, hnot] at hn_ne
        have hk' : (k - n) + n ∈ dyadicShell d j₃ := (sub_add_cancel k n).symm ▸ hk
        have hup := dyadicShell_add_upper hm_mem hn_mem hk'
        by_cases hhl : j₂ + 2 ≤ j₁
        · have hlo := dyadicShell_add_high_low hm_mem hn_mem hk' hhl
          simp [h21, hhl, hlo, (by omega : j₃ ≤ j₁ + 1)]
        · simp [h21, (by omega : j₁ ≤ j₂ + 1), (by omega : j₃ ≤ j₁ + 2)]
      · simp [h21]
  set C₁ : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * (Real.sqrt (boxVol L))⁻¹ * c_L ^ (-((d : ℝ) / 2))
  set C₂ : ℝ := (2 : ℝ) ^ (7 * (d : ℝ) / 4) * (Real.sqrt (boxVol L))⁻¹ * c_L ^ (-((d : ℝ) / 2))
  have hHL_pair {j₁ j₂ : ℕ} (hj : j₂ ≤ j₁) :
      ∑' k, (ω0 * (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k) ^ 2 ≤
        ENNReal.ofReal (C₁ ^ 2) * w (j₁ - j₂) ^ 2 * U j₁ ^ 2 * V j₂ ^ 2 := by
    rw [hw_sq]
    have hconv := DiscreteConvolution.tsum_addRingConvolution_sq_le
      (shellSlice L u j₁) (shellSlice L v j₂)
    have hl2_u := tsum_shellSlice_sq_le L hd u j₁
    have hl1_v := tsum_shellSlice_le L hd v j₂
    have hA : ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) * quarterScale L *
          ((2 : ℝ) ^ j₂) ^ ((d : ℝ) / 4)) ^ 2 =
        ENNReal.ofReal (((2 : ℝ) ^ ((d : ℝ) / 2) * quarterScale L *
          ((2 : ℝ) ^ j₂) ^ ((d : ℝ) / 4)) ^ 2) := (ENNReal.ofReal_pow (by positivity) 2).symm
    have hB : ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₁) ^ (-((d : ℝ) / 4))) ^ 2 =
        ENNReal.ofReal ((quarterScale L * ((2 : ℝ) ^ j₁) ^ (-((d : ℝ) / 4))) ^ 2) :=
      (ENNReal.ofReal_pow (by positivity) 2).symm
    have hreal : ENNReal.ofReal (Real.sqrt (boxVol L) ^ 2) *
        ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) * quarterScale L *
          ((2 : ℝ) ^ j₂) ^ ((d : ℝ) / 4)) ^ 2 *
        ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₁) ^ (-((d : ℝ) / 4))) ^ 2 =
        ENNReal.ofReal (C₁ ^ 2 * ρ ^ (j₁ - j₂)) := by
      rw [hA, hB, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have halg := quarter_hl_coeff_alg (r := (d : ℝ)) hV.ne' hc_pos hj
      dsimp only [quarterScale, C₁, ρ, c_L] at halg ⊢
      simpa only [_root_.mul_assoc] using halg
    calc ∑' k, (ω0 * (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k) ^ 2 =
          ω0 ^ 2 * ∑' k, (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k ^ 2 := by
          simp_rw [mul_pow, ENNReal.tsum_mul_left]
      _ ≤ ω0 ^ 2 * ((∑' n, shellSlice L v j₂ n) ^ 2 * ∑' m, shellSlice L u j₁ m ^ 2) := by gcongr
      _ ≤ ω0 ^ 2 *
            ((ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) * quarterScale L *
              ((2 : ℝ) ^ j₂) ^ ((d : ℝ) / 4)) * V j₂) ^ 2 *
              (ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₁) ^ (-((d : ℝ) / 4))) * U j₁) ^ 2) :=
          by gcongr
      _ = (ENNReal.ofReal (Real.sqrt (boxVol L) ^ 2) *
            ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) / 2) * quarterScale L *
              ((2 : ℝ) ^ j₂) ^ ((d : ℝ) / 4)) ^ 2 *
            ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₁) ^ (-((d : ℝ) / 4))) ^ 2) *
            U j₁ ^ 2 * V j₂ ^ 2 := by
          simp only [ω0, mul_pow, ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ _)]; ring
      _ = ENNReal.ofReal (C₁ ^ 2) * ENNReal.ofReal (ρ ^ (j₁ - j₂)) * U j₁ ^ 2 * V j₂ ^ 2 := by
          rw [hreal, ENNReal.ofReal_mul (sq_nonneg _)]
  have hHL_total :
      ∑' j₃ : ℕ, ∑ k ∈ dyadicShell d j₃, (ω0 * HL j₃ k) ^ 2 ≤
        9 * ENNReal.ofReal (C₁ ^ 2) * G * ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) := by
    have hband := tsum_dyadic_band_le
      (F := fun j₁ j₂ k ↦ ω0 * (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k)
      (w := w) (A := U) (B := V) (C := ENNReal.ofReal (C₁ ^ 2)) (G := G)
      (fun _ ↦ by positivity) (fun _ ↦ ENNReal.ofReal_ne_top) hw_range_le (fun hj ↦ hHL_pair hj)
    rw [tsum_shellEnergy_sq L u, tsum_shellEnergy_sq L v] at hband
    refine (le_trans (_root_.tsum_le_tsum fun j₃ ↦ Finset.sum_le_sum fun k _ ↦
      pow_le_pow_left' ?_ 2) hband)
    dsimp only [HL]; rw [← ENNReal.tsum_mul_left,
      tsum_eq_sum (s := Finset.Icc (j₃ - 1) (j₃ + 1)) fun j₁ hj₁ ↦ by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hj₁
        have hzero (j₂ : ℕ) : ¬ (j₂ + 2 ≤ j₁ ∧ j₁ ≤ j₃ + 1 ∧ j₃ ≤ j₁ + 1) := by omega
        simp [hzero]]
    refine Finset.sum_le_sum fun j₁ _ ↦ ?_
    rw [← ENNReal.tsum_mul_left,
      tsum_eq_sum (s := Finset.range (j₁ + 1)) fun j₂ hj₂ ↦ by
        simp only [Finset.mem_range, not_lt] at hj₂
        have hzero : ¬ (j₂ + 2 ≤ j₁ ∧ j₁ ≤ j₃ + 1 ∧ j₃ ≤ j₁ + 1) := by omega
        simp [hzero]]
    exact Finset.sum_le_sum fun j₂ _ ↦ by split_ifs <;> simp
  have hHH_pair {j₁ j₂ j₃ : ℕ} (h12 : j₁ ≤ j₂ + 1) (h31 : j₃ ≤ j₁ + 2) :
      ∑ k ∈ dyadicShell d j₃, (ω0 * (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k) ^ 2 ≤
        ENNReal.ofReal (C₂ ^ 2) * w (j₁ + 2 - j₃) ^ 4 * U j₁ ^ 2 * V j₂ ^ 2 := by
    have hsup (k : Fin d → ℤ) :
        (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k ≤
          (∑' m, shellSlice L u j₁ m ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
            (∑' n, shellSlice L v j₂ n ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [DiscreteConvolution.addRingConvolution_eq_tsum_sub]
      exact (ENNReal.inner_le_Lp_mul_Lq_tsum
        (fun m ↦ shellSlice L u j₁ (k - m)) (shellSlice L v j₂)
        Real.HolderConjugate.two_two).trans_eq
        (by congr 2; exact (Equiv.subLeft k).tsum_eq fun m ↦ shellSlice L u j₁ m ^ (2 : ℝ))
    have hsup_sq (k : Fin d → ℤ) :
        (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k ^ 2 ≤
          (ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₁) ^ (-((d : ℝ) / 4))) * U j₁) ^ 2 *
          (ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₂) ^ (-((d : ℝ) / 4))) * V j₂) ^ 2 := by
      have h1 := pow_le_pow_left' (hsup k) 2
      simp only [ENNReal.rpow_two, mul_pow, ← ENNReal.rpow_mul_natCast] at h1; norm_num at h1
      exact h1.trans
        (mul_le_mul' (tsum_shellSlice_sq_le L hd u j₁) (tsum_shellSlice_sq_le L hd v j₂))
    have hA : ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₁) ^ (-((d : ℝ) / 4))) ^ 2 =
        ENNReal.ofReal ((quarterScale L * ((2 : ℝ) ^ j₁) ^ (-((d : ℝ) / 4))) ^ 2) :=
      (ENNReal.ofReal_pow (by positivity) 2).symm
    have hB : ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₂) ^ (-((d : ℝ) / 4))) ^ 2 =
        ENNReal.ofReal ((quarterScale L * ((2 : ℝ) ^ j₂) ^ (-((d : ℝ) / 4))) ^ 2) :=
      (ENNReal.ofReal_pow (by positivity) 2).symm
    have hreal : ENNReal.ofReal ((((2 * 2 ^ j₃) ^ d : ℕ) : ℝ)) *
        (ω0 ^ 2 *
          (ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₁) ^ (-((d : ℝ) / 4))) ^ 2 *
           ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₂) ^ (-((d : ℝ) / 4))) ^ 2)) ≤
        ENNReal.ofReal (C₂ ^ 2 * (ρ ^ (j₁ + 2 - j₃)) ^ 2) := by
      simp only [ω0, ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ _)]
      rw [hA, hB, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have halg := quarter_hh_coeff_alg (r := (d : ℝ)) hV hc_pos (by positivity) h12 h31
      dsimp only [quarterScale, C₂, ρ, c_L] at halg ⊢; push_cast at halg ⊢
      rw [Real.rpow_natCast] at halg
      simpa only [_root_.mul_assoc] using halg
    calc ∑ k ∈ dyadicShell d j₃, (ω0 * (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k) ^ 2 ≤
          ∑ _k ∈ dyadicShell d j₃,
            ω0 ^ 2 *
              ((ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₁) ^ (-((d : ℝ) / 4))) * U j₁) ^ 2 *
              (ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₂) ^ (-((d : ℝ) / 4))) * V j₂) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ by rw [mul_pow]; gcongr; exact hsup_sq k
      _ = ((dyadicShell d j₃).card : ℝ≥0∞) *
            (ω0 ^ 2 *
              ((ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₁) ^ (-((d : ℝ) / 4))) * U j₁) ^ 2 *
              (ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₂) ^ (-((d : ℝ) / 4))) * V j₂) ^ 2)) :=
          by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((((2 * 2 ^ j₃) ^ d : ℕ) : ℝ)) *
            (ω0 ^ 2 *
              ((ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₁) ^ (-((d : ℝ) / 4))) * U j₁) ^ 2 *
              (ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₂) ^ (-((d : ℝ) / 4))) * V j₂) ^ 2)) :=
          by gcongr; rw [← ENNReal.ofReal_natCast]
             exact ENNReal.ofReal_le_ofReal (Nat.cast_le.2 (card_dyadicShell_le d j₃))
      _ = (ENNReal.ofReal ((((2 * 2 ^ j₃) ^ d : ℕ) : ℝ)) *
            (ω0 ^ 2 *
              (ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₁) ^ (-((d : ℝ) / 4))) ^ 2 *
               ENNReal.ofReal (quarterScale L * ((2 : ℝ) ^ j₂) ^ (-((d : ℝ) / 4))) ^ 2))) *
            U j₁ ^ 2 * V j₂ ^ 2 := by simp only [mul_pow]; ring
      _ ≤ ENNReal.ofReal (C₂ ^ 2 * (ρ ^ (j₁ + 2 - j₃)) ^ 2) * U j₁ ^ 2 * V j₂ ^ 2 := by gcongr
      _ = ENNReal.ofReal (C₂ ^ 2) * w (j₁ + 2 - j₃) ^ 4 * U j₁ ^ 2 * V j₂ ^ 2 := by
          have hw4 : w (j₁ + 2 - j₃) ^ 4 = ENNReal.ofReal ((ρ ^ (j₁ + 2 - j₃)) ^ 2) := by
            rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hw_sq,
              ← ENNReal.ofReal_pow (by positivity)]
          rw [hw4, ← ENNReal.ofReal_mul (sq_nonneg _)]
  have hHH_total :
      ∑' j₃ : ℕ, ∑ k ∈ dyadicShell d j₃, (ω0 * HH j₃ k) ^ 2 ≤
        2 * ENNReal.ofReal (C₂ ^ 2) * G ^ 2 *
          ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) := by
    have hterm_j₃ (j₃ : ℕ) :
        ∑ k ∈ dyadicShell d j₃, (ω0 * HH j₃ k) ^ 2 ≤
          G * ∑' j₁ : ℕ,
            if j₃ ≤ j₁ + 2 then
              2 * ENNReal.ofReal (C₂ ^ 2) * w (j₁ + 2 - j₃) ^ 2 *
                U j₁ ^ 2 * ENNReal.ofReal (‖v‖ ^ 2)
            else 0 := by
      let f₁ (j₁ : ℕ) (k : Fin d → ℤ) : ℝ≥0∞ :=
        if j₃ ≤ j₁ + 2 then
          ∑ j₂ ∈ Finset.Icc (j₁ - 1) j₁, ω0 * (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k
        else 0
      have hpt (k : Fin d → ℤ) : ω0 * HH j₃ k ≤ ∑' j₁ : ℕ, f₁ j₁ k := by
        dsimp only [HH, f₁]; rw [← ENNReal.tsum_mul_left]
        refine _root_.tsum_le_tsum fun j₁ ↦ ?_; split_ifs with h31
        · rw [← ENNReal.tsum_mul_left,
            tsum_eq_sum (s := Finset.Icc (j₁ - 1) j₁) fun j₂ hj₂ ↦ by
              simp only [Finset.mem_Icc, not_and_or, not_le] at hj₂
              have hnot : ¬ (j₂ ≤ j₁ ∧ j₁ ≤ j₂ + 1 ∧ j₃ ≤ j₁ + 2) := by omega
              simp [hnot]]
          refine Finset.sum_le_sum fun j₂ hj₂ ↦ ?_; simp only [Finset.mem_Icc] at hj₂
          have hok : j₂ ≤ j₁ ∧ j₁ ≤ j₂ + 1 ∧ j₃ ≤ j₁ + 2 := by omega
          simp [hok]
        · simp [h31]
      let w₃ (j₁ : ℕ) : ℝ≥0∞ := if j₃ ≤ j₁ + 2 then w (j₁ + 2 - j₃) else 0
      have hw₃_sum : ∑' j₁ : ℕ, w₃ j₁ ^ 2 ≤ G := by
        rw [ENNReal.tsum_eq_iSup_nat, iSup_le_iff]; intro N
        have hfilt : ∑ j₁ ∈ Finset.range N, w₃ j₁ ^ 2 =
            ∑ j₁ ∈ (Finset.range N).filter (fun j₁ ↦ j₃ ≤ j₁ + 2),
              ENNReal.ofReal (ρ ^ (j₁ + 2 - j₃)) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          dsimp only [w₃]; split_ifs with h31
          · exact hw_sq _
          · simp
        rw [hfilt]
        have himg : ∑ j₁ ∈ (Finset.range N).filter (fun j₁ ↦ j₃ ≤ j₁ + 2),
              ENNReal.ofReal (ρ ^ (j₁ + 2 - j₃)) =
            ∑ r ∈ ((Finset.range N).filter (fun j₁ ↦ j₃ ≤ j₁ + 2)).image (fun j₁ ↦ j₁ + 2 - j₃),
              ENNReal.ofReal (ρ ^ r) := by
          rw [Finset.sum_image]
          intro a ha b hb hab
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb; dsimp only at hab; omega
        rw [himg]; exact (sum_le_tsum _).trans_eq hG_sum
      have hsum_k :
          ∑ k ∈ dyadicShell d j₃, (ω0 * HH j₃ k) ^ 2 ≤
            G * ∑' j₁ : ℕ,
              if j₃ ≤ j₁ + 2 then
                (w (j₁ + 2 - j₃))⁻¹ ^ 2 * ∑ k ∈ dyadicShell d j₃, f₁ j₁ k ^ 2
              else 0 := by
        calc ∑ k ∈ dyadicShell d j₃, (ω0 * HH j₃ k) ^ 2 ≤
              ∑ k ∈ dyadicShell d j₃,
                G * ∑' j₁ : ℕ,
                  if j₃ ≤ j₁ + 2 then (w (j₁ + 2 - j₃))⁻¹ ^ 2 * f₁ j₁ k ^ 2 else 0 := by
              refine Finset.sum_le_sum fun k _ ↦ (pow_le_pow_left' (hpt k) 2).trans ?_
              let g₁ (j₁ : ℕ) : ℝ≥0∞ :=
                if j₃ ≤ j₁ + 2 then (w (j₁ + 2 - j₃))⁻¹ * f₁ j₁ k else 0
              have hcs := ENNReal.inner_le_Lp_mul_Lq_tsum w₃ g₁ Real.HolderConjugate.two_two
              have hrew : ∑' j₁ : ℕ, w₃ j₁ * g₁ j₁ = ∑' j₁ : ℕ, f₁ j₁ k := by
                refine tsum_congr fun j₁ ↦ ?_
                dsimp only [w₃, g₁, f₁]; split_ifs with h31
                · rw [← _root_.mul_assoc,
                    ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
                · simp
              rw [hrew] at hcs
              have hcs_sq := pow_le_pow_left' hcs 2
              rw [mul_pow, ennreal_rpow_half_sq, ennreal_rpow_half_sq] at hcs_sq
              simp only [ENNReal.rpow_two] at hcs_sq
              refine hcs_sq.trans (mul_le_mul' hw₃_sum (_root_.tsum_le_tsum fun j₁ ↦ ?_))
              dsimp only [g₁]; split_ifs <;> simp [mul_pow]
          _ = G * ∑' j₁ : ℕ,
                if j₃ ≤ j₁ + 2 then
                  (w (j₁ + 2 - j₃))⁻¹ ^ 2 * ∑ k ∈ dyadicShell d j₃, f₁ j₁ k ^ 2
                else 0 := by
              rw [← Finset.mul_sum, ennreal_sum_tsum]; congr 1
              refine tsum_congr fun j₁ ↦ ?_; split_ifs <;> simp [Finset.mul_sum]
      refine hsum_k.trans ?_; gcongr with j₁; split_ifs with h31
      · have hcard2 : ((Finset.Icc (j₁ - 1) j₁).card : ℝ≥0∞) ≤ 2 := by
          have hc : (Finset.Icc (j₁ - 1) j₁).card ≤ 2 := by rw [Nat.card_Icc]; omega
          exact_mod_cast hc
        have hw_id : (w (j₁ + 2 - j₃))⁻¹ ^ 2 * w (j₁ + 2 - j₃) ^ 4 = w (j₁ + 2 - j₃) ^ 2 := by
          calc (w (j₁ + 2 - j₃))⁻¹ ^ 2 * w (j₁ + 2 - j₃) ^ 4 =
                ((w (j₁ + 2 - j₃))⁻¹ ^ 2 * w (j₁ + 2 - j₃) ^ 2) * w (j₁ + 2 - j₃) ^ 2 := by ring
            _ = w (j₁ + 2 - j₃) ^ 2 := by rw [hw_inv_sq_mul, one_mul]
        calc (w (j₁ + 2 - j₃))⁻¹ ^ 2 * ∑ k ∈ dyadicShell d j₃, f₁ j₁ k ^ 2 ≤
              (w (j₁ + 2 - j₃))⁻¹ ^ 2 *
                (2 * ∑ j₂ ∈ Finset.Icc (j₁ - 1) j₁,
                  ∑ k ∈ dyadicShell d j₃,
                    (ω0 * (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k) ^ 2) := by
              gcongr
              calc ∑ k ∈ dyadicShell d j₃, f₁ j₁ k ^ 2 ≤
                    ∑ k ∈ dyadicShell d j₃,
                      2 * ∑ j₂ ∈ Finset.Icc (j₁ - 1) j₁,
                        (ω0 * (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k) ^ 2 :=
                    Finset.sum_le_sum fun k _ ↦ by
                      dsimp only [f₁]; rw [ite_eq_left_iff.mpr fun h ↦ absurd h31 h]
                      exact (finset_sum_sq_le_card_mul_sum_sq _ _).trans (by gcongr)
                _ = 2 * ∑ j₂ ∈ Finset.Icc (j₁ - 1) j₁,
                      ∑ k ∈ dyadicShell d j₃,
                        (ω0 * (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k) ^ 2 := by
                    rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm
          _ ≤ (w (j₁ + 2 - j₃))⁻¹ ^ 2 *
                (2 * ∑ j₂ ∈ Finset.Icc (j₁ - 1) j₁,
                  ENNReal.ofReal (C₂ ^ 2) * w (j₁ + 2 - j₃) ^ 4 * U j₁ ^ 2 * V j₂ ^ 2) := by
              gcongr with j₂ hj₂; simp only [Finset.mem_Icc] at hj₂
              exact hHH_pair (by omega : j₁ ≤ j₂ + 1) h31
          _ = 2 * ENNReal.ofReal (C₂ ^ 2) * w (j₁ + 2 - j₃) ^ 2 * U j₁ ^ 2 *
                ∑ j₂ ∈ Finset.Icc (j₁ - 1) j₁, V j₂ ^ 2 := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
              calc (w (j₁ + 2 - j₃))⁻¹ ^ 2 *
                    (2 * (ENNReal.ofReal (C₂ ^ 2) * w (j₁ + 2 - j₃) ^ 4 * U j₁ ^ 2 * V j₂ ^ 2)) =
                  2 * ENNReal.ofReal (C₂ ^ 2) *
                    ((w (j₁ + 2 - j₃))⁻¹ ^ 2 * w (j₁ + 2 - j₃) ^ 4) * U j₁ ^ 2 * V j₂ ^ 2 := by ring
                _ = 2 * ENNReal.ofReal (C₂ ^ 2) * w (j₁ + 2 - j₃) ^ 2 * U j₁ ^ 2 * V j₂ ^ 2 := by
                  rw [hw_id]
          _ ≤ 2 * ENNReal.ofReal (C₂ ^ 2) * w (j₁ + 2 - j₃) ^ 2 * U j₁ ^ 2 *
                ENNReal.ofReal (‖v‖ ^ 2) := by
              gcongr; exact (sum_le_tsum _).trans_eq (tsum_shellEnergy_sq L v)
      · exact le_rfl
    calc ∑' j₃ : ℕ, ∑ k ∈ dyadicShell d j₃, (ω0 * HH j₃ k) ^ 2 ≤
          ∑' j₃ : ℕ, G * ∑' j₁ : ℕ,
            if j₃ ≤ j₁ + 2 then
              2 * ENNReal.ofReal (C₂ ^ 2) * w (j₁ + 2 - j₃) ^ 2 *
                U j₁ ^ 2 * ENNReal.ofReal (‖v‖ ^ 2)
            else 0 := _root_.tsum_le_tsum hterm_j₃
      _ = G * ∑' j₁ : ℕ,
            (2 * ENNReal.ofReal (C₂ ^ 2) * U j₁ ^ 2 * ENNReal.ofReal (‖v‖ ^ 2)) *
              ∑' j₃ : ℕ, (if j₃ ≤ j₁ + 2 then w (j₁ + 2 - j₃) ^ 2 else 0) := by
          rw [ENNReal.tsum_mul_left, _root_.tsum_comm]
          congr 1; refine tsum_congr fun j₁ ↦ ?_; rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun j₃ ↦ ?_; split_ifs <;> ring
      _ ≤ G * ∑' j₁ : ℕ,
            (2 * ENNReal.ofReal (C₂ ^ 2) * U j₁ ^ 2 * ENNReal.ofReal (‖v‖ ^ 2)) * G := by
          gcongr with j₁
          have hfin : ∑' j₃ : ℕ, (if j₃ ≤ j₁ + 2 then w (j₁ + 2 - j₃) ^ 2 else 0) =
                ∑ j₃ ∈ Finset.range (j₁ + 3), w (j₁ + 2 - j₃) ^ 2 := by
            rw [tsum_eq_sum (s := Finset.range (j₁ + 3)) fun j₃ hj₃ ↦ by
              simp only [Finset.mem_range, not_lt] at hj₃
              exact ite_eq_right_iff.mpr fun _ ↦ by omega]
            refine Finset.sum_congr rfl fun j₃ hj₃ ↦ ?_; simp only [Finset.mem_range] at hj₃
            exact ite_eq_left_iff.mpr fun _ ↦ by omega
          rw [hfin]; exact hw_range_le (j₁ + 2)
      _ = 2 * ENNReal.ofReal (C₂ ^ 2) * G ^ 2 * ENNReal.ofReal (‖u‖ ^ 2) *
            ENNReal.ofReal (‖v‖ ^ 2) := by
          have hrew : ∀ j₁ : ℕ,
              2 * ENNReal.ofReal (C₂ ^ 2) * U j₁ ^ 2 * ENNReal.ofReal (‖v‖ ^ 2) * G =
                (2 * ENNReal.ofReal (C₂ ^ 2) * G * ENNReal.ofReal (‖v‖ ^ 2)) * U j₁ ^ 2 :=
            fun j₁ ↦ by ring
          simp_rw [hrew, ENNReal.tsum_mul_left]
          rw [show ∑' j₁ : ℕ, U j₁ ^ 2 = ENNReal.ofReal (‖u‖ ^ 2) from tsum_shellEnergy_sq L u]
          ring
  have hC₁_le_C₂ : C₁ ≤ C₂ := by
    dsimp only [C₁, C₂]
    have hpow_le : (2 : ℝ) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ (7 * (d : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow_le (by positivity)) (by positivity)
  have hG_le : G ≤ G ^ 2 := by
    calc G = 1 * G := (one_mul G).symm
      _ ≤ G * G := mul_le_mul_left hG_ge_one G
      _ = G ^ 2 := (sq G).symm
  have hC₁_enn : ENNReal.ofReal (C₁ ^ 2) ≤ ENNReal.ofReal (C₂ ^ 2) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hC₁_le_C₂ 2)
  have hHL_up :
      9 * ENNReal.ofReal (C₁ ^ 2) * G * ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) ≤
        9 * ENNReal.ofReal (C₂ ^ 2) * G ^ 2 *
          ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) := by
    gcongr
  calc ∑' j₃ : ℕ, ∑ k ∈ dyadicShell d j₃,
        (ω0 * ∑' j₁ : ℕ, ∑' j₂ : ℕ,
          if j₂ ≤ j₁ then (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k else 0) ^ 2 ≤
      ∑' j₃ : ℕ, ∑ k ∈ dyadicShell d j₃, 2 * ((ω0 * HL j₃ k) ^ 2 + (ω0 * HH j₃ k) ^ 2) :=
      _root_.tsum_le_tsum fun j₃ ↦ Finset.sum_le_sum fun k hk ↦ by
        calc (ω0 * ∑' j₁ : ℕ, ∑' j₂ : ℕ,
              if j₂ ≤ j₁ then (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k else 0) ^ 2 ≤
            (ω0 * (HL j₃ k + HH j₃ k)) ^ 2 := by gcongr; exact hsplit_half j₃ hk
          _ = (ω0 * HL j₃ k + ω0 * HH j₃ k) ^ 2 := by ring
          _ ≤ 2 * ((ω0 * HL j₃ k) ^ 2 + (ω0 * HH j₃ k) ^ 2) := ennreal_add_sq_le _ _
    _ = ∑' j₃ : ℕ, (2 * ∑ k ∈ dyadicShell d j₃, (ω0 * HL j₃ k) ^ 2 +
          2 * ∑ k ∈ dyadicShell d j₃, (ω0 * HH j₃ k) ^ 2) :=
        tsum_congr fun j₃ ↦ by rw [← Finset.mul_sum, Finset.sum_add_distrib, _root_.mul_add]
    _ = 2 * ((∑' j₃ : ℕ, ∑ k ∈ dyadicShell d j₃, (ω0 * HL j₃ k) ^ 2) +
          ∑' j₃ : ℕ, ∑ k ∈ dyadicShell d j₃, (ω0 * HH j₃ k) ^ 2) := by
        rw [_root_.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← _root_.mul_add]
    _ ≤ 2 * (9 * ENNReal.ofReal (C₁ ^ 2) * G * ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) +
          2 * ENNReal.ofReal (C₂ ^ 2) * G ^ 2 *
            ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (‖v‖ ^ 2)) := by gcongr
    _ ≤ 2 * (9 * ENNReal.ofReal (C₂ ^ 2) * G ^ 2 *
            ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) +
          2 * ENNReal.ofReal (C₂ ^ 2) * G ^ 2 *
            ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (‖v‖ ^ 2)) :=
        mul_le_mul_right (add_le_add hHL_up le_rfl) 2
    _ = (ENNReal.ofReal (C₂ ^ 2) * G ^ 2 *
          ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (‖v‖ ^ 2)) * 22 := by ring
    _ ≤ (ENNReal.ofReal (C₂ ^ 2) * G ^ 2 *
          ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (‖v‖ ^ 2)) * 32 := by gcongr; norm_num
    _ = ENNReal.ofReal (((2 : ℝ) ^ (7 * (d : ℝ) / 4) * (Real.sqrt (boxVol L))⁻¹ *
          c_L ^ (-((d : ℝ) / 2)) * (1 - ρ)⁻¹ * ‖u‖ * ‖v‖) ^ 2) * 32 := by
        change ENNReal.ofReal (C₂ ^ 2) * (ENNReal.ofReal ((1 - ρ)⁻¹)) ^ 2 *
          ENNReal.ofReal (‖u‖ ^ 2) * ENNReal.ofReal (‖v‖ ^ 2) * 32 = _
        congr 1
        rw [← ENNReal.ofReal_pow (inv_nonneg.2 (by linarith)),
          ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [C₂]; ring

private theorem tsum_sq_quarter_conv_enorm_le (L : Fin d → ℝ)
    (u v : PeriodicBoxSobolev L ((d : ℝ) / 4)) :
    ∑' k, (ENNReal.ofReal (normWeight L 0 k) *
        ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ) ^ 2 ≤
      ENNReal.ofReal ((quarterMulConst L * ‖u‖ * ‖v‖) ^ 2) := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    have huniq : ∀ k : Fin 0 → ℤ, k = 0 := fun k ↦ Subsingleton.elim k 0
    rw [tsum_eq_single (0 : Fin 0 → ℤ) fun k hk ↦ absurd (huniq k) hk,
      tsum_eq_single (0 : Fin 0 → ℤ) fun m hm ↦ absurd (huniq m) hm, sub_zero]
    have hnorm0 (z : PeriodicBoxSobolev L ((0 : ℕ) / 4)) :
        ENNReal.ofReal (normWeight L ((0 : ℕ) / 4) 0) * ‖z.coeff 0‖ₑ = ENNReal.ofReal ‖z‖ := by
      have h1 := tsum_sq_enormWeight_mul_enorm_eq z
      rw [tsum_eq_single (0 : Fin 0 → ℤ) fun k hk ↦ absurd (huniq k) hk] at h1
      have h2 := congrArg (fun x : ℝ≥0∞ ↦ x ^ (1 / 2 : ℝ)) h1
      rwa [ennreal_sq_rpow_half, ENNReal.ofReal_pow (norm_nonneg _), ennreal_sq_rpow_half] at h2
    have hV : Real.sqrt (boxVol L) ≠ 0 := (Real.sqrt_pos.2 (boxVol_pos L)).ne'
    have hq : quarterMulConst L = (Real.sqrt (boxVol L))⁻¹ := by simp [quarterMulConst_def]
    have hw0 : normWeight L 0 0 = Real.sqrt (boxVol L) := by
      simp [normWeight_def, sobolevWeight_zero_left]
    have hwq : normWeight L ((0 : ℕ) / 4) 0 = Real.sqrt (boxVol L) := by
      simp [normWeight_def, sobolevWeight_zero_left]
    have hrhs_nn : 0 ≤ quarterMulConst L * ‖u‖ * ‖v‖ :=
      mul_nonneg (mul_nonneg (quarterMulConst_nonneg L) (norm_nonneg u)) (norm_nonneg v)
    have heq : ENNReal.ofReal (normWeight L 0 0) * ‖u.coeff 0 * v.coeff 0‖ₑ =
        ENNReal.ofReal (quarterMulConst L * ‖u‖ * ‖v‖) := by
      rw [eNorm_mul, hq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ← hnorm0 u, ← hnorm0 v, hw0, hwq,
        ← _root_.mul_assoc, ← _root_.mul_assoc (ENNReal.ofReal (Real.sqrt (boxVol L))⁻¹),
        ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hV, ENNReal.ofReal_one, one_mul]
      ring
    rw [heq, ENNReal.ofReal_pow hrhs_nn]
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    have hc_pos : 0 < min 1 (maxLen L)⁻¹ := lt_min zero_lt_one (inv_pos.2 (maxLen_pos L hd))
    have hV : 0 < Real.sqrt (boxVol L) := Real.sqrt_pos.2 (boxVol_pos L)
    set c_L : ℝ := min 1 (maxLen L)⁻¹
    set ρ : ℝ := (2 : ℝ) ^ (-((d : ℝ) / 2))
    let ω0 : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (boxVol L))
    have hω0_eq (k : Fin d → ℤ) : ENNReal.ofReal (normWeight L 0 k) = ω0 := by
      simp [ω0, normWeight_def]
    let H (x y : PeriodicBoxSobolev L ((d : ℝ) / 4)) (k : Fin d → ℤ) : ℝ≥0∞ :=
      ∑' j₁ : ℕ, ∑' j₂ : ℕ,
        if j₂ ≤ j₁ then (shellSlice L x j₁ ⋆ᵣ₊ shellSlice L y j₂) k else 0
    have hslice (x : PeriodicBoxSobolev L ((d : ℝ) / 4)) (m : Fin d → ℤ) :
        ‖x.coeff m‖ₑ = ∑' j : ℕ, shellSlice L x j m := by
      obtain ⟨j₀, hj₀, huniq₀⟩ := existsUnique_mem_dyadicShell m
      rw [tsum_eq_single j₀ fun j hj ↦ by
        simp only [shellSlice, ite_eq_right_iff]; exact fun h ↦ absurd (huniq₀ j h) hj]
      simp [shellSlice, hj₀]
    have hpt (k : Fin d → ℤ) : ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ ≤ H u v k + H v u k := by
      have hconv : ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ ≤
            ∑' j₁ : ℕ, ∑' j₂ : ℕ, (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k := by
        calc ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ ≤ ∑' m, ‖u.coeff m‖ₑ * ‖v.coeff (k - m)‖ₑ :=
              eNorm_tsum_le_tsum_eNorm.trans (_root_.tsum_le_tsum fun m ↦ by rw [eNorm_mul])
          _ = ∑' m, ∑' j₁ : ℕ, ∑' j₂ : ℕ, shellSlice L u j₁ m * shellSlice L v j₂ (k - m) :=
              tsum_congr fun m ↦ by
                rw [hslice u m, hslice v (k - m), ← ENNReal.tsum_mul_right]
                exact tsum_congr fun j₁ ↦ (ENNReal.tsum_mul_left).symm
          _ = ∑' j₁ : ℕ, ∑' m, ∑' j₂ : ℕ, shellSlice L u j₁ m * shellSlice L v j₂ (k - m) :=
              _root_.tsum_comm
          _ = ∑' j₁ : ℕ, ∑' j₂ : ℕ, (shellSlice L u j₁ ⋆ᵣ₊ shellSlice L v j₂) k :=
              tsum_congr fun j₁ ↦ by
                rw [_root_.tsum_comm]; refine tsum_congr fun j₂ ↦ ?_
                rw [DiscreteConvolution.addRingConvolution_eq_tsum_sub, ← (Equiv.subLeft k).tsum_eq]
                exact tsum_congr fun m ↦ by simp
      refine hconv.trans ?_; dsimp only [H]
      conv_rhs =>
        arg 2; rw [_root_.tsum_comm]; arg 1; ext j₁; arg 1; ext j₂
        rw [DiscreteConvolution.addRingConvolution_comm]
      rw [← _root_.tsum_add]; refine _root_.tsum_le_tsum fun j₁ ↦ ?_; rw [← _root_.tsum_add]
      refine _root_.tsum_le_tsum fun j₂ ↦ ?_
      by_cases h21 : j₂ ≤ j₁
      · simp [h21]
      · simp [h21, (by omega : j₁ ≤ j₂)]
    set M_base : ℝ := (2 : ℝ) ^ (7 * (d : ℝ) / 4) * (Real.sqrt (boxVol L))⁻¹ *
      c_L ^ (-((d : ℝ) / 2)) * (1 - ρ)⁻¹
    have h1m : 0 < 1 - ρ :=
      sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 (by positivity)))
    rw [tsum_eq_tsum_dyadicShell]
    calc ∑' j₃ : ℕ, ∑ k ∈ dyadicShell d j₃,
          (ENNReal.ofReal (normWeight L 0 k) * ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ) ^ 2 ≤
        ∑' j₃ : ℕ, ∑ k ∈ dyadicShell d j₃, 2 * ((ω0 * H u v k) ^ 2 + (ω0 * H v u k) ^ 2) :=
        _root_.tsum_le_tsum fun j₃ ↦ Finset.sum_le_sum fun k _ ↦ by
          rw [hω0_eq k]
          calc (ω0 * ‖∑' m, u.coeff m * v.coeff (k - m)‖ₑ) ^ 2 ≤ (ω0 * (H u v k + H v u k)) ^ 2 :=
                by gcongr; exact hpt k
            _ = (ω0 * H u v k + ω0 * H v u k) ^ 2 := by ring
            _ ≤ 2 * ((ω0 * H u v k) ^ 2 + (ω0 * H v u k) ^ 2) := ennreal_add_sq_le _ _
      _ = ∑' j₃ : ℕ, (2 * ∑ k ∈ dyadicShell d j₃, (ω0 * H u v k) ^ 2 +
            2 * ∑ k ∈ dyadicShell d j₃, (ω0 * H v u k) ^ 2) :=
          tsum_congr fun j₃ ↦ by rw [← Finset.mul_sum, Finset.sum_add_distrib, _root_.mul_add]
      _ = 2 * ((∑' j₃ : ℕ, ∑ k ∈ dyadicShell d j₃, (ω0 * H u v k) ^ 2) +
            ∑' j₃ : ℕ, ∑ k ∈ dyadicShell d j₃, (ω0 * H v u k) ^ 2) := by
          rw [_root_.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← _root_.mul_add]
      _ ≤ 2 * (ENNReal.ofReal ((M_base * ‖u‖ * ‖v‖) ^ 2) * 32 +
            ENNReal.ofReal ((M_base * ‖v‖ * ‖u‖) ^ 2) * 32) := by
          gcongr
          · exact tsum_quarter_half_sq_le L hd u v
          · exact tsum_quarter_half_sq_le L hd v u
      _ = ENNReal.ofReal ((M_base * ‖u‖ * ‖v‖) ^ 2) * 128 := by
          have hswap : (M_base * ‖v‖ * ‖u‖) ^ 2 = (M_base * ‖u‖ * ‖v‖) ^ 2 := by ring
          rw [hswap]; ring
      _ ≤ ENNReal.ofReal ((M_base * ‖u‖ * ‖v‖) ^ 2) * 256 := by gcongr; norm_num
      _ ≤ ENNReal.ofReal ((quarterMulConst L * ‖u‖ * ‖v‖) ^ 2) := by
          have h256 : (256 : ℝ≥0∞) = ENNReal.ofReal ((16 : ℝ) ^ 2) := by norm_num
          rw [h256, ← ENNReal.ofReal_mul (sq_nonneg _)]; refine ENNReal.ofReal_le_ofReal ?_
          have hq_def : quarterMulConst L =
              16 * (2 : ℝ) ^ (2 * (d : ℝ)) * (Real.sqrt (boxVol L))⁻¹ *
                c_L ^ (-((d : ℝ) / 2)) * (1 - ρ)⁻¹ := by simp [quarterMulConst_def, hd, c_L, ρ]
          have hpow_le : (2 : ℝ) ^ (7 * (d : ℝ) / 4) ≤ (2 : ℝ) ^ (2 * (d : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          have hbase_le : M_base * ‖u‖ * ‖v‖ * 16 ≤ quarterMulConst L * ‖u‖ * ‖v‖ := by
            rw [hq_def]; dsimp only [M_base]
            have h1 : (2 : ℝ) ^ (7 * (d : ℝ) / 4) * (Real.sqrt (boxVol L))⁻¹ *
                c_L ^ (-((d : ℝ) / 2)) * (1 - ρ)⁻¹ * ‖u‖ * ‖v‖ * 16 ≤
                (2 : ℝ) ^ (2 * (d : ℝ)) * (Real.sqrt (boxVol L))⁻¹ *
                c_L ^ (-((d : ℝ) / 2)) * (1 - ρ)⁻¹ * ‖u‖ * ‖v‖ * 16 := by gcongr
            exact h1.trans_eq (by ring)
          calc (M_base * ‖u‖ * ‖v‖) ^ 2 * 16 ^ 2 = (M_base * ‖u‖ * ‖v‖ * 16) ^ 2 := by ring
            _ ≤ (quarterMulConst L * ‖u‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (by positivity) hbase_le 2

private theorem summable_quarter_conv (L : Fin d → ℝ)
    (u v : PeriodicBoxSobolev L ((d : ℝ) / 4)) (k : Fin d → ℤ) :
    Summable fun m : Fin d → ℤ ↦ u.coeff m * v.coeff (k - m) := by
  have h0q : (0 : ℝ) ≤ (d : ℝ) / 4 := by positivity
  have hu0 : Summable fun m : Fin d → ℤ ↦ (normWeight L 0 m * ‖u.coeff m‖) ^ 2 := by
    convert (hasSum_norm_sq (inclusion h0q u)).summable using 1
    ext m; rw [mul_pow, normWeight_sq, inclusion_coeff]
  have hv0 : Summable fun m : Fin d → ℤ ↦ (normWeight L 0 (k - m) * ‖v.coeff (k - m)‖) ^ 2 := by
    convert (Equiv.subLeft k).summable_iff.2 (hasSum_norm_sq (inclusion h0q v)).summable using 1
    ext m
    simp only [Function.comp_def, Equiv.subLeft_apply, mul_pow, normWeight_sq, inclusion_coeff]
  have hsq : Real.sqrt (boxVol L) ^ 2 = boxVol L := Real.sq_sqrt (boxVol_pos L).le
  refine (((hu0.add hv0).div_const 2).mul_left (boxVol L)⁻¹).of_norm_bounded fun m ↦ ?_
  rw [norm_mul]
  have hamgm : (normWeight L 0 m * ‖u.coeff m‖) * (normWeight L 0 (k - m) * ‖v.coeff (k - m)‖) ≤
      ((normWeight L 0 m * ‖u.coeff m‖) ^ 2 +
        (normWeight L 0 (k - m) * ‖v.coeff (k - m)‖) ^ 2) / 2 := by
    nlinarith [sq_nonneg
      (normWeight L 0 m * ‖u.coeff m‖ - normWeight L 0 (k - m) * ‖v.coeff (k - m)‖)]
  have heq : (boxVol L)⁻¹ * ((normWeight L 0 m * ‖u.coeff m‖) *
      (normWeight L 0 (k - m) * ‖v.coeff (k - m)‖)) = ‖u.coeff m‖ * ‖v.coeff (k - m)‖ := by
    simp only [normWeight_def, sobolevWeight_zero_left, mul_one]
    calc (boxVol L)⁻¹ * (Real.sqrt (boxVol L) * ‖u.coeff m‖ *
          (Real.sqrt (boxVol L) * ‖v.coeff (k - m)‖)) =
        (boxVol L)⁻¹ * Real.sqrt (boxVol L) ^ 2 * (‖u.coeff m‖ * ‖v.coeff (k - m)‖) := by ring
      _ = ‖u.coeff m‖ * ‖v.coeff (k - m)‖ := by
          rw [hsq, inv_mul_cancel₀ (boxVol_pos L).ne', one_mul]
  exact heq.symm.le.trans (mul_le_mul_of_nonneg_left hamgm (inv_nonneg.2 (boxVol_pos L).le))

/-- Continuous bilinear multiplication `H^{d/4} × H^{d/4} →L[ℂ] H⁰` via Fourier convolution. -/
def quarterMul (L : Fin d → ℝ) :
    PeriodicBoxSobolev L ((d : ℝ) / 4) →L[ℂ]
      PeriodicBoxSobolev L ((d : ℝ) / 4) →L[ℂ] PeriodicBoxSobolev L 0 :=
  mkConvCLM L ((d : ℝ) / 4) ((d : ℝ) / 4) 0 (quarterMulConst L) (quarterMulConst_nonneg L)
    (summable_quarter_conv L) (tsum_sq_quarter_conv_enorm_le L)

theorem quarterMul_def (L : Fin d → ℝ) (u v : PeriodicBoxSobolev L ((d : ℝ) / 4)) :
    (quarterMul L u v).coeff = fun k ↦ ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m) := by rfl

@[simp, grind =] theorem quarterMul_coeff (L : Fin d → ℝ)
    (u v : PeriodicBoxSobolev L ((d : ℝ) / 4)) (k : Fin d → ℤ) :
    (quarterMul L u v).coeff k = ∑' m : Fin d → ℤ, u.coeff m * v.coeff (k - m) := by rfl

/-- Sobolev `L²` norm bound `‖quarterMul L u v‖ ≤ quarterMulConst L * ‖u‖ * ‖v‖`. -/
theorem norm_quarterMul_le (L : Fin d → ℝ) (u v : PeriodicBoxSobolev L ((d : ℝ) / 4)) :
    ‖quarterMul L u v‖ ≤ quarterMulConst L * ‖u‖ * ‖v‖ :=
  norm_conv_le_of_enorm_sq_le (quarterMulConst_nonneg L) u v (tsum_sq_quarter_conv_enorm_le L u v)

/-- Operator norm bound `‖quarterMul L‖ ≤ quarterMulConst L`. -/
theorem opNorm_quarterMul_le (L : Fin d → ℝ) : ‖quarterMul L‖ ≤ quarterMulConst L :=
  LinearMap.mkContinuous₂_norm_le _ (quarterMulConst_nonneg L) (norm_quarterMul_le L)

/-- Commutativity of `quarterMul`. -/
theorem quarterMul_comm (L : Fin d → ℝ) (u v : PeriodicBoxSobolev L ((d : ℝ) / 4)) :
    quarterMul L u v = quarterMul L v u := by
  ext k; simp only [quarterMul_coeff]
  rw [← (Equiv.subLeft k).tsum_eq]; exact tsum_congr fun m ↦ by simp [_root_.mul_comm]

/-- Complex conjugation distributes over `quarterMul`. -/
theorem conj_quarterMul (L : Fin d → ℝ) (u v : PeriodicBoxSobolev L ((d : ℝ) / 4)) :
    conj (quarterMul L u v) = quarterMul L (conj u) (conj v) := by
  ext k; simp only [conj_coeff, quarterMul_coeff]
  rw [← Complex.conjCLE_apply, Complex.conjCLE.map_tsum, ← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.neg_apply, Complex.conjCLE_apply, map_mul]; congr 2; abel_nf

/-- Compatibility of `quarterMul` with the supercritical Banach algebra product `mul` when
`σ > d / 2`. -/
theorem inclusion_mul_eq_quarterMul (L : Fin d → ℝ) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (u v : PeriodicBoxSobolev L σ) :
    inclusion (nonneg_of_div_two_lt hσ) (mul hσ u v) =
      quarterMul L (inclusion (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith) u)
        (inclusion (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith) v) := by
  ext k; simp

end QuarterMul

/-! ### 2. Sharpness Benchmark in Dimension `d = 1` -/

section Benchmarks

/-- **Sharpness of `H^{1/4}` in dimension `d = 1`**: for every regularity `s < 1 / 4` and every
constant `C > 0`, truncated Dirichlet kernels `∑_{j=1}^N e^{i j x}` on `(0, 2π)` violate any
`‖u^2‖_{H⁰} ≤ C ‖u‖_{Hˢ}^2` bilinear estimate. -/
theorem exists_norm_mul_zero_gt_quarter {s C : ℝ} (hs : s < 1 / 4) (hC : 0 < C) :
    ∃ u : PeriodicBoxSobolev (fun _ : Fin 1 ↦ 2 * Real.pi) (1 : ℝ),
      C * ‖inclusion (by linarith : s ≤ 1) u‖ ^ 2 <
        ‖inclusion zero_le_one (mul (by norm_num : ((1 : ℕ) : ℝ) / 2 < 1) u u)‖ := by
  let L : Fin 1 → ℝ := fun _ ↦ 2 * Real.pi
  have hhalf : ((1 : ℕ) : ℝ) / 2 < 1 := by norm_num
  have hboxVol : boxVol L = 2 * Real.pi := by
    simp [L, boxVol_def, safeLen_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hfreqSq (z : ℤ) : freqSq L (fun _ : Fin 1 ↦ z) = (z : ℝ) ^ 2 := by
    rw [freqSq_def, Fintype.sum_unique, freq_of_pos (by positivity : 0 < 2 * Real.pi)]
    simp only [L]; field_simp [Real.pi_pos.ne']
  let dirichlet (N : ℕ) : PeriodicBoxSobolev L (1 : ℝ) :=
    ∑ j ∈ Finset.Icc (1 : ℤ) (N : ℤ), single L (1 : ℝ) (fun _ : Fin 1 ↦ j) 1
  have hdir_coeff (N : ℕ) (m : Fin 1 → ℤ) :
      (dirichlet N).coeff m = if m 0 ∈ Finset.Icc (1 : ℤ) (N : ℤ) then 1 else 0 := by
    simp only [dirichlet, sum_coeff, single_coeff]
    have hiff (j : ℤ) : (m = fun _ : Fin 1 ↦ j) ↔ j = m 0 := by
      refine ⟨fun h ↦ (congrFun h 0).symm, fun h ↦ ?_⟩; ext i; fin_cases i; exact h.symm
    simp_rw [hiff]
    by_cases hm : m 0 ∈ Finset.Icc (1 : ℤ) (N : ℤ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h,
        Finset.sum_eq_single (m 0) (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj)
          (fun h ↦ absurd hm h)]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, Finset.sum_eq_zero]
      intro j hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hj) hm
  let s' : ℝ := max s 0
  have hs'_ge0 : 0 ≤ s' := le_max_right s 0
  have hs'_lt : s' < 1 / 4 := max_lt hs (by norm_num)
  have hs'_le1 : s' ≤ 1 := by linarith
  have hnorm_s_le (N : ℕ) (hN : 1 ≤ N) :
      ‖inclusion (by linarith : s ≤ 1) (dirichlet N)‖ ^ 2 ≤
        2 * Real.pi * (2 : ℝ) ^ s' * ((N : ℝ) ^ (2 * s' + 1)) := by
    have hmono : ‖inclusion (by linarith : s ≤ 1) (dirichlet N)‖ ≤
        ‖inclusion hs'_le1 (dirichlet N)‖ := by
      have heq : inclusion (by linarith : s ≤ 1) (dirichlet N) =
          inclusion (le_max_left s 0) (inclusion hs'_le1 (dirichlet N)) := by ext k; simp
      rw [heq]; exact norm_inclusion_le _ _
    have hsum_dir :
        ‖inclusion hs'_le1 (dirichlet N)‖ ^ 2 =
          ∑ j ∈ Finset.Icc (1 : ℤ) (N : ℤ), (2 * Real.pi) * (1 + (j : ℝ) ^ 2) ^ s' := by
      rw [norm_sq_eq_tsum, tsum_eq_sum (s := (Finset.Icc (1 : ℤ) (N : ℤ)).image
          (fun j : ℤ ↦ (fun _ : Fin 1 ↦ j))) fun k hk ↦ by
        have hnot : k 0 ∉ Finset.Icc (1 : ℤ) (N : ℤ) := fun hmem ↦
          hk (Finset.mem_image.2 ⟨k 0, hmem, by ext i; fin_cases i; rfl⟩)
        simp [hdir_coeff, hnot]]
      rw [Finset.sum_image fun a _ b _ hab ↦ congrFun hab 0, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [hboxVol, hfreqSq, hdir_coeff, hj]
    refine (pow_le_pow_left₀ (norm_nonneg _) hmono 2).trans (hsum_dir.trans_le ?_)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hN)
    have hterm (j : ℤ) (hj : j ∈ Finset.Icc (1 : ℤ) (N : ℤ)) :
        (2 * Real.pi) * (1 + (j : ℝ) ^ 2) ^ s' ≤
          (2 * Real.pi) * ((2 : ℝ) ^ s' * (N : ℝ) ^ (2 * s')) := by
      simp only [Finset.mem_Icc] at hj
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
      have hjN : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj.2
      have hbase : 1 + (j : ℝ) ^ 2 ≤ 2 * (N : ℝ) ^ 2 := by nlinarith
      have hrp : (1 + (j : ℝ) ^ 2) ^ s' ≤ (2 : ℝ) ^ s' * (N : ℝ) ^ (2 * s') := by
        refine (Real.rpow_le_rpow (by positivity) hbase hs'_ge0).trans_eq ?_
        rw [Real.mul_rpow zero_le_two (sq_nonneg _), ← Real.rpow_natCast (N : ℝ) 2,
          ← Real.rpow_mul hNpos.le]; push_cast; rfl
      exact mul_le_mul_of_nonneg_left hrp (by positivity)
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have hcard : (((N : ℤ) + 1 - 1).toNat : ℝ) = (N : ℝ) := by
      exact_mod_cast (by omega : ((N : ℤ) + 1 - 1).toNat = N)
    rw [hcard, Real.rpow_add hNpos, Real.rpow_one]; ring
  have hnorm_mul_ge (M : ℕ) (hM : 2 ≤ M) :
      Real.sqrt (Real.pi / 4) * (((2 * M : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ≤
        ‖inclusion zero_le_one (mul hhalf (dirichlet (2 * M)) (dirichlet (2 * M)))‖ := by
    let w := inclusion zero_le_one (mul hhalf (dirichlet (2 * M)) (dirichlet (2 * M)))
    have hcoeff_ge (r : ℤ) (hr1 : 1 ≤ r) (hrM : r ≤ (M : ℤ)) :
        (M : ℝ) ≤ ‖w.coeff (fun _ : Fin 1 ↦ ((2 * M : ℕ) : ℤ) + r)‖ := by
      have hw_c : w.coeff (fun _ : Fin 1 ↦ ((2 * M : ℕ) : ℤ) + r) =
          ∑ m ∈ Finset.Icc r ((2 * M : ℕ) : ℤ), (1 : ℂ) := by
        simp only [w, inclusion_coeff, mul_coeff]
        rw [tsum_eq_sum (s := (Finset.Icc r ((2 * M : ℕ) : ℤ)).image
            (fun j : ℤ ↦ (fun _ : Fin 1 ↦ j))) fun m hm ↦ by
          have hnot : m 0 ∉ Finset.Icc r ((2 * M : ℕ) : ℤ) := fun hmem ↦
            hm (Finset.mem_image.2 ⟨m 0, hmem, by ext i; fin_cases i; rfl⟩)
          simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
          simp only [hdir_coeff, Pi.sub_apply, Finset.mem_Icc]
          split_ifs with h1 h2
          · omega
          · simp
          · simp
          · simp]
        rw [Finset.sum_image fun a _ b _ hab ↦ congrFun hab 0]
        refine Finset.sum_congr rfl fun j hj ↦ ?_; simp only [Finset.mem_Icc] at hj
        simp only [hdir_coeff, Pi.sub_apply, Finset.mem_Icc,
          (by omega : 1 ≤ j ∧ j ≤ ((2 * M : ℕ) : ℤ)),
          (by omega : 1 ≤ ((2 * M : ℕ) : ℤ) + r - j ∧
            ((2 * M : ℕ) : ℤ) + r - j ≤ ((2 * M : ℕ) : ℤ)),
          and_self, ↓reduceIte, mul_one]
      rw [hw_c, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one, Complex.norm_natCast]
      exact_mod_cast (by omega : (((2 * M : ℕ) : ℤ) + 1 - r).toNat ≥ M)
    have hsq_ge :
        (Real.sqrt (Real.pi / 4) * (((2 * M : ℕ) : ℝ) ^ (3 / 2 : ℝ))) ^ 2 ≤ ‖w‖ ^ 2 := by
      have hsum_sub :
          ∑ r ∈ Finset.Icc (1 : ℤ) (M : ℤ),
              (2 * Real.pi) * ‖w.coeff (fun _ : Fin 1 ↦ ((2 * M : ℕ) : ℤ) + r)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [← (hasSum_norm_sq w).tsum_eq]
        have hfin_eq :
            ∑ r ∈ Finset.Icc (1 : ℤ) (M : ℤ),
                (2 * Real.pi) * ‖w.coeff (fun _ : Fin 1 ↦ ((2 * M : ℕ) : ℤ) + r)‖ ^ 2 =
              ∑ k ∈ (Finset.Icc (1 : ℤ) (M : ℤ)).image
                  (fun r : ℤ ↦ (fun _ : Fin 1 ↦ ((2 * M : ℕ) : ℤ) + r)),
                boxVol L * (1 + freqSq L k) ^ (0 : ℝ) * ‖w.coeff k‖ ^ 2 := by
          rw [Finset.sum_image fun a _ b _ hab ↦ add_left_cancel (congrFun hab 0)]
          exact Finset.sum_congr rfl fun r _ ↦ by simp [hboxVol]
        rw [hfin_eq]
        exact (hasSum_norm_sq w).summable.sum_le_tsum
          ((Finset.Icc (1 : ℤ) (M : ℤ)).image _)
          (fun k _ ↦ by have := boxVol_pos L; positivity)
      have hbound_sum :
          (2 * Real.pi) * (M : ℝ) ^ 3 ≤
            ∑ r ∈ Finset.Icc (1 : ℤ) (M : ℤ),
              (2 * Real.pi) * ‖w.coeff (fun _ : Fin 1 ↦ ((2 * M : ℕ) : ℤ) + r)‖ ^ 2 := by
        calc (2 * Real.pi) * (M : ℝ) ^ 3 =
              ∑ _r ∈ Finset.Icc (1 : ℤ) (M : ℤ), (2 * Real.pi) * (M : ℝ) ^ 2 := by
              rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
              have hcard : (((M : ℤ) + 1 - 1).toNat : ℝ) = (M : ℝ) := by
                exact_mod_cast (by omega : ((M : ℤ) + 1 - 1).toNat = M)
              rw [hcard]; ring
          _ ≤ ∑ r ∈ Finset.Icc (1 : ℤ) (M : ℤ),
                (2 * Real.pi) * ‖w.coeff (fun _ : Fin 1 ↦ ((2 * M : ℕ) : ℤ) + r)‖ ^ 2 := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              simp only [Finset.mem_Icc] at hr
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Nat.cast_nonneg M) (hcoeff_ge r hr.1 hr.2) 2) (by positivity)
      have hpow_lhs :
          (Real.sqrt (Real.pi / 4) * (((2 * M : ℕ) : ℝ) ^ (3 / 2 : ℝ))) ^ 2 =
            (2 * Real.pi) * (M : ℝ) ^ 3 := by
        rw [mul_pow, Real.sq_sqrt (by positivity),
          ← Real.rpow_natCast (((2 * M : ℕ) : ℝ) ^ (3 / 2 : ℝ)) 2,
          ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num; ring
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg w) two_ne_zero).1 hsq_ge
  let δ : ℝ := 1 / 2 - 2 * s'
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let K : ℝ := (C * (2 * Real.pi * (2 : ℝ) ^ s')) / Real.sqrt (Real.pi / 4) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let M : ℕ := max 2 (Nat.ceil (K ^ δ⁻¹) + 1)
  have hNpos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hM_gt : K < ((2 * M : ℕ) : ℝ) ^ δ := by
    have h1 : K ^ δ⁻¹ < ((2 * M : ℕ) : ℝ) := by
      have hc1 : K ^ δ⁻¹ ≤ (Nat.ceil (K ^ δ⁻¹) : ℝ) := Nat.le_ceil _
      have hc2 : (Nat.ceil (K ^ δ⁻¹) + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 2 _
      have hc3 : (M : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) M]
      linarith
    have h2 := Real.rpow_lt_rpow (by positivity) h1 hδ
    rwa [← Real.rpow_mul hK.le, inv_mul_cancel₀ hδ.ne', Real.rpow_one] at h2
  refine ⟨dirichlet (2 * M), ?_⟩
  have hlhs := mul_le_mul_of_nonneg_left (hnorm_s_le (2 * M) (by omega)) hC.le
  have hrhs := hnorm_mul_ge M (le_max_left _ _)
  have hsplit_exp : ((2 * M : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
      ((2 * M : ℕ) : ℝ) ^ (2 * s' + 1) * ((2 * M : ℕ) : ℝ) ^ δ := by
    rw [← Real.rpow_add hNpos]; congr 1; dsimp [δ]; ring
  have hstrict : C * (2 * Real.pi * (2 : ℝ) ^ s' * ((2 * M : ℕ) : ℝ) ^ (2 * s' + 1)) <
      Real.sqrt (Real.pi / 4) * (((2 * M : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
    rw [hsplit_exp]
    have hsqrt_pos : 0 < Real.sqrt (Real.pi / 4) := Real.sqrt_pos.2 (by positivity)
    have hdiv_lt : (C * (2 * Real.pi * (2 : ℝ) ^ s')) / Real.sqrt (Real.pi / 4) <
        ((2 * M : ℕ) : ℝ) ^ δ := by dsimp [K] at hM_gt; linarith
    have hmul_lt := (div_lt_iff₀ hsqrt_pos).1 hdiv_lt
    have hpos_pow : 0 < ((2 * M : ℕ) : ℝ) ^ (2 * s' + 1) := Real.rpow_pos_of_pos hNpos _
    calc C * (2 * Real.pi * (2 : ℝ) ^ s' * ((2 * M : ℕ) : ℝ) ^ (2 * s' + 1)) =
          (C * (2 * Real.pi * (2 : ℝ) ^ s')) * ((2 * M : ℕ) : ℝ) ^ (2 * s' + 1) := by ring
      _ < (((2 * M : ℕ) : ℝ) ^ δ * Real.sqrt (Real.pi / 4)) *
            ((2 * M : ℕ) : ℝ) ^ (2 * s' + 1) := mul_lt_mul_of_pos_right hmul_lt hpos_pow
      _ = Real.sqrt (Real.pi / 4) *
            (((2 * M : ℕ) : ℝ) ^ (2 * s' + 1) * ((2 * M : ℕ) : ℝ) ^ δ) := by ring
  linarith

end Benchmarks

end PeriodicBox
