module

public import PaperLib.Analysis.Coagulation.ThirdMoment

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Uniform Moment-Series Control and Second-Moment ODEs

This module establishes the uniform moment-series criteria (`HasSizeSeriesUniformControl` and
`Coagulation.HasUniformSpatialMomentMajorant`), their verification from fourth-moment bounds,
and the local and global second-moment ODEs (`Coagulation.hasDerivWithinAt_localMoment_two` and
`Coagulation.hasDerivWithinAt_globalMoment_two`) on $[0, T_1)$.

## Main declarations

* `Coagulation.HasSizeSeriesUniformControl`, `Coagulation.HasUniformSpatialMomentMajorant`:
  uniform tail criteria on compact subintervals $[0, T] \subset [0, T_1)$.
* `Coagulation.hasUniformFirstMomentControl_of_momentFour`,
  `Coagulation.hasUniformSecondMomentControl_of_momentFour`,
  `Coagulation.hasSizeSeriesUniformControl_of_momentFour`: sufficiency from global fourth-moment
  bounds and uniform spatial majorants (with `[Finite S]` specializations).
* `Coagulation.hasDerivWithinAt_localMoment_two`, `Coagulation.continuousOn_localMoment_two`,
  `Coagulation.hasDerivWithinAt_globalMoment_two`, `Coagulation.continuousOn_globalMoment_two`,
  `Coagulation.monotoneOn_globalMoment_two`: local and global second-moment ODEs, continuity,
  and monotonicity.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Coagulation

/-! ### Section 2: Uniform Moment-Series Control and Second-Moment ODEs -/

section SecondMoment

variable {S : Type*}

/-- Uniform size-series and spatial-series convergence conditions on compact subintervals
$[0, T] \subset [0, T_1)$ needed to differentiate $m_2(x, t)$ and $M_2(t)$ term-by-term. -/
def HasSizeSeriesUniformControl (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (T₁ : ℝ) : Prop :=
  (∀ t ∈ Ico 0 T₁, ∀ x, localMomentENN lam 3 x t < ⊤) ∧
    (∀ T ∈ Ico 0 T₁, ∀ x, BddAbove (localMoment lam 3 x '' Icc 0 T)) ∧
    (∀ T ∈ Ico 0 T₁, ∀ y, HasSumUniformlyOn
      (fun (i : ℕ+) t ↦ ((i : ℕ) : ℝ) ^ 2 * lam t i y)
      (fun t ↦ localMoment lam 2 y t) (Icc 0 T)) ∧
    (∀ T ∈ Ico 0 T₁, ∀ x, HasSumUniformlyOn
      (fun (i : ℕ+) t ↦ ((i : ℕ) : ℝ) ^ 3 * lam t i x)
      (fun t ↦ localMoment lam 3 x t) (Icc 0 T)) ∧
    (∀ T ∈ Ico 0 T₁, ∀ x, HasSumUniformlyOn
      (fun y t ↦ G x y * localMoment lam 2 y t)
      (fun t ↦ ∑' y : S, G x y * localMoment lam 2 y t) (Icc 0 T)) ∧
    (∀ T ∈ Ico 0 T₁, HasSumUniformlyOn
      (fun x t ↦ localMoment lam 2 x t) (fun t ↦ globalMoment lam 2 t) (Icc 0 T))

/-- Definition unfolding for `Coagulation.HasSizeSeriesUniformControl`. -/
theorem hasSizeSeriesUniformControl_def (G : S → S → ℝ) (lam : ℝ → ℕ+ → S → ℝ) (T₁ : ℝ) :
    HasSizeSeriesUniformControl G lam T₁ ↔
      (∀ t ∈ Ico 0 T₁, ∀ x, localMomentENN lam 3 x t < ⊤) ∧
      (∀ T ∈ Ico 0 T₁, ∀ x, BddAbove (localMoment lam 3 x '' Icc 0 T)) ∧
      (∀ T ∈ Ico 0 T₁, ∀ y, HasSumUniformlyOn
        (fun (i : ℕ+) t ↦ ((i : ℕ) : ℝ) ^ 2 * lam t i y)
        (fun t ↦ localMoment lam 2 y t) (Icc 0 T)) ∧
      (∀ T ∈ Ico 0 T₁, ∀ x, HasSumUniformlyOn
        (fun (i : ℕ+) t ↦ ((i : ℕ) : ℝ) ^ 3 * lam t i x)
        (fun t ↦ localMoment lam 3 x t) (Icc 0 T)) ∧
      (∀ T ∈ Ico 0 T₁, ∀ x, HasSumUniformlyOn
        (fun y t ↦ G x y * localMoment lam 2 y t)
        (fun t ↦ ∑' y : S, G x y * localMoment lam 2 y t) (Icc 0 T)) ∧
      (∀ T ∈ Ico 0 T₁, HasSumUniformlyOn
        (fun x t ↦ localMoment lam 2 x t) (fun t ↦ globalMoment lam 2 t) (Icc 0 T)) :=
  Iff.rfl

/-- Uniform spatial summable majorant for the local second moments $m_2(x, t)$ on every
compact subinterval $[0, T] \subset [0, T_1)$. -/
def HasUniformSpatialMomentMajorant (lam : ℝ → ℕ+ → S → ℝ) (T₁ : ℝ) : Prop :=
  ∀ T ∈ Ico 0 T₁, ∃ u : S → ℝ, Summable u ∧ ∀ t ∈ Icc 0 T, ∀ x, localMoment lam 2 x t ≤ u x

/-- Definition unfolding for `Coagulation.HasUniformSpatialMomentMajorant`. -/
theorem hasUniformSpatialMomentMajorant_def (lam : ℝ → ℕ+ → S → ℝ) (T₁ : ℝ) :
    HasUniformSpatialMomentMajorant lam T₁ ↔
      ∀ T ∈ Ico 0 T₁, ∃ u : S → ℝ, Summable u ∧ ∀ t ∈ Icc 0 T, ∀ x, localMoment lam 2 x t ≤ u x :=
  Iff.rfl

/-- Boundedness of the global fourth moment $M_4(t)$ on $[0, T_1)$ under $0 \le G \le B$ and
$M_1(0) < \infty$ implies condition (A1). -/
theorem hasUniformFirstMomentControl_of_momentFour {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (h4_fin : ∀ t ∈ Ico 0 T₁, globalMomentENN lam 4 t < ⊤)
    (h4_bdd : BddAbove (globalMoment lam 4 '' Ico 0 T₁)) :
    HasUniformFirstMomentControl G lam T₁ := by
  refine hasUniformFirstMomentControl_of_bdd hsol hG hIC1 (fun t ht x ↦ ?_) fun x ↦ ?_
  · have h2 : globalMomentENN lam 2 t < ⊤ :=
      (globalMomentENN_mono_degree (by omega) (fun i y ↦ hsol.1 t ht i y)).trans_lt (h4_fin t ht)
    exact ENNReal.lt_top_of_tsum_ne_top h2.ne x
  · obtain ⟨C4, hC4⟩ := h4_bdd
    refine ⟨C4, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hnn : ∀ i y, 0 ≤ lam t i y := fun i y ↦ hsol.1 t ht i y
    have h2t : globalMomentENN lam 2 t < ⊤ :=
      (globalMomentENN_mono_degree (by omega) hnn).trans_lt (h4_fin t ht)
    have hsum2 := ((globalMomentENN_lt_top_iff hnn).1 h2t).2
    have hloc2 : localMoment lam 2 x t ≤ globalMoment lam 2 t :=
      hsum2.le_tsum x fun y _ ↦ localMoment_nonneg (fun i ↦ hnn i y)
    exact (hloc2.trans (globalMoment_mono_degree (by omega) hnn (h4_fin t ht))).trans
      (hC4 ⟨t, ht, rfl⟩)

/-- Boundedness of $M_4$ together with a global summable spatial majorant for $m_2$ implies
condition (A2). -/
theorem hasUniformSecondMomentControl_of_momentFour {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (h4_fin : ∀ t ∈ Ico 0 T₁, globalMomentENN lam 4 t < ⊤)
    (h4_bdd : BddAbove (globalMoment lam 4 '' Ico 0 T₁))
    (hmaj : ∃ u : S → ℝ, Summable u ∧ ∀ t ∈ Ico 0 T₁, ∀ x, localMoment lam 2 x t ≤ u x) :
    HasUniformSecondMomentControl G lam T₁ := by
  obtain ⟨C4, hC4⟩ := h4_bdd
  obtain ⟨u, hu_sum, hu_le⟩ := hmaj
  have h2_fin : ∀ t ∈ Ico 0 T₁, globalMomentENN lam 2 t < ⊤ := fun t ht ↦
    (globalMomentENN_mono_degree (by omega) (fun i y ↦ hsol.1 t ht i y)).trans_lt (h4_fin t ht)
  have h2_le_C4 : ∀ t ∈ Ico 0 T₁, globalMoment lam 2 t ≤ C4 := fun t ht ↦
    (globalMoment_mono_degree (by omega) (fun i y ↦ hsol.1 t ht i y) (h4_fin t ht)).trans
      (hC4 ⟨t, ht, rfl⟩)
  refine ⟨h2_fin, fun T hT ↦ ⟨C4, ?_⟩, fun x ↦ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact h2_le_C4 t ⟨ht.1, ht.2.trans_lt hT.2⟩
  · by_cases hT₁ : 0 < T₁
    · have hB0 : 0 ≤ B := (hG.nonneg x x).trans (hG.le x x)
      have hC40 : 0 ≤ C4 :=
        (globalMoment_nonneg fun i y ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y).trans (h2_le_C4 0 ⟨le_rfl, hT₁⟩)
      refine HasSumUniformlyOn.of_norm_le_summable (u := fun y ↦ B * C4 * u y)
        (hu_sum.mul_left (B * C4)) fun y t ht ↦ ?_
      have hnn : 0 ≤ G x y * localMoment lam 2 x t * localMoment lam 2 y t :=
        mul_nonneg (mul_nonneg (hG.nonneg x y) (localMoment_nonneg fun i ↦ hsol.1 t ht i x))
          (localMoment_nonneg fun i ↦ hsol.1 t ht i y)
      rw [Real.norm_of_nonneg hnn]
      have hloc_x : localMoment lam 2 x t ≤ C4 := by
        have hsum2 := ((globalMomentENN_lt_top_iff (fun i z ↦ hsol.1 t ht i z)).1 (h2_fin t ht)).2
        exact (hsum2.le_tsum x fun z _ ↦ localMoment_nonneg (fun i ↦ hsol.1 t ht i z)).trans
          (h2_le_C4 t ht)
      calc G x y * localMoment lam 2 x t * localMoment lam 2 y t
          ≤ B * C4 * localMoment lam 2 y t :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (hG.le x y) hloc_x (localMoment_nonneg fun i ↦ hsol.1 t ht i x) hB0)
              (localMoment_nonneg fun i ↦ hsol.1 t ht i y)
        _ ≤ B * C4 * u y :=
            mul_le_mul_of_nonneg_left (hu_le t ht y) (mul_nonneg hB0 hC40)
    · rw [Ico_eq_empty hT₁]
      exact HasSumUniformlyOn.of_norm_le_summable (u := fun _ : S ↦ (0 : ℝ)) summable_zero
        fun _ _ ht ↦ False.elim ht

/-- Finite-space version of `hasUniformSecondMomentControl_of_momentFour`. -/
theorem hasUniformSecondMomentControl_of_momentFour_finite [Finite S]
    {G : S → S → ℝ} {B : ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (h4_fin : ∀ t ∈ Ico 0 T₁, globalMomentENN lam 4 t < ⊤)
    (h4_bdd : BddAbove (globalMoment lam 4 '' Ico 0 T₁)) :
    HasUniformSecondMomentControl G lam T₁ := by
  classical
  obtain ⟨C4, hC4⟩ := h4_bdd
  refine hasUniformSecondMomentControl_of_momentFour hsol hG h4_fin ⟨C4, hC4⟩
    ⟨fun _ ↦ C4, Summable.of_finite (f := fun _ : S ↦ C4), fun t ht x ↦ ?_⟩
  have h2t : globalMomentENN lam 2 t < ⊤ :=
    (globalMomentENN_mono_degree (by omega) (fun i y ↦ hsol.1 t ht i y)).trans_lt (h4_fin t ht)
  have hsum2 := ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 t ht i y)).1 h2t).2
  have hloc : localMoment lam 2 x t ≤ globalMoment lam 2 t :=
    hsum2.le_tsum x fun y _ ↦ localMoment_nonneg (fun i ↦ hsol.1 t ht i y)
  exact (hloc.trans (globalMoment_mono_degree (by omega) (fun i y ↦ hsol.1 t ht i y)
    (h4_fin t ht))).trans (hC4 ⟨t, ht, rfl⟩)

private lemma hasSumUniformlyOn_pnat_pow_of_momentFour_bdd {G : S → S → ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ T : ℝ} (hsol : IsSpatialCoagSol G lam T₁)
    (hT : T ∈ Ico 0 T₁)
    (h4_fin : ∀ t ∈ Ico 0 T₁, globalMomentENN lam 4 t < ⊤)
    (h4_bdd : BddAbove (globalMoment lam 4 '' Icc 0 T))
    {m : ℕ} (hm : m ≤ 3) (x : S) :
    HasSumUniformlyOn (fun (i : ℕ+) t ↦ ((i : ℕ) : ℝ) ^ m * lam t i x)
      (fun t ↦ localMoment lam m x t) (Icc 0 T) := by
  obtain ⟨C4, hC4⟩ := h4_bdd
  have hC40 : 0 ≤ C4 := by
    have h0 := hC4 ⟨0, ⟨le_rfl, hT.1⟩, rfl⟩
    exact (globalMoment_nonneg fun i y ↦ hsol.1 0 ⟨le_rfl, hT.1.trans_lt hT.2⟩ i y).trans h0
  refine hasSumUniformlyOn_nonneg_of_tail_Icc_lt
    (fun i t ht ↦ mul_nonneg (by positivity) (hsol.1 t ⟨ht.1, ht.2.trans_lt hT.2⟩ i x))
    (fun t ht ↦ ?_) (fun ε hε ↦ ?_)
  · have ht' : t ∈ Ico 0 T₁ := ⟨ht.1, ht.2.trans_lt hT.2⟩
    have hm_fin : localMomentENN lam m x t < ⊤ :=
      (localMomentENN_mono_degree (by omega) (fun i ↦ hsol.1 t ht' i x)).trans_lt
        (ENNReal.lt_top_of_tsum_ne_top (h4_fin t ht').ne x)
    exact (localMomentENN_lt_top_iff (fun i ↦ hsol.1 t ht' i x)).1 hm_fin
  · have hmax : 0 < max 1 C4 := lt_of_lt_of_le zero_lt_one (le_max_left 1 C4)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hε hmax)
    let N : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    refine ⟨N, fun t ht ↦ ?_⟩
    have ht' : t ∈ Ico 0 T₁ := ⟨ht.1, ht.2.trans_lt hT.2⟩
    have h4x : localMomentENN lam 4 x t < ⊤ :=
      ENNReal.lt_top_of_tsum_ne_top (h4_fin t ht').ne x
    have h4x_sum := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 t ht' i x)).1 h4x
    have hle_term (i : ℕ+) :
        (if N < i then ((i : ℕ) : ℝ) ^ m * lam t i x else 0) ≤
          (1 / ((N : ℕ) : ℝ)) * (((i : ℕ) : ℝ) ^ 4 * lam t i x) := by
      split_ifs with hi
      · have hiN : ((N : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_le.2 hi.le
        have hNpos : (0 : ℝ) < ((N : ℕ) : ℝ) := by positivity
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hNpos]
        have hpow : ((i : ℕ) : ℝ) ^ m * ((N : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) ^ 4 := by
          calc ((i : ℕ) : ℝ) ^ m * ((N : ℕ) : ℝ)
              ≤ ((i : ℕ) : ℝ) ^ m * ((i : ℕ) : ℝ) := by gcongr
            _ = ((i : ℕ) : ℝ) ^ (m + 1) := by rw [pow_succ]
            _ ≤ ((i : ℕ) : ℝ) ^ 4 :=
                pow_le_pow_right₀ (Nat.one_le_cast.2 i.pos) (by omega)
        calc ((i : ℕ) : ℝ) ^ m * lam t i x * ((N : ℕ) : ℝ)
            = (((i : ℕ) : ℝ) ^ m * ((N : ℕ) : ℝ)) * lam t i x := by ring
          _ ≤ ((i : ℕ) : ℝ) ^ 4 * lam t i x :=
              mul_le_mul_of_nonneg_right hpow (hsol.1 t ht' i x)
      · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hsol.1 t ht' i x))
    have hsum_ite : Summable fun i : ℕ+ ↦ if N < i then ((i : ℕ) : ℝ) ^ m * lam t i x else 0 := by
      have hm_fin : localMomentENN lam m x t < ⊤ :=
        (localMomentENN_mono_degree (by omega) (fun i ↦ hsol.1 t ht' i x)).trans_lt h4x
      have hm_sum := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 t ht' i x)).1 hm_fin
      refine hm_sum.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_)
      · split_ifs
        · exact mul_nonneg (by positivity) (hsol.1 t ht' i x)
        · exact le_rfl
      · split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (hsol.1 t ht' i x)
    have htsum_le := hsum_ite.tsum_le_tsum hle_term (h4x_sum.mul_left (1 / ((N : ℕ) : ℝ)))
    rw [h4x_sum.tsum_mul_left (1 / ((N : ℕ) : ℝ)), ← localMoment_def] at htsum_le
    have hloc_le : localMoment lam 4 x t ≤ C4 := by
      have h4_sum := ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 t ht' i y)).1 (h4_fin t ht')).2
      exact (h4_sum.le_tsum x fun y _ ↦ localMoment_nonneg (fun i ↦ hsol.1 t ht' i y)).trans
        (hC4 ⟨t, ht, rfl⟩)
    have hN_lt : 1 / ((N : ℕ) : ℝ) < ε / max 1 C4 := by
      have hN_cast : ((N : ℕ) : ℝ) = (n : ℝ) + 1 := by simp [N]
      simpa [hN_cast] using hn
    calc (∑' i : ℕ+, if N < i then ((i : ℕ) : ℝ) ^ m * lam t i x else 0)
        ≤ (1 / ((N : ℕ) : ℝ)) * localMoment lam 4 x t := htsum_le
      _ ≤ (1 / ((N : ℕ) : ℝ)) * max 1 C4 :=
          mul_le_mul_of_nonneg_left (hloc_le.trans (le_max_right 1 C4)) (by positivity)
      _ < (ε / max 1 C4) * max 1 C4 := mul_lt_mul_of_pos_right hN_lt hmax
      _ = ε := div_mul_cancel₀ ε hmax.ne'

/-- Fourth-moment bounds plus a uniform spatial majorant on compact subintervals imply
`HasSizeSeriesUniformControl`. -/
theorem hasSizeSeriesUniformControl_of_momentFour {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (h4_fin : ∀ t ∈ Ico 0 T₁, globalMomentENN lam 4 t < ⊤)
    (h4_bdd : ∀ T ∈ Ico 0 T₁, BddAbove (globalMoment lam 4 '' Icc 0 T))
    (hmaj : HasUniformSpatialMomentMajorant lam T₁) :
    HasSizeSeriesUniformControl G lam T₁ := by
  refine ⟨fun t ht x ↦ (localMomentENN_mono_degree (by omega) (fun i ↦ hsol.1 t ht i x)).trans_lt
      (ENNReal.lt_top_of_tsum_ne_top (h4_fin t ht).ne x),
    fun T hT x ↦ ?_,
    fun T hT y ↦ hasSumUniformlyOn_pnat_pow_of_momentFour_bdd hsol hT h4_fin (h4_bdd T hT)
      (by omega) y,
    fun T hT x ↦ hasSumUniformlyOn_pnat_pow_of_momentFour_bdd hsol hT h4_fin (h4_bdd T hT)
      (by omega) x,
    fun T hT x ↦ ?_, fun T hT ↦ ?_⟩
  · obtain ⟨C4, hC4⟩ := h4_bdd T hT
    refine ⟨C4, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Ico 0 T₁ := ⟨ht.1, ht.2.trans_lt hT.2⟩
    have h4x : localMomentENN lam 4 x t < ⊤ :=
      ENNReal.lt_top_of_tsum_ne_top (h4_fin t ht').ne x
    have h4_sum := ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 t ht' i y)).1 (h4_fin t ht')).2
    have h34 := localMoment_mono_degree (k₁ := 3) (k₂ := 4) (by omega)
      (fun i ↦ hsol.1 t ht' i x) h4x
    have hloc : localMoment lam 4 x t ≤ globalMoment lam 4 t :=
      h4_sum.le_tsum x fun y _ ↦ localMoment_nonneg (fun i ↦ hsol.1 t ht' i y)
    exact (h34.trans hloc).trans (hC4 ⟨t, ht, rfl⟩)
  · obtain ⟨u, hu_sum, hu_le⟩ := hmaj T hT
    have hB0 : 0 ≤ B := (hG.nonneg x x).trans (hG.le x x)
    refine HasSumUniformlyOn.of_norm_le_summable (u := fun y ↦ B * u y) (hu_sum.mul_left B)
      fun y t ht ↦ ?_
    have ht' : t ∈ Ico 0 T₁ := ⟨ht.1, ht.2.trans_lt hT.2⟩
    have hnn : 0 ≤ G x y * localMoment lam 2 y t :=
      mul_nonneg (hG.nonneg x y) (localMoment_nonneg fun i ↦ hsol.1 t ht' i y)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul (hG.le x y) (hu_le t ht y) (localMoment_nonneg fun i ↦ hsol.1 t ht' i y) hB0
  · obtain ⟨u, hu_sum, hu_le⟩ := hmaj T hT
    refine HasSumUniformlyOn.of_norm_le_summable hu_sum fun x t ht ↦ ?_
    have ht' : t ∈ Ico 0 T₁ := ⟨ht.1, ht.2.trans_lt hT.2⟩
    rw [Real.norm_of_nonneg (localMoment_nonneg fun i ↦ hsol.1 t ht' i x)]
    exact hu_le t ht x

/-- Finite-space version of `hasSizeSeriesUniformControl_of_momentFour`. -/
theorem hasSizeSeriesUniformControl_of_momentFour_finite [Finite S]
    {G : S → S → ℝ} {B : ℝ} {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (h4_fin : ∀ t ∈ Ico 0 T₁, globalMomentENN lam 4 t < ⊤)
    (h4_bdd : ∀ T ∈ Ico 0 T₁, BddAbove (globalMoment lam 4 '' Icc 0 T)) :
    HasSizeSeriesUniformControl G lam T₁ := by
  classical
  refine hasSizeSeriesUniformControl_of_momentFour hsol hG h4_fin h4_bdd fun T hT ↦ ?_
  obtain ⟨C4, hC4⟩ := h4_bdd T hT
  refine ⟨fun _ ↦ C4, Summable.of_finite (f := fun _ : S ↦ C4), fun t ht x ↦ ?_⟩
  have ht' : t ∈ Ico 0 T₁ := ⟨ht.1, ht.2.trans_lt hT.2⟩
  have h2t : globalMomentENN lam 2 t < ⊤ :=
    (globalMomentENN_mono_degree (by omega) (fun i y ↦ hsol.1 t ht' i y)).trans_lt (h4_fin t ht')
  have hsum2 := ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 t ht' i y)).1 h2t).2
  have hloc : localMoment lam 2 x t ≤ globalMoment lam 2 t :=
    hsum2.le_tsum x fun y _ ↦ localMoment_nonneg (fun i ↦ hsol.1 t ht' i y)
  exact (hloc.trans (globalMoment_mono_degree (by omega) (fun i y ↦ hsol.1 t ht' i y)
    (h4_fin t ht'))).trans (hC4 ⟨t, ht, rfl⟩)

private lemma summable_kernel_mul {G : S → S → ℝ} {B : ℝ}
    (hG : IsBoundedNonnegKernel G B) {f g : S → ℝ} (x : S)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_le : ∀ y, f y ≤ g y) (hg_sum : Summable g) :
    Summable fun y : S ↦ G x y * f y :=
  have hB0 : 0 ≤ B := (hG.nonneg x x).trans (hG.le x x)
  Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hG.nonneg x y) (hf_nn y))
    (fun y ↦ mul_le_mul (hG.le x y) (hf_le y) (hf_nn y) hB0) (hg_sum.mul_left B)

private lemma localMoment_two_gain_hasSum_and_lowerBound {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ T : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : HasUniformFirstMomentControl G lam T₁)
    (hA2 : HasUniformSecondMomentControl G lam T₁)
    (hSize : HasSizeSeriesUniformControl G lam T₁)
    (x : S) (hT : T ∈ Ico 0 T₁) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Summable (fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ 2 * spatialCoagGain G lam s k x) ∧
      (∑' k : ℕ+, ((k : ℕ) : ℝ) ^ 2 * spatialCoagGain G lam s k x =
        localMoment lam 3 x s * (∑' y : S, G x y * localMoment lam 1 y 0) +
          localMoment lam 2 x s * ∑' y : S, G x y * localMoment lam 2 y s) ∧
      (∀ M : ℕ+,
        (∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 3 * lam s j x) *
          (∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y) +
        (∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 2 * lam s j x) *
          (∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y) ≤
        ∑ k ∈ Finset.Icc (1 : ℕ+) (2 * M), ((k : ℕ) : ℝ) ^ 2 * spatialCoagGain G lam s k x) := by
  have hT₁ : 0 < T₁ := hT.1.trans_lt hT.2
  have hB0 : 0 ≤ B := (hG.nonneg x x).trans (hG.le x x)
  have hIC_sum : Summable fun y : S ↦ localMoment lam 1 y 0 :=
    ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y)).1 hIC1).2
  let p : ℝ := ∑' y : S, G x y * localMoment lam 1 y 0
  let gain2 (k : ℕ+) (s : ℝ) : ℝ := ((k : ℕ) : ℝ) ^ 2 * spatialCoagGain G lam s k x
  let L (s : ℝ) : ℝ := localMoment lam 3 x s * p +
    localMoment lam 2 x s * ∑' y : S, G x y * localMoment lam 2 y s
  change Summable (fun k : ℕ+ ↦ gain2 k s) ∧ (∑' k : ℕ+, gain2 k s = L s) ∧ _
  have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt hT.2⟩
  have hM2_sum := ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 s hs' i y)).1 (hA2.1 s hs')).2
  have hm2_s (y : S) := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs' i y)).1 (hA1.1 s hs' y).2
  have hm3_x := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs' i x)).1 (hSize.1 s hs' x)
  have hm1_s (y : S) : Summable fun z : ℕ+ ↦ ((z : ℕ) : ℝ) * lam s z y := by
    simpa only [pow_one] using (localMomentENN_lt_top_iff (fun z ↦ hsol.1 s hs' z y)).1
      (hA1.1 s hs' y).1
  let f₂ (j z : ℕ+) (y : S) : ℝ :=
    (((j : ℕ) : ℝ) ^ 3 * ((z : ℕ) : ℝ) + ((j : ℕ) : ℝ) ^ 2 * ((z : ℕ) : ℝ) ^ 2) *
      G x y * lam s j x * lam s z y
  have hf₂_nn (j z : ℕ+) (y : S) : 0 ≤ f₂ j z y :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y)) (hsol.1 s hs' j x))
      (hsol.1 s hs' z y)
  have hy1_le (M : ℕ+) (y : S) :
      ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y ≤ localMoment lam 1 y 0 := by
    rw [← localMoment_one_eq_init hsol hG hIC1 hA1 hs' y, localMoment_def]
    simpa only [pow_one] using (hm1_s y).sum_le_tsum _ fun z _ ↦
      mul_nonneg (by positivity) (hsol.1 s hs' z y)
  have hy2_le (M : ℕ+) (y : S) :
      ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y ≤ localMoment lam 2 y s := by
    rw [localMoment_def]
    exact (hm2_s y).sum_le_tsum _ fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z y)
  have hy1 (M : ℕ+) := summable_kernel_mul hG x
    (fun y ↦ Finset.sum_nonneg fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z y))
    (hy1_le M) hIC_sum
  have hy2 (M : ℕ+) := summable_kernel_mul hG x
    (fun y ↦ Finset.sum_nonneg fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z y))
    (hy2_le M) hM2_sum
  have hrew_y (M : ℕ+) (y : S) :
      (∑ j ∈ Finset.Icc (1 : ℕ+) M, ∑ z ∈ Finset.Icc (1 : ℕ+) M, f₂ j z y) =
        (∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 3 * lam s j x) *
          (G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y) +
        (∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 2 * lam s j x) *
          (G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y) := by
    simp only [f₂, add_mul, Finset.sum_add_distrib]
    congr 1 <;>
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
  let U (M : ℕ+) : ℝ :=
    (∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 3 * lam s j x) *
      (∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y) +
    (∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 2 * lam s j x) *
      (∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y)
  have hU_eq (M : ℕ+) :
      (∑' y : S, ∑ j ∈ Finset.Icc (1 : ℕ+) M, ∑ z ∈ Finset.Icc (1 : ℕ+) M, f₂ j z y) = U M := by
    simp_rw [hrew_y M]
    rw [((hy1 M).mul_left _).tsum_add ((hy2 M).mul_left _),
      (hy1 M).tsum_mul_left, (hy2 M).tsum_mul_left]
  have hU_le (M : ℕ+) : U M ≤ L s := by
    have hP1 : (∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y) ≤ p :=
      (hy1 M).tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_left (hy1_le M y) (hG.nonneg x y))
        (summable_kernel_mul hG x (fun y ↦ localMoment_nonneg fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y)
          (fun _ ↦ le_rfl) hIC_sum)
    have hGm2 := summable_kernel_mul hG x (fun y ↦ localMoment_nonneg fun i ↦ hsol.1 s hs' i y)
      (fun _ ↦ le_rfl) hM2_sum
    have hQ2 : (∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y) ≤
        ∑' y : S, G x y * localMoment lam 2 y s :=
      (hy2 M).tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_left (hy2_le M y) (hG.nonneg x y)) hGm2
    have hj3 : ∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 3 * lam s j x ≤
        localMoment lam 3 x s := by
      rw [localMoment_def]
      exact hm3_x.sum_le_tsum _ fun j _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' j x)
    have hj2 : ∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 2 * lam s j x ≤
        localMoment lam 2 x s := by
      rw [localMoment_def]
      exact (hm2_s x).sum_le_tsum _ fun j _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' j x)
    have hnn1 : 0 ≤ ∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y :=
      tsum_nonneg fun y ↦ mul_nonneg (hG.nonneg x y)
        (Finset.sum_nonneg fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z y))
    have hnn2 : 0 ≤ ∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M,
        ((z : ℕ) : ℝ) ^ 2 * lam s z y :=
      tsum_nonneg fun y ↦ mul_nonneg (hG.nonneg x y)
        (Finset.sum_nonneg fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z y))
    exact add_le_add (mul_le_mul hj3 hP1 hnn1 (localMoment_nonneg fun i ↦ hsol.1 s hs' i x))
      (mul_le_mul hj2 hQ2 hnn2 (localMoment_nonneg fun i ↦ hsol.1 s hs' i x))
  have hsum_cut (N : ℕ+) :
      ∑ k ∈ Finset.Icc (1 : ℕ+) N, gain2 k s =
        ∑' y : S, ∑ j ∈ Finset.Icc (1 : ℕ+) N,
          ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N), f₂ j z y := by
    dsimp [gain2]
    rw [sum_Icc_pow_mul_spatialCoagGain hsol hs' (by decide) N x]
    refine tsum_congr fun y ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [f₂]
    have hjz : (((j + z : ℕ+) : ℕ) : ℝ) = ((j : ℕ) : ℝ) + ((z : ℕ) : ℝ) := by norm_cast
    rw [hjz]
    ring
  have hcut_le_U (N : ℕ+) : ∑ k ∈ Finset.Icc (1 : ℕ+) N, gain2 k s ≤ U N := by
    rw [hsum_cut N, ← hU_eq N]
    have hsN : Summable fun y : S ↦
        ∑ j ∈ Finset.Icc (1 : ℕ+) N, ∑ z ∈ Finset.Icc (1 : ℕ+) N, f₂ j z y :=
      (((hy1 N).mul_left _).add ((hy2 N).mul_left _)).congr fun y ↦ (hrew_y N y).symm
    have hsubN : Summable fun y : S ↦ ∑ j ∈ Finset.Icc (1 : ℕ+) N,
        ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N), f₂ j z y :=
      Summable.of_nonneg_of_le (fun y ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun z _ ↦
        hf₂_nn j z y) (fun y ↦ Finset.sum_le_sum fun j _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ ↦
          hf₂_nn j z y) hsN
    exact hsubN.tsum_le_tsum (fun y ↦ Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ ↦
        hf₂_nn j z y) hsN
  have hU_le_cut (M N : ℕ+) (hMN : 2 * M ≤ N) :
      U M ≤ ∑ k ∈ Finset.Icc (1 : ℕ+) N, gain2 k s := by
    rw [← hU_eq M, hsum_cut N]
    have hsM : Summable fun y : S ↦
        ∑ j ∈ Finset.Icc (1 : ℕ+) M, ∑ z ∈ Finset.Icc (1 : ℕ+) M, f₂ j z y :=
      (((hy1 M).mul_left _).add ((hy2 M).mul_left _)).congr fun y ↦ (hrew_y M y).symm
    have hsN_f : Summable fun y : S ↦ ∑ j ∈ Finset.Icc (1 : ℕ+) N,
        ∑ z ∈ (Finset.Icc (1 : ℕ+) N).filter (fun z : ℕ+ ↦ j + z ≤ N), f₂ j z y :=
      Summable.of_nonneg_of_le (fun y ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun z _ ↦
        hf₂_nn j z y) (fun y ↦ Finset.sum_le_sum fun j _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ ↦
          hf₂_nn j z y)
        ((((hy1 N).mul_left _).add ((hy2 N).mul_left _)).congr fun y ↦ (hrew_y N y).symm)
    refine hsM.tsum_le_tsum (fun y ↦ ?_) hsN_f
    change 2 * (M : ℕ) ≤ (N : ℕ) at hMN
    have hMN' : M ≤ N := by change (M : ℕ) ≤ (N : ℕ); omega
    refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMN') fun j _ _ ↦
        Finset.sum_nonneg fun z _ ↦ hf₂_nn j z y)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ ↦ hf₂_nn j z y
    intro z hz
    rw [Finset.mem_Icc] at hz hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hz.1, hz.2.trans hMN'⟩, ?_⟩
    change (j : ℕ) + (z : ℕ) ≤ (N : ℕ)
    have h1 : (j : ℕ) ≤ (M : ℕ) := hj.2
    have h2 : (z : ℕ) ≤ (M : ℕ) := hz.2
    omega
  have hgain_summable : Summable (fun k : ℕ+ ↦ gain2 k s) :=
    summable_pnat_of_sum_Icc_le (C := L s)
      (fun k ↦ mul_nonneg (by positivity) (by
        rw [spatialCoagGain_def]
        exact tsum_nonneg fun y ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
            (hsol.1 s hs' j x)) (hsol.1 s hs' (k - j) y)))
      fun N ↦ (hcut_le_U N).trans (hU_le N)
  refine ⟨hgain_summable, ?_, fun M ↦ hU_le_cut M (2 * M) le_rfl⟩
  have htsum_le : ∑' k : ℕ+, gain2 k s ≤ L s :=
    le_of_tendsto (tendsto_sum_Icc_pnat_tsum hgain_summable)
      (Eventually.of_forall fun N ↦ (hcut_le_U N).trans (hU_le N))
  have hU_tendsto : Tendsto U atTop (𝓝 (L s)) := by
    have h3_lim := tendsto_sum_Icc_pnat_tsum hm3_x
    rw [← localMoment_def] at h3_lim
    have h2_lim := tendsto_sum_Icc_pnat_tsum (hm2_s x)
    rw [← localMoment_def] at h2_lim
    have hy1_lim : Tendsto (fun M : ℕ+ ↦ ∑' y : S,
        G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y) atTop (𝓝 p) := by
      refine tendsto_tsum_of_dominated_convergence (hIC_sum.mul_left B) (fun y ↦ ?_) ?_
      · have hlim_y : Tendsto (fun M : ℕ+ ↦
            ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y) atTop
            (𝓝 (localMoment lam 1 y 0)) := by
          rw [← localMoment_one_eq_init hsol hG hIC1 hA1 hs' y, localMoment_def]
          simpa only [pow_one] using tendsto_sum_Icc_pnat_tsum (hm1_s y)
        exact tendsto_const_nhds.mul hlim_y
      · filter_upwards with M y
        have hnn : 0 ≤ G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y :=
          mul_nonneg (hG.nonneg x y)
            (Finset.sum_nonneg fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z y))
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_mul (hG.le x y) (hy1_le M y)
          (Finset.sum_nonneg fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z y)) hB0
    have hy2_lim : Tendsto (fun M : ℕ+ ↦ ∑' y : S,
        G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y) atTop
        (𝓝 (∑' y : S, G x y * localMoment lam 2 y s)) := by
      refine tendsto_tsum_of_dominated_convergence (hM2_sum.mul_left B) (fun y ↦ ?_) ?_
      · have hlim_y := tendsto_sum_Icc_pnat_tsum (hm2_s y)
        rw [← localMoment_def] at hlim_y
        exact tendsto_const_nhds.mul hlim_y
      · filter_upwards with M y
        have hnn : 0 ≤ G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y :=
          mul_nonneg (hG.nonneg x y)
            (Finset.sum_nonneg fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z y))
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_mul (hG.le x y) (hy2_le M y)
          (Finset.sum_nonneg fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z y)) hB0
    exact (h3_lim.mul hy1_lim).add (h2_lim.mul hy2_lim)
  have hle_tsum : L s ≤ ∑' k : ℕ+, gain2 k s :=
    le_of_tendsto hU_tendsto (Eventually.of_forall fun M ↦
      ge_of_tendsto (tendsto_sum_Icc_pnat_tsum hgain_summable)
        (eventually_atTop.2 ⟨2 * M, fun N hN ↦ hU_le_cut M N hN⟩))
  exact le_antisymm htsum_le hle_tsum

private lemma exists_finset_tail_lt_of_summable_nonneg {f : S → ℝ}
    (hf : Summable f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Finset S, ∑' y : {y : S // y ∉ U}, f y < δ := by
  have hev := Filter.tendsto_iff_forall_eventually_mem.1 hf.hasSum
    (Ioo (∑' y, f y - δ) (∑' y, f y + δ)) (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1 hev
  refine ⟨U, ?_⟩
  have hmem := hU U le_rfl
  rw [← hf.sum_add_tsum_subtype_compl U] at hmem
  linarith [hmem.1]

private lemma localMoment_two_gain_finset_tail_lt {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ T : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hA1 : HasUniformFirstMomentControl G lam T₁)
    (hSize : HasSizeSeriesUniformControl G lam T₁)
    (x : S) (hT : T ∈ Ico 0 T₁) (U : Finset S) (δ : ℝ) (hδ : 0 < δ) :
    ∃ M₀ : ℕ+, ∀ M ≥ M₀, ∀ s ∈ Icc 0 T,
      ∑ y ∈ U, G x y * (localMoment lam 2 y s -
        ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y) < δ := by
  classical
  induction U using Finset.induction_on generalizing δ with
  | empty => exact ⟨1, fun _ _ _ _ ↦ by simpa using hδ⟩
  | @insert a U ha ih =>
    obtain ⟨Ma, hMa⟩ := exists_tail_Icc_lt_of_hasSumUniformlyOn (s := Icc 0 T)
      (fun z s hs ↦ mul_nonneg (by positivity) (hsol.1 s ⟨hs.1, hs.2.trans_lt hT.2⟩ z a))
      (hSize.2.2.1 T hT a) ((δ / 2) / max B 1)
      (div_pos (half_pos hδ) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
    obtain ⟨MU, hMU⟩ := ih (δ / 2) (half_pos hδ)
    refine ⟨max Ma MU, fun M hM s hs ↦ ?_⟩
    have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt hT.2⟩
    rw [Finset.sum_insert ha]
    have hdiff_nn : 0 ≤ localMoment lam 2 a s -
        ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z a := by
      rw [localMoment_def, sub_nonneg]
      exact ((localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs' i a)).1
        (hA1.1 s hs' a).2).sum_le_tsum _ fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z a)
    have h1 : G x a * (localMoment lam 2 a s -
        ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z a) < δ / 2 :=
      calc G x a * (localMoment lam 2 a s -
            ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z a)
          ≤ max B 1 * (localMoment lam 2 a s -
              ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z a) :=
            mul_le_mul_of_nonneg_right ((hG.le x a).trans (le_max_left _ _)) hdiff_nn
        _ < max B 1 * ((δ / 2) / max B 1) :=
            mul_lt_mul_of_pos_left (hMa M ((le_max_left _ _).trans hM) s hs)
              (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
        _ = δ / 2 := mul_div_cancel₀ _ (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
    exact (add_lt_add h1 (hMU M ((le_max_right _ _).trans hM) s hs)).trans_eq (by ring)

private lemma localMoment_two_gain_ht2 {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : HasUniformFirstMomentControl G lam T₁)
    (x : S) {s : ℝ} (hs' : s ∈ Ico 0 T₁) (M : ℕ+) (U₁ : Finset S) {K₃ ε : ℝ}
    (hK₃ : 0 < K₃)
    (hU₁ : ∑' y : {y : S // y ∉ U₁}, B * localMoment lam 1 y 0 < ε / 4 / K₃ / 2)
    (hM₂_lt : ∑ y ∈ U₁, G x y * (localMoment lam 2 y s -
        ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y) < ε / 4 / K₃ / 2)
    (hA₃_le : (∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 3 * lam s j x) ≤ K₃) :
    (∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 3 * lam s j x) *
        ((∑' y : S, G x y * localMoment lam 1 y 0) -
          ∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y) <
      ε / 4 := by
  have hT₁ : 0 < T₁ := hs'.1.trans_lt hs'.2
  have hB0 : 0 ≤ B := (hG.nonneg x x).trans (hG.le x x)
  have hIC_sum : Summable fun y : S ↦ localMoment lam 1 y 0 :=
    ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y)).1 hIC1).2
  have hm1_s (y : S) : Summable fun z : ℕ+ ↦ ((z : ℕ) : ℝ) * lam s z y := by
    simpa only [pow_one] using (localMomentENN_lt_top_iff (fun z ↦ hsol.1 s hs' z y)).1
      (hA1.1 s hs' y).1
  have hm2_s (y : S) := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs' i y)).1 (hA1.1 s hs' y).2
  have hp_sum : Summable fun y : S ↦ G x y * localMoment lam 1 y 0 :=
    summable_kernel_mul hG x (fun y ↦ localMoment_nonneg fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y)
      (fun _ ↦ le_rfl) hIC_sum
  have hP1_sum : Summable fun y : S ↦
      G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y :=
    Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (hG.nonneg x y)
        (Finset.sum_nonneg fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z y)))
      (fun y ↦ mul_le_mul (hG.le x y) (by
        rw [← localMoment_one_eq_init hsol hG hIC1 hA1 hs' y, localMoment_def]
        simpa only [pow_one] using (hm1_s y).sum_le_tsum _ fun z _ ↦
          mul_nonneg (by positivity) (hsol.1 s hs' z y))
        (Finset.sum_nonneg fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z y)) hB0)
      (hIC_sum.mul_left B)
  have hdiff_sum := hp_sum.sub hP1_sum
  have hpP : (∑' y : S, G x y * localMoment lam 1 y 0) -
        (∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y) =
      ∑' y : S, (G x y * localMoment lam 1 y 0 -
        G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y) :=
    (hp_sum.tsum_sub hP1_sum).symm
  have hfin_lt : (∑ y ∈ U₁, (G x y * localMoment lam 1 y 0 -
      G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y)) < ε / 4 / K₃ / 2 := by
    have hle_sum : (∑ y ∈ U₁, (G x y * localMoment lam 1 y 0 -
        G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y)) ≤
        ∑ y ∈ U₁, G x y * (localMoment lam 2 y s -
          ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y) := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (hG.nonneg x y)
      rw [← localMoment_one_eq_init hsol hG hIC1 hA1 hs' y, localMoment_def, localMoment_def]
      have h1eq : (∑' z : ℕ+, ((z : ℕ) : ℝ) ^ 1 * lam s z y) -
          ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y =
          ∑' z : ℕ+, (if M < z then ((z : ℕ) : ℝ) * lam s z y else 0) := by
        simpa only [pow_one] using tsum_sub_sum_Icc_eq_tsum_ite (hm1_s y) M
      have h2eq := tsum_sub_sum_Icc_eq_tsum_ite (hm2_s y) M
      simp only [pow_one] at h1eq ⊢
      rw [h1eq, h2eq]
      have hs1 : Summable fun z : ℕ+ ↦ if M < z then ((z : ℕ) : ℝ) * lam s z y else 0 :=
        (hm1_s y).of_nonneg_of_le
          (fun z ↦ by
            split_ifs <;> [exact mul_nonneg (by positivity) (hsol.1 s hs' z y); exact le_rfl])
          (fun z ↦ by
            split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity) (hsol.1 s hs' z y)])
      have hs2 : Summable fun z : ℕ+ ↦ if M < z then ((z : ℕ) : ℝ) ^ 2 * lam s z y else 0 :=
        (hm2_s y).of_nonneg_of_le
          (fun z ↦ by
            split_ifs <;> [exact mul_nonneg (by positivity) (hsol.1 s hs' z y); exact le_rfl])
          (fun z ↦ by
            split_ifs <;> [exact le_rfl; exact mul_nonneg (by positivity) (hsol.1 s hs' z y)])
      refine hs1.tsum_le_tsum (fun z ↦ ?_) hs2
      split_ifs
      · have hz1 : (1 : ℝ) ≤ ((z : ℕ) : ℝ) := Nat.one_le_cast.2 z.pos
        calc ((z : ℕ) : ℝ) * lam s z y
            ≤ ((z : ℕ) : ℝ) * (((z : ℕ) : ℝ) * lam s z y) :=
              le_mul_of_one_le_left (mul_nonneg (by positivity) (hsol.1 s hs' z y)) hz1
          _ = ((z : ℕ) : ℝ) ^ 2 * lam s z y := by ring
      · exact le_rfl
    exact hle_sum.trans_lt hM₂_lt
  have hrem_lt : (∑' y : {y : S // y ∉ U₁}, (G x y * localMoment lam 1 y 0 -
      G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y)) < ε / 4 / K₃ / 2 := by
    have h1 : (∑' y : {y : S // y ∉ U₁}, (G x y * localMoment lam 1 y 0 -
        G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y)) ≤
        ∑' y : {y : S // y ∉ U₁}, B * localMoment lam 1 y 0 := by
      refine (hdiff_sum.subtype _).tsum_le_tsum (fun y ↦ ?_) ((hIC_sum.mul_left B).subtype _)
      have hnn_sub : 0 ≤ G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y :=
        mul_nonneg (hG.nonneg x y)
          (Finset.sum_nonneg fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z y))
      have hleB : G x y * localMoment lam 1 y 0 ≤ B * localMoment lam 1 y 0 :=
        mul_le_mul_of_nonneg_right (hG.le x y)
          (localMoment_nonneg fun i ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y)
      linarith
    exact h1.trans_lt hU₁
  have hp_lt : (∑' y : S, G x y * localMoment lam 1 y 0) -
      (∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y) < ε / 4 / K₃ := by
    rw [hpP, ← hdiff_sum.sum_add_tsum_subtype_compl U₁]
    exact (add_lt_add hfin_lt hrem_lt).trans_eq (by ring)
  have hA3_nn : 0 ≤ ∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 3 * lam s j x :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' j x)
  have hpP_nn : 0 ≤ (∑' y : S, G x y * localMoment lam 1 y 0) -
      ∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y := by
    rw [hpP]
    refine tsum_nonneg fun y ↦ ?_
    rw [← mul_sub, ← localMoment_one_eq_init hsol hG hIC1 hA1 hs' y, localMoment_def]
    refine mul_nonneg (hG.nonneg x y) (sub_nonneg.2 ?_)
    simpa only [pow_one] using (hm1_s y).sum_le_tsum _ fun z _ ↦
      mul_nonneg (by positivity) (hsol.1 s hs' z y)
  calc (∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 3 * lam s j x) *
          ((∑' y : S, G x y * localMoment lam 1 y 0) -
            ∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y)
      ≤ K₃ * ((∑' y : S, G x y * localMoment lam 1 y 0) -
          ∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y) :=
        mul_le_mul_of_nonneg_right hA₃_le hpP_nn
    _ < K₃ * (ε / 4 / K₃) := mul_lt_mul_of_pos_left hp_lt hK₃
    _ = ε / 4 := mul_div_cancel₀ _ hK₃.ne'

private lemma localMoment_two_gain_ht4 {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hA1 : HasUniformFirstMomentControl G lam T₁)
    (hA2 : HasUniformSecondMomentControl G lam T₁)
    (x : S) {s : ℝ} (hs' : s ∈ Ico 0 T₁) (M : ℕ+) (U₂ : Finset S) {K₂x ε : ℝ}
    (hK₂x : 0 < K₂x)
    (hU₂_lt : ∑' y : {y : S // y ∉ U₂}, G x y * localMoment lam 2 y s < ε / 4 / K₂x / 2)
    (hM₄_lt : ∑ y ∈ U₂, G x y * (localMoment lam 2 y s -
        ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y) < ε / 4 / K₂x / 2)
    (hA₂_le : (∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 2 * lam s j x) ≤ K₂x) :
    (∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 2 * lam s j x) *
        ((∑' y : S, G x y * localMoment lam 2 y s) -
          ∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y) <
      ε / 4 := by
  have hB0 : 0 ≤ B := (hG.nonneg x x).trans (hG.le x x)
  have hM2_sum := ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 s hs' i y)).1 (hA2.1 s hs')).2
  have hm2_s (y : S) := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs' i y)).1 (hA1.1 s hs' y).2
  have hGm2 : Summable fun y : S ↦ G x y * localMoment lam 2 y s :=
    summable_kernel_mul hG x (fun y ↦ localMoment_nonneg fun i ↦ hsol.1 s hs' i y)
      (fun _ ↦ le_rfl) hM2_sum
  have hQ2' : Summable fun y : S ↦
      G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y :=
    Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (hG.nonneg x y)
        (Finset.sum_nonneg fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z y)))
      (fun y ↦ mul_le_mul (hG.le x y) (by
        rw [localMoment_def]
        exact (hm2_s y).sum_le_tsum _ fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z y))
        (Finset.sum_nonneg fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z y)) hB0)
      (hM2_sum.mul_left B)
  have hdiff_sum := hGm2.sub hQ2'
  have hqQ : (∑' y : S, G x y * localMoment lam 2 y s) -
        (∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y) =
      ∑' y : S, (G x y * localMoment lam 2 y s -
        G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y) :=
    (hGm2.tsum_sub hQ2').symm
  have hfin_lt : (∑ y ∈ U₂, (G x y * localMoment lam 2 y s -
      G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y)) < ε / 4 / K₂x / 2 := by
    have heq : (∑ y ∈ U₂, (G x y * localMoment lam 2 y s -
        G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y)) =
        ∑ y ∈ U₂, G x y * (localMoment lam 2 y s -
          ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y) :=
      Finset.sum_congr rfl fun y _ ↦ (mul_sub _ _ _).symm
    rw [heq]
    exact hM₄_lt
  have hrem_lt : (∑' y : {y : S // y ∉ U₂}, (G x y * localMoment lam 2 y s -
      G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y)) < ε / 4 / K₂x / 2 := by
    have h1 : (∑' y : {y : S // y ∉ U₂}, (G x y * localMoment lam 2 y s -
        G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y)) ≤
        ∑' y : {y : S // y ∉ U₂}, G x y * localMoment lam 2 y s := by
      refine (hdiff_sum.subtype _).tsum_le_tsum (fun y ↦ ?_) (hGm2.subtype _)
      have hnn_sub : 0 ≤ G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y :=
        mul_nonneg (hG.nonneg x y)
          (Finset.sum_nonneg fun z _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' z y))
      linarith
    exact h1.trans_lt hU₂_lt
  have hq_lt : (∑' y : S, G x y * localMoment lam 2 y s) -
      (∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y) <
        ε / 4 / K₂x := by
    rw [hqQ, ← hdiff_sum.sum_add_tsum_subtype_compl U₂]
    exact (add_lt_add hfin_lt hrem_lt).trans_eq (by ring)
  have hA2_nn : 0 ≤ ∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 2 * lam s j x :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' j x)
  have hqQ_nn : 0 ≤ (∑' y : S, G x y * localMoment lam 2 y s) -
      ∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y := by
    rw [hqQ]
    refine tsum_nonneg fun y ↦ ?_
    rw [← mul_sub, localMoment_def]
    exact mul_nonneg (hG.nonneg x y) (sub_nonneg.2 ((hm2_s y).sum_le_tsum _ fun z _ ↦
      mul_nonneg (by positivity) (hsol.1 s hs' z y)))
  calc (∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 2 * lam s j x) *
          ((∑' y : S, G x y * localMoment lam 2 y s) -
            ∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y)
      ≤ K₂x * ((∑' y : S, G x y * localMoment lam 2 y s) -
          ∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y) :=
        mul_le_mul_of_nonneg_right hA₂_le hqQ_nn
    _ < K₂x * (ε / 4 / K₂x) := mul_lt_mul_of_pos_left hq_lt hK₂x
    _ = ε / 4 := mul_div_cancel₀ _ hK₂x.ne'

private lemma localMoment_two_gain_hasSumUniformlyOn {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ T : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : HasUniformFirstMomentControl G lam T₁)
    (hA2 : HasUniformSecondMomentControl G lam T₁)
    (hSize : HasSizeSeriesUniformControl G lam T₁)
    (x : S) (hT : T ∈ Ico 0 T₁) :
    HasSumUniformlyOn (fun (k : ℕ+) s ↦ ((k : ℕ) : ℝ) ^ 2 * spatialCoagGain G lam s k x)
      (fun s ↦ localMoment lam 3 x s * (∑' y : S, G x y * localMoment lam 1 y 0) +
        localMoment lam 2 x s * ∑' y : S, G x y * localMoment lam 2 y s) (Icc 0 T) := by
  have hT₁ : 0 < T₁ := hT.1.trans_lt hT.2
  have hB0 : 0 ≤ B := (hG.nonneg x x).trans (hG.le x x)
  have hIC_sum : Summable fun y : S ↦ localMoment lam 1 y 0 :=
    ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 0 ⟨le_rfl, hT₁⟩ i y)).1 hIC1).2
  let p : ℝ := ∑' y : S, G x y * localMoment lam 1 y 0
  let gain2 (k : ℕ+) (s : ℝ) : ℝ := ((k : ℕ) : ℝ) ^ 2 * spatialCoagGain G lam s k x
  let L (s : ℝ) : ℝ := localMoment lam 3 x s * p +
    localMoment lam 2 x s * ∑' y : S, G x y * localMoment lam 2 y s
  have hgain_sum_and_eq (s : ℝ) (hs : s ∈ Icc 0 T) :=
    localMoment_two_gain_hasSum_and_lowerBound hsol hG hIC1 hA1 hA2 hSize x hT hs
  have hL_eq : ∀ s ∈ Icc 0 T, L s = ∑' k : ℕ+, gain2 k s :=
    fun s hs ↦ (hgain_sum_and_eq s hs).2.1.symm
  refine (hasSumUniformlyOn_nonneg_of_tail_Icc_lt (f := gain2) (s := Icc 0 T)
    (fun k s hs ↦ mul_nonneg (by positivity) (by
      have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt hT.2⟩
      rw [spatialCoagGain_def]
      exact tsum_nonneg fun y ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hG.nonneg x y))
          (hsol.1 s hs' j x)) (hsol.1 s hs' (k - j) y)))
    (fun s hs ↦ (hgain_sum_and_eq s hs).1) fun ε hε ↦ ?_).congr_right fun s hs ↦
      (hL_eq s hs).symm
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨C₃, hC₃⟩ := hSize.2.1 T hT x
  obtain ⟨C₂x, hC₂x⟩ := hA1.2.1 x T hT
  obtain ⟨C₂, hC₂⟩ := hA2.2.1 T hT
  let K₃ := max C₃ 1
  let K₂x := max C₂x 1
  let Kp := max p 1
  let KBC := max (B * max C₂ 1) 1
  have hK₃ : 0 < K₃ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK₂x : 0 < K₂x := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKp : 0 < Kp := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKBC : 0 < KBC := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨M₁, hM₁⟩ := exists_tail_Icc_lt_of_hasSumUniformlyOn (s := Icc 0 T)
    (fun j s hs ↦ mul_nonneg (by positivity) (hsol.1 s ⟨hs.1, hs.2.trans_lt hT.2⟩ j x))
    (hSize.2.2.2.1 T hT x) (ε / 4 / Kp) (div_pos hε4 hKp)
  obtain ⟨M₃, hM₃⟩ := exists_tail_Icc_lt_of_hasSumUniformlyOn (s := Icc 0 T)
    (fun j s hs ↦ mul_nonneg (by positivity) (hsol.1 s ⟨hs.1, hs.2.trans_lt hT.2⟩ j x))
    (hSize.2.2.1 T hT x) (ε / 4 / KBC) (div_pos hε4 hKBC)
  obtain ⟨U₁, hU₁⟩ := exists_finset_tail_lt_of_summable_nonneg (hIC_sum.mul_left B)
    (δ := ε / 4 / K₃ / 2) (by positivity)
  obtain ⟨M₂, hM₂⟩ := localMoment_two_gain_finset_tail_lt hsol hG hA1 hSize x hT U₁
    (ε / 4 / K₃ / 2) (by positivity)
  obtain ⟨U₂, hU₂⟩ := exists_finset_tail_lt_of_hasSumUniformlyOn (s := Icc 0 T)
    (fun y s hs ↦ mul_nonneg (hG.nonneg x y)
      (localMoment_nonneg fun i ↦ hsol.1 s ⟨hs.1, hs.2.trans_lt hT.2⟩ i y))
    (hSize.2.2.2.2.1 T hT x) (ε / 4 / K₂x / 2) (by positivity)
  obtain ⟨M₄, hM₄⟩ := localMoment_two_gain_finset_tail_lt hsol hG hA1 hSize x hT U₂
    (ε / 4 / K₂x / 2) (by positivity)
  let M : ℕ+ := max (max M₁ M₂) (max M₃ M₄)
  refine ⟨2 * M, fun s hs ↦ ?_⟩
  have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt hT.2⟩
  have hM₁' : M₁ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM₂' : M₂ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM₃' : M₃ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₄' : M₄ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hg_s := hgain_sum_and_eq s hs
  rw [← tsum_sub_sum_Icc_eq_tsum_ite hg_s.1 (2 * M), hg_s.2.1]
  have hcut_2M := hg_s.2.2 M
  let A₃ := ∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 3 * lam s j x
  let P₁ := ∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) * lam s z y
  let A₂ := ∑ j ∈ Finset.Icc (1 : ℕ+) M, ((j : ℕ) : ℝ) ^ 2 * lam s j x
  let Q₂ := ∑' y : S, G x y * localMoment lam 2 y s
  let Q₂' := ∑' y : S, G x y * ∑ z ∈ Finset.Icc (1 : ℕ+) M, ((z : ℕ) : ℝ) ^ 2 * lam s z y
  have hM2_sum := ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 s hs' i y)).1 (hA2.1 s hs')).2
  have hm2_s (y : S) := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs' i y)).1 (hA1.1 s hs' y).2
  have hm3_x := (localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs' i x)).1 (hSize.1 s hs' x)
  have hA₃_le : A₃ ≤ K₃ := by
    have h1 : A₃ ≤ localMoment lam 3 x s := by
      rw [localMoment_def]
      exact hm3_x.sum_le_tsum _ fun j _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' j x)
    exact (h1.trans (hC₃ ⟨s, hs, rfl⟩)).trans (le_max_left _ _)
  have hA₂_le : A₂ ≤ K₂x := by
    have h1 : A₂ ≤ localMoment lam 2 x s := by
      rw [localMoment_def]
      exact (hm2_s x).sum_le_tsum _ fun j _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' j x)
    exact (h1.trans (hC₂x ⟨s, hs, rfl⟩)).trans (le_max_left _ _)
  have hQ₂_le : Q₂ ≤ KBC := by
    have hGm2 := summable_kernel_mul hG x (fun y ↦ localMoment_nonneg fun i ↦ hsol.1 s hs' i y)
      (fun _ ↦ le_rfl) hM2_sum
    have hq : Q₂ ≤ B * globalMoment lam 2 s := by
      have h := hGm2.tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_right (hG.le x y)
        (localMoment_nonneg fun i ↦ hsol.1 s hs' i y)) (hM2_sum.mul_left B)
      rwa [hM2_sum.tsum_mul_left B, ← globalMoment_def] at h
    exact (hq.trans (mul_le_mul_of_nonneg_left ((hC₂ ⟨s, hs, rfl⟩).trans
      (le_max_left _ _)) hB0)).trans (le_max_left _ _)
  have ht1 : (localMoment lam 3 x s - A₃) * p < ε / 4 := by
    have hnn : 0 ≤ localMoment lam 3 x s - A₃ := by
      rw [localMoment_def, sub_nonneg]
      exact hm3_x.sum_le_tsum _ fun j _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' j x)
    calc (localMoment lam 3 x s - A₃) * p
        ≤ (localMoment lam 3 x s - A₃) * Kp := mul_le_mul_of_nonneg_left (le_max_left _ _) hnn
      _ < (ε / 4 / Kp) * Kp := mul_lt_mul_of_pos_right (hM₁ M hM₁' s hs) hKp
      _ = ε / 4 := div_mul_cancel₀ _ hKp.ne'
  have ht2 : A₃ * (p - P₁) < ε / 4 :=
    localMoment_two_gain_ht2 hsol hG hIC1 hA1 x hs' M U₁ hK₃ hU₁ (hM₂ M hM₂' s hs) hA₃_le
  have ht3 : (localMoment lam 2 x s - A₂) * Q₂ < ε / 4 := by
    have hnn : 0 ≤ localMoment lam 2 x s - A₂ := by
      rw [localMoment_def, sub_nonneg]
      exact (hm2_s x).sum_le_tsum _ fun j _ ↦ mul_nonneg (by positivity) (hsol.1 s hs' j x)
    calc (localMoment lam 2 x s - A₂) * Q₂
        ≤ (localMoment lam 2 x s - A₂) * KBC := mul_le_mul_of_nonneg_left hQ₂_le hnn
      _ < (ε / 4 / KBC) * KBC := mul_lt_mul_of_pos_right (hM₃ M hM₃' s hs) hKBC
      _ = ε / 4 := div_mul_cancel₀ _ hKBC.ne'
  have ht4 : A₂ * (Q₂ - Q₂') < ε / 4 :=
    localMoment_two_gain_ht4 hsol hG hA1 hA2 x hs' M U₂ hK₂x (hU₂ s hs) (hM₄ M hM₄' s hs) hA₂_le
  have hsplit : L s - (A₃ * P₁ + A₂ * Q₂') =
      (localMoment lam 3 x s - A₃) * p + A₃ * (p - P₁) +
        (localMoment lam 2 x s - A₂) * Q₂ + A₂ * (Q₂ - Q₂') := by
    dsimp [L]
    ring
  calc L s - ∑ k ∈ Finset.Icc (1 : ℕ+) (2 * M), gain2 k s
      ≤ L s - (A₃ * P₁ + A₂ * Q₂') := sub_le_sub_left hcut_2M (L s)
    _ = (localMoment lam 3 x s - A₃) * p + A₃ * (p - P₁) +
          (localMoment lam 2 x s - A₂) * Q₂ + A₂ * (Q₂ - Q₂') := hsplit
    _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 :=
        add_lt_add (add_lt_add (add_lt_add ht1 ht2) ht3) ht4
    _ = ε := by ring

/-- **Local second-moment ODE** (`thm:coag-second-moment-odes`, local part): under (A1), (A2),
$M_1(0) < \infty$, and uniform size/spatial series control,
$\frac{d}{dt} m_2(x, t) = m_2(x, t) \sum_{y \in S} G(x, y)\, m_2(y, t)$ on $[0, T_1)$. -/
theorem hasDerivWithinAt_localMoment_two {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : HasUniformFirstMomentControl G lam T₁)
    (hA2 : HasUniformSecondMomentControl G lam T₁)
    (hSize : HasSizeSeriesUniformControl G lam T₁)
    (x : S) {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    HasDerivWithinAt (fun s ↦ localMoment lam 2 x s)
      (localMoment lam 2 x t * ∑' y : S, G x y * localMoment lam 2 y t) (Ico 0 T₁) t := by
  let p : ℝ := ∑' y : S, G x y * localMoment lam 1 y 0
  have hloss_eq (k : ℕ+) {s : ℝ} (hs : s ∈ Ico 0 T₁) :
      ((k : ℕ) : ℝ) ^ 2 * spatialCoagLoss G lam s k x = ((k : ℕ) : ℝ) ^ 3 * lam s k x * p := by
    have hsum_y : (∑' y : S, ∑' j : ℕ+, ((j : ℕ) : ℝ) * G x y * lam s j y) = p := by
      refine tsum_congr fun y ↦ ?_
      have hm1_sum := (localMomentENN_lt_top_iff (fun j ↦ hsol.1 s hs j y)).1 (hA1.1 s hs y).1
      have hm1_sum' : Summable fun j : ℕ+ ↦ ((j : ℕ) : ℝ) * lam s j y := by
        simpa only [pow_one] using hm1_sum
      rw [← localMoment_one_eq_init hsol hG hIC1 hA1 hs y, localMoment_def]
      simp_rw [pow_one, ← hm1_sum'.tsum_mul_left (G x y)]
      exact tsum_congr fun j ↦ by ring
    rw [spatialCoagLoss_def, hsum_y]
    ring
  have hunif (T : ℝ) (hT : T ∈ Ico 0 T₁) :
      HasSumUniformlyOn (fun (k : ℕ+) s ↦ ((k : ℕ) : ℝ) ^ 2 * spatialCoagRHS G lam s k x)
        (fun s ↦ localMoment lam 2 x s * ∑' y : S, G x y * localMoment lam 2 y s) (Icc 0 T) := by
    have hgain := localMoment_two_gain_hasSumUniformlyOn hsol hG hIC1 hA1 hA2 hSize x hT
    have hloss :
        HasSumUniformlyOn (fun (k : ℕ+) s ↦ ((k : ℕ) : ℝ) ^ 2 * spatialCoagLoss G lam s k x)
          (fun s ↦ localMoment lam 3 x s * p) (Icc 0 T) := by
      refine (hasSumUniformlyOn_mul_const (hSize.2.2.2.1 T hT x) p).congr ?_
      filter_upwards with F s hs
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact (hloss_eq k ⟨hs.1, hs.2.trans_lt hT.2⟩).symm
    refine ((hasSumUniformlyOn_sub hgain hloss).congr ?_).congr_right ?_
    · filter_upwards with F s _
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [spatialCoagRHS_def, mul_sub]
    · intro s _
      ring
  refine hasDerivWithinAt_Ico_of_hasSumUniformlyOn
    (f := fun (k : ℕ+) s ↦ ((k : ℕ) : ℝ) ^ 2 * lam s k x)
    ht hunif (fun k s hs ↦ ?_) fun s hs ↦ ?_
  · exact (hsol.2.2.2.2 s hs k x).const_mul _
  · exact ((localMomentENN_lt_top_iff (fun i ↦ hsol.1 s hs i x)).1 (hA1.1 s hs x).2).hasSum

/-- Continuity of the local second moment $s \mapsto m_2(x, s)$ on $[0, T_1)$. -/
theorem continuousOn_localMoment_two {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : HasUniformFirstMomentControl G lam T₁)
    (hA2 : HasUniformSecondMomentControl G lam T₁)
    (hSize : HasSizeSeriesUniformControl G lam T₁) (x : S) :
    ContinuousOn (fun s ↦ localMoment lam 2 x s) (Ico 0 T₁) := fun _ ht ↦
  (hasDerivWithinAt_localMoment_two hsol hG hIC1 hA1 hA2 hSize x ht).continuousWithinAt

/-- **Global second-moment ODE** (`thm:coag-second-moment-odes`, global part): under (A1),
(A2), $M_1(0) < \infty$, and uniform size/spatial series control,
$\frac{d}{dt} M_2(t) = \sum_{x \in S} \sum_{y \in S} G(x, y)\, m_2(x, t)\, m_2(y, t)$
on $[0, T_1)$. -/
theorem hasDerivWithinAt_globalMoment_two {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : HasUniformFirstMomentControl G lam T₁)
    (hA2 : HasUniformSecondMomentControl G lam T₁)
    (hSize : HasSizeSeriesUniformControl G lam T₁)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    HasDerivWithinAt (globalMoment lam 2)
      (∑' x : S, ∑' y : S, G x y * localMoment lam 2 x t * localMoment lam 2 y t)
      (Ico 0 T₁) t := by
  by_cases hS : IsEmpty S
  · have hzero : globalMoment lam 2 = fun _ ↦ 0 := by
      ext s
      simp [globalMoment_def]
    rw [hzero, tsum_empty]
    exact hasDerivWithinAt_const t (Ico 0 T₁) 0
  · rw [not_isEmpty_iff] at hS
    have hB0 : 0 ≤ B := hG.nonneg_bound
    have heq_f' (x : S) {s : ℝ} (hs : s ∈ Ico 0 T₁) :
        localMoment lam 2 x s * (∑' y : S, G x y * localMoment lam 2 y s) =
          ∑' y : S, G x y * localMoment lam 2 x s * localMoment lam 2 y s := by
      have hM2_sum := ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 s hs i y)).1 (hA2.1 s hs)).2
      have hGm2 := summable_kernel_mul hG x (fun y ↦ localMoment_nonneg fun i ↦ hsol.1 s hs i y)
        (fun _ ↦ le_rfl) hM2_sum
      rw [← hGm2.tsum_mul_left (localMoment lam 2 x s)]
      exact tsum_congr fun y ↦ by ring
    have hunif (T : ℝ) (hT : T ∈ Ico 0 T₁) :
        HasSumUniformlyOn
          (fun x s ↦ ∑' y : S, G x y * localMoment lam 2 x s * localMoment lam 2 y s)
          (fun s ↦ ∑' x : S, ∑' y : S, G x y * localMoment lam 2 x s * localMoment lam 2 y s)
          (Icc 0 T) := by
      obtain ⟨C₂, hC₂⟩ := hA2.2.1 T hT
      have hC20 : 0 ≤ C₂ :=
        (globalMoment_nonneg fun i y ↦ hsol.1 0 ⟨le_rfl, hT.1.trans_lt hT.2⟩ i y).trans
          (hC₂ ⟨0, ⟨le_rfl, hT.1⟩, rfl⟩)
      refine hasSumUniformlyOn_of_nonneg_le (C := B * C₂) (mul_nonneg hB0 hC20)
        (fun x s hs ↦ tsum_nonneg fun y ↦ mul_nonneg (mul_nonneg (hG.nonneg x y)
          (localMoment_nonneg fun i ↦ hsol.1 s ⟨hs.1, hs.2.trans_lt hT.2⟩ i x))
          (localMoment_nonneg fun i ↦ hsol.1 s ⟨hs.1, hs.2.trans_lt hT.2⟩ i y))
        (fun x s hs ↦ ?_) (hSize.2.2.2.2.2 T hT)
      have hs' : s ∈ Ico 0 T₁ := ⟨hs.1, hs.2.trans_lt hT.2⟩
      have hM2_sum := ((globalMomentENN_lt_top_iff (fun i y ↦ hsol.1 s hs' i y)).1
        (hA2.1 s hs')).2
      have hsum_y : Summable fun y : S ↦ G x y * localMoment lam 2 x s * localMoment lam 2 y s :=
        Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (mul_nonneg (hG.nonneg x y)
          (localMoment_nonneg fun i ↦ hsol.1 s hs' i x))
          (localMoment_nonneg fun i ↦ hsol.1 s hs' i y))
          (fun y ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hG.le x y)
            (localMoment_nonneg fun i ↦ hsol.1 s hs' i x))
            (localMoment_nonneg fun i ↦ hsol.1 s hs' i y))
          (hM2_sum.mul_left (B * localMoment lam 2 x s))
      have h1 := hsum_y.tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hG.le x y) (localMoment_nonneg fun i ↦ hsol.1 s hs' i x))
        (localMoment_nonneg fun i ↦ hsol.1 s hs' i y))
        (hM2_sum.mul_left (B * localMoment lam 2 x s))
      rw [hM2_sum.tsum_mul_left (B * localMoment lam 2 x s), ← globalMoment_def] at h1
      calc (∑' y : S, G x y * localMoment lam 2 x s * localMoment lam 2 y s)
          ≤ B * localMoment lam 2 x s * globalMoment lam 2 s := h1
        _ ≤ B * localMoment lam 2 x s * C₂ := by
            gcongr
            · exact mul_nonneg hB0 (localMoment_nonneg fun i ↦ hsol.1 s hs' i x)
            · exact hC₂ ⟨s, hs, rfl⟩
        _ = B * C₂ * localMoment lam 2 x s := by ring
    refine hasDerivWithinAt_Ico_of_hasSumUniformlyOn (f := fun x s ↦ localMoment lam 2 x s)
      ht hunif (fun x s hs ↦ ?_) fun s hs ↦ ?_
    · rw [← heq_f' x hs]
      exact hasDerivWithinAt_localMoment_two hsol hG hIC1 hA1 hA2 hSize x hs
    · rw [globalMoment_def]
      exact ((globalMomentENN_lt_top_iff (fun i x ↦ hsol.1 s hs i x)).1 (hA2.1 s hs)).2.hasSum

/-- Continuity of the global second moment $M_2$ on $[0, T_1)$. -/
theorem continuousOn_globalMoment_two {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : HasUniformFirstMomentControl G lam T₁)
    (hA2 : HasUniformSecondMomentControl G lam T₁)
    (hSize : HasSizeSeriesUniformControl G lam T₁) :
    ContinuousOn (globalMoment lam 2) (Ico 0 T₁) := fun _ ht ↦
  (hasDerivWithinAt_globalMoment_two hsol hG hIC1 hA1 hA2 hSize ht).continuousWithinAt

/-- Monotonicity of the global second moment $M_2$ on $[0, T_1)$. -/
theorem monotoneOn_globalMoment_two {G : S → S → ℝ} {B : ℝ}
    {lam : ℝ → ℕ+ → S → ℝ} {T₁ : ℝ}
    (hsol : IsSpatialCoagSol G lam T₁) (hG : IsBoundedNonnegKernel G B)
    (hIC1 : globalMomentENN lam 1 0 < ⊤)
    (hA1 : HasUniformFirstMomentControl G lam T₁)
    (hA2 : HasUniformSecondMomentControl G lam T₁)
    (hSize : HasSizeSeriesUniformControl G lam T₁) :
    MonotoneOn (globalMoment lam 2) (Ico 0 T₁) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ico 0 T₁)
    (continuousOn_globalMoment_two hsol hG hIC1 hA1 hA2 hSize) ?_ ?_
  · intro t ht
    rw [interior_Ico] at ht
    have hd := (hasDerivWithinAt_globalMoment_two hsol hG hIC1 hA1 hA2 hSize
      (Ioo_subset_Ico_self ht)).mono Ioo_subset_Ico_self
    rw [← interior_Ico] at hd
    exact hd.differentiableWithinAt
  · intro t ht
    rw [interior_Ico] at ht
    have ht' : t ∈ Ico 0 T₁ := Ioo_subset_Ico_self ht
    have hd := ((hasDerivWithinAt_globalMoment_two hsol hG hIC1 hA1 hA2 hSize
      ht').mono Ioo_subset_Ico_self).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
    rw [hd.deriv]
    exact tsum_nonneg fun x ↦ tsum_nonneg fun y ↦
      mul_nonneg (mul_nonneg (hG.nonneg x y) (localMoment_nonneg fun i ↦ hsol.1 t ht' i x))
        (localMoment_nonneg fun i ↦ hsol.1 t ht' i y)

end SecondMoment

end Coagulation
