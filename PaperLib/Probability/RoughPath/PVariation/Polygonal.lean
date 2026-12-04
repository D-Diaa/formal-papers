module

public import PaperLib.Probability.RoughPath.PVariation.Control
public import PaperLib.Analysis.BoundedVariation.Polygonal.Contraction

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Polygonal Approximation in $p$-Variation and Variation Interpolation

This module establishes $p$-variation interpolation between exponents $1$, $p / 2$, and $p$ for
$p \ge 2$ (`RoughPath.pVariationSeminorm_half_le`) and proves the quantitative polygonal
approximation theorem on subintervals $[s, t] \subseteq [0, T]$
(`RoughPath.exists_polygonalApprox`), constructing a continuous piecewise affine path with $N$
pieces on $[s, t]$ that satisfies uniform, $1$-variation, $p$-variation, and $(p / 2)$-variation
bounds.

## Main declarations

- `RoughPath.pVariationSeminorm_half_le`: variation interpolation
  $\|Z\|_{(p/2)\text{-var};[s, t]} \le \|Z\|_{1\text{-var};[s, t]}^{1/(p-1)}
  \|Z\|_{p\text{-var};[s, t]}^{(p-2)/(p-1)}$ for $p \ge 2$.
- `RoughPath.exists_polygonalApprox`: quantitative polygonal approximation on
  $[s, t] \subseteq [0, T]$ with $N \ge 1$ pieces satisfying uniform, $1$-variation, $p$-variation,
  and $(p / 2)$-variation estimates.
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace RoughPath

/-! ### Variation interpolation and polygonal approximation -/

section PolygonalApproximation

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Variation interpolation between exponents $1$, $p/2$, and $p$ ($p \ge 2$).**
For any path $Z : \mathbb{R} \to E$ of finite $1$-variation and $p$-variation on $[s, t]$,
$\|Z\|_{(p/2)\text{-var};[s, t]} \le \|Z\|_{1\text{-var};[s, t]}^{1/(p-1)}
\|Z\|_{p\text{-var};[s, t]}^{(p-2)/(p-1)}$. -/
theorem pVariationSeminorm_half_le {p : ℝ} (hp : 2 ≤ p) {Z : ℝ → E} {s t : ℝ}
    (hZ1 : HasFinitePVariationOn 1 Z (Icc s t)) (hZp : HasFinitePVariationOn p Z (Icc s t)) :
    HasFinitePVariationOn (p / 2) Z (Icc s t) ∧
      pVariationSeminorm (p / 2) Z (Icc s t) ≤
        pVariationSeminorm 1 Z (Icc s t) ^ (1 / (p - 1)) *
          pVariationSeminorm p Z (Icc s t) ^ ((p - 2) / (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hp2_pos : 0 < p / 2 := half_pos hp0
  rcases eq_or_lt_of_le hp with rfl | hp2
  · refine ⟨by simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using hZ1, ?_⟩
    norm_num
  have hp1_pos : 0 < p - 1 := by linarith
  have hp2_gt : 0 < p - 2 := by linarith
  let C : ℝ := pVariationSeminorm 1 Z (Icc s t) ^ (1 / (p - 1)) *
    pVariationSeminorm p Z (Icc s t) ^ ((p - 2) / (p - 1))
  have hC0 : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (pVariationSeminorm_nonneg _ _ _) _)
    (Real.rpow_nonneg (pVariationSeminorm_nonneg _ _ _) _)
  let r₁ : ℝ := 2 * (p - 1) / p
  let r₂ : ℝ := 2 * (p - 1) / (p - 2)
  have hr₁_gt : 1 < r₁ := by
    rw [one_lt_div hp0]
    linarith
  have hconj : r₁.HolderConjugate r₂ := by
    refine Real.holderConjugate_iff.mpr ⟨hr₁_gt, ?_⟩
    have hp_ne : p ≠ 0 := hp0.ne'
    have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
    have hp2_ne : p - 2 ≠ 0 := hp2_gt.ne'
    dsimp only [r₁, r₂]
    field_simp
    ring
  have hchain : ∀ (n : ℕ) (u : ℕ → ℝ), MonotoneOn u (Iic n) → (∀ i ≤ n, u i ∈ Icc s t) →
      ∑ i ∈ Finset.range n, dist (Z (u (i + 1))) (Z (u i)) ^ (p / 2) ≤ C ^ (p / 2) := by
    intro n u hu hus
    let f : ℕ → ℝ := fun i ↦ dist (Z (u (i + 1))) (Z (u i)) ^ (p / (2 * (p - 1)))
    let g : ℕ → ℝ := fun i ↦ dist (Z (u (i + 1))) (Z (u i)) ^ (p * (p - 2) / (2 * (p - 1)))
    have hfg_eq : ∀ i ∈ Finset.range n,
        dist (Z (u (i + 1))) (Z (u i)) ^ (p / 2) = f i * g i := fun i _ ↦ by
      dsimp only [f, g]
      rw [← Real.rpow_add' dist_nonneg (by positivity)]
      congr 1
      have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
      field_simp
      ring
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.range n)
      (f := f) (g := g) hconj
      (fun i _ ↦ Real.rpow_nonneg dist_nonneg _) (fun i _ ↦ Real.rpow_nonneg dist_nonneg _)
    have hf_pow : ∀ i ∈ Finset.range n, f i ^ r₁ = dist (Z (u (i + 1))) (Z (u i)) ^ (1 : ℝ) :=
      fun i _ ↦ by
        dsimp only [f, r₁]
        rw [← Real.rpow_mul dist_nonneg]
        congr 1
        have hp_ne : p ≠ 0 := hp0.ne'
        have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
        field_simp
    have hg_pow : ∀ i ∈ Finset.range n, g i ^ r₂ = dist (Z (u (i + 1))) (Z (u i)) ^ p :=
      fun i _ ↦ by
        dsimp only [g, r₂]
        rw [← Real.rpow_mul dist_nonneg]
        congr 1
        have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
        have hp2_ne : p - 2 ≠ 0 := hp2_gt.ne'
        field_simp
    have hsum1 : (∑ i ∈ Finset.range n, f i ^ r₁) ^ (1 / r₁) ≤
        pVariationSeminorm 1 Z (Icc s t) ^ (p / (2 * (p - 1))) := by
      have h1 := hZ1.sum_dist_rpow_le zero_lt_one hu hus
      rw [Real.rpow_one] at h1
      have hr1_eq : 1 / r₁ = p / (2 * (p - 1)) := by dsimp [r₁]; field_simp
      rw [hr1_eq]
      calc (∑ i ∈ Finset.range n, f i ^ r₁) ^ (p / (2 * (p - 1)))
          = (∑ i ∈ Finset.range n, dist (Z (u (i + 1))) (Z (u i)) ^ (1 : ℝ)) ^
              (p / (2 * (p - 1))) := by
            congr 1; exact Finset.sum_congr rfl hf_pow
        _ ≤ pVariationSeminorm 1 Z (Icc s t) ^ (p / (2 * (p - 1))) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _) h1
              (by positivity)
    have hsump : (∑ i ∈ Finset.range n, g i ^ r₂) ^ (1 / r₂) ≤
        pVariationSeminorm p Z (Icc s t) ^ (p * (p - 2) / (2 * (p - 1))) := by
      have hp_le := hZp.sum_dist_rpow_le hp0 hu hus
      have hr2_eq : 1 / r₂ = (p - 2) / (2 * (p - 1)) := by dsimp [r₂]; field_simp
      rw [hr2_eq]
      calc (∑ i ∈ Finset.range n, g i ^ r₂) ^ ((p - 2) / (2 * (p - 1)))
          = (∑ i ∈ Finset.range n, dist (Z (u (i + 1))) (Z (u i)) ^ p) ^
              ((p - 2) / (2 * (p - 1))) := by
            congr 1; exact Finset.sum_congr rfl hg_pow
        _ ≤ (pVariationSeminorm p Z (Icc s t) ^ p) ^ ((p - 2) / (2 * (p - 1))) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _) hp_le
              (by positivity)
        _ = pVariationSeminorm p Z (Icc s t) ^ (p * (p - 2) / (2 * (p - 1))) := by
            rw [← Real.rpow_mul (pVariationSeminorm_nonneg p Z (Icc s t)), mul_div_assoc']
    have hC_eq : C ^ (p / 2) =
        pVariationSeminorm 1 Z (Icc s t) ^ (p / (2 * (p - 1))) *
          pVariationSeminorm p Z (Icc s t) ^ (p * (p - 2) / (2 * (p - 1))) := by
      dsimp only [C]
      rw [Real.mul_rpow (Real.rpow_nonneg (pVariationSeminorm_nonneg _ _ _) _)
          (Real.rpow_nonneg (pVariationSeminorm_nonneg _ _ _) _),
        ← Real.rpow_mul (pVariationSeminorm_nonneg _ _ _),
        ← Real.rpow_mul (pVariationSeminorm_nonneg _ _ _)]
      have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
      congr 2 <;> field_simp
    calc ∑ i ∈ Finset.range n, dist (Z (u (i + 1))) (Z (u i)) ^ (p / 2)
        = ∑ i ∈ Finset.range n, f i * g i := Finset.sum_congr rfl hfg_eq
      _ ≤ (∑ i ∈ Finset.range n, f i ^ r₁) ^ (1 / r₁) *
            (∑ i ∈ Finset.range n, g i ^ r₂) ^ (1 / r₂) := hholder
      _ ≤ pVariationSeminorm 1 Z (Icc s t) ^ (p / (2 * (p - 1))) *
            pVariationSeminorm p Z (Icc s t) ^ (p * (p - 2) / (2 * (p - 1))) :=
          mul_le_mul hsum1 hsump
            (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦
              show 0 ≤ g i ^ r₂ from Real.rpow_nonneg (Real.rpow_nonneg dist_nonneg _) _) _)
            (Real.rpow_nonneg (pVariationSeminorm_nonneg 1 Z (Icc s t)) _)
      _ = C ^ (p / 2) := hC_eq.symm
  exact ⟨hasFinitePVariationOn_of_sum_dist_rpow_le hp2_pos hchain,
    pVariationSeminorm_le_of_sum_dist_rpow_le hp2_pos hC0 hchain⟩

private lemma pVariationSeminorm_Icc_eq_of_right_zero {p : ℝ} (hp : 0 < p) {X : ℝ → E}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hX : HasFinitePVariationOn p X (Icc a c))
    (hzero : pVariationSeminorm p X (Icc b c) = 0) :
    pVariationSeminorm p X (Icc a c) = pVariationSeminorm p X (Icc a b) := by
  refine le_antisymm ?_ (pVariationSeminorm_mono hp (Icc_subset_Icc_right hbc) hX)
  have hdist0 : ∀ x ∈ Icc b c, dist (X x) (X b) = 0 := fun x hx ↦ by
    have hd := (hX.mono (Icc_subset_Icc_left hab)).dist_le_pVariationSeminorm hp
      hx (left_mem_Icc.mpr hbc)
    rw [hzero] at hd
    exact le_antisymm hd dist_nonneg
  rw [pVariationSeminorm_def, pVariationSeminorm_def]
  refine Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono (hasFinitePVariationOn_iff.mp
    (hX.mono (Icc_subset_Icc_right hbc))) ?_) (one_div_nonneg.mpr hp.le)
  refine ePVariationOn_le_iff.mpr fun n u hu hus ↦ ?_
  let v : ℕ → ℝ := fun i ↦ min (u i) b
  have hv_mono : MonotoneOn v (Iic n) := fun i hi j hj hij ↦
    min_le_min_right b (hu hi hj hij)
  have hv_mem : ∀ i ≤ n, v i ∈ Icc a b := fun i hi ↦
    ⟨le_min (hus i hi).1 hab, min_le_right _ _⟩
  have hedist_eq : ∀ i ≤ n, ∀ j ≤ n, edist (X (u i)) (X (u j)) = edist (X (v i)) (X (v j)) := by
    have hpt : ∀ k ≤ n, edist (X (u k)) (X (v k)) = 0 := fun k hk ↦ by
      rcases le_or_gt (u k) b with hle | hgt
      · simp [v, min_eq_left hle]
      · simp only [v, min_eq_right hgt.le, edist_dist]
        rw [hdist0 (u k) ⟨hgt.le, (hus k hk).2⟩, ENNReal.ofReal_zero]
    intro i hi j hj
    refine le_antisymm ?_ ?_
    · calc edist (X (u i)) (X (u j))
          ≤ edist (X (u i)) (X (v i)) + edist (X (v i)) (X (u j)) := edist_triangle _ _ _
        _ ≤ edist (X (u i)) (X (v i)) + (edist (X (v i)) (X (v j)) + edist (X (v j)) (X (u j))) :=
            add_le_add_right (edist_triangle _ _ _) _
        _ = edist (X (v i)) (X (v j)) := by
            rw [hpt i hi, edist_comm (X (v j)), hpt j hj, zero_add, add_zero]
    · calc edist (X (v i)) (X (v j))
          ≤ edist (X (v i)) (X (u i)) + edist (X (u i)) (X (v j)) := edist_triangle _ _ _
        _ ≤ edist (X (v i)) (X (u i)) + (edist (X (u i)) (X (u j)) + edist (X (u j)) (X (v j))) :=
            add_le_add_right (edist_triangle _ _ _) _
        _ = edist (X (u i)) (X (u j)) := by
            rw [edist_comm (X (v i)), hpt i hi, hpt j hj, zero_add, add_zero]
  have hsum_eq : (∑ i ∈ Finset.range n, edist (X (u (i + 1))) (X (u i)) ^ p) =
      ∑ i ∈ Finset.range n, edist (X (v (i + 1))) (X (v i)) ^ p :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi' : i < n := Finset.mem_range.mp hi
      rw [hedist_eq (i + 1) hi' i hi'.le]
  rw [hsum_eq]
  exact ePVariationOn.sum_le_of_monotoneOn_Iic hv_mono hv_mem

private lemma exists_equipartition_pVariationControl {p : ℝ} (hp : 0 < p) {X : ℝ → E}
    {s t : ℝ} (hst : s ≤ t) (hcont : ContinuousOn X (Icc s t))
    (hX : HasFinitePVariationOn p X (Icc s t)) (N : ℕ) (hN : 1 ≤ N) :
    ∃ P : IntervalSubdivision s t, P.n = N ∧
      ∀ i : Fin P.n, pVariationSeminorm p X (Icc (P.pts i.castSucc) (P.pts i.succ)) ^ p ≤
        pVariationSeminorm p X (Icc s t) ^ p / (N : ℝ) := by
  let ω : ℝ × ℝ → ℝ≥0 := pVariationControl p X
  have hω_ctrl : IsControlOn ω (Icc s t) := isControlOn_pVariationControl hp hX
  have hω_cont : ContinuousOn ω (Icc s t ×ˢ Icc s t) := continuousOn_pVariationControl hp hcont hX
  have hω_step : ∀ ⦃u : ℝ⦄, u ∈ Icc s t →
      (ω (u, t) : ℝ) ≤ (ω (s, t) : ℝ) →
      ∃ v ∈ Icc u t, (ω (u, v) : ℝ) ≤ (ω (s, t) : ℝ) / (N : ℝ) ∧
        ((ω (v, t) : ℝ) ≤ (ω (u, t) : ℝ) - (ω (s, t) : ℝ) / (N : ℝ) ∨ v = t) := by
    intro u hu _
    let φ : ℝ → ℝ := fun r ↦ (ω (u, r) : ℝ)
    have hφ_cont : ContinuousOn φ (Icc u t) := by
      refine NNReal.continuous_coe.comp_continuousOn (hω_cont.comp
        (continuousOn_const.prodMk continuousOn_id) fun r hr ↦ ?_)
      exact ⟨hu, ⟨hu.1.trans hr.1, hr.2⟩⟩
    by_cases hle : φ t ≤ (ω (s, t) : ℝ) / (N : ℝ)
    · exact ⟨t, right_mem_Icc.mpr hu.2, hle, Or.inr rfl⟩
    · have hgt : (ω (s, t) : ℝ) / (N : ℝ) < φ t := not_le.mp hle
      have hφu : φ u = 0 := by
        dsimp only [φ, ω]
        rw [pVariationControl_of_le p X le_rfl, Icc_self,
          pVariationSeminorm_subsingleton (f := X) hp subsingleton_singleton,
          Real.zero_rpow hp.ne']
      have htarget_mem : (ω (s, t) : ℝ) / (N : ℝ) ∈ Icc (φ u) (φ t) :=
        ⟨hφu ▸ div_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg N), hgt.le⟩
      obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Icc hu.2 hφ_cont htarget_mem
      refine ⟨v, hv_mem, hv_eq.le, Or.inl ?_⟩
      have hsub := hω_ctrl.superadditive hu ⟨hu.1.trans hv_mem.1, hv_mem.2⟩
        (right_mem_Icc.mpr (hu.1.trans hu.2)) hv_mem.1 hv_mem.2
      have hsub_real : (ω (u, v) : ℝ) + (ω (v, t) : ℝ) ≤ (ω (u, t) : ℝ) := by exact_mod_cast hsub
      change φ v = (ω (s, t) : ℝ) / (N : ℝ) at hv_eq
      dsimp only [φ] at hv_eq
      linarith
  have hbuild : ∀ k ≤ N, ∃ u : Fin (k + 1) → ℝ, Monotone u ∧ u 0 = s ∧ u (Fin.last k) ≤ t ∧
      (∀ i : Fin k, (ω (u i.castSucc, u i.succ) : ℝ) ≤ (ω (s, t) : ℝ) / (N : ℝ)) ∧
      ((ω (u (Fin.last k), t) : ℝ) ≤ ((N - k : ℕ) : ℝ) * ((ω (s, t) : ℝ) / (N : ℝ)) ∨
        u (Fin.last k) = t) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ ↦ s, fun _ _ _ ↦ le_rfl, rfl, hst, fun i ↦ Fin.elim0 i, Or.inl ?_⟩
      simp only [Nat.sub_zero]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
      rw [mul_div_cancel₀ _ hN0]
    | succ k ih =>
      obtain ⟨u, hu_mono, hu0, hulast, hustep, hrem⟩ := ih (Nat.le_of_succ_le hk)
      have hulast_mem : u (Fin.last k) ∈ Icc s t := ⟨hu0 ▸ hu_mono (Fin.zero_le _), hulast⟩
      have hstep_res : ∃ v ∈ Icc (u (Fin.last k)) t,
          (ω (u (Fin.last k), v) : ℝ) ≤ (ω (s, t) : ℝ) / (N : ℝ) ∧
          ((ω (v, t) : ℝ) ≤ ((N - (k + 1) : ℕ) : ℝ) * ((ω (s, t) : ℝ) / (N : ℝ)) ∨ v = t) := by
        rcases hrem with hrem_le | hrem_eq
        · have hle_st : (ω (u (Fin.last k), t) : ℝ) ≤ (ω (s, t) : ℝ) := by
            exact_mod_cast hω_ctrl.mono_endpoints (left_mem_Icc.mpr hst) hulast_mem
              (right_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hulast_mem.1 hulast le_rfl
          obtain ⟨v, hv_mem, hv_step, hv_rem⟩ := hω_step hulast_mem hle_st
          refine ⟨v, hv_mem, hv_step, ?_⟩
          rcases hv_rem with hv_rem_le | rfl
          · left
            have hk_cast : ((N - k : ℕ) : ℝ) - 1 = ((N - (k + 1) : ℕ) : ℝ) := by
              rw [Nat.cast_sub (Nat.le_of_succ_le hk), Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]
              ring
            calc (ω (v, t) : ℝ)
                ≤ (ω (u (Fin.last k), t) : ℝ) - (ω (s, t) : ℝ) / (N : ℝ) := hv_rem_le
              _ ≤ ((N - k : ℕ) : ℝ) * ((ω (s, t) : ℝ) / (N : ℝ)) -
                  (ω (s, t) : ℝ) / (N : ℝ) := sub_le_sub_right hrem_le _
              _ = (((N - k : ℕ) : ℝ) - 1) * ((ω (s, t) : ℝ) / (N : ℝ)) := by ring
              _ = ((N - (k + 1) : ℕ) : ℝ) * ((ω (s, t) : ℝ) / (N : ℝ)) := by rw [hk_cast]
          · exact Or.inr rfl
        · refine ⟨t, right_mem_Icc.mpr hulast, ?_, Or.inr rfl⟩
          rw [hrem_eq, hω_ctrl.diag_eq_zero (right_mem_Icc.mpr hst), NNReal.coe_zero]
          exact div_nonneg (NNReal.coe_nonneg _) (Nat.cast_nonneg N)
      obtain ⟨v, hv_mem, hv_step, hv_rem⟩ := hstep_res
      let u' : Fin (k + 2) → ℝ := Fin.snoc u v
      have hu'_mono : Monotone u' := by
        refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
        induction i using Fin.lastCases with
        | last =>
          change u' (Fin.last k).castSucc ≤ u' (Fin.last (k + 1))
          dsimp only [u']
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact hv_mem.1
        | cast j =>
          change u' j.castSucc.castSucc ≤ u' j.succ.castSucc
          dsimp only [u']
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hu_mono (Fin.castSucc_le_succ j)
      have hu'0 : u' 0 = s := by
        change u' (0 : Fin (k + 1)).castSucc = s
        dsimp only [u']
        rw [Fin.snoc_castSucc]
        exact hu0
      have hu'last : u' (Fin.last (k + 1)) = v := Fin.snoc_last _ _
      refine ⟨u', hu'_mono, hu'0, hu'last ▸ hv_mem.2, fun i ↦ ?_, hu'last ▸ hv_rem⟩
      induction i using Fin.lastCases with
      | last =>
        change (ω (u' (Fin.last k).castSucc, u' (Fin.last (k + 1))) : ℝ) ≤ (ω (s, t) : ℝ) / (N : ℝ)
        dsimp only [u']
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact hv_step
      | cast j =>
        change (ω (u' j.castSucc.castSucc, u' j.succ.castSucc) : ℝ) ≤ (ω (s, t) : ℝ) / (N : ℝ)
        dsimp only [u']
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hustep j
  obtain ⟨u, hu_mono, hu0, hulast, hustep, hrem⟩ := hbuild N le_rfl
  let pts : Fin (N + 1) → ℝ := fun i ↦ if i = Fin.last N then t else u i
  have hpts_mono : Monotone pts := by
    refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
    dsimp only [pts]
    by_cases hi : i.succ = Fin.last N
    · have hi0 : i.castSucc ≠ Fin.last N := (Fin.castSucc_lt_last i).ne
      simp only [hi0, ↓reduceIte, hi]
      exact (hu_mono (Fin.le_last _)).trans hulast
    · have hi0 : i.castSucc ≠ Fin.last N := (Fin.castSucc_lt_last i).ne
      simp only [hi0, ↓reduceIte, hi]
      exact hu_mono (Fin.castSucc_le_succ i)
  have hpts0 : pts 0 = s := by
    have h0 : (0 : Fin (N + 1)) ≠ Fin.last N := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_last] at hv
      omega
    simpa [pts, h0] using hu0
  have hptslast : pts (Fin.last N) = t := by simp [pts]
  let P : IntervalSubdivision s t := ⟨N, hN, pts, hpts_mono, hpts0, hptslast⟩
  have hcell : ∀ i : Fin N, pVariationSeminorm p X (Icc (pts i.castSucc) (pts i.succ)) ^ p ≤
      pVariationSeminorm p X (Icc s t) ^ p / (N : ℝ) := by
    intro i
    rw [← pVariationControl_of_le p X (hpts_mono (Fin.castSucc_le_succ i)),
      ← pVariationControl_of_le p X hst]
    change (ω (pts i.castSucc, pts i.succ) : ℝ) ≤ (ω (s, t) : ℝ) / (N : ℝ)
    have hi0 : i.castSucc ≠ Fin.last N := (Fin.castSucc_lt_last i).ne
    by_cases hi : i.succ = Fin.last N
    · have hcast_eq : pts i.castSucc = u i.castSucc := by simp [pts, hi0]
      have hsucc_eq : pts i.succ = t := by simp [pts, hi]
      have hisucc_last : i.succ = Fin.last N := hi
      rw [hcast_eq, hsucc_eq]
      have hω_uN_zero : (ω (u (Fin.last N), t) : ℝ) = 0 := by
        rcases hrem with hrem_le | hrem_eq
        · simp only [Nat.sub_self, Nat.cast_zero, zero_mul] at hrem_le
          exact le_antisymm hrem_le (NNReal.coe_nonneg _)
        · rw [hrem_eq, hω_ctrl.diag_eq_zero (right_mem_Icc.mpr hst), NNReal.coe_zero]
      have hvar_zero : pVariationSeminorm p X (Icc (u (Fin.last N)) t) = 0 := by
        have hpow0 : pVariationSeminorm p X (Icc (u (Fin.last N)) t) ^ p = 0 := by
          rw [← pVariationControl_of_le p X hulast]
          exact hω_uN_zero
        by_contra hne
        exact absurd hpow0 (Real.rpow_pos_of_pos
          (lt_of_le_of_ne (pVariationSeminorm_nonneg _ _ _) (Ne.symm hne)) p).ne'
      have hu_cast_mem : u i.castSucc ∈ Icc s t :=
        ⟨hu0 ▸ hu_mono (Fin.zero_le _), (hu_mono (Fin.le_last _)).trans hulast⟩
      have hX_sub : HasFinitePVariationOn p X (Icc (u i.castSucc) t) :=
        hX.mono (Icc_subset_Icc_left hu_cast_mem.1)
      have hvar_eq : pVariationSeminorm p X (Icc (u i.castSucc) t) =
          pVariationSeminorm p X (Icc (u i.castSucc) (u (Fin.last N))) :=
        pVariationSeminorm_Icc_eq_of_right_zero hp (hu_mono (Fin.le_last _)) hulast hX_sub hvar_zero
      have hω_eq : (ω (u i.castSucc, t) : ℝ) = (ω (u i.castSucc, u (Fin.last N)) : ℝ) := by
        dsimp only [ω]
        rw [pVariationControl_of_le p X ((hu_mono (Fin.le_last _)).trans hulast),
          pVariationControl_of_le p X (hu_mono (Fin.le_last _)), hvar_eq]
      rw [hω_eq, ← hisucc_last]
      exact hustep i
    · simp only [pts, hi0, hi, ↓reduceIte]
      exact hustep i
  exact ⟨P, rfl, hcell⟩

variable [NormedSpace ℝ E]

private lemma eVariationOn_piecewiseLinear_le {a b : ℝ} (P : IntervalSubdivision a b) (X : ℝ → E) :
    eVariationOn (P.piecewiseLinear X) (Icc a b) ≤
      ENNReal.ofReal (∑ i : Fin P.n, dist (X (P.pts i.succ)) (X (P.pts i.castSucc))) := by
  have hcell : ∀ i : Fin P.n,
      eVariationOn (P.piecewiseLinear X) (Icc (P.pts i.castSucc) (P.pts i.succ)) ≤
        edist (X (P.pts i.succ)) (X (P.pts i.castSucc)) := by
    intro i
    let φ : ℝ → ℝ := fun r ↦
      (r - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)
    have hφ_mono : MonotoneOn φ (Icc (P.pts i.castSucc) (P.pts i.succ)) := by
      intro x _ y _ hxy
      exact div_le_div_of_nonneg_right (sub_le_sub_right hxy _) (P.sub_nonneg_pts i)
    have hline : EqOn (P.piecewiseLinear X)
        (fun r ↦ AffineMap.lineMap (X (P.pts i.castSucc)) (X (P.pts i.succ)) (φ r))
        (Icc (P.pts i.castSucc) (P.pts i.succ)) := fun r hr ↦
      P.piecewiseLinear_eq_lineMap X i hr
    rw [eVariationOn.congr hline]
    refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    calc ∑ j ∈ Finset.range n,
          edist (AffineMap.lineMap (X (P.pts i.castSucc)) (X (P.pts i.succ)) (φ (u (j + 1))))
            (AffineMap.lineMap (X (P.pts i.castSucc)) (X (P.pts i.succ)) (φ (u j)))
        = ∑ j ∈ Finset.range n,
            ENNReal.ofReal (|φ (u (j + 1)) - φ (u j)|) *
              edist (X (P.pts i.succ)) (X (P.pts i.castSucc)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [eDist_eq_eNorm_sub, AffineMap.lineMap_apply_module',
            AffineMap.lineMap_apply_module']
          have hsub : (φ (u (j + 1)) • (X (P.pts i.succ) - X (P.pts i.castSucc)) +
              X (P.pts i.castSucc)) -
              (φ (u j) • (X (P.pts i.succ) - X (P.pts i.castSucc)) +
              X (P.pts i.castSucc)) =
              (φ (u (j + 1)) - φ (u j)) • (X (P.pts i.succ) - X (P.pts i.castSucc)) := by
            rw [sub_smul]; abel
          rw [hsub, eNorm_smul, Real.eNorm_eq_ofReal_abs, ← eDist_eq_eNorm_sub]
      _ = (∑ j ∈ Finset.range n, ENNReal.ofReal (φ (u (j + 1)) - φ (u j))) *
            edist (X (P.pts i.succ)) (X (P.pts i.castSucc)) := by
          rw [← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hle : φ (u j) ≤ φ (u (j + 1)) :=
            hφ_mono (hus j) (hus (j + 1)) (hu (Nat.le_succ j))
          rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      _ = ENNReal.ofReal (φ (u n) - φ (u 0)) *
            edist (X (P.pts i.succ)) (X (P.pts i.castSucc)) := by
          congr 1
          rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ sub_nonneg.mpr
            (hφ_mono (hus j) (hus (j + 1)) (hu (Nat.le_succ j)))]
          congr 1
          exact Finset.sum_range_sub (fun k ↦ φ (u k)) n
      _ ≤ 1 * edist (X (P.pts i.succ)) (X (P.pts i.castSucc)) := by
          gcongr
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have h0 := P.subintervalRatio_mem_Icc i (hus 0)
          have hn := P.subintervalRatio_mem_Icc i (hus n)
          change φ (u 0) ∈ Icc 0 1 at h0
          change φ (u n) ∈ Icc 0 1 at hn
          linarith [h0.1, hn.2]
      _ = edist (X (P.pts i.succ)) (X (P.pts i.castSucc)) := one_mul _
  have hsum_evar : eVariationOn (P.piecewiseLinear X) (Icc a b) =
      ∑ i : Fin P.n,
        eVariationOn (P.piecewiseLinear X) (Icc (P.pts i.castSucc) (P.pts i.succ)) := by
    have hsum' := eVariationOn.sum' (P.piecewiseLinear X) (I := fun k : ℕ ↦
      if hk : k ≤ P.n then P.pts ⟨k, Nat.lt_succ_of_le hk⟩ else b) (fun j k hjk ↦ ?_) (n := P.n)
    · have h0_eq : (if hk : 0 ≤ P.n then P.pts ⟨0, Nat.lt_succ_of_le hk⟩ else b) = a := by
        simp [P.pts_zero]
      have hn_eq : (if hk : P.n ≤ P.n then P.pts ⟨P.n, Nat.lt_succ_of_le hk⟩ else b) = b := by
        simpa [Fin.last] using P.pts_last
      have hIcc_eq : Icc a b =
          Icc (if hk : 0 ≤ P.n then P.pts ⟨0, Nat.lt_succ_of_le hk⟩ else b)
            (if hk : P.n ≤ P.n then P.pts ⟨P.n, Nat.lt_succ_of_le hk⟩ else b) := by
        rw [h0_eq, hn_eq]
      rw [hIcc_eq, ← hsum', ← Fin.sum_univ_eq_sum_range (fun k ↦
        eVariationOn (P.piecewiseLinear X)
          (Icc (if hk : k ≤ P.n then P.pts ⟨k, Nat.lt_succ_of_le hk⟩ else b)
            (if hk : k + 1 ≤ P.n then P.pts ⟨k + 1, Nat.lt_succ_of_le hk⟩ else b)))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.isLt.le, Nat.succ_le_of_lt i.isLt]
      rfl
    · dsimp only
      split_ifs with hj hk hk
      · exact P.monotone hjk
      · exact (P.pts_mem_Icc ⟨j, Nat.lt_succ_of_le hj⟩).2
      · omega
      · exact le_rfl
  rw [hsum_evar, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← edist_dist]
  exact hcell i

private lemma pVariationSeminorm_one_piecewiseLinear_le {a b : ℝ} (P : IntervalSubdivision a b)
    (X : ℝ → E) :
    pVariationSeminorm 1 (P.piecewiseLinear X) (Icc a b) ≤
      ∑ i : Fin P.n, dist (X (P.pts i.succ)) (X (P.pts i.castSucc)) := by
  rw [pVariationSeminorm_def, div_one, Real.rpow_one, ePVariationOn_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eVariationOn_piecewiseLinear_le P X)).trans_eq
    (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ dist_nonneg))

/-- **Polygonal approximation in $p$-variation.** Let $p \ge 2$, let
$X : \mathbb{R} \to E$ be continuous with finite $p$-variation on $[0, T]$, let
$0 \le s \le t \le T$, and let $N \ge 1$. Then there exists $Z : \mathbb{R} \to E$ (given on
$[s, t]$ by a piecewise linear interpolant with $N$ pieces) such that:
- $Z$ is continuous on $[0, T]$, agrees with $X$ on $[0, s]$, equals $X(t)$ on $[t, T]$, and has
  bounded variation on $[s, t]$;
- $\sup_{r \in [0, t]} \|Z(r) - X(r)\| \le 2 N^{-1/p} \|X\|_{p\text{-var};[s, t]}$;
- $\|Z\|_{1\text{-var};[s, t]} \le N^{1 - 1/p} \|X\|_{p\text{-var};[s, t]}$;
- $\|Z\|_{p\text{-var};[s, t]} \le \|X\|_{p\text{-var};[s, t]}$;
- $\|Z\|_{(p/2)\text{-var};[s, t]} \le N^{1/p} \|X\|_{p\text{-var};[s, t]}$. -/
theorem exists_polygonalApprox {p T s t : ℝ} (hp : 2 ≤ p) {X : ℝ → E}
    (hcont : ContinuousOn X (Icc 0 T)) (hX : HasFinitePVariationOn p X (Icc 0 T))
    (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) {N : ℕ} (hN : 1 ≤ N) :
    ∃ (P : IntervalSubdivision s t) (Z : ℝ → E),
      P.n = N ∧
      ContinuousOn Z (Icc 0 T) ∧
      (∀ r ∈ Icc 0 s, Z r = X r) ∧
      (∀ r ∈ Icc s t, Z r = P.piecewiseLinear X r) ∧
      (∀ r ∈ Icc t T, Z r = X t) ∧
      Z s = X s ∧
      Z t = X t ∧
      BoundedVariationOn Z (Icc s t) ∧
      (∀ r ∈ Icc 0 t, ‖Z r - X r‖ ≤ 2 * (N : ℝ) ^ (-1 / p) * pVariationSeminorm p X (Icc s t)) ∧
      pVariationSeminorm 1 Z (Icc s t) ≤ (N : ℝ) ^ (1 - 1 / p) * pVariationSeminorm p X (Icc s t) ∧
      pVariationSeminorm p Z (Icc s t) ≤ pVariationSeminorm p X (Icc s t) ∧
      pVariationSeminorm (p / 2) Z (Icc s t) ≤
        (N : ℝ) ^ (1 / p) * pVariationSeminorm p X (Icc s t) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hsub_st : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs0 htT
  have hcont_st : ContinuousOn X (Icc s t) := hcont.mono hsub_st
  have hX_st : HasFinitePVariationOn p X (Icc s t) := hX.mono hsub_st
  obtain ⟨P, hPn, hP_cell⟩ :=
    exists_equipartition_pVariationControl hp0 hst hcont_st hX_st N hN
  let Z : ℝ → E := fun r ↦ if r ≤ s then X r else P.piecewiseLinear X r
  have hZ_eq_st : EqOn Z (P.piecewiseLinear X) (Icc s t) := fun r hr ↦ by
    dsimp only [Z]
    split_ifs with hrs
    · rw [le_antisymm hrs hr.1, P.piecewiseLinear_left]
    · rfl
  have hZ_bv : BoundedVariationOn Z (Icc s t) := by
    rw [BoundedVariationOn, eVariationOn.congr hZ_eq_st]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_piecewiseLinear_le P X)
  have h1_bound : pVariationSeminorm 1 Z (Icc s t) ≤
      (N : ℝ) ^ (1 - 1 / p) * pVariationSeminorm p X (Icc s t) := by
    rw [pVariationSeminorm_congr hZ_eq_st]
    have h1_le := pVariationSeminorm_one_piecewiseLinear_le P X
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hq_conj : p.HolderConjugate (p / (p - 1)) := by
      refine Real.holderConjugate_iff.mpr ⟨by linarith, ?_⟩
      have hp_ne : p ≠ 0 := hp0.ne'
      have hp1_ne : p - 1 ≠ 0 := by linarith
      field_simp; ring
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin P.n))
      (f := fun _ : Fin P.n ↦ (1 : ℝ))
      (g := fun i : Fin P.n ↦ dist (X (P.pts i.succ)) (X (P.pts i.castSucc)))
      hq_conj.symm (fun _ _ ↦ zero_le_one) (fun _ _ ↦ dist_nonneg)
    have hsum_one : (∑ _i : Fin P.n, (1 : ℝ) ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) =
        (N : ℝ) ^ (1 - 1 / p) := by
      simp only [Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, hPn]
      congr 1
      have hp_ne : p ≠ 0 := hp0.ne'
      have hp1_ne : p - 1 ≠ 0 := by linarith
      field_simp
    have hsum_p : (∑ i : Fin P.n, dist (X (P.pts i.succ)) (X (P.pts i.castSucc)) ^ p) ^ (1 / p) ≤
        pVariationSeminorm p X (Icc s t) := by
      let u : ℕ → ℝ := fun k ↦ if hk : k ≤ P.n then P.pts ⟨k, Nat.lt_succ_of_le hk⟩ else t
      have hu_mono : MonotoneOn u (Iic P.n) := fun j hj k hk hjk ↦ by
        rw [mem_Iic] at hj hk
        simp only [u, hj, hk, ↓reduceDIte]
        exact P.monotone hjk
      have hu_mem : ∀ k ≤ P.n, u k ∈ Icc s t := fun k hk ↦ by
        simp only [u, hk, ↓reduceDIte]
        exact P.pts_mem_Icc _
      have hsum_eq : ∑ i : Fin P.n, dist (X (P.pts i.succ)) (X (P.pts i.castSucc)) ^ p =
          ∑ k ∈ Finset.range P.n, dist (X (u (k + 1))) (X (u k)) ^ p := by
        rw [← Fin.sum_univ_eq_sum_range (fun k ↦ dist (X (u (k + 1))) (X (u k)) ^ p)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [u, i.isLt.le, Nat.succ_le_of_lt i.isLt]
        rfl
      rw [hsum_eq]
      calc (∑ k ∈ Finset.range P.n, dist (X (u (k + 1))) (X (u k)) ^ p) ^ (1 / p)
          ≤ (pVariationSeminorm p X (Icc s t) ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg _)
              (hX_st.sum_dist_rpow_le hp0 hu_mono hu_mem) (one_div_nonneg.mpr hp0.le)
        _ = pVariationSeminorm p X (Icc s t) := by
            rw [← Real.rpow_mul (pVariationSeminorm_nonneg _ _ _), mul_one_div_cancel hp0.ne',
              Real.rpow_one]
    calc pVariationSeminorm 1 (P.piecewiseLinear X) (Icc s t)
        ≤ ∑ i : Fin P.n, dist (X (P.pts i.succ)) (X (P.pts i.castSucc)) := h1_le
      _ = ∑ i : Fin P.n, (1 : ℝ) * dist (X (P.pts i.succ)) (X (P.pts i.castSucc)) := by
          simp only [one_mul]
      _ ≤ (∑ _i : Fin P.n, (1 : ℝ) ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) *
            (∑ i : Fin P.n, dist (X (P.pts i.succ)) (X (P.pts i.castSucc)) ^ p) ^ (1 / p) :=
          hholder
      _ ≤ (N : ℝ) ^ (1 - 1 / p) * pVariationSeminorm p X (Icc s t) := by
          rw [hsum_one]
          exact mul_le_mul_of_nonneg_left hsum_p (Real.rpow_nonneg hN_pos.le _)
  have hp_bound : pVariationSeminorm p Z (Icc s t) ≤ pVariationSeminorm p X (Icc s t) := by
    rw [pVariationSeminorm_congr hZ_eq_st]
    exact pVariationSeminorm_piecewiseLinear_Icc_le P hp1 hX_st
  refine ⟨P, Z, hPn, ?_, ?_, hZ_eq_st, ?_, ?_, ?_, hZ_bv, ?_, h1_bound, hp_bound, ?_⟩
  · have hcont_pw : ContinuousOn (P.piecewiseLinear X) (Icc s T) :=
      (P.continuous_piecewiseLinear X).continuousOn
    have hcont_left : ContinuousOn X (Icc 0 s) := hcont.mono (Icc_subset_Icc_right (hst.trans htT))
    have hZ_left : EqOn Z X (Icc 0 s) := fun r hr ↦ by simp [Z, hr.2]
    have hZ_right : EqOn Z (P.piecewiseLinear X) (Icc s T) := fun r hr ↦ by
      dsimp only [Z]
      split_ifs with hrs
      · rw [le_antisymm hrs hr.1, P.piecewiseLinear_left]
      · rfl
    rw [← Icc_union_Icc_eq_Icc hs0 (hst.trans htT)]
    exact ContinuousOn.union_of_isClosed (hcont_left.congr hZ_left)
      (hcont_pw.congr hZ_right) isClosed_Icc isClosed_Icc
  · intro r hr; simp [Z, hr.2]
  · intro r hr
    have hsr : s ≤ r := hst.trans hr.1
    dsimp only [Z]
    split_ifs with hrs
    · have r_eq : r = s := le_antisymm hrs hsr
      have t_eq : t = s := le_antisymm (r_eq ▸ hr.1) hst
      rw [r_eq, t_eq]
    · rw [P.piecewiseLinear_of_right_le X hr.1]
  · simp [Z]
  · dsimp only [Z]
    split_ifs with hts
    · rw [le_antisymm hts hst]
    · exact P.piecewiseLinear_right X
  · intro r hr
    by_cases hrs : r ≤ s
    · simp only [Z, hrs, ↓reduceIte, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg (Nat.cast_nonneg N) _))
        (pVariationSeminorm_nonneg p X (Icc s t))
    · have hrs_lt : s < r := not_le.mp hrs
      have hr_st : r ∈ Icc s t := ⟨hrs_lt.le, hr.2⟩
      obtain ⟨i, hi⟩ := P.exists_mem_Icc hr_st
      have hZr : Z r = P.piecewiseLinear X r := by simp [Z, hrs]
      rw [hZr, P.piecewiseLinear_eq_lineMap X i hi]
      have hpts_le : P.pts i.castSucc ≤ P.pts i.succ := P.pts_castSucc_le_succ i
      have hi_mem : Icc (P.pts i.castSucc) (P.pts i.succ) ⊆ Icc s t :=
        Icc_subset_Icc (P.pts_mem_Icc i.castSucc).1 (P.pts_mem_Icc i.succ).2
      have hcell_var : HasFinitePVariationOn p X (Icc (P.pts i.castSucc) (P.pts i.succ)) :=
        hX_st.mono hi_mem
      have hdist1 : ‖X (P.pts i.castSucc) - X r‖ ≤
          pVariationSeminorm p X (Icc (P.pts i.castSucc) (P.pts i.succ)) := by
        rw [← dist_eq_norm]
        exact hcell_var.dist_le_pVariationSeminorm hp0 (left_mem_Icc.mpr hpts_le) hi
      have hdist2 : ‖X (P.pts i.succ) - X r‖ ≤
          pVariationSeminorm p X (Icc (P.pts i.castSucc) (P.pts i.succ)) := by
        rw [← dist_eq_norm]
        exact hcell_var.dist_le_pVariationSeminorm hp0 (right_mem_Icc.mpr hpts_le) hi
      have hconv : ‖AffineMap.lineMap (X (P.pts i.castSucc)) (X (P.pts i.succ))
            ((r - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) - X r‖ ≤
          pVariationSeminorm p X (Icc (P.pts i.castSucc) (P.pts i.succ)) := by
        have hr_ratio := P.subintervalRatio_mem_Icc i hi
        set c := (r - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)
        rw [AffineMap.lineMap_apply_module']
        have hsub : c • (X (P.pts i.succ) - X (P.pts i.castSucc)) + X (P.pts i.castSucc) - X r =
            (1 - c) • (X (P.pts i.castSucc) - X r) + c • (X (P.pts i.succ) - X r) := by
          rw [smul_sub, smul_sub, sub_smul, one_smul]
          module
        rw [hsub]
        have hc0 : 0 ≤ c := hr_ratio.1
        have hc1 : 0 ≤ 1 - c := sub_nonneg.mpr hr_ratio.2
        calc ‖(1 - c) • (X (P.pts i.castSucc) - X r) + c • (X (P.pts i.succ) - X r)‖
            ≤ ‖(1 - c) • (X (P.pts i.castSucc) - X r)‖ + ‖c • (X (P.pts i.succ) - X r)‖ :=
              norm_add_le _ _
          _ = (1 - c) * ‖X (P.pts i.castSucc) - X r‖ + c * ‖X (P.pts i.succ) - X r‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hc1, Real.norm_of_nonneg hc0]
          _ ≤ (1 - c) * pVariationSeminorm p X (Icc (P.pts i.castSucc) (P.pts i.succ)) +
              c * pVariationSeminorm p X (Icc (P.pts i.castSucc) (P.pts i.succ)) :=
              add_le_add (mul_le_mul_of_nonneg_left hdist1 hc1)
                (mul_le_mul_of_nonneg_left hdist2 hc0)
          _ = pVariationSeminorm p X (Icc (P.pts i.castSucc) (P.pts i.succ)) := by ring
      have hcell_bound : pVariationSeminorm p X (Icc (P.pts i.castSucc) (P.pts i.succ)) ≤
          (N : ℝ) ^ (-1 / p) * pVariationSeminorm p X (Icc s t) := by
        have hpow := hP_cell i
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (pVariationSeminorm_nonneg _ _ _) _)
          hpow (one_div_nonneg.mpr hp0.le)
        rw [← Real.rpow_mul (pVariationSeminorm_nonneg _ _ _), mul_one_div_cancel hp0.ne',
          Real.rpow_one, div_eq_inv_mul, Real.mul_rpow (inv_nonneg.mpr hN_pos.le)
            (Real.rpow_nonneg (pVariationSeminorm_nonneg _ _ _) _),
          ← Real.rpow_mul (pVariationSeminorm_nonneg _ _ _), mul_one_div_cancel hp0.ne',
          Real.rpow_one, Real.inv_rpow hN_pos.le, ← Real.rpow_neg hN_pos.le, ← neg_div] at hroot
        simpa only [hPn] using hroot
      exact hconv.trans (hcell_bound.trans (by
        have hle1 : (N : ℝ) ^ (-1 / p) * pVariationSeminorm p X (Icc s t) ≤
            2 * ((N : ℝ) ^ (-1 / p) * pVariationSeminorm p X (Icc s t)) := by
          linarith [mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) (-1 / p))
            (pVariationSeminorm_nonneg p X (Icc s t))]
        linarith))
  · -- (p/2)-variation bound via variation interpolation
    have hZ1_fin : HasFinitePVariationOn 1 Z (Icc s t) :=
      (hasFinitePVariationOn_one_iff Z (Icc s t)).mpr hZ_bv
    have hZp_fin : HasFinitePVariationOn p Z (Icc s t) := by
      have hpw_bv : BoundedVariationOn (P.piecewiseLinear X) (Icc s t) := by
        rw [BoundedVariationOn]
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eVariationOn_piecewiseLinear_le P X)
      have hpw_fin : HasFinitePVariationOn p (P.piecewiseLinear X) (Icc s t) :=
        ((hasFinitePVariationOn_one_iff _ _).mpr hpw_bv).of_le zero_lt_one hp1
      exact hpw_fin.congr hZ_eq_st.symm
    have hinterp := (pVariationSeminorm_half_le hp hZ1_fin hZp_fin).2
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hp1_pos : 0 < p - 1 := by linarith
    calc pVariationSeminorm (p / 2) Z (Icc s t)
        ≤ pVariationSeminorm 1 Z (Icc s t) ^ (1 / (p - 1)) *
            pVariationSeminorm p Z (Icc s t) ^ ((p - 2) / (p - 1)) := hinterp
      _ ≤ ((N : ℝ) ^ (1 - 1 / p) * pVariationSeminorm p X (Icc s t)) ^ (1 / (p - 1)) *
            pVariationSeminorm p X (Icc s t) ^ ((p - 2) / (p - 1)) := by
          refine mul_le_mul
            (Real.rpow_le_rpow (pVariationSeminorm_nonneg _ _ _) h1_bound (by positivity))
            (Real.rpow_le_rpow (pVariationSeminorm_nonneg _ _ _) hp_bound (by positivity))
            (Real.rpow_nonneg (pVariationSeminorm_nonneg _ _ _) _)
            (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hN_pos.le _)
              (pVariationSeminorm_nonneg _ _ _)) _)
      _ = (N : ℝ) ^ ((1 - 1 / p) * (1 / (p - 1))) *
            (pVariationSeminorm p X (Icc s t) ^ (1 / (p - 1)) *
              pVariationSeminorm p X (Icc s t) ^ ((p - 2) / (p - 1))) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) (pVariationSeminorm_nonneg _ _ _),
            ← Real.rpow_mul hN_pos.le]
          ring
      _ = (N : ℝ) ^ (1 / p) * pVariationSeminorm p X (Icc s t) := by
          have hexp1 : (1 - 1 / p) * (1 / (p - 1)) = 1 / p := by
            have hp_ne : p ≠ 0 := hp0.ne'
            have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
            field_simp
          have hexp2 : 1 / (p - 1) + (p - 2) / (p - 1) = 1 := by
            have hp1_ne : p - 1 ≠ 0 := hp1_pos.ne'
            field_simp; ring
          rw [hexp1, ← Real.rpow_add' (pVariationSeminorm_nonneg _ _ _) (by linarith), hexp2,
            Real.rpow_one]

end PolygonalApproximation

end RoughPath
