module

public import PaperLib.Probability.ParabolicSPDE.DyadicMaximal
public import PaperLib.Probability.ParabolicSPDE.SuperprocessCalculus

/-!
# Double-Integral Kernel Measurability, Covariance Error, and Maximal Mass Tails

This module provides:
1. Joint measurability and product integrability of `(r, ω) ↦ ∫∫ F(x, y) dX_r dX_r` for any
   continuous bounded kernel `F : ℝ^d × ℝ^d → ℝ`, via continuous tent partitions of unity.
2. `covApproxErr g h X P a b`, measuring the `L¹`-in-`r` average covariance approximation error,
   together with partition additivity.
3. `IsSuperprocessMartingaleSolution.dyadicSup_totalMass_props`, giving the measurable bounded-mass
   events `E K` and dominated-convergence decay of the quadratic tail integral over `(E K)ᶜ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology TauCeti
open scoped NNReal ENNReal

namespace ProbabilityTheory

section TentPartition

private def tent1D (k : ℤ) (t : ℝ) : ℝ := max 0 (1 - |t - (k : ℝ)|)

private lemma tent1D_nonneg (k : ℤ) (t : ℝ) : 0 ≤ tent1D k t := le_max_left _ _

private lemma tent1D_le_one (k : ℤ) (t : ℝ) : tent1D k t ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg (t - (k : ℝ))])

private lemma continuous_tent1D (k : ℤ) : Continuous (tent1D k) :=
  continuous_const.max
    (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const)))

private lemma tent1D_eq_zero_of_one_le {k : ℤ} {t : ℝ} (h : 1 ≤ |t - (k : ℝ)|) :
    tent1D k t = 0 :=
  max_eq_left (by linarith)

private lemma abs_lt_one_of_tent1D_pos {k : ℤ} {t : ℝ} (h : 0 < tent1D k t) :
    |t - (k : ℝ)| < 1 := by
  by_contra hge
  push Not at hge
  rw [tent1D_eq_zero_of_one_le hge] at h
  exact lt_irrefl 0 h

private lemma tent1D_floor_add_succ (t : ℝ) :
    tent1D ⌊t⌋ t + tent1D (⌊t⌋ + 1) t = 1 := by
  have h1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have h2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  have ha1 : |t - (⌊t⌋ : ℝ)| = t - (⌊t⌋ : ℝ) := abs_of_nonneg (by linarith)
  have ha2 : |t - ((⌊t⌋ + 1 : ℤ) : ℝ)| = (⌊t⌋ : ℝ) + 1 - t := by
    rw [Int.cast_add, Int.cast_one, abs_of_neg (by linarith)]; ring
  dsimp only [tent1D]
  rw [ha1, ha2, max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

private lemma tent1D_eq_zero_of_ne_floor {k : ℤ} {t : ℝ} (h1 : k ≠ ⌊t⌋) (h2 : k ≠ ⌊t⌋ + 1) :
    tent1D k t = 0 := by
  have hf1 : (⌊t⌋ : ℝ) ≤ t := Int.floor_le t
  have hf2 : t < (⌊t⌋ : ℝ) + 1 := Int.lt_floor_add_one t
  refine tent1D_eq_zero_of_one_le ?_
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have hle : k ≤ ⌊t⌋ - 1 := by omega
    have hr : (k : ℝ) ≤ (⌊t⌋ : ℝ) - 1 := by exact_mod_cast hle
    exact (by linarith : (1 : ℝ) ≤ t - (k : ℝ)).trans (le_abs_self _)
  · have hge : ⌊t⌋ + 2 ≤ k := by omega
    have hr : (⌊t⌋ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hge
    exact (by linarith : (1 : ℝ) ≤ -(t - (k : ℝ))).trans (neg_le_abs _)

private lemma sum_tent1D_le_one (R : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), tent1D k t ≤ 1 := by
  let s := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let p : Finset ℤ := {⌊t⌋, ⌊t⌋ + 1}
  have hsub : ∑ k ∈ s, tent1D k t ≤ ∑ k ∈ s ∪ p, tent1D k t :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun k _ _ ↦ tent1D_nonneg k t
  have heq : ∑ k ∈ p, tent1D k t = ∑ k ∈ s ∪ p, tent1D k t :=
    Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ by
      simp only [p, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact tent1D_eq_zero_of_ne_floor hk.1 hk.2
  have hp : ∑ k ∈ p, tent1D k t = 1 := by
    rw [Finset.sum_pair (by omega : ⌊t⌋ ≠ ⌊t⌋ + 1)]
    exact tent1D_floor_add_succ t
  linarith

private lemma sum_tent1D_eq_one {R : ℕ} {t : ℝ} (ht1 : -(R : ℝ) ≤ t) (ht2 : t ≤ (R : ℝ)) :
    ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), tent1D k t = 1 := by
  let s := Finset.Icc (-(R : ℤ)) (R : ℤ)
  rcases eq_or_lt_of_le ht2 with rfl | hlt
  · rw [Finset.sum_eq_single (R : ℤ)]
    · dsimp only [tent1D]; rw [Int.cast_natCast, sub_self, abs_zero, sub_zero]; simp
    · intro k hk hne
      rw [Finset.mem_Icc] at hk
      have hle : k ≤ (R : ℤ) - 1 := by omega
      have hr : (k : ℝ) ≤ (R : ℝ) - 1 := by exact_mod_cast hle
      exact tent1D_eq_zero_of_one_le ((by linarith : (1 : ℝ) ≤ (R : ℝ) - (k : ℝ)).trans
        (le_abs_self _))
    · intro hnot
      exfalso; exact hnot (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  · let p : Finset ℤ := {⌊t⌋, ⌊t⌋ + 1}
    have hp_sub : p ⊆ s := by
      intro k hk
      simp only [p, Finset.mem_insert, Finset.mem_singleton] at hk
      have hf_ge : -(R : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by simpa using ht1)
      have hf_lt : ⌊t⌋ < (R : ℤ) := Int.floor_lt.mpr (by simpa using hlt)
      rw [Finset.mem_Icc]
      rcases hk with rfl | rfl <;> omega
    have heq : ∑ k ∈ p, tent1D k t = ∑ k ∈ s, tent1D k t :=
      Finset.sum_subset hp_sub fun k _ hk ↦ by
        simp only [p, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact tent1D_eq_zero_of_ne_floor hk.1 hk.2
    rw [← heq, Finset.sum_pair (by omega : ⌊t⌋ ≠ ⌊t⌋ + 1)]
    exact tent1D_floor_add_succ t

private def idxFinset (d m : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(4 ^ m : ℤ)) (4 ^ m : ℤ)

private def tentD {d : ℕ} (m : ℕ) (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ j : Fin d, tent1D (k j) ((2 : ℝ) ^ m * x j)

private noncomputable def gridPt {d : ℕ} (m : ℕ) (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ (k j : ℝ) / (2 : ℝ) ^ m

private lemma tentD_nonneg {d : ℕ} (m : ℕ) (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ tentD m k x :=
  Finset.prod_nonneg fun _ _ ↦ tent1D_nonneg _ _

private lemma tentD_le_one {d : ℕ} (m : ℕ) (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    tentD m k x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ tent1D_nonneg _ _) (fun _ _ ↦ tent1D_le_one _ _)

private lemma continuous_tentD {d : ℕ} (m : ℕ) (k : Fin d → ℤ) :
    Continuous (tentD (d := d) m k) :=
  continuous_finsetProd _ fun j _ ↦
    (continuous_tent1D _).comp (continuous_const.mul (EuclideanSpace.proj j).continuous)

private lemma sum_tentD_le_one {d : ℕ} (m : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ k ∈ idxFinset d m, tentD m k x ≤ 1 := by
  dsimp only [idxFinset, tentD]
  rw [Finset.sum_prod_piFinset (g := fun j i ↦ tent1D i ((2 : ℝ) ^ m * x j))]
  refine Finset.prod_le_one₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ tent1D_nonneg _ _) fun j _ ↦ ?_
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using sum_tent1D_le_one (4 ^ m) ((2 : ℝ) ^ m * x j)

private lemma sum_tentD_eq_one_of_norm_le {d : ℕ} {m : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ (2 : ℝ) ^ m) : ∑ k ∈ idxFinset d m, tentD m k x = 1 := by
  dsimp only [idxFinset, tentD]
  rw [Finset.sum_prod_piFinset (g := fun j i ↦ tent1D i ((2 : ℝ) ^ m * x j))]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have hxj : |x j| ≤ (2 : ℝ) ^ m := (PiLp.norm_apply_le x j).trans hx
  have h4 : (2 : ℝ) ^ m * (2 : ℝ) ^ m = ((4 ^ m : ℕ) : ℝ) := by
    rw [← mul_pow, Nat.cast_pow]; norm_num
  have hmul : |(2 : ℝ) ^ m * x j| ≤ ((4 ^ m : ℕ) : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity), ← h4]
    exact mul_le_mul_of_nonneg_left hxj (by positivity)
  have hbounds := abs_le.mp hmul
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    sum_tent1D_eq_one (R := 4 ^ m) hbounds.1 hbounds.2

private lemma dist_gridPt_le_of_tentD_pos {d : ℕ} {m : ℕ} {k : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} (hpos : 0 < tentD m k x) :
    dist (gridPt m k) x ≤ Real.sqrt (d : ℝ) / (2 : ℝ) ^ m := by
  have hcoord : ∀ j : Fin d, |(k j : ℝ) / (2 : ℝ) ^ m - x j| ≤ 1 / (2 : ℝ) ^ m := fun j ↦ by
    have hj_pos : 0 < tent1D (k j) ((2 : ℝ) ^ m * x j) := by
      by_contra hle
      push Not at hle
      have h0 : tent1D (k j) ((2 : ℝ) ^ m * x j) = 0 := le_antisymm hle (tent1D_nonneg _ _)
      have hp0 : tentD m k x = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) h0
      linarith
    have hlt := abs_lt_one_of_tent1D_pos hj_pos
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hrew : (k j : ℝ) / (2 : ℝ) ^ m - x j = -((2 : ℝ) ^ m * x j - (k j : ℝ)) / (2 : ℝ) ^ m := by
      field_simp; ring
    rw [hrew, abs_div, abs_neg, abs_of_pos h2pos]
    exact div_le_div_of_nonneg_right hlt.le h2pos.le
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin d, ‖(gridPt m k - x) j‖ ^ 2 ≤ (d : ℝ) / ((2 : ℝ) ^ m) ^ 2 := by
    have h1 : ∀ j : Fin d, ‖(gridPt m k - x) j‖ ^ 2 ≤ (1 / (2 : ℝ) ^ m) ^ 2 := fun j ↦ by
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
    refine (Finset.sum_le_sum fun j _ ↦ h1 j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (1 / (2 : ℝ) ^ m) ^ 2 = 1 / ((2 : ℝ) ^ m) ^ 2 := by ring
    rw [this, mul_one_div]
  refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
  rw [Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]

private noncomputable def tentApprox2D {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (m : ℕ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k₁ ∈ idxFinset d m, ∑ k₂ ∈ idxFinset d m,
    F (gridPt m k₁, gridPt m k₂) * tentD m k₁ p.1 * tentD m k₂ p.2

private lemma abs_tentApprox2D_le {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hB : ∀ p, |F p| ≤ B) (m : ℕ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    |tentApprox2D F m p| ≤ B := by
  have hB_nn : 0 ≤ B := (abs_nonneg (F (0, 0))).trans (hB (0, 0))
  dsimp only [tentApprox2D]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ k₁ ∈ idxFinset d m,
      |∑ k₂ ∈ idxFinset d m, F (gridPt m k₁, gridPt m k₂) * tentD m k₁ p.1 * tentD m k₂ p.2| ≤
      B * tentD m k₁ p.1 * ∑ k₂ ∈ idxFinset d m, tentD m k₂ p.2 := fun k₁ _ ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k₂ _ ↦ ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (tentD_nonneg _ _ _), abs_of_nonneg (tentD_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hB _) (tentD_nonneg _ _ _)) (tentD_nonneg _ _ _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hs1 := sum_tentD_le_one m p.1
  have hs2 := sum_tentD_le_one m p.2
  have hnn1 : 0 ≤ ∑ k₁ ∈ idxFinset d m, tentD m k₁ p.1 :=
    Finset.sum_nonneg fun _ _ ↦ tentD_nonneg _ _ _
  have hnn2 : 0 ≤ ∑ k₂ ∈ idxFinset d m, tentD m k₂ p.2 :=
    Finset.sum_nonneg fun _ _ ↦ tentD_nonneg _ _ _
  nlinarith [mul_le_mul hs1 hs2 hnn2 zero_le_one]

private lemma tendsto_tentApprox2D {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun m ↦ tentApprox2D F m p) atTop (𝓝 (F p)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.mp (hF.continuousAt (x := p)) (ε / 2) (by linarith)
  have h2_tend : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (h2_tend.eventually_ge_atTop (max ‖p.1‖ ‖p.2‖))
  have hinv_tend : Tendsto (fun m : ℕ ↦ (Real.sqrt (d : ℝ) + 1) / (2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h2_tend
  obtain ⟨m₂, hm₂⟩ := Metric.tendsto_atTop.mp hinv_tend δ hδ
  refine ⟨max m₁ m₂, fun m hm ↦ ?_⟩
  have hm1 : max ‖p.1‖ ‖p.2‖ ≤ (2 : ℝ) ^ m := hm₁ m ((le_max_left _ _).trans hm)
  have hsum1 : ∑ k₁ ∈ idxFinset d m, tentD m k₁ p.1 = 1 :=
    sum_tentD_eq_one_of_norm_le ((le_max_left _ _).trans hm1)
  have hsum2 : ∑ k₂ ∈ idxFinset d m, tentD m k₂ p.2 = 1 :=
    sum_tentD_eq_one_of_norm_le ((le_max_right _ _).trans hm1)
  have hrad : Real.sqrt (d : ℝ) / (2 : ℝ) ^ m < δ := by
    have h0 := hm₂ m ((le_max_right _ _).trans hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
    have hlt : Real.sqrt (d : ℝ) / (2 : ℝ) ^ m < (Real.sqrt (d : ℝ) + 1) / (2 : ℝ) ^ m :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    exact hlt.trans h0
  have hF_eq : F p = ∑ k₁ ∈ idxFinset d m, ∑ k₂ ∈ idxFinset d m,
      F p * tentD m k₁ p.1 * tentD m k₂ p.2 := by
    have hpull : ∑ k₁ ∈ idxFinset d m, ∑ k₂ ∈ idxFinset d m,
        F p * tentD m k₁ p.1 * tentD m k₂ p.2 =
        F p * (∑ k₁ ∈ idxFinset d m, tentD m k₁ p.1) *
          (∑ k₂ ∈ idxFinset d m, tentD m k₂ p.2) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hpull, hsum1, hsum2, mul_one, mul_one]
  rw [Real.dist_eq]
  have hsub : tentApprox2D F m p - F p =
      ∑ k₁ ∈ idxFinset d m, ∑ k₂ ∈ idxFinset d m,
        (F (gridPt m k₁, gridPt m k₂) - F p) * tentD m k₁ p.1 * tentD m k₂ p.2 := by
    nth_rw 1 [hF_eq]
    dsimp only [tentApprox2D]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
  rw [hsub]
  have hle : |∑ k₁ ∈ idxFinset d m, ∑ k₂ ∈ idxFinset d m,
        (F (gridPt m k₁, gridPt m k₂) - F p) * tentD m k₁ p.1 * tentD m k₂ p.2| ≤ ε / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ k₁ ∈ idxFinset d m,
        |∑ k₂ ∈ idxFinset d m,
          (F (gridPt m k₁, gridPt m k₂) - F p) * tentD m k₁ p.1 * tentD m k₂ p.2| ≤
        (ε / 2) * tentD m k₁ p.1 * ∑ k₂ ∈ idxFinset d m, tentD m k₂ p.2 := fun k₁ _ ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k₂ _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (tentD_nonneg _ _ _), abs_of_nonneg (tentD_nonneg _ _ _)]
      by_cases hp1 : 0 < tentD m k₁ p.1
      · by_cases hp2 : 0 < tentD m k₂ p.2
        · have hd1 : dist (gridPt m k₁) p.1 < δ := (dist_gridPt_le_of_tentD_pos hp1).trans_lt hrad
          have hd2 : dist (gridPt m k₂) p.2 < δ := (dist_gridPt_le_of_tentD_pos hp2).trans_lt hrad
          have hdp : dist (gridPt m k₁, gridPt m k₂) p < δ := by
            rw [Prod.dist_eq]; exact max_lt hd1 hd2
          have hFlt := hcont hdp
          rw [Real.dist_eq] at hFlt
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hFlt.le hp1.le) hp2.le
        · have h0 : tentD m k₂ p.2 = 0 := le_antisymm (not_lt.mp hp2) (tentD_nonneg _ _ _)
          simp [h0]
      · have h0 : tentD m k₁ p.1 = 0 := le_antisymm (not_lt.mp hp1) (tentD_nonneg _ _ _)
        simp [h0]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum1, hsum2, mul_one, mul_one]
  linarith

end TentPartition

section KernelAndMaximal

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {μ : Measure (EuclideanSpace ℝ (Fin d))}
variable {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
variable {X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))}

/-- Joint measurability of `(r, ω) ↦ ∫∫ F(x, y) dX_r dX_r` for any continuous bounded kernel `F`. -/
theorem IsSuperprocessMartingaleSolution.aestronglyMeasurable_doubleIntegral_uncurry
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) {μt : Measure ℝ≥0}
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (hB : ∃ B, ∀ p, |F p| ≤ B) :
    AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ ∫ x, (∫ y, F (x, y) ∂(X p.1 p.2)) ∂(X p.1 p.2)) (μt.prod P) := by
  obtain ⟨B, hB⟩ := hB
  have hB_nn : 0 ≤ B := (abs_nonneg (F (0, 0))).trans (hB (0, 0))
  have htent_am : ∀ (m : ℕ) (k : Fin d → ℤ),
      AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ measurePairing (tentD m k) (X p.1 p.2))
        (μt.prod P) := fun m k ↦ by
    have hbdd : ∃ C, ∀ x, |tentD m k x| ≤ C :=
      ⟨1, fun x ↦ by rw [abs_of_nonneg (tentD_nonneg _ _ _)]; exact tentD_le_one _ _ _⟩
    have had := (hX.2.2.2.2.1 _ (continuous_tentD m k).measurable hbdd).1
    have hpath := ae_of_all P (hX.2.2.2.2.2.1 _ (continuous_tentD m k) hbdd)
    exact aestronglyMeasurable_uncurry_of_ae_continuous
      (fun t ↦ ((had t).mono (ℱ.le t) le_rfl).stronglyMeasurable) hpath
  have happrox_am : ∀ m : ℕ, AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦
      ∑ k₁ ∈ idxFinset d m, ∑ k₂ ∈ idxFinset d m,
        F (gridPt m k₁, gridPt m k₂) * measurePairing (tentD m k₁) (X p.1 p.2) *
          measurePairing (tentD m k₂) (X p.1 p.2)) (μt.prod P) := fun m ↦
    Finset.aestronglyMeasurable_fun_sum _ fun k₁ _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun k₂ _ ↦
        (aestronglyMeasurable_const.mul (htent_am m k₁)).mul (htent_am m k₂)
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) happrox_am
    (ae_of_all _ fun ⟨r, ω⟩ ↦ ?_)
  have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
  have hrew : ∀ m : ℕ,
      ∑ k₁ ∈ idxFinset d m, ∑ k₂ ∈ idxFinset d m,
        F (gridPt m k₁, gridPt m k₂) * measurePairing (tentD m k₁) (X r ω) *
          measurePairing (tentD m k₂) (X r ω) =
      ∫ x, (∫ y, tentApprox2D F m (x, y) ∂(X r ω)) ∂(X r ω) := fun m ↦ by
    have hinner : ∀ x, ∫ y, tentApprox2D F m (x, y) ∂(X r ω) =
        ∑ k₁ ∈ idxFinset d m, ∑ k₂ ∈ idxFinset d m,
          F (gridPt m k₁, gridPt m k₂) * tentD m k₁ x * measurePairing (tentD m k₂) (X r ω) := by
      intro x
      dsimp only [tentApprox2D]
      have hint2 : ∀ k₁ k₂, Integrable
          (fun y ↦ F (gridPt m k₁, gridPt m k₂) * tentD m k₁ x * tentD m k₂ y) (X r ω) :=
        fun k₁ k₂ ↦ ((integrable_const (1 : ℝ)).mono'
          (continuous_tentD m k₂).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (tentD_nonneg _ _ _)]
            exact tentD_le_one _ _ _)).const_mul _
      rw [integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hint2 k₁ k₂]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [integral_finsetSum _ fun k₂ _ ↦ hint2 k₁ k₂]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [integral_const_mul, measurePairing_apply]
    simp_rw [hinner]
    have hint1 : ∀ k₁ k₂, Integrable
        (fun x ↦ F (gridPt m k₁, gridPt m k₂) * tentD m k₁ x *
          measurePairing (tentD m k₂) (X r ω)) (X r ω) := fun k₁ k₂ ↦
      (((integrable_const (1 : ℝ)).mono'
        (continuous_tentD m k₁).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (tentD_nonneg _ _ _)]
          exact tentD_le_one _ _ _)).const_mul _).mul_const _
    rw [integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦ hint1 k₁ k₂]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [integral_finsetSum _ fun k₂ _ ↦ hint1 k₁ k₂]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [integral_mul_const, integral_const_mul, measurePairing_apply]
  simp_rw [hrew]
  have hinner_lim : ∀ x, Tendsto (fun m ↦ ∫ y, tentApprox2D F m (x, y) ∂(X r ω)) atTop
      (𝓝 (∫ y, F (x, y) ∂(X r ω))) := fun x ↦
    tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun m ↦ (Finset.aestronglyMeasurable_fun_sum _ fun k₁ _ ↦
        Finset.aestronglyMeasurable_fun_sum _ fun k₂ _ ↦
          ((continuous_tentD m k₂).const_mul
            (F (gridPt m k₁, gridPt m k₂) * tentD m k₁ x)).aestronglyMeasurable))
      (integrable_const B)
      (fun m ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact abs_tentApprox2D_le hB m (x, y))
      (ae_of_all _ fun y ↦ tendsto_tentApprox2D hF (x, y))
  have houter_am : ∀ m, AEStronglyMeasurable (fun x ↦ ∫ y, tentApprox2D F m (x, y) ∂(X r ω))
      (X r ω) := fun m ↦ by
    have hcont : Continuous (fun x ↦ ∫ y, tentApprox2D F m (x, y) ∂(X r ω)) := by
      refine continuous_of_dominated (bound := fun _ ↦ B)
        (fun x ↦ Finset.aestronglyMeasurable_fun_sum _ fun k₁ _ ↦
          Finset.aestronglyMeasurable_fun_sum _ fun k₂ _ ↦
            ((continuous_tentD m k₂).const_mul
              (F (gridPt m k₁, gridPt m k₂) * tentD m k₁ x)).aestronglyMeasurable)
        (fun x ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]; exact abs_tentApprox2D_le hB m (x, y))
        (integrable_const B) (ae_of_all _ fun y ↦ ?_)
      dsimp only [tentApprox2D]
      exact continuous_finsetSum _ fun k₁ _ ↦ continuous_finsetSum _ fun k₂ _ ↦
        ((continuous_tentD m k₁).const_mul _).mul_const _
    exact hcont.aestronglyMeasurable
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ B * (X r ω).real Set.univ) houter_am
    (integrable_const _)
    (fun m ↦ ae_of_all _ fun x ↦ by
      refine (norm_integral_le_of_norm_le (integrable_const B) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; exact abs_tentApprox2D_le hB m (x, y))).trans_eq ?_
      rw [integral_const, smul_eq_mul, mul_comm])
    (ae_of_all _ hinner_lim)

/-- Product integrability of `(r, ω) ↦ ∫∫ F(x, y) dX_r dX_r` on `Ioc a b × Ω` for any
continuous bounded kernel `F`. -/
theorem IsSuperprocessMartingaleSolution.integrable_doubleIntegral_prod
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X)
    {F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : Continuous F) (hB : ∃ B, ∀ p, |F p| ≤ B) (a b : ℝ≥0) :
    Integrable (fun p : ℝ≥0 × Ω ↦ ∫ x, (∫ y, F (x, y) ∂(X p.1 p.2)) ∂(X p.1 p.2))
      ((nnvolume.restrict (Ioc a b)).prod P) := by
  have : IsProbabilityMeasure P := hX.1
  have : IsFiniteMeasure (nnvolume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  obtain ⟨B, hB⟩ := hB
  have hB_nn : 0 ≤ B := (abs_nonneg (F (0, 0))).trans (hB (0, 0))
  have hY_am : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).real Set.univ)
      ((nnvolume.restrict (Ioc a b)).prod P) := by
    have h1 := aestronglyMeasurable_uncurry_of_ae_continuous (μt := nnvolume.restrict (Ioc a b))
      (fun t ↦ (((hX.2.2.2.2.1 (fun _ ↦ 1) measurable_const
        ⟨1, fun _ ↦ by norm_num⟩).1 t).mono (ℱ.le t) le_rfl).stronglyMeasurable)
      (ae_of_all P (hX.2.2.2.2.2.1 (fun _ ↦ 1) continuous_const ⟨1, fun _ ↦ by norm_num⟩))
    have heq : (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).real Set.univ) =
        fun p ↦ measurePairing (fun _ ↦ 1) (X p.1 p.2) := by
      ext ⟨r, ω⟩; simp [measurePairing_apply]
    rwa [heq]
  have hY2_am : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ ((X p.1 p.2).real Set.univ) ^ 2)
      ((nnvolume.restrict (Ioc a b)).prod P) := hY_am.pow 2
  have hY2_int : Integrable (fun p : ℝ≥0 × Ω ↦ ((X p.1 p.2).real Set.univ) ^ 2)
      ((nnvolume.restrict (Ioc a b)).prod P) := by
    refine (integrable_prod_iff hY2_am).mpr ⟨ae_of_all _ fun r ↦ ?_, ?_⟩
    · have hmem := (hX.2.2.2.2.1 (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by norm_num⟩).2 r
      have heq : (fun ω ↦ ((X r ω).real Set.univ) ^ 2) =
          fun ω ↦ (measurePairing (fun _ ↦ 1) (X r ω)) ^ 2 := by
        ext ω; simp [measurePairing_apply]
      rw [heq]; exact hmem.integrable_sq
    · have hbound : ∀ r ∈ Ioc a b,
          ∫ ω, ‖((X r ω).real Set.univ) ^ 2‖ ∂P ≤ ∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P :=
        fun r hr ↦ by
          have hnorm : (fun ω ↦ ‖((X r ω).real Set.univ) ^ 2‖) =
              fun ω ↦ ((X r ω).real Set.univ) ^ 2 := by
            ext ω; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          rw [hnorm]
          exact hX.integral_totalMass_sq_le hr.2
      refine (integrable_const (∫ ω, ((X b ω).real Set.univ) ^ 2 ∂P)).mono'
        hY2_am.norm.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact hbound r hr
  refine (hY2_int.const_mul B).mono'
    (hX.aestronglyMeasurable_doubleIntegral_uncurry hF ⟨B, hB⟩) (ae_of_all _ fun ⟨r, ω⟩ ↦ ?_)
  have : IsFiniteMeasure (X r ω) := hX.2.2.1 r ω
  refine (norm_integral_le_of_norm_le (integrable_const (B * (X r ω).real Set.univ))
    (ae_of_all _ fun x ↦ ?_)).trans_eq ?_
  · refine (norm_integral_le_of_norm_le (integrable_const B)
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hB (x, y))).trans_eq ?_
    rw [integral_const, smul_eq_mul, mul_comm]
  · rw [integral_const, smul_eq_mul]; ring

/-- Time-integrated covariance approximation error between `g` and the finite-rank kernel
`∑ i, h i x * h i y` along a measure-valued process `X`. -/
noncomputable def covApproxErr
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    {N : ℕ} (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (a b : ℝ≥0) : ℝ :=
  ∫ r in Ioc a b, (∫ ω, ∫ x, (∫ y,
    |g (x, y) - ∑ i : Fin (N + 1), h i x * h i y| ∂(X r ω)) ∂(X r ω) ∂P) ∂nnvolume

lemma covApproxErr_def
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    {N : ℕ} (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (a b : ℝ≥0) :
    covApproxErr g h X P a b =
      ∫ r in Ioc a b, (∫ ω, ∫ x, (∫ y,
        |g (x, y) - ∑ i : Fin (N + 1), h i x * h i y| ∂(X r ω)) ∂(X r ω) ∂P) ∂nnvolume := rfl

@[simp] lemma covApproxErr_self
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    {N : ℕ} (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (a : ℝ≥0) :
    covApproxErr g h X P a a = 0 := by
  simp [covApproxErr]

lemma covApproxErr_nonneg
    (g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    {N : ℕ} (h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ)
    (X : ℝ≥0 → Ω → Measure (EuclideanSpace ℝ (Fin d))) (P : Measure Ω)
    (a b : ℝ≥0) :
    0 ≤ covApproxErr g h X P a b :=
  setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _

/-- Additivity of `covApproxErr` across any monotone partition `t 0 ≤ t 1 ≤ ... ≤ t n`. -/
theorem IsSuperprocessMartingaleSolution.covApproxErr_sum_partition
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) (hg : IsEnvironmentCovariance g)
    {N : ℕ} {h : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_cont : ∀ i, Continuous (h i)) (hh_bdd : ∀ i, ∃ C, ∀ x, |h i x| ≤ C)
    {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ) :
    ∑ j : Fin n, covApproxErr g h X P (t j.1) (t (j.1 + 1)) =
      covApproxErr g h X P (t 0) (t n) := by
  have : IsProbabilityMeasure P := hX.1
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ |g p - ∑ i : Fin (N + 1), h i p.1 * h i p.2|
  have hF_cont : Continuous F :=
    continuous_abs.comp (hg.1.sub (continuous_finsetSum _ fun i _ ↦
      ((hh_cont i).comp continuous_fst).mul ((hh_cont i).comp continuous_snd)))
  have hF_bdd : ∃ B, ∀ p, |F p| ≤ B := by
    obtain ⟨C_g, hCg⟩ := hg.2.1
    choose M hM using hh_bdd
    refine ⟨max C_g 0 + ∑ i : Fin (N + 1), (max (M i) 0) ^ 2, fun p ↦ ?_⟩
    rw [abs_abs]
    refine (abs_sub _ _).trans (add_le_add ((hCg p).trans (le_max_left _ _)) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, sq]
    exact mul_le_mul ((hM i p.1).trans (le_max_left _ _)) ((hM i p.2).trans (le_max_left _ _))
      (abs_nonneg _) (le_max_right _ _)
  let φ : ℝ≥0 → ℝ := fun r ↦ ∫ ω, ∫ x, (∫ y, F (x, y) ∂(X r ω)) ∂(X r ω) ∂P
  have hφ_int : ∀ k : ℕ, IntegrableOn φ (Ioc (t 0) (t k)) nnvolume := fun k ↦
    (hX.integrable_doubleIntegral_prod hF_cont hF_bdd (t 0) (t k)).integral_prod_left
  induction n with
  | zero => simp [covApproxErr]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    simp only [covApproxErr_def]
    have hdisj : Disjoint (Ioc (t 0) (t m)) (Ioc (t m) (t (m + 1))) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
    have h1 : IntegrableOn φ (Ioc (t 0) (t m)) nnvolume := hφ_int m
    have h2 : IntegrableOn φ (Ioc (t m) (t (m + 1))) nnvolume :=
      (hφ_int (m + 1)).mono_set (Ioc_subset_Ioc (ht (Nat.zero_le m)) le_rfl)
    rw [← setIntegral_union hdisj measurableSet_Ioc h1 h2,
      Ioc_union_Ioc_eq_Ioc (ht (Nat.zero_le m)) (ht (Nat.le_succ m))]

/-- Measurable bounded-mass events `E K := {dyadicSup a b Y b ≤ K}` and dominated-convergence
decay of the quadratic total-mass tail integral over `(E K)ᶜ`. -/
theorem IsSuperprocessMartingaleSolution.dyadicSup_totalMass_props
    (hX : IsSuperprocessMartingaleSolution ℱ P μ g X) {C_g : ℝ} (hCg_nn : 0 ≤ C_g)
    {a b : ℝ≥0} (hab : a < b) :
    let Y : ℝ≥0 → Ω → ℝ := fun r ω ↦ (X r ω).real Set.univ
    let S : Ω → ℝ := fun ω ↦ (dyadicSup a b Y b ω).toReal
    let E : ℕ → Set Ω := fun K ↦ {ω | dyadicSup a b Y b ω ≤ ENNReal.ofReal (K : ℝ)}
    (∀ K : ℕ, MeasurableSet (E K)) ∧
    Integrable (fun ω ↦ S ω + C_g * (S ω) ^ 2) P ∧
    (∀ᵐ ω ∂P, ∀ r ∈ Icc a b, (X r ω).real Set.univ ≤ S ω) ∧
    (∀ K : ℕ, ∀ᵐ ω ∂P, ω ∈ E K → ∀ r ∈ Icc a b, (X r ω).real Set.univ ≤ (K : ℝ)) ∧
    Tendsto (fun K : ℕ ↦ ∫ ω in (E K)ᶜ, (S ω + C_g * (S ω) ^ 2) ∂P) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hX.1
  let Y : ℝ≥0 → Ω → ℝ := fun r ω ↦ (X r ω).real Set.univ
  let S : Ω → ℝ := fun ω ↦ (dyadicSup a b Y b ω).toReal
  let E : ℕ → Set Ω := fun K ↦ {ω | dyadicSup a b Y b ω ≤ ENNReal.ofReal (K : ℝ)}
  have hY_eq : ∀ r ω, Y r ω = measurePairing (fun _ ↦ 1) (X r ω) := fun r ω ↦ by
    dsimp only [Y]; simp [measurePairing_apply]
  have hY_ad : ∀ r ∈ Icc a b, StronglyMeasurable[ℱ r] (Y r) := fun r _ ↦ by
    have h := (hX.2.2.2.2.1 (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by norm_num⟩).1 r
    have heq : Y r = fun ω ↦ measurePairing (fun _ ↦ 1) (X r ω) := funext (hY_eq r)
    rw [heq]; exact h.stronglyMeasurable
  have hY_ce : ∀ s t, a ≤ s → s ≤ t → t ≤ b → P[Y t | ℱ s] =ᵐ[P] Y s := fun s t _ hst _ ↦ by
    have hmart := (hX.2.2.2.2.2.2 (fun _ ↦ 1) (isBoundedC2_one d)).1
    have hΔ0 : Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) = 0 :=
      InnerProductSpace.laplacian_const
    have hM_eq : ∀ r, ∀ᵐ ω ∂P,
        superprocessTestMartingale X (fun _ ↦ 1) r ω = Y r ω - μ.real Set.univ := fun r ↦ by
      filter_upwards [hX.2.2.2.1] with ω h0
      rw [superprocessTestMartingale_def, h0, hΔ0]
      simp [measurePairing_apply, Y]
    have hY_add : Y t =ᵐ[P]
        superprocessTestMartingale X (fun _ ↦ 1) t + fun _ ↦ μ.real Set.univ := by
      filter_upwards [hM_eq t] with ω hω
      simp only [Pi.add_apply, hω]; ring
    have hce_eq : P[Y t | ℱ s] =ᵐ[P]
        P[superprocessTestMartingale X (fun _ ↦ 1) t + fun _ ↦ μ.real Set.univ | ℱ s] :=
      condExp_congr_ae hY_add
    have hce_M : P[superprocessTestMartingale X (fun _ ↦ 1) t | ℱ s] =ᵐ[P]
        superprocessTestMartingale X (fun _ ↦ 1) s := hmart.2 s t hst
    have hce_add := condExp_add (hmart.integrable t) (integrable_const (μ.real Set.univ)) (ℱ s)
    have hce_c : P[fun _ : Ω ↦ μ.real Set.univ | ℱ s] =ᵐ[P] fun _ ↦ μ.real Set.univ := by
      rw [condExp_const (ℱ.le s)]
    filter_upwards [hce_eq, hce_add, hce_M, hce_c, hM_eq s] with ω h0 h1 h2 h3 h4
    rw [h0, h1, Pi.add_apply, h2, h3, h4]; ring
  have hYb_L2 : MemLp (Y b) 2 P := by
    have h := (hX.2.2.2.2.1 (fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by norm_num⟩).2 b
    have heq : Y b = fun ω ↦ measurePairing (fun _ ↦ 1) (X b ω) := funext (hY_eq b)
    rwa [heq]
  have hsup_meas : Measurable (dyadicSup a b Y b) :=
    (measurable_dyadicSup hY_ad hab.le b).mono (ℱ.le b) le_rfl
  have hE_meas : ∀ K : ℕ, MeasurableSet (E K) := fun K ↦
    measurableSet_le hsup_meas measurable_const
  have hlint_lt : ∫⁻ ω, (dyadicSup a b Y b ω) ^ 2 ∂P < ⊤ :=
    (lintegral_sq_dyadicSup_le hab.le hY_ad hY_ce hYb_L2).trans_lt ENNReal.ofReal_lt_top
  have hsup_lt_top : ∀ᵐ ω ∂P, dyadicSup a b Y b ω < ⊤ := by
    filter_upwards [ae_lt_top (hsup_meas.pow_const 2) hlint_lt.ne] with ω hω
    by_contra htop
    push Not at htop
    rw [top_le_iff.mp htop] at hω
    simp at hω
  have hS_L2 : MemLp S 2 P := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hsup_meas.ennreal_toReal.aestronglyMeasurable]
    have hpow : ∫⁻ ω, ‖S ω‖ₑ ^ (2 : ℝ) ∂P = ∫⁻ ω, (dyadicSup a b Y b ω) ^ 2 ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hsup_lt_top] with ω hω
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω.ne,
        ENNReal.rpow_two]
    rw [ENNReal.toReal_ofNat, hpow]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlint_lt.ne
  have hdom_int : Integrable (fun ω ↦ S ω + C_g * (S ω) ^ 2) P :=
    (hS_L2.integrable one_le_two).add (hS_L2.integrable_sq.const_mul C_g)
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun r : ℝ≥0 ↦ Y r ω) := by
    have h := ae_of_all P (hX.2.2.2.2.2.1 (fun _ ↦ 1) continuous_const ⟨1, fun _ ↦ by norm_num⟩)
    filter_upwards [h] with ω hω
    have heq : (fun r : ℝ≥0 ↦ Y r ω) = fun r ↦ measurePairing (fun _ ↦ 1) (X r ω) :=
      funext fun r ↦ hY_eq r ω
    rwa [heq]
  have hle_S : ∀ᵐ ω ∂P, ∀ r ∈ Icc a b, (X r ω).real Set.univ ≤ S ω := by
    filter_upwards [hY_cont, hsup_lt_top] with ω hcont hfin r hr
    have hsup : dyadicSup a b Y b ω ≤ ENNReal.ofReal (S ω) := by
      rw [ENNReal.ofReal_toReal hfin.ne]
    have habs := abs_le_of_dyadicSup_le hab hcont ⟨hab.le, le_rfl⟩ ENNReal.toReal_nonneg hsup hr
    exact (le_abs_self _).trans habs
  have hle_K : ∀ K : ℕ, ∀ᵐ ω ∂P, ω ∈ E K → ∀ r ∈ Icc a b, (X r ω).real Set.univ ≤ (K : ℝ) :=
    fun K ↦ by
      filter_upwards [hY_cont] with ω hcont hmem r hr
      have habs := abs_le_of_dyadicSup_le hab hcont ⟨hab.le, le_rfl⟩ (Nat.cast_nonneg K) hmem hr
      exact (le_abs_self _).trans habs
  have htend : Tendsto (fun K : ℕ ↦ ∫ ω in (E K)ᶜ, (S ω + C_g * (S ω) ^ 2) ∂P) atTop (𝓝 0) := by
    have hrew : ∀ K : ℕ, ∫ ω in (E K)ᶜ, (S ω + C_g * (S ω) ^ 2) ∂P =
        ∫ ω, (E K)ᶜ.indicator (fun ω ↦ S ω + C_g * (S ω) ^ 2) ω ∂P := fun K ↦
      (integral_indicator (hE_meas K).compl).symm
    simp_rw [hrew]
    rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P by simp]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ S ω + C_g * (S ω) ^ 2)
      (fun K ↦ hdom_int.aestronglyMeasurable.indicator (hE_meas K).compl) hdom_int
      (fun K ↦ ae_of_all _ fun ω ↦ ?_) ?_
    · have hnn : 0 ≤ S ω + C_g * (S ω) ^ 2 := by
        have : 0 ≤ S ω := ENNReal.toReal_nonneg; positivity
      by_cases hmem : ω ∈ (E K)ᶜ
      · simp only [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_of_nonneg hnn, le_rfl]
      · simp only [Set.indicator_of_notMem hmem, norm_zero]; exact hnn
    · filter_upwards [hsup_lt_top] with ω hfin
      obtain ⟨K₀, hK₀⟩ := exists_nat_ge (S ω)
      refine tendsto_atTop_of_eventually_const (i₀ := K₀) fun K hK ↦ ?_
      have hmem : ω ∈ E K := by
        change dyadicSup a b Y b ω ≤ ENNReal.ofReal (K : ℝ)
        rw [← ENNReal.ofReal_toReal hfin.ne]
        exact ENNReal.ofReal_le_ofReal (hK₀.trans (Nat.cast_le.mpr hK))
      exact Set.indicator_of_notMem (by simp [hmem]) _
  exact ⟨hE_meas, hdom_int, hle_S, hle_K, htend⟩

end KernelAndMaximal

end ProbabilityTheory
