module

public import PaperLib.Probability.RandomWalk.HalfSpacePoisson.HittingTime
public import PaperLib.Probability.RandomWalk.HalfSpacePoisson.PoissonKernel
public import PaperLib.Probability.RandomWalk.HalfSpacePoisson.Unimodal

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Embedded-Walk Decomposition and `O(1/z)` Gradient Decay of the Half-Space Poisson Kernel

This module connects the recursive `d`-dimensional half-space Poisson kernel
`halfSpacePoissonKernel d z x` (`d ≥ 2`) to the two-sided geometric convolution powers
`twoSidedGeomPow d m` via an exact negative-binomial / embedded-walk decomposition along any
horizontal coordinate `i : Fin (d - 1)`. Combining the `O(m⁻¹/²)` total-variation decay of
`twoSidedGeomPow d m` (`Unimodal.lean`) with the `O(1/z)` inverse-square-root hitting-time
moment bound (`HittingTime.lean`) yields the uniform `O(1/z)` `ℓ¹`-gradient decay of
`halfSpacePoissonKernel d`.

## Main declarations

- `PaperLib.ProbabilityTheory.embeddedHitProb`: recursive hitting probability `E_{d, i}^{(m)}(z, y)`
  for the embedded `(d - 1)`-dimensional random walk omitting steps along horizontal coordinate `i`.
- `PaperLib.ProbabilityTheory.embeddedHitProb_nonneg`,
  `PaperLib.ProbabilityTheory.embeddedHitProb_eq_zero_of_apply_ne`.
- `PaperLib.ProbabilityTheory.halfSpacePoissonKernel_eq_tsum_embedded`: exact embedded-walk
  decomposition `P_d(z, x) = ∑' m : ℕ, E_{d, i}^{(m)}(z, update x i 0) * twoSidedGeomPow d m (x i)`
  for `z ≥ 1`.
- `PaperLib.ProbabilityTheory.halfSpacePoissonGradConst`,
  `PaperLib.ProbabilityTheory.halfSpacePoissonGradConst_def`,
  `PaperLib.ProbabilityTheory.halfSpacePoissonGradConst_pos`: explicit constant
  `2 * twoSidedGeomPeakConst d * hittingTimeInvSqrtConst`.
- `PaperLib.ProbabilityTheory.halfSpacePoissonKernel_grad_l1_summable`: summability of horizontal
  discrete differences `|P_d(z, x) - P_d(z, x - e_i)|`.
- `PaperLib.ProbabilityTheory.halfSpacePoissonKernel_grad_l1_le`: explicit uniform bound
  `z * ∑' x, |P_d(z, x) - P_d(z, x - e_i)| ≤ halfSpacePoissonGradConst d` for all `z ≥ 1`.
- `PaperLib.ProbabilityTheory.halfSpacePoissonKernel_grad_l1_bound`: existential `O(1/z)`
  `ℓ¹`-gradient decay theorem (`∃ C > 0, ∀ z ≥ 1, ∀ i, ...`).
- `PaperLib.ProbabilityTheory.halfSpacePoissonKernel_grad_add_l1_le`: forward-difference variant.
- `PaperLib.ProbabilityTheory.halfSpacePoissonKernel_grad_sSup_le`: `BddAbove` and `sSup` bound
  over `z ≥ 1`.
- Witness: `PaperLib.ProbabilityTheory.embeddedHitProb_two_one_one_zero`.

## References

- K. Uchiyama, *Green's Functions for Random Walks on $\mathbb{Z}^N$*, Proc. London Math. Soc.
  77 (1998), 215–240. DOI `10.1112/s0024611598000458`.
- G. F. Lawler, *Intersections of Random Walks*, Probability and its Applications,
  Birkhäuser (1991). DOI `10.1007/978-1-4612-0771-9`.
-/

public section

open Filter Topology
open scoped BigOperators

namespace PaperLib.ProbabilityTheory

/-! ### 1D Simple Random Walk Bridge to `twoSidedGeomPow` -/

section OneDimWalkBridge

private noncomputable def srw1D : ℕ → ℤ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => (1 / 2 : ℝ) * (srw1D n (k + 1) + srw1D n (k - 1))

private lemma srw1D_nonneg : ∀ n k, 0 ≤ srw1D n k
  | 0, k => by simp only [srw1D]; split_ifs <;> norm_num
  | n + 1, k => by simp only [srw1D]; linarith [srw1D_nonneg n (k + 1), srw1D_nonneg n (k - 1)]

private lemma srw1D_eq_zero_of_lt : ∀ n (k : ℤ), n < k.natAbs → srw1D n k = 0
  | 0, k, hk => by
    have hne : k ≠ 0 := by omega
    simp [srw1D, hne]
  | n + 1, k, hk => by
    simp only [srw1D]
    rw [srw1D_eq_zero_of_lt n (k + 1) (by omega), srw1D_eq_zero_of_lt n (k - 1) (by omega)]
    ring

private lemma summable_srw1D (n : ℕ) : Summable (srw1D n) :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(n : ℤ)) (n : ℤ)) fun k hk ↦ by
    apply srw1D_eq_zero_of_lt
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    omega

private lemma tsum_srw1D (n : ℕ) : ∑' k : ℤ, srw1D n k = 1 := by
  induction n with
  | zero => simp [srw1D]
  | succ n ih =>
    simp only [srw1D]
    have h1 : Summable (fun k : ℤ ↦ srw1D n (k + 1)) :=
      (summable_srw1D n).comp_injective fun a b h ↦ by omega
    have h2 : Summable (fun k : ℤ ↦ srw1D n (k - 1)) :=
      (summable_srw1D n).comp_injective fun a b h ↦ by omega
    have heq1 : (∑' k : ℤ, srw1D n (k + 1)) = ∑' k : ℤ, srw1D n k :=
      Eq.trans (tsum_congr fun _ ↦ rfl) ((Equiv.addRight (1 : ℤ)).tsum_eq (srw1D n))
    have heq2 : (∑' k : ℤ, srw1D n (k - 1)) = ∑' k : ℤ, srw1D n k :=
      Eq.trans (tsum_congr fun _ ↦ rfl) ((Equiv.subRight (1 : ℤ)).tsum_eq (srw1D n))
    rw [tsum_mul_left, h1.tsum_add h2, heq1, heq2, ih]; ring

private lemma srw1D_le_one (n : ℕ) (k : ℤ) : srw1D n k ≤ 1 := by
  rw [← tsum_srw1D n]
  exact (summable_srw1D n).le_tsum k fun _ _ ↦ srw1D_nonneg n _

private lemma intConv_srw1D :
    ∀ a b : ℕ, ∀ k : ℤ, intConv (srw1D a) (srw1D b) k = srw1D (a + b) k := by
  intro a; induction a with
  | zero => intro b k; simp [srw1D, intConv_delta_left]
  | succ a ih =>
    intro b k
    rw [intConv_apply]
    have h1 : Summable (fun y : ℤ ↦ srw1D a (y + 1) * srw1D b (k - y)) :=
      summable_of_ne_finset_zero (s := Finset.Icc (-(a + 1 : ℤ)) (a + 1 : ℤ)) fun y hy ↦ by
        rw [srw1D_eq_zero_of_lt a (y + 1)
          (by simp only [Finset.mem_Icc, not_and_or, not_le] at hy; omega), zero_mul]
    have h2 : Summable (fun y : ℤ ↦ srw1D a (y - 1) * srw1D b (k - y)) :=
      summable_of_ne_finset_zero (s := Finset.Icc (-(a + 1 : ℤ)) (a + 1 : ℤ)) fun y hy ↦ by
        rw [srw1D_eq_zero_of_lt a (y - 1)
          (by simp only [Finset.mem_Icc, not_and_or, not_le] at hy; omega), zero_mul]
    have heq : (fun y : ℤ ↦ srw1D (a + 1) y * srw1D b (k - y)) =
        fun y ↦ (1 / 2 : ℝ) * (srw1D a (y + 1) * srw1D b (k - y) +
          srw1D a (y - 1) * srw1D b (k - y)) :=
      funext fun y ↦ by simp only [srw1D]; ring
    rw [heq, tsum_mul_left, h1.tsum_add h2]
    have hs1 : ∑' y : ℤ, srw1D a (y + 1) * srw1D b (k - y) =
        intConv (srw1D a) (srw1D b) (k + 1) := by
      rw [intConv_apply]
      refine Eq.trans ?_ ((Equiv.addRight (1 : ℤ)).tsum_eq
        (fun y : ℤ ↦ srw1D a y * srw1D b (k + 1 - y)))
      exact tsum_congr fun y ↦ by
        change srw1D a (y + 1) * srw1D b (k - y) = srw1D a (y + 1) * srw1D b (k + 1 - (y + 1))
        ring_nf
    have hs2 : ∑' y : ℤ, srw1D a (y - 1) * srw1D b (k - y) =
        intConv (srw1D a) (srw1D b) (k - 1) := by
      rw [intConv_apply]
      refine Eq.trans ?_ ((Equiv.subRight (1 : ℤ)).tsum_eq
        (fun y : ℤ ↦ srw1D a y * srw1D b (k - 1 - y)))
      exact tsum_congr fun y ↦ by
        change srw1D a (y - 1) * srw1D b (k - y) = srw1D a (y - 1) * srw1D b (k - 1 - (y - 1))
        ring_nf
    rw [hs1, hs2, ih b (k + 1), ih b (k - 1), Nat.succ_add]; rfl

private def diagEquivGrad : ℕ × ℕ ≃ Σ n : ℕ, Fin (n + 1) where
  toFun q := ⟨q.1 + q.2, ⟨q.1, by omega⟩⟩
  invFun s := (s.2.1, s.1 - s.2.1)
  left_inv q := by ext <;> simp
  right_inv s := by
    rcases s with ⟨n, ⟨k, hk⟩⟩
    have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
    have hsum : k + (n - k) = n := Nat.add_sub_of_le hkn
    refine Sigma.ext hsum ?_
    exact (Fin.heq_ext_iff (congrArg (· + 1) hsum)).mpr rfl

private lemma twoSidedGeom_eq_tsum_srw1D {d : ℕ} (hd : 2 ≤ d) (k : ℤ) :
    ∑' g : ℕ, (((d : ℝ) - 1) / (d : ℝ)) * (1 / (d : ℝ)) ^ g * srw1D g k =
      twoSidedGeom d k := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hq_nn : (0 : ℝ) ≤ ((d : ℝ) - 1) / (d : ℝ) := div_nonneg hd1_pos.le hd_pos.le
  have hq_lt : (1 : ℝ) / (d : ℝ) < 1 := by rw [div_lt_one hd_pos]; linarith
  have hsum : ∀ x : ℤ, Summable (fun g : ℕ ↦
      (((d : ℝ) - 1) / (d : ℝ)) * (1 / (d : ℝ)) ^ g * srw1D g x) := fun x ↦
    ((summable_geometric_of_lt_one (by positivity) hq_lt).mul_left
        (((d : ℝ) - 1) / (d : ℝ))).of_nonneg_of_le
      (fun g ↦ mul_nonneg (mul_nonneg hq_nn (by positivity)) (srw1D_nonneg g x))
      (fun g ↦ mul_le_of_le_one_right (mul_nonneg hq_nn (by positivity)) (srw1D_le_one g x))
  set h : ℤ → ℝ := fun x ↦
    ∑' g : ℕ, (((d : ℝ) - 1) / (d : ℝ)) * (1 / (d : ℝ)) ^ g * srw1D g x
  have hh_rec : ∀ x : ℤ, h x = (if x = 0 then ((d : ℝ) - 1) / (d : ℝ) else 0) +
      (1 / (2 * (d : ℝ))) * (h (x + 1) + h (x - 1)) := fun x ↦ by
    change ∑' g : ℕ, _ = _
    rw [(hsum x).tsum_eq_zero_add]
    have h0 : (((d : ℝ) - 1) / (d : ℝ)) * (1 / (d : ℝ)) ^ 0 * srw1D 0 x =
        if x = 0 then ((d : ℝ) - 1) / (d : ℝ) else 0 := by
      simp only [pow_zero, mul_one, srw1D]; split_ifs <;> ring
    rw [h0]; congr 1
    have hshift : (fun g : ℕ ↦
        (((d : ℝ) - 1) / (d : ℝ)) * (1 / (d : ℝ)) ^ (g + 1) * srw1D (g + 1) x) =
      fun g ↦ (1 / (2 * (d : ℝ))) *
        ((((d : ℝ) - 1) / (d : ℝ)) * (1 / (d : ℝ)) ^ g * srw1D g (x + 1) +
          (((d : ℝ) - 1) / (d : ℝ)) * (1 / (d : ℝ)) ^ g * srw1D g (x - 1)) :=
      funext fun g ↦ by simp only [srw1D, pow_succ]; ring
    rw [hshift, tsum_mul_left, (hsum (x + 1)).tsum_add (hsum (x - 1))]
  have hg_rec : ∀ x : ℤ, twoSidedGeom d x = (if x = 0 then ((d : ℝ) - 1) / (d : ℝ) else 0) +
      (1 / (2 * (d : ℝ))) * (twoSidedGeom d (x + 1) + twoSidedGeom d (x - 1)) := fun x ↦ by
    have hrec := twoSidedGeom_recurrence hd x
    have h2d : 2 * (d : ℝ) ≠ 0 := by positivity
    split_ifs at hrec ⊢ <;> (field_simp [h2d]; linarith)
  have hh_bd : ∀ x : ℤ, |h x| ≤ 1 := fun x ↦ by
    have hnn : 0 ≤ h x := tsum_nonneg fun g ↦
      mul_nonneg (mul_nonneg hq_nn (by positivity)) (srw1D_nonneg g x)
    rw [abs_of_nonneg hnn]
    have h1 := summable_negBinom_and_tsum (p := ((d : ℝ) - 1) / (d : ℝ))
      (div_pos hd1_pos hd_pos) (by rw [div_le_one hd_pos]; linarith) 0
    have hsub : 1 - ((d : ℝ) - 1) / (d : ℝ) = 1 / (d : ℝ) := by field_simp [hd_pos.ne']; ring
    have hle : ∑' g : ℕ, (((d : ℝ) - 1) / (d : ℝ)) * (1 / (d : ℝ)) ^ g * srw1D g x ≤
        ∑' g : ℕ, (((d : ℝ) - 1) / (d : ℝ)) * (1 / (d : ℝ)) ^ g :=
      (hsum x).tsum_le_tsum
        (fun g ↦ mul_le_of_le_one_right (mul_nonneg hq_nn (by positivity)) (srw1D_le_one g x))
        ((summable_geometric_of_lt_one (by positivity) hq_lt).mul_left _)
    refine hle.trans_eq ?_
    simpa [hsub] using h1.2
  have hg_bd : ∀ x : ℤ, |twoSidedGeom d x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg ((isSymmUnimodal_twoSidedGeom hd).nonneg x), ← tsum_twoSidedGeom hd]
    exact (summable_twoSidedGeom hd).le_tsum x fun y _ ↦
      (isSymmUnimodal_twoSidedGeom hd).nonneg y
  set w : ℤ → ℝ := fun x ↦ h x - twoSidedGeom d x
  have hw_rec : ∀ x : ℤ, w x = (1 / (2 * (d : ℝ))) * (w (x + 1) + w (x - 1)) := fun x ↦ by
    dsimp [w]; linarith [hh_rec x, hg_rec x]
  have hw_pow : ∀ t : ℕ, ∀ x : ℤ, |w x| ≤ 2 / (d : ℝ) ^ t := by
    intro t; induction t with
    | zero =>
      intro x; simp only [pow_zero, div_one]
      exact (abs_sub _ _).trans (by linarith [hh_bd x, hg_bd x])
    | succ t ih =>
      intro x
      rw [hw_rec x, abs_mul, abs_of_nonneg (by positivity)]
      calc
        _ ≤ (1 / (2 * (d : ℝ))) * (|w (x + 1)| + |w (x - 1)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
        _ ≤ (1 / (2 * (d : ℝ))) * (2 / (d : ℝ) ^ t + 2 / (d : ℝ) ^ t) :=
          mul_le_mul_of_nonneg_left (add_le_add (ih _) (ih _)) (by positivity)
        _ = 2 / (d : ℝ) ^ (t + 1) := by rw [pow_succ]; field_simp [hd_pos.ne']; ring
  have hw0 : |w k| ≤ 0 := by
    have hlim : Tendsto (fun t : ℕ ↦ 2 / (d : ℝ) ^ t) atTop (nhds 0) := by
      have hinv : Tendsto (fun t : ℕ ↦ (1 / (d : ℝ)) ^ t) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt
      simpa [one_div, inv_pow, div_eq_mul_inv] using hinv.const_mul (2 : ℝ)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun t ↦ hw_pow t k
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hw0)

private lemma twoSidedGeomPow_eq_tsum_srw1D {d : ℕ} (hd : 2 ≤ d) :
    ∀ m : ℕ, ∀ k : ℤ,
      ∑' g : ℕ, ((g + m).choose g : ℝ) * (((d : ℝ) - 1) / (d : ℝ)) ^ (m + 1) *
        (1 / (d : ℝ)) ^ g * srw1D g k = twoSidedGeomPow d (m + 1) k := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set q : ℝ := ((d : ℝ) - 1) / (d : ℝ)
  have hq0 : 0 < q := by simp only [q]; exact div_pos (by linarith) hd_pos
  have hq1 : q ≤ 1 := by simp only [q]; rw [div_le_one hd_pos]; linarith
  have h1q : 1 - q = 1 / (d : ℝ) := by simp only [q]; field_simp [hd_pos.ne']; ring
  intro m; induction m with
  | zero =>
    intro k
    simpa [q, twoSidedGeomPow_one] using twoSidedGeom_eq_tsum_srw1D hd k
  | succ m ih =>
    intro k
    rw [twoSidedGeomPow_succ]
    have hnb_0 := (summable_negBinom_and_tsum hq0 hq1 0).1
    have hnb_m := (summable_negBinom_and_tsum hq0 hq1 m).1
    let c₀ : ℕ → ℝ := fun a ↦ q * (1 / (d : ℝ)) ^ a
    let cₘ : ℕ → ℝ := fun b ↦ ((b + m).choose b : ℝ) * q ^ (m + 1) * (1 / (d : ℝ)) ^ b
    have hc₀_sum : Summable c₀ := by simpa [c₀, h1q] using hnb_0
    have hcₘ_sum : Summable cₘ := by simpa [cₘ, h1q] using hnb_m
    have hc₀_nn : ∀ a, 0 ≤ c₀ a := fun a ↦ by dsimp [c₀]; positivity
    have hcₘ_nn : ∀ b, 0 ≤ cₘ b := fun b ↦ by dsimp [cₘ]; positivity
    let F : (ℕ × ℕ) × ℤ → ℝ := fun p ↦
      c₀ p.1.1 * cₘ p.1.2 * (srw1D p.1.1 p.2 * srw1D p.1.2 (k - p.2))
    have hF_nn : ∀ p, 0 ≤ F p := fun p ↦
      mul_nonneg (mul_nonneg (hc₀_nn _) (hcₘ_nn _))
        (mul_nonneg (srw1D_nonneg _ _) (srw1D_nonneg _ _))
    have hF_row_sum : ∀ ab : ℕ × ℕ, Summable (fun y : ℤ ↦ F (ab, y)) := fun ab ↦
      (summable_mul_sub_of_nonneg (summable_srw1D ab.1) (summable_srw1D ab.2)
        (srw1D_nonneg ab.1) (srw1D_nonneg ab.2) k).mul_left (c₀ ab.1 * cₘ ab.2)
    have hF_row_tsum : ∀ ab : ℕ × ℕ,
        ∑' y : ℤ, F (ab, y) = c₀ ab.1 * cₘ ab.2 * srw1D (ab.1 + ab.2) k := fun ab ↦ by
      dsimp [F]; rw [tsum_mul_left, ← intConv_apply, intConv_srw1D]
    have hprod_c : Summable (fun ab : ℕ × ℕ ↦ c₀ ab.1 * cₘ ab.2) :=
      Summable.mul_of_nonneg hc₀_sum hcₘ_sum hc₀_nn hcₘ_nn
    have hF_outer_val : Summable (fun ab : ℕ × ℕ ↦ c₀ ab.1 * cₘ ab.2 * srw1D (ab.1 + ab.2) k) :=
      hprod_c.of_nonneg_of_le
        (fun ab ↦ mul_nonneg (mul_nonneg (hc₀_nn _) (hcₘ_nn _)) (srw1D_nonneg _ _))
        (fun ab ↦ mul_le_of_le_one_right (mul_nonneg (hc₀_nn _) (hcₘ_nn _)) (srw1D_le_one _ _))
    have hF_outer : Summable (fun ab : ℕ × ℕ ↦ ∑' y : ℤ, F (ab, y)) :=
      hF_outer_val.congr fun ab ↦ (hF_row_tsum ab).symm
    have hF_sum : Summable F :=
      (summable_prod_of_nonneg hF_nn).mpr ⟨hF_row_sum, hF_outer⟩
    have hlhs : intConv (twoSidedGeom d) (twoSidedGeomPow d (m + 1)) k = ∑' p, F p := by
      have hswap : ∑' p : (ℕ × ℕ) × ℤ, F p = ∑' y : ℤ, ∑' ab : ℕ × ℕ, F (ab, y) := by
        refine Eq.trans ((Equiv.prodComm ℤ (ℕ × ℕ)).tsum_eq F).symm ?_
        exact Eq.trans (tsum_congr fun _ ↦ rfl) hF_sum.prod_symm.tsum_prod
      rw [intConv_apply, hswap]
      refine tsum_congr fun y ↦ ?_
      rw [← twoSidedGeom_eq_tsum_srw1D hd y, ← ih (k - y)]
      have h1 : Summable (fun a : ℕ ↦ c₀ a * srw1D a y) :=
        hc₀_sum.of_nonneg_of_le (fun a ↦ mul_nonneg (hc₀_nn a) (srw1D_nonneg a y))
          (fun a ↦ mul_le_of_le_one_right (hc₀_nn a) (srw1D_le_one a y))
      have h2 : Summable (fun b : ℕ ↦ cₘ b * srw1D b (k - y)) :=
        hcₘ_sum.of_nonneg_of_le (fun b ↦ mul_nonneg (hcₘ_nn b) (srw1D_nonneg b (k - y)))
          (fun b ↦ mul_le_of_le_one_right (hcₘ_nn b) (srw1D_le_one b (k - y)))
      have hp := Summable.mul_of_nonneg h1 h2
        (fun a ↦ mul_nonneg (hc₀_nn a) (srw1D_nonneg a y))
        (fun b ↦ mul_nonneg (hcₘ_nn b) (srw1D_nonneg b (k - y)))
      rw [h1.tsum_mul_tsum h2 hp]
      exact tsum_congr fun ab ↦ by dsimp [F, c₀, cₘ, q]; ring
    have hrhs : ∑' p, F p = ∑' g : ℕ, ((g + (m + 1)).choose g : ℝ) * q ^ (m + 2) *
        (1 / (d : ℝ)) ^ g * srw1D g k := by
      rw [hF_sum.tsum_prod]
      have htsum_eq : ∑' ab : ℕ × ℕ, ∑' y : ℤ, F (ab, y) =
          ∑' ab : ℕ × ℕ, c₀ ab.1 * cₘ ab.2 * srw1D (ab.1 + ab.2) k :=
        tsum_congr hF_row_tsum
      rw [htsum_eq]
      have hsig : Summable (fun s : Σ g : ℕ, Fin (g + 1) ↦
          c₀ s.2.1 * cₘ (s.1 - s.2.1) * srw1D (s.2.1 + (s.1 - s.2.1)) k) :=
        diagEquivGrad.symm.summable_iff.mpr hF_outer_val
      have hgroup : (∑' ab : ℕ × ℕ, c₀ ab.1 * cₘ ab.2 * srw1D (ab.1 + ab.2) k) =
          ∑' s : Σ g : ℕ, Fin (g + 1),
            c₀ s.2.1 * cₘ (s.1 - s.2.1) * srw1D (s.2.1 + (s.1 - s.2.1)) k :=
        Eq.trans (diagEquivGrad.symm.tsum_eq
          (fun ab : ℕ × ℕ ↦ c₀ ab.1 * cₘ ab.2 * srw1D (ab.1 + ab.2) k)).symm
          (tsum_congr fun _ ↦ rfl)
      rw [hgroup, hsig.tsum_sigma]
      refine tsum_congr fun g ↦ ?_
      rw [tsum_fintype]
      have hrange : (∑ j : Fin (g + 1), c₀ j.1 * cₘ (g - j.1) * srw1D (j.1 + (g - j.1)) k) =
          ∑ a ∈ Finset.range (g + 1), c₀ a * cₘ (g - a) * srw1D (a + (g - a)) k :=
        Fin.sum_univ_eq_sum_range (fun a ↦ c₀ a * cₘ (g - a) * srw1D (a + (g - a)) k) (g + 1)
      rw [hrange]
      have hterm : ∀ a ∈ Finset.range (g + 1),
          c₀ a * cₘ (g - a) * srw1D (a + (g - a)) k =
            ((g - a + m).choose (g - a) : ℝ) *
              (q ^ (m + 2) * (1 / (d : ℝ)) ^ g * srw1D g k) := by
        intro a ha
        have hag : a ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [Nat.add_sub_of_le hag]
        dsimp [c₀, cₘ]
        have hpow : (1 / (d : ℝ)) ^ a * (1 / (d : ℝ)) ^ (g - a) = (1 / (d : ℝ)) ^ g := by
          rw [← pow_add, Nat.add_sub_of_le hag]
        calc
          _ = ((g - a + m).choose (g - a) : ℝ) * ((q * q ^ (m + 1)) *
                ((1 / (d : ℝ)) ^ a * (1 / (d : ℝ)) ^ (g - a)) * srw1D g k) := by ring
          _ = _ := by rw [← pow_succ', hpow]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hrev : ∑ a ∈ Finset.range (g + 1), ((g - a + m).choose (g - a) : ℝ) =
          ∑ b ∈ Finset.range (g + 1), ((b + m).choose b : ℝ) := by
        rw [← Finset.sum_range_reflect (fun b ↦ ((b + m).choose b : ℝ)) (g + 1)]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [show g + 1 - 1 - a = g - a by omega]
      rw [hrev]
      have hhk : (∑ b ∈ Finset.range (g + 1), ((b + m).choose b : ℝ)) =
          ((g + m + 1).choose g : ℝ) := by exact_mod_cast sum_range_choose_hockey m g
      rw [hhk, show g + (m + 1) = g + m + 1 by omega]; ring
    rw [hlhs, hrhs]

end OneDimWalkBridge

/-! ### Embedded Walk Decomposition & Main `O(1/z)` Gradient Decay -/

section EmbeddedWalkAndGradDecay

private def latticeBoxGrad (k n : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)

private lemma mem_latticeBoxGrad_iff {k n : ℕ} {x : Fin k → ℤ} :
    x ∈ latticeBoxGrad k n ↔ ∀ j : Fin k, (x j).natAbs ≤ n := by
  simp only [latticeBoxGrad, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩

private lemma not_mem_latticeBoxGrad_shift {k n : ℕ} {x : Fin k → ℤ} {j₀ j : Fin k}
    (hj₀ : n + 1 < (x j₀).natAbs) (s : ℤ) (hs : s.natAbs ≤ 1) :
    x + Pi.single j s ∉ latticeBoxGrad k n := by
  rw [mem_latticeBoxGrad_iff]; push Not
  refine ⟨j₀, ?_⟩
  by_cases h : j₀ = j
  · subst h
    have hv : (x + (Pi.single j₀ s : Fin k → ℤ)) j₀ = x j₀ + s := by simp
    rw [hv]; omega
  · have hv : (x + (Pi.single j s : Fin k → ℤ)) j₀ = x j₀ := by simp [Pi.single_eq_of_ne h]
    rw [hv]; omega

/-- Embedded `(d - 1)`-dimensional hitting probability `E_{d, i}^{(m)}(z, y)` counting walks
that omit steps along coordinate `i`. -/
noncomputable def embeddedHitProb (d : ℕ) (i : Fin (d - 1)) :
    ℕ → ℕ → (Fin (d - 1) → ℤ) → ℝ
  | 0, 0, y => if y = 0 then 1 else 0
  | 0, _ + 1, _ => 0
  | _ + 1, 0, _ => 0
  | m + 1, z + 1, y =>
    (1 / (2 * ((d : ℝ) - 1))) *
      (embeddedHitProb d i m (z + 2) y + embeddedHitProb d i m z y +
        ∑ j ∈ Finset.univ.erase i, (embeddedHitProb d i m (z + 1) (y + Pi.single j 1) +
          embeddedHitProb d i m (z + 1) (y - Pi.single j 1)))

@[simp] theorem embeddedHitProb_zero_zero (d : ℕ) (i : Fin (d - 1)) (y : Fin (d - 1) → ℤ) :
    embeddedHitProb d i 0 0 y = if y = 0 then 1 else 0 := (rfl)

@[simp] theorem embeddedHitProb_zero_succ (d : ℕ) (i : Fin (d - 1)) (z : ℕ)
    (y : Fin (d - 1) → ℤ) : embeddedHitProb d i 0 (z + 1) y = 0 := (rfl)

@[simp] theorem embeddedHitProb_succ_zero (d : ℕ) (i : Fin (d - 1)) (m : ℕ)
    (y : Fin (d - 1) → ℤ) : embeddedHitProb d i (m + 1) 0 y = 0 := (rfl)

@[simp] theorem embeddedHitProb_succ_succ (d : ℕ) (i : Fin (d - 1)) (m z : ℕ)
    (y : Fin (d - 1) → ℤ) :
    embeddedHitProb d i (m + 1) (z + 1) y =
      (1 / (2 * ((d : ℝ) - 1))) *
        (embeddedHitProb d i m (z + 2) y + embeddedHitProb d i m z y +
          ∑ j ∈ Finset.univ.erase i, (embeddedHitProb d i m (z + 1) (y + Pi.single j 1) +
            embeddedHitProb d i m (z + 1) (y - Pi.single j 1))) := (rfl)

theorem embeddedHitProb_nonneg {d : ℕ} (hd : 2 ≤ d) (i : Fin (d - 1)) :
    ∀ m z (y : Fin (d - 1) → ℤ), 0 ≤ embeddedHitProb d i m z y := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  intro m; induction m with
  | zero =>
    intro z y; cases z with
    | zero => simp only [embeddedHitProb_zero_zero]; split_ifs <;> norm_num
    | succ z => simp
  | succ m ih =>
    intro z y; cases z with
    | zero => simp
    | succ z =>
      rw [embeddedHitProb_succ_succ]
      exact mul_nonneg (by positivity)
        (add_nonneg (add_nonneg (ih _ _) (ih _ _))
          (Finset.sum_nonneg fun _ _ ↦ add_nonneg (ih _ _) (ih _ _)))

theorem embeddedHitProb_eq_zero_of_apply_ne (d : ℕ) (i : Fin (d - 1)) :
    ∀ m z (y : Fin (d - 1) → ℤ), y i ≠ 0 → embeddedHitProb d i m z y = 0 := by
  intro m; induction m with
  | zero =>
    intro z y hy; cases z with
    | zero => simp [show y ≠ 0 from fun h ↦ hy (by subst h; rfl)]
    | succ z => simp
  | succ m ih =>
    intro z y hy; cases z with
    | zero => simp
    | succ z =>
      rw [embeddedHitProb_succ_succ, ih (z + 2) y hy, ih z y hy, zero_add, zero_add]
      have hsum : ∑ j ∈ Finset.univ.erase i,
          (embeddedHitProb d i m (z + 1) (y + Pi.single j 1) +
            embeddedHitProb d i m (z + 1) (y - Pi.single j 1)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          have hp : (y + (Pi.single j (1 : ℤ) : Fin (d - 1) → ℤ)) i ≠ 0 := by
            simpa [Pi.single_eq_of_ne hji] using hy
          have hm : (y - (Pi.single j (1 : ℤ) : Fin (d - 1) → ℤ)) i ≠ 0 := by
            simpa [Pi.single_eq_of_ne hji] using hy
          rw [ih (z + 1) _ hp, ih (z + 1) _ hm, add_zero]
      rw [hsum, mul_zero]

private lemma embeddedHitProb_eq_zero_of_not_mem_box (d : ℕ) (i : Fin (d - 1)) :
    ∀ m z (y : Fin (d - 1) → ℤ), y ∉ latticeBoxGrad (d - 1) m →
      embeddedHitProb d i m z y = 0 := by
  intro m; induction m with
  | zero =>
    intro z y hy
    rw [mem_latticeBoxGrad_iff] at hy; push Not at hy
    obtain ⟨j, hj⟩ := hy
    have hy0 : y ≠ 0 := fun h ↦ by subst h; simp at hj
    cases z <;> simp [hy0]
  | succ m ih =>
    intro z y hy; cases z with
    | zero => simp
    | succ z =>
      rw [mem_latticeBoxGrad_iff] at hy; push Not at hy
      obtain ⟨j₀, hj₀⟩ := hy
      have hbase : y ∉ latticeBoxGrad (d - 1) m := by
        rw [mem_latticeBoxGrad_iff]; push Not; exact ⟨j₀, by omega⟩
      rw [embeddedHitProb_succ_succ, ih (z + 2) y hbase, ih z y hbase, zero_add, zero_add]
      have hsum : ∑ j ∈ Finset.univ.erase i,
          (embeddedHitProb d i m (z + 1) (y + Pi.single j 1) +
            embeddedHitProb d i m (z + 1) (y - Pi.single j 1)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hp := not_mem_latticeBoxGrad_shift (j := j) hj₀ 1 (by decide)
          have hsub : y - Pi.single j (1 : ℤ) = y + Pi.single j (-1) := by
            ext l; by_cases hl : l = j <;> simp [hl]; omega
          have hm : y - Pi.single j (1 : ℤ) ∉ latticeBoxGrad (d - 1) m := by
            rw [hsub]; exact not_mem_latticeBoxGrad_shift (j := j) hj₀ (-1) (by decide)
          rw [ih (z + 1) _ hp, ih (z + 1) _ hm, add_zero]
      rw [hsum, mul_zero]

private lemma summable_embeddedHitProb_space (d : ℕ) (i : Fin (d - 1)) (m z : ℕ) :
    Summable (fun y : Fin (d - 1) → ℤ ↦ embeddedHitProb d i m z y) :=
  summable_of_ne_finset_zero (s := latticeBoxGrad (d - 1) m) fun y hy ↦
    embeddedHitProb_eq_zero_of_not_mem_box d i m z y hy

private lemma hittingProbStep_eq_sum_embedded {d : ℕ} (hd : 2 ≤ d) (i : Fin (d - 1)) :
    ∀ n z (x : Fin (d - 1) → ℤ),
      hittingProbStep d (n + 1) (z + 1) x =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (((d : ℝ) - 1) / (d : ℝ)) ^ (k + 1) *
          (1 / (d : ℝ)) ^ (n - k) * embeddedHitProb d i (k + 1) (z + 1) (Function.update x i 0) *
          srw1D (n - k) (x i) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  set q : ℝ := ((d : ℝ) - 1) / (d : ℝ)
  intro n; induction n with
  | zero =>
    intro z x
    rw [hittingProbStep_succ_succ]
    simp only [zero_add, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
      pow_one, Nat.sub_self, pow_zero, mul_one, embeddedHitProb_succ_succ,
      hittingProbStep_zero_succ, embeddedHitProb_zero_succ, Finset.sum_const_zero, add_zero]
    cases z with
    | zero =>
      simp only [hittingProbStep_zero_zero, embeddedHitProb_zero_zero, srw1D]
      have hiff : x = 0 ↔ Function.update x i 0 = 0 ∧ x i = 0 := by
        constructor
        · rintro rfl; simp
        · rintro ⟨hu, hi⟩; ext j; by_cases hj : j = i
          · subst hj; exact hi
          · simpa [Function.update_of_ne hj] using congrFun hu j
      by_cases hx : x = 0
      · subst hx
        simp only [Function.update_eq_self_iff, Pi.zero_apply, ↓reduceIte, mul_one]
        simp only [q]; field_simp [hd_pos.ne', hd1_pos.ne']
      · simp only [hx, ↓reduceIte, mul_zero]
        by_cases hu : Function.update x i 0 = 0
        · have hi : x i ≠ 0 := fun h ↦ hx (hiff.mpr ⟨hu, h⟩)
          simp [hu, hi]
        · simp [hu]
    | succ z => simp
  | succ n ih =>
    intro z x
    rw [hittingProbStep_succ_succ]
    have hsplit_j : ∑ j : Fin (d - 1), (hittingProbStep d (n + 1) (z + 1) (x + Pi.single j 1) +
        hittingProbStep d (n + 1) (z + 1) (x - Pi.single j 1)) =
      (hittingProbStep d (n + 1) (z + 1) (x + Pi.single i 1) +
        hittingProbStep d (n + 1) (z + 1) (x - Pi.single i 1)) +
      ∑ j ∈ Finset.univ.erase i, (hittingProbStep d (n + 1) (z + 1) (x + Pi.single j 1) +
        hittingProbStep d (n + 1) (z + 1) (x - Pi.single j 1)) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    rw [hsplit_j]
    have hz_term : hittingProbStep d (n + 1) z x =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * q ^ (k + 1) * (1 / (d : ℝ)) ^ (n - k) *
          embeddedHitProb d i (k + 1) z (Function.update x i 0) * srw1D (n - k) (x i) := by
      cases z with
      | zero => simp
      | succ m => exact ih m x
    have hupd_ne : ∀ j ∈ Finset.univ.erase i, ∀ s : ℤ,
        Function.update (x + (Pi.single j s : Fin (d - 1) → ℤ)) i 0 =
          Function.update x i 0 + Pi.single j s ∧
        (x + (Pi.single j s : Fin (d - 1) → ℤ)) i = x i := fun j hj s ↦ by
      have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      refine ⟨by ext l; by_cases hl : l = i <;> simp [hl, hji],
        by simp [Pi.single_eq_of_ne hji]⟩
    have hnon_i : (1 / (2 * (d : ℝ))) *
        (hittingProbStep d (n + 1) (z + 2) x + hittingProbStep d (n + 1) z x +
          ∑ j ∈ Finset.univ.erase i, (hittingProbStep d (n + 1) (z + 1) (x + Pi.single j 1) +
            hittingProbStep d (n + 1) (z + 1) (x - Pi.single j 1))) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          (q ^ ((k + 1) + 1) * (1 / (d : ℝ)) ^ (n + 1 - (k + 1)) *
            embeddedHitProb d i ((k + 1) + 1) (z + 1) (Function.update x i 0) *
            srw1D (n + 1 - (k + 1)) (x i)) := by
      rw [ih (z + 1) x, hz_term]
      have hjs : ∑ j ∈ Finset.univ.erase i,
          (hittingProbStep d (n + 1) (z + 1) (x + Pi.single j 1) +
            hittingProbStep d (n + 1) (z + 1) (x - Pi.single j 1)) =
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * q ^ (k + 1) * (1 / (d : ℝ)) ^ (n - k) *
            (∑ j ∈ Finset.univ.erase i,
              (embeddedHitProb d i (k + 1) (z + 1) (Function.update x i 0 + Pi.single j 1) +
                embeddedHitProb d i (k + 1) (z + 1) (Function.update x i 0 - Pi.single j 1))) *
            srw1D (n - k) (x i) := by
        have hstep : ∀ j ∈ Finset.univ.erase i,
            hittingProbStep d (n + 1) (z + 1) (x + Pi.single j 1) +
              hittingProbStep d (n + 1) (z + 1) (x - Pi.single j 1) =
            ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * q ^ (k + 1) * (1 / (d : ℝ)) ^ (n - k) *
              (embeddedHitProb d i (k + 1) (z + 1) (Function.update x i 0 + Pi.single j 1) +
                embeddedHitProb d i (k + 1) (z + 1) (Function.update x i 0 - Pi.single j 1)) *
              srw1D (n - k) (x i) := fun j hj ↦ by
          rw [ih z (x + Pi.single j 1), ih z (x - Pi.single j 1), ← Finset.sum_add_distrib]
          obtain ⟨hp1, hp2⟩ := hupd_ne j hj 1
          obtain ⟨hm1, hm2⟩ := hupd_ne j hj (-1)
          have hsub1 : x - (Pi.single j (1 : ℤ) : Fin (d - 1) → ℤ) =
              x + Pi.single j (-1) := by
            ext l; by_cases hl : l = j <;> simp [hl]; omega
          have hsub2 : Function.update x i 0 - (Pi.single j (1 : ℤ) : Fin (d - 1) → ℤ) =
              Function.update x i 0 + Pi.single j (-1) := by
            ext l; by_cases hl : l = j <;> simp [hl]; omega
          rw [hsub1, hp1, hp2, hm1, hm2, ← hsub2]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hjs, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      have hq_eq : 1 / (2 * (d : ℝ)) = q * (1 / (2 * ((d : ℝ) - 1))) := by
        simp only [q]; field_simp [hd_pos.ne', hd1_pos.ne']
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_rhs => rw [embeddedHitProb_succ_succ]
      rw [show n + 1 - (k + 1) = n - k by omega, pow_succ, hq_eq]
      ring
    have hi_term : (1 / (2 * (d : ℝ))) *
        (hittingProbStep d (n + 1) (z + 1) (x + Pi.single i 1) +
          hittingProbStep d (n + 1) (z + 1) (x - Pi.single i 1)) =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
          (q ^ (k + 1) * (1 / (d : ℝ)) ^ (n + 1 - k) *
            embeddedHitProb d i (k + 1) (z + 1) (Function.update x i 0) *
            srw1D (n + 1 - k) (x i)) := by
      rw [ih z (x + Pi.single i 1), ih z (x - Pi.single i 1), ← Finset.sum_add_distrib,
        Finset.mul_sum]
      have hup1 : Function.update (x + Pi.single i (1 : ℤ)) i 0 = Function.update x i 0 := by
        ext l; by_cases hl : l = i <;> simp [hl]
      have hup2 : Function.update (x - Pi.single i (1 : ℤ)) i 0 = Function.update x i 0 := by
        ext l; by_cases hl : l = i <;> simp [hl]
      have hxi1 : (x + (Pi.single i (1 : ℤ) : Fin (d - 1) → ℤ)) i = x i + 1 := by simp
      have hxi2 : (x - (Pi.single i (1 : ℤ) : Fin (d - 1) → ℤ)) i = x i - 1 := by simp
      rw [hup1, hup2, hxi1, hxi2]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
      simp only [srw1D]; ring
    have hcombine : (1 / (2 * (d : ℝ))) *
        (hittingProbStep d (n + 1) (z + 2) x + hittingProbStep d (n + 1) z x +
          ((hittingProbStep d (n + 1) (z + 1) (x + Pi.single i 1) +
              hittingProbStep d (n + 1) (z + 1) (x - Pi.single i 1)) +
            ∑ j ∈ Finset.univ.erase i, (hittingProbStep d (n + 1) (z + 1) (x + Pi.single j 1) +
              hittingProbStep d (n + 1) (z + 1) (x - Pi.single j 1)))) =
        (1 / (2 * (d : ℝ))) * (hittingProbStep d (n + 1) (z + 2) x +
          hittingProbStep d (n + 1) z x +
          ∑ j ∈ Finset.univ.erase i, (hittingProbStep d (n + 1) (z + 1) (x + Pi.single j 1) +
            hittingProbStep d (n + 1) (z + 1) (x - Pi.single j 1))) +
        (1 / (2 * (d : ℝ))) * (hittingProbStep d (n + 1) (z + 1) (x + Pi.single i 1) +
          hittingProbStep d (n + 1) (z + 1) (x - Pi.single i 1)) := by ring
    rw [hcombine, hnon_i, hi_term]
    rw [sum_range_choose_pascal n (fun k ↦ q ^ (k + 1) * (1 / (d : ℝ)) ^ (n + 1 - k) *
      embeddedHitProb d i (k + 1) (z + 1) (Function.update x i 0) * srw1D (n + 1 - k) (x i))]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma embeddedHitProb_marginal_rec {d : ℕ} (hd : 2 ≤ d) (i : Fin (d - 1)) :
    (∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i 0 0 y) = 1 ∧
    (∀ z, (∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i 0 (z + 1) y) = 0) ∧
    (∀ m, (∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i (m + 1) 0 y) = 0) ∧
    (∀ m z, (∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i (m + 1) (z + 1) y) =
      ((1 / ((d : ℝ) - 1)) / 2) *
        ((∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i m (z + 2) y) +
          (∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i m z y)) +
        (1 - 1 / ((d : ℝ) - 1)) *
          (∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i m (z + 1) y)) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  refine ⟨by simp [tsum_ite_eq], fun z ↦ by simp, fun m ↦ by simp, fun m z ↦ ?_⟩
  simp_rw [embeddedHitProb_succ_succ]
  rw [tsum_mul_left]
  have hs1 := summable_embeddedHitProb_space d i m (z + 2)
  have hs2 := summable_embeddedHitProb_space d i m z
  have hsp : ∀ j ∈ Finset.univ.erase i,
      Summable (fun y : Fin (d - 1) → ℤ ↦ embeddedHitProb d i m (z + 1) (y + Pi.single j 1)) :=
    fun j _ ↦ (summable_embeddedHitProb_space d i m (z + 1)).comp_injective
      (fun a b h ↦ by
        have h' := congrArg (· - (Pi.single j (1 : ℤ) : Fin (d - 1) → ℤ)) h
        rwa [add_sub_cancel_right, add_sub_cancel_right] at h')
  have hsm : ∀ j ∈ Finset.univ.erase i,
      Summable (fun y : Fin (d - 1) → ℤ ↦ embeddedHitProb d i m (z + 1) (y - Pi.single j 1)) :=
    fun j _ ↦ (summable_embeddedHitProb_space d i m (z + 1)).comp_injective
      (fun a b h ↦ by
        have h' := congrArg (· + (Pi.single j (1 : ℤ) : Fin (d - 1) → ℤ)) h
        rwa [sub_add_cancel, sub_add_cancel] at h')
  have hssum : Summable (fun y : Fin (d - 1) → ℤ ↦
      ∑ j ∈ Finset.univ.erase i, (embeddedHitProb d i m (z + 1) (y + Pi.single j 1) +
        embeddedHitProb d i m (z + 1) (y - Pi.single j 1))) :=
    summable_sum fun j hj ↦ (hsp j hj).add (hsm j hj)
  rw [(hs1.add hs2).tsum_add hssum, hs1.tsum_add hs2,
    Summable.tsum_finsetSum fun j hj ↦ (hsp j hj).add (hsm j hj)]
  have hcoord : ∑ j ∈ Finset.univ.erase i, ∑' y : Fin (d - 1) → ℤ,
      (embeddedHitProb d i m (z + 1) (y + Pi.single j 1) +
        embeddedHitProb d i m (z + 1) (y - Pi.single j 1)) =
      2 * ((d - 2 : ℕ) : ℝ) * ∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i m (z + 1) y := by
    have hterm : ∀ j ∈ Finset.univ.erase i,
        ∑' y : Fin (d - 1) → ℤ, (embeddedHitProb d i m (z + 1) (y + Pi.single j 1) +
          embeddedHitProb d i m (z + 1) (y - Pi.single j 1)) =
        2 * ∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i m (z + 1) y := fun j hj ↦ by
      have hp_eq : ∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i m (z + 1) (y + Pi.single j 1) =
          ∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i m (z + 1) y :=
        Eq.trans (tsum_congr fun _ ↦ rfl)
          ((Equiv.addRight (Pi.single j (1 : ℤ) : Fin (d - 1) → ℤ)).tsum_eq
            (embeddedHitProb d i m (z + 1)))
      have hm_eq : ∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i m (z + 1) (y - Pi.single j 1) =
          ∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i m (z + 1) y :=
        Eq.trans (tsum_congr fun _ ↦ rfl)
          ((Equiv.subRight (Pi.single j (1 : ℤ) : Fin (d - 1) → ℤ)).tsum_eq
            (embeddedHitProb d i m (z + 1)))
      rw [(hsp j hj).tsum_add (hsm j hj), hp_eq, hm_eq]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      show d - 1 - 1 = d - 2 by omega, nsmul_eq_mul]; ring
  have hdsub2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ d)]; norm_num
  rw [hcoord, hdsub2]
  field_simp [hd1_pos.ne']; ring

/-- Exact embedded non-`i` walk decomposition of the half-space Poisson kernel
(`\label{lem:rw-hsp-embedded-walk}`): for `d ≥ 2`, `z ≥ 1`, `i : Fin (d - 1)`, and `x`. -/
theorem halfSpacePoissonKernel_eq_tsum_embedded {d : ℕ} (hd : 2 ≤ d) {z : ℕ} (hz : 1 ≤ z)
    (i : Fin (d - 1)) (x : Fin (d - 1) → ℤ) :
    Summable (fun m : ℕ ↦
      embeddedHitProb d i m z (Function.update x i 0) * twoSidedGeomPow d m (x i)) ∧
    halfSpacePoissonKernel d z x =
      ∑' m : ℕ, embeddedHitProb d i m z (Function.update x i 0) *
        twoSidedGeomPow d m (x i) := by
  obtain ⟨z', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set q : ℝ := ((d : ℝ) - 1) / (d : ℝ)
  have hq0 : 0 < q :=
    div_pos (by linarith [show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd]) hd_pos
  let term : ℕ × ℕ → ℝ := fun p ↦
    ((p.2 + p.1).choose p.2 : ℝ) * q ^ (p.1 + 1) * (1 / (d : ℝ)) ^ p.2 *
      embeddedHitProb d i (p.1 + 1) (z' + 1) (Function.update x i 0) * srw1D p.2 (x i)
  have hterm_nn : ∀ p, 0 ≤ term p := fun p ↦ by
    dsimp [term]
    exact mul_nonneg (mul_nonneg (by positivity) (embeddedHitProb_nonneg hd i _ _ _))
      (srw1D_nonneg _ _)
  have hdiag_sum : ∀ n : ℕ, ∑ j : Fin (n + 1), term (diagEquivGrad.symm ⟨n, j⟩) =
      hittingProbStep d (n + 1) (z' + 1) x := fun n ↦ by
    rw [hittingProbStep_eq_sum_embedded hd i n z' x]
    have hrange : (∑ j : Fin (n + 1), term (diagEquivGrad.symm ⟨n, j⟩)) =
        ∑ k ∈ Finset.range (n + 1), term (k, n - k) := by
      simpa [diagEquivGrad] using
        (Fin.sum_univ_eq_sum_range (fun k ↦ term (k, n - k)) (n + 1))
    rw [hrange]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp [term, q]
    rw [show n - k + k = n by omega, Nat.choose_symm_of_eq_add (by omega : n = (n - k) + k)]
  have hsig_nn : ∀ s : Σ n : ℕ, Fin (n + 1), 0 ≤ term (diagEquivGrad.symm s) :=
    fun s ↦ hterm_nn _
  have hsig_sum : Summable (fun s : Σ n : ℕ, Fin (n + 1) ↦ term (diagEquivGrad.symm s)) := by
    refine (summable_sigma_of_nonneg hsig_nn).mpr ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have h := (summable_hittingProbStep hd (z' + 1) x).comp_injective Nat.succ_injective
    exact h.congr fun n ↦ by dsimp; rw [tsum_fintype, hdiag_sum n]
  have hprod_sum : Summable term := diagEquivGrad.symm.summable_iff.mp hsig_sum
  have hrow : ∀ k : ℕ, ∑' g : ℕ, term (k, g) =
      embeddedHitProb d i (k + 1) (z' + 1) (Function.update x i 0) *
        twoSidedGeomPow d (k + 1) (x i) := fun k ↦ by
    have heq : (fun g : ℕ ↦ term (k, g)) = fun g ↦
        embeddedHitProb d i (k + 1) (z' + 1) (Function.update x i 0) *
          (((g + k).choose g : ℝ) * q ^ (k + 1) * (1 / (d : ℝ)) ^ g * srw1D g (x i)) :=
      funext fun g ↦ by dsimp [term]; ring
    rw [heq, tsum_mul_left, twoSidedGeomPow_eq_tsum_srw1D hd k (x i)]
  have hshift_sum : Summable (fun k : ℕ ↦
      embeddedHitProb d i (k + 1) (z' + 1) (Function.update x i 0) *
        twoSidedGeomPow d (k + 1) (x i)) :=
    hprod_sum.prod.congr hrow
  have hfull_sum : Summable (fun m : ℕ ↦
      embeddedHitProb d i m (z' + 1) (Function.update x i 0) * twoSidedGeomPow d m (x i)) :=
    (summable_nat_add_iff 1).mp hshift_sum
  refine ⟨hfull_sum, ?_⟩
  rw [halfSpacePoissonKernel_def, (summable_hittingProbStep hd (z' + 1) x).tsum_eq_zero_add,
    hittingProbStep_zero_succ, zero_add, hfull_sum.tsum_eq_zero_add, embeddedHitProb_zero_succ,
    zero_mul, zero_add]
  have h1 : ∑' n : ℕ, hittingProbStep d (n + 1) (z' + 1) x =
      ∑' s : Σ n : ℕ, Fin (n + 1), term (diagEquivGrad.symm s) := by
    rw [hsig_sum.tsum_sigma]
    exact tsum_congr fun n ↦ by rw [tsum_fintype, hdiag_sum n]
  rw [h1, diagEquivGrad.symm.tsum_eq term, hprod_sum.tsum_prod]
  exact tsum_congr hrow

private def splitCoordEquiv {k : ℕ} (i : Fin k) :
    {y : Fin k → ℤ // y i = 0} × ℤ ≃ (Fin k → ℤ) where
  toFun p := Function.update p.1.1 i p.2
  invFun x := (⟨Function.update x i 0, Function.update_self i 0 x⟩, x i)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) (by simp)
    ext j; by_cases hj : j = i
    · subst hj; simpa using p.1.2.symm
    · simp [Function.update_of_ne hj]
  right_inv x := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]

/-- Explicit constant `2 * twoSidedGeomPeakConst d * hittingTimeInvSqrtConst` for the `O(1/z)`
`ℓ¹`-gradient decay of `halfSpacePoissonKernel d`. -/
noncomputable def halfSpacePoissonGradConst (d : ℕ) : ℝ :=
  2 * twoSidedGeomPeakConst d * hittingTimeInvSqrtConst

/-- Definitional expansion of `halfSpacePoissonGradConst`. -/
theorem halfSpacePoissonGradConst_def (d : ℕ) :
    halfSpacePoissonGradConst d = 2 * twoSidedGeomPeakConst d * hittingTimeInvSqrtConst := (rfl)

theorem halfSpacePoissonGradConst_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < halfSpacePoissonGradConst d := by
  rw [halfSpacePoissonGradConst_def]
  exact mul_pos (mul_pos two_pos (twoSidedGeomPeakConst_pos hd)) hittingTimeInvSqrtConst_pos

private lemma embeddedHitProb_grad_bound_aux {d : ℕ} (hd : 2 ≤ d) {z : ℕ} (hz : 1 ≤ z)
    (i : Fin (d - 1)) :
    Summable (fun x : Fin (d - 1) → ℤ ↦
      |halfSpacePoissonKernel d z x - halfSpacePoissonKernel d z (x - Pi.single i 1)|) ∧
    ∑' x : Fin (d - 1) → ℤ,
      |halfSpacePoissonKernel d z x - halfSpacePoissonKernel d z (x - Pi.single i 1)| ≤
        halfSpacePoissonGradConst d / (z : ℝ) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hp1 : 1 / ((d : ℝ) - 1) ≤ 1 := by
    rw [div_le_one hd1_pos]
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨h00, h0s, hs0, hrec⟩ := embeddedHitProb_marginal_rec hd i
  obtain ⟨hQ_sqrt_sum, hQ_sqrt_le⟩ := tsum_lazyHitRec_div_sqrt_le
    (M := fun m z' ↦ ∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i m z' y)
    (p := 1 / ((d : ℝ) - 1)) (by positivity) hp1 h00 h0s hs0 hrec hz
  set Y := {y : Fin (d - 1) → ℤ // y i = 0}
  let g : ℕ → Y × ℤ → ℝ := fun m p ↦
    embeddedHitProb d i m z p.1.1 *
      |twoSidedGeomPow d m p.2 - twoSidedGeomPow d m (p.2 - 1)|
  have hg_nn : ∀ m p, 0 ≤ g m p := fun m p ↦
    mul_nonneg (embeddedHitProb_nonneg hd i _ _ _) (abs_nonneg _)
  have hg_m : ∀ m : ℕ, Summable (fun p : Y × ℤ ↦ g m p) ∧
      ∑' p : Y × ℤ, g m p ≤
        (∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i m z y) *
          (2 * twoSidedGeomPeakConst d / Real.sqrt (m : ℝ)) := fun m ↦ by
    have hE_sub : Summable (fun y : Y ↦ embeddedHitProb d i m z y.1) :=
      (summable_embeddedHitProb_space d i m z).subtype _
    have hE_eq : ∑' y : Y, embeddedHitProb d i m z y.1 =
        ∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i m z y := by
      refine (tsum_eq_tsum_of_ne_zero_bij (fun y ↦ y.1.1) ?_ ?_ ?_).symm
      · intro a b h; exact Subtype.ext (Subtype.ext h)
      · intro y hy
        have hyi : y i = 0 := by
          by_contra hne
          exact Function.mem_support.mp hy (embeddedHitProb_eq_zero_of_apply_ne d i m z y hne)
        exact ⟨⟨⟨y, hyi⟩, hy⟩, rfl⟩
      · intro _; rfl
    have htv_sum : Summable (fun k : ℤ ↦
        |twoSidedGeomPow d m k - twoSidedGeomPow d m (k - 1)|) :=
      (isSymmUnimodal_twoSidedGeomPow hd m).summable_abs_sub (summable_twoSidedGeomPow hd m)
    have hprod := Summable.mul_of_nonneg hE_sub htv_sum
      (fun _ ↦ embeddedHitProb_nonneg hd i _ _ _) (fun _ ↦ abs_nonneg _)
    refine ⟨hprod, ?_⟩
    dsimp only [g]
    rw [← hE_sub.tsum_mul_tsum htv_sum hprod, hE_eq]
    cases m with
    | zero =>
      obtain ⟨z', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
      simp
    | succ m' =>
      exact mul_le_mul_of_nonneg_left
        (tsum_abs_sub_twoSidedGeomPow_le hd (Nat.succ_pos m'))
        (tsum_nonneg fun _ ↦ embeddedHitProb_nonneg hd i _ _ _)
  have houter_sum : Summable (fun m : ℕ ↦ ∑' p : Y × ℤ, g m p) :=
    (hQ_sqrt_sum.mul_left (2 * twoSidedGeomPeakConst d)).of_nonneg_of_le
      (fun m ↦ tsum_nonneg fun p ↦ hg_nn m p) fun m ↦
        (hg_m m).2.trans_eq (by ring)
  have hjoint : Summable (fun q : ℕ × (Y × ℤ) ↦ g q.1 q.2) :=
    (summable_prod_of_nonneg fun q ↦ hg_nn q.1 q.2).mpr ⟨fun m ↦ (hg_m m).1, houter_sum⟩
  have hpt : ∀ p : Y × ℤ,
      |halfSpacePoissonKernel d z (splitCoordEquiv i p) -
        halfSpacePoissonKernel d z (splitCoordEquiv i p - Pi.single i 1)| ≤
      ∑' m : ℕ, g m p := fun p ↦ by
    set x := splitCoordEquiv i p
    obtain ⟨hs1, heq1⟩ := halfSpacePoissonKernel_eq_tsum_embedded hd hz i x
    obtain ⟨hs2, heq2⟩ := halfSpacePoissonKernel_eq_tsum_embedded hd hz i (x - Pi.single i 1)
    have hux : Function.update x i 0 = p.1.1 := by
      ext j; by_cases hj : j = i
      · subst hj; simpa [x, splitCoordEquiv] using p.1.2.symm
      · simp [x, splitCoordEquiv, Function.update_of_ne hj]
    have hxi : x i = p.2 := by simp [x, splitCoordEquiv]
    have huxm : Function.update (x - Pi.single i (1 : ℤ)) i 0 = p.1.1 := by
      rw [← hux]; ext j; by_cases hj : j = i <;> simp [hj]
    have hxim : (x - (Pi.single i (1 : ℤ) : Fin (d - 1) → ℤ)) i = p.2 - 1 := by simp [hxi]
    rw [heq1, heq2, ← hs1.tsum_sub hs2, hux, hxi, huxm, hxim]
    have hsub : (fun m : ℕ ↦ embeddedHitProb d i m z p.1.1 * twoSidedGeomPow d m p.2 -
        embeddedHitProb d i m z p.1.1 * twoSidedGeomPow d m (p.2 - 1)) =
      fun m ↦ embeddedHitProb d i m z p.1.1 *
        (twoSidedGeomPow d m p.2 - twoSidedGeomPow d m (p.2 - 1)) := funext fun _ ↦ by ring
    rw [hsub]
    have hgm_sum : Summable (fun m : ℕ ↦ g m p) :=
      hjoint.comp_injective (Prod.mk_left_injective p)
    have habs_eq : (fun m : ℕ ↦ ‖embeddedHitProb d i m z p.1.1 *
        (twoSidedGeomPow d m p.2 - twoSidedGeomPow d m (p.2 - 1))‖) = fun m ↦ g m p :=
      funext fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (embeddedHitProb_nonneg hd i _ _ _)]
    have hnorm := norm_tsum_le_tsum_norm (by rw [habs_eq]; exact hgm_sum)
    rwa [Real.norm_eq_abs, habs_eq] at hnorm
  have hsum_maj : Summable (fun p : Y × ℤ ↦ ∑' m : ℕ, g m p) := hjoint.prod_symm.prod
  have hsum_p : Summable (fun p : Y × ℤ ↦
      |halfSpacePoissonKernel d z (splitCoordEquiv i p) -
        halfSpacePoissonKernel d z (splitCoordEquiv i p - Pi.single i 1)|) :=
    hsum_maj.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt
  have hsum_x : Summable (fun x : Fin (d - 1) → ℤ ↦
      |halfSpacePoissonKernel d z x - halfSpacePoissonKernel d z (x - Pi.single i 1)|) :=
    (splitCoordEquiv i).summable_iff.mp hsum_p
  have hc_pos : 0 < twoSidedGeomPeakConst d := twoSidedGeomPeakConst_pos hd
  refine ⟨hsum_x, ?_⟩
  rw [← (splitCoordEquiv i).tsum_eq]
  calc
    _ ≤ ∑' p : Y × ℤ, ∑' m : ℕ, g m p := hsum_p.tsum_le_tsum hpt hsum_maj
    _ = ∑' m : ℕ, ∑' p : Y × ℤ, g m p :=
        Summable.tsum_comm' (f := g) hjoint (fun m ↦ (hg_m m).1)
          (fun p ↦ hjoint.prod_symm.prod_factor p)
    _ ≤ ∑' m : ℕ, (2 * twoSidedGeomPeakConst d) *
          ((∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i m z y) / Real.sqrt (m : ℝ)) :=
        houter_sum.tsum_le_tsum (fun m ↦ (hg_m m).2.trans_eq (by ring))
          (hQ_sqrt_sum.mul_left _)
    _ = (2 * twoSidedGeomPeakConst d) *
          ∑' m : ℕ, (∑' y : Fin (d - 1) → ℤ, embeddedHitProb d i m z y) / Real.sqrt (m : ℝ) :=
        tsum_mul_left
    _ ≤ (2 * twoSidedGeomPeakConst d) * (hittingTimeInvSqrtConst / (z : ℝ)) :=
        mul_le_mul_of_nonneg_left hQ_sqrt_le (by positivity)
    _ = halfSpacePoissonGradConst d / (z : ℝ) := by rw [halfSpacePoissonGradConst_def]; ring

/-- Summability of the discrete horizontal gradient of `halfSpacePoissonKernel d`. -/
theorem halfSpacePoissonKernel_grad_l1_summable {d : ℕ} (hd : 2 ≤ d) {z : ℕ} (hz : 1 ≤ z)
    (i : Fin (d - 1)) :
    Summable (fun x : Fin (d - 1) → ℤ ↦
      |halfSpacePoissonKernel d z x - halfSpacePoissonKernel d z (x - Pi.single i 1)|) :=
  (embeddedHitProb_grad_bound_aux hd hz i).1

/-- Explicit `O(1/z)` `ℓ¹`-gradient decay of `halfSpacePoissonKernel d`
(`\label{thm:rw-hsp-grad-decay}`). -/
theorem halfSpacePoissonKernel_grad_l1_le {d : ℕ} (hd : 2 ≤ d) {z : ℕ} (hz : 1 ≤ z)
    (i : Fin (d - 1)) :
    (z : ℝ) * ∑' x : Fin (d - 1) → ℤ,
      |halfSpacePoissonKernel d z x - halfSpacePoissonKernel d z (x - Pi.single i 1)| ≤
        halfSpacePoissonGradConst d := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz
  have h := (embeddedHitProb_grad_bound_aux hd hz i).2
  rwa [le_div_iff₀ hz_pos, mul_comm] at h

/-- **Main theorem (`\label{thm:rw-hsp-grad-decay}`)**: for every `d ≥ 2`, there exists `C > 0`
bounding `z * ∑' x, |P_d(z, x) - P_d(z, x - e_i)| ≤ C` uniformly for all `z ≥ 1` and `i`. -/
theorem halfSpacePoissonKernel_grad_l1_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ C > 0, ∀ {z : ℕ}, 1 ≤ z → ∀ i : Fin (d - 1),
      (z : ℝ) * ∑' x : Fin (d - 1) → ℤ,
        |halfSpacePoissonKernel d z x - halfSpacePoissonKernel d z (x - Pi.single i 1)| ≤ C :=
  ⟨halfSpacePoissonGradConst d, halfSpacePoissonGradConst_pos hd,
    fun hz i ↦ halfSpacePoissonKernel_grad_l1_le hd hz i⟩

/-- Forward-difference variant of `halfSpacePoissonKernel_grad_l1_le`. -/
theorem halfSpacePoissonKernel_grad_add_l1_le {d : ℕ} (hd : 2 ≤ d) {z : ℕ} (hz : 1 ≤ z)
    (i : Fin (d - 1)) :
    (z : ℝ) * ∑' x : Fin (d - 1) → ℤ,
      |halfSpacePoissonKernel d z (x + Pi.single i 1) - halfSpacePoissonKernel d z x| ≤
        halfSpacePoissonGradConst d := by
  have hshift : ∑' x : Fin (d - 1) → ℤ,
      |halfSpacePoissonKernel d z (x + Pi.single i 1) - halfSpacePoissonKernel d z x| =
      ∑' x : Fin (d - 1) → ℤ,
        |halfSpacePoissonKernel d z x - halfSpacePoissonKernel d z (x - Pi.single i 1)| := by
    refine Eq.trans ?_ ((Equiv.addRight (Pi.single i (1 : ℤ) : Fin (d - 1) → ℤ)).tsum_eq
      (fun x ↦ |halfSpacePoissonKernel d z x - halfSpacePoissonKernel d z (x - Pi.single i 1)|))
    exact tsum_congr fun x ↦ by
      change |halfSpacePoissonKernel d z (x + Pi.single i 1) - halfSpacePoissonKernel d z x| =
        |halfSpacePoissonKernel d z (x + Pi.single i 1) -
          halfSpacePoissonKernel d z (x + Pi.single i 1 - Pi.single i 1)|
      rw [add_sub_cancel_right]
  rw [hshift]
  exact halfSpacePoissonKernel_grad_l1_le hd hz i

/-- Uniform `sSup` finiteness and bound over all heights `z ≥ 1`. -/
theorem halfSpacePoissonKernel_grad_sSup_le {d : ℕ} (hd : 2 ≤ d) (i : Fin (d - 1)) :
    let S : Set ℝ := Set.range fun z : {z : ℕ // 1 ≤ z} ↦
      (z.1 : ℝ) * ∑' x : Fin (d - 1) → ℤ,
        |halfSpacePoissonKernel d z.1 x - halfSpacePoissonKernel d z.1 (x - Pi.single i 1)|
    BddAbove S ∧ sSup S ≤ halfSpacePoissonGradConst d := by
  intro S
  have hne : S.Nonempty := ⟨_, ⟨⟨1, le_refl 1⟩, rfl⟩⟩
  have hbd : ∀ r ∈ S, r ≤ halfSpacePoissonGradConst d := by
    rintro r ⟨z, rfl⟩
    exact halfSpacePoissonKernel_grad_l1_le hd z.2 i
  exact ⟨⟨halfSpacePoissonGradConst d, hbd⟩, csSup_le hne hbd⟩

end EmbeddedWalkAndGradDecay

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- Concrete witness for `d = 2, z = 1`: 1-step embedded vertical hitting probability is `1 / 2`. -/
theorem embeddedHitProb_two_one_one_zero :
    embeddedHitProb 2 ⟨0, by decide⟩ 1 1 0 = 1 / 2 := by
  simp [embeddedHitProb_succ_succ]
  norm_num

end Witnesses

end PaperLib.ProbabilityTheory
