module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpFormContinuity

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Disjoint-Support Bilinear Limit and Weighted Fatou Lower Bound

Under standard Lean axioms, disjoint-support convergence and weighted Fatou lower semicontinuity
for jump Hunt
heat-kernel families `IsJumpHuntHeatKernel`:

* Dyadic cube decomposition (`openDyadicBox`, `closedDyadicBox`) and inner Lipschitz tents
  (`dyadicBoxInnerTent`) approximating dyadic box indicators from within.
* Disjoint-support bilinear convergence
  $t^{-1}\iint_{D \times D} u(x)\,v(y)\,p_D(t, x, y)\,\mathrm{d}x\,\mathrm{d}y \to
  \iint_{D \times D} u(x)\,v(y)\,J(x, y)\,\mathrm{d}x\,\mathrm{d}y$.
* Weighted disjoint-support Fatou lower bound for continuous nonnegative weights $G$ on
  $D \times D$, together with the continuous-function energy lower bound.

## Main declarations

* `ProbabilityTheory.openDyadicBox`, `ProbabilityTheory.closedDyadicBox`,
  `ProbabilityTheory.dyadicBoxInnerTent`: dyadic grid geometry and inner Lipschitz cutoff tents.
* `ProbabilityTheory.IsJumpHuntHeatKernel.tendsto_inv_mul_integral_mul_subMarkovOp_of_disjoint`:
  exact small-time bilinear limit for disjointly supported Lipschitz functions.
* `ProbabilityTheory.IsJumpHuntHeatKernel.lintegral_mul_jumpKernel_le_liminf`: weighted
  disjoint-support Fatou lower bound on any open set $D \subseteq \mathbb{R}^d$.
* `ProbabilityTheory.IsJumpHuntHeatKernel.lintegral_sq_sub_mul_jumpKernel_le_of_continuousOn`:
  Dirichlet-energy lower bound for continuous $w \in L^2(D)$.

## Source correspondence

* Supports the pure-proof under standard Lean axioms of
  `ProbabilityTheory.chenKumagai_ballExit_scaleBound` in
  `PaperLib/Probability/JumpDirichletHeatKernel/WholeSpaceAronson.lean`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 2. Disjoint-Support Bilinear Limit and Weighted Fatou Lower Bound -/

section DisjointSupportFatou

/-- Open dyadic cube at scale $2^{-m}$ indexed by $z : \mathrm{Fin}\,d \to \mathbb{Z}$. -/
noncomputable def openDyadicBox (d m : ℕ) (z : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, (z k : ℝ) * (2 : ℝ)⁻¹ ^ m < x k ∧ x k < ((z k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m}

/-- Definitional unfolding of `openDyadicBox`. -/
@[simp]
lemma mem_openDyadicBox_iff (d m : ℕ) (z : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ openDyadicBox d m z ↔
      ∀ k : Fin d, (z k : ℝ) * (2 : ℝ)⁻¹ ^ m < x k ∧ x k < ((z k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m :=
  Iff.rfl

/-- Closed dyadic cube at scale $2^{-m}$ indexed by $z : \mathrm{Fin}\,d \to \mathbb{Z}$. -/
noncomputable def closedDyadicBox (d m : ℕ) (z : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k : Fin d, (z k : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ x k ∧ x k ≤ ((z k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m}

/-- Definitional unfolding of `closedDyadicBox`. -/
@[simp]
lemma mem_closedDyadicBox_iff (d m : ℕ) (z : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ closedDyadicBox d m z ↔
      ∀ k : Fin d, (z k : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ x k ∧ x k ≤ ((z k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m :=
  Iff.rfl

/-- `openDyadicBox` is open and measurable. -/
theorem isOpen_openDyadicBox (d m : ℕ) (z : Fin d → ℤ) : IsOpen (openDyadicBox d m z) := by
  have heq : openDyadicBox d m z =
      ⋂ k : Fin d, {x : EuclideanSpace ℝ (Fin d) | (z k : ℝ) * (2 : ℝ)⁻¹ ^ m < x k} ∩
        {x : EuclideanSpace ℝ (Fin d) | x k < ((z k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m} := by
    ext x; simp
  rw [heq]
  refine isOpen_iInter_of_finite fun k ↦ ?_
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) :=
    (EuclideanSpace.proj k).continuous
  exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

/-- `closedDyadicBox` is compact (and hence closed and bounded). -/
theorem isCompact_closedDyadicBox (d m : ℕ) (z : Fin d → ℤ) :
    IsCompact (closedDyadicBox d m z) := by
  have hclosed : IsClosed (closedDyadicBox d m z) := by
    have heq : closedDyadicBox d m z =
        ⋂ k : Fin d, {x : EuclideanSpace ℝ (Fin d) | (z k : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ x k} ∩
          {x : EuclideanSpace ℝ (Fin d) | x k ≤ ((z k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m} := by
      ext x; simp
    rw [heq]
    refine isClosed_iInter fun k ↦ ?_
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x k) :=
      (EuclideanSpace.proj k).continuous
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  have hbdd : Bornology.IsBounded (closedDyadicBox d m z) := by
    let R : ℝ := ∑ k : Fin d, (|(z k : ℝ)| + 1) * (2 : ℝ)⁻¹ ^ m + 1
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖x‖ ≤ ∑ k : Fin d, |x k| := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
      have hsq : ∀ k : Fin d, ‖x k‖ ^ 2 = |x k| ^ 2 := fun k ↦ by rw [Real.norm_eq_abs]
      simp_rw [hsq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
    refine hnorm.trans (le_trans (Finset.sum_le_sum fun k _ ↦ ?_) (by dsimp only [R]; linarith))
    obtain ⟨hl, hu⟩ := hx k
    have h2 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m := by positivity
    rw [abs_le]
    constructor
    · have h1 : -(|(z k : ℝ)| + 1) ≤ (z k : ℝ) := by linarith [neg_abs_le (z k : ℝ)]
      nlinarith
    · have h1 : (z k : ℝ) + 1 ≤ |(z k : ℝ)| + 1 := by linarith [le_abs_self (z k : ℝ)]
      nlinarith
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Two closed dyadic cubes separated by at least 2 in some coordinate are disjoint. -/
theorem disjoint_closedDyadicBox_of_sep {d m : ℕ} {z₁ z₂ : Fin d → ℤ}
    (hsep : ∃ k : Fin d, 2 ≤ |z₁ k - z₂ k|) :
    Disjoint (closedDyadicBox d m z₁) (closedDyadicBox d m z₂) := by
  obtain ⟨k, hk⟩ := hsep
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  obtain ⟨hl₁, hu₁⟩ := hx₁ k
  obtain ⟨hl₂, hu₂⟩ := hx₂ k
  have h2_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  have habs : (2 : ℝ) ≤ |(z₁ k : ℝ) - (z₂ k : ℝ)| := by exact_mod_cast hk
  rcases le_abs.mp habs with h1 | h2
  · have : ((z₂ k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m < (z₁ k : ℝ) * (2 : ℝ)⁻¹ ^ m :=
      mul_lt_mul_of_pos_right (by linarith) h2_pos
    linarith
  · have : ((z₁ k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m < (z₂ k : ℝ) * (2 : ℝ)⁻¹ ^ m :=
      mul_lt_mul_of_pos_right (by linarith) h2_pos
    linarith

/-- Distinct open dyadic cubes at the same scale $2^{-m}$ are disjoint. -/
theorem disjoint_openDyadicBox_of_ne {d m : ℕ} {z₁ z₂ : Fin d → ℤ} (hne : z₁ ≠ z₂) :
    Disjoint (openDyadicBox d m z₁) (openDyadicBox d m z₂) := by
  have hex : ∃ k : Fin d, z₁ k ≠ z₂ k := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨k, hk⟩ := hex
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  obtain ⟨hl₁, hu₁⟩ := hx₁ k
  obtain ⟨hl₂, hu₂⟩ := hx₂ k
  have h2_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have hle : (z₁ k : ℝ) + 1 ≤ (z₂ k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have : ((z₁ k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m ≤ (z₂ k : ℝ) * (2 : ℝ)⁻¹ ^ m :=
      mul_le_mul_of_nonneg_right hle h2_pos.le
    linarith
  · have hle : (z₂ k : ℝ) + 1 ≤ (z₁ k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have : ((z₂ k : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m ≤ (z₁ k : ℝ) * (2 : ℝ)⁻¹ ^ m :=
      mul_le_mul_of_nonneg_right hle h2_pos.le
    linarith

/-- Inner Lipschitz tent supported strictly inside `openDyadicBox d m z` with margin
$\eta = \frac{1}{4(k + 1)} 2^{-m}$. Returns $0$ when $d = 0$. -/
noncomputable def dyadicBoxInnerTent (d m k : ℕ) (z : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : (Finset.univ : Finset (Fin d)).Nonempty then
    let s : ℝ := (2 : ℝ)⁻¹ ^ m
    let η : ℝ := s / (4 * ((k : ℝ) + 1))
    min 1 (η⁻¹ * max 0 (Finset.univ.inf' h fun j : Fin d ↦
      min (x j - ((z j : ℝ) * s + η)) ((((z j : ℝ) + 1) * s - η) - x j)))
  else 0

/-- Basic bounds, Lipschitz regularity, compact support, and pointwise convergence of
`dyadicBoxInnerTent` to the indicator of `openDyadicBox d m z` when $1 \le d$. -/
theorem dyadicBoxInnerTent_props {d : ℕ} (hd : 1 ≤ d) (m k : ℕ) (z : Fin d → ℤ) :
    (∀ x, 0 ≤ dyadicBoxInnerTent d m k z x ∧ dyadicBoxInnerTent d m k z x ≤ 1) ∧
    (∃ K : ℝ≥0, LipschitzWith K (dyadicBoxInnerTent d m k z)) ∧
    HasCompactSupport (dyadicBoxInnerTent d m k z) ∧
    tsupport (dyadicBoxInnerTent d m k z) ⊆ openDyadicBox d m z := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let s : ℝ := (2 : ℝ)⁻¹ ^ m
  have hs_pos : 0 < s := by positivity
  let η : ℝ := s / (4 * ((k : ℝ) + 1))
  have hη_pos : 0 < η := by positivity
  let H : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    Finset.univ.inf' hne fun j : Fin d ↦
      min (x j - ((z j : ℝ) * s + η)) ((((z j : ℝ) + 1) * s - η) - x j)
  have hval : ∀ x, dyadicBoxInnerTent d m k z x = min 1 (η⁻¹ * max 0 (H x)) := fun x ↦ by
    simp only [dyadicBoxInnerTent, hne, ↓reduceDIte, s, η, H]
  -- Pointwise `[0, 1]` bounds.
  have hbounds : ∀ x, 0 ≤ dyadicBoxInnerTent d m k z x ∧ dyadicBoxInnerTent d m k z x ≤ 1 := by
    intro x; rw [hval x]
    exact ⟨le_min zero_le_one (mul_nonneg (inv_nonneg.mpr hη_pos.le) (le_max_left _ _)),
      min_le_left _ _⟩
  -- 1-Lipschitz bound for `H`, hence `η⁻¹`-Lipschitz for `dyadicBoxInnerTent`.
  have hH_lip : ∀ x y : EuclideanSpace ℝ (Fin d), |H x - H y| ≤ ‖x - y‖ := by
    have hcoord_le : ∀ x y : EuclideanSpace ℝ (Fin d), H x - H y ≤ ‖x - y‖ := by
      intro x y
      have hle : H x - ‖x - y‖ ≤ H y := by
        refine Finset.le_inf' hne _ fun j _ ↦ ?_
        have hxj : H x ≤ min (x j - ((z j : ℝ) * s + η)) ((((z j : ℝ) + 1) * s - η) - x j) :=
          Finset.inf'_le _ (Finset.mem_univ j)
        have hdiff : |x j - y j| ≤ ‖x - y‖ := by
          simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j
        have h1 : x j - y j ≤ ‖x - y‖ := (le_abs_self _).trans hdiff
        have h2 : y j - x j ≤ ‖x - y‖ := by
          rw [abs_sub_comm] at hdiff; exact (le_abs_self _).trans hdiff
        have hml : H x ≤ x j - ((z j : ℝ) * s + η) := hxj.trans (min_le_left _ _)
        have hmr : H x ≤ (((z j : ℝ) + 1) * s - η) - x j := hxj.trans (min_le_right _ _)
        exact le_min (by linarith) (by linarith)
      linarith
    intro x y
    rw [abs_le]
    refine ⟨?_, hcoord_le x y⟩
    have := hcoord_le y x
    rw [norm_sub_rev] at this
    linarith
  have hlip : LipschitzWith ⟨η⁻¹, inv_nonneg.mpr hη_pos.le⟩ (dyadicBoxInnerTent d m k z) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, hval x, hval y]
    change |min 1 (η⁻¹ * max 0 (H x)) - min 1 (η⁻¹ * max 0 (H y))| ≤ η⁻¹ * ‖x - y‖
    have h1 : |min 1 (η⁻¹ * max 0 (H x)) - min 1 (η⁻¹ * max 0 (H y))| ≤
        |η⁻¹ * max 0 (H x) - η⁻¹ * max 0 (H y)| := by
      have hmin := abs_min_sub_min_le_max (1 : ℝ) (η⁻¹ * max 0 (H x)) 1 (η⁻¹ * max 0 (H y))
      rw [sub_self, abs_zero] at hmin
      exact hmin.trans_eq (max_eq_right (abs_nonneg _))
    have h2 : |max 0 (H x) - max 0 (H y)| ≤ |H x - H y| := by
      have hmax := abs_max_sub_max_le_max (0 : ℝ) (H x) 0 (H y)
      rw [sub_self, abs_zero] at hmax
      exact hmax.trans_eq (max_eq_right (abs_nonneg _))
    calc |min 1 (η⁻¹ * max 0 (H x)) - min 1 (η⁻¹ * max 0 (H y))|
        ≤ |η⁻¹ * max 0 (H x) - η⁻¹ * max 0 (H y)| := h1
      _ = η⁻¹ * |max 0 (H x) - max 0 (H y)| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hη_pos.le)]
      _ ≤ η⁻¹ * |H x - H y| := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hη_pos.le)
      _ ≤ η⁻¹ * ‖x - y‖ := mul_le_mul_of_nonneg_left (hH_lip x y) (inv_nonneg.mpr hη_pos.le)
  -- Closed inner box containing `support`, hence containing `tsupport`.
  let K_in : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∀ j : Fin d, (z j : ℝ) * s + η ≤ x j ∧ x j ≤ ((z j : ℝ) + 1) * s - η}
  have hKin_closed : IsClosed K_in := by
    have heq : K_in = ⋂ j : Fin d,
        {x : EuclideanSpace ℝ (Fin d) | (z j : ℝ) * s + η ≤ x j} ∩
        {x : EuclideanSpace ℝ (Fin d) | x j ≤ ((z j : ℝ) + 1) * s - η} := by
      ext x; simp [K_in]
    rw [heq]
    refine isClosed_iInter fun j ↦ ?_
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) :=
      (EuclideanSpace.proj j).continuous
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  have hKin_sub_open : K_in ⊆ openDyadicBox d m z := fun x hx j ↦ by
    obtain ⟨hl, hu⟩ := hx j
    dsimp only [s] at hl hu
    exact ⟨by linarith, by linarith⟩
  have hKin_comp : IsCompact K_in :=
    IsCompact.of_isClosed_subset (isCompact_closedDyadicBox d m z) hKin_closed
      (hKin_sub_open.trans fun x hx j ↦ ⟨(hx j).1.le, (hx j).2.le⟩)
  have hsupp_sub : Function.support (dyadicBoxInnerTent d m k z) ⊆ K_in := by
    intro x hx
    rw [Function.mem_support, hval x] at hx
    have hH_pos : 0 < H x := by
      by_contra hle; push Not at hle
      exact hx (by simp [max_eq_left hle])
    intro j
    have hj : 0 < min (x j - ((z j : ℝ) * s + η)) ((((z j : ℝ) + 1) * s - η) - x j) :=
      hH_pos.trans_le (Finset.inf'_le _ (Finset.mem_univ j))
    rw [lt_min_iff] at hj
    exact ⟨by linarith, by linarith⟩
  have htsupp_sub : tsupport (dyadicBoxInnerTent d m k z) ⊆ K_in :=
    closure_minimal hsupp_sub hKin_closed
  exact ⟨hbounds, ⟨_, hlip⟩,
    IsCompact.of_isClosed_subset hKin_comp (isClosed_tsupport (dyadicBoxInnerTent d m k z))
      htsupp_sub,
    htsupp_sub.trans hKin_sub_open⟩

/-- Pointwise convergence of `dyadicBoxInnerTent d m k z x` to the indicator of
`openDyadicBox d m z` as $k \to \infty$ (when $1 \le d$). -/
theorem tendsto_dyadicBoxInnerTent {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (z : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun k : ℕ ↦ dyadicBoxInnerTent d m k z x) atTop
      (nhds ((openDyadicBox d m z).indicator (fun _ ↦ (1 : ℝ)) x)) := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let s : ℝ := (2 : ℝ)⁻¹ ^ m
  have hs_pos : 0 < s := by positivity
  by_cases hx : x ∈ openDyadicBox d m z
  · rw [Set.indicator_of_mem hx]
    let δ : ℝ := Finset.univ.inf' hne fun j : Fin d ↦
      min (x j - (z j : ℝ) * s) (((z j : ℝ) + 1) * s - x j)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun j _ ↦
      lt_min (sub_pos.mpr (hx j).1) (sub_pos.mpr (hx j).2)
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (s / (2 * δ))
    refine tendsto_atTop_of_eventually_const (i₀ := k₀) fun k hk ↦ ?_
    simp only [dyadicBoxInnerTent, hne, ↓reduceDIte]
    let η : ℝ := s / (4 * ((k : ℝ) + 1))
    have hη_pos : 0 < η := by positivity
    have h2η_le : 2 * η ≤ δ := by
      have hk_gt : s / (2 * δ) < (k : ℝ) + 1 :=
        hk₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
      have hmul : s < ((k : ℝ) + 1) * (2 * δ) := (div_lt_iff₀ (by positivity)).mp hk_gt
      dsimp only [η]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith
    have hinf_ge : η ≤ Finset.univ.inf' hne fun j : Fin d ↦
        min (x j - ((z j : ℝ) * s + η)) ((((z j : ℝ) + 1) * s - η) - x j) := by
      refine Finset.le_inf' hne _ fun j _ ↦ ?_
      have hj : δ ≤ min (x j - (z j : ℝ) * s) (((z j : ℝ) + 1) * s - x j) :=
        Finset.inf'_le _ (Finset.mem_univ j)
      have hml : δ ≤ x j - (z j : ℝ) * s := hj.trans (min_le_left _ _)
      have hmr : δ ≤ ((z j : ℝ) + 1) * s - x j := hj.trans (min_le_right _ _)
      exact le_min (by linarith) (by linarith)
    have hge1 : 1 ≤ η⁻¹ * max 0 (Finset.univ.inf' hne fun j : Fin d ↦
        min (x j - ((z j : ℝ) * s + η)) ((((z j : ℝ) + 1) * s - η) - x j)) := by
      rw [max_eq_right (hη_pos.le.trans hinf_ge)]
      conv_lhs => rw [← inv_mul_cancel₀ hη_pos.ne']
      exact mul_le_mul_of_nonneg_left hinf_ge (inv_nonneg.mpr hη_pos.le)
    exact min_eq_left hge1
  · rw [Set.indicator_of_notMem hx]
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ ↦ ?_
    have hts := (dyadicBoxInnerTent_props hd m k z).2.2.2
    by_contra hne0
    exact hx (hts (subset_closure hne0))

/-- Coordinate hyperplanes have Lebesgue measure zero in $\mathbb{R}^d$. -/
theorem volume_coord_eq_zero {d : ℕ} (j : Fin d) (q : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | x j = q} = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    LinearMap.ker (EuclideanSpace.proj j).toLinearMap
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single j (1 : ℝ) ∈ S := by rw [htop]; trivial
    simp [S, LinearMap.mem_ker] at hmem
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j q
  have hset : {x : EuclideanSpace ℝ (Fin d) | x j = q} =
      (fun x ↦ x + (-v)) ⁻¹' (S : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp [S, v, LinearMap.mem_ker, ← sub_eq_add_neg, sub_eq_zero]
  rw [hset, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume S hS_ne_top

/-- Almost every pair $(x, y) \in \mathbb{R}^d \times \mathbb{R}^d$ (for $1 \le d$) satisfies
$x \ne y$ and has no dyadic-rational coordinates. -/
theorem ae_nondyadic_offDiag {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂(volume.prod volume),
      z.1 ≠ z.2 ∧
      (∀ (j : Fin d) (m : ℕ) (k : ℤ), z.1 j ≠ (k : ℝ) * (2 : ℝ)⁻¹ ^ m) ∧
      (∀ (j : Fin d) (m : ℕ) (k : ℤ), z.2 j ≠ (k : ℝ) * (2 : ℝ)⁻¹ ^ m) := by
  have hdiag : ∀ᵐ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂(volume.prod volume),
      z.1 ≠ z.2 := by
    have hno : volume ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
      have hne : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
        intro htop
        have hmem : EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) ∈
            (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by rw [htop]; trivial
        rw [Submodule.mem_bot] at hmem
        have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin d) ↦ w ⟨0, hd⟩) hmem
        simp at h0
      simpa only [Submodule.bot_coe] using Measure.addHaar_submodule volume ⊥ hne
    have hmeas : MeasurableSet {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        z.1 = z.2} := isClosed_eq continuous_fst continuous_snd |>.measurableSet
    rw [ae_iff]
    have hcompl : {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ¬z.1 ≠ z.2} =
        {z | z.1 = z.2} := by ext z; simp
    rw [hcompl, Measure.prod_apply hmeas]
    have hslice : ∀ x : EuclideanSpace ℝ (Fin d),
        volume (Prod.mk x ⁻¹' {z | z.1 = z.2}) = 0 := fun x ↦ by
      have hpre : Prod.mk x ⁻¹' {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
          z.1 = z.2} = (fun y ↦ y + (-x)) ⁻¹' ({0} : Set (EuclideanSpace ℝ (Fin d))) := by
        ext y; simp [eq_comm]
      rw [hpre, measure_preimage_add_right, hno]
    simp_rw [hslice]
    simp
  have hcoord : ∀ (j : Fin d) (m : ℕ) (k : ℤ),
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, x j ≠ (k : ℝ) * (2 : ℝ)⁻¹ ^ m := fun j m k ↦ by
    rw [ae_iff]
    simpa only [not_not] using volume_coord_eq_zero j ((k : ℝ) * (2 : ℝ)⁻¹ ^ m)
  have hall_single : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
      ∀ (j : Fin d) (m : ℕ) (k : ℤ), x j ≠ (k : ℝ) * (2 : ℝ)⁻¹ ^ m := by
    rw [ae_all_iff]; intro j
    rw [ae_all_iff]; intro m
    rw [ae_all_iff]; intro k
    exact hcoord j m k
  have hfst : ∀ᵐ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂(volume.prod volume),
      ∀ (j : Fin d) (m : ℕ) (k : ℤ), z.1 j ≠ (k : ℝ) * (2 : ℝ)⁻¹ ^ m :=
    Measure.quasiMeasurePreserving_fst.ae hall_single
  have hsnd : ∀ᵐ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ∂(volume.prod volume),
      ∀ (j : Fin d) (m : ℕ) (k : ℤ), z.2 j ≠ (k : ℝ) * (2 : ℝ)⁻¹ ^ m :=
    Measure.quasiMeasurePreserving_snd.ae hall_single
  filter_upwards [hdiag, hfst, hsnd] with z h1 h2 h3
  exact ⟨h1, h2, h3⟩

end DisjointSupportFatou

end ProbabilityTheory

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory.IsJumpHuntHeatKernel

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Disjoint-support bilinear convergence: for compactly supported Lipschitz functions $u, v$ with
disjoint closed supports inside an open set $D$,
$t^{-1}\iint_{D \times D} u(x)\,v(y)\,p_D(t, x, y)\,\mathrm{d}x\,\mathrm{d}y \to
\iint_{D \times D} u(x)\,v(y)\,J(x, y)\,\mathrm{d}x\,\mathrm{d}y$ as $t \downarrow 0$. -/
theorem tendsto_inv_mul_integral_mul_subMarkovOp_of_disjoint
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {K_u K_v : ℝ≥0} {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_supp : HasCompactSupport u) (hv_supp : HasCompactSupport v)
    (hu_lip : LipschitzWith K_u u) (hv_lip : LipschitzWith K_v v)
    (hu_D : tsupport u ⊆ D) (hv_D : tsupport v ⊆ D)
    (hdisj : Disjoint (tsupport u) (tsupport v)) :
    Tendsto
      (fun t : ℝ ↦ ∫ z in D ×ˢ D, t⁻¹ * (u z.1 * v z.2) * pD D t z.1 z.2 ∂(volume.prod volume))
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ z in D ×ˢ D, (u z.1 * v z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2
        ∂(volume.prod volume))) := by
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hadm := hsys.admissible
  have huv_zero : ∀ x, u x * v x = 0 := fun x ↦ by
    by_cases hu0 : u x = 0
    · rw [hu0, zero_mul]
    · have hxu : x ∈ tsupport u := subset_closure hu0
      have hxv : x ∉ tsupport v := Set.disjoint_left.mp hdisj hxu
      have hv0 : v x = 0 := by
        by_contra hne; exact hxv (subset_closure hne)
      rw [hv0, mul_zero]
  -- Integrability of `z ↦ u z.1 * v z.2 * J z.1 z.2` on $\mathbb{R}^d \times \mathbb{R}^d$.
  have huvJ_int : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u z.1 * v z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (u z.1 * v z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2) (volume.prod volume) :=
      ((hu_lip.continuous.comp continuous_fst).mul
        (hv_lip.continuous.comp continuous_snd)).aestronglyMeasurable.mul
        (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff).aestronglyMeasurable
    by_cases hne_prod : (tsupport u ×ˢ tsupport v).Nonempty
    · obtain ⟨M_u, hMu⟩ := hu_supp.exists_bound_of_continuous hu_lip.continuous
      obtain ⟨M_v, hMv⟩ := hv_supp.exists_bound_of_continuous hv_lip.continuous
      obtain ⟨L₃, _, _, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
      have hprod_comp : IsCompact (tsupport u ×ˢ tsupport v) := hu_supp.prod hv_supp
      obtain ⟨z₀, hz₀, hz₀_min⟩ := hprod_comp.exists_isMinOn hne_prod
        (continuous_fst.dist continuous_snd).continuousOn
      let δ : ℝ := dist z₀.1 z₀.2
      have hδ_pos : 0 < δ := dist_pos.mpr fun heq ↦
        Set.disjoint_left.mp hdisj hz₀.1 (heq ▸ hz₀.2)
      let C : ℝ := max M_u 0 * max M_v 0 * (L₃ * stableLikeRadialProfile β d α ψ δ)
      have hC_int : Integrable ((tsupport u ×ˢ tsupport v).indicator (fun _ ↦ C))
          (volume.prod volume) :=
        (integrableOn_const (hs := hprod_comp.measure_lt_top.ne)).integrable_indicator
          hprod_comp.isClosed.measurableSet
      refine hC_int.mono' hmeas (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ tsupport u ×ˢ tsupport v
      · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
            hadm.hasEllipticHolderJumpCoeff z.1 z.2)]
        have hJ_le : stableLikeJumpKernel β α ψ κ z.1 z.2 ≤
            L₃ * stableLikeRadialProfile β d α ψ δ := by
          have h1 := (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ z.1 z.2).2
          have hdist : δ ≤ ‖z.1 - z.2‖ := by
            rw [← dist_eq_norm]; exact hz₀_min hz
          have hanti := stableLikeRadialProfile_antitoneOn d hadm.alpha_pos.le
            hadm.hasTemperingProfile hδ_pos (hδ_pos.trans_le hdist) hdist
          exact h1.trans (mul_le_mul_of_nonneg_left hanti hκ.L₃_pos.le)
        have hu_le : |u z.1| ≤ max M_u 0 := by
          simpa only [Real.norm_eq_abs] using (hMu z.1).trans (le_max_left M_u 0)
        have hv_le : |v z.2| ≤ max M_v 0 := by
          simpa only [Real.norm_eq_abs] using (hMv z.2).trans (le_max_left M_v 0)
        exact mul_le_mul (mul_le_mul hu_le hv_le (abs_nonneg _) (le_max_right _ _))
          hJ_le (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
            hadm.hasEllipticHolderJumpCoeff z.1 z.2)
          (mul_nonneg (le_max_right _ _) (le_max_right _ _))
      · rw [Set.indicator_of_notMem hz, Real.norm_eq_abs]
        have hzero : u z.1 * v z.2 = 0 := by
          by_contra hne
          exact hz ⟨subset_closure (left_ne_zero_of_mul hne),
            subset_closure (right_ne_zero_of_mul hne)⟩
        rw [hzero, zero_mul, abs_zero]
    · rw [Set.not_nonempty_iff_eq_empty] at hne_prod
      have hzero : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          (u z.1 * v z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2 = 0 := fun z ↦ by
        have h1 : u z.1 * v z.2 = 0 := by
          by_contra hne
          have hmem : z ∈ tsupport u ×ˢ tsupport v :=
            ⟨subset_closure (left_ne_zero_of_mul hne), subset_closure (right_ne_zero_of_mul hne)⟩
          rw [hne_prod] at hmem; exact hmem
        rw [h1, zero_mul]
      simp_rw [hzero]; exact integrable_zero _ _ _
  -- Identify the Dirichlet form limit on the RHS.
  have hu_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hu_supp hu_lip
  have hv_dom := mem_nonlocalEuclideanDirichletDomain_of_lipschitzWith hadm Set.univ hv_supp hv_lip
  have hrhs_eq : -((1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u v) =
      ∫ z in D ×ˢ D, (u z.1 * v z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2
        ∂(volume.prod volume) := by
    rw [nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hu_dom hv_dom]
    simp only [univ_prod_univ, Measure.restrict_univ]
    have hsplit : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (u z.1 - u z.2) * (v z.1 - v z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2 =
          -((u z.1 * v z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2) -
          ((u z.2 * v z.1) * stableLikeJumpKernel β α ψ κ z.1 z.2) := fun z ↦ by
      have h1 := huv_zero z.1
      have h2 := huv_zero z.2
      have hprod : (u z.1 - u z.2) * (v z.1 - v z.2) = -(u z.1 * v z.2) - u z.2 * v z.1 := by
        calc (u z.1 - u z.2) * (v z.1 - v z.2)
            = u z.1 * v z.1 - u z.1 * v z.2 - u z.2 * v z.1 + u z.2 * v z.2 := by ring
          _ = -(u z.1 * v z.2) - u z.2 * v z.1 := by rw [h1, h2]; ring
      rw [hprod]; ring
    have hswap_heq : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (u z.2 * v z.1) * stableLikeJumpKernel β α ψ κ z.1 z.2) =
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (u z.1 * v z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2) ∘ Prod.swap := by
      ext z; dsimp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
      rw [stableLikeJumpKernel_symm hadm.hasEllipticHolderJumpCoeff.symm]
    have hswap_int : Integrable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (u z.2 * v z.1) * stableLikeJumpKernel β α ψ κ z.1 z.2) (volume.prod volume) := by
      rw [hswap_heq]
      exact (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr huvJ_int
    have hswap_eq : ∫ z, (u z.2 * v z.1) * stableLikeJumpKernel β α ψ κ z.1 z.2
        ∂(volume.prod volume) =
        ∫ z, (u z.1 * v z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2 ∂(volume.prod volume) := by
      rw [hswap_heq]
      exact Measure.measurePreserving_swap.integral_comp
        MeasurableEquiv.prodComm.measurableEmbedding
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (u z.1 * v z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2)
    have hneg_int : Integrable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          -((u z.1 * v z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2)) (volume.prod volume) :=
      huvJ_int.neg
    simp_rw [hsplit]
    rw [integral_sub hneg_int hswap_int, integral_neg, hswap_eq]
    have hDD : ∫ z in D ×ˢ D, (u z.1 * v z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2
          ∂(volume.prod volume) =
        ∫ z, (u z.1 * v z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2 ∂(volume.prod volume) := by
      rw [← integral_indicator (hD.measurableSet.prod hD.measurableSet)]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ D ×ˢ D
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz]
        have hzero : u z.1 * v z.2 = 0 := by
          by_contra hne
          exact hz ⟨hu_D (subset_closure (left_ne_zero_of_mul hne)),
            hv_D (subset_closure (right_ne_zero_of_mul hne))⟩
        dsimp only; rw [hzero, zero_mul]
    rw [hDD]; ring
  -- Negate `hsys.tendsto_dirichletForm` and match the LHS via Fubini.
  have hlim := (hsys.tendsto_dirichletForm hD hu_supp hv_supp hu_lip hv_lip hu_D hv_D).neg
  rw [hrhs_eq] at hlim
  have hu_memLp : MemLp u 2 (volume.restrict D) :=
    (hu_lip.continuous.memLp_of_hasCompactSupport hu_supp : MemLp u 2 volume).restrict D
  have hv_memLp : MemLp v 2 (volume.restrict D) :=
    (hv_lip.continuous.memLp_of_hasCompactSupport hv_supp : MemLp v 2 volume).restrict D
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hprod_int := hpD.integrable_prod_mul_kernel_mul ht hu_memLp hv_memLp
  have hlhs_fub : ∫ z in D ×ˢ D, t⁻¹ * (u z.1 * v z.2) * pD D t z.1 z.2 ∂(volume.prod volume) =
      t⁻¹ * ∫ x in D, u x * ∫ y in D, pD D t x y * v y := by
    have hfac : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        t⁻¹ * (u z.1 * v z.2) * pD D t z.1 z.2 =
          t⁻¹ * (u z.1 * pD D t z.1 z.2 * v z.2) := fun _ ↦ by ring
    simp_rw [hfac]
    rw [integral_const_mul, ← Measure.prod_restrict, integral_prod _ hprod_int]
    congr 1
    refine setIntegral_congr_fun hD.measurableSet fun x _ ↦ ?_
    have hmul : ∀ y, u x * pD D t x y * v y = u x * (pD D t x y * v y) := fun _ ↦ by ring
    simp_rw [hmul, integral_const_mul]
  rw [hlhs_fub]
  have hsub : ∀ x, u x * (v x - ∫ y in D, pD D t x y * v y) =
      -(u x * ∫ y in D, pD D t x y * v y) := fun x ↦ by
    have := huv_zero x; linarith
  simp_rw [hsub, integral_neg]
  ring

private noncomputable abbrev prodVolRestrict {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (volume.prod volume).restrict (D ×ˢ D)

private noncomputable abbrev scaledKernelLiminf {d : ℕ}
    (pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (D : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  liminf (fun t : ℝ ↦
    ∫⁻ z, ENNReal.ofReal (t⁻¹ * G z * pD D t z.1 z.2) ∂prodVolRestrict D)
    (nhdsWithin 0 (Ioi 0))

/-- Step 1 of weighted disjoint-support Fatou: any finite nonnegative linear combination of disjoint
compactly supported Lipschitz tensor products bounded by `G` on `D ×ˢ D` has jump integral
bounded by the `liminf` of the scaled heat-kernel integral. -/
private lemma lintegral_finsetSum_mul_jumpKernel_le_liminf
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {ι : Type*} (I : Finset ι) (c : ι → ℝ)
    (u v : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (hc_nn : ∀ i ∈ I, 0 ≤ c i)
    (hu_nn : ∀ i ∈ I, ∀ x, 0 ≤ u i x)
    (hv_nn : ∀ i ∈ I, ∀ y, 0 ≤ v i y)
    (hsupp : ∀ i ∈ I, HasCompactSupport (u i) ∧ HasCompactSupport (v i))
    (hlip : ∀ i ∈ I, (∃ K, LipschitzWith K (u i)) ∧ (∃ K, LipschitzWith K (v i)))
    (hsub : ∀ i ∈ I, tsupport (u i) ⊆ D ∧ tsupport (v i) ⊆ D)
    (hdisj : ∀ i ∈ I, Disjoint (tsupport (u i)) (tsupport (v i)))
    (hle_G : ∀ z ∈ D ×ˢ D, ∑ i ∈ I, c i * (u i z.1 * v i z.2) ≤ G z) :
    ∫⁻ z in D ×ˢ D, ENNReal.ofReal ((∑ i ∈ I, c i * (u i z.1 * v i z.2)) *
        stableLikeJumpKernel β α ψ κ z.1 z.2) ∂(volume.prod volume) ≤
      scaledKernelLiminf pD D G := by
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hadm := hsys.admissible
  let μ2 := prodVolRestrict D
  let L := scaledKernelLiminf pD D G
  change ∫⁻ z, ENNReal.ofReal ((∑ i ∈ I, c i * (u i z.1 * v i z.2)) *
      stableLikeJumpKernel β α ψ κ z.1 z.2) ∂μ2 ≤ L
  have hterm_lim : ∀ i ∈ I, Tendsto
      (fun t : ℝ ↦ c i * ∫ z in D ×ˢ D, t⁻¹ * (u i z.1 * v i z.2) * pD D t z.1 z.2
        ∂(volume.prod volume))
      (nhdsWithin 0 (Ioi 0))
      (nhds (c i * ∫ z in D ×ˢ D, (u i z.1 * v i z.2) *
        stableLikeJumpKernel β α ψ κ z.1 z.2 ∂(volume.prod volume))) := by
    intro i hi
    obtain ⟨K_u, hKu⟩ := (hlip i hi).1
    obtain ⟨K_v, hKv⟩ := (hlip i hi).2
    exact (hsys.tendsto_inv_mul_integral_mul_subMarkovOp_of_disjoint hD
      (hsupp i hi).1 (hsupp i hi).2 hKu hKv (hsub i hi).1 (hsub i hi).2 (hdisj i hi)).const_mul
      (c i)
  have hsum_lim : Tendsto
      (fun t : ℝ ↦ ENNReal.ofReal (∑ i ∈ I, c i *
        ∫ z in D ×ˢ D, t⁻¹ * (u i z.1 * v i z.2) * pD D t z.1 z.2 ∂(volume.prod volume)))
      (nhdsWithin 0 (Ioi 0))
      (nhds (ENNReal.ofReal (∑ i ∈ I, c i *
        ∫ z in D ×ˢ D, (u i z.1 * v i z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2
          ∂(volume.prod volume)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_finsetSum I hterm_lim)
  have hsum_le_L : ENNReal.ofReal (∑ i ∈ I, c i *
      ∫ z in D ×ˢ D, (u i z.1 * v i z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2
        ∂(volume.prod volume)) ≤ L := by
    rw [← hsum_lim.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hterm_int : ∀ i ∈ I, Integrable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          c i * (t⁻¹ * (u i z.1 * v i z.2) * pD D t z.1 z.2)) μ2 := by
      intro i hi
      obtain ⟨K_u, hKu⟩ := (hlip i hi).1
      obtain ⟨K_v, hKv⟩ := (hlip i hi).2
      have hu_l2 : MemLp (u i) 2 (volume.restrict D) :=
        (hKu.continuous.memLp_of_hasCompactSupport (hsupp i hi).1 : MemLp (u i) 2 volume).restrict D
      have hv_l2 : MemLp (v i) 2 (volume.restrict D) :=
        (hKv.continuous.memLp_of_hasCompactSupport (hsupp i hi).2 : MemLp (v i) 2 volume).restrict D
      have hbase := hpD.integrable_prod_mul_kernel_mul ht hu_l2 hv_l2
      rw [Measure.prod_restrict] at hbase
      exact (hbase.const_mul (c i * t⁻¹)).congr (ae_of_all _ fun z ↦ by ring)
    have hsum_int : Integrable (fun z ↦ ∑ i ∈ I, c i *
        (t⁻¹ * (u i z.1 * v i z.2) * pD D t z.1 z.2)) μ2 :=
      integrable_finsetSum I hterm_int
    have hsum_nn : 0 ≤ᵐ[μ2] fun z ↦ ∑ i ∈ I, c i *
        (t⁻¹ * (u i z.1 * v i z.2) * pD D t z.1 z.2) :=
      ae_of_all _ fun z ↦ Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hc_nn i hi) (mul_nonneg (mul_nonneg (inv_nonneg.mpr ht.le)
          (mul_nonneg (hu_nn i hi z.1) (hv_nn i hi z.2)))
          (hpD.nonneg ht z.1 z.2))
    have hlhs_eq : ENNReal.ofReal (∑ i ∈ I, c i *
        ∫ z in D ×ˢ D, t⁻¹ * (u i z.1 * v i z.2) * pD D t z.1 z.2 ∂(volume.prod volume)) =
        ∫⁻ z, ENNReal.ofReal (∑ i ∈ I, c i *
          (t⁻¹ * (u i z.1 * v i z.2) * pD D t z.1 z.2)) ∂μ2 := by
      have h1 : (∑ i ∈ I, c i *
          ∫ z in D ×ˢ D, t⁻¹ * (u i z.1 * v i z.2) * pD D t z.1 z.2 ∂(volume.prod volume)) =
          ∫ z, (∑ i ∈ I, c i * (t⁻¹ * (u i z.1 * v i z.2) * pD D t z.1 z.2)) ∂μ2 := by
        rw [integral_finsetSum I hterm_int]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_const_mul]
      rw [h1, ofReal_integral_eq_lintegral_ofReal hsum_int hsum_nn]
    rw [hlhs_eq]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (hD.measurableSet.prod hD.measurableSet)] with z hz
    refine ENNReal.ofReal_le_ofReal ?_
    have hfac : ∑ i ∈ I, c i * (t⁻¹ * (u i z.1 * v i z.2) * pD D t z.1 z.2) =
        t⁻¹ * (∑ i ∈ I, c i * (u i z.1 * v i z.2)) * pD D t z.1 z.2 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hle_G z hz) (inv_nonneg.mpr ht.le))
      (hpD.nonneg ht z.1 z.2)
  have hterm_J_int : ∀ i ∈ I, Integrable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        c i * ((u i z.1 * v i z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2)) μ2 := by
    intro i hi
    obtain ⟨K_u, hKu⟩ := (hlip i hi).1
    obtain ⟨K_v, hKv⟩ := (hlip i hi).2
    have hmeas : AEStronglyMeasurable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (u i z.1 * v i z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2) μ2 :=
      ((hKu.continuous.comp continuous_fst).mul
        (hKv.continuous.comp continuous_snd)).aestronglyMeasurable.mul
        (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff).aestronglyMeasurable
    have hbase : Integrable
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (u i z.1 * v i z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2) μ2 := by
      by_cases hne_prod : (tsupport (u i) ×ˢ tsupport (v i)).Nonempty
      · obtain ⟨M_u, hMu⟩ := (hsupp i hi).1.exists_bound_of_continuous hKu.continuous
        obtain ⟨M_v, hMv⟩ := (hsupp i hi).2.exists_bound_of_continuous hKv.continuous
        obtain ⟨L₃, _, _, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
        have hprod_comp : IsCompact (tsupport (u i) ×ˢ tsupport (v i)) :=
          (hsupp i hi).1.prod (hsupp i hi).2
        obtain ⟨z₀, hz₀, hz₀_min⟩ := hprod_comp.exists_isMinOn hne_prod
          (continuous_fst.dist continuous_snd).continuousOn
        have hδ_pos : 0 < dist z₀.1 z₀.2 := dist_pos.mpr fun heq ↦
          Set.disjoint_left.mp (hdisj i hi) hz₀.1 (heq ▸ hz₀.2)
        let C : ℝ :=
          max M_u 0 * max M_v 0 * (L₃ * stableLikeRadialProfile β d α ψ (dist z₀.1 z₀.2))
        have hC_int : Integrable ((tsupport (u i) ×ˢ tsupport (v i)).indicator (fun _ ↦ C)) μ2 :=
          ((integrableOn_const (hs := hprod_comp.measure_lt_top.ne)).integrable_indicator
            hprod_comp.isClosed.measurableSet).restrict
        refine hC_int.mono' hmeas (ae_of_all _ fun z ↦ ?_)
        by_cases hz : z ∈ tsupport (u i) ×ˢ tsupport (v i)
        · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
              hadm.hasEllipticHolderJumpCoeff z.1 z.2)]
          have hJ_le : stableLikeJumpKernel β α ψ κ z.1 z.2 ≤
              L₃ * stableLikeRadialProfile β d α ψ (dist z₀.1 z₀.2) := by
            have h1 := (stableLikeJumpKernel_bounds hadm.hasTemperingProfile hκ z.1 z.2).2
            have hdist : dist z₀.1 z₀.2 ≤ ‖z.1 - z.2‖ := by
              rw [← dist_eq_norm]; exact hz₀_min hz
            exact h1.trans (mul_le_mul_of_nonneg_left
              (stableLikeRadialProfile_antitoneOn d hadm.alpha_pos.le hadm.hasTemperingProfile
                hδ_pos (hδ_pos.trans_le hdist) hdist) hκ.L₃_pos.le)
          exact mul_le_mul
            (mul_le_mul (by simpa only [Real.norm_eq_abs] using (hMu z.1).trans (le_max_left _ _))
              (by simpa only [Real.norm_eq_abs] using (hMv z.2).trans (le_max_left _ _))
              (abs_nonneg _) (le_max_right _ _))
            hJ_le (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
              hadm.hasEllipticHolderJumpCoeff z.1 z.2)
            (mul_nonneg (le_max_right _ _) (le_max_right _ _))
        · rw [Set.indicator_of_notMem hz, Real.norm_eq_abs]
          have hzero : u i z.1 * v i z.2 = 0 := by
            by_contra hne
            exact hz ⟨subset_closure (left_ne_zero_of_mul hne),
              subset_closure (right_ne_zero_of_mul hne)⟩
          rw [hzero, zero_mul, abs_zero]
      · rw [Set.not_nonempty_iff_eq_empty] at hne_prod
        have hzero : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (u i z.1 * v i z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2 = 0 := fun z ↦ by
          have h1 : u i z.1 * v i z.2 = 0 := by
            by_contra hne
            have hmem : z ∈ tsupport (u i) ×ˢ tsupport (v i) :=
              ⟨subset_closure (left_ne_zero_of_mul hne),
                subset_closure (right_ne_zero_of_mul hne)⟩
            rw [hne_prod] at hmem; exact hmem
          rw [h1, zero_mul]
        simp_rw [hzero]; exact integrable_zero _ _ _
    exact hbase.const_mul (c i)
  have hsum_J_int : Integrable (fun z ↦ (∑ i ∈ I, c i * (u i z.1 * v i z.2)) *
      stableLikeJumpKernel β α ψ κ z.1 z.2) μ2 := by
    refine (integrable_finsetSum I hterm_J_int).congr (ae_of_all _ fun z ↦ ?_)
    dsimp only [Finset.sum_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_J_nn : 0 ≤ᵐ[μ2] fun z ↦ (∑ i ∈ I, c i * (u i z.1 * v i z.2)) *
      stableLikeJumpKernel β α ψ κ z.1 z.2 :=
    ae_of_all _ fun z ↦ mul_nonneg (Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hc_nn i hi) (mul_nonneg (hu_nn i hi z.1) (hv_nn i hi z.2)))
      (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff z.1 z.2)
  have hJ_eq : ∫⁻ z, ENNReal.ofReal ((∑ i ∈ I, c i * (u i z.1 * v i z.2)) *
      stableLikeJumpKernel β α ψ κ z.1 z.2) ∂μ2 =
      ENNReal.ofReal (∑ i ∈ I, c i *
        ∫ z in D ×ˢ D, (u i z.1 * v i z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2
          ∂(volume.prod volume)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsum_J_int hsum_J_nn]
    congr 1
    have hfac : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (∑ i ∈ I, c i * (u i z.1 * v i z.2)) * stableLikeJumpKernel β α ψ κ z.1 z.2) =
        fun z ↦ ∑ i ∈ I, c i * ((u i z.1 * v i z.2) * stableLikeJumpKernel β α ψ κ z.1 z.2) := by
      ext z; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfac, integral_finsetSum I hterm_J_int]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul]
  rw [hJ_eq]; exact hsum_le_L

/-- Step 2 of weighted disjoint-support Fatou: for any finite family `S` of separated dyadic box
pairs inside `D ×ˢ D` and nonnegative weights `c` bounded by `G` on each closed box pair, the
dyadic step function has jump integral bounded by `L`. -/
private lemma lintegral_dyadicStep_mul_jumpKernel_le_liminf
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_nn : ∀ x ∈ D, ∀ y ∈ D, 0 ≤ G (x, y))
    (m : ℕ) (S : Finset ((Fin d → ℤ) × (Fin d → ℤ)))
    (hS_sep : ∀ q ∈ S, ∃ j : Fin d, 2 ≤ |q.1 j - q.2 j|)
    (hS_sub : ∀ q ∈ S, closedDyadicBox d m q.1 ⊆ D ∧ closedDyadicBox d m q.2 ⊆ D)
    (c : ((Fin d → ℤ) × (Fin d → ℤ)) → ℝ)
    (hc_nn : ∀ q ∈ S, 0 ≤ c q)
    (hc_le : ∀ q ∈ S, ∀ z ∈ closedDyadicBox d m q.1 ×ˢ closedDyadicBox d m q.2, c q ≤ G z) :
    ∫⁻ z in D ×ˢ D, ENNReal.ofReal ((∑ q ∈ S, c q *
        ((openDyadicBox d m q.1).indicator (fun _ ↦ (1 : ℝ)) z.1 *
          (openDyadicBox d m q.2).indicator (fun _ ↦ (1 : ℝ)) z.2)) *
        stableLikeJumpKernel β α ψ κ z.1 z.2) ∂(volume.prod volume) ≤
      scaledKernelLiminf pD D G := by
  have hd : 1 ≤ d := hsys.admissible.one_le_dim
  have hadm := hsys.admissible
  let μ2 := prodVolRestrict D
  let L := scaledKernelLiminf pD D G
  let h_step : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ∑ q ∈ S, c q * ((openDyadicBox d m q.1).indicator (fun _ ↦ (1 : ℝ)) z.1 *
      (openDyadicBox d m q.2).indicator (fun _ ↦ (1 : ℝ)) z.2)
  let g_k : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun k z ↦
    ∑ q ∈ S, c q * (dyadicBoxInnerTent d m k q.1 z.1 * dyadicBoxInnerTent d m k q.2 z.2)
  have hopen_sub_closed : ∀ q : Fin d → ℤ, openDyadicBox d m q ⊆ closedDyadicBox d m q :=
    fun _ _ hx j ↦ ⟨(hx j).1.le, (hx j).2.le⟩
  have hk_le_L : ∀ k : ℕ,
      ∫⁻ z, ENNReal.ofReal (g_k k z * stableLikeJumpKernel β α ψ κ z.1 z.2) ∂μ2 ≤ L := by
    intro k
    refine lintegral_finsetSum_mul_jumpKernel_le_liminf hsys hD S c
      (fun q ↦ dyadicBoxInnerTent d m k q.1) (fun q ↦ dyadicBoxInnerTent d m k q.2)
      hc_nn
      (fun q _ x ↦ ((dyadicBoxInnerTent_props hd m k q.1).1 x).1)
      (fun q _ y ↦ ((dyadicBoxInnerTent_props hd m k q.2).1 y).1)
      (fun q _ ↦ ⟨(dyadicBoxInnerTent_props hd m k q.1).2.2.1,
        (dyadicBoxInnerTent_props hd m k q.2).2.2.1⟩)
      (fun q _ ↦ ⟨(dyadicBoxInnerTent_props hd m k q.1).2.1,
        (dyadicBoxInnerTent_props hd m k q.2).2.1⟩)
      (fun q hq ↦ ⟨(dyadicBoxInnerTent_props hd m k q.1).2.2.2.trans
          ((hopen_sub_closed q.1).trans (hS_sub q hq).1),
        (dyadicBoxInnerTent_props hd m k q.2).2.2.2.trans
          ((hopen_sub_closed q.2).trans (hS_sub q hq).2)⟩)
      (fun q hq ↦ (disjoint_closedDyadicBox_of_sep (hS_sep q hq)).mono
        ((dyadicBoxInnerTent_props hd m k q.1).2.2.2.trans (hopen_sub_closed q.1))
        ((dyadicBoxInnerTent_props hd m k q.2).2.2.2.trans (hopen_sub_closed q.2)))
      (fun z hz ↦ ?_)
    by_cases hex : ∃ q₀ ∈ S, z.1 ∈ openDyadicBox d m q₀.1 ∧ z.2 ∈ openDyadicBox d m q₀.2
    · obtain ⟨q₀, hq₀, hz₁, hz₂⟩ := hex
      have hsum_single : ∑ q ∈ S, c q *
          (dyadicBoxInnerTent d m k q.1 z.1 * dyadicBoxInnerTent d m k q.2 z.2) =
          c q₀ * (dyadicBoxInnerTent d m k q₀.1 z.1 * dyadicBoxInnerTent d m k q₀.2 z.2) := by
        refine Finset.sum_eq_single q₀ (fun q _ hne ↦ ?_) (fun hnot ↦ absurd hq₀ hnot)
        have hdisj_or : z.1 ∉ openDyadicBox d m q.1 ∨ z.2 ∉ openDyadicBox d m q.2 := by
          by_contra hboth; push Not at hboth
          have h1 : q.1 = q₀.1 := by
            by_contra hne1
            exact Set.disjoint_left.mp (disjoint_openDyadicBox_of_ne hne1) hboth.1 hz₁
          have h2 : q.2 = q₀.2 := by
            by_contra hne2
            exact Set.disjoint_left.mp (disjoint_openDyadicBox_of_ne hne2) hboth.2 hz₂
          exact hne (Prod.ext h1 h2)
        rcases hdisj_or with hnot1 | hnot2
        · have h0 : dyadicBoxInnerTent d m k q.1 z.1 = 0 := by
            by_contra hne0
            exact hnot1 ((dyadicBoxInnerTent_props hd m k q.1).2.2.2 (subset_closure hne0))
          rw [h0, zero_mul, mul_zero]
        · have h0 : dyadicBoxInnerTent d m k q.2 z.2 = 0 := by
            by_contra hne0
            exact hnot2 ((dyadicBoxInnerTent_props hd m k q.2).2.2.2 (subset_closure hne0))
          rw [h0, mul_zero, mul_zero]
      rw [hsum_single]
      have hprod_le1 : dyadicBoxInnerTent d m k q₀.1 z.1 *
          dyadicBoxInnerTent d m k q₀.2 z.2 ≤ 1 := by
        have hb1 := (dyadicBoxInnerTent_props hd m k q₀.1).1 z.1
        have hb2 := (dyadicBoxInnerTent_props hd m k q₀.2).1 z.2
        nlinarith
      calc c q₀ * (dyadicBoxInnerTent d m k q₀.1 z.1 * dyadicBoxInnerTent d m k q₀.2 z.2)
          ≤ c q₀ * 1 := mul_le_mul_of_nonneg_left hprod_le1 (hc_nn q₀ hq₀)
        _ = c q₀ := mul_one _
        _ ≤ G z := hc_le q₀ hq₀ z ⟨hopen_sub_closed q₀.1 hz₁, hopen_sub_closed q₀.2 hz₂⟩
    · push Not at hex
      have hsum_zero : ∑ q ∈ S, c q *
          (dyadicBoxInnerTent d m k q.1 z.1 * dyadicBoxInnerTent d m k q.2 z.2) = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        by_cases hz₁ : z.1 ∈ openDyadicBox d m q.1
        · have hnot2 := hex q hq hz₁
          have h0 : dyadicBoxInnerTent d m k q.2 z.2 = 0 := by
            by_contra hne0
            exact hnot2 ((dyadicBoxInnerTent_props hd m k q.2).2.2.2 (subset_closure hne0))
          rw [h0, mul_zero, mul_zero]
        · have h0 : dyadicBoxInnerTent d m k q.1 z.1 = 0 := by
            by_contra hne0
            exact hz₁ ((dyadicBoxInnerTent_props hd m k q.1).2.2.2 (subset_closure hne0))
          rw [h0, zero_mul, mul_zero]
      rw [hsum_zero]
      exact hG_nn z.1 hz.1 z.2 hz.2
  have hgk_meas : ∀ k, Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (g_k k z * stableLikeJumpKernel β α ψ κ z.1 z.2)) := fun k ↦ by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_
      (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff))
    refine Finset.measurable_sum S fun q _ ↦ Measurable.const_mul ?_ (c q)
    obtain ⟨_, hKu⟩ := (dyadicBoxInnerTent_props hd m k q.1).2.1
    obtain ⟨_, hKv⟩ := (dyadicBoxInnerTent_props hd m k q.2).2.1
    exact (hKu.continuous.comp continuous_fst).measurable.mul
      (hKv.continuous.comp continuous_snd).measurable
  have hlim_k : ∀ z, Tendsto
      (fun k : ℕ ↦ ENNReal.ofReal (g_k k z * stableLikeJumpKernel β α ψ κ z.1 z.2))
      atTop (nhds (ENNReal.ofReal (h_step z * stableLikeJumpKernel β α ψ κ z.1 z.2))) := by
    intro z
    refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.mul_const _ ?_)
    exact tendsto_finsetSum S fun q _ ↦
      ((tendsto_dyadicBoxInnerTent hd m q.1 z.1).mul
        (tendsto_dyadicBoxInnerTent hd m q.2 z.2)).const_mul (c q)
  change ∫⁻ z, ENNReal.ofReal (h_step z * stableLikeJumpKernel β α ψ κ z.1 z.2) ∂μ2 ≤ L
  calc ∫⁻ z, ENNReal.ofReal (h_step z * stableLikeJumpKernel β α ψ κ z.1 z.2) ∂μ2
      = ∫⁻ z, liminf (fun k : ℕ ↦
          ENNReal.ofReal (g_k k z * stableLikeJumpKernel β α ψ κ z.1 z.2)) atTop ∂μ2 := by
        refine lintegral_congr fun z ↦ (hlim_k z).liminf_eq.symm
    _ ≤ liminf (fun k : ℕ ↦
          ∫⁻ z, ENNReal.ofReal (g_k k z * stableLikeJumpKernel β α ψ κ z.1 z.2) ∂μ2) atTop :=
        lintegral_liminf_le hgk_meas
    _ ≤ L := liminf_le_of_frequently_le' (Frequently.of_forall hk_le_L)

/-- Step 3 of weighted disjoint-support Fatou: pointwise convergence of the dyadic infimum step
approximants to `G z` at any non-dyadic off-diagonal point `z ∈ D ×ˢ D`. -/
private lemma tendsto_dyadicInfStep_at {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : ContinuousOn G (D ×ˢ D))
    (boxGrid : ℕ → Finset (Fin d → ℤ))
    (hboxGrid : ∀ m, boxGrid m =
      Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-((m : ℤ) * 2 ^ m)) ((m : ℤ) * 2 ^ m))
    (S : ℕ → Finset ((Fin d → ℤ) × (Fin d → ℤ)))
    (hS_iff : ∀ m q, q ∈ S m ↔ q.1 ∈ boxGrid m ∧ q.2 ∈ boxGrid m ∧
      (∃ j : Fin d, 2 ≤ |q.1 j - q.2 j|) ∧
      closedDyadicBox d m q.1 ⊆ D ∧ closedDyadicBox d m q.2 ⊆ D)
    (c : ℕ → ((Fin d → ℤ) × (Fin d → ℤ)) → ℝ)
    (hc_def : ∀ m q, c m q = sInf (G '' (closedDyadicBox d m q.1 ×ˢ closedDyadicBox d m q.2)))
    (hc_le : ∀ m, ∀ q ∈ S m, ∀ w ∈ closedDyadicBox d m q.1 ×ˢ closedDyadicBox d m q.2,
      c m q ≤ G w)
    {z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hzD : z ∈ D ×ˢ D) (hne : z.1 ≠ z.2)
    (hnd1 : ∀ (j : Fin d) (m : ℕ) (k : ℤ), z.1 j ≠ (k : ℝ) * (2 : ℝ)⁻¹ ^ m)
    (hnd2 : ∀ (j : Fin d) (m : ℕ) (k : ℤ), z.2 j ≠ (k : ℝ) * (2 : ℝ)⁻¹ ^ m) :
    Tendsto (fun m : ℕ ↦ ∑ q ∈ S m, c m q *
      ((openDyadicBox d m q.1).indicator (fun _ ↦ (1 : ℝ)) z.1 *
        (openDyadicBox d m q.2).indicator (fun _ ↦ (1 : ℝ)) z.2)) atTop (nhds (G z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont_at : ContinuousAt G z := hG_cont.continuousAt ((hD.prod hD).mem_nhds hzD)
  obtain ⟨δG, hδG_pos, hδG⟩ := Metric.continuousAt_iff.mp hcont_at ε hε
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.isOpen_iff.mp hD z.1 hzD.1
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.isOpen_iff.mp hD z.2 hzD.2
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, z.1 j₀ ≠ z.2 j₀ := by
    by_contra hall; push Not at hall; exact hne (PiLp.ext hall)
  have hgap_pos : 0 < |z.1 j₀ - z.2 j₀| := abs_pos.mpr (sub_ne_zero.mpr hj₀)
  let δ : ℝ := min (min δG (min δ1 δ2)) (|z.1 j₀ - z.2 j₀| / 4)
  have hδ_pos : 0 < δ := lt_min (lt_min hδG_pos (lt_min hδ1_pos hδ2_pos)) (by positivity)
  let B : ℝ := max (‖z.1‖) (‖z.2‖) + 2
  have hpow_lim : Tendsto (fun m : ℕ ↦ (Real.sqrt d + 1) * (2 : ℝ)⁻¹ ^ m) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = (Real.sqrt d + 1) * 0 := by ring
    rw [h0]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.mp ((tendsto_order.mp hpow_lim).2 δ hδ_pos)
  obtain ⟨m₂, hm₂⟩ := exists_nat_ge B
  refine eventually_atTop.mpr ⟨max m₁ m₂, fun m hm ↦ ?_⟩
  have hm1 : m₁ ≤ m := (le_max_left _ _).trans hm
  have hm2 : m₂ ≤ m := (le_max_right _ _).trans hm
  have hstep_small : (Real.sqrt d + 1) * (2 : ℝ)⁻¹ ^ m < δ := hm₁ m hm1
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hinv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
  let q₁ : Fin d → ℤ := fun j ↦ Int.floor (z.1 j * (2 : ℝ) ^ m)
  let q₂ : Fin d → ℤ := fun j ↦ Int.floor (z.2 j * (2 : ℝ) ^ m)
  have hz1_box : z.1 ∈ openDyadicBox d m q₁ := fun j ↦ by
    have hfl := Int.floor_le (z.1 j * (2 : ℝ) ^ m)
    have hlt := Int.lt_floor_add_one (z.1 j * (2 : ℝ) ^ m)
    have hne_eq : (q₁ j : ℝ) * (2 : ℝ)⁻¹ ^ m ≠ z.1 j := (hnd1 j m (q₁ j)).symm
    have hle_eq : (q₁ j : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ z.1 j := by
      rw [inv_pow]; exact (mul_inv_le_iff₀ h2m_pos).mpr hfl
    refine ⟨lt_of_le_of_ne hle_eq hne_eq, ?_⟩
    rw [inv_pow]; exact (lt_mul_inv_iff₀ h2m_pos).mpr hlt
  have hz2_box : z.2 ∈ openDyadicBox d m q₂ := fun j ↦ by
    have hfl := Int.floor_le (z.2 j * (2 : ℝ) ^ m)
    have hlt := Int.lt_floor_add_one (z.2 j * (2 : ℝ) ^ m)
    have hne_eq : (q₂ j : ℝ) * (2 : ℝ)⁻¹ ^ m ≠ z.2 j := (hnd2 j m (q₂ j)).symm
    have hle_eq : (q₂ j : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ z.2 j := by
      rw [inv_pow]; exact (mul_inv_le_iff₀ h2m_pos).mpr hfl
    refine ⟨lt_of_le_of_ne hle_eq hne_eq, ?_⟩
    rw [inv_pow]; exact (lt_mul_inv_iff₀ h2m_pos).mpr hlt
  have hdiam : ∀ (x : EuclideanSpace ℝ (Fin d)) (q : Fin d → ℤ),
      x ∈ openDyadicBox d m q → ∀ w ∈ closedDyadicBox d m q, dist w x < δ := by
    intro x q hxq w hwq
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hcoord : ∀ j : Fin d, ‖w j - x j‖ ^ 2 ≤ ((2 : ℝ)⁻¹ ^ m) ^ 2 := fun j ↦ by
      rw [Real.norm_eq_abs]
      have habs : |w j - x j| ≤ (2 : ℝ)⁻¹ ^ m := by
        rw [abs_le]
        obtain ⟨hx1, hx2⟩ := hxq j
        obtain ⟨hw1, hw2⟩ := hwq j
        constructor <;> linarith
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum : ∑ j : Fin d, ‖(w - x) j‖ ^ 2 ≤ (d : ℝ) * ((2 : ℝ)⁻¹ ^ m) ^ 2 := by
      calc ∑ j : Fin d, ‖(w - x) j‖ ^ 2
          ≤ ∑ _j : Fin d, ((2 : ℝ)⁻¹ ^ m) ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord j
        _ = (d : ℝ) * ((2 : ℝ)⁻¹ ^ m) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc Real.sqrt (∑ j : Fin d, ‖(w - x) j‖ ^ 2)
        ≤ Real.sqrt ((d : ℝ) * ((2 : ℝ)⁻¹ ^ m) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt d * (2 : ℝ)⁻¹ ^ m := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hinv_pos.le]
      _ < (Real.sqrt d + 1) * (2 : ℝ)⁻¹ ^ m := by nlinarith
      _ < δ := hstep_small
  have hq_mem : (q₁, q₂) ∈ S m := by
    rw [hS_iff]
    have hgrid : ∀ (x : EuclideanSpace ℝ (Fin d)) (q : Fin d → ℤ),
        (∀ j, q j = Int.floor (x j * (2 : ℝ) ^ m)) → ‖x‖ + 2 ≤ B → q ∈ boxGrid m := by
      intro x q hq hxB
      rw [hboxGrid m, Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc, hq j]
      have hx_le : |x j| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
      have hm_ge : B ≤ (m : ℝ) := hm₂.trans (by exact_mod_cast hm2)
      have hlo : -((m : ℝ) * (2 : ℝ) ^ m) ≤ (Int.floor (x j * (2 : ℝ) ^ m) : ℝ) := by
        have h1 : x j * (2 : ℝ) ^ m - 1 < (Int.floor (x j * (2 : ℝ) ^ m) : ℝ) := by
          linarith [Int.lt_floor_add_one (x j * (2 : ℝ) ^ m)]
        have h2 : -(‖x‖) ≤ x j := by linarith [neg_abs_le (x j)]
        have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        nlinarith
      have hhi : (Int.floor (x j * (2 : ℝ) ^ m) : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ m := by
        have h1 : (Int.floor (x j * (2 : ℝ) ^ m) : ℝ) ≤ x j * (2 : ℝ) ^ m := Int.floor_le _
        have h2 : x j ≤ ‖x‖ := (le_abs_self _).trans hx_le
        nlinarith
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    have hsep : ∃ j : Fin d, 2 ≤ |q₁ j - q₂ j| := by
      refine ⟨j₀, ?_⟩
      have hsmall_gap : (2 : ℝ)⁻¹ ^ m < |z.1 j₀ - z.2 j₀| / 4 := by
        have h1 : (2 : ℝ)⁻¹ ^ m ≤ (Real.sqrt d + 1) * (2 : ℝ)⁻¹ ^ m := by
          nlinarith [Real.sqrt_nonneg d]
        exact h1.trans_lt (hstep_small.trans_le (min_le_right _ _))
      have hgap_mul : (4 : ℝ) < |z.1 j₀ - z.2 j₀| * (2 : ℝ) ^ m := by
        have := mul_lt_mul_of_pos_right hsmall_gap h2m_pos
        rw [inv_pow, inv_mul_cancel₀ h2m_pos.ne'] at this
        linarith
      have hfl1 := Int.floor_le (z.1 j₀ * (2 : ℝ) ^ m)
      have hlt1 := Int.lt_floor_add_one (z.1 j₀ * (2 : ℝ) ^ m)
      have hfl2 := Int.floor_le (z.2 j₀ * (2 : ℝ) ^ m)
      have hlt2 := Int.lt_floor_add_one (z.2 j₀ * (2 : ℝ) ^ m)
      have hreal : (2 : ℝ) ≤ |(q₁ j₀ : ℝ) - (q₂ j₀ : ℝ)| := by
        have hdiff : |(z.1 j₀ - z.2 j₀) * (2 : ℝ) ^ m| = |z.1 j₀ - z.2 j₀| * (2 : ℝ) ^ m := by
          rw [abs_mul, abs_of_pos h2m_pos]
        rw [sub_mul] at hdiff
        rcases le_or_gt (z.1 j₀ * (2 : ℝ) ^ m) (z.2 j₀ * (2 : ℝ) ^ m) with hle | hgt
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdiff
          have : (2 : ℝ) ≤ (q₂ j₀ : ℝ) - (q₁ j₀ : ℝ) := by dsimp only [q₁, q₂]; linarith
          rw [abs_sub_comm]; exact this.trans (le_abs_self _)
        · rw [abs_of_pos (sub_pos.mpr hgt)] at hdiff
          have : (2 : ℝ) ≤ (q₁ j₀ : ℝ) - (q₂ j₀ : ℝ) := by dsimp only [q₁, q₂]; linarith
          exact this.trans (le_abs_self _)
      exact_mod_cast hreal
    refine ⟨hgrid z.1 q₁ (fun _ ↦ rfl) (by dsimp only [B]; linarith [le_max_left ‖z.1‖ ‖z.2‖]),
      hgrid z.2 q₂ (fun _ ↦ rfl) (by dsimp only [B]; linarith [le_max_right ‖z.1‖ ‖z.2‖]),
      hsep,
      fun w hw ↦ hδ1 (Metric.mem_ball.mpr ((hdiam z.1 q₁ hz1_box w hw).trans_le
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))),
      fun w hw ↦ hδ2 (Metric.mem_ball.mpr ((hdiam z.2 q₂ hz2_box w hw).trans_le
        ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))⟩
  have hh_eq : ∑ q ∈ S m, c m q *
      ((openDyadicBox d m q.1).indicator (fun _ ↦ (1 : ℝ)) z.1 *
        (openDyadicBox d m q.2).indicator (fun _ ↦ (1 : ℝ)) z.2) = c m (q₁, q₂) := by
    rw [Finset.sum_eq_single (q₁, q₂)]
    · rw [Set.indicator_of_mem hz1_box, Set.indicator_of_mem hz2_box, mul_one, mul_one]
    · intro q _ hne_q
      have hdisj_or : z.1 ∉ openDyadicBox d m q.1 ∨ z.2 ∉ openDyadicBox d m q.2 := by
        by_contra hboth; push Not at hboth
        have h1 : q.1 = q₁ := by
          by_contra hne1
          exact Set.disjoint_left.mp (disjoint_openDyadicBox_of_ne hne1) hboth.1 hz1_box
        have h2 : q.2 = q₂ := by
          by_contra hne2
          exact Set.disjoint_left.mp (disjoint_openDyadicBox_of_ne hne2) hboth.2 hz2_box
        exact hne_q (Prod.ext h1 h2)
      rcases hdisj_or with h1 | h2
      · rw [Set.indicator_of_notMem h1, zero_mul, mul_zero]
      · rw [Set.indicator_of_notMem h2, mul_zero, mul_zero]
    · intro hnot; exact absurd hq_mem hnot
  rw [hh_eq, Real.dist_eq]
  have hcz_le : c m (q₁, q₂) ≤ G z :=
    hc_le m (q₁, q₂) hq_mem z
      ⟨fun j ↦ ⟨(hz1_box j).1.le, (hz1_box j).2.le⟩,
       fun j ↦ ⟨(hz2_box j).1.le, (hz2_box j).2.le⟩⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hcz_le), neg_sub]
  have hprod_comp : IsCompact (closedDyadicBox d m q₁ ×ˢ closedDyadicBox d m q₂) :=
    (isCompact_closedDyadicBox d m q₁).prod (isCompact_closedDyadicBox d m q₂)
  have hprod_ne : (closedDyadicBox d m q₁ ×ˢ closedDyadicBox d m q₂).Nonempty :=
    ⟨z, fun j ↦ ⟨(hz1_box j).1.le, (hz1_box j).2.le⟩,
        fun j ↦ ⟨(hz2_box j).1.le, (hz2_box j).2.le⟩⟩
  have hprod_sub : closedDyadicBox d m q₁ ×ˢ closedDyadicBox d m q₂ ⊆ D ×ˢ D := by
    rw [hS_iff] at hq_mem
    exact Set.prod_mono hq_mem.2.2.2.1 hq_mem.2.2.2.2
  obtain ⟨w₀, hw₀, hw₀_min⟩ := hprod_comp.exists_isMinOn hprod_ne (hG_cont.mono hprod_sub)
  have hle_c : G w₀ ≤ c m (q₁, q₂) := by
    rw [hc_def m (q₁, q₂)]
    refine le_csInf (hprod_ne.image G) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hw₀_min hw
  have hw₀_dist : dist w₀ z < δG := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(hdiam z.1 q₁ hz1_box w₀.1 hw₀.1).trans_le
        ((min_le_left _ _).trans (min_le_left _ _)),
      (hdiam z.2 q₂ hz2_box w₀.2 hw₀.2).trans_le
        ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hGw₀ := hδG hw₀_dist
  rw [Real.dist_eq] at hGw₀
  linarith [neg_abs_le (G w₀ - G z)]

/-- Weighted disjoint-support Fatou lower bound on an open set $D$: for any nonnegative function
$G : \mathbb{R}^d \times \mathbb{R}^d \to \mathbb{R}$ that is continuous on $D \times D$,
$\iint_{D \times D} G(x, y)\,J(x, y)\,\mathrm{d}x\,\mathrm{d}y \le
\liminf_{t \downarrow 0} \iint_{D \times D} t^{-1} G(x, y)\,p_D(t, x, y)\,\mathrm{d}x\,\mathrm{d}y$
in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem lintegral_mul_jumpKernel_le_liminf (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {G : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hG_cont : ContinuousOn G (D ×ˢ D))
    (hG_nn : ∀ x ∈ D, ∀ y ∈ D, 0 ≤ G (x, y)) :
    ∫⁻ z in D ×ˢ D,
        ENNReal.ofReal (G z * stableLikeJumpKernel β α ψ κ z.1 z.2)
        ∂(volume.prod volume) ≤
      liminf (fun t : ℝ ↦
        ∫⁻ z in D ×ˢ D,
          ENNReal.ofReal (t⁻¹ * G z * pD D t z.1 z.2)
          ∂(volume.prod volume)) (nhdsWithin 0 (Ioi 0)) := by
  have hd : 1 ≤ d := hsys.admissible.one_le_dim
  have hadm := hsys.admissible
  let μ2 := prodVolRestrict D
  let L := scaledKernelLiminf pD D G
  let boxGrid : ℕ → Finset (Fin d → ℤ) := fun m ↦
    Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-((m : ℤ) * 2 ^ m)) ((m : ℤ) * 2 ^ m)
  let S_set : ℕ → Set ((Fin d → ℤ) × (Fin d → ℤ)) := fun m ↦
    {q | q.1 ∈ boxGrid m ∧ q.2 ∈ boxGrid m ∧
      (∃ j : Fin d, 2 ≤ |q.1 j - q.2 j|) ∧
      closedDyadicBox d m q.1 ⊆ D ∧ closedDyadicBox d m q.2 ⊆ D}
  have hS_fin : ∀ m, (S_set m).Finite := fun m ↦
    ((boxGrid m).product (boxGrid m)).finite_toSet.subset fun q hq ↦
      Finset.mem_product.mpr ⟨hq.1, hq.2.1⟩
  let S : ℕ → Finset ((Fin d → ℤ) × (Fin d → ℤ)) := fun m ↦ (hS_fin m).toFinset
  have hS_iff : ∀ m q, q ∈ S m ↔ q.1 ∈ boxGrid m ∧ q.2 ∈ boxGrid m ∧
      (∃ j : Fin d, 2 ≤ |q.1 j - q.2 j|) ∧
      closedDyadicBox d m q.1 ⊆ D ∧ closedDyadicBox d m q.2 ⊆ D :=
    fun m q ↦ Set.Finite.mem_toFinset (hS_fin m)
  let c : ℕ → ((Fin d → ℤ) × (Fin d → ℤ)) → ℝ := fun m q ↦
    sInf (G '' (closedDyadicBox d m q.1 ×ˢ closedDyadicBox d m q.2))
  have hc_props : ∀ m, ∀ q ∈ S m, 0 ≤ c m q ∧
      ∀ z ∈ closedDyadicBox d m q.1 ×ˢ closedDyadicBox d m q.2, c m q ≤ G z := by
    intro m q hq
    rw [hS_iff] at hq
    obtain ⟨_, _, _, hsub₁, hsub₂⟩ := hq
    have hbdd : BddBelow (G '' (closedDyadicBox d m q.1 ×ˢ closedDyadicBox d m q.2)) :=
      ⟨0, by rintro _ ⟨z, hz, rfl⟩; exact hG_nn z.1 (hsub₁ hz.1) z.2 (hsub₂ hz.2)⟩
    refine ⟨Real.sInf_nonneg fun _ hy ↦ ?_, fun z hz ↦ csInf_le hbdd ⟨z, hz, rfl⟩⟩
    rcases hy with ⟨z, hz, rfl⟩
    exact hG_nn z.1 (hsub₁ hz.1) z.2 (hsub₂ hz.2)
  let h_step : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun m z ↦
    ∑ q ∈ S m, c m q *
      ((openDyadicBox d m q.1).indicator (fun _ ↦ (1 : ℝ)) z.1 *
        (openDyadicBox d m q.2).indicator (fun _ ↦ (1 : ℝ)) z.2)
  have hm_le_L : ∀ m : ℕ,
      ∫⁻ z, ENNReal.ofReal (h_step m z * stableLikeJumpKernel β α ψ κ z.1 z.2) ∂μ2 ≤ L :=
    fun m ↦ lintegral_dyadicStep_mul_jumpKernel_le_liminf hsys hD hG_nn m (S m)
      (fun q hq ↦ ((hS_iff m q).mp hq).2.2.1)
      (fun q hq ↦ ⟨((hS_iff m q).mp hq).2.2.2.1, ((hS_iff m q).mp hq).2.2.2.2⟩)
      (c m) (fun q hq ↦ (hc_props m q hq).1) (fun q hq ↦ (hc_props m q hq).2)
  have hm_meas : ∀ m, Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (h_step m z * stableLikeJumpKernel β α ψ κ z.1 z.2)) := fun m ↦ by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_
      (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff))
    refine Finset.measurable_sum (S m) fun q _ ↦ Measurable.const_mul ?_ (c m q)
    exact ((measurable_const.indicator (isOpen_openDyadicBox d m q.1).measurableSet).comp
        measurable_fst).mul
      ((measurable_const.indicator (isOpen_openDyadicBox d m q.2).measurableSet).comp
        measurable_snd)
  have hae_lim : ∀ᵐ z ∂μ2, Tendsto
      (fun m : ℕ ↦ ENNReal.ofReal (h_step m z * stableLikeJumpKernel β α ψ κ z.1 z.2))
      atTop (nhds (ENNReal.ofReal (G z * stableLikeJumpKernel β α ψ κ z.1 z.2))) := by
    have hae_nd := ae_restrict_of_ae (s := D ×ˢ D) (ae_nondyadic_offDiag hd)
    filter_upwards [ae_restrict_mem (hD.measurableSet.prod hD.measurableSet), hae_nd] with
      z hzD ⟨hne, hnd1, hnd2⟩
    refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.mul_const _ ?_)
    exact tendsto_dyadicInfStep_at hD hG_cont boxGrid (fun _ ↦ rfl) S hS_iff c (fun _ _ ↦ rfl)
      (fun m q hq ↦ (hc_props m q hq).2) hzD hne hnd1 hnd2
  change ∫⁻ z, ENNReal.ofReal (G z * stableLikeJumpKernel β α ψ κ z.1 z.2) ∂μ2 ≤ L
  calc ∫⁻ z, ENNReal.ofReal (G z * stableLikeJumpKernel β α ψ κ z.1 z.2) ∂μ2
      = ∫⁻ z, liminf (fun m : ℕ ↦
          ENNReal.ofReal (h_step m z * stableLikeJumpKernel β α ψ κ z.1 z.2)) atTop ∂μ2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae_lim] with z hz
        exact hz.liminf_eq.symm
    _ ≤ liminf (fun m : ℕ ↦
          ∫⁻ z, ENNReal.ofReal (h_step m z * stableLikeJumpKernel β α ψ κ z.1 z.2) ∂μ2) atTop :=
        lintegral_liminf_le hm_meas
    _ ≤ L := liminf_le_of_frequently_le' (Frequently.of_forall hm_le_L)

/-- Continuous-function energy lower bound: if $w \in L^2(D)$ is continuous on an open set $D$ and
its Dirichlet quotients on $D$ are bounded above by $M \ge 0$ along $t \downarrow 0$, then
$\frac{1}{2}\iint_{D \times D} (w(x) - w(y))^2 J(x, y)\,\mathrm{d}x\,\mathrm{d}y \le M$
in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem lintegral_sq_sub_mul_jumpKernel_le_of_continuousOn
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn w D) (hw_memLp : MemLp w 2 (volume.restrict D))
    {M : ℝ}
    (hbound : ∀ᶠ t in nhdsWithin 0 (Ioi 0),
      t⁻¹ * ∫ x in D, w x * (w x - subMarkovOp D (pD D) t w volume x) ≤ M) :
    ∫⁻ z in D ×ˢ D,
        ENNReal.ofReal ((w z.1 - w z.2) ^ 2 * stableLikeJumpKernel β α ψ κ z.1 z.2)
        ∂(volume.prod volume) ≤ ENNReal.ofReal (2 * M) := by
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hG_cont : ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (w z.1 - w z.2) ^ 2)
      (D ×ˢ D) :=
    ((hw_cont.comp continuousOn_fst fun z (hz : z ∈ D ×ˢ D) ↦ hz.1).sub
      (hw_cont.comp continuousOn_snd fun z (hz : z ∈ D ×ˢ D) ↦ hz.2)).pow 2
  have hfatou := hsys.lintegral_mul_jumpKernel_le_liminf hD hG_cont (fun _ _ _ _ ↦ sq_nonneg _)
  refine hfatou.trans (liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_))
  filter_upwards [self_mem_nhdsWithin, hbound] with t (ht : 0 < t) htM
  have hid := integral_mul_sub_subMarkovOp_eq hpD ht hw_memLp
  rw [Measure.prod_restrict] at hid
  have hkill_nn : 0 ≤ ∫ x in D, w x ^ 2 * (1 - survivalProb (pD D) D t x volume) :=
    integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (hpD.survivalProb_le_one ht x))
  have hprod_int : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        t⁻¹ * (w z.1 - w z.2) ^ 2 * pD D t z.1 z.2) (D ×ˢ D) (volume.prod volume) := by
    have hbase : IntegrableOn
        (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (w z.1 - w z.2) ^ 2 * pD D t z.1 z.2) (D ×ˢ D) (volume.prod volume) := by
      have h1_orig := hpD.integrableOn_prod_mul_snd ht
        ((memLp_two_iff_integrable_sq hw_memLp.aestronglyMeasurable).mp hw_memLp)
      have h1 : IntegrableOn
          (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            pD D t z.1 z.2 * w z.2 ^ 2) (D ×ˢ D) (volume.prod volume) := by
        rwa [Measure.prod_restrict] at h1_orig
      have h2 := hpD.integrable_prod_mul_kernel_mul ht hw_memLp hw_memLp
      rw [Measure.prod_restrict] at h2
      have h1_symm : IntegrableOn
          (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            pD D t z.1 z.2 * w z.1 ^ 2) (D ×ˢ D) (volume.prod volume) := by
        have hsw := h1_orig.swap
        rw [IntegrableOn, ← Measure.prod_restrict]
        exact hsw.congr (ae_of_all _ fun z ↦ by
          dsimp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
          rw [hpD.symm ht])
      refine ((h1_symm.add h1).sub (h2.const_mul 2)).congr (ae_of_all _ fun z ↦ ?_)
      dsimp only [Pi.add_apply, Pi.sub_apply]; ring
    exact (hbase.const_mul t⁻¹).congr (ae_of_all _ fun z ↦ by ring)
  have hprod_nn : 0 ≤ᵐ[(volume.prod volume).restrict (D ×ˢ D)]
      fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        t⁻¹ * (w z.1 - w z.2) ^ 2 * pD D t z.1 z.2 :=
    ae_of_all _ fun z ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _))
      (hpD.nonneg ht z.1 z.2)
  rw [← ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpull : ∫ z in D ×ˢ D, t⁻¹ * (w z.1 - w z.2) ^ 2 * pD D t z.1 z.2
        ∂(volume.prod volume) =
      t⁻¹ * ∫ z in D ×ˢ D, (w z.1 - w z.2) ^ 2 * pD D t z.1 z.2 ∂(volume.prod volume) := by
    have hfac : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        t⁻¹ * (w z.1 - w z.2) ^ 2 * pD D t z.1 z.2 =
          t⁻¹ * ((w z.1 - w z.2) ^ 2 * pD D t z.1 z.2) := fun _ ↦ by ring
    simp_rw [hfac, integral_const_mul]
  rw [hpull]
  have h1 : (1 / 2 : ℝ) * ∫ z in D ×ˢ D, (w z.1 - w z.2) ^ 2 * pD D t z.1 z.2
        ∂(volume.prod volume) ≤
      ∫ x in D, w x * (w x - subMarkovOp D (pD D) t w volume x) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht.le)
  linarith

end PaperLib.ProbabilityTheory.IsJumpHuntHeatKernel
