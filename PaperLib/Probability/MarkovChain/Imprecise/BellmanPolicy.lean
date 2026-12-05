module

public import PaperLib.Probability.MarkovChain.Imprecise.HittingTimes

/-!
# Imprecise Markov Chains: Bellman Equations, Policy Iteration, and Sharpness Witnesses

This module develops the nonlinear Bellman fixed-point theory, Howard-style policy iteration, and
sharpness counterexamples for discrete-time imprecise Markov chains on finite state spaces:

1. **Nonlinear hitting Bellman operators and unique fixed points**: the lower and upper hitting
   Bellman operators `lowerHittingBellmanOp 𝒯 A` and `upperHittingBellmanOp 𝒯 A`, monotonicity,
   `1`-Lipschitz continuity, fixed-point satisfaction by `realLowerMeanHittingTime` and
   `realUpperMeanHittingTime`, and uniqueness of their real fixed points under uniform
   accessibility.
2. **Policy iteration**: monotone and antitone Howard-style policy-iteration sequences for both the
   lower and upper hitting-time problems, with convergence to `realLowerMeanHittingTime` and
   `realUpperMeanHittingTime`.
3. **Sharpness and benchmark witnesses**: concrete two- and three-state examples exhibiting a
   non-degenerate strict credal gap `realLowerMeanHittingTime < realUpperMeanHittingTime`, failure
   of upper Bellman fixed-point existence without uniform accessibility, and failure of
   simultaneous attainment without separately specified rows.

## Main declarations

* `PaperLib.ProbabilityTheory.lowerHittingBellmanOp`,
  `PaperLib.ProbabilityTheory.upperHittingBellmanOp`,
  `PaperLib.ProbabilityTheory.lowerHittingBellmanOp_realLowerMeanHittingTime`,
  `PaperLib.ProbabilityTheory.eq_realLowerMeanHittingTime_of_fixedPt`,
  `PaperLib.ProbabilityTheory.existsUnique_fixedPt_lowerHittingBellmanOp`,
  `PaperLib.ProbabilityTheory.upperHittingBellmanOp_realUpperMeanHittingTime`,
  `PaperLib.ProbabilityTheory.eq_realUpperMeanHittingTime_of_fixedPt`,
  `PaperLib.ProbabilityTheory.existsUnique_fixedPt_upperHittingBellmanOp`.
* `PaperLib.ProbabilityTheory.antitone_lowerPolicyIteration`,
  `PaperLib.ProbabilityTheory.tendsto_lowerPolicyIteration`,
  `PaperLib.ProbabilityTheory.antitone_and_tendsto_lowerPolicyIteration`,
  `PaperLib.ProbabilityTheory.monotone_upperPolicyIteration`,
  `PaperLib.ProbabilityTheory.tendsto_upperPolicyIteration`,
  `PaperLib.ProbabilityTheory.monotone_and_tendsto_upperPolicyIteration`.
* `PaperLib.ProbabilityTheory.exists_bool_strict_lower_lt_upperMeanHittingTime`,
  `PaperLib.ProbabilityTheory.exists_bool_not_accessible_no_fixedPt_upperHittingBellmanOp`,
  `PaperLib.ProbabilityTheory.exists_fin3_not_ssr_no_simultaneous_lowerMeanHittingTime`.
-/

public section

open MeasureTheory Matrix Finset Set Filter ProbabilityTheory
open scoped ENNReal NNReal Matrix Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Nonlinear Hitting Bellman Operators and Unique Fixed Points -/

section BellmanOperators

variable {X : Type*} [Fintype X]

/-- The **lower hitting Bellman operator**
$(\underline{B}_A f)(x) = 0$ if $x \in A$, and $1 + (\underline{T} f)(x)$ if $x \notin A$. -/
noncomputable def lowerHittingBellmanOp (𝒯 : Set (Matrix X X ℝ)) (A : Set X) (f : X → ℝ)
    (x : X) : ℝ := by
  classical exact if x ∈ A then 0 else 1 + lowerTransitionOp 𝒯 f x

/-- The **upper hitting Bellman operator**
$(\overline{B}_A f)(x) = 0$ if $x \in A$, and $1 + (\overline{T} f)(x)$ if $x \notin A$. -/
noncomputable def upperHittingBellmanOp (𝒯 : Set (Matrix X X ℝ)) (A : Set X) (f : X → ℝ)
    (x : X) : ℝ := by
  classical exact if x ∈ A then 0 else 1 + upperTransitionOp 𝒯 f x

lemma lowerHittingBellmanOp_def (𝒯 : Set (Matrix X X ℝ)) (A : Set X) (f : X → ℝ) :
    lowerHittingBellmanOp 𝒯 A f =
      by classical exact fun x ↦ if x ∈ A then 0 else 1 + lowerTransitionOp 𝒯 f x := by rfl

lemma upperHittingBellmanOp_def (𝒯 : Set (Matrix X X ℝ)) (A : Set X) (f : X → ℝ) :
    upperHittingBellmanOp 𝒯 A f =
      by classical exact fun x ↦ if x ∈ A then 0 else 1 + upperTransitionOp 𝒯 f x := by rfl

@[simp, grind =]
lemma lowerHittingBellmanOp_of_mem (𝒯 : Set (Matrix X X ℝ)) {A : Set X} (f : X → ℝ) {x : X}
    (hx : x ∈ A) : lowerHittingBellmanOp 𝒯 A f x = 0 := by
  classical simp [lowerHittingBellmanOp_def, hx]

@[simp, grind =]
lemma lowerHittingBellmanOp_of_notMem (𝒯 : Set (Matrix X X ℝ)) {A : Set X} (f : X → ℝ) {x : X}
    (hx : x ∉ A) : lowerHittingBellmanOp 𝒯 A f x = 1 + lowerTransitionOp 𝒯 f x := by
  classical simp [lowerHittingBellmanOp_def, hx]

@[simp, grind =]
lemma upperHittingBellmanOp_of_mem (𝒯 : Set (Matrix X X ℝ)) {A : Set X} (f : X → ℝ) {x : X}
    (hx : x ∈ A) : upperHittingBellmanOp 𝒯 A f x = 0 := by
  classical simp [upperHittingBellmanOp_def, hx]

@[simp, grind =]
lemma upperHittingBellmanOp_of_notMem (𝒯 : Set (Matrix X X ℝ)) {A : Set X} (f : X → ℝ) {x : X}
    (hx : x ∉ A) : upperHittingBellmanOp 𝒯 A f x = 1 + upperTransitionOp 𝒯 f x := by
  classical simp [upperHittingBellmanOp_def, hx]

/-- Indicator representation $\underline{B}_A f = \mathbf{1}_{A^c} + \mathbf{1}_{A^c} \cdot
\underline{T} f$. -/
theorem lowerHittingBellmanOp_eq_indicator_add (𝒯 : Set (Matrix X X ℝ)) (A : Set X)
    (f : X → ℝ) :
    lowerHittingBellmanOp 𝒯 A f = Aᶜ.indicator 1 + Aᶜ.indicator (lowerTransitionOp 𝒯 f) := by
  ext x
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx]

/-- Indicator representation $\overline{B}_A f = \mathbf{1}_{A^c} + \mathbf{1}_{A^c} \cdot
\overline{T} f$. -/
theorem upperHittingBellmanOp_eq_indicator_add (𝒯 : Set (Matrix X X ℝ)) (A : Set X)
    (f : X → ℝ) :
    upperHittingBellmanOp 𝒯 A f = Aᶜ.indicator 1 + Aᶜ.indicator (upperTransitionOp 𝒯 f) := by
  ext x
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx]

/-- Monotonicity of `lowerHittingBellmanOp 𝒯 A`. -/
theorem lowerHittingBellmanOp_mono {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) {f g : X → ℝ} (hfg : f ≤ g) :
    lowerHittingBellmanOp 𝒯 A f ≤ lowerHittingBellmanOp 𝒯 A g := by
  intro x
  by_cases hx : x ∈ A
  · simp [hx]
  · simp only [lowerHittingBellmanOp_of_notMem _ _ hx]
    exact add_le_add_right (lowerTransitionOp_mono hne h𝒯 hfg x) 1

/-- Monotonicity of `upperHittingBellmanOp 𝒯 A`. -/
theorem upperHittingBellmanOp_mono {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) {f g : X → ℝ} (hfg : f ≤ g) :
    upperHittingBellmanOp 𝒯 A f ≤ upperHittingBellmanOp 𝒯 A g := by
  intro x
  by_cases hx : x ∈ A
  · simp [hx]
  · simp only [upperHittingBellmanOp_of_notMem _ _ hx]
    exact add_le_add_right (upperTransitionOp_mono hne h𝒯 hfg x) 1

/-- Non-expansiveness (`1`-Lipschitz continuity) of `lowerHittingBellmanOp 𝒯 A`. -/
theorem lipschitzWith_one_lowerHittingBellmanOp {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) :
    LipschitzWith 1 (lowerHittingBellmanOp 𝒯 A) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro x
  by_cases hx : x ∈ A
  · simp [hx]
  · rw [Pi.sub_apply, lowerHittingBellmanOp_of_notMem _ _ hx,
      lowerHittingBellmanOp_of_notMem _ _ hx, add_sub_add_left_eq_sub, Real.norm_eq_abs]
    have hlip := (lipschitzWith_one_lowerTransitionOp hne h𝒯).dist_le_mul f g
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hlip
    exact ((Real.norm_eq_abs ((lowerTransitionOp 𝒯 f - lowerTransitionOp 𝒯 g) x)).symm.trans_le
      (norm_le_pi_norm (lowerTransitionOp 𝒯 f - lowerTransitionOp 𝒯 g) x)).trans hlip

/-- Non-expansiveness (`1`-Lipschitz continuity) of `upperHittingBellmanOp 𝒯 A`. -/
theorem lipschitzWith_one_upperHittingBellmanOp {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (A : Set X) :
    LipschitzWith 1 (upperHittingBellmanOp 𝒯 A) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro x
  by_cases hx : x ∈ A
  · simp [hx]
  · rw [Pi.sub_apply, upperHittingBellmanOp_of_notMem _ _ hx,
      upperHittingBellmanOp_of_notMem _ _ hx, add_sub_add_left_eq_sub, Real.norm_eq_abs]
    have hlip := (lipschitzWith_one_upperTransitionOp hne h𝒯).dist_le_mul f g
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hlip
    exact ((Real.norm_eq_abs ((upperTransitionOp 𝒯 f - upperTransitionOp 𝒯 g) x)).symm.trans_le
      (norm_le_pi_norm (upperTransitionOp 𝒯 f - upperTransitionOp 𝒯 g) x)).trans hlip

section FixedPoints

variable [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma lowerHittingBellmanOp_realLowerMeanHittingTime_aux {𝒯 : Set (Matrix X X ℝ)}
    (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯) (hssr : HasSeparatelySpecifiedRows 𝒯)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X}
    (hfin : ∀ (T : Matrix X X ℝ) (hT : T ∈ 𝒯) (x : X),
      matrixMeanHittingTime T (h𝒯 T hT) A x ≠ ⊤) :
    lowerHittingBellmanOp 𝒯 A (realLowerMeanHittingTime 𝒯 h𝒯 A) =
      realLowerMeanHittingTime 𝒯 h𝒯 A := by
  obtain ⟨Tstar, hTstar_mem, hTstar_st, hTstar_eq⟩ :=
    exists_mem_matrixMeanHittingTime_eq_lowerMeanHittingTime hne hcomp hssr h𝒯 A
  have hreal_star : ∀ x : X,
      realMatrixMeanHittingTime Tstar hTstar_st A x = realLowerMeanHittingTime 𝒯 h𝒯 A x :=
    fun x ↦ by
      rw [realMatrixMeanHittingTime_def, hTstar_eq x,
        lowerMeanHittingTime_toReal_eq_realLowerMeanHittingTime_of_ne_top h𝒯
          fun T ↦ hfin T.1 T.2 x]
  let fstar : X → ℝ := realLowerMeanHittingTime 𝒯 h𝒯 A
  obtain ⟨Tlow, hTlow_mem, hTlow_eq⟩ := exists_mem_mulVec_eq_lowerTransitionOp hne hcomp hssr fstar
  have hstep_le : ∀ x ∉ A, realMatrixMeanHittingTime Tlow (h𝒯 Tlow hTlow_mem) A x ≤ fstar x := by
    intro x hxA
    have hd : (realMatrixMeanHittingTime Tlow (h𝒯 Tlow hTlow_mem) A - fstar) x ≤ 0 := by
      refine le_zero_on_of_subharmonic (S := Set.univ) (h𝒯 Tlow hTlow_mem)
        (fun z _ ↦ hfin Tlow hTlow_mem z) (fun _ _ _ _ _ ↦ trivial)
        (fun z _ hzA ↦ ?_) (fun z _ hzA ↦ ?_) trivial
      · rw [Pi.sub_apply, realMatrixMeanHittingTime_eq_zero_of_mem Tlow (h𝒯 Tlow hTlow_mem) hzA]
        dsimp only [fstar]
        rw [realLowerMeanHittingTime_eq_zero_of_mem hne h𝒯 hzA, sub_zero]
      · have h1 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 Tlow hTlow_mem)
          (hfin Tlow hTlow_mem) hzA
        have h2 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top hTstar_st
          (hfin Tstar hTstar_mem) hzA
        have hmv_z : ∑ y, Tlow z y * fstar y = lowerTransitionOp 𝒯 fstar z := by
          have := congrFun hTlow_eq z
          rw [mulVec, dotProduct] at this
          exact this
        have hle_low : lowerTransitionOp 𝒯 fstar z ≤ ∑ y, Tstar z y * fstar y :=
          lowerTransitionOp_le_of_mem h𝒯 hTstar_mem fstar z
        have hfstar_eq_z : fstar z = 1 + ∑ y, Tstar z y * fstar y := by
          dsimp only [fstar]
          rw [← hreal_star z]
          have hsum_eq : ∑ y, Tstar z y * realMatrixMeanHittingTime Tstar hTstar_st A y =
              ∑ y, Tstar z y * realLowerMeanHittingTime 𝒯 h𝒯 A y :=
            Finset.sum_congr rfl fun y _ ↦ by rw [hreal_star y]
          linarith
        simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        linarith
    linarith [Pi.sub_apply (realMatrixMeanHittingTime Tlow (h𝒯 Tlow hTlow_mem) A) fstar x]
  ext x
  by_cases hxA : x ∈ A
  · rw [lowerHittingBellmanOp_of_mem _ _ hxA, realLowerMeanHittingTime_eq_zero_of_mem hne h𝒯 hxA]
  · rw [lowerHittingBellmanOp_of_notMem _ _ hxA]
    apply le_antisymm
    · have hstar_eq := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top hTstar_st
        (hfin Tstar hTstar_mem) hxA
      have hle_low := lowerTransitionOp_le_of_mem h𝒯 hTstar_mem fstar x
      have hsum_star : ∑ y, Tstar x y * fstar y =
          ∑ y, Tstar x y * realMatrixMeanHittingTime Tstar hTstar_st A y :=
        Finset.sum_congr rfl fun y _ ↦ by
          dsimp only [fstar]
          rw [← hreal_star y]
      have hx_star := hreal_star x
      dsimp only [fstar] at hx_star hle_low hsum_star ⊢
      linarith
    · have h1 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 Tlow hTlow_mem)
        (hfin Tlow hTlow_mem) hxA
      have hmv : ∑ y, Tlow x y * fstar y = lowerTransitionOp 𝒯 fstar x := by
        have := congrFun hTlow_eq x
        rw [mulVec, dotProduct] at this
        exact this
      have hge_low : fstar x ≤ realMatrixMeanHittingTime Tlow (h𝒯 Tlow hTlow_mem) A x :=
        realLowerMeanHittingTime_le_of_mem h𝒯 hTlow_mem (h𝒯 Tlow hTlow_mem) A x
      have hsum_le : ∑ y, Tlow x y * realMatrixMeanHittingTime Tlow (h𝒯 Tlow hTlow_mem) A y ≤
          ∑ y, Tlow x y * fstar y := by
        refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_
          ((h𝒯 Tlow hTlow_mem).nonneg x y)
        by_cases hyA : y ∈ A
        · rw [realMatrixMeanHittingTime_eq_zero_of_mem Tlow (h𝒯 Tlow hTlow_mem) hyA]
          dsimp only [fstar]
          rw [realLowerMeanHittingTime_eq_zero_of_mem hne h𝒯 hyA]
        · exact hstep_le y hyA
      dsimp only [fstar] at hmv hsum_le hge_low ⊢
      linarith

/-- **Lower Bellman fixed-point property** (`\label{thm:imc-bellman-unique}`): under uniform
accessibility, `realLowerMeanHittingTime 𝒯 h𝒯 A` is a fixed point of
`lowerHittingBellmanOp 𝒯 A`. -/
theorem lowerHittingBellmanOp_realLowerMeanHittingTime [DecidableEq X]
    {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯)
    (hssr : HasSeparatelySpecifiedRows 𝒯) (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T)
    {A : Set X} (hacc : IsUniformlyAccessible 𝒯 A) :
    lowerHittingBellmanOp 𝒯 A (realLowerMeanHittingTime 𝒯 h𝒯 A) =
      realLowerMeanHittingTime 𝒯 h𝒯 A :=
  lowerHittingBellmanOp_realLowerMeanHittingTime_aux hne hcomp hssr h𝒯
    fun T hT ↦ (isUniformlyAccessible_iff.mp hacc T hT).matrixMeanHittingTime_ne_top (h𝒯 T hT)

private lemma eq_realLowerMeanHittingTime_of_fixedPt_aux {𝒯 : Set (Matrix X X ℝ)}
    (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯) (hssr : HasSeparatelySpecifiedRows 𝒯)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X}
    (hfin : ∀ (T : Matrix X X ℝ) (hT : T ∈ 𝒯) (x : X),
      matrixMeanHittingTime T (h𝒯 T hT) A x ≠ ⊤)
    {f : X → ℝ} (hf : lowerHittingBellmanOp 𝒯 A f = f) :
    f = realLowerMeanHittingTime 𝒯 h𝒯 A := by
  obtain ⟨Tstar, hTstar_mem, hTstar_st, hTstar_eq⟩ :=
    exists_mem_matrixMeanHittingTime_eq_lowerMeanHittingTime hne hcomp hssr h𝒯 A
  have hreal_star : ∀ x : X,
      realMatrixMeanHittingTime Tstar hTstar_st A x = realLowerMeanHittingTime 𝒯 h𝒯 A x :=
    fun x ↦ by
      rw [realMatrixMeanHittingTime_def, hTstar_eq x,
        lowerMeanHittingTime_toReal_eq_realLowerMeanHittingTime_of_ne_top h𝒯
          fun T ↦ hfin T.1 T.2 x]
  obtain ⟨Tf, hTf_mem, hTf_eq⟩ := exists_mem_mulVec_eq_lowerTransitionOp hne hcomp hssr f
  have hf_eq_Tf : f = realMatrixMeanHittingTime Tf (h𝒯 Tf hTf_mem) A := by
    rw [eq_realMatrixMeanHittingTime_iff_of_ne_top (h𝒯 Tf hTf_mem) (hfin Tf hTf_mem)]
    refine ⟨fun z hzA ↦ ?_, fun z hzA ↦ ?_⟩
    · rw [← hf, lowerHittingBellmanOp_of_mem _ _ hzA]
    · have h1 := congrFun hf z
      rw [lowerHittingBellmanOp_of_notMem _ _ hzA] at h1
      have hmv := congrFun hTf_eq z
      rw [mulVec, dotProduct] at hmv
      linarith
  ext x
  apply le_antisymm
  · rw [← hreal_star x]
    have hd : (f - realMatrixMeanHittingTime Tstar hTstar_st A) x ≤ 0 := by
      refine le_zero_on_of_subharmonic (S := Set.univ) hTstar_st
        (fun z _ ↦ hfin Tstar hTstar_mem z) (fun _ _ _ _ _ ↦ trivial)
        (fun z _ hzA ↦ ?_) (fun z _ hzA ↦ ?_) trivial
      · rw [Pi.sub_apply, ← hf, lowerHittingBellmanOp_of_mem _ _ hzA,
          realMatrixMeanHittingTime_eq_zero_of_mem Tstar hTstar_st hzA, sub_zero]
      · have h1 := congrFun hf z
        rw [lowerHittingBellmanOp_of_notMem _ _ hzA] at h1
        have hle := lowerTransitionOp_le_of_mem h𝒯 hTstar_mem f z
        have h2 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top hTstar_st
          (hfin Tstar hTstar_mem) hzA
        simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        linarith
    linarith [Pi.sub_apply f (realMatrixMeanHittingTime Tstar hTstar_st A) x]
  · rw [hf_eq_Tf]
    exact realLowerMeanHittingTime_le_of_mem h𝒯 hTf_mem (h𝒯 Tf hTf_mem) A x

/-- **Uniqueness of fixed points of `lowerHittingBellmanOp`** under uniform accessibility. -/
theorem eq_realLowerMeanHittingTime_of_fixedPt [DecidableEq X]
    {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯)
    (hssr : HasSeparatelySpecifiedRows 𝒯) (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T)
    {A : Set X} (hacc : IsUniformlyAccessible 𝒯 A)
    {f : X → ℝ} (hf : lowerHittingBellmanOp 𝒯 A f = f) :
    f = realLowerMeanHittingTime 𝒯 h𝒯 A :=
  eq_realLowerMeanHittingTime_of_fixedPt_aux hne hcomp hssr h𝒯
    (fun T hT ↦ (isUniformlyAccessible_iff.mp hacc T hT).matrixMeanHittingTime_ne_top (h𝒯 T hT)) hf

/-- **Unique fixed-point characterization of `realLowerMeanHittingTime`** under uniform
accessibility. -/
theorem existsUnique_fixedPt_lowerHittingBellmanOp [DecidableEq X]
    {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯)
    (hssr : HasSeparatelySpecifiedRows 𝒯) (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T)
    {A : Set X} (hacc : IsUniformlyAccessible 𝒯 A) :
    ∃! f : X → ℝ, lowerHittingBellmanOp 𝒯 A f = f :=
  ⟨realLowerMeanHittingTime 𝒯 h𝒯 A,
    lowerHittingBellmanOp_realLowerMeanHittingTime hne hcomp hssr h𝒯 hacc,
    fun _ hf ↦ eq_realLowerMeanHittingTime_of_fixedPt hne hcomp hssr h𝒯 hacc hf⟩

private lemma upperHittingBellmanOp_realUpperMeanHittingTime_aux {𝒯 : Set (Matrix X X ℝ)}
    (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯) (hssr : HasSeparatelySpecifiedRows 𝒯)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X}
    (hfin : ∀ (T : Matrix X X ℝ) (hT : T ∈ 𝒯) (x : X),
      matrixMeanHittingTime T (h𝒯 T hT) A x ≠ ⊤) :
    upperHittingBellmanOp 𝒯 A (realUpperMeanHittingTime 𝒯 h𝒯 A) =
      realUpperMeanHittingTime 𝒯 h𝒯 A := by
  obtain ⟨Tstar, hTstar_mem, hTstar_st, hTstar_eq⟩ :=
    exists_mem_matrixMeanHittingTime_eq_upperMeanHittingTime hne hcomp hssr h𝒯 A
  have hreal_star : ∀ x : X,
      realMatrixMeanHittingTime Tstar hTstar_st A x = realUpperMeanHittingTime 𝒯 h𝒯 A x :=
    fun x ↦ by
      rw [realMatrixMeanHittingTime_def, hTstar_eq x,
        upperMeanHittingTime_toReal_eq_realUpperMeanHittingTime_of_ne_top h𝒯
          fun T ↦ hfin T.1 T.2 x]
  let fstar : X → ℝ := realUpperMeanHittingTime 𝒯 h𝒯 A
  obtain ⟨Tup, hTup_mem, hTup_eq⟩ := exists_mem_mulVec_eq_upperTransitionOp hne hcomp hssr fstar
  have hstep_ge : ∀ x ∉ A, fstar x ≤ realMatrixMeanHittingTime Tup (h𝒯 Tup hTup_mem) A x := by
    intro x hxA
    have hd : (fstar - realMatrixMeanHittingTime Tup (h𝒯 Tup hTup_mem) A) x ≤ 0 := by
      refine le_zero_on_of_subharmonic (S := Set.univ) (h𝒯 Tup hTup_mem)
        (fun z _ ↦ hfin Tup hTup_mem z) (fun _ _ _ _ _ ↦ trivial)
        (fun z _ hzA ↦ ?_) (fun z _ hzA ↦ ?_) trivial
      · rw [Pi.sub_apply]
        dsimp only [fstar]
        rw [realUpperMeanHittingTime_eq_zero_of_mem hne h𝒯 hzA,
          realMatrixMeanHittingTime_eq_zero_of_mem Tup (h𝒯 Tup hTup_mem) hzA, sub_zero]
      · have h1 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 Tup hTup_mem)
          (hfin Tup hTup_mem) hzA
        have h2 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top hTstar_st
          (hfin Tstar hTstar_mem) hzA
        have hmv_z : ∑ y, Tup z y * fstar y = upperTransitionOp 𝒯 fstar z := by
          have := congrFun hTup_eq z
          rw [mulVec, dotProduct] at this
          exact this
        have hle_up : ∑ y, Tstar z y * fstar y ≤ upperTransitionOp 𝒯 fstar z :=
          le_upperTransitionOp_of_mem h𝒯 hTstar_mem fstar z
        have hfstar_eq_z : fstar z = 1 + ∑ y, Tstar z y * fstar y := by
          dsimp only [fstar]
          rw [← hreal_star z]
          have hsum_eq : ∑ y, Tstar z y * realMatrixMeanHittingTime Tstar hTstar_st A y =
              ∑ y, Tstar z y * realUpperMeanHittingTime 𝒯 h𝒯 A y :=
            Finset.sum_congr rfl fun y _ ↦ by rw [hreal_star y]
          linarith
        simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        linarith
    linarith [Pi.sub_apply fstar (realMatrixMeanHittingTime Tup (h𝒯 Tup hTup_mem) A) x]
  have hbdd : ∀ x, BddAbove (Set.range fun S : 𝒯 ↦
      realMatrixMeanHittingTime S.1 (h𝒯 S.1 S.2) A x) :=
    bddAbove_range_realMatrixMeanHittingTime_of_ne_top hcomp h𝒯 hfin
  ext x
  by_cases hxA : x ∈ A
  · rw [upperHittingBellmanOp_of_mem _ _ hxA, realUpperMeanHittingTime_eq_zero_of_mem hne h𝒯 hxA]
  · rw [upperHittingBellmanOp_of_notMem _ _ hxA]
    apply le_antisymm
    · have h1 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 Tup hTup_mem)
        (hfin Tup hTup_mem) hxA
      have hmv : ∑ y, Tup x y * fstar y = upperTransitionOp 𝒯 fstar x := by
        have := congrFun hTup_eq x
        rw [mulVec, dotProduct] at this
        exact this
      have hle_up : realMatrixMeanHittingTime Tup (h𝒯 Tup hTup_mem) A x ≤ fstar x :=
        le_realUpperMeanHittingTime_of_mem h𝒯 (hbdd x) hTup_mem (h𝒯 Tup hTup_mem)
      have hsum_le : ∑ y, Tup x y * fstar y ≤
          ∑ y, Tup x y * realMatrixMeanHittingTime Tup (h𝒯 Tup hTup_mem) A y := by
        refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_
          ((h𝒯 Tup hTup_mem).nonneg x y)
        by_cases hyA : y ∈ A
        · dsimp only [fstar]
          rw [realUpperMeanHittingTime_eq_zero_of_mem hne h𝒯 hyA,
            realMatrixMeanHittingTime_eq_zero_of_mem Tup (h𝒯 Tup hTup_mem) hyA]
        · exact hstep_ge y hyA
      dsimp only [fstar] at hmv hle_up hsum_le ⊢
      linarith
    · have hstar_eq := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top hTstar_st
        (hfin Tstar hTstar_mem) hxA
      have hle_up := le_upperTransitionOp_of_mem h𝒯 hTstar_mem fstar x
      have hsum_star : ∑ y, Tstar x y * fstar y =
          ∑ y, Tstar x y * realMatrixMeanHittingTime Tstar hTstar_st A y :=
        Finset.sum_congr rfl fun y _ ↦ by
          dsimp only [fstar]
          rw [← hreal_star y]
      have hx_star := hreal_star x
      dsimp only [fstar] at hx_star hle_up hsum_star ⊢
      linarith

/-- **Upper Bellman fixed-point property** (`\label{thm:imc-bellman-unique}`): under uniform
accessibility, `realUpperMeanHittingTime 𝒯 h𝒯 A` is a fixed point of
`upperHittingBellmanOp 𝒯 A`. -/
theorem upperHittingBellmanOp_realUpperMeanHittingTime [DecidableEq X]
    {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯)
    (hssr : HasSeparatelySpecifiedRows 𝒯) (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T)
    {A : Set X} (hacc : IsUniformlyAccessible 𝒯 A) :
    upperHittingBellmanOp 𝒯 A (realUpperMeanHittingTime 𝒯 h𝒯 A) =
      realUpperMeanHittingTime 𝒯 h𝒯 A :=
  upperHittingBellmanOp_realUpperMeanHittingTime_aux hne hcomp hssr h𝒯
    fun T hT ↦ (isUniformlyAccessible_iff.mp hacc T hT).matrixMeanHittingTime_ne_top (h𝒯 T hT)

private lemma eq_realUpperMeanHittingTime_of_fixedPt_aux {𝒯 : Set (Matrix X X ℝ)}
    (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯) (hssr : HasSeparatelySpecifiedRows 𝒯)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X}
    (hfin : ∀ (T : Matrix X X ℝ) (hT : T ∈ 𝒯) (x : X),
      matrixMeanHittingTime T (h𝒯 T hT) A x ≠ ⊤)
    {f : X → ℝ} (hf : upperHittingBellmanOp 𝒯 A f = f) :
    f = realUpperMeanHittingTime 𝒯 h𝒯 A := by
  obtain ⟨Tstar, hTstar_mem, hTstar_st, hTstar_eq⟩ :=
    exists_mem_matrixMeanHittingTime_eq_upperMeanHittingTime hne hcomp hssr h𝒯 A
  have hreal_star : ∀ x : X,
      realMatrixMeanHittingTime Tstar hTstar_st A x = realUpperMeanHittingTime 𝒯 h𝒯 A x :=
    fun x ↦ by
      rw [realMatrixMeanHittingTime_def, hTstar_eq x,
        upperMeanHittingTime_toReal_eq_realUpperMeanHittingTime_of_ne_top h𝒯
          fun T ↦ hfin T.1 T.2 x]
  obtain ⟨Tf, hTf_mem, hTf_eq⟩ := exists_mem_mulVec_eq_upperTransitionOp hne hcomp hssr f
  have hf_eq_Tf : f = realMatrixMeanHittingTime Tf (h𝒯 Tf hTf_mem) A := by
    rw [eq_realMatrixMeanHittingTime_iff_of_ne_top (h𝒯 Tf hTf_mem) (hfin Tf hTf_mem)]
    refine ⟨fun z hzA ↦ ?_, fun z hzA ↦ ?_⟩
    · rw [← hf, upperHittingBellmanOp_of_mem _ _ hzA]
    · have h1 := congrFun hf z
      rw [upperHittingBellmanOp_of_notMem _ _ hzA] at h1
      have hmv := congrFun hTf_eq z
      rw [mulVec, dotProduct] at hmv
      linarith
  have hbdd : ∀ x, BddAbove (Set.range fun S : 𝒯 ↦
      realMatrixMeanHittingTime S.1 (h𝒯 S.1 S.2) A x) :=
    bddAbove_range_realMatrixMeanHittingTime_of_ne_top hcomp h𝒯 hfin
  ext x
  apply le_antisymm
  · rw [hf_eq_Tf]
    exact le_realUpperMeanHittingTime_of_mem h𝒯 (hbdd x) hTf_mem (h𝒯 Tf hTf_mem)
  · rw [← hreal_star x]
    have hd : (realMatrixMeanHittingTime Tstar hTstar_st A - f) x ≤ 0 := by
      refine le_zero_on_of_subharmonic (S := Set.univ) hTstar_st
        (fun z _ ↦ hfin Tstar hTstar_mem z) (fun _ _ _ _ _ ↦ trivial)
        (fun z _ hzA ↦ ?_) (fun z _ hzA ↦ ?_) trivial
      · rw [Pi.sub_apply, ← hf, upperHittingBellmanOp_of_mem _ _ hzA,
          realMatrixMeanHittingTime_eq_zero_of_mem Tstar hTstar_st hzA, sub_zero]
      · have h1 := congrFun hf z
        rw [upperHittingBellmanOp_of_notMem _ _ hzA] at h1
        have hle := le_upperTransitionOp_of_mem h𝒯 hTstar_mem f z
        have h2 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top hTstar_st
          (hfin Tstar hTstar_mem) hzA
        simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        linarith
    linarith [Pi.sub_apply (realMatrixMeanHittingTime Tstar hTstar_st A) f x]

/-- **Uniqueness of fixed points of `upperHittingBellmanOp`** under uniform accessibility. -/
theorem eq_realUpperMeanHittingTime_of_fixedPt [DecidableEq X]
    {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯)
    (hssr : HasSeparatelySpecifiedRows 𝒯) (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T)
    {A : Set X} (hacc : IsUniformlyAccessible 𝒯 A)
    {f : X → ℝ} (hf : upperHittingBellmanOp 𝒯 A f = f) :
    f = realUpperMeanHittingTime 𝒯 h𝒯 A :=
  eq_realUpperMeanHittingTime_of_fixedPt_aux hne hcomp hssr h𝒯
    (fun T hT ↦ (isUniformlyAccessible_iff.mp hacc T hT).matrixMeanHittingTime_ne_top (h𝒯 T hT)) hf

/-- **Unique fixed-point characterization of `realUpperMeanHittingTime`** under uniform
accessibility. -/
theorem existsUnique_fixedPt_upperHittingBellmanOp [DecidableEq X]
    {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯)
    (hssr : HasSeparatelySpecifiedRows 𝒯) (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T)
    {A : Set X} (hacc : IsUniformlyAccessible 𝒯 A) :
    ∃! f : X → ℝ, upperHittingBellmanOp 𝒯 A f = f :=
  ⟨realUpperMeanHittingTime 𝒯 h𝒯 A,
    upperHittingBellmanOp_realUpperMeanHittingTime hne hcomp hssr h𝒯 hacc,
    fun _ hf ↦ eq_realUpperMeanHittingTime_of_fixedPt hne hcomp hssr h𝒯 hacc hf⟩

end FixedPoints

end BellmanOperators

/-! ### 2. Policy Iteration for Lower and Upper Hitting Times -/

section PolicyIteration

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma antitone_lowerPolicyIteration_aux {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X}
    (hfin : ∀ (T : Matrix X X ℝ) (hT : T ∈ 𝒯) (x : X),
      matrixMeanHittingTime T (h𝒯 T hT) A x ≠ ⊤)
    {T : ℕ → Matrix X X ℝ} (hT : ∀ n, T n ∈ 𝒯)
    (hstep : ∀ n, ∀ x ∉ A, IsLeast
      ((fun r : X → ℝ ↦ ∑ y, r y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y) ''
        credalRowSlice 𝒯 x)
      (∑ y, T (n + 1) x y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y)) :
    Antitone (fun n ↦ realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A) := by
  refine antitone_nat_of_succ_le fun n x ↦ ?_
  have hd : (realMatrixMeanHittingTime (T (n + 1)) (h𝒯 _ (hT (n + 1))) A -
      realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A) x ≤ 0 := by
    refine le_zero_on_of_subharmonic (S := Set.univ) (h𝒯 _ (hT (n + 1)))
      (fun z _ ↦ hfin _ (hT (n + 1)) z) (fun _ _ _ _ _ ↦ trivial)
      (fun z _ hzA ↦ ?_) (fun z _ hzA ↦ ?_) trivial
    · rw [Pi.sub_apply, realMatrixMeanHittingTime_eq_zero_of_mem _ _ hzA,
        realMatrixMeanHittingTime_eq_zero_of_mem _ _ hzA, sub_zero]
    · have h1 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 _ (hT (n + 1)))
        (hfin _ (hT (n + 1))) hzA
      have h2 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 _ (hT n))
        (hfin _ (hT n)) hzA
      have hle := (hstep n z hzA).2
        ⟨(T n) z, row_mem_credalRowSlice (hT n) z, rfl⟩
      simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      linarith
  linarith [Pi.sub_apply (realMatrixMeanHittingTime (T (n + 1)) (h𝒯 _ (hT (n + 1))) A)
    (realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A) x]

/-- **Monotone improvement (antitonicity) of lower policy iteration**
(`\label{thm:imc-policy-iteration}`). -/
theorem antitone_lowerPolicyIteration [DecidableEq X] {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} (hacc : IsUniformlyAccessible 𝒯 A)
    {T : ℕ → Matrix X X ℝ} (hT : ∀ n, T n ∈ 𝒯)
    (hstep : ∀ n, ∀ x ∉ A, IsLeast
      ((fun r : X → ℝ ↦ ∑ y, r y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y) ''
        credalRowSlice 𝒯 x)
      (∑ y, T (n + 1) x y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y)) :
    Antitone (fun n ↦ realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A) :=
  antitone_lowerPolicyIteration_aux h𝒯
    (fun S hS ↦ (isUniformlyAccessible_iff.mp hacc S hS).matrixMeanHittingTime_ne_top (h𝒯 S hS))
    hT hstep

private lemma tendsto_lowerPolicyIteration_aux {𝒯 : Set (Matrix X X ℝ)}
    (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯) (hssr : HasSeparatelySpecifiedRows 𝒯)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X}
    (hfin : ∀ (T : Matrix X X ℝ) (hT : T ∈ 𝒯) (x : X),
      matrixMeanHittingTime T (h𝒯 T hT) A x ≠ ⊤)
    {T : ℕ → Matrix X X ℝ} (hT : ∀ n, T n ∈ 𝒯)
    (hstep : ∀ n, ∀ x ∉ A, IsLeast
      ((fun r : X → ℝ ↦ ∑ y, r y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y) ''
        credalRowSlice 𝒯 x)
      (∑ y, T (n + 1) x y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y)) :
    Tendsto (fun n ↦ realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A)
      atTop (nhds (realLowerMeanHittingTime 𝒯 h𝒯 A)) := by
  let v : ℕ → X → ℝ := fun n ↦ realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A
  have hanti : Antitone v := antitone_lowerPolicyIteration_aux h𝒯 hfin hT hstep
  have hbdd_pt : ∀ x, BddBelow (Set.range fun n ↦ v n x) := fun x ↦
    ⟨0, by rintro _ ⟨n, rfl⟩; exact realMatrixMeanHittingTime_nonneg _ _ A x⟩
  let vlim : X → ℝ := fun x ↦ ⨅ n, v n x
  have htend_pt : ∀ x, Tendsto (fun n ↦ v n x) atTop (nhds (vlim x)) := fun x ↦
    tendsto_atTop_ciInf (fun i j hij ↦ hanti hij x) (hbdd_pt x)
  have htend : Tendsto v atTop (nhds vlim) := tendsto_pi_nhds.mpr htend_pt
  have hsucc : Tendsto (fun n ↦ v (n + 1)) atTop (nhds vlim) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have hbell_eq : ∀ n x, x ∉ A →
      1 + lowerTransitionOp 𝒯 (v n) x = 1 + ∑ y, T (n + 1) x y * v n y := fun n x hxA ↦ by
    congr 1
    rw [lowerTransitionOp_eq_sInf_credalRowSlice]
    exact (hstep n x hxA).isGLB.csInf_eq ((credalRowSlice_nonempty hne x).image _)
  have hbell_bound : ∀ n, lowerHittingBellmanOp 𝒯 A (v n) ≤ v n ∧
      v (n + 1) ≤ lowerHittingBellmanOp 𝒯 A (v n) := by
    intro n
    constructor
    · intro x
      by_cases hxA : x ∈ A
      · simp [v, hxA]
      · rw [lowerHittingBellmanOp_of_notMem _ _ hxA]
        dsimp only [v]
        rw [realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 _ (hT n)) (hfin _ (hT n)) hxA]
        exact add_le_add_right (lowerTransitionOp_le_of_mem h𝒯 (hT n) (v n) x) 1
    · intro x
      by_cases hxA : x ∈ A
      · simp [v, hxA]
      · rw [lowerHittingBellmanOp_of_notMem _ _ hxA, hbell_eq n x hxA]
        dsimp only [v]
        rw [realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 _ (hT (n + 1)))
          (hfin _ (hT (n + 1))) hxA]
        refine add_le_add_right (Finset.sum_le_sum fun y _ ↦ ?_) 1
        exact mul_le_mul_of_nonneg_left (hanti (Nat.le_succ n) y)
          ((h𝒯 _ (hT (n + 1))).nonneg x y)
  have hbell_tend : Tendsto (fun n ↦ lowerHittingBellmanOp 𝒯 A (v n)) atTop
      (nhds (lowerHittingBellmanOp 𝒯 A vlim)) :=
    ((lipschitzWith_one_lowerHittingBellmanOp hne (fun S hS ↦ h𝒯 S hS) A).continuous.tendsto
      vlim).comp htend
  have hvlim_fp : lowerHittingBellmanOp 𝒯 A vlim = vlim := by
    refine le_antisymm ?_ ?_
    · exact le_of_tendsto_of_tendsto' hbell_tend htend fun n ↦ (hbell_bound n).1
    · exact le_of_tendsto_of_tendsto' hsucc hbell_tend fun n ↦ (hbell_bound n).2
  rwa [eq_realLowerMeanHittingTime_of_fixedPt_aux hne hcomp hssr h𝒯 hfin hvlim_fp] at htend

/-- **Convergence of lower policy iteration** (`\label{thm:imc-policy-iteration}`): under uniform
accessibility, any sequence of lower policy-improvement matrices converges to
`realLowerMeanHittingTime 𝒯 h𝒯 A`. -/
theorem tendsto_lowerPolicyIteration [DecidableEq X] {𝒯 : Set (Matrix X X ℝ)}
    (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯) (hssr : HasSeparatelySpecifiedRows 𝒯)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} (hacc : IsUniformlyAccessible 𝒯 A)
    {T : ℕ → Matrix X X ℝ} (hT : ∀ n, T n ∈ 𝒯)
    (hstep : ∀ n, ∀ x ∉ A, IsLeast
      ((fun r : X → ℝ ↦ ∑ y, r y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y) ''
        credalRowSlice 𝒯 x)
      (∑ y, T (n + 1) x y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y)) :
    Tendsto (fun n ↦ realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A)
      atTop (nhds (realLowerMeanHittingTime 𝒯 h𝒯 A)) :=
  tendsto_lowerPolicyIteration_aux hne hcomp hssr h𝒯
    (fun S hS ↦ (isUniformlyAccessible_iff.mp hacc S hS).matrixMeanHittingTime_ne_top (h𝒯 S hS))
    hT hstep

/-- **Combined antitonicity and convergence of lower policy iteration**. -/
theorem antitone_and_tendsto_lowerPolicyIteration [DecidableEq X] {𝒯 : Set (Matrix X X ℝ)}
    (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯) (hssr : HasSeparatelySpecifiedRows 𝒯)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} (hacc : IsUniformlyAccessible 𝒯 A)
    {T : ℕ → Matrix X X ℝ} (hT : ∀ n, T n ∈ 𝒯)
    (hstep : ∀ n, ∀ x ∉ A, IsLeast
      ((fun r : X → ℝ ↦ ∑ y, r y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y) ''
        credalRowSlice 𝒯 x)
      (∑ y, T (n + 1) x y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y)) :
    Antitone (fun n ↦ realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A) ∧
      Tendsto (fun n ↦ realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A)
        atTop (nhds (realLowerMeanHittingTime 𝒯 h𝒯 A)) :=
  ⟨antitone_lowerPolicyIteration h𝒯 hacc hT hstep,
    tendsto_lowerPolicyIteration hne hcomp hssr h𝒯 hacc hT hstep⟩

private lemma monotone_upperPolicyIteration_aux {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X}
    (hfin : ∀ (T : Matrix X X ℝ) (hT : T ∈ 𝒯) (x : X),
      matrixMeanHittingTime T (h𝒯 T hT) A x ≠ ⊤)
    {T : ℕ → Matrix X X ℝ} (hT : ∀ n, T n ∈ 𝒯)
    (hstep : ∀ n, ∀ x ∉ A, IsGreatest
      ((fun r : X → ℝ ↦ ∑ y, r y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y) ''
        credalRowSlice 𝒯 x)
      (∑ y, T (n + 1) x y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y)) :
    Monotone (fun n ↦ realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A) := by
  refine monotone_nat_of_le_succ fun n x ↦ ?_
  have hd : (realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A -
      realMatrixMeanHittingTime (T (n + 1)) (h𝒯 _ (hT (n + 1))) A) x ≤ 0 := by
    refine le_zero_on_of_subharmonic (S := Set.univ) (h𝒯 _ (hT (n + 1)))
      (fun z _ ↦ hfin _ (hT (n + 1)) z) (fun _ _ _ _ _ ↦ trivial)
      (fun z _ hzA ↦ ?_) (fun z _ hzA ↦ ?_) trivial
    · rw [Pi.sub_apply, realMatrixMeanHittingTime_eq_zero_of_mem _ _ hzA,
        realMatrixMeanHittingTime_eq_zero_of_mem _ _ hzA, sub_zero]
    · have h1 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 _ (hT (n + 1)))
        (hfin _ (hT (n + 1))) hzA
      have h2 := realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 _ (hT n))
        (hfin _ (hT n)) hzA
      have hle := (hstep n z hzA).2
        ⟨(T n) z, row_mem_credalRowSlice (hT n) z, rfl⟩
      simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      linarith
  linarith [Pi.sub_apply (realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A)
    (realMatrixMeanHittingTime (T (n + 1)) (h𝒯 _ (hT (n + 1))) A) x]

/-- **Monotone improvement of upper policy iteration** (`\label{thm:imc-policy-iteration}`). -/
theorem monotone_upperPolicyIteration [DecidableEq X] {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} (hacc : IsUniformlyAccessible 𝒯 A)
    {T : ℕ → Matrix X X ℝ} (hT : ∀ n, T n ∈ 𝒯)
    (hstep : ∀ n, ∀ x ∉ A, IsGreatest
      ((fun r : X → ℝ ↦ ∑ y, r y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y) ''
        credalRowSlice 𝒯 x)
      (∑ y, T (n + 1) x y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y)) :
    Monotone (fun n ↦ realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A) :=
  monotone_upperPolicyIteration_aux h𝒯
    (fun S hS ↦ (isUniformlyAccessible_iff.mp hacc S hS).matrixMeanHittingTime_ne_top (h𝒯 S hS))
    hT hstep

private lemma tendsto_upperPolicyIteration_aux {𝒯 : Set (Matrix X X ℝ)}
    (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯) (hssr : HasSeparatelySpecifiedRows 𝒯)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X}
    (hfin : ∀ (T : Matrix X X ℝ) (hT : T ∈ 𝒯) (x : X),
      matrixMeanHittingTime T (h𝒯 T hT) A x ≠ ⊤)
    {T : ℕ → Matrix X X ℝ} (hT : ∀ n, T n ∈ 𝒯)
    (hstep : ∀ n, ∀ x ∉ A, IsGreatest
      ((fun r : X → ℝ ↦ ∑ y, r y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y) ''
        credalRowSlice 𝒯 x)
      (∑ y, T (n + 1) x y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y)) :
    Tendsto (fun n ↦ realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A)
      atTop (nhds (realUpperMeanHittingTime 𝒯 h𝒯 A)) := by
  let v : ℕ → X → ℝ := fun n ↦ realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A
  have hmono : Monotone v := monotone_upperPolicyIteration_aux h𝒯 hfin hT hstep
  have hbdd_set : ∀ x, BddAbove (Set.range fun S : 𝒯 ↦
      realMatrixMeanHittingTime S.1 (h𝒯 S.1 S.2) A x) :=
    bddAbove_range_realMatrixMeanHittingTime_of_ne_top hcomp h𝒯 hfin
  have hbdd_pt : ∀ x, BddAbove (Set.range fun n ↦ v n x) := fun x ↦ by
    obtain ⟨M, hM⟩ := hbdd_set x
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hM ⟨⟨T n, hT n⟩, rfl⟩
  let vlim : X → ℝ := fun x ↦ ⨆ n, v n x
  have htend_pt : ∀ x, Tendsto (fun n ↦ v n x) atTop (nhds (vlim x)) := fun x ↦
    tendsto_atTop_ciSup (fun i j hij ↦ hmono hij x) (hbdd_pt x)
  have htend : Tendsto v atTop (nhds vlim) := tendsto_pi_nhds.mpr htend_pt
  have hsucc : Tendsto (fun n ↦ v (n + 1)) atTop (nhds vlim) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have hbell_eq : ∀ n x, x ∉ A →
      1 + upperTransitionOp 𝒯 (v n) x = 1 + ∑ y, T (n + 1) x y * v n y := fun n x hxA ↦ by
    congr 1
    rw [upperTransitionOp_eq_sSup_credalRowSlice]
    exact (hstep n x hxA).isLUB.csSup_eq ((credalRowSlice_nonempty hne x).image _)
  have hbell_bound : ∀ n, v n ≤ upperHittingBellmanOp 𝒯 A (v n) ∧
      upperHittingBellmanOp 𝒯 A (v n) ≤ v (n + 1) := by
    intro n
    constructor
    · intro x
      by_cases hxA : x ∈ A
      · simp [v, hxA]
      · rw [upperHittingBellmanOp_of_notMem _ _ hxA]
        dsimp only [v]
        rw [realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 _ (hT n)) (hfin _ (hT n)) hxA]
        exact add_le_add_right (le_upperTransitionOp_of_mem h𝒯 (hT n) (v n) x) 1
    · intro x
      by_cases hxA : x ∈ A
      · simp [v, hxA]
      · rw [upperHittingBellmanOp_of_notMem _ _ hxA, hbell_eq n x hxA]
        dsimp only [v]
        rw [realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top (h𝒯 _ (hT (n + 1)))
          (hfin _ (hT (n + 1))) hxA]
        refine add_le_add_right (Finset.sum_le_sum fun y _ ↦ ?_) 1
        exact mul_le_mul_of_nonneg_left (hmono (Nat.le_succ n) y)
          ((h𝒯 _ (hT (n + 1))).nonneg x y)
  have hbell_tend : Tendsto (fun n ↦ upperHittingBellmanOp 𝒯 A (v n)) atTop
      (nhds (upperHittingBellmanOp 𝒯 A vlim)) :=
    ((lipschitzWith_one_upperHittingBellmanOp hne (fun S hS ↦ h𝒯 S hS) A).continuous.tendsto
      vlim).comp htend
  have hvlim_fp : upperHittingBellmanOp 𝒯 A vlim = vlim := by
    refine le_antisymm ?_ ?_
    · exact le_of_tendsto_of_tendsto' hbell_tend hsucc fun n ↦ (hbell_bound n).2
    · exact le_of_tendsto_of_tendsto' htend hbell_tend fun n ↦ (hbell_bound n).1
  rwa [eq_realUpperMeanHittingTime_of_fixedPt_aux hne hcomp hssr h𝒯 hfin hvlim_fp] at htend

/-- **Convergence of upper policy iteration** (`\label{thm:imc-policy-iteration}`): under uniform
accessibility, any sequence of upper policy-improvement matrices converges to
`realUpperMeanHittingTime 𝒯 h𝒯 A`. -/
theorem tendsto_upperPolicyIteration [DecidableEq X] {𝒯 : Set (Matrix X X ℝ)}
    (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯) (hssr : HasSeparatelySpecifiedRows 𝒯)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} (hacc : IsUniformlyAccessible 𝒯 A)
    {T : ℕ → Matrix X X ℝ} (hT : ∀ n, T n ∈ 𝒯)
    (hstep : ∀ n, ∀ x ∉ A, IsGreatest
      ((fun r : X → ℝ ↦ ∑ y, r y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y) ''
        credalRowSlice 𝒯 x)
      (∑ y, T (n + 1) x y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y)) :
    Tendsto (fun n ↦ realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A)
      atTop (nhds (realUpperMeanHittingTime 𝒯 h𝒯 A)) :=
  tendsto_upperPolicyIteration_aux hne hcomp hssr h𝒯
    (fun S hS ↦ (isUniformlyAccessible_iff.mp hacc S hS).matrixMeanHittingTime_ne_top (h𝒯 S hS))
    hT hstep

/-- **Combined monotonicity and convergence of upper policy iteration**. -/
theorem monotone_and_tendsto_upperPolicyIteration [DecidableEq X] {𝒯 : Set (Matrix X X ℝ)}
    (hne : 𝒯.Nonempty) (hcomp : IsCompact 𝒯) (hssr : HasSeparatelySpecifiedRows 𝒯)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} (hacc : IsUniformlyAccessible 𝒯 A)
    {T : ℕ → Matrix X X ℝ} (hT : ∀ n, T n ∈ 𝒯)
    (hstep : ∀ n, ∀ x ∉ A, IsGreatest
      ((fun r : X → ℝ ↦ ∑ y, r y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y) ''
        credalRowSlice 𝒯 x)
      (∑ y, T (n + 1) x y * realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A y)) :
    Monotone (fun n ↦ realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A) ∧
      Tendsto (fun n ↦ realMatrixMeanHittingTime (T n) (h𝒯 _ (hT n)) A)
        atTop (nhds (realUpperMeanHittingTime 𝒯 h𝒯 A)) :=
  ⟨monotone_upperPolicyIteration h𝒯 hacc hT hstep,
    tendsto_upperPolicyIteration hne hcomp hssr h𝒯 hacc hT hstep⟩

end PolicyIteration

/-! ### 3. Benchmark and Hypothesis-Sharpness Witnesses -/

section Witnesses

private instance : MeasurableSpace Bool := ⊤

private instance : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩

private instance : MeasurableSpace (Fin 3) := ⊤

private instance : MeasurableSingletonClass (Fin 3) := ⟨fun _ ↦ trivial⟩

private lemma twoStateBool_isStochastic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsStochasticMatrix (Matrix.of fun x y : Bool ↦
      if x = false then (if y = true then p else 1 - p) else if y = true then 1 else 0) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · cases x <;> cases y <;> simp <;> linarith
  · cases x <;> simp

private lemma twoStateBool_hitting {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let T : Matrix Bool Bool ℝ := Matrix.of fun x y ↦
      if x = false then (if y = true then p else 1 - p) else if y = true then 1 else 0
    have hT : IsStochasticMatrix T := twoStateBool_isStochastic hp0.le hp1
    IsTargetAccessible T {true} ∧
      realMatrixMeanHittingTime T hT {true} false = 1 / p := by
  intro T hT
  have hacc : IsTargetAccessible T {true} := isTargetAccessible_iff.mpr fun x ↦ by
    cases x
    · refine ⟨1, ?_⟩
      simp [T, mulVec, dotProduct, hp0]
    · refine ⟨0, ?_⟩
      simp [mulVec, dotProduct]
  refine ⟨hacc, ?_⟩
  have h1 := realMatrixMeanHittingTime_eq_one_add_sum hT hacc (x := false) (by simp)
  have htrue : realMatrixMeanHittingTime T hT {true} true = 0 :=
    realMatrixMeanHittingTime_eq_zero_of_mem T hT (Set.mem_singleton true)
  rw [Fintype.sum_bool] at h1
  simp only [T, Matrix.of_apply, ↓reduceIte, Bool.false_eq_true, htrue, mul_zero,
    zero_add] at h1
  have hp_ne : p ≠ 0 := hp0.ne'
  have hlin : p * realMatrixMeanHittingTime T hT {true} false = 1 := by linarith
  exact (eq_div_iff hp_ne).mpr (by linarith)

/-- **Non-degenerate two-state strict credal gap witness** (`\label{prop:imc-sharpness-witnesses}`):
on `Bool` with absorbing target `{true}`, the compact convex credal interval of transition
matrices with $T(\mathrm{false}, \mathrm{true}) \in [1/2, 1]$ satisfies `IsUniformlyAccessible`,
`HasSeparatelySpecifiedRows`, compactness, and convexity, and exhibits a strict gap
$\underline{h}_{\{\mathrm{true}\}}(\mathrm{false}) = 1 < 2 =
\overline{h}_{\{\mathrm{true}\}}(\mathrm{false})$. -/
theorem exists_bool_strict_lower_lt_upperMeanHittingTime :
    ∃ (𝒯 : Set (Matrix Bool Bool ℝ)) (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T),
      𝒯.Nonempty ∧ IsCompact 𝒯 ∧ Convex ℝ 𝒯 ∧ HasSeparatelySpecifiedRows 𝒯 ∧
        IsUniformlyAccessible 𝒯 {true} ∧
        realLowerMeanHittingTime 𝒯 h𝒯 {true} false <
          realUpperMeanHittingTime 𝒯 h𝒯 {true} false := by
  let mkT : ℝ → Matrix Bool Bool ℝ := fun p ↦ Matrix.of fun x y ↦
    if x = false then (if y = true then p else 1 - p) else if y = true then 1 else 0
  let 𝒯 : Set (Matrix Bool Bool ℝ) := mkT '' Set.Icc (1 / 2 : ℝ) 1
  have h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T := by
    rintro T ⟨p, hp, rfl⟩
    exact twoStateBool_isStochastic (by linarith [hp.1]) hp.2
  have hcomp : IsCompact 𝒯 := by
    have hcont : Continuous mkT := by
      refine continuous_matrix fun x y ↦ ?_
      cases x <;> cases y
      · simp only [mkT, Matrix.of_apply, ↓reduceIte, Bool.false_eq_true]
        exact continuous_const.sub continuous_id
      · simp only [mkT, Matrix.of_apply, ↓reduceIte]
        exact continuous_id
      · simp only [mkT, Matrix.of_apply, Bool.true_eq_false, ↓reduceIte]
        exact continuous_const
      · simp only [mkT, Matrix.of_apply, Bool.true_eq_false, ↓reduceIte]
        exact continuous_const
    exact isCompact_Icc.image hcont
  have hacc : IsUniformlyAccessible 𝒯 {true} := isUniformlyAccessible_iff.mpr <| by
    rintro T ⟨p, hp, rfl⟩
    exact (twoStateBool_hitting (by linarith [hp.1]) hp.2).1
  refine ⟨𝒯, h𝒯, ⟨mkT 1, ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩⟩, hcomp, ?_, ?_, hacc, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
    refine ⟨a * p + b * q, ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2, hq.2]⟩, ?_⟩
    ext x y
    cases x <;> cases y <;> simp [mkT] <;> ring_nf <;> linarith
  · rw [hasSeparatelySpecifiedRows_iff]
    intro T hrows
    obtain ⟨T₀, ⟨p, hp, rfl⟩, hT₀⟩ := mem_credalRowSlice_iff.mp (hrows false)
    refine ⟨p, hp, ?_⟩
    ext x y
    cases x
    · have hrow := congrFun hT₀ y
      cases y <;> simpa [mkT] using hrow
    · obtain ⟨T₁, ⟨q, _, rfl⟩, hT₁⟩ := mem_credalRowSlice_iff.mp (hrows true)
      have hrow := congrFun hT₁ y
      cases y <;> simpa [mkT] using hrow
  · have hfin : ∀ (T : Matrix Bool Bool ℝ) (hT : T ∈ 𝒯) (x : Bool),
        matrixMeanHittingTime T (h𝒯 T hT) {true} x ≠ ⊤ := fun T hT x ↦
      (isUniformlyAccessible_iff.mp hacc T hT).matrixMeanHittingTime_ne_top (h𝒯 T hT) x
    have hbdd := bddAbove_range_realMatrixMeanHittingTime_of_ne_top hcomp h𝒯 hfin false
    have h1_mem : mkT 1 ∈ 𝒯 := ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩
    have hhalf_mem : mkT (1 / 2) ∈ 𝒯 := ⟨1 / 2, ⟨le_rfl, by norm_num⟩, rfl⟩
    have h1_val : realMatrixMeanHittingTime (mkT 1) (h𝒯 _ h1_mem) {true} false = 1 := by
      have hhit := (twoStateBool_hitting (p := 1) one_pos le_rfl).2
      simpa [mkT] using hhit
    have hhalf_val : realMatrixMeanHittingTime (mkT (1 / 2)) (h𝒯 _ hhalf_mem) {true} false = 2 := by
      have hhit := (twoStateBool_hitting (p := 1 / 2) (by norm_num) (by norm_num)).2
      simpa [mkT] using (hhit.trans (by norm_num))
    have hlow_le : realLowerMeanHittingTime 𝒯 h𝒯 {true} false ≤ 1 := by
      rw [← h1_val]
      exact realLowerMeanHittingTime_le_of_mem h𝒯 h1_mem (h𝒯 _ h1_mem) {true} false
    have hup_ge : 2 ≤ realUpperMeanHittingTime 𝒯 h𝒯 {true} false := by
      rw [← hhalf_val]
      exact le_realUpperMeanHittingTime_of_mem h𝒯 hbdd hhalf_mem (h𝒯 _ hhalf_mem)
    linarith

/-- **Sharpness of uniform accessibility for Bellman fixed-point existence**: on `Bool` with
target `{true}`, the singleton credal set $\{I\}$ is nonempty, compact, convex, and has
separately specified rows, violates `IsUniformlyAccessible {I} {true}`, and its upper hitting
Bellman operator `upperHittingBellmanOp {I} {true}` admits no fixed point in `Bool → ℝ`. -/
theorem exists_bool_not_accessible_no_fixedPt_upperHittingBellmanOp :
    ∃ (𝒯 : Set (Matrix Bool Bool ℝ)),
      (∀ T ∈ 𝒯, IsStochasticMatrix T) ∧
      𝒯.Nonempty ∧ IsCompact 𝒯 ∧ Convex ℝ 𝒯 ∧ HasSeparatelySpecifiedRows 𝒯 ∧
        ¬ IsUniformlyAccessible 𝒯 {true} ∧
        ¬ ∃ f : Bool → ℝ, upperHittingBellmanOp 𝒯 {true} f = f := by
  let I : Matrix Bool Bool ℝ := 1
  let 𝒯 : Set (Matrix Bool Bool ℝ) := {I}
  have hI : IsStochasticMatrix I := isStochasticMatrix_one
  have h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T := by
    rintro T rfl
    exact hI
  refine ⟨𝒯, h𝒯, ⟨I, rfl⟩, isCompact_singleton, convex_singleton I, ?_, ?_, ?_⟩
  · rw [hasSeparatelySpecifiedRows_iff]
    intro T hrows
    obtain ⟨T₀, rfl, hT₀⟩ := mem_credalRowSlice_iff.mp (hrows false)
    obtain ⟨T₁, rfl, hT₁⟩ := mem_credalRowSlice_iff.mp (hrows true)
    ext x y
    cases x
    · exact (congrFun hT₀ y).symm
    · exact (congrFun hT₁ y).symm
  · intro hacc
    have h0 := isTargetAccessible_iff.mp (isUniformlyAccessible_iff.mp hacc I rfl) false
    obtain ⟨n, hn⟩ := h0
    simp [I, mulVec, dotProduct] at hn
  · rintro ⟨f, hf⟩
    have hfalse := congrFun hf false
    rw [upperHittingBellmanOp_of_notMem 𝒯 f (by simp)] at hfalse
    have himg : ((fun T : Matrix Bool Bool ℝ ↦ ∑ y : Bool, T false y * f y) '' 𝒯) = {f false} := by
      ext v
      simp only [𝒯, Set.image_singleton, Set.mem_singleton_iff, I, Fintype.sum_bool,
        Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, one_mul, zero_mul, zero_add]
    rw [upperTransitionOp_apply, himg, csSup_singleton] at hfalse
    linarith

/-- **Sharpness of separately specified rows for simultaneous attainment**: on `Fin 3` with
target `{0}`, the convex hull of the two deterministic matrices sending both `{1, 2}` to `0`/`1`
vs `2`/`0` is compact and convex, violates `HasSeparatelySpecifiedRows`, and admits no single
matrix in $\mathcal{T}$ simultaneously attaining `lowerMeanHittingTime 𝒯 h𝒯 {0}` at states
`1` and `2`. -/
theorem exists_fin3_not_ssr_no_simultaneous_lowerMeanHittingTime :
    ∃ (𝒯 : Set (Matrix (Fin 3) (Fin 3) ℝ)) (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T),
      𝒯.Nonempty ∧ IsCompact 𝒯 ∧ Convex ℝ 𝒯 ∧ ¬ HasSeparatelySpecifiedRows 𝒯 ∧
        ¬ ∃ T ∈ 𝒯, ∃ hT : IsStochasticMatrix T,
          ∀ x : Fin 3, matrixMeanHittingTime T hT {0} x = lowerMeanHittingTime 𝒯 h𝒯 {0} x := by
  let T₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 0 then 1 else 0)
    else if j = 2 then 1 else 0
  let T₁ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 1 then 1 else 0)
    else if j = 0 then 1 else 0
  let mkT : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ (1 - t) • T₀ + t • T₁
  let 𝒯 : Set (Matrix (Fin 3) (Fin 3) ℝ) := mkT '' Set.Icc (0 : ℝ) 1
  have hT₀_st : IsStochasticMatrix T₀ := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [T₀]
    · fin_cases i <;> simp [T₀]
  have hT₁_st : IsStochasticMatrix T₁ := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [T₁]
    · fin_cases i <;> simp [T₁]
  have h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T := by
    rintro T ⟨t, ht, rfl⟩
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      fin_cases i <;> fin_cases j <;> simp [mkT, T₀, T₁] <;> nlinarith
    · fin_cases i <;> simp [mkT, T₀, T₁, Fin.sum_univ_three]
  have hT₀_mem : T₀ ∈ 𝒯 := ⟨0, ⟨le_rfl, zero_le_one⟩, by ext i j; simp [mkT]⟩
  have hT₁_mem : T₁ ∈ 𝒯 := ⟨1, ⟨zero_le_one, le_rfl⟩, by ext i j; simp [mkT]⟩
  have hT₀_one : matrixMeanHittingTime T₀ hT₀_st {0} 1 = 1 := by
    rw [matrixMeanHittingTime_eq_one_add_sum T₀ hT₀_st (by decide), Fin.sum_univ_three]
    simp [T₀]
  have hT₁_two : matrixMeanHittingTime T₁ hT₁_st {0} 2 = 1 := by
    rw [matrixMeanHittingTime_eq_one_add_sum T₁ hT₁_st (by decide), Fin.sum_univ_three]
    simp [T₁]
  have hlow_one : lowerMeanHittingTime 𝒯 h𝒯 {0} 1 = 1 := by
    refine le_antisymm
      ((lowerMeanHittingTime_le_of_mem h𝒯 hT₀_mem hT₀_st {0} 1).trans_eq hT₀_one) ?_
    rw [lowerMeanHittingTime_def]
    refine le_iInf fun T ↦ ?_
    rw [matrixMeanHittingTime_eq_one_add_sum T.1 (h𝒯 T.1 T.2) (by decide)]
    exact le_self_add
  have hlow_two : lowerMeanHittingTime 𝒯 h𝒯 {0} 2 = 1 := by
    refine le_antisymm
      ((lowerMeanHittingTime_le_of_mem h𝒯 hT₁_mem hT₁_st {0} 2).trans_eq hT₁_two) ?_
    rw [lowerMeanHittingTime_def]
    refine le_iInf fun T ↦ ?_
    rw [matrixMeanHittingTime_eq_one_add_sum T.1 (h𝒯 T.1 T.2) (by decide)]
    exact le_self_add
  refine ⟨𝒯, h𝒯, ⟨T₀, hT₀_mem⟩, ?_, ?_, ?_, ?_⟩
  · have hcont : Continuous mkT :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact isCompact_Icc.image hcont
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ a b ha hb hab
    refine ⟨a * p + b * q, ⟨by nlinarith [hp.1, hq.1], by nlinarith [hp.2, hq.2]⟩, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mkT, T₀, T₁] <;> ring_nf <;> linarith
  · intro hssr
    let Tmix : Matrix (Fin 3) (Fin 3) ℝ := stitchRows (fun i : Fin 3 ↦ i ≠ 2) T₀ T₁
    have hTmix_mem : Tmix ∈ 𝒯 := hssr.stitchRows_mem _ hT₀_mem hT₁_mem
    obtain ⟨t, _, ht⟩ := hTmix_mem
    have h1 : mkT t 1 0 = Tmix 1 0 := congrFun (congrFun ht 1) 0
    have h2 : mkT t 2 0 = Tmix 2 0 := congrFun (congrFun ht 2) 0
    have hTmix1 : Tmix 1 0 = T₀ 1 0 :=
      stitchRows_apply_of (p := fun i : Fin 3 ↦ i ≠ 2) T₀ T₁ (by decide) 0
    have hTmix2 : Tmix 2 0 = T₁ 2 0 :=
      stitchRows_apply_of_not (p := fun i : Fin 3 ↦ i ≠ 2) T₀ T₁ (by decide) 0
    rw [hTmix1] at h1
    rw [hTmix2] at h2
    simp only [mkT, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, T₀, T₁,
      Matrix.of_apply] at h1 h2
    norm_num at h1 h2
    linarith
  · rintro ⟨T, ⟨t, ht, rfl⟩, hT, hsim⟩
    have h1 := hsim 1
    have h2 := hsim 2
    rw [hlow_one] at h1
    rw [hlow_two] at h2
    have hstep1 := matrixMeanHittingTime_eq_one_add_sum (mkT t) hT
      (by decide : (1 : Fin 3) ∉ ({0} : Set (Fin 3)))
    have hstep2 := matrixMeanHittingTime_eq_one_add_sum (mkT t) hT
      (by decide : (2 : Fin 3) ∉ ({0} : Set (Fin 3)))
    rw [h1, Fin.sum_univ_three] at hstep1
    rw [h2, Fin.sum_univ_three] at hstep2
    have hsum1 : ENNReal.ofReal (mkT t 1 0) * matrixMeanHittingTime (mkT t) hT {0} 0 +
        ENNReal.ofReal (mkT t 1 1) * matrixMeanHittingTime (mkT t) hT {0} 1 +
        ENNReal.ofReal (mkT t 1 2) * matrixMeanHittingTime (mkT t) hT {0} 2 = 0 := by
      have hsub := congrArg (· - 1) hstep1
      simpa only [ENNReal.add_sub_cancel_left ENNReal.one_ne_top, tsub_self] using hsub.symm
    have hsum2 : ENNReal.ofReal (mkT t 2 0) * matrixMeanHittingTime (mkT t) hT {0} 0 +
        ENNReal.ofReal (mkT t 2 1) * matrixMeanHittingTime (mkT t) hT {0} 1 +
        ENNReal.ofReal (mkT t 2 2) * matrixMeanHittingTime (mkT t) hT {0} 2 = 0 := by
      have hsub := congrArg (· - 1) hstep2
      simpa only [ENNReal.add_sub_cancel_left ENNReal.one_ne_top, tsub_self] using hsub.symm
    have h11_zero : ENNReal.ofReal (mkT t 1 1) = 0 := by
      have hpos : ENNReal.ofReal (mkT t 1 1) * 1 = 0 := by
        have h' := (add_eq_zero.mp (add_eq_zero.mp hsum1).1).2
        simpa [h1] using h'
      simpa using hpos
    have h22_zero : ENNReal.ofReal (mkT t 2 2) = 0 := by
      have hpos : ENNReal.ofReal (mkT t 2 2) * 1 = 0 := by
        have h' := (add_eq_zero.mp hsum2).2
        simpa [h2] using h'
      simpa using hpos
    have ht1 : mkT t 1 1 ≤ 0 := ENNReal.ofReal_eq_zero.mp h11_zero
    have ht2 : mkT t 2 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp h22_zero
    simp only [mkT, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, T₀, T₁,
      Matrix.of_apply] at ht1 ht2
    norm_num at ht1 ht2
    linarith

end Witnesses

end PaperLib.ProbabilityTheory
