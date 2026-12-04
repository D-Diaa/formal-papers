module

public import PaperLib.Combinatorics.PlanarBinaryTree.OverUnder
public import PaperLib.Probability.BrownianExcursion.Defs
public import Mathlib.MeasureTheory.Measure.DiracProba

import PaperLib.Probability.BrownianMotion.BrownianExcursion.CatalanCoupling

/-!
# Aldous–Marckert–Mokkadem Catalan Inorder Excursion Limit and Moment Transfers

This module proves the canonical Aldous–Marckert–Mokkadem Brownian excursion invariance principle
and Flajolet–Odlyzko uniform supremum-moment bounds for uniformly chosen Catalan binary trees
(`ProbabilityTheory.aldous_catalan_inorderExcursion_limit`) under standard Lean axioms, develops
its continuous-mapping and polynomial-growth moment-convergence corollaries, and establishes
base-case and hypothesis-sharpness witnesses:

1. **Base cases and sharpness counterexamples (under standard Lean axioms)**:
   * *Discrete origin base case* (`uniformCatalanTreeMeasure_zero_eq_diracProba`): at `n = 0`,
     `uniformCatalanTreeMeasure 0 = diracProba 0`.
   * *Unconditional first-moment area base case*
     (`tendsto_integral_doubledArea_uniformCatalanTreeMeasure_eq`): the expected doubled discrete
     excursion area under `uniformCatalanTreeMeasure n` converges as `n → ∞` to the exact expected
     doubled area under `stdBrownianExcursionMeasure` (both equal to `√(π / 2)`).
   * *Sharpness of uniform sampling* (`not_exists_norm_leftComb_normalizedInorderExcursion_le`,
     `not_tendsto_diracProba_leftComb_stdBrownianExcursionMeasure`): deterministic extremal trees
     `BinaryTree.leftComb n ∈ BinaryTree.treesOfNumNodesEq n` violate both uniform moment
     boundedness (`‖e_n‖ → +∞`) and weak convergence
     (`diracProba e_n ↛ stdBrownianExcursionMeasure`).
   * *Sharpness of three-dimensional Bessel conditioning*
     (`stdBrownianBridgeMeasure_ne_stdBrownianExcursionMeasure`,
     `map_abs_stdBrownianBridgeMeasure_ne_stdBrownianExcursionMeasure`): neither the 1D Brownian
     bridge nor the reflected 1D Brownian bridge `|B|` equals `stdBrownianExcursionMeasure`
     (midpoint second moment `1 / 4` versus `3 / 4`).
2. **Main theorem (`ProbabilityTheory.aldous_catalan_inorderExcursion_limit`)**:
   weak convergence `uniformCatalanTreeMeasure n → stdBrownianExcursionMeasure` in
   `ProbabilityMeasure C(unitInterval, ℝ)` together with uniform bounds on
   `∫ e, ‖e‖ ^ p ∂uniformCatalanTreeMeasure n` across all `n : ℕ` for each `p : ℕ`, proved from
   the Łukasiewicz/Vervaat bijection, Gaussian tail bounds, Dyck excursion local limit theorem,
   tightness, and left–right depth balance in
   `PaperLib.Probability.BrownianMotion.BrownianExcursion.CatalanCoupling`.
3. **Continuous-mapping and polynomial-growth moment transfers**:
   * `tendsto_integral_of_tendsto_and_uniform_norm_pow`: bounded-clamping transfer showing that
     weak convergence of probability measures plus uniform bounds on `(2 * p)`-th norm moments
     implies convergence of `∫ F ∂μ_n → ∫ F ∂μ` for every continuous `F` of polynomial growth
     `|F x| ≤ C₀ * (1 + ‖x‖ ^ p)`.
   * Direct consequences: `tendsto_uniformCatalanTreeMeasure`,
     `exists_integral_norm_pow_uniformCatalanTreeMeasure_le`,
     `tendsto_map_continuous_uniformCatalanTreeMeasure`,
     `tendsto_integral_of_continuous_polynomialGrowth`,
     `tendsto_integral_norm_pow_uniformCatalanTreeMeasure`, and
     `tendsto_integral_doubledArea_pow_uniformCatalanTreeMeasure`.

## Main declarations

* `ProbabilityTheory.uniformCatalanTreeMeasure_zero_eq_diracProba`,
  `ProbabilityTheory.tendsto_integral_doubledArea_uniformCatalanTreeMeasure_eq`,
  `BinaryTree.norm_leftComb_normalizedInorderExcursion`,
  `BinaryTree.tendsto_norm_leftComb_normalizedInorderExcursion_atTop`,
  `ProbabilityTheory.not_exists_norm_leftComb_normalizedInorderExcursion_le`,
  `ProbabilityTheory.not_tendsto_diracProba_leftComb_stdBrownianExcursionMeasure`,
  `ProbabilityTheory.stdBrownianBridgeMeasure_ne_stdBrownianExcursionMeasure`,
  `ProbabilityTheory.map_abs_stdBrownianBridgeMeasure_ne_stdBrownianExcursionMeasure`.
* `ProbabilityTheory.aldous_catalan_inorderExcursion_limit`.
* `ProbabilityTheory.tendsto_integral_of_tendsto_and_uniform_norm_pow`.
* `ProbabilityTheory.tendsto_uniformCatalanTreeMeasure`,
  `ProbabilityTheory.exists_integral_norm_pow_uniformCatalanTreeMeasure_le`,
  `ProbabilityTheory.tendsto_map_continuous_uniformCatalanTreeMeasure`,
  `ProbabilityTheory.tendsto_integral_of_continuous_polynomialGrowth`,
  `ProbabilityTheory.tendsto_integral_norm_pow_uniformCatalanTreeMeasure`,
  `ProbabilityTheory.tendsto_integral_doubledArea_pow_uniformCatalanTreeMeasure`.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set
open scoped BinaryTree ENNReal NNReal Topology

/-! ### 1. Base Cases and Hypothesis-Sharpness Counterexamples (under standard Lean axioms) -/

namespace BinaryTree

private lemma head_inorderHeights_leftComb :
    ∀ n : ℕ, (leftComb n).inorderHeights.getD 0 0 = n
  | 0 => rfl
  | n + 1 => by
    rw [leftComb_succ, inorderHeights_node]
    have hne : (leftComb n).inorderHeights ≠ [] :=
      List.ne_nil_of_length_pos (by rw [length_inorderHeights]; omega)
    cases h : (leftComb n).inorderHeights with
    | nil => exact absurd h hne
    | cons a as =>
      have ha : a = n := by
        have ih := head_inorderHeights_leftComb n
        simpa [h] using ih
      simp [ha]

private lemma mem_inorderHeights_leftComb_le :
    ∀ {n h : ℕ}, h ∈ (leftComb n).inorderHeights → h ≤ n
  | 0, h, hh => by simp at hh; omega
  | n + 1, h, hh => by
    rw [leftComb_succ, inorderHeights_node, inorderHeights_nil] at hh
    simp only [List.append_assoc, List.singleton_append, List.map_cons, List.map_nil,
      List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with ⟨a, ha, rfl⟩ | rfl | rfl
    · exact Nat.succ_le_succ (mem_inorderHeights_leftComb_le ha)
    · exact Nat.zero_le _
    · omega

private lemma getD_zero_le_of_forall_mem {m : ℕ} :
    ∀ (xs : List ℕ) (k : ℕ), (∀ h ∈ xs, h ≤ m) → xs.getD k 0 ≤ m
  | [], _, _ => Nat.zero_le m
  | x :: _, 0, h => h x List.mem_cons_self
  | _ :: xs, k + 1, h =>
      getD_zero_le_of_forall_mem xs k fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

/-- **Exact supremum norm of the left-comb excursion**:
`‖(leftComb n).normalizedInorderExcursion‖ = n / (2 * √(2 * n + 1))` for every `n : ℕ`. -/
theorem norm_leftComb_normalizedInorderExcursion (n : ℕ) :
    ‖(leftComb n).normalizedInorderExcursion‖ =
      (n : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) := by
  rcases n with _ | m
  · simp
  · set n := m + 1
    have hn : (leftComb n).numNodes = n := numNodes_leftComb n
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg ((leftComb n).normalizedInorderExcursion_nonneg s)]
      rcases eq_or_lt_of_le s.2.2 with hs1 | hs1
      · have hs_eq : s = 1 := Subtype.ext hs1
        rw [hs_eq, normalizedInorderExcursion_apply_one]
        positivity
      · let M : ℕ := 2 * (leftComb n).numNodes + 2
        have hM_pos : (0 : ℝ) < M := by positivity
        have hM_cast : (M : ℝ) = (2 * (leftComb n).numNodes + 2 : ℝ) := by
          dsimp [M]; push_cast; ring
        let j : ℕ := ⌊(M : ℝ) * (s : ℝ)⌋₊
        have hMs_nn : 0 ≤ (M : ℝ) * (s : ℝ) := mul_nonneg hM_pos.le s.2.1
        have hj_lt : j < 2 * (leftComb n).numNodes + 2 := by
          change j < M
          rw [← Nat.cast_lt (α := ℝ)]
          exact (Nat.floor_le hMs_nn).trans_lt (by nlinarith)
        have hθ₀ : 0 ≤ (2 * (leftComb n).numNodes + 2 : ℝ) * (s : ℝ) - (j : ℝ) := by
          rw [← hM_cast]; linarith [Nat.floor_le hMs_nn]
        have hθ₁ : (2 * (leftComb n).numNodes + 2 : ℝ) * (s : ℝ) - (j : ℝ) ≤ 1 := by
          rw [← hM_cast]; linarith [Nat.lt_floor_add_one ((M : ℝ) * (s : ℝ))]
        have hs₁ : (j : ℝ) / (2 * (leftComb n).numNodes + 2 : ℝ) ≤ (s : ℝ) := by
          rw [← hM_cast]; exact (div_le_iff₀ hM_pos).mpr (by linarith [Nat.floor_le hMs_nn])
        have hs₂ : (s : ℝ) ≤ ((j : ℝ) + 1) / (2 * (leftComb n).numNodes + 2 : ℝ) := by
          rw [← hM_cast]
          exact (le_div_iff₀ hM_pos).mpr (by linarith [Nat.lt_floor_add_one ((M : ℝ) * (s : ℝ))])
        have hnode_le : ∀ r : ℕ,
            (leftComb n).inorderExcursionNode r ≤
              (n : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) := fun r ↦ by
          rw [inorderExcursionNode_def]
          split_ifs
          · positivity
          · have hle : ((leftComb n).inorderHeights.getD (r - 1) 0 : ℝ) ≤ n := by
              exact_mod_cast getD_zero_le_of_forall_mem (leftComb n).inorderHeights (r - 1)
                fun _ hh ↦ mem_inorderHeights_leftComb_le hh
            rw [hn]
            exact div_le_div_of_nonneg_right hle (by positivity)
        rw [normalizedInorderExcursion_eq_affine_on_subinterval (leftComb n) hj_lt hs₁ hs₂]
        set θ : ℝ := (2 * (leftComb n).numNodes + 2 : ℝ) * (s : ℝ) - (j : ℝ)
        calc (leftComb n).inorderExcursionNode j +
              θ * ((leftComb n).inorderExcursionNode (j + 1) - (leftComb n).inorderExcursionNode j)
            = (1 - θ) * (leftComb n).inorderExcursionNode j +
                θ * (leftComb n).inorderExcursionNode (j + 1) := by ring
          _ ≤ (1 - θ) * ((n : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1))) +
                θ * ((n : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1))) :=
              add_le_add (mul_le_mul_of_nonneg_left (hnode_le j) (sub_nonneg.mpr hθ₁))
                (mul_le_mul_of_nonneg_left (hnode_le (j + 1)) hθ₀)
          _ = (n : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) := by ring
    · have hmem :
          (((0 : ℕ) : ℝ) + 1) / (2 * (leftComb n).numNodes + 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        rw [hn]
        exact ⟨by positivity,
          div_le_one_of_le₀ (by norm_num; linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
      let s₀ : unitInterval := ⟨(((0 : ℕ) : ℝ) + 1) / (2 * (leftComb n).numNodes + 2 : ℝ), hmem⟩
      have heval : (leftComb n).normalizedInorderExcursion s₀ =
          (n : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) :=
        (normalizedInorderExcursion_node_eval (leftComb n) (k := 0) (by omega) hmem).trans
          (by rw [head_inorderHeights_leftComb n, hn])
      calc (n : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1))
          = (leftComb n).normalizedInorderExcursion s₀ := heval.symm
        _ ≤ |(leftComb n).normalizedInorderExcursion s₀| := le_abs_self _
        _ ≤ ‖(leftComb n).normalizedInorderExcursion‖ :=
            (leftComb n).normalizedInorderExcursion.norm_coe_le_norm s₀

/-- **Unboundedness of deterministic left-comb excursion norms**:
`‖(leftComb n).normalizedInorderExcursion‖ → +∞` as `n → ∞`. -/
theorem tendsto_norm_leftComb_normalizedInorderExcursion_atTop :
    Tendsto (fun n : ℕ ↦ ‖(leftComb n).normalizedInorderExcursion‖) atTop atTop := by
  simp_rw [norm_leftComb_normalizedInorderExcursion]
  have hlow : ∀ᶠ n : ℕ in atTop,
      Real.sqrt (n : ℝ) / 4 ≤ (n : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle : 2 * (n : ℝ) + 1 ≤ 4 * (n : ℝ) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hsqrt_le : 2 * Real.sqrt (2 * (n : ℝ) + 1) ≤ 4 * Real.sqrt n := by
      calc 2 * Real.sqrt (2 * (n : ℝ) + 1)
          ≤ 2 * Real.sqrt (4 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) zero_le_two
        _ = 4 * Real.sqrt n := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
              show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; ring
    calc Real.sqrt (n : ℝ) / 4
        = (n : ℝ) / (4 * Real.sqrt n) := by
          have hsq := Real.mul_self_sqrt hn_pos.le
          have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
          field_simp [hsn]; linarith
      _ ≤ (n : ℝ) / (2 * Real.sqrt (2 * (n : ℝ) + 1)) :=
          div_le_div_of_nonneg_left hn_pos.le (by positivity) hsqrt_le
  exact tendsto_atTop_mono' atTop hlow
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))

end BinaryTree

namespace ProbabilityTheory

/-- **Discrete base case (`n = 0`) (under standard Lean axioms)**: `uniformCatalanTreeMeasure 0` is
  the Dirac
probability measure concentrated at `0 : C(unitInterval, ℝ)`. -/
@[simp, grind =]
theorem uniformCatalanTreeMeasure_zero_eq_diracProba :
    uniformCatalanTreeMeasure 0 = diracProba 0 :=
  ProbabilityMeasure.toMeasure_injective coe_uniformCatalanTreeMeasure_zero

/-- **Direct first-moment area limit**: by exact Catalan height summation, the expected doubled
excursion area under `uniformCatalanTreeMeasure n` converges as `n → ∞` to the expected doubled
area under `stdBrownianExcursionMeasure`. -/
theorem tendsto_integral_doubledArea_uniformCatalanTreeMeasure_eq :
    Tendsto
      (fun n : ℕ ↦ ∫ e : C(unitInterval, ℝ),
        (2 * ∫ s in (0 : ℝ)..1, e (Set.projIcc 0 1 zero_le_one s))
        ∂(uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ)))
      atTop
      (𝓝 (∫ e : C(unitInterval, ℝ),
        (2 * ∫ s in (0 : ℝ)..1, e (Set.projIcc 0 1 zero_le_one s))
        ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)))) := by
  rw [integral_doubledArea_stdBrownianExcursionMeasure]
  exact tendsto_integral_doubledArea_uniformCatalanTreeMeasure

/-- **Sharpness (under standard Lean axioms) of uniform tree sampling (unbounded norms)**:
  deterministic left-comb trees
`BinaryTree.leftComb n ∈ BinaryTree.treesOfNumNodesEq n` admit no uniform supremum-norm upper bound
across `n : ℕ`. -/
theorem not_exists_norm_leftComb_normalizedInorderExcursion_le :
    ¬ ∃ C : ℝ, ∀ n : ℕ, ‖(BinaryTree.leftComb n).normalizedInorderExcursion‖ ≤ C := by
  rintro ⟨C, hC⟩
  have hgt := (tendsto_atTop.mp BinaryTree.tendsto_norm_leftComb_normalizedInorderExcursion_atTop
    (C + 1)).exists
  obtain ⟨n, hn⟩ := hgt
  linarith [hC n]

/-- **Sharpness (under standard Lean axioms) of uniform tree sampling (failure of weak
  convergence)**: the Dirac
probability laws `diracProba (BinaryTree.leftComb n).normalizedInorderExcursion` on the extremal
trees `BinaryTree.leftComb n ∈ BinaryTree.treesOfNumNodesEq n` do not converge weakly to
`stdBrownianExcursionMeasure`. -/
theorem not_tendsto_diracProba_leftComb_stdBrownianExcursionMeasure :
    ¬ Tendsto (fun n : ℕ ↦ diracProba (BinaryTree.leftComb n).normalizedInorderExcursion)
        atTop (𝓝 stdBrownianExcursionMeasure) := by
  intro hconv
  let μ : Measure C(unitInterval, ℝ) := stdBrownianExcursionMeasure
  let M : ℝ := max 0 (∫ e : C(unitInterval, ℝ), ‖e‖ ^ 2 ∂μ)
  have hM_nn : 0 ≤ M := le_max_left _ _
  let ε : ℝ := 1 / (2 * (1 + M))
  have hε_pos : 0 < ε := by positivity
  have hg_cont : Continuous (fun e : C(unitInterval, ℝ) ↦ (ε * ‖e‖ ^ 2) / (1 + ε * ‖e‖ ^ 2)) :=
    Continuous.div (f := fun e ↦ ε * ‖e‖ ^ 2) (g := fun e ↦ 1 + ε * ‖e‖ ^ 2)
      (by fun_prop) (by fun_prop) (fun e ↦ by linarith [show 0 ≤ ε * ‖e‖ ^ 2 by positivity])
  let g : C(unitInterval, ℝ) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun e ↦ (ε * ‖e‖ ^ 2) / (1 + ε * ‖e‖ ^ 2))
      hg_cont 1
      (fun e ↦ by
        have hnum : 0 ≤ ε * ‖e‖ ^ 2 := by positivity
        have hden : 0 < 1 + ε * ‖e‖ ^ 2 := by linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum hden.le)]
        exact div_le_one_of_le₀ (by linarith) hden.le)
  have hlim_int := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hconv) g
  have hdirac_eq : ∀ n : ℕ,
      (∫ e, g e ∂(diracProba (BinaryTree.leftComb n).normalizedInorderExcursion :
        Measure C(unitInterval, ℝ))) =
        (ε * ‖(BinaryTree.leftComb n).normalizedInorderExcursion‖ ^ 2) /
          (1 + ε * ‖(BinaryTree.leftComb n).normalizedInorderExcursion‖ ^ 2) := fun n ↦ by
    change ∫ e, g e ∂Measure.dirac _ = _
    rw [integral_dirac]
    rfl
  simp_rw [hdirac_eq] at hlim_int
  have hlim_one : Tendsto
      (fun n : ℕ ↦ (ε * ‖(BinaryTree.leftComb n).normalizedInorderExcursion‖ ^ 2) /
        (1 + ε * ‖(BinaryTree.leftComb n).normalizedInorderExcursion‖ ^ 2))
      atTop (𝓝 1) := by
    let u : ℕ → ℝ := fun n ↦ ε * ‖(BinaryTree.leftComb n).normalizedInorderExcursion‖ ^ 2
    have hu : Tendsto u atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        BinaryTree.tendsto_norm_leftComb_normalizedInorderExcursion_atTop |>.const_mul_atTop hε_pos
    have hsub : Tendsto (fun n : ℕ ↦ 1 - 1 / (1 + u n)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop hu))
    rw [sub_zero] at hsub
    refine hsub.congr' (.of_forall fun n ↦ ?_)
    have hden : (1 + u n) ≠ 0 := by
      have : 0 ≤ u n := by dsimp [u]; positivity
      linarith
    dsimp [u] at hden ⊢
    field_simp [hden]; ring
  have hint_eq_one : (∫ e, g e ∂μ) = 1 := tendsto_nhds_unique hlim_int hlim_one
  have hp2 : Integrable (fun e : C(unitInterval, ℝ) ↦ ‖e‖ ^ 2) μ :=
    integrable_norm_pow_stdBrownianExcursionMeasure 2
  have hg_le : ∀ e : C(unitInterval, ℝ), g e ≤ ε * ‖e‖ ^ 2 := fun e ↦ by
    change (ε * ‖e‖ ^ 2) / (1 + ε * ‖e‖ ^ 2) ≤ ε * ‖e‖ ^ 2
    have hden : 1 ≤ 1 + ε * ‖e‖ ^ 2 := by linarith [show 0 ≤ ε * ‖e‖ ^ 2 by positivity]
    exact div_le_self (by positivity) hden
  have hint_le : (∫ e, g e ∂μ) ≤ 1 / 2 := by
    calc (∫ e, g e ∂μ)
        ≤ ∫ e, ε * ‖e‖ ^ 2 ∂μ :=
          integral_mono (g.integrable μ) (hp2.const_mul ε) hg_le
      _ = ε * ∫ e, ‖e‖ ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ ε * M := mul_le_mul_of_nonneg_left (le_max_right _ _) hε_pos.le
      _ ≤ 1 / 2 := by
          dsimp [ε]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          linarith
  linarith

private lemma integral_sq_midpoint_stdBrownianBridgeMeasure :
    (∫ γ : C(unitInterval, ℝ), (γ ⟨1 / 2, by norm_num⟩) ^ 2
      ∂(stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ))) = 1 / 4 := by
  let thalf : unitInterval := ⟨1 / 2, by norm_num⟩
  have hlaw := (hasLaw_eval_stdBrownianBridgeMeasure thalf).map_eq
  have hint := integral_map (ContinuousMap.measurable_eval thalf).aemeasurable
    ((continuous_pow 2 : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable (μ :=
      (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map (fun γ ↦ γ thalf)))
  rw [← hint, hlaw]
  let v : ℝ≥0 := ⟨(thalf : ℝ) * (1 - (thalf : ℝ)),
    mul_nonneg thalf.2.1 (sub_nonneg.mpr thalf.2.2)⟩
  have hvar : variance (id : ℝ → ℝ) (gaussianReal 0 v) = (v : ℝ) := by
    simp
  have hLp : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  rw [variance_eq_sub hLp] at hvar
  dsimp only [Pi.pow_apply, id_eq] at hvar
  rw [integral_id_gaussianReal, zero_pow two_ne_zero, sub_zero] at hvar
  exact hvar.trans (by change (thalf : ℝ) * (1 - (thalf : ℝ)) = 1 / 4; norm_num [thalf])

/-- **Dimension sharpness (`d = 1` bridge vs `d = 3` Bessel excursion) (under standard Lean
  axioms)**:
`stdBrownianBridgeMeasure ≠ stdBrownianExcursionMeasure`. -/
theorem stdBrownianBridgeMeasure_ne_stdBrownianExcursionMeasure :
    stdBrownianBridgeMeasure ≠ stdBrownianExcursionMeasure := by
  intro h
  have h1 := integral_sq_midpoint_stdBrownianBridgeMeasure
  have h3 := integral_sq_eval_stdBrownianExcursionMeasure ⟨1 / 2, by norm_num⟩
  rw [h] at h1
  norm_num at h1 h3
  linarith

/-- **Conditioning sharpness (reflected 1D bridge `|B|` vs 3D Bessel excursion) (under standard Lean
  axioms)**:
the pathwise absolute value pushforward of `stdBrownianBridgeMeasure` does not equal
`stdBrownianExcursionMeasure`. -/
theorem map_abs_stdBrownianBridgeMeasure_ne_stdBrownianExcursionMeasure :
    stdBrownianBridgeMeasure.map (ContinuousMap.comp ⟨abs, continuous_abs⟩) ≠
      stdBrownianExcursionMeasure := by
  let absMap : C(unitInterval, ℝ) → C(unitInterval, ℝ) := ContinuousMap.comp ⟨abs, continuous_abs⟩
  have habs_cont : Continuous absMap := ContinuousMap.continuous_postcomp _
  intro h
  let thalf : unitInterval := ⟨1 / 2, by norm_num⟩
  have hmap_eq : ((stdBrownianBridgeMeasure.map absMap : ProbabilityMeasure C(unitInterval, ℝ)) :
      Measure C(unitInterval, ℝ)) =
      (stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)) :=
    congrArg ProbabilityMeasure.toMeasure h
  have heval_cont : Continuous (fun e : C(unitInterval, ℝ) ↦ (e thalf) ^ 2) :=
    (continuous_eval.comp (continuous_id.prodMk continuous_const)).pow 2
  have h1 : (∫ e : C(unitInterval, ℝ), (e thalf) ^ 2
      ∂((stdBrownianBridgeMeasure.map absMap : ProbabilityMeasure C(unitInterval, ℝ)) :
        Measure C(unitInterval, ℝ))) = 1 / 4 := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map habs_cont.measurable.aemeasurable heval_cont.aestronglyMeasurable]
    simpa [absMap, sq_abs, thalf] using integral_sq_midpoint_stdBrownianBridgeMeasure
  have h3 := integral_sq_eval_stdBrownianExcursionMeasure thalf
  rw [hmap_eq] at h1
  norm_num [thalf] at h1 h3
  linarith

/-! ### 2. Aldous–Marckert–Mokkadem Catalan Excursion Theorem -/

/-- **Aldous–Marckert–Mokkadem Brownian excursion invariance principle and Flajolet–Odlyzko uniform
supremum-moment bounds for uniform Catalan binary trees** (Aldous 1991, 1993; Takács 1991;
Flajolet–Odlyzko 1982; Marckert–Mokkadem 2003): as `n → ∞`, the law `uniformCatalanTreeMeasure n`
of the normalized inorder height excursion `t.normalizedInorderExcursion` of a uniformly sampled
binary tree in `BinaryTree.treesOfNumNodesEq n` converges weakly in
`ProbabilityMeasure C(unitInterval, ℝ)` to `stdBrownianExcursionMeasure`, and for every `p : ℕ` its
supremum-norm moments `∫ e, ‖e‖ ^ p ∂uniformCatalanTreeMeasure n` are uniformly bounded in `n`. -/
theorem aldous_catalan_inorderExcursion_limit :
    Tendsto uniformCatalanTreeMeasure atTop (𝓝 stdBrownianExcursionMeasure) ∧
      ∀ p : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        (∫ e : C(unitInterval, ℝ), ‖e‖ ^ p
          ∂(uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ))) ≤ C :=
  ⟨PaperLib.BrownianExcursion.tendsto_uniformCatalanTreeMeasure_of_dyck,
    PaperLib.BrownianExcursion.exists_uniform_norm_pow_bound_uniformCatalanTreeMeasure⟩

/-! ### 3. Polynomial-Growth Truncation Engine and Moment-Transfer Corollaries -/

private lemma abs_sub_clamp_le_sq_div {y R : ℝ} (hR : 0 < R) :
    |y - max (-R) (min R y)| ≤ y ^ 2 / R := by
  rcases le_or_gt y (-R) with hy_low | hy_low
  · have hmin : min R y = y := min_eq_right (by linarith)
    have hmax : max (-R) y = -R := max_eq_left hy_low
    rw [hmin, hmax, sub_neg_eq_add, abs_of_nonpos (by linarith), neg_add, le_div_iff₀ hR]
    nlinarith
  · rcases le_or_gt y R with hy_hi | hy_hi
    · have hmin : min R y = y := min_eq_right hy_hi
      have hmax : max (-R) y = y := max_eq_right hy_low.le
      rw [hmin, hmax, sub_self, abs_zero]
      positivity
    · have hmin : min R y = R := min_eq_left hy_hi.le
      have hmax : max (-R) R = R := max_eq_right (by linarith)
      rw [hmin, hmax, abs_of_pos (by linarith), le_div_iff₀ hR]
      nlinarith

private lemma one_add_pow_sq_le (x : ℝ) (p : ℕ) :
    (1 + x ^ p) ^ 2 ≤ 2 * (1 + x ^ (2 * p)) := by
  have hsq : 0 ≤ (1 - x ^ p) ^ 2 := sq_nonneg _
  have hpow : (x ^ p) ^ 2 = x ^ (2 * p) := by rw [← pow_mul, mul_comm]
  nlinarith

/-- **Standard Lean axioms polynomial-growth moment convergence under weak convergence and `(2 *
  p)`-th norm
moment bounds**: if `μs n → μ` weakly in `ProbabilityMeasure X` on a normed Borel space `X`,
`‖·‖ ^ p` and `‖·‖ ^ (2 * p)` are integrable under every `μs n` and `μ` with
`∫ x, ‖x‖ ^ (2 * p) ∂μs n ≤ M` uniformly in `n`, then `∫ x, F x ∂μs n → ∫ x, F x ∂μ` for every
continuous `F : X → ℝ` satisfying `∀ x, |F x| ≤ C₀ * (1 + ‖x‖ ^ p)`. -/
theorem tendsto_integral_of_tendsto_and_uniform_norm_pow
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hlim : Tendsto μs atTop (𝓝 μ))
    {F : X → ℝ} (hF_cont : Continuous F)
    {C₀ : ℝ} {p : ℕ} (hF_growth : ∀ x : X, |F x| ≤ C₀ * (1 + ‖x‖ ^ p))
    (hint_μs_p : ∀ n : ℕ, Integrable (fun x : X ↦ ‖x‖ ^ p) (μs n : Measure X))
    (hint_μs_2p : ∀ n : ℕ, Integrable (fun x : X ↦ ‖x‖ ^ (2 * p)) (μs n : Measure X))
    (hint_μ_p : Integrable (fun x : X ↦ ‖x‖ ^ p) (μ : Measure X))
    (hint_μ_2p : Integrable (fun x : X ↦ ‖x‖ ^ (2 * p)) (μ : Measure X))
    {M : ℝ} (hM : ∀ n : ℕ, (∫ x : X, ‖x‖ ^ (2 * p) ∂(μs n : Measure X)) ≤ M) :
    Tendsto (fun n : ℕ ↦ ∫ x : X, F x ∂(μs n : Measure X))
      atTop (𝓝 (∫ x : X, F x ∂(μ : Measure X))) := by
  let K : ℝ := max |C₀| 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  have hF_bd : ∀ x : X, |F x| ≤ K * (1 + ‖x‖ ^ p) := fun x ↦
    (hF_growth x).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self C₀).trans (le_max_left _ _)) (by positivity))
  have hF_sq : ∀ x : X, (F x) ^ 2 ≤ 2 * K ^ 2 * (1 + ‖x‖ ^ (2 * p)) := fun x ↦ by
    have h1 : (F x) ^ 2 ≤ (K * (1 + ‖x‖ ^ p)) ^ 2 := by
      rw [← sq_abs (F x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hF_bd x) 2
    have h2 := one_add_pow_sq_le ‖x‖ p
    nlinarith
  have hF_int_n : ∀ n : ℕ, Integrable F (μs n : Measure X) := fun n ↦
    (((integrable_const (1 : ℝ)).add (hint_μs_p n)).const_mul K).mono'
      hF_cont.aestronglyMeasurable (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hF_bd x)
  have hF_int_μ : Integrable F (μ : Measure X) :=
    (((integrable_const (1 : ℝ)).add hint_μ_p).const_mul K).mono'
      hF_cont.aestronglyMeasurable (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hF_bd x)
  let M_all : ℝ := max (max M 0) (∫ x : X, ‖x‖ ^ (2 * p) ∂(μ : Measure X))
  have hM_all_nn : 0 ≤ M_all := (le_max_right M 0).trans (le_max_left _ _)
  let B : ℝ := 2 * K ^ 2 * (1 + M_all)
  have hB_nn : 0 ≤ B := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max 1 (3 * (B + 1) / ε)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBR_lt : B / R < ε / 3 := by
    have hR_ge : 3 * (B + 1) / ε ≤ R := le_max_right _ _
    have h1 : 3 * B < ε * R := by
      have hmul := mul_le_mul_of_nonneg_left hR_ge hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at hmul
      linarith
    rw [div_lt_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  let FR : X →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ max (-R) (min R (F x)))
      (continuous_const.max (continuous_const.min hF_cont)) R
      (fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have hFR_err_n : ∀ n : ℕ,
      |(∫ x : X, F x ∂(μs n : Measure X)) - ∫ x : X, FR x ∂(μs n : Measure X)| ≤ B / R :=
    fun n ↦ by
      rw [← integral_sub (hF_int_n n) (FR.integrable _)]
      have hdom : Integrable (fun x : X ↦ (2 * K ^ 2 * (1 + ‖x‖ ^ (2 * p))) / R)
          (μs n : Measure X) :=
        (((integrable_const (1 : ℝ)).add (hint_μs_2p n)).const_mul (2 * K ^ 2)).div_const R
      calc |(∫ x : X, (F x - FR x) ∂(μs n : Measure X))|
          ≤ ∫ x : X, |F x - FR x| ∂(μs n : Measure X) := abs_integral_le_integral_abs
        _ ≤ ∫ x : X, (2 * K ^ 2 * (1 + ‖x‖ ^ (2 * p))) / R ∂(μs n : Measure X) := by
            refine integral_mono ((hF_int_n n).sub (FR.integrable _)).abs hdom fun x ↦ ?_
            exact (abs_sub_clamp_le_sq_div hR_pos).trans
              (div_le_div_of_nonneg_right (hF_sq x) hR_pos.le)
        _ = (2 * K ^ 2 * (1 + ∫ x : X, ‖x‖ ^ (2 * p) ∂(μs n : Measure X))) / R := by
            rw [integral_div, integral_const_mul, integral_add (integrable_const _) (hint_μs_2p n),
              integral_const, probReal_univ, smul_eq_mul, mul_one]
        _ ≤ B / R := by
            refine div_le_div_of_nonneg_right ?_ hR_pos.le
            have hm_le : (∫ x : X, ‖x‖ ^ (2 * p) ∂(μs n : Measure X)) ≤ M_all :=
              (hM n).trans ((le_max_left M 0).trans (le_max_left _ _))
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hFR_err_μ :
      |(∫ x : X, F x ∂(μ : Measure X)) - ∫ x : X, FR x ∂(μ : Measure X)| ≤ B / R := by
    rw [← integral_sub hF_int_μ (FR.integrable _)]
    have hdom : Integrable (fun x : X ↦ (2 * K ^ 2 * (1 + ‖x‖ ^ (2 * p))) / R) (μ : Measure X) :=
      (((integrable_const (1 : ℝ)).add hint_μ_2p).const_mul (2 * K ^ 2)).div_const R
    calc |(∫ x : X, (F x - FR x) ∂(μ : Measure X))|
        ≤ ∫ x : X, |F x - FR x| ∂(μ : Measure X) := abs_integral_le_integral_abs
      _ ≤ ∫ x : X, (2 * K ^ 2 * (1 + ‖x‖ ^ (2 * p))) / R ∂(μ : Measure X) := by
          refine integral_mono (hF_int_μ.sub (FR.integrable _)).abs hdom fun x ↦ ?_
          exact (abs_sub_clamp_le_sq_div hR_pos).trans
            (div_le_div_of_nonneg_right (hF_sq x) hR_pos.le)
      _ = (2 * K ^ 2 * (1 + ∫ x : X, ‖x‖ ^ (2 * p) ∂(μ : Measure X))) / R := by
          rw [integral_div, integral_const_mul, integral_add (integrable_const _) hint_μ_2p,
            integral_const, probReal_univ, smul_eq_mul, mul_one]
      _ ≤ B / R := by
          refine div_le_div_of_nonneg_right ?_ hR_pos.le
          have hm_le : (∫ x : X, ‖x‖ ^ (2 * p) ∂(μ : Measure X)) ≤ M_all := le_max_right _ _
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hFR_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) FR
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hFR_lim (ε / 3) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hmid : |(∫ x : X, FR x ∂(μs n : Measure X)) - ∫ x : X, FR x ∂(μ : Measure X)| < ε / 3 := by
    simpa [Real.dist_eq] using hN₀ n hn
  rw [Real.dist_eq]
  have htri : |(∫ x : X, F x ∂(μs n : Measure X)) - ∫ x : X, F x ∂(μ : Measure X)| ≤
      |(∫ x : X, F x ∂(μs n : Measure X)) - ∫ x : X, FR x ∂(μs n : Measure X)| +
        |(∫ x : X, FR x ∂(μs n : Measure X)) - ∫ x : X, FR x ∂(μ : Measure X)| +
        |(∫ x : X, F x ∂(μ : Measure X)) - ∫ x : X, FR x ∂(μ : Measure X)| := by
    have hsplit : (∫ x : X, F x ∂(μs n : Measure X)) - ∫ x : X, F x ∂(μ : Measure X) =
        ((∫ x : X, F x ∂(μs n : Measure X)) - ∫ x : X, FR x ∂(μs n : Measure X)) +
          ((∫ x : X, FR x ∂(μs n : Measure X)) - ∫ x : X, FR x ∂(μ : Measure X)) -
          ((∫ x : X, F x ∂(μ : Measure X)) - ∫ x : X, FR x ∂(μ : Measure X)) := by ring
    rw [hsplit]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith [hFR_err_n n, hFR_err_μ]

/-- Weak convergence of `uniformCatalanTreeMeasure n` to `stdBrownianExcursionMeasure`. -/
theorem tendsto_uniformCatalanTreeMeasure :
    Tendsto uniformCatalanTreeMeasure atTop (𝓝 stdBrownianExcursionMeasure) :=
  aldous_catalan_inorderExcursion_limit.1

/-- Uniform `p`-th supremum-norm moment bound for `uniformCatalanTreeMeasure n`. -/
theorem exists_integral_norm_pow_uniformCatalanTreeMeasure_le (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫ e : C(unitInterval, ℝ), ‖e‖ ^ p
        ∂(uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ))) ≤ C :=
  aldous_catalan_inorderExcursion_limit.2 p

/-- **Continuous mapping corollary**: for any continuous functional `F : C(unitInterval, ℝ) → E`
into a Borel space `E`, `(uniformCatalanTreeMeasure n).map F` converges weakly to
`stdBrownianExcursionMeasure.map F` as `n → ∞`. -/
theorem tendsto_map_continuous_uniformCatalanTreeMeasure
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {F : C(unitInterval, ℝ) → E} (hF : Continuous F) :
    Tendsto (fun n : ℕ ↦ (uniformCatalanTreeMeasure n).map F)
      atTop (𝓝 (stdBrownianExcursionMeasure.map F)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ tendsto_uniformCatalanTreeMeasure hF

/-- **Polynomial-growth moment convergence transfer**: for any continuous real-valued functional
`F : C(unitInterval, ℝ) → ℝ` satisfying `∃ C₀ : ℝ, ∃ p : ℕ, ∀ e, |F e| ≤ C₀ * (1 + ‖e‖ ^ p)`,
the discrete expectations `∫ e, F e ∂uniformCatalanTreeMeasure n` converge as `n → ∞` to the
Brownian excursion expectation `∫ e, F e ∂stdBrownianExcursionMeasure`. -/
theorem tendsto_integral_of_continuous_polynomialGrowth
    {F : C(unitInterval, ℝ) → ℝ} (hF : Continuous F)
    (hgrowth : ∃ C₀ : ℝ, ∃ p : ℕ, ∀ e : C(unitInterval, ℝ), |F e| ≤ C₀ * (1 + ‖e‖ ^ p)) :
    Tendsto
      (fun n : ℕ ↦ ∫ e : C(unitInterval, ℝ), F e
        ∂(uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ)))
      atTop
      (𝓝 (∫ e : C(unitInterval, ℝ), F e
        ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)))) := by
  obtain ⟨C₀, p, hp⟩ := hgrowth
  obtain ⟨M, _, hM⟩ := exists_integral_norm_pow_uniformCatalanTreeMeasure_le (2 * p)
  exact tendsto_integral_of_tendsto_and_uniform_norm_pow
    tendsto_uniformCatalanTreeMeasure hF hp
    (fun n ↦ integrable_uniformCatalanTreeMeasure n _)
    (fun n ↦ integrable_uniformCatalanTreeMeasure n _)
    (integrable_norm_pow_stdBrownianExcursionMeasure p)
    (integrable_norm_pow_stdBrownianExcursionMeasure (2 * p))
    hM

/-- Convergence of all integer supremum-norm moments `∫ e, ‖e‖ ^ p ∂uniformCatalanTreeMeasure n`
to `∫ e, ‖e‖ ^ p ∂stdBrownianExcursionMeasure`. -/
theorem tendsto_integral_norm_pow_uniformCatalanTreeMeasure (p : ℕ) :
    Tendsto
      (fun n : ℕ ↦ ∫ e : C(unitInterval, ℝ), ‖e‖ ^ p
        ∂(uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ)))
      atTop
      (𝓝 (∫ e : C(unitInterval, ℝ), ‖e‖ ^ p
        ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)))) := by
  refine tendsto_integral_of_continuous_polynomialGrowth (by fun_prop) ⟨1, p, fun e ↦ ?_⟩
  rw [abs_of_nonneg (pow_nonneg (norm_nonneg e) p), one_mul]
  linarith

/-- Convergence of all integer moments of the doubled excursion area
`2 * ∫ s in (0 : ℝ)..1, e (Set.projIcc 0 1 zero_le_one s)` under `uniformCatalanTreeMeasure n` to
their Brownian excursion counterparts. -/
theorem tendsto_integral_doubledArea_pow_uniformCatalanTreeMeasure (p : ℕ) :
    Tendsto
      (fun n : ℕ ↦ ∫ e : C(unitInterval, ℝ),
        (2 * ∫ s in (0 : ℝ)..1, e (Set.projIcc 0 1 zero_le_one s)) ^ p
        ∂(uniformCatalanTreeMeasure n : Measure C(unitInterval, ℝ)))
      atTop
      (𝓝 (∫ e : C(unitInterval, ℝ),
        (2 * ∫ s in (0 : ℝ)..1, e (Set.projIcc 0 1 zero_le_one s)) ^ p
        ∂(stdBrownianExcursionMeasure : Measure C(unitInterval, ℝ)))) := by
  let A : C(unitInterval, ℝ) → ℝ :=
    fun e ↦ 2 * ∫ s in (0 : ℝ)..1, e (Set.projIcc 0 1 zero_le_one s)
  have hA_eq : ∀ e : C(unitInterval, ℝ), A e = 2 * ∫ s : unitInterval, e s := fun e ↦ by
    dsimp only [A]
    congr 1; symm
    let Ψ : ℝ → ℝ := fun u ↦ e (Set.projIcc 0 1 zero_le_one u)
    have hcoe : (∫ s : unitInterval, e s) = ∫ s : unitInterval, Ψ (s : ℝ) := by
      congr 1; ext s
      exact congrArg e (Set.projIcc_val zero_le_one s).symm
    rw [hcoe]
    exact (unitInterval.measurePreserving_coe.integral_comp
      unitInterval.measurableEmbedding_coe Ψ).trans
      (by rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le zero_le_one])
  have hA_lip : ∀ e₁ e₂ : C(unitInterval, ℝ), |A e₁ - A e₂| ≤ 2 * ‖e₁ - e₂‖ := fun e₁ e₂ ↦ by
    rw [hA_eq, hA_eq, ← mul_sub, ← integral_sub (e₁.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (e₂.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), abs_mul, abs_of_pos two_pos]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    calc |(∫ s : unitInterval, (e₁ s - e₂ s))|
        ≤ ∫ s : unitInterval, |e₁ s - e₂ s| := abs_integral_le_integral_abs
      _ ≤ ∫ _ : unitInterval, ‖e₁ - e₂‖ := by
          refine integral_mono
            ((e₁ - e₂).continuous.abs.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            (integrable_const _) fun s ↦ (e₁ - e₂).norm_coe_le_norm s
      _ = ‖e₁ - e₂‖ := by simp
  have hA_cont : Continuous A :=
    LipschitzWith.of_dist_le_mul (K := 2) (fun e₁ e₂ ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using hA_lip e₁ e₂) |>.continuous
  have hA_bd : ∀ e : C(unitInterval, ℝ), |A e| ≤ 2 * ‖e‖ := fun e ↦ by
    simpa [A] using hA_lip e 0
  refine tendsto_integral_of_continuous_polynomialGrowth (hA_cont.pow p)
    ⟨(2 : ℝ) ^ p, p, fun e ↦ ?_⟩
  rw [abs_pow]
  calc |A e| ^ p
      ≤ (2 * ‖e‖) ^ p := pow_le_pow_left₀ (abs_nonneg _) (hA_bd e) p
    _ = (2 : ℝ) ^ p * ‖e‖ ^ p := mul_pow 2 ‖e‖ p
    _ ≤ (2 : ℝ) ^ p * (1 + ‖e‖ ^ p) :=
        mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (norm_nonneg e) p]) (by positivity)

end ProbabilityTheory
