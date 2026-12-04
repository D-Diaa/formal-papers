module

public import PaperLib.Optimization.MonotoneOperator.ThreeOperatorSplitting
public import PaperLib.Optimization.MonotoneOperator.Yosida
public import PaperLib.Optimization.ScaledRelativeGraph.Classes

/-!
# Linear Convergence of Davis–Yin Three-Operator Splitting

Linear convergence theory of the Davis–Yin three-operator splitting scheme
$T_{\mathrm{DY}}(z) = J_{\gamma A}(2 J_{\gamma B}(z) - z - \gamma C(J_{\gamma B}(z))) + z -
J_{\gamma B}(z)$ on real Hilbert spaces (following Davis and Yin, 2017):

1. **Explicit contraction rates and Lipschitz reciprocals**: dimension-free, operator-independent
   rate functions `MonotoneOperator.davisYinRateLeft`, `MonotoneOperator.davisYinRateRight`, and
   `MonotoneOperator.davisYinCombinedRate` defined for all stepsizes $\gamma \in (0, 2\theta)$
   from the cocoercivity constant $\theta > 0$ of $C$, strong monotonicity constants
   $\mu_A, \mu_B, \mu_C \ge 0$ with $\mu_A + \mu_B + \mu_C > 0$, and extended Lipschitz bounds
   $L_A, L_B \in [0, \infty]$ with $L_A < \infty$ or $L_B < \infty$; together with the extended
   reciprocal `MonotoneOperator.lInv` proving equivalence to the joint condition
   $(\mu_A + \mu_B + \mu_C)(L_A^{-1} + L_B^{-1}) > 0$ when $L_A, L_B > 0$.
2. **Core energy inequality and contraction theorems**: the quadratic energy inequality
   `MonotoneOperator.davisYinOp_energy_ineq`, two-point global contraction and `ContractingWith`
   bounds, fixed-point contraction, and geometric iterate decay rates in the left-Lipschitz,
   right-Lipschitz, and combined regimes (`exists_alpha_davisYinOp_contracting`,
   `norm_iterate_davisYinOp_sub_le`).
3. **Uniqueness and existence of fixed points and zeros**: uniqueness of zeros of $A + B + C$
   under positive total strong monotonicity
   (`subsingleton_zeroSet_opAdd_of_isSetStronglyMonotone`), and existence, uniqueness, and strong
   linear convergence to the fixed point of `davisYinOp A B C γ` and the zero of $A + B + C$.
4. **Base cases and sharpness witnesses**: nontrivial `[Nontrivial H]` witnesses for both the
   left-Lipschitz and right-Lipschitz branches using the convex normal cone $N_{\{0\}}$, and an
   explicit counterexample (`not_contracting_davisYinOp_normalCone_zero`) with
   $A = B = N_{\{0\}}$, $C = \mathrm{Id}$ ($\mu_C = 1$, $\theta = 1$), $\gamma = 1$ showing that
   `davisYinOp A B C 1 = id` and contraction fails for every $\alpha < 1$ when both $A$ and $B$
   are non-Lipschitz.

## Main declarations

Unless prefixed by a root namespace, declarations live in namespace `MonotoneOperator`:

- `lInv`, `lInv_def`, `lInv_top`, `lInv_of_ne_top`, `lInv_nonneg`, `lInv_pos_iff`,
  `add_mul_lInv_pos_iff`
- `davisYinEnergyCoeff`, `davisYinEnergyCoeff_def`, `davisYinEnergyCoeff_nonneg`,
  `davisYinEnergyCoeff_pos`
- `davisYinRateLeft`, `davisYinRateLeft_def`, `davisYinRateLeft_eq`, `davisYinRateLeft_mem_Ioo`
- `davisYinRateRight`, `davisYinRateRight_def`, `davisYinRateRight_eq`,
  `davisYinRateRight_mem_Ioo`
- `davisYinCombinedRate`, `davisYinCombinedRate_def`, `davisYinCombinedRate_of_ne_top`,
  `davisYinCombinedRate_of_eq_top`, `davisYinCombinedRate_mem_Ioo`
- `davisYinOp_energy_ineq`
- `norm_davisYinOp_sub_le_of_isSetLipschitz_left`,
  `contractingWith_davisYinOp_of_isSetLipschitz_left`,
  `contracting_davisYinOp_of_isSetLipschitz_left`, `norm_iterate_davisYinOp_sub_le_left`
- `norm_davisYinOp_sub_le_of_isSetLipschitz_right`,
  `contractingWith_davisYinOp_of_isSetLipschitz_right`,
  `contracting_davisYinOp_of_isSetLipschitz_right`, `norm_iterate_davisYinOp_sub_le_right`
- `norm_davisYinOp_sub_le`, `contractingWith_davisYinOp`, `contracting_davisYinOp`,
  `norm_iterate_davisYinOp_sub_le`, `exists_alpha_davisYinOp_contracting`
- `IsSetStronglyMonotone.opAdd`, `IsSetStronglyMonotone.subsingleton_zeroSet`,
  `subsingleton_zeroSet_opAdd_of_isSetStronglyMonotone`, `subsingleton_fixedPoints_davisYinOp`,
  `existsUnique_fixedPt_davisYinOp`, `tendsto_iterate_davisYinOp`,
  `existsUnique_zeroSet_opAdd_davisYin`
- `davisYinOp_normalCone_zero_eq_id`, `fixedPoints_davisYinOp_normalCone_zero`,
  `not_isSetLipschitz_convexNormalCone_zero`,
  `exists_nontrivial_davisYinLinearConvergence_witness`,
  `exists_nontrivial_davisYinLinearConvergence_right_witness`,
  `not_contracting_davisYinOp_normalCone_zero`,
  `not_contractingWith_davisYinOp_normalCone_zero`
-/

public section

open Filter Set Topology
open scoped InnerProductSpace NNReal ENNReal

namespace MonotoneOperator

/-! ### Extended-Real Lipschitz Reciprocal and Contraction Rates -/

section RateFunctions

/-- Reciprocal of an extended nonnegative Lipschitz constant in `ℝ≥0∞`, taking the value `0` at
`⊤`. -/
noncomputable def lInv (L : ℝ≥0∞) : ℝ := by
  classical exact if L = ⊤ then 0 else L.toReal⁻¹

/-- Definitional unfolding of `MonotoneOperator.lInv`. -/
theorem lInv_def (L : ℝ≥0∞) :
    lInv L = by classical exact if L = ⊤ then 0 else L.toReal⁻¹ := by
  rfl

/-- At `⊤`, the extended reciprocal `MonotoneOperator.lInv` vanishes. -/
@[simp]
theorem lInv_top : lInv ⊤ = 0 := by
  classical simp [lInv_def]

/-- For finite `L : ℝ≥0∞`, `MonotoneOperator.lInv L` equals `L.toReal⁻¹`. -/
theorem lInv_of_ne_top {L : ℝ≥0∞} (hL : L ≠ ⊤) : lInv L = L.toReal⁻¹ := by
  classical simp [lInv_def, hL]

/-- `MonotoneOperator.lInv` is always nonnegative. -/
theorem lInv_nonneg (L : ℝ≥0∞) : 0 ≤ lInv L := by
  by_cases hL : L = ⊤
  · rw [hL, lInv_top]
  · rw [lInv_of_ne_top hL]
    exact inv_nonneg.mpr ENNReal.toReal_nonneg

/-- For strictly positive `L : ℝ≥0∞`, `0 < lInv L` if and only if `L ≠ ⊤`. -/
theorem lInv_pos_iff {L : ℝ≥0∞} (hL0 : 0 < L) : 0 < lInv L ↔ L ≠ ⊤ := by
  constructor
  · intro hpos htop
    rw [htop, lInv_top] at hpos
    exact lt_irrefl 0 hpos
  · intro htop
    rw [lInv_of_ne_top htop]
    exact inv_pos.mpr (ENNReal.toReal_pos hL0.ne' htop)

/-- Equivalence between the positive product condition
$(\mu_A + \mu_B + \mu_C)(L_A^{-1} + L_B^{-1}) > 0$ (for $L_A, L_B > 0$ and
$\mu_A, \mu_B, \mu_C \ge 0$) and simultaneous positive total strong monotonicity together with
finiteness of at least one Lipschitz constant. -/
theorem add_mul_lInv_pos_iff {μ_A μ_B μ_C : ℝ} {L_A L_B : ℝ≥0∞}
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C) (hLA : 0 < L_A) (hLB : 0 < L_B) :
    0 < (μ_A + μ_B + μ_C) * (lInv L_A + lInv L_B) ↔
      0 < μ_A + μ_B + μ_C ∧ (L_A ≠ ⊤ ∨ L_B ≠ ⊤) := by
  have hμ_nn : 0 ≤ μ_A + μ_B + μ_C := by linarith
  have hlA_nn : 0 ≤ lInv L_A := lInv_nonneg L_A
  have hlB_nn : 0 ≤ lInv L_B := lInv_nonneg L_B
  have hl_nn : 0 ≤ lInv L_A + lInv L_B := add_nonneg hlA_nn hlB_nn
  have hmul : 0 < (μ_A + μ_B + μ_C) * (lInv L_A + lInv L_B) ↔
      0 < μ_A + μ_B + μ_C ∧ 0 < lInv L_A + lInv L_B := by
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ mul_pos h1 h2⟩
    rcases eq_or_lt_of_le hμ_nn with h0 | h1
    · rw [← h0, zero_mul] at h
      exact absurd h (lt_irrefl 0)
    · rcases eq_or_lt_of_le hl_nn with h2 | h2
      · rw [← h2, mul_zero] at h
        exact absurd h (lt_irrefl 0)
      · exact ⟨h1, h2⟩
  rw [hmul, ← lInv_pos_iff hLA, ← lInv_pos_iff hLB]
  constructor
  · rintro ⟨hμ, hl⟩
    refine ⟨hμ, ?_⟩
    by_contra hnot
    push Not at hnot
    linarith [le_antisymm hnot.1 hlA_nn, le_antisymm hnot.2 hlB_nn]
  · rintro ⟨hμ, hl | hl⟩
    · exact ⟨hμ, add_pos_of_pos_of_nonneg hl hlB_nn⟩
    · exact ⟨hμ, add_pos_of_nonneg_of_pos hlA_nn hl⟩

/-- Dimension-free energy coefficient $c_{UV}$ appearing in the Davis–Yin squared-norm energy
dissipation bound. -/
noncomputable def davisYinEnergyCoeff (γ θ μ_A μ_B μ_C : ℝ) : ℝ :=
  let δ_C := (2 * θ - γ) / (4 * θ)
  let c_w := (2 * θ - γ) / (2 * θ + γ)
  let p := 2 * γ * (μ_B + δ_C * μ_C)
  let q := 2 * γ * μ_A
  min ((p + min q c_w / 2) / 2) ((q + min p c_w / 2) / 2)

/-- Definitional unfolding of `MonotoneOperator.davisYinEnergyCoeff`. -/
theorem davisYinEnergyCoeff_def (γ θ μ_A μ_B μ_C : ℝ) :
    davisYinEnergyCoeff γ θ μ_A μ_B μ_C =
      let δ_C := (2 * θ - γ) / (4 * θ)
      let c_w := (2 * θ - γ) / (2 * θ + γ)
      let p := 2 * γ * (μ_B + δ_C * μ_C)
      let q := 2 * γ * μ_A
      min ((p + min q c_w / 2) / 2) ((q + min p c_w / 2) / 2) := by
  rfl

/-- Nonnegativity of `MonotoneOperator.davisYinEnergyCoeff` for $\gamma \in [0, 2\theta]$ and
$\mu_A, \mu_B, \mu_C \ge 0$. -/
theorem davisYinEnergyCoeff_nonneg {γ θ μ_A μ_B μ_C : ℝ}
    (hθ : 0 < θ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C) :
    0 ≤ davisYinEnergyCoeff γ θ μ_A μ_B μ_C := by
  rw [davisYinEnergyCoeff_def]
  have hδ : 0 ≤ (2 * θ - γ) / (4 * θ) := div_nonneg (by linarith) (by linarith)
  have hcw : 0 ≤ (2 * θ - γ) / (2 * θ + γ) := div_nonneg (by linarith) (by linarith)
  have hp : 0 ≤ 2 * γ * (μ_B + (2 * θ - γ) / (4 * θ) * μ_C) := by positivity
  have hq : 0 ≤ 2 * γ * μ_A := by positivity
  exact le_min (by linarith [le_min hq hcw]) (by linarith [le_min hp hcw])

/-- Strict positivity of `MonotoneOperator.davisYinEnergyCoeff` for $\gamma \in (0, 2\theta)$,
$\mu_A, \mu_B, \mu_C \ge 0$, and $\mu_A + \mu_B + \mu_C > 0$. -/
theorem davisYinEnergyCoeff_pos {γ θ μ_A μ_B μ_C : ℝ}
    (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C) (hμ : 0 < μ_A + μ_B + μ_C) :
    0 < davisYinEnergyCoeff γ θ μ_A μ_B μ_C := by
  rw [davisYinEnergyCoeff_def]
  have hδ : 0 < (2 * θ - γ) / (4 * θ) := div_pos (by linarith) (by linarith)
  have hcw : 0 < (2 * θ - γ) / (2 * θ + γ) := div_pos (by linarith) (by linarith)
  set p := 2 * γ * (μ_B + (2 * θ - γ) / (4 * θ) * μ_C)
  set q := 2 * γ * μ_A
  have hp_nn : 0 ≤ p := by positivity
  have hq_nn : 0 ≤ q := by positivity
  have hcase : 0 < p ∨ 0 < q := by
    by_cases hA : 0 < μ_A
    · exact Or.inr (by positivity)
    · have hA0 : μ_A = 0 := le_antisymm (not_lt.mp hA) hμA
      have hBC : 0 < μ_B + μ_C := by linarith
      have hpos : 0 < μ_B + (2 * θ - γ) / (4 * θ) * μ_C := by
        rcases lt_or_eq_of_le hμB with hB | hB0
        · linarith [mul_nonneg hδ.le hμC]
        · have hC : 0 < μ_C := by linarith
          linarith [mul_pos hδ hC]
      exact Or.inl (mul_pos (by positivity) hpos)
  rcases hcase with hp_pos | hq_pos
  · exact lt_min (by linarith [le_min hq_nn hcw.le]) (by linarith [lt_min hp_pos hcw])
  · exact lt_min (by linarith [lt_min hq_pos hcw]) (by linarith [le_min hp_nn hcw.le])

/-- Dimension-free contraction rate of Davis–Yin splitting when the first operator $A$ is
$L_A$-Lipschitz. -/
noncomputable def davisYinRateLeft (γ θ μ_A μ_B μ_C L_A : ℝ) : ℝ :=
  let δ_C := (2 * θ - γ) / (4 * θ)
  let c_w := (2 * θ - γ) / (2 * θ + γ)
  let p := 2 * γ * (μ_B + δ_C * μ_C)
  let q := 2 * γ * μ_A
  let c_UV := min ((p + min q c_w / 2) / 2) ((q + min p c_w / 2) / 2)
  let M_A := 2 * ((2 + γ / θ) ^ 2 + (1 + γ * L_A) ^ 2)
  let κ := min (c_UV / M_A) (1 / 2)
  Real.sqrt (1 - κ)

/-- Definitional unfolding of `MonotoneOperator.davisYinRateLeft`. -/
theorem davisYinRateLeft_def (γ θ μ_A μ_B μ_C L_A : ℝ) :
    davisYinRateLeft γ θ μ_A μ_B μ_C L_A =
      let δ_C := (2 * θ - γ) / (4 * θ)
      let c_w := (2 * θ - γ) / (2 * θ + γ)
      let p := 2 * γ * (μ_B + δ_C * μ_C)
      let q := 2 * γ * μ_A
      let c_UV := min ((p + min q c_w / 2) / 2) ((q + min p c_w / 2) / 2)
      let M_A := 2 * ((2 + γ / θ) ^ 2 + (1 + γ * L_A) ^ 2)
      Real.sqrt (1 - min (c_UV / M_A) (1 / 2)) := by
  rfl

/-- Formula for `MonotoneOperator.davisYinRateLeft` in terms of `davisYinEnergyCoeff`. -/
theorem davisYinRateLeft_eq (γ θ μ_A μ_B μ_C L_A : ℝ) :
    davisYinRateLeft γ θ μ_A μ_B μ_C L_A =
      Real.sqrt (1 - min (davisYinEnergyCoeff γ θ μ_A μ_B μ_C /
        (2 * ((2 + γ / θ) ^ 2 + (1 + γ * L_A) ^ 2))) (1 / 2)) := by
  rfl

/-- Dimension-free contraction rate of Davis–Yin splitting when the second operator $B$ is
$L_B$-Lipschitz. -/
noncomputable def davisYinRateRight (γ θ μ_A μ_B μ_C L_B : ℝ) : ℝ :=
  let δ_C := (2 * θ - γ) / (4 * θ)
  let c_w := (2 * θ - γ) / (2 * θ + γ)
  let p := 2 * γ * (μ_B + δ_C * μ_C)
  let q := 2 * γ * μ_A
  let c_UV := min ((p + min q c_w / 2) / 2) ((q + min p c_w / 2) / 2)
  let M_B := (1 + γ * L_B) ^ 2
  let κ := min (c_UV / M_B) (1 / 2)
  Real.sqrt (1 - κ)

/-- Definitional unfolding of `MonotoneOperator.davisYinRateRight`. -/
theorem davisYinRateRight_def (γ θ μ_A μ_B μ_C L_B : ℝ) :
    davisYinRateRight γ θ μ_A μ_B μ_C L_B =
      let δ_C := (2 * θ - γ) / (4 * θ)
      let c_w := (2 * θ - γ) / (2 * θ + γ)
      let p := 2 * γ * (μ_B + δ_C * μ_C)
      let q := 2 * γ * μ_A
      let c_UV := min ((p + min q c_w / 2) / 2) ((q + min p c_w / 2) / 2)
      let M_B := (1 + γ * L_B) ^ 2
      Real.sqrt (1 - min (c_UV / M_B) (1 / 2)) := by
  rfl

/-- Formula for `MonotoneOperator.davisYinRateRight` in terms of `davisYinEnergyCoeff`. -/
theorem davisYinRateRight_eq (γ θ μ_A μ_B μ_C L_B : ℝ) :
    davisYinRateRight γ θ μ_A μ_B μ_C L_B =
      Real.sqrt (1 - min (davisYinEnergyCoeff γ θ μ_A μ_B μ_C / (1 + γ * L_B) ^ 2) (1 / 2)) := by
  rfl

/-- Combined contraction rate of Davis–Yin splitting for extended Lipschitz constants
$L_A, L_B \in [0, \infty]$. -/
noncomputable def davisYinCombinedRate (γ θ μ_A μ_B μ_C : ℝ) (L_A L_B : ℝ≥0∞) : ℝ := by
  classical
  exact if L_A ≠ ⊤ then davisYinRateLeft γ θ μ_A μ_B μ_C L_A.toReal
    else davisYinRateRight γ θ μ_A μ_B μ_C L_B.toReal

/-- Definitional unfolding of `MonotoneOperator.davisYinCombinedRate`. -/
theorem davisYinCombinedRate_def (γ θ μ_A μ_B μ_C : ℝ) (L_A L_B : ℝ≥0∞) :
    davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B = by
      classical
      exact if L_A ≠ ⊤ then davisYinRateLeft γ θ μ_A μ_B μ_C L_A.toReal
        else davisYinRateRight γ θ μ_A μ_B μ_C L_B.toReal := by
  rfl

/-- Evaluation of `MonotoneOperator.davisYinCombinedRate` when $L_A < \infty$. -/
theorem davisYinCombinedRate_of_ne_top {γ θ μ_A μ_B μ_C : ℝ} {L_A L_B : ℝ≥0∞}
    (hLA : L_A ≠ ⊤) :
    davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B =
      davisYinRateLeft γ θ μ_A μ_B μ_C L_A.toReal := by
  classical simp [davisYinCombinedRate_def, hLA]

/-- Evaluation of `MonotoneOperator.davisYinCombinedRate` when $L_A = \infty$. -/
@[simp]
theorem davisYinCombinedRate_of_eq_top (γ θ μ_A μ_B μ_C : ℝ) (L_B : ℝ≥0∞) :
    davisYinCombinedRate γ θ μ_A μ_B μ_C ⊤ L_B =
      davisYinRateRight γ θ μ_A μ_B μ_C L_B.toReal := by
  classical simp [davisYinCombinedRate_def]

private lemma sqrt_one_sub_min_mem_Ioo {c M : ℝ} (hc : 0 < c) (hM : 0 < M) :
    Real.sqrt (1 - min (c / M) (1 / 2)) ∈ Set.Ioo (0 : ℝ) 1 := by
  set κ := min (c / M) (1 / 2)
  have hκ_pos : 0 < κ := lt_min (div_pos hc hM) (by norm_num)
  have hκ_le : κ ≤ 1 / 2 := min_le_right _ _
  have h1κ_pos : 0 < 1 - κ := by linarith
  have h1κ_lt : 1 - κ < 1 := by linarith
  refine ⟨Real.sqrt_pos.mpr h1κ_pos, ?_⟩
  exact Real.sqrt_lt' (by norm_num) |>.mpr (by simpa using h1κ_lt)

/-- Strict contraction membership `davisYinRateLeft ... ∈ Set.Ioo 0 1`. -/
theorem davisYinRateLeft_mem_Ioo {γ θ μ_A μ_B μ_C L_A : ℝ}
    (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C)
    (hμ : 0 < μ_A + μ_B + μ_C) (hLA : 0 ≤ L_A) :
    davisYinRateLeft γ θ μ_A μ_B μ_C L_A ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [davisYinRateLeft_eq]
  have hc := davisYinEnergyCoeff_pos hθ hγ0 hγ1 hμA hμB hμC hμ
  have h1 : 0 < 2 + γ / θ := by positivity
  have h2 : 0 ≤ 1 + γ * L_A := by positivity
  have hM : 0 < 2 * ((2 + γ / θ) ^ 2 + (1 + γ * L_A) ^ 2) := by positivity
  exact sqrt_one_sub_min_mem_Ioo hc hM

/-- Strict contraction membership `davisYinRateRight ... ∈ Set.Ioo 0 1`. -/
theorem davisYinRateRight_mem_Ioo {γ θ μ_A μ_B μ_C L_B : ℝ}
    (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C)
    (hμ : 0 < μ_A + μ_B + μ_C) (hLB : 0 ≤ L_B) :
    davisYinRateRight γ θ μ_A μ_B μ_C L_B ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [davisYinRateRight_eq]
  have hc := davisYinEnergyCoeff_pos hθ hγ0 hγ1 hμA hμB hμC hμ
  have h1 : 0 < 1 + γ * L_B := by linarith [mul_nonneg hγ0.le hLB]
  have hM : 0 < (1 + γ * L_B) ^ 2 := sq_pos_of_pos h1
  exact sqrt_one_sub_min_mem_Ioo hc hM

/-- Strict contraction membership `davisYinCombinedRate ... ∈ Set.Ioo 0 1`. -/
theorem davisYinCombinedRate_mem_Ioo {γ θ μ_A μ_B μ_C : ℝ} {L_A L_B : ℝ≥0∞}
    (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C)
    (hμ : 0 < μ_A + μ_B + μ_C) (hL : L_A ≠ ⊤ ∨ L_B ≠ ⊤) :
    davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B ∈ Set.Ioo (0 : ℝ) 1 := by
  by_cases hLA : L_A ≠ ⊤
  · rw [davisYinCombinedRate_of_ne_top hLA]
    exact davisYinRateLeft_mem_Ioo hθ hγ0 hγ1 hμA hμB hμC hμ ENNReal.toReal_nonneg
  · have hLA_top : L_A = ⊤ := not_not.mp hLA
    subst hLA_top
    rw [davisYinCombinedRate_of_eq_top]
    exact davisYinRateRight_mem_Ioo hθ hγ0 hγ1 hμA hμB hμC hμ ENNReal.toReal_nonneg

end RateFunctions

/-! ### Core Energy Inequality and Contraction Theorems -/

section ContractionTheory

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans ((sq_le_sq.mp h).trans_eq (abs_of_nonneg hb))

private lemma norm_sq_le_two_mul_add_two_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v : H) :
    ‖u‖ ^ 2 ≤ 2 * ‖u - v‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := sq_nonneg ‖u - (2 : ℝ) • v‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_ofNat, mul_pow] at h
  rw [norm_sub_sq_real]
  linarith

private lemma norm_sub_sq_le_two_mul_add_two_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v : H) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h := sq_nonneg ‖u + v‖
  rw [norm_add_sq_real] at h
  rw [norm_sub_sq_real]
  linarith

private lemma davisYinOp_sub_norm_sq_identity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (A B : H → Set H) (C : H → H) {γ : ℝ} (hγ : 0 < γ) (x y : H) :
    let xB1 := resolvent B γ x
    let xB2 := resolvent B γ y
    let xA1 := resolvent A γ ((2 : ℝ) • xB1 - x - γ • C xB1)
    let xA2 := resolvent A γ ((2 : ℝ) • xB2 - y - γ • C xB2)
    let ΔxB := xB1 - xB2
    let ΔxA := xA1 - xA2
    let ΔuB := yosidaApprox B γ x - yosidaApprox B γ y
    let ΔuA := yosidaApprox A γ ((2 : ℝ) • xB1 - x - γ • C xB1) -
      yosidaApprox A γ ((2 : ℝ) • xB2 - y - γ • C xB2)
    let ΔC := C xB1 - C xB2
    let r := ΔxB - ΔxA
    ‖x - y‖ ^ 2 - ‖davisYinOp A B C γ x - davisYinOp A B C γ y‖ ^ 2 =
      2 * γ * ⟪ΔxB, ΔuB⟫_ℝ + 2 * γ * ⟪ΔxA, ΔuA⟫_ℝ + 2 * γ * ⟪ΔxB, ΔC⟫_ℝ -
        2 * γ * ⟪r, ΔC⟫_ℝ + ‖r‖ ^ 2 := by
  intro xB1 xB2 xA1 xA2 ΔxB ΔxA ΔuB ΔuA ΔC r
  have hγuB : γ • ΔuB = (x - y) - ΔxB := by
    simp only [ΔuB, yosidaApprox_apply, ← smul_sub, smul_inv_smul₀ hγ.ne', ΔxB, xB1, xB2]
    abel
  have hγuA : γ • ΔuA = (2 : ℝ) • ΔxB - (x - y) - γ • ΔC - ΔxA := by
    simp only [ΔuA, yosidaApprox_apply, ← smul_sub, smul_inv_smul₀ hγ.ne',
      ΔxA, ΔxB, ΔC, xA1, xA2, xB1, xB2]
    rw [smul_sub, smul_sub]
    abel
  have hT : davisYinOp A B C γ x - davisYinOp A B C γ y = (x - y) - r := by
    simp only [davisYinOp_apply, r, ΔxB, ΔxA, xB1, xB2, xA1, xA2]
    abel
  have hB_in : 2 * γ * ⟪ΔxB, ΔuB⟫_ℝ = 2 * ⟪ΔxB, x - y⟫_ℝ - 2 * ‖ΔxB‖ ^ 2 := by
    have h := congrArg (2 * ·) (by
      rw [← real_inner_smul_right, hγuB, inner_sub_right, real_inner_self_eq_norm_sq] :
      γ * ⟪ΔxB, ΔuB⟫_ℝ = ⟪ΔxB, x - y⟫_ℝ - ‖ΔxB‖ ^ 2)
    linarith
  have hA_in : 2 * γ * ⟪ΔxA, ΔuA⟫_ℝ =
      4 * ⟪ΔxA, ΔxB⟫_ℝ - 2 * ⟪ΔxA, x - y⟫_ℝ - 2 * γ * ⟪ΔxA, ΔC⟫_ℝ - 2 * ‖ΔxA‖ ^ 2 := by
    have h := congrArg (2 * ·) (by
      rw [← real_inner_smul_right, hγuA, inner_sub_right, inner_sub_right, inner_sub_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq] :
      γ * ⟪ΔxA, ΔuA⟫_ℝ =
        2 * ⟪ΔxA, ΔxB⟫_ℝ - ⟪ΔxA, x - y⟫_ℝ - γ * ⟪ΔxA, ΔC⟫_ℝ - ‖ΔxA‖ ^ 2)
    linarith
  have hr_sq : ‖r‖ ^ 2 = ‖ΔxB‖ ^ 2 - 2 * ⟪ΔxB, ΔxA⟫_ℝ + ‖ΔxA‖ ^ 2 := by
    rw [show r = ΔxB - ΔxA from rfl, norm_sub_sq_real]
  have hAC : ⟪ΔxA, ΔC⟫_ℝ = ⟪ΔxB, ΔC⟫_ℝ - ⟪r, ΔC⟫_ℝ := by
    rw [show ΔxA = ΔxB - r by simp only [r]; abel, inner_sub_left]
  have hsub_in : ⟪ΔxB, x - y⟫_ℝ - ⟪ΔxA, x - y⟫_ℝ = ⟪r, x - y⟫_ℝ := by
    rw [← inner_sub_left]
  have hT_sq : ‖x - y‖ ^ 2 - ‖davisYinOp A B C γ x - davisYinOp A B C γ y‖ ^ 2 =
      2 * ⟪r, x - y⟫_ℝ - ‖r‖ ^ 2 := by
    rw [hT, norm_sub_sq_real (x - y) r, real_inner_comm (x - y) r]
    ring
  rw [hT_sq, hB_in, hA_in, hAC, hr_sq, real_inner_comm ΔxA ΔxB, ← hsub_in]
  ring

private lemma davisYinOp_cocoercive_cross_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {C : H → H} {γ θ μ_C : ℝ}
    (hC : IsCocoercive θ C) (hCs : IsStronglyMonotoneOperator μ_C C)
    (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (u v r : H) :
    2 * γ * ((2 * θ - γ) / (4 * θ) * μ_C) * ‖u - v‖ ^ 2 +
        (2 * θ - γ) / (2 * θ + γ) * ‖r‖ ^ 2 ≤
      2 * γ * ⟪u - v, C u - C v⟫_ℝ - 2 * γ * ⟪r, C u - C v⟫_ℝ + ‖r‖ ^ 2 := by
  set δ_C := (2 * θ - γ) / (4 * θ)
  set c_w := (2 * θ - γ) / (2 * θ + γ)
  have hden : 0 < 2 * θ + γ := by linarith
  have hδ : 0 < δ_C := div_pos (by linarith) (by linarith)
  have h1δ : 1 - δ_C = (2 * θ + γ) / (4 * θ) := by
    dsimp only [δ_C]; field_simp [hθ.ne']; ring
  have h1δ_pos : 0 < 1 - δ_C := by
    rw [h1δ]; exact div_pos hden (by linarith)
  have hc_coeff : 2 * γ * (1 - δ_C) * θ = γ * (2 * θ + γ) / 2 := by
    rw [h1δ]; field_simp [hθ.ne']; ring
  have h1cw : 1 - c_w = 2 * γ / (2 * θ + γ) := by
    dsimp only [c_w]; field_simp [hden.ne']; ring
  have hstrong : 2 * γ * δ_C * μ_C * ‖u - v‖ ^ 2 ≤ 2 * γ * δ_C * ⟪u - v, C u - C v⟫_ℝ := by
    have hcs := hCs u v
    rw [real_inner_comm] at hcs
    have h := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * γ * δ_C)
    linarith
  have hcoc : γ * (2 * θ + γ) / 2 * ‖C u - C v‖ ^ 2 ≤
      2 * γ * (1 - δ_C) * ⟪u - v, C u - C v⟫_ℝ := by
    have hc := hC u v
    rw [real_inner_comm] at hc
    have h := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * γ * (1 - δ_C))
    rwa [← mul_assoc, hc_coeff] at h
  set a := Real.sqrt (2 * γ / (2 * θ + γ))
  set b := Real.sqrt (γ * (2 * θ + γ) / 2)
  have ha_sq : a ^ 2 = 1 - c_w := by
    dsimp only [a]; rw [h1cw, Real.sq_sqrt (by positivity)]
  have hb_sq : b ^ 2 = γ * (2 * θ + γ) / 2 := by
    dsimp only [b]; rw [Real.sq_sqrt (by positivity)]
  have hab : a * b = γ := by
    dsimp only [a, b]
    rw [← Real.sqrt_mul (by positivity),
      show (2 * γ / (2 * θ + γ)) * (γ * (2 * θ + γ) / 2) = γ ^ 2 by
        field_simp [hden.ne'],
      Real.sqrt_sq hγ0.le]
  have hsq : 0 ≤ ‖a • r - b • (C u - C v)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
    real_inner_smul_left, real_inner_smul_right, ha_sq, hb_sq] at hsq
  have hcross : 2 * (a * (b * ⟪r, C u - C v⟫_ℝ)) = 2 * γ * ⟪r, C u - C v⟫_ℝ := by
    calc 2 * (a * (b * ⟪r, C u - C v⟫_ℝ)) = 2 * (a * b) * ⟪r, C u - C v⟫_ℝ := by ring
      _ = 2 * γ * ⟪r, C u - C v⟫_ℝ := by rw [hab]
  rw [hcross] at hsq
  have hsplit : 2 * γ * ⟪u - v, C u - C v⟫_ℝ =
      2 * γ * δ_C * ⟪u - v, C u - C v⟫_ℝ + 2 * γ * (1 - δ_C) * ⟪u - v, C u - C v⟫_ℝ := by ring
  linarith

private lemma energyCoeff_mul_sum_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p q c_w : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hcw : 0 ≤ c_w)
    (u v : H) :
    min ((p + min q c_w / 2) / 2) ((q + min p c_w / 2) / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤
      p * ‖u‖ ^ 2 + q * ‖v‖ ^ 2 + c_w * ‖u - v‖ ^ 2 := by
  set c_UV := min ((p + min q c_w / 2) / 2) ((q + min p c_w / 2) / 2)
  have hu_tri : ‖u‖ ^ 2 ≤ 2 * ‖u - v‖ ^ 2 + 2 * ‖v‖ ^ 2 := norm_sq_le_two_mul_add_two_mul u v
  have hv_tri : ‖v‖ ^ 2 ≤ 2 * ‖u - v‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    simpa only [norm_sub_rev v u] using norm_sq_le_two_mul_add_two_mul v u
  have h1 : (min q c_w / 2) * ‖u‖ ^ 2 ≤ q * ‖v‖ ^ 2 + c_w * ‖u - v‖ ^ 2 := by
    have hm : 0 ≤ min q c_w := le_min hq hcw
    have hmul : min q c_w * ‖u‖ ^ 2 ≤ min q c_w * (2 * ‖u - v‖ ^ 2 + 2 * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hu_tri hm
    have hle1 : min q c_w * ‖v‖ ^ 2 ≤ q * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have hle2 : min q c_w * ‖u - v‖ ^ 2 ≤ c_w * ‖u - v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith
  have h2 : (min p c_w / 2) * ‖v‖ ^ 2 ≤ p * ‖u‖ ^ 2 + c_w * ‖u - v‖ ^ 2 := by
    have hm : 0 ≤ min p c_w := le_min hp hcw
    have hmul : min p c_w * ‖v‖ ^ 2 ≤ min p c_w * (2 * ‖u - v‖ ^ 2 + 2 * ‖u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hv_tri hm
    have hle1 : min p c_w * ‖u‖ ^ 2 ≤ p * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have hle2 : min p c_w * ‖u - v‖ ^ 2 ≤ c_w * ‖u - v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith
  have hcu : c_UV * ‖u‖ ^ 2 ≤ (p + min q c_w / 2) / 2 * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have hcv : c_UV * ‖v‖ ^ 2 ≤ (q + min p c_w / 2) / 2 * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  linarith

/-- **Davis–Yin energy dissipation inequality**: for maximally monotone $A, B$,
$\theta$-cocoercive and $\mu_C$-strongly monotone $C$, $\mu_A$-strongly monotone $A$,
$\mu_B$-strongly monotone $B$, and $\gamma \in (0, 2\theta)$,
$$\|T_{\mathrm{DY}}(x) - T_{\mathrm{DY}}(y)\|^2
  + c_{UV} \bigl(\|J_{\gamma B}(x) - J_{\gamma B}(y)\|^2
    + \|u_A(x) - u_A(y)\|^2\bigr) \le \|x - y\|^2,$$
where $u_A(x) = J_{\gamma A}(2 J_{\gamma B}(x) - x - \gamma C(J_{\gamma B}(x)))$. -/
theorem davisYinOp_energy_ineq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A B : H → Set H} {C : H → H} {γ θ μ_A μ_B μ_C : ℝ}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C) (x y : H) :
    ‖davisYinOp A B C γ x - davisYinOp A B C γ y‖ ^ 2 +
        davisYinEnergyCoeff γ θ μ_A μ_B μ_C *
          (‖resolvent B γ x - resolvent B γ y‖ ^ 2 +
            ‖resolvent A γ ((2 : ℝ) • resolvent B γ x - x - γ • C (resolvent B γ x)) -
              resolvent A γ ((2 : ℝ) • resolvent B γ y - y - γ • C (resolvent B γ y))‖ ^ 2) ≤
      ‖x - y‖ ^ 2 := by
  set xB1 := resolvent B γ x
  set xB2 := resolvent B γ y
  set y1 := (2 : ℝ) • xB1 - x - γ • C xB1
  set y2 := (2 : ℝ) • xB2 - y - γ • C xB2
  set xA1 := resolvent A γ y1
  set xA2 := resolvent A γ y2
  set uB1 := yosidaApprox B γ x
  set uB2 := yosidaApprox B γ y
  set uA1 := yosidaApprox A γ y1
  set uA2 := yosidaApprox A γ y2
  have hid := davisYinOp_sub_norm_sq_identity A B C hγ0 x y
  dsimp only at hid
  have hB_str : 2 * γ * μ_B * ‖xB1 - xB2‖ ^ 2 ≤ 2 * γ * ⟪xB1 - xB2, uB1 - uB2⟫_ℝ := by
    have h := hBs (yosidaApprox_mem_resolvent hB hγ0 x) (yosidaApprox_mem_resolvent hB hγ0 y)
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * γ)
    linarith
  have hA_str : 2 * γ * μ_A * ‖xA1 - xA2‖ ^ 2 ≤ 2 * γ * ⟪xA1 - xA2, uA1 - uA2⟫_ℝ := by
    have h := hAs (yosidaApprox_mem_resolvent hA hγ0 y1) (yosidaApprox_mem_resolvent hA hγ0 y2)
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * γ)
    linarith
  have hC_bd := davisYinOp_cocoercive_cross_bound hC hCs hθ hγ0 hγ1 xB1 xB2
    ((xB1 - xB2) - (xA1 - xA2))
  have hquad : 2 * γ * (μ_B + (2 * θ - γ) / (4 * θ) * μ_C) * ‖xB1 - xB2‖ ^ 2 +
        2 * γ * μ_A * ‖xA1 - xA2‖ ^ 2 +
        (2 * θ - γ) / (2 * θ + γ) * ‖(xB1 - xB2) - (xA1 - xA2)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 - ‖davisYinOp A B C γ x - davisYinOp A B C γ y‖ ^ 2 := by
    rw [hid]
    linarith
  have hδ : 0 ≤ (2 * θ - γ) / (4 * θ) := div_nonneg (by linarith) (by linarith)
  have hcw : 0 ≤ (2 * θ - γ) / (2 * θ + γ) := div_nonneg (by linarith) (by linarith)
  have hp : 0 ≤ 2 * γ * (μ_B + (2 * θ - γ) / (4 * θ) * μ_C) := by positivity
  have hq : 0 ≤ 2 * γ * μ_A := by positivity
  have hcUV := energyCoeff_mul_sum_sq_le hp hq hcw (xB1 - xB2) (xA1 - xA2)
  rw [davisYinEnergyCoeff_def]
  dsimp only
  linarith

private lemma davisYinOp_norm_sub_le_left_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H → Set H} {C : H → H}
    {γ θ μ_A μ_B μ_C L_A : ℝ}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLA0 : 0 ≤ L_A) (hLA : IsSetLipschitz L_A A) (x y : H) :
    ‖davisYinOp A B C γ x - davisYinOp A B C γ y‖ ≤
      davisYinRateLeft γ θ μ_A μ_B μ_C L_A * ‖x - y‖ := by
  set xB1 := resolvent B γ x
  set xB2 := resolvent B γ y
  set y1 := (2 : ℝ) • xB1 - x - γ • C xB1
  set y2 := (2 : ℝ) • xB2 - y - γ • C xB2
  set xA1 := resolvent A γ y1
  set xA2 := resolvent A γ y2
  set uA1 := yosidaApprox A γ y1
  set uA2 := yosidaApprox A γ y2
  have henergy := davisYinOp_energy_ineq hA hB hC hθ hγ0 hγ1 hμA hμB hμC hAs hBs hCs x y
  have hsplit_xy : x - y = ((2 : ℝ) • (xB1 - xB2) - γ • (C xB1 - C xB2)) -
      ((xA1 - xA2) + γ • (uA1 - uA2)) := by
    simp only [uA1, uA2, yosidaApprox_apply, ← smul_sub, smul_inv_smul₀ hγ0.ne', y1, y2]
    rw [smul_sub, smul_sub]
    abel
  have hnorm_p1 : ‖(2 : ℝ) • (xB1 - xB2) - γ • (C xB1 - C xB2)‖ ≤
      (2 + γ / θ) * ‖xB1 - xB2‖ := by
    have hC_lip := hC.norm_sub_le hθ xB1 xB2
    calc ‖(2 : ℝ) • (xB1 - xB2) - γ • (C xB1 - C xB2)‖
        ≤ ‖(2 : ℝ) • (xB1 - xB2)‖ + ‖γ • (C xB1 - C xB2)‖ := norm_sub_le _ _
      _ = 2 * ‖xB1 - xB2‖ + γ * ‖C xB1 - C xB2‖ := by
          rw [norm_smul, Real.norm_ofNat, norm_smul, Real.norm_of_nonneg hγ0.le]
      _ ≤ 2 * ‖xB1 - xB2‖ + γ * (θ⁻¹ * ‖xB1 - xB2‖) := by gcongr
      _ = (2 + γ / θ) * ‖xB1 - xB2‖ := by rw [div_eq_mul_inv]; ring
  have hnorm_p2 : ‖(xA1 - xA2) + γ • (uA1 - uA2)‖ ≤ (1 + γ * L_A) * ‖xA1 - xA2‖ := by
    have huA_lip := hLA (yosidaApprox_mem_resolvent hA hγ0 y1)
      (yosidaApprox_mem_resolvent hA hγ0 y2)
    calc ‖(xA1 - xA2) + γ • (uA1 - uA2)‖
        ≤ ‖xA1 - xA2‖ + ‖γ • (uA1 - uA2)‖ := norm_add_le _ _
      _ = ‖xA1 - xA2‖ + γ * ‖uA1 - uA2‖ := by
          rw [norm_smul, Real.norm_of_nonneg hγ0.le]
      _ ≤ ‖xA1 - xA2‖ + γ * (L_A * ‖xA1 - xA2‖) := by gcongr
      _ = (1 + γ * L_A) * ‖xA1 - xA2‖ := by ring
  set M_A := 2 * ((2 + γ / θ) ^ 2 + (1 + γ * L_A) ^ 2)
  have hM_A_pos : 0 < M_A := by
    have h1 : 0 < 2 + γ / θ := by positivity
    have h2 : 0 ≤ 1 + γ * L_A := by positivity
    dsimp only [M_A]
    positivity
  have hsq1 : ‖(2 : ℝ) • (xB1 - xB2) - γ • (C xB1 - C xB2)‖ ^ 2 ≤
      (2 + γ / θ) ^ 2 * ‖xB1 - xB2‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_p1 2
  have hsq2 : ‖(xA1 - xA2) + γ • (uA1 - uA2)‖ ^ 2 ≤
      (1 + γ * L_A) ^ 2 * ‖xA1 - xA2‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_p2 2
  have hxy_sq : ‖x - y‖ ^ 2 ≤ M_A * (‖xB1 - xB2‖ ^ 2 + ‖xA1 - xA2‖ ^ 2) := by
    have htri := norm_sub_sq_le_two_mul_add_two_mul
      ((2 : ℝ) • (xB1 - xB2) - γ • (C xB1 - C xB2)) ((xA1 - xA2) + γ • (uA1 - uA2))
    rw [← hsplit_xy] at htri
    have h1 : (2 + γ / θ) ^ 2 * ‖xB1 - xB2‖ ^ 2 ≤
        ((2 + γ / θ) ^ 2 + (1 + γ * L_A) ^ 2) * ‖xB1 - xB2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
    have h2 : (1 + γ * L_A) ^ 2 * ‖xA1 - xA2‖ ^ 2 ≤
        ((2 + γ / θ) ^ 2 + (1 + γ * L_A) ^ 2) * ‖xA1 - xA2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
    dsimp only [M_A]
    linarith
  set c_UV := davisYinEnergyCoeff γ θ μ_A μ_B μ_C
  have hc_nn : 0 ≤ c_UV := davisYinEnergyCoeff_nonneg hθ hγ0.le hγ1.le hμA hμB hμC
  have hdiv_le : c_UV / M_A * ‖x - y‖ ^ 2 ≤ c_UV * (‖xB1 - xB2‖ ^ 2 + ‖xA1 - xA2‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hxy_sq (div_nonneg hc_nn hM_A_pos.le)
    rwa [← mul_assoc, div_mul_cancel₀ _ hM_A_pos.ne'] at hmul
  set κ := min (c_UV / M_A) (1 / 2)
  have hκ_le : κ ≤ c_UV / M_A := min_le_left _ _
  have hκ_half : κ ≤ 1 / 2 := min_le_right _ _
  have hT_sq : ‖davisYinOp A B C γ x - davisYinOp A B C γ y‖ ^ 2 ≤ (1 - κ) * ‖x - y‖ ^ 2 := by
    have h1 : κ * ‖x - y‖ ^ 2 ≤ c_UV / M_A * ‖x - y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hκ_le (sq_nonneg _)
    linarith
  rw [davisYinRateLeft_eq]
  have h1κ_nn : 0 ≤ 1 - κ := by linarith
  refine le_of_sq_le_sq_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
  rw [mul_pow, Real.sq_sqrt h1κ_nn]
  exact hT_sq

private lemma davisYinOp_norm_sub_le_right_aux {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A B : H → Set H} {C : H → H}
    {γ θ μ_A μ_B μ_C L_B : ℝ}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLB0 : 0 ≤ L_B) (hLB : IsSetLipschitz L_B B) (x y : H) :
    ‖davisYinOp A B C γ x - davisYinOp A B C γ y‖ ≤
      davisYinRateRight γ θ μ_A μ_B μ_C L_B * ‖x - y‖ := by
  set xB1 := resolvent B γ x
  set xB2 := resolvent B γ y
  set uB1 := yosidaApprox B γ x
  set uB2 := yosidaApprox B γ y
  have henergy := davisYinOp_energy_ineq hA hB hC hθ hγ0 hγ1 hμA hμB hμC hAs hBs hCs x y
  have hsplit_xy : x - y = (xB1 - xB2) + γ • (uB1 - uB2) := by
    simp only [uB1, uB2, yosidaApprox_apply, ← smul_sub, smul_inv_smul₀ hγ0.ne', xB1, xB2]
    abel
  have hnorm_xy : ‖x - y‖ ≤ (1 + γ * L_B) * ‖xB1 - xB2‖ := by
    have huB_lip := hLB (yosidaApprox_mem_resolvent hB hγ0 x)
      (yosidaApprox_mem_resolvent hB hγ0 y)
    calc ‖x - y‖ = ‖(xB1 - xB2) + γ • (uB1 - uB2)‖ := by rw [hsplit_xy]
      _ ≤ ‖xB1 - xB2‖ + ‖γ • (uB1 - uB2)‖ := norm_add_le _ _
      _ = ‖xB1 - xB2‖ + γ * ‖uB1 - uB2‖ := by rw [norm_smul, Real.norm_of_nonneg hγ0.le]
      _ ≤ ‖xB1 - xB2‖ + γ * (L_B * ‖xB1 - xB2‖) := by gcongr
      _ = (1 + γ * L_B) * ‖xB1 - xB2‖ := by ring
  set M_B := (1 + γ * L_B) ^ 2
  have hM_B_pos : 0 < M_B := sq_pos_of_pos (by linarith [mul_nonneg hγ0.le hLB0])
  have hxy_sq : ‖x - y‖ ^ 2 ≤
      M_B * (‖xB1 - xB2‖ ^ 2 +
        ‖resolvent A γ ((2 : ℝ) • xB1 - x - γ • C xB1) -
          resolvent A γ ((2 : ℝ) • xB2 - y - γ • C xB2)‖ ^ 2) := by
    have hsq : ‖x - y‖ ^ 2 ≤ M_B * ‖xB1 - xB2‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm_xy 2
    exact hsq.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hM_B_pos.le)
  set c_UV := davisYinEnergyCoeff γ θ μ_A μ_B μ_C
  have hc_nn : 0 ≤ c_UV := davisYinEnergyCoeff_nonneg hθ hγ0.le hγ1.le hμA hμB hμC
  have hdiv_le : c_UV / M_B * ‖x - y‖ ^ 2 ≤
      c_UV * (‖xB1 - xB2‖ ^ 2 +
        ‖resolvent A γ ((2 : ℝ) • xB1 - x - γ • C xB1) -
          resolvent A γ ((2 : ℝ) • xB2 - y - γ • C xB2)‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hxy_sq (div_nonneg hc_nn hM_B_pos.le)
    rwa [← mul_assoc, div_mul_cancel₀ _ hM_B_pos.ne'] at hmul
  set κ := min (c_UV / M_B) (1 / 2)
  have hκ_le : κ ≤ c_UV / M_B := min_le_left _ _
  have hκ_half : κ ≤ 1 / 2 := min_le_right _ _
  have hT_sq : ‖davisYinOp A B C γ x - davisYinOp A B C γ y‖ ^ 2 ≤ (1 - κ) * ‖x - y‖ ^ 2 := by
    have h1 : κ * ‖x - y‖ ^ 2 ≤ c_UV / M_B * ‖x - y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hκ_le (sq_nonneg _)
    linarith
  rw [davisYinRateRight_eq]
  have h1κ_nn : 0 ≤ 1 - κ := by linarith
  refine le_of_sq_le_sq_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) ?_
  rw [mul_pow, Real.sq_sqrt h1κ_nn]
  exact hT_sq

private lemma norm_iterate_sub_le_of_fixedPt {H : Type*} [NormedAddCommGroup H]
    {T : H → H} {r : ℝ} (hr : 0 ≤ r) {zStar : H}
    (hstep : ∀ x : H, ‖T x - zStar‖ ≤ r * ‖x - zStar‖) (z : H) :
    ∀ k : ℕ, ‖T^[k] z - zStar‖ ≤ r ^ k * ‖z - zStar‖
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (hstep (T^[k] z)).trans
      (mul_le_mul_of_nonneg_left (norm_iterate_sub_le_of_fixedPt hr hstep z k) hr)

private lemma contractingWith_of_norm_sub_le {H : Type*} [NormedAddCommGroup H]
    {T : H → H} {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hlip : ∀ x y : H, ‖T x - T y‖ ≤ r * ‖x - y‖) :
    ContractingWith (Real.toNNReal r) T := by
  refine ⟨Real.toNNReal_lt_one.mpr hr.2, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.coe_toNNReal r hr.1.le, dist_eq_norm, dist_eq_norm]
  exact hlip x y

section LeftRightCombined

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Global two-point contraction of `davisYinOp A B C γ` with rate
`davisYinRateLeft γ θ μ_A μ_B μ_C L_A` when $A$ is set-valued $L_A$-Lipschitz. -/
theorem norm_davisYinOp_sub_le_of_isSetLipschitz_left {A B : H → Set H} {C : H → H}
    {γ θ μ_A μ_B μ_C L_A : ℝ}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLA0 : 0 ≤ L_A) (hLA : IsSetLipschitz L_A A) (x y : H) :
    ‖davisYinOp A B C γ x - davisYinOp A B C γ y‖ ≤
      davisYinRateLeft γ θ μ_A μ_B μ_C L_A * ‖x - y‖ :=
  davisYinOp_norm_sub_le_left_aux hA hB hC hθ hγ0 hγ1 hμA hμB hμC hAs hBs hCs hLA0 hLA x y

/-- `ContractingWith` bound for `davisYinOp A B C γ` with rate
`davisYinRateLeft γ θ μ_A μ_B μ_C L_A` when $A$ is set-valued $L_A$-Lipschitz. -/
theorem contractingWith_davisYinOp_of_isSetLipschitz_left {A B : H → Set H} {C : H → H}
    {γ θ μ_A μ_B μ_C L_A : ℝ}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C) (hμ : 0 < μ_A + μ_B + μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLA0 : 0 ≤ L_A) (hLA : IsSetLipschitz L_A A) :
    ContractingWith (Real.toNNReal (davisYinRateLeft γ θ μ_A μ_B μ_C L_A))
      (davisYinOp A B C γ) :=
  contractingWith_of_norm_sub_le
    (davisYinRateLeft_mem_Ioo hθ hγ0 hγ1 hμA hμB hμC hμ hLA0)
    (norm_davisYinOp_sub_le_of_isSetLipschitz_left hA hB hC hθ hγ0 hγ1 hμA hμB hμC
      hAs hBs hCs hLA0 hLA)

/-- One-step fixed-point contraction of `davisYinOp A B C γ` with rate
`davisYinRateLeft γ θ μ_A μ_B μ_C L_A` when $A$ is set-valued $L_A$-Lipschitz. -/
theorem contracting_davisYinOp_of_isSetLipschitz_left {A B : H → Set H} {C : H → H}
    {γ θ μ_A μ_B μ_C L_A : ℝ}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLA0 : 0 ≤ L_A) (hLA : IsSetLipschitz L_A A)
    {zStar : H} (hzStar : zStar ∈ Function.fixedPoints (davisYinOp A B C γ)) (z : H) :
    ‖davisYinOp A B C γ z - zStar‖ ≤ davisYinRateLeft γ θ μ_A μ_B μ_C L_A * ‖z - zStar‖ := by
  have hstep := norm_davisYinOp_sub_le_of_isSetLipschitz_left hA hB hC hθ hγ0 hγ1 hμA hμB hμC
    hAs hBs hCs hLA0 hLA z zStar
  rwa [Function.mem_fixedPoints_iff.mp hzStar] at hstep

/-- Linear iterate convergence rate of `(davisYinOp A B C γ)^[k]` when $A$ is set-valued
$L_A$-Lipschitz. -/
theorem norm_iterate_davisYinOp_sub_le_left {A B : H → Set H} {C : H → H}
    {γ θ μ_A μ_B μ_C L_A : ℝ}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLA0 : 0 ≤ L_A) (hLA : IsSetLipschitz L_A A)
    {zStar : H} (hzStar : zStar ∈ Function.fixedPoints (davisYinOp A B C γ)) (z : H) (k : ℕ) :
    ‖(davisYinOp A B C γ)^[k] z - zStar‖ ≤
      davisYinRateLeft γ θ μ_A μ_B μ_C L_A ^ k * ‖z - zStar‖ :=
  norm_iterate_sub_le_of_fixedPt (Real.sqrt_nonneg _)
    (fun x ↦ contracting_davisYinOp_of_isSetLipschitz_left hA hB hC hθ hγ0 hγ1 hμA hμB hμC
      hAs hBs hCs hLA0 hLA hzStar x)
    z k

/-- Global two-point contraction of `davisYinOp A B C γ` with rate
`davisYinRateRight γ θ μ_A μ_B μ_C L_B` when $B$ is set-valued $L_B$-Lipschitz. -/
theorem norm_davisYinOp_sub_le_of_isSetLipschitz_right {A B : H → Set H} {C : H → H}
    {γ θ μ_A μ_B μ_C L_B : ℝ}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLB0 : 0 ≤ L_B) (hLB : IsSetLipschitz L_B B) (x y : H) :
    ‖davisYinOp A B C γ x - davisYinOp A B C γ y‖ ≤
      davisYinRateRight γ θ μ_A μ_B μ_C L_B * ‖x - y‖ :=
  davisYinOp_norm_sub_le_right_aux hA hB hC hθ hγ0 hγ1 hμA hμB hμC hAs hBs hCs hLB0 hLB x y

/-- `ContractingWith` bound for `davisYinOp A B C γ` with rate
`davisYinRateRight γ θ μ_A μ_B μ_C L_B` when $B$ is set-valued $L_B$-Lipschitz. -/
theorem contractingWith_davisYinOp_of_isSetLipschitz_right {A B : H → Set H} {C : H → H}
    {γ θ μ_A μ_B μ_C L_B : ℝ}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C) (hμ : 0 < μ_A + μ_B + μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLB0 : 0 ≤ L_B) (hLB : IsSetLipschitz L_B B) :
    ContractingWith (Real.toNNReal (davisYinRateRight γ θ μ_A μ_B μ_C L_B))
      (davisYinOp A B C γ) :=
  contractingWith_of_norm_sub_le
    (davisYinRateRight_mem_Ioo hθ hγ0 hγ1 hμA hμB hμC hμ hLB0)
    (norm_davisYinOp_sub_le_of_isSetLipschitz_right hA hB hC hθ hγ0 hγ1 hμA hμB hμC
      hAs hBs hCs hLB0 hLB)

/-- One-step fixed-point contraction of `davisYinOp A B C γ` with rate
`davisYinRateRight γ θ μ_A μ_B μ_C L_B` when $B$ is set-valued $L_B$-Lipschitz. -/
theorem contracting_davisYinOp_of_isSetLipschitz_right {A B : H → Set H} {C : H → H}
    {γ θ μ_A μ_B μ_C L_B : ℝ}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLB0 : 0 ≤ L_B) (hLB : IsSetLipschitz L_B B)
    {zStar : H} (hzStar : zStar ∈ Function.fixedPoints (davisYinOp A B C γ)) (z : H) :
    ‖davisYinOp A B C γ z - zStar‖ ≤ davisYinRateRight γ θ μ_A μ_B μ_C L_B * ‖z - zStar‖ := by
  have hstep := norm_davisYinOp_sub_le_of_isSetLipschitz_right hA hB hC hθ hγ0 hγ1 hμA hμB hμC
    hAs hBs hCs hLB0 hLB z zStar
  rwa [Function.mem_fixedPoints_iff.mp hzStar] at hstep

/-- Linear iterate convergence rate of `(davisYinOp A B C γ)^[k]` when $B$ is set-valued
$L_B$-Lipschitz. -/
theorem norm_iterate_davisYinOp_sub_le_right {A B : H → Set H} {C : H → H}
    {γ θ μ_A μ_B μ_C L_B : ℝ}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLB0 : 0 ≤ L_B) (hLB : IsSetLipschitz L_B B)
    {zStar : H} (hzStar : zStar ∈ Function.fixedPoints (davisYinOp A B C γ)) (z : H) (k : ℕ) :
    ‖(davisYinOp A B C γ)^[k] z - zStar‖ ≤
      davisYinRateRight γ θ μ_A μ_B μ_C L_B ^ k * ‖z - zStar‖ :=
  norm_iterate_sub_le_of_fixedPt (Real.sqrt_nonneg _)
    (fun x ↦ contracting_davisYinOp_of_isSetLipschitz_right hA hB hC hθ hγ0 hγ1 hμA hμB hμC
      hAs hBs hCs hLB0 hLB hzStar x)
    z k

/-- Global two-point contraction of `davisYinOp A B C γ` with the combined rate
`davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B` whenever at least one of $L_A, L_B \in [0, \infty]$
is finite. -/
theorem norm_davisYinOp_sub_le {A B : H → Set H} {C : H → H} {γ θ μ_A μ_B μ_C : ℝ}
    {L_A L_B : ℝ≥0∞}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLA : L_A = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_A = ENNReal.ofReal l ∧ IsSetLipschitz l A)
    (hLB : L_B = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_B = ENNReal.ofReal l ∧ IsSetLipschitz l B)
    (hL : L_A ≠ ⊤ ∨ L_B ≠ ⊤) (x y : H) :
    ‖davisYinOp A B C γ x - davisYinOp A B C γ y‖ ≤
      davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B * ‖x - y‖ := by
  by_cases hLA_ne : L_A ≠ ⊤
  · rw [davisYinCombinedRate_of_ne_top hLA_ne]
    rcases hLA with htop | ⟨l, hl0, rfl, hAlip⟩
    · exact absurd htop hLA_ne
    · rw [ENNReal.toReal_ofReal hl0]
      exact norm_davisYinOp_sub_le_of_isSetLipschitz_left hA hB hC hθ hγ0 hγ1 hμA hμB hμC
        hAs hBs hCs hl0 hAlip x y
  · have hLA_top : L_A = ⊤ := not_not.mp hLA_ne
    have hLB_ne : L_B ≠ ⊤ := hL.resolve_left hLA_ne
    subst hLA_top
    rw [davisYinCombinedRate_of_eq_top]
    rcases hLB with htop | ⟨l, hl0, rfl, hBlip⟩
    · exact absurd htop hLB_ne
    · rw [ENNReal.toReal_ofReal hl0]
      exact norm_davisYinOp_sub_le_of_isSetLipschitz_right hA hB hC hθ hγ0 hγ1 hμA hμB hμC
        hAs hBs hCs hl0 hBlip x y

/-- `ContractingWith` bound for `davisYinOp A B C γ` with the combined rate
`davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B`. -/
theorem contractingWith_davisYinOp {A B : H → Set H} {C : H → H} {γ θ μ_A μ_B μ_C : ℝ}
    {L_A L_B : ℝ≥0∞}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C) (hμ : 0 < μ_A + μ_B + μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLA : L_A = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_A = ENNReal.ofReal l ∧ IsSetLipschitz l A)
    (hLB : L_B = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_B = ENNReal.ofReal l ∧ IsSetLipschitz l B)
    (hL : L_A ≠ ⊤ ∨ L_B ≠ ⊤) :
    ContractingWith (Real.toNNReal (davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B))
      (davisYinOp A B C γ) :=
  contractingWith_of_norm_sub_le
    (davisYinCombinedRate_mem_Ioo hθ hγ0 hγ1 hμA hμB hμC hμ hL)
    (norm_davisYinOp_sub_le hA hB hC hθ hγ0 hγ1 hμA hμB hμC hAs hBs hCs hLA hLB hL)

/-- One-step fixed-point contraction of `davisYinOp A B C γ` with the combined rate
`davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B`. -/
theorem contracting_davisYinOp {A B : H → Set H} {C : H → H} {γ θ μ_A μ_B μ_C : ℝ}
    {L_A L_B : ℝ≥0∞}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLA : L_A = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_A = ENNReal.ofReal l ∧ IsSetLipschitz l A)
    (hLB : L_B = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_B = ENNReal.ofReal l ∧ IsSetLipschitz l B)
    (hL : L_A ≠ ⊤ ∨ L_B ≠ ⊤)
    {zStar : H} (hzStar : zStar ∈ Function.fixedPoints (davisYinOp A B C γ)) (z : H) :
    ‖davisYinOp A B C γ z - zStar‖ ≤
      davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B * ‖z - zStar‖ := by
  have hstep :=
    norm_davisYinOp_sub_le hA hB hC hθ hγ0 hγ1 hμA hμB hμC hAs hBs hCs hLA hLB hL z zStar
  rwa [Function.mem_fixedPoints_iff.mp hzStar] at hstep

/-- Linear iterate convergence rate of `(davisYinOp A B C γ)^[k]` with the combined rate
`davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B`. -/
theorem norm_iterate_davisYinOp_sub_le {A B : H → Set H} {C : H → H} {γ θ μ_A μ_B μ_C : ℝ}
    {L_A L_B : ℝ≥0∞}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLA : L_A = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_A = ENNReal.ofReal l ∧ IsSetLipschitz l A)
    (hLB : L_B = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_B = ENNReal.ofReal l ∧ IsSetLipschitz l B)
    (hL : L_A ≠ ⊤ ∨ L_B ≠ ⊤)
    {zStar : H} (hzStar : zStar ∈ Function.fixedPoints (davisYinOp A B C γ)) (z : H) (k : ℕ) :
    ‖(davisYinOp A B C γ)^[k] z - zStar‖ ≤
      davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B ^ k * ‖z - zStar‖ := by
  have hnn : 0 ≤ davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B := by
    by_cases hLA_ne : L_A ≠ ⊤
    · rw [davisYinCombinedRate_of_ne_top hLA_ne, davisYinRateLeft_eq]
      exact Real.sqrt_nonneg _
    · rw [not_not.mp hLA_ne, davisYinCombinedRate_of_eq_top, davisYinRateRight_eq]
      exact Real.sqrt_nonneg _
  exact norm_iterate_sub_le_of_fixedPt hnn
    (fun x ↦ contracting_davisYinOp hA hB hC hθ hγ0 hγ1 hμA hμB hμC hAs hBs hCs hLA hLB hL
      hzStar x)
    z k

/-- **Davis–Yin strict contraction theorem**: under maximal monotonicity of $A, B$,
$\theta$-cocoercivity of $C$ ($\theta > 0$), $\gamma \in (0, 2\theta)$, nonnegative strong
monotonicity parameters with $\mu_A + \mu_B + \mu_C > 0$, and finiteness of at least one Lipschitz
constant $L_A$ or $L_B$, there exists a contraction factor $\alpha \in (0, 1)$ depending only on
$(\gamma, \theta, \mu_A, \mu_B, \mu_C, L_A, L_B)$ such that `davisYinOp A B C γ` is a global
$\alpha$-contraction on $H$. -/
theorem exists_alpha_davisYinOp_contracting {A B : H → Set H} {C : H → H} {γ θ μ_A μ_B μ_C : ℝ}
    {L_A L_B : ℝ≥0∞}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C) (hμ : 0 < μ_A + μ_B + μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLA : L_A = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_A = ENNReal.ofReal l ∧ IsSetLipschitz l A)
    (hLB : L_B = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_B = ENNReal.ofReal l ∧ IsSetLipschitz l B)
    (hL : L_A ≠ ⊤ ∨ L_B ≠ ⊤) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      ∀ x y : H, ‖davisYinOp A B C γ x - davisYinOp A B C γ y‖ ≤ α * ‖x - y‖ :=
  ⟨davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B,
    davisYinCombinedRate_mem_Ioo hθ hγ0 hγ1 hμA hμB hμC hμ hL,
    norm_davisYinOp_sub_le hA hB hC hθ hγ0 hγ1 hμA hμB hμC hAs hBs hCs hLA hLB hL⟩

end LeftRightCombined

end ContractionTheory

/-! ### Uniqueness and Existence of Fixed Points and Zeros -/

section Uniqueness

/-- Pointwise Minkowski addition adds set-valued strong monotonicity parameters: if $A$ is
$\mu_1$-strongly monotone and $B$ is $\mu_2$-strongly monotone, then `opAdd A B` is
$(\mu_1 + \mu_2)$-strongly monotone. -/
theorem IsSetStronglyMonotone.opAdd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ₁ μ₂ : ℝ} {A B : H → Set H}
    (hA : IsSetStronglyMonotone μ₁ A) (hB : IsSetStronglyMonotone μ₂ B) :
    IsSetStronglyMonotone (μ₁ + μ₂) (MonotoneOperator.opAdd A B) := by
  rintro x y _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
  rw [show (u₁ + v₁) - (u₂ + v₂) = (u₁ - u₂) + (v₁ - v₂) by abel, inner_add_right, add_mul]
  exact add_le_add (hA hu₁ hu₂) (hB hv₁ hv₂)

/-- Every $\mu$-strongly monotone operator with $\mu > 0$ has at most one zero. -/
theorem IsSetStronglyMonotone.subsingleton_zeroSet {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : ℝ} {A : H → Set H}
    (hA : IsSetStronglyMonotone μ A) (hμ : 0 < μ) :
    (zeroSet A).Subsingleton := by
  intro x hx y hy
  have h := hA (mem_zeroSet_iff.mp hx) (mem_zeroSet_iff.mp hy)
  rw [sub_self, inner_zero_right] at h
  have hsq : ‖x - y‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h hμ
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (x - y)]))

/-- Uniqueness of zeros of $A + B + \widehat{C}$ whenever $\mu_A + \mu_B + \mu_C > 0$. -/
theorem subsingleton_zeroSet_opAdd_of_isSetStronglyMonotone {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A B : H → Set H} {C : H → H} {μ_A μ_B μ_C : ℝ}
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C) (hμ : 0 < μ_A + μ_B + μ_C) :
    (zeroSet (opAdd A (opAdd B (ofFun C)))).Subsingleton := by
  have hsum : IsSetStronglyMonotone (μ_A + (μ_B + μ_C)) (opAdd A (opAdd B (ofFun C))) :=
    hAs.opAdd (hBs.opAdd (isSetStronglyMonotone_ofFun_iff.mpr hCs))
  rw [← add_assoc] at hsum
  exact hsum.subsingleton_zeroSet hμ

section FixedPointUniqueness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under the Davis–Yin linear-convergence hypotheses, the fixed-point set of `davisYinOp A B C γ`
has at most one element. -/
theorem subsingleton_fixedPoints_davisYinOp {A B : H → Set H} {C : H → H} {γ θ μ_A μ_B μ_C : ℝ}
    {L_A L_B : ℝ≥0∞}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C) (hμ : 0 < μ_A + μ_B + μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLA : L_A = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_A = ENNReal.ofReal l ∧ IsSetLipschitz l A)
    (hLB : L_B = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_B = ENNReal.ofReal l ∧ IsSetLipschitz l B)
    (hL : L_A ≠ ⊤ ∨ L_B ≠ ⊤) :
    (Function.fixedPoints (davisYinOp A B C γ)).Subsingleton := by
  have hcon := contractingWith_davisYinOp hA hB hC hθ hγ0 hγ1 hμA hμB hμC hμ hAs hBs hCs
    hLA hLB hL
  intro x hx y hy
  exact hcon.fixedPoint_unique' (Function.mem_fixedPoints_iff.mp hx)
    (Function.mem_fixedPoints_iff.mp hy)

/-- Under the Davis–Yin linear-convergence hypotheses, `davisYinOp A B C γ` has a unique fixed
point in $H$. -/
theorem existsUnique_fixedPt_davisYinOp {A B : H → Set H} {C : H → H} {γ θ μ_A μ_B μ_C : ℝ}
    {L_A L_B : ℝ≥0∞}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C) (hμ : 0 < μ_A + μ_B + μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLA : L_A = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_A = ENNReal.ofReal l ∧ IsSetLipschitz l A)
    (hLB : L_B = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_B = ENNReal.ofReal l ∧ IsSetLipschitz l B)
    (hL : L_A ≠ ⊤ ∨ L_B ≠ ⊤) :
    ∃! zStar : H, zStar ∈ Function.fixedPoints (davisYinOp A B C γ) := by
  have hcon := contractingWith_davisYinOp hA hB hC hθ hγ0 hγ1 hμA hμB hμC hμ hAs hBs hCs
    hLA hLB hL
  refine ⟨hcon.fixedPoint (davisYinOp A B C γ),
    Function.mem_fixedPoints_iff.mpr hcon.fixedPoint_isFixedPt, fun y hy ↦ ?_⟩
  exact hcon.fixedPoint_unique (Function.mem_fixedPoints_iff.mp hy)

/-- Under the Davis–Yin linear-convergence hypotheses, every iterate sequence
$k \mapsto T_{\mathrm{DY}}^k(z)$ converges strongly to the fixed point $z^*$. -/
private theorem tendsto_iterate_davisYinOp {A B : H → Set H} {C : H → H} {γ θ μ_A μ_B μ_C : ℝ}
    {L_A L_B : ℝ≥0∞}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C) (hμ : 0 < μ_A + μ_B + μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLA : L_A = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_A = ENNReal.ofReal l ∧ IsSetLipschitz l A)
    (hLB : L_B = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_B = ENNReal.ofReal l ∧ IsSetLipschitz l B)
    (hL : L_A ≠ ⊤ ∨ L_B ≠ ⊤)
    {zStar : H} (hzStar : zStar ∈ Function.fixedPoints (davisYinOp A B C γ)) (z : H) :
    Tendsto (fun k ↦ (davisYinOp A B C γ)^[k] z) atTop (𝓝 zStar) := by
  have hcon := contractingWith_davisYinOp hA hB hC hθ hγ0 hγ1 hμA hμB hμC hμ hAs hBs hCs
    hLA hLB hL
  rw [hcon.fixedPoint_unique (Function.mem_fixedPoints_iff.mp hzStar)]
  exact hcon.tendsto_iterate_fixedPoint z

/-- Under the Davis–Yin linear-convergence hypotheses, $A + B + \widehat{C}$ has a unique zero
in $H$. -/
theorem existsUnique_zeroSet_opAdd_davisYin {A B : H → Set H} {C : H → H}
    {γ θ μ_A μ_B μ_C : ℝ} {L_A L_B : ℝ≥0∞}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hC : IsCocoercive θ C) (hθ : 0 < θ) (hγ0 : 0 < γ) (hγ1 : γ < 2 * θ)
    (hμA : 0 ≤ μ_A) (hμB : 0 ≤ μ_B) (hμC : 0 ≤ μ_C) (hμ : 0 < μ_A + μ_B + μ_C)
    (hAs : IsSetStronglyMonotone μ_A A) (hBs : IsSetStronglyMonotone μ_B B)
    (hCs : IsStronglyMonotoneOperator μ_C C)
    (hLA : L_A = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_A = ENNReal.ofReal l ∧ IsSetLipschitz l A)
    (hLB : L_B = ⊤ ∨ ∃ l : ℝ, 0 ≤ l ∧ L_B = ENNReal.ofReal l ∧ IsSetLipschitz l B)
    (hL : L_A ≠ ⊤ ∨ L_B ≠ ⊤) :
    ∃! xStar : H, xStar ∈ zeroSet (opAdd A (opAdd B (ofFun C))) := by
  obtain ⟨zStar, hzStar, -⟩ := existsUnique_fixedPt_davisYinOp hA hB hC hθ hγ0 hγ1 hμA hμB hμC
    hμ hAs hBs hCs hLA hLB hL
  refine ⟨resolvent B γ zStar, mem_zeroSet_opAdd_of_isFixedPt_davisYinOp hA hB C hγ0 hzStar,
    fun y hy ↦ ?_⟩
  exact subsingleton_zeroSet_opAdd_of_isSetStronglyMonotone hAs hBs hCs hμ hy
    (mem_zeroSet_opAdd_of_isFixedPt_davisYinOp hA hB C hγ0 hzStar)

end FixedPointUniqueness

end Uniqueness

/-! ### Base Cases and Sharpness Witnesses -/

section Witnesses

private lemma resolvent_convexNormalCone_singleton_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {γ : ℝ} (hγ : 0 < γ) (x : H) :
    resolvent (VariationalAnalysis.convexNormalCone ({0} : Set H)) γ x = 0 := by
  have hmax : IsMaximalMonotone (VariationalAnalysis.convexNormalCone ({0} : Set H)) :=
    isMaximalMonotone_convexNormalCone ⟨0, rfl⟩ isClosed_singleton (convex_singleton 0)
  symm
  rw [hmax.eq_resolvent_iff_mem hγ]
  exact VariationalAnalysis.mem_convexNormalCone_iff.mpr ⟨rfl, fun w hw ↦ by
    rw [Set.mem_singleton_iff.mp hw, sub_self, inner_zero_right]⟩

private lemma resolvent_ofFun_id_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : H) :
    resolvent (ofFun (id : H → H)) 1 x = (1 / 2 : ℝ) • x := by
  symm
  refine (isMaximalMonotone_ofFun_id.eq_resolvent_iff zero_lt_one).mpr ⟨(1 / 2 : ℝ) • x, rfl, ?_⟩
  rw [one_smul, ← add_smul]
  norm_num

/-- Taking $A = B = N_{\{0\}}$, $C = \mathrm{Id}$, and $\gamma = 1$ yields the identity operator
`davisYinOp A B C 1 = id`. -/
theorem davisYinOp_normalCone_zero_eq_id {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    davisYinOp (VariationalAnalysis.convexNormalCone ({0} : Set H))
        (VariationalAnalysis.convexNormalCone ({0} : Set H)) id 1 = id := by
  funext x
  simp [davisYinOp_apply, resolvent_convexNormalCone_singleton_zero zero_lt_one]

/-- The fixed-point set of `davisYinOp (convexNormalCone {0}) (convexNormalCone {0}) id 1` is
`Set.univ`. -/
theorem fixedPoints_davisYinOp_normalCone_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.fixedPoints (davisYinOp (VariationalAnalysis.convexNormalCone ({0} : Set H))
      (VariationalAnalysis.convexNormalCone ({0} : Set H)) id 1) = Set.univ := by
  rw [davisYinOp_normalCone_zero_eq_id]
  ext x
  simp

/-- On any nontrivial real inner product space, the convex normal cone `convexNormalCone {0}` is
not set-valued $L$-Lipschitz for any $L \in \mathbb{R}$. -/
theorem not_isSetLipschitz_convexNormalCone_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] (L : ℝ) :
    ¬ IsSetLipschitz L (VariationalAnalysis.convexNormalCone ({0} : Set H)) := by
  intro hL
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_mem : v ∈ VariationalAnalysis.convexNormalCone ({0} : Set H) 0 :=
    VariationalAnalysis.mem_convexNormalCone_iff.mpr ⟨rfl, fun w hw ↦ by
      rw [Set.mem_singleton_iff.mp hw, sub_self, inner_zero_right]⟩
  have h0_mem : (0 : H) ∈ VariationalAnalysis.convexNormalCone ({0} : Set H) 0 :=
    VariationalAnalysis.zero_mem_convexNormalCone rfl
  have hineq := hL (x := 0) (y := 0) (u := v) (v := 0) hv_mem h0_mem
  simp only [sub_zero, norm_zero, mul_zero] at hineq
  exact hv (norm_le_zero_iff.mp hineq)

/-- Nontrivial base-case witness for Davis–Yin linear convergence in the left-Lipschitz regime:
taking $A = \widehat{\mathrm{Id}}$ ($\mu_A = 1, L_A = 1$), $B = N_{\{0\}}$ ($\mu_B = 0$,
non-Lipschitz with $L_B = \infty$), $C = \mathrm{Id}$ ($\theta = 1, \mu_C = 1$), and $\gamma = 1$
gives geometric linear convergence to $z^* = 0$ on any nontrivial real Hilbert space. -/
theorem exists_nontrivial_davisYinLinearConvergence_witness {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (A B : H → Set H) (C : H → H) (γ θ μ_A μ_B μ_C : ℝ) (L_A L_B : ℝ≥0∞) (z zStar : H),
      0 < θ ∧ 0 < γ ∧ γ < 2 * θ ∧
      0 ≤ μ_A ∧ 0 ≤ μ_B ∧ 0 ≤ μ_C ∧ 0 < μ_A + μ_B + μ_C ∧
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧ IsCocoercive θ C ∧
      IsSetStronglyMonotone μ_A A ∧ IsSetStronglyMonotone μ_B B ∧
      IsStronglyMonotoneOperator μ_C C ∧
      (∃ l : ℝ, 0 ≤ l ∧ L_A = ENNReal.ofReal l ∧ IsSetLipschitz l A) ∧
      L_B = ⊤ ∧ (∀ l : ℝ, ¬ IsSetLipschitz l B) ∧
      z ≠ zStar ∧ zStar ∈ Function.fixedPoints (davisYinOp A B C γ) ∧
      davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ k : ℕ, ‖(davisYinOp A B C γ)^[k] z - zStar‖ ≤
        davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B ^ k * ‖z - zStar‖ := by
  obtain ⟨z, hz⟩ := exists_ne (0 : H)
  let A : H → Set H := ofFun (id : H → H)
  let B : H → Set H := VariationalAnalysis.convexNormalCone ({0} : Set H)
  let C : H → H := id
  have hA : IsMaximalMonotone A := isMaximalMonotone_ofFun_id
  have hB : IsMaximalMonotone B :=
    isMaximalMonotone_convexNormalCone ⟨0, rfl⟩ isClosed_singleton (convex_singleton 0)
  have hC : IsCocoercive 1 C := fun x y ↦ by simp [C]
  have hAs : IsSetStronglyMonotone 1 A := isSetStronglyMonotone_ofFun_id
  have hBs : IsSetStronglyMonotone 0 B := fun _ _ _ _ hu hv ↦ by
    rw [zero_mul]
    exact hB.isSetMonotone hu hv
  have hCs : IsStronglyMonotoneOperator 1 C := fun x y ↦ by simp [C]
  have hAlip : IsSetLipschitz 1 A := by
    simpa only [NNReal.coe_one] using isSetLipschitz_ofFun_iff.mpr (LipschitzWith.id :
      LipschitzWith 1 (id : H → H))
  have hLA : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
  have hzStar : (0 : H) ∈ Function.fixedPoints (davisYinOp A B C 1) := by
    rw [Function.mem_fixedPoints_iff, davisYinOp_apply,
      resolvent_convexNormalCone_singleton_zero zero_lt_one]
    simp [A, C, resolvent_ofFun_id_one]
  refine ⟨A, B, C, 1, 1, 1, 0, 1, 1, ⊤, z, 0, zero_lt_one, zero_lt_one, by norm_num,
    zero_le_one, le_rfl, zero_le_one, by norm_num, hA, hB, hC, hAs, hBs, hCs,
    ⟨1, zero_le_one, hLA, hAlip⟩, rfl, not_isSetLipschitz_convexNormalCone_zero, hz, hzStar,
    davisYinCombinedRate_mem_Ioo zero_lt_one zero_lt_one (by norm_num) zero_le_one le_rfl
      zero_le_one (by norm_num) (Or.inl ENNReal.one_ne_top), ?_⟩
  intro k
  exact norm_iterate_davisYinOp_sub_le hA hB hC zero_lt_one zero_lt_one (by norm_num)
    zero_le_one le_rfl zero_le_one hAs hBs hCs
    (Or.inr ⟨1, zero_le_one, hLA, hAlip⟩) (Or.inl rfl) (Or.inl ENNReal.one_ne_top) hzStar z k

/-- Nontrivial base-case witness for Davis–Yin linear convergence in the right-Lipschitz regime:
taking $A = N_{\{0\}}$ ($\mu_A = 0$, non-Lipschitz with $L_A = \infty$),
$B = \widehat{\mathrm{Id}}$ ($\mu_B = 1, L_B = 1$), $C = \mathrm{Id}$ ($\theta = 1, \mu_C = 1$),
and $\gamma = 1$ gives geometric linear convergence to $z^* = 0$ on any nontrivial real Hilbert
space. -/
theorem exists_nontrivial_davisYinLinearConvergence_right_witness {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (A B : H → Set H) (C : H → H) (γ θ μ_A μ_B μ_C : ℝ) (L_A L_B : ℝ≥0∞) (z zStar : H),
      0 < θ ∧ 0 < γ ∧ γ < 2 * θ ∧
      0 ≤ μ_A ∧ 0 ≤ μ_B ∧ 0 ≤ μ_C ∧ 0 < μ_A + μ_B + μ_C ∧
      IsMaximalMonotone A ∧ IsMaximalMonotone B ∧ IsCocoercive θ C ∧
      IsSetStronglyMonotone μ_A A ∧ IsSetStronglyMonotone μ_B B ∧
      IsStronglyMonotoneOperator μ_C C ∧
      L_A = ⊤ ∧ (∀ l : ℝ, ¬ IsSetLipschitz l A) ∧
      (∃ l : ℝ, 0 ≤ l ∧ L_B = ENNReal.ofReal l ∧ IsSetLipschitz l B) ∧
      z ≠ zStar ∧ zStar ∈ Function.fixedPoints (davisYinOp A B C γ) ∧
      davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ k : ℕ, ‖(davisYinOp A B C γ)^[k] z - zStar‖ ≤
        davisYinCombinedRate γ θ μ_A μ_B μ_C L_A L_B ^ k * ‖z - zStar‖ := by
  obtain ⟨z, hz⟩ := exists_ne (0 : H)
  let A : H → Set H := VariationalAnalysis.convexNormalCone ({0} : Set H)
  let B : H → Set H := ofFun (id : H → H)
  let C : H → H := id
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone ⟨0, rfl⟩ isClosed_singleton (convex_singleton 0)
  have hB : IsMaximalMonotone B := isMaximalMonotone_ofFun_id
  have hC : IsCocoercive 1 C := fun x y ↦ by simp [C]
  have hAs : IsSetStronglyMonotone 0 A := fun _ _ _ _ hu hv ↦ by
    rw [zero_mul]
    exact hA.isSetMonotone hu hv
  have hBs : IsSetStronglyMonotone 1 B := isSetStronglyMonotone_ofFun_id
  have hCs : IsStronglyMonotoneOperator 1 C := fun x y ↦ by simp [C]
  have hBlip : IsSetLipschitz 1 B := by
    simpa only [NNReal.coe_one] using isSetLipschitz_ofFun_iff.mpr (LipschitzWith.id :
      LipschitzWith 1 (id : H → H))
  have hLB : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
  have hzStar : (0 : H) ∈ Function.fixedPoints (davisYinOp A B C 1) := by
    rw [Function.mem_fixedPoints_iff, davisYinOp_apply, resolvent_ofFun_id_one,
      smul_zero, sub_zero]
    simp [A, C, resolvent_convexNormalCone_singleton_zero zero_lt_one]
  refine ⟨A, B, C, 1, 1, 0, 1, 1, ⊤, 1, z, 0, zero_lt_one, zero_lt_one, by norm_num,
    le_rfl, zero_le_one, zero_le_one, by norm_num, hA, hB, hC, hAs, hBs, hCs,
    rfl, not_isSetLipschitz_convexNormalCone_zero, ⟨1, zero_le_one, hLB, hBlip⟩, hz, hzStar,
    davisYinCombinedRate_mem_Ioo zero_lt_one zero_lt_one (by norm_num) le_rfl zero_le_one
      zero_le_one (by norm_num) (Or.inr ENNReal.one_ne_top), ?_⟩
  intro k
  exact norm_iterate_davisYinOp_sub_le hA hB hC zero_lt_one zero_lt_one (by norm_num)
    le_rfl zero_le_one zero_le_one hAs hBs hCs
    (Or.inl rfl) (Or.inr ⟨1, zero_le_one, hLB, hBlip⟩) (Or.inr ENNReal.one_ne_top) hzStar z k

/-- Sharpness counterexample showing that the Lipschitz hypothesis `L_A ≠ ⊤ ∨ L_B ≠ ⊤` cannot be
omitted: taking $A = B = N_{\{0\}}$ (both non-Lipschitz) and $C = \mathrm{Id}$ ($\mu_C = 1 > 0$,
$\theta = 1$) with $\gamma = 1$ gives `davisYinOp A B C 1 = id`, `fixedPoints = Set.univ`, and
failure of contraction for every $\alpha < 1$. -/
theorem not_contracting_davisYinOp_normalCone_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    let A : H → Set H := VariationalAnalysis.convexNormalCone ({0} : Set H)
    IsMaximalMonotone A ∧ IsCocoercive 1 (id : H → H) ∧
      IsStronglyMonotoneOperator 1 (id : H → H) ∧
      (∀ L : ℝ, ¬ IsSetLipschitz L A) ∧
      davisYinOp A A id 1 = id ∧
      Function.fixedPoints (davisYinOp A A id 1) = Set.univ ∧
      ¬ (Function.fixedPoints (davisYinOp A A id 1)).Subsingleton ∧
      ∀ α : ℝ, α < 1 → ¬ ∀ z zStar : H,
        zStar ∈ Function.fixedPoints (davisYinOp A A id 1) →
          ‖davisYinOp A A id 1 z - zStar‖ ≤ α * ‖z - zStar‖ := by
  intro A
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone ⟨0, rfl⟩ isClosed_singleton (convex_singleton 0)
  have hC : IsCocoercive 1 (id : H → H) := fun x y ↦ by simp
  have hCs : IsStronglyMonotoneOperator 1 (id : H → H) := fun x y ↦ by simp
  have heq : davisYinOp A A id 1 = id := davisYinOp_normalCone_zero_eq_id
  have hfix : Function.fixedPoints (davisYinOp A A id 1) = Set.univ :=
    fixedPoints_davisYinOp_normalCone_zero
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hnsub : ¬ (Function.fixedPoints (davisYinOp A A id 1)).Subsingleton := by
    intro hsub
    rw [hfix] at hsub
    exact hv (hsub trivial trivial)
  refine ⟨hA, hC, hCs, not_isSetLipschitz_convexNormalCone_zero, heq, hfix, hnsub, ?_⟩
  intro α hα hcon
  have h0fix : (0 : H) ∈ Function.fixedPoints (davisYinOp A A id 1) := by rw [hfix]; trivial
  have hineq := hcon v 0 h0fix
  rw [heq, id_eq, sub_zero] at hineq
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  linarith [mul_lt_mul_of_pos_right hα hv_pos]

/-- `ContractingWith` failure for the non-Lipschitz normal-cone counterexample: for every
$K : \mathbb{R}_{\ge 0}$, `davisYinOp (convexNormalCone {0}) (convexNormalCone {0}) id 1` is not
`ContractingWith K`. -/
theorem not_contractingWith_davisYinOp_normalCone_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] (K : ℝ≥0) :
    ¬ ContractingWith K (davisYinOp (VariationalAnalysis.convexNormalCone ({0} : Set H))
      (VariationalAnalysis.convexNormalCone ({0} : Set H)) id 1) := by
  intro hK
  have hsub := (not_contracting_davisYinOp_normalCone_zero (H := H)).2.2.2.2.2.2.1
  apply hsub
  intro x hx y hy
  exact hK.fixedPoint_unique' (Function.mem_fixedPoints_iff.mp hx)
    (Function.mem_fixedPoints_iff.mp hy)

end Witnesses

end MonotoneOperator
