/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.LevyProcess.ParametricSubordinator
public import PaperLib.Probability.SuperBrownianMotion.BranchingMechanism

/-!
# Subcritical Branching Mechanisms and Sato's Path-Variation Trichotomy

This module formalizes (sub)critical continuous-state branching mechanisms in Lévy–Khintchine form
$$\psi(y) = a y + \frac{1}{2} b y^2
  + \int_{(0, \infty)} \bigl(e^{-y z} - 1 + y z\bigr)\,\pi(\mathrm{d}z)$$
with $a, b \ge 0$ and branching Lévy measure $\pi$ supported on $(0, \infty)$, together with
Sato's path-variation trichotomy (Types A, B, and C) and the Grey finite-time extinction integral
predicate:

1. **Subcritical branching mechanisms (`ProbabilityTheory.SubcriticalBranchingMechanism`)**:
   bundles nonnegative linear drift $a \ge 0$, nonnegative Gaussian variance $b \ge 0$, and a
   branching Lévy measure $\pi$ vanishing on $(-\infty, 0]$, evaluating via
   `ProbabilityTheory.branchingMechanism (-a) (b / 2) π`, with continuity, convexity,
   nonnegativity, and monotonicity on $[0, \infty)$.
2. **Sato's trichotomy (`IsTypeA`, `IsTypeB`, `IsTypeC`)**:
   - Type A (compound-Poisson / finite-activity jump regime):
     $b = 0$ and $\pi((0, \infty)) < \infty$;
   - Type B (infinite-activity bounded-variation jump regime): $b = 0$, $\pi((0, \infty)) = \infty$,
     and $\int_{(0, 1)} z\,\pi(\mathrm{d}z) < \infty$;
   - Type C (unbounded-variation regime): $b > 0$ or $\int_{(0, 1)} z\,\pi(\mathrm{d}z) = \infty$.
   We prove mutual exclusivity and exhaustiveness of the three types, together with concrete
   witnesses of each type (pure drift for Type A, Gamma jump measure for Type B, and Feller
   diffusion for Type C).

## Main declarations

- `ProbabilityTheory.SubcriticalBranchingMechanism`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.eval`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.apply_of_nonneg`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.continuous`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.convexOn_Ici`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.nonneg`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.monotoneOn_Ici`:
  subcritical branching mechanism carrier and analytical properties.
- `ProbabilityTheory.SubcriticalBranchingMechanism.IsTypeA`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.IsTypeB`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.IsTypeC`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.HasGreyIntegral`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.trichotomy`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.not_isTypeA_and_isTypeB`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.not_isTypeA_and_isTypeC`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.not_isTypeB_and_isTypeC`:
  Sato's Types A/B/C classification and Grey integral predicate.
- `ProbabilityTheory.SubcriticalBranchingMechanism.pureDrift`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.fellerDiffusion`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.gammaJump`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.isTypeA_pureDrift`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.isTypeB_gammaJump`,
  `ProbabilityTheory.SubcriticalBranchingMechanism.isTypeC_fellerDiffusion`:
  canonical inhabitants of Types A, B, and C.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Set
open scoped ENNReal
open PaperLib.ProbabilityTheory
  (gammaLevyDensity gammaLevyDensity_of_pos gammaLevyMeasure gammaLevyMeasure_def
    isSubordinatorLevyMeasure_gammaLevyMeasure measurable_gammaLevyDensity)

/-- A *(sub)critical continuous-state branching mechanism* in Lévy–Khintchine form
$$\psi(y) = a y + \frac{1}{2} b y^2
  + \int_{(0, \infty)} \bigl(e^{-y z} - 1 + y z\bigr)\,\pi(\mathrm{d}z)$$
with nonnegative drift $a \ge 0$, nonnegative Gaussian coefficient $b \ge 0$, and $\sigma$-finite
jump measure $\pi$ supported on $(0, \infty)$ integrating $\min(z^2, z)$. -/
@[ext]
structure SubcriticalBranchingMechanism where
  /-- Nonnegative linear drift coefficient $a \ge 0$. -/
  drift : ℝ
  /-- Proof that `drift ≥ 0`. -/
  drift_nonneg : 0 ≤ drift
  /-- Nonnegative quadratic (Feller diffusion) coefficient $b \ge 0$. -/
  gaussian : ℝ
  /-- Proof that `gaussian ≥ 0`. -/
  gaussian_nonneg : 0 ≤ gaussian
  /-- Borel jump measure $\pi$ on $\mathbb{R}$, supported on $(0, \infty)$. -/
  jumpMeasure : Measure ℝ
  /-- Vanishing of $\pi$ on $(-\infty, 0]$. -/
  jumpMeasure_Iic_zero : jumpMeasure (Iic 0) = 0
  /-- Branching Lévy integrability $\int_{(0, \infty)} \min(z^2, z)\,\pi(\mathrm{d}z) < \infty$. -/
  isBranchingLevyMeasure : IsBranchingLevyMeasure jumpMeasure

namespace SubcriticalBranchingMechanism

/-- Pointwise evaluation of a subcritical branching mechanism via
`ProbabilityTheory.branchingMechanism`. -/
noncomputable def eval (ψ : SubcriticalBranchingMechanism) (y : ℝ) : ℝ :=
  branchingMechanism (-ψ.drift) (ψ.gaussian / 2) ψ.jumpMeasure y

/-- Coercion of `SubcriticalBranchingMechanism` to a function `ℝ → ℝ`. -/
noncomputable instance instCoeFun : CoeFun SubcriticalBranchingMechanism (fun _ ↦ ℝ → ℝ) where
  coe := eval

/-- Definitional unfolding of function coercion on `SubcriticalBranchingMechanism`. -/
theorem coe_def (ψ : SubcriticalBranchingMechanism) (y : ℝ) :
    ψ y = branchingMechanism (-ψ.drift) (ψ.gaussian / 2) ψ.jumpMeasure y := by
  unfold eval
  rfl

/-- Lévy–Khintchine formula for $\psi(y)$ on $y \ge 0$. -/
theorem apply_of_nonneg (ψ : SubcriticalBranchingMechanism) {y : ℝ} (hy : 0 ≤ y) :
    ψ y = ψ.drift * y + (ψ.gaussian / 2) * y ^ 2 +
      ∫ z in Ioi (0 : ℝ), (Real.exp (-y * z) - 1 + y * z) ∂ψ.jumpMeasure := by
  rw [coe_def, branchingMechanism_of_nonneg _ _ _ hy]
  simp [branchingJumpIntegrand_def]

/-- Every subcritical branching mechanism vanishes at $0$. -/
@[simp, grind =]
theorem apply_zero (ψ : SubcriticalBranchingMechanism) : ψ 0 = 0 :=
  branchingMechanism_zero _ _ _

/-- Continuity of `ψ : ℝ → ℝ`. -/
theorem continuous (ψ : SubcriticalBranchingMechanism) : Continuous ψ :=
  continuous_branchingMechanism (-ψ.drift) (ψ.gaussian / 2) ψ.isBranchingLevyMeasure

/-- Convexity of `ψ` on $[0, \infty)$. -/
theorem convexOn_Ici (ψ : SubcriticalBranchingMechanism) : ConvexOn ℝ (Ici 0) ψ :=
  convexOn_branchingMechanism_Ici (-ψ.drift) (half_pos_or_zero : 0 ≤ ψ.gaussian / 2)
    ψ.isBranchingLevyMeasure
where
  half_pos_or_zero : 0 ≤ ψ.gaussian / 2 := div_nonneg ψ.gaussian_nonneg zero_le_two

/-- Nonnegativity $\psi(y) \ge 0$ for all $y \in \mathbb{R}$. -/
theorem nonneg (ψ : SubcriticalBranchingMechanism) (y : ℝ) : 0 ≤ ψ y := by
  by_cases hy : 0 ≤ y
  · have hlin : 0 ≤ ψ.drift * y := mul_nonneg ψ.drift_nonneg hy
    have hle := neg_mul_le_branchingMechanism (-ψ.drift)
      (div_nonneg ψ.gaussian_nonneg zero_le_two) ψ.isBranchingLevyMeasure hy
    rw [neg_neg] at hle
    exact hlin.trans hle
  · rw [coe_def, branchingMechanism_of_neg _ _ _ (not_le.mp hy)]

/-- Monotonicity of a subcritical branching mechanism on $[0, \infty)$. -/
theorem monotoneOn_Ici (ψ : SubcriticalBranchingMechanism) : MonotoneOn ψ (Ici 0) := by
  intro u (hu : 0 ≤ u) v (hv : 0 ≤ v) huv
  by_cases hv0 : v = 0
  · have hu0 : u = 0 := le_antisymm (hv0 ▸ huv) hu
    simp [hu0, hv0]
  · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    have ht0 : 0 ≤ u / v := div_nonneg hu hv_pos.le
    have ht1 : u / v ≤ 1 := (div_le_one hv_pos).mpr huv
    have hconv := ψ.convexOn_Ici.2 (le_rfl : (0 : ℝ) ∈ Ici 0) hv
      (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 _)
    have h_arg : (1 - u / v) • (0 : ℝ) + (u / v) • v = u := by
      simp [smul_eq_mul, div_mul_cancel₀ u hv0]
    rw [h_arg, ψ.apply_zero, smul_zero, zero_add, smul_eq_mul] at hconv
    have hle_one : (u / v) * ψ v ≤ 1 * ψ v :=
      mul_le_mul_of_nonneg_right ht1 (ψ.nonneg v)
    linarith

/-- Grey's finite-time extinction condition $\int_1^\infty \frac{\mathrm{d}u}{\psi(u)} < \infty$
(together with strict positivity of $\psi$ on $[1, \infty)$). -/
def HasGreyIntegral (ψ : SubcriticalBranchingMechanism) : Prop :=
  (∀ u ≥ 1, 0 < ψ u) ∧ ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal ((ψ u)⁻¹) < ⊤

/-- Definitional characterization of `HasGreyIntegral`. -/
@[simp, grind =]
theorem hasGreyIntegral_iff {ψ : SubcriticalBranchingMechanism} :
    ψ.HasGreyIntegral ↔
      (∀ u ≥ 1, 0 < ψ u) ∧ ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal ((ψ u)⁻¹) < ⊤ := Iff.rfl

/-! ### Sato's Path-Variation Trichotomy (Types A, B, and C) -/

/-- **Type A** branching mechanism: zero Gaussian component ($b = 0$) and finite jump activity
($\pi((0, \infty)) < \infty$). -/
def IsTypeA (ψ : SubcriticalBranchingMechanism) : Prop :=
  ψ.gaussian = 0 ∧ ψ.jumpMeasure (Ioi 0) < ⊤

/-- Characterization of `IsTypeA`. -/
@[simp, grind =]
theorem isTypeA_iff {ψ : SubcriticalBranchingMechanism} :
    ψ.IsTypeA ↔ ψ.gaussian = 0 ∧ ψ.jumpMeasure (Ioi 0) < ⊤ := Iff.rfl

/-- **Type B** branching mechanism: zero Gaussian component ($b = 0$), infinite jump activity
($\pi((0, \infty)) = \infty$), and integrable small jumps
($\int_{(0, 1)} z\,\pi(\mathrm{d}z) < \infty$, corresponding to bounded-variation paths with
infinitely many jumps). -/
def IsTypeB (ψ : SubcriticalBranchingMechanism) : Prop :=
  ψ.gaussian = 0 ∧ ψ.jumpMeasure (Ioi 0) = ⊤ ∧
    ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal z ∂ψ.jumpMeasure < ⊤

/-- Characterization of `IsTypeB`. -/
@[simp, grind =]
theorem isTypeB_iff {ψ : SubcriticalBranchingMechanism} :
    ψ.IsTypeB ↔ ψ.gaussian = 0 ∧ ψ.jumpMeasure (Ioi 0) = ⊤ ∧
      ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal z ∂ψ.jumpMeasure < ⊤ := Iff.rfl

/-- **Type C** branching mechanism: either positive Gaussian component ($b > 0$) or non-integrable
small jumps ($\int_{(0, 1)} z\,\pi(\mathrm{d}z) = \infty$, corresponding to infinite-variation
sample paths). -/
def IsTypeC (ψ : SubcriticalBranchingMechanism) : Prop :=
  0 < ψ.gaussian ∨ ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal z ∂ψ.jumpMeasure = ⊤

/-- Characterization of `IsTypeC`. -/
@[simp, grind =]
theorem isTypeC_iff {ψ : SubcriticalBranchingMechanism} :
    ψ.IsTypeC ↔ 0 < ψ.gaussian ∨ ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal z ∂ψ.jumpMeasure = ⊤ :=
  Iff.rfl

private lemma small_jump_lintegral_lt_top_of_jumpMeasure_lt_top
    (ψ : SubcriticalBranchingMechanism) (hfin : ψ.jumpMeasure (Ioi 0) < ⊤) :
    ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal z ∂ψ.jumpMeasure < ⊤ := by
  have hle1 : ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal z ∂ψ.jumpMeasure ≤
      ∫⁻ (_ : ℝ) in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) ∂ψ.jumpMeasure := by
    refine setLIntegral_mono' measurableSet_Ioo fun z hz ↦ ?_
    exact ENNReal.ofReal_le_one.mpr hz.2.le
  have hle2 :
      (∫⁻ (_ : ℝ) in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) ∂ψ.jumpMeasure) ≤ ψ.jumpMeasure (Ioi 0) := by
    rw [setLIntegral_one]
    exact measure_mono Ioo_subset_Ioi_self
  exact (hle1.trans hle2).trans_lt hfin

/-- Exhaustiveness of Sato's trichotomy: every subcritical branching mechanism is of Type A,
Type B, or Type C. -/
theorem trichotomy (ψ : SubcriticalBranchingMechanism) :
    ψ.IsTypeA ∨ ψ.IsTypeB ∨ ψ.IsTypeC := by
  rcases eq_or_lt_of_le ψ.gaussian_nonneg with hb0 | hb_pos
  · rcases lt_or_eq_of_le (le_top : ψ.jumpMeasure (Ioi 0) ≤ ⊤) with hπ_lt | hπ_top
    · exact Or.inl ⟨hb0.symm, hπ_lt⟩
    · have hle : ∫⁻ z in Ioo (0 : ℝ) 1, ENNReal.ofReal z ∂ψ.jumpMeasure ≤ ⊤ := le_top
      rcases lt_or_eq_of_le hle with hint_lt | hint_top
      · exact Or.inr (Or.inl ⟨hb0.symm, hπ_top, hint_lt⟩)
      · exact Or.inr (Or.inr (Or.inr hint_top))
  · exact Or.inr (Or.inr (Or.inl hb_pos))

/-- Types A and B are mutually exclusive. -/
theorem not_isTypeA_and_isTypeB (ψ : SubcriticalBranchingMechanism) :
    ¬ (ψ.IsTypeA ∧ ψ.IsTypeB) := by
  rintro ⟨⟨_, hlt⟩, ⟨_, htop, _⟩⟩
  exact hlt.ne htop

/-- Types A and C are mutually exclusive. -/
theorem not_isTypeA_and_isTypeC (ψ : SubcriticalBranchingMechanism) :
    ¬ (ψ.IsTypeA ∧ ψ.IsTypeC) := by
  rintro ⟨⟨hb0, hlt⟩, hb_pos | hint_top⟩
  · linarith
  · exact (small_jump_lintegral_lt_top_of_jumpMeasure_lt_top ψ hlt).ne hint_top

/-- Types B and C are mutually exclusive. -/
theorem not_isTypeB_and_isTypeC (ψ : SubcriticalBranchingMechanism) :
    ¬ (ψ.IsTypeB ∧ ψ.IsTypeC) := by
  rintro ⟨⟨hb0, _, hint_lt⟩, hb_pos | hint_top⟩
  · linarith
  · exact hint_lt.ne hint_top

/-! ### Canonical Witnesses of Types A, B, and C -/

/-- Pure linear-drift branching mechanism $\psi(y) = a y$ ($a \ge 0$, $b = 0$, $\pi = 0$). -/
noncomputable def pureDrift (a : ℝ) (ha : 0 ≤ a) : SubcriticalBranchingMechanism where
  drift := a
  drift_nonneg := ha
  gaussian := 0
  gaussian_nonneg := le_rfl
  jumpMeasure := 0
  jumpMeasure_Iic_zero := by simp
  isBranchingLevyMeasure := isBranchingLevyMeasure_zero

/-- Feller diffusion branching mechanism $\psi(y) = a y + \frac{1}{2} b y^2$ ($a, b \ge 0$,
$\pi = 0$). -/
noncomputable def fellerDiffusion (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    SubcriticalBranchingMechanism where
  drift := a
  drift_nonneg := ha
  gaussian := b
  gaussian_nonneg := hb
  jumpMeasure := 0
  jumpMeasure_Iic_zero := by simp
  isBranchingLevyMeasure := isBranchingLevyMeasure_zero

/-- Pure-jump Gamma branching mechanism with Lévy density
$z^{-1} e^{-z} \mathbf{1}_{(0, \infty)}(z)$ ($a = 0$, $b = 0$,
$\pi = \mathrm{gammaLevyMeasure}\;1\;1$). -/
noncomputable def gammaJump : SubcriticalBranchingMechanism where
  drift := 0
  drift_nonneg := le_rfl
  gaussian := 0
  gaussian_nonneg := le_rfl
  jumpMeasure := gammaLevyMeasure 1 1
  jumpMeasure_Iic_zero := (isSubordinatorLevyMeasure_gammaLevyMeasure one_pos one_pos).1.2
  isBranchingLevyMeasure := by
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ min (y ^ 2) y)
        ((gammaLevyMeasure 1 1).restrict (Ioi 0)) :=
      ((continuous_pow 2).min continuous_id).aestronglyMeasurable
    refine ⟨inferInstance, ⟨hmeas, ?_⟩⟩
    change ∫⁻ x in Ioi (0 : ℝ), ‖min (x ^ 2) x‖ₑ ∂gammaLevyMeasure 1 1 < ⊤
    rw [gammaLevyMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_gammaLevyDensity 1 1).ennreal_ofReal (by fun_prop) measurableSet_Ioi]
    refine (setLIntegral_mono_ae (by fun_prop) <|
      (ae_restrict_iff' measurableSet_Ioi).mp ?_).trans_lt (integrableOn_exp_neg_Ioi 0).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hnn : 0 ≤ min (x ^ 2) x := le_min (sq_nonneg x) hx.le
    change ENNReal.ofReal (gammaLevyDensity 1 1 x) * ‖min (x ^ 2) x‖ₑ ≤ ‖Real.exp (-x)‖ₑ
    rw [Real.eNorm_eq_ofReal hnn, gammaLevyDensity_of_pos one_pos one_pos hx, div_one,
      ← ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 / x * Real.exp (-x)) * min (x ^ 2) x
        ≤ (1 / x * Real.exp (-x)) * x :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = Real.exp (-x) := by field_simp [hx.ne']

/-- `pureDrift a ha` is of Sato Type A. -/
theorem isTypeA_pureDrift (a : ℝ) (ha : 0 ≤ a) : (pureDrift a ha).IsTypeA := by
  simp [pureDrift, IsTypeA]

/-- `fellerDiffusion a b ha hb.le` with $b > 0$ is of Sato Type C. -/
theorem isTypeC_fellerDiffusion (a : ℝ) {b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (fellerDiffusion a b ha hb.le).IsTypeC :=
  Or.inl hb

/-- `gammaJump` is of Sato Type B ($b = 0$, $\pi((0, \infty)) = \infty$, and
$\int_{(0, 1)} z\,\pi(\mathrm{d}z) < \infty$). -/
theorem isTypeB_gammaJump : gammaJump.IsTypeB := by
  refine ⟨rfl, ?_, (isSubordinatorLevyMeasure_gammaLevyMeasure one_pos one_pos).2⟩
  change gammaLevyMeasure 1 1 (Ioi 0) = ⊤
  rw [gammaLevyMeasure_def, withDensity_apply _ measurableSet_Ioi]
  by_contra hlt_top
  have hfin : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (gammaLevyDensity 1 1 x) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set Ioo_subset_Ioi_self) (lt_top_iff_ne_top.mpr hlt_top)
  -- For n ≥ 1, Ioo (2^{-(n+1)}) (2^{-n}) ⊆ Ioo 0 1 are disjoint and each has integral ≥ (2 e)⁻¹
  let A : ℕ → Set ℝ := fun n ↦ Ioc ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ n)
  have hA_meas : ∀ n, MeasurableSet (A n) := fun _ ↦ measurableSet_Ioc
  have hA_disj : Pairwise fun i j ↦ Disjoint (A i) (A j) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Set.disjoint_iff]
    rintro x ⟨hxi, hxj⟩
    have hpow : (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ (i + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
    linarith [hxi.1, hxj.2]
  have hA_sub : (⋃ n : ℕ, A (n + 1)) ⊆ Ioo (0 : ℝ) 1 := by
    rintro x hx
    rw [mem_iUnion] at hx
    obtain ⟨n, hx⟩ := hx
    refine ⟨lt_of_lt_of_le (by positivity) hx.1.le, lt_of_le_of_lt hx.2 ?_⟩
    exact pow_lt_one₀ (by positivity) (by norm_num) (Nat.succ_ne_zero n)
  have h_lower : ∀ n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-1)) ≤
      ∫⁻ x in A (n + 1), ENNReal.ofReal (gammaLevyDensity 1 1 x) := by
    intro n
    have hconst : ∀ x ∈ A (n + 1),
        ENNReal.ofReal (((1 / 2 : ℝ) ^ (n + 1))⁻¹ * Real.exp (-1)) ≤
          ENNReal.ofReal (gammaLevyDensity 1 1 x) := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx.1.le
      have hx_le1 : x ≤ 1 := hx.2.trans
        (pow_le_one₀ (by positivity) (by norm_num))
      rw [gammaLevyDensity_of_pos one_pos one_pos hx_pos, div_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : Real.exp (-1) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
      have hinv : ((1 / 2 : ℝ) ^ (n + 1))⁻¹ ≤ 1 / x := by
        rw [one_div x]
        exact inv_anti₀ hx_pos hx.2
      exact mul_le_mul hinv hexp (Real.exp_pos _).le (by positivity)
    have hlen : volume (A (n + 1)) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)) := by
      rw [Real.volume_Ioc]
      congr 1
      ring
    calc ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-1))
        = ENNReal.ofReal (((1 / 2 : ℝ) ^ (n + 1))⁻¹ * Real.exp (-1)) *
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hne : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
          field_simp [one_div]
          ring
      _ = ∫⁻ _ in A (n + 1), ENNReal.ofReal (((1 / 2 : ℝ) ^ (n + 1))⁻¹ * Real.exp (-1)) := by
          rw [setLIntegral_const, hlen]
      _ ≤ ∫⁻ x in A (n + 1), ENNReal.ofReal (gammaLevyDensity 1 1 x) :=
          setLIntegral_mono' (hA_meas (n + 1)) hconst
  have hsum_top : (∑' n : ℕ, ∫⁻ x in A (n + 1), ENNReal.ofReal (gammaLevyDensity 1 1 x)) = ⊤ := by
    have hc_pos : 0 < ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-1)) :=
      ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (Real.exp_pos _))
    refine top_unique ?_
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hc_pos.ne']
    exact tsum_le_tsum h_lower
  have hsum_le : (∑' n : ℕ, ∫⁻ x in A (n + 1), ENNReal.ofReal (gammaLevyDensity 1 1 x)) ≤
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (gammaLevyDensity 1 1 x) := by
    rw [← lintegral_iUnion (fun n ↦ hA_meas (n + 1))
      (fun i j hij ↦ hA_disj (Nat.succ_injective.ne hij))]
    exact lintegral_mono_set hA_sub
  exact (hsum_top ▸ hsum_le).not_gt hfin

end SubcriticalBranchingMechanism

end ProbabilityTheory
