module

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Absorbed Jump Semigroups, Green Occupation Potentials, and Birth--Death Hitting Times

Potential-theoretic and stopping tools for continuous-time Markov jump semigroups on finite state
spaces built on `ProbabilityTheory.jumpGenerator` and `ProbabilityTheory.jumpSemigroup`: absorbed
jump rate kernels `ProbabilityTheory.absorbedJumpRate`, hitting probability monotonicity and subset
comparison, Green occupation integrals `ProbabilityTheory.greenOccupation` and potentials
`ProbabilityTheory.greenPotential`, the Dynkin/FTC identity, Foster--Lyapunov and affine Grönwall
drift bounds, absorbed-hit occupation splitting, and exact resistance-formula hitting times for
finite birth--death chains (`ProbabilityTheory.finBirthDeathRate`,
`ProbabilityTheory.finBirthDeathWeight`, `ProbabilityTheory.finBirthDeathHitTime`).

## Main declarations

* `ProbabilityTheory.absorbedJumpRate`, `ProbabilityTheory.HasNonnegOffDiag.absorbedJumpRate`,
  `ProbabilityTheory.jumpSemigroup_absorbedJumpRate_of_mem`,
  `ProbabilityTheory.jumpSemigroup_absorbedJumpRate_indicator_mem_mono`,
  `ProbabilityTheory.jumpSemigroup_absorbedJumpRate_subset_le`.
* `ProbabilityTheory.greenOccupation`, `ProbabilityTheory.greenPotential`,
  `ProbabilityTheory.greenOccupation_add_time`, `ProbabilityTheory.greenOccupation_semigroup_comm`,
  `ProbabilityTheory.jumpSemigroup_sub_eq_greenOccupation_jumpGenerator`,
  `ProbabilityTheory.greenOccupation_le_of_jumpGenerator_add_nonpos`,
  `ProbabilityTheory.greenPotential_le_of_jumpGenerator_add_nonpos`,
  `ProbabilityTheory.jumpSemigroup_le_of_jumpGenerator_le_neg_mul_add`,
  `ProbabilityTheory.greenOccupation_le_absorbed_add_semigroup`.
* `ProbabilityTheory.finBirthDeathRate`, `ProbabilityTheory.finBirthDeathWeight`,
  `ProbabilityTheory.finBirthDeathHitTime`,
  `ProbabilityTheory.jumpGenerator_absorbedJumpRate_finBirthDeathHitTime`,
  `ProbabilityTheory.greenOccupation_absorbedJumpRate_finBirthDeathRate_le`,
  `ProbabilityTheory.greenPotential_absorbedJumpRate_finBirthDeathRate_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Private calculus helpers -/

private theorem le_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ f' t) : f a ≤ f b :=
  (monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by rw [(hderiv t (interior_subset ht)).deriv]; exact hnn t (interior_subset ht)))
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private theorem le_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hnp : ∀ t ∈ Set.Icc a b, f' t ≤ 0) : f b ≤ f a := by
  have h := le_of_hasDerivAt_nonneg hab (fun t ht ↦ (hderiv t ht).neg)
    (fun t ht ↦ neg_nonneg.mpr (hnp t ht))
  simp only [Pi.neg_apply] at h; linarith

/-! ### Absorbed jump rate kernels and hitting probabilities -/

section AbsorbedRates

variable {S : Type*}

/-- The jump rate kernel $q_A$ absorbing states in $A$: $q_A(x, y) = 0$ for $x \in A$ and
$q_A(x, y) = q(x, y)$ for $x \notin A$. -/
def absorbedJumpRate (q : S → S → ℝ) (A : Set S) (x y : S) : ℝ := by
  classical exact if x ∈ A then 0 else q x y

/-- Pointwise definitional expansion of `absorbedJumpRate`. -/
theorem absorbedJumpRate_def (q : S → S → ℝ) (A : Set S) (x y : S) [Decidable (x ∈ A)] :
    absorbedJumpRate q A x y = if x ∈ A then 0 else q x y := by
  classical simp only [absorbedJumpRate]; split_ifs <;> rfl

/-- The absorbed jump rate vanishes out of any state $x \in A$. -/
@[simp, grind =] theorem absorbedJumpRate_of_mem (q : S → S → ℝ) {A : Set S} {x : S}
    (hx : x ∈ A) (y : S) : absorbedJumpRate q A x y = 0 := by
  classical simp [absorbedJumpRate, hx]

/-- Outside the absorbing set $A$, `absorbedJumpRate q A` agrees with $q$. -/
@[simp, grind =] theorem absorbedJumpRate_of_notMem (q : S → S → ℝ) {A : Set S} {x : S}
    (hx : x ∉ A) (y : S) : absorbedJumpRate q A x y = q x y := by
  classical simp [absorbedJumpRate, hx]

/-- Absorbing on the empty set leaves a rate kernel unchanged. -/
@[simp] theorem absorbedJumpRate_empty (q : S → S → ℝ) : absorbedJumpRate q ∅ = q := by
  ext x y; exact absorbedJumpRate_of_notMem q (Set.notMem_empty x) y

/-- Absorbing on `Set.univ` produces the zero rate kernel. -/
@[simp] theorem absorbedJumpRate_univ (q : S → S → ℝ) : absorbedJumpRate q Set.univ = 0 := by
  ext x y; exact absorbedJumpRate_of_mem q (Set.mem_univ x) y

/-- Off-diagonal nonnegativity is preserved under absorption on any set $A$. -/
theorem HasNonnegOffDiag.absorbedJumpRate {q : S → S → ℝ} (hq : HasNonnegOffDiag q) (A : Set S) :
    HasNonnegOffDiag (ProbabilityTheory.absorbedJumpRate q A) := fun x y hxy ↦ by
  by_cases hx : x ∈ A
  · rw [absorbedJumpRate_of_mem q hx]
  · rw [absorbedJumpRate_of_notMem q hx]; exact hq hxy

end AbsorbedRates

section AbsorbedSemigroup

variable {S : Type*} [Fintype S]

/-- On any state $x \in A$, the absorbed jump generator vanishes identically. -/
theorem jumpGenerator_absorbedJumpRate_of_mem (q : S → S → ℝ) {A : Set S} (g : S → ℝ)
    {x : S} (hx : x ∈ A) : jumpGenerator (absorbedJumpRate q A) g x = 0 := by
  simp [jumpGenerator_apply, absorbedJumpRate_of_mem q hx]

/-- Outside the absorbing set $A$, the absorbed jump generator agrees with `jumpGenerator q`. -/
theorem jumpGenerator_absorbedJumpRate_of_notMem (q : S → S → ℝ) {A : Set S} (g : S → ℝ)
    {x : S} (hx : x ∉ A) : jumpGenerator (absorbedJumpRate q A) g x = jumpGenerator q g x := by
  simp [jumpGenerator_apply, absorbedJumpRate_of_notMem q hx]

/-- Starting from any state $x \in A$, the absorbed semigroup leaves every observable fixed. -/
theorem jumpSemigroup_absorbedJumpRate_of_mem (q : S → S → ℝ) {A : Set S} (t : ℝ) (g : S → ℝ)
    {x : S} (hx : x ∈ A) : jumpSemigroup (absorbedJumpRate q A) t g x = g x := by
  have hderiv (s : ℝ) : HasDerivAt (fun r ↦ jumpSemigroup (absorbedJumpRate q A) r g x) 0 s := by
    simpa only [jumpGenerator_absorbedJumpRate_of_mem q _ hx] using
      hasDerivAt_jumpSemigroup (absorbedJumpRate q A) g x s
  simpa using is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- The absorbed hitting probability $(P_t^{q_A} \mathbf{1}_A)(x)$ is nonnegative for $t \ge 0$. -/
theorem jumpSemigroup_absorbedJumpRate_indicator_mem_nonneg {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (A : Set S) {t : ℝ} (ht : 0 ≤ t) (x : S) :
    0 ≤ jumpSemigroup (absorbedJumpRate q A) t (A.indicator 1) x :=
  jumpSemigroup_nonneg (hq.absorbedJumpRate A) ht
    (fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y) x

/-- The absorbed hitting probability $(P_t^{q_A} \mathbf{1}_A)(x)$ is at most $1$ for $t \ge 0$. -/
theorem jumpSemigroup_absorbedJumpRate_indicator_mem_le_one {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (A : Set S) {t : ℝ} (ht : 0 ≤ t) (x : S) :
    jumpSemigroup (absorbedJumpRate q A) t (A.indicator 1) x ≤ 1 := by
  simpa [jumpSemigroup_const] using jumpSemigroup_mono (hq.absorbedJumpRate A) ht
    (fun y ↦ by by_cases hy : y ∈ A <;> simp [hy] : ∀ y, A.indicator (1 : S → ℝ) y ≤ 1) x

/-- The hitting and survival probabilities under `absorbedJumpRate q A` sum to $1$. -/
theorem jumpSemigroup_absorbedJumpRate_indicator_add_compl (q : S → S → ℝ) (A : Set S) (t : ℝ)
    (x : S) : jumpSemigroup (absorbedJumpRate q A) t (A.indicator 1) x +
      jumpSemigroup (absorbedJumpRate q A) t (Aᶜ.indicator 1) x = 1 := by
  have hadd := congrFun (map_add (jumpSemigroup (absorbedJumpRate q A) t)
    (A.indicator 1) (Aᶜ.indicator 1)) x
  rw [Set.indicator_self_add_compl, show (1 : S → ℝ) = fun _ ↦ 1 from rfl,
    jumpSemigroup_const] at hadd
  exact hadd.symm

/-- The absorbed hitting probability $t \mapsto (P_t^{q_A} \mathbf{1}_A)(x)$ is increasing on
$[0, \infty)$. -/
theorem jumpSemigroup_absorbedJumpRate_indicator_mem_mono {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (A : Set S) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : S) :
    jumpSemigroup (absorbedJumpRate q A) s (A.indicator 1) x ≤
      jumpSemigroup (absorbedJumpRate q A) t (A.indicator 1) x := by
  refine le_of_hasDerivAt_nonneg hst
    (fun r _ ↦ hasDerivAt_jumpSemigroup_backward (absorbedJumpRate q A) (A.indicator 1) x r)
    (fun r hr ↦ jumpSemigroup_nonneg (hq.absorbedJumpRate A) (hs.trans hr.1) (fun y ↦ ?_) x)
  by_cases hy : y ∈ A
  · rw [jumpGenerator_absorbedJumpRate_of_mem q _ hy]
  · refine jumpGenerator_nonneg_of_isMin (fun z ↦ ?_) (hq.absorbedJumpRate A)
    rw [Set.indicator_of_notMem hy]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z

/-- `MonotoneOn` form of `jumpSemigroup_absorbedJumpRate_indicator_mem_mono` on $[0, \infty)$. -/
theorem monotoneOn_jumpSemigroup_absorbedJumpRate_indicator {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (A : Set S) (x : S) :
    MonotoneOn (fun t ↦ jumpSemigroup (absorbedJumpRate q A) t (A.indicator 1) x) (Set.Ici 0) :=
  fun _ hs _ _ hst ↦ jumpSemigroup_absorbedJumpRate_indicator_mem_mono hq A hs hst x

/-- Monotonicity of hitting probabilities in the target set: if $A \subseteq B$, then hitting $A$
by time $t \ge 0$ is at most hitting $B$ by time $t$. -/
theorem jumpSemigroup_absorbedJumpRate_subset_le {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {A B : Set S} (hAB : A ⊆ B) {t : ℝ} (ht : 0 ≤ t) (x : S) :
    jumpSemigroup (absorbedJumpRate q A) t (A.indicator 1) x ≤
      jumpSemigroup (absorbedJumpRate q B) t (B.indicator 1) x := by
  set qA := absorbedJumpRate q A; set qB := absorbedJumpRate q B
  let g (s : ℝ) : S → ℝ := jumpSemigroup qB (t - s) (B.indicator 1)
  let ψ (s : ℝ) : ℝ := jumpSemigroup qA s (g s) x
  have hg_deriv (s : ℝ) : HasDerivAt g (-jumpGenerator qB (g s)) s := by
    simpa only [g, Function.comp_def, zero_sub, neg_one_smul] using
      (hasDerivAt_jumpSemigroup_apply qB (B.indicator 1) (t - s)).scomp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  have hψ_deriv (s : ℝ) :
      HasDerivAt ψ (jumpSemigroup qA s (jumpGenerator qA (g s) - jumpGenerator qB (g s)) x) s := by
    refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) x).hasFDerivAt.comp_hasDerivAt
      s ((hasDerivAt_jumpSemigroup_clm qA s).clm_apply (hg_deriv s))).congr_deriv ?_
    simp only [ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
      jumpGeneratorCLM_apply, Pi.add_apply, map_neg, Pi.neg_apply, map_sub, Pi.sub_apply,
      jumpGenerator_jumpSemigroup_comm]; ring
  have hψ_nonpos (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      jumpSemigroup qA s (jumpGenerator qA (g s) - jumpGenerator qB (g s)) x ≤ 0 := by
    have hpt : ∀ y : S, (jumpGenerator qA (g s) - jumpGenerator qB (g s)) y ≤ (0 : S → ℝ) y := by
      intro y; simp only [Pi.sub_apply, Pi.zero_apply, sub_nonpos]
      by_cases hyA : y ∈ A
      · rw [jumpGenerator_absorbedJumpRate_of_mem q _ hyA,
          jumpGenerator_absorbedJumpRate_of_mem q _ (hAB hyA)]
      · by_cases hyB : y ∈ B
        · rw [jumpGenerator_absorbedJumpRate_of_mem q _ hyB]
          refine jumpGenerator_nonpos_of_isMax (fun z ↦ ?_) (hq.absorbedJumpRate A)
          have hgy : g s y = 1 := by
            dsimp only [g, qB]
            rw [jumpSemigroup_absorbedJumpRate_of_mem q _ _ hyB, Set.indicator_of_mem hyB,
              Pi.one_apply]
          rw [hgy]
          exact jumpSemigroup_absorbedJumpRate_indicator_mem_le_one hq B (sub_nonneg.mpr hs.2) z
        · rw [jumpGenerator_absorbedJumpRate_of_notMem q _ hyA,
            jumpGenerator_absorbedJumpRate_of_notMem q _ hyB]
    simpa only [map_zero, Pi.zero_apply] using
      jumpSemigroup_mono (hq.absorbedJumpRate A) hs.1 hpt x
  have hle : ψ t ≤ ψ 0 := le_of_hasDerivAt_nonpos ht (fun s _ ↦ hψ_deriv s) hψ_nonpos
  have h0 : ψ 0 = jumpSemigroup qB t (B.indicator 1) x := by simp [ψ, g]
  have ht_eq : ψ t = jumpSemigroup qA t (B.indicator 1) x := by simp [ψ, g]
  have hind : jumpSemigroup qA t (A.indicator 1) x ≤ jumpSemigroup qA t (B.indicator 1) x :=
    jumpSemigroup_mono (hq.absorbedJumpRate A) ht
      (fun y ↦ Set.indicator_le_indicator_of_subset hAB (fun _ ↦ zero_le_one) y) x
  linarith

/-- Antitonicity of survival probabilities in the absorbing set: if $A \subseteq B$, then staying
in $B^c$ through time $t \ge 0$ is at most staying in $A^c$ through time $t$. -/
theorem jumpSemigroup_absorbedJumpRate_compl_subset_le {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {A B : Set S} (hAB : A ⊆ B) {t : ℝ} (ht : 0 ≤ t) (x : S) :
    jumpSemigroup (absorbedJumpRate q B) t (Bᶜ.indicator 1) x ≤
      jumpSemigroup (absorbedJumpRate q A) t (Aᶜ.indicator 1) x := by
  linarith [jumpSemigroup_absorbedJumpRate_subset_le hq hAB ht x,
    jumpSemigroup_absorbedJumpRate_indicator_add_compl q A t x,
    jumpSemigroup_absorbedJumpRate_indicator_add_compl q B t x]

end AbsorbedSemigroup

/-! ### Green occupation integrals, Green potentials, Dynkin formula, and drift bounds -/

section GreenOccupation

variable {S : Type*} [Fintype S]

/-- Finite-horizon Green occupation integral $G_T^q f(x) = \int_0^T (P_s^q f)(x)\,\mathrm{d}s$. -/
def greenOccupation (q : S → S → ℝ) (T : ℝ) (f : S → ℝ) (x : S) : ℝ :=
  ∫ s in (0 : ℝ)..T, jumpSemigroup q s f x

/-- Infinite-horizon Green potential
$G_\infty^q f(x) = \sup_{T \in \mathbb{N}} \mathrm{ofReal}(G_T^q f(x)) \in [0, \infty]$. -/
def greenPotential (q : S → S → ℝ) (f : S → ℝ) (x : S) : ℝ≥0∞ :=
  ⨆ T : ℕ, ENNReal.ofReal (greenOccupation q (T : ℝ) f x)

/-- Definitional expansion of `greenOccupation`. -/
theorem greenOccupation_def (q : S → S → ℝ) (T : ℝ) (f : S → ℝ) (x : S) :
    greenOccupation q T f x = ∫ s in (0 : ℝ)..T, jumpSemigroup q s f x := rfl

/-- Definitional expansion of `greenPotential`. -/
theorem greenPotential_def (q : S → S → ℝ) (f : S → ℝ) (x : S) :
    greenPotential q f x = ⨆ T : ℕ, ENNReal.ofReal (greenOccupation q (T : ℝ) f x) := rfl

/-- The Green occupation integral over horizon $T = 0$ vanishes identically. -/
@[simp] theorem greenOccupation_zero (q : S → S → ℝ) (f : S → ℝ) (x : S) :
    greenOccupation q 0 f x = 0 := intervalIntegral.integral_same

/-- The Green occupation integral of the zero observable vanishes identically. -/
@[simp] theorem greenOccupation_zero_fun (q : S → S → ℝ) (T : ℝ) (x : S) :
    greenOccupation q T 0 x = 0 := by simp [greenOccupation_def]

/-- The Green occupation integral of a constant observable $c$ over $[0, T]$ equals $T c$. -/
theorem greenOccupation_const (q : S → S → ℝ) (T c : ℝ) (x : S) :
    greenOccupation q T (fun _ ↦ c) x = T * c := by simp [greenOccupation_def]

/-- Nonnegativity of `greenOccupation` for $T \ge 0$, `HasNonnegOffDiag q`, and $f \ge 0$. -/
theorem greenOccupation_nonneg {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {T : ℝ} (hT : 0 ≤ T)
    {f : S → ℝ} (hf : ∀ y, 0 ≤ f y) (x : S) : 0 ≤ greenOccupation q T f x :=
  intervalIntegral.integral_nonneg hT fun _ hs ↦ jumpSemigroup_nonneg hq hs.1 hf x

/-- Order monotonicity of `greenOccupation` in the observable for $T \ge 0$. -/
theorem greenOccupation_mono_fun {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {T : ℝ} (hT : 0 ≤ T)
    {f g : S → ℝ} (hfg : ∀ y, f y ≤ g y) (x : S) :
    greenOccupation q T f x ≤ greenOccupation q T g x :=
  intervalIntegral.integral_mono_on hT
    ((continuous_jumpSemigroup_eval q f x).intervalIntegrable 0 T)
    ((continuous_jumpSemigroup_eval q g x).intervalIntegrable 0 T)
    fun _ hs ↦ jumpSemigroup_mono hq hs.1 hfg x

/-- Monotonicity of `greenOccupation` in the horizon $0 \le T_1 \le T_2$ for $f \ge 0$. -/
theorem greenOccupation_mono_time {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT : T₁ ≤ T₂) {f : S → ℝ} (hf : ∀ y, 0 ≤ f y) (x : S) :
    greenOccupation q T₁ f x ≤ greenOccupation q T₂ f x := by
  rw [greenOccupation_def, greenOccupation_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_jumpSemigroup_eval q f x).intervalIntegrable 0 T₁)
      ((continuous_jumpSemigroup_eval q f x).intervalIntegrable T₁ T₂)]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hT fun _ hs ↦ jumpSemigroup_nonneg hq (hT₁.trans hs.1) hf x)

/-- Additivity of `greenOccupation` in the observable argument. -/
theorem greenOccupation_add_fun (q : S → S → ℝ) (T : ℝ) (f g : S → ℝ) (x : S) :
    greenOccupation q T (f + g) x = greenOccupation q T f x + greenOccupation q T g x := by
  simp only [greenOccupation_def, map_add, Pi.add_apply]
  exact intervalIntegral.integral_add
    ((continuous_jumpSemigroup_eval q f x).intervalIntegrable 0 T)
    ((continuous_jumpSemigroup_eval q g x).intervalIntegrable 0 T)

/-- Negation equivariance of `greenOccupation` in the observable argument. -/
theorem greenOccupation_neg_fun (q : S → S → ℝ) (T : ℝ) (f : S → ℝ) (x : S) :
    greenOccupation q T (-f) x = -greenOccupation q T f x := by
  simp only [greenOccupation_def, map_neg, Pi.neg_apply, intervalIntegral.integral_neg]

/-- Subtraction linearity of `greenOccupation` in the observable argument. -/
theorem greenOccupation_sub_fun (q : S → S → ℝ) (T : ℝ) (f g : S → ℝ) (x : S) :
    greenOccupation q T (f - g) x = greenOccupation q T f x - greenOccupation q T g x := by
  rw [sub_eq_add_neg, greenOccupation_add_fun, greenOccupation_neg_fun, sub_eq_add_neg]

/-- Scalar homogeneity of `greenOccupation` in the observable argument. -/
theorem greenOccupation_smul_fun (q : S → S → ℝ) (T c : ℝ) (f : S → ℝ) (x : S) :
    greenOccupation q T (c • f) x = c * greenOccupation q T f x := by
  simp only [greenOccupation_def, map_smul, Pi.smul_apply, smul_eq_mul,
    intervalIntegral.integral_const_mul]

/-- Time derivative of `greenOccupation`: $\frac{\mathrm{d}}{\mathrm{d}T} G_T^q f(x) =
(P_T^q f)(x)$. -/
theorem hasDerivAt_greenOccupation (q : S → S → ℝ) (f : S → ℝ) (x : S) (T : ℝ) :
    HasDerivAt (fun r ↦ greenOccupation q r f x) (jumpSemigroup q T f x) T :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_jumpSemigroup_eval q f x).intervalIntegrable 0 T)
    ((continuous_jumpSemigroup_eval q f x).stronglyMeasurableAtFilter _ _)
    (continuous_jumpSemigroup_eval q f x).continuousAt

private theorem clm_apply_greenOccupation (q : S → S → ℝ) (T : ℝ) (f : S → ℝ)
    (M : (S → ℝ) →L[ℝ] (S → ℝ)) (x : S) :
    M (greenOccupation q T f) x = ∫ s in (0 : ℝ)..T, M (jumpSemigroup q s f) x := by
  have hint : IntervalIntegrable (fun s ↦ jumpSemigroup q s f) volume 0 T :=
    (continuous_jumpSemigroup_apply q f).intervalIntegrable 0 T
  have hvec : (∫ s in (0 : ℝ)..T, jumpSemigroup q s f) = greenOccupation q T f := by
    ext y
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) y).intervalIntegral_comp_comm
      hint).symm
  rw [← hvec]
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) x).comp M)
    |>.intervalIntegral_comp_comm hint).symm

/-- Horizon-splitting identity $G_{T_1 + T_2}^q f(x) = G_{T_1}^q f(x) + P_{T_1}^q (G_{T_2}^q f)(x)$.
-/
theorem greenOccupation_add_time (q : S → S → ℝ) (T₁ T₂ : ℝ) (f : S → ℝ) (x : S) :
    greenOccupation q (T₁ + T₂) f x =
      greenOccupation q T₁ f x + jumpSemigroup q T₁ (greenOccupation q T₂ f) x := by
  rw [greenOccupation_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_jumpSemigroup_eval q f x).intervalIntegrable 0 T₁)
      ((continuous_jumpSemigroup_eval q f x).intervalIntegrable T₁ (T₁ + T₂))]
  congr 1
  rw [clm_apply_greenOccupation q T₂ f (jumpSemigroup q T₁) x]
  have hshift := intervalIntegral.integral_comp_add_left (fun s ↦ jumpSemigroup q s f x) T₁
    (a := 0) (b := T₂)
  rw [add_zero] at hshift
  rw [← hshift]
  exact intervalIntegral.integral_congr fun s _ ↦ (jumpSemigroup_apply_add q T₁ s f ▸ rfl)

/-- Commutation between `jumpSemigroup` and `greenOccupation`:
$P_t^q (G_T^q f) = G_T^q (P_t^q f)$. -/
theorem greenOccupation_semigroup_comm (q : S → S → ℝ) (t T : ℝ) (f : S → ℝ) :
    jumpSemigroup q t (greenOccupation q T f) = greenOccupation q T (jumpSemigroup q t f) := by
  ext x
  rw [clm_apply_greenOccupation q T f (jumpSemigroup q t) x, greenOccupation_def]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [← jumpSemigroup_apply_add, add_comm t s, jumpSemigroup_apply_add]

/-- Commutation between `jumpGenerator` and `greenOccupation`:
$L_q (G_T^q f) = G_T^q (L_q f)$. -/
theorem jumpGenerator_greenOccupation (q : S → S → ℝ) (T : ℝ) (f : S → ℝ) :
    jumpGenerator q (greenOccupation q T f) = greenOccupation q T (jumpGenerator q f) := by
  ext x
  rw [← jumpGeneratorCLM_apply, clm_apply_greenOccupation q T f (jumpGeneratorCLM q) x,
    greenOccupation_def]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [jumpGeneratorCLM_apply, jumpGenerator_jumpSemigroup_comm]

/-- For nonnegative $f$ and $T \ge 0$, `ENNReal.ofReal (greenOccupation q T f x)` is at most
`greenPotential q f x`. -/
theorem greenOccupation_le_greenPotential {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {T : ℝ}
    (hT : 0 ≤ T) {f : S → ℝ} (hf : ∀ y, 0 ≤ f y) (x : S) :
    ENNReal.ofReal (greenOccupation q T f x) ≤ greenPotential q f x :=
  (ENNReal.ofReal_le_ofReal (greenOccupation_mono_time hq hT (Nat.le_ceil T) hf x)).trans
    (le_iSup (fun n : ℕ ↦ ENNReal.ofReal (greenOccupation q (n : ℝ) f x)) ⌈T⌉₊)

/-- Monotonicity of `greenPotential` in the observable argument under `HasNonnegOffDiag q`. -/
theorem greenPotential_mono_fun {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {f g : S → ℝ}
    (hfg : ∀ y, f y ≤ g y) (x : S) : greenPotential q f x ≤ greenPotential q g x :=
  iSup_mono fun n ↦ ENNReal.ofReal_le_ofReal
    (greenOccupation_mono_fun hq (Nat.cast_nonneg n) hfg x)

/-- **Dynkin formula / Fundamental Theorem of Calculus** for finite-state jump semigroups:
$(P_T^q V)(x) - V(x) = G_T^q (L_q V)(x)$ for every $T \in \mathbb{R}$. -/
theorem jumpSemigroup_sub_eq_greenOccupation_jumpGenerator (q : S → S → ℝ) (T : ℝ) (V : S → ℝ)
    (x : S) : jumpSemigroup q T V x - V x = greenOccupation q T (jumpGenerator q V) x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ jumpSemigroup q s V x)
    (f' := fun s ↦ jumpSemigroup q s (jumpGenerator q V) x)
    (fun s _ ↦ hasDerivAt_jumpSemigroup_backward q V x s)
    ((continuous_jumpSemigroup_eval q (jumpGenerator q V) x).intervalIntegrable 0 T)
  rw [jumpSemigroup_zero_apply] at h; exact h.symm

/-- Generator action on the Green occupation integral:
$(L_q (G_T^q f))(x) = (P_T^q f)(x) - f(x)$. -/
theorem jumpGenerator_greenOccupation_eq_sub (q : S → S → ℝ) (T : ℝ) (f : S → ℝ) (x : S) :
    jumpGenerator q (greenOccupation q T f) x = jumpSemigroup q T f x - f x := by
  rw [jumpGenerator_greenOccupation, ← jumpSemigroup_sub_eq_greenOccupation_jumpGenerator]

/-- **Foster--Lyapunov finite-horizon occupation bound**: if $V \ge 0$ and $L_q V + f \le 0$
everywhere on $S$, then $G_T^q f(x) \le V(x)$ for every $T \ge 0$. -/
theorem greenOccupation_le_of_jumpGenerator_add_nonpos {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {T : ℝ} (hT : 0 ≤ T) {V f : S → ℝ} (hV : ∀ y, 0 ≤ V y)
    (hdrift : ∀ y, jumpGenerator q V y + f y ≤ 0) (x : S) :
    greenOccupation q T f x ≤ V x := by
  have hle : greenOccupation q T f x ≤ greenOccupation q T (-jumpGenerator q V) x :=
    greenOccupation_mono_fun hq hT (fun y ↦ by simp only [Pi.neg_apply]; linarith [hdrift y]) x
  rw [greenOccupation_neg_fun, ← jumpSemigroup_sub_eq_greenOccupation_jumpGenerator] at hle
  linarith [jumpSemigroup_nonneg hq hT hV x]

/-- **Foster--Lyapunov infinite-horizon Green potential bound**: if $V \ge 0$ and
$L_q V + f \le 0$ everywhere on $S$, then $G_\infty^q f(x) \le \mathrm{ofReal}(V(x))$. -/
theorem greenPotential_le_of_jumpGenerator_add_nonpos {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {V f : S → ℝ} (hV : ∀ y, 0 ≤ V y) (hdrift : ∀ y, jumpGenerator q V y + f y ≤ 0) (x : S) :
    greenPotential q f x ≤ ENNReal.ofReal (V x) :=
  iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
    (greenOccupation_le_of_jumpGenerator_add_nonpos hq (Nat.cast_nonneg n) hV hdrift x)

/-- **Affine damped drift / Grönwall bound** for finite-state jump semigroups: if $\alpha > 0$ and
$L_q V \le -\alpha V + \beta$ pointwise, then for all $t \ge 0$,
$(P_t^q V)(x) \le e^{-\alpha t} V(x) + (\beta / \alpha)(1 - e^{-\alpha t})$. -/
theorem jumpSemigroup_le_of_jumpGenerator_le_neg_mul_add {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    {t α β : ℝ} (ht : 0 ≤ t) (hα : 0 < α) {V : S → ℝ}
    (hdrift : ∀ y, jumpGenerator q V y ≤ -α * V y + β) (x : S) :
    jumpSemigroup q t V x ≤ Real.exp (-α * t) * V x + (β / α) * (1 - Real.exp (-α * t)) := by
  let g (s : ℝ) : ℝ := Real.exp (α * s) * (jumpSemigroup q s V x - β / α)
  let g' (s : ℝ) : ℝ :=
    Real.exp (α * s) * (jumpSemigroup q s (jumpGenerator q V) x + α * jumpSemigroup q s V x - β)
  have hg_deriv (s : ℝ) : HasDerivAt g (g' s) s := by
    have hexp : HasDerivAt (fun r ↦ Real.exp (α * r)) (Real.exp (α * s) * α) s := by
      have hd := (Real.hasDerivAt_exp (α * s)).comp s ((hasDerivAt_id s).const_mul α)
      simpa only [Function.comp_def, mul_one] using hd
    have hval : HasDerivAt (fun r ↦ jumpSemigroup q r V x - β / α)
        (jumpSemigroup q s (jumpGenerator q V) x) s :=
      (hasDerivAt_jumpSemigroup_backward q V x s).sub_const (β / α)
    refine (hexp.mul hval).congr_deriv ?_
    have hαne : α ≠ 0 := hα.ne'
    dsimp only [g']; field_simp [hαne]; ring
  have hg_nonpos (s : ℝ) (hs : s ∈ Set.Icc 0 t) : g' s ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) ?_
    have hpt : ∀ y, ((jumpGenerator q V + α • V - fun _ : S ↦ β) : S → ℝ) y ≤ (0 : S → ℝ) y :=
      fun y ↦ by
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linarith [hdrift y]
    have hmono := jumpSemigroup_mono hq hs.1 hpt x
    rw [map_sub, map_add, map_smul, jumpSemigroup_const, map_zero] at hmono
    simpa only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hmono
  have hle : g t ≤ g 0 := le_of_hasDerivAt_nonpos ht (fun s _ ↦ hg_deriv s) hg_nonpos
  have h0 : g 0 = V x - β / α := by simp [g]
  rw [h0] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-α * t))
  have hcancel : Real.exp (-α * t) * g t = jumpSemigroup q t V x - β / α := by
    dsimp only [g]
    rw [← mul_assoc, ← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero, one_mul]
  rw [hcancel] at hmul; linarith

/-- Sharp finite-horizon absorbed-hit occupation decomposition: for $T \ge 0$ and $f \ge 0$,
$G_T^q f(x) \le G_T^{q_A} (\mathbf{1}_{A^c} f)(x) + P_T^{q_A} (\mathbf{1}_A G_T^q f)(x)$. -/
theorem greenOccupation_le_absorbed_compl_indicator_add_semigroup {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (A : Set S) {f : S → ℝ} (hf : ∀ y, 0 ≤ f y) {T : ℝ}
    (hT : 0 ≤ T) (x : S) :
    greenOccupation q T f x ≤
      greenOccupation (absorbedJumpRate q A) T (Aᶜ.indicator f) x +
        jumpSemigroup (absorbedJumpRate q A) T (A.indicator (greenOccupation q T f)) x := by
  classical
  set qA := absorbedJumpRate q A
  let u (b : ℝ) : S → ℝ := greenOccupation q b f
  let h (s : ℝ) (η : S) : ℝ := if η ∈ A then u T η else u (T - s) η
  let h' (s : ℝ) (η : S) : ℝ := if η ∈ A then 0 else -jumpSemigroup q (T - s) f η
  let ψ (s : ℝ) : ℝ := greenOccupation qA s (Aᶜ.indicator f) x + jumpSemigroup qA s (h s) x
  let ψ' (s : ℝ) : ℝ := jumpSemigroup qA s (Aᶜ.indicator f + jumpGenerator qA (h s) + h' s) x
  have hh_deriv (s : ℝ) : HasDerivAt h (h' s) s := by
    refine hasDerivAt_pi.mpr fun η ↦ ?_
    by_cases hη : η ∈ A
    · simp only [h, h', hη, ↓reduceIte]; exact hasDerivAt_const s (u T η)
    · simp only [h, h', hη, ↓reduceIte]
      have hd := (hasDerivAt_greenOccupation q f η (T - s)).comp s
        ((hasDerivAt_const s T).sub (hasDerivAt_id s))
      simpa only [u, Function.comp_def, zero_sub, mul_neg_one] using hd
  have hψ_deriv (s : ℝ) : HasDerivAt ψ (ψ' s) s := by
    have hd1 := hasDerivAt_greenOccupation qA (Aᶜ.indicator f) x s
    have hd2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) x).hasFDerivAt
      |>.comp_hasDerivAt s ((hasDerivAt_jumpSemigroup_clm qA s).clm_apply (hh_deriv s))
    refine (hd1.add hd2).congr_deriv ?_
    simp only [ψ', ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
      jumpGeneratorCLM_apply, jumpGenerator_jumpSemigroup_comm, map_add, Pi.add_apply]; ring
  have hψ_nonneg (s : ℝ) (hs : s ∈ Set.Icc 0 T) : 0 ≤ ψ' s := by
    refine jumpSemigroup_nonneg (hq.absorbedJumpRate A) hs.1 (fun ζ ↦ ?_) x
    simp only [Pi.add_apply]
    by_cases hζ : ζ ∈ A
    · rw [Set.indicator_of_notMem (fun hc : ζ ∈ Aᶜ ↦ hc hζ),
        jumpGenerator_absorbedJumpRate_of_mem q _ hζ]; simp [h', hζ]
    · rw [Set.indicator_of_mem (show ζ ∈ Aᶜ from hζ),
        jumpGenerator_absorbedJumpRate_of_notMem q _ hζ]
      have hsub : f ζ + jumpGenerator q (h s) ζ + h' s ζ =
          jumpGenerator q (h s - u (T - s)) ζ := by
        have hftc := jumpGenerator_greenOccupation_eq_sub q (T - s) f ζ
        have h3 : h' s ζ = -jumpSemigroup q (T - s) f ζ := by simp [h', hζ]
        rw [jumpGenerator_sub, Pi.sub_apply, h3]; dsimp only [u]; linarith
      rw [hsub]
      refine jumpGenerator_nonneg_of_isMin (fun ξ ↦ ?_) hq
      simp only [Pi.sub_apply]; rw [show h s ζ - u (T - s) ζ = 0 by simp [h, hζ]]
      by_cases hξ : ξ ∈ A
      · simp only [h, hξ, ↓reduceIte, sub_nonneg]
        exact greenOccupation_mono_time hq (sub_nonneg.mpr hs.2) (sub_le_self T hs.1) hf ξ
      · simp [h, hξ]
  have hle : ψ 0 ≤ ψ T := le_of_hasDerivAt_nonneg hT (fun s _ ↦ hψ_deriv s) hψ_nonneg
  have h0 : ψ 0 = greenOccupation q T f x := by
    have hh0 : h 0 = u T := by ext η; by_cases hη : η ∈ A <;> simp [h, hη]
    simp only [ψ, greenOccupation_zero, zero_add, hh0, jumpSemigroup_zero_apply, u]
  have hTend : ψ T = greenOccupation qA T (Aᶜ.indicator f) x +
      jumpSemigroup qA T (A.indicator (u T)) x := by
    have hhT : h T = A.indicator (u T) := by ext η; by_cases hη : η ∈ A <;> simp [h, hη, u]
    simp only [ψ, hhT]
  linarith

/-- Finite-horizon absorbed-hit occupation decomposition: for $T \ge 0$ and $f \ge 0$,
$G_T^q f(x) \le G_T^{q_A} f(x) + P_T^{q_A} (\mathbf{1}_A G_T^q f)(x)$. -/
theorem greenOccupation_le_absorbed_add_semigroup {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    (A : Set S) {f : S → ℝ} (hf : ∀ y, 0 ≤ f y) {T : ℝ} (hT : 0 ≤ T) (x : S) :
    greenOccupation q T f x ≤
      greenOccupation (absorbedJumpRate q A) T f x +
        jumpSemigroup (absorbedJumpRate q A) T (A.indicator (greenOccupation q T f)) x := by
  linarith [greenOccupation_le_absorbed_compl_indicator_add_semigroup hq A hf hT x,
    greenOccupation_mono_fun (hq.absorbedJumpRate A) hT (f := Aᶜ.indicator f) (g := f)
      (fun y ↦ Set.indicator_le_self' (fun _ _ ↦ hf y) y) x]

end GreenOccupation

/-! ### Finite birth--death chain expected hitting time to `0` (resistance formula) -/

section FinBirthDeath

/-- Nearest-neighbor birth--death jump rate kernel on `Fin (N + 1)`: state $k$ jumps up to $k + 1$
at rate $b(k)$ (for $k < N$) and down to $k - 1$ at rate $d(k)$ (for $k \ge 1$). -/
def finBirthDeathRate {N : ℕ} (b d : Fin (N + 1) → ℝ) (x y : Fin (N + 1)) : ℝ :=
  if y.1 = x.1 + 1 then b x else if x.1 = y.1 + 1 then d x else 0

/-- Entrywise definitional expansion of `finBirthDeathRate`. -/
theorem finBirthDeathRate_def {N : ℕ} (b d : Fin (N + 1) → ℝ) (x y : Fin (N + 1)) :
    finBirthDeathRate b d x y =
      if y.1 = x.1 + 1 then b x else if x.1 = y.1 + 1 then d x else 0 := rfl

/-- Diagonal entries of `finBirthDeathRate` vanish identically. -/
@[simp, grind =] theorem finBirthDeathRate_diag {N : ℕ} (b d : Fin (N + 1) → ℝ)
    (x : Fin (N + 1)) : finBirthDeathRate b d x x = 0 := by simp [finBirthDeathRate_def]

/-- Upward step rate of `finBirthDeathRate` from $k$ to $k + 1$. -/
theorem finBirthDeathRate_succ {N : ℕ} (b d : Fin (N + 1) → ℝ) {k : ℕ} (hk : k < N) :
    finBirthDeathRate b d ⟨k, by omega⟩ ⟨k + 1, by omega⟩ = b ⟨k, by omega⟩ := by
  simp [finBirthDeathRate_def]

/-- Downward step rate of `finBirthDeathRate` from $k + 1$ to $k$. -/
theorem finBirthDeathRate_pred {N : ℕ} (b d : Fin (N + 1) → ℝ) {k : ℕ} (hk : k < N) :
    finBirthDeathRate b d ⟨k + 1, by omega⟩ ⟨k, by omega⟩ = d ⟨k + 1, by omega⟩ := by
  simp only [finBirthDeathRate_def]; split_ifs <;> [omega; rfl]

/-- Off-diagonal nonnegativity of `finBirthDeathRate` for nonnegative birth and death rates. -/
theorem hasNonnegOffDiag_finBirthDeathRate {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hb : ∀ k : Fin (N + 1), k.1 < N → 0 ≤ b k) (hd : ∀ k : Fin (N + 1), 1 ≤ k.1 → 0 ≤ d k) :
    HasNonnegOffDiag (finBirthDeathRate b d) := fun x y _ ↦ by
  simp only [finBirthDeathRate_def]; split_ifs with h1 h2
  · exact hb x (by omega)
  · exact hd x (by omega)
  · exact le_rfl

/-- Off-diagonal nonnegativity of the `0`-absorbed birth--death rate kernel. -/
theorem hasNonnegOffDiag_absorbedJumpRate_finBirthDeathRate {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hb : ∀ k : Fin (N + 1), 1 ≤ k.1 → k.1 < N → 0 ≤ b k)
    (hd : ∀ k : Fin (N + 1), 1 ≤ k.1 → 0 ≤ d k) :
    HasNonnegOffDiag (absorbedJumpRate (finBirthDeathRate b d) {0}) := fun x y _ ↦ by
  by_cases hx : x = 0
  · rw [absorbedJumpRate_of_mem _ (Set.mem_singleton_iff.mpr hx)]
  · rw [absorbedJumpRate_of_notMem _ (Set.mem_singleton_iff.not.mpr hx), finBirthDeathRate_def]
    have hx1 : 1 ≤ x.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hx)
    split_ifs with h1 h2
    · exact hb x hx1 (by omega)
    · exact hd x hx1
    · exact le_rfl

/-- Explicit tridiagonal evaluation of `jumpGenerator (finBirthDeathRate b d)`. -/
theorem jumpGenerator_finBirthDeathRate {N : ℕ} (b d g : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    jumpGenerator (finBirthDeathRate b d) g k =
      (if hk : k.1 < N then b k * (g ⟨k.1 + 1, by omega⟩ - g k) else 0) +
      (if hk : 1 ≤ k.1 then d k * (g ⟨k.1 - 1, by omega⟩ - g k) else 0) := by
  rw [jumpGenerator_apply]
  have hsplit : ∀ y : Fin (N + 1), finBirthDeathRate b d k y * (g y - g k) =
      (if y.1 = k.1 + 1 then b k * (g y - g k) else 0) +
      (if k.1 = y.1 + 1 then d k * (g y - g k) else 0) := fun y ↦ by
    simp only [finBirthDeathRate_def]; split_ifs with h1 h2 <;> [omega; simp; simp; simp]
  simp_rw [hsplit, Finset.sum_add_distrib]; congr 1
  · split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k.1 + 1, by omega⟩]
      · simp
      · intro y _ hy; simp [show y.1 ≠ k.1 + 1 from fun h ↦ hy (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun y _ ↦ by rw [ite_eq_right]; intro h; omega
  · split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k.1 - 1, by omega⟩]
      · rw [ite_eq_left]; exact (Nat.sub_add_cancel hk).symm
      · intro y _ hy; rw [ite_eq_right]; intro h
        exact (hy (Fin.ext (show y.1 = k.1 - 1 by omega))).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun y _ ↦ by rw [ite_eq_right]; intro h; omega

/-- Reversible stationary weights $\pi_k$ for the finite birth--death chain on `Fin (N + 1)`,
normalized by $\pi_1 = 1$ with $\pi_{k+1} = \pi_k b_k / d_{k+1}$ for $1 \le k < N$ ($\pi_0 = 0$). -/
def finBirthDeathWeight {N : ℕ} (b d : Fin (N + 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  if k.1 = 0 then 0
  else ∏ m ∈ Finset.Ico 1 k.1,
    if hm : m < N then b ⟨m, by omega⟩ / d ⟨m + 1, by omega⟩ else 1

/-- Definitional expansion of `finBirthDeathWeight`. -/
theorem finBirthDeathWeight_def {N : ℕ} (b d : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    finBirthDeathWeight b d k = if k.1 = 0 then 0 else
      ∏ m ∈ Finset.Ico 1 k.1,
        if hm : m < N then b ⟨m, by omega⟩ / d ⟨m + 1, by omega⟩ else 1 := rfl

/-- At state `0`, `finBirthDeathWeight` vanishes by convention. -/
@[simp] theorem finBirthDeathWeight_zero {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    finBirthDeathWeight b d 0 = 0 := by simp [finBirthDeathWeight_def]

/-- Normalization $\pi_1 = 1$ of `finBirthDeathWeight` when $N \ge 1$. -/
theorem finBirthDeathWeight_one {N : ℕ} (hN : 1 ≤ N) (b d : Fin (N + 1) → ℝ) :
    finBirthDeathWeight b d ⟨1, by omega⟩ = 1 := by simp [finBirthDeathWeight_def]

/-- One-step recurrence $\pi_{k+1} = \pi_k b_k / d_{k+1}$ for $1 \le k < N$. -/
theorem finBirthDeathWeight_succ {N : ℕ} (b d : Fin (N + 1) → ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k < N) : finBirthDeathWeight b d ⟨k + 1, by omega⟩ =
      finBirthDeathWeight b d ⟨k, by omega⟩ * b ⟨k, by omega⟩ / d ⟨k + 1, by omega⟩ := by
  have hk0 : k ≠ 0 := by omega
  simp only [finBirthDeathWeight_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    hk0, Finset.prod_Ico_succ_top hk1, hkN, ↓reduceDIte]
  ring

/-- Detailed balance $\pi_{k+1} d_{k+1} = \pi_k b_k$ for $1 \le k < N$ when $d_{k+1} \ne 0$. -/
theorem finBirthDeathWeight_mul_death_eq {N : ℕ} (b d : Fin (N + 1) → ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkN : k < N) (hd : d ⟨k + 1, by omega⟩ ≠ 0) :
    finBirthDeathWeight b d ⟨k + 1, by omega⟩ * d ⟨k + 1, by omega⟩ =
      finBirthDeathWeight b d ⟨k, by omega⟩ * b ⟨k, by omega⟩ := by
  rw [finBirthDeathWeight_succ b d hk1 hkN, div_mul_cancel₀ _ hd]

/-- Nonnegativity of `finBirthDeathWeight` under nonnegative rates. -/
theorem finBirthDeathWeight_nonneg {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hb : ∀ k : Fin (N + 1), 1 ≤ k.1 → k.1 < N → 0 ≤ b k)
    (hd : ∀ k : Fin (N + 1), 1 ≤ k.1 → 0 ≤ d k) (k : Fin (N + 1)) :
    0 ≤ finBirthDeathWeight b d k := by
  simp only [finBirthDeathWeight_def]; split_ifs with hk
  · exact le_rfl
  · refine Finset.prod_nonneg fun m hm ↦ ?_; split_ifs with hN
    · exact div_nonneg (hb ⟨m, by omega⟩ (Finset.mem_Ico.mp hm).1 hN)
        (hd ⟨m + 1, by omega⟩ (Nat.succ_le_succ (Nat.zero_le m)))
    · exact zero_le_one

/-- Strict positivity of `finBirthDeathWeight` at $k \ge 1$ for strictly positive rates. -/
theorem finBirthDeathWeight_pos {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hb : ∀ k : Fin (N + 1), 1 ≤ k.1 → k.1 < N → 0 < b k)
    (hd : ∀ k : Fin (N + 1), 1 ≤ k.1 → 0 < d k) {k : Fin (N + 1)} (hk : 1 ≤ k.1) :
    0 < finBirthDeathWeight b d k := by
  simp only [finBirthDeathWeight_def, show k.1 ≠ 0 by omega, ↓reduceIte]
  refine Finset.prod_pos fun m hm ↦ ?_; split_ifs with hN
  · exact div_pos (hb ⟨m, by omega⟩ (Finset.mem_Ico.mp hm).1 hN)
      (hd ⟨m + 1, by omega⟩ (Nat.succ_le_succ (Nat.zero_le m)))
  · exact zero_lt_one

/-- Exact resistance potential for the expected hitting time to `0` of the finite birth--death
chain on `Fin (N + 1)`:
$$h(k) = \sum_{j=1}^{k} \sum_{i=j}^{N} \frac{1}{d_j} \prod_{m=j}^{i-1} \frac{b_m}{d_{m+1}}$$
(equal to $\sum_{j=1}^k \sum_{i=j}^N \frac{\pi_i}{\pi_j d_j}$ whenever all $\pi_j \ne 0$,
and well-defined without $0/0$ degeneracy when some birth rates vanish). -/
def finBirthDeathHitTime {N : ℕ} (b d : Fin (N + 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k.1, ∑ i ∈ Finset.Icc j N,
    if hj : j ≤ N then
      (1 / d ⟨j, by omega⟩) * ∏ m ∈ Finset.Ico j i,
        if hm : m < N then b ⟨m, by omega⟩ / d ⟨m + 1, by omega⟩ else 1
    else 0

/-- Definitional expansion of `finBirthDeathHitTime`. -/
theorem finBirthDeathHitTime_def {N : ℕ} (b d : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    finBirthDeathHitTime b d k =
      ∑ j ∈ Finset.Icc 1 k.1, ∑ i ∈ Finset.Icc j N,
        if hj : j ≤ N then
          (1 / d ⟨j, by omega⟩) * ∏ m ∈ Finset.Ico j i,
            if hm : m < N then b ⟨m, by omega⟩ / d ⟨m + 1, by omega⟩ else 1
        else 0 := rfl

/-- At the absorbing state `0`, `finBirthDeathHitTime` equals `0`. -/
@[simp] theorem finBirthDeathHitTime_zero {N : ℕ} (b d : Fin (N + 1) → ℝ) :
    finBirthDeathHitTime b d 0 = 0 := by simp [finBirthDeathHitTime_def]

/-- Nonnegativity of `finBirthDeathHitTime` for $b_k \ge 0$ and $d_k > 0$ ($k \ge 1$). -/
theorem finBirthDeathHitTime_nonneg {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hb : ∀ k : Fin (N + 1), 1 ≤ k.1 → k.1 < N → 0 ≤ b k)
    (hd : ∀ k : Fin (N + 1), 1 ≤ k.1 → 0 < d k) (k : Fin (N + 1)) :
    0 ≤ finBirthDeathHitTime b d k := by
  refine Finset.sum_nonneg fun j hj ↦ Finset.sum_nonneg fun i _ ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  split_ifs with hjN
  · refine mul_nonneg (one_div_nonneg.mpr (hd ⟨j, by omega⟩ hj1).le)
      (Finset.prod_nonneg fun m hm ↦ ?_)
    have hm1 : 1 ≤ m := hj1.trans (Finset.mem_Ico.mp hm).1
    split_ifs with hmN
    · exact div_nonneg (hb ⟨m, by omega⟩ hm1 hmN)
        (hd ⟨m + 1, by omega⟩ (Nat.succ_le_succ (Nat.zero_le m))).le
    · exact zero_le_one
  · exact le_rfl

/-- One-step increment of `finBirthDeathHitTime` from $k$ to $k + 1$ ($k < N$). -/
theorem finBirthDeathHitTime_succ_sub {N : ℕ} (b d : Fin (N + 1) → ℝ) {k : ℕ} (hk : k < N) :
    finBirthDeathHitTime b d ⟨k + 1, by omega⟩ - finBirthDeathHitTime b d ⟨k, by omega⟩ =
      ∑ i ∈ Finset.Icc (k + 1) N, (1 / d ⟨k + 1, by omega⟩) *
        ∏ m ∈ Finset.Ico (k + 1) i,
          if hm : m < N then b ⟨m, by omega⟩ / d ⟨m + 1, by omega⟩ else 1 := by
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
  simp only [finBirthDeathHitTime_def, hIcc, Finset.sum_insert hnot, add_sub_cancel_right]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [show k + 1 ≤ N from hk, ↓reduceDIte]

/-- Resistance-sum representation in terms of `finBirthDeathWeight` whenever all interior birth
and death rates are nonzero. -/
theorem finBirthDeathHitTime_eq_sum_weight {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hb : ∀ k : Fin (N + 1), 1 ≤ k.1 → k.1 < N → b k ≠ 0)
    (hd : ∀ k : Fin (N + 1), 1 ≤ k.1 → d k ≠ 0) (k : Fin (N + 1)) :
    finBirthDeathHitTime b d k =
      ∑ j ∈ Finset.Icc 1 k.1, ∑ i ∈ Finset.Icc j N,
        if hj : j ≤ N then if hi : i ≤ N then
          finBirthDeathWeight b d ⟨i, by omega⟩ /
            (finBirthDeathWeight b d ⟨j, by omega⟩ * d ⟨j, by omega⟩) else 0 else 0 := by
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hji : j ≤ i := (Finset.mem_Icc.mp hi).1
  have hiN : i ≤ N := (Finset.mem_Icc.mp hi).2
  have hjN : j ≤ N := hji.trans hiN
  simp only [hjN, hiN, ↓reduceDIte]
  set f : ℕ → ℝ := fun m ↦ if hm : m < N then b ⟨m, by omega⟩ / d ⟨m + 1, by omega⟩ else 1
  have hπi : finBirthDeathWeight b d ⟨i, by omega⟩ =
      finBirthDeathWeight b d ⟨j, by omega⟩ * ∏ m ∈ Finset.Ico j i, f m := by
    simp only [finBirthDeathWeight_def, show i ≠ 0 by omega, show j ≠ 0 by omega, ↓reduceIte]
    exact (Finset.prod_Ico_consecutive f hj1 hji).symm
  have hπj_ne : finBirthDeathWeight b d ⟨j, by omega⟩ ≠ 0 := by
    simp only [finBirthDeathWeight_def, show j ≠ 0 by omega, ↓reduceIte]
    refine Finset.prod_ne_zero_iff.mpr fun m hm ↦ ?_; split_ifs with hmN
    · exact div_ne_zero (hb ⟨m, by omega⟩ (Finset.mem_Ico.mp hm).1 hmN)
        (hd ⟨m + 1, by omega⟩ (Nat.succ_le_succ (Nat.zero_le m)))
    · exact one_ne_zero
  rw [hπi, mul_div_mul_left _ _ hπj_ne, one_div_mul_eq_div]

/-- **Exact Poisson equation** for `finBirthDeathHitTime`: for every non-absorbing state
$k \in \mathrm{Fin}(N + 1)$ ($1 \le k$), $(L_{q_{\{0\}}} h)(k) = -1$. -/
theorem jumpGenerator_absorbedJumpRate_finBirthDeathHitTime {N : ℕ} (b : Fin (N + 1) → ℝ)
    {d : Fin (N + 1) → ℝ} (hd : ∀ k : Fin (N + 1), 1 ≤ k.1 → d k ≠ 0)
    {k : Fin (N + 1)} (hk : 1 ≤ k.1) :
    jumpGenerator (absorbedJumpRate (finBirthDeathRate b d) {0})
      (finBirthDeathHitTime b d) k = -1 := by
  have hk_ne : k ≠ 0 := fun h ↦ by simp [h] at hk
  rw [jumpGenerator_absorbedJumpRate_of_notMem _ _ (Set.mem_singleton_iff.not.mpr hk_ne),
    jumpGenerator_finBirthDeathRate]; simp only [hk, ↓reduceDIte]
  set f : ℕ → ℝ := fun m ↦ if hm : m < N then b ⟨m, by omega⟩ / d ⟨m + 1, by omega⟩ else 1
  have hdown : finBirthDeathHitTime b d ⟨k.1 - 1, by omega⟩ - finBirthDeathHitTime b d k =
      -∑ i ∈ Finset.Icc k.1 N, (1 / d k) * ∏ m ∈ Finset.Ico k.1 i, f m := by
    have hsub := finBirthDeathHitTime_succ_sub b d (k := k.1 - 1) (by have := k.isLt; omega)
    rw [show (⟨k.1 - 1 + 1, by omega⟩ : Fin (N + 1)) = k from Fin.ext (Nat.sub_add_cancel hk)]
      at hsub
    simp only [Nat.sub_add_cancel hk] at hsub; linarith
  rw [hdown]; have hdk : d k ≠ 0 := hd k hk
  by_cases hkN : k.1 < N
  · simp only [hkN, ↓reduceDIte]
    rw [show finBirthDeathHitTime b d ⟨k.1 + 1, by omega⟩ - finBirthDeathHitTime b d k =
        ∑ i ∈ Finset.Icc (k.1 + 1) N, (1 / d ⟨k.1 + 1, by omega⟩) *
          ∏ m ∈ Finset.Ico (k.1 + 1) i, f m by
      simpa only [Fin.eta] using finBirthDeathHitTime_succ_sub b d hkN]
    have hIcc : Finset.Icc k.1 N = insert k.1 (Finset.Icc (k.1 + 1) N) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsum : d k * ∑ i ∈ Finset.Icc k.1 N, (1 / d k) * ∏ m ∈ Finset.Ico k.1 i, f m =
        1 + b k * ∑ i ∈ Finset.Icc (k.1 + 1) N,
          (1 / d ⟨k.1 + 1, by omega⟩) * ∏ m ∈ Finset.Ico (k.1 + 1) i, f m := by
      rw [hIcc, Finset.sum_insert (by simp), Finset.Ico_self, Finset.prod_empty, mul_one, mul_add,
        mul_one_div_cancel hdk, Finset.mul_sum, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.prod_eq_prod_Ico_succ_bot (by have := (Finset.mem_Icc.mp hi).1; omega),
        show f k.1 = b k / d ⟨k.1 + 1, by omega⟩ by simp only [f, hkN, ↓reduceDIte, Fin.eta],
        ← mul_assoc, mul_one_div_cancel hdk, one_mul]; ring
    linarith
  · simp only [hkN, ↓reduceDIte, zero_add]
    rw [show k.1 = N by have := k.isLt; omega, Finset.Icc_self, Finset.sum_singleton,
      Finset.Ico_self, Finset.prod_empty, mul_one]
    field_simp [hdk]

/-- **Foster--Lyapunov finite-horizon birth--death hitting-time bound**: for $T \ge 0$, $b_k \ge 0$,
and $d_k > 0$ ($k \ge 1$), the expected time spent outside `0` before absorption at `0` up to
horizon $T$ is at most `finBirthDeathHitTime b d k`. -/
theorem greenOccupation_absorbedJumpRate_finBirthDeathRate_le {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hb : ∀ k : Fin (N + 1), 1 ≤ k.1 → k.1 < N → 0 ≤ b k)
    (hd : ∀ k : Fin (N + 1), 1 ≤ k.1 → 0 < d k) {T : ℝ} (hT : 0 ≤ T) (k : Fin (N + 1)) :
    greenOccupation (absorbedJumpRate (finBirthDeathRate b d) {0}) T
      (Set.indicator {x : Fin (N + 1) | x ≠ 0} 1) k ≤ finBirthDeathHitTime b d k := by
  refine greenOccupation_le_of_jumpGenerator_add_nonpos
    (hasNonnegOffDiag_absorbedJumpRate_finBirthDeathRate hb fun m hm ↦ (hd m hm).le)
    hT (finBirthDeathHitTime_nonneg hb hd) (fun y ↦ ?_) k
  by_cases hy : y = 0
  · subst hy
    rw [jumpGenerator_absorbedJumpRate_of_mem _ _ (Set.mem_singleton 0),
      Set.indicator_of_notMem (by simp), add_zero]
  · have hy1 : 1 ≤ y.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hy)
    rw [jumpGenerator_absorbedJumpRate_finBirthDeathHitTime b (fun m hm ↦ (hd m hm).ne') hy1,
      Set.indicator_of_mem (show y ∈ {x : Fin (N + 1) | x ≠ 0} from hy), Pi.one_apply]
    linarith

/-- **Foster--Lyapunov infinite-horizon birth--death hitting-time potential bound**: the Green
potential of $\mathbf{1}_{\{x \ne 0\}}$ under the `0`-absorbed birth--death chain is bounded by
`ENNReal.ofReal (finBirthDeathHitTime b d k)`. -/
theorem greenPotential_absorbedJumpRate_finBirthDeathRate_le {N : ℕ} {b d : Fin (N + 1) → ℝ}
    (hb : ∀ k : Fin (N + 1), 1 ≤ k.1 → k.1 < N → 0 ≤ b k)
    (hd : ∀ k : Fin (N + 1), 1 ≤ k.1 → 0 < d k) (k : Fin (N + 1)) :
    greenPotential (absorbedJumpRate (finBirthDeathRate b d) {0})
      (Set.indicator {x : Fin (N + 1) | x ≠ 0} 1) k ≤
        ENNReal.ofReal (finBirthDeathHitTime b d k) :=
  iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
    (greenOccupation_absorbedJumpRate_finBirthDeathRate_le hb hd (Nat.cast_nonneg n) k)

end FinBirthDeath

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive and sharpness witness on any nontrivial finite state space: there exist a
`HasNonnegOffDiag` kernel, an absorbing singleton `{b}`, a nonnegative observable `f`, and a state
`a ∉ {b}` where the absorbed generator is nonzero while `greenOccupation q 1 f a > 0`. -/
theorem exists_greenOccupation_pos_and_absorbed_generator_ne_zero {S : Type*} [Fintype S]
    [Nontrivial S] : ∃ (q : S → S → ℝ) (A : Set S) (f : S → ℝ) (x : S),
      HasNonnegOffDiag q ∧ x ∉ A ∧
        jumpGenerator (absorbedJumpRate q A) f x ≠ 0 ∧ 0 < greenOccupation q 1 f x := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let q : S → S → ℝ := fun _ _ ↦ 1
  let f : S → ℝ := fun y ↦ if y = a then 1 else 0
  refine ⟨q, {b}, f, a, hasNonnegOffDiag_const_one, Set.mem_singleton_iff.not.mpr hab, ?_, ?_⟩
  · rw [jumpGenerator_absorbedJumpRate_of_notMem q f (Set.mem_singleton_iff.not.mpr hab),
      jumpGenerator_eq_sum_erase,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
    have hterm : q a b * (f b - f a) = -1 := by simp [q, f, hab.symm]
    have hrest : ∑ y ∈ (Finset.univ.erase a).erase b, q a y * (f y - f a) ≤ 0 :=
      Finset.sum_nonpos fun y hy ↦ by
        simp [q, f, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy)).1]
    linarith
  · rw [greenOccupation_def]
    refine intervalIntegral.integral_pos zero_lt_one
      (continuous_jumpSemigroup_eval q f a).continuousOn
      (fun s hs ↦ jumpSemigroup_nonneg hasNonnegOffDiag_const_one hs.1.le
        (fun y ↦ by dsimp only [f]; split_ifs <;> norm_num) a)
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [f]⟩

/-- Positive witness for the finite birth--death resistance formula on `Fin (N + 1)` ($N \ge 1$):
with unit rates $b \equiv 1, d \equiv 1$, `finBirthDeathHitTime` at state $1$ equals $N > 0$. -/
theorem exists_finBirthDeathHitTime_pos {N : ℕ} (hN : 1 ≤ N) :
    ∃ b d : Fin (N + 1) → ℝ,
      (∀ k : Fin (N + 1), 1 ≤ k.1 → k.1 < N → 0 < b k) ∧
      (∀ k : Fin (N + 1), 1 ≤ k.1 → 0 < d k) ∧
      finBirthDeathHitTime b d ⟨1, by omega⟩ = (N : ℝ) ∧
      0 < finBirthDeathHitTime b d ⟨1, by omega⟩ := by
  have hval : finBirthDeathHitTime (N := N) (fun _ ↦ 1) (fun _ ↦ 1) ⟨1, by omega⟩ = (N : ℝ) := by
    simp [finBirthDeathHitTime_def, hN]
  exact ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, hval,
    hval ▸ Nat.cast_pos.mpr hN⟩

/-- Sharpness / negative witness for the finite birth--death Poisson equation: dropping strict
positivity of death rates ($d_1 = 0$) makes the absorbed generator vanish at state `1`. -/
theorem exists_finBirthDeath_poisson_fails_of_zero_death :
    ∃ b d : Fin 2 → ℝ,
      (∀ k : Fin 2, 1 ≤ k.1 → k.1 < 1 → 0 ≤ b k) ∧
      (∀ k : Fin 2, 1 ≤ k.1 → 0 ≤ d k) ∧
      jumpGenerator (absorbedJumpRate (finBirthDeathRate b d) {0})
        (finBirthDeathHitTime b d) ⟨1, by omega⟩ ≠ -1 := by
  refine ⟨0, 0, fun _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, ?_⟩
  rw [jumpGenerator_absorbedJumpRate_of_notMem _ _ (by simp), jumpGenerator_finBirthDeathRate]
  norm_num

end Witnesses

end ProbabilityTheory

end
