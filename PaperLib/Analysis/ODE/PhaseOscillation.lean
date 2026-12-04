module

public import PaperLib.Analysis.ODE.GlobalRay
public import PaperLib.Analysis.ODE.Sturm
public import PaperLib.Order.Filter.HardyHull

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schrödinger Oscillation on Half-Lines, Sonin–Pólya, Trench's Envelope, and Phase Spaces

Building on `PaperLib.Analysis.ODE.Sturm`, `PaperLib.Analysis.ODE.GlobalRay`, and
`PaperLib.Order.Filter.HardyHull`, this module develops the reusable analytical theory of
second-order linear differential equations $Y'' + f Y = 0$ and $Y'' + g Y' + h Y = 0$ on half-lines
$[a, +\infty)$ and in real germ algebras at $+\infty$:

1. **Schrödinger equations on half-lines, Cauchy well-posedness, and Sturm oscillation**
   (`ODE.IsSchrodingerSolOn`, `ODE.IsMonicSecondOrderSolOn`, `ODE.GeneratesOscillationOn`,
   `ODE.GeneratesOscillationGerm`, `ODE.isSchrodingerSolOn_iff_contDiffOn_two`,
   `ODE.exists_isSchrodingerSolOn_ivp`, `ODE.eq_on_Ici_of_isSchrodingerSolOn`,
   `ODE.GeneratesOscillationOn.forall_sol_oscillates`, `ODE.generatesOscillationOn_iff_of_le`,
   `ODE.GeneratesOscillationOn.of_eventuallyLE`, `ODE.GeneratesOscillationGerm.of_le`,
   `ODE.isSchrodingerSolOn_const_sq_iff_exists_cos_affine`,
   `ODE.generatesOscillationOn_of_eventually_ge_pos`,
   `ODE.generatesOscillationGerm_of_ge_pos`): global IVP existence and uniqueness on $[a, +\infty)$,
   $C^2([a, +\infty))$ regularity, Sturm dichotomy, restriction invariance, Sturm comparison, and
   the harmonic-oscillator characterization.
2. **Critical points, Sonin–Pólya monotonicity, and Trench's envelope**
   (`ODE.existsUnique_critical_of_consecutive_zeros`, `ODE.sonin_polya_antitone`,
   `ODE.sonin_polya_monotone`, `ODE.sonin_polya_strictAnti`, `ODE.sonin_polya_strictMono`,
   `ODE.trench_linear_algebraic`, `ODE.trench_critical_envelope`): unique critical point between
   consecutive zeros, weak and strict Sonin–Pólya inequalities for $|y(t_i)|$, and Trench's
   Wronskian envelope formula $|y(t)| = |w| / \sqrt{(y_1'(t))^2 + (y_2'(t))^2}$.
3. **Sinusoid addition, phase parametrization, and zero-counting sequences**
   (`ODE.exists_cos_phase_shift`, `ODE.span_cos_sin_germ_eq`,
   `ODE.exists_linear_cos_sin_germ_iff`, `ODE.ParametrizesGermSubspace`,
   `ODE.IsDiscreteUnboundedAboveOn`, `ODE.zeroCountFun`, `ODE.SeqEventuallyLE`,
   `ODE.SeqComparable`, `ODE.SeqSameTail`).

## Main declarations

- `ODE.IsSchrodingerSolOn`, `ODE.IsMonicSecondOrderSolOn`, `ODE.GeneratesOscillationOn`,
  `ODE.GeneratesOscillationGerm`, `ODE.isSchrodingerSolOn_iff_contDiffOn_two`,
  `ODE.exists_isSchrodingerSolOn_ivp`, `ODE.eq_on_Ici_of_isSchrodingerSolOn`.
- `ODE.GeneratesOscillationOn.forall_sol_oscillates`, `ODE.generatesOscillationOn_iff_of_le`,
  `ODE.GeneratesOscillationOn.of_eventuallyLE`, `ODE.GeneratesOscillationGerm.of_le`,
  `ODE.isSchrodingerSolOn_cos_affine`, `ODE.isSchrodingerSolOn_const_sq_iff_exists_cos_affine`,
  `ODE.generatesOscillationOn_of_eventually_ge_pos`, `ODE.generatesOscillationGerm_of_ge_pos`.
- `ODE.existsUnique_critical_of_consecutive_zeros`, `ODE.sonin_polya_antitone`,
  `ODE.sonin_polya_monotone`, `ODE.sonin_polya_strictAnti`, `ODE.sonin_polya_strictMono`,
  `ODE.trench_linear_algebraic`, `ODE.trench_critical_envelope`.
- `ODE.exists_cos_phase_shift`, `ODE.span_cos_sin_germ_eq`, `ODE.exists_linear_cos_sin_germ_iff`,
  `ODE.ParametrizesGermSubspace`, `ODE.IsDiscreteUnboundedAboveOn`, `ODE.zeroCountFun`,
  `ODE.SeqEventuallyLE`, `ODE.SeqComparable`, `ODE.SeqSameTail`.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

namespace ODE

/-! ### 1. Sinusoid phase-shift representation -/

/-- Pointwise sinusoid phase-shift formula: for every $a, b \in \mathbb{R}$, there exists
$d \in \mathbb{R}$ such that $a \cos \theta + b \sin \theta = \sqrt{a^2 + b^2} \cos(\theta + d)$ for
all $\theta \in \mathbb{R}$. -/
theorem exists_cos_phase_shift (a b : ℝ) :
    ∃ d : ℝ, ∀ θ : ℝ, a * Real.cos θ + b * Real.sin θ =
      Real.sqrt (a ^ 2 + b ^ 2) * Real.cos (θ + d) := by
  by_cases hab : a = 0 ∧ b = 0
  · refine ⟨0, fun θ ↦ ?_⟩
    rw [hab.1, hab.2]; simp
  · have hpos_sq : 0 < a ^ 2 + b ^ 2 := by
      by_contra hle
      push Not at hle
      have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
      have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
      exact hab ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩
    set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos_sq
    have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hpos_sq.le
    have habs_le : |a / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos]
      exact Real.abs_le_sqrt (by linarith [sq_nonneg b])
    obtain ⟨hx1, hx2⟩ := abs_le.mp habs_le
    set θ₀ : ℝ := Real.arccos (a / r)
    have hcos : Real.cos θ₀ = a / r := Real.cos_arccos hx1 hx2
    have hsin : Real.sin θ₀ = |b| / r := by
      rw [Real.sin_arccos]
      have h1 : 1 - (a / r) ^ 2 = (|b| / r) ^ 2 := by
        rw [div_pow, div_pow, sq_abs]
        field_simp [hr_pos.ne']
        linear_combination hr_sq
      rw [h1, Real.sqrt_sq (div_nonneg (abs_nonneg b) hr_pos.le)]
    rcases le_or_gt b 0 with hb | hb
    · refine ⟨θ₀, fun θ ↦ ?_⟩
      rw [Real.cos_add, hcos, hsin, abs_of_nonpos hb]
      field_simp [hr_pos.ne']
      ring
    · refine ⟨-θ₀, fun θ ↦ ?_⟩
      rw [show θ + -θ₀ = θ - θ₀ from sub_eq_add_neg θ θ₀, Real.cos_sub, hcos, hsin,
        abs_of_pos hb]
      field_simp [hr_pos.ne']

/-! ### 2. Schrödinger equations on rays, Cauchy well-posedness, and Sturm oscillation -/

/-- `y` solves the Schrödinger equation $Y'' + f Y = 0$ on $[a, +\infty)$ in Sturm–Liouville
derivative form with unit weight `1` and first derivative `derivWithin y (Ici a)`. -/
def IsSchrodingerSolOn (f y : ℝ → ℝ) (a : ℝ) : Prop :=
  IsSturmLiouvilleSolOn (fun _ ↦ 1) f y (derivWithin y (Ici a)) (Ici a)

@[simp] theorem isSchrodingerSolOn_iff {f y : ℝ → ℝ} {a : ℝ} :
    IsSchrodingerSolOn f y a ↔
      IsSturmLiouvilleSolOn (fun _ ↦ 1) f y (derivWithin y (Ici a)) (Ici a) :=
  Iff.rfl

/-- `y` solves the general monic second-order linear ODE $Y'' + g Y' + h Y = 0$ on $[a, +\infty)$.
-/
def IsMonicSecondOrderSolOn (g h y : ℝ → ℝ) (a : ℝ) : Prop :=
  ContDiffOn ℝ 2 y (Ici a) ∧
    ∀ t ∈ Ici a, HasDerivWithinAt (derivWithin y (Ici a))
      (-(g t * derivWithin y (Ici a) t + h t * y t)) (Ici a) t

@[simp] theorem isMonicSecondOrderSolOn_iff {g h y : ℝ → ℝ} {a : ℝ} :
    IsMonicSecondOrderSolOn g h y a ↔
      ContDiffOn ℝ 2 y (Ici a) ∧
        ∀ t ∈ Ici a, HasDerivWithinAt (derivWithin y (Ici a))
          (-(g t * derivWithin y (Ici a) t + h t * y t)) (Ici a) t :=
  Iff.rfl

/-- `f` generates oscillation on $[a, +\infty)$ if $f$ is continuous on $[a, +\infty)$ and some
nonzero solution of $Y'' + f Y = 0$ on $[a, +\infty)$ has arbitrarily large zeros. -/
def GeneratesOscillationOn (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ContinuousOn f (Ici a) ∧
    ∃ y : ℝ → ℝ, IsSchrodingerSolOn f y a ∧ (∃ t ≥ a, y t ≠ 0) ∧
      ∀ T ≥ a, ∃ t ≥ T, y t = 0

@[simp] theorem generatesOscillationOn_iff {f : ℝ → ℝ} {a : ℝ} :
    GeneratesOscillationOn f a ↔
      ContinuousOn f (Ici a) ∧
        ∃ y : ℝ → ℝ, IsSchrodingerSolOn f y a ∧ (∃ t ≥ a, y t ≠ 0) ∧
          ∀ T ≥ a, ∃ t ≥ T, y t = 0 :=
  Iff.rfl

/-- A germ `f ∈ Germ atTop ℝ` generates oscillation if `f ∈ 𝒞` and some continuous representative
generates oscillation on a half-line `[a, +∞)`. -/
def GeneratesOscillationGerm (f : Germ (α := ℝ) atTop ℝ) : Prop :=
  f ∈ Filter.Germ.eventuallyContSubring ∧
    ∃ a : ℝ, ∃ g : ℝ → ℝ, f = (g : Germ (α := ℝ) atTop ℝ) ∧ GeneratesOscillationOn g a

@[simp] theorem generatesOscillationGerm_iff {f : Germ (α := ℝ) atTop ℝ} :
    GeneratesOscillationGerm f ↔
      f ∈ Filter.Germ.eventuallyContSubring ∧
        ∃ a : ℝ, ∃ g : ℝ → ℝ, f = (g : Germ (α := ℝ) atTop ℝ) ∧ GeneratesOscillationOn g a :=
  Iff.rfl

/-- When `f` is continuous on `[a, +∞)`, `IsSchrodingerSolOn f y a` is equivalent to
`ContDiffOn ℝ 2 y (Ici a)` together with
`derivWithin (derivWithin y (Ici a)) (Ici a) t + f t * y t = 0` for all `t ∈ Ici a`. -/
theorem isSchrodingerSolOn_iff_contDiffOn_two {f y : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Ici a)) :
    IsSchrodingerSolOn f y a ↔
      ContDiffOn ℝ 2 y (Ici a) ∧
        ∀ t ∈ Ici a, derivWithin (derivWithin y (Ici a)) (Ici a) t + f t * y t = 0 := by
  have hud : UniqueDiffOn ℝ (Ici a) := uniqueDiffOn_Ici a
  constructor
  · intro hy
    have hdiff_y : DifferentiableOn ℝ y (Ici a) :=
      fun t ht ↦ (hy.hasDerivWithinAt_left ht).differentiableWithinAt
    have hdiff_y1 : DifferentiableOn ℝ (derivWithin y (Ici a)) (Ici a) :=
      fun t ht ↦ (hy.hasDerivWithinAt_right ht).differentiableWithinAt
    have hd2_eq : ∀ t ∈ Ici a,
        derivWithin (derivWithin y (Ici a)) (Ici a) t = -(f t * y t) :=
      fun t ht ↦ (hy.hasDerivWithinAt_right ht).derivWithin (hud t ht)
    have hcont_d2 : ContinuousOn (derivWithin (derivWithin y (Ici a)) (Ici a)) (Ici a) :=
      (hf.mul hy.continuousOn_left).neg.congr hd2_eq
    have hc1_y1 : ContDiffOn ℝ 1 (derivWithin y (Ici a)) (Ici a) :=
      (contDiffOn_one_iff_derivWithin hud).mpr ⟨hdiff_y1, hcont_d2⟩
    have hc2_y : ContDiffOn ℝ 2 y (Ici a) := by
      rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
      exact ⟨hdiff_y, by simp, hc1_y1⟩
    exact ⟨hc2_y, fun t ht ↦ by rw [hd2_eq t ht]; ring⟩
  · rintro ⟨hc2, heq⟩
    rw [IsSchrodingerSolOn, isSturmLiouvilleSolOn_iff]
    have h1 := (contDiffOn_succ_iff_derivWithin (n := 1) hud).mp hc2
    have h2 := (contDiffOn_one_iff_derivWithin hud).mp h1.2.2
    intro t ht
    have hd1 : HasDerivWithinAt y (derivWithin y (Ici a) t / 1) (Ici a) t := by
      rw [div_one]; exact (h1.1 t ht).hasDerivWithinAt
    have hd2 : HasDerivWithinAt (derivWithin y (Ici a)) (-(f t * y t)) (Ici a) t := by
      have hval : derivWithin (derivWithin y (Ici a)) (Ici a) t = -(f t * y t) :=
        eq_neg_of_add_eq_zero_left (heq t ht)
      exact hval ▸ (h2.1 t ht).hasDerivWithinAt
    exact ⟨zero_lt_one, hd1, hd2⟩

/-- Restricting a Schrödinger solution from `[a, +∞)` to `[b, +∞)` (`a ≤ b`). -/
theorem IsSchrodingerSolOn.mono {f y : ℝ → ℝ} {a b : ℝ} (hy : IsSchrodingerSolOn f y a)
    (hab : a ≤ b) : IsSchrodingerSolOn f y b := by
  have hsub : Ici b ⊆ Ici a := Ici_subset_Ici.mpr hab
  have hd_eq : ∀ s ∈ Ici b, derivWithin y (Ici b) s = derivWithin y (Ici a) s := fun s hs ↦ by
    have hd : HasDerivWithinAt y (derivWithin y (Ici a) s) (Ici b) s := by
      simpa only [div_one] using (hy.hasDerivWithinAt_left (hsub hs)).mono hsub
    exact hd.derivWithin (uniqueDiffOn_Ici b s hs)
  rw [IsSchrodingerSolOn, isSturmLiouvilleSolOn_iff]
  intro t ht
  refine ⟨zero_lt_one, ?_, ?_⟩
  · rw [hd_eq t ht]
    exact (hy.hasDerivWithinAt_left (hsub ht)).mono hsub
  · exact ((hy.hasDerivWithinAt_right (hsub ht)).mono hsub).congr hd_eq (hd_eq t ht)

private lemma isSchrodingerSolOn_of_hasDerivAt {f y y₁ y₂ : ℝ → ℝ} {a : ℝ}
    (hd1 : ∀ t ∈ Ici a, HasDerivAt y (y₁ t) t)
    (hd2 : ∀ t ∈ Ici a, HasDerivAt y₁ (y₂ t) t)
    (heq : ∀ t ∈ Ici a, y₂ t + f t * y t = 0) :
    IsSchrodingerSolOn f y a := by
  have hd_eq : ∀ s ∈ Ici a, derivWithin y (Ici a) s = y₁ s := fun s hs ↦
    (hd1 s hs).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici a s hs)
  rw [IsSchrodingerSolOn, isSturmLiouvilleSolOn_iff]
  intro t ht
  refine ⟨zero_lt_one, ?_, ?_⟩
  · rw [hd_eq t ht, div_one]
    exact (hd1 t ht).hasDerivWithinAt
  · have hval : y₂ t = -(f t * y t) := eq_neg_of_add_eq_zero_left (heq t ht)
    exact ((hval ▸ (hd2 t ht).hasDerivWithinAt)).congr hd_eq (hd_eq t ht)

/-- **Cauchy zero-uniqueness on `[a, +∞)`**: if `f` is continuous on `[a, +∞)` and `y` solves
$Y'' + f Y = 0$ on `[a, +∞)` with `y t₀ = 0` and `derivWithin y (Ici a) t₀ = 0` at `t₀ ∈ Ici a`,
then `y` and `derivWithin y (Ici a)` vanish identically on `[a, +∞)`. -/
theorem IsSchrodingerSolOn.eq_zero_on_Ici {f y : ℝ → ℝ} {a t₀ : ℝ}
    (hf : ContinuousOn f (Ici a)) (hy : IsSchrodingerSolOn f y a)
    (ht₀ : t₀ ∈ Ici a) (hy0 : y t₀ = 0) (hy1 : derivWithin y (Ici a) t₀ = 0) :
    ∀ t ∈ Ici a, y t = 0 ∧ derivWithin y (Ici a) t = 0 := by
  intro t ht
  let R : ℝ := max t₀ t + 1
  have ht₀R : t₀ ∈ Icc a R := ⟨ht₀, by dsimp [R]; linarith [le_max_left t₀ t]⟩
  have htR : t ∈ Icc a R := ⟨ht, by dsimp [R]; linarith [le_max_right t₀ t]⟩
  exact eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const
    (hf.mono Icc_subset_Ici_self) (IsSturmLiouvilleSolOn.mono hy Icc_subset_Ici_self)
    ht₀R hy0 hy1 t htR

/-- **Cauchy IVP uniqueness on `[a, +∞)`**: two solutions of $Y'' + f Y = 0$ on `[a, +∞)` with
continuous `f` that agree in value and `derivWithin` at `t₀ ∈ Ici a` agree on `[a, +∞)`. -/
theorem eq_on_Ici_of_isSchrodingerSolOn {f y z : ℝ → ℝ} {a t₀ : ℝ}
    (hf : ContinuousOn f (Ici a))
    (hy : IsSchrodingerSolOn f y a) (hz : IsSchrodingerSolOn f z a)
    (ht₀ : t₀ ∈ Ici a) (h0 : y t₀ = z t₀)
    (h1 : derivWithin y (Ici a) t₀ = derivWithin z (Ici a) t₀) :
    ∀ t ∈ Ici a, y t = z t ∧ derivWithin y (Ici a) t = derivWithin z (Ici a) t := by
  intro t ht
  let R : ℝ := max t₀ t + 1
  have ht₀R : t₀ ∈ Icc a R := ⟨ht₀, by dsimp [R]; linarith [le_max_left t₀ t]⟩
  have htR : t ∈ Icc a R := ⟨ht, by dsimp [R]; linarith [le_max_right t₀ t]⟩
  exact eq_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const
    (hf.mono Icc_subset_Ici_self)
    (IsSturmLiouvilleSolOn.mono hy Icc_subset_Ici_self)
    (IsSturmLiouvilleSolOn.mono hz Icc_subset_Ici_self) ht₀R h0 h1 t htR

/-- **Global Cauchy IVP existence on `[a, +∞)`**: for any continuous `f` on `[a, +∞)` and initial
data `(c, d) : ℝ × ℝ`, there exists `y : ℝ → ℝ` solving $Y'' + f Y = 0$ on `[a, +∞)` with
`y a = c` and `derivWithin y (Ici a) a = d`. -/
theorem exists_isSchrodingerSolOn_ivp {f : ℝ → ℝ} {a : ℝ} (hf : ContinuousOn f (Ici a))
    (c d : ℝ) :
    ∃ y : ℝ → ℝ, IsSchrodingerSolOn f y a ∧ y a = c ∧ derivWithin y (Ici a) a = d := by
  let V : ℝ → ℝ × ℝ → ℝ × ℝ := fun s p ↦ (p.2, -(f (a + s) * p.1))
  let L : ℝ → ℝ := fun s ↦ 1 + |f (a + s)|
  have hf_shift : ContinuousOn (fun s ↦ f (a + s)) (Ici 0) :=
    hf.comp (continuous_const.add continuous_id).continuousOn
      fun s (hs : s ∈ Ici 0) ↦ mem_Ici.mpr (by linarith [mem_Ici.mp hs])
  have hL : ContinuousOn L (Ici 0) :=
    continuousOn_const.add (continuous_abs.comp_continuousOn hf_shift)
  have hV_cont : ∀ u : ℝ × ℝ, ContinuousOn (fun s ↦ V s u) (Ici 0) := fun u ↦
    continuousOn_const.prodMk ((hf_shift.mul continuousOn_const).neg)
  have hV_lip : ∀ s ∈ Ici 0, ∀ u v : ℝ × ℝ, ‖V s u - V s v‖ ≤ L s * ‖u - v‖ := by
    intro s _ u v
    have hL_nonneg : 0 ≤ L s := by dsimp [L]; positivity
    simp only [V, Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · calc |u.2 - v.2| = 1 * |u.2 - v.2| := (one_mul _).symm
        _ ≤ L s * |u.2 - v.2| :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (abs_nonneg _)
        _ ≤ L s * max |u.1 - v.1| |u.2 - v.2| :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hL_nonneg
    · have hsub_eq : -(f (a + s) * u.1) - -(f (a + s) * v.1) = -(f (a + s) * (u.1 - v.1)) := by
        ring
      rw [hsub_eq, abs_neg, abs_mul]
      calc |f (a + s)| * |u.1 - v.1|
          ≤ L s * |u.1 - v.1| :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)
        _ ≤ L s * max |u.1 - v.1| |u.2 - v.2| :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) hL_nonneg
  obtain ⟨x, hx⟩ := exists_isGlobalODESolutionIci hL hV_cont hV_lip (c, d)
  let y : ℝ → ℝ := fun t ↦ (x (t - a)).1
  let y₁ : ℝ → ℝ := fun t ↦ (x (t - a)).2
  have hshift_deriv : ∀ t ∈ Ici a,
      HasDerivWithinAt (fun r ↦ x (r - a)) (y₁ t, -(f t * y t)) (Ici a) t := by
    intro t ht
    have hta : t - a ∈ Ici 0 := mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp ht))
    have hd_sub : HasDerivWithinAt (fun r : ℝ ↦ r - a) 1 (Ici a) t :=
      ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt
    have hmaps : MapsTo (fun r : ℝ ↦ r - a) (Ici a) (Ici 0) :=
      fun r hr ↦ mem_Ici.mpr (sub_nonneg.mpr (mem_Ici.mp hr))
    have hcomp := (hx.hasDerivWithinAt hta).scomp t hd_sub hmaps
    have hsmul : (1 : ℝ) • V (t - a) (x (t - a)) = (y₁ t, -(f t * y t)) := by
      rw [one_smul]
      dsimp [V, y, y₁]
      rw [add_sub_cancel]
    exact hcomp.congr_deriv hsmul
  have hd_y : ∀ t ∈ Ici a, HasDerivWithinAt y (y₁ t) (Ici a) t :=
    fun t ht ↦ (hshift_deriv t ht).fst
  have hd_y₁ : ∀ t ∈ Ici a, HasDerivWithinAt y₁ (-(f t * y t)) (Ici a) t :=
    fun t ht ↦ (hshift_deriv t ht).snd
  have hdw_eq : ∀ t ∈ Ici a, derivWithin y (Ici a) t = y₁ t :=
    fun t ht ↦ (hd_y t ht).derivWithin (uniqueDiffOn_Ici a t ht)
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [IsSchrodingerSolOn, isSturmLiouvilleSolOn_iff]
    intro t ht
    refine ⟨zero_lt_one, ?_, (hd_y₁ t ht).congr hdw_eq (hdw_eq t ht)⟩
    rw [hdw_eq t ht, div_one]
    exact hd_y t ht
  · dsimp [y]; rw [sub_self, hx.apply_zero]
  · rw [hdw_eq a (le_rfl : a ∈ Ici a)]; dsimp [y₁]; rw [sub_self, hx.apply_zero]

/-- For a nonzero Schrödinger solution `y` on `[a, +∞)` with continuous `f`, germ oscillation
`IsOscillating (y : Germ atTop ℝ)` holds iff `y` has arbitrarily large zeros on `[a, +∞)`. -/
theorem IsSchrodingerSolOn.isOscillating_coe_iff {f y : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Ici a)) (hy : IsSchrodingerSolOn f y a)
    (hne : ∃ t ≥ a, y t ≠ 0) :
    Filter.Germ.IsOscillating (y : Germ (α := ℝ) atTop ℝ) ↔
      ∀ T ≥ a, ∃ t ≥ T, y t = 0 := by
  rw [Filter.Germ.isOscillating_iff, Filter.Germ.isNonOscillating_coe]
  constructor
  · intro hosc T hTa
    push Not at hosc
    rcases hosc with ⟨_, hnot_pos, hnot_neg⟩
    obtain ⟨t₁, ht₁T, ht₁_le⟩ := ((eventually_ge_atTop T).and_frequently hnot_pos).exists
    obtain ⟨t₂, ht₂T, ht₂_ge⟩ := ((eventually_ge_atTop T).and_frequently hnot_neg).exists
    have hmin_ge : T ≤ min t₁ t₂ := le_min ht₁T ht₂T
    have hcont_sub : ContinuousOn y (Icc (min t₁ t₂) (max t₁ t₂)) :=
      hy.continuousOn_left.mono fun s hs ↦ le_trans hTa (le_trans hmin_ge hs.1)
    rcases le_total t₁ t₂ with h12 | h21
    · rw [min_eq_left h12, max_eq_right h12] at hcont_sub
      obtain ⟨t, ht_mem, hyt⟩ := intermediate_value_Icc h12 hcont_sub ⟨ht₁_le, ht₂_ge⟩
      exact ⟨t, le_trans ht₁T ht_mem.1, hyt⟩
    · rw [min_eq_right h21, max_eq_left h21] at hcont_sub
      obtain ⟨t, ht_mem, hyt⟩ := intermediate_value_Icc' h21 hcont_sub ⟨ht₁_le, ht₂_ge⟩
      exact ⟨t, le_trans ht₂T ht_mem.1, hyt⟩
  · intro hzeros hnonosc
    rcases hnonosc with hev0 | hev_pos | hev_neg
    · obtain ⟨B, hB⟩ := eventually_atTop.mp hev0
      obtain ⟨t₀, ht₀a, hyt₀⟩ := hne
      let M : ℝ := max a B + 1
      have hMa : a ≤ M := by dsimp [M]; linarith [le_max_left a B]
      have hMB : B < M := by dsimp [M]; linarith [le_max_right a B]
      have hyM : y M = 0 := hB M hMB.le
      have hdM : derivWithin y (Ici a) M = 0 := by
        have heq_nhds : y =ᶠ[𝓝 M] fun _ ↦ (0 : ℝ) :=
          eventually_of_mem (Ioi_mem_nhds hMB) fun s (hs : B < s) ↦ hB s hs.le
        have hd0 : HasDerivWithinAt y 0 (Ici a) M :=
          ((hasDerivAt_const M (0 : ℝ)).congr_of_eventuallyEq heq_nhds).hasDerivWithinAt
        exact hd0.derivWithin (uniqueDiffOn_Ici a M hMa)
      exact hyt₀ ((hy.eq_zero_on_Ici hf hMa hyM hdM t₀ ht₀a).1)
    · obtain ⟨B, hB⟩ := eventually_atTop.mp hev_pos
      obtain ⟨t, ht, hyt⟩ := hzeros (max a B) (le_max_left a B)
      exact (hB t (le_trans (le_max_right a B) ht)).ne' hyt
    · obtain ⟨B, hB⟩ := eventually_atTop.mp hev_neg
      obtain ⟨t, ht, hyt⟩ := hzeros (max a B) (le_max_left a B)
      exact (hB t (le_trans (le_max_right a B) ht)).ne hyt

private lemma sturm_ray_zeros_of_comparison {g f u v : ℝ → ℝ} {c : ℝ}
    (hg : ContinuousOn g (Ici c)) (hf : ContinuousOn f (Ici c))
    (hle : ∀ t ∈ Ici c, g t ≤ f t)
    (hu : IsSchrodingerSolOn g u c) (hv : IsSchrodingerSolOn f v c)
    (hu_ne : ∃ t ≥ c, u t ≠ 0) (hu_zeros : ∀ T ≥ c, ∃ t ≥ T, u t = 0) :
    ∀ T ≥ c, ∃ t ≥ T, v t = 0 := by
  intro T hTc
  obtain ⟨s₀, hs₀T, hus₀⟩ := hu_zeros T hTc
  have hs₀c : c ≤ s₀ := le_trans hTc hs₀T
  by_cases hvs₀ : v s₀ = 0
  · exact ⟨s₀, hs₀T, hvs₀⟩
  · have hu_not_all_zero : ∃ m ∈ Icc s₀ (s₀ + 1), u m ≠ 0 := by
      by_contra hall
      push Not at hall
      let M : ℝ := s₀ + 1 / 2
      have hMc : c ≤ M := by dsimp [M]; linarith
      have huM : u M = 0 := hall M ⟨by dsimp [M]; linarith, by dsimp [M]; linarith⟩
      have hdM : derivWithin u (Ici c) M = 0 := by
        have heq_nhds : u =ᶠ[𝓝 M] fun _ ↦ (0 : ℝ) :=
          eventually_of_mem (Ioo_mem_nhds (by dsimp [M]; linarith : s₀ < M)
            (by dsimp [M]; linarith : M < s₀ + 1))
            fun s hs ↦ hall s ⟨hs.1.le, hs.2.le⟩
        exact ((hasDerivAt_const M (0 : ℝ)).congr_of_eventuallyEq
          heq_nhds).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici c M hMc)
      obtain ⟨t₀, ht₀c, hut₀⟩ := hu_ne
      exact hut₀ ((hu.eq_zero_on_Ici hg hMc huM hdM t₀ ht₀c).1)
    obtain ⟨m, hm_mem, hum⟩ := hu_not_all_zero
    obtain ⟨s₁, hs₁_ge, hus₁⟩ := hu_zeros (s₀ + 2) (by linarith)
    have hs₀₁ : s₀ < s₁ := by linarith
    have hm_sub : m ∈ Icc s₀ s₁ := ⟨hm_mem.1, by linarith [hm_mem.2]⟩
    have hsub_c : Icc s₀ s₁ ⊆ Ici c := fun s hs ↦ le_trans hs₀c hs.1
    obtain ⟨t, ht_ioo, hvt⟩ := exists_mem_Ioo_eq_zero_of_ne_zero_endpoint hs₀₁
      continuousOn_const (hg.mono hsub_c) continuousOn_const (hf.mono hsub_c)
      (fun _ _ ↦ le_rfl) (fun t ht ↦ hle t (hsub_c ht))
      (IsSturmLiouvilleSolOn.mono hu hsub_c) (IsSturmLiouvilleSolOn.mono hv hsub_c)
      hus₀ hus₁ ⟨m, hm_sub, hum⟩ (Or.inl hvs₀)
    exact ⟨t, le_trans hs₀T ht_ioo.1.le, hvt⟩

/-- **Sturm Oscillation Dichotomy**: if `f` generates oscillation on `[a, +∞)`, then *every*
solution `z` of $Y'' + f Y = 0$ on `[a, +∞)` has arbitrarily large zeros. -/
theorem GeneratesOscillationOn.forall_sol_oscillates {f z : ℝ → ℝ} {a : ℝ}
    (hf_osc : GeneratesOscillationOn f a) (hz : IsSchrodingerSolOn f z a) :
    ∀ T ≥ a, ∃ t ≥ T, z t = 0 := by
  obtain ⟨hf_cont, y, hy, hy_ne, hy_zeros⟩ := hf_osc
  exact sturm_ray_zeros_of_comparison hf_cont hf_cont (fun _ _ ↦ le_rfl) hy hz hy_ne hy_zeros

/-- **Sturm Comparison on half-lines**: if `g` generates oscillation on `[a, +∞)`, `f` is continuous
on `[b, +∞)`, and `g ≤ᶠ[atTop] f`, then `f` generates oscillation on `[b, +∞)`. -/
theorem GeneratesOscillationOn.of_eventuallyLE {g f : ℝ → ℝ} {a b : ℝ}
    (hg_osc : GeneratesOscillationOn g a) (hf_cont : ContinuousOn f (Ici b))
    (hle : g ≤ᶠ[atTop] f) : GeneratesOscillationOn f b := by
  obtain ⟨hg_cont, u, hu, ⟨t_u, htu_a, hut_u⟩, hu_zeros⟩ := hg_osc
  obtain ⟨M, hM⟩ := eventually_atTop.mp hle
  let c : ℝ := max a (max b M)
  have hca : a ≤ c := le_max_left _ _
  have hcb : b ≤ c := (le_max_left b M).trans (le_max_right a _)
  have hcM : M ≤ c := (le_max_right b M).trans (le_max_right a _)
  obtain ⟨z, hz, hzb, _⟩ := exists_isSchrodingerSolOn_ivp hf_cont 1 0
  have hz_ne_c : ∃ t ≥ c, z t ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzc : z c = 0 := hall c le_rfl
    have hdzc : derivWithin z (Ici b) c = 0 := by
      have heq_nhds : z =ᶠ[𝓝 (c + 1)] fun _ ↦ (0 : ℝ) :=
        eventually_of_mem (Ioi_mem_nhds (by linarith : c < c + 1))
          fun s (hs : c < s) ↦ hall s hs.le
      have hdc1 : derivWithin z (Ici b) (c + 1) = 0 :=
        ((hasDerivAt_const (c + 1) (0 : ℝ)).congr_of_eventuallyEq
          heq_nhds).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Ici b (c + 1) (mem_Ici.mpr (by linarith)))
      exact (hz.eq_zero_on_Ici hf_cont (mem_Ici.mpr (by linarith))
        (hall (c + 1) (by linarith)) hdc1 c (mem_Ici.mpr hcb)).2
    exact one_ne_zero (hzb ▸ (hz.eq_zero_on_Ici hf_cont (mem_Ici.mpr hcb) hzc hdzc b
      (mem_Ici.mpr le_rfl)).1)
  have hu_ne_c : ∃ t ≥ c, u t ≠ 0 := by
    by_contra hall
    push Not at hall
    have hdz : derivWithin u (Ici a) (c + 1) = 0 := by
      have heq_nhds : u =ᶠ[𝓝 (c + 1)] fun _ ↦ (0 : ℝ) :=
        eventually_of_mem (Ioi_mem_nhds (by linarith : c < c + 1))
          fun s (hs : c < s) ↦ hall s hs.le
      exact ((hasDerivAt_const (c + 1) (0 : ℝ)).congr_of_eventuallyEq
        heq_nhds).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici a (c + 1) (mem_Ici.mpr (by linarith)))
    exact hut_u ((hu.eq_zero_on_Ici hg_cont (mem_Ici.mpr (by linarith))
      (hall (c + 1) (by linarith)) hdz t_u (mem_Ici.mpr htu_a)).1)
  have hz_zeros_c : ∀ T ≥ c, ∃ t ≥ T, z t = 0 :=
    sturm_ray_zeros_of_comparison (hg_cont.mono (Ici_subset_Ici.mpr hca))
      (hf_cont.mono (Ici_subset_Ici.mpr hcb))
      (fun t ht ↦ hM t (le_trans hcM ht))
      (hu.mono hca) (hz.mono hcb) hu_ne_c (fun T hTc ↦ hu_zeros T (le_trans hca hTc))
  refine ⟨hf_cont, z, hz, ⟨b, le_rfl, by rw [hzb]; exact one_ne_zero⟩, fun T hTb ↦ ?_⟩
  obtain ⟨t, ht, hzt⟩ := hz_zeros_c (max T c) (le_max_right T c)
  exact ⟨t, le_trans (le_max_left T c) ht, hzt⟩

/-- **Restriction invariance**: for `a ≤ b` and `f` continuous on `[a, +∞)`, `f` generates
oscillation on `[a, +∞)` if and only if `f` generates oscillation on `[b, +∞)`. -/
theorem generatesOscillationOn_iff_of_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Ici a)) :
    GeneratesOscillationOn f a ↔ GeneratesOscillationOn f b :=
  ⟨fun h ↦ h.of_eventuallyLE (hf.mono (Ici_subset_Ici.mpr hab)) EventuallyLE.rfl,
   fun h ↦ h.of_eventuallyLE hf EventuallyLE.rfl⟩

/-- **Sturm Comparison on germs**: if `g` generates oscillation, `f ∈ 𝒞`, and `g ≤ f`, then `f`
generates oscillation. -/
theorem GeneratesOscillationGerm.of_le {g f : Germ (α := ℝ) atTop ℝ}
    (hg : GeneratesOscillationGerm g) (hf_cont : f ∈ Filter.Germ.eventuallyContSubring)
    (hle : g ≤ f) : GeneratesOscillationGerm f := by
  obtain ⟨_, a, g₀, rfl, hg₀_osc⟩ := hg
  induction f using Germ.inductionOn with
  | h f₀ =>
    have hf₀_ev : ∀ᶠ t in atTop, ContDiffAt ℝ (0 : ℕ∞ω) f₀ t :=
      (Filter.Germ.isEventuallyContDiffOrder_coe 0).mp
        ((Filter.Germ.mem_eventuallyContDiffOrderSubring_iff 0).mp hf_cont)
    obtain ⟨b, hb⟩ := eventually_atTop.mp hf₀_ev
    have hf₀_cont : ContinuousOn f₀ (Ici b) :=
      fun t ht ↦ (hb t ht).continuousAt.continuousWithinAt
    exact ⟨hf_cont, b, f₀, rfl, hg₀_osc.of_eventuallyLE hf₀_cont (Germ.coe_le.mp hle)⟩

/-- For `k ≠ 0`, `t ↦ c * cos (k * (t + d))` solves $Y'' + k^2 Y = 0$ on `[a, +∞)`, and oscillates
whenever `c ≠ 0`. -/
theorem isSchrodingerSolOn_cos_affine {k : ℝ} (hk : k ≠ 0) (c d a : ℝ) :
    IsSchrodingerSolOn (fun _ ↦ k ^ 2) (fun t ↦ c * Real.cos (k * (t + d))) a ∧
      (c ≠ 0 → (∃ t ≥ a, c * Real.cos (k * (t + d)) ≠ 0) ∧
        ∀ T ≥ a, ∃ t ≥ T, c * Real.cos (k * (t + d)) = 0) := by
  have hd1 : ∀ t : ℝ, HasDerivAt (fun s ↦ c * Real.cos (k * (s + d)))
      (-(c * k * Real.sin (k * (t + d)))) t := fun t ↦ by
    have h_in : HasDerivAt (fun s : ℝ ↦ k * (s + d)) k t :=
      (((hasDerivAt_id' t).add_const d).const_mul k).congr_deriv (mul_one k)
    exact (h_in.cos.const_mul c).congr_deriv (by ring)
  have hd2 : ∀ t : ℝ, HasDerivAt (fun s ↦ -(c * k * Real.sin (k * (s + d))))
      (-(k ^ 2 * (c * Real.cos (k * (t + d))))) t := fun t ↦ by
    have h_in : HasDerivAt (fun s : ℝ ↦ k * (s + d)) k t :=
      (((hasDerivAt_id' t).add_const d).const_mul k).congr_deriv (mul_one k)
    exact (((Real.hasDerivAt_sin (k * (t + d))).comp t h_in).const_mul (c * k)).neg |>.congr_deriv
      (by ring)
  have hsol : IsSchrodingerSolOn (fun _ ↦ k ^ 2) (fun t ↦ c * Real.cos (k * (t + d))) a :=
    isSchrodingerSolOn_of_hasDerivAt (fun t _ ↦ hd1 t) (fun t _ ↦ hd2 t) (fun _ _ ↦ by ring)
  refine ⟨hsol, fun hc ↦ ?_⟩
  have hk_abs : 0 < |k| := abs_pos.mpr hk
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  constructor
  · obtain ⟨n, hn⟩ := exists_nat_ge (|k| * (a + d) / (2 * Real.pi) + 1)
    let t : ℝ := (2 * Real.pi * n) / |k| - d
    have hta : a ≤ t := by
      dsimp [t]
      have h1 : |k| * (a + d) ≤ 2 * Real.pi * n := by
        have hm := mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_right zero_le_one).trans hn) (by positivity : 0 ≤ 2 * Real.pi)
        rw [div_mul_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)] at hm
        linarith
      exact le_sub_iff_add_le.mpr ((le_div_iff₀ hk_abs).mpr (by linarith))
    have hcos_t : Real.cos (k * (t + d)) = 1 := by
      dsimp [t]
      rw [sub_add_cancel]
      rcases lt_or_gt_of_ne hk with hneg | hpos
      · rw [abs_of_neg hneg]
        have harg : k * (2 * Real.pi * ↑n / -k) = -(↑n * (2 * Real.pi)) := by
          field_simp [hk]
        rw [harg, Real.cos_neg, show (n : ℝ) * (2 * Real.pi) = 0 + n * (2 * Real.pi) by ring,
          Real.cos_add_nat_mul_two_pi, Real.cos_zero]
      · rw [abs_of_pos hpos]
        have harg : k * (2 * Real.pi * ↑n / k) = 0 + n * (2 * Real.pi) := by
          field_simp [hk]; ring
        rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
    exact ⟨t, hta, by rw [hcos_t, mul_one]; exact hc⟩
  · intro T _
    obtain ⟨n, hn⟩ := exists_nat_ge (|k| * (T + d) / (2 * Real.pi) + 1)
    let t : ℝ := (Real.pi / 2 + 2 * Real.pi * n) / |k| - d
    have htT : T ≤ t := by
      dsimp [t]
      have h1 : |k| * (T + d) ≤ Real.pi / 2 + 2 * Real.pi * n := by
        have hm := mul_le_mul_of_nonneg_right
          ((le_add_of_nonneg_right zero_le_one).trans hn) (by positivity : 0 ≤ 2 * Real.pi)
        rw [div_mul_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)] at hm
        linarith
      exact le_sub_iff_add_le.mpr ((le_div_iff₀ hk_abs).mpr (by linarith))
    have hcos_t : Real.cos (k * (t + d)) = 0 := by
      dsimp [t]
      rw [sub_add_cancel]
      rcases lt_or_gt_of_ne hk with hneg | hpos
      · rw [abs_of_neg hneg]
        have harg : k * ((Real.pi / 2 + 2 * Real.pi * ↑n) / -k) =
            -(Real.pi / 2 + n * (2 * Real.pi)) := by field_simp [hk]
        rw [harg, Real.cos_neg, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
      · rw [abs_of_pos hpos]
        have harg : k * ((Real.pi / 2 + 2 * Real.pi * ↑n) / k) =
            Real.pi / 2 + n * (2 * Real.pi) := by field_simp [hk]
        rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
    exact ⟨t, htT, by rw [hcos_t, mul_zero]⟩

/-- **Harmonic Oscillator Characterization**: for $k \ne 0$, $y$ solves $Y'' + k^2 Y = 0$ on
$[a, +\infty)$ if and only if $y(t) = c \cos(k(t + d))$ on $[a, +\infty)$ for some
$c, d \in \mathbb{R}$. -/
theorem isSchrodingerSolOn_const_sq_iff_exists_cos_affine {k : ℝ} (hk : k ≠ 0)
    {y : ℝ → ℝ} {a : ℝ} :
    IsSchrodingerSolOn (fun _ ↦ k ^ 2) y a ↔
      ContDiffOn ℝ 2 y (Ici a) ∧
        ∃ c d : ℝ, ∀ t ∈ Ici a, y t = c * Real.cos (k * (t + d)) := by
  constructor
  · intro hy
    have hc2 := ((isSchrodingerSolOn_iff_contDiffOn_two continuousOn_const).mp hy).1
    set A : ℝ := y a
    set B : ℝ := derivWithin y (Ici a) a / k
    obtain ⟨θ, hθ⟩ := exists_cos_phase_shift A B
    let c : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
    let d : ℝ := θ / k - a
    let w : ℝ → ℝ := fun t ↦ c * Real.cos (k * (t + d))
    have hw_sol := (isSchrodingerSolOn_cos_affine hk c d a).1
    have hw_eq : ∀ t : ℝ, w t = A * Real.cos (k * (t - a)) + B * Real.sin (k * (t - a)) := by
      intro t
      dsimp [w, c, d]
      have harg : k * (t + (θ / k - a)) = k * (t - a) + θ := by field_simp [hk]; ring
      rw [harg, ← hθ (k * (t - a))]
    have hwa : w a = y a := by
      rw [hw_eq a, sub_self, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]
    have hdwa : derivWithin w (Ici a) a = derivWithin y (Ici a) a := by
      have h_in : HasDerivAt (fun s : ℝ ↦ k * (s - a)) k a :=
        (((hasDerivAt_id' a).sub_const a).const_mul k).congr_deriv (mul_one k)
      have hd_w : HasDerivAt w (B * k) a := by
        have h1 := (((Real.hasDerivAt_cos (k * (a - a))).comp a h_in).const_mul A).add
          (((Real.hasDerivAt_sin (k * (a - a))).comp a h_in).const_mul B)
        have h2 := h1.congr_of_eventuallyEq (Eventually.of_forall hw_eq)
        exact h2.congr_deriv (by rw [sub_self, mul_zero, Real.sin_zero, Real.cos_zero]; ring)
      rw [hd_w.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici a a (mem_Ici.mpr le_rfl))]
      dsimp [B]
      exact div_mul_cancel₀ _ hk
    refine ⟨hc2, c, d, fun t ht ↦ ?_⟩
    exact (eq_on_Ici_of_isSchrodingerSolOn continuousOn_const hy hw_sol
      (mem_Ici.mpr le_rfl) hwa.symm hdwa.symm t ht).1
  · rintro ⟨hc2, c, d, heq⟩
    have hw := (isSchrodingerSolOn_cos_affine hk c d a).1
    have h2_w := (isSchrodingerSolOn_iff_contDiffOn_two continuousOn_const).mp hw
    rw [isSchrodingerSolOn_iff_contDiffOn_two continuousOn_const]
    refine ⟨hc2, fun t ht ↦ ?_⟩
    have hd1_eq : EqOn (derivWithin y (Ici a))
        (derivWithin (fun s ↦ c * Real.cos (k * (s + d))) (Ici a)) (Ici a) :=
      fun s hs ↦ derivWithin_congr heq (heq s hs)
    have hd2_eq : derivWithin (derivWithin y (Ici a)) (Ici a) t =
        derivWithin (derivWithin (fun s ↦ c * Real.cos (k * (s + d))) (Ici a)) (Ici a) t :=
      derivWithin_congr hd1_eq (hd1_eq ht)
    rw [hd2_eq, heq t ht]
    exact h2_w.2 t ht

/-- If `f` is continuous on `[a, +∞)` and eventually `ε ≤ f t` for some `ε > 0`, then `f` generates
oscillation on `[a, +∞)`. -/
theorem generatesOscillationOn_of_eventually_ge_pos {f : ℝ → ℝ} {a ε : ℝ}
    (hf : ContinuousOn f (Ici a)) (hε : 0 < ε) (hle : ∀ᶠ t in atTop, ε ≤ f t) :
    GeneratesOscillationOn f a := by
  let k : ℝ := Real.sqrt ε
  have hk0 : k ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hk_sq : k ^ 2 = ε := Real.sq_sqrt hε.le
  obtain ⟨hsol, hosc⟩ := isSchrodingerSolOn_cos_affine hk0 1 0 a
  have hconst_osc : GeneratesOscillationOn (fun _ ↦ ε) a := by
    rw [← hk_sq]
    exact ⟨continuousOn_const, _, hsol, (hosc one_ne_zero).1, (hosc one_ne_zero).2⟩
  exact hconst_osc.of_eventuallyLE hf hle

/-- Germ version: if `f ∈ 𝒞` and `↑ε ≤ f` for some `ε > 0`, then `f` generates oscillation. -/
theorem generatesOscillationGerm_of_ge_pos {f : Germ (α := ℝ) atTop ℝ} {ε : ℝ}
    (hf : f ∈ Filter.Germ.eventuallyContSubring) (hε : 0 < ε)
    (hle : (↑ε : Germ (α := ℝ) atTop ℝ) ≤ f) :
    GeneratesOscillationGerm f := by
  have hconst_cont : (↑ε : Germ (α := ℝ) atTop ℝ) ∈ Filter.Germ.eventuallyContSubring :=
    (Filter.Germ.mem_eventuallyContDiffOrderSubring_iff 0).mpr
      (Filter.Germ.isEventuallyContDiffOrder_const 0 ε)
  have hconst_osc : GeneratesOscillationGerm (↑ε : Germ (α := ℝ) atTop ℝ) :=
    ⟨hconst_cont, 0, fun _ ↦ ε, rfl,
      generatesOscillationOn_of_eventually_ge_pos continuousOn_const hε
        (Eventually.of_forall fun _ ↦ le_rfl)⟩
  exact hconst_osc.of_le hf hle

/-! ### 3. Critical points, Sonin–Pólya theorem, and Trench's envelope -/

/-- **Unique critical point between consecutive zeros**: if `f` is nowhere zero on `[a, +∞)` and
`s₀ < s₁` in `[a, +∞)` are consecutive zeros of a solution `y` of $Y'' + f Y = 0$, then `(s₀, s₁)`
contains a unique point `t` with `derivWithin y (Ici a) t = 0`. -/
theorem existsUnique_critical_of_consecutive_zeros {f y : ℝ → ℝ} {a s₀ s₁ : ℝ}
    (hf_ne : ∀ t ∈ Ici a, f t ≠ 0)
    (hy : IsSchrodingerSolOn f y a)
    (hs₀a : a ≤ s₀) (hs₀₁ : s₀ < s₁)
    (hys₀ : y s₀ = 0) (hys₁ : y s₁ = 0) (hy_ioo : ∀ t ∈ Ioo s₀ s₁, y t ≠ 0) :
    ∃! t : ℝ, t ∈ Ioo s₀ s₁ ∧ derivWithin y (Ici a) t = 0 := by
  have hsub_a : Icc s₀ s₁ ⊆ Ici a := fun t ht ↦ le_trans hs₀a ht.1
  have hy_cont : ContinuousOn y (Icc s₀ s₁) := hy.continuousOn_left.mono hsub_a
  have hdw_eq_deriv : ∀ t ∈ Ioo s₀ s₁, derivWithin y (Ici a) t = deriv y t := fun t ht ↦
    derivWithin_of_mem_nhds (Ici_mem_nhds (lt_of_le_of_lt hs₀a ht.1))
  obtain ⟨t₀, ht₀_ioo, hdt₀⟩ := exists_deriv_eq_zero hs₀₁ hy_cont (hys₀.trans hys₁.symm)
  refine ⟨t₀, ⟨ht₀_ioo, by rw [hdw_eq_deriv t₀ ht₀_ioo, hdt₀]⟩, ?_⟩
  rintro t₁ ⟨ht₁_ioo, hdt₁⟩
  by_contra hne
  have not_two : ∀ u v : ℝ, u ∈ Ioo s₀ s₁ → v ∈ Ioo s₀ s₁ → u < v →
      derivWithin y (Ici a) u = 0 → derivWithin y (Ici a) v = 0 → False := by
    intro u v hu hv huv hdu hdv
    have hsub_uv : Icc u v ⊆ Ioo s₀ s₁ := fun r hr ↦ ⟨lt_of_lt_of_le hu.1 hr.1,
      lt_of_le_of_lt hr.2 hv.2⟩
    have hy1_cont : ContinuousOn (derivWithin y (Ici a)) (Icc u v) :=
      hy.continuousOn_right.mono fun r hr ↦ le_trans hs₀a (hsub_uv hr).1.le
    have hy1_der : ∀ r ∈ Ioo u v,
        HasDerivAt (derivWithin y (Ici a)) (-(f r * y r)) r := fun r hr ↦ by
      have hra : a < r := lt_of_le_of_lt hs₀a (hsub_uv ⟨hr.1.le, hr.2.le⟩).1
      exact (hy.hasDerivWithinAt_right hra.le).hasDerivAt (Ici_mem_nhds hra)
    obtain ⟨ξ, hξ_uv, hdξ⟩ := exists_hasDerivAt_eq_zero huv hy1_cont (hdu.trans hdv.symm) hy1_der
    have hξ_ioo : ξ ∈ Ioo s₀ s₁ := hsub_uv ⟨hξ_uv.1.le, hξ_uv.2.le⟩
    have hξ_a : ξ ∈ Ici a := le_trans hs₀a hξ_ioo.1.le
    exact mul_ne_zero (hf_ne ξ hξ_a) (hy_ioo ξ hξ_ioo) (neg_eq_zero.mp hdξ)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact False.elim (not_two t₁ t₀ ht₁_ioo ht₀_ioo hlt hdt₁
      (by rw [hdw_eq_deriv t₀ ht₀_ioo, hdt₀]))
  · exact False.elim (not_two t₀ t₁ ht₀_ioo ht₁_ioo hgt
      (by rw [hdw_eq_deriv t₀ ht₀_ioo, hdt₀]) hdt₁)

private lemma hasDerivWithinAt_soninPolyaEnergy {f y : ℝ → ℝ} {a t₀ t₁ : ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Ici a)) (hf_ne : ∀ t ∈ Ici a, f t ≠ 0)
    (hy : IsSchrodingerSolOn f y a) (ht₀a : a ≤ t₀) :
    let u := fun t ↦ y t ^ 2 + derivWithin y (Ici a) t ^ 2 / f t
    ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt u
      (-derivWithin f (Ici a) t * (derivWithin y (Ici a) t / f t) ^ 2) (Icc t₀ t₁) t := by
  intro u t ht
  have hta : t ∈ Ici a := le_trans ht₀a ht.1
  have hsub : Icc t₀ t₁ ⊆ Ici a := fun s hs ↦ le_trans ht₀a hs.1
  have hf_diff : DifferentiableOn ℝ f (Ici a) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici a)).mp hf1).1
  have hdf : HasDerivWithinAt f (derivWithin f (Ici a) t) (Icc t₀ t₁) t :=
    (hf_diff t hta).hasDerivWithinAt.mono hsub
  have hdy : HasDerivWithinAt y (derivWithin y (Ici a) t) (Icc t₀ t₁) t := by
    simpa only [div_one] using (hy.hasDerivWithinAt_left hta).mono hsub
  have hdy1 : HasDerivWithinAt (derivWithin y (Ici a)) (-(f t * y t)) (Icc t₀ t₁) t :=
    (hy.hasDerivWithinAt_right hta).mono hsub
  have hsq_y : HasDerivWithinAt (fun s ↦ y s ^ 2) (2 * y t * derivWithin y (Ici a) t)
      (Icc t₀ t₁) t :=
    ((hdy.mul hdy).congr (fun s _ ↦ sq (y s)) (sq (y t))).congr_deriv (by ring)
  have hsq_y1 : HasDerivWithinAt (fun s ↦ derivWithin y (Ici a) s ^ 2)
      (2 * derivWithin y (Ici a) t * -(f t * y t)) (Icc t₀ t₁) t :=
    ((hdy1.mul hdy1).congr (fun s _ ↦ sq (derivWithin y (Ici a) s))
      (sq (derivWithin y (Ici a) t))).congr_deriv (by ring)
  have hft : f t ≠ 0 := hf_ne t hta
  refine (hsq_y.add (hsq_y1.div hdf hft)).congr_deriv ?_
  field_simp [hft]
  ring

/-- **Sonin–Pólya theorem (nondecreasing potential)**: if $f \in C^1([a, +\infty))$ is nowhere zero,
$t_0 < t_1$ in $[a, +\infty)$ are critical points of a solution $y$ of $Y'' + f Y = 0$, and $f$ is
nondecreasing on $[t_0, t_1]$, then $|y(t_1)| \le |y(t_0)|$. -/
theorem sonin_polya_antitone {f y : ℝ → ℝ} {a t₀ t₁ : ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Ici a)) (hf_ne : ∀ t ∈ Ici a, f t ≠ 0)
    (hy : IsSchrodingerSolOn f y a)
    (ht₀a : a ≤ t₀) (ht₀₁ : t₀ < t₁)
    (hc₀ : derivWithin y (Ici a) t₀ = 0) (hc₁ : derivWithin y (Ici a) t₁ = 0)
    (hmono : MonotoneOn f (Icc t₀ t₁)) :
    |y t₁| ≤ |y t₀| := by
  let u : ℝ → ℝ := fun t ↦ y t ^ 2 + derivWithin y (Ici a) t ^ 2 / f t
  have hdu := hasDerivWithinAt_soninPolyaEnergy (t₁ := t₁) hf1 hf_ne hy ht₀a
  have hanti : AntitoneOn u (Icc t₀ t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
      (fun t ht ↦ (hdu t ht).continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      intro t ht
      have hmem : Icc t₀ t₁ ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      exact ((hdu t ⟨ht.1.le, ht.2.le⟩).hasDerivAt hmem).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have hmem : Icc t₀ t₁ ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hta : a < t := lt_of_le_of_lt ht₀a ht.1
      have hu_der : deriv u t = -derivWithin f (Ici a) t * (derivWithin y (Ici a) t / f t) ^ 2 :=
        ((hdu t ⟨ht.1.le, ht.2.le⟩).hasDerivAt hmem).deriv
      have hdf_eq : derivWithin f (Ici a) t = deriv f t :=
        derivWithin_of_mem_nhds (Ici_mem_nhds hta)
      have hdf_nonneg : 0 ≤ deriv f t := by
        rw [← derivWithin_of_mem_nhds hmem]
        exact hmono.derivWithin_nonneg
      rw [hu_der, hdf_eq]
      nlinarith [sq_nonneg (derivWithin y (Ici a) t / f t)]
  have hle_u : u t₁ ≤ u t₀ := hanti ⟨le_rfl, ht₀₁.le⟩ ⟨ht₀₁.le, le_rfl⟩ ht₀₁.le
  have hu₀ : u t₀ = |y t₀| ^ 2 := by dsimp [u]; rw [hc₀, sq_abs]; simp
  have hu₁ : u t₁ = |y t₁| ^ 2 := by dsimp [u]; rw [hc₁, sq_abs]; simp
  rw [hu₀, hu₁] at hle_u
  nlinarith [abs_nonneg (y t₀), abs_nonneg (y t₁)]

/-- **Sonin–Pólya theorem (nonincreasing potential)**: if $f \in C^1([a, +\infty))$ is nowhere zero,
$t_0 < t_1$ in $[a, +\infty)$ are critical points of $y$, and $f$ is nonincreasing on $[t_0, t_1]$,
then $|y(t_0)| \le |y(t_1)|$. -/
theorem sonin_polya_monotone {f y : ℝ → ℝ} {a t₀ t₁ : ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Ici a)) (hf_ne : ∀ t ∈ Ici a, f t ≠ 0)
    (hy : IsSchrodingerSolOn f y a)
    (ht₀a : a ≤ t₀) (ht₀₁ : t₀ < t₁)
    (hc₀ : derivWithin y (Ici a) t₀ = 0) (hc₁ : derivWithin y (Ici a) t₁ = 0)
    (hanti : AntitoneOn f (Icc t₀ t₁)) :
    |y t₀| ≤ |y t₁| := by
  let u : ℝ → ℝ := fun t ↦ y t ^ 2 + derivWithin y (Ici a) t ^ 2 / f t
  have hdu := hasDerivWithinAt_soninPolyaEnergy (t₁ := t₁) hf1 hf_ne hy ht₀a
  have hmono_u : MonotoneOn u (Icc t₀ t₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ t₁)
      (fun t ht ↦ (hdu t ht).continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      intro t ht
      have hmem : Icc t₀ t₁ ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      exact ((hdu t ⟨ht.1.le, ht.2.le⟩).hasDerivAt hmem).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have hmem : Icc t₀ t₁ ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hta : a < t := lt_of_le_of_lt ht₀a ht.1
      have hu_der : deriv u t = -derivWithin f (Ici a) t * (derivWithin y (Ici a) t / f t) ^ 2 :=
        ((hdu t ⟨ht.1.le, ht.2.le⟩).hasDerivAt hmem).deriv
      have hdf_eq : derivWithin f (Ici a) t = deriv f t :=
        derivWithin_of_mem_nhds (Ici_mem_nhds hta)
      have hdf_nonpos : deriv f t ≤ 0 := by
        rw [← derivWithin_of_mem_nhds hmem]
        exact hanti.derivWithin_nonpos
      rw [hu_der, hdf_eq]
      nlinarith [sq_nonneg (derivWithin y (Ici a) t / f t)]
  have hle_u : u t₀ ≤ u t₁ := hmono_u ⟨le_rfl, ht₀₁.le⟩ ⟨ht₀₁.le, le_rfl⟩ ht₀₁.le
  have hu₀ : u t₀ = |y t₀| ^ 2 := by dsimp [u]; rw [hc₀, sq_abs]; simp
  have hu₁ : u t₁ = |y t₁| ^ 2 := by dsimp [u]; rw [hc₁, sq_abs]; simp
  rw [hu₀, hu₁] at hle_u
  nlinarith [abs_nonneg (y t₀), abs_nonneg (y t₁)]

/-- **Strict Sonin–Pólya theorem (strictly increasing potential)**: if $f \in C^1([a, +\infty))$ is
nowhere zero, $y$ is not identically zero on $[a, +\infty)$, $t_0 < t_1$ are critical points of $y$,
and $f$ is strictly increasing on $[t_0, t_1]$, then $|y(t_1)| < |y(t_0)|$. -/
theorem sonin_polya_strictAnti {f y : ℝ → ℝ} {a t₀ t₁ : ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Ici a)) (hf_ne : ∀ t ∈ Ici a, f t ≠ 0)
    (hy : IsSchrodingerSolOn f y a) (hne : ∃ t ≥ a, y t ≠ 0)
    (ht₀a : a ≤ t₀) (ht₀₁ : t₀ < t₁)
    (hc₀ : derivWithin y (Ici a) t₀ = 0) (hc₁ : derivWithin y (Ici a) t₁ = 0)
    (hstrict : StrictMonoOn f (Icc t₀ t₁)) :
    |y t₁| < |y t₀| := by
  have hle := sonin_polya_antitone hf1 hf_ne hy ht₀a ht₀₁ hc₀ hc₁ hstrict.monotoneOn
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hyt₀_ne : y t₀ ≠ 0 := fun hy0 ↦ by
    obtain ⟨t, hta, hyt⟩ := hne
    exact hyt ((hy.eq_zero_on_Ici hf1.continuousOn (mem_Ici.mpr ht₀a) hy0 hc₀ t
      (mem_Ici.mpr hta)).1)
  have hd2_ne : -(f t₀ * y t₀) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (hf_ne t₀ (mem_Ici.mpr ht₀a)) hyt₀_ne)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)).mp
    ((hy.hasDerivWithinAt_right (mem_Ici.mpr ht₀a)).mono
      (fun s (hs : t₀ < s) ↦ mem_Ici.mpr (le_trans ht₀a hs.le)))
  have hev_ne : ∀ᶠ s in 𝓝[Ioi t₀] t₀, derivWithin y (Ici a) s ≠ 0 := by
    filter_upwards [hslope.eventually_ne hd2_ne, self_mem_nhdsWithin] with s hs_ne _ hds0
    apply hs_ne
    rw [slope_def_field, hds0, hc₀, sub_zero, zero_div]
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ne
  obtain ⟨ε, hε_pos, hε⟩ := hev_ne
  let b : ℝ := min t₁ (t₀ + ε / 2)
  have ht₀b : t₀ < b := lt_min ht₀₁ (by linarith)
  have hbt₁ : b ≤ t₁ := min_le_left _ _
  have hy1_ne_on : ∀ s ∈ Ioo t₀ b, derivWithin y (Ici a) s ≠ 0 := fun s hs ↦ by
    apply hε ?_ hs.1
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    linarith [hs.2, min_le_right t₁ (t₀ + ε / 2)]
  let u : ℝ → ℝ := fun t ↦ y t ^ 2 + derivWithin y (Ici a) t ^ 2 / f t
  have hdu := hasDerivWithinAt_soninPolyaEnergy (t₁ := t₁) hf1 hf_ne hy ht₀a
  have hanti_u : AntitoneOn u (Icc t₀ t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
      (fun r hr ↦ (hdu r hr).continuousWithinAt) ?_ ?_
    · rw [interior_Icc]; intro r hr
      exact (((hdu r ⟨hr.1.le, hr.2.le⟩).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)).differentiableAt).differentiableWithinAt
    · rw [interior_Icc]; intro r hr
      have hmem : Icc t₀ t₁ ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
      have hra : a < r := lt_of_le_of_lt ht₀a hr.1
      have hdf_eq : derivWithin f (Ici a) r = deriv f r :=
        derivWithin_of_mem_nhds (Ici_mem_nhds hra)
      have hdf_nn : 0 ≤ deriv f r := by
        rw [← derivWithin_of_mem_nhds hmem]; exact hstrict.monotoneOn.derivWithin_nonneg
      rw [((hdu r ⟨hr.1.le, hr.2.le⟩).hasDerivAt hmem).deriv, hdf_eq]
      nlinarith [sq_nonneg (derivWithin y (Ici a) r / f r)]
  have hu_const : ∀ s ∈ Icc t₀ b, u s = u t₀ := fun s hs ↦ by
    have h1 : u t₁ ≤ u s :=
      hanti_u ⟨hs.1, le_trans hs.2 hbt₁⟩ ⟨ht₀₁.le, le_rfl⟩ (le_trans hs.2 hbt₁)
    have h2 : u s ≤ u t₀ :=
      hanti_u ⟨le_rfl, ht₀₁.le⟩ ⟨hs.1, le_trans hs.2 hbt₁⟩ hs.1
    have hu₀₁ : u t₁ = u t₀ := by
      dsimp [u]; rw [hc₀, hc₁, ← sq_abs (y t₀), ← sq_abs (y t₁), heq]; simp
    linarith
  have hdf_zero : ∀ s ∈ Ioo t₀ b, HasDerivWithinAt f 0 (Ioo t₀ b) s := by
    intro s hs
    have hsa : a < s := lt_of_le_of_lt ht₀a hs.1
    have hmem_t1 : Icc t₀ t₁ ∈ 𝓝 s := Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 hbt₁)
    have hdu_s := (hdu s ⟨hs.1.le, le_trans hs.2.le hbt₁⟩).hasDerivAt hmem_t1
    have hu_ev : u =ᶠ[𝓝 s] fun _ ↦ u t₀ :=
      eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦ hu_const r ⟨hr.1.le, hr.2.le⟩
    have hzero_prod : -derivWithin f (Ici a) s * (derivWithin y (Ici a) s / f s) ^ 2 = 0 :=
      hdu_s.unique ((hasDerivAt_const s (u t₀)).congr_of_eventuallyEq hu_ev)
    have hquot_ne : (derivWithin y (Ici a) s / f s) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (div_ne_zero (hy1_ne_on s hs) (hf_ne s (mem_Ici.mpr hsa.le)))
    have hdfw0 : derivWithin f (Ici a) s = 0 :=
      neg_eq_zero.mp ((mul_eq_zero.mp hzero_prod).resolve_right hquot_ne)
    have hf_diff := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici a)).mp hf1).1
    have hdf_at : HasDerivAt f 0 s := by
      have hd := (hf_diff s (mem_Ici.mpr hsa.le)).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hsa)
      have heq_d := (hf_diff s (mem_Ici.mpr hsa.le)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici a s (mem_Ici.mpr hsa.le))
      exact (heq_d.trans hdfw0) ▸ hd
    exact hdf_at.hasDerivWithinAt
  let p₁ : ℝ := t₀ + (b - t₀) / 3
  let p₂ : ℝ := t₀ + 2 * (b - t₀) / 3
  have hp₁ : p₁ ∈ Ioo t₀ b := ⟨by dsimp [p₁]; linarith, by dsimp [p₁]; linarith⟩
  have hp₂ : p₂ ∈ Ioo t₀ b := ⟨by dsimp [p₂]; linarith, by dsimp [p₂]; linarith⟩
  have hp₁₂ : p₁ < p₂ := by dsimp [p₁, p₂]; linarith
  have hnorm := (convex_Ioo t₀ b).norm_image_sub_le_of_norm_hasDerivWithin_le hdf_zero
    (C := 0) (fun _ _ ↦ norm_zero.le) hp₁ hp₂
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact (hstrict ⟨hp₁.1.le, le_trans hp₁.2.le hbt₁⟩ ⟨hp₂.1.le, le_trans hp₂.2.le hbt₁⟩
    hp₁₂).ne hnorm.symm

/-- **Strict Sonin–Pólya theorem (strictly decreasing potential)**: if $f \in C^1([a, +\infty))$ is
nowhere zero, $y$ is not identically zero on $[a, +\infty)$, $t_0 < t_1$ are critical points of $y$,
and $f$ is strictly decreasing on $[t_0, t_1]$, then $|y(t_0)| < |y(t_1)|$. -/
theorem sonin_polya_strictMono {f y : ℝ → ℝ} {a t₀ t₁ : ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Ici a)) (hf_ne : ∀ t ∈ Ici a, f t ≠ 0)
    (hy : IsSchrodingerSolOn f y a) (hne : ∃ t ≥ a, y t ≠ 0)
    (ht₀a : a ≤ t₀) (ht₀₁ : t₀ < t₁)
    (hc₀ : derivWithin y (Ici a) t₀ = 0) (hc₁ : derivWithin y (Ici a) t₁ = 0)
    (hstrict : StrictAntiOn f (Icc t₀ t₁)) :
    |y t₀| < |y t₁| := by
  have hle := sonin_polya_monotone hf1 hf_ne hy ht₀a ht₀₁ hc₀ hc₁ hstrict.antitoneOn
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hyt₀_ne : y t₀ ≠ 0 := fun hy0 ↦ by
    obtain ⟨t, hta, hyt⟩ := hne
    exact hyt ((hy.eq_zero_on_Ici hf1.continuousOn (mem_Ici.mpr ht₀a) hy0 hc₀ t
      (mem_Ici.mpr hta)).1)
  have hd2_ne : -(f t₀ * y t₀) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (hf_ne t₀ (mem_Ici.mpr ht₀a)) hyt₀_ne)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)).mp
    ((hy.hasDerivWithinAt_right (mem_Ici.mpr ht₀a)).mono
      (fun s (hs : t₀ < s) ↦ mem_Ici.mpr (le_trans ht₀a hs.le)))
  have hev_ne : ∀ᶠ s in 𝓝[Ioi t₀] t₀, derivWithin y (Ici a) s ≠ 0 := by
    filter_upwards [hslope.eventually_ne hd2_ne, self_mem_nhdsWithin] with s hs_ne _ hds0
    apply hs_ne
    rw [slope_def_field, hds0, hc₀, sub_zero, zero_div]
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_ne
  obtain ⟨ε, hε_pos, hε⟩ := hev_ne
  let b : ℝ := min t₁ (t₀ + ε / 2)
  have ht₀b : t₀ < b := lt_min ht₀₁ (by linarith)
  have hbt₁ : b ≤ t₁ := min_le_left _ _
  have hy1_ne_on : ∀ s ∈ Ioo t₀ b, derivWithin y (Ici a) s ≠ 0 := fun s hs ↦ by
    apply hε ?_ hs.1
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    linarith [hs.2, min_le_right t₁ (t₀ + ε / 2)]
  let u : ℝ → ℝ := fun t ↦ y t ^ 2 + derivWithin y (Ici a) t ^ 2 / f t
  have hdu := hasDerivWithinAt_soninPolyaEnergy (t₁ := t₁) hf1 hf_ne hy ht₀a
  have hmono_u : MonotoneOn u (Icc t₀ t₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ t₁)
      (fun r hr ↦ (hdu r hr).continuousWithinAt) ?_ ?_
    · rw [interior_Icc]; intro r hr
      exact (((hdu r ⟨hr.1.le, hr.2.le⟩).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)).differentiableAt).differentiableWithinAt
    · rw [interior_Icc]; intro r hr
      have hmem : Icc t₀ t₁ ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
      have hra : a < r := lt_of_le_of_lt ht₀a hr.1
      have hdf_eq : derivWithin f (Ici a) r = deriv f r :=
        derivWithin_of_mem_nhds (Ici_mem_nhds hra)
      have hdf_np : deriv f r ≤ 0 := by
        rw [← derivWithin_of_mem_nhds hmem]; exact hstrict.antitoneOn.derivWithin_nonpos
      rw [((hdu r ⟨hr.1.le, hr.2.le⟩).hasDerivAt hmem).deriv, hdf_eq]
      nlinarith [sq_nonneg (derivWithin y (Ici a) r / f r)]
  have hu_const : ∀ s ∈ Icc t₀ b, u s = u t₀ := fun s hs ↦ by
    have h1 : u t₀ ≤ u s := hmono_u ⟨le_rfl, ht₀₁.le⟩ ⟨hs.1, le_trans hs.2 hbt₁⟩ hs.1
    have h2 : u s ≤ u t₁ := hmono_u ⟨hs.1, le_trans hs.2 hbt₁⟩ ⟨ht₀₁.le, le_rfl⟩
      (le_trans hs.2 hbt₁)
    have hu₀₁ : u t₀ = u t₁ := by
      dsimp [u]; rw [hc₀, hc₁, ← sq_abs (y t₀), ← sq_abs (y t₁), heq]; simp
    linarith
  have hdf_zero : ∀ s ∈ Ioo t₀ b, HasDerivWithinAt f 0 (Ioo t₀ b) s := by
    intro s hs
    have hsa : a < s := lt_of_le_of_lt ht₀a hs.1
    have hmem_t1 : Icc t₀ t₁ ∈ 𝓝 s := Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 hbt₁)
    have hdu_s := (hdu s ⟨hs.1.le, le_trans hs.2.le hbt₁⟩).hasDerivAt hmem_t1
    have hu_ev : u =ᶠ[𝓝 s] fun _ ↦ u t₀ :=
      eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦ hu_const r ⟨hr.1.le, hr.2.le⟩
    have hzero_prod : -derivWithin f (Ici a) s * (derivWithin y (Ici a) s / f s) ^ 2 = 0 :=
      hdu_s.unique ((hasDerivAt_const s (u t₀)).congr_of_eventuallyEq hu_ev)
    have hquot_ne : (derivWithin y (Ici a) s / f s) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (div_ne_zero (hy1_ne_on s hs) (hf_ne s (mem_Ici.mpr hsa.le)))
    have hdfw0 : derivWithin f (Ici a) s = 0 :=
      neg_eq_zero.mp ((mul_eq_zero.mp hzero_prod).resolve_right hquot_ne)
    have hf_diff := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici a)).mp hf1).1
    have hdf_at : HasDerivAt f 0 s := by
      have hd := (hf_diff s (mem_Ici.mpr hsa.le)).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hsa)
      have heq_d := (hf_diff s (mem_Ici.mpr hsa.le)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ici a s (mem_Ici.mpr hsa.le))
      exact (heq_d.trans hdfw0) ▸ hd
    exact hdf_at.hasDerivWithinAt
  let p₁ : ℝ := t₀ + (b - t₀) / 3
  let p₂ : ℝ := t₀ + 2 * (b - t₀) / 3
  have hp₁ : p₁ ∈ Ioo t₀ b := ⟨by dsimp [p₁]; linarith, by dsimp [p₁]; linarith⟩
  have hp₂ : p₂ ∈ Ioo t₀ b := ⟨by dsimp [p₂]; linarith, by dsimp [p₂]; linarith⟩
  have hp₁₂ : p₁ < p₂ := by dsimp [p₁, p₂]; linarith
  have hnorm := (convex_Ioo t₀ b).norm_image_sub_le_of_norm_hasDerivWithin_le hdf_zero
    (C := 0) (fun _ _ ↦ norm_zero.le) hp₁ hp₂
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact (hstrict ⟨hp₁.1.le, le_trans hp₁.2.le hbt₁⟩ ⟨hp₂.1.le, le_trans hp₂.2.le hbt₁⟩
    hp₁₂).ne hnorm

/-- **Trench's $2 \times 2$ algebraic lemma**: for $a_1^2 + a_2^2 > 0$, $c_1^2 + c_2^2 = 1$, and
$c_1 a_1 + c_2 a_2 = 0$, one has
$|c_1 b_1 + c_2 b_2| = |a_1 b_2 - a_2 b_1| / \sqrt{a_1^2 + a_2^2}$. -/
theorem trench_linear_algebraic {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ}
    (ha : 0 < a₁ ^ 2 + a₂ ^ 2) (hc : c₁ ^ 2 + c₂ ^ 2 = 1) (hr : c₁ * a₁ + c₂ * a₂ = 0) :
    |c₁ * b₁ + c₂ * b₂| = |a₁ * b₂ - a₂ * b₁| / Real.sqrt (a₁ ^ 2 + a₂ ^ 2) := by
  set s : ℝ := c₁ * b₁ + c₂ * b₂
  set d : ℝ := a₁ * b₂ - a₂ * b₁
  have hid : d ^ 2 * (c₁ ^ 2 + c₂ ^ 2) =
      (b₂ * (c₁ * a₁ + c₂ * a₂) - a₂ * s) ^ 2 + (-(b₁ * (c₁ * a₁ + c₂ * a₂)) + a₁ * s) ^ 2 := by
    dsimp [s, d]; ring
  simp only [hc, hr, mul_one, mul_zero, zero_sub, neg_zero, zero_add] at hid
  have hsq : (a₁ ^ 2 + a₂ ^ 2) * s ^ 2 = d ^ 2 := by linear_combination -hid
  have hs_sq : (|s|) ^ 2 = (|d| / Real.sqrt (a₁ ^ 2 + a₂ ^ 2)) ^ 2 := by
    rw [sq_abs, div_pow, sq_abs, Real.sq_sqrt ha.le, eq_div_iff ha.ne']
    linear_combination hsq
  have hnonneg_r : 0 ≤ |d| / Real.sqrt (a₁ ^ 2 + a₂ ^ 2) :=
    div_nonneg (abs_nonneg d) (Real.sqrt_nonneg _)
  have hsqrt := congrArg Real.sqrt hs_sq
  rwa [Real.sqrt_sq (abs_nonneg s), Real.sqrt_sq hnonneg_r] at hsqrt

/-- **Trench's Critical-Point Envelope Proposition**: let $y_1, y_2$ solve $Y'' + f Y = 0$ on
$[a, +\infty)$ with nonzero Wronskian $w := y_1(a) y_2'(a) - y_1'(a) y_2(a) \ne 0$, and let
$c_1^2 + c_2^2 = 1$ and $y := c_1 y_1 + c_2 y_2$. At every $t \ge a$ with
`derivWithin y (Ici a) t = 0`, one has `(y₁' t)^2 + (y₂' t)^2 > 0` and
`|y t| = |w| / √((y₁' t)^2 + (y₂' t)^2)`. -/
theorem trench_critical_envelope {f y₁ y₂ : ℝ → ℝ} {a c₁ c₂ t : ℝ}
    (hy₁ : IsSchrodingerSolOn f y₁ a) (hy₂ : IsSchrodingerSolOn f y₂ a)
    (hw : TauCeti.scalarWronskian y₁ (derivWithin y₁ (Ici a)) y₂ (derivWithin y₂ (Ici a)) a ≠ 0)
    (hc : c₁ ^ 2 + c₂ ^ 2 = 1) (ht : t ∈ Ici a)
    (hcrit : derivWithin (fun s ↦ c₁ * y₁ s + c₂ * y₂ s) (Ici a) t = 0) :
    0 < derivWithin y₁ (Ici a) t ^ 2 + derivWithin y₂ (Ici a) t ^ 2 ∧
      |c₁ * y₁ t + c₂ * y₂ t| =
        |TauCeti.scalarWronskian y₁ (derivWithin y₁ (Ici a)) y₂ (derivWithin y₂ (Ici a)) a| /
          Real.sqrt (derivWithin y₁ (Ici a) t ^ 2 + derivWithin y₂ (Ici a) t ^ 2) := by
  have hw_t : TauCeti.scalarWronskian y₁ (derivWithin y₁ (Ici a)) y₂ (derivWithin y₂ (Ici a)) t =
      TauCeti.scalarWronskian y₁ (derivWithin y₁ (Ici a)) y₂ (derivWithin y₂ (Ici a)) a :=
    hy₁.scalarWronskian_eq hy₂ ordConnected_Ici (le_rfl : a ∈ Ici a) ht
  have hd_comb : HasDerivWithinAt (fun s ↦ c₁ * y₁ s + c₂ * y₂ s)
      (c₁ * derivWithin y₁ (Ici a) t + c₂ * derivWithin y₂ (Ici a) t) (Ici a) t := by
    have h1 : HasDerivWithinAt y₁ (derivWithin y₁ (Ici a) t) (Ici a) t := by
      simpa only [div_one] using hy₁.hasDerivWithinAt_left ht
    have h2 : HasDerivWithinAt y₂ (derivWithin y₂ (Ici a) t) (Ici a) t := by
      simpa only [div_one] using hy₂.hasDerivWithinAt_left ht
    exact (h1.const_mul c₁).add (h2.const_mul c₂)
  have hr : c₁ * derivWithin y₁ (Ici a) t + c₂ * derivWithin y₂ (Ici a) t = 0 :=
    (hd_comb.derivWithin (uniqueDiffOn_Ici a t ht)).symm.trans hcrit
  have hpos_sq : 0 < derivWithin y₁ (Ici a) t ^ 2 + derivWithin y₂ (Ici a) t ^ 2 := by
    by_contra hle
    push Not at hle
    have h10 : derivWithin y₁ (Ici a) t = 0 :=
      sq_eq_zero_iff.mp <| by
        linarith [sq_nonneg (derivWithin y₁ (Ici a) t), sq_nonneg (derivWithin y₂ (Ici a) t)]
    have h20 : derivWithin y₂ (Ici a) t = 0 :=
      sq_eq_zero_iff.mp <| by
        linarith [sq_nonneg (derivWithin y₁ (Ici a) t), sq_nonneg (derivWithin y₂ (Ici a) t)]
    apply hw
    rw [← hw_t, TauCeti.scalarWronskian_apply, h10, h20]
    ring
  refine ⟨hpos_sq, ?_⟩
  rw [trench_linear_algebraic hpos_sq hc hr, ← hw_t, TauCeti.scalarWronskian_apply]
  have hneg : |derivWithin y₁ (Ici a) t * y₂ t - derivWithin y₂ (Ici a) t * y₁ t| =
      |y₁ t * derivWithin y₂ (Ici a) t - derivWithin y₁ (Ici a) t * y₂ t| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [hneg]

/-! ### 4. Germ sinusoids, phase parametrization, and zero-counting sequences -/

/-- **Germ Sinusoid Span Identity**: for any germ
$\phi \in \mathrm{Germ}(\mathrm{atTop}, \mathbb{R})$,
$\mathbb{R} \cos \phi + \mathbb{R} \sin \phi = \{c \cos(\phi + d) \mid c, d \in \mathbb{R}\}$. -/
theorem span_cos_sin_germ_eq (φ : Germ (α := ℝ) atTop ℝ) :
    (Submodule.span ℝ {φ.map Real.cos, φ.map Real.sin} : Set (Germ (α := ℝ) atTop ℝ)) =
      {y | ∃ c d : ℝ, y = (↑c : Germ (α := ℝ) atTop ℝ) * (φ + ↑d).map Real.cos} := by
  ext y
  rw [SetLike.mem_coe, Submodule.mem_span_pair]
  induction φ using Germ.inductionOn with
  | h f =>
    constructor
    · rintro ⟨a, b, rfl⟩
      obtain ⟨d, hd⟩ := exists_cos_phase_shift a b
      refine ⟨Real.sqrt (a ^ 2 + b ^ 2), d, ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, Filter.Germ.algebraMap_real_apply,
        Filter.Germ.algebraMap_real_apply, Germ.map_coe, Germ.map_coe]
      have hd_coe : (↑d : Germ (α := ℝ) atTop ℝ) = ((fun _ : ℝ ↦ d) : Germ (α := ℝ) atTop ℝ) := rfl
      have ha_coe : (↑a : Germ (α := ℝ) atTop ℝ) = ((fun _ : ℝ ↦ a) : Germ (α := ℝ) atTop ℝ) := rfl
      have hb_coe : (↑b : Germ (α := ℝ) atTop ℝ) = ((fun _ : ℝ ↦ b) : Germ (α := ℝ) atTop ℝ) := rfl
      have hc_coe : (↑(Real.sqrt (a ^ 2 + b ^ 2)) : Germ (α := ℝ) atTop ℝ) =
          ((fun _ : ℝ ↦ Real.sqrt (a ^ 2 + b ^ 2)) : Germ (α := ℝ) atTop ℝ) := rfl
      rw [hd_coe, ← Germ.coe_add, Germ.map_coe, ha_coe, hb_coe, hc_coe, ← Germ.coe_mul,
        ← Germ.coe_mul, ← Germ.coe_add, ← Germ.coe_mul]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ hd (f t))
    · rintro ⟨c, d, rfl⟩
      refine ⟨c * Real.cos d, -(c * Real.sin d), ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, Filter.Germ.algebraMap_real_apply,
        Filter.Germ.algebraMap_real_apply, Germ.map_coe, Germ.map_coe]
      have hd_coe : (↑d : Germ (α := ℝ) atTop ℝ) = ((fun _ : ℝ ↦ d) : Germ (α := ℝ) atTop ℝ) := rfl
      have hc_coe : (↑c : Germ (α := ℝ) atTop ℝ) = ((fun _ : ℝ ↦ c) : Germ (α := ℝ) atTop ℝ) := rfl
      have ha_coe : (↑(c * Real.cos d) : Germ (α := ℝ) atTop ℝ) =
          ((fun _ : ℝ ↦ c * Real.cos d) : Germ (α := ℝ) atTop ℝ) := rfl
      have hb_coe : (↑(-(c * Real.sin d)) : Germ (α := ℝ) atTop ℝ) =
          ((fun _ : ℝ ↦ -(c * Real.sin d)) : Germ (α := ℝ) atTop ℝ) := rfl
      rw [hd_coe, ← Germ.coe_add, Germ.map_coe, ha_coe, hb_coe, hc_coe, ← Germ.coe_mul,
        ← Germ.coe_mul, ← Germ.coe_add, ← Germ.coe_mul]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun t ↦ by
        dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply]
        rw [Real.cos_add]
        ring)

/-- **Sinusoid Addition Lemma**: $y = a \cos x + b \sin x$ for some $a, b \in \mathbb{R}$ iff
$y = c \cos(x + d)$ for some $c, d \in \mathbb{R}$. -/
theorem exists_linear_cos_sin_germ_iff (y : Germ (α := ℝ) atTop ℝ) :
    (∃ a b : ℝ,
      y = (↑a : Germ (α := ℝ) atTop ℝ) * Filter.Germ.identGerm.map Real.cos +
        (↑b : Germ (α := ℝ) atTop ℝ) * Filter.Germ.identGerm.map Real.sin) ↔
      ∃ c d : ℝ,
        y = (↑c : Germ (α := ℝ) atTop ℝ) * (Filter.Germ.identGerm + ↑d).map Real.cos := by
  have hmem := Set.ext_iff.mp (span_cos_sin_germ_eq Filter.Germ.identGerm) y
  rw [SetLike.mem_coe, Submodule.mem_span_pair] at hmem
  simp only [Algebra.smul_def, Filter.Germ.algebraMap_real_apply] at hmem
  exact ⟨fun ⟨a, b, h⟩ ↦ hmem.mp ⟨a, b, h.symm⟩, fun h ↦ by
    obtain ⟨a, b, hab⟩ := hmem.mpr h
    exact ⟨a, b, hab.symm⟩⟩

/-- Amplitude-phase pair $(g, \phi)$ parametrizing a 2D germ subspace $V$:
$g > 0$, $\phi > 0$, $1 \prec \phi$, and $V = \mathbb{R}(g \cos \phi) + \mathbb{R}(g \sin \phi)$. -/
def ParametrizesGermSubspace (V : Submodule ℝ (Germ (α := ℝ) atTop ℝ))
    (g φ : Germ (α := ℝ) atTop ℝ) : Prop :=
  0 < g ∧ 0 < φ ∧ Filter.Germ.RealGermAsympLT 1 φ ∧
    V = Submodule.span ℝ {g * φ.map Real.cos, g * φ.map Real.sin}

@[simp] theorem parametrizesGermSubspace_iff {V : Submodule ℝ (Germ (α := ℝ) atTop ℝ)}
    {g φ : Germ (α := ℝ) atTop ℝ} :
    ParametrizesGermSubspace V g φ ↔
      0 < g ∧ 0 < φ ∧ Filter.Germ.RealGermAsympLT 1 φ ∧
        V = Submodule.span ℝ {g * φ.map Real.cos, g * φ.map Real.sin} :=
  Iff.rfl

/-- A set $Z \subseteq \mathbb{R}$ is discrete on $[a, +\infty)$ and unbounded above if
$Z \subseteq [a, +\infty)$, $Z \cap [a, b]$ is finite for all $b \ge a$, and $Z$ has arbitrarily
large elements. -/
def IsDiscreteUnboundedAboveOn (Z : Set ℝ) (a : ℝ) : Prop :=
  Z ⊆ Ici a ∧ (∀ b ≥ a, (Z ∩ Icc a b).Finite) ∧ ∀ T ≥ a, ∃ t ∈ Z, T ≤ t

@[simp] theorem isDiscreteUnboundedAboveOn_iff {Z : Set ℝ} {a : ℝ} :
    IsDiscreteUnboundedAboveOn Z a ↔
      Z ⊆ Ici a ∧ (∀ b ≥ a, (Z ∩ Icc a b).Finite) ∧ ∀ T ≥ a, ∃ t ∈ Z, T ≤ t :=
  Iff.rfl

/-- Zero-counting function $N_Z(t) := \mathrm{Nat.card}(Z \cap (-\infty, t])$. -/
noncomputable def zeroCountFun (Z : Set ℝ) (t : ℝ) : ℕ :=
  Nat.card (Z ∩ Iic t : Set ℝ)

@[simp] theorem zeroCountFun_apply (Z : Set ℝ) (t : ℝ) :
    zeroCountFun Z t = Nat.card (Z ∩ Iic t : Set ℝ) :=
  rfl

/-- Eventual dominance $(s_n) \le_{\mathrm{e}} (t_n)$ of real sequences. -/
def SeqEventuallyLE (s t : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, s n ≤ t n

@[simp] theorem seqEventuallyLE_iff {s t : ℕ → ℝ} :
    SeqEventuallyLE s t ↔ ∀ᶠ n in atTop, s n ≤ t n :=
  Iff.rfl

/-- Eventual comparability of real sequences: $(s_n) \le_{\mathrm{e}} (t_n)$ or
$(t_n) \le_{\mathrm{e}} (s_n)$. -/
def SeqComparable (s t : ℕ → ℝ) : Prop :=
  SeqEventuallyLE s t ∨ SeqEventuallyLE t s

@[simp] theorem seqComparable_iff {s t : ℕ → ℝ} :
    SeqComparable s t ↔ SeqEventuallyLE s t ∨ SeqEventuallyLE t s :=
  Iff.rfl

/-- Two real sequences $(s_n)$ and $(t_n)$ have the *same tail* if $s_{n + p} = t_{n + q}$
eventually for some $p, q \in \mathbb{N}$ (equivalently $s_{n + k} = t_n$ eventually for
$k = p - q \in \mathbb{Z}$). -/
def SeqSameTail (s t : ℕ → ℝ) : Prop :=
  ∃ p q : ℕ, ∀ᶠ n in atTop, s (n + p) = t (n + q)

@[simp] theorem seqSameTail_iff {s t : ℕ → ℝ} :
    SeqSameTail s t ↔ ∃ p q : ℕ, ∀ᶠ n in atTop, s (n + p) = t (n + q) :=
  Iff.rfl

end ODE
